module

public import PaperLib.Probability.Martingale.StieltjesPowerBound
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Predictable.Basic

import PaperLib.Probability.StochasticCalculus.PathwiseStieltjes
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.PiSystem
import TauCeti.Probability.Process.Progressive

/-!
# Dual Previsible Projections and Lenglart's $L^p$ Compensator Inequality

This module develops continuous-time stopped Lebesgue–Stieltjes integrals, the dual previsible
projection (compensator) relation `MeasureTheory.IsDualPrevisibleProjection`, the predictable
Stieltjes projection identity, and the continuous-time Lenglart–Lépingle–Pratelli $L^p$
compensator inequality:

1. **Stopped Lebesgue–Stieltjes integrals**: `MeasureTheory.stieltjesStoppedENNReal` integrating
   a nonnegative process against a monotone càdlàg process on `(0, T(ω)]`, together with
   monotonicity, finite-truncation convergence, and reduction to `stoppedSupENNReal` at
   integrand `1`.
2. **Dual previsible projections and predictable Stieltjes projection**:
   `MeasureTheory.IsDualPrevisibleProjection` and
   `MeasureTheory.IsDualPrevisibleProjection.lintegral_stieltjesStopped_eq`
   ($\int \int_{(0, T]} H_s \, dA_s \, dP = \int \int_{(0, T]} H_s \, dD_s \, dP$ for every
   nonnegative predictable process $H$ and stopping time $T$).
3. **Lenglart–Lépingle–Pratelli $L^p$ compensator inequality**:
   `MeasureTheory.IsDualPrevisibleProjection.lintegral_rpow_le`
   ($\int^- A_\tau^p \, dP \le p^p \int^- D_\tau^p \, dP$ for $p \ge 1$), together with
   `[Nontrivial]` single-jump Bernoulli probability-space witnesses.

## Main declarations

* `MeasureTheory.stieltjesStoppedENNReal`, `MeasureTheory.stieltjesStoppedENNReal_def`,
  `MeasureTheory.stieltjesStoppedENNReal_coe`, `MeasureTheory.stieltjesStoppedENNReal_top`,
  `MeasureTheory.stieltjesStoppedENNReal_one`, `MeasureTheory.stieltjesStoppedENNReal_mono`,
  `MeasureTheory.tendsto_stieltjesStoppedENNReal_min_nat`.
* `MeasureTheory.IsDualPrevisibleProjection`,
  `MeasureTheory.isDualPrevisibleProjection_iff`,
  `MeasureTheory.IsDualPrevisibleProjection.lintegral_stopped_eq`,
  `MeasureTheory.IsDualPrevisibleProjection.lintegral_stieltjesStopped_eq`,
  `MeasureTheory.IsDualPrevisibleProjection.lintegral_rpow_le`.
* `MeasureTheory.exists_isDualPrevisibleProjection_bool`,
  `MeasureTheory.exists_not_isDualPrevisibleProjection_bool`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Stopped Lebesgue–Stieltjes integrals and dual previsible projections -/

section DualPrevisibleProjection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Pathwise Lebesgue–Stieltjes integral `∫⁻ s ∈ (0, T(ω)], H s ω dA_s(ω)` of a nonnegative
process `H : ℝ≥0 → Ω → ℝ≥0∞` against a monotone càdlàg process `A : ℝ≥0 → Ω → ℝ` stopped at
`T : Ω → WithTop ℝ≥0`. -/
def stieltjesStoppedENNReal (H : ℝ≥0 → Ω → ℝ≥0∞) (A : ℝ≥0 → Ω → ℝ)
    (hmono : ∀ ω, Monotone (fun t ↦ A t ω)) (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω))
    (T : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  match T ω with
  | (t : ℝ≥0) =>
    ∫⁻ s in Set.Ioc 0 t, H s ω ∂(stieltjesOfCadlagMono (fun u ↦ A u ω) (hmono ω) (hcad ω)).measure
  | ⊤ =>
    ∫⁻ s in Set.Ioi 0, H s ω ∂(stieltjesOfCadlagMono (fun u ↦ A u ω) (hmono ω) (hcad ω)).measure

/-- Definitional equation for `MeasureTheory.stieltjesStoppedENNReal`. -/
theorem stieltjesStoppedENNReal_def (H : ℝ≥0 → Ω → ℝ≥0∞) (A : ℝ≥0 → Ω → ℝ)
    (hmono : ∀ ω, Monotone (fun t ↦ A t ω)) (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω))
    (T : Ω → WithTop ℝ≥0) (ω : Ω) :
    stieltjesStoppedENNReal H A hmono hcad T ω =
      match T ω with
      | (t : ℝ≥0) =>
        ∫⁻ s in Set.Ioc 0 t, H s ω
          ∂(stieltjesOfCadlagMono (fun u ↦ A u ω) (hmono ω) (hcad ω)).measure
      | ⊤ =>
        ∫⁻ s in Set.Ioi 0, H s ω
          ∂(stieltjesOfCadlagMono (fun u ↦ A u ω) (hmono ω) (hcad ω)).measure := by
  unfold stieltjesStoppedENNReal; rfl

/-- Evaluation of `stieltjesStoppedENNReal` at a finite value `T ω = t`. -/
theorem stieltjesStoppedENNReal_coe (H : ℝ≥0 → Ω → ℝ≥0∞) (A : ℝ≥0 → Ω → ℝ)
    (hmono : ∀ ω, Monotone (fun t ↦ A t ω)) (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω))
    (T : Ω → WithTop ℝ≥0) {t : ℝ≥0} {ω : Ω} (h : T ω = (t : WithTop ℝ≥0)) :
    stieltjesStoppedENNReal H A hmono hcad T ω =
      ∫⁻ s in Set.Ioc 0 t, H s ω
        ∂(stieltjesOfCadlagMono (fun u ↦ A u ω) (hmono ω) (hcad ω)).measure := by
  simp [stieltjesStoppedENNReal_def, h]

/-- Evaluation of `stieltjesStoppedENNReal` at `T ω = ⊤`. -/
theorem stieltjesStoppedENNReal_top (H : ℝ≥0 → Ω → ℝ≥0∞) (A : ℝ≥0 → Ω → ℝ)
    (hmono : ∀ ω, Monotone (fun t ↦ A t ω)) (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω))
    (T : Ω → WithTop ℝ≥0) {ω : Ω} (h : T ω = ⊤) :
    stieltjesStoppedENNReal H A hmono hcad T ω =
      ∫⁻ s in Set.Ioi 0, H s ω
        ∂(stieltjesOfCadlagMono (fun u ↦ A u ω) (hmono ω) (hcad ω)).measure := by
  simp [stieltjesStoppedENNReal_def, h]

/-- Integrating the constant `1` against a monotone càdlàg process `A` with `A 0 = 0` up to `T`
recovers `stoppedSupENNReal A T`. -/
theorem stieltjesStoppedENNReal_one (A : ℝ≥0 → Ω → ℝ)
    (hmono : ∀ ω, Monotone (fun t ↦ A t ω)) (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω))
    (hA0 : ∀ ω, A 0 ω = 0) (T : Ω → WithTop ℝ≥0) (ω : Ω) :
    stieltjesStoppedENNReal (fun _ _ ↦ 1) A hmono hcad T ω = stoppedSupENNReal A T ω := by
  cases hT : T ω with
  | coe t =>
    rw [stieltjesStoppedENNReal_coe _ _ _ _ T hT, stoppedSupENNReal_coe A T hT, setLIntegral_one,
      stieltjesOfCadlagMono_measure_Ioc, hA0 ω, sub_zero]
  | top =>
    rw [stieltjesStoppedENNReal_top _ _ _ _ T hT, stoppedSupENNReal_top A T hT, setLIntegral_one]
    have hIoi : Set.Ioi (0 : ℝ≥0) = ⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) := by
      ext s; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      refine ⟨fun hs ↦ ?_, fun ⟨n, hs, _⟩ ↦ hs⟩
      obtain ⟨N, hN⟩ := exists_nat_ge s
      exact ⟨N, hs, hN⟩
    have hmon_set : Monotone (fun n : ℕ ↦ Set.Ioc (0 : ℝ≥0) (n : ℝ≥0)) := fun i j hij ↦
      Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hij)
    rw [hIoi, hmon_set.measure_iUnion]
    refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun t ↦ ?_)
    · rw [stieltjesOfCadlagMono_measure_Ioc, hA0 ω, sub_zero]
      exact le_iSup (fun s : ℝ≥0 ↦ ENNReal.ofReal (A s ω)) (n : ℝ≥0)
    · obtain ⟨N, hN⟩ := exists_nat_ge t
      refine (ENNReal.ofReal_le_ofReal (hmono ω hN)).trans ?_
      change ENNReal.ofReal (A (N : ℝ≥0) ω) ≤ _
      rw [← sub_zero (A (N : ℝ≥0) ω), ← hA0 ω,
        ← stieltjesOfCadlagMono_measure_Ioc (fun u ↦ A u ω) (hmono ω) (hcad ω) 0 (N : ℝ≥0)]
      exact le_iSup (fun n : ℕ ↦
        (stieltjesOfCadlagMono (fun u ↦ A u ω) (hmono ω) (hcad ω)).measure (Set.Ioc 0 (n : ℝ≥0))) N

/-- Pathwise monotonicity of `stieltjesStoppedENNReal` in the stopping time `T`. -/
theorem stieltjesStoppedENNReal_mono (H : ℝ≥0 → Ω → ℝ≥0∞) (A : ℝ≥0 → Ω → ℝ)
    (hmono : ∀ ω, Monotone (fun t ↦ A t ω)) (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω))
    {σ τ : Ω → WithTop ℝ≥0} (hle : σ ≤ τ) (ω : Ω) :
    stieltjesStoppedENNReal H A hmono hcad σ ω ≤ stieltjesStoppedENNReal H A hmono hcad τ ω := by
  have hω := hle ω
  cases hσ : σ ω with
  | top =>
    rw [hσ, top_le_iff] at hω
    rw [stieltjesStoppedENNReal_top _ _ _ _ σ hσ, stieltjesStoppedENNReal_top _ _ _ _ τ hω]
  | coe s =>
    cases hτ : τ ω with
    | top =>
      rw [stieltjesStoppedENNReal_coe _ _ _ _ σ hσ, stieltjesStoppedENNReal_top _ _ _ _ τ hτ]
      exact lintegral_mono_set Set.Ioc_subset_Ioi_self
    | coe t =>
      rw [hσ, hτ, WithTop.coe_le_coe] at hω
      rw [stieltjesStoppedENNReal_coe _ _ _ _ σ hσ, stieltjesStoppedENNReal_coe _ _ _ _ τ hτ]
      exact lintegral_mono_set (Set.Ioc_subset_Ioc_right hω)

/-- Pointwise convergence of `stieltjesStoppedENNReal H A (T ∧ n)` to
`stieltjesStoppedENNReal H A T` as `n → ∞`. -/
theorem tendsto_stieltjesStoppedENNReal_min_nat (H : ℝ≥0 → Ω → ℝ≥0∞) (A : ℝ≥0 → Ω → ℝ)
    (hmono : ∀ ω, Monotone (fun t ↦ A t ω)) (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω))
    (T : Ω → WithTop ℝ≥0) (ω : Ω) :
    Tendsto (fun n : ℕ ↦
        stieltjesStoppedENNReal H A hmono hcad (fun ω' ↦ min (T ω') (n : ℝ≥0)) ω)
      atTop (𝓝 (stieltjesStoppedENNReal H A hmono hcad T ω)) := by
  cases hT : T ω with
  | coe t =>
    rw [stieltjesStoppedENNReal_coe _ _ _ _ T hT]
    obtain ⟨N, hN⟩ := exists_nat_ge t
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have htn : (t : WithTop ℝ≥0) ≤ (n : ℝ≥0) :=
      WithTop.coe_le_coe.mpr (hN.trans (Nat.cast_le.mpr hn))
    exact stieltjesStoppedENNReal_coe _ _ _ _ _ (by rw [hT]; exact min_eq_left htn)
  | top =>
    rw [stieltjesStoppedENNReal_top _ _ _ _ T hT]
    have hseq : (fun n : ℕ ↦ stieltjesStoppedENNReal H A hmono hcad
        (fun ω' ↦ min (T ω') (n : ℝ≥0)) ω) =
        fun n : ℕ ↦ ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), H s ω
          ∂(stieltjesOfCadlagMono (fun u ↦ A u ω) (hmono ω) (hcad ω)).measure := funext fun n ↦
      stieltjesStoppedENNReal_coe _ _ _ _ _ (by simp [hT])
    rw [hseq]
    have hIoi : Set.Ioi (0 : ℝ≥0) = ⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) := by
      ext s; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      refine ⟨fun hs ↦ ?_, fun ⟨n, hs, _⟩ ↦ hs⟩
      obtain ⟨N, hN⟩ := exists_nat_ge s
      exact ⟨N, hs, hN⟩
    have hmon_set : Monotone (fun n : ℕ ↦ Set.Ioc (0 : ℝ≥0) (n : ℝ≥0)) := fun i j hij ↦
      Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hij)
    rw [hIoi, setLIntegral_iUnion_of_directed _ hmon_set.directed_le]
    exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono_set (hmon_set hmn)

/-- **Dual previsible projection (compensator)** in the sense of Jacod–Shiryaev:
a strongly predictable, nondecreasing, càdlàg process `A` started at `0` is the dual previsible
projection of a locally integrable, adapted, nondecreasing, càdlàg process `D` started at `0` if
`∫⁻ ω, stoppedSupENNReal A T ω ∂P = ∫⁻ ω, stoppedSupENNReal D T ω ∂P` for every
`ℱ`-stopping time `T`. -/
def IsDualPrevisibleProjection (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (D A : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ D ∧ (∀ ω, Monotone (fun t ↦ D t ω)) ∧
  (∀ ω, IsCadlag (fun t ↦ D t ω)) ∧ (∀ ω, D 0 ω = 0) ∧
  IsStronglyPredictable ℱ A ∧ (∀ ω, Monotone (fun t ↦ A t ω)) ∧
  (∀ ω, IsCadlag (fun t ↦ A t ω)) ∧ (∀ ω, A 0 ω = 0) ∧
  (∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime ℱ (τ n)) ∧ Monotone τ ∧
    (∀ ω, Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤)) ∧
    ∀ n, ∫⁻ ω, stoppedSupENNReal D (τ n) ω ∂P < ⊤) ∧
  ∀ T : Ω → WithTop ℝ≥0, IsStoppingTime ℱ T →
    ∫⁻ ω, stoppedSupENNReal A T ω ∂P = ∫⁻ ω, stoppedSupENNReal D T ω ∂P

/-- Unfolding equivalence for `MeasureTheory.IsDualPrevisibleProjection`. -/
@[simp, grind =]
theorem isDualPrevisibleProjection_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {D A : ℝ≥0 → Ω → ℝ} :
    IsDualPrevisibleProjection ℱ P D A ↔
      StronglyAdapted ℱ D ∧ (∀ ω, Monotone (fun t ↦ D t ω)) ∧
      (∀ ω, IsCadlag (fun t ↦ D t ω)) ∧ (∀ ω, D 0 ω = 0) ∧
      IsStronglyPredictable ℱ A ∧ (∀ ω, Monotone (fun t ↦ A t ω)) ∧
      (∀ ω, IsCadlag (fun t ↦ A t ω)) ∧ (∀ ω, A 0 ω = 0) ∧
      (∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime ℱ (τ n)) ∧ Monotone τ ∧
        (∀ ω, Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤)) ∧
        ∀ n, ∫⁻ ω, stoppedSupENNReal D (τ n) ω ∂P < ⊤) ∧
      ∀ T : Ω → WithTop ℝ≥0, IsStoppingTime ℱ T →
        ∫⁻ ω, stoppedSupENNReal A T ω ∂P = ∫⁻ ω, stoppedSupENNReal D T ω ∂P := Iff.rfl

namespace IsDualPrevisibleProjection

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {D A : ℝ≥0 → Ω → ℝ}

theorem stronglyAdapted_left (h : IsDualPrevisibleProjection ℱ P D A) :
    StronglyAdapted ℱ D := h.1

theorem monotone_left (h : IsDualPrevisibleProjection ℱ P D A) (ω : Ω) :
    Monotone (fun t ↦ D t ω) := h.2.1 ω

theorem isCadlag_left (h : IsDualPrevisibleProjection ℱ P D A) (ω : Ω) :
    IsCadlag (fun t ↦ D t ω) := h.2.2.1 ω

theorem zero_left (h : IsDualPrevisibleProjection ℱ P D A) (ω : Ω) :
    D 0 ω = 0 := h.2.2.2.1 ω

theorem isStronglyPredictable_right (h : IsDualPrevisibleProjection ℱ P D A) :
    IsStronglyPredictable ℱ A := h.2.2.2.2.1

theorem monotone_right (h : IsDualPrevisibleProjection ℱ P D A) (ω : Ω) :
    Monotone (fun t ↦ A t ω) := h.2.2.2.2.2.1 ω

theorem isCadlag_right (h : IsDualPrevisibleProjection ℱ P D A) (ω : Ω) :
    IsCadlag (fun t ↦ A t ω) := h.2.2.2.2.2.2.1 ω

theorem zero_right (h : IsDualPrevisibleProjection ℱ P D A) (ω : Ω) :
    A 0 ω = 0 := h.2.2.2.2.2.2.2.1 ω

/-- Optional-stopping expectation identity `∫⁻ A_T dP = ∫⁻ D_T dP` for any `ℱ`-stopping time `T`. -/
theorem lintegral_stopped_eq (h : IsDualPrevisibleProjection ℱ P D A)
    {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T) :
    ∫⁻ ω, stoppedSupENNReal A T ω ∂P = ∫⁻ ω, stoppedSupENNReal D T ω ∂P :=
  h.2.2.2.2.2.2.2.2.2 T hT

private lemma stoppedSupENNReal_congr_at {X : ℝ≥0 → Ω → ℝ} (T₁ : Ω → WithTop ℝ≥0)
    {T₂ : Ω → WithTop ℝ≥0} {ω : Ω} (h : T₁ ω = T₂ ω) :
    stoppedSupENNReal X T₁ ω = stoppedSupENNReal X T₂ ω := by
  simp only [stoppedSupENNReal_def, h]

private lemma isStoppingTime_ite_const {s : ℝ≥0} {E : Set Ω} (hE : MeasurableSet[ℱ s] E) :
    IsStoppingTime ℱ (fun ω ↦ by classical exact if ω ∈ E then (s : WithTop ℝ≥0) else ⊤) := by
  classical
  intro t
  by_cases hst : s ≤ t
  · have heq : {ω | (if ω ∈ E then (s : WithTop ℝ≥0) else ⊤) ≤ (t : WithTop ℝ≥0)} = E := by
      ext ω; by_cases hω : ω ∈ E
      · simp only [Set.mem_ofPred_eq, hω, ite_true, iff_true]; exact WithTop.coe_le_coe.mpr hst
      · simp only [Set.mem_ofPred_eq, hω, ite_false, iff_false]
        exact not_le_of_gt (WithTop.coe_lt_top t)
    rw [heq]; exact ℱ.mono hst _ hE
  · have heq : {ω | (if ω ∈ E then (s : WithTop ℝ≥0) else ⊤) ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext ω; by_cases hω : ω ∈ E
      · simp only [Set.mem_ofPred_eq, hω, ite_true, Set.mem_empty_iff_false, iff_false]
        exact mt WithTop.coe_le_coe.mp hst
      · simp only [Set.mem_ofPred_eq, hω, ite_false, Set.mem_empty_iff_false, iff_false]
        exact not_le_of_gt (WithTop.coe_lt_top t)
    rw [heq]; exact @MeasurableSet.empty Ω (ℱ t)

private lemma stieltjesStopped_indicator_singleton_bot_prod
    {X : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone (fun t ↦ X t ω))
    (hcad : ∀ ω, IsCadlag (fun t ↦ X t ω)) (T : Ω → WithTop ℝ≥0) (E : Set Ω) (ω : Ω) :
    stieltjesStoppedENNReal (Function.curry (({(⊥ : ℝ≥0)} ×ˢ E).indicator 1))
      X hmono hcad T ω = 0 := by
  have hzero_on (I : Set ℝ≥0) (hIm : MeasurableSet I) (hI : (0 : ℝ≥0) ∉ I) :
      ∫⁻ u in I, Function.curry (({(⊥ : ℝ≥0)} ×ˢ E).indicator 1) u ω
        ∂(stieltjesOfCadlagMono (fun r ↦ X r ω) (hmono ω) (hcad ω)).measure = 0 := by
    refine setLIntegral_eq_zero hIm fun u hu ↦ Set.indicator_of_notMem (fun hmem ↦ hI ?_) _
    have hu0 : u = 0 := by simpa using hmem.1
    rwa [hu0] at hu
  cases hT : T ω with
  | coe t =>
    rw [stieltjesStoppedENNReal_coe _ _ _ _ T hT]
    exact hzero_on (Set.Ioc 0 t) measurableSet_Ioc (fun h ↦ lt_irrefl 0 h.1)
  | top =>
    rw [stieltjesStoppedENNReal_top _ _ _ _ T hT]
    exact hzero_on (Set.Ioi 0) measurableSet_Ioi (fun h ↦ lt_irrefl 0 h)

private lemma stieltjesStopped_indicator_Ioc_prod_add
    {X : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone (fun t ↦ X t ω))
    (hcad : ∀ ω, IsCadlag (fun t ↦ X t ω)) (hX0 : ∀ ω, X 0 ω = 0)
    (T : Ω → WithTop ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (E : Set Ω) (ω : Ω) :
    stieltjesStoppedENNReal (Function.curry ((Set.Ioc s t ×ˢ E).indicator 1)) X hmono hcad T ω +
        stoppedSupENNReal X (fun ω' ↦ min (T ω') (by
          classical exact if ω' ∈ E then (s : WithTop ℝ≥0) else ⊤)) ω =
      stoppedSupENNReal X (fun ω' ↦ min (T ω') (by
        classical exact if ω' ∈ E then (t : WithTop ℝ≥0) else ⊤)) ω := by
  classical
  by_cases hωE : ω ∈ E
  · have hsup1 : stoppedSupENNReal X (fun ω' ↦
        min (T ω') (if ω' ∈ E then (s : WithTop ℝ≥0) else ⊤)) ω =
        stoppedSupENNReal X (fun ω' ↦ min (T ω') (s : WithTop ℝ≥0)) ω :=
      stoppedSupENNReal_congr_at _ (by simp [hωE])
    have hsup2 : stoppedSupENNReal X (fun ω' ↦
        min (T ω') (if ω' ∈ E then (t : WithTop ℝ≥0) else ⊤)) ω =
        stoppedSupENNReal X (fun ω' ↦ min (T ω') (t : WithTop ℝ≥0)) ω :=
      stoppedSupENNReal_congr_at _ (by simp [hωE])
    rw [hsup1, hsup2]
    have hcur : (fun u : ℝ≥0 ↦ Function.curry ((Set.Ioc s t ×ˢ E).indicator
        (1 : ℝ≥0 × Ω → ℝ≥0∞)) u ω) = (Set.Ioc s t).indicator 1 := by
      ext u; by_cases hu : u ∈ Set.Ioc s t <;> simp [hu, hωE]
    cases hT : T ω with
      | coe u =>
        have h1 : min (T ω) (s : WithTop ℝ≥0) = ((min u s : ℝ≥0) : WithTop ℝ≥0) := by
          rw [hT]; exact_mod_cast rfl
        have h2 : min (T ω) (t : WithTop ℝ≥0) = ((min u t : ℝ≥0) : WithTop ℝ≥0) := by
          rw [hT]; exact_mod_cast rfl
        rw [stieltjesStoppedENNReal_coe _ _ _ _ T hT, stoppedSupENNReal_coe X _ h1,
          stoppedSupENNReal_coe X _ h2]
        simp_rw [hcur]
        simp only [lintegral_indicator measurableSet_Ioc, Pi.one_apply, setLIntegral_one,
          Measure.restrict_apply measurableSet_Ioc]
        have hinter : Set.Ioc s t ∩ Set.Ioc 0 u = Set.Ioc (min u s) (min u t) := by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, min_lt_iff, le_min_iff]
          constructor
          · rintro ⟨⟨hsr, hrt⟩, ⟨_, hru⟩⟩; exact ⟨Or.inr hsr, hru, hrt⟩
          · rintro ⟨hr_min, hru, hrt⟩
            rcases hr_min with hur | hsr
            · exact False.elim (not_lt_of_ge hru hur)
            · exact ⟨⟨hsr, hrt⟩, ⟨bot_le.trans_lt hsr, hru⟩⟩
        rw [hinter, stieltjesOfCadlagMono_measure_Ioc,
          ← ENNReal.ofReal_add (sub_nonneg.mpr (hmono ω (min_le_min_left u hst)))
            (by rw [← hX0 ω]; exact hmono ω zero_le)]
        ring_nf
      | top =>
        have h1 : min (T ω) (s : WithTop ℝ≥0) = (s : WithTop ℝ≥0) := by rw [hT, min_top_left]
        have h2 : min (T ω) (t : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by rw [hT, min_top_left]
        rw [stieltjesStoppedENNReal_top _ _ _ _ T hT, stoppedSupENNReal_coe X _ h1,
          stoppedSupENNReal_coe X _ h2]
        simp_rw [hcur]
        simp only [lintegral_indicator measurableSet_Ioc, Pi.one_apply, setLIntegral_one,
          Measure.restrict_apply measurableSet_Ioc]
        have hinter : Set.Ioc s t ∩ Set.Ioi 0 = Set.Ioc s t :=
          Set.inter_eq_left.mpr fun r hr ↦ bot_le.trans_lt hr.1
        rw [hinter, stieltjesOfCadlagMono_measure_Ioc,
          ← ENNReal.ofReal_add (sub_nonneg.mpr (hmono ω hst))
            (by rw [← hX0 ω]; exact hmono ω zero_le)]
        ring_nf
  · have hterm0 : stieltjesStoppedENNReal (Function.curry ((Set.Ioc s t ×ˢ E).indicator 1))
        X hmono hcad T ω = 0 := by
      cases hT : T ω with
      | coe u => rw [stieltjesStoppedENNReal_coe _ _ _ _ T hT]; simp [hωE]
      | top => rw [stieltjesStoppedENNReal_top _ _ _ _ T hT]; simp [hωE]
    have hsup1 : stoppedSupENNReal X (fun ω' ↦
        min (T ω') (if ω' ∈ E then (s : WithTop ℝ≥0) else ⊤)) ω =
        stoppedSupENNReal X T ω := stoppedSupENNReal_congr_at _ (by simp [hωE])
    have hsup2 : stoppedSupENNReal X (fun ω' ↦
        min (T ω') (if ω' ∈ E then (t : WithTop ℝ≥0) else ⊤)) ω =
        stoppedSupENNReal X T ω := stoppedSupENNReal_congr_at _ (by simp [hωE])
    rw [hterm0, zero_add, hsup1, hsup2]

private lemma stieltjesStopped_indicator_diff_add
    {X : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone (fun t ↦ X t ω))
    (hcad : ∀ ω, IsCadlag (fun t ↦ X t ω)) {S₁ S₂ : Set (ℝ≥0 × Ω)}
    (hS₁ : MeasurableSet[ℱ.predictable] S₁) (hS₂ : MeasurableSet[ℱ.predictable] S₂)
    (hsub : S₁ ⊆ S₂) (T : Ω → WithTop ℝ≥0) (ω : Ω) :
    stieltjesStoppedENNReal (Function.curry ((S₂ \ S₁).indicator 1)) X hmono hcad T ω +
        stieltjesStoppedENNReal (Function.curry (S₁.indicator 1)) X hmono hcad T ω =
      stieltjesStoppedENNReal (Function.curry (S₂.indicator 1)) X hmono hcad T ω := by
  have hind (u : ℝ≥0) : Function.curry ((S₂ \ S₁).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) u ω +
      Function.curry (S₁.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) u ω =
      Function.curry (S₂.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) u ω := by
    simp only [Function.curry_apply]
    by_cases h1 : (u, ω) ∈ S₁
    · simp [h1, hsub h1]
    · by_cases h2 : (u, ω) ∈ S₂ <;> simp [h1, h2]
  have hm_diff : Measurable fun u : ℝ≥0 ↦
      Function.curry ((S₂ \ S₁).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) u ω :=
    (measurable_const.indicator (ℱ.predictable_le_prod _ (hS₂.diff hS₁))).comp
      (measurable_id.prodMk measurable_const)
  cases hT : T ω with
  | coe t =>
    rw [stieltjesStoppedENNReal_coe _ _ _ _ T hT, stieltjesStoppedENNReal_coe _ _ _ _ T hT,
      stieltjesStoppedENNReal_coe _ _ _ _ T hT]
    simp_rw [← hind]
    exact (lintegral_add_left' hm_diff.aemeasurable
      (fun u ↦ Function.curry (S₁.indicator 1) u ω)).symm
  | top =>
    rw [stieltjesStoppedENNReal_top _ _ _ _ T hT, stieltjesStoppedENNReal_top _ _ _ _ T hT,
      stieltjesStoppedENNReal_top _ _ _ _ T hT]
    simp_rw [← hind]
    exact (lintegral_add_left' hm_diff.aemeasurable
      (fun u ↦ Function.curry (S₁.indicator 1) u ω)).symm

private lemma stieltjesStopped_indicator_iUnion
    {X : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone (fun t ↦ X t ω))
    (hcad : ∀ ω, IsCadlag (fun t ↦ X t ω)) {f : ℕ → Set (ℝ≥0 × Ω)}
    (hdisj : Pairwise (Function.onFun Disjoint f)) (hf : ∀ n, MeasurableSet[ℱ.predictable] (f n))
    (T : Ω → WithTop ℝ≥0) (ω : Ω) :
    stieltjesStoppedENNReal (Function.curry ((⋃ n, f n).indicator 1)) X hmono hcad T ω =
      ∑' n, stieltjesStoppedENNReal (Function.curry ((f n).indicator 1)) X hmono hcad T ω := by
  have hind (u : ℝ≥0) : Function.curry ((⋃ n, f n).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) u ω =
      ∑' n, Function.curry ((f n).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) u ω := by
    simp only [Function.curry_apply]
    by_cases hmem : (u, ω) ∈ ⋃ n, f n
    · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hmem
      rw [Set.indicator_of_mem hmem, Pi.one_apply, tsum_eq_single n₀]
      · simp [hn₀]
      · intro n hn
        have hnot : (u, ω) ∉ f n := fun h ↦ Set.disjoint_left.mp (hdisj hn) h hn₀
        simp [hnot]
    · rw [Set.indicator_of_notMem hmem]
      symm; refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      have hnot : (u, ω) ∉ f n := fun h ↦ hmem (Set.mem_iUnion.mpr ⟨n, h⟩)
      simp [hnot]
  cases hT : T ω with
  | coe t =>
    simp_rw [stieltjesStoppedENNReal_coe _ _ _ _ T hT, hind]
    exact lintegral_tsum fun n ↦
      ((measurable_const.indicator (ℱ.predictable_le_prod _ (hf n))).comp
        (measurable_id.prodMk measurable_const)).aemeasurable
  | top =>
    simp_rw [stieltjesStoppedENNReal_top _ _ _ _ T hT, hind]
    exact lintegral_tsum fun n ↦
      ((measurable_const.indicator (ℱ.predictable_le_prod _ (hf n))).comp
        (measurable_id.prodMk measurable_const)).aemeasurable

private lemma lintegral_stieltjesStopped_indicator_eq_of_lt_top
    (h : IsDualPrevisibleProjection ℱ P D A) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T)
    (hfin : ∫⁻ ω, stoppedSupENNReal D T ω ∂P < ⊤)
    {E : Set (ℝ≥0 × Ω)} (hE : MeasurableSet[ℱ.predictable] E) :
    AEMeasurable (stieltjesStoppedENNReal (Function.curry (E.indicator 1))
      A (h.monotone_right) (h.isCadlag_right) T) P ∧
    AEMeasurable (stieltjesStoppedENNReal (Function.curry (E.indicator 1))
      D (h.monotone_left) (h.isCadlag_left) T) P ∧
    ∫⁻ ω, stieltjesStoppedENNReal (Function.curry (E.indicator 1))
      A (h.monotone_right) (h.isCadlag_right) T ω ∂P =
    ∫⁻ ω, stieltjesStoppedENNReal (Function.curry (E.indicator 1))
      D (h.monotone_left) (h.isCadlag_left) T ω ∂P := by
  classical
  have hfinA : ∫⁻ ω, stoppedSupENNReal A T ω ∂P < ⊤ := (h.lintegral_stopped_eq hT).symm ▸ hfin
  have hA_adp : StronglyAdapted ℱ A := h.isStronglyPredictable_right.stronglyAdapted
  let IA (S : Set (ℝ≥0 × Ω)) : Ω → ℝ≥0∞ :=
    stieltjesStoppedENNReal (Function.curry (S.indicator 1))
      A (h.monotone_right) (h.isCadlag_right) T
  let ID (S : Set (ℝ≥0 × Ω)) : Ω → ℝ≥0∞ :=
    stieltjesStoppedENNReal (Function.curry (S.indicator 1))
      D (h.monotone_left) (h.isCadlag_left) T
  have hIA_le_sup (S : Set (ℝ≥0 × Ω)) (ω : Ω) : IA S ω ≤ stoppedSupENNReal A T ω := by
    rw [← stieltjesStoppedENNReal_one A (h.monotone_right) (h.isCadlag_right) (h.zero_right) T ω]
    cases hTω : T ω with
    | coe t =>
      simp only [IA, stieltjesStoppedENNReal_coe _ _ _ _ T hTω]
      exact lintegral_mono fun u ↦ by by_cases hmem : (u, ω) ∈ S <;> simp [hmem]
    | top =>
      simp only [IA, stieltjesStoppedENNReal_top _ _ _ _ T hTω]
      exact lintegral_mono fun u ↦ by by_cases hmem : (u, ω) ∈ S <;> simp [hmem]
  have hID_le_sup (S : Set (ℝ≥0 × Ω)) (ω : Ω) : ID S ω ≤ stoppedSupENNReal D T ω := by
    rw [← stieltjesStoppedENNReal_one D (h.monotone_left) (h.isCadlag_left) (h.zero_left) T ω]
    cases hTω : T ω with
    | coe t =>
      simp only [ID, stieltjesStoppedENNReal_coe _ _ _ _ T hTω]
      exact lintegral_mono fun u ↦ by by_cases hmem : (u, ω) ∈ S <;> simp [hmem]
    | top =>
      simp only [ID, stieltjesStoppedENNReal_top _ _ _ _ T hTω]
      exact lintegral_mono fun u ↦ by by_cases hmem : (u, ω) ∈ S <;> simp [hmem]
  have hm_supA : Measurable[mΩ] (stoppedSupENNReal A T) :=
    measurable_stoppedSupENNReal hA_adp (h.monotone_right)
      (fun ω ↦ (h.isCadlag_right ω).isRightContinuous) hT
  have hm_supD : Measurable[mΩ] (stoppedSupENNReal D T) :=
    measurable_stoppedSupENNReal (h.stronglyAdapted_left) (h.monotone_left)
      (fun ω ↦ (h.isCadlag_left ω).isRightContinuous) hT
  have hae_finA : ∀ᵐ ω ∂P, stoppedSupENNReal A T ω ≠ ⊤ :=
    (ae_lt_top' hm_supA.aemeasurable hfinA.ne).mono fun _ hω ↦ hω.ne
  have hae_finD : ∀ᵐ ω ∂P, stoppedSupENNReal D T ω ≠ ⊤ :=
    (ae_lt_top' hm_supD.aemeasurable hfin.ne).mono fun _ hω ↦ hω.ne
  have huniv : AEMeasurable (IA Set.univ) P ∧ AEMeasurable (ID Set.univ) P ∧
      ∫⁻ ω, IA Set.univ ω ∂P = ∫⁻ ω, ID Set.univ ω ∂P := by
    have h1A : IA Set.univ = stoppedSupENNReal A T := funext fun ω ↦ by
      have hc : Function.curry ((Set.univ : Set (ℝ≥0 × Ω)).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) =
          fun _ _ ↦ 1 := by ext u ω'; simp
      dsimp only [IA]; rw [hc]
      exact stieltjesStoppedENNReal_one A (h.monotone_right) (h.isCadlag_right)
        (h.zero_right) T ω
    have h1D : ID Set.univ = stoppedSupENNReal D T := funext fun ω ↦ by
      have hc : Function.curry ((Set.univ : Set (ℝ≥0 × Ω)).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) =
          fun _ _ ↦ 1 := by ext u ω'; simp
      dsimp only [ID]; rw [hc]
      exact stieltjesStoppedENNReal_one D (h.monotone_left) (h.isCadlag_left)
        (h.zero_left) T ω
    rw [h1A, h1D]
    exact ⟨hm_supA.aemeasurable, hm_supD.aemeasurable, h.lintegral_stopped_eq hT⟩
  refine MeasurableSpace.induction_on_inter
    (C := fun S (_ : MeasurableSet[ℱ.predictable] S) ↦
      AEMeasurable (IA S) P ∧ AEMeasurable (ID S) P ∧ ∫⁻ ω, IA S ω ∂P = ∫⁻ ω, ID S ω ∂P)
    ℱ.predictable_eq_generateFrom_elementarySets ℱ.isPiSystem_elementarySets
    ?_ ?_ ?_ ?_ E hE
  · have h0A : IA ∅ = 0 := funext fun ω ↦ by
      have hc : Function.curry ((∅ : Set (ℝ≥0 × Ω)).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) = 0 := by
        ext u ω'; simp
      dsimp only [IA]; rw [hc]
      cases hTω : T ω with
      | coe u => rw [stieltjesStoppedENNReal_coe _ _ _ _ T hTω]; simp
      | top => rw [stieltjesStoppedENNReal_top _ _ _ _ T hTω]; simp
    have h0D : ID ∅ = 0 := funext fun ω ↦ by
      have hc : Function.curry ((∅ : Set (ℝ≥0 × Ω)).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) = 0 := by
        ext u ω'; simp
      dsimp only [ID]; rw [hc]
      cases hTω : T ω with
      | coe u => rw [stieltjesStoppedENNReal_coe _ _ _ _ T hTω]; simp
      | top => rw [stieltjesStoppedENNReal_top _ _ _ _ T hTω]; simp
    rw [h0A, h0D]; exact ⟨aemeasurable_const, aemeasurable_const, rfl⟩
  · intro S hS
    rcases ℱ.mem_elementarySets_iff.mp hS with ⟨F, _, rfl⟩ | ⟨s, t, F, hF, rfl⟩
    · have h0A : IA ({(⊥ : ℝ≥0)} ×ˢ F) = 0 := funext fun ω ↦
        stieltjesStopped_indicator_singleton_bot_prod (h.monotone_right) (h.isCadlag_right) T F ω
      have h0D : ID ({(⊥ : ℝ≥0)} ×ˢ F) = 0 := funext fun ω ↦
        stieltjesStopped_indicator_singleton_bot_prod (h.monotone_left) (h.isCadlag_left) T F ω
      rw [h0A, h0D]; exact ⟨aemeasurable_const, aemeasurable_const, rfl⟩
    · rcases le_total s t with hst | hts
      · let σs : Ω → WithTop ℝ≥0 := fun ω ↦ min (T ω) (if ω ∈ F then (s : WithTop ℝ≥0) else ⊤)
        let σt : Ω → WithTop ℝ≥0 := fun ω ↦ min (T ω) (if ω ∈ F then (t : WithTop ℝ≥0) else ⊤)
        have hσs : IsStoppingTime ℱ σs := hT.min (isStoppingTime_ite_const hF)
        have hσt : IsStoppingTime ℱ σt := hT.min (isStoppingTime_ite_const (ℱ.mono hst _ hF))
        have hm_sA := measurable_stoppedSupENNReal hA_adp (h.monotone_right)
          (fun ω ↦ (h.isCadlag_right ω).isRightContinuous) hσs
        have hm_tA := measurable_stoppedSupENNReal hA_adp (h.monotone_right)
          (fun ω ↦ (h.isCadlag_right ω).isRightContinuous) hσt
        have hm_sD := measurable_stoppedSupENNReal (h.stronglyAdapted_left) (h.monotone_left)
          (fun ω ↦ (h.isCadlag_left ω).isRightContinuous) hσs
        have hm_tD := measurable_stoppedSupENNReal (h.stronglyAdapted_left) (h.monotone_left)
          (fun ω ↦ (h.isCadlag_left ω).isRightContinuous) hσt
        have heq_sub {X : ℝ≥0 → Ω → ℝ} (hmonoX : ∀ ω, Monotone (fun r ↦ X r ω))
            (hcadX : ∀ ω, IsCadlag (fun r ↦ X r ω)) (hX0 : ∀ ω, X 0 ω = 0) (ω : Ω) :
            stieltjesStoppedENNReal (Function.curry ((Set.Ioc s t ×ˢ F).indicator 1))
              X hmonoX hcadX T ω =
              stoppedSupENNReal X σt ω - stoppedSupENNReal X σs ω := by
          by_cases hωF : ω ∈ F
          · have hfin_s : stoppedSupENNReal X σs ω ≠ ⊤ := by
              have hle : σs ω ≤ (s : WithTop ℝ≥0) :=
                (min_le_right _ _).trans (by rw [ite_eq_left hωF])
              cases hσ : σs ω with
              | top => rw [hσ, top_le_iff] at hle; exact absurd hle.symm WithTop.top_ne_coe
              | coe u => rw [stoppedSupENNReal_coe X σs hσ]; exact ENNReal.coe_ne_top
            exact ENNReal.eq_sub_of_add_eq hfin_s
              (stieltjesStopped_indicator_Ioc_prod_add hmonoX hcadX hX0 T hst F ω)
          · have h0 : stieltjesStoppedENNReal (Function.curry ((Set.Ioc s t ×ˢ F).indicator 1))
                X hmonoX hcadX T ω = 0 := by
              cases hTω : T ω with
              | coe u => rw [stieltjesStoppedENNReal_coe _ _ _ _ T hTω]; simp [hωF]
              | top => rw [stieltjesStoppedENNReal_top _ _ _ _ T hTω]; simp [hωF]
            have hsup1 : stoppedSupENNReal X σs ω = stoppedSupENNReal X T ω :=
              stoppedSupENNReal_congr_at _ (by simp [σs, hωF])
            have hsup2 : stoppedSupENNReal X σt ω = stoppedSupENNReal X T ω :=
              stoppedSupENNReal_congr_at _ (by simp [σt, hωF])
            rw [h0, hsup1, hsup2, tsub_self]
        have hIA_eq : IA (Set.Ioc s t ×ˢ F) = fun ω ↦
            stoppedSupENNReal A σt ω - stoppedSupENNReal A σs ω :=
          funext (heq_sub (h.monotone_right) (h.isCadlag_right) (h.zero_right))
        have hID_eq : ID (Set.Ioc s t ×ˢ F) = fun ω ↦
            stoppedSupENNReal D σt ω - stoppedSupENNReal D σs ω :=
          funext (heq_sub (h.monotone_left) (h.isCadlag_left) (h.zero_left))
        have hint_sA_lt : ∫⁻ ω, stoppedSupENNReal A σs ω ∂P < ⊤ :=
          (lintegral_mono fun ω ↦ stoppedSupENNReal_mono (h.monotone_right)
            (fun _ ↦ min_le_left _ _) ω).trans_lt hfinA
        have hint_sD_lt : ∫⁻ ω, stoppedSupENNReal D σs ω ∂P < ⊤ :=
          (lintegral_mono fun ω ↦ stoppedSupENNReal_mono (h.monotone_left)
            (fun _ ↦ min_le_left _ _) ω).trans_lt hfin
        have hsumA : ∫⁻ ω, IA (Set.Ioc s t ×ˢ F) ω ∂P + ∫⁻ ω, stoppedSupENNReal A σs ω ∂P =
            ∫⁻ ω, stoppedSupENNReal A σt ω ∂P := by
          rw [← lintegral_add_right' _ hm_sA.aemeasurable]
          congr 1 with ω
          exact stieltjesStopped_indicator_Ioc_prod_add (h.monotone_right) (h.isCadlag_right)
            (h.zero_right) T hst F ω
        have hsumD : ∫⁻ ω, ID (Set.Ioc s t ×ˢ F) ω ∂P + ∫⁻ ω, stoppedSupENNReal D σs ω ∂P =
            ∫⁻ ω, stoppedSupENNReal D σt ω ∂P := by
          rw [← lintegral_add_right' _ hm_sD.aemeasurable]
          congr 1 with ω
          exact stieltjesStopped_indicator_Ioc_prod_add (h.monotone_left) (h.isCadlag_left)
            (h.zero_left) T hst F ω
        refine ⟨?_, ?_, ?_⟩
        · rw [hIA_eq]; exact (hm_tA.sub hm_sA).aemeasurable
        · rw [hID_eq]; exact (hm_tD.sub hm_sD).aemeasurable
        · rw [ENNReal.eq_sub_of_add_eq hint_sA_lt.ne hsumA,
            ENNReal.eq_sub_of_add_eq hint_sD_lt.ne hsumD,
            h.lintegral_stopped_eq hσt, h.lintegral_stopped_eq hσs]
      · have hemp : Set.Ioc s t ×ˢ F = ∅ := by
          rw [Set.Ioc_eq_empty (not_lt_of_ge hts), Set.empty_prod]
        have h0A : IA (Set.Ioc s t ×ˢ F) = 0 := funext fun ω ↦ by
          have hc : Function.curry ((Set.Ioc s t ×ˢ F).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) = 0 := by
            ext u ω'; simp [hemp]
          dsimp only [IA]; rw [hc]
          cases hTω : T ω with
          | coe u => rw [stieltjesStoppedENNReal_coe _ _ _ _ T hTω]; simp
          | top => rw [stieltjesStoppedENNReal_top _ _ _ _ T hTω]; simp
        have h0D : ID (Set.Ioc s t ×ˢ F) = 0 := funext fun ω ↦ by
          have hc : Function.curry ((Set.Ioc s t ×ˢ F).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) = 0 := by
            ext u ω'; simp [hemp]
          dsimp only [ID]; rw [hc]
          cases hTω : T ω with
          | coe u => rw [stieltjesStoppedENNReal_coe _ _ _ _ T hTω]; simp
          | top => rw [stieltjesStoppedENNReal_top _ _ _ _ T hTω]; simp
        rw [h0A, h0D]; exact ⟨aemeasurable_const, aemeasurable_const, rfl⟩
  · intro S hS_meas ih
    have hcomp_eq : Sᶜ = Set.univ \ S := Set.compl_eq_univ_sdiff S
    rw [hcomp_eq]
    have haeA : IA (Set.univ \ S) =ᵐ[P] fun ω ↦ IA Set.univ ω - IA S ω :=
      hae_finA.mono fun ω hω ↦ ENNReal.eq_sub_of_add_eq
        (ne_top_of_le_ne_top hω (hIA_le_sup S ω))
        (stieltjesStopped_indicator_diff_add (h.monotone_right) (h.isCadlag_right)
          hS_meas MeasurableSet.univ (Set.subset_univ S) T ω)
    have haeD : ID (Set.univ \ S) =ᵐ[P] fun ω ↦ ID Set.univ ω - ID S ω :=
      hae_finD.mono fun ω hω ↦ ENNReal.eq_sub_of_add_eq
        (ne_top_of_le_ne_top hω (hID_le_sup S ω))
        (stieltjesStopped_indicator_diff_add (h.monotone_left) (h.isCadlag_left)
          hS_meas MeasurableSet.univ (Set.subset_univ S) T ω)
    have hint_SA_lt : ∫⁻ ω, IA S ω ∂P < ⊤ :=
      (lintegral_mono (hIA_le_sup S)).trans_lt hfinA
    have hint_SD_lt : ∫⁻ ω, ID S ω ∂P < ⊤ :=
      (lintegral_mono (hID_le_sup S)).trans_lt hfin
    have hsumA : ∫⁻ ω, IA (Set.univ \ S) ω ∂P + ∫⁻ ω, IA S ω ∂P = ∫⁻ ω, IA Set.univ ω ∂P := by
      rw [← lintegral_add_right' _ ih.1]
      congr 1 with ω
      exact stieltjesStopped_indicator_diff_add (h.monotone_right) (h.isCadlag_right)
        hS_meas MeasurableSet.univ (Set.subset_univ S) T ω
    have hsumD : ∫⁻ ω, ID (Set.univ \ S) ω ∂P + ∫⁻ ω, ID S ω ∂P = ∫⁻ ω, ID Set.univ ω ∂P := by
      rw [← lintegral_add_right' _ ih.2.1]
      congr 1 with ω
      exact stieltjesStopped_indicator_diff_add (h.monotone_left) (h.isCadlag_left)
        hS_meas MeasurableSet.univ (Set.subset_univ S) T ω
    refine ⟨(huniv.1.sub ih.1).congr haeA.symm, (huniv.2.1.sub ih.2.1).congr haeD.symm, ?_⟩
    rw [ENNReal.eq_sub_of_add_eq hint_SA_lt.ne hsumA,
      ENNReal.eq_sub_of_add_eq hint_SD_lt.ne hsumD,
      huniv.2.2, ih.2.2]
  · intro f hdisj hf ih
    have hptA : IA (⋃ n, f n) = fun ω ↦ ∑' n, IA (f n) ω :=
      funext (stieltjesStopped_indicator_iUnion (h.monotone_right) (h.isCadlag_right) hdisj hf T)
    have hptD : ID (⋃ n, f n) = fun ω ↦ ∑' n, ID (f n) ω :=
      funext (stieltjesStopped_indicator_iUnion (h.monotone_left) (h.isCadlag_left) hdisj hf T)
    rw [hptA, hptD]
    refine ⟨AEMeasurable.tsum fun n ↦ (ih n).1,
      AEMeasurable.tsum fun n ↦ (ih n).2.1, ?_⟩
    rw [lintegral_tsum fun n ↦ (ih n).1, lintegral_tsum fun n ↦ (ih n).2.1]
    exact tsum_congr fun n ↦ (ih n).2.2

private lemma measurable_prod_mk_left (ℱ : Filtration ℝ≥0 mΩ) (ω : Ω) :
    @Measurable ℝ≥0 (ℝ≥0 × Ω) inferInstance ℱ.predictable (fun u ↦ (u, ω)) := by
  rw [Filtration.predictable_eq_generateFrom_elementarySets]
  refine measurable_generateFrom fun S hS ↦ ?_
  rcases ℱ.mem_elementarySets_iff.mp hS with ⟨F, _, rfl⟩ | ⟨s, t, F, _, rfl⟩
  · by_cases hω : ω ∈ F
    · convert measurableSet_singleton (⊥ : ℝ≥0); ext u; simp [hω]
    · convert MeasurableSet.empty; ext u; simp [hω]
  · by_cases hω : ω ∈ F
    · convert measurableSet_Ioc (a := s) (b := t); ext u; simp [hω]
    · convert MeasurableSet.empty; ext u; simp [hω]

private lemma stieltjesStopped_piecewise_const
    {X : ℝ≥0 → Ω → ℝ} (hmonoX : ∀ ω, Monotone (fun t ↦ X t ω))
    (hcadX : ∀ ω, IsCadlag (fun t ↦ X t ω)) (T : Ω → WithTop ℝ≥0) (c : ℝ≥0∞)
    {E : Set (ℝ≥0 × Ω)} (hE : MeasurableSet[ℱ.predictable] E) :
    stieltjesStoppedENNReal (Function.curry (@SimpleFunc.piecewise (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable E hE
        (@SimpleFunc.const (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable c)
        (@SimpleFunc.const (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable 0)))
      X hmonoX hcadX T =
      fun ω ↦ c * stieltjesStoppedENNReal (Function.curry (E.indicator 1))
        X hmonoX hcadX T ω := by
  ext ω
  have hcur (u : ℝ≥0) : Function.curry (@SimpleFunc.piecewise (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable E hE
      (@SimpleFunc.const (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable c)
      (@SimpleFunc.const (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable 0)) u ω =
      c * Function.curry (E.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) u ω := by
    simp only [Function.curry_apply, SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
    by_cases hmem : (u, ω) ∈ E <;> simp [hmem]
  have hm_ind : Measurable (fun u : ℝ≥0 ↦ Function.curry (E.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) u ω) :=
    (measurable_const.indicator (ℱ.predictable_le_prod _ hE)).comp
      (measurable_id.prodMk measurable_const)
  have hmul (μ : Measure ℝ≥0) :
      ∫⁻ u, c * Function.curry (E.indicator 1) u ω ∂μ =
        c * ∫⁻ u, Function.curry (E.indicator 1) u ω ∂μ := by
    by_cases hc : c = ⊤
    · subst hc
      have h1 : (fun u ↦ (⊤ : ℝ≥0∞) * Function.curry (E.indicator 1) u ω) =
          fun u ↦ ∑' _ : ℕ, Function.curry (E.indicator 1) u ω := funext fun u ↦ by
        by_cases hu : Function.curry (E.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) u ω = 0
        · rw [hu, mul_zero]; exact (tsum_zero (α := ℝ≥0∞) (β := ℕ)).symm
        · rw [ENNReal.top_mul hu, ENNReal.tsum_const_eq_top_of_ne_zero hu]
      rw [h1, lintegral_tsum (fun _ ↦ hm_ind.aemeasurable)]
      by_cases hI : ∫⁻ u, Function.curry (E.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞)) u ω ∂μ = 0
      · rw [hI, mul_zero]; exact tsum_zero
      · rw [ENNReal.top_mul hI, ENNReal.tsum_const_eq_top_of_ne_zero hI]
    · exact lintegral_const_mul' c _ hc
  cases hTω : T ω with
  | coe t => simp_rw [stieltjesStoppedENNReal_coe _ _ _ _ T hTω, hcur]; exact hmul _
  | top => simp_rw [stieltjesStoppedENNReal_top _ _ _ _ T hTω, hcur]; exact hmul _

private lemma lintegral_stieltjesStopped_eq_of_lt_top
    (h : IsDualPrevisibleProjection ℱ P D A) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T)
    (hfin : ∫⁻ ω, stoppedSupENNReal D T ω ∂P < ⊤)
    {H : ℝ≥0 → Ω → ℝ≥0∞} (hH : Measurable[ℱ.predictable] (Function.uncurry H)) :
    ∫⁻ ω, stieltjesStoppedENNReal H A (h.monotone_right) (h.isCadlag_right) T ω ∂P =
      ∫⁻ ω, stieltjesStoppedENNReal H D (h.monotone_left) (h.isCadlag_left) T ω ∂P := by
  have hsimple (s : @SimpleFunc (ℝ≥0 × Ω) ℱ.predictable ℝ≥0∞) :
      AEMeasurable (stieltjesStoppedENNReal (Function.curry s) A
        (h.monotone_right) (h.isCadlag_right) T) P ∧
      AEMeasurable (stieltjesStoppedENNReal (Function.curry s) D
        (h.monotone_left) (h.isCadlag_left) T) P ∧
      ∫⁻ ω, stieltjesStoppedENNReal (Function.curry s) A
        (h.monotone_right) (h.isCadlag_right) T ω ∂P =
      ∫⁻ ω, stieltjesStoppedENNReal (Function.curry s) D
        (h.monotone_left) (h.isCadlag_left) T ω ∂P := by
    refine @SimpleFunc.induction (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable inferInstance
      (fun f ↦ AEMeasurable (stieltjesStoppedENNReal (Function.curry f) A
          (h.monotone_right) (h.isCadlag_right) T) P ∧
        AEMeasurable (stieltjesStoppedENNReal (Function.curry f) D
          (h.monotone_left) (h.isCadlag_left) T) P ∧
        ∫⁻ ω, stieltjesStoppedENNReal (Function.curry f) A
          (h.monotone_right) (h.isCadlag_right) T ω ∂P =
        ∫⁻ ω, stieltjesStoppedENNReal (Function.curry f) D
          (h.monotone_left) (h.isCadlag_left) T ω ∂P) ?_ ?_ s
    · intro c E hE
      obtain ⟨hmA, hmD, heq⟩ := lintegral_stieltjesStopped_indicator_eq_of_lt_top h hT hfin hE
      rw [stieltjesStopped_piecewise_const (h.monotone_right) (h.isCadlag_right) T c hE,
        stieltjesStopped_piecewise_const (h.monotone_left) (h.isCadlag_left) T c hE]
      refine ⟨hmA.const_mul c, hmD.const_mul c, ?_⟩
      by_cases hc : c = ⊤
      · subst hc
        have hpt (f : Ω → ℝ≥0∞) : (fun ω ↦ (⊤ : ℝ≥0∞) * f ω) =
            fun ω ↦ ∑' _ : ℕ, f ω := funext fun ω ↦ by
          by_cases hf0 : f ω = 0
          · rw [hf0, mul_zero]; exact (tsum_zero (α := ℝ≥0∞) (β := ℕ)).symm
          · rw [ENNReal.top_mul hf0, ENNReal.tsum_const_eq_top_of_ne_zero hf0]
        rw [hpt _, hpt _, lintegral_tsum (fun _ ↦ hmA), lintegral_tsum (fun _ ↦ hmD), heq]
      · rw [lintegral_const_mul' c _ hc, lintegral_const_mul' c _ hc, heq]
    · intro f g _ ihf ihg
      have hadd {X : ℝ≥0 → Ω → ℝ} (hmonoX : ∀ ω, Monotone (fun r ↦ X r ω))
          (hcadX : ∀ ω, IsCadlag (fun r ↦ X r ω)) :
          stieltjesStoppedENNReal (Function.curry (⇑(f + g))) X hmonoX hcadX T =
            fun ω ↦ stieltjesStoppedENNReal (Function.curry f) X hmonoX hcadX T ω +
              stieltjesStoppedENNReal (Function.curry g) X hmonoX hcadX T ω := by
        ext ω
        have hm_f : Measurable (fun u : ℝ≥0 ↦ Function.curry (⇑f) u ω) :=
          (@SimpleFunc.measurable (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable _ f).comp
            (measurable_prod_mk_left ℱ ω)
        cases hTnω : T ω with
        | coe t =>
          simp_rw [stieltjesStoppedENNReal_coe _ _ _ _ T hTnω, FunLike.coe_add,
            Function.curry_apply, Pi.add_apply]
          exact lintegral_add_left' hm_f.aemeasurable _
        | top =>
          simp_rw [stieltjesStoppedENNReal_top _ _ _ _ T hTnω, FunLike.coe_add,
            Function.curry_apply, Pi.add_apply]
          exact lintegral_add_left' hm_f.aemeasurable _
      rw [hadd (h.monotone_right) (h.isCadlag_right), hadd (h.monotone_left) (h.isCadlag_left)]
      refine ⟨ihf.1.add ihg.1, ihf.2.1.add ihg.2.1, ?_⟩
      rw [lintegral_add_left' ihf.1, lintegral_add_left' ihf.2.1, ihf.2.2, ihg.2.2]
  let seq := @SimpleFunc.eapprox (ℝ≥0 × Ω) ℱ.predictable (Function.uncurry H)
  have hsup_pt {X : ℝ≥0 → Ω → ℝ} (hmonoX : ∀ ω, Monotone (fun r ↦ X r ω))
      (hcadX : ∀ ω, IsCadlag (fun r ↦ X r ω)) (ω : Ω) :
      stieltjesStoppedENNReal H X hmonoX hcadX T ω =
        ⨆ n : ℕ, stieltjesStoppedENNReal (Function.curry (seq n)) X hmonoX hcadX T ω := by
    have hcur_sup (u : ℝ≥0) : H u ω = ⨆ n : ℕ, Function.curry (seq n) u ω :=
      (@SimpleFunc.iSup_eapprox_apply (ℝ≥0 × Ω) ℱ.predictable (Function.uncurry H) hH (u, ω)).symm
    have hmeas_seq (n : ℕ) : Measurable (fun u : ℝ≥0 ↦ Function.curry (seq n) u ω) :=
      (@SimpleFunc.measurable (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable _ (seq n)).comp
        (measurable_prod_mk_left ℱ ω)
    cases hTω : T ω with
    | coe t =>
      simp_rw [stieltjesStoppedENNReal_coe _ _ _ _ T hTω, hcur_sup]
      exact lintegral_iSup' (fun n ↦ (hmeas_seq n).aemeasurable)
        (ae_of_all _ fun u m n hmn ↦
          (@SimpleFunc.monotone_eapprox (ℝ≥0 × Ω) ℱ.predictable (Function.uncurry H) m n hmn)
            (u, ω))
    | top =>
      simp_rw [stieltjesStoppedENNReal_top _ _ _ _ T hTω, hcur_sup]
      exact lintegral_iSup' (fun n ↦ (hmeas_seq n).aemeasurable)
        (ae_of_all _ fun u m n hmn ↦
          (@SimpleFunc.monotone_eapprox (ℝ≥0 × Ω) ℱ.predictable (Function.uncurry H) m n hmn)
            (u, ω))
  have hmon_outer {X : ℝ≥0 → Ω → ℝ} (hmonoX : ∀ ω, Monotone (fun r ↦ X r ω))
      (hcadX : ∀ ω, IsCadlag (fun r ↦ X r ω)) :
      Monotone (fun n : ℕ ↦ stieltjesStoppedENNReal (Function.curry (seq n)) X hmonoX hcadX T) := by
    intro m n hmn ω
    cases hTω : T ω with
    | coe t =>
      simp_rw [stieltjesStoppedENNReal_coe _ _ _ _ T hTω]
      exact lintegral_mono fun u ↦
        (@SimpleFunc.monotone_eapprox (ℝ≥0 × Ω) ℱ.predictable (Function.uncurry H) m n hmn) (u, ω)
    | top =>
      simp_rw [stieltjesStoppedENNReal_top _ _ _ _ T hTω]
      exact lintegral_mono fun u ↦
        (@SimpleFunc.monotone_eapprox (ℝ≥0 × Ω) ℱ.predictable (Function.uncurry H) m n hmn) (u, ω)
  have heqA_fun : stieltjesStoppedENNReal H A (h.monotone_right) (h.isCadlag_right) T =
      fun ω ↦ ⨆ n : ℕ, stieltjesStoppedENNReal (Function.curry (seq n)) A
        (h.monotone_right) (h.isCadlag_right) T ω :=
    funext (hsup_pt (h.monotone_right) (h.isCadlag_right))
  have heqD_fun : stieltjesStoppedENNReal H D (h.monotone_left) (h.isCadlag_left) T =
      fun ω ↦ ⨆ n : ℕ, stieltjesStoppedENNReal (Function.curry (seq n)) D
        (h.monotone_left) (h.isCadlag_left) T ω :=
    funext (hsup_pt (h.monotone_left) (h.isCadlag_left))
  rw [heqA_fun, heqD_fun,
    lintegral_iSup' (fun n ↦ (hsimple (seq n)).1)
      (ae_of_all _ fun ω m n hmn ↦ hmon_outer (h.monotone_right) (h.isCadlag_right) hmn ω),
    lintegral_iSup' (fun n ↦ (hsimple (seq n)).2.1)
      (ae_of_all _ fun ω m n hmn ↦ hmon_outer (h.monotone_left) (h.isCadlag_left) hmn ω)]
  exact iSup_congr fun n ↦ (hsimple (seq n)).2.2

/-- **Predictable Stieltjes projection identity**: for any `IsDualPrevisibleProjection ℱ P D A`,
any `ℱ.predictable`-measurable nonnegative process `H : ℝ≥0 → Ω → ℝ≥0∞`, and any `ℱ`-stopping
time `T`,
`∫⁻ ω, stieltjesStoppedENNReal H A _ _ T ω ∂P = ∫⁻ ω, stieltjesStoppedENNReal H D _ _ T ω ∂P`. -/
theorem lintegral_stieltjesStopped_eq (h : IsDualPrevisibleProjection ℱ P D A)
    {H : ℝ≥0 → Ω → ℝ≥0∞} (hH : Measurable[ℱ.predictable] (Function.uncurry H))
    {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T) :
    ∫⁻ ω, stieltjesStoppedENNReal H A (h.monotone_right) (h.isCadlag_right) T ω ∂P =
      ∫⁻ ω, stieltjesStoppedENNReal H D (h.monotone_left) (h.isCadlag_left) T ω ∂P := by
  obtain ⟨τ, hτ_st, hτ_mono, hτ_tend, hτ_int⟩ := h.2.2.2.2.2.2.2.2.1
  let Tn (n : ℕ) : Ω → WithTop ℝ≥0 := fun ω ↦ min (T ω) (τ n ω)
  have hTn_st (n : ℕ) : IsStoppingTime ℱ (Tn n) := hT.min (hτ_st n)
  have hTn_fin (n : ℕ) : ∫⁻ ω, stoppedSupENNReal D (Tn n) ω ∂P < ⊤ :=
    (lintegral_mono fun ω ↦ stoppedSupENNReal_mono (h.monotone_left)
      (fun _ ↦ min_le_right _ _) ω).trans_lt (hτ_int n)
  have hTn_tend {X : ℝ≥0 → Ω → ℝ} (hmonoX : ∀ ω, Monotone (fun t ↦ X t ω))
      (hcadX : ∀ ω, IsCadlag (fun t ↦ X t ω)) (ω : Ω) :
      Tendsto (fun n ↦ stieltjesStoppedENNReal H X hmonoX hcadX (Tn n) ω)
        atTop (𝓝 (stieltjesStoppedENNReal H X hmonoX hcadX T ω)) := by
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · cases hTω : T ω with
      | coe t =>
        rw [stieltjesStoppedENNReal_coe _ _ _ _ T hTω] at hc
        obtain ⟨N, hN⟩ := eventually_atTop.1
          ((tendsto_order.1 (hτ_tend ω)).1 (t : WithTop ℝ≥0) (WithTop.coe_lt_top t))
        refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
        have hmin : Tn n ω = (t : WithTop ℝ≥0) := by
          dsimp [Tn]; rw [hTω]; exact min_eq_left (hN n hn).le
        rwa [stieltjesStoppedENNReal_coe _ _ _ _ (Tn n) hmin]
      | top =>
        rw [stieltjesStoppedENNReal_top _ _ _ _ T hTω] at hc
        obtain ⟨N₀, hN₀⟩ := (lt_iSup_iff.1 (by
          have ht := tendsto_stieltjesStoppedENNReal_min_nat H X hmonoX hcadX T ω
          rw [stieltjesStoppedENNReal_top _ _ _ _ T hTω] at ht
          have hmon : Monotone (fun k : ℕ ↦ stieltjesStoppedENNReal H X hmonoX hcadX
              (fun ω' ↦ min (T ω') (k : ℝ≥0)) ω) := fun i j hij ↦
            stieltjesStoppedENNReal_mono H X hmonoX hcadX
              (fun _ ↦ min_le_min_left _ (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hij))) ω
          rwa [← iSup_eq_of_tendsto hmon ht] at hc))
        dsimp only at hN₀
        obtain ⟨N, hN⟩ := eventually_atTop.1
          ((tendsto_order.1 (hτ_tend ω)).1 ((N₀ : ℝ≥0) : WithTop ℝ≥0)
            (WithTop.coe_lt_top (N₀ : ℝ≥0)))
        refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
        have hle1 : min (T ω) ((N₀ : ℝ≥0) : WithTop ℝ≥0) ≤ Tn n ω := by
          dsimp [Tn]; rw [hTω, min_top_left, min_top_left]; exact (hN n hn).le
        let Tpt : Ω → WithTop ℝ≥0 :=
          fun ω' ↦ by classical exact if ω' = ω then min (T ω) ((N₀ : ℝ≥0) : WithTop ℝ≥0) else ⊥
        have hpt_eq : stieltjesStoppedENNReal H X hmonoX hcadX
            (fun ω' ↦ min (T ω') ((N₀ : ℝ≥0) : WithTop ℝ≥0)) ω =
            stieltjesStoppedENNReal H X hmonoX hcadX Tpt ω := by
          have hv : Tpt ω = min (T ω) ((N₀ : ℝ≥0) : WithTop ℝ≥0) := by
            classical simp [Tpt]
          cases hmin : min (T ω) ((N₀ : ℝ≥0) : WithTop ℝ≥0) with
          | coe u =>
            rw [stieltjesStoppedENNReal_coe _ _ _ _
                (fun ω' ↦ min (T ω') ((N₀ : ℝ≥0) : WithTop ℝ≥0)) hmin,
              stieltjesStoppedENNReal_coe _ _ _ _ Tpt (hv.trans hmin)]
          | top =>
            rw [stieltjesStoppedENNReal_top _ _ _ _
                (fun ω' ↦ min (T ω') ((N₀ : ℝ≥0) : WithTop ℝ≥0)) hmin,
              stieltjesStoppedENNReal_top _ _ _ _ Tpt (hv.trans hmin)]
        rw [hpt_eq] at hN₀
        exact hN₀.trans_le (stieltjesStoppedENNReal_mono H X hmonoX hcadX
          (fun ω' ↦ by
            classical
            by_cases hω' : ω' = ω
            · rw [hω']; dsimp only [Tpt]; rw [ite_eq_left rfl]; exact hle1
            · dsimp only [Tpt]; rw [ite_eq_right hω']; exact bot_le) ω)
    · exact Eventually.of_forall fun n ↦
        (stieltjesStoppedENNReal_mono H X hmonoX hcadX (fun _ ↦ min_le_left _ _) ω).trans_lt hc
  have hTn_meas (n : ℕ) {X : ℝ≥0 → Ω → ℝ} (hmonoX : ∀ ω, Monotone (fun t ↦ X t ω))
      (hcadX : ∀ ω, IsCadlag (fun t ↦ X t ω))
      (hmE : ∀ E, MeasurableSet[ℱ.predictable] E →
        AEMeasurable (stieltjesStoppedENNReal (Function.curry (E.indicator 1))
          X hmonoX hcadX (Tn n)) P) :
      AEMeasurable (stieltjesStoppedENNReal H X hmonoX hcadX (Tn n)) P := by
    let seq := @SimpleFunc.eapprox (ℝ≥0 × Ω) ℱ.predictable (Function.uncurry H)
    have hseq_m (k : ℕ) : AEMeasurable
        (stieltjesStoppedENNReal (Function.curry (seq k)) X hmonoX hcadX (Tn n)) P := by
      refine @SimpleFunc.induction (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable inferInstance
        (fun f ↦ AEMeasurable (stieltjesStoppedENNReal (Function.curry f) X hmonoX hcadX (Tn n)) P)
        ?_ ?_ (seq k)
      · intro c E hE
        rw [stieltjesStopped_piecewise_const hmonoX hcadX (Tn n) c hE]
        exact (hmE E hE).const_mul c
      · intro f g _ ihf ihg
        have hadd : stieltjesStoppedENNReal (Function.curry (⇑(f + g))) X hmonoX hcadX (Tn n) =
            fun ω ↦ stieltjesStoppedENNReal (Function.curry f) X hmonoX hcadX (Tn n) ω +
              stieltjesStoppedENNReal (Function.curry g) X hmonoX hcadX (Tn n) ω := by
          ext ω
          have hm_f : Measurable (fun u : ℝ≥0 ↦ Function.curry (⇑f) u ω) :=
            (@SimpleFunc.measurable (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable _ f).comp
              (measurable_prod_mk_left ℱ ω)
          cases hTnω : Tn n ω with
          | coe t =>
            simp_rw [stieltjesStoppedENNReal_coe _ _ _ _ (Tn n) hTnω, FunLike.coe_add,
              Function.curry_apply, Pi.add_apply]
            exact lintegral_add_left' hm_f.aemeasurable _
          | top =>
            simp_rw [stieltjesStoppedENNReal_top _ _ _ _ (Tn n) hTnω, FunLike.coe_add,
              Function.curry_apply, Pi.add_apply]
            exact lintegral_add_left' hm_f.aemeasurable _
        rw [hadd]; exact ihf.add ihg
    have heq_sup : stieltjesStoppedENNReal H X hmonoX hcadX (Tn n) = fun ω ↦
        ⨆ k : ℕ, stieltjesStoppedENNReal (Function.curry (seq k)) X hmonoX hcadX (Tn n) ω := by
      ext ω
      have hcur_sup (u : ℝ≥0) : H u ω = ⨆ k : ℕ, Function.curry (seq k) u ω :=
        (@SimpleFunc.iSup_eapprox_apply (ℝ≥0 × Ω) ℱ.predictable (Function.uncurry H) hH (u, ω)).symm
      have hmeas_seq (k : ℕ) : Measurable (fun u : ℝ≥0 ↦ Function.curry (seq k) u ω) :=
        (@SimpleFunc.measurable (ℝ≥0 × Ω) ℝ≥0∞ ℱ.predictable _ (seq k)).comp
          (measurable_prod_mk_left ℱ ω)
      have hmon_seq (u : ℝ≥0) {i j : ℕ} (hij : i ≤ j) :
          Function.curry (seq i) u ω ≤ Function.curry (seq j) u ω :=
        (@SimpleFunc.monotone_eapprox (ℝ≥0 × Ω) ℱ.predictable (Function.uncurry H) i j hij) (u, ω)
      cases hTnω : Tn n ω with
      | coe t =>
        simp_rw [stieltjesStoppedENNReal_coe _ _ _ _ (Tn n) hTnω, hcur_sup]
        exact lintegral_iSup' (fun k ↦ (hmeas_seq k).aemeasurable)
          (ae_of_all _ fun u _ _ hij ↦ hmon_seq u hij)
      | top =>
        simp_rw [stieltjesStoppedENNReal_top _ _ _ _ (Tn n) hTnω, hcur_sup]
        exact lintegral_iSup' (fun k ↦ (hmeas_seq k).aemeasurable)
          (ae_of_all _ fun u _ _ hij ↦ hmon_seq u hij)
    rw [heq_sup]; exact AEMeasurable.iSup hseq_m
  have htA := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ hTn_meas n (h.monotone_right) (h.isCadlag_right) fun E hE ↦
      (lintegral_stieltjesStopped_indicator_eq_of_lt_top h (hTn_st n) (hTn_fin n) hE).1)
    (ae_of_all _ fun ω i j hij ↦ stieltjesStoppedENNReal_mono H A
      (h.monotone_right) (h.isCadlag_right) (fun ω' ↦ min_le_min_left _ (hτ_mono hij ω')) ω)
    (ae_of_all _ (hTn_tend (h.monotone_right) (h.isCadlag_right)))
  have htD := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ hTn_meas n (h.monotone_left) (h.isCadlag_left) fun E hE ↦
      (lintegral_stieltjesStopped_indicator_eq_of_lt_top h (hTn_st n) (hTn_fin n) hE).2.1)
    (ae_of_all _ fun ω i j hij ↦ stieltjesStoppedENNReal_mono H D
      (h.monotone_left) (h.isCadlag_left) (fun ω' ↦ min_le_min_left _ (hτ_mono hij ω')) ω)
    (ae_of_all _ (hTn_tend (h.monotone_left) (h.isCadlag_left)))
  have heq_n (n : ℕ) :
      ∫⁻ ω, stieltjesStoppedENNReal H A (h.monotone_right) (h.isCadlag_right) (Tn n) ω ∂P =
        ∫⁻ ω, stieltjesStoppedENNReal H D (h.monotone_left) (h.isCadlag_left) (Tn n) ω ∂P :=
    h.lintegral_stieltjesStopped_eq_of_lt_top (hTn_st n) (hTn_fin n) hH
  simp_rw [heq_n] at htA
  exact tendsto_nhds_unique htA htD

/-- **Continuous-time Lenglart–Lépingle–Pratelli $L^p$ compensator inequality**
(`Lenglart 1980, Theorem 4.1`): if `A` is the dual previsible projection of `D`, then for every
exponent `p ≥ 1` and every `ℱ`-stopping time `τ`,
`∫⁻ ω, stoppedSupENNReal A τ ω ^ p ∂P ≤
  ENNReal.ofReal (p ^ p) * ∫⁻ ω, stoppedSupENNReal D τ ω ^ p ∂P`. -/
theorem lintegral_rpow_le (h : IsDualPrevisibleProjection ℱ P D A)
    {p : ℝ} (hp : 1 ≤ p) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∫⁻ ω, stoppedSupENNReal A τ ω ^ p ∂P ≤
      ENNReal.ofReal (p ^ p) * ∫⁻ ω, stoppedSupENNReal D τ ω ^ p ∂P := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp [h.lintegral_stopped_eq hτ]
  have hp0 : 0 < p := zero_lt_one.trans hp_gt
  have hp1 : 0 < p - 1 := sub_pos.mpr hp_gt
  obtain ⟨τ_loc, hτ_loc_st, hτ_loc_mono, hτ_loc_tend, hτ_loc_int⟩ := h.2.2.2.2.2.2.2.2.1
  let σ (n : ℕ) : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (min (τ_loc n ω) (n : ℝ≥0))
  have hσ_st (n : ℕ) : IsStoppingTime ℱ (σ n) := hτ.min ((hτ_loc_st n).min_const (n : ℝ≥0))
  have hσ_le_τ (n : ℕ) : σ n ≤ τ := fun _ ↦ min_le_left _ _
  have hσ_fin_int (n : ℕ) : ∫⁻ ω, stoppedSupENNReal D (σ n) ω ∂P < ⊤ :=
    (lintegral_mono fun ω ↦ stoppedSupENNReal_mono (h.monotone_left)
      (fun ω' ↦ (min_le_right _ _).trans (min_le_left _ _)) ω).trans_lt (hτ_loc_int n)
  let AK (K : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := min (A t ω) (K : ℝ)
  have hAK_mono (K : ℕ) (ω : Ω) : Monotone (fun t ↦ AK K t ω) := fun s t hst ↦
    min_le_min_right _ (h.monotone_right ω hst)
  have hAK_cad (K : ℕ) (ω : Ω) : IsCadlag (fun t ↦ AK K t ω) :=
    (h.isCadlag_right ω).continuous_comp (continuous_id.min continuous_const)
  have hAK_zero (K : ℕ) (ω : Ω) : AK K 0 ω = 0 := by simp [AK, h.zero_right ω]
  have hAK_pred (K : ℕ) : IsStronglyPredictable ℱ (AK K) :=
    (continuous_id.min continuous_const).comp_stronglyMeasurable h.isStronglyPredictable_right
  have hAK_meas_le (K : ℕ) (ω : Ω) :
      (stieltjesOfCadlagMono (fun u ↦ AK K u ω) (hAK_mono K ω) (hAK_cad K ω)).measure ≤
        (stieltjesOfCadlagMono (fun u ↦ A u ω) (h.monotone_right ω)
          (h.isCadlag_right ω)).measure := by
    let fdiff (u : ℝ≥0) : ℝ := A u ω - AK K u ω
    have hfdiff_mono : Monotone fdiff := fun a b hab ↦ by
      dsimp [fdiff, AK]
      have hA_ab : A a ω ≤ A b ω := h.monotone_right ω hab
      rcases le_total (A a ω) (K : ℝ) with ha | ha <;>
        rcases le_total (A b ω) (K : ℝ) with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]; simp
      · rw [min_eq_left ha, min_eq_right hb]; linarith
      · rw [min_eq_right ha, min_eq_left hb]; linarith
      · rw [min_eq_right ha, min_eq_right hb]; linarith
    have hfdiff_cad : IsCadlag fdiff :=
      (h.isCadlag_right ω).continuous_comp₂ (hAK_cad K ω) continuous_sub
    let μ₁ := (stieltjesOfCadlagMono (fun u ↦ AK K u ω) (hAK_mono K ω) (hAK_cad K ω)).measure
    let μd := (stieltjesOfCadlagMono fdiff hfdiff_mono hfdiff_cad).measure
    let μ₂ :=
      (stieltjesOfCadlagMono (fun u ↦ A u ω) (h.monotone_right ω) (h.isCadlag_right ω)).measure
    have hmeas_Iic {g : ℝ≥0 → ℝ} (hm : Monotone g) (hc : IsCadlag g) (hg0 : g 0 = 0) (b : ℝ≥0) :
        (stieltjesOfCadlagMono g hm hc).measure (Set.Iic b) = ENNReal.ofReal (g b) := by
      have ht : Filter.Tendsto (stieltjesOfCadlagMono g hm hc) Filter.atBot (𝓝 (g 0)) := by
        rw [OrderBot.atBot_eq]
        exact (tendsto_pure_nhds (stieltjesOfCadlagMono g hm hc) 0).mono_right
          (by rw [stieltjesOfCadlagMono_apply])
      rw [StieltjesFunction.measure_Iic _ ht b, stieltjesOfCadlagMono_apply, hg0, sub_zero]
    have hsum_eq : μ₁ + μd = μ₂ := by
      refine Measure.ext fun S hS ↦ ?_
      have hcov : S = ⋃ n : ℕ, S ∩ Set.Iic (n : ℝ≥0) := by
        ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
        refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
        obtain ⟨N, hN⟩ := exists_nat_ge x; exact ⟨N, hx, hN⟩
      have hmon_S : Monotone (fun n : ℕ ↦ S ∩ Set.Iic (n : ℝ≥0)) := fun i j hij ↦
        Set.inter_subset_inter_right S (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hij))
      rw [hcov, hmon_S.measure_iUnion, hmon_S.measure_iUnion]
      refine iSup_congr fun N ↦ ?_
      have hfinN : Fact (μ₂ (Set.Iic (N : ℝ≥0)) < ⊤) := ⟨by
        dsimp only [μ₂]
        rw [hmeas_Iic (h.monotone_right ω) (h.isCadlag_right ω) (h.zero_right ω)]
        exact ENNReal.ofReal_lt_top⟩
      have hrest :
          (μ₁ + μd).restrict (Set.Iic (N : ℝ≥0)) = μ₂.restrict (Set.Iic (N : ℝ≥0)) := by
        refine (Measure.ext_of_Iic (μ₂.restrict (Set.Iic (N : ℝ≥0)))
          ((μ₁ + μd).restrict (Set.Iic (N : ℝ≥0))) fun b ↦ ?_).symm
        rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
          Set.Iic_inter_Iic]
        simp only [FunLike.coe_add, Pi.add_apply, μ₁, μd, μ₂]
        have hfdiff0 : fdiff 0 = 0 := by simp [fdiff, hAK_zero K ω, h.zero_right ω]
        rw [hmeas_Iic (hAK_mono K ω) (hAK_cad K ω) (hAK_zero K ω),
          hmeas_Iic hfdiff_mono hfdiff_cad hfdiff0,
          hmeas_Iic (h.monotone_right ω) (h.isCadlag_right ω) (h.zero_right ω),
          ← ENNReal.ofReal_add (hAK_zero K ω ▸ hAK_mono K ω bot_le)
            (hfdiff0 ▸ hfdiff_mono bot_le)]
        congr 1; dsimp [fdiff]; ring
      simpa only [Measure.restrict_apply hS] using DFunLike.congr_fun hrest S
    calc μ₁ ≤ μ₁ + μd := Measure.le_add_right le_rfl
      _ = μ₂ := hsum_eq
  have hstep_Kn (K n : ℕ) :
      ∫⁻ ω, stoppedSupENNReal (AK K) (σ n) ω ^ p ∂P ≤
        ENNReal.ofReal (p ^ p) * ∫⁻ ω, stoppedSupENNReal D (σ n) ω ^ p ∂P := by
    let H (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (p * AK K s ω ^ (p - 1))
    have hH_pred : Measurable[ℱ.predictable] (Function.uncurry H) :=
      ((measurable_const.mul ((hAK_pred K).measurable.pow_const (p - 1))).ennreal_ofReal)
    have hpt1 (ω : Ω) :
        stoppedSupENNReal (AK K) (σ n) ω ^ p ≤
          stieltjesStoppedENNReal H A (h.monotone_right) (h.isCadlag_right) (σ n) ω := by
      have hle_n : σ n ω ≤ (n : WithTop ℝ≥0) := (min_le_right _ _).trans (min_le_right _ _)
      cases hσω : σ n ω with
      | top => rw [hσω] at hle_n; exact absurd hle_n (WithTop.coe_lt_top _).not_ge
      | coe t =>
        have hAK0 : 0 ≤ AK K t ω := (hAK_zero K ω) ▸ hAK_mono K ω bot_le
        rw [stoppedSupENNReal_coe (AK K) (σ n) hσω, stieltjesStoppedENNReal_coe _ _ _ _ (σ n) hσω,
          ENNReal.ofReal_rpow_of_nonneg hAK0 hp0.le]
        have hst_bound := stieltjes_rpow_le_lintegral_rpow_sub_one
          (stieltjesOfCadlagMono (fun u ↦ AK K u ω) (hAK_mono K ω) (hAK_cad K ω))
          (by rw [stieltjesOfCadlagMono_apply]; exact hAK_zero K ω) hp t
        simp_rw [stieltjesOfCadlagMono_apply] at hst_bound
        exact hst_bound.trans (lintegral_mono' (Measure.restrict_mono Set.Subset.rfl
          (hAK_meas_le K ω)) le_rfl)
    have hpt2 (ω : Ω) :
        stieltjesStoppedENNReal H D (h.monotone_left) (h.isCadlag_left) (σ n) ω ≤
          ENNReal.ofReal p *
            (stoppedSupENNReal (AK K) (σ n) ω ^ (p - 1) * stoppedSupENNReal D (σ n) ω) := by
      have hle_n : σ n ω ≤ (n : WithTop ℝ≥0) := (min_le_right _ _).trans (min_le_right _ _)
      cases hσω : σ n ω with
      | top => rw [hσω] at hle_n; exact absurd hle_n (WithTop.coe_lt_top _).not_ge
      | coe t =>
        have hAK0 : 0 ≤ AK K t ω := (hAK_zero K ω) ▸ hAK_mono K ω bot_le
        rw [stieltjesStoppedENNReal_coe _ _ _ _ (σ n) hσω, stoppedSupENNReal_coe (AK K) (σ n) hσω,
          stoppedSupENNReal_coe D (σ n) hσω, ENNReal.ofReal_rpow_of_nonneg hAK0 hp1.le,
          ← mul_assoc, ← ENNReal.ofReal_mul hp0.le]
        have hdom : ∀ s ∈ Set.Ioc 0 t, H s ω ≤ ENNReal.ofReal (p * AK K t ω ^ (p - 1)) :=
          fun s hs ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ((hAK_zero K ω) ▸ hAK_mono K ω bot_le) (hAK_mono K ω hs.2) hp1.le)
            hp0.le)
        let μD :=
          (stieltjesOfCadlagMono (fun u ↦ D u ω) (h.monotone_left ω) (h.isCadlag_left ω)).measure
        calc ∫⁻ s in Set.Ioc 0 t, H s ω ∂μD
            ≤ ∫⁻ _ in Set.Ioc 0 t, ENNReal.ofReal (p * AK K t ω ^ (p - 1)) ∂μD :=
              setLIntegral_mono' measurableSet_Ioc hdom
          _ = ENNReal.ofReal (p * AK K t ω ^ (p - 1)) * ENNReal.ofReal (D t ω) := by
              rw [setLIntegral_const, stieltjesOfCadlagMono_measure_Ioc, h.zero_left ω, sub_zero]
    have hchain :
        ∫⁻ ω, stoppedSupENNReal (AK K) (σ n) ω ^ p ∂P ≤
          ENNReal.ofReal p *
            ∫⁻ ω, stoppedSupENNReal (AK K) (σ n) ω ^ (p - 1) * stoppedSupENNReal D (σ n) ω ∂P := by
      calc ∫⁻ ω, stoppedSupENNReal (AK K) (σ n) ω ^ p ∂P
          ≤ ∫⁻ ω, stieltjesStoppedENNReal H A (h.monotone_right) (h.isCadlag_right) (σ n) ω ∂P :=
            lintegral_mono hpt1
        _ = ∫⁻ ω, stieltjesStoppedENNReal H D (h.monotone_left) (h.isCadlag_left) (σ n) ω ∂P :=
            h.lintegral_stieltjesStopped_eq hH_pred (hσ_st n)
        _ ≤ ∫⁻ ω, ENNReal.ofReal p *
              (stoppedSupENNReal (AK K) (σ n) ω ^ (p - 1) * stoppedSupENNReal D (σ n) ω) ∂P :=
            lintegral_mono hpt2
        _ = ENNReal.ofReal p *
              ∫⁻ ω, stoppedSupENNReal (AK K) (σ n) ω ^ (p - 1) * stoppedSupENNReal D (σ n) ω ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hf_meas : AEMeasurable (stoppedSupENNReal (AK K) (σ n)) P :=
      (measurable_stoppedSupENNReal (hAK_pred K).stronglyAdapted (hAK_mono K)
        (fun ω ↦ (hAK_cad K ω).isRightContinuous) (hσ_st n)).aemeasurable
    have hg_meas : AEMeasurable (stoppedSupENNReal D (σ n)) P :=
      (measurable_stoppedSupENNReal (h.stronglyAdapted_left) (h.monotone_left)
        (fun ω ↦ (h.isCadlag_left ω).isRightContinuous) (hσ_st n)).aemeasurable
    let q' : ℝ := p / (p - 1)
    have hconj : p.HolderConjugate q' :=
      Real.holderConjugate_iff.mpr ⟨hp_gt, by dsimp [q']; field_simp; ring⟩
    have hholder :
        ∫⁻ ω, stoppedSupENNReal (AK K) (σ n) ω ^ (p - 1) * stoppedSupENNReal D (σ n) ω ∂P ≤
          (∫⁻ ω, stoppedSupENNReal (AK K) (σ n) ω ^ p ∂P) ^ (1 / q') *
            (∫⁻ ω, stoppedSupENNReal D (σ n) ω ^ p ∂P) ^ (1 / p) := by
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj.symm
        (hf_meas.pow_const (p - 1)) hg_meas
      have hpow : ∀ ω, (stoppedSupENNReal (AK K) (σ n) ω ^ (p - 1)) ^ q' =
          stoppedSupENNReal (AK K) (σ n) ω ^ p := fun ω ↦ by
        rw [← ENNReal.rpow_mul]; congr 1; dsimp [q']; field_simp
      simp_rw [hpow] at hh; exact hh
    let I : ℝ≥0∞ := ∫⁻ ω, stoppedSupENNReal (AK K) (σ n) ω ^ p ∂P
    let J : ℝ≥0∞ := ∫⁻ ω, stoppedSupENNReal D (σ n) ω ^ p ∂P
    have hI_lt_top : I < ⊤ := by
      have hle_K : ∀ ω, stoppedSupENNReal (AK K) (σ n) ω ^ p ≤
          ENNReal.ofReal ((K : ℝ) ^ (p - 1)) * stoppedSupENNReal A (σ n) ω := fun ω ↦ by
        have hle_n : σ n ω ≤ (n : WithTop ℝ≥0) := (min_le_right _ _).trans (min_le_right _ _)
        cases hσω : σ n ω with
        | top => rw [hσω] at hle_n; exact absurd hle_n (WithTop.coe_lt_top _).not_ge
        | coe t =>
          have hAK_nn : 0 ≤ AK K t ω := (hAK_zero K ω) ▸ hAK_mono K ω bot_le
          rw [stoppedSupENNReal_coe (AK K) (σ n) hσω, stoppedSupENNReal_coe A (σ n) hσω,
            ENNReal.ofReal_rpow_of_nonneg hAK_nn hp0.le, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc AK K t ω ^ p = AK K t ω ^ (p - 1) * AK K t ω := by
                rw [← Real.rpow_add_one' hAK_nn (by linarith), sub_add_cancel]
            _ ≤ (K : ℝ) ^ (p - 1) * A t ω :=
                mul_le_mul (Real.rpow_le_rpow hAK_nn (min_le_right _ _) hp1.le)
                  (min_le_left _ _) hAK_nn (by positivity)
      calc I ≤ ∫⁻ ω, ENNReal.ofReal ((K : ℝ) ^ (p - 1)) * stoppedSupENNReal A (σ n) ω ∂P :=
            lintegral_mono hle_K
        _ = ENNReal.ofReal ((K : ℝ) ^ (p - 1)) * ∫⁻ ω, stoppedSupENNReal A (σ n) ω ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((K : ℝ) ^ (p - 1)) * ∫⁻ ω, stoppedSupENNReal D (σ n) ω ∂P := by
            rw [h.lintegral_stopped_eq (hσ_st n)]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hσ_fin_int n)
    rcases eq_or_ne I 0 with hI0 | hI_ne0
    · dsimp [I] at hI0; rw [hI0]; exact bot_le
    have hI_le : I ≤ ENNReal.ofReal p * (I ^ (1 / q') * J ^ (1 / p)) :=
      hchain.trans (mul_le_mul_right hholder _)
    have h1p_add : 1 / p + 1 / q' = 1 := by dsimp [q']; field_simp; ring
    have hI_split : I = I ^ (1 / p) * I ^ (1 / q') := by
      rw [← ENNReal.rpow_add _ _ hI_ne0 hI_lt_top.ne, h1p_add, ENNReal.rpow_one]
    have hIq_ne0 : I ^ (1 / q') ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI_ne0) hI_lt_top.ne).ne'
    have hIq_ne_top : I ^ (1 / q') ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_lt_top.ne
    have hdiv : I ^ (1 / p) ≤ ENNReal.ofReal p * J ^ (1 / p) := by
      refine (ENNReal.mul_le_mul_iff_left hIq_ne0 hIq_ne_top).mp ?_
      rw [← hI_split]
      calc I ≤ ENNReal.ofReal p * (I ^ (1 / q') * J ^ (1 / p)) := hI_le
        _ = ENNReal.ofReal p * J ^ (1 / p) * I ^ (1 / q') := by ring
    calc I = (I ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal p * J ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hdiv hp0.le
      _ = ENNReal.ofReal p ^ p * (J ^ (1 / p)) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ = ENNReal.ofReal (p ^ p) * J := by
          rw [← ENNReal.ofReal_rpow_of_nonneg hp0.le hp0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hstep_n (n : ℕ) :
      ∫⁻ ω, stoppedSupENNReal A (σ n) ω ^ p ∂P ≤
        ENNReal.ofReal (p ^ p) * ∫⁻ ω, stoppedSupENNReal D (σ n) ω ^ p ∂P := by
    have hmeas_K (K : ℕ) : AEMeasurable (fun ω ↦ stoppedSupENNReal (AK K) (σ n) ω ^ p) P :=
      ((measurable_stoppedSupENNReal (hAK_pred K).stronglyAdapted (hAK_mono K)
        (fun ω ↦ (hAK_cad K ω).isRightContinuous) (hσ_st n)).aemeasurable).pow_const p
    have hmon_K : Monotone (fun K : ℕ ↦ fun ω ↦ stoppedSupENNReal (AK K) (σ n) ω ^ p) :=
      fun K₁ K₂ hK ω ↦ ENNReal.rpow_le_rpow (by
        have hle_n : σ n ω ≤ (n : WithTop ℝ≥0) := (min_le_right _ _).trans (min_le_right _ _)
        cases hσω : σ n ω with
        | top => rw [hσω] at hle_n; exact absurd hle_n (WithTop.coe_lt_top _).not_ge
        | coe t =>
          rw [stoppedSupENNReal_coe (AK K₁) (σ n) hσω, stoppedSupENNReal_coe (AK K₂) (σ n) hσω]
          exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hK))) hp0.le
    have hsup_K : (fun ω ↦ stoppedSupENNReal A (σ n) ω ^ p) =
        fun ω ↦ ⨆ K : ℕ, stoppedSupENNReal (AK K) (σ n) ω ^ p := by
      ext ω
      have hle_n : σ n ω ≤ (n : WithTop ℝ≥0) := (min_le_right _ _).trans (min_le_right _ _)
      cases hσω : σ n ω with
      | top => rw [hσω] at hle_n; exact absurd hle_n (WithTop.coe_lt_top _).not_ge
      | coe t =>
        rw [stoppedSupENNReal_coe A (σ n) hσω]
        simp_rw [stoppedSupENNReal_coe (AK _) (σ n) hσω]
        obtain ⟨K₀, hK₀⟩ := exists_nat_ge (A t ω)
        refine le_antisymm ?_ (iSup_le fun K ↦ ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hp0.le)
        exact le_iSup_of_le K₀ (by simp [AK, min_eq_left hK₀])
    rw [hsup_K, lintegral_iSup' hmeas_K (ae_of_all _ fun ω K₁ K₂ hK ↦ hmon_K hK ω)]
    exact iSup_le fun K ↦ hstep_Kn K n
  have hmeas_n (n : ℕ) : AEMeasurable (fun ω ↦ stoppedSupENNReal A (σ n) ω ^ p) P :=
    ((measurable_stoppedSupENNReal (h.isStronglyPredictable_right.stronglyAdapted)
      (h.monotone_right) (fun ω ↦ (h.isCadlag_right ω).isRightContinuous)
      (hσ_st n)).aemeasurable).pow_const p
  have hmon_n : Monotone (fun n : ℕ ↦ fun ω ↦ stoppedSupENNReal A (σ n) ω ^ p) :=
    fun m n hmn ω ↦ ENNReal.rpow_le_rpow (stoppedSupENNReal_mono (h.monotone_right)
      (fun ω' ↦ min_le_min_left _ (min_le_min (hτ_loc_mono hmn ω')
        (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hmn)))) ω) hp0.le
  have htend_n (ω : Ω) :
      Tendsto (fun n : ℕ ↦ stoppedSupENNReal A (σ n) ω ^ p) atTop
        (𝓝 (stoppedSupENNReal A τ ω ^ p)) := by
    refine Filter.Tendsto.ennrpow_const _ ?_
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · obtain ⟨N₀, hN₀⟩ := (lt_iSup_iff.1 (by
        have ht := tendsto_stoppedSupENNReal_min_nat (h.monotone_right) τ ω
        have hmon :
            Monotone (fun k : ℕ ↦ stoppedSupENNReal A (fun ω' ↦ min (τ ω') (k : ℝ≥0)) ω) :=
          fun i j hij ↦ stoppedSupENNReal_mono (h.monotone_right)
            (fun _ ↦ min_le_min_left _ (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hij))) ω
        rwa [← iSup_eq_of_tendsto hmon ht] at hc))
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        ((tendsto_order.1 (hτ_loc_tend ω)).1 ((N₀ : ℝ≥0) : WithTop ℝ≥0)
          (WithTop.coe_lt_top (N₀ : ℝ≥0)))
      refine eventually_atTop.2 ⟨max N₀ N₁, fun n hn ↦ ?_⟩
      have hle_min : min (τ ω) ((N₀ : ℝ≥0) : WithTop ℝ≥0) ≤ σ n ω := by
        dsimp [σ]
        refine le_min (min_le_left _ _) (le_min ?_ ?_)
        · exact (min_le_right _ _).trans (hN₁ n ((le_max_right N₀ N₁).trans hn)).le
        · exact (min_le_right _ _).trans (WithTop.coe_le_coe.mpr
            (Nat.cast_le.mpr ((le_max_left N₀ N₁).trans hn)))
      let τpt : Ω → WithTop ℝ≥0 :=
        fun ω' ↦ by classical exact if ω' = ω then min (τ ω) ((N₀ : ℝ≥0) : WithTop ℝ≥0) else ⊥
      have hpt_eq : stoppedSupENNReal A (fun ω' ↦ min (τ ω') ((N₀ : ℝ≥0) : WithTop ℝ≥0)) ω =
          stoppedSupENNReal A τpt ω := by
        have hv : τpt ω = min (τ ω) ((N₀ : ℝ≥0) : WithTop ℝ≥0) := by classical simp [τpt]
        cases hmin : min (τ ω) ((N₀ : ℝ≥0) : WithTop ℝ≥0) with
        | coe u =>
          rw [stoppedSupENNReal_coe A _ hmin, stoppedSupENNReal_coe A τpt (hv.trans hmin)]
        | top =>
          rw [stoppedSupENNReal_top A _ hmin, stoppedSupENNReal_top A τpt (hv.trans hmin)]
      rw [hpt_eq] at hN₀
      exact hN₀.trans_le (stoppedSupENNReal_mono (h.monotone_right)
        (fun ω' ↦ by
          classical
          by_cases hω' : ω' = ω
          · rw [hω']; dsimp only [τpt]; rw [ite_eq_left rfl]; exact hle_min
          · dsimp only [τpt]; rw [ite_eq_right hω']; exact bot_le) ω)
    · exact Eventually.of_forall fun n ↦
        (stoppedSupENNReal_mono (h.monotone_right) (hσ_le_τ n) ω).trans_lt hc
  have hsup_n : (fun ω ↦ stoppedSupENNReal A τ ω ^ p) =
      fun ω ↦ ⨆ n : ℕ, stoppedSupENNReal A (σ n) ω ^ p :=
    funext fun ω ↦ (iSup_eq_of_tendsto (fun m n hmn ↦ hmon_n hmn ω) (htend_n ω)).symm
  rw [hsup_n, lintegral_iSup' hmeas_n (ae_of_all _ fun ω m n hmn ↦ hmon_n hmn ω)]
  refine iSup_le fun n ↦ (hstep_n n).trans ?_
  exact mul_le_mul_right (lintegral_mono fun ω ↦
    ENNReal.rpow_le_rpow (stoppedSupENNReal_mono (h.monotone_left) (hσ_le_τ n) ω) hp0.le) _

end IsDualPrevisibleProjection

section BoolWitnesses

private def boolJumpFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq t := if (1 : ℝ≥0) ≤ t then ⊤ else ⊥
  mono' s t hst := by
    by_cases hs : (1 : ℝ≥0) ≤ s
    · simp [hs, hs.trans hst]
    · simp [hs]
  le' t := by split_ifs <;> exact le_top

private def boolFairMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private def boolSingleJump (t : ℝ≥0) (ω : Bool) : ℝ :=
  if (1 : ℝ≥0) ≤ t ∧ ω = true then 1 else 0

private def boolSingleJumpComp (t : ℝ≥0) (_ : Bool) : ℝ :=
  if (1 : ℝ≥0) ≤ t then 1 / 2 else 0

private lemma isCadlag_ite_one_le (c : ℝ) :
    IsCadlag (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then c else 0) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases ht : (1 : ℝ≥0) ≤ t
    · have hev : (fun s : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ s then c else 0) =ᶠ[𝓝[>] t] fun _ ↦ c := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : t < s); simp [ht.trans hs.le]
      rw [ContinuousWithinAt, ite_eq_left ht]; exact tendsto_const_nhds.congr' hev.symm
    · push Not at ht
      have hev : (fun s : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ s then c else 0) =ᶠ[𝓝[>] t] fun _ ↦ 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s (hs : s < 1)
        simp [not_le_of_gt hs]
      rw [ContinuousWithinAt, ite_eq_right (not_le_of_gt ht)]
      exact tendsto_const_nhds.congr' hev.symm
  · by_cases ht : (1 : ℝ≥0) < t
    · refine ⟨c, ?_⟩
      have hev : (fun s : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ s then c else 0) =ᶠ[𝓝[<] t] fun _ ↦ c := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s (hs : 1 < s); simp [hs.le]
      exact tendsto_const_nhds.congr' hev.symm
    · push Not at ht
      refine ⟨0, ?_⟩
      have hev : (fun s : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ s then c else 0) =ᶠ[𝓝[<] t] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        simp [not_le_of_gt (hs.trans_le ht)]
      exact tendsto_const_nhds.congr' hev.symm

private lemma isCadlag_boolSingleJump (ω : Bool) : IsCadlag (fun t ↦ boolSingleJump t ω) := by
  have heq : (fun t ↦ boolSingleJump t ω) =
      fun t ↦ if (1 : ℝ≥0) ≤ t then (if ω = true then 1 else 0) else 0 := by
    ext t; dsimp [boolSingleJump]; by_cases ht : (1 : ℝ≥0) ≤ t <;> cases ω <;> simp [ht]
  rw [heq]; exact isCadlag_ite_one_le _

private lemma isCadlag_boolSingleJumpComp (ω : Bool) :
    IsCadlag (fun t ↦ boolSingleJumpComp t ω) := isCadlag_ite_one_le (1 / 2)

/-- **Positive dual previsible projection witness on `Bool`**: on the fair Bernoulli space `Bool`
with jump filtration `ℱ_t = ⊥` for `t < 1` and `ℱ_t = ⊤` for `t ≥ 1`, the single-jump process
`D t ω = 1_{t ≥ 1, ω = true}` admits `A t ω = (1/2) 1_{t ≥ 1}` as its dual previsible
projection. -/
theorem exists_isDualPrevisibleProjection_bool :
    ∃ (P : Measure Bool) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool))
      (D A : ℝ≥0 → Bool → ℝ),
      IsProbabilityMeasure P ∧ IsDualPrevisibleProjection ℱ P D A ∧
        stoppedSupENNReal D (fun _ ↦ (1 : ℝ≥0)) true ≠
          stoppedSupENNReal A (fun _ ↦ (1 : ℝ≥0)) true := by
  refine ⟨boolFairMeasure, boolJumpFiltration, boolSingleJump, boolSingleJumpComp,
    ⟨by simp [boolFairMeasure, ENNReal.inv_two_add_inv_two]⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, isCadlag_boolSingleJump, fun ω ↦ by simp [boolSingleJump], ?_, ?_,
      isCadlag_boolSingleJumpComp, fun ω ↦ by simp [boolSingleJumpComp], ?_, ?_⟩
    · intro t
      change StronglyMeasurable[if (1 : ℝ≥0) ≤ t then ⊤ else ⊥] (boolSingleJump t)
      by_cases ht : (1 : ℝ≥0) ≤ t
      · rw [ite_eq_left ht]
        have : DiscreteMeasurableSpace Bool := ⟨fun _ ↦ trivial⟩
        exact Measurable.of_discrete.stronglyMeasurable
      · have h0 : boolSingleJump t = 0 := funext fun ω ↦ by simp [boolSingleJump, ht]
        rw [ite_eq_right ht, h0]; exact stronglyMeasurable_const
    · intro ω s t hst; dsimp [boolSingleJump]; split_ifs with h1 h2 <;> norm_num
      exact False.elim (h2 ⟨h1.1.trans hst, h1.2⟩)
    · exact ((Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici (1 : ℝ≥0)))
        measurable_const measurable_const).comp
        boolJumpFiltration.measurable_fst_predictable).stronglyMeasurable
    · intro ω s t hst; dsimp [boolSingleJumpComp]; split_ifs with h1 h2 <;> norm_num
      exact False.elim (h2 (h1.trans hst))
    · refine ⟨fun n _ ↦ (n : ℝ≥0), fun n ↦ isStoppingTime_const _ _,
        fun m n hmn _ ↦ WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hmn), fun _ ↦ ?_, fun n ↦ ?_⟩
      · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun _ ha ↦ False.elim (not_top_lt ha)⟩
        cases a with
        | top => exact False.elim (lt_irrefl _ ha)
        | coe r =>
          obtain ⟨N, hN⟩ := exists_nat_gt r
          exact eventually_atTop.2 ⟨N, fun n hn ↦
            WithTop.coe_lt_coe.mpr (hN.trans_le (Nat.cast_le.mpr hn))⟩
      · have hle : ∀ ω,
            stoppedSupENNReal boolSingleJump (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) ω ≤ 1 := by
          intro ω; rw [stoppedSupENNReal_coe boolSingleJump _ rfl]
          dsimp [boolSingleJump]; split_ifs <;> norm_num
        exact (lintegral_mono hle).trans_lt (by simp [boolFairMeasure, ENNReal.inv_two_add_inv_two])
    · intro T hT
      have hfin_le : ∀ {ω₁ ω₂ : Bool} {u : ℝ≥0}, u < 1 → T ω₁ = (u : WithTop ℝ≥0) →
          T ω₂ ≤ (u : WithTop ℝ≥0) := by
        intro ω₁ ω₂ u hu hT1
        have hm := hT u
        rw [show boolJumpFiltration u = ⊥ from ite_eq_right (not_le_of_gt hu),
          MeasurableSpace.measurableSet_bot_iff] at hm
        rcases hm with h0 | h1
        · exact False.elim ((Set.ext_iff.mp h0 ω₁).mp (by change T ω₁ ≤ _; rw [hT1]))
        · change T ω₂ ≤ _; exact (Set.ext_iff.mp h1 ω₂).mpr trivial
      have hge_one_iff : (1 : WithTop ℝ≥0) ≤ T true ↔ (1 : WithTop ℝ≥0) ≤ T false := by
        constructor <;> intro h1 <;> by_contra! hlt
        · cases hTf : T false with
          | top => rw [hTf] at hlt; exact not_top_lt hlt
          | coe u =>
            have hu1 : u < 1 := WithTop.coe_lt_coe.mp (hTf ▸ hlt)
            exact (h1.trans (hfin_le hu1 hTf)).not_gt (WithTop.coe_lt_coe.mpr hu1)
        · cases hTt : T true with
          | top => rw [hTt] at hlt; exact not_top_lt hlt
          | coe u =>
            have hu1 : u < 1 := WithTop.coe_lt_coe.mp (hTt ▸ hlt)
            exact (h1.trans (hfin_le hu1 hTt)).not_gt (WithTop.coe_lt_coe.mpr hu1)
      have hlint (f : Bool → ℝ≥0∞) :
          ∫⁻ ω, f ω ∂boolFairMeasure = (1 / 2 : ℝ≥0∞) * f true + (1 / 2 : ℝ≥0∞) * f false := by
        simp [boolFairMeasure, lintegral_add_measure, lintegral_smul_measure]
      have hsup_ge {X : ℝ≥0 → Bool → ℝ} {c : ℝ} {ω : Bool}
          (hX : ∀ t : ℝ≥0, X t ω = if (1 : ℝ≥0) ≤ t then c else 0)
          (h1 : (1 : WithTop ℝ≥0) ≤ T ω) : stoppedSupENNReal X T ω = ENNReal.ofReal c := by
        cases hTω : T ω with
        | top =>
          rw [stoppedSupENNReal_top X T hTω]
          exact le_antisymm (iSup_le fun s ↦ by rw [hX s]; split_ifs <;> simp)
            (le_iSup_of_le 1 (by simp [hX 1]))
        | coe u =>
          rw [stoppedSupENNReal_coe X T hTω, hX u,
            ite_eq_left (WithTop.coe_le_coe.mp (hTω ▸ h1))]
      have hsup_lt {X : ℝ≥0 → Bool → ℝ} {c : ℝ} {ω : Bool}
          (hX : ∀ t : ℝ≥0, X t ω = if (1 : ℝ≥0) ≤ t then c else 0)
          (hlt : T ω < (1 : WithTop ℝ≥0)) : stoppedSupENNReal X T ω = 0 := by
        cases hTω : T ω with
        | top => rw [hTω] at hlt; exact False.elim (not_top_lt hlt)
        | coe u =>
          rw [stoppedSupENNReal_coe X T hTω, hX u,
            ite_eq_right (not_le_of_gt (WithTop.coe_lt_coe.mp (hTω ▸ hlt))), ENNReal.ofReal_zero]
      have hDf0 : stoppedSupENNReal boolSingleJump T false = 0 := by
        cases hTf : T false with
        | top => rw [stoppedSupENNReal_top boolSingleJump T hTf]; simp [boolSingleJump]
        | coe u => rw [stoppedSupENNReal_coe boolSingleJump T hTf]; simp [boolSingleJump]
      rw [hlint, hlint, hDf0]
      by_cases h1 : (1 : WithTop ℝ≥0) ≤ T true
      · have h1f : (1 : WithTop ℝ≥0) ≤ T false := hge_one_iff.mp h1
        rw [hsup_ge (X := boolSingleJump) (c := 1) (fun t ↦ by simp [boolSingleJump]) h1,
          hsup_ge (X := boolSingleJumpComp) (c := 1 / 2) (fun t ↦ by simp [boolSingleJumpComp]) h1,
          hsup_ge (X := boolSingleJumpComp) (c := 1 / 2) (fun t ↦ by simp [boolSingleJumpComp]) h1f]
        have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
        rw [ENNReal.ofReal_one, hhalf, one_div, mul_one, mul_zero, add_zero, ← two_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      · push Not at h1
        have h1f : T false < (1 : WithTop ℝ≥0) := lt_of_not_ge (mt hge_one_iff.mpr h1.not_ge)
        rw [hsup_lt (X := boolSingleJump) (c := 1) (fun t ↦ by simp [boolSingleJump]) h1,
          hsup_lt (X := boolSingleJumpComp) (c := 1 / 2) (fun t ↦ by simp [boolSingleJumpComp]) h1,
          hsup_lt (X := boolSingleJumpComp) (c := 1 / 2) (fun t ↦ by simp [boolSingleJumpComp]) h1f]
  · rw [stoppedSupENNReal_coe boolSingleJump _ rfl, stoppedSupENNReal_coe boolSingleJumpComp _ rfl]
    dsimp only [boolSingleJump, boolSingleJumpComp]
    simp only [le_rfl, and_self, ↓reduceIte, ENNReal.ofReal_one, one_div,
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    intro he
    exact absurd (congrArg (· * (2 : ℝ≥0∞)) he) (by
      rw [one_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]; norm_num)

/-- **Negative dual previsible projection witness on `Bool`**: the zero process is not the dual
previsible projection of the fair Bernoulli single-jump process, failing the optional-stopping
expectation identity at `T = 1`. -/
theorem exists_not_isDualPrevisibleProjection_bool :
    ∃ (P : Measure Bool) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool))
      (D : ℝ≥0 → Bool → ℝ),
      IsProbabilityMeasure P ∧ ¬ IsDualPrevisibleProjection ℱ P D 0 := by
  refine ⟨boolFairMeasure, boolJumpFiltration, boolSingleJump,
    ⟨by simp [boolFairMeasure, ENNReal.inv_two_add_inv_two]⟩, fun h ↦ ?_⟩
  have heq := h.lintegral_stopped_eq (isStoppingTime_const boolJumpFiltration (1 : ℝ≥0))
  simp [boolFairMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    stoppedSupENNReal_def, boolSingleJump] at heq
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top heq.symm

end BoolWitnesses

end DualPrevisibleProjection

end MeasureTheory

end
