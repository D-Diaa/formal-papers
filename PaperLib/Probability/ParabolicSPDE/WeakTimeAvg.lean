module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import PaperLib.Probability.ParabolicSPDE.HeatTestCutoff
public import PaperLib.Probability.ParabolicSPDE.CylindricalElem

import PaperLib.Probability.ParabolicSPDE.BesselDuality
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Piecewise-Linear Time Averaging and Smooth Heat Cutoffs for Weak SPDEs

Establishes the deterministic calculus backbone needed to pass from Krylov's static-test-function
weak SPDE formulation to time-dependent heat-smoothed test functions:

* `weakTimeGrid` and `weakTimeAvgOp`: uniform time grid on `[0, t]` and the piecewise-linear
  time-averaging functional `F (M + 1) t - ∑ j, ((M + 1) / t) ∫_{s_j}^{s_{j+1}} (F(j+1) - F(j))`.
* `weakTimeAvgOp_setIntegral_Ioc`: exact Fubini reduction turning `weakTimeAvgOp` of an indefinite
  time integral `∫_0^r B j u du` into the convex-interpolated integral `∫_0^t B_M(u) du`.
* `ae_weakTimeAvg_identity`: exact time-averaged weak SPDE identity on `{t ≤ τ ω}`.
* `IsHeatCutoffSeq` and `exists_heatCutoff_timeDeriv_bounds`: a single uniform smooth cutoff
  sequence `χ_n` simultaneously supplying cutoff-tail, 1st/2nd time-derivative, Lipschitz, and
  2nd-order Taylor Gaussian bounds for `χ_n · (K_u ⋆ ψ)` and `Δ (χ_n · (K_u ⋆ ψ))`.
-/

@[expose] public section

open MeasureTheory Filter Finset TauCeti
open scoped NNReal ENNReal Topology Convolution Laplacian Gradient InnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Uniform time grid and piecewise-linear averaging operator -/

section WeakTimeAvgOp

/-- Uniform `(M + 1)`-step grid on `[0, t]`: `weakTimeGrid t M j = (j / (M + 1)) * t`. -/
noncomputable def weakTimeGrid (t : ℝ≥0) (M j : ℕ) : ℝ≥0 :=
  ((j : ℝ≥0) / ((M + 1 : ℕ) : ℝ≥0)) * t

/-- Definitional formula for `weakTimeGrid`. -/
theorem weakTimeGrid_def (t : ℝ≥0) (M j : ℕ) :
    weakTimeGrid t M j = ((j : ℝ≥0) / ((M + 1 : ℕ) : ℝ≥0)) * t := rfl

/-- Left endpoint of `weakTimeGrid` is `0`. -/
@[simp] theorem weakTimeGrid_zero (t : ℝ≥0) (M : ℕ) : weakTimeGrid t M 0 = 0 := by
  simp [weakTimeGrid]

/-- Right endpoint of `weakTimeGrid` is `t`. -/
@[simp] theorem weakTimeGrid_last (t : ℝ≥0) (M : ℕ) : weakTimeGrid t M (M + 1) = t := by
  simp [weakTimeGrid]

/-- `weakTimeGrid t M` is monotone in the grid index. -/
theorem weakTimeGrid_mono (t : ℝ≥0) (M : ℕ) : Monotone (weakTimeGrid t M) := fun i j hij => by
  dsimp only [weakTimeGrid]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le

/-- Every grid node up to `M + 1` satisfies `weakTimeGrid t M j ≤ t`. -/
theorem weakTimeGrid_le (t : ℝ≥0) (M : ℕ) {j : ℕ} (hj : j ≤ M + 1) : weakTimeGrid t M j ≤ t :=
  (weakTimeGrid_mono t M hj).trans_eq (weakTimeGrid_last t M)

/-- Step length of `weakTimeGrid t M` in `ℝ` is `(t : ℝ) / (M + 1)`. -/
theorem weakTimeGrid_succ_sub_coe (t : ℝ≥0) (M j : ℕ) :
    (weakTimeGrid t M (j + 1) : ℝ) - (weakTimeGrid t M j : ℝ) =
      (t : ℝ) / ((M + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  simp only [weakTimeGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
  push_cast
  field_simp [hpos.ne']
  ring

/-- Piecewise-linear time-averaging functional on `[0, t]` with `M + 1` subintervals. -/
noncomputable def weakTimeAvgOp (t : ℝ≥0) (M : ℕ) (F : ℕ → ℝ≥0 → ℝ) : ℝ :=
  F (M + 1) t -
    ∑ j ∈ Finset.range (M + 1),
      (((M + 1 : ℕ) : ℝ) / (t : ℝ)) *
        ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
          (F (j + 1) r - F j r) ∂nnvolume

/-- Definitional formula for `weakTimeAvgOp`. -/
theorem weakTimeAvgOp_def (t : ℝ≥0) (M : ℕ) (F : ℕ → ℝ≥0 → ℝ) :
    weakTimeAvgOp t M F =
      F (M + 1) t -
        ∑ j ∈ Finset.range (M + 1),
          (((M + 1 : ℕ) : ℝ) / (t : ℝ)) *
            ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
              (F (j + 1) r - F j r) ∂nnvolume := rfl

/-- `weakTimeAvgOp` vanishes on the zero family. -/
@[simp] theorem weakTimeAvgOp_zero (t : ℝ≥0) (M : ℕ) :
    weakTimeAvgOp t M (fun _ _ => 0) = 0 := by
  simp [weakTimeAvgOp]

/-- Additivity of `weakTimeAvgOp` for families integrable on `(0, t]`. -/
theorem weakTimeAvgOp_add {t : ℝ≥0} {M : ℕ} {F G : ℕ → ℝ≥0 → ℝ}
    (hF : ∀ j ≤ M + 1, IntegrableOn (F j) (Set.Ioc (0 : ℝ≥0) t) nnvolume)
    (hG : ∀ j ≤ M + 1, IntegrableOn (G j) (Set.Ioc (0 : ℝ≥0) t) nnvolume) :
    weakTimeAvgOp t M (fun j r => F j r + G j r) =
      weakTimeAvgOp t M F + weakTimeAvgOp t M G := by
  have hsub (j : ℕ) (hj : j ∈ Finset.range (M + 1)) :
      Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)) ⊆ Set.Ioc (0 : ℝ≥0) t :=
    Set.Ioc_subset_Ioc zero_le (weakTimeGrid_le t M (Nat.succ_le_of_lt (mem_range.mp hj)))
  have hsum :
      ∑ j ∈ Finset.range (M + 1),
        (((M + 1 : ℕ) : ℝ) / (t : ℝ)) *
          ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
            ((F (j + 1) r + G (j + 1) r) - (F j r + G j r)) ∂nnvolume =
      (∑ j ∈ Finset.range (M + 1),
        (((M + 1 : ℕ) : ℝ) / (t : ℝ)) *
          ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
            (F (j + 1) r - F j r) ∂nnvolume) +
      (∑ j ∈ Finset.range (M + 1),
        (((M + 1 : ℕ) : ℝ) / (t : ℝ)) *
          ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
            (G (j + 1) r - G j r) ∂nnvolume) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
    have hFsub : IntegrableOn (fun r => F (j + 1) r - F j r)
        (Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1))) nnvolume :=
      ((hF (j + 1) hj1).mono_set (hsub j hj)).sub ((hF j hj0).mono_set (hsub j hj))
    have hGsub : IntegrableOn (fun r => G (j + 1) r - G j r)
        (Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1))) nnvolume :=
      ((hG (j + 1) hj1).mono_set (hsub j hj)).sub ((hG j hj0).mono_set (hsub j hj))
    have hpt : (fun r => (F (j + 1) r + G (j + 1) r) - (F j r + G j r)) =
        fun r => (F (j + 1) r - F j r) + (G (j + 1) r - G j r) := funext fun _ => by ring
    rw [hpt, integral_add hFsub hGsub, mul_add]
  dsimp only [weakTimeAvgOp]
  rw [hsum]; ring

/-- Subtraction identity for `weakTimeAvgOp` on families integrable on `(0, t]`. -/
theorem weakTimeAvgOp_sub {t : ℝ≥0} {M : ℕ} {F G : ℕ → ℝ≥0 → ℝ}
    (hF : ∀ j ≤ M + 1, IntegrableOn (F j) (Set.Ioc (0 : ℝ≥0) t) nnvolume)
    (hG : ∀ j ≤ M + 1, IntegrableOn (G j) (Set.Ioc (0 : ℝ≥0) t) nnvolume) :
    weakTimeAvgOp t M (fun j r => F j r - G j r) =
      weakTimeAvgOp t M F - weakTimeAvgOp t M G := by
  have hneg : ∀ j ≤ M + 1, IntegrableOn (fun r => -G j r) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    fun j hj => (hG j hj).neg
  have h1 := weakTimeAvgOp_add hF hneg
  have h2 : weakTimeAvgOp t M (fun j r => -G j r) = -weakTimeAvgOp t M G := by
    dsimp only [weakTimeAvgOp]
    have hpt (j : ℕ) : (fun r => -G (j + 1) r - -G j r) = fun r => -(G (j + 1) r - G j r) :=
      funext fun _ => by ring
    simp_rw [hpt, integral_neg, mul_neg, Finset.sum_neg_distrib]
    ring
  have h3 : (fun j r => F j r - G j r) = fun j r => F j r + -G j r := by ext; ring
  rw [h3, h1, h2]; ring

/-- Congruence of `weakTimeAvgOp` under endpoint equality and a.e. equality on `(0, t]`. -/
theorem weakTimeAvgOp_congr_ae {t : ℝ≥0} {M : ℕ} {F G : ℕ → ℝ≥0 → ℝ}
    (ht : F (M + 1) t = G (M + 1) t)
    (hae : ∀ j ≤ M + 1, F j =ᵐ[nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)] G j) :
    weakTimeAvgOp t M F = weakTimeAvgOp t M G := by
  dsimp only [weakTimeAvgOp]
  rw [ht]; congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
  have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
  have hsub : Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)) ⊆ Set.Ioc (0 : ℝ≥0) t :=
    Set.Ioc_subset_Ioc zero_le (weakTimeGrid_le t M hj1)
  have h1 := MeasureTheory.ae_mono (Measure.restrict_mono hsub le_rfl) (hae (j + 1) hj1)
  have h0 := MeasureTheory.ae_mono (Measure.restrict_mono hsub le_rfl) (hae j hj0)
  exact integral_congr_ae (by filter_upwards [h1, h0] with r hr1 hr0; rw [hr1, hr0])

private lemma nnvolume_singleton (a : ℝ≥0) : nnvolume ({a} : Set ℝ≥0) = 0 := by
  have hpush : Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume {(a : ℝ)} = 0 := by
    rw [map_coe_nnvolume]
    exact le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton _)) bot_le
  rw [Measure.map_apply NNReal.continuous_coe.measurable (measurableSet_singleton _)] at hpush
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' {(a : ℝ)} = {a} := by ext r; simp
  rwa [hpre] at hpush

private lemma nnvolume_real_Ioc {a b : ℝ≥0} (hab : a ≤ b) :
    nnvolume.real (Set.Ioc a b) = (b : ℝ) - (a : ℝ) := by
  rw [Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hab]

private lemma integral_Ioc_setIntegral_Ioc_left {a b : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Set.Ioc a b) nnvolume) :
    ∫ r in Set.Ioc a b, (∫ u in Set.Ioc a r, f u ∂nnvolume) ∂nnvolume =
      ∫ u in Set.Ioc a b, ((b : ℝ) - (u : ℝ)) * f u ∂nnvolume := by
  let μ : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  let Tset : Set (ℝ≥0 × ℝ≥0) := {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}
  have hT_meas : MeasurableSet Tset := measurableSet_le measurable_snd measurable_fst
  have hprod_int : Integrable (fun p : ℝ≥0 × ℝ≥0 => Tset.indicator (fun p => f p.2) p)
      (μ.prod μ) := by
    have hbase : Integrable (fun p : ℝ≥0 × ℝ≥0 => (1 : ℝ) * f p.2) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod hf
    simpa only [one_mul] using hbase.indicator hT_meas
  have hlhs : ∫ r in Set.Ioc a b, (∫ u in Set.Ioc a r, f u ∂nnvolume) ∂nnvolume =
      ∫ r, (∫ u, Tset.indicator (fun p => f p.2) (r, u) ∂μ) ∂μ := by
    refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun r hr => ?_)
    have hr_sub : Set.Ioc a r ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_right hr.2
    rw [← Measure.restrict_restrict_of_subset hr_sub]
    change ∫ u in Set.Ioc a r, f u ∂μ = _
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    by_cases hur : u ≤ r
    · simp only [Set.indicator_of_mem (show u ∈ Set.Ioc a r from ⟨hu.1, hur⟩),
        Set.indicator_of_mem (show (r, u) ∈ Tset from hur)]
    · simp only [Set.indicator_of_notMem (show u ∉ Set.Ioc a r from fun h => hur h.2),
        Set.indicator_of_notMem (show (r, u) ∉ Tset from hur)]
  rw [hlhs, integral_integral_swap hprod_int]
  refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun u hu => ?_)
  have hrew : (∫ r, Tset.indicator (fun p => f p.2) (r, u) ∂μ) =
      ∫ r in Set.Ioc u b, f u ∂nnvolume := by
    have hsub : Set.Ioc u b ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_left hu.1.le
    rw [← Measure.restrict_restrict_of_subset hsub]
    change _ = ∫ r in Set.Ioc u b, f u ∂μ
    rw [← integral_indicator (f := fun _ : ℝ≥0 => f u) measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ r ∂μ, r ≠ u :=
      ae_restrict_of_ae (ae_iff.mpr (by
        have hs : {r : ℝ≥0 | ¬ r ≠ u} = {u} := by ext r; simp
        rw [hs]; exact nnvolume_singleton u))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with r hr hne
    by_cases hur : u < r
    · simp only [Set.indicator_of_mem (show (r, u) ∈ Tset from hur.le),
        Set.indicator_of_mem (show r ∈ Set.Ioc u b from ⟨hur, hr.2⟩)]
    · have hnot : ¬ u ≤ r := fun h => hur (lt_of_le_of_ne h hne.symm)
      simp only [Set.indicator_of_notMem (show (r, u) ∉ Tset from hnot),
        Set.indicator_of_notMem (show r ∉ Set.Ioc u b from fun h => hur h.1)]
  rw [hrew, setIntegral_const, smul_eq_mul, nnvolume_real_Ioc hu.2]

private lemma integral_Ioc_setIntegral_Ioc_right {a b : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Set.Ioc a b) nnvolume) :
    ∫ r in Set.Ioc a b, (∫ u in Set.Ioc r b, f u ∂nnvolume) ∂nnvolume =
      ∫ u in Set.Ioc a b, ((u : ℝ) - (a : ℝ)) * f u ∂nnvolume := by
  let μ : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  let Tset : Set (ℝ≥0 × ℝ≥0) := {p : ℝ≥0 × ℝ≥0 | p.1 < p.2}
  have hT_meas : MeasurableSet Tset := measurableSet_lt measurable_fst measurable_snd
  have hprod_int : Integrable (fun p : ℝ≥0 × ℝ≥0 => Tset.indicator (fun p => f p.2) p)
      (μ.prod μ) := by
    have hbase : Integrable (fun p : ℝ≥0 × ℝ≥0 => (1 : ℝ) * f p.2) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod hf
    simpa only [one_mul] using hbase.indicator hT_meas
  have hlhs : ∫ r in Set.Ioc a b, (∫ u in Set.Ioc r b, f u ∂nnvolume) ∂nnvolume =
      ∫ r, (∫ u, Tset.indicator (fun p => f p.2) (r, u) ∂μ) ∂μ := by
    refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun r hr => ?_)
    have hr_sub : Set.Ioc r b ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_left hr.1.le
    rw [← Measure.restrict_restrict_of_subset hr_sub]
    change ∫ u in Set.Ioc r b, f u ∂μ = _
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    by_cases hru : r < u
    · simp only [Set.indicator_of_mem (show u ∈ Set.Ioc r b from ⟨hru, hu.2⟩),
        Set.indicator_of_mem (show (r, u) ∈ Tset from hru)]
    · simp only [Set.indicator_of_notMem (show u ∉ Set.Ioc r b from fun h => hru h.1),
        Set.indicator_of_notMem (show (r, u) ∉ Tset from hru)]
  rw [hlhs, integral_integral_swap hprod_int]
  refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun u hu => ?_)
  have hrew : (∫ r, Tset.indicator (fun p => f p.2) (r, u) ∂μ) =
      ∫ r in Set.Ioc a u, f u ∂nnvolume := by
    have hsub : Set.Ioc a u ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_right hu.2
    rw [← Measure.restrict_restrict_of_subset hsub]
    change _ = ∫ r in Set.Ioc a u, f u ∂μ
    rw [← integral_indicator (f := fun _ : ℝ≥0 => f u) measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ r ∂μ, r ≠ u :=
      ae_restrict_of_ae (ae_iff.mpr (by
        have hs : {r : ℝ≥0 | ¬ r ≠ u} = {u} := by ext r; simp
        rw [hs]; exact nnvolume_singleton u))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with r hr hne
    by_cases hru : r < u
    · simp only [Set.indicator_of_mem (show (r, u) ∈ Tset from hru),
        Set.indicator_of_mem (show r ∈ Set.Ioc a u from ⟨hr.1, hru.le⟩)]
    · have hnot : ¬ r ≤ u := fun h => hru (lt_of_le_of_ne h hne)
      simp only [Set.indicator_of_notMem (show (r, u) ∉ Tset from hru),
        Set.indicator_of_notMem (show r ∉ Set.Ioc a u from fun h => hnot h.2)]
  rw [hrew, setIntegral_const, smul_eq_mul, nnvolume_real_Ioc hu.1.le]

/-- **Exact Fubini identity for `weakTimeAvgOp` of indefinite time integrals**:
`weakTimeAvgOp` of `r ↦ ∫_0^r B j u du` equals the piecewise-linear convex interpolation of `B`. -/
theorem weakTimeAvgOp_setIntegral_Ioc {t : ℝ≥0} (ht : 0 < t) (M : ℕ) {B : ℕ → ℝ≥0 → ℝ}
    (hB : ∀ j ≤ M + 1, IntegrableOn (B j) (Set.Ioc (0 : ℝ≥0) t) nnvolume) :
    weakTimeAvgOp t M (fun j r => ∫ u in Set.Ioc (0 : ℝ≥0) r, B j u ∂nnvolume) =
      ∑ j ∈ Finset.range (M + 1),
        ∫ u in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
          ((((weakTimeGrid t M (j + 1) : ℝ) - (u : ℝ)) * (((M + 1 : ℕ) : ℝ) / (t : ℝ))) * B j u +
            (((u : ℝ) - (weakTimeGrid t M j : ℝ)) * (((M + 1 : ℕ) : ℝ) / (t : ℝ))) *
              B (j + 1) u) ∂nnvolume := by
  let s := weakTimeGrid t M
  let A (j : ℕ) (r : ℝ≥0) : ℝ := ∫ u in Set.Ioc (0 : ℝ≥0) r, B j u ∂nnvolume
  let c : ℝ := ((M + 1 : ℕ) : ℝ) / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hc_inv (j : ℕ) : c * ((s (j + 1) : ℝ) - (s j : ℝ)) = 1 := by
    rw [weakTimeGrid_succ_sub_coe]; dsimp only [c]; field_simp [ht_pos.ne']
  have htele : A (M + 1) t = ∑ j ∈ Finset.range (M + 1), (A (j + 1) (s (j + 1)) - A j (s j)) := by
    rw [Finset.sum_range_sub (fun j => A j (s j)) (M + 1)]
    have h0 : A 0 (s 0) = 0 := by simp [A, s]
    have hlast : s (M + 1) = t := weakTimeGrid_last t M
    rw [h0, hlast, sub_zero]
  dsimp only [weakTimeAvgOp]
  change A (M + 1) t - ∑ j ∈ Finset.range (M + 1),
      c * ∫ r in Set.Ioc (s j) (s (j + 1)), (A (j + 1) r - A j r) ∂nnvolume = _
  rw [htele, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
  have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
  have hs_le : s j ≤ s (j + 1) := weakTimeGrid_mono t M (Nat.le_succ j)
  have hs1_le : s (j + 1) ≤ t := weakTimeGrid_le t M hj1
  have hsub : Set.Ioc (s j) (s (j + 1)) ⊆ Set.Ioc (0 : ℝ≥0) t := Set.Ioc_subset_Ioc zero_le hs1_le
  have hBj0 : IntegrableOn (B j) (Set.Ioc (s j) (s (j + 1))) nnvolume := (hB j hj0).mono_set hsub
  have hBj1 : IntegrableOn (B (j + 1)) (Set.Ioc (s j) (s (j + 1))) nnvolume :=
    (hB (j + 1) hj1).mono_set hsub
  have hAj_int (k : ℕ) (hk : k ≤ M + 1) :
      IntegrableOn (A k) (Set.Ioc (s j) (s (j + 1))) nnvolume := by
    have hcont : ContinuousOn (A k) (Set.Icc (0 : ℝ≥0) t) :=
      continuousOn_setIntegral_Ioc_nnvolume₁ (hB k hk)
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono_set hsub
  have hconst (x : ℝ) : x = c * ∫ _ in Set.Ioc (s j) (s (j + 1)), x ∂nnvolume := by
    rw [setIntegral_const, smul_eq_mul, nnvolume_real_Ioc hs_le, ← mul_assoc, hc_inv j, one_mul]
  have hconst_int (x : ℝ) : IntegrableOn (fun _ : ℝ≥0 => x) (Set.Ioc (s j) (s (j + 1))) nnvolume :=
    integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have hstep1 : (A (j + 1) (s (j + 1)) - A j (s j)) -
      c * ∫ r in Set.Ioc (s j) (s (j + 1)), (A (j + 1) r - A j r) ∂nnvolume =
      c * (∫ r in Set.Ioc (s j) (s (j + 1)), (A j r - A j (s j)) ∂nnvolume) +
      c * (∫ r in Set.Ioc (s j) (s (j + 1)), (A (j + 1) (s (j + 1)) - A (j + 1) r) ∂nnvolume) := by
    have h1 := hconst (A (j + 1) (s (j + 1)))
    have h0 := hconst (A j (s j))
    rw [integral_sub (hAj_int (j + 1) hj1) (hAj_int j hj0),
      integral_sub (hAj_int j hj0) (hconst_int _),
      integral_sub (hconst_int _) (hAj_int (j + 1) hj1)]
    linarith
  have hdiff_left : ∀ r ∈ Set.Ioc (s j) (s (j + 1)),
      A j r - A j (s j) = ∫ u in Set.Ioc (s j) r, B j u ∂nnvolume := fun r hr => by
    have huni : Set.Ioc (0 : ℝ≥0) (s j) ∪ Set.Ioc (s j) r = Set.Ioc (0 : ℝ≥0) r :=
      Set.Ioc_union_Ioc_eq_Ioc zero_le hr.1.le
    have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) (s j)) (Set.Ioc (s j) r) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have h1 : IntegrableOn (B j) (Set.Ioc (0 : ℝ≥0) (s j)) nnvolume :=
      (hB j hj0).mono_set (Set.Ioc_subset_Ioc_right (hs_le.trans hs1_le))
    have h2 : IntegrableOn (B j) (Set.Ioc (s j) r) nnvolume :=
      (hB j hj0).mono_set (Set.Ioc_subset_Ioc zero_le (hr.2.trans hs1_le))
    have hadd : A j r = A j (s j) + ∫ u in Set.Ioc (s j) r, B j u ∂nnvolume := by
      dsimp only [A]; rw [← huni, setIntegral_union hdisj measurableSet_Ioc h1 h2]
    linarith
  have hdiff_right : ∀ r ∈ Set.Ioc (s j) (s (j + 1)),
      A (j + 1) (s (j + 1)) - A (j + 1) r = ∫ u in Set.Ioc r (s (j + 1)), B (j + 1) u ∂nnvolume :=
    fun r hr => by
      have huni : Set.Ioc (0 : ℝ≥0) r ∪ Set.Ioc r (s (j + 1)) = Set.Ioc (0 : ℝ≥0) (s (j + 1)) :=
        Set.Ioc_union_Ioc_eq_Ioc zero_le hr.2
      have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) r) (Set.Ioc r (s (j + 1))) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have h1 : IntegrableOn (B (j + 1)) (Set.Ioc (0 : ℝ≥0) r) nnvolume :=
        (hB (j + 1) hj1).mono_set (Set.Ioc_subset_Ioc_right (hr.2.trans hs1_le))
      have h2 : IntegrableOn (B (j + 1)) (Set.Ioc r (s (j + 1))) nnvolume :=
        (hB (j + 1) hj1).mono_set (Set.Ioc_subset_Ioc zero_le hs1_le)
      have hadd : A (j + 1) (s (j + 1)) =
          A (j + 1) r + ∫ u in Set.Ioc r (s (j + 1)), B (j + 1) u ∂nnvolume := by
        dsimp only [A]; rw [← huni, setIntegral_union hdisj measurableSet_Ioc h1 h2]
      linarith
  rw [hstep1,
    setIntegral_congr_ae measurableSet_Ioc (.of_forall hdiff_left),
    setIntegral_congr_ae measurableSet_Ioc (.of_forall hdiff_right),
    integral_Ioc_setIntegral_Ioc_left hBj0,
    integral_Ioc_setIntegral_Ioc_right hBj1,
    ← integral_const_mul, ← integral_const_mul]
  have hi_left : IntegrableOn (fun u : ℝ≥0 => c * (((s (j + 1) : ℝ) - (u : ℝ)) * B j u))
      (Set.Ioc (s j) (s (j + 1))) nnvolume := by
    have hbdd : ∀ᵐ (u : ℝ≥0) ∂(nnvolume.restrict (Set.Ioc (s j) (s (j + 1)))),
        ‖c * ((s (j + 1) : ℝ) - (u : ℝ))‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hnn : 0 ≤ c * ((s (j + 1) : ℝ) - (u : ℝ)) :=
        mul_nonneg (by dsimp only [c]; positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.2))
      rw [Real.norm_of_nonneg hnn]
      calc c * ((s (j + 1) : ℝ) - (u : ℝ))
          ≤ c * ((s (j + 1) : ℝ) - (s j : ℝ)) := by
            gcongr; exact le_of_lt (NNReal.coe_lt_coe.mpr hu.1)
        _ = 1 := hc_inv j
    have hsm : AEStronglyMeasurable (fun u : ℝ≥0 => c * ((s (j + 1) : ℝ) - (u : ℝ)))
        (nnvolume.restrict (Set.Ioc (s j) (s (j + 1)))) :=
      (continuous_const.mul (continuous_const.sub NNReal.continuous_coe)).aestronglyMeasurable
    exact (Integrable.bdd_mul hBj0 hsm hbdd).congr (.of_forall fun u => by ring)
  have hi_right : IntegrableOn (fun u : ℝ≥0 => c * (((u : ℝ) - (s j : ℝ)) * B (j + 1) u))
      (Set.Ioc (s j) (s (j + 1))) nnvolume := by
    have hbdd : ∀ᵐ (u : ℝ≥0) ∂(nnvolume.restrict (Set.Ioc (s j) (s (j + 1)))),
        ‖c * ((u : ℝ) - (s j : ℝ))‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hnn : 0 ≤ c * ((u : ℝ) - (s j : ℝ)) :=
        mul_nonneg (by dsimp only [c]; positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1.le))
      rw [Real.norm_of_nonneg hnn]
      calc c * ((u : ℝ) - (s j : ℝ))
          ≤ c * ((s (j + 1) : ℝ) - (s j : ℝ)) := by
            gcongr; exact NNReal.coe_le_coe.mpr hu.2
        _ = 1 := hc_inv j
    have hsm : AEStronglyMeasurable (fun u : ℝ≥0 => c * ((u : ℝ) - (s j : ℝ)))
        (nnvolume.restrict (Set.Ioc (s j) (s (j + 1)))) :=
      (continuous_const.mul (NNReal.continuous_coe.sub continuous_const)).aestronglyMeasurable
    exact (Integrable.bdd_mul hBj1 hsm hbdd).congr (.of_forall fun u => by ring)
  rw [← integral_add hi_left hi_right]
  refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun u _ => ?_)
  dsimp only [s, c]; ring

end WeakTimeAvgOp

/-! ### Section 2: Joint measurability and time-averaged weak SPDE identity -/

section WeakSPDETimeAvg

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A process `f : ℝ≥0 → Ω → ℝ` that is a.e. strongly measurable at every `r ≤ T` and `P`-a.s.
continuous on `[0, T]` is jointly `AEStronglyMeasurable` on `(0, T] × Ω`. -/
theorem aestronglyMeasurable_uncurry_of_ae_continuousOn
    {P : @Measure Ω mΩ} {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hf_am : ∀ r ≤ T, AEStronglyMeasurable (f r) P)
    (hf_cont : ∀ᵐ ω ∂P, ContinuousOn (fun r => f r ω) (Set.Icc 0 T)) :
    AEStronglyMeasurable (fun q : ℝ≥0 × Ω => f q.1 q.2)
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod P) := by
  let rgrid (n k : ℕ) : ℝ≥0 := min ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) T
  let g (n k : ℕ) : Ω → ℝ := (hf_am (rgrid n k) (min_le_right _ _)).mk (f (rgrid n k))
  let approx (n : ℕ) (q : ℝ≥0 × Ω) : ℝ :=
    g n (Nat.floor ((q.1 : ℝ) * (2 : ℝ) ^ n)) q.2
  have happrox_sm (n : ℕ) : StronglyMeasurable (approx n) := by
    have hleft : Measurable (fun p : ℕ × Ω => g n p.1 p.2) :=
      measurable_from_prod_countable_right fun k =>
        (hf_am (rgrid n k) (min_le_right _ _)).stronglyMeasurable_mk.measurable
    have hright : Measurable (fun q : ℝ≥0 × Ω => (Nat.floor ((q.1 : ℝ) * (2 : ℝ) ^ n), q.2)) :=
      ((Monotone.measurable Nat.floor_mono).comp
        ((NNReal.continuous_coe.measurable.comp measurable_fst).mul measurable_const)).prodMk
        measurable_snd
    exact (hleft.comp hright).stronglyMeasurable
  have hae_mk : ∀ᵐ ω ∂P, ContinuousOn (fun r => f r ω) (Set.Icc 0 T) ∧
      ∀ n k : ℕ, g n k ω = f (rgrid n k) ω := by
    have hall : ∀ᵐ ω ∂P, ∀ n k : ℕ, g n k ω = f (rgrid n k) ω :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun k =>
        ((hf_am (rgrid n k) (min_le_right _ _)).ae_eq_mk).symm
    exact hf_cont.and hall
  have hae_prod : ∀ᵐ q ∂((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod P),
      Tendsto (fun n => approx n q) atTop (𝓝 (f q.1 q.2)) := by
    have hmem_fst : ∀ᵐ q ∂((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod P),
        q.1 ∈ Set.Ioc (0 : ℝ≥0) T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hω_snd : ∀ᵐ q ∂((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod P),
        ContinuousOn (fun r => f r q.2) (Set.Icc 0 T) ∧
        ∀ n k : ℕ, g n k q.2 = f (rgrid n k) q.2 :=
      Measure.quasiMeasurePreserving_snd.ae hae_mk
    filter_upwards [hmem_fst, hω_snd] with q hq ⟨hcont, hgk⟩
    have hgrid : Tendsto (fun n : ℕ => rgrid n (Nat.floor ((q.1 : ℝ) * (2 : ℝ) ^ n)))
        atTop (𝓝 q.1) := by
      have hbase : Tendsto (fun n : ℕ =>
          ((Nat.floor ((q.1 : ℝ) * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n)) atTop (𝓝 q.1) := by
        rw [← NNReal.tendsto_coe]
        have hpow0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have hlow : Tendsto (fun n : ℕ => (q.1 : ℝ) - (1 / 2 : ℝ) ^ n) atTop (𝓝 (q.1 : ℝ)) := by
          simpa using tendsto_const_nhds.sub hpow0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
          (fun n => ?_)
        · have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hlt : (q.1 : ℝ) * (2 : ℝ) ^ n - 1 < (Nat.floor ((q.1 : ℝ) * (2 : ℝ) ^ n) : ℝ) := by
            linarith [Nat.lt_floor_add_one ((q.1 : ℝ) * (2 : ℝ) ^ n)]
          push_cast; rw [one_div, inv_pow]
          have h1 : ((q.1 : ℝ) * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n ≤
              (Nat.floor ((q.1 : ℝ) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right hlt.le h2pos.le
          have h2 : ((q.1 : ℝ) * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n = (q.1 : ℝ) - ((2 : ℝ) ^ n)⁻¹ := by
            field_simp [h2pos.ne']
          linarith
        · have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          push_cast
          exact (div_le_iff₀ h2pos).mpr (Nat.floor_le (by positivity))
      simpa only [rgrid, min_eq_left hq.2] using hbase.min (tendsto_const_nhds (x := T))
    have hmem_Icc : ∀ n, rgrid n (Nat.floor ((q.1 : ℝ) * (2 : ℝ) ^ n)) ∈ Set.Icc (0 : ℝ≥0) T :=
      fun n => ⟨zero_le, min_le_right _ _⟩
    have hlim := (hcont q.1 ⟨hq.1.le, hq.2⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hgrid (.of_forall hmem_Icc))
    exact hlim.congr fun n => (hgk n _).symm
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (happrox_sm n).aestronglyMeasurable) hae_prod

/-- Measurability of a stopping time `τ : Ω → ℝ≥0` from `IsStoppingTime ℱ (fun ω => ↑(τ ω))`. -/
theorem measurable_of_isStoppingTime {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) : Measurable τ := by
  refine measurable_of_Iic fun r => ?_
  have hset : τ ⁻¹' Set.Iic r = {ω | (τ ω : WithTop ℝ≥0) ≤ r} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    exact WithTop.coe_le_coe.symm
  rw [hset]
  exact ℱ.le r _ (hτ r)

/-- **Exact piecewise-linear time-averaged weak SPDE identity** on `{t ≤ τ ω}` for any finite
sequence `φ : ℕ → E → ℝ` of compactly supported smooth test functions. -/
theorem ae_weakTimeAvg_identity {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {T t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T) (M : ℕ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)))
    {β w : ℕ → ℝ≥0 → Ω → ℝ}
    {κ v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ₁ σ₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I₁ I₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    (hv_sm : StronglyMeasurable
      (fun p : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => v p.1 p.2.1 p.2.2))
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ j ≤ M + 1, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j))
    (hI₁ : ∀ j ≤ M + 1,
      IsCylindricalWienerIntegral ℱ P T β (fun s ω k => ∫ x, σ₁ s ω k x * φ j x) (I₁ (φ j)))
    (hI₂ : ∀ j ≤ M + 1,
      IsCylindricalWienerIntegral ℱ P T w (fun s ω k => ∫ x, σ₂ s ω k x * φ j x) (I₂ (φ j)))
    (hweak : ∀ j ≤ M + 1, ∀ s ≤ T, ∀ᵐ ω ∂P,
      IntegrableOn (fun r => (∫ x, v r ω x * Δ (φ j) x) +
        (∫ x, κ r ω x * φ j x) - (∫ x, fderiv ℝ (φ j) x (f r ω x)))
        (Set.Ioc (0 : ℝ≥0) (min s (τ ω))) nnvolume ∧
      (∫ x, v (min s (τ ω)) ω x * φ j x) =
        (∫ r in Set.Ioc (0 : ℝ≥0) (min s (τ ω)), ((∫ x, v r ω x * Δ (φ j) x) +
          (∫ x, κ r ω x * φ j x) - (∫ x, fderiv ℝ (φ j) x (f r ω x))) ∂nnvolume) +
          I₁ (φ j) (min s (τ ω)) ω + I₂ (φ j) (min s (τ ω)) ω) :
    ∀ᵐ ω ∂P, t ≤ τ ω →
      (∀ j ≤ M + 1,
        IntegrableOn (fun r => (∫ x, v r ω x * Δ (φ j) x) +
          (∫ x, κ r ω x * φ j x) - (∫ x, fderiv ℝ (φ j) x (f r ω x)))
          (Set.Ioc (0 : ℝ≥0) t) nnvolume ∧
        IntegrableOn (fun r => ∫ x, v r ω x * φ j x) (Set.Ioc (0 : ℝ≥0) t) nnvolume) ∧
      (∫ x, v t ω x * φ (M + 1) x) =
        (∑ j ∈ Finset.range (M + 1),
          (((M + 1 : ℕ) : ℝ) / (t : ℝ)) *
            ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
              ((∫ x, v r ω x * φ (j + 1) x) - (∫ x, v r ω x * φ j x)) ∂nnvolume) +
        (∑ j ∈ Finset.range (M + 1),
          ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
            ((((weakTimeGrid t M (j + 1) : ℝ) - (r : ℝ)) * (((M + 1 : ℕ) : ℝ) / (t : ℝ))) *
                ((∫ x, v r ω x * Δ (φ j) x) + (∫ x, κ r ω x * φ j x) -
                  (∫ x, fderiv ℝ (φ j) x (f r ω x))) +
              (((r : ℝ) - (weakTimeGrid t M j : ℝ)) * (((M + 1 : ℕ) : ℝ) / (t : ℝ))) *
                ((∫ x, v r ω x * Δ (φ (j + 1)) x) + (∫ x, κ r ω x * φ (j + 1) x) -
                  (∫ x, fderiv ℝ (φ (j + 1)) x (f r ω x)))) ∂nnvolume) +
        weakTimeAvgOp t M (fun j r => I₁ (φ j) (min r (τ ω)) ω) +
        weakTimeAvgOp t M (fun j r => I₂ (φ j) (min r (τ ω)) ω) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B (j : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ :=
    (∫ x : E, v r ω x * Δ (φ j) x) + (∫ x : E, κ r ω x * φ j x) -
      (∫ x : E, fderiv ℝ (φ j) x (f r ω x))
  let U (j : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ := ∫ x : E, v (min r (τ ω)) ω x * φ j x
  let A (j : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ := ∫ u in Set.Ioc (0 : ℝ≥0) (min r (τ ω)), B j u ω ∂nnvolume
  let S₁ (j : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ := I₁ (φ j) (min r (τ ω)) ω
  let S₂ (j : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ := I₂ (φ j) (min r (τ ω)) ω
  let R (j : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ := A j r ω + S₁ j r ω + S₂ j r ω
  have hτ_m : Measurable τ := measurable_of_isStoppingTime hτ
  have hper (j : ℕ) (hj : j ≤ M + 1) :
      ∀ᵐ ω ∂P,
        IntegrableOn (fun r => B j r ω) (Set.Ioc (0 : ℝ≥0) (min T (τ ω))) nnvolume ∧
        ContinuousOn (fun r => A j r ω) (Set.Icc (0 : ℝ≥0) T) ∧
        ContinuousOn (fun r => S₁ j r ω) (Set.Icc (0 : ℝ≥0) T) ∧
        ContinuousOn (fun r => S₂ j r ω) (Set.Icc (0 : ℝ≥0) T) ∧
        U j t ω = R j t ω ∧
        ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)), U j r ω = R j r ω := by
    have hU_sm : StronglyMeasurable (fun q : ℝ≥0 × Ω => U j q.1 q.2) := by
      have hm : StronglyMeasurable (fun p : (ℝ≥0 × Ω) × E =>
          v (min p.1.1 (τ p.1.2)) p.1.2 p.2 * φ j p.2) :=
        (hv_sm.comp_measurable (((measurable_fst.comp measurable_fst).min
          (hτ_m.comp (measurable_snd.comp measurable_fst))).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
          ((hφ j hj).1.continuous.stronglyMeasurable.comp_measurable measurable_snd)
      exact hm.integral_prod_right'
    have hcont_all : ∀ᵐ ω ∂P,
        IntegrableOn (fun r => B j r ω) (Set.Ioc (0 : ℝ≥0) (min T (τ ω))) nnvolume ∧
        ContinuousOn (fun r => A j r ω) (Set.Icc (0 : ℝ≥0) T) ∧
        ContinuousOn (fun r => S₁ j r ω) (Set.Icc (0 : ℝ≥0) T) ∧
        ContinuousOn (fun r => S₂ j r ω) (Set.Icc (0 : ℝ≥0) T) := by
      filter_upwards [hweak j hj T le_rfl, (hI₁ j hj).2.1, (hI₂ j hj).2.1] with ω hT hC1 hC2
      have hmin_cont : Continuous (fun r : ℝ≥0 => min r (τ ω)) :=
        continuous_id.min continuous_const
      have hmaps_T : Set.MapsTo (fun r : ℝ≥0 => min r (τ ω)) (Set.Icc 0 T) (Set.Icc 0 T) :=
        fun r hr => ⟨zero_le, (min_le_left r (τ ω)).trans hr.2⟩
      have hmaps_τ : Set.MapsTo (fun r : ℝ≥0 => min r (τ ω)) (Set.Icc 0 T)
          (Set.Icc 0 (min T (τ ω))) :=
        fun r hr => ⟨zero_le, le_min ((min_le_left r (τ ω)).trans hr.2) (min_le_right r (τ ω))⟩
      exact ⟨hT.1,
        (continuousOn_setIntegral_Ioc_nnvolume₁ hT.1).comp hmin_cont.continuousOn hmaps_τ,
        hC1.comp hmin_cont.continuousOn hmaps_T,
        hC2.comp hmin_cont.continuousOn hmaps_T⟩
    have hR_cont : ∀ᵐ ω ∂P, ContinuousOn (fun r => R j r ω) (Set.Icc 0 T) :=
      hcont_all.mono fun ω h => (h.2.1.add h.2.2.1).add h.2.2.2
    have hR_am_slice (r : ℝ≥0) (hr : r ≤ T) : AEStronglyMeasurable (R j r) P :=
      (hU_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
        ((hweak j hj r hr).mono fun ω hω => hω.2)
    have hR_joint : AEStronglyMeasurable (fun q : ℝ≥0 × Ω => R j q.1 q.2)
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod P) :=
      aestronglyMeasurable_uncurry_of_ae_continuousOn hR_am_slice hR_cont
    have hsub_t : Set.Ioc (0 : ℝ≥0) t ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_right htT
    have hR_joint_t : AEStronglyMeasurable (fun q : ℝ≥0 × Ω => R j q.1 q.2)
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod P) :=
      hR_joint.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl) le_rfl)
    have hdiff_am : AEStronglyMeasurable (fun q : ℝ≥0 × Ω => U j q.1 q.2 - R j q.1 q.2)
        ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod P) :=
      hU_sm.aestronglyMeasurable.sub hR_joint_t
    let D : ℝ≥0 × Ω → ℝ := hdiff_am.mk (fun q => U j q.1 q.2 - R j q.1 q.2)
    have hD_sm : StronglyMeasurable D := hdiff_am.stronglyMeasurable_mk
    have hD_ae : ∀ᵐ q ∂((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod P),
        U j q.1 q.2 - R j q.1 q.2 = D q := hdiff_am.ae_eq_mk
    have hD_slice : ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)),
        ∀ᵐ ω ∂P, U j r ω - R j r ω = D (r, ω) := Measure.ae_ae_of_ae_prod hD_ae
    have hlint_zero : ∫⁻ q : ℝ≥0 × Ω, ‖D q‖ₑ
        ∂((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod P) = 0 := by
      rw [lintegral_prod _ hD_sm.eNorm.aemeasurable]
      refine (lintegral_eq_zero_iff' hD_sm.eNorm.aemeasurable.lintegral_prod_right').mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hD_slice] with r hr hDr
      refine (lintegral_eq_zero_iff (hD_sm.eNorm.comp
        (measurable_const.prodMk measurable_id))).mpr ?_
      filter_upwards [hweak j hj r (hr.2.trans htT), hDr] with ω hω hEq
      have hUR : U j r ω = R j r ω := hω.2
      dsimp only [Function.comp_apply, Pi.zero_apply, id_eq]
      rw [← hEq, hUR, sub_self, eNorm_zero]
    have hprod_ae : ∀ᵐ q ∂((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod P),
        U j q.1 q.2 = R j q.1 q.2 := by
      filter_upwards [(lintegral_eq_zero_iff hD_sm.eNorm).mp hlint_zero, hD_ae] with q hq hEq
      exact sub_eq_zero.mp (eNorm_eq_zero.mp (by rwa [hEq]))
    have hae_ωr : ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)),
        U j r ω = R j r ω :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_ae)
    filter_upwards [hcont_all, hweak j hj t htT, hae_ωr] with ω h1 h2 h3
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.2, h3⟩
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, j ≤ M + 1 →
      IntegrableOn (fun r => B j r ω) (Set.Ioc (0 : ℝ≥0) (min T (τ ω))) nnvolume ∧
      ContinuousOn (fun r => A j r ω) (Set.Icc (0 : ℝ≥0) T) ∧
      ContinuousOn (fun r => S₁ j r ω) (Set.Icc (0 : ℝ≥0) T) ∧
      ContinuousOn (fun r => S₂ j r ω) (Set.Icc (0 : ℝ≥0) T) ∧
      U j t ω = R j t ω ∧
      ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)), U j r ω = R j r ω :=
    ae_all_iff.mpr fun j => by
      by_cases hj : j ≤ M + 1
      · exact (hper j hj).mono fun ω hω _ => hω
      · exact .of_forall fun _ h => absurd h hj
  filter_upwards [hall] with ω hω htτ
  have hget (j : ℕ) (hj : j ≤ M + 1) := hω j hj
  have hmin_eq {r : ℝ≥0} (hr : r ≤ t) : min r (τ ω) = r := min_eq_left (hr.trans htτ)
  have hsub_tT : Set.Ioc (0 : ℝ≥0) t ⊆ Set.Ioc (0 : ℝ≥0) (min T (τ ω)) :=
    Set.Ioc_subset_Ioc_right (le_min htT htτ)
  have hB_int (j : ℕ) (hj : j ≤ M + 1) :
      IntegrableOn (fun r => B j r ω) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    (hget j hj).1.mono_set hsub_tT
  have hA_int (j : ℕ) (hj : j ≤ M + 1) :
      IntegrableOn (fun r => A j r ω) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    ((hget j hj).2.1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono_set
      (Set.Ioc_subset_Ioc_right htT)
  have hS1_int (j : ℕ) (hj : j ≤ M + 1) :
      IntegrableOn (fun r => S₁ j r ω) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    ((hget j hj).2.2.1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono_set
      (Set.Ioc_subset_Ioc_right htT)
  have hS2_int (j : ℕ) (hj : j ≤ M + 1) :
      IntegrableOn (fun r => S₂ j r ω) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    ((hget j hj).2.2.2.1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono_set
      (Set.Ioc_subset_Ioc_right htT)
  have hU_int (j : ℕ) (hj : j ≤ M + 1) :
      IntegrableOn (fun r => ∫ x : E, v r ω x * φ j x) (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
    have hR_int : IntegrableOn (fun r => R j r ω) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
      ((hA_int j hj).add (hS1_int j hj)).add (hS2_int j hj)
    refine hR_int.congr_fun_ae ?_
    filter_upwards [(hget j hj).2.2.2.2.2, ae_restrict_mem measurableSet_Ioc] with r hr hrmem
    simpa only [U, hmin_eq hrmem.2] using hr.symm
  refine ⟨fun j hj => ⟨hB_int j hj, hU_int j hj⟩, ?_⟩
  have havg_eq : weakTimeAvgOp t M (fun j r => U j r ω) =
      weakTimeAvgOp t M (fun j r => A j r ω) +
      weakTimeAvgOp t M (fun j r => S₁ j r ω) +
      weakTimeAvgOp t M (fun j r => S₂ j r ω) := by
    have h1 := weakTimeAvgOp_congr_ae (t := t) (M := M) (F := fun j r => U j r ω)
      (G := fun j r => R j r ω) (hget (M + 1) le_rfl).2.2.2.2.1
      (fun j hj => (hget j hj).2.2.2.2.2)
    have h2 := weakTimeAvgOp_add (t := t) (M := M)
      (F := fun j r => A j r ω + S₁ j r ω) (G := fun j r => S₂ j r ω)
      (fun j hj => (hA_int j hj).add (hS1_int j hj)) hS2_int
    have h3 := weakTimeAvgOp_add (t := t) (M := M)
      (F := fun j r => A j r ω) (G := fun j r => S₁ j r ω) hA_int hS1_int
    rw [h1, show (fun j r => R j r ω) = fun j r => (A j r ω + S₁ j r ω) + S₂ j r ω from rfl,
      h2, h3]
  have hA_eq : weakTimeAvgOp t M (fun j r => A j r ω) =
      weakTimeAvgOp t M (fun j r => ∫ u in Set.Ioc (0 : ℝ≥0) r, B j u ω ∂nnvolume) := by
    refine weakTimeAvgOp_congr_ae ?_ (fun j _ => ?_)
    · simp only [A, hmin_eq le_rfl]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      simp only [A, hmin_eq hr.2]
  have hU_lhs : weakTimeAvgOp t M (fun j r => U j r ω) =
      (∫ x : E, v t ω x * φ (M + 1) x) -
        ∑ j ∈ Finset.range (M + 1),
          (((M + 1 : ℕ) : ℝ) / (t : ℝ)) *
            ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
              ((∫ x : E, v r ω x * φ (j + 1) x) - (∫ x : E, v r ω x * φ j x)) ∂nnvolume := by
    dsimp only [weakTimeAvgOp]
    rw [show U (M + 1) t ω = ∫ x : E, v t ω x * φ (M + 1) x by simp only [U, hmin_eq le_rfl]]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun r hr => ?_)
    have hrt : r ≤ t := hr.2.trans (weakTimeGrid_le t M hj1)
    simp only [U, hmin_eq hrt]
  rw [hU_lhs, hA_eq, weakTimeAvgOp_setIntegral_Ioc ht0 M hB_int] at havg_eq
  linarith

end WeakSPDETimeAvg

/-! ### Section 3: Simultaneous smooth heat cutoff and 2nd-order time-derivative bounds -/

section HeatCutoffBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- First `u`-derivative of `x ↦ Δ (y ↦ χ y * (K_u ⋆ ψ) y) x`. -/
noncomputable def heatCutoffLapDeriv (χ ψ : E → ℝ) (u : ℝ) (x : E) : ℝ :=
  χ x * (heatKernel u ⋆ Δ (Δ ψ)) x +
    2 * (heatKernel u ⋆ Δ (fderiv ℝ ψ)) x (∇ χ x) +
    (heatKernel u ⋆ Δ ψ) x * Δ χ x

/-- Definitional formula for `heatCutoffLapDeriv`. -/
theorem heatCutoffLapDeriv_def (χ ψ : E → ℝ) (u : ℝ) (x : E) :
    heatCutoffLapDeriv χ ψ u x =
      χ x * (heatKernel u ⋆ Δ (Δ ψ)) x +
        2 * (heatKernel u ⋆ Δ (fderiv ℝ ψ)) x (∇ χ x) +
        (heatKernel u ⋆ Δ ψ) x * Δ χ x := rfl

/-- `heatCutoffLapDeriv` vanishes when `χ = 0`. -/
@[simp] theorem heatCutoffLapDeriv_zero_left (ψ : E → ℝ) (u : ℝ) (x : E) :
    heatCutoffLapDeriv (0 : E → ℝ) ψ u x = 0 := by
  have h0 : Δ (0 : E → ℝ) = 0 := InnerProductSpace.laplacian_const
  simp [heatCutoffLapDeriv, gradient, h0]

/-- Second `u`-derivative of `x ↦ Δ (y ↦ χ y * (K_u ⋆ ψ) y) x`. -/
noncomputable def heatCutoffLapDeriv₂ (χ ψ : E → ℝ) (u : ℝ) (x : E) : ℝ :=
  χ x * (heatKernel u ⋆ Δ (Δ (Δ ψ))) x +
    2 * (heatKernel u ⋆ Δ (Δ (fderiv ℝ ψ))) x (∇ χ x) +
    (heatKernel u ⋆ Δ (Δ ψ)) x * Δ χ x

/-- Definitional formula for `heatCutoffLapDeriv₂`. -/
theorem heatCutoffLapDeriv₂_def (χ ψ : E → ℝ) (u : ℝ) (x : E) :
    heatCutoffLapDeriv₂ χ ψ u x =
      χ x * (heatKernel u ⋆ Δ (Δ (Δ ψ))) x +
        2 * (heatKernel u ⋆ Δ (Δ (fderiv ℝ ψ))) x (∇ χ x) +
        (heatKernel u ⋆ Δ (Δ ψ)) x * Δ χ x := rfl

/-- `heatCutoffLapDeriv₂` vanishes when `χ = 0`. -/
@[simp] theorem heatCutoffLapDeriv₂_zero_left (ψ : E → ℝ) (u : ℝ) (x : E) :
    heatCutoffLapDeriv₂ (0 : E → ℝ) ψ u x = 0 := by
  have h0 : Δ (0 : E → ℝ) = 0 := InnerProductSpace.laplacian_const
  simp [heatCutoffLapDeriv₂, gradient, h0]

/-- Uniform smooth cutoff sequence predicate for `ψ ∈ C_c^∞(E)` on `[ε, T_max]`, bundling cutoff
tail bounds, 1st/2nd time derivatives, and uniform Gaussian domination. -/
def IsHeatCutoffSeq (ψ : E → ℝ) (ε T_max C α : ℝ) (χ : ℕ → E → ℝ) : Prop :=
  0 < C ∧ 0 < α ∧
    (∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (χ n) ∧ HasCompactSupport (χ n) ∧
      (∀ x : E, χ n x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x : E, x ∈ Metric.ball (0 : E) ((n : ℝ) + 1) → χ n x = 1)) ∧
    ∀ n : ℕ, ∀ u ∈ Set.Icc ε T_max,
      ContDiff ℝ (⊤ : ℕ∞) (fun x => χ n x * (heatKernel u ⋆ ψ) x) ∧
      HasCompactSupport (fun x => χ n x * (heatKernel u ⋆ ψ) x) ∧
      (∀ x : E, |(heatKernel u ⋆ ψ) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2)) ∧
      (∀ x : E, |(heatKernel u ⋆ Δ ψ) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2)) ∧
      (∀ x : E, |(heatKernel u ⋆ Δ (Δ ψ)) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2)) ∧
      (∀ x : E, |χ n x * (heatKernel u ⋆ ψ) x - (heatKernel u ⋆ ψ) x| ≤
        (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
          (fun y => C * Real.exp (-α * ‖y‖ ^ 2)) x) ∧
      (∀ x : E, |Δ (fun y => χ n y * (heatKernel u ⋆ ψ) y) x - (heatKernel u ⋆ Δ ψ) x| ≤
        (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
          (fun y => C * Real.exp (-α * ‖y‖ ^ 2)) x) ∧
      (∀ x : E,
        HasDerivAt (fun s => χ n x * (heatKernel s ⋆ ψ) x)
          (χ n x * (heatKernel u ⋆ Δ ψ) x) u ∧
        HasDerivAt (fun s => χ n x * (heatKernel s ⋆ Δ ψ) x)
          (χ n x * (heatKernel u ⋆ Δ (Δ ψ)) x) u ∧
        HasDerivAt (fun s => Δ (fun y => χ n y * (heatKernel s ⋆ ψ) y) x)
          (heatCutoffLapDeriv (χ n) ψ u x) u ∧
        HasDerivAt (fun s => heatCutoffLapDeriv (χ n) ψ s x)
          (heatCutoffLapDeriv₂ (χ n) ψ u x) u ∧
        |χ n x * (heatKernel u ⋆ ψ) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) ∧
        |Δ (fun y => χ n y * (heatKernel u ⋆ ψ) y) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) ∧
        |χ n x * (heatKernel u ⋆ Δ ψ) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) ∧
        |χ n x * (heatKernel u ⋆ Δ (Δ ψ)) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) ∧
        |heatCutoffLapDeriv (χ n) ψ u x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) ∧
        |heatCutoffLapDeriv₂ (χ n) ψ u x| ≤ C * Real.exp (-α * ‖x‖ ^ 2))

/-- Characterization equivalence for `IsHeatCutoffSeq`. -/
@[simp] theorem isHeatCutoffSeq_iff {ψ : E → ℝ} {ε T_max C α : ℝ} {χ : ℕ → E → ℝ} :
    IsHeatCutoffSeq ψ ε T_max C α χ ↔
      0 < C ∧ 0 < α ∧
        (∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (χ n) ∧ HasCompactSupport (χ n) ∧
          (∀ x : E, χ n x ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ x : E, x ∈ Metric.ball (0 : E) ((n : ℝ) + 1) → χ n x = 1)) ∧
        ∀ n : ℕ, ∀ u ∈ Set.Icc ε T_max,
          ContDiff ℝ (⊤ : ℕ∞) (fun x => χ n x * (heatKernel u ⋆ ψ) x) ∧
          HasCompactSupport (fun x => χ n x * (heatKernel u ⋆ ψ) x) ∧
          (∀ x : E, |(heatKernel u ⋆ ψ) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2)) ∧
          (∀ x : E, |(heatKernel u ⋆ Δ ψ) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2)) ∧
          (∀ x : E, |(heatKernel u ⋆ Δ (Δ ψ)) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2)) ∧
          (∀ x : E, |χ n x * (heatKernel u ⋆ ψ) x - (heatKernel u ⋆ ψ) x| ≤
            (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
              (fun y => C * Real.exp (-α * ‖y‖ ^ 2)) x) ∧
          (∀ x : E, |Δ (fun y => χ n y * (heatKernel u ⋆ ψ) y) x - (heatKernel u ⋆ Δ ψ) x| ≤
            (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
              (fun y => C * Real.exp (-α * ‖y‖ ^ 2)) x) ∧
          (∀ x : E,
            HasDerivAt (fun s => χ n x * (heatKernel s ⋆ ψ) x)
              (χ n x * (heatKernel u ⋆ Δ ψ) x) u ∧
            HasDerivAt (fun s => χ n x * (heatKernel s ⋆ Δ ψ) x)
              (χ n x * (heatKernel u ⋆ Δ (Δ ψ)) x) u ∧
            HasDerivAt (fun s => Δ (fun y => χ n y * (heatKernel s ⋆ ψ) y) x)
              (heatCutoffLapDeriv (χ n) ψ u x) u ∧
            HasDerivAt (fun s => heatCutoffLapDeriv (χ n) ψ s x)
              (heatCutoffLapDeriv₂ (χ n) ψ u x) u ∧
            |χ n x * (heatKernel u ⋆ ψ) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) ∧
            |Δ (fun y => χ n y * (heatKernel u ⋆ ψ) y) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) ∧
            |χ n x * (heatKernel u ⋆ Δ ψ) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) ∧
            |χ n x * (heatKernel u ⋆ Δ (Δ ψ)) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) ∧
            |heatCutoffLapDeriv (χ n) ψ u x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) ∧
            |heatCutoffLapDeriv₂ (χ n) ψ u x| ≤ C * Real.exp (-α * ‖x‖ ^ 2)) := Iff.rfl

private lemma exists_gaussian_bound_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {ε T_max C α α' : ℝ} (hC : 0 < C) (hα : α' ≤ α)
    (hB : ∀ u ∈ Set.Icc ε T_max, ∀ x : E, ‖(heatKernel u ⋆ g) x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2)) :
    ∀ u ∈ Set.Icc ε T_max, ∀ x : E, ‖(heatKernel u ⋆ g) x‖ ≤ C * Real.exp (-α' * ‖x‖ ^ 2) :=
  fun u hu x => (hB u hu x).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖x‖])) hC.le)

/-- **Existence of a single simultaneous smooth heat cutoff sequence** satisfying
`IsHeatCutoffSeq ψ ε T_max C α χ` for any `ψ ∈ C_c^∞(E)` and `0 < ε ≤ T_max`. -/
theorem exists_heatCutoff_timeDeriv_bounds {ψ : E → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {ε T_max : ℝ} (hε : 0 < ε) (hεT : ε ≤ T_max) :
    ∃ (χ : ℕ → E → ℝ) (C α : ℝ), IsHeatCutoffSeq ψ ε T_max C α χ := by
  obtain ⟨Cχ₀, hχ_ex⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  set Cχ : ℝ := max Cχ₀ 1
  have hCχ_pos : 0 < Cχ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  choose χ hχ_cd hχ_cs hχ_one hχ_zero hχ_fd hχ_lap hχ_Icc using
    fun n : ℕ => hχ_ex ((n : ℝ) + 1) (by positivity)
  have hψ1 : ContDiff ℝ (⊤ : ℕ∞) (Δ ψ) := hψ.laplacian (by simp)
  have hψ2 : ContDiff ℝ (⊤ : ℕ∞) (Δ (Δ ψ)) := hψ1.laplacian (by simp)
  have hψ3 : ContDiff ℝ (⊤ : ℕ∞) (Δ (Δ (Δ ψ))) := hψ2.laplacian (by simp)
  have hfd0 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have hfd1 : ContDiff ℝ (⊤ : ℕ∞) (Δ (fderiv ℝ ψ)) := hfd0.laplacian (by simp)
  have hfd2 : ContDiff ℝ (⊤ : ℕ∞) (Δ (Δ (fderiv ℝ ψ))) := hfd1.laplacian (by simp)
  have hc1 : HasCompactSupport (Δ ψ) := hcψ.laplacian
  have hc2 : HasCompactSupport (Δ (Δ ψ)) := hc1.laplacian
  have hc3 : HasCompactSupport (Δ (Δ (Δ ψ))) := hc2.laplacian
  have hcfd0 : HasCompactSupport (fderiv ℝ ψ) := hcψ.fderiv (𝕜 := ℝ)
  have hcfd1 : HasCompactSupport (Δ (fderiv ℝ ψ)) := hcfd0.laplacian
  have hcfd2 : HasCompactSupport (Δ (Δ (fderiv ℝ ψ))) := hcfd1.laplacian
  obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
  obtain ⟨M₁, hM₁⟩ := hfd0.continuous.bounded_above_of_compact_support hcfd0
  have hM₀' : ∀ x : E, |ψ x| ≤ M₀ := fun x => by simpa [Real.norm_eq_abs] using hM₀ x
  obtain ⟨C₀, hC₀, α₀, hα₀, hB₀⟩ :=
    exists_norm_heatKernel_conv_le_gaussian hψ.continuous hcψ hε hεT
  obtain ⟨C₁, hC₁, α₁, hα₁, hB₁⟩ :=
    exists_norm_heatKernel_conv_le_gaussian hψ1.continuous hc1 hε hεT
  obtain ⟨C₂, hC₂, α₂, hα₂, hB₂⟩ :=
    exists_norm_heatKernel_conv_le_gaussian hψ2.continuous hc2 hε hεT
  obtain ⟨C₃, hC₃, α₃, hα₃, hB₃⟩ :=
    exists_norm_heatKernel_conv_le_gaussian hψ3.continuous hc3 hε hεT
  obtain ⟨D₀, hD₀, β₀, hβ₀, hG₀⟩ :=
    exists_norm_heatKernel_conv_le_gaussian hfd0.continuous hcfd0 hε hεT
  obtain ⟨D₁, hD₁, β₁, hβ₁, hG₁⟩ :=
    exists_norm_heatKernel_conv_le_gaussian hfd1.continuous hcfd1 hε hεT
  obtain ⟨D₂, hD₂, β₂, hβ₂, hG₂⟩ :=
    exists_norm_heatKernel_conv_le_gaussian hfd2.continuous hcfd2 hε hεT
  set α : ℝ := min (min α₀ (min α₁ (min α₂ α₃))) (min β₀ (min β₁ β₂))
  have hα : 0 < α := lt_min (lt_min hα₀ (lt_min hα₁ (lt_min hα₂ hα₃)))
    (lt_min hβ₀ (lt_min hβ₁ hβ₂))
  have hα_a : α ≤ min α₀ (min α₁ (min α₂ α₃)) := min_le_left _ _
  have hα_b : α ≤ min β₀ (min β₁ β₂) := min_le_right _ _
  have hb0 := exists_gaussian_bound_mono hC₀ (hα_a.trans (min_le_left _ _)) hB₀
  have hb1 := exists_gaussian_bound_mono hC₁
    (hα_a.trans ((min_le_right _ _).trans (min_le_left _ _))) hB₁
  have hb2 := exists_gaussian_bound_mono hC₂
    (hα_a.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hB₂
  have hb3 := exists_gaussian_bound_mono hC₃
    (hα_a.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hB₃
  have hg0 := exists_gaussian_bound_mono hD₀ (hα_b.trans (min_le_left _ _)) hG₀
  have hg1 := exists_gaussian_bound_mono hD₁
    (hα_b.trans ((min_le_right _ _).trans (min_le_left _ _))) hG₁
  have hg2 := exists_gaussian_bound_mono hD₂
    (hα_b.trans ((min_le_right _ _).trans (min_le_right _ _))) hG₂
  set C : ℝ := Cχ * (C₀ + C₁ + C₂ + C₃ + 2 * (D₀ + D₁ + D₂)) + (C₀ + C₁ + C₂ + C₃)
  have hC : 0 < C := by positivity
  refine ⟨χ, C, α, hC, hα, fun n => ⟨hχ_cd n, hχ_cs n, hχ_Icc n, fun x hx =>
      (hχ_one n x (by simpa [Metric.mem_ball, dist_zero_right] using hx)).eq_of_nhds⟩,
    fun n u hu => ?_⟩
  have hu0 : 0 < u := hε.trans_le hu.1
  have hR_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hKu_cd (s : ℝ) (hs : 0 < s) : ContDiff ℝ (⊤ : ℕ∞) (heatKernel s ⋆ ψ) :=
    contDiff_heatKernel_convolution hs (ae_of_all _ hM₀)
  have hKu_lap (s : ℝ) (hs : 0 < s) : Δ (heatKernel s ⋆ ψ) = heatKernel s ⋆ Δ ψ :=
    hcψ.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_heatKernel hs).locallyIntegrable (hψ.of_le (by simp))
  have hKu_fd (s : ℝ) (hs : 0 < s) (x : E) :
      fderiv ℝ (heatKernel s ⋆ ψ) x = (heatKernel s ⋆ fderiv ℝ ψ) x :=
    ((hasFDerivAt_convolution_of_integrable_of_bdd (integrable_heatKernel hs)
      (fun y => (hψ.differentiable (by simp) y).hasFDerivAt)
      hψ.continuous hfd0.continuous hM₀' hM₁).1 x).fderiv
  have hlap_eq (s : ℝ) (hs : 0 < s) (x : E) :
      Δ (fun y => χ n y * (heatKernel s ⋆ ψ) y) x =
        χ n x * (heatKernel s ⋆ Δ ψ) x +
          2 * (heatKernel s ⋆ fderiv ℝ ψ) x (∇ (χ n) x) +
          (heatKernel s ⋆ ψ) x * Δ (χ n) x := by
    have hleib := ((hχ_cd n).of_le (by simp)).contDiffAt.laplacian_fun_mul
      ((hKu_cd s hs).of_le (by simp)).contDiffAt (x := x)
    rw [hleib, hKu_lap s hs]
    have hinner : ⟪∇ (χ n) x, ∇ (heatKernel s ⋆ ψ) x⟫_ℝ =
        (heatKernel s ⋆ fderiv ℝ ψ) x (∇ (χ n) x) := by
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, gradient,
        LinearIsometryEquiv.apply_symm_apply, hKu_fd s hs x]
    rw [hinner]
  have hfdχ (x : E) : ‖∇ (χ n) x‖ ≤ Cχ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    calc ‖fderiv ℝ (χ n) x‖ ≤ Cχ₀ / ((n : ℝ) + 1) := hχ_fd n x
      _ ≤ Cχ / ((n : ℝ) + 1) := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ Cχ / 1 := div_le_div_of_nonneg_left hCχ_pos.le zero_lt_one hR_ge1
      _ = Cχ := div_one Cχ
  have hlapχ (x : E) : |Δ (χ n) x| ≤ Cχ := by
    have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have h : |Δ (χ n) x| ≤ Cχ₀ / ((n : ℝ) + 1) ^ 2 := by simpa [Real.norm_eq_abs] using hχ_lap n x
    calc |Δ (χ n) x| ≤ Cχ₀ / ((n : ℝ) + 1) ^ 2 := h
      _ ≤ Cχ / ((n : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ Cχ / 1 := div_le_div_of_nonneg_left hCχ_pos.le zero_lt_one hsq
      _ = Cχ := div_one Cχ
  have hval0 (x : E) : |(heatKernel u ⋆ ψ) x| ≤ C₀ * Real.exp (-α * ‖x‖ ^ 2) := by
    simpa [Real.norm_eq_abs] using hb0 u hu x
  have hval1 (x : E) : |(heatKernel u ⋆ Δ ψ) x| ≤ C₁ * Real.exp (-α * ‖x‖ ^ 2) := by
    simpa [Real.norm_eq_abs] using hb1 u hu x
  have hval2 (x : E) : |(heatKernel u ⋆ Δ (Δ ψ)) x| ≤ C₂ * Real.exp (-α * ‖x‖ ^ 2) := by
    simpa [Real.norm_eq_abs] using hb2 u hu x
  have hval3 (x : E) : |(heatKernel u ⋆ Δ (Δ (Δ ψ))) x| ≤ C₃ * Real.exp (-α * ‖x‖ ^ 2) := by
    simpa [Real.norm_eq_abs] using hb3 u hu x
  have he_nn (x : E) : 0 ≤ Real.exp (-α * ‖x‖ ^ 2) := (Real.exp_pos _).le
  have hC0_le : C₀ ≤ C := by
    dsimp only [C]; nlinarith only [hCχ_pos, hC₀, hC₁, hC₂, hC₃, hD₀, hD₁, hD₂]
  have hC1_le : C₁ ≤ C := by
    dsimp only [C]; nlinarith only [hCχ_pos, hC₀, hC₁, hC₂, hC₃, hD₀, hD₁, hD₂]
  have hC2_le : C₂ ≤ C := by
    dsimp only [C]; nlinarith only [hCχ_pos, hC₀, hC₁, hC₂, hC₃, hD₀, hD₁, hD₂]
  refine ⟨(hχ_cd n).mul (hKu_cd u hu0), (hχ_cs n).mul_right,
    fun x => (hval0 x).trans (mul_le_mul_of_nonneg_right hC0_le (he_nn x)),
    fun x => (hval1 x).trans (mul_le_mul_of_nonneg_right hC1_le (he_nn x)),
    fun x => (hval2 x).trans (mul_le_mul_of_nonneg_right hC2_le (he_nn x)),
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ Metric.ball (0 : E) ((n : ℝ) + 1)
    · rw [Set.indicator_of_notMem (by simp [hx])]
      have h1 : χ n x = 1 :=
        (hχ_one n x (by simpa [Metric.mem_ball, dist_zero_right] using hx)).eq_of_nhds
      rw [h1, one_mul, sub_self, abs_zero]
    · rw [Set.indicator_of_mem hx]
      have h1sub : |χ n x - 1| ≤ 1 :=
        abs_le.2 ⟨by linarith only [(hχ_Icc n x).1], by linarith only [(hχ_Icc n x).2]⟩
      calc |χ n x * (heatKernel u ⋆ ψ) x - (heatKernel u ⋆ ψ) x|
          = |χ n x - 1| * |(heatKernel u ⋆ ψ) x| := by rw [← abs_mul]; congr 1; ring
        _ ≤ 1 * (C₀ * Real.exp (-α * ‖x‖ ^ 2)) :=
            mul_le_mul h1sub (hval0 x) (abs_nonneg _) zero_le_one
        _ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hC0_le (he_nn x)
  · by_cases hx : x ∈ Metric.ball (0 : E) ((n : ℝ) + 1)
    · rw [Set.indicator_of_notMem (by simp [hx])]
      have heq : (fun y => χ n y * (heatKernel u ⋆ ψ) y) =ᶠ[𝓝 x] (heatKernel u ⋆ ψ) := by
        filter_upwards [hχ_one n x (by simpa [Metric.mem_ball, dist_zero_right] using hx)]
          with y hy
        rw [hy, one_mul]
      rw [(InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds, hKu_lap u hu0,
        sub_self, abs_zero]
    · rw [Set.indicator_of_mem hx, hlap_eq u hu0 x]
      have h1sub : |χ n x - 1| ≤ 1 :=
        abs_le.2 ⟨by linarith only [(hχ_Icc n x).1], by linarith only [(hχ_Icc n x).2]⟩
      have hsp : χ n x * (heatKernel u ⋆ Δ ψ) x + 2 * (heatKernel u ⋆ fderiv ℝ ψ) x (∇ (χ n) x) +
          (heatKernel u ⋆ ψ) x * Δ (χ n) x - (heatKernel u ⋆ Δ ψ) x =
          (χ n x - 1) * (heatKernel u ⋆ Δ ψ) x + 2 * (heatKernel u ⋆ fderiv ℝ ψ) x (∇ (χ n) x) +
          (heatKernel u ⋆ ψ) x * Δ (χ n) x := by ring
      rw [hsp]
      have hfd_bd : |(heatKernel u ⋆ fderiv ℝ ψ) x (∇ (χ n) x)| ≤
          D₀ * Real.exp (-α * ‖x‖ ^ 2) * Cχ := by
        have h1 := ContinuousLinearMap.le_opNorm ((heatKernel u ⋆ fderiv ℝ ψ) x) (∇ (χ n) x)
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (mul_le_mul (hg0 u hu x) (hfdχ x) (norm_nonneg _) (by positivity))
      have htr := abs_add_le ((χ n x - 1) * (heatKernel u ⋆ Δ ψ) x +
        2 * (heatKernel u ⋆ fderiv ℝ ψ) x (∇ (χ n) x)) ((heatKernel u ⋆ ψ) x * Δ (χ n) x)
      have htr2 := abs_add_le ((χ n x - 1) * (heatKernel u ⋆ Δ ψ) x)
        (2 * (heatKernel u ⋆ fderiv ℝ ψ) x (∇ (χ n) x))
      have ha1 : |(χ n x - 1) * (heatKernel u ⋆ Δ ψ) x| ≤ C₁ * Real.exp (-α * ‖x‖ ^ 2) := by
        rw [abs_mul]
        calc |χ n x - 1| * |(heatKernel u ⋆ Δ ψ) x|
            ≤ 1 * (C₁ * Real.exp (-α * ‖x‖ ^ 2)) :=
              mul_le_mul h1sub (hval1 x) (abs_nonneg _) zero_le_one
          _ = C₁ * Real.exp (-α * ‖x‖ ^ 2) := one_mul _
      have ha2 : |2 * (heatKernel u ⋆ fderiv ℝ ψ) x (∇ (χ n) x)| ≤
          2 * (D₀ * Real.exp (-α * ‖x‖ ^ 2) * Cχ) := by
        rw [abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos]
        exact mul_le_mul_of_nonneg_left hfd_bd two_pos.le
      have ha3 : |(heatKernel u ⋆ ψ) x * Δ (χ n) x| ≤
          C₀ * Real.exp (-α * ‖x‖ ^ 2) * Cχ := by
        rw [abs_mul]; exact mul_le_mul (hval0 x) (hlapχ x) (abs_nonneg _) (by positivity)
      have hcoeff : C₁ + 2 * D₀ * Cχ + C₀ * Cχ ≤ C := by
        dsimp only [C]; nlinarith only [hCχ_pos, hC₀, hC₁, hC₂, hC₃, hD₀, hD₁, hD₂]
      have hlin : C₁ * Real.exp (-α * ‖x‖ ^ 2) + 2 * (D₀ * Real.exp (-α * ‖x‖ ^ 2) * Cχ) +
          C₀ * Real.exp (-α * ‖x‖ ^ 2) * Cχ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hcoeff (he_nn x)
        linarith only [hmul]
      linarith only [htr, htr2, ha1, ha2, ha3, hlin]
  · have hχ_abs : |χ n x| ≤ 1 := by
      rw [abs_of_nonneg (hχ_Icc n x).1]; exact (hχ_Icc n x).2
    have hd_ψ : HasDerivAt (fun s => (heatKernel s ⋆ ψ) x) ((heatKernel u ⋆ Δ ψ) x) u :=
      hasDerivAt_heatKernel_convolution_of_hasCompactSupport (hψ.of_le (by simp)) hcψ hu0 x
    have hd_ψ1 : HasDerivAt (fun s => (heatKernel s ⋆ Δ ψ) x) ((heatKernel u ⋆ Δ (Δ ψ)) x) u :=
      hasDerivAt_heatKernel_convolution_of_hasCompactSupport (hψ1.of_le (by simp)) hc1 hu0 x
    have hd_ψ2 : HasDerivAt (fun s => (heatKernel s ⋆ Δ (Δ ψ)) x)
        ((heatKernel u ⋆ Δ (Δ (Δ ψ))) x) u :=
      hasDerivAt_heatKernel_convolution_of_hasCompactSupport (hψ2.of_le (by simp)) hc2 hu0 x
    have hd_fd0 : HasDerivAt (fun s => (heatKernel s ⋆ fderiv ℝ ψ) x (∇ (χ n) x))
        ((heatKernel u ⋆ Δ (fderiv ℝ ψ)) x (∇ (χ n) x)) u :=
      (ContinuousLinearMap.apply ℝ ℝ (∇ (χ n) x)).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_heatKernel_convolution_of_hasCompactSupport (hfd0.of_le (by simp)) hcfd0 hu0 x)
    have hd_fd1 : HasDerivAt (fun s => (heatKernel s ⋆ Δ (fderiv ℝ ψ)) x (∇ (χ n) x))
        ((heatKernel u ⋆ Δ (Δ (fderiv ℝ ψ))) x (∇ (χ n) x)) u :=
      (ContinuousLinearMap.apply ℝ ℝ (∇ (χ n) x)).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_heatKernel_convolution_of_hasCompactSupport (hfd1.of_le (by simp)) hcfd1 hu0 x)
    have hd_lap : HasDerivAt (fun s => Δ (fun y => χ n y * (heatKernel s ⋆ ψ) y) x)
        (heatCutoffLapDeriv (χ n) ψ u x) u := by
      have hderiv := ((hd_ψ1.const_mul (χ n x)).add (hd_fd0.const_mul 2)).add
        (hd_ψ.mul_const (Δ (χ n) x))
      refine hderiv.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu0] with s hs
      exact hlap_eq s hs x
    have hd_lap2 : HasDerivAt (fun s => heatCutoffLapDeriv (χ n) ψ s x)
        (heatCutoffLapDeriv₂ (χ n) ψ u x) u :=
      ((hd_ψ2.const_mul (χ n x)).add (hd_fd1.const_mul 2)).add (hd_ψ1.mul_const (Δ (χ n) x))
    have hbd_lap (a₀ a₁ b₀ : ℝ) (f₀ f₁ : ℝ) (g₀ : E →L[ℝ] ℝ)
        (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
        (hf₀ : |f₀| ≤ a₀ * Real.exp (-α * ‖x‖ ^ 2))
        (hf₁ : |f₁| ≤ a₁ * Real.exp (-α * ‖x‖ ^ 2))
        (hg : ‖g₀‖ ≤ b₀ * Real.exp (-α * ‖x‖ ^ 2))
        (hsum : a₁ + 2 * b₀ * Cχ + a₀ * Cχ ≤ C) :
        |χ n x * f₁ + 2 * g₀ (∇ (χ n) x) + f₀ * Δ (χ n) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
      have h1 : |χ n x * f₁| ≤ a₁ * Real.exp (-α * ‖x‖ ^ 2) := by
        rw [abs_mul]
        calc |χ n x| * |f₁| ≤ 1 * (a₁ * Real.exp (-α * ‖x‖ ^ 2)) :=
              mul_le_mul hχ_abs hf₁ (abs_nonneg _) zero_le_one
          _ = a₁ * Real.exp (-α * ‖x‖ ^ 2) := one_mul _
      have h2 : |2 * g₀ (∇ (χ n) x)| ≤ 2 * (b₀ * Real.exp (-α * ‖x‖ ^ 2) * Cχ) := by
        rw [abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos]
        have hop := ContinuousLinearMap.le_opNorm g₀ (∇ (χ n) x)
        rw [Real.norm_eq_abs] at hop
        have hstep := hop.trans (mul_le_mul hg (hfdχ x) (norm_nonneg _)
          (mul_nonneg hb₀.le (he_nn x)))
        exact mul_le_mul_of_nonneg_left hstep two_pos.le
      have h3 : |f₀ * Δ (χ n) x| ≤ a₀ * Real.exp (-α * ‖x‖ ^ 2) * Cχ := by
        rw [abs_mul]
        exact mul_le_mul hf₀ (hlapχ x) (abs_nonneg _) (mul_nonneg ha₀.le (he_nn x))
      have htr := abs_add_le (χ n x * f₁ + 2 * g₀ (∇ (χ n) x)) (f₀ * Δ (χ n) x)
      have htr2 := abs_add_le (χ n x * f₁) (2 * g₀ (∇ (χ n) x))
      have hlin := mul_le_mul_of_nonneg_right hsum (he_nn x)
      linarith only [htr, htr2, h1, h2, h3, hlin]
    refine ⟨hd_ψ.const_mul (χ n x), hd_ψ1.const_mul (χ n x), hd_lap, hd_lap2,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_mul]
      calc |χ n x| * |(heatKernel u ⋆ ψ) x|
          ≤ 1 * (C₀ * Real.exp (-α * ‖x‖ ^ 2)) :=
            mul_le_mul hχ_abs (hval0 x) (abs_nonneg _) zero_le_one
        _ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hC0_le (he_nn x)
    · rw [hlap_eq u hu0 x]
      exact hbd_lap C₀ C₁ D₀ _ _ _ hC₀ hD₀ (hval0 x) (hval1 x) (hg0 u hu x)
        (by dsimp only [C]; nlinarith only [hCχ_pos, hC₀, hC₁, hC₂, hC₃, hD₀, hD₁, hD₂])
    · rw [abs_mul]
      calc |χ n x| * |(heatKernel u ⋆ Δ ψ) x|
          ≤ 1 * (C₁ * Real.exp (-α * ‖x‖ ^ 2)) :=
            mul_le_mul hχ_abs (hval1 x) (abs_nonneg _) zero_le_one
        _ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hC1_le (he_nn x)
    · rw [abs_mul]
      calc |χ n x| * |(heatKernel u ⋆ Δ (Δ ψ)) x|
          ≤ 1 * (C₂ * Real.exp (-α * ‖x‖ ^ 2)) :=
            mul_le_mul hχ_abs (hval2 x) (abs_nonneg _) zero_le_one
        _ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hC2_le (he_nn x)
    · exact hbd_lap C₁ C₂ D₁ _ _ _ hC₁ hD₁ (hval1 x) (hval2 x) (hg1 u hu x)
        (by dsimp only [C]; nlinarith only [hCχ_pos, hC₀, hC₁, hC₂, hC₃, hD₀, hD₁, hD₂])
    · exact hbd_lap C₂ C₃ D₂ _ _ _ hC₂ hD₂ (hval2 x) (hval3 x) (hg2 u hu x)
        (by dsimp only [C]; nlinarith only [hCχ_pos, hC₀, hC₁, hC₂, hC₃, hD₀, hD₁, hD₂])

private lemma abs_sub_le_of_hasDerivAt_Icc {a b K : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ u ∈ Set.Icc a b, HasDerivAt f (f' u) u)
    (hbd : ∀ u ∈ Set.Icc a b, |f' u| ≤ K) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc a b)
    (hu₂ : u₂ ∈ Set.Icc a b) : |f u₁ - f u₂| ≤ K * |u₁ - u₂| := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt)
    (fun u hu => by simpa [Real.norm_eq_abs] using hbd u hu) hu₂ hu₁
  simpa [Real.norm_eq_abs] using h

private lemma abs_taylor_le_of_hasDerivAt_Icc {a b K : ℝ} (hK : 0 ≤ K) {f f' f'' : ℝ → ℝ}
    (hd1 : ∀ u ∈ Set.Icc a b, HasDerivAt f (f' u) u)
    (hd2 : ∀ u ∈ Set.Icc a b, HasDerivAt f' (f'' u) u)
    (hbd : ∀ u ∈ Set.Icc a b, |f'' u| ≤ K) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc a b)
    (hu₂ : u₂ ∈ Set.Icc a b) : |(f u₁ - f u₂) - (u₁ - u₂) * f' u₂| ≤ K * |u₁ - u₂| ^ 2 := by
  let g (u : ℝ) : ℝ := f u - u * f' u₂
  let lo : ℝ := min u₁ u₂
  let hi : ℝ := max u₁ u₂
  have hsub : Set.Icc lo hi ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (le_min hu₁.1 hu₂.1) (max_le hu₁.2 hu₂.2)
  have hu1_in : u₁ ∈ Set.Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
  have hu2_in : u₂ ∈ Set.Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
  have hg_d : ∀ u ∈ Set.Icc lo hi, HasDerivAt g (f' u - f' u₂) u := fun u hu => by
    have hlin : HasDerivAt (fun x : ℝ => x * f' u₂) (f' u₂) u := by
      have h1 := (hasDerivAt_id' u).mul_const (f' u₂)
      rwa [one_mul] at h1
    exact (hd1 u (hsub hu)).fun_sub hlin
  have hg_bd : ∀ u ∈ Set.Icc lo hi, |f' u - f' u₂| ≤ K * |u₁ - u₂| := fun u hu => by
    have h1 := abs_sub_le_of_hasDerivAt_Icc hd2 hbd (hsub hu) hu₂
    have h2 : |u - u₂| ≤ |u₁ - u₂| := by
      rcases le_total u₁ u₂ with hle | hle
      · have hlo : lo = u₁ := min_eq_left hle
        have hhi : hi = u₂ := max_eq_right hle
        rw [hlo, hhi] at hu
        rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hu.1]
      · have hlo : lo = u₂ := min_eq_right hle
        have hhi : hi = u₁ := max_eq_left hle
        rw [hlo, hhi] at hu
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hu.2]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK)
  have h := abs_sub_le_of_hasDerivAt_Icc hg_d hg_bd hu1_in hu2_in
  have heq : g u₁ - g u₂ = (f u₁ - f u₂) - (u₁ - u₂) * f' u₂ := by dsimp only [g]; ring
  rw [heq] at h
  calc |(f u₁ - f u₂) - (u₁ - u₂) * f' u₂|
      ≤ K * |u₁ - u₂| * |u₁ - u₂| := h
    _ = K * |u₁ - u₂| ^ 2 := by ring

/-- First-order Lipschitz bound in `u` for `χ n · (K_u ⋆ ψ)` from `IsHeatCutoffSeq`. -/
theorem IsHeatCutoffSeq.abs_phi_sub_le {ψ : E → ℝ} {ε T_max C α : ℝ} {χ : ℕ → E → ℝ}
    (h : IsHeatCutoffSeq ψ ε T_max C α χ) (n : ℕ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc ε T_max) (hu₂ : u₂ ∈ Set.Icc ε T_max) (x : E) :
    |χ n x * (heatKernel u₁ ⋆ ψ) x - χ n x * (heatKernel u₂ ⋆ ψ) x| ≤
      C * Real.exp (-α * ‖x‖ ^ 2) * |u₁ - u₂| :=
  abs_sub_le_of_hasDerivAt_Icc
    (fun u hu => (h.2.2.2 n u hu).2.2.2.2.2.2.2 x |>.1)
    (fun u hu => (h.2.2.2 n u hu).2.2.2.2.2.2.2 x |>.2.2.2.2.2.2.1) hu₁ hu₂

/-- First-order Lipschitz bound in `u` for `Δ (χ n · (K_u ⋆ ψ))` from `IsHeatCutoffSeq`. -/
theorem IsHeatCutoffSeq.abs_lap_phi_sub_le {ψ : E → ℝ} {ε T_max C α : ℝ} {χ : ℕ → E → ℝ}
    (h : IsHeatCutoffSeq ψ ε T_max C α χ) (n : ℕ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc ε T_max) (hu₂ : u₂ ∈ Set.Icc ε T_max) (x : E) :
    |Δ (fun y => χ n y * (heatKernel u₁ ⋆ ψ) y) x -
        Δ (fun y => χ n y * (heatKernel u₂ ⋆ ψ) y) x| ≤
      C * Real.exp (-α * ‖x‖ ^ 2) * |u₁ - u₂| :=
  abs_sub_le_of_hasDerivAt_Icc
    (fun u hu => (h.2.2.2 n u hu).2.2.2.2.2.2.2 x |>.2.2.1)
    (fun u hu => (h.2.2.2 n u hu).2.2.2.2.2.2.2 x |>.2.2.2.2.2.2.2.2.1) hu₁ hu₂

/-- Second-order Taylor bound in `u` for `χ n · (K_u ⋆ ψ)` from `IsHeatCutoffSeq`. -/
theorem IsHeatCutoffSeq.abs_phi_taylor_le {ψ : E → ℝ} {ε T_max C α : ℝ} {χ : ℕ → E → ℝ}
    (h : IsHeatCutoffSeq ψ ε T_max C α χ) (n : ℕ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc ε T_max) (hu₂ : u₂ ∈ Set.Icc ε T_max) (x : E) :
    |(χ n x * (heatKernel u₁ ⋆ ψ) x - χ n x * (heatKernel u₂ ⋆ ψ) x) -
        (u₁ - u₂) * (χ n x * (heatKernel u₂ ⋆ Δ ψ) x)| ≤
      C * Real.exp (-α * ‖x‖ ^ 2) * |u₁ - u₂| ^ 2 :=
  abs_taylor_le_of_hasDerivAt_Icc (mul_nonneg h.1.le (Real.exp_pos _).le)
    (fun u hu => (h.2.2.2 n u hu).2.2.2.2.2.2.2 x |>.1)
    (fun u hu => (h.2.2.2 n u hu).2.2.2.2.2.2.2 x |>.2.1)
    (fun u hu => (h.2.2.2 n u hu).2.2.2.2.2.2.2 x |>.2.2.2.2.2.2.2.1) hu₁ hu₂

/-- Second-order Taylor bound in `u` for `Δ (χ n · (K_u ⋆ ψ))` from `IsHeatCutoffSeq`. -/
theorem IsHeatCutoffSeq.abs_lap_phi_taylor_le {ψ : E → ℝ} {ε T_max C α : ℝ} {χ : ℕ → E → ℝ}
    (h : IsHeatCutoffSeq ψ ε T_max C α χ) (n : ℕ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc ε T_max) (hu₂ : u₂ ∈ Set.Icc ε T_max) (x : E) :
    |(Δ (fun y => χ n y * (heatKernel u₁ ⋆ ψ) y) x -
          Δ (fun y => χ n y * (heatKernel u₂ ⋆ ψ) y) x) -
        (u₁ - u₂) * heatCutoffLapDeriv (χ n) ψ u₂ x| ≤
      C * Real.exp (-α * ‖x‖ ^ 2) * |u₁ - u₂| ^ 2 :=
  abs_taylor_le_of_hasDerivAt_Icc (mul_nonneg h.1.le (Real.exp_pos _).le)
    (fun u hu => (h.2.2.2 n u hu).2.2.2.2.2.2.2 x |>.2.2.1)
    (fun u hu => (h.2.2.2 n u hu).2.2.2.2.2.2.2 x |>.2.2.2.1)
    (fun u hu => (h.2.2.2 n u hu).2.2.2.2.2.2.2 x |>.2.2.2.2.2.2.2.2.2) hu₁ hu₂

/-- First-order Lipschitz bound in `u` for `K_u ⋆ ψ` from `IsHeatCutoffSeq` and `hψ`. -/
theorem IsHeatCutoffSeq.abs_heatConv_sub_le {ψ : E → ℝ} {ε T_max C α : ℝ} {χ : ℕ → E → ℝ}
    (h : IsHeatCutoffSeq ψ ε T_max C α χ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hε : 0 < ε) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc ε T_max) (hu₂ : u₂ ∈ Set.Icc ε T_max) (x : E) :
    |(heatKernel u₁ ⋆ ψ) x - (heatKernel u₂ ⋆ ψ) x| ≤
      C * Real.exp (-α * ‖x‖ ^ 2) * |u₁ - u₂| :=
  abs_sub_le_of_hasDerivAt_Icc
    (fun u hu => hasDerivAt_heatKernel_convolution_of_hasCompactSupport
      (hψ.of_le (by simp)) hcψ (hε.trans_le hu.1) x)
    (fun u hu => (h.2.2.2 0 u hu).2.2.2.1 x) hu₁ hu₂

/-- First-order Lipschitz bound in `u` for `K_u ⋆ Δ ψ` from `IsHeatCutoffSeq` and `hψ`. -/
theorem IsHeatCutoffSeq.abs_heatConv_lap_sub_le {ψ : E → ℝ} {ε T_max C α : ℝ} {χ : ℕ → E → ℝ}
    (h : IsHeatCutoffSeq ψ ε T_max C α χ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hε : 0 < ε) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc ε T_max) (hu₂ : u₂ ∈ Set.Icc ε T_max) (x : E) :
    |(heatKernel u₁ ⋆ Δ ψ) x - (heatKernel u₂ ⋆ Δ ψ) x| ≤
      C * Real.exp (-α * ‖x‖ ^ 2) * |u₁ - u₂| := by
  have hψ1 : ContDiff ℝ (⊤ : ℕ∞) (Δ ψ) := hψ.laplacian (by simp)
  exact abs_sub_le_of_hasDerivAt_Icc
    (fun u hu => hasDerivAt_heatKernel_convolution_of_hasCompactSupport
      (hψ1.of_le (by simp)) hcψ.laplacian (hε.trans_le hu.1) x)
    (fun u hu => (h.2.2.2 0 u hu).2.2.2.2.1 x) hu₁ hu₂

end HeatCutoffBounds

end ProbabilityTheory
