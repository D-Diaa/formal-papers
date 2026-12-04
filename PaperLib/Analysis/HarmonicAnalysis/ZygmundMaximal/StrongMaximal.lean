module

public import PaperLib.Analysis.HarmonicAnalysis.ZygmundMaximal.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Strong Maximal Inequalities via Exact 1D Doob Bounds and Three-Lattice Covering

This module proves quantitative `L^p` (`1 < p`) and `L^2` bounds for multiparameter dyadic and
axis-parallel maximal operators on `Fin d → ℝ`:

1. **Exact 1D Doob maximal inequality (`MeasureTheory.shiftedDyadicMaximal1D`)**:
   Bridging 1D shifted dyadic intervals on `ℝ` to `MeasureTheory.shiftedDyadicMaximal` on
   `Fin 1 → ℝ`, we obtain the weak `(1, 1)` inequality at truncated levels
   (`MeasureTheory.mul_volume_lt_shiftedDyadicMaximal1D_trunc_le`), a priori `L^p` finiteness
   (`MeasureTheory.lintegral_rpow_shiftedDyadicMaximal1D_lt_top`), and by layer cake, Tonelli,
   Hölder, and cancellation the **exact Doob inequality** with sharp constant `p / (p - 1)`:
   `eLpNorm (shiftedDyadicMaximal1D ω u) (ENNReal.ofReal p) volume ≤`
   `ENNReal.ofReal (p / (p - 1)) * eLpNorm u (ENNReal.ofReal p) volume`.
2. **Coordinate-iterated `d`-dimensional Doob inequality
   (`MeasureTheory.eLpNorm_geometricMaximal_shiftedDyadicRectangles_le`)**:
   Splitting `Fin (n + 1) → ℝ` into `ℝ × (Fin n → ℝ)` via
   `MeasurableEquiv.piFinSuccAbove`, induction on `d` yields for every `ω : Fin d → Fin 3` and
   `1 < p` the exact tensorized bound with constant `(p / (p - 1)) ^ d`, specializing at `ω = 0`
   to `dyadicRectangles d` (`MeasureTheory.eLpNorm_geometricMaximal_dyadicRectangles_le`, and
   at `p = 2` with `L^2` constant `2 ^ d`,
   `MeasureTheory.eLpNorm_geometricMaximal_dyadicRectangles_two_le`).
3. **Strong maximal `L^p` and `L^2` inequalities for `axisParallelRectangles d`**:
   Covering every axis-parallel rectangle by a shifted dyadic rectangle of at most `6 ^ d` times
   its volume (`MeasureTheory.exists_shiftedDyadicRectangle_superset_of_isAxisParallelRectangle`)
   and reducing the uncountable family `axisParallelRectangles d` to rational open boxes
   (`MeasureTheory.rationalOpenRectangles d`) for Borel measurability, we establish:
   * Pointwise domination
     (`MeasureTheory.geometricMaximal_axisParallelRectangles_le_iSup_shiftedDyadic`)
   * Strong `(p, p)` bound with constant `(18 * (p / (p - 1))) ^ d`
     (`MeasureTheory.eLpNorm_geometricMaximal_axisParallelRectangles_le`)
   * Explicit `L^2` bound (`MeasureTheory.eLpNorm_strongMaximal_two_le`) and indicator superlevel
     estimate (`MeasureTheory.measure_gt_strongMaximal_indicator_le` with
     `432 ^ d = (6 ^ 2 * 3 * 2 ^ 2) ^ d`).

## Main declarations

* `MeasureTheory.shiftedDyadicMaximal1D`, `MeasureTheory.shiftedDyadicMaximal1DTrunc`
* `MeasureTheory.mul_volume_lt_shiftedDyadicMaximal1D_trunc_le`,
  `MeasureTheory.lintegral_rpow_shiftedDyadicMaximal1D_lt_top`,
  `MeasureTheory.lintegral_rpow_shiftedDyadicMaximal1D_le`,
  `MeasureTheory.eLpNorm_shiftedDyadicMaximal1D_le`
* `MeasureTheory.eLpNorm_geometricMaximal_shiftedDyadicRectangles_le`,
  `MeasureTheory.eLpNorm_geometricMaximal_shiftedDyadicRectangles_real_le`,
  `MeasureTheory.eLpNorm_geometricMaximal_dyadicRectangles_le`,
  `MeasureTheory.eLpNorm_geometricMaximal_dyadicRectangles_two_le`
* `MeasureTheory.rationalOpenRectangles`,
  `MeasureTheory.measurable_geometricMaximal_axisParallelRectangles`,
  `MeasureTheory.geometricMaximal_axisParallelRectangles_le_iSup_shiftedDyadic`,
  `MeasureTheory.eLpNorm_geometricMaximal_axisParallelRectangles_le`,
  `MeasureTheory.eLpNorm_strongMaximal_two_le`,
  `MeasureTheory.measure_gt_strongMaximal_indicator_le`
-/

open Set Filter MeasureTheory Function Topology
open scoped ENNReal NNReal

namespace MeasureTheory

@[expose] public section

/-! ### 0. General Helpers for `geometricMaximal` and `shiftedDyadicRectangles` -/

section Helpers

/-- Almost everywhere equal functions have identical `geometricMaximal` functions everywhere. -/
theorem geometricMaximal_congr_ae {α E : Type*} [MeasurableSpace α] [ENorm E]
    {μ : Measure α} {ℰ : Set (Set α)} {f g : α → E} (hfg : f =ᵐ[μ] g) :
    geometricMaximal μ ℰ f = geometricMaximal μ ℰ g := by
  ext x
  simp only [geometricMaximal_def]
  refine iSup_congr fun R ↦ iSup_congr fun _ ↦ ?_
  by_cases hx : x ∈ R
  · simp only [indicator_of_mem hx, setLAverage_eq]
    have hnorm : (fun y ↦ ‖f y‖ₑ) =ᵐ[μ.restrict R] fun y ↦ ‖g y‖ₑ :=
      (ae_restrict_of_ae hfg).mono fun _ hy ↦ congrArg eNorm hy
    rw [lintegral_congr_ae hnorm]
  · simp [indicator_of_notMem hx]

/-- Replacing `f` by `fun y ↦ ‖f y‖ₑ` does not change `geometricMaximal`. -/
theorem geometricMaximal_enorm {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (ℰ : Set (Set α)) (f : α → E) :
    geometricMaximal μ ℰ (fun y ↦ ‖f y‖ₑ) = geometricMaximal μ ℰ f := by
  ext x
  simp only [geometricMaximal_def, eNorm_eq_self]

/-- Every `ω`-shifted dyadic rectangle family in `Fin d → ℝ` is countable. -/
theorem countable_shiftedDyadicRectangles (d : ℕ) (ω : Fin d → Fin 3) :
    (shiftedDyadicRectangles ω).Countable := by
  have hsub : shiftedDyadicRectangles ω =
      Set.range fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ shiftedDyadicRectangle ω p.1 p.2 := by
    ext R
    simp only [mem_shiftedDyadicRectangles, mem_range, Prod.exists, eq_comm]
  rw [hsub]
  exact Set.countable_range _

/-- The `0`-shifted dyadic rectangle family equals `dyadicRectangles d`. -/
theorem shiftedDyadicRectangles_zero (d : ℕ) :
    shiftedDyadicRectangles (fun _ : Fin d ↦ (0 : Fin 3)) = dyadicRectangles d := by
  ext R
  simp only [mem_shiftedDyadicRectangles, mem_dyadicRectangles, shiftedDyadicRectangle_zero]

/-- Every shifted dyadic rectangle has positive Lebesgue measure. -/
theorem volume_shiftedDyadicRectangle_pos {d : ℕ} (ω : Fin d → Fin 3) (k m : Fin d → ℤ) :
    0 < volume (shiftedDyadicRectangle ω k m) := by
  rw [volume_shiftedDyadicRectangle, pos_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (ENNReal.ofReal_pos.2 (zpow_pos two_pos (k i))).ne'

/-- Every shifted dyadic rectangle has finite Lebesgue measure. -/
theorem volume_shiftedDyadicRectangle_ne_top {d : ℕ} (ω : Fin d → Fin 3) (k m : Fin d → ℤ) :
    volume (shiftedDyadicRectangle ω k m) ≠ ⊤ := by
  rw [volume_shiftedDyadicRectangle]
  exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

/-- Pointwise measurability of `geometricMaximal volume (shiftedDyadicRectangles ω) f` for any
function `f`. -/
theorem measurable_geometricMaximal_shiftedDyadicRectangles {d : ℕ} (ω : Fin d → Fin 3)
    {E : Type*} [ENorm E] (f : (Fin d → ℝ) → E) :
    Measurable (geometricMaximal volume (shiftedDyadicRectangles ω) f) :=
  measurable_geometricMaximal volume (countable_shiftedDyadicRectangles d ω)
    (fun _ hR ↦ by rcases hR with ⟨k, m, rfl⟩; exact measurableSet_shiftedDyadicRectangle ω k m) f

private lemma eLpNorm_le_of_aestronglyMeasurable_lintegral {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ContinuousENorm E] {μ : Measure α} {v : α → ℝ≥0∞} {f : α → E}
    (hv : Measurable v) {c p : ℝ} (hc : 0 < c) (hp : 1 < p)
    (h : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ →
      ∫⁻ x, v x ^ p ∂μ ≤ ENNReal.ofReal (c ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) :
    eLpNorm v (ENNReal.ofReal p) μ ≤ ENNReal.ofReal c * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hf : AEStronglyMeasurable f μ
  · rw [← eLpNorm_eNorm f hf]
    have hbound := h hf.eNorm
    have he := TauCeti.eLpNorm_le_eLpNorm_of_lintegral_rpow_le (μ := μ) (ν := μ)
      (v := v) (w := fun x ↦ ‖f x‖ₑ) hc.le (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
      hv.aestronglyMeasurable
    simp only [ENNReal.toReal_ofReal hp0.le, eNorm_eq_self] at he
    exact he hbound
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    exact le_top

end Helpers

/-! ### 1. Exact 1D Doob Maximal Inequality -/

section OneDimDoob

/-- The 1D shifted dyadic maximal operator on `ℝ` associated to shift `ω : Fin 3`. -/
noncomputable def shiftedDyadicMaximal1D (ω : Fin 3) (u : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  geometricMaximal volume {I | ∃ k m, I = shiftedDyadicInterval ω k m} u x

lemma shiftedDyadicMaximal1D_def (ω : Fin 3) (u : ℝ → ℝ≥0∞) (x : ℝ) :
    shiftedDyadicMaximal1D ω u x =
      geometricMaximal volume {I | ∃ k m, I = shiftedDyadicInterval ω k m} u x := rfl

@[simp]
theorem shiftedDyadicMaximal1D_zero (ω : Fin 3) (x : ℝ) :
    shiftedDyadicMaximal1D ω 0 x = 0 := by
  rw [shiftedDyadicMaximal1D_def, geometricMaximal_def]
  refine le_antisymm (iSup₂_le fun R _ ↦ ?_) zero_le
  by_cases hx : x ∈ R <;> simp [hx]

/-- The level-truncated 1D shifted dyadic maximal operator over levels `k ≤ N`. -/
noncomputable def shiftedDyadicMaximal1DTrunc (ω : Fin 3) (N : ℤ) (u : ℝ → ℝ≥0∞) (x : ℝ) :
    ℝ≥0∞ :=
  geometricMaximal volume {I | ∃ k m, k ≤ N ∧ I = shiftedDyadicInterval ω k m} u x

lemma shiftedDyadicMaximal1DTrunc_def (ω : Fin 3) (N : ℤ) (u : ℝ → ℝ≥0∞) (x : ℝ) :
    shiftedDyadicMaximal1DTrunc ω N u x =
      geometricMaximal volume {I | ∃ k m, k ≤ N ∧ I = shiftedDyadicInterval ω k m} u x := rfl

@[simp]
theorem shiftedDyadicMaximal1DTrunc_zero (ω : Fin 3) (N : ℤ) (x : ℝ) :
    shiftedDyadicMaximal1DTrunc ω N 0 x = 0 := by
  rw [shiftedDyadicMaximal1DTrunc_def, geometricMaximal_def]
  refine le_antisymm (iSup₂_le fun R _ ↦ ?_) zero_le
  by_cases hx : x ∈ R <;> simp [hx]

/-- The family of 1D shifted dyadic intervals for a given shift `ω` is countable. -/
theorem countable_shiftedDyadicIntervals (ω : Fin 3) :
    ({I : Set ℝ | ∃ k m, I = shiftedDyadicInterval ω k m}).Countable := by
  have hsub : {I : Set ℝ | ∃ k m, I = shiftedDyadicInterval ω k m} =
      Set.range fun p : ℤ × ℤ ↦ shiftedDyadicInterval ω p.1 p.2 := by
    ext I
    simp [eq_comm]
  rw [hsub]
  exact Set.countable_range _

/-- `shiftedDyadicMaximal1D ω u` is Borel measurable for every `u : ℝ → ℝ≥0∞`. -/
theorem measurable_shiftedDyadicMaximal1D (ω : Fin 3) (u : ℝ → ℝ≥0∞) :
    Measurable (shiftedDyadicMaximal1D ω u) :=
  measurable_geometricMaximal volume (countable_shiftedDyadicIntervals ω)
    (fun _ hI ↦ by rcases hI with ⟨k, m, rfl⟩; exact measurableSet_shiftedDyadicInterval ω k m) u

/-- `shiftedDyadicMaximal1DTrunc ω N u` is Borel measurable for every `u : ℝ → ℝ≥0∞`. -/
theorem measurable_shiftedDyadicMaximal1DTrunc (ω : Fin 3) (N : ℤ) (u : ℝ → ℝ≥0∞) :
    Measurable (shiftedDyadicMaximal1DTrunc ω N u) :=
  measurable_geometricMaximal volume
    ((countable_shiftedDyadicIntervals ω).mono
      fun _ hI ↦ by rcases hI with ⟨k, m, _, rfl⟩; exact ⟨k, m, rfl⟩)
    (fun _ hI ↦ by rcases hI with ⟨k, m, _, rfl⟩; exact measurableSet_shiftedDyadicInterval ω k m) u

/-- The average of `u` over a 1D shifted dyadic interval containing `x` is bounded by
`shiftedDyadicMaximal1D ω u x`. -/
theorem setLAverage_le_shiftedDyadicMaximal1D (ω : Fin 3) (u : ℝ → ℝ≥0∞) {k m : ℤ} {x : ℝ}
    (hx : x ∈ shiftedDyadicInterval ω k m) :
    ⨍⁻ y in shiftedDyadicInterval ω k m, u y ∂volume ≤ shiftedDyadicMaximal1D ω u x := by
  have h := setLAverage_le_geometricMaximal (μ := volume)
    (ℰ := {I | ∃ k m, I = shiftedDyadicInterval ω k m}) (f := u) ⟨k, m, rfl⟩ hx
  simpa only [shiftedDyadicMaximal1D, eNorm_eq_self] using h

/-- Monotonicity of `shiftedDyadicMaximal1DTrunc` in the level cap `N`. -/
theorem shiftedDyadicMaximal1DTrunc_mono_level (ω : Fin 3) (u : ℝ → ℝ≥0∞) {N₁ N₂ : ℤ}
    (hN : N₁ ≤ N₂) (x : ℝ) :
    shiftedDyadicMaximal1DTrunc ω N₁ u x ≤ shiftedDyadicMaximal1DTrunc ω N₂ u x :=
  geometricMaximal_mono_family volume
    (fun _ hI ↦ by rcases hI with ⟨k, m, hk, rfl⟩; exact ⟨k, m, hk.trans hN, rfl⟩) u x

/-- The truncated 1D maximal operator is bounded by the full 1D maximal operator. -/
theorem shiftedDyadicMaximal1DTrunc_le_shiftedDyadicMaximal1D (ω : Fin 3) (N : ℤ)
    (u : ℝ → ℝ≥0∞) (x : ℝ) :
    shiftedDyadicMaximal1DTrunc ω N u x ≤ shiftedDyadicMaximal1D ω u x :=
  geometricMaximal_mono_family volume
    (fun _ hI ↦ by rcases hI with ⟨k, m, _, rfl⟩; exact ⟨k, m, rfl⟩) u x

/-- Pointwise convergence of the level-truncated 1D maximal operator to the full 1D maximal
operator. -/
theorem iSup_nat_shiftedDyadicMaximal1DTrunc (ω : Fin 3) (u : ℝ → ℝ≥0∞) (x : ℝ) :
    ⨆ n : ℕ, shiftedDyadicMaximal1DTrunc ω (n : ℤ) u x = shiftedDyadicMaximal1D ω u x := by
  refine le_antisymm
    (iSup_le fun n ↦ shiftedDyadicMaximal1DTrunc_le_shiftedDyadicMaximal1D ω n u x) ?_
  refine iSup₂_le fun I ⟨k, m, hI⟩ ↦ ?_
  subst hI
  refine le_iSup_of_le k.toNat ?_
  exact le_iSup₂_of_le (shiftedDyadicInterval ω k m) ⟨k, m, by omega, rfl⟩ le_rfl

private lemma setLIntegral_shiftedDyadicCube_finOne (ω : Fin 3) (k m : ℤ) (u : ℝ → ℝ≥0∞) :
    ∫⁻ z in shiftedDyadicCube (fun _ : Fin 1 ↦ ω) k (fun _ : Fin 1 ↦ m), u (z 0) ∂volume =
      ∫⁻ y in shiftedDyadicInterval ω k m, u y ∂volume := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have mp : MeasurePreserving e.symm volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : e.symm ⁻¹' shiftedDyadicCube (fun _ : Fin 1 ↦ ω) k (fun _ : Fin 1 ↦ m) =
      shiftedDyadicInterval ω k m := by
    rw [shiftedDyadicInterval_eq_preimage_shiftedDyadicCube]
    rfl
  calc ∫⁻ z in shiftedDyadicCube (fun _ : Fin 1 ↦ ω) k (fun _ : Fin 1 ↦ m), u (z 0) ∂volume
      = ∫⁻ z, (shiftedDyadicCube (fun _ : Fin 1 ↦ ω) k (fun _ : Fin 1 ↦ m)).indicator
          (fun z ↦ u (z 0)) z ∂volume :=
        (lintegral_indicator (measurableSet_shiftedDyadicCube _ _ _) _).symm
    _ = ∫⁻ y, ((shiftedDyadicCube (fun _ : Fin 1 ↦ ω) k (fun _ : Fin 1 ↦ m)).indicator
          (fun z ↦ u (z 0))) (e.symm y) ∂volume :=
        (mp.lintegral_comp_emb e.symm.measurableEmbedding _).symm
    _ = ∫⁻ y, (shiftedDyadicInterval ω k m).indicator u y ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : e.symm y ∈ shiftedDyadicCube (fun _ : Fin 1 ↦ ω) k (fun _ : Fin 1 ↦ m)
        · have hy' : y ∈ shiftedDyadicInterval ω k m := by rwa [← hpre]
          rw [indicator_of_mem hy, indicator_of_mem hy']
          rfl
        · have hy' : y ∉ shiftedDyadicInterval ω k m := by rwa [← hpre]
          rw [indicator_of_notMem hy, indicator_of_notMem hy']
    _ = ∫⁻ y in shiftedDyadicInterval ω k m, u y ∂volume :=
        lintegral_indicator (measurableSet_shiftedDyadicInterval ω k m) _

private lemma setLAverage_shiftedDyadicCube_finOne (ω : Fin 3) (k m : ℤ) (u : ℝ → ℝ≥0∞) :
    ⨍⁻ z in shiftedDyadicCube (fun _ : Fin 1 ↦ ω) k (fun _ : Fin 1 ↦ m), u (z 0) ∂volume =
      ⨍⁻ y in shiftedDyadicInterval ω k m, u y ∂volume := by
  have hvol : volume (shiftedDyadicCube (fun _ : Fin 1 ↦ ω) k (fun _ : Fin 1 ↦ m)) =
      volume (shiftedDyadicInterval ω k m) := by
    rw [volume_shiftedDyadicCube, volume_shiftedDyadicInterval, Fintype.card_fin, pow_one]
  rw [setLAverage_eq, setLAverage_eq, setLIntegral_shiftedDyadicCube_finOne, hvol]

/-- Identification of `shiftedDyadicMaximal1D` with `shiftedDyadicMaximal` on `Fin 1 → ℝ`. -/
theorem shiftedDyadicMaximal1D_eq_shiftedDyadicMaximal (ω : Fin 3) (u : ℝ → ℝ≥0∞) (x : ℝ) :
    shiftedDyadicMaximal1D ω u x =
      shiftedDyadicMaximal (fun _ : Fin 1 ↦ ω) volume (fun y ↦ u (y 0)) (fun _ ↦ x) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun I ⟨k, m, hI⟩ ↦ ?_
    subst hI
    by_cases hx : x ∈ shiftedDyadicInterval ω k m
    · rw [indicator_of_mem hx]
      simp only [eNorm_eq_self]
      have hx' : (fun _ : Fin 1 ↦ x) ∈
          shiftedDyadicCube (fun _ : Fin 1 ↦ ω) k (fun _ : Fin 1 ↦ m) := by
        simpa only [shiftedDyadicInterval_eq_preimage_shiftedDyadicCube, mem_preimage] using hx
      have hidx : shiftedDyadicIndex (fun _ : Fin 1 ↦ ω) k (fun _ ↦ x) = fun _ ↦ m :=
        mem_shiftedDyadicCube.1 hx'
      rw [← setLAverage_shiftedDyadicCube_finOne, ← hidx]
      exact le_iSup (fun k ↦ ⨍⁻ y in shiftedDyadicCube (fun _ : Fin 1 ↦ ω) k
        (shiftedDyadicIndex (fun _ : Fin 1 ↦ ω) k (fun _ ↦ x)), u (y 0) ∂volume) k
    · simp [indicator_of_notMem hx]
  · refine iSup_le fun k ↦ ?_
    let m : ℤ := shiftedDyadicIndex (fun _ : Fin 1 ↦ ω) k (fun _ ↦ x) 0
    have hidx : shiftedDyadicIndex (fun _ : Fin 1 ↦ ω) k (fun _ ↦ x) = fun _ ↦ m := by
      ext i
      rw [Fin.eq_zero i]
    rw [hidx, setLAverage_shiftedDyadicCube_finOne]
    have hx : x ∈ shiftedDyadicInterval ω k m := by
      rw [shiftedDyadicInterval_eq_preimage_shiftedDyadicCube, mem_preimage,
        mem_shiftedDyadicCube]
      exact hidx
    exact setLAverage_le_shiftedDyadicMaximal1D ω u hx

/-- Identification of `shiftedDyadicMaximal1DTrunc` with `shiftedDyadicMaximalTrunc` on
`Fin 1 → ℝ`. -/
theorem shiftedDyadicMaximal1DTrunc_eq_shiftedDyadicMaximalTrunc (ω : Fin 3) (N : ℤ)
    (u : ℝ → ℝ≥0∞) (x : ℝ) :
    shiftedDyadicMaximal1DTrunc ω N u x =
      shiftedDyadicMaximalTrunc (fun _ : Fin 1 ↦ ω) volume N (fun y ↦ u (y 0)) (fun _ ↦ x) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun I ⟨k, m, hkN, hI⟩ ↦ ?_
    subst hI
    by_cases hx : x ∈ shiftedDyadicInterval ω k m
    · rw [indicator_of_mem hx]
      simp only [eNorm_eq_self]
      have hx' : (fun _ : Fin 1 ↦ x) ∈
          shiftedDyadicCube (fun _ : Fin 1 ↦ ω) k (fun _ : Fin 1 ↦ m) := by
        simpa only [shiftedDyadicInterval_eq_preimage_shiftedDyadicCube, mem_preimage] using hx
      have hidx : shiftedDyadicIndex (fun _ : Fin 1 ↦ ω) k (fun _ ↦ x) = fun _ ↦ m :=
        mem_shiftedDyadicCube.1 hx'
      rw [← setLAverage_shiftedDyadicCube_finOne, ← hidx]
      exact le_iSup₂_of_le k hkN le_rfl
    · simp [indicator_of_notMem hx]
  · refine iSup₂_le fun k hkN ↦ ?_
    let m : ℤ := shiftedDyadicIndex (fun _ : Fin 1 ↦ ω) k (fun _ ↦ x) 0
    have hidx : shiftedDyadicIndex (fun _ : Fin 1 ↦ ω) k (fun _ ↦ x) = fun _ ↦ m := by
      ext i
      rw [Fin.eq_zero i]
    rw [hidx, setLAverage_shiftedDyadicCube_finOne]
    have hx : x ∈ shiftedDyadicInterval ω k m := by
      rw [shiftedDyadicInterval_eq_preimage_shiftedDyadicCube, mem_preimage,
        mem_shiftedDyadicCube]
      exact hidx
    refine le_iSup₂_of_le (shiftedDyadicInterval ω k m) ⟨k, m, hkN, rfl⟩ ?_
    rw [indicator_of_mem hx]
    simp only [eNorm_eq_self, le_rfl]

/-- **1D weak type `(1, 1)` bound** on the superlevel set itself for the level-truncated 1D shifted
dyadic maximal operator, with constant `1`. -/
theorem mul_volume_lt_shiftedDyadicMaximal1D_trunc_le (ω : Fin 3) (N : ℤ)
    (u : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    t * volume {x | t < shiftedDyadicMaximal1DTrunc ω N u x} ≤
      ∫⁻ x in {x | t < shiftedDyadicMaximal1DTrunc ω N u x}, u x ∂volume := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have mp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  let S₁ : Set ℝ := {x | t < shiftedDyadicMaximal1DTrunc ω N u x}
  let S₂ : Set (Fin 1 → ℝ) :=
    {y | t < shiftedDyadicMaximalTrunc (fun _ : Fin 1 ↦ ω) volume N (fun z ↦ u (z 0)) y}
  have hpre : e ⁻¹' S₁ = S₂ := by
    ext y
    have hy : (fun _ : Fin 1 ↦ y 0) = y := funext fun i ↦ congrArg y (Fin.eq_zero i).symm
    have hdef : e y = y 0 := rfl
    simp only [S₁, S₂, mem_preimage, mem_ofPred_eq, hdef,
      shiftedDyadicMaximal1DTrunc_eq_shiftedDyadicMaximalTrunc]
    rw [hy]
  have hS₁ : MeasurableSet S₁ :=
    measurableSet_lt measurable_const (measurable_shiftedDyadicMaximal1DTrunc ω N u)
  have hS₂ : MeasurableSet S₂ := by
    rw [← hpre]
    exact hS₁.preimage e.measurable
  have hvol : volume S₁ = volume S₂ := by
    rw [← hpre, mp.measure_preimage hS₁.nullMeasurableSet]
  have hint : ∫⁻ x in S₁, u x ∂volume = ∫⁻ y in S₂, u (y 0) ∂volume := by
    calc ∫⁻ x in S₁, u x ∂volume
        = ∫⁻ x, S₁.indicator u x ∂volume := (lintegral_indicator hS₁ _).symm
      _ = ∫⁻ y, (S₁.indicator u) (e y) ∂volume :=
          (mp.lintegral_comp_emb e.measurableEmbedding _).symm
      _ = ∫⁻ y, S₂.indicator (fun z ↦ u (z 0)) y ∂volume := by
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : e y ∈ S₁
          · have hy' : y ∈ S₂ := by rwa [← hpre]
            rw [indicator_of_mem hy, indicator_of_mem hy']
            rfl
          · have hy' : y ∉ S₂ := by rwa [← hpre]
            rw [indicator_of_notMem hy, indicator_of_notMem hy']
      _ = ∫⁻ y in S₂, u (y 0) ∂volume := lintegral_indicator hS₂ _
  rw [hvol, hint]
  exact mul_measure_lt_shiftedDyadicMaximalTrunc_le (fun _ : Fin 1 ↦ ω) volume N
    (fun z ↦ u (z 0)) t

/-- **A priori `L^p` finiteness** (`1 < p`) for the 1D shifted dyadic maximal operator when
`∫⁻ u ^ p < ⊤`. -/
theorem lintegral_rpow_shiftedDyadicMaximal1D_lt_top (ω : Fin 3) {u : ℝ → ℝ≥0∞}
    (hu : AEMeasurable u volume) {p : ℝ} (hp : 1 < p)
    (hu_fin : ∫⁻ x, u x ^ p ∂volume < ⊤) :
    ∫⁻ x, shiftedDyadicMaximal1D ω u x ^ p ∂volume < ⊤ := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have mp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hu' : AEMeasurable (fun y : Fin 1 → ℝ ↦ u (y 0)) volume :=
    hu.comp_quasiMeasurePreserving mp.quasiMeasurePreserving
  have hM : ∫⁻ x, shiftedDyadicMaximal1D ω u x ^ p ∂volume =
      ∫⁻ y : Fin 1 → ℝ,
        shiftedDyadicMaximal (fun _ : Fin 1 ↦ ω) volume (fun z ↦ u (z 0)) y ^ p ∂volume := by
    calc ∫⁻ x, shiftedDyadicMaximal1D ω u x ^ p ∂volume
        = ∫⁻ y : Fin 1 → ℝ, shiftedDyadicMaximal1D ω u (e y) ^ p ∂volume :=
          (mp.lintegral_comp_emb e.measurableEmbedding _).symm
      _ = ∫⁻ y : Fin 1 → ℝ,
            shiftedDyadicMaximal (fun _ : Fin 1 ↦ ω) volume (fun z ↦ u (z 0)) y ^ p ∂volume := by
          refine lintegral_congr fun y ↦ ?_
          have hy : (fun _ : Fin 1 ↦ y 0) = y := funext fun i ↦ congrArg y (Fin.eq_zero i).symm
          have hdef : e y = y 0 := rfl
          rw [hdef, shiftedDyadicMaximal1D_eq_shiftedDyadicMaximal, hy]
  have hu_eq : ∫⁻ y : Fin 1 → ℝ, u (y 0) ^ p ∂volume = ∫⁻ x, u x ^ p ∂volume :=
    mp.lintegral_comp_emb e.measurableEmbedding (fun x ↦ u x ^ p)
  rw [hM]
  refine (lintegral_rpow_shiftedDyadicMaximal_le (fun _ : Fin 1 ↦ ω) volume hu' hp).trans_lt ?_
  rw [hu_eq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_fin

/-- **Exact 1D Doob inequality** in `∫⁻` form (`1 < p`):
`∫⁻ (shiftedDyadicMaximal1D ω u) ^ p ≤ (p / (p - 1)) ^ p * ∫⁻ u ^ p`. -/
theorem lintegral_rpow_shiftedDyadicMaximal1D_le (ω : Fin 3) {u : ℝ → ℝ≥0∞}
    (hu : AEMeasurable u volume) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, shiftedDyadicMaximal1D ω u x ^ p ∂volume ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, u x ^ p ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hconst_pos : 0 < p / (p - 1) := div_pos hp0 hp1
  rcases eq_or_ne (∫⁻ x, u x ^ p ∂volume) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hconst_pos p)).ne']
    exact le_top
  have hu_fin : ∫⁻ x, u x ^ p ∂volume < ⊤ := lt_top_iff_ne_top.2 hfin
  have hfull_fin : ∫⁻ x, shiftedDyadicMaximal1D ω u x ^ p ∂volume < ⊤ :=
    lintegral_rpow_shiftedDyadicMaximal1D_lt_top ω hu hp hu_fin
  have htrunc : ∀ N : ℕ,
      ∫⁻ x, shiftedDyadicMaximal1DTrunc ω (N : ℤ) u x ^ p ∂volume ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, u x ^ p ∂volume := by
    intro N
    set v : ℝ → ℝ≥0∞ := shiftedDyadicMaximal1DTrunc ω (N : ℤ) u
    have hv_meas : Measurable v := measurable_shiftedDyadicMaximal1DTrunc ω (N : ℤ) u
    set I : ℝ≥0∞ := ∫⁻ x, v x ^ p ∂volume
    have hI_le_full : I ≤ ∫⁻ x, shiftedDyadicMaximal1D ω u x ^ p ∂volume :=
      lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
        (shiftedDyadicMaximal1DTrunc_le_shiftedDyadicMaximal1D ω (N : ℤ) u x) hp0.le
    have hI_ne_top : I ≠ ⊤ := (hI_le_full.trans_lt hfull_fin).ne
    rcases eq_or_ne I 0 with hI0 | hI0
    · rw [hI0]
      exact zero_le
    let q : ℝ := p.conjExponent
    have hpq : p.HolderConjugate q := .conjExponent hp
    have hR_meas : MeasurableSet {z : ℝ × ℝ | ENNReal.ofReal z.1 < v z.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hv_meas.comp measurable_snd)
    have hw_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 2)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    have htonelli :
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
            ∫⁻ x in {x | ENNReal.ofReal t < v x}, u x ∂volume =
          ENNReal.ofReal ((p - 1)⁻¹) * ∫⁻ x, u x * v x ^ (p - 1) ∂volume := by
      have hswap := TauCeti.lintegral_mul_setLIntegral_eq (μ := volume)
        (κ := volume.restrict (Ioi (0 : ℝ))) (g := u)
        (w := fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 2)))
        (R := fun t x ↦ ENNReal.ofReal t < v x) hR_meas hu hw_meas.aemeasurable
      rw [hswap]
      have hinner : ∀ x : ℝ,
          ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t < v x}.indicator
              (fun t ↦ ENNReal.ofReal (t ^ (p - 2))) t =
            ENNReal.ofReal ((p - 1)⁻¹) * v x ^ (p - 1) := by
        intro x
        have heval := TauCeti.lintegral_indicator_ofReal_rpow_Ioi (s := p - 2) (by linarith)
          one_pos (v x)
        simp only [one_mul, Real.one_rpow, one_div, show p - 2 + 1 = p - 1 by ring] at heval
        exact heval
      simp_rw [hinner]
      calc ∫⁻ x, (ENNReal.ofReal (p - 1)⁻¹ * v x ^ (p - 1)) * u x ∂volume
          = ∫⁻ x, ENNReal.ofReal (p - 1)⁻¹ * (u x * v x ^ (p - 1)) ∂volume := by
            refine lintegral_congr fun x ↦ by ring
        _ = ENNReal.ofReal (p - 1)⁻¹ * ∫⁻ x, u x * v x ^ (p - 1) ∂volume :=
            lintegral_const_mul'' _ (hu.mul (hv_meas.pow_const _).aemeasurable)
    have hlayer :
        I = ENNReal.ofReal p *
          ∫⁻ t in Ioi (0 : ℝ), volume {x | ENNReal.ofReal t < v x} * ENNReal.ofReal (t ^ (p - 1)) :=
      TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume hv_meas.aemeasurable hp0
    have hI_le_holder :
        I ≤ ENNReal.ofReal (p / (p - 1)) *
          ((∫⁻ x, u x ^ p ∂volume) ^ (1 / p) * I ^ (1 / q)) := by
      calc I
          = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
              volume {x | ENNReal.ofReal t < v x} * ENNReal.ofReal (t ^ (p - 1)) := hlayer
        _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (p - 2)) *
                ∫⁻ x in {x | ENNReal.ofReal t < v x}, u x ∂volume := by
            refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_) _
            have hpow : t ^ (p - 1) = t * t ^ (p - 2) := by
              rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ht, Real.rpow_one]
            calc volume {x | ENNReal.ofReal t < v x} * ENNReal.ofReal (t ^ (p - 1))
                = ENNReal.ofReal (t ^ (p - 2)) *
                    (ENNReal.ofReal t * volume {x | ENNReal.ofReal t < v x}) := by
                  rw [hpow, ENNReal.ofReal_mul ht.le]
                  ring
              _ ≤ ENNReal.ofReal (t ^ (p - 2)) *
                    ∫⁻ x in {x | ENNReal.ofReal t < v x}, u x ∂volume := by
                  gcongr
                  exact mul_volume_lt_shiftedDyadicMaximal1D_trunc_le ω (N : ℤ) u (ENNReal.ofReal t)
        _ = ENNReal.ofReal p *
              (ENNReal.ofReal ((p - 1)⁻¹) * ∫⁻ x, u x * v x ^ (p - 1) ∂volume) := by
            rw [htonelli]
        _ = ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, u x * v x ^ (p - 1) ∂volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hp0.le, div_eq_mul_inv]
        _ ≤ ENNReal.ofReal (p / (p - 1)) *
              ((∫⁻ x, u x ^ p ∂volume) ^ (1 / p) * I ^ (1 / q)) := by
            gcongr
            exact ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow
              hpq hu hv_meas.aemeasurable
    have hsplit : I ^ (1 / p) * I ^ (1 / q) = I := by
      rw [← ENNReal.rpow_add _ _ hI0 hI_ne_top, one_div, one_div, hpq.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    have hIq_pos : 0 < I ^ (1 / q) :=
      ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hI_ne_top
    have hIq_ne_top : I ^ (1 / q) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hpq.symm.pos.le) hI_ne_top
    have hroot :
        I ^ (1 / p) ≤ ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, u x ^ p ∂volume) ^ (1 / p) := by
      rw [← ENNReal.mul_le_mul_iff_left hIq_pos.ne' hIq_ne_top, hsplit]
      simpa only [mul_assoc] using hI_le_holder
    have hrpow := ENNReal.rpow_le_rpow hroot hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hconst_pos.le hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hrpow
    exact hrpow
  have hmono : Monotone fun n : ℕ ↦ fun x ↦ shiftedDyadicMaximal1DTrunc ω (n : ℤ) u x ^ p :=
    fun m n hmn x ↦ ENNReal.rpow_le_rpow
      (shiftedDyadicMaximal1DTrunc_mono_level ω u (Int.ofNat_le.mpr hmn) x) hp0.le
  have hmeas : ∀ n : ℕ, Measurable fun x ↦ shiftedDyadicMaximal1DTrunc ω (n : ℤ) u x ^ p :=
    fun n ↦ (measurable_shiftedDyadicMaximal1DTrunc ω (n : ℤ) u).pow_const p
  have hsup : (fun x ↦ shiftedDyadicMaximal1D ω u x ^ p) =
      fun x ↦ ⨆ n : ℕ, shiftedDyadicMaximal1DTrunc ω (n : ℤ) u x ^ p := by
    ext x
    rw [← iSup_nat_shiftedDyadicMaximal1DTrunc ω u x, ENNReal.iSup_rpow_of_nonneg hp0.le]
  rw [hsup, lintegral_iSup hmeas hmono]
  exact iSup_le htrunc

/-- **Exact 1D Doob inequality** in `eLpNorm` form (`1 < p`):
`eLpNorm (shiftedDyadicMaximal1D ω u) (ENNReal.ofReal p) volume ≤`
`ENNReal.ofReal (p / (p - 1)) * eLpNorm u (ENNReal.ofReal p) volume`. -/
theorem eLpNorm_shiftedDyadicMaximal1D_le (ω : Fin 3) (u : ℝ → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    eLpNorm (shiftedDyadicMaximal1D ω u) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm u (ENNReal.ofReal p) volume :=
  eLpNorm_le_of_aestronglyMeasurable_lintegral (measurable_shiftedDyadicMaximal1D ω u)
    (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)) hp
    fun hu ↦ by
      simpa only [eNorm_eq_self] using lintegral_rpow_shiftedDyadicMaximal1D_le ω hu hp

end OneDimDoob

/-! ### 2. Coordinate-Iterated `d`-Dimensional Doob Inequality for Shifted Dyadic Rectangles -/

section IteratedDoob

private lemma piFinSuccAbove_zero_symm_apply {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (t, y) = Fin.cons t y := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]

private lemma measurable_comp_finCons {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2) := by
  convert hf.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.measurable
    using 1
  exact funext fun p ↦ congrArg f (piFinSuccAbove_zero_symm_apply p.1 p.2).symm

private lemma measurable_finCons_const {n : ℕ} (t : ℝ) :
    Measurable (fun y : Fin n → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t y) :=
  measurable_pi_iff.2 <| Fin.forall_fin_succ.2 ⟨measurable_const, fun j ↦ measurable_pi_apply j⟩

private lemma shiftedDyadicRectangle_succ_preimage {n : ℕ} (ω : Fin (n + 1) → Fin 3)
    (k m : Fin (n + 1) → ℤ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm ⁻¹'
        shiftedDyadicRectangle ω k m =
      shiftedDyadicInterval (ω 0) (k 0) (m 0) ×ˢ
        shiftedDyadicRectangle (Fin.tail ω) (Fin.tail k) (Fin.tail m) := by
  ext ⟨t, y⟩
  simp only [mem_preimage, piFinSuccAbove_zero_symm_apply, mem_shiftedDyadicRectangle,
    mem_prod, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

private lemma volume_shiftedDyadicRectangle_succ {n : ℕ} (ω : Fin (n + 1) → Fin 3)
    (k m : Fin (n + 1) → ℤ) :
    volume (shiftedDyadicRectangle ω k m) =
      volume (shiftedDyadicInterval (ω 0) (k 0) (m 0)) *
        volume (shiftedDyadicRectangle (Fin.tail ω) (Fin.tail k) (Fin.tail m)) := by
  rw [volume_shiftedDyadicRectangle, Fin.prod_univ_succ, volume_shiftedDyadicInterval,
    volume_shiftedDyadicRectangle]
  rfl

private lemma setLAverage_shiftedDyadicRectangle_succ {n : ℕ} (ω : Fin (n + 1) → Fin 3)
    (k m : Fin (n + 1) → ℤ) {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ⨍⁻ z in shiftedDyadicRectangle ω k m, f z ∂volume =
      ⨍⁻ t in shiftedDyadicInterval (ω 0) (k 0) (m 0),
        (⨍⁻ y in shiftedDyadicRectangle (Fin.tail ω) (Fin.tail k) (Fin.tail m),
          f (Fin.cons t y) ∂volume) ∂volume := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have mp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  let R : Set (Fin (n + 1) → ℝ) := shiftedDyadicRectangle ω k m
  let I : Set ℝ := shiftedDyadicInterval (ω 0) (k 0) (m 0)
  let R' : Set (Fin n → ℝ) := shiftedDyadicRectangle (Fin.tail ω) (Fin.tail k) (Fin.tail m)
  have hR_meas : MeasurableSet R := measurableSet_shiftedDyadicRectangle ω k m
  have hpre : e.symm ⁻¹' R = I ×ˢ R' := shiftedDyadicRectangle_succ_preimage ω k m
  have hint :
      ∫⁻ z in R, f z ∂volume = ∫⁻ t in I, (∫⁻ y in R', f (Fin.cons t y) ∂volume) ∂volume := by
    calc ∫⁻ z in R, f z ∂volume
        = ∫⁻ z, R.indicator f z ∂volume := (lintegral_indicator hR_meas _).symm
      _ = ∫⁻ p : ℝ × (Fin n → ℝ), R.indicator f (e.symm p) ∂volume :=
          (mp.lintegral_comp_emb e.symm.measurableEmbedding _).symm
      _ = ∫⁻ p : ℝ × (Fin n → ℝ),
            (I ×ˢ R').indicator (fun p ↦ f (Fin.cons p.1 p.2)) p ∂volume := by
          refine lintegral_congr fun p ↦ ?_
          by_cases hp : e.symm p ∈ R
          · have hp' : p ∈ I ×ˢ R' := by rwa [← hpre]
            rw [indicator_of_mem hp, indicator_of_mem hp', piFinSuccAbove_zero_symm_apply]
          · have hp' : p ∉ I ×ˢ R' := by rwa [← hpre]
            rw [indicator_of_notMem hp, indicator_of_notMem hp']
      _ = ∫⁻ p in I ×ˢ R', f (Fin.cons p.1 p.2) ∂(volume.prod volume) :=
          lintegral_indicator ((measurableSet_shiftedDyadicInterval _ _ _).prod
            (measurableSet_shiftedDyadicRectangle _ _ _)) _
      _ = ∫⁻ t in I, (∫⁻ y in R', f (Fin.cons t y) ∂volume) ∂volume :=
          setLIntegral_prod (fun p ↦ f (Fin.cons p.1 p.2))
            (measurable_comp_finCons hf).aemeasurable
  have hI_pos : 0 < volume I := by
    rw [volume_shiftedDyadicInterval]
    exact ENNReal.ofReal_pos.2 (zpow_pos two_pos _)
  have hI_top : volume I ≠ ⊤ := by
    rw [volume_shiftedDyadicInterval]
    exact ENNReal.ofReal_ne_top
  have hR'_meas : Measurable fun t : ℝ ↦ ∫⁻ y in R', f (Fin.cons t y) ∂volume :=
    (measurable_comp_finCons hf).lintegral_prod_right' (ν := volume.restrict R')
  rw [setLAverage_eq, setLAverage_eq, hint, volume_shiftedDyadicRectangle_succ]
  simp only [setLAverage_eq, div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl hI_pos.ne') (Or.inl hI_top), mul_comm (volume I)⁻¹ (volume R')⁻¹,
    ← mul_assoc, ← lintegral_mul_const _ hR'_meas]

private lemma measurable_slice_geometricMaximal {n : ℕ} (ω' : Fin n → Fin 3)
    {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : ℝ × (Fin n → ℝ) ↦
      geometricMaximal volume (shiftedDyadicRectangles ω') (fun y' ↦ f (Fin.cons p.1 y')) p.2 := by
  have heq :
      (fun p : ℝ × (Fin n → ℝ) ↦
        geometricMaximal volume (shiftedDyadicRectangles ω')
          (fun y' ↦ f (Fin.cons p.1 y')) p.2) =
      fun p ↦ ⨆ q : (Fin n → ℤ) × (Fin n → ℤ),
        ((Set.univ : Set ℝ) ×ˢ shiftedDyadicRectangle ω' q.1 q.2).indicator
          (fun p ↦ ⨍⁻ y' in shiftedDyadicRectangle ω' q.1 q.2, f (Fin.cons p.1 y') ∂volume) p := by
    ext ⟨t, y⟩
    simp only [geometricMaximal_def, mem_shiftedDyadicRectangles, eNorm_eq_self]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun R' ⟨k', m', hR'⟩ ↦ ?_
      subst hR'
      refine le_iSup_of_le (k', m') ?_
      by_cases hy : y ∈ shiftedDyadicRectangle ω' k' m'
      · have hmem : (t, y) ∈ (Set.univ : Set ℝ) ×ˢ shiftedDyadicRectangle ω' k' m' :=
          ⟨mem_univ t, hy⟩
        rw [indicator_of_mem hy, indicator_of_mem hmem]
      · simp [indicator_of_notMem hy]
    · refine iSup_le fun q ↦ ?_
      refine le_iSup₂_of_le (shiftedDyadicRectangle ω' q.1 q.2) ⟨q.1, q.2, rfl⟩ ?_
      by_cases hy : y ∈ shiftedDyadicRectangle ω' q.1 q.2
      · have hmem : (t, y) ∈ (Set.univ : Set ℝ) ×ˢ shiftedDyadicRectangle ω' q.1 q.2 :=
          ⟨mem_univ t, hy⟩
        rw [indicator_of_mem hy, indicator_of_mem hmem]
      · have hnot : (t, y) ∉ (Set.univ : Set ℝ) ×ˢ shiftedDyadicRectangle ω' q.1 q.2 :=
          fun h ↦ hy h.2
        rw [indicator_of_notMem hy, indicator_of_notMem hnot]
  rw [heq]
  refine Measurable.iSup fun q ↦ ?_
  have havg : Measurable fun p : ℝ × (Fin n → ℝ) ↦
      ⨍⁻ y' in shiftedDyadicRectangle ω' q.1 q.2, f (Fin.cons p.1 y') ∂volume := by
    simp only [setLAverage_eq]
    exact ((measurable_comp_finCons hf).lintegral_prod_right'
      (ν := volume.restrict _)).comp measurable_fst |>.div_const _
  exact havg.indicator (MeasurableSet.univ.prod (measurableSet_shiftedDyadicRectangle ω' q.1 q.2))

private lemma measurable_iterated_shiftedDyadicMaximal1D {n : ℕ} (ω₀ : Fin 3)
    {G : ℝ × (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : ℝ × (Fin n → ℝ) ↦ shiftedDyadicMaximal1D ω₀ (fun t ↦ G (t, p.2)) p.1 := by
  have heq :
      (fun p : ℝ × (Fin n → ℝ) ↦ shiftedDyadicMaximal1D ω₀ (fun t ↦ G (t, p.2)) p.1) =
      fun p ↦ ⨆ q : ℤ × ℤ,
        (shiftedDyadicInterval ω₀ q.1 q.2 ×ˢ (Set.univ : Set (Fin n → ℝ))).indicator
          (fun p ↦ ⨍⁻ t in shiftedDyadicInterval ω₀ q.1 q.2, G (t, p.2) ∂volume) p := by
    ext ⟨t₀, y⟩
    simp only [shiftedDyadicMaximal1D_def, geometricMaximal_def, mem_ofPred_eq, eNorm_eq_self]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun I ⟨k₀, m₀, hI⟩ ↦ ?_
      subst hI
      refine le_iSup_of_le (k₀, m₀) ?_
      by_cases ht : t₀ ∈ shiftedDyadicInterval ω₀ k₀ m₀
      · have hmem : (t₀, y) ∈ shiftedDyadicInterval ω₀ k₀ m₀ ×ˢ (Set.univ : Set (Fin n → ℝ)) :=
          ⟨ht, mem_univ y⟩
        rw [indicator_of_mem ht, indicator_of_mem hmem]
      · simp [indicator_of_notMem ht]
    · refine iSup_le fun q ↦ ?_
      refine le_iSup₂_of_le (shiftedDyadicInterval ω₀ q.1 q.2) ⟨q.1, q.2, rfl⟩ ?_
      by_cases ht : t₀ ∈ shiftedDyadicInterval ω₀ q.1 q.2
      · have hmem : (t₀, y) ∈ shiftedDyadicInterval ω₀ q.1 q.2 ×ˢ (Set.univ : Set (Fin n → ℝ)) :=
          ⟨ht, mem_univ y⟩
        rw [indicator_of_mem ht, indicator_of_mem hmem]
      · have hnot : (t₀, y) ∉ shiftedDyadicInterval ω₀ q.1 q.2 ×ˢ (Set.univ : Set (Fin n → ℝ)) :=
          fun h ↦ ht h.1
        rw [indicator_of_notMem ht, indicator_of_notMem hnot]
  rw [heq]
  refine Measurable.iSup fun q ↦ ?_
  have havg : Measurable fun p : ℝ × (Fin n → ℝ) ↦
      ⨍⁻ t in shiftedDyadicInterval ω₀ q.1 q.2, G (t, p.2) ∂volume := by
    simp only [setLAverage_eq]
    exact (hG.lintegral_prod_left' (μ := volume.restrict _)).comp measurable_snd |>.div_const _
  exact havg.indicator ((measurableSet_shiftedDyadicInterval ω₀ q.1 q.2).prod MeasurableSet.univ)

private lemma lintegral_rpow_geometricMaximal_shiftedDyadicRectangles_le_of_measurable :
    ∀ (d : ℕ) (ω : Fin d → Fin 3) {f : (Fin d → ℝ) → ℝ≥0∞}, Measurable f →
      ∀ {p : ℝ}, 1 < p →
      ∫⁻ x, geometricMaximal volume (shiftedDyadicRectangles ω) f x ^ p ∂volume ≤
        ENNReal.ofReal (((p / (p - 1)) ^ d) ^ p) * ∫⁻ x, f x ^ p ∂volume := by
  intro d
  induction d with
  | zero =>
      intro ω f hf p hp
      have hM : ∀ x : Fin 0 → ℝ,
          geometricMaximal volume (shiftedDyadicRectangles ω) f x = f x := by
        intro x
        have hvol_univ : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
          have huniv : shiftedDyadicRectangle ω 0 0 = Set.univ := by
            ext z
            simp [mem_shiftedDyadicRectangle]
          rw [← huniv, volume_shiftedDyadicRectangle, Fintype.prod_empty]
        have havg : ∀ k m : Fin 0 → ℤ,
            ⨍⁻ y in shiftedDyadicRectangle ω k m, f y ∂volume = f x := by
          intro k m
          have huniv : shiftedDyadicRectangle ω k m = Set.univ := by
            ext z
            simp [mem_shiftedDyadicRectangle]
          have hfx : ∀ y : Fin 0 → ℝ, f y = f x := fun y ↦ congrArg f (Subsingleton.elim y x)
          rw [huniv, setLAverage_eq, Measure.restrict_univ, hvol_univ, div_one]
          simp_rw [hfx]
          rw [lintegral_const, hvol_univ, mul_one]
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun R ⟨k, m, hR⟩ ↦ ?_
          subst hR
          have hx : x ∈ shiftedDyadicRectangle ω k m := by simp [mem_shiftedDyadicRectangle]
          rw [indicator_of_mem hx]
          simp only [eNorm_eq_self, havg k m, le_rfl]
        · have hx : x ∈ shiftedDyadicRectangle ω 0 0 := by simp [mem_shiftedDyadicRectangle]
          have hle := setLAverage_le_geometricMaximal (μ := volume)
            (ℰ := shiftedDyadicRectangles ω) (f := f) ⟨0, 0, rfl⟩ hx
          simpa only [eNorm_eq_self, havg 0 0] using hle
      simp_rw [hM, pow_zero, Real.one_rpow, ENNReal.ofReal_one, one_mul, le_rfl]
  | succ n ih =>
      intro ω f hf p hp
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hconst_pos : 0 < p / (p - 1) := div_pos hp0 (sub_pos.2 hp)
      let ω₀ : Fin 3 := ω 0
      let ω' : Fin n → Fin 3 := Fin.tail ω
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have mp : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      let G : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun q ↦
        geometricMaximal volume (shiftedDyadicRectangles ω') (fun y' ↦ f (Fin.cons q.1 y')) q.2
      have hG_meas : Measurable G := measurable_slice_geometricMaximal ω' hf
      let H : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun q ↦
        shiftedDyadicMaximal1D ω₀ (fun t ↦ G (t, q.2)) q.1
      have hH_meas : Measurable H := measurable_iterated_shiftedDyadicMaximal1D ω₀ hG_meas
      have hpt : ∀ x : Fin (n + 1) → ℝ,
          geometricMaximal volume (shiftedDyadicRectangles ω) f x ≤ H (e x) := by
        intro x
        have he_x : e x = (x 0, Fin.tail x) := by
          ext <;> simp [e, Fin.tail]
        refine iSup₂_le fun R ⟨k, m, hR⟩ ↦ ?_
        subst hR
        by_cases hx : x ∈ shiftedDyadicRectangle ω k m
        · rw [indicator_of_mem hx]
          simp only [eNorm_eq_self]
          rw [setLAverage_shiftedDyadicRectangle_succ ω k m hf]
          have hx0 : x 0 ∈ shiftedDyadicInterval ω₀ (k 0) (m 0) :=
            mem_shiftedDyadicRectangle.1 hx 0
          have hxt : Fin.tail x ∈ shiftedDyadicRectangle ω' (Fin.tail k) (Fin.tail m) :=
            mem_shiftedDyadicRectangle.2 fun j ↦ mem_shiftedDyadicRectangle.1 hx j.succ
          have hle_G : ∀ t : ℝ,
              ⨍⁻ y' in shiftedDyadicRectangle ω' (Fin.tail k) (Fin.tail m),
                  f (Fin.cons t y') ∂volume ≤
                G (t, Fin.tail x) := fun t ↦ by
            have h := setLAverage_le_geometricMaximal (μ := volume)
              (ℰ := shiftedDyadicRectangles ω')
              (f := fun y' ↦ f (Fin.cons t y')) ⟨Fin.tail k, Fin.tail m, rfl⟩ hxt
            simpa only [eNorm_eq_self] using h
          calc ⨍⁻ t in shiftedDyadicInterval ω₀ (k 0) (m 0),
                (⨍⁻ y' in shiftedDyadicRectangle ω' (Fin.tail k) (Fin.tail m),
                  f (Fin.cons t y') ∂volume) ∂volume
              ≤ ⨍⁻ t in shiftedDyadicInterval ω₀ (k 0) (m 0), G (t, Fin.tail x) ∂volume :=
                setLAverage_mono_ae _ (.of_forall hle_G)
            _ ≤ shiftedDyadicMaximal1D ω₀ (fun t ↦ G (t, Fin.tail x)) (x 0) :=
                setLAverage_le_shiftedDyadicMaximal1D ω₀ _ hx0
            _ = H (e x) := by rw [he_x]
        · simp [indicator_of_notMem hx]
      have hf_eq : ∫⁻ x : Fin (n + 1) → ℝ, f x ^ p ∂volume =
          ∫⁻ t : ℝ, (∫⁻ y' : Fin n → ℝ, f (Fin.cons t y') ^ p ∂volume) ∂volume := by
        calc ∫⁻ x : Fin (n + 1) → ℝ, f x ^ p ∂volume
            = ∫⁻ q : ℝ × (Fin n → ℝ), f (e.symm q) ^ p ∂volume :=
              (mp.symm.lintegral_comp_emb e.symm.measurableEmbedding _).symm
          _ = ∫⁻ q : ℝ × (Fin n → ℝ), f (Fin.cons q.1 q.2) ^ p ∂(volume.prod volume) := by
              refine lintegral_congr fun q ↦ ?_
              rw [piFinSuccAbove_zero_symm_apply]
          _ = ∫⁻ t : ℝ, (∫⁻ y' : Fin n → ℝ, f (Fin.cons t y') ^ p ∂volume) ∂volume :=
              lintegral_prod _ ((measurable_comp_finCons hf).pow_const p).aemeasurable
      have hconst_eq :
          ENNReal.ofReal ((p / (p - 1)) ^ p) * ENNReal.ofReal (((p / (p - 1)) ^ n) ^ p) =
            ENNReal.ofReal (((p / (p - 1)) ^ (n + 1)) ^ p) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hconst_pos.le _)]
        congr 1
        rw [← Real.mul_rpow hconst_pos.le (pow_nonneg hconst_pos.le n), pow_succ']
      have hslice_bd :
          ∫⁻ t : ℝ, (∫⁻ y : Fin n → ℝ, G (t, y) ^ p ∂volume) ∂volume ≤
            ∫⁻ t : ℝ, ENNReal.ofReal (((p / (p - 1)) ^ n) ^ p) *
              (∫⁻ y' : Fin n → ℝ, f (Fin.cons t y') ^ p ∂volume) ∂volume := by
        refine lintegral_mono fun t ↦ ?_
        exact ih ω' (hf.comp (measurable_finCons_const t)) hp
      calc ∫⁻ x : Fin (n + 1) → ℝ,
              geometricMaximal volume (shiftedDyadicRectangles ω) f x ^ p ∂volume
          ≤ ∫⁻ x : Fin (n + 1) → ℝ, H (e x) ^ p ∂volume :=
            lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) hp0.le
        _ = ∫⁻ q : ℝ × (Fin n → ℝ), H q ^ p ∂(volume.prod volume) :=
            mp.lintegral_comp_emb e.measurableEmbedding (fun q ↦ H q ^ p)
        _ = ∫⁻ y : Fin n → ℝ, (∫⁻ t₀ : ℝ, H (t₀, y) ^ p ∂volume) ∂volume :=
            lintegral_prod_symm' _ (hH_meas.pow_const p)
        _ ≤ ∫⁻ y : Fin n → ℝ,
              ENNReal.ofReal ((p / (p - 1)) ^ p) * (∫⁻ t : ℝ, G (t, y) ^ p ∂volume) ∂volume := by
            refine lintegral_mono fun y ↦ ?_
            exact lintegral_rpow_shiftedDyadicMaximal1D_le ω₀
              (hG_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable hp
        _ = ENNReal.ofReal ((p / (p - 1)) ^ p) *
              ∫⁻ y : Fin n → ℝ, (∫⁻ t : ℝ, G (t, y) ^ p ∂volume) ∂volume :=
            lintegral_const_mul _ ((hG_meas.pow_const p).lintegral_prod_left')
        _ = ENNReal.ofReal ((p / (p - 1)) ^ p) *
              ∫⁻ t : ℝ, (∫⁻ y : Fin n → ℝ, G (t, y) ^ p ∂volume) ∂volume := by
            rw [← lintegral_prod_symm' _ (hG_meas.pow_const p),
              lintegral_prod _ (hG_meas.pow_const p).aemeasurable]
        _ ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) *
              ∫⁻ t : ℝ, ENNReal.ofReal (((p / (p - 1)) ^ n) ^ p) *
                (∫⁻ y' : Fin n → ℝ, f (Fin.cons t y') ^ p ∂volume) ∂volume :=
            mul_le_mul_right hslice_bd _
        _ = ENNReal.ofReal ((p / (p - 1)) ^ p) *
              (ENNReal.ofReal (((p / (p - 1)) ^ n) ^ p) *
                ∫⁻ t : ℝ, (∫⁻ y' : Fin n → ℝ, f (Fin.cons t y') ^ p ∂volume) ∂volume) := by
            rw [lintegral_const_mul _
              (((measurable_comp_finCons hf).pow_const p).lintegral_prod_right')]
        _ = ENNReal.ofReal (((p / (p - 1)) ^ (n + 1)) ^ p) *
              ∫⁻ x : Fin (n + 1) → ℝ, f x ^ p ∂volume := by
            rw [← mul_assoc, hconst_eq, ← hf_eq]

/-- **Coordinate-iterated `d`-dimensional Doob inequality** in `∫⁻` form for shifted dyadic
rectangles (`1 < p`). -/
theorem lintegral_rpow_geometricMaximal_shiftedDyadicRectangles_le {d : ℕ} (ω : Fin d → Fin 3)
    {f : (Fin d → ℝ) → ℝ≥0∞} (hf : AEMeasurable f volume) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, geometricMaximal volume (shiftedDyadicRectangles ω) f x ^ p ∂volume ≤
      ENNReal.ofReal (((p / (p - 1)) ^ d) ^ p) * ∫⁻ x, f x ^ p ∂volume := by
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hfg : f =ᵐ[volume] g := hf.ae_eq_mk
  have hM : geometricMaximal volume (shiftedDyadicRectangles ω) f =
      geometricMaximal volume (shiftedDyadicRectangles ω) g :=
    geometricMaximal_congr_ae hfg
  have hint : ∫⁻ x, f x ^ p ∂volume = ∫⁻ x, g x ^ p ∂volume :=
    lintegral_congr_ae (hfg.mono fun _ hx ↦ congrArg (· ^ p) hx)
  rw [hM, hint]
  exact lintegral_rpow_geometricMaximal_shiftedDyadicRectangles_le_of_measurable d ω hg hp

/-- **Coordinate-iterated `d`-dimensional Doob inequality** in `eLpNorm` form for shifted dyadic
rectangles (`1 < p`). -/
theorem eLpNorm_geometricMaximal_shiftedDyadicRectangles_le {d : ℕ} (ω : Fin d → Fin 3)
    (f : (Fin d → ℝ) → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    eLpNorm (geometricMaximal volume (shiftedDyadicRectangles ω) f)
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((p / (p - 1)) ^ d) * eLpNorm f (ENNReal.ofReal p) volume :=
  eLpNorm_le_of_aestronglyMeasurable_lintegral
    (measurable_geometricMaximal_shiftedDyadicRectangles ω f)
    (pow_pos (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)) d) hp
    fun hf ↦ by
      simpa only [eNorm_eq_self] using
        lintegral_rpow_geometricMaximal_shiftedDyadicRectangles_le ω hf hp

/-- Real-valued corollary of `eLpNorm_geometricMaximal_shiftedDyadicRectangles_le`. -/
theorem eLpNorm_geometricMaximal_shiftedDyadicRectangles_real_le {d : ℕ} (ω : Fin d → Fin 3)
    (f : (Fin d → ℝ) → ℝ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (geometricMaximal volume (shiftedDyadicRectangles ω) f)
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((p / (p - 1)) ^ d) * eLpNorm f (ENNReal.ofReal p) volume :=
  eLpNorm_le_of_aestronglyMeasurable_lintegral
    (measurable_geometricMaximal_shiftedDyadicRectangles ω f)
    (pow_pos (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)) d) hp
    fun hf ↦ by
      rw [← geometricMaximal_enorm volume (shiftedDyadicRectangles ω) f]
      exact lintegral_rpow_geometricMaximal_shiftedDyadicRectangles_le ω hf hp

/-- Strong `(p, p)` inequality (`1 < p`) for the unshifted dyadic rectangle maximal operator
`geometricMaximal volume (dyadicRectangles d)` with exact constant `(p / (p - 1)) ^ d`. -/
theorem eLpNorm_geometricMaximal_dyadicRectangles_le (d : ℕ) (f : (Fin d → ℝ) → ℝ≥0∞)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (geometricMaximal volume (dyadicRectangles d) f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((p / (p - 1)) ^ d) * eLpNorm f (ENNReal.ofReal p) volume := by
  rw [← shiftedDyadicRectangles_zero d]
  exact eLpNorm_geometricMaximal_shiftedDyadicRectangles_le (fun _ ↦ 0) f hp

/-- Real-valued strong `(p, p)` inequality (`1 < p`) for `dyadicRectangles d`. -/
theorem eLpNorm_geometricMaximal_dyadicRectangles_real_le (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (geometricMaximal volume (dyadicRectangles d) f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((p / (p - 1)) ^ d) * eLpNorm f (ENNReal.ofReal p) volume := by
  rw [← shiftedDyadicRectangles_zero d]
  exact eLpNorm_geometricMaximal_shiftedDyadicRectangles_real_le (fun _ ↦ 0) f hp

/-- Exact `L^2` integral bound for `dyadicRectangles d`, with constant `4 ^ d`. -/
theorem lintegral_sq_geometricMaximal_dyadicRectangles_le (d : ℕ)
    {f : (Fin d → ℝ) → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ x, geometricMaximal volume (dyadicRectangles d) f x ^ (2 : ℝ) ∂volume ≤
      (4 : ℝ≥0∞) ^ d * ∫⁻ x, f x ^ (2 : ℝ) ∂volume := by
  rw [← shiftedDyadicRectangles_zero d]
  have h := lintegral_rpow_geometricMaximal_shiftedDyadicRectangles_le (fun _ : Fin d ↦ (0 : Fin 3))
    hf one_lt_two
  have hconst : ENNReal.ofReal ((((2 : ℝ) / ((2 : ℝ) - 1)) ^ d) ^ (2 : ℝ)) = (4 : ℝ≥0∞) ^ d := by
    norm_num
    rw [← pow_mul, mul_comm d 2, pow_mul]
    norm_num
  rwa [hconst] at h

/-- Exact `L^2` bound for `dyadicRectangles d`, with constant `2 ^ d`. -/
theorem eLpNorm_geometricMaximal_dyadicRectangles_two_le (d : ℕ) (f : (Fin d → ℝ) → ℝ≥0∞) :
    eLpNorm (geometricMaximal volume (dyadicRectangles d) f) 2 volume ≤
      (2 : ℝ≥0∞) ^ d * eLpNorm f 2 volume := by
  have h := eLpNorm_geometricMaximal_dyadicRectangles_le d f one_lt_two
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hconst : ENNReal.ofReal (((2 : ℝ) / ((2 : ℝ) - 1)) ^ d) = (2 : ℝ≥0∞) ^ d := by norm_num
  rwa [h2, hconst] at h

/-- Real-valued `L^2` bound for `dyadicRectangles d`, with constant `2 ^ d`. -/
theorem eLpNorm_geometricMaximal_dyadicRectangles_real_two_le (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    eLpNorm (geometricMaximal volume (dyadicRectangles d) f) 2 volume ≤
      (2 : ℝ≥0∞) ^ d * eLpNorm f 2 volume := by
  have h := eLpNorm_geometricMaximal_dyadicRectangles_real_le d f one_lt_two
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hconst : ENNReal.ofReal (((2 : ℝ) / ((2 : ℝ) - 1)) ^ d) = (2 : ℝ≥0∞) ^ d := by norm_num
  rwa [h2, hconst] at h

end IteratedDoob

/-! ### 3. `L^p` and `L^2` Strong Maximal Inequalities for `axisParallelRectangles d` -/

section StrongMaximal

/-- The countable family of open axis-parallel boxes in `Fin d → ℝ` with rational endpoints. -/
def rationalOpenRectangles (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {R | ∃ a b : Fin d → ℚ, (∀ i, a i < b i) ∧
    R = Set.univ.pi fun i ↦ Set.Ioo (a i : ℝ) (b i : ℝ)}

lemma rationalOpenRectangles_def (d : ℕ) :
    rationalOpenRectangles d =
      {R | ∃ a b : Fin d → ℚ, (∀ i, a i < b i) ∧
        R = Set.univ.pi fun i ↦ Set.Ioo (a i : ℝ) (b i : ℝ)} := rfl

@[simp, grind =]
theorem mem_rationalOpenRectangles {d : ℕ} {R : Set (Fin d → ℝ)} :
    R ∈ rationalOpenRectangles d ↔
      ∃ a b : Fin d → ℚ, (∀ i, a i < b i) ∧
        R = Set.univ.pi fun i ↦ Set.Ioo (a i : ℝ) (b i : ℝ) := Iff.rfl

/-- `rationalOpenRectangles d` is countable. -/
theorem countable_rationalOpenRectangles (d : ℕ) : (rationalOpenRectangles d).Countable := by
  have hsub : rationalOpenRectangles d ⊆
      Set.range fun p : (Fin d → ℚ) × (Fin d → ℚ) ↦
        Set.univ.pi fun i ↦ Set.Ioo (p.1 i : ℝ) (p.2 i : ℝ) := by
    rintro R ⟨a, b, _, rfl⟩
    exact ⟨(a, b), rfl⟩
  exact (Set.countable_range _).mono hsub

/-- Every rational open rectangle is an axis-parallel rectangle. -/
theorem rationalOpenRectangles_subset_axisParallelRectangles (d : ℕ) :
    rationalOpenRectangles d ⊆ axisParallelRectangles d := by
  rintro R ⟨a, b, hab, rfl⟩
  refine ⟨fun i ↦ Set.Ioo (a i : ℝ) (b i : ℝ), fun _ ↦ ordConnected_Ioo, fun i ↦ ?_, rfl⟩
  exact ⟨a i, b i, Rat.cast_lt.2 (hab i), Subset.rfl, Ioo_subset_Icc_self⟩

/-- The strong maximal operator over `axisParallelRectangles d` agrees everywhere with the maximal
operator over the countable subfamily `rationalOpenRectangles d`. -/
theorem geometricMaximal_axisParallelRectangles_eq_rationalOpenRectangles {d : ℕ}
    {E : Type*} [ENorm E] (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    geometricMaximal volume (axisParallelRectangles d) f x =
      geometricMaximal volume (rationalOpenRectangles d) f x := by
  refine le_antisymm ?_ (geometricMaximal_mono_family volume
    (rationalOpenRectangles_subset_axisParallelRectangles d) f x)
  set M : ℝ≥0∞ := geometricMaximal volume (rationalOpenRectangles d) f x
  refine iSup₂_le fun R hR ↦ ?_
  by_cases hx : x ∈ R
  swap
  · simp [indicator_of_notMem hx]
  rw [indicator_of_mem hx]
  rcases eq_or_ne M ⊤ with hM | hM
  · rw [hM]
    exact le_top
  obtain ⟨s, _, hs, rfl⟩ := hR
  have h1d : ∀ i : Fin d, ∃ p : ℝ × ℝ,
      p.1 < p.2 ∧ Set.Ioo p.1 p.2 ⊆ s i ∧ s i ⊆ Set.Icc p.1 p.2 :=
    fun i ↦ let ⟨a, b, hab, h1, h2⟩ := hs i; ⟨(a, b), hab, h1, h2⟩
  choose p hp using h1d
  let a : Fin d → ℝ := fun i ↦ (p i).1
  let b : Fin d → ℝ := fun i ↦ (p i).2
  have hab : ∀ i : Fin d, a i < b i := fun i ↦ (hp i).1
  have hvol_R : volume (Set.univ.pi s) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
    rw [volume_pi, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsub1 : Set.Ioo (a i) (b i) ⊆ s i := (hp i).2.1
    have hsub2 : s i ⊆ Set.Icc (a i) (b i) := (hp i).2.2
    have hle1 : volume (Set.Ioo (a i) (b i)) ≤ volume (s i) := measure_mono hsub1
    have hle2 : volume (s i) ≤ volume (Set.Icc (a i) (b i)) := measure_mono hsub2
    rw [Real.volume_Ioo] at hle1
    rw [Real.volume_Icc] at hle2
    exact le_antisymm hle2 hle1
  have hR_pos : 0 < volume (Set.univ.pi s) := by
    rw [hvol_R, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦
      (ENNReal.ofReal_pos.2 (sub_pos.2 (hab i))).ne'
  have hR_top : volume (Set.univ.pi s) ≠ ⊤ := by
    rw [hvol_R]
    exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  have happrox : ∀ n : ℕ,
      ⨍⁻ y in Set.univ.pi s, ‖f y‖ₑ ∂volume ≤
        ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ d) * M := by
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq : ∀ i : Fin d, ∃ q : ℚ × ℚ,
        a i - (b i - a i) / (2 * ((n : ℝ) + 1)) < (q.1 : ℝ) ∧ (q.1 : ℝ) < a i ∧
        b i < (q.2 : ℝ) ∧ (q.2 : ℝ) < b i + (b i - a i) / (2 * ((n : ℝ) + 1)) := by
      intro i
      have hε : 0 < (b i - a i) / (2 * ((n : ℝ) + 1)) := div_pos (sub_pos.2 (hab i)) (by positivity)
      obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (sub_lt_self (a i) hε)
      obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_add_of_pos_right (b i) hε)
      exact ⟨(q₁, q₂), hq₁a, hq₁b, hq₂a, hq₂b⟩
    choose q hq using hq
    let Q : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Set.Ioo ((q i).1 : ℝ) ((q i).2 : ℝ)
    have hQ_mem : Q ∈ rationalOpenRectangles d := by
      refine ⟨fun i ↦ (q i).1, fun i ↦ (q i).2, fun i ↦ ?_, rfl⟩
      exact Rat.cast_lt.1 ((hq i).2.1.trans ((hab i).trans (hq i).2.2.1))
    have hRQ : Set.univ.pi s ⊆ Q := by
      intro y hy i _
      have hyi : y i ∈ Set.Icc (a i) (b i) := (hp i).2.2 (hy i (mem_univ i))
      exact ⟨(hq i).2.1.trans_le hyi.1, hyi.2.trans_lt (hq i).2.2.1⟩
    have hxQ : x ∈ Q := hRQ hx
    have hvol_Q :
        volume Q ≤ ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ d) * volume (Set.univ.pi s) := by
      have hterm : ∀ i : Fin d,
          volume (Set.Ioo ((q i).1 : ℝ) ((q i).2 : ℝ)) ≤
            ENNReal.ofReal (1 + ((n : ℝ) + 1)⁻¹) * ENNReal.ofReal (b i - a i) := by
        intro i
        rw [Real.volume_Ioo]
        have hlen : ((q i).2 : ℝ) - ((q i).1 : ℝ) ≤
            (1 + ((n : ℝ) + 1)⁻¹) * (b i - a i) := by
          have h1 := (hq i).1
          have h2 := (hq i).2.2.2
          have hsum : ((q i).2 : ℝ) - ((q i).1 : ℝ) <
              (b i - a i) + 2 * ((b i - a i) / (2 * ((n : ℝ) + 1))) := by linarith
          have heq : (b i - a i) + 2 * ((b i - a i) / (2 * ((n : ℝ) + 1))) =
              (1 + ((n : ℝ) + 1)⁻¹) * (b i - a i) := by
            field_simp
          exact hsum.le.trans_eq heq
        calc ENNReal.ofReal (((q i).2 : ℝ) - ((q i).1 : ℝ))
            ≤ ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) * (b i - a i)) := ENNReal.ofReal_le_ofReal hlen
          _ = ENNReal.ofReal (1 + ((n : ℝ) + 1)⁻¹) * ENNReal.ofReal (b i - a i) :=
              ENNReal.ofReal_mul (by positivity)
      calc volume Q
          = ∏ i : Fin d, volume (Set.Ioo ((q i).1 : ℝ) ((q i).2 : ℝ)) := by
            rw [volume_pi, Measure.pi_pi]
        _ ≤ ∏ i : Fin d, (ENNReal.ofReal (1 + ((n : ℝ) + 1)⁻¹) * ENNReal.ofReal (b i - a i)) :=
            Finset.prod_le_prod fun i _ ↦ hterm i
        _ = ENNReal.ofReal (1 + ((n : ℝ) + 1)⁻¹) ^ d *
              ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ d) * volume (Set.univ.pi s) := by
            rw [← ENNReal.ofReal_pow (by positivity), hvol_R]
    have hQ_top : volume Q ≠ ⊤ := by
      rw [volume_pi, Measure.pi_pi]
      refine ENNReal.prod_ne_top fun i _ ↦ ?_
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have havg_Q : ⨍⁻ y in Q, ‖f y‖ₑ ∂volume ≤ M :=
      setLAverage_le_geometricMaximal hQ_mem hxQ
    calc ⨍⁻ y in Set.univ.pi s, ‖f y‖ₑ ∂volume
        = (∫⁻ y in Set.univ.pi s, ‖f y‖ₑ ∂volume) / volume (Set.univ.pi s) := by
          simp only [setLAverage_eq]
      _ ≤ (∫⁻ y in Q, ‖f y‖ₑ ∂volume) / volume (Set.univ.pi s) :=
          ENNReal.div_le_div_right (lintegral_mono_set hRQ) _
      _ = (volume Q * ⨍⁻ y in Q, ‖f y‖ₑ ∂volume) / volume (Set.univ.pi s) := by
          rw [measure_mul_setLAverage _ hQ_top]
      _ ≤ (ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ d) * volume (Set.univ.pi s) * M) /
            volume (Set.univ.pi s) := by gcongr
      _ = ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ d) * M := by
          rw [mul_right_comm, ENNReal.mul_div_cancel_right hR_pos.ne' hR_top]
  have hreal : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) ^ d) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpow := (tendsto_const_nhds (x := (1 : ℝ)).add hinv).pow d
    simpa only [add_zero, one_pow] using hpow
  have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ d)) atTop (𝓝 1) := by
    have h := (ENNReal.continuous_ofReal.tendsto 1).comp hreal
    rw [ENNReal.ofReal_one] at h
    exact h
  have htend :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ d) * M) atTop (𝓝 M) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hM)
  exact ge_of_tendsto htend (Eventually.of_forall happrox)

/-- **Measurability of the strong maximal operator** over `axisParallelRectangles d` for any
function `f : (Fin d → ℝ) → E`. -/
theorem measurable_geometricMaximal_axisParallelRectangles {d : ℕ} {E : Type*} [ENorm E]
    (f : (Fin d → ℝ) → E) :
    Measurable (geometricMaximal volume (axisParallelRectangles d) f) := by
  have heq : geometricMaximal volume (axisParallelRectangles d) f =
      geometricMaximal volume (rationalOpenRectangles d) f :=
    funext (geometricMaximal_axisParallelRectangles_eq_rationalOpenRectangles f)
  rw [heq]
  exact measurable_geometricMaximal volume (countable_rationalOpenRectangles d)
    (fun _ hR ↦ by
      rcases hR with ⟨a, b, _, rfl⟩
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) f

/-- **Pointwise three-lattice domination**: the strong maximal operator over
`axisParallelRectangles d` is bounded pointwise by `6 ^ d` times the supremum over the `3 ^ d`
shifted dyadic maximal operators. -/
theorem geometricMaximal_axisParallelRectangles_le_iSup_shiftedDyadic {d : ℕ}
    {E : Type*} [ENorm E] (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    geometricMaximal volume (axisParallelRectangles d) f x ≤
      (6 : ℝ≥0∞) ^ d * ⨆ ω : Fin d → Fin 3,
        geometricMaximal volume (shiftedDyadicRectangles ω) f x := by
  refine iSup₂_le fun R hR ↦ ?_
  by_cases hx : x ∈ R
  swap
  · simp [indicator_of_notMem hx]
  rw [indicator_of_mem hx]
  obtain ⟨ω, k, m, hRQ, hvol⟩ :=
    exists_shiftedDyadicRectangle_superset_of_isAxisParallelRectangle hR
  let Q : Set (Fin d → ℝ) := shiftedDyadicRectangle ω k m
  have hxQ : x ∈ Q := hRQ hx
  have hR_pos : 0 < volume R := volume_pos_of_mem_axisParallelRectangles hR
  have hR_top : volume R ≠ ⊤ := (volume_lt_top_of_mem_axisParallelRectangles hR).ne
  have hQ_top : volume Q ≠ ⊤ := volume_shiftedDyadicRectangle_ne_top ω k m
  have havg : ⨍⁻ y in Q, ‖f y‖ₑ ∂volume ≤
      ⨆ ω' : Fin d → Fin 3, geometricMaximal volume (shiftedDyadicRectangles ω') f x :=
    (setLAverage_le_geometricMaximal (μ := volume) (ℰ := shiftedDyadicRectangles ω)
      (f := f) ⟨k, m, rfl⟩ hxQ).trans
      (le_iSup (fun ω' : Fin d → Fin 3 ↦
        geometricMaximal volume (shiftedDyadicRectangles ω') f x) ω)
  calc ⨍⁻ y in R, ‖f y‖ₑ ∂volume
      = (∫⁻ y in R, ‖f y‖ₑ ∂volume) / volume R := by simp only [setLAverage_eq]
    _ ≤ (∫⁻ y in Q, ‖f y‖ₑ ∂volume) / volume R :=
        ENNReal.div_le_div_right (lintegral_mono_set hRQ) _
    _ = (volume Q * ⨍⁻ y in Q, ‖f y‖ₑ ∂volume) / volume R := by
        rw [measure_mul_setLAverage _ hQ_top]
    _ ≤ ((6 : ℝ≥0∞) ^ d * volume R *
          ⨆ ω' : Fin d → Fin 3, geometricMaximal volume (shiftedDyadicRectangles ω') f x) /
          volume R := by gcongr
    _ = (6 : ℝ≥0∞) ^ d * ⨆ ω' : Fin d → Fin 3,
          geometricMaximal volume (shiftedDyadicRectangles ω') f x := by
        rw [mul_right_comm, ENNReal.mul_div_cancel_right hR_pos.ne' hR_top]

/-- Sharp `L^p` integral bound (`1 < p`) for the strong maximal operator over
`axisParallelRectangles d`. -/
theorem lintegral_rpow_geometricMaximal_axisParallelRectangles_le_sharp {d : ℕ}
    {f : (Fin d → ℝ) → ℝ≥0∞} (hf : AEMeasurable f volume) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, geometricMaximal volume (axisParallelRectangles d) f x ^ p ∂volume ≤
      ENNReal.ofReal ((6 ^ p * 3 * (p / (p - 1)) ^ p) ^ d) * ∫⁻ x, f x ^ p ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hconst_pos : 0 < p / (p - 1) := div_pos hp0 (sub_pos.2 hp)
  have hpt : ∀ x : Fin d → ℝ,
      geometricMaximal volume (axisParallelRectangles d) f x ^ p ≤
        ((6 : ℝ≥0∞) ^ d) ^ p *
          ∑ ω : Fin d → Fin 3,
            geometricMaximal volume (shiftedDyadicRectangles ω) f x ^ p := by
    intro x
    calc geometricMaximal volume (axisParallelRectangles d) f x ^ p
        ≤ ((6 : ℝ≥0∞) ^ d * ⨆ ω : Fin d → Fin 3,
            geometricMaximal volume (shiftedDyadicRectangles ω) f x) ^ p :=
          ENNReal.rpow_le_rpow
            (geometricMaximal_axisParallelRectangles_le_iSup_shiftedDyadic f x) hp0.le
      _ = ((6 : ℝ≥0∞) ^ d) ^ p *
            (⨆ ω : Fin d → Fin 3,
              geometricMaximal volume (shiftedDyadicRectangles ω) f x) ^ p :=
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ = ((6 : ℝ≥0∞) ^ d) ^ p *
            ⨆ ω : Fin d → Fin 3,
              geometricMaximal volume (shiftedDyadicRectangles ω) f x ^ p := by
          rw [ENNReal.iSup_rpow_of_nonneg hp0.le]
      _ ≤ ((6 : ℝ≥0∞) ^ d) ^ p *
            ∑ ω : Fin d → Fin 3,
              geometricMaximal volume (shiftedDyadicRectangles ω) f x ^ p := by
          gcongr
          exact iSup_le fun ω ↦ Finset.single_le_sum
            (f := fun ω' ↦ geometricMaximal volume (shiftedDyadicRectangles ω') f x ^ p)
            (fun _ _ ↦ zero_le) (Finset.mem_univ ω)
  have hmeas_sum : ∀ ω : Fin d → Fin 3,
      Measurable fun x ↦ geometricMaximal volume (shiftedDyadicRectangles ω) f x ^ p := fun ω ↦
    (measurable_geometricMaximal_shiftedDyadicRectangles ω f).pow_const p
  have hcard : (Fintype.card (Fin d → Fin 3) : ℝ≥0∞) = (3 : ℝ≥0∞) ^ d := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hconst_eq :
      ((6 : ℝ≥0∞) ^ d) ^ p * ((3 : ℝ≥0∞) ^ d * ENNReal.ofReal (((p / (p - 1)) ^ d) ^ p)) =
        ENNReal.ofReal ((6 ^ p * 3 * (p / (p - 1)) ^ p) ^ d) := by
    have h6 : ((6 : ℝ≥0∞) ^ d) ^ p = ENNReal.ofReal (((6 : ℝ) ^ p) ^ d) := by
      calc ((6 : ℝ≥0∞) ^ d) ^ p
          = (ENNReal.ofReal ((6 : ℝ) ^ d)) ^ p := by
            rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ENNReal.ofReal_pow (by norm_num)]
        _ = ENNReal.ofReal (((6 : ℝ) ^ d) ^ p) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ (6 : ℝ) ^ d) hp0.le
        _ = ENNReal.ofReal (((6 : ℝ) ^ p) ^ d) := by
            rw [← Real.rpow_natCast (6 : ℝ) d, ← Real.rpow_mul (by norm_num),
              mul_comm (d : ℝ) p, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have h3 : (3 : ℝ≥0∞) ^ d = ENNReal.ofReal ((3 : ℝ) ^ d) := by
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
    have hq : ((p / (p - 1)) ^ d) ^ p = ((p / (p - 1)) ^ p) ^ d := by
      rw [← Real.rpow_natCast (p / (p - 1)) d, ← Real.rpow_mul hconst_pos.le,
        mul_comm (d : ℝ) p, Real.rpow_mul hconst_pos.le, Real.rpow_natCast]
    have h6p_nn : 0 ≤ ((6 : ℝ) ^ p) ^ d := pow_nonneg (Real.rpow_nonneg (by norm_num) p) d
    have hmul_pos : 0 ≤ ((6 : ℝ) ^ p) ^ d * (3 : ℝ) ^ d :=
      mul_nonneg h6p_nn (pow_nonneg (by norm_num) d)
    rw [h6, h3, hq, ← mul_assoc, ← ENNReal.ofReal_mul h6p_nn, ← ENNReal.ofReal_mul hmul_pos,
      ← mul_pow, ← mul_pow]
  calc ∫⁻ x, geometricMaximal volume (axisParallelRectangles d) f x ^ p ∂volume
      ≤ ∫⁻ x, ((6 : ℝ≥0∞) ^ d) ^ p *
          ∑ ω : Fin d → Fin 3,
            geometricMaximal volume (shiftedDyadicRectangles ω) f x ^ p ∂volume :=
        lintegral_mono hpt
    _ = ((6 : ℝ≥0∞) ^ d) ^ p *
          ∑ ω : Fin d → Fin 3,
            ∫⁻ x, geometricMaximal volume (shiftedDyadicRectangles ω) f x ^ p ∂volume := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun ω _ ↦ hmeas_sum ω),
          lintegral_finsetSum _ fun ω _ ↦ hmeas_sum ω]
    _ ≤ ((6 : ℝ≥0∞) ^ d) ^ p *
          ∑ _ω : Fin d → Fin 3,
            ENNReal.ofReal (((p / (p - 1)) ^ d) ^ p) * ∫⁻ x, f x ^ p ∂volume := by
        gcongr with ω
        exact lintegral_rpow_geometricMaximal_shiftedDyadicRectangles_le ω hf hp
    _ = ((6 : ℝ≥0∞) ^ d) ^ p *
          ((3 : ℝ≥0∞) ^ d * ENNReal.ofReal (((p / (p - 1)) ^ d) ^ p)) *
          ∫⁻ x, f x ^ p ∂volume := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        ring
    _ = ENNReal.ofReal ((6 ^ p * 3 * (p / (p - 1)) ^ p) ^ d) * ∫⁻ x, f x ^ p ∂volume := by
        rw [hconst_eq]

/-- `L^p` integral bound (`1 < p`) for `axisParallelRectangles d` with constant
`((18 * (p / (p - 1))) ^ d) ^ p`. -/
theorem lintegral_rpow_geometricMaximal_axisParallelRectangles_le {d : ℕ}
    {f : (Fin d → ℝ) → ℝ≥0∞} (hf : AEMeasurable f volume) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, geometricMaximal volume (axisParallelRectangles d) f x ^ p ∂volume ≤
      ENNReal.ofReal (((18 * (p / (p - 1))) ^ d) ^ p) * ∫⁻ x, f x ^ p ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hconst_pos : 0 < p / (p - 1) := div_pos hp0 (sub_pos.2 hp)
  have h3_le : (3 : ℝ) ≤ 3 ^ p := by
    calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
      _ ≤ (3 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.le
  have hle : (6 ^ p * 3 * (p / (p - 1)) ^ p) ^ d ≤ ((18 * (p / (p - 1))) ^ d) ^ p := by
    rw [← Real.rpow_natCast (18 * (p / (p - 1))) d,
      ← Real.rpow_mul (mul_nonneg (by norm_num) hconst_pos.le),
      mul_comm (d : ℝ) p, Real.rpow_mul (mul_nonneg (by norm_num) hconst_pos.le),
      Real.rpow_natCast]
    refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) p)
      (by norm_num)) (Real.rpow_nonneg hconst_pos.le p)) ?_ d
    calc 6 ^ p * 3 * (p / (p - 1)) ^ p
        ≤ 6 ^ p * 3 ^ p * (p / (p - 1)) ^ p := by gcongr
      _ = (6 * 3) ^ p * (p / (p - 1)) ^ p := by
          rw [Real.mul_rpow (by norm_num) (by norm_num)]
      _ = (18 * (p / (p - 1))) ^ p := by
          rw [← Real.mul_rpow (by norm_num) hconst_pos.le]
          norm_num
  refine (lintegral_rpow_geometricMaximal_axisParallelRectangles_le_sharp hf hp).trans ?_
  gcongr

/-- **Strong `(p, p)` maximal inequality** (`1 < p`) for `axisParallelRectangles d`:
`eLpNorm (geometricMaximal volume (axisParallelRectangles d) f) (ENNReal.ofReal p) volume ≤`
`ENNReal.ofReal ((18 * (p / (p - 1))) ^ d) * eLpNorm f (ENNReal.ofReal p) volume`. -/
theorem eLpNorm_geometricMaximal_axisParallelRectangles_le (d : ℕ)
    (f : (Fin d → ℝ) → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    eLpNorm (geometricMaximal volume (axisParallelRectangles d) f)
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((18 * (p / (p - 1))) ^ d) * eLpNorm f (ENNReal.ofReal p) volume :=
  eLpNorm_le_of_aestronglyMeasurable_lintegral
    (measurable_geometricMaximal_axisParallelRectangles f)
    (pow_pos (mul_pos (by norm_num) (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp))) d) hp
    fun hf ↦ by
      simpa only [eNorm_eq_self] using
        lintegral_rpow_geometricMaximal_axisParallelRectangles_le hf hp

/-- Real-valued strong `(p, p)` maximal inequality (`1 < p`) for `axisParallelRectangles d`. -/
theorem eLpNorm_geometricMaximal_axisParallelRectangles_real_le (d : ℕ)
    (f : (Fin d → ℝ) → ℝ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (geometricMaximal volume (axisParallelRectangles d) f)
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((18 * (p / (p - 1))) ^ d) * eLpNorm f (ENNReal.ofReal p) volume :=
  eLpNorm_le_of_aestronglyMeasurable_lintegral
    (measurable_geometricMaximal_axisParallelRectangles f)
    (pow_pos (mul_pos (by norm_num) (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp))) d) hp
    fun hf ↦ by
      rw [← geometricMaximal_enorm volume (axisParallelRectangles d) f]
      exact lintegral_rpow_geometricMaximal_axisParallelRectangles_le hf hp

/-- Sharp `L^2` integral bound for the strong maximal operator over `axisParallelRectangles d`,
with constant `432 ^ d = (6 ^ 2 * 3 * 2 ^ 2) ^ d`. -/
theorem lintegral_sq_geometricMaximal_axisParallelRectangles_le (d : ℕ)
    {f : (Fin d → ℝ) → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ x, geometricMaximal volume (axisParallelRectangles d) f x ^ (2 : ℝ) ∂volume ≤
      (432 : ℝ≥0∞) ^ d * ∫⁻ x, f x ^ (2 : ℝ) ∂volume := by
  have h := lintegral_rpow_geometricMaximal_axisParallelRectangles_le_sharp hf one_lt_two
  have hconst :
      ENNReal.ofReal (((6 : ℝ) ^ (2 : ℝ) * 3 * (2 / (2 - 1)) ^ (2 : ℝ)) ^ d) =
        (432 : ℝ≥0∞) ^ d := by norm_num
  rwa [hconst] at h

/-- **Explicit `L^2` strong maximal inequality** for `axisParallelRectangles d`, with constant
`36 ^ d`. -/
theorem eLpNorm_strongMaximal_two_le (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    eLpNorm (geometricMaximal volume (axisParallelRectangles d) f) 2 volume ≤
      (36 : ℝ≥0∞) ^ d * eLpNorm f 2 volume := by
  have h := eLpNorm_geometricMaximal_axisParallelRectangles_real_le d f one_lt_two
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hconst : ENNReal.ofReal ((18 * ((2 : ℝ) / (2 - 1))) ^ d) = (36 : ℝ≥0∞) ^ d := by norm_num
  rwa [h2, hconst] at h

/-- **Strong maximal `L^2` Markov superlevel bound** for indicator functions of sets in
`Fin d → ℝ`: for `0 < t`, the measure of
`{x | ENNReal.ofReal t < geometricMaximal volume (axisParallelRectangles d) (U.indicator 1) x}`
is at most `(432 : ℝ≥0∞) ^ d * ENNReal.ofReal (t⁻¹ ^ 2) * volume U`. -/
theorem measure_gt_strongMaximal_indicator_le (d : ℕ) (U : Set (Fin d → ℝ)) {t : ℝ} (ht : 0 < t) :
    volume {x | ENNReal.ofReal t <
        geometricMaximal volume (axisParallelRectangles d) (U.indicator (1 : (Fin d → ℝ) → ℝ)) x} ≤
      (432 : ℝ≥0∞) ^ d * ENNReal.ofReal (t⁻¹ ^ 2) * volume U := by
  let U' : Set (Fin d → ℝ) := toMeasurable volume U
  have hUU' : U ⊆ U' := subset_toMeasurable volume U
  have hU'_meas : MeasurableSet U' := measurableSet_toMeasurable volume U
  have hU'_vol : volume U' = volume U := measure_toMeasurable U
  let g := geometricMaximal volume (axisParallelRectangles d) (U'.indicator (1 : (Fin d → ℝ) → ℝ))
  have hg_meas : Measurable g := measurable_geometricMaximal_axisParallelRectangles _
  have hsub :
      {x | ENNReal.ofReal t <
          geometricMaximal volume (axisParallelRectangles d)
            (U.indicator (1 : (Fin d → ℝ) → ℝ)) x} ⊆
        {x | ENNReal.ofReal t ≤ ‖g x‖ₑ} := by
    intro x hx
    rw [mem_ofPred_eq] at hx ⊢
    rw [eNorm_eq_self]
    refine hx.le.trans (geometricMaximal_mono_fun volume (axisParallelRectangles d) (fun y ↦ ?_) x)
    by_cases hy : y ∈ U
    · simp [indicator_of_mem hy, indicator_of_mem (hUU' hy)]
    · simp [indicator_of_notMem hy]
  have hmk := mul_meas_ge_le_pow_eLpNorm' (μ := volume) (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    (f := g) (ENNReal.ofReal t)
  simp only [ENNReal.toReal_ofNat] at hmk
  have ht0 : ENNReal.ofReal t ^ (2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht) ENNReal.ofReal_ne_top).ne'
  have ht_top : ENNReal.ofReal t ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top
  have hmeas_le : volume {x | ENNReal.ofReal t ≤ ‖g x‖ₑ} ≤
      ENNReal.ofReal (t⁻¹ ^ 2) * eLpNorm g 2 volume ^ (2 : ℝ) := by
    rw [← ENNReal.mul_le_mul_iff_right ht0 ht_top, ← mul_assoc,
      show ENNReal.ofReal t ^ (2 : ℝ) * ENNReal.ofReal (t⁻¹ ^ 2) = 1 by
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow ht.le,
          ← ENNReal.ofReal_mul (pow_nonneg ht.le 2), ← mul_pow, mul_inv_cancel₀ ht.ne',
          one_pow, ENNReal.ofReal_one],
      one_mul]
    exact hmk
  have hg_sq : eLpNorm g 2 volume ^ (2 : ℝ) = ∫⁻ x, g x ^ (2 : ℝ) ∂volume := by
    simpa only [ENNReal.toReal_ofNat] using
      TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) two_ne_zero ENNReal.ofNat_ne_top
        hg_meas.aemeasurable
  have hL2 : ∫⁻ x, g x ^ (2 : ℝ) ∂volume ≤ (432 : ℝ≥0∞) ^ d * volume U' := by
    have hu_meas :
        AEMeasurable (fun y : Fin d → ℝ ↦ ‖U'.indicator (1 : (Fin d → ℝ) → ℝ) y‖ₑ) volume :=
      ((measurable_const : Measurable (1 : (Fin d → ℝ) → ℝ)).indicator hU'_meas).eNorm.aemeasurable
    have hsq := lintegral_sq_geometricMaximal_axisParallelRectangles_le d hu_meas
    rw [geometricMaximal_enorm volume (axisParallelRectangles d)
      (U'.indicator (1 : (Fin d → ℝ) → ℝ))] at hsq
    refine hsq.trans_eq ?_
    congr 1
    calc ∫⁻ x, ‖U'.indicator (1 : (Fin d → ℝ) → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume
        = ∫⁻ x, U'.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) x ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ U'
          · simp [indicator_of_mem hx]
          · simp [indicator_of_notMem hx]
      _ = volume U' := lintegral_indicator_one hU'_meas
  calc volume {x | ENNReal.ofReal t <
          geometricMaximal volume (axisParallelRectangles d) (U.indicator (1 : (Fin d → ℝ) → ℝ)) x}
      ≤ volume {x | ENNReal.ofReal t ≤ ‖g x‖ₑ} := measure_mono hsub
    _ ≤ ENNReal.ofReal (t⁻¹ ^ 2) * eLpNorm g 2 volume ^ (2 : ℝ) := hmeas_le
    _ = ENNReal.ofReal (t⁻¹ ^ 2) * ∫⁻ x, g x ^ (2 : ℝ) ∂volume := by rw [hg_sq]
    _ ≤ ENNReal.ofReal (t⁻¹ ^ 2) * ((432 : ℝ≥0∞) ^ d * volume U') := by gcongr
    _ = (432 : ℝ≥0∞) ^ d * ENNReal.ofReal (t⁻¹ ^ 2) * volume U := by
        rw [hU'_vol]
        ring

end StrongMaximal

end

end MeasureTheory
