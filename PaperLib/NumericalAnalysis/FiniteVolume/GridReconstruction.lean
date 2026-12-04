module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.PolytopalLaxWendroff
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import TauCeti.Analysis.BoundedVariation.Compactness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sets.Opens
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-!
# 1D Finite-Volume Grid Reconstruction, BV Control, and Time-Lipschitz Bounds

Reusable finite-volume grid reconstruction and convergence infrastructure directly on canonical
`ℝ`, `ℤ → ℝ`, and `ℕ → ℤ → ℝ` (zero proxy structs):

1. **1D piecewise-constant finite-volume reconstruction** (`fvSpaceApprox`, `fvTimeSpaceApprox`):
   measurability, uniform `L^∞` bounds, cell-average identification, and `L^1_loc` time-Lipschitz
   bounds from conservative flux updates (`setLIntegral_fvTimeSpaceApprox_time_step_le`).
2. **BV control**: exact bound `TauCeti.totalVariationOn volume Ω (fvSpaceApprox dx u) ≤
   ENNReal.ofReal (discreteTotalVariation u)` via cellwise integration by parts and
   `TestFunction.divergenceCLM_apply_eq_deriv`, together with rational-time diagonal
   $L^1_{\mathrm{loc}}$ extraction (`exists_subseq_tendsto_rational_l1`) for BV compactness.
3. **1D scalar weak conservation solutions** (`IsWeakConservationSolution1D`):
   equivalence with `IsWeakConservationSolution` at `d = 1` via
   `ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ`, plus constant-state positive and negative
   witnesses.

## Main declarations

- `NumericalAnalysis.FiniteVolume.fvSpaceApprox`,
  `NumericalAnalysis.FiniteVolume.fvTimeSpaceApprox`,
  `NumericalAnalysis.FiniteVolume.measurable_fvSpaceApprox`,
  `NumericalAnalysis.FiniteVolume.aestronglyMeasurable_fvSpaceApprox`,
  `NumericalAnalysis.FiniteVolume.measurable_fvTimeSpaceApprox`,
  `NumericalAnalysis.FiniteVolume.aestronglyMeasurable_fvTimeSpaceApprox`,
  `NumericalAnalysis.FiniteVolume.abs_fvSpaceApprox_le`,
  `NumericalAnalysis.FiniteVolume.abs_fvTimeSpaceApprox_le`,
  `NumericalAnalysis.FiniteVolume.fvSpaceApprox_eq_of_mem_Ico`,
  `NumericalAnalysis.FiniteVolume.fvTimeSpaceApprox_eq_of_mem_Ico`,
  `NumericalAnalysis.FiniteVolume.setLIntegral_fvTimeSpaceApprox_time_step_le`.
- `NumericalAnalysis.FiniteVolume.totalVariationOn_fvSpaceApprox_le`,
  `NumericalAnalysis.FiniteVolume.exists_subseq_tendsto_rational_l1`.
- `NumericalAnalysis.FiniteVolume.IsWeakConservationSolution1D`,
  `NumericalAnalysis.FiniteVolume.isWeakConservationSolution1D_iff`,
  `NumericalAnalysis.FiniteVolume.isWeakConservationSolution1D_iff_fin1`,
  `NumericalAnalysis.FiniteVolume.isWeakConservationSolution1D_const`,
  `NumericalAnalysis.FiniteVolume.not_isWeakConservationSolution1D_const_mismatch`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions
open PaperLib.NumericalAnalysis.FiniteVolume

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. 1D Piecewise-Constant Finite-Volume Reconstructions -/

section GridReconstructionDefs

/-- Piecewise-constant spatial finite-volume reconstruction on the uniform grid of mesh width
`dx`: `fvSpaceApprox dx u x = u (cellIndex dx x)`. -/
noncomputable def fvSpaceApprox (dx : ℝ) (u : ℤ → ℝ) (x : ℝ) : ℝ :=
  u (cellIndex dx x)

/-- Definitional unfolding of `fvSpaceApprox`. -/
theorem fvSpaceApprox_def (dx : ℝ) (u : ℤ → ℝ) (x : ℝ) :
    fvSpaceApprox dx u x = u (cellIndex dx x) := rfl

/-- Evaluation formula for `fvSpaceApprox`. -/
@[simp, grind =]
theorem fvSpaceApprox_apply (dx : ℝ) (u : ℤ → ℝ) (x : ℝ) :
    fvSpaceApprox dx u x = u (cellIndex dx x) := rfl

/-- Piecewise-constant space-time finite-volume reconstruction on time step `dt` and mesh width
`dx`: `fvTimeSpaceApprox dt dx u t x = fvSpaceApprox dx (u ⌊t / dt⌋₊) x`. -/
noncomputable def fvTimeSpaceApprox (dt dx : ℝ) (u : ℕ → ℤ → ℝ) (t x : ℝ) : ℝ :=
  fvSpaceApprox dx (u (Nat.floor (t / dt))) x

/-- Definitional unfolding of `fvTimeSpaceApprox`. -/
theorem fvTimeSpaceApprox_def (dt dx : ℝ) (u : ℕ → ℤ → ℝ) (t x : ℝ) :
    fvTimeSpaceApprox dt dx u t x = fvSpaceApprox dx (u (Nat.floor (t / dt))) x := rfl

/-- Evaluation formula for `fvTimeSpaceApprox`. -/
@[simp, grind =]
theorem fvTimeSpaceApprox_apply (dt dx : ℝ) (u : ℕ → ℤ → ℝ) (t x : ℝ) :
    fvTimeSpaceApprox dt dx u t x = fvSpaceApprox dx (u (Nat.floor (t / dt))) x := rfl

/-- At `t = 0`, `fvTimeSpaceApprox` evaluates the initial spatial reconstruction `u 0`. -/
theorem fvTimeSpaceApprox_zero (dt dx : ℝ) (u : ℕ → ℤ → ℝ) (x : ℝ) :
    fvTimeSpaceApprox dt dx u 0 x = fvSpaceApprox dx (u 0) x := by
  simp [fvTimeSpaceApprox]

/-- Spatial reconstruction of a constant grid sequence equals that constant. -/
theorem fvSpaceApprox_const (dx c : ℝ) (x : ℝ) :
    fvSpaceApprox dx (fun _ ↦ c) x = c := rfl

/-- Space-time reconstruction of a constant grid sequence equals that constant. -/
theorem fvTimeSpaceApprox_const (dt dx c : ℝ) (t x : ℝ) :
    fvTimeSpaceApprox dt dx (fun _ _ ↦ c) t x = c := rfl

/-- On cell `j` (`x ∈ [cellLeftEdge dx j, cellRightEdge dx j)`), `fvSpaceApprox dx u x = u j`
whenever `dx > 0`. -/
theorem fvSpaceApprox_eq_of_mem_Ico {dx : ℝ} (hdx : 0 < dx) (u : ℤ → ℝ) {j : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j)) :
    fvSpaceApprox dx u x = u j := by
  rw [fvSpaceApprox_apply, ← eq_cellIndex_of_isCellIndex hdx hx]

/-- On time slab `[n * dt, (n + 1) * dt)` and cell `[cellLeftEdge dx j, cellRightEdge dx j)`,
`fvTimeSpaceApprox dt dx u t x = u n j` when `dt > 0` and `dx > 0`. -/
theorem fvTimeSpaceApprox_eq_of_mem_Ico {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (u : ℕ → ℤ → ℝ) {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)) {j : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j)) :
    fvTimeSpaceApprox dt dx u t x = u n j := by
  rw [fvTimeSpaceApprox_apply, fvSpaceApprox_eq_of_mem_Ico hdx _ hx]
  congr 1
  rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hdt.le)]
  exact ⟨(le_div_iff₀ hdt).mpr ht.1, (div_lt_iff₀ hdt).mpr (by simpa [Nat.cast_add] using ht.2)⟩

/-- Uniform `L^∞` bound for `fvSpaceApprox`. -/
theorem abs_fvSpaceApprox_le {dx M : ℝ} (u : ℤ → ℝ) (hu : ∀ j, |u j| ≤ M) (x : ℝ) :
    |fvSpaceApprox dx u x| ≤ M := hu _

/-- Uniform `L^∞` bound for `fvTimeSpaceApprox`. -/
theorem abs_fvTimeSpaceApprox_le {dt dx M : ℝ} (u : ℕ → ℤ → ℝ)
    (hu : ∀ n j, |u n j| ≤ M) (t x : ℝ) :
    |fvTimeSpaceApprox dt dx u t x| ≤ M := hu _ _

private lemma measurable_intFloor_div_add_half (dx : ℝ) :
    Measurable (fun x : ℝ ↦ ⌊x / dx + 1 / 2⌋) := by
  have hmon : Monotone (Int.floor : ℝ → ℤ) := fun _ _ h ↦ Int.floor_mono h
  exact hmon.measurable.comp ((measurable_id.div_const dx).add_const (1 / 2))

/-- Measurability of `fvSpaceApprox dx u`. -/
theorem measurable_fvSpaceApprox (dx : ℝ) (u : ℤ → ℝ) :
    Measurable (fvSpaceApprox dx u) :=
  (measurable_of_countable u).comp (measurable_intFloor_div_add_half dx)

/-- Strong a.e. measurability of `fvSpaceApprox dx u`. -/
theorem aestronglyMeasurable_fvSpaceApprox (dx : ℝ) (u : ℤ → ℝ) :
    AEStronglyMeasurable (fvSpaceApprox dx u) volume :=
  (measurable_fvSpaceApprox dx u).aestronglyMeasurable

/-- Measurability of `Function.uncurry (fvTimeSpaceApprox dt dx u)` on `ℝ × ℝ`. -/
theorem measurable_fvTimeSpaceApprox (dt dx : ℝ) (u : ℕ → ℤ → ℝ) :
    Measurable (Function.uncurry (fvTimeSpaceApprox dt dx u)) := by
  have hfloor_t : Measurable (fun p : ℝ × ℝ ↦ Nat.floor (p.1 / dt)) := by
    have hmon : Monotone (Nat.floor : ℝ → ℕ) := fun _ _ h ↦ Nat.floor_mono h
    exact hmon.measurable.comp (measurable_fst.div_const dt)
  have hcell_x : Measurable (fun p : ℝ × ℝ ↦ cellIndex dx p.2) :=
    (measurable_intFloor_div_add_half dx).comp measurable_snd
  exact (measurable_of_countable (Function.uncurry u)).comp (hfloor_t.prodMk hcell_x)

/-- Strong a.e. measurability of `Function.uncurry (fvTimeSpaceApprox dt dx u)`. -/
theorem aestronglyMeasurable_fvTimeSpaceApprox (dt dx : ℝ) (u : ℕ → ℤ → ℝ) :
    AEStronglyMeasurable (Function.uncurry (fvTimeSpaceApprox dt dx u)) volume :=
  (measurable_fvTimeSpaceApprox dt dx u).aestronglyMeasurable

end GridReconstructionDefs

/-! ### 2. Total Variation Control for 1D Piecewise-Constant Grid Functions -/

section TotalVariationControl

private lemma cell_Ico_pairwise_disjoint {dx : ℝ} (hdx : 0 < dx) :
    Pairwise fun j k : ℤ ↦
      Disjoint (Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j))
        (Set.Ico (cellLeftEdge dx k) (cellRightEdge dx k)) := by
  intro j k hne
  rw [Set.disjoint_left]
  intro x hj hk
  exact hne ((eq_cellIndex_of_isCellIndex hdx hj).trans (eq_cellIndex_of_isCellIndex hdx hk).symm)

private lemma cell_Ico_iUnion_eq_univ {dx : ℝ} (hdx : 0 < dx) :
    (⋃ j : ℤ, Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨cellIndex dx x, isCellIndex_cellIndex hdx x⟩

private lemma integral_fvSpaceApprox_mul_deriv_eq_sum {dx : ℝ} (hdx : 0 < dx)
    (u : ℤ → ℝ) {Ω : Opens ℝ} (φ : 𝓓(Ω, ℝ)) :
    ∃ N : ℤ, 0 ≤ N ∧
      ∫ x : ℝ, TestFunction.divergenceCLM φ x * fvSpaceApprox dx u x =
        ∑ j ∈ Finset.Icc (-N) N, (u j - u (j + 1)) * φ (cellRightEdge dx j) := by
  have hφ_cd : ContDiff ℝ 1 (φ : ℝ → ℝ) := (φ.contDiff.of_le (by simp))
  have hφ_supp : HasCompactSupport (φ : ℝ → ℝ) := φ.hasCompactSupport
  obtain ⟨R, hR_pos, hR⟩ := hφ_supp.isBounded.exists_pos_norm_lt
  have hφ_zero : ∀ x : ℝ, R ≤ |x| → (φ : ℝ → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have h1 : ‖x‖ < R := hR x hm
      rw [Real.norm_eq_abs] at h1
      linarith
  have hφ_deriv_zero : ∀ x : ℝ, R ≤ |x| → deriv (φ : ℝ → ℝ) x = 0 := fun x hx ↦
    deriv_eq_zero_of_notMem_tsupport fun hm ↦ by
      have h1 : ‖x‖ < R := hR x hm
      rw [Real.norm_eq_abs] at h1
      linarith
  let N : ℤ := ⌈R / dx⌉ + 2
  have hN_nonneg : 0 ≤ N := by
    dsimp only [N]
    have h0 : (0 : ℝ) ≤ R / dx := div_nonneg hR_pos.le hdx.le
    have h1 : (0 : ℤ) ≤ ⌈R / dx⌉ := Int.ceil_nonneg h0
    omega
  have hR_le_left : cellLeftEdge dx (-N) ≤ -R := by
    rw [cellLeftEdge_def, Int.cast_neg]
    have hceil : R / dx ≤ (⌈R / dx⌉ : ℝ) := Int.le_ceil _
    have h1 : R / dx + 1 / 2 ≤ (N : ℝ) - 1 / 2 := by
      dsimp only [N]; push_cast; linarith
    have h2 : R ≤ ((N : ℝ) - 1 / 2) * dx := by
      calc R = (R / dx) * dx := (div_mul_cancel₀ R hdx.ne').symm
        _ ≤ ((N : ℝ) - 1 / 2) * dx := mul_le_mul_of_nonneg_right (by linarith) hdx.le
    linarith
  have hR_le_right : R ≤ cellRightEdge dx N := by
    rw [cellRightEdge_def]
    have hceil : R / dx ≤ (⌈R / dx⌉ : ℝ) := Int.le_ceil _
    calc R = (R / dx) * dx := (div_mul_cancel₀ R hdx.ne').symm
      _ ≤ ((N : ℝ) + 1 / 2) * dx := mul_le_mul_of_nonneg_right
          (by dsimp only [N]; push_cast; linarith) hdx.le
  have hφ_left_edge : φ (cellLeftEdge dx (-N)) = 0 :=
    hφ_zero _ (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hφ_right_edge : φ (cellRightEdge dx N) = 0 :=
    hφ_zero _ (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hint_glob : Integrable (fun x : ℝ ↦ deriv (φ : ℝ → ℝ) x * fvSpaceApprox dx u x) volume := by
    have hbd_loc : ∃ M : ℝ, ∀ j ∈ Finset.Icc (-N) N, |u j| ≤ M := by
      by_cases hne : (Finset.Icc (-N) N).Nonempty
      · obtain ⟨j0, _, hj0⟩ := (Finset.Icc (-N) N).exists_max_image (fun j ↦ |u j|) hne
        exact ⟨|u j0|, fun j hj ↦ hj0 j hj⟩
      · exact ⟨0, fun j hj ↦ (hne ⟨j, hj⟩).elim⟩
    obtain ⟨Mu, hMu⟩ := hbd_loc
    have hbound : ∀ x : ℝ, |deriv (φ : ℝ → ℝ) x * fvSpaceApprox dx u x| ≤
        |deriv (φ : ℝ → ℝ) x| * max Mu 0 := fun x ↦ by
      rw [abs_mul]
      by_cases hx : x ∈ Set.Ico (cellLeftEdge dx (-N)) (cellRightEdge dx N)
      · have hj_lo : -N ≤ cellIndex dx x := by
          have hci := isCellIndex_cellIndex hdx x
          by_contra hlt
          push Not at hlt
          have hle : cellRightEdge dx (cellIndex dx x) ≤ cellLeftEdge dx (-N) := by
            rw [cellRightEdge_def, cellLeftEdge_def]
            have h1 : cellIndex dx x + 1 ≤ -N := by omega
            have h2 : ((cellIndex dx x + 1 : ℤ) : ℝ) ≤ ((-N : ℤ) : ℝ) := by exact_mod_cast h1
            push_cast at h2
            have hcast : (cellIndex dx x : ℝ) + 1 / 2 ≤ ((-N : ℤ) : ℝ) - 1 / 2 := by
              push_cast at h2 ⊢; linarith
            exact mul_le_mul_of_nonneg_right hcast hdx.le
          linarith [hx.1, hci.2]
        have hj_hi : cellIndex dx x ≤ N := by
          have hci := isCellIndex_cellIndex hdx x
          by_contra hgt
          push Not at hgt
          have hle : cellRightEdge dx N ≤ cellLeftEdge dx (cellIndex dx x) := by
            rw [cellRightEdge_def, cellLeftEdge_def]
            have : N + 1 ≤ cellIndex dx x := by omega
            have hcast : (N : ℝ) + 1 / 2 ≤ (cellIndex dx x : ℝ) - 1 / 2 := by
              have h1 : ((N + 1 : ℤ) : ℝ) ≤ (cellIndex dx x : ℝ) := by exact_mod_cast this
              push_cast at h1; linarith
            exact mul_le_mul_of_nonneg_right hcast hdx.le
          linarith [hx.2, hci.1]
        exact mul_le_mul_of_nonneg_left
          ((hMu _ (Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩)).trans (le_max_left Mu 0)) (abs_nonneg _)
      · have hzero : deriv (φ : ℝ → ℝ) x = 0 := by
          rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hx
          rcases hx with hx1 | hx2
          · exact hφ_deriv_zero x (by rw [abs_of_nonpos (by linarith)]; linarith)
          · exact hφ_deriv_zero x (by rw [abs_of_nonneg (by linarith)]; linarith)
        simp [hzero]
    refine (((hφ_cd.continuous_deriv le_rfl).norm.integrable_of_hasCompactSupport
      hφ_supp.deriv.norm).mul_const (max Mu 0)).mono' ?_ ?_
    · exact (hφ_cd.continuous_deriv le_rfl).aestronglyMeasurable.mul
        (aestronglyMeasurable_fvSpaceApprox dx u)
    · filter_upwards with x; simpa [Real.norm_eq_abs] using hbound x
  have hdiv_eq : ∫ x : ℝ, TestFunction.divergenceCLM φ x * fvSpaceApprox dx u x =
      ∫ x in Set.Ico (cellLeftEdge dx (-N)) (cellRightEdge dx N),
        deriv (φ : ℝ → ℝ) x * fvSpaceApprox dx u x := by
    have hrew : (fun x : ℝ ↦ TestFunction.divergenceCLM φ x * fvSpaceApprox dx u x) =
        fun x ↦ deriv (φ : ℝ → ℝ) x * fvSpaceApprox dx u x :=
      funext fun x ↦ by rw [TestFunction.divergenceCLM_apply_eq_deriv]
    rw [hrew, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hx
    rcases hx with hx1 | hx2
    · rw [hφ_deriv_zero x (by rw [abs_of_nonpos (by linarith)]; linarith), zero_mul]
    · rw [hφ_deriv_zero x (by rw [abs_of_nonneg (by linarith)]; linarith), zero_mul]
  have hcell_union : (⋃ j ∈ Finset.Icc (-N) N,
      Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j)) =
      Set.Ico (cellLeftEdge dx (-N)) (cellRightEdge dx N) := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, Set.mem_Ico]
    constructor
    · rintro ⟨j, ⟨hj1, hj2⟩, hx1, hx2⟩
      have hleft : cellLeftEdge dx (-N) ≤ cellLeftEdge dx j := by
        rw [cellLeftEdge_def, cellLeftEdge_def]
        have hj1' : ((-N : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        exact mul_le_mul_of_nonneg_right (by linarith) hdx.le
      have hright : cellRightEdge dx j ≤ cellRightEdge dx N := by
        rw [cellRightEdge_def, cellRightEdge_def]
        have hj2' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj2
        exact mul_le_mul_of_nonneg_right (by linarith) hdx.le
      exact ⟨hleft.trans hx1, hx2.trans_le hright⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨cellIndex dx x, ⟨?_, ?_⟩, isCellIndex_cellIndex hdx x⟩
      · by_contra hlt; push Not at hlt
        have hci := isCellIndex_cellIndex hdx x
        have hle : cellRightEdge dx (cellIndex dx x) ≤ cellLeftEdge dx (-N) := by
          rw [cellRightEdge_def, cellLeftEdge_def]
          have h1 : cellIndex dx x + 1 ≤ -N := by omega
          have h2 : (cellIndex dx x : ℝ) + 1 ≤ -(N : ℝ) := by exact_mod_cast h1
          have h3 : (cellIndex dx x : ℝ) + 1 / 2 ≤ (-(N : ℝ)) - 1 / 2 := by linarith
          exact mul_le_mul_of_nonneg_right (by simpa [Int.cast_neg] using h3) hdx.le
        linarith [hci.2]
      · by_contra hgt; push Not at hgt
        have hci := isCellIndex_cellIndex hdx x
        have hle : cellRightEdge dx N ≤ cellLeftEdge dx (cellIndex dx x) := by
          rw [cellRightEdge_def, cellLeftEdge_def]
          have h1 : N + 1 ≤ cellIndex dx x := by omega
          have h2 : (N : ℝ) + 1 ≤ (cellIndex dx x : ℝ) := by exact_mod_cast h1
          exact mul_le_mul_of_nonneg_right (by linarith) hdx.le
        linarith [hci.1]
  have hsum_int : ∫ x in Set.Ico (cellLeftEdge dx (-N)) (cellRightEdge dx N),
        deriv (φ : ℝ → ℝ) x * fvSpaceApprox dx u x =
      ∑ j ∈ Finset.Icc (-N) N, ∫ x in Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j),
        deriv (φ : ℝ → ℝ) x * fvSpaceApprox dx u x := by
    rw [← hcell_union]
    exact integral_biUnion_finset (Finset.Icc (-N) N)
      (fun j _ ↦ measurableSet_Ico)
      (fun a _ b _ hab ↦ cell_Ico_pairwise_disjoint hdx hab)
      (fun j _ ↦ hint_glob.integrableOn)
  have hcell_eval : ∀ j : ℤ,
      ∫ x in Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j),
        deriv (φ : ℝ → ℝ) x * fvSpaceApprox dx u x =
      u j * (φ (cellRightEdge dx j) - φ (cellLeftEdge dx j)) := fun j ↦ by
    have hcongr : ∫ x in Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j),
          deriv (φ : ℝ → ℝ) x * fvSpaceApprox dx u x =
        ∫ x in Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j), deriv (φ : ℝ → ℝ) x * u j := by
      refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      rw [fvSpaceApprox_eq_of_mem_Ico hdx u hx]
    have hIoc : ∫ x in Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j), deriv (φ : ℝ → ℝ) x =
        ∫ x in cellLeftEdge dx j..cellRightEdge dx j, deriv (φ : ℝ → ℝ) x := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
        intervalIntegral.integral_of_le (cellLeftEdge_lt_cellRightEdge hdx j).le]
    have hftc : ∫ x in cellLeftEdge dx j..cellRightEdge dx j, deriv (φ : ℝ → ℝ) x =
        φ (cellRightEdge dx j) - φ (cellLeftEdge dx j) :=
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (hφ_cd.differentiable one_ne_zero x))
        ((hφ_cd.continuous_deriv le_rfl).intervalIntegrable _ _)
    rw [hcongr, integral_mul_const, hIoc, hftc]
    ring
  refine ⟨N, hN_nonneg, ?_⟩
  rw [hdiv_eq, hsum_int]
  simp_rw [hcell_eval]
  have hrew_sum : ∑ j ∈ Finset.Icc (-N) N, u j * (φ (cellRightEdge dx j) - φ (cellLeftEdge dx j)) =
      (∑ j ∈ Finset.Icc (-N) N, u j * φ (cellRightEdge dx j)) -
        ∑ j ∈ Finset.Icc (-N) N, u j * φ (cellLeftEdge dx j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hshift_left : ∑ j ∈ Finset.Icc (-N) N, u j * φ (cellLeftEdge dx j) =
      (∑ j ∈ Finset.Icc (-N) (N - 1), u (j + 1) * φ (cellRightEdge dx j)) +
        u (-N) * φ (cellLeftEdge dx (-N)) := by
    have hbij : ∑ j ∈ Finset.Icc (-N) N, u j * φ (cellLeftEdge dx j) =
        ∑ k ∈ Finset.Icc (-N - 1) (N - 1), u (k + 1) * φ (cellLeftEdge dx (k + 1)) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ hab; omega
      · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro j _; rw [sub_add_cancel]
    have hsplit : Finset.Icc (-N - 1) (N - 1) = insert (-N - 1) (Finset.Icc (-N) (N - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : -N - 1 ∉ Finset.Icc (-N) (N - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hbij, hsplit, Finset.sum_insert hnot]
    have hsub1 : (-N - 1 : ℤ) + 1 = -N := by omega
    rw [hsub1, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← cellRightEdge_eq_succ_cellLeftEdge dx j]
  have hsplit_right : ∑ j ∈ Finset.Icc (-N) N, u j * φ (cellRightEdge dx j) =
      (∑ j ∈ Finset.Icc (-N) (N - 1), u j * φ (cellRightEdge dx j)) +
        u N * φ (cellRightEdge dx N) := by
    have hsplit : Finset.Icc (-N) N = insert N (Finset.Icc (-N) (N - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N ∉ Finset.Icc (-N) (N - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, add_comm]
  have hsplit_res : ∑ j ∈ Finset.Icc (-N) N, (u j - u (j + 1)) * φ (cellRightEdge dx j) =
      ∑ j ∈ Finset.Icc (-N) (N - 1), (u j - u (j + 1)) * φ (cellRightEdge dx j) := by
    have hsplit : Finset.Icc (-N) N = insert N (Finset.Icc (-N) (N - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N ∉ Finset.Icc (-N) (N - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, hφ_right_edge, mul_zero, zero_add]
  rw [hrew_sum, hsplit_right, hshift_left, hφ_left_edge, hφ_right_edge, mul_zero, mul_zero,
    add_zero, add_zero, hsplit_res, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact BV control of the 1D piecewise-constant reconstruction: on any open set `Ω ⊆ ℝ`,
$$\mathrm{totalVariationOn}(\mathrm{volume}, \Omega, \mathrm{fvSpaceApprox}(\Delta x, u)) \le
  \mathrm{ENNReal.ofReal}(\mathrm{discreteTotalVariation}(u)).$$ -/
theorem totalVariationOn_fvSpaceApprox_le {dx : ℝ} (hdx : 0 < dx) {u : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) (Ω : Opens ℝ) :
    TauCeti.totalVariationOn volume Ω (fvSpaceApprox dx u) ≤
      ENNReal.ofReal (discreteTotalVariation u) := by
  rw [TauCeti.totalVariationOn_le_iff]
  intro φ hφ
  obtain ⟨N, hN_nonneg, hsum_eq⟩ := integral_fvSpaceApprox_mul_deriv_eq_sum hdx u φ
  rw [hsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ j ∈ Finset.Icc (-N) N, (u j - u (j + 1)) * φ (cellRightEdge dx j)
      ≤ ∑ j ∈ Finset.Icc (-N) N, |u (j + 1) - u j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : (u j - u (j + 1)) * φ (cellRightEdge dx j) ≤
            |(u j - u (j + 1)) * φ (cellRightEdge dx j)| := le_abs_self _
        have h2 : |(u j - u (j + 1)) * φ (cellRightEdge dx j)| ≤ |u j - u (j + 1)| * 1 := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using hφ (cellRightEdge dx j)) (abs_nonneg _)
        rw [mul_one, abs_sub_comm] at h2
        exact h1.trans h2
    _ ≤ discreteTotalVariation u := by
        rw [discreteTotalVariation_def]
        exact Summable.sum_le_tsum (Finset.Icc (-N) N) (fun _ _ ↦ abs_nonneg _) hu

end TotalVariationControl

/-! ### 3. Time-Continuity, BV Compactness, and Weak Convergence -/

section WeakSolution1D

/-- Weak solution predicate for the 1D scalar conservation law $\partial_t u + \partial_x(f(u)) = 0$
on $(0, \infty) \times \mathbb{R}$ with initial datum `u₀`, requiring local integrability of `u₀` on
$\mathbb{R}$ and of `u` and `f ∘ u` on $[0, \infty) \times \mathbb{R}$. -/
def IsWeakConservationSolution1D (f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  LocallyIntegrable u₀ volume ∧
  LocallyIntegrable (Function.uncurry u) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
  LocallyIntegrable (fun p : ℝ × ℝ ↦ f (u p.1 p.2))
    ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
  ∀ φ : ℝ → ℝ → ℝ,
    ContDiff ℝ 1 (Function.uncurry φ) →
    HasCompactSupport (Function.uncurry φ) →
    (∫ x : ℝ, u₀ x * φ 0 x) +
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ,
        (u t x * deriv (fun s ↦ φ s x) t +
          f (u t x) * deriv (fun y ↦ φ t y) x) = 0

/-- Definitional unfolding of `IsWeakConservationSolution1D`. -/
@[grind =]
theorem isWeakConservationSolution1D_iff {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsWeakConservationSolution1D f u₀ u ↔
      LocallyIntegrable u₀ volume ∧
      LocallyIntegrable (Function.uncurry u) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
      LocallyIntegrable (fun p : ℝ × ℝ ↦ f (u p.1 p.2))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
      ∀ φ : ℝ → ℝ → ℝ,
        ContDiff ℝ 1 (Function.uncurry φ) →
        HasCompactSupport (Function.uncurry φ) →
        (∫ x : ℝ, u₀ x * φ 0 x) +
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ,
            (u t x * deriv (fun s ↦ φ s x) t +
              f (u t x) * deriv (fun y ↦ φ t y) x) = 0 := Iff.rfl

/-- Exact equivalence between `IsWeakConservationSolution1D` on `ℝ` and
`IsWeakConservationSolution` on `Fin 1 → ℝ` via `ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ`. -/
theorem isWeakConservationSolution1D_iff_fin1 {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsWeakConservationSolution1D f u₀ u ↔
      IsWeakConservationSolution (fun s _ ↦ f s)
        (fun y : Fin 1 → ℝ ↦ u₀ (y 0))
        (fun t (y : Fin 1 → ℝ) ↦ u t (y 0)) := by
  let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let me : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving me volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hmp_symm : MeasurePreserving me.symm volume volume := hmp.symm
  let μt : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let me2 : (ℝ × (Fin 1 → ℝ)) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.refl ℝ).prodCongr me
  let he2 : (ℝ × (Fin 1 → ℝ)) ≃ₜ (ℝ × ℝ) := (Homeomorph.refl ℝ).prodCongr e.toHomeomorph
  have hmp2 : MeasurePreserving me2 (μt.prod volume) (μt.prod volume) :=
    (MeasurePreserving.id μt).prod hmp
  have hmp2_symm : MeasurePreserving me2.symm (μt.prod volume) (μt.prod volume) := hmp2.symm
  have hme_symm : ∀ x : ℝ, ((me.symm x : Fin 1 → ℝ) 0) = x := fun _ ↦ rfl
  have hloc_init : LocallyIntegrable u₀ volume ↔
      LocallyIntegrable (fun y : Fin 1 → ℝ ↦ u₀ (y 0)) volume := by
    constructor
    · intro h
      rw [locallyIntegrable_iff]
      intro K hK
      have hK' : IsCompact (e.toHomeomorph '' K) := hK.image e.toHomeomorph.continuous
      have hint := h.integrableOn_isCompact hK'
      have hpre : me ⁻¹' (e.toHomeomorph '' K) = K := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun ⟨z, hz, hzy⟩ ↦ by
          have : z = y := e.toHomeomorph.injective hzy
          rwa [← this], fun hy ↦ ⟨y, hy, rfl⟩⟩
      have hcomp := (hmp.integrableOn_comp_preimage me.measurableEmbedding).mpr hint
      rwa [hpre] at hcomp
    · intro h
      rw [locallyIntegrable_iff]
      intro K hK
      have hK' : IsCompact (e.toHomeomorph.symm '' K) := hK.image e.toHomeomorph.symm.continuous
      have hint := h.integrableOn_isCompact hK'
      have hpre : me.symm ⁻¹' (e.toHomeomorph.symm '' K) = K := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun ⟨z, hz, hzx⟩ ↦ by
          have : z = x := e.toHomeomorph.symm.injective hzx
          rwa [← this], fun hx ↦ ⟨x, hx, rfl⟩⟩
      have hcomp := (hmp_symm.integrableOn_comp_preimage me.symm.measurableEmbedding).mpr hint
      rwa [hpre] at hcomp
  have hloc_prod : ∀ g : ℝ × ℝ → ℝ,
      LocallyIntegrable g (μt.prod volume) ↔
        LocallyIntegrable (fun p : ℝ × (Fin 1 → ℝ) ↦ g (p.1, p.2 0)) (μt.prod volume) := by
    intro g
    constructor
    · intro h
      rw [locallyIntegrable_iff]
      intro K hK
      have hK' : IsCompact (he2 '' K) := hK.image he2.continuous
      have hint := h.integrableOn_isCompact hK'
      have hpre : me2 ⁻¹' (he2 '' K) = K := by
        ext p
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun ⟨q, hq, hqp⟩ ↦ by
          have : q = p := he2.injective hqp
          rwa [← this], fun hp ↦ ⟨p, hp, rfl⟩⟩
      have hcomp := (hmp2.integrableOn_comp_preimage me2.measurableEmbedding).mpr hint
      rwa [hpre] at hcomp
    · intro h
      rw [locallyIntegrable_iff]
      intro K hK
      have hK' : IsCompact (he2.symm '' K) := hK.image he2.symm.continuous
      have hint := h.integrableOn_isCompact hK'
      have hpre : me2.symm ⁻¹' (he2.symm '' K) = K := by
        ext p
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun ⟨q, hq, hqp⟩ ↦ by
          have : q = p := he2.symm.injective hqp
          rwa [← this], fun hp ↦ ⟨p, hp, rfl⟩⟩
      have hcomp := (hmp2_symm.integrableOn_comp_preimage me2.symm.measurableEmbedding).mpr hint
      rwa [hpre] at hcomp
  have hloc_flux_cod :
      LocallyIntegrable (fun p : ℝ × (Fin 1 → ℝ) ↦ f (u p.1 (p.2 0))) (μt.prod volume) ↔
        LocallyIntegrable (fun p : ℝ × (Fin 1 → ℝ) ↦ fun _ : Fin 1 ↦ f (u p.1 (p.2 0)))
          (μt.prod volume) := by
    rw [locallyIntegrable_iff, locallyIntegrable_iff]
    constructor
    · intro h K hK
      exact e.symm.toContinuousLinearMap.integrable_comp (h K hK)
    · intro h K hK
      exact e.toContinuousLinearMap.integrable_comp (h K hK)
  have hderiv_pullback : ∀ {ψ : ℝ → ℝ} {x : Fin 1 → ℝ},
      ContDiff ℝ 1 ψ →
      fderiv ℝ (fun y : Fin 1 → ℝ ↦ ψ (y 0)) x (Pi.single 0 1) = deriv ψ (x 0) := by
    intro ψ x hψ
    have h1 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    have h2 : HasDerivAt ψ (deriv ψ (x 0)) (x 0) :=
      (hψ.differentiable one_ne_zero (x 0)).hasDerivAt
    have hcomp := HasDerivAt.comp_hasFDerivAt x h2 h1
    change fderiv ℝ (ψ ∘ fun y : Fin 1 → ℝ ↦ y 0) x (Pi.single 0 1) = deriv ψ (x 0)
    rw [hcomp.fderiv]
    simp
  have hderiv_pushforward : ∀ {ψ : (Fin 1 → ℝ) → ℝ} {x : ℝ},
      ContDiff ℝ 1 ψ →
      deriv (fun z : ℝ ↦ ψ (fun _ : Fin 1 ↦ z)) x =
        fderiv ℝ ψ (fun _ : Fin 1 ↦ x) (Pi.single 0 1) := by
    intro ψ x hψ
    have h1 : HasDerivAt (fun z : ℝ ↦ (fun _ : Fin 1 ↦ z)) (Pi.single 0 (1 : ℝ)) x := by
      have hsingle : Pi.single (0 : Fin 1) (1 : ℝ) = fun _ : Fin 1 ↦ (1 : ℝ) := by
        ext i; rw [Fin.fin_one_eq_zero i, Pi.single_eq_same]
      rw [hsingle, hasDerivAt_iff_tendsto_slope]
      have hslope : slope (fun z (_ : Fin 1) ↦ z) x = fun y (_ : Fin 1) ↦ slope id x y := by
        ext y i; rfl
      simpa [hslope] using tendsto_pi_nhds.mpr fun _ ↦ (hasDerivAt_id x).tendsto_slope
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ (fun _ : Fin 1 ↦ x)) (fun _ : Fin 1 ↦ x) :=
      (hψ.differentiable one_ne_zero _).hasFDerivAt
    exact (h2.comp_hasDerivAt x h1).deriv
  have hweak_iff :
      (∀ φ : ℝ → ℝ → ℝ,
        ContDiff ℝ 1 (Function.uncurry φ) →
        HasCompactSupport (Function.uncurry φ) →
        (∫ x : ℝ, u₀ x * φ 0 x) +
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ,
            (u t x * deriv (fun s ↦ φ s x) t +
              f (u t x) * deriv (fun y ↦ φ t y) x) = 0) ↔
      (∀ φ : ℝ → (Fin 1 → ℝ) → ℝ,
        ContDiff ℝ 1 (Function.uncurry φ) →
        HasCompactSupport (Function.uncurry φ) →
        (∫ x : Fin 1 → ℝ, u₀ (x 0) * φ 0 x) +
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin 1 → ℝ,
            (u t (x 0) * deriv (fun s ↦ φ s x) t +
              ∑ i : Fin 1, f (u t (x 0)) * fderiv ℝ (φ t) x (Pi.single i 1)) = 0) := by
    constructor
    · intro hweak φ hφ hsupp
      let φ1 : ℝ → ℝ → ℝ := fun t x ↦ φ t (fun _ : Fin 1 ↦ x)
      have hφ1 : ContDiff ℝ 1 (Function.uncurry φ1) :=
        hφ.comp (contDiff_fst.prodMk (contDiff_pi.mpr fun _ ↦ contDiff_snd))
      have hsupp1 : HasCompactSupport (Function.uncurry φ1) := by
        let f_pull : ℝ × ℝ → ℝ × (Fin 1 → ℝ) := fun p ↦ (p.1, fun _ ↦ p.2)
        let f_push : ℝ × (Fin 1 → ℝ) → ℝ × ℝ := fun p ↦ (p.1, p.2 0)
        have hsub : tsupport (Function.uncurry φ1) ⊆ f_push '' tsupport (Function.uncurry φ) := by
          refine closure_minimal (fun p hp ↦ ?_) (hsupp.isCompact.image
            (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))).isClosed
          exact ⟨f_pull p, subset_tsupport _ hp, Prod.ext rfl rfl⟩
        exact HasCompactSupport.of_support_subset_isCompact
          (hsupp.isCompact.image (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)))
          (subset_tsupport _ |>.trans hsub)
      have hres := hweak φ1 hφ1 hsupp1
      have hinit : (∫ y : Fin 1 → ℝ, u₀ (y 0) * φ 0 y) = ∫ x : ℝ, u₀ x * φ1 0 x := by
        rw [← hmp_symm.integral_comp' (g := fun y : Fin 1 → ℝ ↦ u₀ (y 0) * φ 0 y)]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have hmx : (me.symm x : Fin 1 → ℝ) = fun _ : Fin 1 ↦ x := funext fun i ↦ by
          rw [Fin.fin_one_eq_zero i]; rfl
        simp [φ1, hmx, hme_symm]
      have hspace : ∀ t : ℝ,
          (∫ y : Fin 1 → ℝ, (u t (y 0) * deriv (fun s ↦ φ s y) t +
            ∑ i : Fin 1, f (u t (y 0)) * fderiv ℝ (φ t) y (Pi.single i 1))) =
          ∫ x : ℝ, (u t x * deriv (fun s ↦ φ1 s x) t +
            f (u t x) * deriv (fun z ↦ φ1 t z) x) := fun t ↦ by
        rw [← hmp_symm.integral_comp' (g := fun y : Fin 1 → ℝ ↦
          u t (y 0) * deriv (fun s ↦ φ s y) t +
            ∑ i : Fin 1, f (u t (y 0)) * fderiv ℝ (φ t) y (Pi.single i 1))]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have hmx : (me.symm x : Fin 1 → ℝ) = fun _ : Fin 1 ↦ x := funext fun i ↦ by
          rw [Fin.fin_one_eq_zero i]; rfl
        have hdx : (∑ i : Fin 1, f (u t ((me.symm x) 0)) *
              fderiv ℝ (φ t) (me.symm x) (Pi.single i 1)) =
            f (u t x) * deriv (fun z ↦ φ1 t z) x := by
          rw [Fin.sum_univ_one, hme_symm x, hmx, ← hderiv_pushforward (testFun_slice_contDiff hφ t)]
        change u t ((me.symm x) 0) * deriv (fun s ↦ φ s (me.symm x)) t +
            ∑ i : Fin 1, f (u t ((me.symm x) 0)) * fderiv ℝ (φ t) (me.symm x) (Pi.single i 1) =
          u t x * deriv (fun s ↦ φ1 s x) t + f (u t x) * deriv (fun z ↦ φ1 t z) x
        rw [hdx, hme_symm x]
        simp [φ1, hmx]
      simp_rw [hspace, hinit]
      exact hres
    · intro hweak φ hφ hsupp
      let φ1 : ℝ → (Fin 1 → ℝ) → ℝ := fun t y ↦ φ t (y 0)
      have hφ1 : ContDiff ℝ 1 (Function.uncurry φ1) :=
        hφ.comp (contDiff_fst.prodMk
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp
            contDiff_snd))
      have hsupp1 : HasCompactSupport (Function.uncurry φ1) := by
        let f_pull : ℝ × (Fin 1 → ℝ) → ℝ × ℝ := fun p ↦ (p.1, p.2 0)
        let f_push : ℝ × ℝ → ℝ × (Fin 1 → ℝ) := fun p ↦ (p.1, fun _ ↦ p.2)
        have hsub : tsupport (Function.uncurry φ1) ⊆ f_push '' tsupport (Function.uncurry φ) := by
          refine closure_minimal (fun p hp ↦ ?_) (hsupp.isCompact.image
            (continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_snd))).isClosed
          refine ⟨f_pull p, subset_tsupport _ hp, Prod.ext rfl ?_⟩
          ext i; rw [Fin.fin_one_eq_zero i]
        exact HasCompactSupport.of_support_subset_isCompact
          (hsupp.isCompact.image (continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_snd)))
          (subset_tsupport _ |>.trans hsub)
      have hres := hweak φ1 hφ1 hsupp1
      have hinit : (∫ x : ℝ, u₀ x * φ 0 x) = ∫ y : Fin 1 → ℝ, u₀ (y 0) * φ1 0 y := by
        rw [← hmp.integral_comp' (g := fun x : ℝ ↦ u₀ x * φ 0 x)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp [φ1, me]
      have hspace : ∀ t : ℝ,
          (∫ x : ℝ, (u t x * deriv (fun s ↦ φ s x) t + f (u t x) * deriv (fun z ↦ φ t z) x)) =
          ∫ y : Fin 1 → ℝ, (u t (y 0) * deriv (fun s ↦ φ1 s y) t +
            ∑ i : Fin 1, f (u t (y 0)) * fderiv ℝ (φ1 t) y (Pi.single i 1)) := fun t ↦ by
        rw [← hmp.integral_comp' (g := fun x : ℝ ↦
          u t x * deriv (fun s ↦ φ s x) t + f (u t x) * deriv (fun z ↦ φ t z) x)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        have hφ_slice : ContDiff ℝ 1 (φ t) :=
          hφ.comp (contDiff_const.prodMk contDiff_id)
        have hmey : me y = y 0 := rfl
        have hdx : f (u t (me y)) * deriv (fun z ↦ φ t z) (me y) =
            ∑ i : Fin 1, f (u t (y 0)) * fderiv ℝ (φ1 t) y (Pi.single i 1) := by
          rw [Fin.sum_univ_one]
          change f (u t (y 0)) * deriv (fun z ↦ φ t z) (y 0) =
            f (u t (y 0)) * fderiv ℝ (fun w : Fin 1 → ℝ ↦ φ t (w 0)) y (Pi.single 0 1)
          rw [hderiv_pullback hφ_slice]
        change u t (me y) * deriv (fun s ↦ φ s (me y)) t +
            f (u t (me y)) * deriv (fun z ↦ φ t z) (me y) =
          u t (y 0) * deriv (fun s ↦ φ1 s y) t +
            ∑ i : Fin 1, f (u t (y 0)) * fderiv ℝ (φ1 t) y (Pi.single i 1)
        rw [hdx, hmey]
      simp_rw [hspace, hinit]
      exact hres
  rw [isWeakConservationSolution1D_iff, isWeakConservationSolution_iff]
  exact and_congr hloc_init
    (and_congr (hloc_prod (Function.uncurry u))
      (and_congr ((hloc_prod (fun p : ℝ × ℝ ↦ f (u p.1 p.2))).trans hloc_flux_cod) hweak_iff))

/-- Constant-state 1D weak solution witness. -/
theorem isWeakConservationSolution1D_const (f : ℝ → ℝ) (c : ℝ) :
    IsWeakConservationSolution1D f (fun _ ↦ c) (fun _ _ ↦ c) :=
  isWeakConservationSolution1D_iff_fin1.mpr (isWeakConservationSolution_const _ c)

/-- Negative witness: mismatched constant initial and evolutionary states do not form a 1D weak
conservation solution. -/
theorem not_isWeakConservationSolution1D_const_mismatch (f : ℝ → ℝ) {c₀ c₁ : ℝ} (hne : c₀ ≠ c₁) :
    ¬ IsWeakConservationSolution1D f (fun _ ↦ c₀) (fun _ _ ↦ c₁) := by
  intro h
  exact not_isWeakConservationSolution_const_mismatch (fun s _ ↦ f s) hne
    (isWeakConservationSolution1D_iff_fin1.mp h)

end WeakSolution1D

/-! ### 4. Time-Lipschitz Estimate and Rational Diagonal Extraction -/

section ConvergenceHelpers

private lemma setLIntegral_fvSpaceApprox_sub_step_le {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (u F : ℤ → ℝ) (Ω : Set ℝ) :
    ∫⁻ x in Ω, ‖fvSpaceApprox dx (conservativeUpdate dt dx u F) x -
        fvSpaceApprox dx u x‖ₑ ∂volume ≤
      ENNReal.ofReal dt * ∑' j : ℤ, ENNReal.ofReal |F j - F (j - 1)| := by
  have hcell_vol : ∀ j : ℤ, volume (Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j)) =
      ENNReal.ofReal dx := fun j ↦ by
    rw [Real.volume_Ico, cellRightEdge_sub_cellLeftEdge]
  have hcell_part : ∀ x : ℝ, ‖fvSpaceApprox dx (conservativeUpdate dt dx u F) x -
      fvSpaceApprox dx u x‖ₑ =
      ∑' j : ℤ, (Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j)).indicator
        (fun _ ↦ ENNReal.ofReal ((dt / dx) * |F j - F (j - 1)|)) x := fun x ↦ by
    let j0 := cellIndex dx x
    have hj0 := isCellIndex_cellIndex hdx x
    rw [tsum_eq_single j0]
    · rw [Set.indicator_of_mem hj0, fvSpaceApprox_apply, fvSpaceApprox_apply]
      change ‖conservativeUpdate dt dx u F j0 - u j0‖ₑ = _
      rw [conservativeUpdate_def, smul_eq_mul, sub_sub_cancel_left, eNorm_neg,
        Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (div_nonneg hdt hdx.le)]
    · intro j hj
      have hnot : x ∉ Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j) := fun hm ↦
        hj (eq_cellIndex_of_isCellIndex hdx hm)
      rw [Set.indicator_of_notMem hnot]
  calc ∫⁻ x in Ω, ‖fvSpaceApprox dx (conservativeUpdate dt dx u F) x - fvSpaceApprox dx u x‖ₑ
      ≤ ∫⁻ x, ‖fvSpaceApprox dx (conservativeUpdate dt dx u F) x - fvSpaceApprox dx u x‖ₑ :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ∑' j : ℤ, (Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j)).indicator
          (fun _ ↦ ENNReal.ofReal ((dt / dx) * |F j - F (j - 1)|)) x :=
        lintegral_congr hcell_part
    _ = ∑' j : ℤ, ∫⁻ x, (Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j)).indicator
          (fun _ ↦ ENNReal.ofReal ((dt / dx) * |F j - F (j - 1)|)) x :=
        lintegral_tsum fun j ↦ (measurable_const.indicator measurableSet_Ico).aemeasurable
    _ = ∑' j : ℤ, ENNReal.ofReal ((dt / dx) * |F j - F (j - 1)|) * ENNReal.ofReal dx := by
        refine tsum_congr fun j ↦ ?_
        rw [lintegral_indicator_const measurableSet_Ico, hcell_vol j]
    _ = ∑' j : ℤ, ENNReal.ofReal (dt * |F j - F (j - 1)|) := by
        refine tsum_congr fun j ↦ ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hdt hdx.le) (abs_nonneg _))]
        congr 1; field_simp [hdx.ne']
    _ = ENNReal.ofReal dt * ∑' j : ℤ, ENNReal.ofReal |F j - F (j - 1)| := by
        simp_rw [ENNReal.ofReal_mul hdt, ENNReal.tsum_mul_left]

/-- **1D Time-Lipschitz Estimate in $L^1(\mathbb{R})$**: for a discrete conservative finite-volume
evolution $u^{n+1} = \mathrm{conservativeUpdate}(\Delta t, \Delta x, u^n, F^n)$ with uniform flux
total-variation bound $\sum_j |F_j^n - F_{j-1}^n| \le C_F$, the piecewise-constant space-time
reconstruction satisfies
$$\int_\Omega |U(t, x) - U(s, x)|\,dx \le C_F \cdot (|t - s| + \Delta t)$$
for every $s, t \ge 0$ and every subset $\Omega \subseteq \mathbb{R}$. -/
theorem setLIntegral_fvTimeSpaceApprox_time_step_le {dt dx C_F : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) (hCF : 0 ≤ C_F)
    {u F : ℕ → ℤ → ℝ}
    (hupd : ∀ n j, u (n + 1) j = conservativeUpdate dt dx (u n) (F n) j)
    (hF_tv : ∀ n, Summable (fun j : ℤ ↦ |F n j - F n (j - 1)|) ∧
      ∑' j : ℤ, |F n j - F n (j - 1)| ≤ C_F)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (Ω : Set ℝ) :
    ∫⁻ x in Ω, ‖fvTimeSpaceApprox dt dx u t x - fvTimeSpaceApprox dt dx u s x‖ₑ ∂volume ≤
      ENNReal.ofReal (C_F * (|t - s| + dt)) := by
  have hsingle : ∀ n : ℕ, ∫⁻ x in Ω, ‖fvSpaceApprox dx (u (n + 1)) x -
      fvSpaceApprox dx (u n) x‖ₑ ∂volume ≤ ENNReal.ofReal (dt * C_F) := fun n ↦ by
    have hfun : fvSpaceApprox dx (u (n + 1)) =
        fvSpaceApprox dx (conservativeUpdate dt dx (u n) (F n)) :=
      funext fun x ↦ by simp [fvSpaceApprox, hupd n]
    rw [hfun]
    have hstep := setLIntegral_fvSpaceApprox_sub_step_le hdt.le hdx (u n) (F n) Ω
    have hsum_le : ∑' j : ℤ, ENNReal.ofReal |F n j - F n (j - 1)| ≤ ENNReal.ofReal C_F := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (hF_tv n).1]
      exact ENNReal.ofReal_le_ofReal (hF_tv n).2
    refine hstep.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_)
    rw [ENNReal.ofReal_mul hdt.le]
  have hwalk : ∀ m n : ℕ, m ≤ n →
      ∫⁻ x in Ω, ‖fvSpaceApprox dx (u n) x - fvSpaceApprox dx (u m) x‖ₑ ∂volume ≤
        ENNReal.ofReal (((n - m : ℕ) : ℝ) * dt * C_F) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Nat.add_sub_cancel_left]
    induction k with
    | zero => simp
    | succ k ih =>
      have hih := ih (Nat.le_add_right m k)
      have htri : ∀ x : ℝ, ‖fvSpaceApprox dx (u (m + (k + 1))) x - fvSpaceApprox dx (u m) x‖ₑ ≤
          ‖fvSpaceApprox dx (u (m + k + 1)) x - fvSpaceApprox dx (u (m + k)) x‖ₑ +
            ‖fvSpaceApprox dx (u (m + k)) x - fvSpaceApprox dx (u m) x‖ₑ := fun x ↦ by
        rw [← Nat.add_assoc]
        exact edist_triangle _ (fvSpaceApprox dx (u (m + k)) x) _
      calc ∫⁻ x in Ω, ‖fvSpaceApprox dx (u (m + (k + 1))) x - fvSpaceApprox dx (u m) x‖ₑ
          ≤ ∫⁻ x in Ω, (‖fvSpaceApprox dx (u (m + k + 1)) x - fvSpaceApprox dx (u (m + k)) x‖ₑ +
              ‖fvSpaceApprox dx (u (m + k)) x - fvSpaceApprox dx (u m) x‖ₑ) :=
            lintegral_mono htri
        _ = (∫⁻ x in Ω, ‖fvSpaceApprox dx (u (m + k + 1)) x - fvSpaceApprox dx (u (m + k)) x‖ₑ) +
              (∫⁻ x in Ω, ‖fvSpaceApprox dx (u (m + k)) x - fvSpaceApprox dx (u m) x‖ₑ) :=
            lintegral_add_left
              ((measurable_fvSpaceApprox dx _).sub (measurable_fvSpaceApprox dx _)).eNorm _
        _ ≤ ENNReal.ofReal (dt * C_F) + ENNReal.ofReal ((k : ℝ) * dt * C_F) :=
            add_le_add (hsingle (m + k)) hih
        _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * dt * C_F) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hdt.le hCF) (by positivity)]
            congr 1; push_cast; ring
  let n : ℕ := Nat.floor (t / dt)
  let m : ℕ := Nat.floor (s / dt)
  have hsteps : (((max n m - min n m : ℕ) : ℝ) * dt) ≤ |t - s| + dt := by
    have hn1 : (n : ℝ) * dt ≤ t := (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht hdt.le))
    have hm1 : (m : ℝ) * dt ≤ s := (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg hs hdt.le))
    have hm2 : s < ((m : ℝ) + 1) * dt := (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (s / dt))
    have hn2 : t < ((n : ℝ) + 1) * dt := (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t / dt))
    rcases le_total n m with hnm | hmn
    · rw [max_eq_right hnm, min_eq_left hnm]
      have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm
      rw [hcast, sub_mul]
      have habs : (m : ℝ) * dt - (n : ℝ) * dt ≤ (s - t) + dt := by linarith
      have hst : s - t ≤ |t - s| := (le_abs_self (s - t)).trans_eq (abs_sub_comm s t)
      exact habs.trans (by linarith)
    · rw [max_eq_left hmn, min_eq_right hmn]
      have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
      rw [hcast, sub_mul]
      have habs : (n : ℝ) * dt - (m : ℝ) * dt ≤ (t - s) + dt := by linarith
      have hts : t - s ≤ |t - s| := le_abs_self (t - s)
      exact habs.trans (by linarith)
  simp only [fvTimeSpaceApprox_apply]
  change ∫⁻ x in Ω, ‖fvSpaceApprox dx (u n) x - fvSpaceApprox dx (u m) x‖ₑ ∂volume ≤ _
  rcases le_total m n with hmn | hnm
  · refine (hwalk m n hmn).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmn' : (n - m : ℕ) = max n m - min n m := by
      rw [max_eq_left hmn, min_eq_right hmn]
    rw [hmn']
    calc ((max n m - min n m : ℕ) : ℝ) * dt * C_F
        = C_F * (((max n m - min n m : ℕ) : ℝ) * dt) := by ring
      _ ≤ C_F * (|t - s| + dt) := mul_le_mul_of_nonneg_left hsteps hCF
  · rw [show (fun x ↦ ‖fvSpaceApprox dx (u n) x - fvSpaceApprox dx (u m) x‖ₑ) =
      fun x ↦ ‖fvSpaceApprox dx (u m) x - fvSpaceApprox dx (u n) x‖ₑ from
      funext fun x ↦ by rw [← eDist_eq_eNorm_sub, edist_comm, eDist_eq_eNorm_sub]]
    refine (hwalk n m hnm).trans (ENNReal.ofReal_le_ofReal ?_)
    have hnm' : (m - n : ℕ) = max n m - min n m := by
      rw [max_eq_right hnm, min_eq_left hnm]
    rw [hnm']
    calc ((max n m - min n m : ℕ) : ℝ) * dt * C_F
        = C_F * (((max n m - min n m : ℕ) : ℝ) * dt) := by ring
      _ ≤ C_F * (|t - s| + dt) := mul_le_mul_of_nonneg_left hsteps hCF

/-- Diagonal BV extraction at all nonnegative rational times `q : ℚ` ($q \ge 0$): given a
uniformly bounded and uniformly BV-bounded family `U : ℕ → ℝ → ℝ → ℝ`, there exist a strictly
increasing subsequence `φ` and measurable limit slices `vQ q` such that `U (φ j) (q : ℝ) → vQ q`
in $L^1_{\mathrm{loc}}(\mathbb{R})$ for every $q \ge 0$. -/
theorem exists_subseq_tendsto_rational_l1
    {B : ℝ} (hB : 0 ≤ B)
    {M_TV : ℝ} (hMTV : 0 ≤ M_TV)
    {U : ℕ → ℝ → ℝ → ℝ}
    (hU_meas : ∀ k t, Measurable (U k t))
    (hU_bdd : ∀ k t x, 0 ≤ t → |U k t x| ≤ B)
    (hU_tv : ∀ k t, 0 ≤ t → TauCeti.totalVariationOn volume ⊤ (U k t) ≤ ENNReal.ofReal M_TV) :
    ∃ (φ : ℕ → ℕ) (vQ : ℚ → ℝ → ℝ),
      StrictMono φ ∧
      (∀ q : ℚ, 0 ≤ q → Measurable (vQ q)) ∧
      (∀ q : ℚ, 0 ≤ q → ∀ x, |vQ q x| ≤ B) ∧
      (∀ (q : ℚ) (K : Set ℝ), 0 ≤ q → IsCompact K →
        Tendsto (fun j ↦ ∫⁻ x in K, ‖U (φ j) (q : ℝ) x - vQ q x‖ₑ ∂volume) atTop (𝓝 0)) := by
  classical
  let Qnn : Type := {q : ℚ // 0 ≤ q}
  have hQ_cnt : Countable Qnn := Subtype.countable
  obtain ⟨enum, henum⟩ := Countable.exists_injective_nat Qnn
  let inc : Type := {ψ : ℕ → ℕ // StrictMono ψ}
  let step : (q : Qnn) → (f : inc) →
      {p : inc × (ℝ → ℝ) // Measurable p.2 ∧ (∀ x, |p.2 x| ≤ B) ∧
        ∀ K : Set ℝ, IsCompact K →
          Tendsto (fun j ↦ ∫⁻ x in K, ‖U (f.1 (p.1.1 j)) ((q.1 : ℚ) : ℝ) x - p.2 x‖ₑ ∂volume)
            atTop (𝓝 0)} := fun q f ↦ by
    have hbdd : ∀ K : Set ℝ, IsCompact K → K ⊆ (⊤ : Opens ℝ) →
        ∃ V : Opens ℝ, K ⊆ (V : Set ℝ) ∧ V ≤ ⊤ ∧ ∃ M : ℝ≥0,
          ∀ n : ℕ, ∫⁻ x in V, ‖U (f.1 n) (q.1 : ℝ) x‖ₑ ∂volume ≤ M ∧
            TauCeti.totalVariationOn volume V (U (f.1 n) (q.1 : ℝ)) ≤ M := by
      intro K hK _
      obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_lt
      let V : Opens ℝ := ⟨Metric.ball 0 (R + 1), Metric.isOpen_ball⟩
      have hKV : K ⊆ (V : Set ℝ) := fun x hx ↦ by
        simpa [V, Metric.mem_ball, dist_zero_right] using (hR x hx).trans (lt_add_one R)
      let M_L1 : ℝ := (2 * (R + 1)) * B
      let M : ℝ≥0 := ⟨max M_L1 M_TV, le_max_of_le_right hMTV⟩
      refine ⟨V, hKV, le_top, M, fun n ↦ ⟨?_, ?_⟩⟩
      · have hball_vol : volume (V : Set ℝ) = ENNReal.ofReal (2 * (R + 1)) := by
          change volume (Metric.ball (0 : ℝ) (R + 1)) = _
          rw [Real.volume_ball]
        calc ∫⁻ x in (V : Set ℝ), ‖U (f.1 n) (q.1 : ℝ) x‖ₑ ∂volume
            ≤ ∫⁻ _ in (V : Set ℝ), ENNReal.ofReal B ∂volume :=
              setLIntegral_mono' V.isOpen.measurableSet fun x _ ↦ by
                rw [Real.eNorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal (hU_bdd _ _ _ (by exact_mod_cast q.2))
          _ = ENNReal.ofReal B * volume (V : Set ℝ) :=
              setLIntegral_const (V : Set ℝ) (ENNReal.ofReal B)
          _ = ENNReal.ofReal B * ENNReal.ofReal (2 * (R + 1)) := by rw [hball_vol]
          _ = ENNReal.ofReal M_L1 := by rw [← ENNReal.ofReal_mul hB, mul_comm]
          _ ≤ (M : ℝ≥0∞) := by
              rw [ENNReal.ofReal_le_iff_le_toReal (by simp), ENNReal.coe_toReal]
              exact le_max_left _ _
      · refine (TauCeti.totalVariationOn_mono le_top).trans
            ((hU_tv _ _ (by exact_mod_cast q.2)).trans ?_)
        rw [ENNReal.ofReal_le_iff_le_toReal (by simp), ENNReal.coe_toReal]
        exact le_max_right _ _
    have hex := TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le
      (Ω := (⊤ : Opens ℝ)) (fun n ↦ (hU_meas (f.1 n) (q.1 : ℝ)).aestronglyMeasurable.restrict) hbdd
    let v_raw := Classical.choose hex
    let hv_loc : LocallyIntegrableOn v_raw (⊤ : Opens ℝ) volume := (Classical.choose_spec hex).1
    let ψ := Classical.choose (Classical.choose_spec hex).2
    have hψ : StrictMono ψ := (Classical.choose_spec (Classical.choose_spec hex).2).1
    have hlim := (Classical.choose_spec (Classical.choose_spec hex).2).2
    let v_raw2 := hv_loc.aestronglyMeasurable.mk v_raw
    let v : ℝ → ℝ := fun x ↦ max (-B) (min B (v_raw2 x))
    have hv_meas : Measurable v :=
      measurable_const.max
        (measurable_const.min hv_loc.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
    have hv_bdd : ∀ x, |v x| ≤ B := fun x ↦ abs_le.mpr ⟨le_max_left _ _, by
      refine max_le (by linarith) (min_le_left _ _)⟩
    have hv_ae : v =ᵐ[volume] v_raw := by
      have hae_mk : v_raw2 =ᵐ[volume] v_raw := by
        simpa [Measure.restrict_univ] using hv_loc.aestronglyMeasurable.ae_eq_mk.symm
      have hae_bd : ∀ᵐ x ∂volume, |v_raw x| ≤ B := by
        have hK_bd : ∀ N : ℕ,
            ∀ᵐ x ∂volume.restrict (Metric.closedBall 0 (N + 1 : ℝ)), |v_raw x| ≤ B := by
          intro N
          have hcompN : IsCompact (Metric.closedBall (0 : ℝ) (N + 1 : ℝ)) :=
            isCompact_closedBall 0 _
          have hlimN := hlim (Metric.closedBall 0 (N + 1 : ℝ)) hcompN (Set.subset_univ _)
          have hv_ball :
              AEStronglyMeasurable v_raw (volume.restrict (Metric.closedBall 0 (N + 1 : ℝ))) :=
            (hv_loc.integrableOn_compact_subset (Set.subset_univ _) hcompN).aestronglyMeasurable
          have haesm : ∀ j, AEMeasurable (fun x ↦ ‖U (f.1 (ψ j)) (q.1 : ℝ) x - v_raw x‖ₑ)
              (volume.restrict (Metric.closedBall 0 (N + 1 : ℝ))) := fun j ↦
            (((hU_meas (f.1 (ψ j)) (q.1 : ℝ)).aestronglyMeasurable.restrict.sub
              hv_ball).aemeasurable).eNorm
          obtain ⟨η, _, hη⟩ := TauCeti.exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral haesm
            (hlimN.congr fun j ↦ lintegral_congr fun x ↦ rfl)
          filter_upwards [hη] with x hx
          have hreal : Tendsto (fun j ↦ |U (f.1 (ψ (η j))) (q.1 : ℝ) x - v_raw x|) atTop (𝓝 0) := by
            have h0 := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hx
            simp only [ENNReal.toReal_zero, Function.comp_def] at h0
            refine h0.congr' ?_
            filter_upwards with j
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
          have htri : ∀ j, |v_raw x| ≤ B + |U (f.1 (ψ (η j))) (q.1 : ℝ) x - v_raw x| := fun j ↦ by
            have h1 := hU_bdd (f.1 (ψ (η j))) (q.1 : ℝ) x (by exact_mod_cast q.2)
            linarith [abs_sub_abs_le_abs_sub (v_raw x) (U (f.1 (ψ (η j))) (q.1 : ℝ) x),
              abs_sub_comm (v_raw x) (U (f.1 (ψ (η j))) (q.1 : ℝ) x)]
          have hlim_bd :
              Tendsto (fun j ↦ B + |U (f.1 (ψ (η j))) (q.1 : ℝ) x - v_raw x|) atTop (𝓝 B) := by
            simpa using (tendsto_const_nhds (x := B)).add hreal
          exact ge_of_tendsto hlim_bd (Eventually.of_forall htri)
        have hall :
            ∀ᵐ x ∂volume, ∀ N : ℕ, x ∈ Metric.closedBall (0 : ℝ) (N + 1 : ℝ) → |v_raw x| ≤ B :=
          ae_all_iff.mpr fun N ↦ (ae_restrict_iff' measurableSet_closedBall).mp (hK_bd N)
        filter_upwards [hall] with x hx
        refine hx ⌈|x|⌉₊ ?_
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact (Nat.le_ceil _).trans (by linarith)
      filter_upwards [hae_mk, hae_bd] with x hx1 hx2
      dsimp only [v]
      rw [hx1]
      have hle := abs_le.mp hx2
      rw [min_eq_right hle.2, max_eq_right hle.1]
    exact ⟨(⟨ψ, hψ⟩, v), hv_meas, hv_bdd, fun K hK ↦ (hlim K hK (Set.subset_univ _)).congr fun j ↦
      lintegral_congr_ae (by filter_upwards [ae_restrict_of_ae hv_ae] with x hx; rw [hx])⟩
  let enc : ℕ → Qnn := fun n ↦
    if h : ∃ q : Qnn, enum q = n then Classical.choose h else ⟨0, le_rfl⟩
  let chain : ℕ → (inc × (Qnn → (ℝ → ℝ))) := Nat.rec
    (⟨id, strictMono_id⟩, fun _ _ ↦ 0)
    (fun k prev ↦
      let q := enc k
      let s := step q prev.1
      (⟨prev.1.1 ∘ s.1.1.1, prev.1.2.comp s.1.1.2⟩,
       fun q' ↦ if q' = q then s.1.2 else prev.2 q'))
  have hchain_sub : ∀ k j, ∃ r ≥ j, (chain (k + 1)).1.1 j = (chain k).1.1 r := fun k j ↦
    ⟨(step (enc k) (chain k).1).1.1.1 j,
      (step (enc k) (chain k).1).1.1.2.id_le j, rfl⟩
  have hchain_mono_step : ∀ k m, k ≤ m → ∀ j, ∃ r ≥ j, (chain m).1.1 j = (chain k).1.1 r := by
    intro k m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => intro j; exact ⟨j, le_rfl, rfl⟩
    | succ d ih =>
      intro j
      obtain ⟨r1, hr1, h1⟩ := hchain_sub (k + d) j
      obtain ⟨r2, hr2, h2⟩ := ih (Nat.le_add_right k d) r1
      exact ⟨r2, hr1.trans hr2, h1.trans h2⟩
  let φ : ℕ → ℕ := fun n ↦ (chain (n + 1)).1.1 n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨r, hr, heq⟩ := hchain_sub (n + 1) (n + 1)
    change (chain (n + 1)).1.1 n < (chain (n + 2)).1.1 (n + 1)
    rw [heq]
    exact (chain (n + 1)).1.2 (lt_of_lt_of_le (Nat.lt_succ_self n) hr)
  let vQ : ℚ → ℝ → ℝ := fun q ↦
    if hq : 0 ≤ q then (chain (enum ⟨q, hq⟩ + 1)).2 ⟨q, hq⟩ else fun _ ↦ 0
  have henc_self : ∀ q : Qnn, enc (enum q) = q := fun q ↦ by
    have hex : ∃ q' : Qnn, enum q' = enum q := ⟨q, rfl⟩
    have heq : enc (enum q) = Classical.choose hex := by simp [enc, hex]
    rw [heq]
    exact henum (Classical.choose_spec hex)
  refine ⟨φ, vQ, hφ_mono, ?_, ?_, ?_⟩
  · intro q hq
    simp only [vQ, hq, ↓reduceDIte]
    change Measurable (if (⟨q, hq⟩ : Qnn) = enc (enum ⟨q, hq⟩) then
      (step (enc (enum ⟨q, hq⟩)) (chain (enum ⟨q, hq⟩)).1).1.2
      else (chain (enum ⟨q, hq⟩)).2 ⟨q, hq⟩)
    rw [henc_self ⟨q, hq⟩]
    split_ifs
    · exact (step ⟨q, hq⟩ (chain (enum ⟨q, hq⟩)).1).2.1
    · contradiction
  · intro q hq x
    simp only [vQ, hq, ↓reduceDIte]
    have hv_eq : (chain (enum ⟨q, hq⟩ + 1)).2 ⟨q, hq⟩ =
        (step ⟨q, hq⟩ (chain (enum ⟨q, hq⟩)).1).1.2 := by
      change (if (⟨q, hq⟩ : Qnn) = enc (enum ⟨q, hq⟩) then
        (step (enc (enum ⟨q, hq⟩)) (chain (enum ⟨q, hq⟩)).1).1.2
        else (chain (enum ⟨q, hq⟩)).2 ⟨q, hq⟩) = _
      rw [henc_self ⟨q, hq⟩]
      split_ifs <;> simp_all
    rw [hv_eq]
    exact (step ⟨q, hq⟩ (chain (enum ⟨q, hq⟩)).1).2.2.1 x
  · intro q K hq hK
    simp only [vQ, hq, ↓reduceDIte]
    let q0 : Qnn := ⟨q, hq⟩
    let k0 : ℕ := enum q0
    have hv_eq : (chain (k0 + 1)).2 q0 = (step q0 (chain k0).1).1.2 := by
      change (if q0 = enc k0 then (step (enc k0) (chain k0).1).1.2 else (chain k0).2 q0) = _
      rw [henc_self q0]
      split_ifs <;> simp_all
    have hstep_lim := (step q0 (chain k0).1).2.2.2 K hK
    rw [← hv_eq] at hstep_lim
    rw [ENNReal.tendsto_atTop_zero] at hstep_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hstep_lim ε hε
    refine ⟨max k0 N, fun j hj ↦ ?_⟩
    obtain ⟨r, hr, hsub⟩ := hchain_mono_step (k0 + 1) (j + 1) (by omega) j
    have hφj_eq : φ j = (chain k0).1.1 ((step (enc k0) (chain k0).1).1.1.1 r) := by
      change (chain (j + 1)).1.1 j = _
      rw [hsub]; rfl
    have henc0 : enc k0 = q0 := henc_self q0
    rw [henc0] at hφj_eq
    rw [hφj_eq]
    exact hN r ((le_max_right k0 N).trans (hj.trans hr))

end ConvergenceHelpers

end NumericalAnalysis.FiniteVolume


