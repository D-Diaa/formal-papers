/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConservationLaw.BarotropicWave
public import PaperLib.Analysis.Bifurcation.Basic
public import PaperLib.Analysis.PDE.BarotropicFlow.TransonicBifurcation
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Lax–Friedrichs Difference Schemes and Barotropic CFL Stability

This module analyzes the three-point conservative Lax–Friedrichs finite-volume difference
scheme on the integer lattice $\mathbb{Z}$, proving monotonicity, invariant-interval
preservation, periodic $\ell^1$-contraction via Crandall–Tartar decomposition, steady-state
flux consistency, and an exact characterization of barotropic stencil CFL stability under
standard Lean axioms.

## Main declarations

* **Three-point Lax–Friedrichs stencil and discrete conservation**:
  `lfStencilLeft`, `lfStencilCenter`, `lfStencilRight`, `lfStencil_sum_eq_one`,
  `scalarLaxFriedrichsUpdate`, `scalarLaxFriedrichsUpdate_affine_eq_stencil`,
  `scalarLaxFriedrichsUpdate_eq_convex_split`, `scalarLaxFriedrichsUpdate_mono`,
  `scalarLaxFriedrichsUpdate_mem_Icc`, `scalarLaxFriedrichsUpdate_l1_contraction_periodic`,
  and `scalarLaxFriedrichsUpdate_l1_contraction_periodic_Ico`.
* **Barotropic stencil CFL stability and steady-state consistency**:
  `IsBarotropicLFStencilStable`, `barotropicLaxFriedrichs_cflStability_iff`,
  `satisfiesCFLCondition_barotropicWaveSpeedBound_iff`,
  `satisfiesCFLCondition_cflTimeStep_barotropic`,
  `scalarLaxFriedrichsUpdate_steadyResidual`,
  `mem_solutionSet_steadyMomentumFluxResidual_iff_const_scalarLaxFriedrichsUpdate`,
  `barotropicCFL_stability_example`, and `barotropicCFL_violation_example`.
-/

public section

noncomputable section

open PaperLib.Analysis.PDE.BarotropicFlow

namespace PaperLib.NumericalAnalysis.FiniteVolume

/-! ### 1. Three-Point Lax–Friedrichs Stencil and $\ell^1$-Contraction -/

section StencilAndContraction

/-- Left stencil weight $\frac{1}{2}\frac{\Delta t}{\Delta x}(L + a)$. -/
def lfStencilLeft (dt dx L a : ℝ) : ℝ := (1 / 2 : ℝ) * (dt / dx) * (L + a)

/-- Definitional unfolding of `lfStencilLeft`. -/
theorem lfStencilLeft_def (dt dx L a : ℝ) :
    lfStencilLeft dt dx L a = (1 / 2 : ℝ) * (dt / dx) * (L + a) := (rfl)

/-- Center stencil weight $1 - \frac{\Delta t}{\Delta x} L$. -/
def lfStencilCenter (dt dx L : ℝ) : ℝ := 1 - (dt / dx) * L

/-- Definitional unfolding of `lfStencilCenter`. -/
theorem lfStencilCenter_def (dt dx L : ℝ) :
    lfStencilCenter dt dx L = 1 - (dt / dx) * L := (rfl)

/-- Right stencil weight $\frac{1}{2}\frac{\Delta t}{\Delta x}(L - a)$. -/
def lfStencilRight (dt dx L a : ℝ) : ℝ := (1 / 2 : ℝ) * (dt / dx) * (L - a)

/-- Definitional unfolding of `lfStencilRight`. -/
theorem lfStencilRight_def (dt dx L a : ℝ) :
    lfStencilRight dt dx L a = (1 / 2 : ℝ) * (dt / dx) * (L - a) := (rfl)

/-- Partition of unity for the three-point Lax–Friedrichs linear stencil weights. -/
theorem lfStencil_sum_eq_one (dt dx L a : ℝ) :
    lfStencilLeft dt dx L a + lfStencilCenter dt dx L + lfStencilRight dt dx L a = 1 := by
  rw [lfStencilLeft_def, lfStencilCenter_def, lfStencilRight_def]; ring

/-- Scalar conservative finite-volume update with global Lax–Friedrichs numerical flux. -/
def scalarLaxFriedrichsUpdate (f : ℝ → ℝ) (dt dx L : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  _root_.NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx u
    (fun k ↦ _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f L (u k) (u (k + 1))) j

/-- Definitional unfolding of `scalarLaxFriedrichsUpdate`. -/
theorem scalarLaxFriedrichsUpdate_def (f : ℝ → ℝ) (dt dx L : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    scalarLaxFriedrichsUpdate f dt dx L u j =
      _root_.NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx u
        (fun k ↦ _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f L (u k) (u (k + 1))) j :=
  (rfl)

/-- Constant-state preservation for `scalarLaxFriedrichsUpdate`. -/
@[simp] theorem scalarLaxFriedrichsUpdate_const (f : ℝ → ℝ) (dt dx L c : ℝ) (j : ℤ) :
    scalarLaxFriedrichsUpdate f dt dx L (fun _ ↦ c) j = c :=
  _root_.NumericalAnalysis.FiniteVolume.conservativeUpdate_laxFriedrichsFlux_const dt dx f L c j

/-- Exact discrete conservation identity for `scalarLaxFriedrichsUpdate` over `[jMin, jMax]`. -/
theorem sum_Icc_scalarLaxFriedrichsUpdate (f : ℝ → ℝ) (dt dx L : ℝ) (u : ℤ → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, scalarLaxFriedrichsUpdate f dt dx L u j =
      (∑ j ∈ Finset.Icc jMin jMax, u j) -
        (dt / dx) *
          (_root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f L (u jMax) (u (jMax + 1)) -
            _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f L (u (jMin - 1)) (u jMin)) :=
  by
  simp_rw [scalarLaxFriedrichsUpdate_def]
  simpa [sub_add_cancel, smul_eq_mul] using
    _root_.NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate dt dx u
      (fun k ↦ _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f L (u k) (u (k + 1))) h

/-- Exact discrete mass conservation for `scalarLaxFriedrichsUpdate` under periodic boundaries. -/
theorem sum_Icc_scalarLaxFriedrichsUpdate_periodic (f : ℝ → ℝ) (dt dx L : ℝ) (u : ℤ → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hper : u (jMin - 1) = u jMax ∧ u (jMax + 1) = u jMin) :
    ∑ j ∈ Finset.Icc jMin jMax, scalarLaxFriedrichsUpdate f dt dx L u j =
      ∑ j ∈ Finset.Icc jMin jMax, u j := by
  rw [sum_Icc_scalarLaxFriedrichsUpdate f dt dx L u h, hper.1, hper.2, sub_self, mul_zero, sub_zero]

/-- For an affine flux $f(y) = a y + b$, `scalarLaxFriedrichsUpdate` equals the three-point
stencil. -/
theorem scalarLaxFriedrichsUpdate_affine_eq_stencil (a b dt dx L : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    scalarLaxFriedrichsUpdate (fun y ↦ a * y + b) dt dx L u j =
      lfStencilLeft dt dx L a * u (j - 1) + lfStencilCenter dt dx L * u j +
        lfStencilRight dt dx L a * u (j + 1) := by
  rw [scalarLaxFriedrichsUpdate_def, _root_.NumericalAnalysis.FiniteVolume.conservativeUpdate_def,
    _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def,
    _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def,
    lfStencilLeft_def, lfStencilCenter_def, lfStencilRight_def]
  simp only [smul_eq_mul, sub_add_cancel]; ring

/-- For a linear flux $f(y) = a y$, `scalarLaxFriedrichsUpdate` equals the three-point stencil. -/
theorem scalarLaxFriedrichsUpdate_linear_eq_stencil (a dt dx L : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    scalarLaxFriedrichsUpdate (fun y ↦ a * y) dt dx L u j =
      lfStencilLeft dt dx L a * u (j - 1) + lfStencilCenter dt dx L * u j +
        lfStencilRight dt dx L a * u (j + 1) := by
  simpa using scalarLaxFriedrichsUpdate_affine_eq_stencil a 0 dt dx L u j

/-- Convex-split decomposition isolating the center term and split fluxes $L y \pm f(y)$. -/
theorem scalarLaxFriedrichsUpdate_eq_convex_split (f : ℝ → ℝ) (dt dx L : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    scalarLaxFriedrichsUpdate f dt dx L u j =
      lfStencilCenter dt dx L * u j +
        ((1 / 2 : ℝ) * (dt / dx)) * (L * u (j - 1) + f (u (j - 1))) +
        ((1 / 2 : ℝ) * (dt / dx)) * (L * u (j + 1) - f (u (j + 1))) := by
  rw [scalarLaxFriedrichsUpdate_def, _root_.NumericalAnalysis.FiniteVolume.conservativeUpdate_def,
    _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def,
    _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def, lfStencilCenter_def]
  simp only [smul_eq_mul, sub_add_cancel]; ring

/-- Monotone difference property for an $L$-Lipschitz flux on $I$ under
$(\Delta t/\Delta x)L \le 1$. -/
theorem scalarLaxFriedrichsUpdate_mono {I : Set ℝ} {f : ℝ → ℝ} {dt dx L : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) (hL : 0 ≤ L) (hcfl : (dt / dx) * L ≤ 1)
    (hf : ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ L * |x - y|)
    {u v : ℤ → ℝ} (hu : ∀ k, u k ∈ I) (hv : ∀ k, v k ∈ I) (huv : ∀ k, u k ≤ v k) (j : ℤ) :
    scalarLaxFriedrichsUpdate f dt dx L u j ≤ scalarLaxFriedrichsUpdate f dt dx L v j := by
  rw [scalarLaxFriedrichsUpdate_eq_convex_split, scalarLaxFriedrichsUpdate_eq_convex_split]
  have hcenter : lfStencilCenter dt dx L ∈ Set.Icc 0 1 := by
    have hnn : 0 ≤ (dt / dx) * L := mul_nonneg (div_nonneg hdt.le hdx.le) hL
    rw [Set.mem_Icc, lfStencilCenter_def]; exact ⟨by linarith, by linarith⟩
  have hhalf : 0 ≤ (1 / 2 : ℝ) * (dt / dx) := by positivity
  have hleft : L * u (j - 1) + f (u (j - 1)) ≤ L * v (j - 1) + f (v (j - 1)) := by
    have hlip := hf (u (j - 1)) (hu (j - 1)) (v (j - 1)) (hv (j - 1))
    rw [abs_of_nonpos (sub_nonpos.mpr (huv (j - 1)))] at hlip
    linarith [le_abs_self (f (u (j - 1)) - f (v (j - 1)))]
  have hright : L * u (j + 1) - f (u (j + 1)) ≤ L * v (j + 1) - f (v (j + 1)) := by
    have hlip := hf (v (j + 1)) (hv (j + 1)) (u (j + 1)) (hu (j + 1))
    rw [abs_of_nonneg (sub_nonneg.mpr (huv (j + 1)))] at hlip
    linarith [le_abs_self (f (v (j + 1)) - f (u (j + 1)))]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (huv j) hcenter.1)
    (mul_le_mul_of_nonneg_left hleft hhalf)) (mul_le_mul_of_nonneg_left hright hhalf)

/-- Invariant-interval preservation for `scalarLaxFriedrichsUpdate` under
`SatisfiesCFLCondition`. -/
theorem scalarLaxFriedrichsUpdate_mem_Icc {a b dt dx L ν : ℝ} {f : ℝ → ℝ}
    (hcfl : _root_.NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition dt dx L ν)
    (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y|)
    {u : ℤ → ℝ} (hu : ∀ k, u k ∈ Set.Icc a b) (j : ℤ) :
    scalarLaxFriedrichsUpdate f dt dx L u j ∈ Set.Icc a b := by
  have hab : a ≤ b := (hu j).1.trans (hu j).2
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hdiv : (dt / dx) * L ≤ 1 := hcfl.div_mul_le_one
  refine ⟨?_, ?_⟩
  · calc a = scalarLaxFriedrichsUpdate f dt dx L (fun _ ↦ a) j :=
        (scalarLaxFriedrichsUpdate_const f dt dx L a j).symm
      _ ≤ scalarLaxFriedrichsUpdate f dt dx L u j :=
        scalarLaxFriedrichsUpdate_mono hcfl.dt_pos hcfl.dx_pos hcfl.maxWaveSpeed_nonneg hdiv hf
          (fun _ ↦ ha) hu (fun k ↦ (hu k).1) j
  · calc scalarLaxFriedrichsUpdate f dt dx L u j
        ≤ scalarLaxFriedrichsUpdate f dt dx L (fun _ ↦ b) j :=
          scalarLaxFriedrichsUpdate_mono hcfl.dt_pos hcfl.dx_pos hcfl.maxWaveSpeed_nonneg hdiv hf
            hu (fun _ ↦ hb) (fun k ↦ (hu k).2) j
      _ = b := scalarLaxFriedrichsUpdate_const f dt dx L b j

private lemma abs_sub_le_sub_of_mem_Icc {lo x y hi : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) : |x - y| ≤ hi - lo := by
  rw [abs_sub_le_iff]; constructor <;> linarith

/-- Discrete $\ell^1$-contraction of `scalarLaxFriedrichsUpdate` on a periodic integer window
`[jMin, jMax]` via Crandall–Tartar monotonicity and conservative mass preservation. -/
theorem scalarLaxFriedrichsUpdate_l1_contraction_periodic {I : Set ℝ} {f : ℝ → ℝ} {dt dx L : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) (hL : 0 ≤ L) (hcfl : (dt / dx) * L ≤ 1)
    (hf : ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ L * |x - y|)
    {jMin jMax : ℤ} (hjk : jMin ≤ jMax) {u v : ℤ → ℝ}
    (hu_mem : ∀ k, u k ∈ I) (hv_mem : ∀ k, v k ∈ I)
    (hu_per : u (jMin - 1) = u jMax ∧ u (jMax + 1) = u jMin)
    (hv_per : v (jMin - 1) = v jMax ∧ v (jMax + 1) = v jMin) :
    ∑ j ∈ Finset.Icc jMin jMax,
        |scalarLaxFriedrichsUpdate f dt dx L u j - scalarLaxFriedrichsUpdate f dt dx L v j| ≤
      ∑ j ∈ Finset.Icc jMin jMax, |u j - v j| := by
  let w : ℤ → ℝ := fun k ↦ max (u k) (v k)
  let z : ℤ → ℝ := fun k ↦ min (u k) (v k)
  have hw_mem : ∀ k, w k ∈ I := fun k ↦ by
    rcases le_total (u k) (v k) with h | h
    · simpa [w, max_eq_right h] using hv_mem k
    · simpa [w, max_eq_left h] using hu_mem k
  have hz_mem : ∀ k, z k ∈ I := fun k ↦ by
    rcases le_total (u k) (v k) with h | h
    · simpa [z, min_eq_left h] using hu_mem k
    · simpa [z, min_eq_right h] using hv_mem k
  have hw_per : w (jMin - 1) = w jMax ∧ w (jMax + 1) = w jMin :=
    ⟨by simp [w, hu_per.1, hv_per.1], by simp [w, hu_per.2, hv_per.2]⟩
  have hz_per : z (jMin - 1) = z jMax ∧ z (jMax + 1) = z jMin :=
    ⟨by simp [z, hu_per.1, hv_per.1], by simp [z, hu_per.2, hv_per.2]⟩
  have hpoint : ∀ j,
      |scalarLaxFriedrichsUpdate f dt dx L u j - scalarLaxFriedrichsUpdate f dt dx L v j| ≤
        scalarLaxFriedrichsUpdate f dt dx L w j - scalarLaxFriedrichsUpdate f dt dx L z j :=
    fun j ↦ abs_sub_le_sub_of_mem_Icc
      ⟨scalarLaxFriedrichsUpdate_mono hdt hdx hL hcfl hf hz_mem hu_mem (fun k ↦ min_le_left _ _) j,
        scalarLaxFriedrichsUpdate_mono hdt hdx hL hcfl hf hu_mem hw_mem (fun k ↦ le_max_left _ _) j⟩
      ⟨scalarLaxFriedrichsUpdate_mono hdt hdx hL hcfl hf hz_mem hv_mem (fun k ↦ min_le_right _ _) j,
        scalarLaxFriedrichsUpdate_mono hdt hdx hL hcfl hf hv_mem hw_mem
          (fun k ↦ le_max_right _ _) j⟩
  calc ∑ j ∈ Finset.Icc jMin jMax,
        |scalarLaxFriedrichsUpdate f dt dx L u j - scalarLaxFriedrichsUpdate f dt dx L v j|
      ≤ ∑ j ∈ Finset.Icc jMin jMax,
          (scalarLaxFriedrichsUpdate f dt dx L w j - scalarLaxFriedrichsUpdate f dt dx L z j) :=
        Finset.sum_le_sum fun j _ ↦ hpoint j
    _ = (∑ j ∈ Finset.Icc jMin jMax, scalarLaxFriedrichsUpdate f dt dx L w j) -
          (∑ j ∈ Finset.Icc jMin jMax, scalarLaxFriedrichsUpdate f dt dx L z j) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ j ∈ Finset.Icc jMin jMax, w j) - (∑ j ∈ Finset.Icc jMin jMax, z j) := by
        rw [sum_Icc_scalarLaxFriedrichsUpdate_periodic f dt dx L w hjk hw_per,
          sum_Icc_scalarLaxFriedrichsUpdate_periodic f dt dx L z hjk hz_per]
    _ = ∑ j ∈ Finset.Icc jMin jMax, (w j - z j) := (Finset.sum_sub_distrib _ _).symm
    _ = ∑ j ∈ Finset.Icc jMin jMax, |u j - v j| :=
        Finset.sum_congr rfl fun j _ ↦ (max_sub_min_eq_abs (u j) (v j)).trans (abs_sub_comm _ _)

/-- Discrete $\ell^1$-contraction of `scalarLaxFriedrichsUpdate` on `Finset.Ico 0 (N : ℤ)`
for $N > 0$. -/
theorem scalarLaxFriedrichsUpdate_l1_contraction_periodic_Ico {I : Set ℝ} {f : ℝ → ℝ}
    {dt dx L : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hL : 0 ≤ L) (hcfl : (dt / dx) * L ≤ 1)
    (hf : ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ L * |x - y|)
    {N : ℕ} (hN : 0 < N) {u v : ℤ → ℝ}
    (hu_mem : ∀ k, u k ∈ I) (hv_mem : ∀ k, v k ∈ I)
    (hu_per : u (-1) = u ((N : ℤ) - 1) ∧ u (N : ℤ) = u 0)
    (hv_per : v (-1) = v ((N : ℤ) - 1) ∧ v (N : ℤ) = v 0) :
    ∑ j ∈ Finset.Ico 0 (N : ℤ),
        |scalarLaxFriedrichsUpdate f dt dx L u j - scalarLaxFriedrichsUpdate f dt dx L v j| ≤
      ∑ j ∈ Finset.Ico 0 (N : ℤ), |u j - v j| := by
  have hIco : Finset.Ico (0 : ℤ) N = Finset.Icc 0 ((N : ℤ) - 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco]
  exact scalarLaxFriedrichsUpdate_l1_contraction_periodic hdt hdx hL hcfl hf (by omega)
    hu_mem hv_mem (by simpa using hu_per) (by simpa using hv_per)

end StencilAndContraction

/-! ### 2. Barotropic Stencil CFL Stability and Steady-State Consistency -/

section BarotropicCFLAndSteadyStates

/-- Stencil-level CFL stability predicate for barotropic Lax–Friedrichs schemes. -/
def IsBarotropicLFStencilStable (P' : ℝ → ℝ) (ρ u dt dx L ν : ℝ) : Prop :=
  0 < dt ∧ 0 < dx ∧ 0 < ν ∧ ν ≤ 1 ∧ 1 - ν ≤ lfStencilCenter dt dx L ∧
    0 ≤ lfStencilLeft dt dx L (ConservationLaw.charSpeedOne P' ρ u) ∧
    0 ≤ lfStencilRight dt dx L (ConservationLaw.charSpeedOne P' ρ u) ∧
    0 ≤ lfStencilLeft dt dx L (ConservationLaw.charSpeedThree P' ρ u) ∧
    0 ≤ lfStencilRight dt dx L (ConservationLaw.charSpeedThree P' ρ u)

/-- Definitional unfolding of `IsBarotropicLFStencilStable`. -/
theorem isBarotropicLFStencilStable_def (P' : ℝ → ℝ) (ρ u dt dx L ν : ℝ) :
    IsBarotropicLFStencilStable P' ρ u dt dx L ν =
      (0 < dt ∧ 0 < dx ∧ 0 < ν ∧ ν ≤ 1 ∧ 1 - ν ≤ lfStencilCenter dt dx L ∧
        0 ≤ lfStencilLeft dt dx L (ConservationLaw.charSpeedOne P' ρ u) ∧
        0 ≤ lfStencilRight dt dx L (ConservationLaw.charSpeedOne P' ρ u) ∧
        0 ≤ lfStencilLeft dt dx L (ConservationLaw.charSpeedThree P' ρ u) ∧
        0 ≤ lfStencilRight dt dx L (ConservationLaw.charSpeedThree P' ρ u)) := (rfl)

/-- Equivalence characterization of `IsBarotropicLFStencilStable`. -/
@[grind =] theorem isBarotropicLFStencilStable_iff (P' : ℝ → ℝ) (ρ u dt dx L ν : ℝ) :
    IsBarotropicLFStencilStable P' ρ u dt dx L ν ↔
      0 < dt ∧ 0 < dx ∧ 0 < ν ∧ ν ≤ 1 ∧ 1 - ν ≤ lfStencilCenter dt dx L ∧
        0 ≤ lfStencilLeft dt dx L (ConservationLaw.charSpeedOne P' ρ u) ∧
        0 ≤ lfStencilRight dt dx L (ConservationLaw.charSpeedOne P' ρ u) ∧
        0 ≤ lfStencilLeft dt dx L (ConservationLaw.charSpeedThree P' ρ u) ∧
        0 ≤ lfStencilRight dt dx L (ConservationLaw.charSpeedThree P' ρ u) := (Iff.rfl)

/-- Characterization of barotropic Lax–Friedrichs stencil stability via
`barotropicWaveSpeedBound` and `SatisfiesCFLCondition`. -/
theorem barotropicLaxFriedrichs_cflStability_iff (P' : ℝ → ℝ) (ρ u dt dx L ν : ℝ) :
    IsBarotropicLFStencilStable P' ρ u dt dx L ν ↔
      barotropicWaveSpeedBound P' ρ u ≤ L ∧
        _root_.NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition dt dx L ν := by
  rw [isBarotropicLFStencilStable_iff,
    _root_.NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_iff,
    barotropicWaveSpeedBound_eq_max_abs, lfStencilCenter_def,
    lfStencilLeft_def, lfStencilRight_def, lfStencilLeft_def, lfStencilRight_def]
  constructor
  · rintro ⟨hdt, hdx, hν, hν1, hcen, hl1, hr1, hl3, hr3⟩
    have hcoeff : 0 < (1 / 2 : ℝ) * (dt / dx) := by positivity
    have hlam1 : |ConservationLaw.charSpeedOne P' ρ u| ≤ L :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hlam3 : |ConservationLaw.charSpeedThree P' ρ u| ≤ L :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hmax := max_le hlam1 hlam3
    have hL0 : 0 ≤ L := le_trans (le_max_of_le_left (abs_nonneg _)) hmax
    have hmul : dt * L ≤ ν * dx := by
      rw [← div_le_iff₀ hdx, ← div_mul_eq_mul_div]; linarith
    exact ⟨hmax, hdt, hdx, hL0, hν, hν1, hmul⟩
  · rintro ⟨hmax, hdt, hdx, _, hν, hν1, hmul⟩
    have hlam1 := abs_le.mp ((le_max_left _ _).trans hmax)
    have hlam3 := abs_le.mp ((le_max_right _ _).trans hmax)
    have hdiv : dt / dx * L ≤ ν := by rw [div_mul_eq_mul_div, div_le_iff₀ hdx]; exact hmul
    have hcoeff : 0 ≤ (1 / 2 : ℝ) * (dt / dx) := by positivity
    exact ⟨hdt, hdx, hν, hν1, by linarith,
      mul_nonneg hcoeff (by linarith), mul_nonneg hcoeff (by linarith),
      mul_nonneg hcoeff (by linarith), mul_nonneg hcoeff (by linarith)⟩

namespace IsBarotropicLFStencilStable

variable {P' : ℝ → ℝ} {ρ u dt dx L ν : ℝ}

/-- Center stencil weight nonnegativity from `IsBarotropicLFStencilStable`. -/
theorem center_nonneg (h : IsBarotropicLFStencilStable P' ρ u dt dx L ν) :
    0 ≤ lfStencilCenter dt dx L := by
  linarith [h.2.2.2.2.1, h.2.2.2.1]

/-- Monotonicity of `IsBarotropicLFStencilStable` under increasing $\nu$ within $(0, 1]$. -/
theorem mono_cfl {ν' : ℝ} (h : IsBarotropicLFStencilStable P' ρ u dt dx L ν)
    (hν : ν ≤ ν') (hν' : ν' ≤ 1) : IsBarotropicLFStencilStable P' ρ u dt dx L ν' := by
  rw [barotropicLaxFriedrichs_cflStability_iff] at h ⊢; exact ⟨h.1, h.2.mono_cfl hν hν'⟩

/-- Monotonicity of `IsBarotropicLFStencilStable` under enlarging $L \le L'$ within CFL. -/
theorem mono_viscosity {L' : ℝ} (h : IsBarotropicLFStencilStable P' ρ u dt dx L ν)
    (hL : L ≤ L') (hcfl : dt * L' ≤ ν * dx) :
    IsBarotropicLFStencilStable P' ρ u dt dx L' ν := by
  rw [barotropicLaxFriedrichs_cflStability_iff] at h ⊢
  exact ⟨h.1.trans hL, h.2.dt_pos, h.2.dx_pos, h.2.maxWaveSpeed_nonneg.trans hL,
    h.2.cfl_pos, h.2.cfl_le_one, hcfl⟩

end IsBarotropicLFStencilStable

/-- When $L = B(P', \rho, u)$, stencil stability is equivalent to `SatisfiesCFLCondition`. -/
theorem satisfiesCFLCondition_barotropicWaveSpeedBound_iff (P' : ℝ → ℝ) (ρ u dt dx ν : ℝ) :
    IsBarotropicLFStencilStable P' ρ u dt dx (barotropicWaveSpeedBound P' ρ u) ν ↔
      _root_.NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition
        dt dx (barotropicWaveSpeedBound P' ρ u) ν := by
  rw [barotropicLaxFriedrichs_cflStability_iff]; exact and_iff_right le_rfl

/-- Explicit CFL time step satisfies both `SatisfiesCFLCondition` and
`IsBarotropicLFStencilStable` whenever $0 < \nu \le 1$, $\Delta x > 0$, and $P'(\rho) > 0$. -/
theorem satisfiesCFLCondition_cflTimeStep_barotropic {P' : ℝ → ℝ} {ρ u dx ν : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hdx : 0 < dx) (hP' : 0 < P' ρ) :
    _root_.NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition
        (_root_.NumericalAnalysis.FiniteVolume.cflTimeStep ν dx
          (barotropicWaveSpeedBound P' ρ u))
        dx (barotropicWaveSpeedBound P' ρ u) ν ∧
      IsBarotropicLFStencilStable P' ρ u
        (_root_.NumericalAnalysis.FiniteVolume.cflTimeStep ν dx
          (barotropicWaveSpeedBound P' ρ u))
        dx (barotropicWaveSpeedBound P' ρ u) ν := by
  have hcfl := _root_.NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_cflTimeStep
    hν hν1 hdx (barotropicWaveSpeedBound_pos_of_pos hP' u)
  exact ⟨hcfl, (satisfiesCFLCondition_barotropicWaveSpeedBound_iff P' ρ u _ dx ν).mpr hcfl⟩

private lemma laxFriedrichsFlux_eq_of_scalarLaxFriedrichsUpdate_fixed {f : ℝ → ℝ} {dt dx L : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0) {u : ℤ → ℝ}
    (hsteady : ∀ j, scalarLaxFriedrichsUpdate f dt dx L u j = u j) (j k : ℤ) :
    _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f L (u j) (u (j + 1)) =
      _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f L (u k) (u (k + 1)) := by
  let F : ℤ → ℝ := fun m ↦
    _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f L (u m) (u (m + 1))
  have hstep : ∀ m : ℤ, F (m + 1) = F m := fun m ↦ by
    have hm := hsteady (m + 1)
    rw [scalarLaxFriedrichsUpdate_def, _root_.NumericalAnalysis.FiniteVolume.conservativeUpdate_def,
      smul_eq_mul, add_sub_cancel_right] at hm
    have hmul : (dt / dx) * (F (m + 1) - F m) = 0 := by dsimp only [F]; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (div_ne_zero hdt hdx))
  have hnat_pos : ∀ (m : ℤ) (n : ℕ), F (m + n) = F m := fun m n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hstep, ih]
  have hzero : ∀ m : ℤ, F m = F 0 := fun m ↦ by
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm; simpa using hnat_pos 0 n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm.le)
      have hsub : F (0 - (n : ℤ)) = F ((0 - (n : ℤ)) + n) := (hnat_pos (0 - n) n).symm
      rw [show m = 0 - (n : ℤ) by linarith]; simpa [sub_add_cancel] using hsub
  exact (hzero j).trans (hzero k).symm

/-- Any steady-state fixed point of `scalarLaxFriedrichsUpdate` with physical flux
`steadyMomentumFlux` and conserved interface flux $\mu$ lies in `Bifurcation.solutionSet` at any
uniform cell. -/
theorem scalarLaxFriedrichsUpdate_steadyResidual {P : ℝ → ℝ} {q dt dx L μ : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0) {u : ℤ → ℝ}
    (hsteady : ∀ j, scalarLaxFriedrichsUpdate (steadyMomentumFlux P q) dt dx L u j = u j)
    {j₀ j₁ : ℤ}
    (hflux : _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux (steadyMomentumFlux P q) L
      (u j₀) (u (j₀ + 1)) = μ)
    (hflat : u (j₁ + 1) = u j₁) :
    (μ, u j₁) ∈ Bifurcation.solutionSet (steadyMomentumFluxResidual P q) := by
  have hconst := laxFriedrichsFlux_eq_of_scalarLaxFriedrichsUpdate_fixed hdt hdx hsteady j₁ j₀
  rw [hflat, _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_self, hflux] at hconst
  rw [Bifurcation.mem_solutionSet_iff, steadyMomentumFluxResidual_def, hconst, sub_self]

/-- Characterization of `Bifurcation.solutionSet (steadyMomentumFluxResidual P q)` via uniform
steady-state fixed points of `scalarLaxFriedrichsUpdate` with numerical flux $\mu$. -/
theorem mem_solutionSet_steadyMomentumFluxResidual_iff_const_scalarLaxFriedrichsUpdate
    (P : ℝ → ℝ) (q dt dx L μ ρ : ℝ) :
    (μ, ρ) ∈ Bifurcation.solutionSet (steadyMomentumFluxResidual P q) ↔
      (∀ j, scalarLaxFriedrichsUpdate (steadyMomentumFlux P q) dt dx L (fun _ ↦ ρ) j = ρ) ∧
        _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
          (steadyMomentumFlux P q) L ρ ρ = μ := by
  rw [Bifurcation.mem_solutionSet_iff, steadyMomentumFluxResidual_def,
    _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_self, sub_eq_zero]
  exact ⟨fun h ↦ ⟨fun j ↦ scalarLaxFriedrichsUpdate_const _ dt dx L ρ j, h⟩, fun h ↦ h.2⟩

/-- Explicit CFL stability example ($P'(\rho) = 2\rho$, $\rho = 2$, $u = 1$, $\Delta t = 1/6$,
$\Delta x = 1$, $L = 3$, $\nu = 1/2$). -/
theorem barotropicCFL_stability_example :
    IsBarotropicLFStencilStable (fun ρ ↦ 2 * ρ) 2 1 (1 / 6) 1 3 (1 / 2) ∧
      barotropicWaveSpeedBound (fun ρ ↦ 2 * ρ) 2 1 ≤ 3 ∧
      _root_.NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition (1 / 6) 1 3 (1 / 2) := by
  have hbound : barotropicWaveSpeedBound (fun ρ ↦ 2 * ρ) 2 1 = 3 := by
    rw [barotropicWaveSpeedBound_def, ConservationLaw.soundSpeed_def,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hcfl : _root_.NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition (1 / 6) 1 3 (1 / 2) := by
    rw [_root_.NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_iff]; norm_num
  refine ⟨?_, hbound.le, hcfl⟩
  rw [barotropicLaxFriedrichs_cflStability_iff]; exact ⟨hbound.le, hcfl⟩

/-- Explicit CFL violation example for both excessive time step ($\Delta t = 1, L = 3$) and
insufficient numerical viscosity ($L = 2 < 3$, even at $\Delta t = 1/4$). -/
theorem barotropicCFL_violation_example :
    ¬ IsBarotropicLFStencilStable (fun ρ ↦ 2 * ρ) 2 1 1 1 3 (1 / 2) ∧
      ¬ IsBarotropicLFStencilStable (fun ρ ↦ 2 * ρ) 2 1 (1 / 4) 1 2 (1 / 2) := by
  have hbound : barotropicWaveSpeedBound (fun ρ ↦ 2 * ρ) 2 1 = 3 := by
    rw [barotropicWaveSpeedBound_def, ConservationLaw.soundSpeed_def,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  constructor
  · intro h
    rw [barotropicLaxFriedrichs_cflStability_iff,
      _root_.NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_iff] at h
    norm_num at h
  · intro h; rw [barotropicLaxFriedrichs_cflStability_iff] at h; linarith [h.1]

end BarotropicCFLAndSteadyStates

end PaperLib.NumericalAnalysis.FiniteVolume

end
