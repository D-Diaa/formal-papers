/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BakryEmeryLSI
public import PaperLib.Probability.RandomMatrixUniversality.BGG.GapSmoothing
public import PaperLib.Probability.RandomMatrixUniversality.BGG.WeylDensity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Localized GOE Equilibrium Measure, Bulk Spacing, and Pinsker Inequality

Establishes three foundational ingredients for Bourgade--Erdős--Yau local relaxation on `GOE(N)`:
1. Increasing classical semicircle locations `classicalIncLoc N k = semicircleClassicalLocation N
   k.rev` with both global lower spacing and bulk upper spacing bounds.
2. The localized equilibrium measure `goeLocalizedMeasure N A` (`ω`) with Bakry--Émery strong
   convexity modulus `N / 2 + A` and logarithmic Sobolev inequality for `C¹` functions and positive
   densities.
3. The elementary Csiszár--Kullback--Pinsker total variation bound
   `(∫ |g - 1| dμ)² ≤ 2 ∫ g log g dμ`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Increasing classical locations and bulk upper spacing -/

/-- Classical semicircle locations in increasing order:
`γ̃_k = semicircleClassicalLocation N k.rev`. -/
def classicalIncLoc (N : ℕ) (k : Fin N) : ℝ :=
  semicircleClassicalLocation N k.rev

/-- Definitional expansion of `ProbabilityTheory.classicalIncLoc`. -/
theorem classicalIncLoc_def (N : ℕ) (k : Fin N) :
    classicalIncLoc N k = semicircleClassicalLocation N k.rev := (rfl)

/-- Reversing the index recovers `semicircleClassicalLocation`. -/
@[simp] theorem classicalIncLoc_rev (N : ℕ) (k : Fin N) :
    classicalIncLoc N k.rev = semicircleClassicalLocation N k := by
  rw [classicalIncLoc_def, Fin.rev_rev]

/-- `classicalIncLoc N` is strictly increasing. -/
theorem strictMono_classicalIncLoc (N : ℕ) : StrictMono (classicalIncLoc N) := by
  intro a b hab
  rw [classicalIncLoc_def, classicalIncLoc_def]
  exact strictAnti_semicircleClassicalLocation N (Fin.rev_lt_rev.mpr hab)

/-- Every `classicalIncLoc N k` lies in `Ioo (-2) 2`. -/
theorem classicalIncLoc_mem_Ioo (N : ℕ) (k : Fin N) :
    classicalIncLoc N k ∈ Ioo (-2 : ℝ) 2 := by
  rw [classicalIncLoc_def]
  exact semicircleClassicalLocation_mem_Ioo N k.rev

/-- Global lower spacing for increasing classical locations:
`π * (b - a) / N ≤ classicalIncLoc N b - classicalIncLoc N a` for `a ≤ b`. -/
theorem classicalIncLoc_sub_ge {N : ℕ} (hN : 1 ≤ N) {a b : Fin N} (hab : a ≤ b) :
    Real.pi * ((b.val - a.val : ℕ) : ℝ) / (N : ℝ) ≤
      classicalIncLoc N b - classicalIncLoc N a := by
  have hsp := abs_semicircleClassicalLocation_sub_ge hN b.rev a.rev
  have hpos : 0 ≤ classicalIncLoc N b - classicalIncLoc N a :=
    sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hab)
  rw [classicalIncLoc_def, classicalIncLoc_def] at hpos ⊢
  rw [abs_of_nonneg hpos] at hsp
  have hsub : ((a.rev.val : ℝ) - (b.rev.val : ℝ)) = ((b.val - a.val : ℕ) : ℝ) := by
    have ha : a.val < N := a.isLt
    have hb : b.val < N := b.isLt
    have hab' : a.val ≤ b.val := hab
    simp only [Fin.val_rev]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hab',
      Nat.cast_add, Nat.cast_add, Nat.cast_one]
    ring
  rw [show |(b.rev.val : ℝ) - (a.rev.val : ℝ)| = ((b.val - a.val : ℕ) : ℝ) by
    rw [abs_sub_comm, hsub, abs_of_nonneg (Nat.cast_nonneg _)]] at hsp
  exact hsp

private lemma cdf_semicircle_sub_eq_integral {x y : ℝ} :
    cdf (semicircleReal 0 1) y - cdf (semicircleReal 0 1) x =
      ∫ t in x..y, stdSemicircleDensity t := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_cdf_semicircleReal_zero_one t) ?_).symm
  have hcont : Continuous stdSemicircleDensity := by
    have heq : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
      funext stdSemicircleDensity_def
    rw [heq]; fun_prop
  exact hcont.intervalIntegrable x y

private lemma cdf_classicalIncLoc (N : ℕ) (k : Fin N) :
    cdf (semicircleReal 0 1) (classicalIncLoc N k) = ((k.val : ℝ) + 1 / 2) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos k)
  rw [classicalIncLoc_def, semicircleClassicalLocation_def]
  have hk_lt : k.val < N := k.isLt
  have hrew : (((N : ℝ) - (k.rev.val : ℝ)) - 1 / 2) / (N : ℝ) =
      ((k.val : ℝ) + 1 / 2) / (N : ℝ) := by
    simp only [Fin.val_rev]
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  rw [hrew]
  exact cdf_semicircleQuantile ⟨div_pos (by positivity) hN_pos,
    (div_lt_one hN_pos).mpr (by
      have hk1 : (k.val : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hk_lt)
      linarith)⟩

private lemma four_sub_sq_classicalIncLoc_ge {N : ℕ} (hN : 1 ≤ N) {κ : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) {k : Fin N}
    (hkL : κ * (N : ℝ) ≤ (k.val + 1 : ℝ))
    (hkR : (k.val + 1 : ℝ) ≤ (1 - κ) * (N : ℝ)) :
    κ ≤ 4 - (classicalIncLoc N k) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set γ := classicalIncLoc N k
  have hγ_mem : γ ∈ Ioo (-2 : ℝ) 2 := classicalIncLoc_mem_Ioo N k
  have hcont : Continuous stdSemicircleDensity := by
    have heq : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
      funext stdSemicircleDensity_def
    rw [heq]; fun_prop
  have hdens (t : ℝ) : stdSemicircleDensity t ≤ (Real.pi)⁻¹ := by
    rw [stdSemicircleDensity_def]
    have hsq : Real.sqrt (4 - t ^ 2) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2)
        ≤ (2 * Real.pi)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (Real.pi)⁻¹ := by field_simp [Real.pi_pos.ne']
  have htail : κ / 2 ≤ (Real.pi)⁻¹ * (2 - |γ|) := by
    rcases le_total 0 γ with hγ0 | hγ0
    · rw [abs_of_nonneg hγ0]
      have hcdf : 1 - cdf (semicircleReal 0 1) γ = ∫ t in γ..2, stdSemicircleDensity t := by
        have hsub := cdf_semicircle_sub_eq_integral (x := γ) (y := 2)
        have h2 : cdf (semicircleReal 0 1) 2 = 1 := by
          have hneg := cdf_semicircleReal_zero_one_neg 2
          rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl] at hneg
          linarith
        linarith
      have hle_int : ∫ t in γ..2, stdSemicircleDensity t ≤ (Real.pi)⁻¹ * (2 - γ) := by
        calc ∫ t in γ..2, stdSemicircleDensity t
            ≤ ∫ _t in γ..2, (Real.pi)⁻¹ :=
              intervalIntegral.integral_mono_on hγ_mem.2.le (hcont.intervalIntegrable _ _)
                intervalIntegrable_const fun t _ ↦ hdens t
          _ = (Real.pi)⁻¹ * (2 - γ) := by simp [mul_comm]
      have hval : 1 - cdf (semicircleReal 0 1) γ =
          ((N : ℝ) - ((k.val : ℝ) + 1 / 2)) / (N : ℝ) := by
        rw [cdf_classicalIncLoc]; field_simp [hN_pos.ne']
      have hnum : (κ / 2) * (N : ℝ) ≤ (N : ℝ) - ((k.val : ℝ) + 1 / 2) := by
        have hκN : 0 ≤ κ * (N : ℝ) := mul_nonneg hκ.1.le hN_pos.le
        have hkN : (k.val + 1 : ℝ) ≤ (N : ℝ) - κ * (N : ℝ) := by linarith
        linarith
      calc κ / 2 = ((κ / 2) * (N : ℝ)) / (N : ℝ) := by field_simp [hN_pos.ne']
        _ ≤ ((N : ℝ) - ((k.val : ℝ) + 1 / 2)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hnum hN_pos.le
        _ = 1 - cdf (semicircleReal 0 1) γ := hval.symm
        _ = ∫ t in γ..2, stdSemicircleDensity t := hcdf
        _ ≤ (Real.pi)⁻¹ * (2 - γ) := hle_int
    · rw [abs_of_nonpos hγ0]
      have hcdf :
          cdf (semicircleReal 0 1) γ = ∫ t in (-2 : ℝ)..γ, stdSemicircleDensity t := by
        have hsub := cdf_semicircle_sub_eq_integral (x := -2) (y := γ)
        rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl, sub_zero] at hsub
        exact hsub
      have hle_int :
          ∫ t in (-2 : ℝ)..γ, stdSemicircleDensity t ≤ (Real.pi)⁻¹ * (γ - -2) := by
        calc ∫ t in (-2 : ℝ)..γ, stdSemicircleDensity t
            ≤ ∫ _t in (-2 : ℝ)..γ, (Real.pi)⁻¹ :=
              intervalIntegral.integral_mono_on hγ_mem.1.le (hcont.intervalIntegrable _ _)
                intervalIntegrable_const fun t _ ↦ hdens t
          _ = (Real.pi)⁻¹ * (γ - -2) := by simp [mul_comm]
      have hnum : (κ / 2) * (N : ℝ) ≤ (k.val : ℝ) + 1 / 2 := by
        have h1 : (1 : ℝ) ≤ (k.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
        linarith
      calc κ / 2 = ((κ / 2) * (N : ℝ)) / (N : ℝ) := by field_simp [hN_pos.ne']
        _ ≤ ((k.val : ℝ) + 1 / 2) / (N : ℝ) :=
            div_le_div_of_nonneg_right hnum hN_pos.le
        _ = cdf (semicircleReal 0 1) γ := (cdf_classicalIncLoc N k).symm
        _ = ∫ t in (-2 : ℝ)..γ, stdSemicircleDensity t := hcdf
        _ ≤ (Real.pi)⁻¹ * (γ - -2) := hle_int
        _ = (Real.pi)⁻¹ * (2 - -γ) := by ring
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2sub : (κ / 2) * Real.pi ≤ 2 - |γ| := by
    have := mul_le_mul_of_nonneg_left htail Real.pi_pos.le
    rwa [mul_comm (Real.pi), ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at this
  have hsq : 4 - γ ^ 2 = (2 - |γ|) * (2 + |γ|) := by
    rw [show γ ^ 2 = |γ| ^ 2 from (sq_abs γ).symm]; ring
  have habs_nn : 0 ≤ |γ| := abs_nonneg γ
  have hmul : (κ / 2 * Real.pi) * 2 ≤ (2 - |γ|) * (2 + |γ|) :=
    mul_le_mul h2sub (by linarith) (by positivity)
      (le_trans (mul_nonneg (div_nonneg hκ.1.le zero_le_two) Real.pi_pos.le) h2sub)
  have h3κ : κ ≤ (κ / 2 * Real.pi) * 2 := by nlinarith [hκ.1, hpi]
  rw [hsq]
  exact h3κ.trans hmul

/-- Bulk upper spacing for increasing classical locations: if `a ≤ b` both lie in the `κ`-bulk,
then `classicalIncLoc N b - classicalIncLoc N a ≤ (2 π / √κ) * (b - a) / N`. -/
theorem classicalIncLoc_sub_le_bulk {N : ℕ} (hN : 1 ≤ N) {κ : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) {a b : Fin N} (hab : a ≤ b)
    (haL : κ * (N : ℝ) ≤ (a.val + 1 : ℝ))
    (hbR : (b.val + 1 : ℝ) ≤ (1 - κ) * (N : ℝ)) :
    classicalIncLoc N b - classicalIncLoc N a ≤
      (2 * Real.pi / Real.sqrt κ) * ((b.val - a.val : ℕ) : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hab_val : (a.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hab
  have haR : (a.val + 1 : ℝ) ≤ (1 - κ) * (N : ℝ) := by linarith
  have hbL : κ * (N : ℝ) ≤ (b.val + 1 : ℝ) := by linarith
  have h4a : κ ≤ 4 - (classicalIncLoc N a) ^ 2 :=
    four_sub_sq_classicalIncLoc_ge hN hκ haL haR
  have h4b : κ ≤ 4 - (classicalIncLoc N b) ^ 2 :=
    four_sub_sq_classicalIncLoc_ge hN hκ hbL hbR
  set γa := classicalIncLoc N a
  set γb := classicalIncLoc N b
  have hγ_le : γa ≤ γb := (strictMono_classicalIncLoc N).monotone hab
  set ρmin : ℝ := (2 * Real.pi)⁻¹ * Real.sqrt κ
  have hρ_pos : 0 < ρmin := by
    have : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ.1
    positivity
  have hcont : Continuous stdSemicircleDensity := by
    have heq : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
      funext stdSemicircleDensity_def
    rw [heq]; fun_prop
  have hlow : ∀ t ∈ Icc γa γb, ρmin ≤ stdSemicircleDensity t := fun t ht ↦ by
    rw [stdSemicircleDensity_def]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have ht_sq : t ^ 2 ≤ max (γa ^ 2) (γb ^ 2) := by
      rcases le_total 0 t with ht0 | ht0
      · exact (show t ^ 2 ≤ γb ^ 2 by nlinarith [ht.2, ht0]).trans (le_max_right _ _)
      · exact (show t ^ 2 ≤ γa ^ 2 by nlinarith [ht.1, ht0]).trans (le_max_left _ _)
    rcases le_total (γa ^ 2) (γb ^ 2) with hsq | hsq
    · rw [max_eq_right hsq] at ht_sq; linarith
    · rw [max_eq_left hsq] at ht_sq; linarith
  have hint_ge : ρmin * (γb - γa) ≤ ((b.val - a.val : ℕ) : ℝ) / (N : ℝ) := by
    have hcdf :
        ∫ t in γa..γb, stdSemicircleDensity t = ((b.val - a.val : ℕ) : ℝ) / (N : ℝ) := by
      rw [← cdf_semicircle_sub_eq_integral, cdf_classicalIncLoc, cdf_classicalIncLoc,
        Nat.cast_sub hab]
      ring
    rw [← hcdf]
    calc ρmin * (γb - γa) = ∫ _t in γa..γb, ρmin := by simp [mul_comm]
      _ ≤ ∫ t in γa..γb, stdSemicircleDensity t :=
          intervalIntegral.integral_mono_on hγ_le intervalIntegrable_const
            (hcont.intervalIntegrable _ _) hlow
  have hdiv := (le_div_iff₀' hρ_pos).mpr hint_ge
  have hrew : ((b.val - a.val : ℕ) : ℝ) / (N : ℝ) / ρmin =
      (2 * Real.pi / Real.sqrt κ) * ((b.val - a.val : ℕ) : ℝ) / (N : ℝ) := by
    dsimp only [ρmin]
    have hs : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ.1).ne'
    field_simp [Real.pi_pos.ne', hN_pos.ne', hs]
  rwa [hrew] at hdiv

/-! ### 2. Localized GOE equilibrium measure `ω` and its Bakry--Émery LSI -/

/-- Localized `GOE(N)` potential `V_ω(x) = H_N(x) + (A / 2) ∑_k (x_k - γ̃_k)²`. -/
def localizedPotential (N : ℕ) (A : ℝ) (x : Fin N → ℝ) : ℝ :=
  goeWeylPotential N x + (A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2

/-- Definitional expansion of `ProbabilityTheory.localizedPotential`. -/
theorem localizedPotential_def (N : ℕ) (A : ℝ) (x : Fin N → ℝ) :
    localizedPotential N A x =
      goeWeylPotential N x + (A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2 := (rfl)

/-- `goeWeylPotential N` is `(N / 2)`-strongly convex on `dysonWeylChamber N`. -/
theorem isStronglyConvexOn_goeWeylPotential (N : ℕ) :
    IsStronglyConvexOn (dysonWeylChamber N) (goeWeylPotential N) ((N : ℝ) / 2) := by
  have hquad : IsStronglyConvexOn (dysonWeylChamber N)
      (fun x : Fin N → ℝ ↦ ((N : ℝ) / 4) * ∑ k : Fin N, (x k - 0) ^ 2)
      (2 * ((N : ℝ) / 4)) :=
    isStronglyConvexOn_sum_sq_sub (dysonWeylChamber N) (0 : Fin N → ℝ)
  have hlog : IsStronglyConvexOn (dysonWeylChamber N)
      (fun x : Fin N → ℝ ↦ ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        (-Real.log (x p.1.2 - x p.1.1)))
      (∑ _p : {ij : Fin N × Fin N // ij.1 < ij.2}, (0 : ℝ)) :=
    isStronglyConvexOn_sum fun p _ ↦
      isStronglyConvexOn_neg_log_sub fun x hx ↦ lt_of_mem_dysonWeylChamber hx p.2
  have hsum := hquad.add hlog
  simp only [Finset.sum_const_zero, add_zero] at hsum
  have heq : goeWeylPotential N = fun x : Fin N → ℝ ↦
      ((N : ℝ) / 4) * ∑ k : Fin N, (x k - 0) ^ 2 +
        ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (-Real.log (x p.1.2 - x p.1.1)) := by
    funext x
    rw [goeWeylPotential_def, Finset.sum_neg_distrib]
    simp only [sub_zero]
    ring
  rw [heq]
  exact hsum.mono (by ring_nf; exact le_rfl)

/-- `localizedPotential N A` is `(N / 2 + A)`-strongly convex on `dysonWeylChamber N`. -/
theorem isStronglyConvexOn_localizedPotential (N : ℕ) (A : ℝ) :
    IsStronglyConvexOn (dysonWeylChamber N) (localizedPotential N A) ((N : ℝ) / 2 + A) := by
  have h1 := isStronglyConvexOn_goeWeylPotential N
  have h2 : IsStronglyConvexOn (dysonWeylChamber N)
      (fun x : Fin N → ℝ ↦ (A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2)
      (2 * (A / 2)) :=
    isStronglyConvexOn_sum_sq_sub (dysonWeylChamber N) (classicalIncLoc N)
  have hadd := h1.add h2
  have heq : localizedPotential N A = fun x ↦
      goeWeylPotential N x + (A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2 :=
    funext fun x ↦ localizedPotential_def N A x
  rw [heq]
  exact hadd.mono (by ring_nf; exact le_rfl)

/-- Relative normalizing constant
`Z_{ω/μ} = ∫ exp(-(A / 2) ∑ (x_k - γ̃_k)²) d(goeEigenvalueMeasure N)`. -/
def localizedZ (N : ℕ) (A : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-(A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2))
    ∂(goeEigenvalueMeasure N)

/-- Definitional expansion of `ProbabilityTheory.localizedZ`. -/
theorem localizedZ_def (N : ℕ) (A : ℝ) :
    localizedZ N A =
      ∫⁻ x, ENNReal.ofReal
        (Real.exp (-(A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2))
        ∂(goeEigenvalueMeasure N) := (rfl)

/-- For `1 ≤ N` and `0 ≤ A`, `0 < localizedZ N A ≤ 1`. -/
theorem localizedZ_pos_and_le_one {N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 0 ≤ A) :
    0 < localizedZ N A ∧ localizedZ N A ≤ 1 := by
  have _ : IsProbabilityMeasure (goeEigenvalueMeasure N) :=
    isProbabilityMeasure_goeEigenvalueMeasure hN
  rw [localizedZ_def]
  constructor
  · have hmeas : Measurable (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (Real.exp (-(A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2))) := by
      refine ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
          ((continuous_apply k).sub continuous_const).pow 2))).measurable
    by_contra hle
    have h0 : ∫⁻ x, ENNReal.ofReal
        (Real.exp (-(A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2))
        ∂(goeEigenvalueMeasure N) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hae := (lintegral_eq_zero_iff hmeas).mp h0
    have hne : ∀ᵐ x ∂(goeEigenvalueMeasure N),
        ENNReal.ofReal
          (Real.exp (-(A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2)) ≠ 0 :=
      ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hfalse : ∀ᵐ _x ∂(goeEigenvalueMeasure N), False := by
      filter_upwards [hae, hne] with x h1 h2; exact h2 h1
    have hμ0 : goeEigenvalueMeasure N Set.univ = 0 := by
      rw [ae_iff] at hfalse
      simp at hfalse
    rw [measure_univ] at hμ0
    exact one_ne_zero hμ0
  · calc ∫⁻ x, ENNReal.ofReal
            (Real.exp (-(A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2))
            ∂(goeEigenvalueMeasure N)
        ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂(goeEigenvalueMeasure N) := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
          have hsq : 0 ≤ ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          nlinarith
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

/-- Localized `GOE(N)` probability measure `ω` with quadratic confinement `A`. -/
def goeLocalizedMeasure (N : ℕ) (A : ℝ) : Measure (Fin N → ℝ) :=
  (localizedZ N A)⁻¹ • (goeEigenvalueMeasure N).withDensity
    (fun x ↦ ENNReal.ofReal
      (Real.exp (-(A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2)))

/-- Definitional expansion of `ProbabilityTheory.goeLocalizedMeasure`. -/
theorem goeLocalizedMeasure_def (N : ℕ) (A : ℝ) :
    goeLocalizedMeasure N A =
      (localizedZ N A)⁻¹ • (goeEigenvalueMeasure N).withDensity
        (fun x ↦ ENNReal.ofReal
          (Real.exp (-(A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2))) := (rfl)

/-- `goeLocalizedMeasure N A` is a probability measure for `1 ≤ N` and `0 ≤ A`. -/
theorem isProbabilityMeasure_goeLocalizedMeasure {N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 0 ≤ A) :
    IsProbabilityMeasure (goeLocalizedMeasure N A) := by
  obtain ⟨hZ_pos, hZ_le⟩ := localizedZ_pos_and_le_one hN hA
  have hZ_ne : localizedZ N A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hZ_le
  refine ⟨?_⟩
  rw [goeLocalizedMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← localizedZ_def,
    ENNReal.inv_mul_cancel hZ_pos.ne' hZ_ne]

/-- Gibbs representation of `goeLocalizedMeasure N A` as `(volume.restrict 𝒲_N).withDensity
(exp (-(localizedPotential N A x + C)))`. -/
theorem goeLocalizedMeasure_eq_withDensity_exp {N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, goeLocalizedMeasure N A =
      (volume.restrict (dysonWeylChamber N)).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-(localizedPotential N A x + C)))) := by
  obtain ⟨hZN_pos, hZN_ne⟩ := goePartitionFn_pos_and_ne_top hN
  obtain ⟨hZω_pos, hZω_le⟩ := localizedZ_pos_and_le_one hN hA
  have hZω_ne : localizedZ N A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hZω_le
  set Ztot : ℝ≥0∞ := goePartitionFn N * localizedZ N A
  have hZtot_pos : 0 < Ztot := ENNReal.mul_pos hZN_pos.ne' hZω_pos.ne'
  have hZtot_ne : Ztot ≠ ⊤ := ENNReal.mul_ne_top hZN_ne hZω_ne
  refine ⟨Real.log Ztot.toReal, ?_⟩
  have hZtot_real_pos : 0 < Ztot.toReal := ENNReal.toReal_pos hZtot_pos.ne' hZtot_ne
  have hinv_eq : (localizedZ N A)⁻¹ * (goePartitionFn N)⁻¹ =
      ENNReal.ofReal (Real.exp (-Real.log Ztot.toReal)) := by
    rw [Real.exp_neg, Real.exp_log hZtot_real_pos, ENNReal.ofReal_inv_of_pos hZtot_real_pos,
      ENNReal.ofReal_toReal hZtot_ne, mul_comm,
      ENNReal.mul_inv (Or.inl hZN_pos.ne') (Or.inl hZN_ne)]
  have hψ_meas : Measurable (fun x : Fin N → ℝ ↦
      ENNReal.ofReal (Real.exp (-(A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2))) :=
    ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
        ((continuous_apply k).sub continuous_const).pow 2))).measurable
  ext s hs
  rw [goeLocalizedMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    withDensity_apply _ hs, goeEigenvalueMeasure_def, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, hinv_eq,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_goeWeylWeight N) hψ_meas hs,
    withDensity_apply _ hs, ← lintegral_const_mul _ ((measurable_goeWeylWeight N).mul hψ_meas),
    Measure.restrict_restrict hs]
  refine setLIntegral_congr_fun (hs.inter (isOpen_dysonWeylChamber N).measurableSet) fun x hx ↦ ?_
  simp only [Pi.mul_apply]
  rw [goeWeylWeight_eq_exp_neg_potential hx.2, localizedPotential_def]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private lemma measurable_localizedPotential (N : ℕ) (A : ℝ) :
    Measurable (localizedPotential N A) := by
  have heq : localizedPotential N A = fun x : Fin N → ℝ ↦
      (N : ℝ) / 4 * (∑ i : Fin N, (x i) ^ 2) -
        (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, Real.log (x p.1.2 - x p.1.1)) +
        (A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2 := by
    funext x; rw [localizedPotential_def, goeWeylPotential_def]
  rw [heq]
  have h1 : Measurable (fun x : Fin N → ℝ ↦ (N : ℝ) / 4 * ∑ i : Fin N, (x i) ^ 2) :=
    (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2)).measurable
  have h2 : Measurable (fun x : Fin N → ℝ ↦
      ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, Real.log (x p.1.2 - x p.1.1)) :=
    Finset.measurable_sum _ fun p _ ↦
      Real.measurable_log.comp ((continuous_apply p.1.2).sub (continuous_apply p.1.1)).measurable
  have h3 : Measurable (fun x : Fin N → ℝ ↦
      (A / 2) * ∑ k : Fin N, (x k - classicalIncLoc N k) ^ 2) :=
    (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      ((continuous_apply k).sub continuous_const).pow 2)).measurable
  exact (h1.sub h2).add h3

/-- **Bakry--Émery logarithmic Sobolev inequality for `goeLocalizedMeasure N A` (`ω`)** on `C¹`
functions. -/
theorem goeLocalizedMeasure_lsi_contDiff {N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 0 ≤ A)
    {h : (Fin N → ℝ) → ℝ} (hh_c1 : ContDiff ℝ 1 h)
    (hh2_int : Integrable (fun x ↦ h x ^ 2) (goeLocalizedMeasure N A))
    (hhent_int : Integrable (fun x ↦ h x ^ 2 * Real.log (h x ^ 2)) (goeLocalizedMeasure N A))
    (hgrad_int : Integrable (sqGradNorm h) (goeLocalizedMeasure N A)) :
    ∫ x, h x ^ 2 * Real.log (h x ^ 2) ∂(goeLocalizedMeasure N A) -
      (∫ x, h x ^ 2 ∂(goeLocalizedMeasure N A)) *
        Real.log (∫ x, h x ^ 2 ∂(goeLocalizedMeasure N A)) ≤
      (2 / ((N : ℝ) / 2 + A)) * ∫ x, sqGradNorm h x ∂(goeLocalizedMeasure N A) := by
  have _ : IsProbabilityMeasure (goeLocalizedMeasure N A) :=
    isProbabilityMeasure_goeLocalizedMeasure hN hA
  obtain ⟨C, hω_eq⟩ := goeLocalizedMeasure_eq_withDensity_exp hN hA
  have hc_pos : 0 < (N : ℝ) / 2 + A := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith
  exact bakry_emery_lsi_contDiff (isOpen_dysonWeylChamber N) (convex_dysonWeylChamber N)
    ((measurable_localizedPotential N A).add measurable_const) hc_pos
    ((isStronglyConvexOn_localizedPotential N A).add_const) hω_eq hh_c1 hh2_int hhent_int hgrad_int

/-- Density form of the Bakry--Émery LSI for `goeLocalizedMeasure N A` (`ω`): for any positive
`C¹` probability density `g` w.r.t. `ω`, `S(g | ω) ≤ (1 / (2 (N/2 + A))) * I(g | ω)`. -/
theorem goeLocalizedMeasure_lsi_density {N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 0 ≤ A)
    {g : (Fin N → ℝ) → ℝ} (hg_c1 : ContDiff ℝ 1 g) (hg_pos : ∀ x, 0 < g x)
    (hg_prob : ∫ x, g x ∂(goeLocalizedMeasure N A) = 1)
    (hg_int : Integrable g (goeLocalizedMeasure N A))
    (hgent_int : Integrable (fun x ↦ g x * Real.log (g x)) (goeLocalizedMeasure N A))
    (hfish_int : Integrable (fun x ↦ sqGradNorm g x / g x) (goeLocalizedMeasure N A)) :
    ∫ x, g x * Real.log (g x) ∂(goeLocalizedMeasure N A) ≤
      (1 / (2 * ((N : ℝ) / 2 + A))) *
        ∫ x, sqGradNorm g x / g x ∂(goeLocalizedMeasure N A) := by
  set h : (Fin N → ℝ) → ℝ := fun x ↦ Real.sqrt (g x)
  have hh_c1 : ContDiff ℝ 1 h :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      (Real.contDiffAt_sqrt (hg_pos x).ne').comp x (hg_c1.contDiffAt)
  have hh_sq_pt : ∀ x, h x ^ 2 = g x := fun x ↦ Real.sq_sqrt (hg_pos x).le
  have hh_grad : sqGradNorm h = fun x ↦ (1 / 4 : ℝ) * (sqGradNorm g x / g x) := by
    funext x
    rw [sqGradNorm_def, sqGradNorm_def]
    have hfd : HasFDerivAt h ((2 * Real.sqrt (g x))⁻¹ • fderiv ℝ g x) x := by
      have h1 := Real.hasDerivAt_sqrt (hg_pos x).ne'
      have h2 := (hg_c1.differentiable (by norm_num) x).hasFDerivAt
      have hcomp : HasFDerivAt h ((1 / (2 * Real.sqrt (g x))) • fderiv ℝ g x) x :=
        h1.comp_hasFDerivAt x h2
      rwa [one_div] at hcomp
    rw [hfd.fderiv]
    have hrew : ∀ k : Fin N,
        (((2 * Real.sqrt (g x))⁻¹ • fderiv ℝ g x) (Pi.single k 1)) ^ 2 =
          (1 / 4 : ℝ) * ((fderiv ℝ g x (Pi.single k 1)) ^ 2 / g x) := fun k ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
        Real.sq_sqrt (hg_pos x).le]
      field_simp [(hg_pos x).ne']
      ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_div]
  have hlsi := goeLocalizedMeasure_lsi_contDiff hN hA hh_c1
    (by simpa only [hh_sq_pt] using hg_int)
    (by simpa only [hh_sq_pt] using hgent_int)
    (by rw [hh_grad]; exact hfish_int.const_mul _)
  simp_rw [hh_sq_pt] at hlsi
  rw [hg_prob, Real.log_one, mul_zero, sub_zero, hh_grad, integral_const_mul] at hlsi
  have hc_pos : 0 < (N : ℝ) / 2 + A := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith
  calc ∫ x, g x * Real.log (g x) ∂(goeLocalizedMeasure N A)
      ≤ (2 / ((N : ℝ) / 2 + A)) * ((1 / 4 : ℝ) *
          ∫ x, sqGradNorm g x / g x ∂(goeLocalizedMeasure N A)) := hlsi
    _ = (1 / (2 * ((N : ℝ) / 2 + A))) *
          ∫ x, sqGradNorm g x / g x ∂(goeLocalizedMeasure N A) := by
        field_simp [hc_pos.ne']; ring

/-! ### 3. Elementary Csiszár--Kullback--Pinsker total variation inequality -/

private lemma sq_sub_one_le_kl_mul {t : ℝ} (ht : 0 < t) :
    (t - 1) ^ 2 ≤ (2 / 3 * t + 4 / 3) * (t * Real.log t - t + 1) := by
  let φ : ℝ → ℝ := fun u ↦ (2 * u + 4) * (u * Real.log u - u + 1) - 3 * (u - 1) ^ 2
  suffices hφ : 0 ≤ φ t by dsimp only [φ] at hφ; linarith
  have hφ1 : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt φ ((4 * u + 4) * Real.log u - 8 * (u - 1)) u := fun u hu ↦ by
    have hu' : u ≠ 0 := ne_of_gt hu
    have h1 : HasDerivAt (fun v : ℝ ↦ 2 * v + 4) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul 2).add_const 4
    have h2 : HasDerivAt (fun v : ℝ ↦ v * Real.log v - v + 1) (Real.log u) u := by
      have hm := (hasDerivAt_id u).mul (Real.hasDerivAt_log hu')
      have hs := (hm.sub (hasDerivAt_id u)).add_const (1 : ℝ)
      exact hs.congr_deriv (by dsimp only [id_eq]; field_simp [hu']; ring)
    have h3 : HasDerivAt (fun v : ℝ ↦ 3 * (v - 1) ^ 2) (6 * (u - 1)) u := by
      have hp := ((hasDerivAt_id u).sub_const 1).pow 2
      exact (hp.const_mul 3).congr_deriv (by dsimp only [id_eq]; ring)
    exact ((h1.mul h2).sub h3).congr_deriv (by ring)
  have hφ2 : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun v ↦ (4 * v + 4) * Real.log v - 8 * (v - 1))
        (4 * (Real.log u + u⁻¹ - 1)) u := fun u hu ↦ by
    have hu' : u ≠ 0 := ne_of_gt hu
    have h1 : HasDerivAt (fun v : ℝ ↦ 4 * v + 4) 4 u := by
      simpa using ((hasDerivAt_id u).const_mul 4).add_const 4
    have h2 := Real.hasDerivAt_log hu'
    have h3 : HasDerivAt (fun v : ℝ ↦ 8 * (v - 1)) 8 u := by
      simpa using ((hasDerivAt_id u).sub_const 1).const_mul 8
    exact ((h1.mul h2).sub h3).congr_deriv (by field_simp [hu']; ring)
  have hdd_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ 4 * (Real.log u + u⁻¹ - 1) := fun u hu ↦ by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at hlog
    linarith
  have hd_mono : MonotoneOn (fun v ↦ (4 * v + 4) * Real.log v - 8 * (v - 1)) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun u hu ↦ (hφ2 u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hφ2 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hφ2 u (interior_subset hu)).deriv]
        exact hdd_nn u (interior_subset hu))
  have hd_one : (4 * (1 : ℝ) + 4) * Real.log 1 - 8 * (1 - 1) = 0 := by simp
  have hφ_one : φ 1 = 0 := by simp [φ]
  rcases le_total 1 t with h1t | ht1
  · have hmono : MonotoneOn φ (Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun u hu ↦ (hφ1 u (lt_of_lt_of_le zero_lt_one hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦
          (hφ1 u (lt_of_lt_of_le zero_lt_one (interior_subset hu)))
            |>.differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          have hu1 : (1 : ℝ) ≤ u := interior_subset hu
          rw [(hφ1 u (lt_of_lt_of_le zero_lt_one hu1)).deriv]
          rw [← hd_one]
          exact hd_mono zero_lt_one (lt_of_lt_of_le zero_lt_one hu1) hu1)
    rw [← hφ_one]
    exact hmono le_rfl h1t h1t
  · have hanti : AntitoneOn φ (Ioc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun u hu ↦ (hφ1 u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hφ1 u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          have hu' : u ∈ Ioc (0 : ℝ) 1 := interior_subset hu
          rw [(hφ1 u hu'.1).deriv, ← hd_one]
          exact hd_mono hu'.1 zero_lt_one hu'.2)
    rw [← hφ_one]
    exact hanti ⟨ht, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1

/-- **Csiszár--Kullback--Pinsker inequality** for positive densities `g` with respect to a
probability measure `μ`: `(∫ |g - 1| dμ)² ≤ 2 ∫ g log g dμ`. -/
theorem integral_abs_sub_one_sq_le_two_mul_kl {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg_pos : ∀ x, 0 < g x) (hg_int : Integrable g μ)
    (hg_prob : ∫ x, g x ∂μ = 1)
    (hkl_int : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    (∫ x, |g x - 1| ∂μ) ^ 2 ≤ 2 * ∫ x, g x * Real.log (g x) ∂μ := by
  have hw_pos : ∀ x, 0 < 2 / 3 * g x + 4 / 3 := fun x ↦ by linarith [hg_pos x]
  have hw_int : Integrable (fun x ↦ 2 / 3 * g x + 4 / 3) μ :=
    (hg_int.const_mul _).add (integrable_const _)
  have hw_val : ∫ x, (2 / 3 * g x + 4 / 3) ∂μ = 2 := by
    rw [integral_add (hg_int.const_mul _) (integrable_const _), integral_const_mul, hg_prob,
      integral_const, probReal_univ, smul_eq_mul]
    ring
  have hkl_nn : ∀ x, 0 ≤ g x * Real.log (g x) - g x + 1 := fun x ↦ by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (hg_pos x))
    rw [Real.log_inv] at hlog
    have := mul_le_mul_of_nonneg_left hlog (hg_pos x).le
    rw [mul_sub, mul_inv_cancel₀ (hg_pos x).ne', mul_one] at this
    linarith
  have hkl_sub_int : Integrable (fun x ↦ g x * Real.log (g x) - g x + 1) μ :=
    (hkl_int.sub hg_int).add (integrable_const _)
  have hkl_val :
      ∫ x, (g x * Real.log (g x) - g x + 1) ∂μ = ∫ x, g x * Real.log (g x) ∂μ := by
    rw [integral_add (f := fun x ↦ g x * Real.log (g x) - g x) (g := fun _ ↦ (1 : ℝ))
        (hkl_int.sub hg_int) (integrable_const _),
      integral_sub hkl_int hg_int, hg_prob, integral_const, probReal_univ, smul_eq_mul]
    ring
  have hq_le : ∀ x, (g x - 1) ^ 2 / (2 / 3 * g x + 4 / 3) ≤ g x * Real.log (g x) - g x + 1 :=
    fun x ↦ (div_le_iff₀ (hw_pos x)).mpr (by
      rw [mul_comm]; exact sq_sub_one_le_kl_mul (hg_pos x))
  have hq_int : Integrable (fun x ↦ (g x - 1) ^ 2 / (2 / 3 * g x + 4 / 3)) μ := by
    refine Integrable.mono' hkl_sub_int ?_ (ae_of_all _ fun x ↦ ?_)
    · have hmeas : AEStronglyMeasurable
          (fun x ↦ (g x - 1) ^ 2 * (2 / 3 * g x + 4 / 3)⁻¹) μ :=
        ((hg_int.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2).mul
          (measurable_inv.comp_aemeasurable hw_int.aemeasurable).aestronglyMeasurable
      simpa only [div_eq_mul_inv] using hmeas
    · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hw_pos x).le)]
      exact hq_le x
  set A : ℝ := ∫ x, (g x - 1) ^ 2 / (2 / 3 * g x + 4 / 3) ∂μ
  have hA_le : A ≤ ∫ x, g x * Real.log (g x) ∂μ := by
    rw [← hkl_val]
    exact integral_mono hq_int hkl_sub_int hq_le
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hw_pos x).le
  have habs_int : Integrable (fun x ↦ |g x - 1|) μ := (hg_int.sub (integrable_const _)).abs
  have hcs_pt : ∀ (t : ℝ), 0 < t →
      ∫ x, |g x - 1| ∂μ ≤ (t / 2) * A + (1 / (2 * t)) * 2 := fun t ht ↦ by
    have hpt : ∀ x, |g x - 1| ≤
        (t / 2) * ((g x - 1) ^ 2 / (2 / 3 * g x + 4 / 3)) +
          (1 / (2 * t)) * (2 / 3 * g x + 4 / 3) := fun x ↦ by
      set w : ℝ := 2 / 3 * g x + 4 / 3
      have hw : 0 < w := hw_pos x
      have hsq : 0 ≤ (Real.sqrt t * (|g x - 1| / Real.sqrt w) -
          Real.sqrt w / Real.sqrt t) ^ 2 := sq_nonneg _
      have h1 : (Real.sqrt t * (|g x - 1| / Real.sqrt w)) ^ 2 =
          t * ((g x - 1) ^ 2 / w) := by
        rw [mul_pow, div_pow, Real.sq_sqrt ht.le, sq_abs, Real.sq_sqrt hw.le]
      have h2 : (Real.sqrt w / Real.sqrt t) ^ 2 = w / t := by
        rw [div_pow, Real.sq_sqrt hw.le, Real.sq_sqrt ht.le]
      have hcross : 2 * (Real.sqrt t * (|g x - 1| / Real.sqrt w)) *
          (Real.sqrt w / Real.sqrt t) = 2 * |g x - 1| := by
        have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        have hsw : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
        field_simp [hst, hsw]
      have hexp : 0 ≤ t * ((g x - 1) ^ 2 / w) - 2 * |g x - 1| + w / t := by
        have := hsq
        rw [sub_sq, h1, h2, hcross] at this
        linarith
      have hrew : (1 / (2 * t)) * w = (w / t) / 2 := by field_simp [ht.ne']
      linarith
    calc ∫ x, |g x - 1| ∂μ
        ≤ ∫ x, ((t / 2) * ((g x - 1) ^ 2 / (2 / 3 * g x + 4 / 3)) +
            (1 / (2 * t)) * (2 / 3 * g x + 4 / 3)) ∂μ :=
          integral_mono habs_int ((hq_int.const_mul _).add (hw_int.const_mul _)) hpt
      _ = (t / 2) * A + (1 / (2 * t)) * 2 := by
          rw [integral_add (hq_int.const_mul _) (hw_int.const_mul _),
            integral_const_mul, integral_const_mul, hw_val]
  have habs_nn : 0 ≤ ∫ x, |g x - 1| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  by_cases hA0 : A = 0
  · have hzero : ∫ x, |g x - 1| ∂μ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hstep := hcs_pt (2 / (∫ x, |g x - 1| ∂μ)) (div_pos two_pos hpos)
      rw [hA0, mul_zero, zero_add] at hstep
      have hsimpl : 1 / (2 * (2 / ∫ x, |g x - 1| ∂μ)) * 2 = (∫ x, |g x - 1| ∂μ) / 2 := by
        field_simp [hpos.ne']
      rw [hsimpl] at hstep
      linarith
    have heq0 : ∫ x, |g x - 1| ∂μ = 0 := le_antisymm hzero habs_nn
    rw [heq0, zero_pow two_ne_zero]
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hstep := hcs_pt (Real.sqrt (2 / A)) (Real.sqrt_pos.mpr (div_pos two_pos hA_pos))
    have hrhs : (Real.sqrt (2 / A) / 2) * A + (1 / (2 * Real.sqrt (2 / A))) * 2 =
        Real.sqrt (2 * A) := by
      have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      calc (Real.sqrt (2 / A) / 2) * A + (1 / (2 * Real.sqrt (2 / A))) * 2
          = ((Real.sqrt 2 / Real.sqrt A) / 2) * (Real.sqrt A * Real.sqrt A) +
              (1 / (2 * (Real.sqrt 2 / Real.sqrt A))) * (Real.sqrt 2 * Real.sqrt 2) := by
            rw [Real.sqrt_div two_pos.le, Real.mul_self_sqrt hA_pos.le,
              Real.mul_self_sqrt two_pos.le]
        _ = Real.sqrt 2 * Real.sqrt A := by field_simp [hsA, hs2]; ring
        _ = Real.sqrt (2 * A) := (Real.sqrt_mul two_pos.le A).symm
    rw [hrhs] at hstep
    calc (∫ x, |g x - 1| ∂μ) ^ 2 ≤ (Real.sqrt (2 * A)) ^ 2 :=
          pow_le_pow_left₀ habs_nn hstep 2
      _ = 2 * A := Real.sq_sqrt (by positivity)
      _ ≤ 2 * ∫ x, g x * Real.log (g x) ∂μ := by linarith

end ProbabilityTheory
