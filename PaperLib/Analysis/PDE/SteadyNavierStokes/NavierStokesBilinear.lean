/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SteadyNavierStokes.HomogeneousLerayProjector
public import PaperLib.Analysis.PDE.SteadyNavierStokes.InvLaplacianDeriv

import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Whole-Space Steady Navier–Stokes Bilinear Operator on `L^d`

In dimension `d ≥ 3` (`Euc d := EuclideanSpace ℝ (Fin d)`, `CVec d := EuclideanSpace ℂ (Fin d)`),
this module develops the whole-space steady Navier–Stokes bilinear operator
`B(u, v) = ℙ (-Δ)⁻¹ div(u ⊗ v)` on `L^d(ℝ^d; ℂ^d)`:

1. **Definition & boundedness**: `bilinearNSLp` and its continuous bilinear packaging
   `bilinearNSLpCLM`, satisfying `‖B(u, v)‖_{L^d} ≤ C ‖u‖_{L^d} ‖v‖_{L^d}` via Hölder's
   inequality, `invLaplacianDerivLp`, and the `L^d` Leray projection `lerayProjLp`.
2. **Structural properties**: algebraic linearity, distributional divergence-freeness
   `distDiv_bilinearNSLp`, dyadic Littlewood–Paley block formula
   `homLittlewoodPaleyBlock_bilinearNSLp`, and non-vacuity witness `exists_bilinearNSLp_pos`.

## Main declarations

* `TauCeti.PDE.bilinearNSLp`, `TauCeti.PDE.bilinearNSLp_def`,
  `TauCeti.PDE.bilinearNSLp_add_left`, `TauCeti.PDE.bilinearNSLp_add_right`,
  `TauCeti.PDE.bilinearNSLp_smul_left`, `TauCeti.PDE.bilinearNSLp_smul_right`,
  `TauCeti.PDE.bilinearNSLp_zero_left`, `TauCeti.PDE.bilinearNSLp_zero_right`,
  `TauCeti.PDE.exists_norm_bilinearNSLp_le`, `TauCeti.PDE.bilinearNSLpCLM`,
  `TauCeti.PDE.bilinearNSLpCLM_apply_apply`, `TauCeti.PDE.distDiv_bilinearNSLp`,
  `TauCeti.PDE.homLittlewoodPaleyBlock_bilinearNSLp`, `TauCeti.PDE.exists_bilinearNSLp_pos`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap Filter FourierTransform MeasureTheory
open TemperedDistribution hiding fourier_apply
open scoped ENNReal FourierTransform Laplacian LineDeriv NNReal RealInnerProductSpace
  SchwartzMap

private abbrev toE (d : ℕ) (k : Fin d) : ℂ →L[ℂ] CVec d :=
  toSpanSingleton ℂ (EuclideanSpace.single k (1 : ℂ))

private abbrev projE (d : ℕ) (k : Fin d) : CVec d →L[ℂ] ℂ := EuclideanSpace.proj k

private lemma one_le_natCast {d : ℕ} (hd : 3 ≤ d) : (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) := by
  exact_mod_cast (by omega : 1 ≤ d)

private lemma one_lt_natCast {d : ℕ} (hd : 3 ≤ d) : (1 : ℝ≥0∞) < (d : ℝ≥0∞) := by
  exact_mod_cast (by omega : 1 < d)

private lemma one_le_half_natCast {d : ℕ} (hd : 3 ≤ d) :
    (1 : ℝ≥0∞) ≤ (d / 2 : ℝ≥0∞) := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
  exact_mod_cast (by omega : 2 ≤ d)

private lemma holderTriple_self_half (d : ℕ) :
    ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) where
  inv_add_inv_eq_inv := by
    rw [ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero),
      ENNReal.div_eq_inv_mul, ← two_mul, mul_comm (2 : ℝ≥0∞)]

section BilinearNSLp

/-- **Steady Navier–Stokes bilinear operator** `B(u, v) = ℙ (-Δ)⁻¹ div(u ⊗ v)` on
`L^d(ℝ^d; ℂ^d)` for `d ≥ 3`. -/
def bilinearNSLp (d : ℕ) (hd : 3 ≤ d)
    (u v : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d))) :
    Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d)) :=
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) :=
    holderTriple_self_half d
  lerayProjLp d d (one_lt_natCast hd) (ENNReal.natCast_ne_top d)
    (∑ j : Fin d, (toE d j).compLpL d volume
      (∑ i : Fin d, invLaplacianDerivLp d hd (EuclideanSpace.single i 1)
        ((ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
          ((projE d i).compLpL d volume u) ((projE d j).compLpL d volume v))))

theorem bilinearNSLp_def (d : ℕ) (hd : 3 ≤ d)
    (u v : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d))) :
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩;
    let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) :=
      ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
        one_mul]; exact_mod_cast (by omega : 2 ≤ d)⟩;
    let _ : ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) :=
      ⟨by rw [ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero),
        ENNReal.div_eq_inv_mul, ← two_mul, mul_comm (2 : ℝ≥0∞)]⟩;
    bilinearNSLp d hd u v =
      lerayProjLp d d (by exact_mod_cast (by omega : 1 < d)) (ENNReal.natCast_ne_top d)
        (∑ j : Fin d, (toSpanSingleton ℂ (EuclideanSpace.single j (1 : ℂ))).compLpL d volume
          (∑ i : Fin d, invLaplacianDerivLp d hd (EuclideanSpace.single i 1)
            ((ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
              ((EuclideanSpace.proj i : CVec d →L[ℂ] ℂ).compLpL d volume u)
              ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).compLpL d volume v)))) := (rfl)

/-- Left additivity of `bilinearNSLp`: `B(u₁ + u₂, v) = B(u₁, v) + B(u₂, v)`. -/
theorem bilinearNSLp_add_left (d : ℕ) (hd : 3 ≤ d)
    (u₁ u₂ v : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d))) :
    bilinearNSLp d hd (u₁ + u₂) v = bilinearNSLp d hd u₁ v + bilinearNSLp d hd u₂ v := by
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) :=
    holderTriple_self_half d
  simp only [bilinearNSLp, map_add, ContinuousLinearMap.holder_add_left, Finset.sum_add_distrib]

/-- Right additivity of `bilinearNSLp`: `B(u, v₁ + v₂) = B(u, v₁) + B(u, v₂)`. -/
theorem bilinearNSLp_add_right (d : ℕ) (hd : 3 ≤ d)
    (u v₁ v₂ : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d))) :
    bilinearNSLp d hd u (v₁ + v₂) = bilinearNSLp d hd u v₁ + bilinearNSLp d hd u v₂ := by
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) :=
    holderTriple_self_half d
  simp only [bilinearNSLp, map_add, ContinuousLinearMap.holder_add_right, Finset.sum_add_distrib]

/-- Left complex scalar homogeneity of `bilinearNSLp`: `B(c • u, v) = c • B(u, v)`. -/
theorem bilinearNSLp_smul_left (d : ℕ) (hd : 3 ≤ d) (c : ℂ)
    (u v : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d))) :
    bilinearNSLp d hd (c • u) v = c • bilinearNSLp d hd u v := by
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) :=
    holderTriple_self_half d
  simp only [bilinearNSLp, map_smul, ContinuousLinearMap.holder_smul_left, ← Finset.smul_sum]

/-- Right complex scalar homogeneity of `bilinearNSLp`: `B(u, c • v) = c • B(u, v)`. -/
theorem bilinearNSLp_smul_right (d : ℕ) (hd : 3 ≤ d) (c : ℂ)
    (u v : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d))) :
    bilinearNSLp d hd u (c • v) = c • bilinearNSLp d hd u v := by
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) :=
    holderTriple_self_half d
  simp only [bilinearNSLp, map_smul, ContinuousLinearMap.holder_smul_right, ← Finset.smul_sum]

@[simp]
theorem bilinearNSLp_zero_left (d : ℕ) (hd : 3 ≤ d)
    (v : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d))) :
    bilinearNSLp d hd 0 v = 0 := by
  simpa only [zero_smul] using bilinearNSLp_smul_left d hd 0 0 v

@[simp]
theorem bilinearNSLp_zero_right (d : ℕ) (hd : 3 ≤ d)
    (u : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d))) :
    bilinearNSLp d hd u 0 = 0 := by
  simpa only [zero_smul] using bilinearNSLp_smul_right d hd 0 u 0

/-- **Boundedness of `bilinearNSLp`:** `‖B(u, v)‖_{L^d} ≤ C ‖u‖_{L^d} ‖v‖_{L^d}`. -/
theorem exists_norm_bilinearNSLp_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d)),
      ‖bilinearNSLp d hd u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) :=
    holderTriple_self_half d
  obtain ⟨C_P, hC_P, hP⟩ :=
    exists_norm_lerayProjLp_le d d (one_lt_natCast hd) (ENNReal.natCast_ne_top d)
  obtain ⟨C_I, hC_I, hI⟩ := exists_norm_invLaplacianDerivLp_le d hd
  have hmul_norm : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun a ↦
      opNorm_le_bound _ (by positivity) fun b ↦ by simp [mul_comm]
  have htoE_norm (j : Fin d) : ‖toE d j‖ ≤ 1 := by
    rw [norm_toSpanSingleton, PiLp.norm_single, norm_one]
  have hprojE_norm (i : Fin d) : ‖projE d i‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun v ↦ by simpa using PiLp.norm_apply_le v i
  refine ⟨(C_P + 1) * (d : ℝ) ^ 2 * C_I, by positivity, fun u v ↦ ?_⟩
  have hcomp_proj (i : Fin d) (w : Lp (CVec d) (d : ℝ≥0∞) volume) :
      ‖(projE d i).compLpL d volume w‖ ≤ ‖w‖ :=
    (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_compLpL_le (p := (d : ℝ≥0∞)) (μ := (volume : Measure (Euc d))) (projE d i)).trans
        (hprojE_norm i)))
  have hterm (i j : Fin d) :
      ‖invLaplacianDerivLp d hd (EuclideanSpace.single i 1)
          ((ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
            ((projE d i).compLpL d volume u) ((projE d j).compLpL d volume v))‖ ≤
        C_I * ‖u‖ * ‖v‖ := by
    have hholder :
        ‖(ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
            ((projE d i).compLpL d volume u) ((projE d j).compLpL d volume v)‖ ≤ ‖u‖ * ‖v‖ :=
      (ContinuousLinearMap.norm_holder_apply_apply_le _ _ _).trans <| by
        calc ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖(projE d i).compLpL d volume u‖ *
              ‖(projE d j).compLpL d volume v‖
            ≤ 1 * ‖u‖ * ‖v‖ := by gcongr <;> exact hcomp_proj _ _
          _ = ‖u‖ * ‖v‖ := by rw [one_mul]
    calc ‖invLaplacianDerivLp d hd (EuclideanSpace.single i 1) _‖
        ≤ C_I * ‖EuclideanSpace.single i (1 : ℝ)‖ *
            ‖(ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
              ((projE d i).compLpL d volume u) ((projE d j).compLpL d volume v)‖ := hI _ _
      _ ≤ C_I * 1 * (‖u‖ * ‖v‖) := by rw [PiLp.norm_single, norm_one]; gcongr
      _ = C_I * ‖u‖ * ‖v‖ := by ring
  refine (hP _).trans ?_
  have hsum_le :
      ‖∑ j : Fin d, (toE d j).compLpL d volume
          (∑ i : Fin d, invLaplacianDerivLp d hd (EuclideanSpace.single i 1)
            ((ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
              ((projE d i).compLpL d volume u) ((projE d j).compLpL d volume v)))‖ ≤
        (d : ℝ) ^ 2 * (C_I * ‖u‖ * ‖v‖) := by
    have hj_le (j : Fin d) :
        ‖(toE d j).compLpL d volume
            (∑ i : Fin d, invLaplacianDerivLp d hd (EuclideanSpace.single i 1)
              ((ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
                ((projE d i).compLpL d volume u) ((projE d j).compLpL d volume v)))‖ ≤
          (d : ℝ) * (C_I * ‖u‖ * ‖v‖) :=
      ((le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((norm_compLpL_le (p := (d : ℝ≥0∞)) (μ := (volume : Measure (Euc d))) (toE d j)).trans
          (htoE_norm j)))).trans ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hterm i j).trans (by simp)))
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hj_le j).trans
      (by simp [sq, mul_assoc]))
  calc C_P * ‖∑ j : Fin d, (toE d j).compLpL d volume _‖
      ≤ (C_P + 1) * ((d : ℝ) ^ 2 * (C_I * ‖u‖ * ‖v‖)) := by gcongr; linarith
    _ = (C_P + 1) * (d : ℝ) ^ 2 * C_I * ‖u‖ * ‖v‖ := by ring

/-- Continuous bilinear map packaging `bilinearNSLp` on `L^d(ℝ^d; ℂ^d)`. -/
def bilinearNSLpCLM (d : ℕ) (hd : 3 ≤ d) :
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩;
    Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d)) →L[ℂ]
      Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d)) →L[ℂ]
      Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d)) :=
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (bilinearNSLp d hd)
      (bilinearNSLp_add_left d hd) (bilinearNSLp_smul_left d hd)
      (bilinearNSLp_add_right d hd) (bilinearNSLp_smul_right d hd))
    (exists_norm_bilinearNSLp_le d hd).choose
    (exists_norm_bilinearNSLp_le d hd).choose_spec.2

@[simp]
theorem bilinearNSLpCLM_apply_apply (d : ℕ) (hd : 3 ≤ d)
    (u v : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d))) :
    bilinearNSLpCLM d hd u v = bilinearNSLp d hd u v := by
  rw [bilinearNSLpCLM]; rfl

/-- **Divergence-freeness of `bilinearNSLp`:** `div B(u, v) = 0` in `𝓢'(Euc d, ℂ)`. -/
theorem distDiv_bilinearNSLp (d : ℕ) (hd : 3 ≤ d)
    (u v : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d))) :
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩;
    distDiv d ((bilinearNSLp d hd u v : Lp (CVec d) (d : ℝ≥0∞) volume) : 𝓢'(Euc d, CVec d)) =
      0 := by
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) := holderTriple_self_half d
  have hd0 : 0 < d := by omega
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let φ : ContDiffBump (0 : Euc d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  set w : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d)) :=
    ∑ j : Fin d, (toE d j).compLpL d volume
      (∑ i : Fin d, invLaplacianDerivLp d hd (EuclideanSpace.single i 1)
        ((ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
          ((projE d i).compLpL d volume u) ((projE d j).compLpL d volume v)))
  change distDiv d ((lerayProjLp d d (one_lt_natCast hd) (ENNReal.natCast_ne_top d) w :
      Lp (CVec d) (d : ℝ≥0∞) volume) : 𝓢'(Euc d, CVec d)) = 0
  rw [lerayProjLp_eq_homLerayProj hd0 φ d (one_lt_natCast hd) (ENNReal.natCast_ne_top d) w]
  exact homLerayProj_div_eq_zero d φ (Or.inl (div_pos (Nat.cast_pos.2 hd0)
    (ENNReal.toReal_pos (by positivity) (ENNReal.natCast_ne_top d))))
    ((exists_memHomBesov_zero_top_of_lp (E := Euc d) (F := CVec d) φ).choose_spec.2 w).1

/-- **Littlewood–Paley block formula for `bilinearNSLp`:**
`\dot{Δ}_m B(u, v) = homLerayProjPiece d φ m ((-Δ)⁻¹ div(u ⊗ v))`. -/
theorem homLittlewoodPaleyBlock_bilinearNSLp (d : ℕ) (hd : 3 ≤ d)
    (φ : ContDiffBump (0 : Euc d)) (m : ℤ)
    (u v : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d))) :
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩;
    let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) :=
      ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
        one_mul]; exact_mod_cast (by omega : 2 ≤ d)⟩;
    let _ : ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) :=
      ⟨by rw [ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero),
        ENNReal.div_eq_inv_mul, ← two_mul, mul_comm (2 : ℝ≥0∞)]⟩;
    homLittlewoodPaleyBlock (CVec d) φ m
        ((bilinearNSLp d hd u v : Lp (CVec d) (d : ℝ≥0∞) volume) : 𝓢'(Euc d, CVec d)) =
      homLerayProjPiece d φ m
        (∑ j : Fin d,
          PointwiseConvergenceCLM.postcomp 𝓢(Euc d, ℂ)
            (toSpanSingleton ℂ (EuclideanSpace.single j (1 : ℂ)))
            (∑ i : Fin d,
              ((invLaplacianDerivLp d hd (EuclideanSpace.single i (1 : ℝ))
                ((ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
                  ((EuclideanSpace.proj i : CVec d →L[ℂ] ℂ).compLpL d volume u)
                  ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).compLpL d volume v)) :
                Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ)))) := by
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) := holderTriple_self_half d
  have hd0 : 0 < d := by omega
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set w : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d)) :=
    ∑ j : Fin d, (toE d j).compLpL d volume
      (∑ i : Fin d, invLaplacianDerivLp d hd (EuclideanSpace.single i 1)
        ((ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
          ((projE d i).compLpL d volume u) ((projE d j).compLpL d volume v)))
  have hw_dist : (w : 𝓢'(Euc d, CVec d)) =
      ∑ j : Fin d, PointwiseConvergenceCLM.postcomp 𝓢(Euc d, ℂ) (toE d j)
        (∑ i : Fin d, ((invLaplacianDerivLp d hd (EuclideanSpace.single i (1 : ℝ))
          ((ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
            ((projE d i).compLpL d volume u) ((projE d j).compLpL d volume v)) :
          Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ))) := by
    rw [Lp.toTemperedDistribution_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ContinuousLinearMap.ext fun ψ ↦ ?_
    erw [Lp.toTemperedDistribution_compLp_apply]
    rw [PointwiseConvergenceCLM.postcomp_apply, Lp.toTemperedDistribution_sum]; rfl
  change homLittlewoodPaleyBlock (CVec d) φ m
      ((lerayProjLp d d (one_lt_natCast hd) (ENNReal.natCast_ne_top d) w :
        Lp (CVec d) (d : ℝ≥0∞) volume) : 𝓢'(Euc d, CVec d)) = _
  rw [lerayProjLp_eq_homLerayProj hd0 φ d (one_lt_natCast hd) (ENNReal.natCast_ne_top d) w,
    homLittlewoodPaleyBlock_homLerayProj d φ (Or.inl (div_pos (Nat.cast_pos.2 hd0)
      (ENNReal.toReal_pos (by positivity) (ENNReal.natCast_ne_top d))))
      ((exists_memHomBesov_zero_top_of_lp (E := Euc d) (F := CVec d) φ).choose_spec.2 w).1 m,
    hw_dist]

private lemma projE_compLpL_postcomp_toE {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (i k : Fin d) (g : 𝓢(Euc d, ℂ)) :
    (projE d i).compLpL p volume ((g.postcompCLM (toE d k)).toLp p volume) =
      if i = k then g.toLp p volume else 0 := by
  apply Lp.ext
  by_cases hik : i = k
  · simp only [hik, ite_true]
    filter_upwards [(projE d k).coeFn_compLpL ((g.postcompCLM (toE d k)).toLp p volume),
      (g.postcompCLM (toE d k)).coeFn_toLp p volume, g.coeFn_toLp p volume] with x h1 h2 h3
    rw [h1, h2, h3]; simp [projE, toE]
  · simp only [hik, ite_false]
    filter_upwards [(projE d i).coeFn_compLpL ((g.postcompCLM (toE d k)).toLp p volume),
      (g.postcompCLM (toE d k)).coeFn_toLp p volume,
      Lp.coeFn_zero ℂ p (volume : Measure (Euc d))] with x h1 h2 h3
    rw [h1, h2, h3]; simp [projE, toE, hik]

private lemma lineDerivOp_laplacian_schwartz {d : ℕ} (v : Euc d) (η : 𝓢(Euc d, ℂ)) :
    ∂_{v} (Δ η) = Δ (∂_{v} η) := by
  rw [← FourierTransform.fourierInv_fourier_eq (E := 𝓢(Euc d, ℂ)) (F := 𝓢(Euc d, ℂ)) (∂_{v} (Δ η)),
    ← FourierTransform.fourierInv_fourier_eq (E := 𝓢(Euc d, ℂ)) (F := 𝓢(Euc d, ℂ)) (Δ (∂_{v} η))]
  congr 1; ext ξ
  rw [SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourier_laplacian_apply,
    SchwartzMap.fourier_laplacian_apply, SchwartzMap.fourier_lineDerivOp_apply]
  simp [smul_eq_mul]; ring

/-- Non-vacuity positive witness for `bilinearNSLp` in dimension `d ≥ 3`:
there exist `u, v ∈ L^d(ℝ^d; ℂ^d)` such that `bilinearNSLp d hd u v ≠ 0`. -/
theorem exists_bilinearNSLp_pos (d : ℕ) (hd : 3 ≤ d) :
    ∃ u v : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d)),
      bilinearNSLp d hd u v ≠ 0 := by
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : ENNReal.HolderTriple (d : ℝ≥0∞) (d : ℝ≥0∞) (d / 2 : ℝ≥0∞) := holderTriple_self_half d
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : Euc d := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : Euc d := EuclideanSpace.single i₁ (1 : ℝ)
  let g₁ : 𝓢(Euc d, ℂ) := SchwartzMap.gaussian (V := Euc d) (b := 1) one_pos
  let g₂ : 𝓢(Euc d, ℂ) := SchwartzMap.gaussian (V := Euc d) (b := 2) (by norm_num)
  let u := (g₁.postcompCLM (toE d i₀)).toLp (d : ℝ≥0∞) volume
  let v := (g₁.postcompCLM (toE d i₁)).toLp (d : ℝ≥0∞) volume
  have hmul_g : (ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
      (g₁.toLp (d : ℝ≥0∞) volume) (g₁.toLp (d : ℝ≥0∞) volume) = g₂.toLp (d / 2 : ℝ≥0∞) volume := by
    have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (d / 2 : ℝ≥0∞))
      (g₁.toLp (d : ℝ≥0∞) volume) (g₁.toLp (d : ℝ≥0∞) volume)
    apply Lp.ext
    filter_upwards [h1, g₁.coeFn_toLp (d : ℝ≥0∞) volume,
      g₂.coeFn_toLp (d / 2 : ℝ≥0∞) volume] with x hx1 hx2 hx3
    rw [hx1, ContinuousLinearMap.mul_apply', hx2, hx3]
    simp only [g₁, g₂, SchwartzMap.gaussian_apply, ← Complex.exp_add]; congr 1; ring
  have h0L (b : Lp ℂ (d : ℝ≥0∞) (volume : Measure (Euc d))) :
      (ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
        (0 : Lp ℂ (d : ℝ≥0∞) (volume : Measure (Euc d))) b = 0 := by
    simpa only [zero_smul] using (ContinuousLinearMap.mul ℂ ℂ).holder_smul_left
      (r := (d / 2 : ℝ≥0∞)) 0 (0 : Lp ℂ (d : ℝ≥0∞) (volume : Measure (Euc d))) b
  have h0R (a : Lp ℂ (d : ℝ≥0∞) (volume : Measure (Euc d))) :
      (ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞) a
        (0 : Lp ℂ (d : ℝ≥0∞) (volume : Measure (Euc d))) = 0 := by
    simpa only [zero_smul] using (ContinuousLinearMap.mul ℂ ℂ).holder_smul_right
      (r := (d / 2 : ℝ≥0∞)) 0 a (0 : Lp ℂ (d : ℝ≥0∞) (volume : Measure (Euc d)))
  set w₁ := invLaplacianDerivLp d hd e₀ (g₂.toLp (d / 2 : ℝ≥0∞) volume)
  set w := (toE d i₁).compLpL d volume w₁
  have hB_eq : bilinearNSLp d hd u v =
      lerayProjLp d d (one_lt_natCast hd) (ENNReal.natCast_ne_top d) w := by
    rw [bilinearNSLp]; congr 1
    have hinner (j : Fin d) :
        (∑ i : Fin d, invLaplacianDerivLp d hd (EuclideanSpace.single i 1)
          ((ContinuousLinearMap.mul ℂ ℂ).holder (d / 2 : ℝ≥0∞)
            ((projE d i).compLpL d volume u) ((projE d j).compLpL d volume v))) =
          if j = i₁ then w₁ else 0 := by
      dsimp only [u, v]
      simp_rw [projE_compLpL_postcomp_toE]
      by_cases hj : j = i₁
      · simp only [hj, ite_true]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi, h0L, map_zero])
          (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
        simp [hmul_g, w₁, e₀]
      · simp only [hj, ite_false]
        exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp [h0L, h0R, map_zero]
    simp_rw [hinner]; rw [Finset.sum_eq_single i₁ (fun j _ hj ↦ by simp [hj, map_zero])
      (fun hj ↦ absurd (Finset.mem_univ i₁) hj)]; simp [w]
  let h : 𝓢(Euc d, ℂ) := Δ g₁
  let ψ_div : 𝓢(Euc d, CVec d) :=
    (∂_{e₁} h).postcompCLM (toE d i₀) - (∂_{e₀} h).postcompCLM (toE d i₁)
  have hd_real (vdir : Euc d) (x : Euc d) : star (∂_{vdir} h x) = ∂_{vdir} h x := by
    have hg1c : g₁.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) = g₁ := by
      ext y; simp [g₁, ← Complex.exp_conj]
    exact congrArg (fun f : 𝓢(Euc d, ℂ) ↦ f x) (by
      rw [← TauCeti.lineDerivOp_postcompCLM, ← TauCeti.laplacian_postcompCLM, hg1c] :
      (∂_{vdir} h).postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) = ∂_{vdir} h)
  have hL2_fix : lerayProjL2 d (ψ_div.toLp 2 volume) = ψ_div.toLp 2 volume := by
    apply (Lp.fourierTransformₗᵢ (Euc d) (CVec d)).injective; apply Lp.ext
    filter_upwards [fourier_lerayProjL2_apply_ae d (ψ_div.toLp 2 volume),
      (SchwartzMap.toLp_fourier_eq (E := Euc d) (F := CVec d) ψ_div).symm ▸
        (𝓕 ψ_div).coeFn_toLp 2 volume] with ξ hL hF
    have hpost (k : Fin d) (η : 𝓢(Euc d, ℂ)) :
        (𝓕 (η.postcompCLM (toE d k)) : 𝓢(Euc d, CVec d)) ξ = toE d k (𝓕 η ξ) := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
      have hint_e : Integrable (fun v : Euc d ↦ Real.fourierChar (-⟪v, ξ⟫) • η v) volume :=
        η.integrable.norm.mono'
          ((Real.continuous_fourierChar.comp
            (continuous_id.inner continuous_const).neg).smul
            η.continuous).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by simp [Circle.norm_smul])
      have hcomm := (toE d k).integral_comp_comm hint_e
      rw [show (fun v : Euc d ↦
          Real.fourierChar (-⟪v, ξ⟫) • (η.postcompCLM (toE d k)) v) =
          fun v : Euc d ↦ toE d k (Real.fourierChar (-⟪v, ξ⟫) • η v) from
        funext fun v ↦ by simp [SchwartzMap.postcompCLM_apply], hcomm]
    have hψF (k : Fin d) : (𝓕 ψ_div ξ) k =
        (if k = i₀ then (2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) * 𝓕 h ξ else 0) -
          (if k = i₁ then (2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) * 𝓕 h ξ else 0) := by
      have hsub : 𝓕 ψ_div ξ =
          (𝓕 ((∂_{e₁} h).postcompCLM (toE d i₀)) : 𝓢(Euc d, CVec d)) ξ -
            (𝓕 ((∂_{e₀} h).postcompCLM (toE d i₁)) : 𝓢(Euc d, CVec d)) ξ := by
        change (SchwartzMap.fourierTransformCLM ℂ ψ_div) ξ = _; rw [map_sub]; rfl
      rw [hsub, PiLp.sub_apply, hpost, hpost, SchwartzMap.fourier_lineDerivOp_apply,
        SchwartzMap.fourier_lineDerivOp_apply, EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_single_right]; simp [toE, smul_eq_mul, mul_assoc]
    have hdiv0 : ∑ k : Fin d, (ξ k : ℂ) * (𝓕 ψ_div ξ) k = 0 := by
      simp_rw [hψF, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq' Finset.univ i₀, Finset.sum_ite_eq' Finset.univ i₁,
        Finset.mem_univ, ite_true]; ring
    ext j
    change (𝓕 (lerayProjL2 d (ψ_div.toLp 2 volume)) ξ) j = (𝓕 (ψ_div.toLp 2 volume) ξ) j
    rw [hL j]; simp_rw [hF, lerayMatrixSymbol_eq_ofReal, Complex.ofReal_sub,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, sub_mul, Finset.sum_sub_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq Finset.univ j, Finset.mem_univ, ite_true]
    have hrest :
        ∑ k : Fin d, ((ξ j : ℂ) * (ξ k : ℂ) / ((‖ξ‖ : ℂ) ^ 2)) * (𝓕 ψ_div ξ) k = 0 := by
      simp_rw [show ∀ k, ((ξ j : ℂ) * (ξ k : ℂ) / ((‖ξ‖ : ℂ) ^ 2)) * (𝓕 ψ_div ξ) k =
          ((ξ j : ℂ) / ((‖ξ‖ : ℂ) ^ 2)) * ((ξ k : ℂ) * (𝓕 ψ_div ξ) k) from
        fun _ ↦ by ring, ← Finset.mul_sum, hdiv0, mul_zero]
    rw [hrest, sub_zero]
  let F : Lp (CVec d) (d : ℝ≥0∞) (volume : Measure (Euc d)) →L[ℂ] ℂ :=
    ((projE d i₀).comp
        (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) (CVec d) (∂_{e₁} h)) -
      (projE d i₁).comp
        (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) (CVec d) (∂_{e₀} h))).comp
      (Lp.toTemperedDistributionCLM (CVec d) volume d)
  have hF_eval (z : Lp (CVec d) (d : ℝ≥0∞) volume) :
      F z = projE d i₀ ((z : 𝓢'(Euc d, CVec d)) (∂_{e₁} h)) -
        projE d i₁ ((z : 𝓢'(Euc d, CVec d)) (∂_{e₀} h)) := rfl
  have hF_ae (z : Lp (CVec d) (d : ℝ≥0∞) volume) (z2 : Lp (CVec d) 2 volume)
      (hz : (z : Euc d → CVec d) =ᵐ[volume] z2) :
      F z = inner ℂ (ψ_div.toLp 2 volume) z2 := by
    have hint (η : 𝓢(Euc d, ℂ)) : Integrable (fun x : Euc d ↦ η x • z2 x) volume :=
      memLp_one_iff_integrable.1 <| (η.memLp 2 volume).smul (Lp.memLp z2)
    have hcoord (k : Fin d) (η : 𝓢(Euc d, ℂ)) :
        projE d k ((z : 𝓢'(Euc d, CVec d)) η) = ∫ x : Euc d, η x * z2 x k := by
      have hz_int : (z : 𝓢'(Euc d, CVec d)) η = ∫ x : Euc d, η x • z2 x := by
        rw [Lp.toTemperedDistribution_apply]
        exact integral_congr_ae (hz.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hz_int, ← (projE d k).integral_comp_comm (hint η)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [projE, smul_eq_mul])
    have hi_coord (k : Fin d) (η : 𝓢(Euc d, ℂ)) :
        Integrable (fun x : Euc d ↦ η x * z2 x k) volume :=
      ((projE d k).integrable_comp (hint η)).congr
        (Eventually.of_forall fun x ↦ by simp [projE, smul_eq_mul])
    rw [hF_eval z, hcoord i₀, hcoord i₁,
      ← integral_sub (hi_coord i₀ (∂_{e₁} h)) (hi_coord i₁ (∂_{e₀} h)), L2.inner_def]
    refine integral_congr_ae ((ψ_div.coeFn_toLp 2 volume).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, PiLp.inner_apply]; simp only [ψ_div, sub_apply, PiLp.sub_apply,
      SchwartzMap.postcompCLM_apply, toE, toSpanSingleton_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ i₁⟩),
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_erase] at hk; simp [hk.1, hk.2.1]]
    simp only [ite_true, hi01, hi01.symm, ite_false, RCLike.inner_apply, add_zero,
      mul_one, mul_zero, sub_zero, zero_sub, map_neg]
    rw [← RCLike.star_def, hd_real, hd_real]; ring
  have hF_proj_w :
      F (lerayProjLp d d (one_lt_natCast hd) (ENNReal.natCast_ne_top d) w) = F w :=
    (SchwartzMap.denseRange_toLpCLM (E := Euc d) (F := CVec d)
        (ENNReal.natCast_ne_top d)).induction_on w
      (isClosed_eq (F.continuous.comp (lerayProjLp d d _ _).continuous) F.continuous)
      fun φ ↦ by
      rw [SchwartzMap.toLpCLM_apply, hF_ae _ (lerayProjL2 d (φ.toLp 2 volume))
          (lerayProjLp_toLp_ae_eq d d (one_lt_natCast hd) (ENNReal.natCast_ne_top d) φ),
        ← ContinuousLinearMap.adjoint_inner_left, adjoint_lerayProjL2, hL2_fix]
      exact (hF_ae _ (φ.toLp 2 volume)
        ((φ.coeFn_toLp (d : ℝ≥0∞) volume).trans (φ.coeFn_toLp 2 volume).symm)).symm
  have hFw_eval : F w = ∫ x : Euc d, ∂_{e₀} g₁ x * ∂_{e₀} g₂ x := by
    have hFw : F w = -((w₁ : 𝓢'(Euc d, ℂ)) (∂_{e₀} h)) := by
      have hcomp (η : 𝓢(Euc d, ℂ)) :
          (w : 𝓢'(Euc d, CVec d)) η = toE d i₁ ((w₁ : 𝓢'(Euc d, ℂ)) η) :=
        Lp.toTemperedDistribution_compLp_apply (toE d i₁) w₁ η
      rw [hF_eval w, hcomp, hcomp]
      simp [projE, toE, hi01]
    have hstep1 : -((w₁ : 𝓢'(Euc d, ℂ)) (Δ (∂_{e₀} g₁))) =
        (-Δ (w₁ : 𝓢'(Euc d, ℂ))) (∂_{e₀} g₁) := by
      rw [neg_apply, TemperedDistribution.laplacian_apply_apply]
    have hstep2 : (∂_{e₀} ((g₂.toLp (d / 2 : ℝ≥0∞) volume :
          Lp ℂ (d / 2 : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ))) (∂_{e₀} g₁) =
        -∫ x : Euc d, fderiv ℝ ((∂_{e₀} g₁ : 𝓢(Euc d, ℂ)) : Euc d → ℂ) x e₀ * g₂ x := by
      rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, Lp.toTemperedDistribution_apply]
      congr 1
      refine integral_congr_ae ((g₂.coeFn_toLp (d / 2 : ℝ≥0∞) volume).mono fun x hx ↦ ?_)
      dsimp only; rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
    rw [hFw, show h = Δ g₁ from rfl, lineDerivOp_laplacian_schwartz e₀ g₁, hstep1,
      neg_laplacian_invLaplacianDerivLp d hd e₀ (g₂.toLp (d / 2 : ℝ≥0∞) volume), hstep2]
    have hm1 : Integrable (fun x : Euc d ↦
        fderiv ℝ ((∂_{e₀} g₁ : 𝓢(Euc d, ℂ)) : Euc d → ℂ) x e₀ * g₂ x) volume :=
      (memLp_one_iff_integrable.1
          (((∂_{e₀} (∂_{e₀} g₁)).memLp 2 volume).mul (g₂.memLp 2 volume))).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.mul_apply]; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv])
    have hm2 :
        Integrable (fun x : Euc d ↦ ∂_{e₀} g₁ x * fderiv ℝ (g₂ : Euc d → ℂ) x e₀) volume :=
      (memLp_one_iff_integrable.1
          (((∂_{e₀} g₁).memLp 2 volume).mul ((∂_{e₀} g₂).memLp 2 volume))).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.mul_apply]; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv (f := g₂)])
    have hm3 : Integrable (fun x : Euc d ↦ ∂_{e₀} g₁ x * g₂ x) volume :=
      memLp_one_iff_integrable.1 (((∂_{e₀} g₁).memLp 2 volume).mul (g₂.memLp 2 volume))
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hm1 hm2 hm3
      (fun _ _ ↦ (∂_{e₀} g₁).differentiableAt) (fun _ _ ↦ g₂.differentiableAt)
    rw [← hibp]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
        SchwartzMap.lineDerivOp_apply_eq_fderiv])
  have hderiv_gauss (b : ℝ) (hb : 0 < b) (x : Euc d) :
      ∂_{e₀} (SchwartzMap.gaussian (V := Euc d) (b := (b : ℂ)) (by simpa using hb)) x =
        ((-2 * b * x i₀ : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * ((‖x‖ : ℂ) ^ 2)) := by
    have hd_sq : HasFDerivAt (fun y : Euc d ↦ ((‖y‖ ^ 2 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (2 • innerSL ℝ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hfd := congrArg (fun L : Euc d →L[ℝ] ℂ ↦ L e₀)
      ((hd_sq.const_mul (-(b : ℂ))).cexp).fderiv
    have hfun : (fun y : Euc d ↦ Complex.exp (-(b : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        fun y : Euc d ↦ Complex.exp (-(b : ℂ) * ((‖y‖ : ℂ) ^ 2)) := by
      funext y; push_cast; rfl
    rw [hfun] at hfd
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.coe_gaussian]
    simpa [e₀, smul_eq_mul, EuclideanSpace.inner_single_right, mul_comm, mul_assoc] using hfd
  have hprod_eq (x : Euc d) : ∂_{e₀} g₁ x * ∂_{e₀} g₂ x =
      ((8 * (x i₀) ^ 2 * Real.exp (-3 * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    have h1 := hderiv_gauss 1 one_pos x; have h2 := hderiv_gauss 2 (by norm_num) x
    simp only [Complex.ofReal_one] at h1; simp only [Complex.ofReal_ofNat] at h2
    change ∂_{e₀} (SchwartzMap.gaussian (V := Euc d) (b := (1 : ℝ)) one_pos) x *
      ∂_{e₀} (SchwartzMap.gaussian (V := Euc d) (b := (2 : ℝ)) (by norm_num)) x = _
    rw [h1, h2, mul_mul_mul_comm, ← Complex.exp_add]
    rw [show -(1 : ℂ) * ((‖x‖ : ℂ) ^ 2) + -(2 : ℂ) * ((‖x‖ : ℂ) ^ 2) =
        ((-3 * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    push_cast; ring
  let φ_pos : Euc d → ℝ := fun x ↦ 8 * (x i₀) ^ 2 * Real.exp (-3 * ‖x‖ ^ 2)
  have hφ_int : Integrable φ_pos volume := by
    rw [show φ_pos = fun x ↦ (∂_{e₀} g₁ x * ∂_{e₀} g₂ x).re from
      funext fun x ↦ by rw [hprod_eq x, Complex.ofReal_re]]
    exact Complex.reCLM.integrable_comp (memLp_one_iff_integrable.1
      (((∂_{e₀} g₁).memLp 2 volume).mul ((∂_{e₀} g₂).memLp 2 volume)))
  have hpos : 0 < ∫ x : Euc d, φ_pos x :=
    (integral_pos_iff_support_of_nonneg (fun x ↦ by dsimp only [φ_pos]; positivity) hφ_int).2
      ((isOpen_ne.preimage (by dsimp only [φ_pos]; fun_prop : Continuous φ_pos)).measure_pos
        volume ⟨e₀, by simp only [φ_pos, e₀, Set.mem_preimage, Set.mem_ofPred_eq,
          PiLp.single_apply, ite_true]; positivity⟩)
  refine ⟨u, v, fun hzero ↦ ?_⟩
  have hF0 : F w = 0 := by rw [← hF_proj_w, ← hB_eq, hzero, map_zero]
  have hF_re : (F w).re = ∫ x : Euc d, φ_pos x := by
    rw [hFw_eval]
    have heq : (∫ x : Euc d, ∂_{e₀} g₁ x * ∂_{e₀} g₂ x) =
        ((∫ x : Euc d, φ_pos x : ℝ) : ℂ) := by
      rw [show (fun x : Euc d ↦ ∂_{e₀} g₁ x * ∂_{e₀} g₂ x) =
          fun x : Euc d ↦ (φ_pos x : ℂ) from funext hprod_eq]
      exact integral_ofReal
    rw [heq, Complex.ofReal_re]
  exact hpos.ne' (by rw [← hF_re, hF0, Complex.zero_re])

end BilinearNSLp

end TauCeti.PDE
