/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CylinderSpectrum.UnitDisk

import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.PDE.DirichletSpectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# `L²`-Completeness of Planar Fourier–Bessel Modes on the Unit Disk

Combines the orthonormal Hilbert basis of Dirichlet Laplacian eigenfunctions on
`TauCeti.PDE.openUnitDisk` with the real-analytic angular Bessel decomposition from
`PaperLib.Analysis.PDE.CylinderSpectrum.UnitDisk` to prove $L^2$-completeness of the planar
Fourier–Bessel modes $\{u_{k, j_{k, m}}^{\cos}, u_{k, j_{k, m}}^{\sin} \mid k \in \mathbb{N},\,
m \ge 1\}$.

## Main declarations

* `CylinderSpectrum.eq_zero_of_forall_setIntegral_unitDiskBesselMode_eq_zero`: any $f \in L^2(D_1)$
  orthogonal to all cosine and sine planar Fourier–Bessel modes vanishes in $L^2(D_1)$.
-/

@[expose] public section

noncomputable section

namespace CylinderSpectrum

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set
  TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Real Topology

/-! ### Angular Harmonic Pieces and Uniform Fourier Convergence on Circles -/

section UnitDiskCompleteness

private def diskHarmonicPiece (s : ℝ) (α β : ℕ → ℝ) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if k = 0 then (α 0 / (2 * π)) * Real.unitDiskBesselCosMode 0 s p
  else (α k / π) * Real.unitDiskBesselCosMode k s p +
    (β k / π) * Real.unitDiskBesselSinMode k s p

private lemma diskHarmonicPiece_polar (s : ℝ) (α β : ℕ → ℝ) (k : ℕ) (r θ : ℝ) :
    diskHarmonicPiece s α β k !₂[r * Real.cos θ, r * Real.sin θ] =
      if k = 0 then (α 0 / (2 * π)) * Real.besselJ (0 : ℝ) (s * r)
      else (α k / π) * (Real.besselJ (k : ℝ) (s * r) * Real.cos ((k : ℝ) * θ)) +
        (β k / π) * (Real.besselJ (k : ℝ) (s * r) * Real.sin ((k : ℝ) * θ)) := by
  dsimp only [diskHarmonicPiece]
  split_ifs with hk
  · subst hk
    rw [Real.unitDiskBesselCosMode_polar]
    simp
  · rw [Real.unitDiskBesselCosMode_polar, Real.unitDiskBesselSinMode_polar]

private lemma integral_cos_mul_zero_two_pi {c : ℝ} (hc : c ≠ 0)
    (hsin : Real.sin (c * (2 * π)) = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos (c * θ) = 0 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x : ℝ ↦ Real.sin (c * x) / c) (Real.cos (c * θ)) θ := by
    intro θ _
    have h1 := (Real.hasDerivAt_sin (c * θ)).comp θ ((hasDerivAt_id θ).const_mul c)
    simpa [mul_comm c, hc] using h1.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp [hsin]

private lemma sin_int_mul_two_pi_eq_zero (k : ℤ) : Real.sin ((k : ℝ) * (2 * π)) = 0 := by
  have hsq : Real.sin ((k : ℝ) * (2 * π)) ^ 2 = 0 := by
    have h1 := Real.sin_sq_add_cos_sq ((k : ℝ) * (2 * π))
    rw [Real.cos_int_mul_two_pi] at h1
    linarith
  exact sq_eq_zero_iff.mp hsq

private lemma integral_sin_mul_zero_two_pi {c : ℝ} (hc : c ≠ 0)
    (hcos : Real.cos (c * (2 * π)) = 1) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.sin (c * θ) = 0 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x : ℝ ↦ -(Real.cos (c * x) / c)) (Real.sin (c * θ)) θ := by
    intro θ _
    have h1 := ((Real.hasDerivAt_cos (c * θ)).comp θ ((hasDerivAt_id θ).const_mul c)).div_const c
    exact h1.neg.congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp [hcos]

private lemma diskHarmonicPiece_orth_circle (s : ℝ) (α β : ℕ → ℝ) {k l : ℕ} (hkl : k ≠ l)
    (r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π),
      diskHarmonicPiece s α β k !₂[r * Real.cos θ, r * Real.sin θ] *
        diskHarmonicPiece s α β l !₂[r * Real.cos θ, r * Real.sin θ] = 0 := by
  simp_rw [diskHarmonicPiece_polar]
  have hcos_zero {m : ℕ} (hm : m ≠ 0) :
      ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * θ) = 0 :=
    integral_cos_mul_zero_two_pi (Nat.cast_ne_zero.mpr hm) (by
      simpa using sin_int_mul_two_pi_eq_zero (m : ℤ))
  have hsin_zero {m : ℕ} (hm : m ≠ 0) :
      ∫ θ in (0 : ℝ)..(2 * π), Real.sin ((m : ℝ) * θ) = 0 :=
    integral_sin_mul_zero_two_pi (Nat.cast_ne_zero.mpr hm) (Real.cos_nat_mul_two_pi m)
  have hcos_cos {m n : ℕ} (hmn : m ≠ n) :
      ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) = 0 := by
    have h1 : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
        (Real.cos (((m : ℝ) + n) * θ) + Real.cos (((m : ℝ) - n) * θ)) / 2 := fun θ ↦ by
      rw [Real.cos_add_cos (((m : ℝ) + n) * θ) (((m : ℝ) - n) * θ)]
      have harg1 : (((m : ℝ) + n) * θ + ((m : ℝ) - n) * θ) / 2 = (m : ℝ) * θ := by ring
      have harg2 : (((m : ℝ) + n) * θ - ((m : ℝ) - n) * θ) / 2 = (n : ℝ) * θ := by ring
      rw [harg1, harg2]
      ring
    rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ), intervalIntegral.integral_div,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Real.cos (((m : ℝ) + n) * θ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Real.cos (((m : ℝ) - n) * θ)).intervalIntegrable _ _)]
    have hadd_ne : ((m : ℝ) + n) ≠ 0 := by
      have : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hn : 0 < n := Nat.pos_of_ne_zero (Ne.symm hmn)
          positivity
        · positivity
      exact this.ne'
    have hsub_ne : ((m : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
    have ha_sin : Real.sin (((m : ℝ) + n) * (2 * π)) = 0 := by
      have : ((m : ℝ) + n) * (2 * π) = (((m + n : ℕ) : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      rw [this, sin_int_mul_two_pi_eq_zero]
    have hb_sin : Real.sin (((m : ℝ) - n) * (2 * π)) = 0 := by
      have : ((m : ℝ) - n) * (2 * π) = (((m : ℤ) - n : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      rw [this, sin_int_mul_two_pi_eq_zero]
    rw [integral_cos_mul_zero_two_pi hadd_ne ha_sin,
      integral_cos_mul_zero_two_pi hsub_ne hb_sin]
    norm_num
  have hsin_sin {m n : ℕ} (hmn : m ≠ n) :
      ∫ θ in (0 : ℝ)..(2 * π), Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) = 0 := by
    have h1 : ∀ θ : ℝ, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
        (Real.cos (((m : ℝ) - n) * θ) - Real.cos (((m : ℝ) + n) * θ)) / 2 := fun θ ↦ by
      rw [Real.cos_sub_cos (((m : ℝ) - n) * θ) (((m : ℝ) + n) * θ)]
      have harg1 : (((m : ℝ) - n) * θ + ((m : ℝ) + n) * θ) / 2 = (m : ℝ) * θ := by ring
      have harg2 : (((m : ℝ) - n) * θ - ((m : ℝ) + n) * θ) / 2 = -((n : ℝ) * θ) := by ring
      rw [harg1, harg2, Real.sin_neg]
      ring
    rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ), intervalIntegral.integral_div,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Real.cos (((m : ℝ) - n) * θ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Real.cos (((m : ℝ) + n) * θ)).intervalIntegrable _ _)]
    have hadd_ne : ((m : ℝ) + n) ≠ 0 := by
      have : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hn : 0 < n := Nat.pos_of_ne_zero (Ne.symm hmn)
          positivity
        · positivity
      exact this.ne'
    have hsub_ne : ((m : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
    have ha_sin : Real.sin (((m : ℝ) + n) * (2 * π)) = 0 := by
      have : ((m : ℝ) + n) * (2 * π) = (((m + n : ℕ) : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      rw [this, sin_int_mul_two_pi_eq_zero]
    have hb_sin : Real.sin (((m : ℝ) - n) * (2 * π)) = 0 := by
      have : ((m : ℝ) - n) * (2 * π) = (((m : ℤ) - n : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      rw [this, sin_int_mul_two_pi_eq_zero]
    rw [integral_cos_mul_zero_two_pi hsub_ne hb_sin,
      integral_cos_mul_zero_two_pi hadd_ne ha_sin]
    norm_num
  have hsin_cos (m n : ℕ) :
      ∫ θ in (0 : ℝ)..(2 * π), Real.sin ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) = 0 := by
    have h1 : ∀ θ : ℝ, Real.sin ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
        (Real.sin (((m : ℝ) + n) * θ) + Real.sin (((m : ℝ) - n) * θ)) / 2 := fun θ ↦ by
      rw [Real.sin_add_sin (((m : ℝ) + n) * θ) (((m : ℝ) - n) * θ)]
      have harg1 : (((m : ℝ) + n) * θ + ((m : ℝ) - n) * θ) / 2 = (m : ℝ) * θ := by ring
      have harg2 : (((m : ℝ) + n) * θ - ((m : ℝ) - n) * θ) / 2 = (n : ℝ) * θ := by ring
      rw [harg1, harg2]
      ring
    rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ), intervalIntegral.integral_div,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Real.sin (((m : ℝ) + n) * θ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Real.sin (((m : ℝ) - n) * θ)).intervalIntegrable _ _)]
    have ha : ∫ θ in (0 : ℝ)..(2 * π), Real.sin (((m : ℝ) + n) * θ) = 0 := by
      rcases Nat.eq_zero_or_pos (m + n) with h0 | hpos
      · simp [Nat.add_eq_zero_iff.mp h0]
      · have ha_cos : Real.cos (((m : ℝ) + n) * (2 * π)) = 1 := by
          have : ((m : ℝ) + n) * (2 * π) = ((m + n : ℕ) : ℝ) * (2 * π) := by push_cast; ring
          rw [this, Real.cos_nat_mul_two_pi]
        have hne : (m : ℝ) + (n : ℝ) ≠ 0 := by
          have : (0 : ℝ) < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
          push_cast at this
          exact this.ne'
        exact integral_sin_mul_zero_two_pi hne ha_cos
    have hb : ∫ θ in (0 : ℝ)..(2 * π), Real.sin (((m : ℝ) - n) * θ) = 0 := by
      by_cases hmn : m = n
      · simp [hmn]
      · have hsub_ne : ((m : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
        have hb_cos : Real.cos (((m : ℝ) - n) * (2 * π)) = 1 := by
          have : ((m : ℝ) - n) * (2 * π) = (((m : ℤ) - n : ℤ) : ℝ) * (2 * π) := by push_cast; ring
          rw [this, Real.cos_int_mul_two_pi]
        exact integral_sin_mul_zero_two_pi hsub_ne hb_cos
    simp [ha, hb]
  split_ifs with hk hl hl
  · exact absurd (hk.trans hl.symm) hkl
  · simp_rw [show ∀ θ : ℝ,
        (α 0 / (2 * π) * Real.besselJ (0 : ℝ) (s * r)) *
          (α l / π * (Real.besselJ (l : ℝ) (s * r) * Real.cos ((l : ℝ) * θ)) +
            β l / π * (Real.besselJ (l : ℝ) (s * r) * Real.sin ((l : ℝ) * θ))) =
        (α 0 / (2 * π) * Real.besselJ (0 : ℝ) (s * r) * (α l / π) *
            Real.besselJ (l : ℝ) (s * r)) * Real.cos ((l : ℝ) * θ) +
          (α 0 / (2 * π) * Real.besselJ (0 : ℝ) (s * r) * (β l / π) *
            Real.besselJ (l : ℝ) (s * r)) * Real.sin ((l : ℝ) * θ) from fun _ ↦ by ring]
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ ↦ _ * Real.cos ((l : ℝ) * θ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ ↦ _ * Real.sin ((l : ℝ) * θ)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_zero hl, hsin_zero hl]
    ring
  · simp_rw [show ∀ θ : ℝ,
        (α k / π * (Real.besselJ (k : ℝ) (s * r) * Real.cos ((k : ℝ) * θ)) +
          β k / π * (Real.besselJ (k : ℝ) (s * r) * Real.sin ((k : ℝ) * θ))) *
          (α 0 / (2 * π) * Real.besselJ (0 : ℝ) (s * r)) =
        (α 0 / (2 * π) * Real.besselJ (0 : ℝ) (s * r) * (α k / π) *
            Real.besselJ (k : ℝ) (s * r)) * Real.cos ((k : ℝ) * θ) +
          (α 0 / (2 * π) * Real.besselJ (0 : ℝ) (s * r) * (β k / π) *
            Real.besselJ (k : ℝ) (s * r)) * Real.sin ((k : ℝ) * θ) from fun _ ↦ by ring]
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ ↦ _ * Real.cos ((k : ℝ) * θ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ ↦ _ * Real.sin ((k : ℝ) * θ)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_zero hk, hsin_zero hk]
    ring
  · simp_rw [show ∀ θ : ℝ,
        (α k / π * (Real.besselJ (k : ℝ) (s * r) * Real.cos ((k : ℝ) * θ)) +
          β k / π * (Real.besselJ (k : ℝ) (s * r) * Real.sin ((k : ℝ) * θ))) *
        (α l / π * (Real.besselJ (l : ℝ) (s * r) * Real.cos ((l : ℝ) * θ)) +
          β l / π * (Real.besselJ (l : ℝ) (s * r) * Real.sin ((l : ℝ) * θ))) =
        ((α k / π) * (α l / π) * Real.besselJ (k : ℝ) (s * r) * Real.besselJ (l : ℝ) (s * r)) *
            (Real.cos ((k : ℝ) * θ) * Real.cos ((l : ℝ) * θ)) +
          (((α k / π) * (β l / π) * Real.besselJ (k : ℝ) (s * r) * Real.besselJ (l : ℝ) (s * r)) *
              (Real.sin ((l : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) +
            (((β k / π) * (α l / π) * Real.besselJ (k : ℝ) (s * r) *
                Real.besselJ (l : ℝ) (s * r)) *
                (Real.sin ((k : ℝ) * θ) * Real.cos ((l : ℝ) * θ)) +
              ((β k / π) * (β l / π) * Real.besselJ (k : ℝ) (s * r) *
                Real.besselJ (l : ℝ) (s * r)) *
                (Real.sin ((k : ℝ) * θ) * Real.sin ((l : ℝ) * θ)))) from fun _ ↦ by ring]
    have hci (c : ℝ) (a b : ℕ) (f1 f2 : ℝ → ℝ) (hf1 : Continuous f1) (hf2 : Continuous f2) :
        IntervalIntegrable (fun θ : ℝ ↦
          c * (f1 ((a : ℝ) * θ) * f2 ((b : ℝ) * θ))) volume 0 (2 * π) :=
      (((hf1.comp (continuous_const.mul continuous_id)).mul
        (hf2.comp (continuous_const.mul continuous_id))).const_mul c).intervalIntegrable _ _
    rw [intervalIntegral.integral_add
        (hci _ k l Real.cos Real.cos Real.continuous_cos Real.continuous_cos)
        ((hci _ l k Real.sin Real.cos Real.continuous_sin Real.continuous_cos).add
          ((hci _ k l Real.sin Real.cos Real.continuous_sin Real.continuous_cos).add
            (hci _ k l Real.sin Real.sin Real.continuous_sin Real.continuous_sin))),
      intervalIntegral.integral_add
        (hci _ l k Real.sin Real.cos Real.continuous_sin Real.continuous_cos)
        ((hci _ k l Real.sin Real.cos Real.continuous_sin Real.continuous_cos).add
          (hci _ k l Real.sin Real.sin Real.continuous_sin Real.continuous_sin)),
      intervalIntegral.integral_add
        (hci _ k l Real.sin Real.cos Real.continuous_sin Real.continuous_cos)
        (hci _ k l Real.sin Real.sin Real.continuous_sin Real.continuous_sin),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_cos hkl, hsin_cos l k, hsin_cos k l, hsin_sin hkl]
    ring

private lemma diskHarmonicPiece_circle_inner_g
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {s : ℝ} {α β : ℕ → ℝ}
    {r : ℝ}
    (hproj_cos : ∀ k : ℕ,
      (∫ θ in (0 : ℝ)..(2 * π), g !₂[r * Real.cos θ, r * Real.sin θ] * Real.cos (k * θ)) =
        α k * Real.besselJ (k : ℝ) (s * r))
    (hproj_sin : ∀ k : ℕ,
      (∫ θ in (0 : ℝ)..(2 * π), g !₂[r * Real.cos θ, r * Real.sin θ] * Real.sin (k * θ)) =
        β k * Real.besselJ (k : ℝ) (s * r))
    (hg_cont : Continuous fun θ ↦ g !₂[r * Real.cos θ, r * Real.sin θ]) (k : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * π),
      g !₂[r * Real.cos θ, r * Real.sin θ] *
        diskHarmonicPiece s α β k !₂[r * Real.cos θ, r * Real.sin θ]) =
      ∫ θ in (0 : ℝ)..(2 * π),
        diskHarmonicPiece s α β k !₂[r * Real.cos θ, r * Real.sin θ] ^ 2 := by
  simp_rw [diskHarmonicPiece_polar]
  split_ifs with hk
  · subst hk
    have h0 := hproj_cos 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h0
    have hlhs : (∫ θ in (0 : ℝ)..(2 * π),
        g !₂[r * Real.cos θ, r * Real.sin θ] *
          (α 0 / (2 * π) * Real.besselJ (0 : ℝ) (s * r))) =
        (α 0 / (2 * π) * Real.besselJ (0 : ℝ) (s * r)) ^ 2 * (2 * π) := by
      rw [intervalIntegral.integral_mul_const, h0]
      field_simp [Real.pi_ne_zero]
    have hrhs : (∫ _ in (0 : ℝ)..(2 * π),
        (α 0 / (2 * π) * Real.besselJ (0 : ℝ) (s * r)) ^ 2) =
        (α 0 / (2 * π) * Real.besselJ (0 : ℝ) (s * r)) ^ 2 * (2 * π) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    rw [hlhs, hrhs]
  · have hcos2 : ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * θ) ^ 2 = π := by
      have h1 : ∀ θ : ℝ, Real.cos ((k : ℝ) * θ) ^ 2 = (1 + Real.cos ((2 * (k : ℝ)) * θ)) / 2 :=
        fun θ ↦ by
          rw [Real.cos_sq, show (2 * (k : ℝ)) * θ = 2 * ((k : ℝ) * θ) by ring]
          ring
      rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ), intervalIntegral.integral_div,
        intervalIntegral.integral_add intervalIntegrable_const
          ((by fun_prop : Continuous fun θ : ℝ ↦
            Real.cos ((2 * (k : ℝ)) * θ)).intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have h2_sin : Real.sin (2 * (k : ℝ) * (2 * π)) = 0 := by
        have : 2 * (k : ℝ) * (2 * π) = ((2 * (k : ℤ) : ℤ) : ℝ) * (2 * π) := by push_cast; ring
        rw [this, sin_int_mul_two_pi_eq_zero]
      rw [integral_cos_mul_zero_two_pi (by positivity) h2_sin]
      ring
    have hsin2 : ∫ θ in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * θ) ^ 2 = π := by
      have h1 : ∀ θ : ℝ, Real.sin ((k : ℝ) * θ) ^ 2 = 1 - Real.cos ((k : ℝ) * θ) ^ 2 :=
        fun θ ↦ Real.sin_sq _
      rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ),
        intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun θ : ℝ ↦
            Real.cos ((k : ℝ) * θ) ^ 2).intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, hcos2]
      ring
    have hcs : ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * θ) * Real.sin ((k : ℝ) * θ) = 0 := by
      have h1 : ∀ θ : ℝ, Real.cos ((k : ℝ) * θ) * Real.sin ((k : ℝ) * θ) =
          Real.sin ((2 * (k : ℝ)) * θ) / 2 := fun θ ↦ by
        rw [show (2 * (k : ℝ)) * θ = 2 * ((k : ℝ) * θ) by ring, Real.sin_two_mul]; ring
      rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ), intervalIntegral.integral_div]
      have h2_cos : Real.cos (2 * (k : ℝ) * (2 * π)) = 1 := by
        have : 2 * (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * (2 * π) := by push_cast; ring
        rw [this, Real.cos_nat_mul_two_pi]
      rw [integral_sin_mul_zero_two_pi (by positivity) h2_cos]
      norm_num
    have hlhs : (∫ θ in (0 : ℝ)..(2 * π),
        g !₂[r * Real.cos θ, r * Real.sin θ] *
          (α k / π * (Real.besselJ (k : ℝ) (s * r) * Real.cos ((k : ℝ) * θ)) +
            β k / π * (Real.besselJ (k : ℝ) (s * r) * Real.sin ((k : ℝ) * θ)))) =
        ((α k) ^ 2 + (β k) ^ 2) / π * Real.besselJ (k : ℝ) (s * r) ^ 2 := by
      have hsplit_l : ∀ θ : ℝ,
          g !₂[r * Real.cos θ, r * Real.sin θ] *
            (α k / π * (Real.besselJ (k : ℝ) (s * r) * Real.cos ((k : ℝ) * θ)) +
              β k / π * (Real.besselJ (k : ℝ) (s * r) * Real.sin ((k : ℝ) * θ))) =
          (α k / π * Real.besselJ (k : ℝ) (s * r)) *
              (g !₂[r * Real.cos θ, r * Real.sin θ] * Real.cos ((k : ℝ) * θ)) +
            (β k / π * Real.besselJ (k : ℝ) (s * r)) *
              (g !₂[r * Real.cos θ, r * Real.sin θ] * Real.sin ((k : ℝ) * θ)) := fun _ ↦ by ring
      simp_rw [hsplit_l]
      have hi_c : IntervalIntegrable (fun θ : ℝ ↦
          (α k / π * Real.besselJ (k : ℝ) (s * r)) *
            (g !₂[r * Real.cos θ, r * Real.sin θ] * Real.cos ((k : ℝ) * θ))) volume 0 (2 * π) :=
        ((hg_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).const_mul
          _).intervalIntegrable _ _
      have hi_s : IntervalIntegrable (fun θ : ℝ ↦
          (β k / π * Real.besselJ (k : ℝ) (s * r)) *
            (g !₂[r * Real.cos θ, r * Real.sin θ] * Real.sin ((k : ℝ) * θ))) volume 0 (2 * π) :=
        ((hg_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).const_mul
          _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi_c hi_s,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hproj_cos k, hproj_sin k]
      field_simp [Real.pi_ne_zero]
    have hrhs : (∫ θ in (0 : ℝ)..(2 * π),
        (α k / π * (Real.besselJ (k : ℝ) (s * r) * Real.cos ((k : ℝ) * θ)) +
          β k / π * (Real.besselJ (k : ℝ) (s * r) * Real.sin ((k : ℝ) * θ))) ^ 2) =
        ((α k) ^ 2 + (β k) ^ 2) / π * Real.besselJ (k : ℝ) (s * r) ^ 2 := by
      have hsplit_r : ∀ θ : ℝ,
          (α k / π * (Real.besselJ (k : ℝ) (s * r) * Real.cos ((k : ℝ) * θ)) +
            β k / π * (Real.besselJ (k : ℝ) (s * r) * Real.sin ((k : ℝ) * θ))) ^ 2 =
          ((α k / π * Real.besselJ (k : ℝ) (s * r)) ^ 2) * Real.cos ((k : ℝ) * θ) ^ 2 +
            ((2 * (α k / π) * (β k / π) * Real.besselJ (k : ℝ) (s * r) ^ 2) *
                (Real.cos ((k : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) +
              ((β k / π * Real.besselJ (k : ℝ) (s * r)) ^ 2) * Real.sin ((k : ℝ) * θ) ^ 2) :=
        fun _ ↦ by ring
      simp_rw [hsplit_r]
      have hi1 : IntervalIntegrable (fun θ : ℝ ↦
          ((α k / π * Real.besselJ (k : ℝ) (s * r)) ^ 2) * Real.cos ((k : ℝ) * θ) ^ 2)
          volume 0 (2 * π) :=
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).const_mul
          _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ : ℝ ↦
          (2 * (α k / π) * (β k / π) * Real.besselJ (k : ℝ) (s * r) ^ 2) *
            (Real.cos ((k : ℝ) * θ) * Real.sin ((k : ℝ) * θ))) volume 0 (2 * π) :=
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).const_mul
          _).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun θ : ℝ ↦
          ((β k / π * Real.besselJ (k : ℝ) (s * r)) ^ 2) * Real.sin ((k : ℝ) * θ) ^ 2)
          volume 0 (2 * π) :=
        (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).const_mul
          _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 (hi2.add hi3),
        intervalIntegral.integral_add hi2 hi3,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hcos2, hcs, hsin2]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hlhs, hrhs]

private lemma sum_diskHarmonicPiece_tendsto_of_smooth
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {s : ℝ} {α β : ℕ → ℝ}
    {r θ : ℝ}
    (hproj_cos : ∀ k : ℕ,
      (∫ φ in (0 : ℝ)..(2 * π), g !₂[r * Real.cos φ, r * Real.sin φ] * Real.cos (k * φ)) =
        α k * Real.besselJ (k : ℝ) (s * r))
    (hproj_sin : ∀ k : ℕ,
      (∫ φ in (0 : ℝ)..(2 * π), g !₂[r * Real.cos φ, r * Real.sin φ] * Real.sin (k * φ)) =
        β k * Real.besselJ (k : ℝ) (s * r))
    (hg_cd : ContDiff ℝ 2 (fun φ ↦ g !₂[r * Real.cos φ, r * Real.sin φ])) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      diskHarmonicPiece s α β k !₂[r * Real.cos θ, r * Real.sin θ]) atTop
      (𝓝 (g !₂[r * Real.cos θ, r * Real.sin θ])) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let h : ℝ → ℝ := fun φ ↦ g !₂[r * Real.cos φ, r * Real.sin φ]
  have hh_per : Function.Periodic h (2 * π) := fun φ ↦ by
    simp [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  let F : C(AddCircle (2 * π), ℂ) :=
    ⟨fun z ↦ (hh_per.lift z : ℂ),
      Complex.continuous_ofReal.comp (hg_cd.continuous.quotient_liftOn' _)⟩
  have hcoeff_0 : fourierCoeff (⇑F) 0 =
      (diskHarmonicPiece s α β 0 !₂[r * Real.cos θ, r * Real.sin θ] : ℂ) := by
    rw [fourierCoeff_eq_intervalIntegral (⇑F) 0 0, zero_add, Complex.real_smul]
    have h0 := hproj_cos 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h0
    have hint0 : (∫ x in (0 : ℝ)..(2 * π), @fourier (2 * π) (-0) x • F x) =
        ((α 0 * Real.besselJ 0 (s * r) : ℝ) : ℂ) := by
      have hpt : ∀ x : ℝ, @fourier (2 * π) (-0) x • F x = ((h x : ℝ) : ℂ) := fun x ↦ by
        rw [fourier_coe_apply, neg_zero, Int.cast_zero, mul_zero, zero_mul, zero_div,
          Complex.exp_zero, smul_eq_mul, one_mul]
        rfl
      simp_rw [hpt, intervalIntegral.integral_ofReal]
      exact congrArg (fun y : ℝ ↦ (y : ℂ)) h0
    rw [hint0, diskHarmonicPiece_polar]
    simp only [↓reduceIte]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hcoeff_pos (k : ℕ) (hk : 1 ≤ k) :
      fourierCoeff (⇑F) (k : ℤ) * fourier (k : ℤ) (θ : AddCircle (2 * π)) +
        fourierCoeff (⇑F) (-(k : ℤ)) * fourier (-(k : ℤ)) (θ : AddCircle (2 * π)) =
      (diskHarmonicPiece s α β k !₂[r * Real.cos θ, r * Real.sin θ] : ℂ) := by
    rw [fourierCoeff_eq_intervalIntegral (⇑F) (k : ℤ) 0,
      fourierCoeff_eq_intervalIntegral (⇑F) (-(k : ℤ)) 0, zero_add,
      Complex.real_smul, Complex.real_smul]
    have h2pi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hpt1 (φ : ℝ) : @fourier (2 * π) (-(k : ℤ)) φ • F φ =
        (h φ : ℂ) * Complex.exp (-((k : ℝ) * φ : ℝ) * Complex.I) := by
      rw [fourier_coe_apply, smul_eq_mul, mul_comm _ (F φ)]
      have hFφ : F φ = (h φ : ℂ) := rfl
      rw [hFφ]; congr 2; push_cast; field_simp [h2pi]
    have hpt2 (φ : ℝ) : @fourier (2 * π) (-(-(k : ℤ))) φ • F φ =
        (h φ : ℂ) * Complex.exp (((k : ℝ) * φ : ℝ) * Complex.I) := by
      rw [fourier_coe_apply, smul_eq_mul, mul_comm _ (F φ)]
      have hFφ : F φ = (h φ : ℂ) := rfl
      rw [hFφ]; congr 2; push_cast; field_simp [h2pi]
    simp_rw [hpt1, hpt2]
    have hf1 : @fourier (2 * π) (k : ℤ) θ = Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) := by
      rw [fourier_coe_apply]; congr 1; push_cast; field_simp [h2pi]
    have hf2 : @fourier (2 * π) (-(k : ℤ)) θ = Complex.exp (-((k : ℝ) * θ : ℝ) * Complex.I) := by
      rw [fourier_coe_apply]; congr 1; push_cast; field_simp [h2pi]
    rw [hf1, hf2]
    push_cast
    have hint_c1 : IntervalIntegrable (fun φ : ℝ ↦
        (h φ : ℂ) * Complex.exp (-((k : ℂ) * (φ : ℂ)) * Complex.I) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * π) :=
      (((Complex.continuous_ofReal.comp hg_cd.continuous).mul (by fun_prop)).mul
        (by fun_prop)).intervalIntegrable _ _
    have hint_c2 : IntervalIntegrable (fun φ : ℝ ↦
        (h φ : ℂ) * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) *
          Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I)) volume 0 (2 * π) :=
      (((Complex.continuous_ofReal.comp hg_cd.continuous).mul (by fun_prop)).mul
        (by fun_prop)).intervalIntegrable _ _
    rw [mul_assoc (1 / (2 * (π : ℂ))), mul_assoc (1 / (2 * (π : ℂ))), ← mul_add,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add hint_c1 hint_c2]
    have hcomb (φ : ℝ) :
        (h φ : ℂ) * Complex.exp (-((k : ℂ) * (φ : ℂ)) * Complex.I) *
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) +
          (h φ : ℂ) * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) *
            Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) =
        2 * (((h φ * Real.cos ((k : ℝ) * φ)) : ℝ) : ℂ) * (Real.cos ((k : ℝ) * θ) : ℂ) +
          2 * (((h φ * Real.sin ((k : ℝ) * φ)) : ℝ) : ℂ) * (Real.sin ((k : ℝ) * θ) : ℂ) := by
      have he1 : Complex.exp (-((k : ℂ) * (φ : ℂ)) * Complex.I) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp (((k : ℝ) * (θ - φ) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) *
          Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) =
          Complex.exp ((-((k : ℝ) * (θ - φ)) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_assoc, he1, mul_assoc, he2, ← mul_add, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      have htrig : Real.cos ((k : ℝ) * (θ - φ)) =
          Real.cos ((k : ℝ) * φ) * Real.cos ((k : ℝ) * θ) +
            Real.sin ((k : ℝ) * φ) * Real.sin ((k : ℝ) * θ) := by
        rw [show (k : ℝ) * (θ - φ) = (k : ℝ) * θ - (k : ℝ) * φ by ring, Real.cos_sub]
        ring
      rw [← Complex.ofReal_cos, htrig]; push_cast; ring
    have hint_c3 : IntervalIntegrable (fun φ : ℝ ↦
        2 * (((h φ * Real.cos ((k : ℝ) * φ)) : ℝ) : ℂ) * (Real.cos ((k : ℝ) * θ) : ℂ))
        volume 0 (2 * π) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (hg_cd.continuous.mul (by fun_prop)))).mul continuous_const).intervalIntegrable _ _
    have hint_c4 : IntervalIntegrable (fun φ : ℝ ↦
        2 * (((h φ * Real.sin ((k : ℝ) * φ)) : ℝ) : ℂ) * (Real.sin ((k : ℝ) * θ) : ℂ))
        volume 0 (2 * π) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (hg_cd.continuous.mul (by fun_prop)))).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun φ _ ↦ hcomb φ,
      intervalIntegral.integral_add hint_c3 hint_c4,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hck : ∫ φ in (0 : ℝ)..(2 * π), h φ * Real.cos ((k : ℝ) * φ) =
        α k * Real.besselJ (k : ℝ) (s * r) := hproj_cos k
    have hsk : ∫ φ in (0 : ℝ)..(2 * π), h φ * Real.sin ((k : ℝ) * φ) =
        β k * Real.besselJ (k : ℝ) (s * r) := hproj_sin k
    rw [hck, hsk, diskHarmonicPiece_polar, ite_eq_right (by omega)]
    push_cast
    field_simp [h2pi]
  have hcd_d1 : ContDiff ℝ 1 (deriv h) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      (hg_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hcont_d1 : Continuous (deriv h) := hcd_d1.continuous
  have hcont_d2 : Continuous (deriv (deriv h)) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
      (hcd_d1.continuous_fderiv one_ne_zero)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    (hcont_d2.norm.continuousOn)
  have hbound (n : ℤ) (hn : n ≠ 0) :
      ‖fourierCoeff (⇑F) n‖ ≤ M / (n : ℝ) ^ 2 := by
    have hn_c : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have h2pi_c : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    let c : ℂ := -2 * (π : ℂ) * Complex.I * (n : ℂ) / (2 * (π : ℂ))
    have hc_ne : c ≠ 0 := by
      dsimp only [c]; exact div_ne_zero (by simp [hn_c, Real.pi_ne_zero, Complex.I_ne_zero]) h2pi_c
    let E : ℝ → ℂ := fun φ ↦ Complex.exp (c * (φ : ℂ))
    have hE_deriv (φ : ℝ) : HasDerivAt E (c * E φ) φ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c φ := by
        simpa only [mul_one, Complex.ofRealCLM_apply, Complex.ofReal_one] using
          (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul c
      exact ((Complex.hasDerivAt_exp (c * (φ : ℂ))).comp φ h1).congr_deriv (by ring)
    have hE_per : E (2 * π) = E 0 := by
      dsimp only [E, c]
      have harg_per : -2 * (π : ℂ) * Complex.I * (n : ℂ) / (2 * (π : ℂ)) * ((2 * π : ℝ) : ℂ) =
          ((-n : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) := by
        push_cast; field_simp [h2pi_c]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, harg_per,
        Complex.exp_int_mul_two_pi_mul_I]
    let g₀ : ℝ → ℂ := fun φ ↦ (h φ : ℂ)
    let g₁ : ℝ → ℂ := fun φ ↦ ((deriv h φ : ℝ) : ℂ)
    let g₂ : ℝ → ℂ := fun φ ↦ ((deriv (deriv h) φ : ℝ) : ℂ)
    have hg₀_deriv (φ : ℝ) : HasDerivAt g₀ (g₁ φ) φ := by
      have hd1 : HasDerivAt h (deriv h φ) φ :=
        (hg_cd.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) φ).hasDerivAt
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ hd1
    have hg₁_deriv (φ : ℝ) : HasDerivAt g₁ (g₂ φ) φ := by
      have hd2 : HasDerivAt (deriv h) (deriv (deriv h) φ) φ :=
        (hcd_d1.differentiable one_ne_zero φ).hasDerivAt
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ hd2
    have hper0 : g₀ (2 * π) = g₀ 0 := by
      dsimp only [g₀]; rw [← zero_add (2 * π), hh_per 0]
    have hper1 : g₁ (2 * π) = g₁ 0 := by
      have hderiv_per : Function.Periodic (deriv h) (2 * π) := fun φ ↦ by
        have hd1 : HasDerivAt (h ∘ fun x ↦ x + 2 * π) (deriv h (φ + 2 * π)) φ := by
          simpa using ((hg_cd.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
            (φ + 2 * π)).hasDerivAt.comp φ ((hasDerivAt_id φ).add_const (2 * π)))
        have hcomp_eq : (h ∘ fun x ↦ x + 2 * π) = h := funext hh_per
        rw [hcomp_eq] at hd1
        exact hd1.deriv.symm
      dsimp only [g₁]; rw [← zero_add (2 * π), hderiv_per 0]
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := g₀) (u' := g₁) (v := fun φ ↦ c⁻¹ * E φ) (v' := E) (a := 0) (b := 2 * π)
      (fun φ _ ↦ hg₀_deriv φ)
      (fun φ _ ↦ ((hE_deriv φ).const_mul c⁻¹).congr_deriv (by
        rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]))
      ((Complex.continuous_ofReal.comp hcont_d1).intervalIntegrable _ _)
      ((by fun_prop : Continuous E).intervalIntegrable _ _)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := g₁) (u' := g₂) (v := fun φ ↦ c⁻¹ * E φ) (v' := E) (a := 0) (b := 2 * π)
      (fun φ _ ↦ hg₁_deriv φ)
      (fun φ _ ↦ ((hE_deriv φ).const_mul c⁻¹).congr_deriv (by
        rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]))
      ((Complex.continuous_ofReal.comp hcont_d2).intervalIntegrable _ _)
      ((by fun_prop : Continuous E).intervalIntegrable _ _)
    have hbdry1 : g₀ (2 * π) * (c⁻¹ * E (2 * π)) - g₀ 0 * (c⁻¹ * E 0) = 0 := by
      rw [hper0, hE_per, sub_self]
    have hbdry2 : g₁ (2 * π) * (c⁻¹ * E (2 * π)) - g₁ 0 * (c⁻¹ * E 0) = 0 := by
      rw [hper1, hE_per, sub_self]
    rw [hbdry1, zero_sub] at hibp1
    rw [hbdry2, zero_sub] at hibp2
    have hfc_eq : fourierCoeff (⇑F) n =
        (1 / (2 * (π : ℂ))) * (c⁻¹ ^ 2 * ∫ φ in (0 : ℝ)..(2 * π), g₂ φ * E φ) := by
      rw [fourierCoeff_eq_intervalIntegral (⇑F) n 0, zero_add, Complex.real_smul]
      push_cast
      have hint_eq : (∫ φ in (0 : ℝ)..(2 * π), @fourier (2 * π) (-n) φ • F φ) =
          ∫ φ in (0 : ℝ)..(2 * π), g₀ φ * E φ := by
        refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        rw [fourier_coe_apply, smul_eq_mul, mul_comm _ (F φ)]
        have hFφ : F φ = g₀ φ := rfl
        rw [hFφ]; dsimp only [E, c]; push_cast; ring_nf
      rw [hint_eq, hibp1]
      simp_rw [show ∀ φ : ℝ, g₁ φ * (c⁻¹ * E φ) = c⁻¹ * (g₁ φ * E φ) from fun _ ↦ by ring]
      rw [intervalIntegral.integral_const_mul, hibp2]
      simp_rw [show ∀ φ : ℝ, g₂ φ * (c⁻¹ * E φ) = c⁻¹ * (g₂ φ * E φ) from fun _ ↦ by ring]
      rw [intervalIntegral.integral_const_mul]
      ring_nf
    rw [hfc_eq, norm_mul, norm_mul, norm_pow, norm_inv]
    have hnorm_c : ‖c‖ = |(n : ℝ)| := by
      dsimp only [c]
      rw [show -2 * (π : ℂ) * Complex.I * (n : ℂ) / (2 * (π : ℂ)) =
        ((-(n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; field_simp [h2pi_c],
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have hnorm_E (φ : ℝ) : ‖E φ‖ = 1 := by
      dsimp only [E, c]
      rw [show -2 * (π : ℂ) * Complex.I * (n : ℂ) / (2 * (π : ℂ)) * (φ : ℂ) =
        ((-(n : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; field_simp [h2pi_c],
        Complex.norm_exp_ofReal_mul_I]
    have hint_le : ‖∫ φ in (0 : ℝ)..(2 * π), g₂ φ * E φ‖ ≤ M * (2 * π) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun φ hφ ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le Real.two_pi_pos.le] at hφ
        rw [norm_mul, hnorm_E, mul_one]
        dsimp only [g₂]
        rw [Complex.norm_real]
        simpa only [Real.norm_eq_abs, abs_abs] using hM φ (Ioc_subset_Icc_self hφ)
      · rw [sub_zero, abs_of_pos Real.two_pi_pos]
    have hnorm_2pi : ‖(1 / (2 * (π : ℂ)))‖ = (2 * π)⁻¹ := by
      rw [one_div, norm_inv, show 2 * (π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
    rw [hnorm_2pi, hnorm_c]
    calc (2 * π)⁻¹ * (|(n : ℝ)|⁻¹ ^ 2 * ‖∫ φ in (0 : ℝ)..(2 * π), g₂ φ * E φ‖)
        ≤ (2 * π)⁻¹ * (|(n : ℝ)|⁻¹ ^ 2 * (M * (2 * π))) := by gcongr
      _ = M / (n : ℝ) ^ 2 := by
        rw [inv_pow, sq_abs]; field_simp [Real.pi_ne_zero, (Int.cast_ne_zero.mpr hn)]
  have hcoeff_summ : Summable (fun n : ℤ ↦ ‖fourierCoeff (⇑F) n‖) := by
    refine Summable.of_norm_bounded
      (g := fun n : ℤ ↦ if n = 0 then ‖fourierCoeff (⇑F) 0‖ else M / (n : ℝ) ^ 2) ?_ fun n ↦ ?_
    · rw [summable_int_iff_summable_nat_and_neg]
      have hnat : Summable (fun k : ℕ ↦ M / ((k : ℤ) : ℝ) ^ 2) := by
        have h1 : Summable (fun k : ℕ ↦ M * ((k : ℝ) ^ (2 : ℝ))⁻¹) :=
          (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left M
        simpa [div_eq_mul_inv] using h1
      refine ⟨(hnat.congr_cofinite ?_), (hnat.congr_cofinite ?_)⟩
      · rw [Nat.cofinite_eq_atTop]
        filter_upwards [Filter.eventually_ne_atTop 0] with k hk; simp [hk]
      · rw [Nat.cofinite_eq_atTop]
        filter_upwards [Filter.eventually_ne_atTop 0] with k hk; simp [hk]
    · split_ifs with hn0
      · subst hn0; simp
      · rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound n hn0
  have hsumm : Summable (fun n : ℤ ↦ fourierCoeff (⇑F) n • fourier (T := 2 * π) n) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ ↦ ‖fourierCoeff (⇑F) n‖) hcoeff_summ fun n ↦ ?_
    rw [norm_smul]
    have hfn_le : ‖fourier (T := 2 * π) n‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        rw [fourier_coe_apply,
          show 2 * (π : ℂ) * Complex.I * (n : ℂ) * (y : ℂ) / ((2 * π : ℝ) : ℂ) =
            ((2 * π * (n : ℝ) * y / (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    exact (mul_le_mul_of_nonneg_left hfn_le (norm_nonneg _)).trans_eq (mul_one _)
  have hF_eq : (∑' n : ℤ, fourierCoeff (⇑F) n • fourier (T := 2 * π) n) = F := by
    let G : C(AddCircle (2 * π), ℂ) := ∑' n : ℤ, fourierCoeff (⇑F) n • fourier (T := 2 * π) n
    have hG_coeff : fourierCoeff (⇑G) = fourierCoeff (⇑F) := by
      refine fourierCoeff_eq_of_hasSum_of_summable_norm (fun x ↦ ?_) hcoeff_summ
      have hev := ((ContinuousMap.evalCLM ℂ x).hasSum hsumm.hasSum)
      simpa [G, ContinuousMap.evalCLM_apply, smul_eq_mul, mul_comm] using hev
    refine sub_eq_zero.mp (ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero (G - F) fun n ↦ ?_)
    have hsub : (⇑(G - F) : AddCircle (2 * π) → ℂ) = ⇑G - ⇑F := rfl
    rw [hsub, fourierCoeff, Pi.sub_def]
    simp_rw [smul_sub]
    rw [integral_sub]
    · change fourierCoeff (⇑G) n - fourierCoeff (⇑F) n = 0
      rw [hG_coeff, sub_self]
    · exact ((map_continuous (fourier (T := 2 * π) (-n))).smul
        G.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    · exact ((map_continuous (fourier (T := 2 * π) (-n))).smul
        F.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIcc_tend : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun m n hmn ↦ Finset.Icc_subset_Icc (by omega) (by omega))
      fun z ↦ ⟨z.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hsymm_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      fourierCoeff (⇑F) n • fourier (T := 2 * π) n) atTop
      (𝓝 (∑' n : ℤ, fourierCoeff (⇑F) n • fourier (T := 2 * π) n)) :=
    hsumm.hasSum.comp hIcc_tend
  have hsum_eval : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      fourierCoeff (⇑F) n * fourier (T := 2 * π) n (θ : AddCircle (2 * π))) atTop
      (𝓝 (F (θ : AddCircle (2 * π)))) := by
    have h2 := ((ContinuousMap.evalCLM ℂ (θ : AddCircle (2 * π))).continuous.tendsto _).comp
      hsymm_tend
    rw [hF_eq] at h2
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul] using h2
  have hpartial_eq (N : ℕ) :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fourierCoeff (⇑F) n * fourier (T := 2 * π) n (θ : AddCircle (2 * π))) =
      ((∑ k ∈ Finset.range (N + 1),
        diskHarmonicPiece s α β k !₂[r * Real.cos θ, r * Real.sin θ] : ℝ) : ℂ) := by
    induction N with
    | zero => simp [hcoeff_0]
    | succ N ih =>
      have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ))
            (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        ih, Finset.sum_range_succ (n := N + 1), Complex.ofReal_add,
        ← hcoeff_pos (N + 1) (by omega)]
      ring
  simp_rw [hpartial_eq] at hsum_eval
  have hreal_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
      diskHarmonicPiece s α β k !₂[r * Real.cos θ, r * Real.sin θ]) atTop
      (𝓝 (g !₂[r * Real.cos θ, r * Real.sin θ])) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hsum_eval
    simpa only [Function.comp_def, Complex.ofReal_re, F, ContinuousMap.coe_mk, h,
      Function.Periodic.lift_coe] using h1
  exact (tendsto_add_atTop_iff_nat 1).mp hreal_tend

/-- **`L²`-completeness of planar Fourier–Bessel modes on `TauCeti.PDE.openUnitDisk`.**
Any `f ∈ L²(D_1)` orthogonal to all cosine and sine Bessel modes `u_{k, j_{k, m}}^{cos / sin}`
(`k ∈ ℕ`, `m ≥ 1`) vanishes in `L²(D_1)`. -/
theorem eq_zero_of_forall_setIntegral_unitDiskBesselMode_eq_zero
    (f : Lp ℝ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))))
    (hcos : ∀ k m : ℕ, 1 ≤ m →
      ∫ p in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        f p * Real.unitDiskBesselCosMode k (Real.besselJNatZero k m) p = 0)
    (hsin : ∀ k m : ℕ, 1 ≤ m →
      ∫ p in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        f p * Real.unitDiskBesselSinMode k (Real.besselJNatZero k m) p = 0) :
    f = 0 := by
  obtain ⟨hcoeff, hcoercive⟩ :=
    exists_isCoercive_laplacian_of_isBounded (n := 1) (Omega := openUnitDisk)
      (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1))
  have hsymm : ∀ u v : W1p0 volume openUnitDisk 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume openUnitDisk 2)
          (v : W1p volume openUnitDisk 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume openUnitDisk 2)
          (u : W1p volume openUnitDisk 2) :=
    fun _ _ ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  obtain ⟨s, basis, kappa, u, hbasis, _, _, hvalue, heig, _⟩ :=
    exists_hilbertBasis_forall_isDirichletEigenvalue hcoeff hcoercive Metric.isBounded_ball hsymm
  have hbe : ∀ e : s, basis e =
      (e : Lp ℝ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))) := by
    intro e
    rw [hbasis]
  suffices hrepr : ∀ e : s, ⟪f, (e : Lp ℝ 2 (volume.restrict
      (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))))⟫_ℝ = 0 by
    have hf0 : basis.repr f = 0 := by
      ext e
      rw [lp.coeFn_zero, Pi.zero_apply, basis.repr_apply_apply, real_inner_comm, hbe e]
      exact hrepr e
    exact basis.repr.injective (hf0.trans (map_zero _).symm)
  intro e
  have hu0 : u e ≠ 0 := fun h0 ↦ by
    have he0 :
        (e : Lp ℝ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))) = 0 := by
      rw [← hvalue e, h0, ZeroMemClass.coe_zero, ← W1p.valueL_apply, map_zero]
    exact basis.orthonormal.ne_zero e (by rw [hbe e, he0])
  obtain ⟨hκ_pos, g, α, β, hg_an, hug, hproj_cos, hproj_sin, hbd_zero, _⟩ :=
    exists_analytic_decomp_of_isDirichletEigenvalue_openUnitDisk hu0 (heig e)
  have hs_pos : 0 < Real.sqrt (kappa e) := Real.sqrt_pos.mpr hκ_pos
  have hcont_memLp {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : Continuous φ) :
      MemLp φ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have : IsFiniteMeasure (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by rw [Measure.restrict_apply_univ, coe_openUnitDisk]; exact measure_ball_lt_top⟩
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
        (r := (1 : ℝ))).exists_bound_of_continuousOn hφ.continuousOn
    exact MemLp.of_bound hφ.aestronglyMeasurable C
      (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun x hx ↦
        hC x (ball_subset_closedBall hx))
  have hpiece_mem (k : ℕ) :
      MemLp (diskHarmonicPiece (Real.sqrt (kappa e)) α β k) 2
        (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine hcont_memLp ?_
    have hpiece_eq : diskHarmonicPiece (Real.sqrt (kappa e)) α β k =
        if k = 0 then fun p ↦ (α 0 / (2 * π)) * Real.unitDiskBesselCosMode 0 (Real.sqrt (kappa e)) p
        else fun p ↦ (α k / π) * Real.unitDiskBesselCosMode k (Real.sqrt (kappa e)) p +
          (β k / π) * Real.unitDiskBesselSinMode k (Real.sqrt (kappa e)) p := by
      ext p; dsimp only [diskHarmonicPiece]; split_ifs <;> rfl
    rw [hpiece_eq]
    split_ifs
    · exact continuous_const.mul (Real.contDiff_unitDiskBesselCosMode 0 _).continuous
    · exact (continuous_const.mul (Real.contDiff_unitDiskBesselCosMode k _).continuous).add
        (continuous_const.mul (Real.contDiff_unitDiskBesselSinMode k _).continuous)
  let G_L2 (k : ℕ) : Lp ℝ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (hpiece_mem k).toLp (diskHarmonicPiece (Real.sqrt (kappa e)) α β k)
  have hcos_orth (k : ℕ) :
      α k * ∫ p in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        f p * Real.unitDiskBesselCosMode k (Real.sqrt (kappa e)) p = 0 := by
    by_cases hα : α k = 0
    · simp [hα]
    · have hJ0 : Real.besselJ (k : ℝ) (Real.sqrt (kappa e)) = 0 :=
        (mul_eq_zero.mp (hbd_zero k).1).resolve_left hα
      obtain ⟨m, hm, hm_eq⟩ :=
        (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero k hs_pos).mp hJ0
      rw [hm_eq, hcos k m hm, mul_zero]
  have hsin_orth (k : ℕ) :
      β k * ∫ p in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        f p * Real.unitDiskBesselSinMode k (Real.sqrt (kappa e)) p = 0 := by
    by_cases hβ : β k = 0
    · simp [hβ]
    · have hJ0 : Real.besselJ (k : ℝ) (Real.sqrt (kappa e)) = 0 :=
        (mul_eq_zero.mp (hbd_zero k).2).resolve_left hβ
      obtain ⟨m, hm, hm_eq⟩ :=
        (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero k hs_pos).mp hJ0
      rw [hm_eq, hsin k m hm, mul_zero]
  have hf_orth_G (k : ℕ) : ⟪f, G_L2 k⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun p ↦ inner ℝ (f p) (G_L2 k p))
        =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
        fun p ↦ f p * diskHarmonicPiece (Real.sqrt (kappa e)) α β k p := by
      filter_upwards [(hpiece_mem k).coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    dsimp only [diskHarmonicPiece]
    split_ifs with hk
    · subst hk
      simp_rw [show ∀ p,
          f p * (α 0 / (2 * π) * Real.unitDiskBesselCosMode 0 (Real.sqrt (kappa e)) p) =
            (2 * π)⁻¹ * (α 0 * (f p * Real.unitDiskBesselCosMode 0 (Real.sqrt (kappa e)) p)) from
        fun _ ↦ by ring]
      rw [integral_const_mul, integral_const_mul, hcos_orth 0, mul_zero]
    · have hint1 : IntegrableOn (fun p ↦ f p * Real.unitDiskBesselCosMode k (Real.sqrt (kappa e)) p)
          (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) volume :=
        (Lp.memLp f).integrable_mul
          (hcont_memLp (Real.contDiff_unitDiskBesselCosMode k _).continuous)
      have hint2 : IntegrableOn (fun p ↦ f p * Real.unitDiskBesselSinMode k (Real.sqrt (kappa e)) p)
          (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) volume :=
        (Lp.memLp f).integrable_mul
          (hcont_memLp (Real.contDiff_unitDiskBesselSinMode k _).continuous)
      simp_rw [show ∀ p, f p * ((α k / π) * Real.unitDiskBesselCosMode k (Real.sqrt (kappa e)) p +
            (β k / π) * Real.unitDiskBesselSinMode k (Real.sqrt (kappa e)) p) =
          π⁻¹ * (α k * (f p * Real.unitDiskBesselCosMode k (Real.sqrt (kappa e)) p)) +
            π⁻¹ * (β k * (f p * Real.unitDiskBesselSinMode k (Real.sqrt (kappa e)) p)) from
        fun _ ↦ by ring]
      rw [integral_add (hint1.const_mul _ |>.const_mul _) (hint2.const_mul _ |>.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hcos_orth k, hsin_orth k]
      ring
  have hG_orth {k l : ℕ} (hkl : k ≠ l) : ⟪G_L2 k, G_L2 l⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun p ↦ inner ℝ (G_L2 k p) (G_L2 l p))
        =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
        fun p ↦ diskHarmonicPiece (Real.sqrt (kappa e)) α β k p *
          diskHarmonicPiece (Real.sqrt (kappa e)) α β l p := by
      filter_upwards [(hpiece_mem k).coeFn_toLp, (hpiece_mem l).coeFn_toLp] with p hpk hpl
      rw [hpk, hpl, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae, coe_openUnitDisk,
      ← integral_indicator isOpen_ball.measurableSet]
    have hint_ind : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (fun p ↦ diskHarmonicPiece (Real.sqrt (kappa e)) α β k p *
          diskHarmonicPiece (Real.sqrt (kappa e)) α β l p)) volume := by
      rw [integrable_indicator_iff isOpen_ball.measurableSet]
      have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
          (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := coe_openUnitDisk.symm
      rw [hsub]
      exact (hpiece_mem k).integrable_mul (hpiece_mem l)
    rw [integral_eq_polar_euclideanFinTwo_zero_two_pi hint_ind]
    simp_rw [polarVec2D_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 0 < r) ↦ ?_
    by_cases hr1 : r < 1
    · have hind_eq : ∀ θ : ℝ,
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
            (fun p ↦ diskHarmonicPiece (Real.sqrt (kappa e)) α β k p *
              diskHarmonicPiece (Real.sqrt (kappa e)) α β l p)
            !₂[r * Real.cos θ, r * Real.sin θ] =
          diskHarmonicPiece (Real.sqrt (kappa e)) α β k !₂[r * Real.cos θ, r * Real.sin θ] *
            diskHarmonicPiece (Real.sqrt (kappa e)) α β l !₂[r * Real.cos θ, r * Real.sin θ] :=
        fun θ ↦ indicator_of_mem (by
          rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [hcs, Real.sqrt_sq hr.le]
          exact hr1) _
      simp_rw [hind_eq]
      rw [diskHarmonicPiece_orth_circle (Real.sqrt (kappa e)) α β hkl r, smul_zero]
    · have hind_eq : ∀ θ : ℝ,
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
            (fun p ↦ diskHarmonicPiece (Real.sqrt (kappa e)) α β k p *
              diskHarmonicPiece (Real.sqrt (kappa e)) α β l p)
            !₂[r * Real.cos θ, r * Real.sin θ] = 0 :=
        fun θ ↦ indicator_of_notMem (by
          rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [hcs, Real.sqrt_sq hr.le]
          exact hr1) _
      simp_rw [hind_eq, intervalIntegral.integral_zero, smul_zero]
  have hG_inner_e (k : ℕ) :
      ⟪(e : Lp ℝ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))),
        G_L2 k⟫_ℝ = ‖G_L2 k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have hae : (fun p ↦ inner ℝ
          ((e : Lp ℝ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))) p)
          (G_L2 k p))
        =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
        fun p ↦ g p * diskHarmonicPiece (Real.sqrt (kappa e)) α β k p := by
      filter_upwards [hug, (hpiece_mem k).coeFn_toLp] with p hpg hpk
      rw [← hvalue e, hpg, hpk, RCLike.inner_apply, conj_trivial, mul_comm]
    have hae2 : (fun p ↦ inner ℝ (G_L2 k p) (G_L2 k p))
        =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
        fun p ↦ diskHarmonicPiece (Real.sqrt (kappa e)) α β k p ^ 2 := by
      filter_upwards [(hpiece_mem k).coeFn_toLp] with p hpk
      rw [hpk, RCLike.inner_apply, conj_trivial, sq]
    rw [integral_congr_ae hae, integral_congr_ae hae2, coe_openUnitDisk,
      ← integral_indicator isOpen_ball.measurableSet,
      ← integral_indicator isOpen_ball.measurableSet]
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := coe_openUnitDisk.symm
    have hint1 : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (fun p ↦ g p * diskHarmonicPiece (Real.sqrt (kappa e)) α β k p)) volume := by
      rw [integrable_indicator_iff isOpen_ball.measurableSet, hsub]
      have hg_mem : MemLp g 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) :=
        (Lp.memLp (W1p.value (u e : W1p volume openUnitDisk 2))).ae_eq hug
      exact hg_mem.integrable_mul (hpiece_mem k)
    have hint2 : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (fun p ↦ diskHarmonicPiece (Real.sqrt (kappa e)) α β k p ^ 2)) volume := by
      rw [integrable_indicator_iff isOpen_ball.measurableSet, hsub]
      exact (hpiece_mem k).integrable_sq
    rw [integral_eq_polar_euclideanFinTwo_zero_two_pi hint1,
      integral_eq_polar_euclideanFinTwo_zero_two_pi hint2]
    simp_rw [polarVec2D_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    by_cases hr1 : r < 1
    · have hmem (θ : ℝ) : !₂[r * Real.cos θ, r * Real.sin θ] ∈
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
              = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hcs, Real.sqrt_sq hr.le]
        exact hr1
      simp_rw [indicator_of_mem (hmem _)]
      have hcd : ContDiff ℝ 2 (fun θ ↦ g !₂[r * Real.cos θ, r * Real.sin θ]) :=
        (hg_an.contDiffOn (by rw [coe_openUnitDisk]; exact isOpen_ball.uniqueDiffOn)).comp_contDiff
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
            (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp <;> fun_prop))
          (fun θ ↦ by rw [coe_openUnitDisk]; exact hmem θ)
      rw [diskHarmonicPiece_circle_inner_g
        (fun k ↦ hproj_cos k r ⟨by linarith, hr1⟩)
        (fun k ↦ hproj_sin k r ⟨by linarith, hr1⟩) hcd.continuous k]
    · have hnot (θ : ℝ) : !₂[r * Real.cos θ, r * Real.sin θ] ∉
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
              = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hcs, Real.sqrt_sq hr.le]
        exact hr1
      simp_rw [indicator_of_notMem (hnot _)]
  let P (N : ℕ) : Lp ℝ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ∑ k ∈ Finset.range N, G_L2 k
  have hP_norm_sq (N : ℕ) : ‖P N‖ ^ 2 = ∑ k ∈ Finset.range N, ‖G_L2 k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [real_inner_self_eq_norm_sq]
    · intro l _ hlk; exact hG_orth hlk.symm
    · intro hk; exact absurd hk_mem hk
  have hbessel_le (N : ℕ) :
      ∑ k ∈ Finset.range N, ‖G_L2 k‖ ^ 2 ≤
        ‖(e : Lp ℝ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))))‖ ^ 2 := by
    have hnn : 0 ≤
        ‖(e : Lp ℝ 2 (volume.restrict
          (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))) - P N‖ ^ 2 :=
      sq_nonneg _
    rw [norm_sub_sq_real, inner_sum] at hnn
    have hsum_e : ∑ k ∈ Finset.range N,
        ⟪(e : Lp ℝ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))), G_L2 k⟫_ℝ =
        ∑ k ∈ Finset.range N, ‖G_L2 k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ hG_inner_e k
    rw [hsum_e, hP_norm_sq] at hnn
    linarith
  have hsumm_norm : Summable (fun k : ℕ ↦ ‖G_L2 k‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hbessel_le
  have hP_cauchy : CauchySeq P := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hsumm_norm.hasSum.tendsto_sum_nat.cauchySeq
      (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    wlog hmn : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hdiff : P m - P n = ∑ k ∈ Finset.Ico n m, G_L2 k := by
      dsimp only [P]
      rw [← Finset.sum_range_add_sum_Ico G_L2 hmn, add_sub_cancel_left]
    have hdiff_sq : dist (P m) (P n) ^ 2 =
        dist (∑ k ∈ Finset.range m, ‖G_L2 k‖ ^ 2) (∑ k ∈ Finset.range n, ‖G_L2 k‖ ^ 2) := by
      rw [dist_eq_norm, hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
      have horth_ico : ∑ k ∈ Finset.Ico n m, ⟪G_L2 k, ∑ l ∈ Finset.Ico n m, G_L2 l⟫_ℝ =
          ∑ k ∈ Finset.Ico n m, ‖G_L2 k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
        rw [inner_sum, Finset.sum_eq_single k]
        · rw [real_inner_self_eq_norm_sq]
        · intro l _ hlk; exact hG_orth hlk.symm
        · intro hk; exact absurd hk_mem hk
      rw [horth_ico, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hmn) fun _ _ _ ↦ sq_nonneg _)),
        ← Finset.sum_range_add_sum_Ico (fun k ↦ ‖G_L2 k‖ ^ 2) hmn, add_sub_cancel_left]
    have hlt := hN₀ m hm n hn
    rw [← hdiff_sq] at hlt
    nlinarith [dist_nonneg (x := P m) (y := P n)]
  obtain ⟨S_L2, hS_tend⟩ := cauchySeq_tendsto_of_complete hP_cauchy
  have hS_eq_e : S_L2 = e := by
    obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hS_tend).exists_seq_tendsto_ae
    have hP_ae (N : ℕ) : (P N : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
        fun p ↦ ∑ k ∈ Finset.range N, diskHarmonicPiece (Real.sqrt (kappa e)) α β k p := by
      dsimp only [P]
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact Lp.coeFn_zero ℝ 2 _
      | succ N ih =>
        rw [Finset.sum_range_succ]
        filter_upwards [ih, (hpiece_mem N).coeFn_toLp,
          Lp.coeFn_add (∑ k ∈ Finset.range N, G_L2 k) (G_L2 N)] with p hp1 hp2 hp3
        rw [hp3, Pi.add_apply, hp1, hp2, Finset.sum_range_succ]
    have hall_ae : ∀ᵐ p ∂volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ N : ℕ, (P N : EuclideanSpace ℝ (Fin 2) → ℝ) p =
          ∑ k ∈ Finset.range N, diskHarmonicPiece (Real.sqrt (kappa e)) α β k p :=
      ae_all_iff.mpr hP_ae
    have hne0_ae :
        ∀ᵐ p ∂volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))), p ≠ 0 := by
      have hset : {a : EuclideanSpace ℝ (Fin 2) | ¬a ≠ 0} = {0} := by ext x; simp
      rw [ae_iff, hset]
      exact measure_singleton 0
    refine Lp.ext ?_
    filter_upwards [hφ_ae, hall_ae, hug, ae_restrict_mem isOpen_ball.measurableSet, hne0_ae] with
      p hp_lim hp_sum hpg hp_mem hp0
    have hr_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hr_lt : ‖p‖ < 1 := by simpa [coe_openUnitDisk] using hp_mem
    let θp : ℝ := Complex.arg (⟨p 0, p 1⟩ : ℂ)
    have hpol_p : !₂[‖p‖ * Real.cos θp, ‖p‖ * Real.sin θp] = p := by
      have hnorm_c : ‖(⟨p 0, p 1⟩ : ℂ)‖ = ‖p‖ := by
        rw [Complex.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Complex.normSq_apply, Real.norm_eq_abs, sq]
      ext i; fin_cases i
      · simpa [θp, hnorm_c] using Complex.norm_mul_cos_arg (⟨p 0, p 1⟩ : ℂ)
      · simpa [θp, hnorm_c] using Complex.norm_mul_sin_arg (⟨p 0, p 1⟩ : ℂ)
    have hcd_p : ContDiff ℝ 2 (fun φ ↦ g !₂[‖p‖ * Real.cos φ, ‖p‖ * Real.sin φ]) :=
      (hg_an.contDiffOn (by rw [coe_openUnitDisk]; exact isOpen_ball.uniqueDiffOn)).comp_contDiff
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
          (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp <;> fun_prop))
        (fun φ ↦ by
          rw [coe_openUnitDisk, mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have hcs : (‖p‖ * Real.cos φ) ^ 2 + (‖p‖ * Real.sin φ) ^ 2 = ‖p‖ ^ 2 := by
            calc (‖p‖ * Real.cos φ) ^ 2 + (‖p‖ * Real.sin φ) ^ 2
                = ‖p‖ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
              _ = ‖p‖ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [hcs, Real.sqrt_sq hr_pos.le]
          exact hr_lt)
    have hpt_tend : Tendsto (fun m : ℕ ↦ (P (φ m) : EuclideanSpace ℝ (Fin 2) → ℝ) p) atTop
        (𝓝 (g p)) := by
      have h1 := (sum_diskHarmonicPiece_tendsto_of_smooth (θ := θp)
        (fun k ↦ hproj_cos k ‖p‖ ⟨by linarith, hr_lt⟩)
        (fun k ↦ hproj_sin k ‖p‖ ⟨by linarith, hr_lt⟩) hcd_p).comp
        hφ_mono.tendsto_atTop
      rw [hpol_p] at h1
      exact h1.congr fun m ↦ (hp_sum (φ m)).symm
    have hS_gp : S_L2 p = g p := tendsto_nhds_unique hp_lim hpt_tend
    rw [hS_gp, ← hvalue e, hpg]
  have hinner_S : ⟪f, S_L2⟫_ℝ = 0 := by
    have htend_in : Tendsto (fun N : ℕ ↦ ⟪f, P N⟫_ℝ) atTop (𝓝 ⟪f, S_L2⟫_ℝ) :=
      ((innerSL ℝ f).continuous.tendsto S_L2).comp hS_tend
    have hzero_N : ∀ N : ℕ, ⟪f, P N⟫_ℝ = 0 := fun N ↦ by
      dsimp only [P]
      rw [inner_sum]
      exact Finset.sum_eq_zero fun k _ ↦ hf_orth_G k
    simp_rw [hzero_N] at htend_in
    exact tendsto_nhds_unique htend_in tendsto_const_nhds
  rwa [hS_eq_e] at hinner_S

end UnitDiskCompleteness

end CylinderSpectrum

end
