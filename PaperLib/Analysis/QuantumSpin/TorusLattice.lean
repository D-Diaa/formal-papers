/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Torus Lattice, Dual Torus Fourier Inversion, Laplacian & Plane Reflections

Discrete `d`-dimensional torus geometry, dual Brillouin-zone Fourier analysis, periodized
couplings, discrete torus Laplacians, and hyperplane reflections:

* `QuantumSpin.TorusSite`, `QuantumSpin.dualAngle`, `QuantumSpin.dualSite`: sites on
  `(ℤ / ℓℤ)^d` and dual Brillouin-zone momenta in `(-π, π]^d`.
* `QuantumSpin.sum_exp_dualSite_sub_mul`, `QuantumSpin.torusFourier_inversion`: discrete
  torus Fourier orthogonality and inversion.
* `QuantumSpin.periodicCoupling`, `QuantumSpin.torusLaplacian`,
  `QuantumSpin.inner_neg_torusLaplacian`, `QuantumSpin.torusLaplacian_cos`: periodized
  couplings, discrete Laplacian, summation by parts, and cosine eigenfunction identity.
* `QuantumSpin.torusReflect`, `QuantumSpin.torusRightPred`, `QuantumSpin.TorusHalf`,
  `QuantumSpin.torusSiteEquivSumHalf`: hyperplane reflections and half-torus decomposition.
-/

@[expose] public section

noncomputable section

open Complex
open scoped BigOperators

namespace QuantumSpin

/-- Sites of a `d`-dimensional discrete torus of side length `ℓ`. -/
abbrev TorusSite (d ℓ : ℕ) := Fin d → Fin ℓ

/-- Dual Brillouin-zone angle associated with mode `m : Fin ℓ`. -/
def dualAngle (ℓ : ℕ) (m : Fin ℓ) : ℝ :=
  2 * Real.pi / (ℓ : ℝ) * (((m : ℕ) : ℝ) + 1 - ((ℓ / 2 : ℕ) : ℝ))

/-- Definitional equation for `dualAngle`. -/
theorem dualAngle_def (ℓ : ℕ) (m : Fin ℓ) :
    dualAngle ℓ m = 2 * Real.pi / (ℓ : ℝ) * (((m : ℕ) : ℝ) + 1 - ((ℓ / 2 : ℕ) : ℝ)) :=
  rfl

/-- Dual torus momentum vector associated with `m : TorusSite d ℓ`. -/
def dualSite (d ℓ : ℕ) (m : TorusSite d ℓ) : Fin d → ℝ :=
  fun j ↦ dualAngle ℓ (m j)

@[simp]
theorem dualSite_apply (d ℓ : ℕ) (m : TorusSite d ℓ) (j : Fin d) :
    dualSite d ℓ m j = dualAngle ℓ (m j) :=
  rfl

/-- For even side length `ℓ = 2 * h` (`0 < h`), every dual angle lies in `(-π, π]`. -/
theorem dualAngle_mem_Ioc {h : ℕ} (hh : 0 < h) (m : Fin (2 * h)) :
    -Real.pi < dualAngle (2 * h) m ∧ dualAngle (2 * h) m ≤ Real.pi := by
  dsimp only [dualAngle]
  rw [Nat.mul_div_right h (by decide)]
  have hm_lt : (m : ℕ) < 2 * h := m.isLt
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hm_le : ((m : ℕ) : ℝ) + 1 ≤ 2 * (h : ℝ) := by
    exact_mod_cast (by omega : (m : ℕ) + 1 ≤ 2 * h)
  have hm_nonneg : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcoeff_pos : 0 < 2 * Real.pi / ((2 * h : ℕ) : ℝ) := by positivity
  constructor
  · calc -Real.pi
        = 2 * Real.pi / ((2 * h : ℕ) : ℝ) * (-(h : ℝ)) := by push_cast; field_simp
      _ < 2 * Real.pi / ((2 * h : ℕ) : ℝ) * (((m : ℕ) : ℝ) + 1 - (h : ℝ)) :=
        mul_lt_mul_of_pos_left (by linarith) hcoeff_pos
  · calc 2 * Real.pi / ((2 * h : ℕ) : ℝ) * (((m : ℕ) : ℝ) + 1 - (h : ℝ))
        ≤ 2 * Real.pi / ((2 * h : ℕ) : ℝ) * (h : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) hcoeff_pos.le
      _ = Real.pi := by push_cast; field_simp

/-- Explicit dual index corresponding to the zero momentum `0 : Fin d → ℝ`. -/
def dualZeroIdx (d h : ℕ) (hh : 0 < h) : TorusSite d (2 * h) :=
  fun _ ↦ ⟨h - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hh zero_lt_one) (Nat.le_mul_of_pos_left h two_pos)⟩

/-- The dual momentum at `dualZeroIdx` vanishes identically. -/
@[simp]
theorem dualSite_zero_idx {d h : ℕ} (hh : 0 < h) :
    dualSite d (2 * h) (dualZeroIdx d h hh) = 0 := by
  ext j
  simp only [dualSite_apply, dualZeroIdx, dualAngle, Nat.mul_div_cancel_left h two_pos,
    Pi.zero_apply]
  have h2 : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by exact_mod_cast Nat.sub_add_cancel hh
  rw [show (((h - 1 : ℕ) : ℝ) + 1 - (h : ℝ)) = 0 by linarith, mul_zero]

/-- Explicit dual index corresponding to the corner momentum `fun _ ↦ π`. -/
def dualPiIdx (d h : ℕ) (hh : 0 < h) : TorusSite d (2 * h) :=
  fun _ ↦ ⟨2 * h - 1, Nat.sub_lt (Nat.mul_pos two_pos hh) zero_lt_one⟩

/-- The dual momentum at `dualPiIdx` equals `π` in every coordinate. -/
@[simp]
theorem dualSite_pi_idx {d h : ℕ} (hh : 0 < h) :
    dualSite d (2 * h) (dualPiIdx d h hh) = fun _ ↦ Real.pi := by
  ext j
  simp only [dualSite_apply, dualPiIdx, dualAngle, Nat.mul_div_cancel_left h two_pos]
  have h2 : ((2 * h - 1 : ℕ) : ℝ) + 1 = ((2 * h : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.mul_pos two_pos hh)
  push_cast at h2 ⊢
  rw [show (((2 * h - 1 : ℕ) : ℝ) + 1 - (h : ℝ)) = (h : ℝ) by linarith]
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  field_simp

/-- Shifting a dual mode `m : Fin (2 * h)` by `h` modulo `2 * h` shifts `dualAngle` by `±π`. -/
theorem dualAngle_add_half {h : ℕ} (hh : 0 < h) (m : Fin (2 * h)) :
    dualAngle (2 * h) (m + ⟨h, (Nat.lt_mul_iff_one_lt_left hh).2 one_lt_two⟩) =
      if (m : ℕ) < h then dualAngle (2 * h) m + Real.pi else dualAngle (2 * h) m - Real.pi := by
  have hdiv : (2 * h) / 2 = h := Nat.mul_div_cancel_left h two_pos
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hm_lt : (m : ℕ) < 2 * h := m.isLt
  have hval : ((m + ⟨h, (Nat.lt_mul_iff_one_lt_left hh).2 one_lt_two⟩ : Fin (2 * h)) : ℕ) =
      ((m : ℕ) + h) % (2 * h) := rfl
  split_ifs with hmh
  · have hmod : ((m : ℕ) + h) % (2 * h) = (m : ℕ) + h := Nat.mod_eq_of_lt (by omega)
    dsimp only [dualAngle]
    rw [hdiv, hval, hmod]
    push_cast; field_simp; ring
  · have hge : h ≤ (m : ℕ) := Nat.le_of_not_lt hmh
    have hmod : ((m : ℕ) + h) % (2 * h) = (m : ℕ) - h := by
      have hsub : ((m : ℕ) + h) = ((m : ℕ) - h) + 2 * h := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    dsimp only [dualAngle]
    rw [hdiv, hval, hmod, Nat.cast_sub hge]
    push_cast; field_simp; ring

/-- Shifting a dual momentum vector by `h` in every coordinate shifts each component by `±π`. -/
theorem dualSite_add_half {d h : ℕ} (hh : 0 < h) (m : TorusSite d (2 * h)) :
    dualSite d (2 * h) (m + fun _ ↦ ⟨h, (Nat.lt_mul_iff_one_lt_left hh).2 one_lt_two⟩) =
      fun j ↦ if (m j : ℕ) < h then dualSite d (2 * h) m j + Real.pi
        else dualSite d (2 * h) m j - Real.pi := by
  ext j; exact dualAngle_add_half hh (m j)

private lemma sum_exp_dualAngle_sub_mul {ℓ : ℕ} (hℓ : 0 < ℓ) (u v : Fin ℓ) :
    ∑ a : Fin ℓ, Complex.exp (Complex.I * ((dualAngle ℓ u - dualAngle ℓ v : ℝ) : ℂ) * (a : ℂ)) =
      if u = v then (ℓ : ℂ) else 0 := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hdiff : ((dualAngle ℓ u - dualAngle ℓ v : ℝ) : ℂ) =
      2 * Real.pi * (((u : ℕ) : ℂ) - ((v : ℕ) : ℂ)) / (ℓ : ℂ) := by
    dsimp only [dualAngle]; push_cast; field_simp; ring
  let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (((u : ℕ) : ℂ) - ((v : ℕ) : ℂ)) / (ℓ : ℂ)))
  have hterm : ∀ a : Fin ℓ,
      Complex.exp (Complex.I * ((dualAngle ℓ u - dualAngle ℓ v : ℝ) : ℂ) * (a : ℂ)) =
        ζ ^ (a : ℕ) := fun a ↦ by
    rw [hdiff, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun a ↦ ζ ^ a)]
  have hpow : ζ ^ ℓ = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hexp : (ℓ : ℂ) * (Complex.I * (2 * Real.pi * (((u : ℕ) : ℂ) - ((v : ℕ) : ℂ)) / (ℓ : ℂ))) =
        (((u : ℤ) - (v : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with huv
  · subst huv; simp [ζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
      have h_eq : (((u : ℕ) : ℂ) - ((v : ℕ) : ℂ)) = (k : ℂ) * (ℓ : ℂ) := by
        have h1' : (((u : ℕ) : ℂ) - ((v : ℕ) : ℂ)) / (ℓ : ℂ) = (k : ℂ) := by
          calc (((u : ℕ) : ℂ) - ((v : ℕ) : ℂ)) / (ℓ : ℂ)
              = (Complex.I * (2 * Real.pi * (((u : ℕ) : ℂ) - ((v : ℕ) : ℂ)) / (ℓ : ℂ))) /
                  (2 * Real.pi * Complex.I) := by field_simp
            _ = ((k : ℂ) * (2 * Real.pi * Complex.I)) / (2 * Real.pi * Complex.I) := by rw [hk]
            _ = (k : ℂ) := by field_simp
        calc (((u : ℕ) : ℂ) - ((v : ℕ) : ℂ))
            = ((((u : ℕ) : ℂ) - ((v : ℕ) : ℂ)) / (ℓ : ℂ)) * (ℓ : ℂ) := by field_simp
          _ = (k : ℂ) * (ℓ : ℂ) := by rw [h1']
      have hint : ((u : ℕ) : ℤ) - ((v : ℕ) : ℤ) = k * (ℓ : ℤ) := by exact_mod_cast h_eq
      have hu_lt : (u : ℕ) < ℓ := u.isLt
      have hv_lt : (v : ℕ) < ℓ := v.isLt
      have hk0 : k = 0 := by nlinarith
      subst hk0
      exact huv (Fin.ext (by omega))
    rw [geom_sum_eq hζ_ne, hpow, sub_self, zero_div]

/-- **Discrete Torus Fourier Orthogonality**: summing the character
`x ↦ exp (i ∑ j, (dualSite d ℓ m j - dualSite d ℓ m' j) * x j)` over `x : TorusSite d ℓ`
yields `ℓ ^ d` when `m = m'` and `0` otherwise. -/
theorem sum_exp_dualSite_sub_mul (d ℓ : ℕ) (m m' : TorusSite d ℓ) :
    ∑ x : TorusSite d ℓ,
      Complex.exp (Complex.I * ∑ j : Fin d, ((dualSite d ℓ m j - dualSite d ℓ m' j : ℝ) : ℂ) *
        (x j : ℂ)) =
      if m = m' then (ℓ ^ d : ℂ) else 0 := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · rcases eq_or_ne d 0 with rfl | hd0
    · simp [Subsingleton.elim m m']
    · exact Fin.elim0 (m ⟨0, Nat.pos_of_ne_zero hd0⟩)
  · have hℓ : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
    have hterm : ∀ x : TorusSite d ℓ,
        Complex.exp (Complex.I * ∑ j : Fin d,
          ((dualSite d ℓ m j - dualSite d ℓ m' j : ℝ) : ℂ) * (x j : ℂ)) =
          ∏ j : Fin d, Complex.exp
            (Complex.I * ((dualAngle ℓ (m j) - dualAngle ℓ (m' j) : ℝ) : ℂ) * (x j : ℂ)) := by
      intro x
      simp only [dualSite_apply, Finset.mul_sum, Complex.exp_sum, mul_assoc]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun j (a : Fin ℓ) ↦
      Complex.exp (Complex.I * ((dualAngle ℓ (m j) - dualAngle ℓ (m' j) : ℝ) : ℂ) * (a : ℂ)))]
    simp_rw [sum_exp_dualAngle_sub_mul hℓ]
    split_ifs with hmm'
    · subst hmm'; simp
    · have hex : ∃ j : Fin d, m j ≠ m' j := by
        by_contra h; push Not at h; exact hmm' (funext h)
      obtain ⟨j₀, hj₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

private lemma sum_exp_dualAngle_mul_sub {ℓ : ℕ} (hℓ : 0 < ℓ) (a b : Fin ℓ) :
    ∑ q : Fin ℓ, Complex.exp (Complex.I * (dualAngle ℓ q : ℂ) * ((a : ℂ) - (b : ℂ))) =
      if a = b then (ℓ : ℂ) else 0 := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  let c : ℂ := Complex.exp (Complex.I * (2 * Real.pi / (ℓ : ℂ) *
    (1 - ((ℓ / 2 : ℕ) : ℂ)) * ((a : ℂ) - (b : ℂ))))
  let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((a : ℂ) - (b : ℂ)) / (ℓ : ℂ)))
  have hterm : ∀ q : Fin ℓ,
      Complex.exp (Complex.I * (dualAngle ℓ q : ℂ) * ((a : ℂ) - (b : ℂ))) =
        c * ζ ^ (q : ℕ) := fun q ↦ by
    dsimp only [c, ζ, dualAngle]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun q ↦ ζ ^ q)]
  split_ifs with hab
  · subst hab; simp [c, ζ]
  · have hpow : ζ ^ ℓ = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hexp : (ℓ : ℂ) * (Complex.I * (2 * Real.pi * ((a : ℂ) - (b : ℂ)) / (ℓ : ℂ))) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
      have h_eq : ((a : ℂ) - (b : ℂ)) = (k : ℂ) * (ℓ : ℂ) := by
        have h1' : ((a : ℂ) - (b : ℂ)) / (ℓ : ℂ) = (k : ℂ) := by
          calc ((a : ℂ) - (b : ℂ)) / (ℓ : ℂ)
              = (Complex.I * (2 * Real.pi * ((a : ℂ) - (b : ℂ)) / (ℓ : ℂ))) /
                  (2 * Real.pi * Complex.I) := by field_simp
            _ = ((k : ℂ) * (2 * Real.pi * Complex.I)) / (2 * Real.pi * Complex.I) := by rw [hk]
            _ = (k : ℂ) := by field_simp
        calc ((a : ℂ) - (b : ℂ))
            = (((a : ℂ) - (b : ℂ)) / (ℓ : ℂ)) * (ℓ : ℂ) := by field_simp
          _ = (k : ℂ) * (ℓ : ℂ) := by rw [h1']
      have hint : ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) = k * (ℓ : ℤ) := by exact_mod_cast h_eq
      have ha_lt : (a : ℕ) < ℓ := a.isLt
      have hb_lt : (b : ℕ) < ℓ := b.isLt
      have hk0 : k = 0 := by nlinarith
      subst hk0
      exact hab (Fin.ext (by omega))
    rw [geom_sum_eq hζ_ne, hpow, sub_self, zero_div, mul_zero]

/-- **Discrete Torus Fourier Inversion**: any function `f : TorusSite d ℓ → ℂ` (`0 < ℓ`) is
reconstructed from its dual-torus Fourier coefficients. -/
theorem torusFourier_inversion {d ℓ : ℕ} (hℓ : 0 < ℓ) (f : TorusSite d ℓ → ℂ)
    (x : TorusSite d ℓ) :
    ((ℓ : ℂ) ^ d)⁻¹ * ∑ m : TorusSite d ℓ,
      (∑ y : TorusSite d ℓ, f y * Complex.exp
        (-Complex.I * ∑ j : Fin d, (dualSite d ℓ m j : ℂ) * (y j : ℂ))) *
      Complex.exp (Complex.I * ∑ j : Fin d, (dualSite d ℓ m j : ℂ) * (x j : ℂ)) = f x := by
  have hexp : ∀ (m y : TorusSite d ℓ),
      f y * Complex.exp (-Complex.I * ∑ j : Fin d, (dualSite d ℓ m j : ℂ) * (y j : ℂ)) *
        Complex.exp (Complex.I * ∑ j : Fin d, (dualSite d ℓ m j : ℂ) * (x j : ℂ)) =
      f y * ∏ j : Fin d,
        Complex.exp (Complex.I * (dualAngle ℓ (m j) : ℂ) * ((x j : ℂ) - (y j : ℂ))) := by
    intro m y
    rw [mul_assoc, ← Complex.exp_add]
    congr 1
    rw [← Complex.exp_sum]
    congr 1
    simp only [dualSite_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [Finset.sum_mul, hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ y : TorusSite d ℓ,
      (∑ m : TorusSite d ℓ, f y * ∏ j : Fin d,
        Complex.exp (Complex.I * (dualAngle ℓ (m j) : ℂ) * ((x j : ℂ) - (y j : ℂ)))) =
      if x = y then f x * (ℓ : ℂ) ^ d else 0 := fun y ↦ by
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun j (q : Fin ℓ) ↦
      Complex.exp (Complex.I * (dualAngle ℓ q : ℂ) * ((x j : ℂ) - (y j : ℂ))))]
    simp_rw [sum_exp_dualAngle_mul_sub hℓ]
    split_ifs with hxy
    · subst hxy; simp
    · have hex : ∃ j : Fin d, x j ≠ y j := by
        by_contra h; push Not at h; exact hxy (funext h)
      obtain ⟨j₀, hj₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
  simp [hinner]
  have hpow0 : (ℓ : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hℓ.ne')
  field_simp

/-- Periodized coupling on `TorusSite d ℓ` obtained by summing a lattice interaction
`J : (Fin d → ℤ) → ℝ` over `ℓ`-periodic translates. -/
def periodicCoupling (d ℓ : ℕ) (J : (Fin d → ℤ) → ℝ) (x : TorusSite d ℓ) : ℝ :=
  ∑' z : Fin d → ℤ, J (fun j ↦ (x j : ℤ) + (ℓ : ℤ) * z j)

/-- Definitional equation for `periodicCoupling`. -/
theorem periodicCoupling_def (d ℓ : ℕ) (J : (Fin d → ℤ) → ℝ) (x : TorusSite d ℓ) :
    periodicCoupling d ℓ J x = ∑' z : Fin d → ℤ, J (fun j ↦ (x j : ℤ) + (ℓ : ℤ) * z j) :=
  rfl

/-- If `J : (Fin d → ℤ) → ℝ` is summable and `0 < ℓ`, then the periodized series defining
`periodicCoupling d ℓ J x` is summable for every torus site `x`. -/
theorem summable_periodicCoupling_of_summable {d ℓ : ℕ} (hℓ : 0 < ℓ)
    {J : (Fin d → ℤ) → ℝ} (hJ : Summable J) (x : TorusSite d ℓ) :
    Summable (fun z : Fin d → ℤ ↦ J (fun j ↦ (x j : ℤ) + (ℓ : ℤ) * z j)) := by
  refine hJ.comp_injective fun z₁ z₂ h ↦ ?_
  ext j
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hℓ.ne') (add_left_cancel (congr_fun h j))

/-- Evenness of `J` implies reflection symmetry `periodicCoupling d ℓ J (-x) =
periodicCoupling d ℓ J x` on `TorusSite d ℓ` (`0 < ℓ`). -/
theorem periodicCoupling_neg {d ℓ : ℕ} (hℓ : 0 < ℓ) {J : (Fin d → ℤ) → ℝ}
    (hJ : ∀ z, J (-z) = J z) (x : TorusSite d ℓ) :
    let : NeZero ℓ := ⟨hℓ.ne'⟩
    periodicCoupling d ℓ J (-x) = periodicCoupling d ℓ J x := by
  let : NeZero ℓ := ⟨hℓ.ne'⟩
  let σ : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun z j ↦ if (x j : ℕ) = 0 then -z j else -(z j + 1)
      invFun := fun z j ↦ if (x j : ℕ) = 0 then -z j else -(z j + 1)
      left_inv := fun z ↦ by ext j; dsimp only; split_ifs <;> ring
      right_inv := fun z ↦ by ext j; dsimp only; split_ifs <;> ring }
  dsimp only [periodicCoupling]
  rw [← σ.tsum_eq]
  refine tsum_congr fun z ↦ ?_
  rw [← hJ]
  congr 1
  ext j
  dsimp only [σ, Pi.neg_apply]
  have hlt : (x j : ℕ) < ℓ := (x j).isLt
  rw [Fin.val_neg]
  by_cases h0 : (x j : ℕ) = 0
  · have h0' : x j = 0 := Fin.ext h0
    simp [h0']
  · have h0' : x j ≠ 0 := fun h ↦ h0 (by simp [h])
    simp [h0', Int.natCast_sub hlt.le]
    ring

/-- Discrete torus Laplacian associated with lattice coupling `J₃ : (Fin d → ℤ) → ℝ`. -/
def torusLaplacian (d ℓ : ℕ) (J₃ : (Fin d → ℤ) → ℝ) (v : TorusSite d ℓ → ℝ)
    (x : TorusSite d ℓ) : ℝ :=
  ∑ y : TorusSite d ℓ, periodicCoupling d ℓ J₃ (x - y) * (v y - v x)

/-- **Discrete Summation by Parts on the Torus**: for even `J₃` and `0 < ℓ`, the quadratic form
of `-torusLaplacian d ℓ J₃` equals `(1 / 2) ∑ x y, J_per(x - y) (u x - u y) (v x - v y)`. -/
theorem inner_neg_torusLaplacian {d ℓ : ℕ} (hℓ : 0 < ℓ) {J₃ : (Fin d → ℤ) → ℝ}
    (hJ : ∀ z, J₃ (-z) = J₃ z) (u v : TorusSite d ℓ → ℝ) :
    ∑ x : TorusSite d ℓ, u x * (-torusLaplacian d ℓ J₃ v x) =
      (1 / 2 : ℝ) * ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
        periodicCoupling d ℓ J₃ (x - y) * (u x - u y) * (v x - v y) := by
  let : NeZero ℓ := ⟨hℓ.ne'⟩
  have h1 : ∑ x : TorusSite d ℓ, u x * (-torusLaplacian d ℓ J₃ v x) =
      ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
        periodicCoupling d ℓ J₃ (x - y) * u x * (v x - v y) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [torusLaplacian, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; ring
  have h2 : ∑ x : TorusSite d ℓ, u x * (-torusLaplacian d ℓ J₃ v x) =
      -∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
        periodicCoupling d ℓ J₃ (x - y) * u y * (v x - v y) := by
    rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hneg : periodicCoupling d ℓ J₃ (y - x) = periodicCoupling d ℓ J₃ (x - y) := by
      rw [show y - x = -(x - y) from (neg_sub x y).symm]
      exact periodicCoupling_neg hℓ hJ (x - y)
    rw [hneg]; ring
  have hsum : ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
      periodicCoupling d ℓ J₃ (x - y) * (u x - u y) * (v x - v y) =
      2 * ∑ x : TorusSite d ℓ, u x * (-torusLaplacian d ℓ J₃ v x) := by
    have hexp : ∀ x y : TorusSite d ℓ,
        periodicCoupling d ℓ J₃ (x - y) * (u x - u y) * (v x - v y) =
          periodicCoupling d ℓ J₃ (x - y) * u x * (v x - v y) +
            (-(periodicCoupling d ℓ J₃ (x - y) * u y * (v x - v y))) := fun x y ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← h1, ← h2]
    ring
  linarith

private lemma natCast_mod_eq_sub_mul_div (a b : ℕ) :
    ((a % b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) * ((a / b : ℕ) : ℤ) := by
  have h := Nat.mod_add_div a b
  omega

private lemma mod_two_mul_eq_sub (A B m : ℕ) (hBA : B ≤ A) :
    (((A - B) % (2 * m) : ℕ) : ℤ) =
      (A : ℤ) - (B : ℤ) - 2 * (m : ℤ) * (((A - B) / (2 * m) : ℕ) : ℤ) := by
  have h : (((A - B) % (2 * m) + 2 * m * ((A - B) / (2 * m)) : ℕ) : ℤ) =
      ((A - B : ℕ) : ℤ) := congrArg Nat.cast (Nat.mod_add_div (A - B) (2 * m))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_sub hBA] at h
  linarith

/-- Congruence modulo `2 * π` between `dualSite d ℓ m (x - z)` and
`dualSite d ℓ m x - dualSite d ℓ m z`. -/
theorem dualSite_sub_eq_mod_two_pi {d ℓ : ℕ} (hℓ : 0 < ℓ) (m x z : TorusSite d ℓ) :
    ∃ k : ℤ, ∑ j : Fin d, dualSite d ℓ m j * (((x - z) j : ℕ) : ℝ) =
      (∑ j : Fin d, dualSite d ℓ m j * ((x j : ℕ) : ℝ)) -
        (∑ j : Fin d, dualSite d ℓ m j * ((z j : ℕ) : ℝ)) + 2 * Real.pi * (k : ℝ) := by
  let : NeZero ℓ := ⟨hℓ.ne'⟩
  have hcoord : ∀ j : Fin d, ∃ q : ℤ,
      dualSite d ℓ m j * (((x - z) j : ℕ) : ℝ) =
        dualSite d ℓ m j * ((x j : ℕ) : ℝ) - dualSite d ℓ m j * ((z j : ℕ) : ℝ) +
          2 * Real.pi * (q : ℝ) := fun j ↦ by
    have hval : (((x - z) j : ℕ) : ℤ) =
        ((x j : ℕ) : ℤ) - ((z j : ℕ) : ℤ) +
          (ℓ : ℤ) * (1 - (((ℓ - (z j : ℕ) + (x j : ℕ)) / ℓ : ℕ) : ℤ)) := by
      change (((x j - z j : Fin ℓ) : ℕ) : ℤ) = _
      rw [Fin.val_sub, natCast_mod_eq_sub_mul_div]
      have hle : (z j : ℕ) ≤ ℓ := (z j).isLt.le
      rw [Nat.cast_add, Int.natCast_sub hle]
      ring
    let n : ℤ := ((m j : ℕ) : ℤ) + 1 - ((ℓ / 2 : ℕ) : ℤ)
    refine ⟨n * (1 - (((ℓ - (z j : ℕ) + (x j : ℕ)) / ℓ : ℕ) : ℤ)), ?_⟩
    have hcast_x : (((x - z) j : ℕ) : ℝ) =
        ((x j : ℕ) : ℝ) - ((z j : ℕ) : ℝ) +
          (ℓ : ℝ) * ((1 - (((ℓ - (z j : ℕ) + (x j : ℕ)) / ℓ : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hval
    have hn_cast : (n : ℝ) = ((m j : ℕ) : ℝ) + 1 - ((ℓ / 2 : ℕ) : ℝ) := by
      dsimp only [n]; push_cast; rfl
    have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    dsimp only [dualSite_apply, dualAngle]
    rw [hcast_x, ← hn_cast]
    push_cast; field_simp
  choose q hq using hcoord
  refine ⟨∑ j : Fin d, q j, ?_⟩
  simp_rw [hq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast; rfl

/-- **Fourier Eigenvalue Identity for the Discrete Torus Laplacian**: for even `J₃` and `0 < ℓ`,
cosine plane waves `x ↦ cos (∑ j, dualSite d ℓ m j * x j)` are eigenfunctions of
`torusLaplacian d ℓ J₃` with eigenvalue `-∑ y, J_per(y) (1 - cos (∑ j, dualSite d ℓ m j * y j))`. -/
theorem torusLaplacian_cos {d ℓ : ℕ} (hℓ : 0 < ℓ) {J₃ : (Fin d → ℤ) → ℝ}
    (hJ : ∀ z, J₃ (-z) = J₃ z) (m : TorusSite d ℓ) (x : TorusSite d ℓ) :
    torusLaplacian d ℓ J₃ (fun y ↦ Real.cos (∑ j : Fin d, dualSite d ℓ m j * (y j : ℝ))) x =
      -(∑ y : TorusSite d ℓ, periodicCoupling d ℓ J₃ y *
          (1 - Real.cos (∑ j : Fin d, dualSite d ℓ m j * (y j : ℝ)))) *
        Real.cos (∑ j : Fin d, dualSite d ℓ m j * (x j : ℝ)) := by
  let : NeZero ℓ := ⟨hℓ.ne'⟩
  let θ : TorusSite d ℓ → ℝ := fun y ↦ ∑ j : Fin d, dualSite d ℓ m j * (y j : ℝ)
  have hcos_sub : ∀ z : TorusSite d ℓ,
      Real.cos (θ (x - z)) = Real.cos (θ x) * Real.cos (θ z) + Real.sin (θ x) * Real.sin (θ z) := by
    intro z
    obtain ⟨k, hk⟩ := dualSite_sub_eq_mod_two_pi hℓ m x z
    dsimp only [θ]
    rw [hk, mul_comm (2 * Real.pi) (k : ℝ), Real.cos_add_int_mul_two_pi, Real.cos_sub]
  have hsin_neg : ∀ z : TorusSite d ℓ, Real.sin (θ (-z)) = -Real.sin (θ z) := by
    intro z
    obtain ⟨k, hk⟩ := dualSite_sub_eq_mod_two_pi hℓ m 0 z
    rw [show (-z : TorusSite d ℓ) = 0 - z from (zero_sub z).symm]
    dsimp only [θ]
    rw [hk]
    have hsum0 : (∑ j : Fin d, dualSite d ℓ m j * (((0 : TorusSite d ℓ) j : ℕ) : ℝ)) = 0 := by simp
    rw [hsum0, zero_sub, mul_comm (2 * Real.pi) (k : ℝ), Real.sin_add_int_mul_two_pi,
      Real.sin_neg]
  have hsin_sum : ∑ z : TorusSite d ℓ, periodicCoupling d ℓ J₃ z * Real.sin (θ z) = 0 := by
    let eNeg : TorusSite d ℓ ≃ TorusSite d ℓ := Equiv.neg _
    have hsymm : ∑ z : TorusSite d ℓ, periodicCoupling d ℓ J₃ z * Real.sin (θ z) =
        -∑ z : TorusSite d ℓ, periodicCoupling d ℓ J₃ z * Real.sin (θ z) := by
      conv_lhs => rw [← eNeg.sum_comp]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change periodicCoupling d ℓ J₃ (-z) * Real.sin (θ (-z)) = _
      rw [periodicCoupling_neg hℓ hJ z, hsin_neg z]; ring
    linarith
  let eSub : TorusSite d ℓ ≃ TorusSite d ℓ := Equiv.subLeft x
  have hlap : torusLaplacian d ℓ J₃ (fun y ↦ Real.cos (θ y)) x =
      ∑ z : TorusSite d ℓ, periodicCoupling d ℓ J₃ z * (Real.cos (θ (x - z)) - Real.cos (θ x)) := by
    dsimp only [torusLaplacian]
    rw [← eSub.sum_comp]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change periodicCoupling d ℓ J₃ (x - (x - z)) * (Real.cos (θ (x - z)) - Real.cos (θ x)) = _
    rw [sub_sub_cancel]
  rw [hlap]
  have hexp : ∀ z : TorusSite d ℓ,
      periodicCoupling d ℓ J₃ z * (Real.cos (θ (x - z)) - Real.cos (θ x)) =
        (-(periodicCoupling d ℓ J₃ z * (1 - Real.cos (θ z)))) * Real.cos (θ x) +
          Real.sin (θ x) * (periodicCoupling d ℓ J₃ z * Real.sin (θ z)) := fun z ↦ by
    rw [hcos_sub z]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsin_sum, mul_zero,
    add_zero, Finset.sum_neg_distrib]
  dsimp only [θ]

/-- Plane reflection of `x : TorusSite d (2 * m)` across the hyperplane perpendicular to `dir`
located between `cut` and `cut - 1`. -/
def torusReflect {d m : ℕ} (dir : Fin d) (cut : Fin m) (x : TorusSite d (2 * m)) :
    TorusSite d (2 * m) :=
  Function.update x dir
    ⟨(2 * m + 2 * (cut : ℕ) - 1 - (x dir : ℕ)) % (2 * m),
      Nat.mod_lt _ (Nat.mul_pos two_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) cut.isLt))⟩

@[simp]
theorem torusReflect_apply_same {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (x : TorusSite d (2 * m)) :
    ((torusReflect dir cut x dir : Fin (2 * m)) : ℕ) =
      (2 * m + 2 * (cut : ℕ) - 1 - (x dir : ℕ)) % (2 * m) := by
  simp [torusReflect]

@[simp]
theorem torusReflect_apply_ne {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (x : TorusSite d (2 * m)) {j : Fin d} (hj : j ≠ dir) :
    torusReflect dir cut x j = x j := by
  simp [torusReflect, hj]

/-- Right-half coordinate relative to `cut : Fin m`, taking values in `0, ..., 2 * m - 1`
(with `0, ..., m - 1` corresponding to the right half-torus). -/
def torusHalfCoord {d m : ℕ} (dir : Fin d) (cut : Fin m) (x : TorusSite d (2 * m)) : ℕ :=
  ((x dir : ℕ) + 2 * m - (cut : ℕ)) % (2 * m)

/-- Definitional equation for `torusHalfCoord`. -/
theorem torusHalfCoord_def {d m : ℕ} (dir : Fin d) (cut : Fin m) (x : TorusSite d (2 * m)) :
    torusHalfCoord dir cut x = ((x dir : ℕ) + 2 * m - (cut : ℕ)) % (2 * m) :=
  rfl

/-- Predicate selecting the right half-torus `TorusHalf d m dir cut` relative to `cut`. -/
def torusRightPred {d m : ℕ} (dir : Fin d) (cut : Fin m) (x : TorusSite d (2 * m)) : Prop :=
  ((x dir : ℕ) + 2 * m - (cut : ℕ)) % (2 * m) < m

instance instDecidablePredTorusRightPred {d m : ℕ} (dir : Fin d) (cut : Fin m) :
    DecidablePred (torusRightPred dir cut) :=
  fun x ↦ inferInstanceAs (Decidable (((x dir : ℕ) + 2 * m - (cut : ℕ)) % (2 * m) < m))

/-- The right half-torus of `TorusSite d (2 * m)` with respect to direction `dir` and cut
`cut`. -/
abbrev TorusHalf (d m : ℕ) (dir : Fin d) (cut : Fin m) :=
  { x : TorusSite d (2 * m) // torusRightPred dir cut x }

/-- Upper bound `torusHalfCoord dir cut x.1 < m` for `x : TorusHalf d m dir cut`. -/
theorem torusHalf_lt {d m : ℕ} (dir : Fin d) (cut : Fin m) (x : TorusHalf d m dir cut) :
    torusHalfCoord dir cut x.1 < m :=
  x.2

private lemma torusReflect_val_involutive {m : ℕ} (c a : ℕ) (hc : c < m) (ha : a < 2 * m) :
    (2 * m + 2 * c - 1 - (2 * m + 2 * c - 1 - a) % (2 * m)) % (2 * m) = a := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  by_cases hac : a < 2 * c
  · have hmod1 : (2 * m + 2 * c - 1 - a) % (2 * m) = 2 * c - 1 - a := by
      have hsub : 2 * m + 2 * c - 1 - a = (2 * c - 1 - a) + 2 * m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1]
    have hsub2 : 2 * m + 2 * c - 1 - (2 * c - 1 - a) = a + 2 * m := by omega
    rw [hsub2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hmod1 : (2 * m + 2 * c - 1 - a) % (2 * m) = 2 * m + 2 * c - 1 - a :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    have hsub2 : 2 * m + 2 * c - 1 - (2 * m + 2 * c - 1 - a) = a := by omega
    rw [hsub2, Nat.mod_eq_of_lt ha]

/-- Torus plane reflection `torusReflect dir cut` is an involution. -/
theorem torusReflect_involutive {d m : ℕ} (dir : Fin d) (cut : Fin m) :
    Function.Involutive (torusReflect dir cut) := by
  intro x; ext j
  by_cases hj : j = dir
  · subst hj
    simp only [torusReflect_apply_same]
    exact torusReflect_val_involutive (cut : ℕ) (x j : ℕ) cut.isLt (x j).isLt
  · simp [torusReflect, hj]

private lemma torusHalfCoord_torusReflect {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (x : TorusSite d (2 * m)) :
    torusHalfCoord dir cut (torusReflect dir cut x) = 2 * m - 1 - torusHalfCoord dir cut x := by
  have hc : (cut : ℕ) < m := cut.isLt
  have ha : (x dir : ℕ) < 2 * m := (x dir).isLt
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  dsimp only [torusHalfCoord]
  rw [torusReflect_apply_same]
  by_cases hac1 : (x dir : ℕ) < (cut : ℕ)
  · have hu : ((x dir : ℕ) + 2 * m - (cut : ℕ)) % (2 * m) = (x dir : ℕ) + 2 * m - (cut : ℕ) :=
      Nat.mod_eq_of_lt (by omega)
    have hr : (2 * m + 2 * (cut : ℕ) - 1 - (x dir : ℕ)) % (2 * m) =
        2 * (cut : ℕ) - 1 - (x dir : ℕ) := by
      have hsub : 2 * m + 2 * (cut : ℕ) - 1 - (x dir : ℕ) =
          (2 * (cut : ℕ) - 1 - (x dir : ℕ)) + 2 * m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hu, hr]
    have hL : ((2 * (cut : ℕ) - 1 - (x dir : ℕ)) + 2 * m - (cut : ℕ)) % (2 * m) =
        (cut : ℕ) - 1 - (x dir : ℕ) := by
      have hsub : (2 * (cut : ℕ) - 1 - (x dir : ℕ)) + 2 * m - (cut : ℕ) =
          ((cut : ℕ) - 1 - (x dir : ℕ)) + 2 * m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hL]
    omega
  · have hu : ((x dir : ℕ) + 2 * m - (cut : ℕ)) % (2 * m) = (x dir : ℕ) - (cut : ℕ) := by
      have hsub : (x dir : ℕ) + 2 * m - (cut : ℕ) = ((x dir : ℕ) - (cut : ℕ)) + 2 * m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hu]
    by_cases hac2 : (x dir : ℕ) < 2 * (cut : ℕ)
    · have hr : (2 * m + 2 * (cut : ℕ) - 1 - (x dir : ℕ)) % (2 * m) =
          2 * (cut : ℕ) - 1 - (x dir : ℕ) := by
        have hsub : 2 * m + 2 * (cut : ℕ) - 1 - (x dir : ℕ) =
            (2 * (cut : ℕ) - 1 - (x dir : ℕ)) + 2 * m := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hr, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hr : (2 * m + 2 * (cut : ℕ) - 1 - (x dir : ℕ)) % (2 * m) =
          2 * m + 2 * (cut : ℕ) - 1 - (x dir : ℕ) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hr]
      have hL : ((2 * m + 2 * (cut : ℕ) - 1 - (x dir : ℕ)) + 2 * m - (cut : ℕ)) % (2 * m) =
          2 * m + (cut : ℕ) - 1 - (x dir : ℕ) := by
        have hsub : (2 * m + 2 * (cut : ℕ) - 1 - (x dir : ℕ)) + 2 * m - (cut : ℕ) =
            (2 * m + (cut : ℕ) - 1 - (x dir : ℕ)) + 2 * m := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hL]
      omega

/-- Reflection across `cut` maps the right half-torus bijectively onto its complement. -/
theorem torusReflect_right_iff_not_right {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (x : TorusSite d (2 * m)) :
    torusRightPred dir cut (torusReflect dir cut x) ↔ ¬ torusRightPred dir cut x := by
  have hc : (cut : ℕ) < m := cut.isLt
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  have hu_lt : torusHalfCoord dir cut x < 2 * m := Nat.mod_lt _ (by omega)
  change torusHalfCoord dir cut (torusReflect dir cut x) < m ↔ ¬ (torusHalfCoord dir cut x < m)
  rw [torusHalfCoord_torusReflect]
  omega

/-- Subtracting two reflected torus sites negates the `dir`-coordinate difference and leaves all
other coordinates unchanged. -/
theorem torusReflect_sub_eq {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (x y : TorusSite d (2 * m)) :
    torusReflect dir cut x - torusReflect dir cut y =
      Function.update (x - y) dir (-(x dir - y dir)) := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le (cut : ℕ)) cut.isLt
  let : NeZero (2 * m) := ⟨by omega⟩
  ext j
  by_cases hj : j = dir
  · subst hj
    simp only [Pi.sub_apply, Function.update_self]
    have hx_lt : (x j : ℕ) < 2 * m := (x j).isLt
    have hy_lt : (y j : ℕ) < 2 * m := (y j).isLt
    have hc_lt : (cut : ℕ) < m := cut.isLt
    let rx : ℕ := (2 * m + 2 * (cut : ℕ) - 1 - (x j : ℕ)) % (2 * m)
    let ry : ℕ := (2 * m + 2 * (cut : ℕ) - 1 - (y j : ℕ)) % (2 * m)
    have hrx_lt : rx < 2 * m := Nat.mod_lt _ (by omega)
    have hry_lt : ry < 2 * m := Nat.mod_lt _ (by omega)
    have hrx : (rx : ℤ) = 2 * (m : ℤ) + 2 * ((cut : ℕ) : ℤ) - 1 - ((x j : ℕ) : ℤ) -
        2 * (m : ℤ) * (((2 * m + 2 * (cut : ℕ) - 1 - (x j : ℕ)) / (2 * m) : ℕ) : ℤ) := by
      have h := mod_two_mul_eq_sub (2 * m + 2 * (cut : ℕ) - 1) (x j : ℕ) m (by omega)
      have hA : ((2 * m + 2 * (cut : ℕ) - 1 : ℕ) : ℤ) =
          2 * (m : ℤ) + 2 * ((cut : ℕ) : ℤ) - 1 := by omega
      rw [hA] at h
      exact h
    have hry : (ry : ℤ) = 2 * (m : ℤ) + 2 * ((cut : ℕ) : ℤ) - 1 - ((y j : ℕ) : ℤ) -
        2 * (m : ℤ) * (((2 * m + 2 * (cut : ℕ) - 1 - (y j : ℕ)) / (2 * m) : ℕ) : ℤ) := by
      have h := mod_two_mul_eq_sub (2 * m + 2 * (cut : ℕ) - 1) (y j : ℕ) m (by omega)
      have hA : ((2 * m + 2 * (cut : ℕ) - 1 : ℕ) : ℤ) =
          2 * (m : ℤ) + 2 * ((cut : ℕ) : ℤ) - 1 := by omega
      rw [hA] at h
      exact h
    let dxy : ℕ := (2 * m - (y j : ℕ) + (x j : ℕ)) % (2 * m)
    have hdxy_lt : dxy < 2 * m := Nat.mod_lt _ (by omega)
    have hdxy : (dxy : ℤ) = 2 * (m : ℤ) - ((y j : ℕ) : ℤ) + ((x j : ℕ) : ℤ) -
        2 * (m : ℤ) * (((2 * m - (y j : ℕ) + (x j : ℕ)) / (2 * m) : ℕ) : ℤ) := by
      have hsub_eq : 2 * m - (y j : ℕ) + (x j : ℕ) = 2 * m + (x j : ℕ) - (y j : ℕ) := by omega
      have h := mod_two_mul_eq_sub (2 * m + (x j : ℕ)) (y j : ℕ) m (by omega)
      have hA : ((2 * m + (x j : ℕ) : ℕ) : ℤ) = 2 * (m : ℤ) + ((x j : ℕ) : ℤ) := by omega
      rw [← hsub_eq, hA] at h
      linarith
    have hdxy_iff : (x j - y j = 0) ↔ dxy = 0 := by rw [← Fin.val_eq_zero_iff]; rfl
    change ((torusReflect j cut x j - torusReflect j cut y j : Fin (2 * m)) : ℕ) =
      ((-(x j - y j) : Fin (2 * m)) : ℕ)
    rw [Fin.val_sub, Fin.val_neg, Fin.val_sub, torusReflect_apply_same, torusReflect_apply_same]
    simp only [hdxy_iff]
    change (2 * m - ry + rx) % (2 * m) = if dxy = 0 then 0 else 2 * m - dxy
    have hL : (((2 * m - ry + rx) % (2 * m) : ℕ) : ℤ) =
        2 * (m : ℤ) - (ry : ℤ) + (rx : ℤ) -
          2 * (m : ℤ) * (((2 * m - ry + rx) / (2 * m) : ℕ) : ℤ) := by
      have hsub_eq : 2 * m - ry + rx = 2 * m + rx - ry := by omega
      have h := mod_two_mul_eq_sub (2 * m + rx) ry m (by omega)
      have hA : ((2 * m + rx : ℕ) : ℤ) = 2 * (m : ℤ) + (rx : ℤ) := by omega
      rw [← hsub_eq, hA] at h
      linarith
    have hL_lt : (((2 * m - ry + rx) % (2 * m) : ℕ) : ℤ) < 2 * (m : ℤ) := by
      exact_mod_cast Nat.mod_lt _ (by omega : 0 < 2 * m)
    have hL_nn : (0 : ℤ) ≤ (((2 * m - ry + rx) % (2 * m) : ℕ) : ℤ) := Int.natCast_nonneg _
    have hmod_eq : (((2 * m - ry + rx) % (2 * m) : ℕ) : ℤ) =
        (2 * (m : ℤ) - (dxy : ℤ)) % (2 * (m : ℤ)) := by
      have hcong : (((2 * m - ry + rx) % (2 * m) : ℕ) : ℤ) ≡
          2 * (m : ℤ) - (dxy : ℤ) [ZMOD 2 * (m : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨(((2 * m - ry + rx) / (2 * m) : ℕ) : ℤ) +
          (((2 * m + 2 * (cut : ℕ) - 1 - (x j : ℕ)) / (2 * m) : ℕ) : ℤ) -
          (((2 * m + 2 * (cut : ℕ) - 1 - (y j : ℕ)) / (2 * m) : ℕ) : ℤ) +
          (((2 * m - (y j : ℕ) + (x j : ℕ)) / (2 * m) : ℕ) : ℤ) - 1, ?_⟩
        rw [hL, hrx, hry, hdxy]; ring
      exact hcong.symm ▸ (Int.emod_eq_of_lt hL_nn hL_lt).symm
    split_ifs with hdxy0
    · rw [hdxy0, Nat.cast_zero, sub_zero, Int.emod_self] at hmod_eq
      exact_mod_cast hmod_eq
    · have hdxy_pos : 0 < dxy := Nat.pos_of_ne_zero hdxy0
      have h1 : (0 : ℤ) ≤ 2 * (m : ℤ) - (dxy : ℤ) := by omega
      have h2 : 2 * (m : ℤ) - (dxy : ℤ) < 2 * (m : ℤ) := by omega
      rw [Int.emod_eq_of_lt h1 h2] at hmod_eq
      omega
  · simp [torusReflect, hj]

/-- For two sites `x, y` in the right half-torus `TorusHalf d m dir cut`, the `dir`-coordinate of
`x.1 - torusReflect dir cut y.1` has exact integer value
`torusHalfCoord dir cut x.1 + torusHalfCoord dir cut y.1 + 1` (lying in `1, ..., 2 * m - 1`). -/
theorem sub_torusReflect_dir_val {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (x y : TorusHalf d m dir cut) :
    (((x.1 - torusReflect dir cut y.1) dir : Fin (2 * m)) : ℕ) =
      torusHalfCoord dir cut x.1 + torusHalfCoord dir cut y.1 + 1 := by
  have hc : (cut : ℕ) < m := cut.isLt
  have hx_lt : (x.1 dir : ℕ) < 2 * m := (x.1 dir).isLt
  have hy_lt : (y.1 dir : ℕ) < 2 * m := (y.1 dir).isLt
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  have hux : torusHalfCoord dir cut x.1 < m := x.2
  have huy : torusHalfCoord dir cut y.1 < m := y.2
  let ux := torusHalfCoord dir cut x.1
  let uy := torusHalfCoord dir cut y.1
  let ry := (2 * m + 2 * (cut : ℕ) - 1 - (y.1 dir : ℕ)) % (2 * m)
  have hry_lt : ry < 2 * m := Nat.mod_lt _ (by omega)
  have hux_eq : (ux : ℤ) = ((x.1 dir : ℕ) : ℤ) + 2 * (m : ℤ) - ((cut : ℕ) : ℤ) -
      2 * (m : ℤ) * ((((x.1 dir : ℕ) + 2 * m - (cut : ℕ)) / (2 * m) : ℕ) : ℤ) := by
    have h := mod_two_mul_eq_sub ((x.1 dir : ℕ) + 2 * m) (cut : ℕ) m (by omega)
    have hA : (((x.1 dir : ℕ) + 2 * m : ℕ) : ℤ) = ((x.1 dir : ℕ) : ℤ) + 2 * (m : ℤ) := by omega
    rw [hA] at h
    exact h
  have huy_eq : (uy : ℤ) = ((y.1 dir : ℕ) : ℤ) + 2 * (m : ℤ) - ((cut : ℕ) : ℤ) -
      2 * (m : ℤ) * ((((y.1 dir : ℕ) + 2 * m - (cut : ℕ)) / (2 * m) : ℕ) : ℤ) := by
    have h := mod_two_mul_eq_sub ((y.1 dir : ℕ) + 2 * m) (cut : ℕ) m (by omega)
    have hA : (((y.1 dir : ℕ) + 2 * m : ℕ) : ℤ) = ((y.1 dir : ℕ) : ℤ) + 2 * (m : ℤ) := by omega
    rw [hA] at h
    exact h
  have hry_eq : (ry : ℤ) = 2 * (m : ℤ) + 2 * ((cut : ℕ) : ℤ) - 1 - ((y.1 dir : ℕ) : ℤ) -
      2 * (m : ℤ) * (((2 * m + 2 * (cut : ℕ) - 1 - (y.1 dir : ℕ)) / (2 * m) : ℕ) : ℤ) := by
    have h := mod_two_mul_eq_sub (2 * m + 2 * (cut : ℕ) - 1) (y.1 dir : ℕ) m (by omega)
    have hA : ((2 * m + 2 * (cut : ℕ) - 1 : ℕ) : ℤ) =
        2 * (m : ℤ) + 2 * ((cut : ℕ) : ℤ) - 1 := by omega
    rw [hA] at h
    exact h
  rw [Pi.sub_apply, Fin.val_sub, torusReflect_apply_same]
  change (2 * m - ry + (x.1 dir : ℕ)) % (2 * m) = ux + uy + 1
  have hL : (((2 * m - ry + (x.1 dir : ℕ)) % (2 * m) : ℕ) : ℤ) =
      2 * (m : ℤ) - (ry : ℤ) + ((x.1 dir : ℕ) : ℤ) -
        2 * (m : ℤ) * (((2 * m - ry + (x.1 dir : ℕ)) / (2 * m) : ℕ) : ℤ) := by
    have hsub_eq : 2 * m - ry + (x.1 dir : ℕ) = 2 * m + (x.1 dir : ℕ) - ry := by omega
    have h := mod_two_mul_eq_sub (2 * m + (x.1 dir : ℕ)) ry m (by omega)
    have hA : ((2 * m + (x.1 dir : ℕ) : ℕ) : ℤ) = 2 * (m : ℤ) + ((x.1 dir : ℕ) : ℤ) := by omega
    rw [← hsub_eq, hA] at h
    linarith
  have hL_lt : (((2 * m - ry + (x.1 dir : ℕ)) % (2 * m) : ℕ) : ℤ) < 2 * (m : ℤ) := by
    exact_mod_cast Nat.mod_lt _ (by omega : 0 < 2 * m)
  have hL_nn : (0 : ℤ) ≤ (((2 * m - ry + (x.1 dir : ℕ)) % (2 * m) : ℕ) : ℤ) :=
    Int.natCast_nonneg _
  have hdiff : (((2 * m - ry + (x.1 dir : ℕ)) % (2 * m) : ℕ) : ℤ) - ((ux + uy + 1 : ℕ) : ℤ) =
      2 * (m : ℤ) * (-2 + ((((x.1 dir : ℕ) + 2 * m - (cut : ℕ)) / (2 * m) : ℕ) : ℤ) +
        ((((y.1 dir : ℕ) + 2 * m - (cut : ℕ)) / (2 * m) : ℕ) : ℤ) +
        (((2 * m + 2 * (cut : ℕ) - 1 - (y.1 dir : ℕ)) / (2 * m) : ℕ) : ℤ) -
        (((2 * m - ry + (x.1 dir : ℕ)) / (2 * m) : ℕ) : ℤ)) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, hL, hry_eq, hux_eq, huy_eq]; ring
  have hq0 : (-2 + ((((x.1 dir : ℕ) + 2 * m - (cut : ℕ)) / (2 * m) : ℕ) : ℤ) +
      ((((y.1 dir : ℕ) + 2 * m - (cut : ℕ)) / (2 * m) : ℕ) : ℤ) +
      (((2 * m + 2 * (cut : ℕ) - 1 - (y.1 dir : ℕ)) / (2 * m) : ℕ) : ℤ) -
      (((2 * m - ry + (x.1 dir : ℕ)) / (2 * m) : ℕ) : ℤ)) = 0 := by
    nlinarith
  rw [hq0, mul_zero, sub_eq_zero] at hdiff
  exact_mod_cast hdiff

/-- Decomposition of the even-length torus `TorusSite d (2 * m)` into two reflected copies of
`TorusHalf d m dir cut`, mapping `Sum.inl x ↦ x.1` and `Sum.inr y ↦ torusReflect dir cut y.1`. -/
def torusSiteEquivSumHalf (d m : ℕ) (dir : Fin d) (cut : Fin m) :
    TorusSite d (2 * m) ≃ TorusHalf d m dir cut ⊕ TorusHalf d m dir cut where
  toFun x :=
    if h : torusRightPred dir cut x then Sum.inl ⟨x, h⟩
    else Sum.inr ⟨torusReflect dir cut x, (torusReflect_right_iff_not_right dir cut x).2 h⟩
  invFun := Sum.elim Subtype.val (fun y ↦ torusReflect dir cut y.1)
  left_inv x := by
    by_cases h : torusRightPred dir cut x
    · simp [h]
    · simp [h, torusReflect_involutive dir cut x]
  right_inv z := by
    rcases z with x | y
    · simp [x.2]
    · have hnot : ¬ torusRightPred dir cut (torusReflect dir cut y.1) := by
        rw [torusReflect_right_iff_not_right]; exact not_not.mpr y.2
      simp [hnot, torusReflect_involutive dir cut y.1]

@[simp]
theorem torusSiteEquivSumHalf_symm_inl {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (x : TorusHalf d m dir cut) :
    (torusSiteEquivSumHalf d m dir cut).symm (Sum.inl x) = x.1 :=
  rfl

@[simp]
theorem torusSiteEquivSumHalf_symm_inr {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (y : TorusHalf d m dir cut) :
    (torusSiteEquivSumHalf d m dir cut).symm (Sum.inr y) = torusReflect dir cut y.1 :=
  rfl

end QuantumSpin
