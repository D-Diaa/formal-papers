/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DirichletCharacter.QuadraticFamily
public import PaperLib.NumberTheory.LSeries.SmoothedAfeWeight

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic

/-!
# Smoothed Approximate Functional Equations for Dirichlet $L$-Functions

Derives the central-value smoothed approximate functional equation for primitive nonprincipal
Dirichlet characters $\chi$ modulo $q$ (both even and odd, arbitrary scale $c > 0$ and the
standard textbook normalization $c = 1 / \pi$):
$$L\!\left(\frac{1}{2}, \chi\right)
  = \sum_{n=1}^{\infty} \frac{\chi(n) + \varepsilon(\chi)\overline{\chi}(n)}{\sqrt{n}}\,
    V_{\kappa(\chi), 1 / \pi}\!\left(\frac{n}{\sqrt{q}}\right),$$
its specialization to quadratic characters, and the rescaled corollary for the quadratic family
$\chi_{8d}$ with odd squarefree $d \ge 1$, under standard Lean axioms.

## Main declarations

- `PaperLib.DirichletCharacter.summable_afeTerm`
- `PaperLib.DirichletCharacter.LFunction_half_eq_tsum_smoothedAfeWeight_of_pos`
- `PaperLib.DirichletCharacter.LFunction_half_eq_tsum_smoothedAfeWeight`
- `PaperLib.DirichletCharacter.LFunction_half_eq_two_mul_tsum_smoothedAfeWeight`
- `PaperLib.DirichletCharacter.LFunction_half_eq_two_mul_tsum_smoothedAfeWeight_even`
- `PaperLib.DirichletCharacter.LFunction_half_eq_two_mul_tsum_smoothedAfeWeight_odd`
- `PaperLib.DirichletCharacter.summable_afeTerm_quadraticCharEight`
- `PaperLib.DirichletCharacter.LFunction_half_quadraticCharEight`
- `PaperLib.DirichletCharacter.LFunction_half_quadraticCharEight_of_prime`
- `PaperLib.DirichletCharacter.LFunction_half_quadraticCharEight_im_eq_zero`
- `PaperLib.DirichletCharacter.LFunction_half_quadraticCharEight_re_eq`
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped Real

namespace PaperLib.DirichletCharacter

open _root_.Complex _root_.DirichletCharacter

private lemma real_gamma_alpha_pos (κ : ℕ) : 0 < Real.Gamma (1 / 4 + (κ : ℝ) / 2) :=
  Real.Gamma_pos_of_pos (by positivity)

private lemma complex_gamma_alpha_eq (κ : ℕ) :
    Complex.Gamma (1 / 4 + (κ : ℂ) / 2) = (Real.Gamma (1 / 4 + (κ : ℝ) / 2) : ℂ) := by
  simpa [show ((1 / 4 + (κ : ℝ) / 2 : ℝ) : ℂ) = 1 / 4 + (κ : ℂ) / 2 by push_cast; ring] using
    Complex.Gamma_ofReal (1 / 4 + (κ : ℝ) / 2)

/-! ### Section 3: Smoothed approximate functional equation for $L(1/2, \chi)$ -/

private noncomputable def afeContourFn (q : ℕ) [NeZero q] (χ : _root_.DirichletCharacter ℂ q)
    (s : ℂ) : ℂ :=
  (q : ℂ) ^ (s / 2) * χ.completedLFunction (1 / 2 + s) / (s * χ.gammaFactor (1 / 2))

private lemma differentiableOn_afeContourFn {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    DifferentiableOn ℂ (afeContourFn q χ) ({0}ᶜ) := fun s hs ↦ by
  have hγ0 : χ.gammaFactor (1 / 2) ≠ 0 := χ.gammaFactor_ne_zero_of_re_pos (by norm_num)
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦
      (q : ℂ) ^ (z / 2) * χ.completedLFunction (1 / 2 + z)) s :=
    (((differentiable_id.div_const 2).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))).differentiableAt).mul
      (((χ.differentiable_completedLFunction hne).comp (differentiable_id.const_add (1 / 2 : ℂ))) s)
  exact (hnum.div (differentiableAt_id.mul_const _)
    (mul_ne_zero (Set.mem_compl_singleton_iff.mp hs) hγ0)).differentiableWithinAt

private lemma meromorphicAt_and_residue_afeContourFn_zero {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    MeromorphicAt (afeContourFn q χ) 0 ∧
      TauCeti.Contour.residue (afeContourFn q χ) 0 = χ.LFunction (1 / 2) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hL_eq : χ.completedLFunction (1 / 2) / χ.gammaFactor (1 / 2) = χ.LFunction (1 / 2) :=
    (χ.LFunction_eq_completed_div_gammaFactor (1 / 2) (Or.inl (by norm_num))).symm
  let g : ℂ → ℂ := fun z ↦
    (q : ℂ) ^ (z / 2) * χ.completedLFunction (1 / 2 + z) / χ.gammaFactor (1 / 2)
  have hg_cont : ContinuousAt g 0 :=
    ((((continuous_id.div_const 2).const_cpow (Or.inl hq0)).continuousAt).mul
      ((χ.differentiable_completedLFunction hne).continuous.continuousAt.comp
        (continuous_id.const_add (1 / 2 : ℂ)).continuousAt)).div_const _
  have hg0 : g 0 = χ.LFunction (1 / 2) := by
    dsimp only [g]; rw [zero_div, Complex.cpow_zero, one_mul, add_zero, hL_eq]
  have hlim : Tendsto (fun z ↦ (z - 0) * afeContourFn q χ z) (𝓝[≠] 0)
      (𝓝 (χ.LFunction (1 / 2))) := by
    have hev : (fun z ↦ (z - 0) * afeContourFn q χ z) =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      dsimp only [afeContourFn, g]; rw [sub_zero]; field_simp [Set.mem_compl_singleton_iff.mp hz]
    exact Tendsto.congr' hev.symm (hg0 ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hd : ∀ᶠ z in 𝓝[≠] 0, DifferentiableAt ℂ (afeContourFn q χ) z :=
    eventually_nhdsWithin_of_forall fun z hz ↦ (differentiableOn_afeContourFn hne).differentiableAt
      (isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hz))
  have hm := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd hlim
  exact ⟨hm, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hm hlim⟩

private lemma gammaFactor_inv_eq {q : ℕ} (χ : _root_.DirichletCharacter ℂ q) (s : ℂ) :
    χ⁻¹.gammaFactor s = χ.gammaFactor s := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def, ((even_inv_iff χ).mpr he).gammaFactor_def]
  · have ho' : χ⁻¹.Odd := by
      rw [_root_.DirichletCharacter.Odd]
      have hneg : (-1 : ZMod q) = ((-1 : (ZMod q)ˣ) : ZMod q) := rfl
      rw [hneg, MulChar.inv_apply, Ring.inverse_unit, inv_neg, inv_one, Units.val_neg,
        Units.val_one, ho]
    rw [ho.gammaFactor_def, ho'.gammaFactor_def]

private lemma afeContourFn_neg_eq {q : ℕ} [NeZero q] {χ : _root_.DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (s : ℂ) :
    afeContourFn q χ s = -χ.rootNumber * afeContourFn q χ⁻¹ (-s) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hfe := hprim.completedLFunction_one_sub (1 / 2 - s)
  rw [show (1 : ℂ) - (1 / 2 - s) = 1 / 2 + s by ring,
    show (1 / 2 - s) - 1 / 2 = -s by ring] at hfe
  dsimp only [afeContourFn]; rw [hfe, gammaFactor_inv_eq, show 1 / 2 + -s = 1 / 2 - s by ring]
  calc _ = -χ.rootNumber * (((q : ℂ) ^ (s / 2) * (q : ℂ) ^ (-s)) *
          χ⁻¹.completedLFunction (1 / 2 - s) / (-s * χ.gammaFactor (1 / 2))) := by ring
    _ = _ := by rw [← Complex.cpow_add _ _ hq0]; ring_nf

private lemma gammaFactor_half_add_div_gammaFactor_half {q : ℕ}
    (χ : _root_.DirichletCharacter ℂ q) (s : ℂ) :
    χ.gammaFactor (1 / 2 + s) / χ.gammaFactor (1 / 2) =
      (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + (1 / 4 + (charParity χ : ℂ) / 2)) /
        Complex.Gamma (1 / 4 + (charParity χ : ℂ) / 2) := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def, he.gammaFactor_def, charParity_of_even he, Nat.cast_zero, zero_div,
      add_zero, Complex.Gammaℝ_def, Complex.Gammaℝ_def,
      show -(1 / 2 + s) / 2 = -(1 / 4 : ℂ) + -s / 2 by ring,
      show -(1 / 2 : ℂ) / 2 = -(1 / 4 : ℂ) by norm_num,
      show (1 / 2 + s) / 2 = s / 2 + 1 / 4 by ring,
      show (1 / 2 : ℂ) / 2 = 1 / 4 by norm_num, Complex.cpow_add _ _ hpi0]
    have hpipow : (Real.pi : ℂ) ^ (-(1 / 4 : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi0)
    field_simp [hpipow]
  · rw [ho.gammaFactor_def, ho.gammaFactor_def, charParity_of_odd ho, Nat.cast_one,
      Complex.Gammaℝ_def, Complex.Gammaℝ_def,
      show -(1 / 2 + s + 1) / 2 = -(3 / 4 : ℂ) + -s / 2 by ring,
      show -(1 / 2 + 1 : ℂ) / 2 = -(3 / 4 : ℂ) by norm_num,
      show (1 / 2 + s + 1) / 2 = s / 2 + (1 / 4 + 1 / 2) by ring,
      show (1 / 2 + 1 : ℂ) / 2 = 1 / 4 + 1 / 2 by norm_num, Complex.cpow_add _ _ hpi0]
    have hpipow : (Real.pi : ℂ) ^ (-(3 / 4 : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi0)
    field_simp [hpipow]

private lemma gammaFactor_half_add_ne_zero {q : ℕ} (χ : _root_.DirichletCharacter ℂ q)
    {s : ℂ} (hs : -1 / 2 < s.re ∨ s.im ≠ 0) : χ.gammaFactor (1 / 2 + s) ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def, Ne, Complex.Gammaℝ_eq_zero_iff]; rintro ⟨n, hn⟩
    have hre : 1 / 2 + s.re = -(2 * (n : ℝ)) := by simpa using congrArg Complex.re hn
    have him : s.im = 0 := by simpa using congrArg Complex.im hn
    rcases hs with h1 | h2 <;> [linarith [Nat.cast_nonneg (α := ℝ) n]; exact h2 him]
  · rw [ho.gammaFactor_def, Ne, Complex.Gammaℝ_eq_zero_iff]; rintro ⟨n, hn⟩
    have hre : 1 / 2 + s.re + 1 = -(2 * (n : ℝ)) := by simpa using congrArg Complex.re hn
    have him : s.im = 0 := by simpa using congrArg Complex.im hn
    rcases hs with h1 | h2 <;> [linarith [Nat.cast_nonneg (α := ℝ) n]; exact h2 him]

private lemma afeContourFn_eq_smoothedAfeKernel {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} {c : ℝ} (hc : 0 < c)
    {s : ℂ} (hs : -1 / 2 < s.re ∨ s.im ≠ 0) :
    afeContourFn q χ s = smoothedAfeKernel (charParity χ) c s *
      (((q : ℝ) / (c * Real.pi) : ℝ) : ℂ) ^ (s / 2) * χ.LFunction (1 / 2 + s) := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hne0 : 1 / 2 + s ≠ 0 := fun h ↦ by
    have hre : 1 / 2 + s.re = 0 := by simpa using congrArg Complex.re h
    have him : s.im = 0 := by simpa using congrArg Complex.im h
    rcases hs with h1 | h2 <;> [linarith; exact h2 him]
  have hγne : χ.gammaFactor (1 / 2 + s) ≠ 0 := gammaFactor_half_add_ne_zero χ hs
  have hcomp : χ.completedLFunction (1 / 2 + s) =
      χ.gammaFactor (1 / 2 + s) * χ.LFunction (1 / 2 + s) := by
    have hLc := χ.LFunction_eq_completed_div_gammaFactor (1 / 2 + s) (Or.inl hne0)
    rw [hLc] at *; exact (mul_div_cancel₀ _ hγne).symm
  have hqpi : (q : ℂ) ^ (s / 2) * (Real.pi : ℂ) ^ (-s / 2) =
      (c : ℂ) ^ (s / 2) * (((q : ℝ) / (c * Real.pi) : ℝ) : ℂ) ^ (s / 2) := by
    have h1 : (((q : ℝ) / Real.pi : ℝ) : ℂ) ^ (s / 2) * (Real.pi : ℂ) ^ (s / 2) =
        (q : ℂ) ^ (s / 2) := by
      rw [← Complex.mul_cpow_ofReal_nonneg (by positivity) Real.pi_pos.le,
        ← Complex.ofReal_mul, div_mul_cancel₀ _ Real.pi_ne_zero, Complex.ofReal_natCast]
    rw [show (q : ℂ) ^ (s / 2) * (Real.pi : ℂ) ^ (-s / 2) = (((q : ℝ) / Real.pi : ℝ) : ℂ) ^ (s / 2)
        by rw [← h1, mul_assoc, ← Complex.cpow_add _ _ hpi0,
          show s / 2 + -s / 2 = 0 by ring, Complex.cpow_zero, mul_one],
      ← Complex.mul_cpow_ofReal_nonneg hc.le (by positivity), ← Complex.ofReal_mul,
      show c * ((q : ℝ) / (c * Real.pi)) = (q : ℝ) / Real.pi by field_simp [hc.ne']]
  dsimp only [afeContourFn]; rw [smoothedAfeKernel_def]
  rw [hcomp, show (q : ℂ) ^ (s / 2) * (χ.gammaFactor (1 / 2 + s) * χ.LFunction (1 / 2 + s)) /
      (s * χ.gammaFactor (1 / 2)) =
    (q : ℂ) ^ (s / 2) * (χ.gammaFactor (1 / 2 + s) / χ.gammaFactor (1 / 2)) *
      χ.LFunction (1 / 2 + s) / s by ring,
    gammaFactor_half_add_div_gammaFactor_half]
  calc _ = ((q : ℂ) ^ (s / 2) * (Real.pi : ℂ) ^ (-s / 2)) *
          Complex.Gamma (s / 2 + (1 / 4 + (charParity χ : ℂ) / 2)) *
          χ.LFunction (1 / 2 + s) / (s * Complex.Gamma (1 / 4 + (charParity χ : ℂ) / 2)) := by ring
    _ = _ := by rw [hqpi]; ring

private lemma exists_norm_afeContourFn_le_inv_abs_im {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ t : ℝ, -2 ≤ σ → σ ≤ 2 → 4 ≤ |t| →
      ‖afeContourFn q χ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ K / |t| := by
  obtain ⟨C_L, A, B, hCL, _, _, hLbd⟩ := exists_norm_LFunction_le_on_strip (-3 / 2) (5 / 2)
  let κ : ℕ := charParity χ
  have hκ_le : κ ≤ 1 := by
    rcases χ.even_or_odd with he | ho <;> [simp [κ, he]; simp [κ, ho]]
  let m : ℕ := Nat.ceil B + 1
  obtain ⟨G_max, hG_max⟩ :=
    (isCompact_Icc (a := (m : ℝ) - 3 / 4) (b := (m : ℝ) + 7 / 4)).exists_bound_of_continuousOn
      (Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun u hu ↦ by
        change (0 : ℝ) < u; linarith [hu.1, (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m)])
  let G₀ : ℝ := max 1 G_max; have hG₀ : 0 < G₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M_q : ℝ := max ((q : ℝ) / Real.pi) (((q : ℝ) / Real.pi)⁻¹)
  have hMq : 0 < M_q := lt_of_lt_of_le
    (div_pos (Nat.cast_pos.mpr (NeZero.pos q)) Real.pi_pos) (le_max_left _ _)
  let K : ℝ := M_q * (G₀ * 2 ^ m) * (C_L * (q : ℝ) ^ A * (2 : ℝ) ^ B) /
    Real.Gamma (1 / 4 + (κ : ℝ) / 2)
  have hqA : 0 < (q : ℝ) ^ A := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos q)) A
  have h2B : 0 < (2 : ℝ) ^ B := Real.rpow_pos_of_pos two_pos B
  refine ⟨K, div_pos (mul_pos (mul_pos hMq (mul_pos hG₀ (by positivity)))
    (mul_pos (mul_pos hCL hqA) h2B)) (real_gamma_alpha_pos κ), fun σ t hσ_lo hσ_hi ht4 ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I; have ht_pos : 0 < |t| := by linarith
  have hs_im : s.im ≠ 0 := by simpa [s] using abs_pos.mp ht_pos
  have hL : ‖χ.LFunction (1 / 2 + s)‖ ≤ C_L * (q : ℝ) ^ A * (|t| + 4) ^ B := by
    simpa [s] using hLbd χ hprim hne (1 / 2 + s) (by simp [s]; linarith) (by simp [s]; linarith)
  have hG_bd : ‖Complex.Gamma (s / 2 + (1 / 4 + (κ : ℂ) / 2))‖ ≤ G₀ * (2 : ℝ) ^ m / |t| ^ m := by
    let z : ℂ := s / 2 + (1 / 4 + (κ : ℂ) / 2)
    have hκ_real : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ_le
    have hz_re : (m : ℝ) - 3 / 4 ≤ z.re + (m : ℝ) ∧ z.re + (m : ℝ) ≤ (m : ℝ) + 7 / 4 := by
      simp only [z, s, add_re, div_ofNat_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, one_re, natCast_re]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) κ]
    have hGm := Complex.norm_Gamma_mul_prod_norm_le (s := z) (n := m) (by
      linarith [hz_re.1, (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m)])
    have hG_real : Real.Gamma (z.re + m) ≤ G₀ :=
      (le_abs_self _).trans ((hG_max (z.re + m) hz_re).trans (le_max_right _ _))
    have hprod_ge : (|t| / 2) ^ m ≤ ∏ k ∈ Finset.range m, ‖z + k‖ := by
      have hle : ∏ _k ∈ Finset.range m, (|t| / 2) ≤ ∏ k ∈ Finset.range m, ‖z + k‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ by
          have him : |(z + k).im| = |t| / 2 := by simp [z, s, abs_div]
          exact him ▸ Complex.abs_im_le_norm (z + k)
      simpa only [Finset.prod_const, Finset.card_range] using hle
    rw [le_div_iff₀ (by positivity)]
    calc ‖Complex.Gamma z‖ * |t| ^ m = ‖Complex.Gamma z‖ * (|t| / 2) ^ m * 2 ^ m := by
          rw [div_pow]; field_simp
      _ ≤ (‖Complex.Gamma z‖ * ∏ k ∈ Finset.range m, ‖z + k‖) * 2 ^ m := by gcongr
      _ ≤ Real.Gamma (z.re + m) * 2 ^ m := by gcongr
      _ ≤ G₀ * 2 ^ m := by gcongr
  have hqpi_bd :
      ‖((1 : ℝ) : ℂ) ^ (s / 2)‖ * ‖(((q : ℝ) / (1 * Real.pi) : ℝ) : ℂ) ^ (s / 2)‖ ≤ M_q := by
    have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    rw [Complex.ofReal_one, Complex.one_cpow, norm_one, one_mul, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      show (s / 2).re = σ / 2 by simp [s]]
    rcases le_or_gt 1 ((q : ℝ) / Real.pi) with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : σ / 2 ≤ 1)).trans
        (by rw [Real.rpow_one]; exact le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) h1.le
        (by linarith : (-1 : ℝ) ≤ σ / 2)).trans (by rw [Real.rpow_neg_one]; exact le_max_right _ _)
  have hpow_t : (|t| + 4) ^ B / |t| ^ m ≤ (2 : ℝ) ^ B / |t| := by
    have h1 : (|t| + 4) ^ B ≤ (2 : ℝ) ^ B * |t| ^ (Nat.ceil B : ℝ) :=
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)).trans
        ((Real.mul_rpow (by norm_num) ht_pos.le).trans_le (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil B)) (by positivity)))
    rw [show |t| ^ m = |t| ^ (Nat.ceil B : ℝ) * |t| by
        dsimp only [m]; rw [pow_succ, Real.rpow_natCast],
      div_le_div_iff₀ (by positivity) ht_pos]
    calc _ ≤ ((2 : ℝ) ^ B * |t| ^ (Nat.ceil B : ℝ)) * |t| := by gcongr
      _ = _ := by ring
  have hs_norm : 1 ≤ ‖s‖ :=
    (by linarith : (1 : ℝ) ≤ |t|).trans (by simpa [s] using Complex.abs_im_le_norm s)
  rw [afeContourFn_eq_smoothedAfeKernel (c := 1) one_pos (Or.inr hs_im), smoothedAfeKernel_def,
    norm_mul, norm_mul, norm_div, norm_mul, norm_mul, complex_gamma_alpha_eq κ, Complex.norm_real,
    Real.norm_of_nonneg (real_gamma_alpha_pos κ).le]
  change (‖((1 : ℝ) : ℂ) ^ (s / 2)‖ * ‖Complex.Gamma (s / 2 + (1 / 4 + (κ : ℂ) / 2))‖ /
      (‖s‖ * Real.Gamma (1 / 4 + (κ : ℝ) / 2))) *
      ‖(((q : ℝ) / (1 * Real.pi) : ℝ) : ℂ) ^ (s / 2)‖ * ‖χ.LFunction (1 / 2 + s)‖ ≤ K / |t|
  calc _ = (‖((1 : ℝ) : ℂ) ^ (s / 2)‖ * ‖(((q : ℝ) / (1 * Real.pi) : ℝ) : ℂ) ^ (s / 2)‖) *
          ‖Complex.Gamma (s / 2 + (1 / 4 + (κ : ℂ) / 2))‖ * ‖χ.LFunction (1 / 2 + s)‖ /
          (‖s‖ * Real.Gamma (1 / 4 + (κ : ℝ) / 2)) := by ring
    _ ≤ M_q * (G₀ * 2 ^ m / |t| ^ m) * (C_L * (q : ℝ) ^ A * (|t| + 4) ^ B) /
          (1 * Real.Gamma (1 / 4 + (κ : ℝ) / 2)) := by gcongr
    _ = (M_q * (G₀ * 2 ^ m) * (C_L * (q : ℝ) ^ A) / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) *
          ((|t| + 4) ^ B / |t| ^ m) := by ring
    _ ≤ (M_q * (G₀ * 2 ^ m) * (C_L * (q : ℝ) ^ A) / Real.Gamma (1 / 4 + (κ : ℝ) / 2)) *
          ((2 : ℝ) ^ B / |t|) := by gcongr
    _ = K / |t| := by dsimp only [K]; ring

private lemma cpow_half_eq_sqrt_cpow {X : ℝ} (hX : 0 < X) (s : ℂ) :
    (X : ℂ) ^ (s / 2) = ((Real.sqrt X : ℝ) : ℂ) ^ s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hX).ne'),
    Real.sqrt_eq_rpow, ← Complex.ofReal_log hX.le,
    ← Complex.ofReal_log (Real.rpow_pos_of_pos hX _).le, Real.log_rpow hX]
  congr 1; push_cast; ring

/-- The smoothed approximate functional equation series is unconditionally `Summable` for every
Dirichlet character $\chi$, parity $\kappa$, $c > 0$, and $X > 0$. -/
theorem summable_afeTerm {q : ℕ} (χ : _root_.DirichletCharacter ℂ q) (κ : ℕ) {c X : ℝ}
    (hc : 0 < c) (hX : 0 < X) :
    Summable fun n : ℕ ↦
      (χ n / ((Real.sqrt n : ℝ) : ℂ)) * (smoothedAfeWeight κ c (n / X) : ℂ) := by
  obtain ⟨C, _, hbd⟩ := exists_smoothedAfeWeight_le_exp_neg κ hc
  have hgeo : Summable fun n : ℕ ↦ C * (Real.exp (-1 / X)) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hX))).mul_left C
  refine hgeo.of_norm_bounded fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, CharP.cast_eq_zero, Real.sqrt_zero, Complex.ofReal_zero, div_zero,
      zero_div, zero_mul, norm_zero, pow_zero, mul_one]; positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1 : ‖χ n / ((Real.sqrt n : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (div_le_one (Real.sqrt_pos.mpr hn_pos)).mpr
        ((χ.norm_le_one n).trans (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)))
    have h2 : ‖(smoothedAfeWeight κ c (n / X) : ℂ)‖ ≤ C * (Real.exp (-1 / X)) ^ n := by
      rw [Complex.norm_real, Real.norm_of_nonneg (smoothedAfeWeight_nonneg κ hc _),
        ← Real.exp_nat_mul]
      simpa [mul_comm (n : ℝ), div_eq_mul_inv] using hbd (n / X) (div_pos hn_pos hX)
    simpa only [norm_mul] using (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma verticalIntegrable_and_mellin_afeContourFn_two {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} (hne : χ ≠ 1) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ afeContourFn q χ ((2 : ℂ) + (t : ℂ) * I)) volume ∧
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, afeContourFn q χ ((2 : ℂ) + (t : ℂ) * I) =
        ∑' n : ℕ, (χ n / ((Real.sqrt n : ℝ) : ℂ)) *
          (smoothedAfeWeight (charParity χ) c
            (n / Real.sqrt ((q : ℝ) / (c * Real.pi))) : ℂ) := by
  have hqc_pos : 0 < (q : ℝ) / (c * Real.pi) :=
    div_pos (Nat.cast_pos.mpr (NeZero.pos q)) (mul_pos hc Real.pi_pos)
  let X : ℝ := Real.sqrt ((q : ℝ) / (c * Real.pi)); have hX_pos : 0 < X := Real.sqrt_pos.mpr hqc_pos
  let F : ℕ → ℝ → ℂ := fun n t ↦ if n = 0 then 0 else (χ n / ((Real.sqrt n : ℝ) : ℂ)) *
    (((n / X : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
      smoothedAfeKernel (charParity χ) c ((2 : ℂ) + (t : ℂ) * I))
  have hsum_F : ∀ t : ℝ, afeContourFn q χ ((2 : ℂ) + (t : ℂ) * I) = ∑' n : ℕ, F n t := fun t ↦ by
    let s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hsre : (1 : ℝ) < (1 / 2 + s).re := by simp [s]; norm_num
    have hLsum := χ.LSeriesSummable_of_one_lt_re hsre
    rw [afeContourFn_eq_smoothedAfeKernel hc (Or.inl (by simp; norm_num)),
      χ.LFunction_eq_LSeries hsre, LSeries, mul_assoc, ← hLsum.tsum_mul_left,
      ← (hLsum.mul_left _).tsum_mul_left]
    congr 1; funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · simp only [F, hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
      have hns : (n : ℂ) ^ (1 / 2 + s) = ((Real.sqrt n : ℝ) : ℂ) * (n : ℂ) ^ s := by
        rw [Complex.cpow_add _ _ hn_ne, Real.sqrt_eq_rpow, Complex.ofReal_cpow hn_pos.le]; norm_num
      have hXeq : ((n / X : ℝ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) * (X : ℂ) ^ s := by
        have hmul : ((n / X : ℝ) : ℂ) ^ (-s) * (X : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
          rw [← Complex.mul_cpow_ofReal_nonneg (div_pos hn_pos hX_pos).le hX_pos.le,
            ← Complex.ofReal_mul, div_mul_cancel₀ _ hX_pos.ne', Complex.ofReal_natCast]
        rw [← hmul, mul_assoc, ← Complex.cpow_add _ _ hX_ne, neg_add_cancel, Complex.cpow_zero,
          mul_one]
      rw [hns, cpow_half_eq_sqrt_cpow hqc_pos s, hXeq]
      change smoothedAfeKernel (charParity χ) c s *
          ((X : ℂ) ^ s * (χ n / (((Real.sqrt n : ℝ) : ℂ) * (n : ℂ) ^ s))) =
        (χ n / ((Real.sqrt n : ℝ) : ℂ)) *
          ((n : ℂ) ^ (-s) * (X : ℂ) ^ s * smoothedAfeKernel (charParity χ) c s)
      rw [Complex.cpow_neg]; ring
  have hK := verticalIntegrable_smoothedAfeKernel (charParity χ) hc (σ := 2) two_pos
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · have hnX : 0 < (n : ℝ) / X := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hX_pos
      refine ((hK.norm.const_mul (‖χ n / ((Real.sqrt n : ℝ) : ℂ)‖ * ((n : ℝ) / X) ^ (-2 : ℝ))).mono'
        ?_ (Eventually.of_forall fun t ↦ ?_))
      · simp only [F, hn, ↓reduceIte]
        have hc_n : Continuous fun t : ℝ ↦ (χ n / ((Real.sqrt n : ℝ) : ℂ)) *
            ((n / X : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) :=
          continuous_const.mul (Continuous.const_cpow (by fun_prop)
            (Or.inl (Complex.ofReal_ne_zero.mpr hnX.ne')))
        exact (hc_n.aestronglyMeasurable.mul hK.1).congr (Eventually.of_forall fun t ↦ by
          dsimp only [Pi.mul_apply]; rw [Complex.ofReal_ofNat]; ring)
      · dsimp only [F]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), norm_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hnX, show (-((2 : ℂ) + (t : ℂ) * I)).re = -2 by simp,
          Complex.ofReal_ofNat, mul_assoc]
  have hterm_le : ∀ n : ℕ, ∀ t : ℝ, ‖F n t‖ ≤
      ((q : ℝ) / (c * Real.pi) * (n : ℝ) ^ (-5 / 2 : ℝ)) *
        ‖smoothedAfeKernel (charParity χ) c ((2 : ℂ) + (t : ℂ) * I)‖ := by
    intro n t; rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnX : 0 < (n : ℝ) / X := div_pos hn_pos hX_pos
      have hnorm_F : ‖F n t‖ = ‖χ n / ((Real.sqrt n : ℝ) : ℂ)‖ * ((n : ℝ) / X) ^ (-2 : ℝ) *
          ‖smoothedAfeKernel (charParity χ) c ((2 : ℂ) + (t : ℂ) * I)‖ := by
        dsimp only [F]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), norm_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hnX, show (-((2 : ℂ) + (t : ℂ) * I)).re = -2 by simp,
          mul_assoc]
      have h1 : ‖χ n / ((Real.sqrt n : ℝ) : ℂ)‖ ≤ (n : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
          show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) (χ.norm_le_one n)
      have h2 : ((n : ℝ) / X) ^ (-2 : ℝ) = ((q : ℝ) / (c * Real.pi)) * (n : ℝ) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hnX.le, Real.rpow_neg hn_pos.le, show (2 : ℝ) = (2 : ℕ) by rfl,
          Real.rpow_natCast, Real.rpow_natCast, div_pow, inv_div, Real.sq_sqrt hqc_pos.le,
          div_eq_mul_inv]
      have h3 : (n : ℝ) ^ (-1 / 2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (-5 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [hnorm_F, h2]
      calc _ ≤ ((n : ℝ) ^ (-1 / 2 : ℝ) * ((q : ℝ) / (c * Real.pi) * (n : ℝ) ^ (-2 : ℝ))) *
            ‖smoothedAfeKernel (charParity χ) c ((2 : ℂ) + (t : ℂ) * I)‖ := by gcongr
        _ = _ := by rw [← h3]; ring
  have hnat52 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-5 / 2 : ℝ) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 2)).congr fun n ↦ by
      rw [← Real.rpow_neg (Nat.cast_nonneg n)]; ring_nf
  have hF_bd : ∀ n : ℕ, ∫ t : ℝ, ‖F n t‖ ≤ ((q : ℝ) / (c * Real.pi)) *
      (∫ t : ℝ, ‖smoothedAfeKernel (charParity χ) c ((2 : ℂ) + (t : ℂ) * I)‖) *
      (n : ℝ) ^ (-5 / 2 : ℝ) := fun n ↦ by
    calc _ ≤ ∫ t : ℝ, ((q : ℝ) / (c * Real.pi) * (n : ℝ) ^ (-5 / 2 : ℝ)) *
          ‖smoothedAfeKernel (charParity χ) c ((2 : ℂ) + (t : ℂ) * I)‖ :=
        integral_mono (hF_int n).norm (hK.norm.const_mul _) (hterm_le n)
      _ = _ := by rw [integral_const_mul]; ring
  have hF_sum : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_bd
      (hnat52.mul_left _)
  have hInt : Integrable (fun t : ℝ ↦ afeContourFn q χ ((2 : ℂ) + (t : ℂ) * I)) volume := by
    refine (hK.norm.const_mul
      ((q : ℝ) / (c * Real.pi) * ∑' n : ℕ, (n : ℝ) ^ (-5 / 2 : ℝ))).mono'
      (((differentiableOn_afeContourFn hne).continuousOn.comp_continuous (by fun_prop)
        fun t h ↦ by have := congrArg Complex.re h; simp at this).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [hsum_F t]
    have hbd_t : Summable fun n : ℕ ↦
        ((q : ℝ) / (c * Real.pi) * (n : ℝ) ^ (-5 / 2 : ℝ)) *
          ‖smoothedAfeKernel (charParity χ) c ((2 : ℂ) + (t : ℂ) * I)‖ :=
      (hnat52.mul_left _).mul_right _
    have hF_t := hbd_t.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hterm_le n t)
    exact (norm_tsum_le_tsum_norm hF_t).trans
      ((hF_t.tsum_le_tsum (fun n ↦ hterm_le n t) hbd_t).trans_eq
        (by simp only [Complex.ofReal_ofNat]; rw [tsum_mul_right, tsum_mul_left]))
  refine ⟨hInt, ?_⟩
  rw [funext hsum_F, ← ((hasSum_integral_of_summable_integral_norm hF_int hF_sum).mul_left
    (1 / (2 * Real.pi) : ℂ)).tsum_eq]
  congr 1; funext n; rcases eq_or_ne n 0 with rfl | hn
  · simp [F, smoothedAfeWeight_of_nonpos _ _ le_rfl]
  · simp only [F, hn, ↓reduceIte, integral_const_mul]
    have hm := ofReal_smoothedAfeWeight_eq_mellinInv (charParity χ) hc two_pos
      (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hX_pos)
    rw [mellinInv, real_smul] at hm; simp only [smul_eq_mul, Complex.ofReal_ofNat] at hm
    rw [show ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) by push_cast; rfl] at hm
    dsimp only [X]; rw [mul_left_comm (1 / (2 * Real.pi) : ℂ) _, ← hm]

private lemma afe_rect_shift_general {q : ℕ} [NeZero q] {χ : _root_.DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) {c : ℝ} (hc : 0 < c) :
    χ.LFunction (1 / 2) =
      (∑' n : ℕ, (χ n / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight (charParity χ) c (n / Real.sqrt ((q : ℝ) / (c * Real.pi))) : ℂ)) +
      χ.rootNumber * (∑' n : ℕ, (χ⁻¹ n / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight (charParity χ) c (n / Real.sqrt ((q : ℝ) / (c * Real.pi))) : ℂ)) := by
  have ⟨hInt, hmellin⟩ := verticalIntegrable_and_mellin_afeContourFn_two hne hc
  have ⟨hInt_inv, hmellin_inv⟩ :=
    verticalIntegrable_and_mellin_afeContourFn_two (inv_ne_one.mpr hne) hc
  rw [charParity_inv] at hmellin_inv
  obtain ⟨K, _, hK⟩ := exists_norm_afeContourFn_le_inv_abs_im hprim hne
  have ⟨hmero0, hres0⟩ := meromorphicAt_and_residue_afeContourFn_zero hne
  have hrect : ∀ T : ℝ, 4 ≤ T →
      (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, afeContourFn q χ ((2 : ℂ) + (t : ℂ) * I)) +
        χ.rootNumber * ((1 / (2 * Real.pi) : ℂ) *
          (∫ t in (-T)..T, afeContourFn q χ⁻¹ ((2 : ℂ) + (t : ℂ) * I))) +
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ σ in (-2 : ℝ)..2, afeContourFn q χ ((σ : ℂ) + (-T : ℂ) * I)) -
            (∫ σ in (-2 : ℝ)..2, afeContourFn q χ ((σ : ℂ) + (T : ℂ) * I))) =
        χ.LFunction (1 / 2) := by
    intro T hT; let z_bl : ℂ := (-2 : ℂ) + (-T : ℂ) * I; let w_tr : ℂ := (2 : ℂ) + (T : ℂ) * I
    have hre : z_bl.re = -2 ∧ w_tr.re = 2 ∧ z_bl.im = -T ∧ w_tr.im = T := by simp [z_bl, w_tr]
    let U : Set ℂ := Set.Ioo (-3 : ℝ) 3 ×ℂ Set.Ioo (-T - 1) (T + 1)
    have hRect : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
      rw [Complex.Rectangle, Complex.mem_reProdIm, hre.1, hre.2.1, hre.2.2.1, hre.2.2.2,
        Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hs
      exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
        ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    have hfr_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr),
        s ∉ (({(0 : ℂ)} : Finset ℂ) : Set ℂ) := fun s hs h0 ↦ by
      rw [Finset.mem_coe, Finset.mem_singleton] at h0; subst h0
      rw [Complex.frontier_rectangle, hre.1, hre.2.1, hre.2.2.1, hre.2.2.2,
        Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hs
      rcases hs with ⟨_, h1 | h2⟩ | ⟨h1 | h2, _⟩ <;> simp_all <;> linarith
    have hdiff : DifferentiableOn ℂ (afeContourFn q χ) (U \ (({(0 : ℂ)} : Finset ℂ) : Set ℂ)) :=
      (differentiableOn_afeContourFn hne).mono fun _ hs ↦ by simpa using hs.2
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      (isOpen_Ioo.reProdIm isOpen_Ioo) hdiff
      (fun _ hs _ ↦ by rw [Finset.mem_singleton] at hs; subst hs; exact hmero0)
      (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
      (fun t _ ↦ hRect (Complex.rectBoundary_mem_rectangle t)) (by simp)
      (fun t _ ↦ hfr_off _ (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRect)
    rw [Complex.integral_rectBoundary (hdiff.continuousOn.mono fun s hs ↦
      ⟨hRect ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfr_off s hs⟩),
      hre.1, hre.2.1, hre.2.2.1, hre.2.2.2] at hres
    have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hre.1, hre.2.1, hre.2.2.1, hre.2.2.2]; simp; linarith)
    simp only [smul_eq_mul, Finset.sum_singleton, hw0, one_mul, hres0, Complex.ofReal_ofNat,
      Complex.ofReal_neg] at hres
    have hleft : -(∫ t in (-T)..T, afeContourFn q χ ((-2 : ℂ) + (t : ℂ) * I)) =
        χ.rootNumber * ∫ t in (-T)..T, afeContourFn q χ⁻¹ ((2 : ℂ) + (t : ℂ) * I) := by
      have hcongr : (fun t : ℝ ↦ afeContourFn q χ ((-2 : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ ↦ -χ.rootNumber * afeContourFn q χ⁻¹ ((2 : ℂ) + ((-t : ℝ) : ℂ) * I) := funext
        fun t ↦ by rw [afeContourFn_neg_eq hprim]; congr 2; push_cast; ring
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_neg (fun t : ℝ ↦ afeContourFn q χ⁻¹ ((2 : ℂ) + (t : ℂ) * I)),
        neg_neg]; ring
    have hmul := congrArg ((2 * (Real.pi : ℂ) * I)⁻¹ * ·) hres
    rw [inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero] at hmul; rw [← hmul]
    have h2piI : (2 * (Real.pi : ℂ) * I)⁻¹ * I = (1 / (2 * Real.pi) : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
    rw [sub_eq_add_neg _ (I * _), ← mul_neg, hleft, ← h2piI]; ring
  have hlim_R : Tendsto (fun T : ℝ ↦ (1 / (2 * Real.pi) : ℂ) *
      (∫ t in (-T)..T, afeContourFn q χ ((2 : ℂ) + (t : ℂ) * I))) atTop
      (𝓝 (∑' n : ℕ, (χ n / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight (charParity χ) c
          (n / Real.sqrt ((q : ℝ) / (c * Real.pi))) : ℂ))) := hmellin ▸
    (intervalIntegral_tendsto_integral hInt tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hlim_L : Tendsto (fun T : ℝ ↦ χ.rootNumber * ((1 / (2 * Real.pi) : ℂ) *
      (∫ t in (-T)..T, afeContourFn q χ⁻¹ ((2 : ℂ) + (t : ℂ) * I)))) atTop
      (𝓝 (χ.rootNumber * ∑' n : ℕ, (χ⁻¹ n / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight (charParity χ) c
          (n / Real.sqrt ((q : ℝ) / (c * Real.pi))) : ℂ))) := hmellin_inv ▸
    ((intervalIntegral_tendsto_integral hInt_inv tendsto_neg_atTop_atBot
      tendsto_id).const_mul _).const_mul _
  have hlim_H : Tendsto (fun T : ℝ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
      ((∫ σ in (-2 : ℝ)..2, afeContourFn q χ ((σ : ℂ) + (-T : ℂ) * I)) -
        (∫ σ in (-2 : ℝ)..2, afeContourFn q χ ((σ : ℂ) + (T : ℂ) * I)))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ((tendsto_const_nhds (x := 4 * K / Real.pi)).div_atTop tendsto_id)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
    have hTpos : 0 < T := by linarith
    have hbd_pm : ∀ ε : ℝ, |ε| = T →
        ‖∫ σ in (-2 : ℝ)..2, afeContourFn q χ ((σ : ℂ) + (ε : ℂ) * I)‖ ≤ 4 * (K / T) := fun ε hε ↦
      (intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ by
        have hmem := Set.uIoc_subset_uIcc hσ; rw [Set.uIcc_of_le (by norm_num)] at hmem
        simpa [hε] using hK σ ε hmem.1 hmem.2 (by linarith)).trans_eq
        (by rw [show |(2 : ℝ) - (-2 : ℝ)| = 4 by norm_num]; ring)
    have hnorm_pi : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [norm_mul, hnorm_pi]
    calc _ ≤ (2 * Real.pi)⁻¹ * (4 * (K / T) + 4 * (K / T)) := by
          gcongr
          rw [show (∫ σ in (-2 : ℝ)..2, afeContourFn q χ ((σ : ℂ) + (-T : ℂ) * I)) =
            ∫ σ in (-2 : ℝ)..2, afeContourFn q χ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) by simp]
          exact (norm_sub_le _ _).trans (add_le_add (hbd_pm (-T) (by simp [abs_of_pos hTpos]))
            (hbd_pm T (abs_of_pos hTpos)))
      _ = 4 * K / Real.pi / T := by ring
  have hlim_sum := (hlim_R.add hlim_L).add hlim_H; rw [add_zero] at hlim_sum
  exact tendsto_nhds_unique tendsto_const_nhds
    (hlim_sum.congr' ((eventually_ge_atTop (4 : ℝ)).mono fun T hT ↦ hrect T hT))

private lemma inv_apply_eq_conj {q : ℕ} [NeZero q] (χ : _root_.DirichletCharacter ℂ q)
    (a : ZMod q) : χ⁻¹ a = starRingEnd ℂ (χ a) := by
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, rfl⟩
    have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ (u : ZMod q)‖ = 1 := by
      have hnp : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hnp
    have hmul : χ (u : ZMod q) * starRingEnd ℂ (χ (u : ZMod q)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    rw [MulChar.inv_apply, Ring.inverse_unit, map_units_inv, inv_eq_of_mul_eq_one_right hmul]
  · rw [MulChar.map_nonunit χ⁻¹ ha, MulChar.map_nonunit χ ha, map_zero]

/-- **General smoothed approximate functional equation at $s = 1/2$** for any nonprincipal
primitive Dirichlet character $\chi$ modulo $q$ and arbitrary scale parameter $c > 0$. -/
theorem LFunction_half_eq_tsum_smoothedAfeWeight_of_pos {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {c : ℝ} (hc : 0 < c) :
    χ.LFunction (1 / 2) = ∑' n : ℕ,
      ((χ n + χ.rootNumber * starRingEnd ℂ (χ n)) / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight (charParity χ) c (n / Real.sqrt ((q : ℝ) / (c * Real.pi))) : ℂ) := by
  have hX : 0 < Real.sqrt ((q : ℝ) / (c * Real.pi)) :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (NeZero.pos q)) (mul_pos hc Real.pi_pos))
  have hs1 := summable_afeTerm χ (charParity χ) hc hX
  have hs2 := (summable_afeTerm χ⁻¹ (charParity χ) hc hX).mul_left χ.rootNumber
  rw [afe_rect_shift_general hprim hne hc, ← tsum_mul_left, ← hs1.tsum_add hs2]
  refine tsum_congr fun n ↦ ?_
  rw [inv_apply_eq_conj χ (n : ZMod q)]; ring

/-- **Standard smoothed approximate functional equation at $s = 1/2$** ($c = 1/\pi$, cutoff
$\sqrt{q}$) for any nonprincipal primitive Dirichlet character $\chi$ modulo $q$. -/
theorem LFunction_half_eq_tsum_smoothedAfeWeight {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.LFunction (1 / 2) = ∑' n : ℕ,
      ((χ n + χ.rootNumber * starRingEnd ℂ (χ n)) / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight (charParity χ) (1 / Real.pi) (n / Real.sqrt q) : ℂ) := by
  have h := LFunction_half_eq_tsum_smoothedAfeWeight_of_pos hprim hne
    (show (0 : ℝ) < 1 / Real.pi by positivity)
  rwa [show (q : ℝ) / (1 / Real.pi * Real.pi) = q by field_simp [Real.pi_ne_zero]] at h

/-- **Smoothed approximate functional equation at $s = 1/2$** for any nonprincipal primitive
quadratic Dirichlet character $\chi$ modulo $q$ (both even and odd). -/
theorem LFunction_half_eq_two_mul_tsum_smoothedAfeWeight {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hquad : χ.IsQuadratic) :
    χ.LFunction (1 / 2) = 2 * ∑' n : ℕ,
      (χ n / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight (charParity χ) (1 / Real.pi) (n / Real.sqrt q) : ℂ) := by
  have h := LFunction_half_eq_tsum_smoothedAfeWeight hprim hne
  rw [rootNumber_eq_one_of_isQuadratic_of_isPrimitive hprim hquad] at h
  have hcongr : (fun n : ℕ ↦ ((χ n + 1 * starRingEnd ℂ (χ n)) / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight (charParity χ) (1 / Real.pi) (n / Real.sqrt q) : ℂ)) =
      fun n : ℕ ↦ 2 * ((χ n / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight (charParity χ) (1 / Real.pi) (n / Real.sqrt q) : ℂ)) := by
    funext n; rw [conj_apply_eq_of_isQuadratic hquad (n : ZMod q)]; ring
  rw [h, hcongr, tsum_mul_left]

/-- **Smoothed approximate functional equation at $s = 1/2$** for an even nonprincipal primitive
quadratic character ($\kappa = 0$). -/
theorem LFunction_half_eq_two_mul_tsum_smoothedAfeWeight_even {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even)
    (hquad : χ.IsQuadratic) :
    χ.LFunction (1 / 2) = 2 * ∑' n : ℕ,
      (χ n / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight 0 (1 / Real.pi) (n / Real.sqrt q) : ℂ) := by
  simpa [charParity_of_even he] using
    LFunction_half_eq_two_mul_tsum_smoothedAfeWeight hprim hne hquad

/-- **Smoothed approximate functional equation at $s = 1/2$** for an odd nonprincipal primitive
quadratic character ($\kappa = 1$). -/
theorem LFunction_half_eq_two_mul_tsum_smoothedAfeWeight_odd {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd)
    (hquad : χ.IsQuadratic) :
    χ.LFunction (1 / 2) = 2 * ∑' n : ℕ,
      (χ n / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight 1 (1 / Real.pi) (n / Real.sqrt q) : ℂ) := by
  simpa [charParity_of_odd ho] using
    LFunction_half_eq_two_mul_tsum_smoothedAfeWeight hprim hne hquad

/-- The rescaled smoothed AFE series for $\chi_{8d}$ with $c = 8 / \pi$ and cutoff $\sqrt{d}$ is
unconditionally `Summable` for every odd squarefree $d \ge 1$. -/
theorem summable_afeTerm_quadraticCharEight {d : ℕ} (hd : IsOddSquarefree d) :
    Summable fun n : ℕ ↦ (quadraticCharEight ℂ d hd n / ((Real.sqrt n : ℝ) : ℂ)) *
      (smoothedAfeWeight 0 (8 / Real.pi) (n / Real.sqrt d) : ℂ) :=
  summable_afeTerm (quadraticCharEight ℂ d hd) 0 (by positivity)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (pos_of_isOddSquarefree hd)))

/-- **Rescaled smoothed AFE for $L(1/2, \chi_{8d})$** ($d \ge 1$ odd squarefree), with
$V_{0, 8/\pi}(n / \sqrt{d})$. -/
theorem LFunction_half_quadraticCharEight {d : ℕ} (hd : IsOddSquarefree d) :
    @_root_.DirichletCharacter.LFunction (8 * d) hd.neZero_eight_mul
        (quadraticCharEight ℂ d hd) (1 / 2) =
      2 * ∑' n : ℕ, (quadraticCharEight ℂ d hd n / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight 0 (8 / Real.pi) (n / Real.sqrt d) : ℂ) := by
  have : NeZero (8 * d) := hd.neZero_eight_mul
  have hfe := LFunction_half_eq_two_mul_tsum_smoothedAfeWeight_even
    (isPrimitive_quadraticCharEight hd) (quadraticCharEight_ne_one hd)
    (quadraticCharEight_even ℂ hd) (quadraticCharEight_isQuadratic ℂ hd)
  refine hfe.trans (congrArg (2 * ·) (tsum_congr fun n ↦ ?_))
  have hres := smoothedAfeWeight_rescale 0 (c₁ := 1 / Real.pi) (c₂ := 8 / Real.pi)
    (by positivity) (by positivity) ((n : ℝ) / Real.sqrt ((8 * d : ℕ) : ℝ))
  have harg : (n : ℝ) / Real.sqrt ((8 * d : ℕ) : ℝ) *
      Real.sqrt ((8 / Real.pi) / (1 / Real.pi)) = (n : ℝ) / Real.sqrt d := by
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (pos_of_isOddSquarefree hd)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
      show (8 / Real.pi) / (1 / Real.pi) = 8 by field_simp [Real.pi_ne_zero]]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne', (Real.sqrt_pos.mpr hdpos).ne']
  rw [hres, harg]

/-- Specialization of `LFunction_half_quadraticCharEight` to an odd prime $d = p$. -/
theorem LFunction_half_quadraticCharEight_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let hd := isOddSquarefree_prime hp hp2
    @_root_.DirichletCharacter.LFunction (8 * p) hd.neZero_eight_mul
        (quadraticCharEight ℂ p hd) (1 / 2) =
      2 * ∑' n : ℕ, (quadraticCharEight ℂ p hd n / ((Real.sqrt n : ℝ) : ℂ)) *
        (smoothedAfeWeight 0 (8 / Real.pi) (n / Real.sqrt p) : ℂ) :=
  LFunction_half_quadraticCharEight (isOddSquarefree_prime hp hp2)

/-- For every odd squarefree $d \ge 1$, $L(1/2, \chi_{8d})$ is real. -/
theorem LFunction_half_quadraticCharEight_im_eq_zero {d : ℕ} (hd : IsOddSquarefree d) :
    (@_root_.DirichletCharacter.LFunction (8 * d) hd.neZero_eight_mul
      (quadraticCharEight ℂ d hd) (1 / 2)).im = 0 := by
  have : NeZero (8 * d) := hd.neZero_eight_mul
  simpa using LFunction_im_eq_zero_of_isQuadratic (quadraticCharEight_isQuadratic ℂ hd) (1 / 2)
    (Or.inr (quadraticCharEight_ne_one hd))

/-- Real-valued central-value smoothed AFE for $\chi_{8d}$ expressed via $(8d / n)$. -/
theorem LFunction_half_quadraticCharEight_re_eq {d : ℕ} (hd : IsOddSquarefree d) :
    (@_root_.DirichletCharacter.LFunction (8 * d) hd.neZero_eight_mul
      (quadraticCharEight ℂ d hd) (1 / 2)).re =
      2 * ∑' n : ℕ, ((TauCeti.kroneckerSym (8 * (d : ℤ)) n : ℝ) / Real.sqrt n) *
        smoothedAfeWeight 0 (8 / Real.pi) (n / Real.sqrt d) := by
  rw [LFunction_half_quadraticCharEight hd, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]; congr 1
  have hterm : ∀ n : ℕ, (quadraticCharEight ℂ d hd n / ((Real.sqrt n : ℝ) : ℂ)) *
      (smoothedAfeWeight 0 (8 / Real.pi) (n / Real.sqrt d) : ℂ) =
      ((((TauCeti.kroneckerSym (8 * (d : ℤ)) n : ℝ) / Real.sqrt n) *
        smoothedAfeWeight 0 (8 / Real.pi) (n / Real.sqrt d) : ℝ) : ℂ) := fun n ↦ by
    rw [quadraticCharEight_natCast]; simp only [Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_intCast]
  have hsum_re : Summable fun n : ℕ ↦ ((TauCeti.kroneckerSym (8 * (d : ℤ)) n : ℝ) / Real.sqrt n) *
      smoothedAfeWeight 0 (8 / Real.pi) (n / Real.sqrt d) :=
    Complex.summable_ofReal.mp (by simpa only [hterm] using summable_afeTerm_quadraticCharEight hd)
  have hmap : ∑' n : ℕ, ((((TauCeti.kroneckerSym (8 * (d : ℤ)) n : ℝ) / Real.sqrt n) *
        smoothedAfeWeight 0 (8 / Real.pi) (n / Real.sqrt d) : ℝ) : ℂ) =
      ((∑' n : ℕ, ((TauCeti.kroneckerSym (8 * (d : ℤ)) n : ℝ) / Real.sqrt n) *
        smoothedAfeWeight 0 (8 / Real.pi) (n / Real.sqrt d) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.map_tsum hsum_re).symm
  simp_rw [hterm]; rw [hmap, Complex.ofReal_re]

end PaperLib.DirichletCharacter
