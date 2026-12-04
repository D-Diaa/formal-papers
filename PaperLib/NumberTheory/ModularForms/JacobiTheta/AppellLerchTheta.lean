module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.Characteristics
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.AppellLerch

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Higher-Level Appell–Lerch Functions, Elliptic Uniqueness, and Theta Quotient Formula

This module defines the level-$M$ Appell–Lerch function $\Psi^{[M, m; s; \varepsilon]}_{j, k}$
(`ModularForm.appellPsi`), proves Cauchy-rectangle and Fourier elliptic uniqueness theorems on
$\mathbb{C}$ under standard Lean axioms, and establishes the exact Dedekind-eta and Jacobi-theta
formula for $\Phi^{[1, s]}$ and $\Psi^{[M, 1; s; \varepsilon]}_{j, k}$ away from poles.

## Main declarations (`AppellLerchTheta.tex`, `\label{sec:appell-lerch-theta}`)

- `\label{def:appell-psi}`, `\label{prop:appell-psi-basic}`: `appellPsi`, `appellPsi_def`,
  `appellPsi_eq_exp_mul_zero`, `appellPsi_one_zero_eps_add_one`, `appellPsi_one_int_eq_zero`,
  `appellPsi_one_int_eps_add_one`.
- `\label{thm:elliptic-fourier-uniqueness}`: `eq_zero_of_quasiPeriodic`,
  `eq_intervalIntegral_of_doublyPeriodic`, `eq_eval_zero_of_doublyPeriodic`.
- `\label{lem:theta-affine-deriv}`: `hasDerivAt_jacobiTheta11_affine`,
  `tendsto_div_jacobiTheta11_affine`.
- `\label{thm:appell-phi-theta-formula}`, `\label{cor:appell-psi-theta-formula}`:
  `appellPhi_one_zero_eq_eta_cube_mul_jacobiTheta11`,
  `appellPhi_one_int_eq_eta_cube_mul_jacobiTheta11`, `appellPsi_one_int_eq`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real ModularForm

namespace ModularForm

/-! ### 1. Positivity Helper and Definition of `ModularForm.appellPsi` -/

/-- For `0 < M` and `0 < τ.im`, the rescaled period `M * τ` lies in the upper half-plane. -/
lemma im_natCast_mul_pos {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((M : ℂ) * τ).im := by
  rw [show (M : ℂ) * τ = ((M : ℝ) : ℂ) * τ by push_cast; rfl, im_ofReal_mul]
  exact mul_pos (Nat.cast_pos.mpr hM) hτ

private lemma mem_lattice_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    z ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice ↔ ∃ a b : ℤ, (a : ℂ) * τ + b = z := by
  simp [PeriodPair.mem_lattice, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]

private lemma notMem_lattice_of_add {τ w w' : ℂ} (hτ : 0 < τ.im) (a b : ℤ)
    (heq : w' = w + a * τ + b) (hw : w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    w' ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := (mem_lattice_iff hτ _).mp h
  exact hw ((mem_lattice_iff hτ _).mpr ⟨x - a, y - b, by push_cast; linear_combination hxy + heq⟩)

/-- The higher-level Appell–Lerch mock theta function
$\Psi^{[M, m; s; \varepsilon]}_{j, k}(\tau, z_1, z_2, t)$. -/
def appellPsi (M : ℕ) (m s ε j k : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  cexp (2 * π * I * ((m : ℂ) / M) * (j * k) * τ +
      2 * π * I * ((m : ℂ) / M) * (k * z₁ + j * z₂)) *
    appellPhi m s (M * τ) (z₁ + j * τ + ε) (z₂ + k * τ - ε) (t / M)

/-- Definitional unfolding of `ModularForm.appellPsi`. -/
theorem appellPsi_def (M : ℕ) (m s ε j k : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPsi M m s ε j k τ z₁ z₂ t =
      cexp (2 * π * I * ((m : ℂ) / M) * (j * k) * τ +
          2 * π * I * ((m : ℂ) / M) * (k * z₁ + j * z₂)) *
        appellPhi m s (M * τ) (z₁ + j * τ + ε) (z₂ + k * τ - ε) (t / M) :=
  rfl

/-- Factoring out the elliptic variable $t$ from `appellPsi`. -/
theorem appellPsi_eq_exp_mul_zero (M : ℕ) (m s ε j k : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPsi M m s ε j k τ z₁ z₂ t =
      cexp (-2 * π * I * ((m : ℂ) / M) * t) * appellPsi M m s ε j k τ z₁ z₂ 0 := by
  rw [appellPsi_def, appellPsi_def, appellPhi_eq_exp_mul_zero m s (M * τ) _ _ (t / M),
    show cexp (-2 * π * I * m * (t / M)) = cexp (-2 * π * I * ((m : ℂ) / M) * t) by congr 1; ring,
    mul_left_comm, zero_div]

/-- Unit shift invariance $\varepsilon \mapsto \varepsilon + 1$ for
$\Psi^{[M, 1; 0; \varepsilon]}_{j, k}$, unconditionally in all arguments. -/
@[simp]
theorem appellPsi_one_zero_eps_add_one (M : ℕ) (ε j k : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPsi M 1 0 (ε + 1) j k τ z₁ z₂ t = appellPsi M 1 0 ε j k τ z₁ z₂ t := by
  rw [appellPsi_def, appellPsi_def]; congr 1
  rw [show z₁ + j * τ + ((ε + 1 : ℝ) : ℂ) = (z₁ + j * τ + ε) + 1 by push_cast; ring,
    appellPhi_one_zero_add_one_left]
  conv_rhs => rw [show z₂ + k * τ - ε = (z₂ + k * τ - ((ε + 1 : ℝ) : ℂ)) + 1 by push_cast; ring,
    appellPhi_one_zero_add_one_right]

/-- Integer shift invariance in $s \in \mathbb{Z}$ for
$\Psi^{[M, 1; s; \varepsilon]}_{j, k}$ away from the lattice poles. -/
theorem appellPsi_one_int_eq_zero {M : ℕ} (hM : 0 < M) (s : ℤ) (ε j k : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 (s : ℝ) ε j k τ z₁ z₂ t = appellPsi M 1 0 ε j k τ z₁ z₂ t := by
  have hMτ := im_natCast_mul_pos hM hτ
  rw [appellPsi_def, appellPsi_def, appellPhi_one_int hMτ s _ _ _
    ((forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hMτ _).mpr hz₁)
    ((forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice hMτ _).mpr hz₂)]

/-- Unit shift invariance $\varepsilon \mapsto \varepsilon + 1$ for
$\Psi^{[M, 1; s; \varepsilon]}_{j, k}$ when $s \in \mathbb{Z}$ away from the lattice poles. -/
theorem appellPsi_one_int_eps_add_one {M : ℕ} (hM : 0 < M) (s : ℤ) (ε j k : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 (s : ℝ) (ε + 1) j k τ z₁ z₂ t = appellPsi M 1 (s : ℝ) ε j k τ z₁ z₂ t := by
  have hMτ := im_natCast_mul_pos hM hτ
  rw [appellPsi_one_int_eq_zero hM s (ε + 1) j k hτ z₁ z₂ t
      (notMem_lattice_of_add hMτ 0 1 (by push_cast; ring) hz₁)
      (notMem_lattice_of_add hMτ 0 (-1) (by push_cast; ring) hz₂),
    appellPsi_one_int_eq_zero hM s ε j k hτ z₁ z₂ t hz₁ hz₂, appellPsi_one_zero_eps_add_one]

/-! ### 2. Cauchy-Rectangle and Fourier Series Elliptic Uniqueness -/

private lemma rect_horizontal_eq {g : ℂ → ℂ} {s : Set ℂ} (hc : Continuous g) (hs : s.Countable)
    (hd : ∀ w ∉ s, DifferentiableAt ℂ g w) (hper : ∀ w, g (w + 1) = g w) (y₀ y₁ : ℝ) :
    (∫ x : ℝ in (0 : ℝ)..1, g (x + y₀ * I)) = ∫ x : ℝ in (0 : ℝ)..1, g (x + y₁ * I) := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g
    (y₀ * I) (1 + y₁ * I) s hs hc.continuousOn (fun x hx ↦ hd x hx.2)
  rw [show (y₀ * I).re = 0 by simp, show (y₀ * I).im = y₀ by simp,
    show (1 + y₁ * I).re = 1 by simp, show (1 + y₁ * I).im = y₁ by simp] at hrect
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at hrect
  have hvert : (∫ y : ℝ in y₀..y₁, g (1 + y * I)) = ∫ y : ℝ in y₀..y₁, g (0 + y * I) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [show (1 : ℂ) + y * I = (0 + y * I) + 1 by ring, hper]
  rw [hvert, add_sub_cancel_right] at hrect; simpa using sub_eq_zero.mp hrect

private lemma fourier_integral_rect_eq {f : ℂ → ℂ} {s : Set ℂ} {τ' μ : ℂ}
    (hc : Continuous f) (hs : s.Countable) (hd : ∀ w ∉ s, DifferentiableAt ℂ f w)
    (hper : ∀ w, f (w + 1) = f w) (hquasi : ∀ w, f (w + τ') = μ * f w) (n : ℤ) (y₀ : ℝ) :
    (∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * (x + y₀ * I)) * f (x + y₀ * I)) =
      (μ * cexp (-2 * π * I * n * τ')) *
        ∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * (x + y₀ * I)) * f (x + y₀ * I) := by
  let g : ℂ → ℂ := fun w ↦ cexp (-2 * π * I * n * w) * f w
  have hg_cont : Continuous g := (by fun_prop : Continuous fun w : ℂ ↦ cexp _).mul hc
  have hg_diff : ∀ w ∉ s, DifferentiableAt ℂ g w := fun w hw ↦
    ((differentiableAt_id.const_mul (-2 * π * I * (n : ℂ))).cexp).mul (hd w hw)
  have hg_per : ∀ w, g (w + 1) = g w := fun w ↦ by
    simp only [g, hper w]
    rw [show -2 * π * I * (n : ℂ) * (w + 1) = -2 * π * I * n * w + ((-n : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_quasi : ∀ w, g (w + τ') = (μ * cexp (-2 * π * I * n * τ')) * g w := fun w ↦ by
    simp only [g, hquasi w, mul_add, Complex.exp_add]; ring
  have hbot := rect_horizontal_eq hg_cont hs hg_diff hg_per y₀ (y₀ + τ'.im); push_cast at hbot
  have hfun : (fun x : ℝ ↦ g (x + (y₀ + τ'.im) * I)) =
      fun x : ℝ ↦ (μ * cexp (-2 * π * I * n * τ')) * g (((x - τ'.re : ℝ) : ℂ) + y₀ * I) :=
    funext fun x ↦ by rw [show (x : ℂ) + (y₀ + τ'.im) * I =
      ((x - τ'.re : ℝ) : ℂ) + y₀ * I + τ' from Complex.ext (by simp) (by simp), hg_quasi]
  have hperR : Function.Periodic (fun x : ℝ ↦ g (x + y₀ * I)) 1 := fun x ↦ by
    dsimp only; rw [Complex.ofReal_add, Complex.ofReal_one, add_right_comm, hg_per]
  change (∫ x : ℝ in (0 : ℝ)..1, g (x + y₀ * I)) = _
  conv_lhs => rw [hbot, hfun, intervalIntegral.integral_const_mul]
  congr 1; rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ g (x + y₀ * I)) τ'.re,
    zero_sub]
  simpa only [sub_eq_add_neg, add_comm (1 : ℝ) (-τ'.re), zero_add] using
    hperR.intervalIntegral_add_eq (-τ'.re) 0

private lemma liftIco_fourierCoeff_eq (f : ℂ → ℂ) (y₀ : ℝ) (n : ℤ) :
    fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + y₀ * I))) n =
      cexp (2 * π * I * n * (y₀ * I)) *
        ∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * (x + y₀ * I)) * f (x + y₀ * I) := by
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply,
    Complex.ofReal_one, Int.cast_neg, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

private lemma eval_eq_liftIco_of_periodic {f : ℂ → ℂ} (hper : ∀ w, f (w + 1) = f w) (w : ℂ) :
    f w = AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + w.im * I))
      ((Int.fract w.re : ℝ) : AddCircle (1 : ℝ)) := by
  rw [AddCircle.liftIco_coe_apply
    (by rw [zero_add]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)]
  have hw : w = ((Int.fract w.re : ℝ) : ℂ) + w.im * I + (⌊w.re⌋ : ℤ) * (1 : ℂ) :=
    Complex.ext (by simp [Int.fract_add_floor]) (by simp)
  have hper' : Function.Periodic (fun u : ℝ ↦ f (((Int.fract w.re : ℝ) : ℂ) + w.im * I + u)) 1 :=
    fun u ↦ by dsimp only; rw [Complex.ofReal_add, Complex.ofReal_one, ← add_assoc, hper]
  have hint := hper'.int_mul ⌊w.re⌋ 0; simp only [mul_one, zero_add, Complex.ofReal_intCast,
    Complex.ofReal_zero, add_zero] at hint; conv_lhs => rw [hw, mul_one, hint]

private lemma continuous_liftIco_slice {f : ℂ → ℂ} (hc : Continuous f)
    (hper : ∀ w, f (w + 1) = f w) (y₀ : ℝ) :
    Continuous (AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + y₀ * I))) :=
  AddCircle.liftIco_zero_continuous (by simp [add_comm, hper])
    (hc.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn

private lemma fourierCoeff_liftIco_eq_zero_of_rect {f : ℂ → ℂ} {s : Set ℂ} {τ' μ : ℂ}
    (hc : Continuous f) (hs : s.Countable) (hd : ∀ w ∉ s, DifferentiableAt ℂ f w)
    (hper : ∀ w, f (w + 1) = f w) (hquasi : ∀ w, f (w + τ') = μ * f w)
    (n : ℤ) (hn : μ * cexp (-2 * π * I * n * τ') ≠ 1) (y₀ : ℝ) :
    fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + y₀ * I))) n = 0 := by
  have hmul : (1 - μ * cexp (-2 * π * I * n * τ')) *
      (∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * (x + y₀ * I)) * f (x + y₀ * I)) = 0 := by
    linear_combination fourier_integral_rect_eq hc hs hd hper hquasi n y₀
  rw [liftIco_fourierCoeff_eq, (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hn.symm),
    mul_zero]

/-- **Cauchy-rectangle and Fourier elliptic uniqueness (non-unit multiplier case).**
If $f \colon \mathbb{C} \to \mathbb{C}$ is continuous on $\mathbb{C}$, differentiable off a
countable set $S$, $1$-periodic, and satisfies $f(w + \tau') = \mu\,f(w)$ for some
$\tau', \mu \in \mathbb{C}$ with $\mu e^{-2\pi i n \tau'} \ne 1$ for every $n \in \mathbb{Z}$,
then $f \equiv 0$. -/
theorem eq_zero_of_quasiPeriodic {f : ℂ → ℂ} {s : Set ℂ} {τ' μ : ℂ}
    (hc : Continuous f) (hs : s.Countable) (hd : ∀ w ∉ s, DifferentiableAt ℂ f w)
    (hper : ∀ w, f (w + 1) = f w) (hquasi : ∀ w, f (w + τ') = μ * f w)
    (hμ : ∀ n : ℤ, μ * cexp (-2 * π * I * n * τ') ≠ 1) : ∀ w : ℂ, f w = 0 := fun w ↦ by
  let φ : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + w.im * I))
  have hcoeff : ∀ n : ℤ, fourierCoeff φ n = 0 := fun n ↦
    fourierCoeff_liftIco_eq_zero_of_rect hc hs hd hper hquasi n (hμ n) w.im
  have hpt := has_pointwise_sum_fourier_series_of_summable
    (f := (⟨φ, continuous_liftIco_slice hc hper w.im⟩ : C(AddCircle (1 : ℝ), ℂ)))
    ((summable_zero : Summable fun _ : ℤ ↦ (0 : ℂ)).congr fun n ↦ (hcoeff n).symm)
    ((Int.fract w.re : ℝ) : AddCircle (1 : ℝ))
  rw [eval_eq_liftIco_of_periodic hper w]; exact hpt.unique (by simp [hcoeff])

/-- **Cauchy-rectangle and Fourier elliptic uniqueness (doubly periodic case).**
If $f \colon \mathbb{C} \to \mathbb{C}$ is continuous on $\mathbb{C}$, differentiable off a
countable set $S$, $1$-periodic, and $\tau'$-periodic with $\mathrm{Im}\,\tau' > 0$, then
$f(w) = \int_0^1 f(x)\,\mathrm{d}x$ for every $w \in \mathbb{C}$. -/
theorem eq_intervalIntegral_of_doublyPeriodic {f : ℂ → ℂ} {s : Set ℂ} {τ' : ℂ}
    (hτ' : 0 < τ'.im) (hc : Continuous f) (hs : s.Countable)
    (hd : ∀ w ∉ s, DifferentiableAt ℂ f w) (hper₁ : ∀ w, f (w + 1) = f w)
    (hper₂ : ∀ w, f (w + τ') = f w) : ∀ w : ℂ, f w = ∫ x in (0 : ℝ)..1, f x := fun w ↦ by
  have hμ_ne : ∀ n : ℤ, n ≠ 0 → 1 * cexp (-2 * π * I * n * τ') ≠ 1 := fun n hn heq ↦ by
    have hnorm : ‖cexp (-2 * π * I * n * τ')‖ = 1 := by rw [one_mul] at heq; rw [heq, norm_one]
    have hre : (-2 * π * I * (n : ℂ) * τ').re = 2 * π * n * τ'.im := by
      rw [show -2 * π * I * (n : ℂ) * τ' = ((2 * π * (n : ℝ) : ℝ) : ℂ) * (-I * τ') by
        push_cast; ring, Complex.re_ofReal_mul]; simp
    rw [Complex.norm_exp, hre, Real.exp_eq_one_iff] at hnorm
    exact (mul_eq_zero.mp (by linarith : (n : ℝ) * (2 * π * τ'.im) = 0)).elim
      (fun h ↦ hn (Int.cast_eq_zero.mp h))
      (fun h ↦ by linarith [show 0 < 2 * π * τ'.im by positivity])
  let φ : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ f (x + w.im * I))
  have hcoeff_ne : ∀ n : ℤ, n ≠ 0 → fourierCoeff φ n = 0 := fun n hn ↦
    fourierCoeff_liftIco_eq_zero_of_rect hc hs hd hper₁ (fun u ↦ by rw [one_mul, hper₂])
      n (hμ_ne n hn) w.im
  have heq := (has_pointwise_sum_fourier_series_of_summable
    (f := (⟨φ, continuous_liftIco_slice hc hper₁ w.im⟩ : C(AddCircle (1 : ℝ), ℂ)))
    (summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun n hn ↦ hcoeff_ne n (by simpa using hn))
    ((Int.fract w.re : ℝ) : AddCircle (1 : ℝ))).unique
    (hasSum_single (0 : ℤ) fun n hn ↦ by simp [hcoeff_ne n hn])
  rw [fourier_zero, smul_eq_mul, mul_one] at heq; dsimp only [ContinuousMap.coe_mk, φ] at heq
  rw [eval_eq_liftIco_of_periodic hper₁ w, heq,
    show fourierCoeff φ 0 = ∫ x in (0 : ℝ)..1, f (x + w.im * I) by
      simpa using liftIco_fourierCoeff_eq f w.im 0]
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
    (rect_horizontal_eq hc hs hd hper₁ 0 w.im).symm

/-- **Constancy of doubly periodic functions holomorphic off a countable set.** -/
theorem eq_eval_zero_of_doublyPeriodic {f : ℂ → ℂ} {s : Set ℂ} {τ' : ℂ}
    (hτ' : 0 < τ'.im) (hc : Continuous f) (hs : s.Countable)
    (hd : ∀ w ∉ s, DifferentiableAt ℂ f w) (hper₁ : ∀ w, f (w + 1) = f w)
    (hper₂ : ∀ w, f (w + τ') = f w) : ∀ w : ℂ, f w = f 0 := fun w ↦
  (eq_intervalIntegral_of_doublyPeriodic hτ' hc hs hd hper₁ hper₂ w).trans
    (eq_intervalIntegral_of_doublyPeriodic hτ' hc hs hd hper₁ hper₂ 0).symm

/-! ### 3. Exact Theta Quotient Formulas for `appellPhi` and `appellPsi` -/

private lemma tendsto_affine_nhdsWithin_ne {a c w₀ y : ℂ} (ha : a ≠ 0) (hy : a * w₀ + c = y) :
    Tendsto (fun w ↦ a * w + c) (𝓝[≠] w₀) (𝓝[≠] y) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.mul continuous_id |>.add
    continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp [hy]),
    ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw heq
  exact hw (mul_left_cancel₀ ha (by change a * w + c = y at heq; linear_combination heq - hy))

private lemma eq_zpow_mul_of_step_add {g : ℂ → ℂ} {ω s : ℂ} (hs : s ≠ 0)
    (hstep : ∀ w, g (w + ω) = s * g w) (k : ℤ) (w : ℂ) : g (w + k * ω) = s ^ k * g w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    push_cast at ih ⊢; rw [show w + ((m : ℂ) + 1) * ω = (w + m * ω) + ω by ring, hstep, ih,
      zpow_add₀ hs, zpow_one]; ring
  | pred m ih =>
    push_cast at ih ⊢; have h := hstep (w + (-(m : ℂ) - 1) * ω)
    rw [show w + (-(m : ℂ) - 1) * ω + ω = w + (-(m : ℂ)) * ω by ring, ih,
      show s ^ (-m : ℤ) = s * s ^ (-m - 1 : ℤ) by rw [← zpow_one_add₀ hs]; congr 1; ring,
      mul_assoc] at h; exact (mul_left_cancel₀ hs h).symm

private lemma differentiableAt_tsum_of_tail_bound {T : ℤ → ℂ → ℂ} {U : Set ℂ} {w₀ : ℂ}
    (hU : IsOpen U) (hw₀ : w₀ ∈ U) (N : ℕ) {u : ℤ → ℝ} (hu : Summable u)
    (hu_nn : ∀ j : ℤ, 0 ≤ u j) (hT_diff : ∀ j : ℤ, DifferentiableOn ℂ (T j) U)
    (hT_bound : ∀ j : ℤ, N < j.natAbs → ∀ w ∈ U, ‖T j w‖ ≤ u j)
    (hT_summ : ∀ w ∈ U, Summable (fun j : ℤ ↦ T j w)) :
    DifferentiableAt ℂ (fun w ↦ ∑' j : ℤ, T j w) w₀ := by
  let F : ℤ → ℂ → ℂ := fun j w ↦ if j.natAbs ≤ N then 0 else T j w
  have hF_diff : ∀ j : ℤ, DifferentiableOn ℂ (F j) U := fun j ↦ by
    by_cases hj : j.natAbs ≤ N <;> simp [F, hj, differentiableOn_const, hT_diff j]
  have hF_le : ∀ (j : ℤ) (w : ℂ), w ∈ U → ‖F j w‖ ≤ u j := fun j w hw ↦ by
    by_cases hj : j.natAbs ≤ N <;>
      [simpa [F, hj] using hu_nn j; simpa [F, hj] using hT_bound j (not_le.mp hj) w hw]
  have htail := Complex.differentiableOn_tsum_of_summable_norm hu hF_diff hU hF_le
  refine ((DifferentiableAt.fun_sum fun j (_ : j ∈ Finset.Icc (-N : ℤ) N) ↦
    (hT_diff j w₀ hw₀).differentiableAt (hU.mem_nhds hw₀)).add
    ((htail w₀ hw₀).differentiableAt (hU.mem_nhds hw₀))).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hw₀] with w hw
  rw [← (hT_summ w hw).sum_add_tsum_compl (s := Finset.Icc (-N : ℤ) N),
    tsum_subtype (↑(Finset.Icc (-N : ℤ) N) : Set ℤ)ᶜ (fun j ↦ T j w)]
  refine congrArg _ (tsum_congr fun j ↦ ?_)
  have hmem : j ∈ (↑(Finset.Icc (-N : ℤ) N) : Set ℤ)ᶜ ↔ ¬ j.natAbs ≤ N := by
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega
  by_cases hj : j.natAbs ≤ N <;> [rw [Set.indicator_of_notMem (by rw [hmem]; exact not_not.mpr hj)];
    rw [Set.indicator_of_mem (hmem.mpr hj)]] <;> simp [F, hj]

private lemma differentiableAt_appellPhi1_z2 {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₁ t w₀ : ℂ) : DifferentiableAt ℂ (fun w ↦ appellPhi1 m s τ z₁ w t) w₀ := by
  obtain ⟨N, hN⟩ := exists_nat_norm_appellPhiTerm1_le hm s hτ |z₁.im| (|w₀.im| + 1)
  simpa only [appellPhi1_def] using (differentiableAt_tsum_of_tail_bound
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    (by simp : w₀ ∈ {w : ℂ | |w.im| < |w₀.im| + 1}) N (summable_appellGaussianBound hm hτ _ _)
    (fun _ ↦ by positivity)
    (fun _ ↦ by simp_rw [appellPhiTerm1_def]
                exact (Differentiable.div_const (by fun_prop) _).differentiableOn)
    (fun j hj w hw ↦ hN j hj z₁ w le_rfl (le_of_lt hw))
    (fun w _ ↦ summable_appellPhiTerm1 hm hτ s z₁ w)).const_mul _

private lemma differentiableAt_appellPhi2_z2 {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₁ : ℂ) {w₀ : ℂ} (hw₀ : w₀ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (t : ℂ) :
    DifferentiableAt ℂ (fun w ↦ appellPhi2 m s τ z₁ w t) w₀ := by
  let L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp L.isClosed_lattice.isOpen_compl w₀ hw₀
  obtain ⟨N, hN⟩ := exists_nat_norm_appellPhiTerm2_le hm s hτ |z₁.im| (|w₀.im| + 1)
  simpa only [appellPhi2_def] using (differentiableAt_tsum_of_tail_bound Metric.isOpen_ball
    (Metric.mem_ball_self (lt_min hr_pos one_pos)) N (summable_appellGaussianBound hm hτ _ _)
    (fun _ ↦ by positivity)
    (fun j w hw ↦ DifferentiableAt.differentiableWithinAt <| by
      simp_rw [appellPhiTerm2_def]
      exact (by fun_prop : DifferentiableAt ℂ (fun u ↦ cexp (2 * π * I * (-m * j * (z₁ + u) -
        s * u) + 2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ)) w).div (by fun_prop)
        (sub_ne_zero.mpr ((forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice hτ _).mpr
          (hr_sub (Metric.ball_subset_ball (min_le_left r 1) hw)) j).symm))
    (fun j hj w hw ↦ hN j hj z₁ w le_rfl (by
      have h1 : |w.im| - |w₀.im| ≤ ‖w - w₀‖ := (abs_sub_abs_le_abs_sub _ _).trans
        (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀))
      have h2 : ‖w - w₀‖ < 1 := by
        simpa [dist_eq_norm] using lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right r 1)
      linarith))
    (fun w _ ↦ summable_appellPhiTerm2 hm hτ s z₁ w)).const_mul _

private lemma continuousAt_appellPhi2_tail_zero {τ : ℂ} (hτ : 0 < τ.im) (z₁ : ℂ) :
    ContinuousAt (fun w ↦ ∑' j : ℤ, if j = 0 then (0 : ℂ) else appellPhiTerm2 1 0 τ z₁ w j) 0 := by
  let U : Set ℂ := Metric.ball (0 : ℂ) (min 1 (τ.im / 2))
  have hden_ne : ∀ j : ℤ, j ≠ 0 → ∀ w ∈ U, 1 - cexp (2 * π * I * (-w + j * τ)) ≠ 0 := by
    intro j hj w hw; rw [sub_ne_zero, ne_comm]; intro heq
    have hnorm : ‖cexp (2 * π * I * (-w + j * τ))‖ = 1 := by rw [heq, norm_one]
    have hre : (2 * π * I * (-w + j * τ)).re = -2 * π * (-w.im + j * τ.im) := by
      rw [show 2 * π * I * (-w + (j : ℂ) * τ) = ((2 * π : ℝ) : ℂ) * (I * (-w + j * τ)) by
        push_cast; ring, Complex.re_ofReal_mul]; simp; ring
    rw [Complex.norm_exp, hre, Real.exp_eq_one_iff] at hnorm
    have h_abs : |(j : ℝ)| * τ.im = |w.im| := by
      rw [← abs_of_pos hτ, ← abs_mul, show (j : ℝ) * τ.im = w.im by nlinarith [Real.pi_pos]]
    have hw_lt : ‖w‖ < τ.im / 2 := by
      simpa [U, dist_zero_right] using lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right 1 _)
    nlinarith [h_abs, (by exact_mod_cast Int.one_le_abs hj : (1 : ℝ) ≤ |(j : ℝ)|), hτ,
      Complex.abs_im_le_norm w]
  let T : ℤ → ℂ → ℂ := fun j w ↦ if j = 0 then 0 else appellPhiTerm2 1 0 τ z₁ w j
  have hT_diff : ∀ j : ℤ, DifferentiableOn ℂ (T j) U := fun j ↦ by
    by_cases hj : j = 0
    · simp [T, hj, differentiableOn_const]
    · simp only [T, hj, ↓reduceIte]; intro w hw
      refine DifferentiableAt.differentiableWithinAt ?_; simp_rw [appellPhiTerm2_def]
      exact (by fun_prop : DifferentiableAt ℂ (fun u ↦ cexp (2 * π * I * (-((1 : ℝ) : ℂ) * j *
        (z₁ + u) - (0 : ℝ) * u) + 2 * π * I * ((1 : ℝ) * (j : ℂ) ^ 2 + (0 : ℝ) * j) * τ)) w).div
        (by fun_prop) (hden_ne j hj w hw)
  obtain ⟨N, hN⟩ := exists_nat_norm_appellPhiTerm2_le one_pos 0 hτ |z₁.im| 1
  let u : ℤ → ℝ := fun j ↦ 2 * Real.exp (2 * π * |(0 : ℝ)| * 1) *
    Real.exp (-π * (2 * 1 * τ.im * (j : ℝ) ^ 2 - 2 * (1 * (|z₁.im| + 1) + |(0 : ℝ)| * τ.im) * |j|))
  have hbound : ∀ j : ℤ, N < j.natAbs → ∀ w ∈ U, ‖T j w‖ ≤ u j := fun j hj w hw ↦ by
    by_cases hj0 : j = 0
    · simp only [T, hj0, ↓reduceIte, norm_zero, u]; positivity
    · simp only [T, hj0, ↓reduceIte]; refine hN j hj z₁ w le_rfl (by
        have h2 : ‖w‖ < 1 := by
          simpa [U, dist_zero_right] using lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)
        linarith [Complex.abs_im_le_norm w])
  exact (differentiableAt_tsum_of_tail_bound Metric.isOpen_ball
    (Metric.mem_ball_self (lt_min one_pos (half_pos hτ))) N
    (summable_appellGaussianBound one_pos hτ _ _) (fun _ ↦ by positivity) hT_diff hbound
    (fun w _ ↦ Summable.of_norm_bounded (summable_norm_appellPhiTerm2 one_pos hτ 0 z₁ w)
      fun j ↦ by by_cases hj0 : j = 0 <;> simp [T, hj0])).continuousAt

private lemma continuous_of_lattice_quasiPeriodic {τ : ℂ} (hτ : 0 < τ.im)
    {g φ : ℂ → ℂ} {c₁ : ℂ} (hc₁ : c₁ ≠ 0) (hφ_cont : Continuous φ) (hφ_ne : ∀ w, φ w ≠ 0)
    (h1 : ∀ w, g (w + 1) = c₁ * g w) (hτq : ∀ w, g (w + τ) = φ w * g w) (h0 : ContinuousAt g 0)
    (hoff : ∀ w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice, ContinuousAt g w) :
    Continuous g := by
  rw [continuous_iff_continuousAt]; intro w₀
  by_cases hw₀ : w₀ ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice
  · obtain ⟨a, b, hw₀_eq⟩ := (mem_lattice_iff hτ w₀).mp hw₀
    have hc : ∀ w, g (w + b) = c₁ ^ b * g w := fun w ↦ by
      simpa only [mul_one] using eq_zpow_mul_of_step_add hc₁ h1 b w
    have hstep_tau : ∀ k : ℤ, ∃ ψ : ℂ → ℂ, Continuous ψ ∧ ∀ w, g (w + k * τ) = ψ w * g w := by
      intro k; induction k using Int.induction_on with
      | zero => exact ⟨fun _ ↦ 1, continuous_const, fun w ↦ by simp⟩
      | succ m ih =>
        obtain ⟨ψ, hψc, hψ⟩ := ih
        refine ⟨fun w ↦ φ (w + m * τ) * ψ w,
          (hφ_cont.comp (continuous_id.add continuous_const)).mul hψc, fun w ↦ ?_⟩
        push_cast at hψ; rw [show w + ((m + 1 : ℤ) : ℂ) * τ = (w + m * τ) + τ by push_cast; ring,
          hτq, hψ]; ring
      | pred m ih =>
        obtain ⟨ψ, hψc, hψ⟩ := ih
        refine ⟨fun w ↦ (φ (w + ((-m - 1 : ℤ) : ℂ) * τ))⁻¹ * ψ w,
          ((hφ_cont.comp (continuous_id.add continuous_const)).inv₀ fun _ ↦ hφ_ne _).mul hψc,
          fun w ↦ ?_⟩
        have hm := hτq (w + ((-m - 1 : ℤ) : ℂ) * τ)
        rw [show w + ((-m - 1 : ℤ) : ℂ) * τ + τ = w + (-m : ℤ) * τ by push_cast; ring, hψ] at hm
        dsimp only; rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ (hφ_ne _)]; exact hm.symm
    obtain ⟨ψ, hψc, hψ⟩ := hstep_tau a
    rw [show g = fun w ↦ c₁ ^ b * ψ (w - w₀) * g (w - w₀) from funext fun w ↦ by
      conv_lhs => rw [show w = (w - w₀) + (a : ℂ) * τ + (b : ℂ) by rw [← hw₀_eq]; ring, hc, hψ]
      ring]
    have hsub : ContinuousAt (fun w : ℂ ↦ w - w₀) w₀ :=
      (continuous_id.sub continuous_const).continuousAt
    exact (continuousAt_const.mul (hψc.continuousAt.comp hsub)).mul
      (h0.comp_of_eq hsub (sub_self w₀))
  · exact hoff w₀ hw₀

/-- Derivative of $\vartheta_{11}(\sigma, a w + c)$ at a simple zero $a w_0 + c = l \in \mathbb{Z}$.
-/
theorem hasDerivAt_jacobiTheta11_affine {σ : ℂ} (hσ : 0 < σ.im) (a c w₀ : ℂ) (l : ℤ)
    (h0 : a * w₀ + c = l) :
    HasDerivAt (fun w ↦ jacobiTheta11 σ (a * w + c))
      ((-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a) w₀ := by
  have hlin : HasDerivAt (fun w : ℂ ↦ a * (w - w₀)) a w₀ :=
    (((hasDerivAt_id' w₀).sub_const w₀).const_mul a).congr_deriv (mul_one a)
  refine ((((hasDerivAt_jacobiTheta11_zero hσ).comp_of_eq w₀ hlin (by simp)).const_mul
    ((-1 : ℂ) ^ l)).congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_def]
  rw [show a * w + c = a * (w - w₀) + (l : ℂ) by linear_combination h0, jacobiTheta11_add_int]

/-- Removable-singularity limit of $N(w) / \vartheta_{11}(\sigma, a w + c)$ at a simple zero
$a w_0 + c = l \in \mathbb{Z}$ when $N(w_0) = 0$. -/
theorem tendsto_div_jacobiTheta11_affine {σ : ℂ} (hσ : 0 < σ.im) {N : ℂ → ℂ} {a c w₀ : ℂ}
    {l : ℤ} (ha : a ≠ 0) (h0 : a * w₀ + c = l) (hN : DifferentiableAt ℂ N w₀) (hN0 : N w₀ = 0) :
    Tendsto (fun w ↦ N w / jacobiTheta11 σ (a * w + c)) (𝓝[≠] w₀)
      (𝓝 (deriv N w₀ / ((-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a))) := by
  have hd_ne : (-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
      (mul_ne_zero (by simp [Real.pi_ne_zero]) (pow_ne_zero 3 (eta_ne_zero hσ)))) ha
  have hth_l : jacobiTheta11 σ (l : ℂ) = 0 := by
    rw [← zero_add (l : ℂ), jacobiTheta11_add_int, jacobiTheta11_zero, mul_zero]
  have hN_s : Tendsto (fun w ↦ N w / (w - w₀)) (𝓝[≠] w₀) (𝓝 (deriv N w₀)) :=
    (hN.hasDerivAt.tendsto_slope).congr fun w ↦ by simp [slope_def_field, hN0, div_eq_inv_mul]
  have hD_s : Tendsto (fun w ↦ jacobiTheta11 σ (a * w + c) / (w - w₀)) (𝓝[≠] w₀)
      (𝓝 ((-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a)) :=
    ((hasDerivAt_jacobiTheta11_affine hσ a c w₀ l h0).tendsto_slope).congr
      fun w ↦ by simp [slope_def_field, h0, hth_l, div_eq_inv_mul]
  refine (hN_s.div hD_s hd_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hw) _ _

/-- Exact theta-function formula for $\Phi^{[1, 0]}$ away from the lattice poles:
$\Phi^{[1, 0]}(\tau, z_1, z_2, t) =
-i e^{-2\pi i t}\,\frac{\eta(\tau)^3\,\vartheta_{11}(\tau, z_1 + z_2)}
{\vartheta_{11}(\tau, z_1)\,\vartheta_{11}(\tau, z_2)}$. -/
theorem appellPhi_one_zero_eq_eta_cube_mul_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz₂ : z₂ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    appellPhi 1 0 τ z₁ z₂ t =
      -I * cexp (-2 * π * I * t) *
        (η τ ^ 3 * jacobiTheta11 τ (z₁ + z₂) / (jacobiTheta11 τ z₁ * jacobiTheta11 τ z₂)) := by
  rw [appellPhi_eq_exp_mul_zero]
  suffices h0 : appellPhi 1 0 τ z₁ z₂ 0 =
      -I * (η τ ^ 3 * jacobiTheta11 τ (z₁ + z₂) / (jacobiTheta11 τ z₁ * jacobiTheta11 τ z₂)) by
    rw [h0]; simp only [Complex.ofReal_one, mul_one]; ring
  classical
  let L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  have hL_ω₁ : τ ∈ L.lattice := by simpa [L] using L.ω₁_mem_lattice
  have hL_ω₂ : (1 : ℂ) ∈ L.lattice := by simpa [L] using L.ω₂_mem_lattice
  have hth₁ := jacobiTheta11_ne_zero hτ hz₁; have hth₂ := jacobiTheta11_ne_zero hτ hz₂
  let g_raw : ℂ → ℂ := fun w ↦ jacobiTheta11 τ w * appellPhi 1 0 τ z₁ w 0 +
    I * (η τ ^ 3 * jacobiTheta11 τ (z₁ + w) / jacobiTheta11 τ z₁)
  let g : ℂ → ℂ := fun w ↦ if w ∈ L.lattice then 0 else g_raw w
  have hg_add_one : ∀ w, g (w + 1) = (-1 : ℂ) * g w := fun w ↦ by
    by_cases hw : w ∈ L.lattice
    · simp [g, hw, L.lattice.add_mem hw hL_ω₂]
    · simp only [g, g_raw, hw, show w + 1 ∉ L.lattice from fun h ↦
        hw ((L.lattice.add_mem_iff_left hL_ω₂).mp h), ↓reduceIte, jacobiTheta11_add_one_right,
        appellPhi_one_zero_add_one_right, show z₁ + (w + 1) = (z₁ + w) + 1 by ring]; ring
  have hg_add_tau : ∀ w, g (w + τ) = -cexp (-π * I * τ - 2 * π * I * (z₁ + w)) * g w := fun w ↦ by
    by_cases hw : w ∈ L.lattice
    · simp [g, hw, L.lattice.add_mem hw hL_ω₁]
    · simp only [g, g_raw, hw, show w + τ ∉ L.lattice from fun h ↦
        hw ((L.lattice.add_mem_iff_left hL_ω₁).mp h), ↓reduceIte, jacobiTheta11_add_tau,
        appellPhi_one_zero_add_tau_right hτ z₁ w 0
          ((forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hz₁)
          ((forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hw),
        show z₁ + (w + τ) = (z₁ + w) + τ by ring]
      have hexp : cexp (-π * I * τ - 2 * π * I * w) * cexp (-2 * π * I * z₁) =
          cexp (-π * I * τ - 2 * π * I * (z₁ + w)) := by rw [← Complex.exp_add]; congr 1; ring
      linear_combination -(jacobiTheta11 τ w * appellPhi 1 0 τ z₁ w 0) * hexp
  have hg_cont0 : ContinuousAt g 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt,
      show g 0 = 0 by simp [g, L.lattice.zero_mem]]
    let tail2 : ℂ → ℂ := fun w ↦ ∑' j : ℤ, if j = 0 then 0 else appellPhiTerm2 1 0 τ z₁ w j
    have hsplit_raw : ∀ w ≠ (0 : ℂ), g_raw w =
        jacobiTheta11 τ w * appellPhi1 1 0 τ z₁ w 0 - jacobiTheta11 τ w * tail2 w +
          (I * (η τ ^ 3 * jacobiTheta11 τ (z₁ + w) / jacobiTheta11 τ z₁) -
            (jacobiTheta11 τ w / w) / ((1 - cexp (-2 * π * I * w)) / w)) := fun w hw0 ↦ by
      have hphi2 : appellPhi2 1 0 τ z₁ w 0 = 1 / (1 - cexp (-2 * π * I * w)) + tail2 w := by
        rw [appellPhi2_def, mul_zero, Complex.exp_zero, one_mul,
          (summable_appellPhiTerm2 one_pos hτ 0 z₁ w).tsum_eq_add_tsum_ite 0, appellPhiTerm2_zero]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]; rfl
      simp only [g_raw, appellPhi_def, hphi2, div_div_div_cancel_right₀ hw0]; ring
    have hth0 := (differentiable_jacobiTheta11 hτ 0).continuousAt.tendsto
    have ht1 : Tendsto (fun w ↦ jacobiTheta11 τ w * appellPhi1 1 0 τ z₁ w 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [jacobiTheta11_zero, zero_mul] using (hth0.mul
        (differentiableAt_appellPhi1_z2 one_pos 0 hτ z₁ 0 0).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have ht2 : Tendsto (fun w ↦ jacobiTheta11 τ w * tail2 w) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [jacobiTheta11_zero, zero_mul] using
        (hth0.mul (continuousAt_appellPhi2_tail_zero hτ z₁).tendsto).mono_left nhdsWithin_le_nhds
    have ht3 : Tendsto (fun w ↦ I * (η τ ^ 3 * jacobiTheta11 τ (z₁ + w) / jacobiTheta11 τ z₁))
        (𝓝[≠] 0) (𝓝 (I * η τ ^ 3)) := by
      have hth_z1 : Tendsto (fun w ↦ jacobiTheta11 τ (z₁ + w)) (𝓝 0) (𝓝 (jacobiTheta11 τ z₁)) := by
        simpa only [Function.comp_def, id_eq, add_zero] using ((differentiable_jacobiTheta11
          hτ).continuous.comp (continuous_id.const_add z₁)).continuousAt.tendsto (x := (0 : ℂ))
      simpa only [mul_div_cancel_right₀ _ hth₁] using
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hth_z1).div_const
          (jacobiTheta11 τ z₁))).mono_left nhdsWithin_le_nhds
    have ht4 : Tendsto (fun w ↦ (jacobiTheta11 τ w / w) / ((1 - cexp (-2 * π * I * w)) / w))
        (𝓝[≠] 0) (𝓝 (I * η τ ^ 3)) := by
      have hnum : Tendsto (fun w ↦ jacobiTheta11 τ w / w) (𝓝[≠] 0) (𝓝 (-2 * π * η τ ^ 3)) :=
        ((hasDerivAt_jacobiTheta11_zero hτ).tendsto_slope).congr fun w ↦ by
          simp [slope_def_field, jacobiTheta11_zero, div_eq_inv_mul]
      have hd_d : HasDerivAt (fun w : ℂ ↦ 1 - cexp (-2 * π * I * w)) (2 * π * I) 0 := by
        simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (-2 * π * I)).cexp).const_sub 1
      have hden : Tendsto (fun w ↦ (1 - cexp (-2 * π * I * w)) / w) (𝓝[≠] 0) (𝓝 (2 * π * I)) :=
        (hd_d.tendsto_slope).congr fun w ↦ by simp [slope_def_field, div_eq_inv_mul]
      have hrat : (-2 * π * η τ ^ 3) / (2 * π * I) = I * η τ ^ 3 := by
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
        linear_combination -η τ ^ 3 * I_sq
      have hq := hnum.div hden (by simp [Real.pi_ne_zero, I_ne_zero]); rwa [hrat] at hq
    refine Tendsto.congr' ((L.eventually_notMem_lattice 0).mono fun w hw ↦ ?_)
      (by simpa using (ht1.sub ht2).add (ht3.sub ht4))
    simp [g, hw, hsplit_raw w (fun h ↦ hw (h ▸ L.lattice.zero_mem))]
  have hg_diff : ∀ w ∉ L.lattice, DifferentiableAt ℂ g w := fun w hw ↦ by
    have hd_raw := ((differentiable_jacobiTheta11 hτ w).mul
        ((differentiableAt_appellPhi1_z2 one_pos 0 hτ z₁ 0 w).sub
          (differentiableAt_appellPhi2_z2 one_pos 0 hτ z₁ hw 0))).add
        ((((differentiable_jacobiTheta11 hτ).comp
          (differentiable_const z₁ |>.add differentiable_id) w).const_mul (η τ ^ 3)
          |>.div_const (jacobiTheta11 τ z₁)).const_mul I)
    refine hd_raw.congr_of_eventuallyEq ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with u hu
    change g u = jacobiTheta11 τ u * (appellPhi1 1 0 τ z₁ u 0 - appellPhi2 1 0 τ z₁ u 0) +
      I * (η τ ^ 3 * jacobiTheta11 τ (z₁ + u) / jacobiTheta11 τ z₁)
    simp [g, g_raw, appellPhi_def, show u ∉ L.lattice from hu]
  have hg_cont : Continuous g := continuous_of_lattice_quasiPeriodic hτ (by norm_num)
    (by fun_prop : Continuous fun w ↦ -cexp (-π * I * τ - 2 * π * I * (z₁ + w)))
    (fun _ ↦ neg_ne_zero.mpr (Complex.exp_ne_zero _))
    hg_add_one hg_add_tau hg_cont0 fun w hw ↦ (hg_diff w hw).continuousAt
  let d : ℂ → ℂ := fun w ↦ jacobiTheta11 τ (z₁ + w)
  have hd_diff : Differentiable ℂ d :=
    (differentiable_jacobiTheta11 hτ).comp (differentiable_const z₁ |>.add differentiable_id)
  have hneg_z₁ : -z₁ ∉ L.lattice := fun h ↦ hz₁ (by simpa using L.lattice.neg_mem h)
  have hg_neg_z₁ : g (-z₁) = 0 := by
    have hphi0 : appellPhi 1 0 τ z₁ (-z₁) 0 = 0 := by
      rw [appellPhi_def, appellPhi1_def, appellPhi2_def, mul_zero, Complex.exp_zero, one_mul,
        one_mul, sub_eq_zero]
      exact tsum_congr fun j ↦ by simp [appellPhiTerm1_def, appellPhiTerm2_def]
    simp [g, g_raw, hneg_z₁, hphi0, add_neg_cancel, jacobiTheta11_zero]
  let c₀ : ℂ := deriv g (-z₁) / (-2 * π * η τ ^ 3)
  let Q : ℂ → ℂ := fun w ↦ if z₁ + w ∈ L.lattice then c₀ else g w / d w
  have hQ_per1 : ∀ w, Q (w + 1) = Q w := fun w ↦ by
    have hiff : z₁ + (w + 1) ∈ L.lattice ↔ z₁ + w ∈ L.lattice := by
      rw [show z₁ + (w + 1) = (z₁ + w) + 1 by ring]; exact L.lattice.add_mem_iff_left hL_ω₂
    by_cases hw : z₁ + w ∈ L.lattice
    · simp [Q, hw, hiff.mpr hw]
    · simp only [Q, hw, mt hiff.mp hw, ↓reduceIte, d, hg_add_one]
      rw [show z₁ + (w + 1) = (z₁ + w) + 1 by ring, jacobiTheta11_add_one_right, neg_one_mul,
        neg_div_neg_eq]
  have hQ_perτ : ∀ w, Q (w + τ) = Q w := fun w ↦ by
    have hiff : z₁ + (w + τ) ∈ L.lattice ↔ z₁ + w ∈ L.lattice := by
      rw [show z₁ + (w + τ) = (z₁ + w) + τ by ring]; exact L.lattice.add_mem_iff_left hL_ω₁
    by_cases hw : z₁ + w ∈ L.lattice
    · simp [Q, hw, hiff.mpr hw]
    · simp only [Q, hw, mt hiff.mp hw, ↓reduceIte, d, hg_add_tau]
      rw [show z₁ + (w + τ) = (z₁ + w) + τ by ring, jacobiTheta11_add_tau,
        mul_div_mul_left _ _ (neg_ne_zero.mpr (Complex.exp_ne_zero _))]
  have hQ_cont_neg : ContinuousAt Q (-z₁) := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt,
      show Q (-z₁) = c₀ by simp [Q, add_neg_cancel, L.lattice.zero_mem]]
    have ht := tendsto_div_jacobiTheta11_affine hτ (a := 1) (c := z₁) (w₀ := -z₁) (l := 0)
      one_ne_zero (by simp) (hg_diff (-z₁) hneg_z₁) hg_neg_z₁
    have h_ev : ∀ᶠ w in 𝓝[≠] (-z₁), z₁ + w ∉ L.lattice := by
      simpa only [one_mul, add_comm _ z₁] using (tendsto_affine_nhdsWithin_ne (a := 1) (c := z₁)
        one_ne_zero (by simp : (1 : ℂ) * (-z₁) + z₁ = 0)).eventually (L.eventually_notMem_lattice 0)
    refine (by simpa [c₀] using ht : Tendsto (fun w ↦ g w / jacobiTheta11 τ (1 * w + z₁))
      (𝓝[≠] (-z₁)) (𝓝 c₀)).congr' (h_ev.mono fun w hw ↦ ?_)
    simp only [Q, d, hw, ↓reduceIte]; rw [one_mul, add_comm z₁ w]
  have hopen : IsOpen {w : ℂ | z₁ + w ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_const.add continuous_id)
  have hQ_diff_off : ∀ w, z₁ + w ∉ L.lattice → ContinuousAt Q w := fun w₀ hw₀ ↦
    ((hg_cont.continuousAt.div (hd_diff w₀).continuousAt
      (jacobiTheta11_ne_zero hτ hw₀))).congr_of_eventuallyEq (by
        filter_upwards [hopen.mem_nhds hw₀] with w hw; simp [Q, hw])
  have hQ_shift : Continuous fun w ↦ Q (w - z₁) :=
    continuous_of_lattice_quasiPeriodic hτ one_ne_zero continuous_const (fun _ ↦ one_ne_zero)
      (fun w ↦ by rw [add_sub_right_comm, hQ_per1, one_mul])
      (fun w ↦ by rw [add_sub_right_comm, hQ_perτ, one_mul])
      (hQ_cont_neg.comp_of_eq (continuous_id.sub continuous_const).continuousAt (by simp))
      fun w hw ↦ (hQ_diff_off (w - z₁) (by rwa [add_sub_cancel])).comp
        (f := fun u : ℂ ↦ u - z₁) (continuous_id.sub continuous_const).continuousAt
  let S : Set ℂ := L.lattice ∪ {w : ℂ | z₁ + w ∈ L.lattice}
  have hS := L.countable_lattice.union (L.countable_lattice.preimage (add_right_injective z₁))
  have hQ_const := eq_eval_zero_of_doublyPeriodic hτ
    ((hQ_shift.comp (continuous_id.add (continuous_const (y := z₁)))).congr fun _ ↦ by simp) hS
    (fun w hw ↦ ((hg_diff w (fun h ↦ hw (Or.inl h))).div (hd_diff w)
      (jacobiTheta11_ne_zero hτ (fun h ↦ hw (Or.inr h)))).congr_of_eventuallyEq (by
        filter_upwards [hopen.mem_nhds (fun h ↦ hw (Or.inr h))] with u hu; simp [Q, hu]))
    hQ_per1 hQ_perτ
  have hQ0 : Q 0 = 0 := by simp [Q, show z₁ ∉ L.lattice from hz₁, g, L.lattice.zero_mem]
  have hgz2 : g_raw z₂ = 0 := by
    have h := congrFun (hg_cont.ext_on (hS.dense_compl ℂ) continuous_const fun w hw ↦ by
      have hwz : z₁ + w ∉ L.lattice := fun h ↦ hw (Or.inr h)
      have hqw := hQ_const w; simp only [Q, hwz, ↓reduceIte, hQ0] at hqw
      exact (div_eq_zero_iff.mp hqw).resolve_right (jacobiTheta11_ne_zero hτ hwz)) z₂
    simpa [g, show z₂ ∉ L.lattice from hz₂] using h
  rw [← mul_div_assoc, eq_div_iff (mul_ne_zero hth₁ hth₂),
    show appellPhi 1 0 τ z₁ z₂ 0 * (jacobiTheta11 τ z₁ * jacobiTheta11 τ z₂) =
      (jacobiTheta11 τ z₂ * appellPhi 1 0 τ z₁ z₂ 0) * jacobiTheta11 τ z₁ by ring,
    eq_neg_of_add_eq_zero_left hgz2]; field_simp [hth₁]

/-- Exact theta-function formula for $\Phi^{[1, s]}$ ($s \in \mathbb{Z}$) away from the lattice
poles. -/
theorem appellPhi_one_int_eq_eta_cube_mul_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) (s : ℤ)
    (z₁ z₂ t : ℂ)
    (hz₁ : z₁ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz₂ : z₂ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    appellPhi 1 (s : ℝ) τ z₁ z₂ t =
      -I * cexp (-2 * π * I * t) *
        (η τ ^ 3 * jacobiTheta11 τ (z₁ + z₂) / (jacobiTheta11 τ z₁ * jacobiTheta11 τ z₂)) := by
  rw [appellPhi_one_int hτ s z₁ z₂ t
      ((forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hz₁)
      ((forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hz₂),
    appellPhi_one_zero_eq_eta_cube_mul_jacobiTheta11 hτ z₁ z₂ t hz₁ hz₂]

/-- Exact theta-function quotient formula for $\Psi^{[M, 1; s; \varepsilon]}_{j, k}$ when
$s \in \mathbb{Z}$ away from the lattice poles. -/
theorem appellPsi_one_int_eq {M : ℕ} (hM : 0 < M) (s : ℤ) (ε j k : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 (s : ℝ) ε j k τ z₁ z₂ t =
      -I * cexp (2 * π * I * (j * k * τ + k * z₁ + j * z₂ - t) / M) *
        (η (M * τ) ^ 3 * jacobiTheta11 (M * τ) (z₁ + z₂ + (j + k) * τ) /
          (jacobiTheta11 (M * τ) (z₁ + j * τ + ε) *
            jacobiTheta11 (M * τ) (z₂ + k * τ - ε))) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [appellPsi_def, appellPhi_one_int_eq_eta_cube_mul_jacobiTheta11
    (im_natCast_mul_pos hM hτ) s _ _ _ hz₁ hz₂,
    show (z₁ + j * τ + ε) + (z₂ + k * τ - ε) = z₁ + z₂ + (j + k) * τ by ring]
  have hexp : cexp (2 * π * I * (((1 : ℝ) : ℂ) / M) * (j * k) * τ +
        2 * π * I * (((1 : ℝ) : ℂ) / M) * (k * z₁ + j * z₂)) * cexp (-2 * π * I * (t / M)) =
      cexp (2 * π * I * (j * k * τ + k * z₁ + j * z₂ - t) / M) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hM0]; ring
  rw [← hexp]; ring


end ModularForm

end
