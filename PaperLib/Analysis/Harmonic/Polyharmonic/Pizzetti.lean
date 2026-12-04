module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.RadialPrimitive
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Solid Pizzetti Expansion for Polyharmonic Functions

This module develops the radial Pizzetti integral operator, the spherical and solid Pizzetti
expansion coefficients, the one-step spherical Green–Pizzetti identity, the $m$-step solid
Pizzetti expansion with remainder, its exact polynomial reduction for $m$-polyharmonic functions,
and the $r \to 0^+$ asymptotic limit of the remainder.

## Main declarations

* `InnerProductSpace.radialPizzettiOp`, `InnerProductSpace.radialPizzettiOp_def`,
  `InnerProductSpace.radialPizzettiOp_pow_two_mul`: the radial Pizzetti integral operator and its
  evaluation on even monomials.
* `InnerProductSpace.pizzettiSphereCoeff`, `InnerProductSpace.pizzettiBallCoeff`,
  `InnerProductSpace.pizzettiBallCoeff_zero`, `InnerProductSpace.pizzettiBallCoeff_pos`: the
  spherical and solid Pizzetti expansion coefficients.
* `InnerProductSpace.average_toSphere_eq_add_radialPizzettiOp`: the one-step spherical Green
  identity relating the sphere average of $u$ to $u(0)$ and the radial Pizzetti operator applied to
  the sphere average of $\Delta u$.
* `InnerProductSpace.pizzettiBallRemainder`, `InnerProductSpace.pizzettiBallRemainder_def`:
  the $m$-step solid Pizzetti remainder.
* `InnerProductSpace.setAverage_ball_eq_pizzetti_add_remainder`,
  `InnerProductSpace.PolyharmonicOnNhd.setAverage_ball_eq_pizzetti`: the $m$-step solid Pizzetti
  expansion with integral remainder and its exact polynomial form for $m$-polyharmonic functions.
* `InnerProductSpace.tendsto_pizzettiBallRemainder_div_pow`: the $r \to 0^+$ asymptotic limit of
  the normalized Pizzetti remainder.

## Source correspondence

* `def:harmonic-poly-pizzetti` — `InnerProductSpace.radialPizzettiOp`,
  `InnerProductSpace.radialPizzettiOp_def`, `InnerProductSpace.radialPizzettiOp_pow_two_mul`,
  `InnerProductSpace.pizzettiSphereCoeff`, `InnerProductSpace.pizzettiBallCoeff`,
  `InnerProductSpace.pizzettiBallCoeff_zero`, `InnerProductSpace.pizzettiBallCoeff_pos`,
  `InnerProductSpace.average_toSphere_eq_add_radialPizzettiOp`,
  `InnerProductSpace.pizzettiBallRemainder`, `InnerProductSpace.pizzettiBallRemainder_def`,
  `InnerProductSpace.setAverage_ball_eq_pizzetti_add_remainder`,
  `InnerProductSpace.PolyharmonicOnNhd.setAverage_ball_eq_pizzetti`,
  `InnerProductSpace.tendsto_pizzettiBallRemainder_div_pow`.
-/

@[expose] public section

open Filter Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions

namespace InnerProductSpace

/-! ## Radial Pizzetti Integral Operator and Coefficients -/

/-- The radial Pizzetti integral operator on `[0, ∞)` in dimension `n`:
`(radialPizzettiOp n g) s = ∫ τ in 0..s, τ ^ (1 - n) * ∫ ρ in 0..τ, ρ ^ (n - 1) * g ρ`. -/
noncomputable def radialPizzettiOp (n : ℕ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s, τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g ρ

/-- Definitional unfolding of `radialPizzettiOp`. -/
theorem radialPizzettiOp_def (n : ℕ) (g : ℝ → ℝ) (s : ℝ) :
    radialPizzettiOp n g s =
      ∫ τ in (0 : ℝ)..s, τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g ρ := rfl

@[simp, grind =]
theorem radialPizzettiOp_zero (n : ℕ) (g : ℝ → ℝ) : radialPizzettiOp n g 0 = 0 := by
  simp [radialPizzettiOp_def]

@[simp, grind =]
theorem radialPizzettiOp_zero_fun (n : ℕ) : radialPizzettiOp n 0 = 0 := by
  ext s; simp [radialPizzettiOp_def]

/-- The spherical Pizzetti expansion coefficients in dimension `n`. -/
noncomputable def pizzettiSphereCoeff (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => pizzettiSphereCoeff n j / (((n : ℝ) + 2 * j) * (2 * (j + 1)))

@[simp, grind =]
theorem pizzettiSphereCoeff_zero (n : ℕ) : pizzettiSphereCoeff n 0 = 1 := rfl

@[simp, grind =]
theorem pizzettiSphereCoeff_succ (n j : ℕ) :
    pizzettiSphereCoeff n (j + 1) =
      pizzettiSphereCoeff n j / (((n : ℝ) + 2 * j) * (2 * (j + 1))) := rfl

/-- Positivity of `pizzettiSphereCoeff n j` for every `n ≥ 1` and `j : ℕ`. -/
theorem pizzettiSphereCoeff_pos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    0 < pizzettiSphereCoeff n j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pizzettiSphereCoeff_succ]; have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity

/-- The solid (ball) Pizzetti expansion coefficients in dimension `n`. -/
noncomputable def pizzettiBallCoeff (n j : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) + 2 * j) * pizzettiSphereCoeff n j

/-- Definitional unfolding of `pizzettiBallCoeff`. -/
theorem pizzettiBallCoeff_def (n j : ℕ) :
    pizzettiBallCoeff n j = (n : ℝ) / ((n : ℝ) + 2 * j) * pizzettiSphereCoeff n j := rfl

@[simp, grind =]
theorem pizzettiBallCoeff_zero {n : ℕ} (hn : 1 ≤ n) : pizzettiBallCoeff n 0 = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [pizzettiBallCoeff_def, hn']

/-- Positivity of `pizzettiBallCoeff n j` for every `n ≥ 1` and `j : ℕ`. -/
theorem pizzettiBallCoeff_pos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    0 < pizzettiBallCoeff n j := by
  rw [pizzettiBallCoeff_def]
  have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact mul_pos (by positivity) (pizzettiSphereCoeff_pos hn j)

private lemma continuousOn_radialPizzetti_inner {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) :
    ContinuousOn
      (fun τ : ℝ ↦ τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g ρ) (Icc 0 R) := by
  set F : ℝ → ℝ := fun τ ↦ τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g ρ
  have hprod : ContinuousOn (fun ρ : ℝ ↦ ρ ^ (n - 1) * g ρ) (Icc 0 R) :=
    (continuousOn_pow _).mul hg
  have hI_cont : ContinuousOn (fun τ : ℝ ↦ ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g ρ) (Icc 0 R) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun ρ : ℝ ↦ ρ ^ (n - 1) * g ρ) (a := 0) (b := R)
      (by rw [uIcc_of_le hR]; exact hprod.integrableOn_Icc)
    rwa [uIcc_of_le hR] at hprim
  intro τ hτ
  rcases hτ.1.eq_or_lt with rfl | hτpos
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hR⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨ε * n / (M + 1), by positivity, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq, show F 0 = 0 by simp [F], sub_zero]
    rcases hs.1.eq_or_lt with rfl | hspos
    · simpa [F] using hε
    · have hbound : |∫ ρ in (0 : ℝ)..s, ρ ^ (n - 1) * g ρ| ≤
          ∫ ρ in (0 : ℝ)..s, ρ ^ (n - 1) * M :=
        (intervalIntegral.norm_integral_le_integral_norm hspos.le).trans <|
          intervalIntegral.integral_mono_on hspos.le
            ((hprod.norm.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hspos.le)
            (((continuous_pow _).mul continuous_const).intervalIntegrable _ _) fun ρ hρ ↦ by
              rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hρ.1 _)]
              exact mul_le_mul_of_nonneg_left (hM ρ ⟨hρ.1, hρ.2.trans hs.2⟩) (pow_nonneg hρ.1 _)
      have hpow : ∫ ρ in (0 : ℝ)..s, ρ ^ (n - 1) * M = M * s ^ n / n := by
        have hncast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
        rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (by omega), sub_zero,
          Nat.sub_add_cancel hn, hncast]; ring
      have hzpow : s ^ (1 - (n : ℤ)) * s ^ n = s := by
        rw [← zpow_natCast s n, ← zpow_add₀ hspos.ne']; simp
      have hFbound : |F s| ≤ M / n * s := by
        simp only [F, abs_mul, abs_of_nonneg (zpow_nonneg hspos.le _)]
        calc s ^ (1 - (n : ℤ)) * |∫ ρ in (0 : ℝ)..s, ρ ^ (n - 1) * g ρ|
            ≤ s ^ (1 - (n : ℤ)) * (M * s ^ n / n) := by
              rw [← hpow]; exact mul_le_mul_of_nonneg_left hbound (zpow_nonneg hspos.le _)
          _ = M / n * (s ^ (1 - (n : ℤ)) * s ^ n) := by ring
          _ = M / n * s := by rw [hzpow]
      have hs_lt : s < ε * n / (M + 1) := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hspos] at hdist; exact hdist
      calc |F s| ≤ M / n * s := hFbound
        _ ≤ (M + 1) / n * s := by gcongr; linarith
        _ < (M + 1) / n * (ε * n / (M + 1)) := mul_lt_mul_of_pos_left hs_lt (by positivity)
        _ = ε := by field_simp
  · exact (continuousAt_zpow₀ τ (1 - (n : ℤ)) (Or.inl hτpos.ne')).continuousWithinAt.mul
      (hI_cont τ hτ)

/-- Continuity of `radialPizzettiOp n g` on `[0, R]` for `g` continuous on `[0, R]` (`n ≥ 1`). -/
theorem continuousOn_radialPizzettiOp {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) :
    ContinuousOn (radialPizzettiOp n g) (Icc 0 R) := by
  have hinner := continuousOn_radialPizzetti_inner hn hR hg
  have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (f := fun τ : ℝ ↦ τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g ρ) (a := 0) (b := R)
    (by rw [uIcc_of_le hR]; exact hinner.integrableOn_Icc)
  rwa [uIcc_of_le hR] at hprim

private lemma continuousOn_radialPizzettiOp_iterate {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (k : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) :
    ContinuousOn ((radialPizzettiOp n)^[k] g) (Icc 0 R) := by
  induction k with
  | zero => exact hg
  | succ k ih => rw [Function.iterate_succ_apply']; exact continuousOn_radialPizzettiOp hn hR ih

/-- Evaluation of `radialPizzettiOp n` on even monomials `t ↦ t ^ (2 * j)` (`n ≥ 1`, `s ≥ 0`). -/
theorem radialPizzettiOp_pow_two_mul {n : ℕ} (hn : 1 ≤ n) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    radialPizzettiOp n (fun t : ℝ ↦ t ^ (2 * j)) s =
      s ^ (2 * (j + 1)) / (((n : ℝ) + 2 * j) * (2 * (j + 1))) := by
  rw [radialPizzettiOp_def]
  have hinner : ∀ τ ∈ uIcc (0 : ℝ) s,
      τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * ρ ^ (2 * j) =
        τ ^ (2 * j + 1) / ((n : ℝ) + 2 * j) := fun τ hτ ↦ by
    rw [uIcc_of_le hs] at hτ
    have hpow : (fun ρ : ℝ ↦ ρ ^ (n - 1) * ρ ^ (2 * j)) = fun ρ ↦ ρ ^ (n - 1 + 2 * j) := by
      ext ρ; rw [pow_add]
    have hexp : n - 1 + 2 * j + 1 = n + 2 * j := by omega
    have hden : ((n - 1 + 2 * j : ℕ) : ℝ) + 1 = (n : ℝ) + 2 * j := by
      have h : ((n - 1 + 2 * j + 1 : ℕ) : ℝ) = ((n + 2 * j : ℕ) : ℝ) := by exact_mod_cast hexp
      rw [Nat.cast_add, Nat.cast_one] at h; simpa [Nat.cast_add, Nat.cast_mul] using h
    rw [hpow, integral_pow, zero_pow (by omega), sub_zero, hexp, hden]
    rcases hτ.1.eq_or_lt with rfl | hτpos
    · simp [zero_pow (show n + 2 * j ≠ 0 by omega)]
    · rw [mul_div_assoc', ← zpow_natCast τ (n + 2 * j), ← zpow_add₀ hτpos.ne']
      congr 1
      have hzeq : (1 - (n : ℤ)) + ((n + 2 * j : ℕ) : ℤ) = ((2 * j + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hzeq, zpow_natCast]
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_div, integral_pow,
    zero_pow (by omega), sub_zero, div_div]
  have he1 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
  have he2 : ((2 * j + 1 : ℕ) : ℝ) + 1 = 2 * ((j : ℝ) + 1) := by push_cast; ring
  rw [he1, he2, mul_comm (2 * ((j : ℝ) + 1))]

private lemma radialPizzettiOp_add {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContinuousOn g₁ (Icc 0 R)) (hg₂ : ContinuousOn g₂ (Icc 0 R))
    {s : ℝ} (hs : s ∈ Icc 0 R) :
    radialPizzettiOp n (fun t ↦ g₁ t + g₂ t) s =
      radialPizzettiOp n g₁ s + radialPizzettiOp n g₂ s := by
  have hi : ∀ g, ContinuousOn g (Icc 0 R) → ∀ τ ∈ Icc 0 R,
      IntervalIntegrable (fun ρ : ℝ ↦ ρ ^ (n - 1) * g ρ) volume 0 τ := fun _ hg τ hτ ↦
    ((continuousOn_pow _).mul hg |>.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc
      hτ.1
  have hcongr : ∀ τ ∈ uIcc (0 : ℝ) s,
      τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * (g₁ ρ + g₂ ρ) =
        (τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g₁ ρ) +
        (τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g₂ ρ) := fun τ hτ ↦ by
    rw [uIcc_of_le hs.1] at hτ
    have hτR : τ ∈ Icc 0 R := ⟨hτ.1, hτ.2.trans hs.2⟩
    have hmul : (fun ρ : ℝ ↦ ρ ^ (n - 1) * (g₁ ρ + g₂ ρ)) =
        fun ρ ↦ ρ ^ (n - 1) * g₁ ρ + ρ ^ (n - 1) * g₂ ρ := by ext ρ; ring
    rw [hmul, intervalIntegral.integral_add (hi g₁ hg₁ τ hτR) (hi g₂ hg₂ τ hτR), mul_add]
  rw [radialPizzettiOp_def, radialPizzettiOp_def, radialPizzettiOp_def,
    intervalIntegral.integral_congr hcongr]
  exact intervalIntegral.integral_add
    (((continuousOn_radialPizzetti_inner hn hR hg₁).mono
      (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    (((continuousOn_radialPizzetti_inner hn hR hg₂).mono
      (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)

private lemma radialPizzettiOp_const_mul (n : ℕ) (c : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    radialPizzettiOp n (fun t ↦ c * g t) s = c * radialPizzettiOp n g s := by
  simp only [radialPizzettiOp_def]
  have h1 : ∀ τ : ℝ, ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * (c * g ρ) =
      c * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g ρ := fun τ ↦ by
    rw [← intervalIntegral.integral_const_mul]; congr 1 with ρ; ring
  simp_rw [h1]; rw [← intervalIntegral.integral_const_mul]; congr 1 with τ; ring

private lemma radialPizzettiOp_congr_Icc (n : ℕ) {g₁ g₂ : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : EqOn g₁ g₂ (Icc 0 s)) : radialPizzettiOp n g₁ s = radialPizzettiOp n g₂ s := by
  simp only [radialPizzettiOp_def]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hs] at hτ
  congr 1; refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
  rw [uIcc_of_le hτ.1] at hρ; rw [h ⟨hρ.1, hρ.2.trans hτ.2⟩]

private lemma radialPizzettiOp_iterate_congr_Icc (n k : ℕ) {g₁ g₂ : ℝ → ℝ} {R : ℝ}
    (h : EqOn g₁ g₂ (Icc 0 R)) :
    EqOn ((radialPizzettiOp n)^[k] g₁) ((radialPizzettiOp n)^[k] g₂) (Icc 0 R) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro s hs; simp only [Function.iterate_succ_apply']
    exact radialPizzettiOp_congr_Icc n hs.1 (ih.mono (Icc_subset_Icc le_rfl hs.2))

private lemma radialPizzettiOp_mono {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContinuousOn g₁ (Icc 0 R)) (hg₂ : ContinuousOn g₂ (Icc 0 R))
    (hle : ∀ t ∈ Icc 0 R, g₁ t ≤ g₂ t) {s : ℝ} (hs : s ∈ Icc 0 R) :
    radialPizzettiOp n g₁ s ≤ radialPizzettiOp n g₂ s := by
  rw [radialPizzettiOp_def, radialPizzettiOp_def]
  refine intervalIntegral.integral_mono_on hs.1
    (((continuousOn_radialPizzetti_inner hn hR hg₁).mono
      (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    (((continuousOn_radialPizzetti_inner hn hR hg₂).mono
      (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1) fun τ hτ ↦
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hτ.1
      ((((continuousOn_pow _).mul hg₁).mono
        (Icc_subset_Icc le_rfl (hτ.2.trans hs.2))).intervalIntegrable_of_Icc hτ.1)
      ((((continuousOn_pow _).mul hg₂).mono
        (Icc_subset_Icc le_rfl (hτ.2.trans hs.2))).intervalIntegrable_of_Icc hτ.1)
      fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hle ρ ⟨hρ.1, hρ.2.trans (hτ.2.trans hs.2)⟩)
        (pow_nonneg hρ.1 _)) (zpow_nonneg hτ.1 _)

private lemma radialPizzettiOp_iterate_mono {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (k : ℕ) {g₁ g₂ : ℝ → ℝ} (hg₁ : ContinuousOn g₁ (Icc 0 R)) (hg₂ : ContinuousOn g₂ (Icc 0 R))
    (hle : ∀ t ∈ Icc 0 R, g₁ t ≤ g₂ t) :
    ∀ s ∈ Icc 0 R, (radialPizzettiOp n)^[k] g₁ s ≤ (radialPizzettiOp n)^[k] g₂ s := by
  induction k with
  | zero => exact hle
  | succ k ih =>
    intro s hs; simp only [Function.iterate_succ_apply']
    exact radialPizzettiOp_mono hn hR (continuousOn_radialPizzettiOp_iterate hn hR k hg₁)
      (continuousOn_radialPizzettiOp_iterate hn hR k hg₂) ih hs

private lemma radialPizzettiOp_iterate_const {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (c : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    (radialPizzettiOp n)^[k] (fun _ : ℝ ↦ c) s = pizzettiSphereCoeff n k * c * s ^ (2 * k) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', radialPizzettiOp_congr_Icc n hs (fun _ ht ↦ ih ht.1),
      radialPizzettiOp_const_mul, radialPizzettiOp_pow_two_mul hn k hs, pizzettiSphereCoeff_succ]
    ring

/-! ## One-Step Spherical Green–Pizzetti Identity and Iterated Pizzetti Expansion -/

section GreenPizzetti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma integral_radial_mul_eq_two_mul_integral_deriv_pizzetti
    {R R' : ℝ} (hR : 0 < R) (hR'0 : 0 < R') (hR'R : R' < R)
    {ψ ρ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo 0 R)
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R' ^ 2 ≤ t → ρ t = 0)
    (hψρ : ∀ s, 0 < s → ψ s = s ^ (Module.finrank ℝ E) * deriv ρ (s ^ 2))
    {f : E → ℝ} (hfc : ContinuousOn f (closedBall (0 : E) R)) :
    ∫ x, ρ (‖x‖ ^ 2) * f x ∂μ =
      2 * ∫ s, deriv ψ s *
        radialPizzettiOp (Module.finrank ℝ E)
          (fun t ↦ ∫ θ : sphere (0 : E) 1, f (t • (θ : E)) ∂μ.toSphere) s := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  set Φ : ℝ → ℝ := fun t ↦ ∫ θ : sphere (0 : E) 1, f (t • (θ : E)) ∂μ.toSphere
  have hΦc : ContinuousOn Φ (Icc 0 R) := hfc.integral_toSphere_smul
  have hχ_supp : tsupport (fun x : E ↦ ρ (‖x‖ ^ 2)) ⊆ closedBall (0 : E) R' := by
    refine (closure_mono fun x hx ↦ ?_).trans closure_ball_subset_closedBall
    rw [mem_ball_zero_iff]; by_contra h; exact hx (hρ0 _ (pow_le_pow_left₀ hR'0.le (not_lt.mp h) 2))
  have hprod_cont : Continuous fun x : E ↦ ρ (‖x‖ ^ 2) * f x :=
    ((hρ.continuous.comp (continuous_norm.pow 2)).continuousOn.mul
      (hfc.mono ball_subset_closedBall)).continuous_of_tsupport_subset isOpen_ball
      (tsupport_mul_subset_left.trans (hχ_supp.trans (closedBall_subset_ball hR'R)))
  have hχ_cs : HasCompactSupport fun x : E ↦ ρ (‖x‖ ^ 2) :=
    (isCompact_closedBall (0 : E) R').of_isClosed_subset (isClosed_tsupport _) hχ_supp
  have hpolar : ∫ x, ρ (‖x‖ ^ 2) * f x ∂μ =
      ∫ s in (0 : ℝ)..R, ρ (s ^ 2) * (s ^ (n - 1) * Φ s) := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _
      (hprod_cont.integrable_of_hasCompactSupport hχ_cs.mul_right)]
    have hinner : ∀ s ∈ Ioi (0 : ℝ), s ^ (n - 1) •
        ∫ θ : sphere (0 : E) 1, ρ (‖s • (θ : E)‖ ^ 2) * f (s • (θ : E)) ∂μ.toSphere =
          ρ (s ^ 2) * (s ^ (n - 1) * Φ s) := fun s hs ↦ by
      have hnorm : ∀ θ : sphere (0 : E) 1, ‖s • (θ : E)‖ = s := fun θ ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg (le_of_lt hs)]
      simp_rw [hnorm, MeasureTheory.integral_const_mul, smul_eq_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, intervalIntegral.integral_of_le hR.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (f := fun s ↦ ρ (s ^ 2) * (s ^ (n - 1) * Φ s))
      measurableSet_Ioi Ioc_subset_Ioi_self fun s hs ↦ ?_
    have hsR : R < s := lt_of_not_ge fun hle ↦ hs.2 ⟨hs.1, hle⟩
    have hsq : R' ^ 2 ≤ s ^ 2 := by nlinarith
    simp [hρ0 _ hsq]
  set G : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, t ^ (n - 1) * Φ t
  have hG_int : ContinuousOn (fun t : ℝ ↦ t ^ (n - 1) * Φ t) (Icc 0 R) :=
    (continuousOn_pow _).mul hΦc
  have hG_cont : ContinuousOn G (Icc 0 R) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := R)
      (by rw [uIcc_of_le hR.le]; exact hG_int.integrableOn_Icc)
    rwa [uIcc_of_le hR.le] at hprim
  have hG_deriv : ∀ s ∈ Ioo 0 R, HasDerivAt G (s ^ (n - 1) * Φ s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hG_int.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      ((hG_int.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hG_int.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hu1_deriv : ∀ s ∈ Ioo 0 R, HasDerivAt (fun t : ℝ ↦ ρ (t ^ 2)) (2 * s * deriv ρ (s ^ 2)) s :=
    fun s _ ↦ by
      simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using
        ((hρ.differentiable (by simp) (s ^ 2)).hasDerivAt).comp s (hasDerivAt_pow 2 s)
  have hu1_cont : ContinuousOn (fun s : ℝ ↦ ρ (s ^ 2)) (uIcc 0 R) := by
    rw [uIcc_of_le hR.le]; exact (hρ.continuous.comp (continuous_pow 2)).continuousOn
  have hG_uicc : ContinuousOn G (uIcc 0 R) := by rw [uIcc_of_le hR.le]; exact hG_cont
  have hu1'_int : IntervalIntegrable (fun s : ℝ ↦ 2 * s * deriv ρ (s ^ 2)) volume 0 R :=
    ((continuous_const.mul continuous_id).mul
      (((contDiff_infty_iff_deriv.mp hρ).2.continuous).comp
        (continuous_pow 2))).intervalIntegrable _ _
  have hibp1 : ∫ s in (0 : ℝ)..R, ρ (s ^ 2) * (s ^ (n - 1) * Φ s) =
      -∫ s in (0 : ℝ)..R, (2 * s * deriv ρ (s ^ 2)) * G s := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := 0) (b := R) (u := fun s ↦ ρ (s ^ 2)) (u' := fun s ↦ 2 * s * deriv ρ (s ^ 2))
      (v := G) (v' := fun s ↦ s ^ (n - 1) * Φ s) hu1_cont hG_uicc
      (by rw [min_eq_left hR.le, max_eq_right hR.le]; exact hu1_deriv)
      (by rw [min_eq_left hR.le, max_eq_right hR.le]; exact hG_deriv)
      hu1'_int (hG_int.intervalIntegrable_of_Icc hR.le)
    have hρR : ρ (R ^ 2) = 0 := hρ0 _ (by nlinarith)
    have hG0 : G 0 = 0 := intervalIntegral.integral_same
    rw [hρR, hG0, zero_mul, mul_zero, sub_self, zero_sub] at h; exact h
  set F : ℝ → ℝ := fun s ↦ s ^ (1 - (n : ℤ)) * G s
  set P : ℝ → ℝ := radialPizzettiOp n Φ
  have hF_cont : ContinuousOn F (Icc 0 R) := continuousOn_radialPizzetti_inner hn hR.le hΦc
  have hP_cont : ContinuousOn P (Icc 0 R) := continuousOn_radialPizzettiOp hn hR.le hΦc
  have hP_deriv : ∀ s ∈ Ioo 0 R, HasDerivAt P (F s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hF_cont.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      ((hF_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hF_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hrewrite : ∫ s in (0 : ℝ)..R, (2 * s * deriv ρ (s ^ 2)) * G s =
      2 * ∫ s in (0 : ℝ)..R, ψ s * F s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le hR.le] at hs
    have hpow : s ^ n * s ^ (1 - (n : ℤ)) = s := by
      rw [mul_comm, ← zpow_natCast s n, ← zpow_add₀ hs.1.ne']; simp
    calc (2 * s * deriv ρ (s ^ 2)) * G s
        = 2 * (s ^ n * s ^ (1 - (n : ℤ))) * deriv ρ (s ^ 2) * G s := by rw [hpow]
      _ = 2 * (ψ s * F s) := by rw [hψρ s hs.1]; ring
  have hibp2 : ∫ s in (0 : ℝ)..R, ψ s * F s = -∫ s in (0 : ℝ)..R, deriv ψ s * P s := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := 0) (b := R) (u := ψ) (u' := deriv ψ) (v := P) (v' := F)
      hψ.continuous.continuousOn (by rw [uIcc_of_le hR.le]; exact hP_cont)
      (fun s _ ↦ (hψ.differentiable (by simp) s).hasDerivAt)
      (by rw [min_eq_left hR.le, max_eq_right hR.le]; exact hP_deriv)
      ((contDiff_infty_iff_deriv.mp hψ).2.continuous.intervalIntegrable _ _)
      (hF_cont.intervalIntegrable_of_Icc hR.le)
    have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).1.ne rfl
    have hψR : ψ R = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).2.ne rfl
    rw [hψR, hψ0, zero_mul, zero_mul, sub_self, zero_sub] at h; exact h
  have hext : ∫ s in (0 : ℝ)..R, deriv ψ s * P s = ∫ s, deriv ψ s * P s := by
    rw [intervalIntegral.integral_of_le hR.le]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
    have hnot : s ∉ tsupport (deriv ψ) := fun h ↦
      have hm := hψs (tsupport_deriv_subset h); hs ⟨hm.1, hm.2.le⟩
    simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hpolar, hibp1, hrewrite, hibp2, hext]; ring

/-- **One-step spherical Green–Pizzetti identity.** -/
theorem average_toSphere_eq_add_radialPizzettiOp {u : E → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ContDiffOn ℝ 2 u (ball (0 : E) R)) (huc : ContinuousOn u (closedBall (0 : E) R))
    (hΔc : ContinuousOn (Δ u) (closedBall (0 : E) R)) {s : ℝ} (hs : s ∈ Icc 0 R) :
    ⨍ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere =
      u 0 + radialPizzettiOp (Module.finrank ℝ E)
        (fun t ↦ ⨍ θ : sphere (0 : E) 1, Δ u (t • (θ : E)) ∂μ.toSphere) s := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  set Φu : ℝ → ℝ := fun t ↦ ∫ θ : sphere (0 : E) 1, u (t • (θ : E)) ∂μ.toSphere
  set ΦΔ : ℝ → ℝ := fun t ↦ ∫ θ : sphere (0 : E) 1, Δ u (t • (θ : E)) ∂μ.toSphere
  set D : ℝ → ℝ := fun t ↦ Φu t - radialPizzettiOp n ΦΔ t
  have hΦuc : ContinuousOn Φu (Icc 0 R) := huc.integral_toSphere_smul
  have hΦΔc : ContinuousOn ΦΔ (Icc 0 R) := hΔc.integral_toSphere_smul
  have hDc : ContinuousOn D (Icc 0 R) := hΦuc.sub (continuousOn_radialPizzettiOp hn hR.le hΦΔc)
  have hdist : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 R →
      ∫ t, deriv ψ t • D t = 0 := fun ψ hψ hψs ↦ by
    obtain ⟨R', hR'0, hR'R, ρ, hρ, hρ0, -, hψρ⟩ :=
      TauCeti.exists_contDiff_eq_pow_mul_deriv n hR hψ hψs
    have hσ : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.mp hρ).2
    set Ω : Opens E := ⟨ball (0 : E) R, isOpen_ball⟩
    have hχ_supp : tsupport (fun x : E ↦ ρ (‖x‖ ^ 2)) ⊆ closedBall (0 : E) R' := by
      refine (closure_mono fun x hx ↦ ?_).trans closure_ball_subset_closedBall
      rw [mem_ball_zero_iff]; by_contra h
      exact hx (hρ0 _ (pow_le_pow_left₀ hR'0.le (not_lt.mp h) 2))
    have hχΩ : tsupport (fun x : E ↦ ρ (‖x‖ ^ 2)) ⊆ Ω := hχ_supp.trans (closedBall_subset_ball hR'R)
    let χ : 𝓓(Ω, ℝ) := ⟨fun x ↦ ρ (‖x‖ ^ 2), hρ.comp (contDiff_norm_sq ℝ),
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hχ_supp, hχΩ⟩
    have hχ_coe : (χ : E → ℝ) = fun x ↦ ρ (‖x‖ ^ 2) := rfl
    have hgreen : ∫ x, Δ (χ : E → ℝ) x * u x ∂μ = ∫ x, ρ (‖x‖ ^ 2) * Δ u x ∂μ := by
      simpa [hχ_coe, smul_eq_mul] using
        hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := μ) (Ω := Ω) χ
    have hΔχ : Δ (χ : E → ℝ) = fun x ↦ 4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) +
        2 * (n : ℝ) * deriv ρ (‖x‖ ^ 2) := by
      funext x; rw [hχ_coe, (hρ.of_le (by simp)).laplacian_comp_norm_sq]
    have hΔcont : Continuous (Δ (χ : E → ℝ)) :=
      ((hρ.comp (contDiff_norm_sq ℝ)).of_le (by simp)).continuous_laplacian
    have hf_cont : Continuous fun x ↦ Δ (χ : E → ℝ) x * u x :=
      (hΔcont.continuousOn.mul hu.continuousOn).continuous_of_tsupport_subset isOpen_ball
        (tsupport_mul_subset_left.trans ((TauCeti.tsupport_laplacian_subset _).trans hχΩ))
    have hLHS : ∫ x, Δ (χ : E → ℝ) x * u x ∂μ = 2 * ∫ t, deriv ψ t * Φu t := by
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _
        (hf_cont.integrable_of_hasCompactSupport (χ.hasCompactSupport.laplacian).mul_right)]
      have hinner : ∀ t ∈ Ioi (0 : ℝ), t ^ (n - 1) •
          ∫ θ : sphere (0 : E) 1, Δ (χ : E → ℝ) (t • (θ : E)) * u (t • (θ : E)) ∂μ.toSphere =
            (2 * deriv ψ t) * Φu t := fun t ht ↦ by
        have htpos : 0 < t := ht
        have hnorm : ∀ θ : sphere (0 : E) 1, ‖t • (θ : E)‖ = t := fun θ ↦ by
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg htpos.le]
        simp_rw [hΔχ, hnorm, MeasureTheory.integral_const_mul, smul_eq_mul]
        rw [← mul_assoc, TauCeti.pow_mul_add_eq_two_mul_deriv
          Module.finrank_pos.ne' (hσ.differentiable (by simp) (t ^ 2)) hψρ htpos]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_]
      · simp_rw [mul_assoc]; rw [MeasureTheory.integral_const_mul]
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hψs (tsupport_deriv_subset h)).1]
    have hRHS : ∫ x, ρ (‖x‖ ^ 2) * Δ u x ∂μ = 2 * ∫ t, deriv ψ t * radialPizzettiOp n ΦΔ t :=
      integral_radial_mul_eq_two_mul_integral_deriv_pizzetti (μ := μ) hR hR'0 hR'R hψ hψs hρ hρ0
        hψρ hΔc
    have heq : ∫ t, deriv ψ t * Φu t = ∫ t, deriv ψ t * radialPizzettiOp n ΦΔ t := by linarith
    have hψ'_supp : tsupport (deriv ψ) ⊆ Ioo 0 R := tsupport_deriv_subset.trans hψs
    have hψ'_cs : HasCompactSupport (deriv ψ) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hψ'_supp.trans Ioo_subset_Icc_self)
    have hint₁ : Integrable fun t ↦ deriv ψ t * Φu t :=
      (((contDiff_infty_iff_deriv.mp hψ).2.continuous.continuousOn.mul
        (hΦuc.mono Ioo_subset_Icc_self)).continuous_of_tsupport_subset isOpen_Ioo
          (tsupport_mul_subset_left.trans hψ'_supp)).integrable_of_hasCompactSupport
        hψ'_cs.mul_right
    have hint₂ : Integrable fun t ↦ deriv ψ t * radialPizzettiOp n ΦΔ t :=
      (((contDiff_infty_iff_deriv.mp hψ).2.continuous.continuousOn.mul
        ((continuousOn_radialPizzettiOp hn hR.le hΦΔc).mono
          Ioo_subset_Icc_self)).continuous_of_tsupport_subset isOpen_Ioo
          (tsupport_mul_subset_left.trans hψ'_supp)).integrable_of_hasCompactSupport
        hψ'_cs.mul_right
    simp_rw [smul_eq_mul, D, mul_sub]; rw [integral_sub hint₁ hint₂, heq, sub_self]
  obtain ⟨c, hc⟩ :=
    (hDc.mono Ioo_subset_Icc_self).exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hdist
  have hIcc : EqOn D (fun _ ↦ c) (Icc 0 R) :=
    hc.of_subset_closure hDc continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hR.ne])
  have hDs : D s = D 0 := (hIcc hs).trans (hIcc ⟨le_rfl, hR.le⟩).symm
  have hD0 : D 0 = μ.toSphere.real univ * u 0 := by simp [D, Φu, integral_const, smul_eq_mul]
  have hΦeq : Φu s = μ.toSphere.real univ * u 0 + radialPizzettiOp n ΦΔ s := by
    have : Φu s - radialPizzettiOp n ΦΔ s = μ.toSphere.real univ * u 0 := hD0 ▸ hDs; linarith
  have havg_u : ⨍ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere =
      (μ.toSphere.real univ)⁻¹ * Φu s := by rw [average_eq, smul_eq_mul]
  have havg_Δ : (fun t ↦ ⨍ θ : sphere (0 : E) 1, Δ u (t • (θ : E)) ∂μ.toSphere) =
      fun t ↦ (μ.toSphere.real univ)⁻¹ * ΦΔ t := by ext t; rw [average_eq, smul_eq_mul]
  rw [havg_u, hΦeq, mul_add, inv_mul_cancel_left₀ measureReal_univ_ne_zero, havg_Δ,
    radialPizzettiOp_const_mul]

omit [Nontrivial E] in
private lemma continuousOn_average_toSphere_smul {v : E → ℝ} {R : ℝ}
    (hv : ContinuousOn v (closedBall (0 : E) R)) :
    ContinuousOn (fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1, v (t • (θ : E)) ∂μ.toSphere) (Icc 0 R) := by
  have heq : (fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1, v (t • (θ : E)) ∂μ.toSphere) =
      fun t ↦ (μ.toSphere.real univ)⁻¹ * ∫ θ : sphere (0 : E) 1, v (t • (θ : E)) ∂μ.toSphere := by
    ext t; rw [average_eq, smul_eq_mul]
  rw [heq]; exact continuousOn_const.mul hv.integral_toSphere_smul

private lemma average_toSphere_eq_pizzetti_add_remainder_zero {m : ℕ} {u : E → ℝ} {R : ℝ}
    (hR : 0 < R) (hu : ∀ x ∈ closedBall (0 : E) R, ContDiffAt ℝ (2 * m : ℕ) u x)
    {s : ℝ} (hs : s ∈ Icc 0 R) :
    ⨍ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere =
      (∑ j : Fin m, pizzettiSphereCoeff (Module.finrank ℝ E) j * s ^ (2 * (j : ℕ)) *
          iteratedLaplacian j u 0) +
        (radialPizzettiOp (Module.finrank ℝ E))^[m]
          (fun t ↦ ⨍ θ : sphere (0 : E) 1, iteratedLaplacian m u (t • (θ : E)) ∂μ.toSphere) s := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  induction m generalizing u s with
  | zero => simp
  | succ m ih =>
    have hu_le : ∀ x ∈ closedBall (0 : E) R, ContDiffAt ℝ (2 * m : ℕ) u x := fun x hx ↦
      (hu x hx).of_le (by exact_mod_cast (show 2 * m ≤ 2 * (m + 1) by omega))
    have hΔm_cd : ∀ x ∈ closedBall (0 : E) R, ContDiffAt ℝ 2 (iteratedLaplacian m u) x :=
      fun x hx ↦ (hu x hx).iteratedLaplacian (by
        have hcast : 2 + 2 * m = 2 * (m + 1) := by omega
        have hcast' : (2 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) =
            ((2 * (m + 1) : ℕ) : WithTop ℕ∞) := by rw [← hcast, Nat.cast_add]; rfl
        exact hcast'.le)
    have hΔm_cont : ContinuousOn (iteratedLaplacian m u) (closedBall (0 : E) R) :=
      fun x hx ↦ (hΔm_cd x hx).continuousAt.continuousWithinAt
    have hΔm1_cont : ContinuousOn (Δ (iteratedLaplacian m u)) (closedBall (0 : E) R) :=
      fun x hx ↦ ((hΔm_cd x hx).laplacian (k := 0) (by norm_num)).continuousAt.continuousWithinAt
    have hstep : EqOn (fun t ↦ ⨍ θ : sphere (0 : E) 1,
          iteratedLaplacian m u (t • (θ : E)) ∂μ.toSphere)
        (fun t ↦ iteratedLaplacian m u 0 + radialPizzettiOp n
          (fun τ ↦ ⨍ θ : sphere (0 : E) 1,
            iteratedLaplacian (m + 1) u (τ • (θ : E)) ∂μ.toSphere) t) (Icc 0 R) := fun t ht ↦ by
      rw [iteratedLaplacian_succ]
      exact average_toSphere_eq_add_radialPizzettiOp (μ := μ) hR
        (fun x hx ↦ (hΔm_cd x (ball_subset_closedBall hx)).contDiffWithinAt)
        hΔm_cont hΔm1_cont ht
    have hΔm1_avg_cont : ContinuousOn
        (fun τ ↦ ⨍ θ : sphere (0 : E) 1, iteratedLaplacian (m + 1) u (τ • (θ : E)) ∂μ.toSphere)
        (Icc 0 R) := by
      rw [iteratedLaplacian_succ]; exact continuousOn_average_toSphere_smul hΔm1_cont
    have hadd_iter : ∀ k : ℕ, ∀ t ∈ Icc 0 R,
        (radialPizzettiOp n)^[k] (fun τ ↦ iteratedLaplacian m u 0 + radialPizzettiOp n
          (fun ρ ↦ ⨍ θ : sphere (0 : E) 1,
            iteratedLaplacian (m + 1) u (ρ • (θ : E)) ∂μ.toSphere) τ) t =
        (radialPizzettiOp n)^[k] (fun _ ↦ iteratedLaplacian m u 0) t +
        (radialPizzettiOp n)^[k + 1]
          (fun ρ ↦ ⨍ θ : sphere (0 : E) 1,
            iteratedLaplacian (m + 1) u (ρ • (θ : E)) ∂μ.toSphere) t := by
      intro k; induction k with
      | zero => intro t _; rfl
      | succ k ihk =>
        intro t ht
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply' (radialPizzettiOp n) (k + 1),
          radialPizzettiOp_congr_Icc n ht.1 (fun τ hτ ↦ ihk τ ⟨hτ.1, hτ.2.trans ht.2⟩)]
        exact radialPizzettiOp_add hn hR.le
          (continuousOn_radialPizzettiOp_iterate hn hR.le k continuousOn_const)
          (continuousOn_radialPizzettiOp_iterate hn hR.le (k + 1) hΔm1_avg_cont) ht
    rw [ih hu_le hs, Fin.sum_univ_castSucc,
      radialPizzettiOp_iterate_congr_Icc n m hstep hs, hadd_iter m s hs,
      radialPizzettiOp_iterate_const hn m (iteratedLaplacian m u 0) hs.1]
    simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- The solid (ball-averaged) `m`-step Pizzetti remainder of `u` at center `x₀` and radius `r`. -/
noncomputable def pizzettiBallRemainder (μ : Measure E) (m : ℕ) (u : E → ℝ) (x₀ : E) (r : ℝ) :
    ℝ :=
  (Module.finrank ℝ E : ℝ) / r ^ (Module.finrank ℝ E) *
    ∫ s in (0 : ℝ)..r, s ^ (Module.finrank ℝ E - 1) *
      (radialPizzettiOp (Module.finrank ℝ E))^[m]
        (fun t ↦ ⨍ θ : sphere (0 : E) 1, iteratedLaplacian m u (x₀ + t • (θ : E)) ∂μ.toSphere) s

omit [BorelSpace E] [Nontrivial E] in
/-- Definitional unfolding of `pizzettiBallRemainder`. -/
theorem pizzettiBallRemainder_def (μ : Measure E) (m : ℕ) (u : E → ℝ) (x₀ : E) (r : ℝ) :
    pizzettiBallRemainder μ m u x₀ r =
      (Module.finrank ℝ E : ℝ) / r ^ (Module.finrank ℝ E) *
        ∫ s in (0 : ℝ)..r, s ^ (Module.finrank ℝ E - 1) *
          (radialPizzettiOp (Module.finrank ℝ E))^[m]
            (fun t ↦ ⨍ θ : sphere (0 : E) 1,
              iteratedLaplacian m u (x₀ + t • (θ : E)) ∂μ.toSphere) s := rfl

private lemma toSphere_real_univ_div_measureReal_ball {r : ℝ} (hr : 0 < r) :
    μ.toSphere.real univ / μ.real (ball (0 : E) r) =
      (Module.finrank ℝ E : ℝ) / r ^ (Module.finrank ℝ E) := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have hr_pos : 0 < r ^ n := pow_pos hr n
  have hball_pos : 0 < μ.real (ball (0 : E) r) := Metric.measureReal_ball_pos μ 0 hr
  have hint : ∫ s in Ioo (0 : ℝ) r, s ^ (n - 1) = r ^ n / n := by
    have hncast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_pow,
      zero_pow (by omega), sub_zero, Nat.sub_add_cancel hn, hncast]
  have hvol := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (μ := μ) (R := r)
  rw [hint] at hvol; rw [div_eq_div_iff hball_pos.ne' hr_pos.ne', ← hvol]; field_simp

/-- **Iterated solid Pizzetti expansion with remainder.** -/
theorem setAverage_ball_eq_pizzetti_add_remainder {m : ℕ} {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hR : 0 < R) (hu : ∀ x ∈ closedBall x₀ R, ContDiffAt ℝ (2 * m : ℕ) u x)
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    ⨍ y in ball x₀ r, u y ∂μ =
      (∑ j : Fin m, pizzettiBallCoeff (Module.finrank ℝ E) j * r ^ (2 * (j : ℕ)) *
          iteratedLaplacian j u x₀) +
        pizzettiBallRemainder μ m u x₀ r := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  set v : E → ℝ := fun y ↦ u (y + x₀)
  have hv_cd : ∀ y ∈ closedBall (0 : E) R, ContDiffAt ℝ (2 * m : ℕ) v y := fun y hy ↦
    (hu (y + x₀) (by simpa [mem_closedBall, dist_eq_norm] using hy)).comp y
      (contDiffAt_id.add contDiffAt_const)
  have hv_cont : ContinuousOn v (closedBall (0 : E) R) :=
    fun y hy ↦ (hv_cd y hy).continuousAt.continuousWithinAt
  have hv_int : IntegrableOn v (ball (0 : E) r) μ :=
    ((hv_cont.mono (closedBall_subset_closedBall hr.2)).integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have havg_eq : ⨍ y in ball x₀ r, u y ∂μ =
      (n : ℝ) / r ^ n * ∫ s in (0 : ℝ)..r, s ^ (n - 1) *
        ⨍ θ : sphere (0 : E) 1, v (s • (θ : E)) ∂μ.toSphere := by
    rw [setAverage_eq, smul_eq_mul, Measure.addHaar_real_ball_center,
      TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add,
      TauCeti.setIntegral_ball_zero_eq_integral_Ioo hv_int, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.1.le]
    have hsp : ∀ s : ℝ, s ^ (n - 1) • ∫ θ : sphere (0 : E) 1, v (s • (θ : E)) ∂μ.toSphere =
        μ.toSphere.real univ * (s ^ (n - 1) *
          ⨍ θ : sphere (0 : E) 1, v (s • (θ : E)) ∂μ.toSphere) := fun s ↦ by
      rw [average_eq, smul_eq_mul, smul_eq_mul]
      have hne : μ.toSphere.real univ ≠ 0 := measureReal_univ_ne_zero; field_simp
    rw [intervalIntegral.integral_congr fun s _ ↦ hsp s, intervalIntegral.integral_const_mul,
      ← mul_assoc, ← div_eq_inv_mul, toSphere_real_univ_div_measureReal_ball (μ := μ) hr.1]
  have hlap_v : ∀ k : ℕ, ∀ y : E, iteratedLaplacian k v y = iteratedLaplacian k u (y + x₀) :=
    fun k y ↦ congrFun (iteratedLaplacian_comp_add_right k u x₀) y
  have hΔm_v_cont : ContinuousOn (iteratedLaplacian m v) (closedBall (0 : E) R) := fun y hy ↦
    ((hv_cd y hy).iteratedLaplacian (k := 0) (by rw [zero_add])).continuousAt.continuousWithinAt
  have hrem_cont : ContinuousOn ((radialPizzettiOp n)^[m]
        (fun t ↦ ⨍ θ : sphere (0 : E) 1, iteratedLaplacian m v (t • (θ : E)) ∂μ.toSphere))
      (Icc 0 R) :=
    continuousOn_radialPizzettiOp_iterate hn hR.le m (continuousOn_average_toSphere_smul hΔm_v_cont)
  have hfeq : (fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1,
        iteratedLaplacian m u (x₀ + t • (θ : E)) ∂μ.toSphere) =
      fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1, iteratedLaplacian m v (t • (θ : E)) ∂μ.toSphere := by
    funext t; congr 1; funext θ; rw [hlap_v, add_comm]
  have hcongr : ∀ s ∈ uIcc (0 : ℝ) r,
      s ^ (n - 1) * ⨍ θ : sphere (0 : E) 1, v (s • (θ : E)) ∂μ.toSphere =
        (∑ j : Fin m, pizzettiSphereCoeff n j * iteratedLaplacian j u x₀ *
            s ^ (n - 1 + 2 * (j : ℕ))) +
          s ^ (n - 1) * (radialPizzettiOp n)^[m]
            (fun t ↦ ⨍ θ : sphere (0 : E) 1,
              iteratedLaplacian m u (x₀ + t • (θ : E)) ∂μ.toSphere) s := fun s hs ↦ by
    rw [uIcc_of_le hr.1.le] at hs
    rw [average_toSphere_eq_pizzetti_add_remainder_zero (μ := μ) hR hv_cd ⟨hs.1, hs.2.trans hr.2⟩,
      mul_add, Finset.mul_sum, hfeq]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hlap_v j 0, zero_add, pow_add]; ring
  have hrem_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (n - 1) * (radialPizzettiOp n)^[m]
      (fun t ↦ ⨍ θ : sphere (0 : E) 1,
        iteratedLaplacian m u (x₀ + t • (θ : E)) ∂μ.toSphere) s) volume 0 r := by
    rw [hfeq]
    exact (((continuousOn_pow _).mul hrem_cont).mono
      (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1.le
  have hpoly_int : ∀ j : Fin m, IntervalIntegrable (fun s : ℝ ↦ pizzettiSphereCoeff n j *
      iteratedLaplacian j u x₀ * s ^ (n - 1 + 2 * (j : ℕ))) volume 0 r := fun _ ↦
    (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  have hsum_int : IntervalIntegrable (fun s : ℝ ↦
      ∑ j : Fin m, pizzettiSphereCoeff n j * iteratedLaplacian j u x₀ *
        s ^ (n - 1 + 2 * (j : ℕ))) volume 0 r := by
    have hfn : (fun s : ℝ ↦ ∑ j : Fin m, pizzettiSphereCoeff n j * iteratedLaplacian j u x₀ *
        s ^ (n - 1 + 2 * (j : ℕ))) =
      ∑ j : Fin m, fun s : ℝ ↦ pizzettiSphereCoeff n j * iteratedLaplacian j u x₀ *
        s ^ (n - 1 + 2 * (j : ℕ)) := by funext s; simp only [Finset.sum_apply]
    rw [hfn]
    exact IntervalIntegrable.sum _ fun j _ ↦ hpoly_int j
  rw [havg_eq, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add hsum_int hrem_int,
    intervalIntegral.integral_finsetSum fun j _ ↦ hpoly_int j, mul_add, Finset.mul_sum,
    pizzettiBallRemainder_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
  have hexp : n - 1 + 2 * (j : ℕ) + 1 = n + 2 * (j : ℕ) := by omega
  have hden : ((n - 1 + 2 * (j : ℕ) : ℕ) : ℝ) + 1 = (n : ℝ) + 2 * (j : ℕ) := by
    have h : ((n - 1 + 2 * (j : ℕ) + 1 : ℕ) : ℝ) = ((n + 2 * (j : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast hexp
    rw [Nat.cast_add, Nat.cast_one] at h; simpa [Nat.cast_add, Nat.cast_mul] using h
  have hr_ne : r ^ n ≠ 0 := (pow_pos hr.1 n).ne'
  rw [hexp, hden, pow_add, pizzettiBallCoeff_def]; field_simp

/-- **Exact solid Pizzetti polynomial identity for `m`-polyharmonic functions.** -/
theorem PolyharmonicOnNhd.setAverage_ball_eq_pizzetti {m : ℕ} {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hu : PolyharmonicOnNhd m u (closedBall x₀ R)) (hR : 0 < R) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    ⨍ y in ball x₀ r, u y ∂μ =
      ∑ j : Fin m, pizzettiBallCoeff (Module.finrank ℝ E) j * r ^ (2 * (j : ℕ)) *
        InnerProductSpace.iteratedLaplacian j u x₀ := by
  rw [setAverage_ball_eq_pizzetti_add_remainder (μ := μ) hR (fun x hx ↦ (hu x hx).contDiffAt) hr]
  suffices hrem : pizzettiBallRemainder μ m u x₀ r = 0 by rw [hrem, add_zero]
  rw [pizzettiBallRemainder_def]
  have hzero : EqOn (fun t ↦ ⨍ θ : sphere (0 : E) 1,
      InnerProductSpace.iteratedLaplacian m u (x₀ + t • (θ : E)) ∂μ.toSphere) (0 : ℝ → ℝ)
      (Icc 0 r) := fun t ht ↦ by
    have hmem : ∀ θ : sphere (0 : E) 1, x₀ + t • (θ : E) ∈ closedBall x₀ R := fun θ ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ,
        mul_one, Real.norm_of_nonneg ht.1]; exact ht.2.trans hr.2
    simp [fun θ ↦ hu.iteratedLaplacian_eq_zero (hmem θ)]
  have hiter_zero : ∀ k : ℕ, (radialPizzettiOp (Module.finrank ℝ E))^[k] (0 : ℝ → ℝ) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, radialPizzettiOp_zero_fun]
  have hint0 : ∫ s in (0 : ℝ)..r, s ^ (Module.finrank ℝ E - 1) *
      (radialPizzettiOp (Module.finrank ℝ E))^[m]
        (fun t ↦ ⨍ θ : sphere (0 : E) 1,
          InnerProductSpace.iteratedLaplacian m u (x₀ + t • (θ : E)) ∂μ.toSphere) s = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hr.1.le] at hs
    rw [radialPizzettiOp_iterate_congr_Icc _ m hzero hs, hiter_zero m, Pi.zero_apply, mul_zero]
  rw [hint0, mul_zero]

/-- Asymptotic limit of the normalized Pizzetti remainder as `r → 0+`:
`pizzettiBallRemainder μ m u x₀ r / r ^ (2 * m) → pizzettiBallCoeff (finrank ℝ E) m * Δ^m u x₀`. -/
theorem tendsto_pizzettiBallRemainder_div_pow {m : ℕ} {u : E → ℝ} {x₀ : E}
    (hu : ContDiffAt ℝ (2 * m : ℕ) u x₀) :
    Tendsto (fun r : ℝ ↦ pizzettiBallRemainder μ m u x₀ r / r ^ (2 * m)) (𝓝[>] 0)
      (𝓝 (pizzettiBallCoeff (Module.finrank ℝ E) m * iteratedLaplacian m u x₀)) := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have hcont : ContinuousAt (iteratedLaplacian m u) x₀ :=
    (hu.iteratedLaplacian (k := 0) (by simp)).continuousAt
  have hball_const : ∀ (c r : ℝ), 0 < r →
      (n : ℝ) / r ^ n * ∫ s in (0 : ℝ)..r, s ^ (n - 1) *
        (radialPizzettiOp n)^[m] (fun _ : ℝ ↦ c) s = pizzettiBallCoeff n m * c * r ^ (2 * m) := by
    intro c r hr
    have hcongr : ∀ s ∈ uIcc (0 : ℝ) r,
        s ^ (n - 1) * (radialPizzettiOp n)^[m] (fun _ : ℝ ↦ c) s =
          pizzettiSphereCoeff n m * c * s ^ (n - 1 + 2 * m) := fun s hs ↦ by
      rw [uIcc_of_le hr.le] at hs; rw [radialPizzettiOp_iterate_const hn m c hs.1, pow_add]; ring
    have hexp : n - 1 + 2 * m + 1 = n + 2 * m := by omega
    have hden : ((n - 1 + 2 * m : ℕ) : ℝ) + 1 = (n : ℝ) + 2 * m := by
      have h : ((n - 1 + 2 * m + 1 : ℕ) : ℝ) = ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast hexp
      rw [Nat.cast_add, Nat.cast_one] at h; simpa [Nat.cast_add, Nat.cast_mul] using h
    have hr_ne : r ^ n ≠ 0 := (pow_pos hr n).ne'
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (by omega), sub_zero, hexp, hden, pow_add, pizzettiBallCoeff_def]; field_simp
  rw [Metric.tendsto_nhds]; intro ε hε
  set b := pizzettiBallCoeff n m
  have hb_pos : 0 < b := pizzettiBallCoeff_pos hn m
  set η : ℝ := ε / (2 * b)
  have hη : 0 < η := by positivity
  have hne : ((2 * m : ℕ) : WithTop ℕ∞) ≠ (⊤ : ℕ∞) := by
    rw [← WithTop.coe_natCast]; intro heq
    exact ENat.natCast_ne_top (2 * m) (WithTop.coe_inj.mp heq)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
    ((hu.eventually hne).and (hcont.eventually (Metric.ball_mem_nhds _ hη)))
  refine eventually_of_mem (Ioo_mem_nhdsGT (half_pos hδ)) fun r hr ↦ ?_
  have hr_pos : 0 < r := hr.1
  have hr_lt : r < δ := hr.2.trans (half_lt_self hδ)
  have hΔm_cont : ContinuousOn (iteratedLaplacian m u) (closedBall x₀ r) := fun y hy ↦
    ((hδ_prop (lt_of_le_of_lt (mem_closedBall.mp hy) hr_lt)).1.iteratedLaplacian
      (k := 0) (by simp)).continuousAt.continuousWithinAt
  have hΔm_shift : ContinuousOn (fun y : E ↦ iteratedLaplacian m u (y + x₀)) (closedBall 0 r) :=
    hΔm_cont.comp (continuousOn_id.add continuousOn_const) fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hy
  set g : ℝ → ℝ := fun t ↦ ⨍ θ : sphere (0 : E) 1,
    iteratedLaplacian m u (x₀ + t • (θ : E)) ∂μ.toSphere
  have hg_cont : ContinuousOn g (Icc 0 r) := by
    have heq : g = fun t ↦ ⨍ θ : sphere (0 : E) 1,
        (fun y ↦ iteratedLaplacian m u (y + x₀)) (t • (θ : E)) ∂μ.toSphere := by
      funext t; dsimp only [g]
      exact average_congr (ae_of_all _ fun θ ↦ by dsimp only; rw [add_comm])
    rw [heq]; exact continuousOn_average_toSphere_smul hΔm_shift
  set c := iteratedLaplacian m u x₀
  have hbounds : ∀ t ∈ Icc 0 r, c - η ≤ g t ∧ g t ≤ c + η := fun t ht ↦ by
    have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
    have hpt : ∀ θ : sphere (0 : E) 1,
        c - η ≤ iteratedLaplacian m u (x₀ + t • (θ : E)) ∧
        iteratedLaplacian m u (x₀ + t • (θ : E)) ≤ c + η := fun θ ↦ by
      have hdist : dist (x₀ + t • (θ : E)) x₀ < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
          Real.norm_of_nonneg ht.1]; exact ht.2.trans_lt hr_lt
      have hball := (hδ_prop hdist).2
      rw [Real.dist_eq, abs_lt] at hball; exact ⟨by linarith [hball.1], by linarith [hball.2]⟩
    have hint : Integrable (fun θ : sphere (0 : E) 1 ↦
        iteratedLaplacian m u (x₀ + t • (θ : E))) μ.toSphere := by
      have hcomp := hΔm_cont.comp_continuous
        (Continuous.add continuous_const (Continuous.smul continuous_const continuous_subtype_val) :
          Continuous fun θ : sphere (0 : E) 1 ↦ x₀ + t • (θ : E)) fun θ ↦ by
          dsimp only [Pi.add_apply, Pi.smul_apply]
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg ht.1]
          exact ht.2
      exact hcomp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hinv_nn : 0 ≤ (μ.toSphere.real univ)⁻¹ := inv_nonneg.mpr measureReal_nonneg
    have hconst_int : ∀ c₀ : ℝ,
        (μ.toSphere.real univ)⁻¹ * ∫ _θ : sphere (0 : E) 1, c₀ ∂μ.toSphere = c₀ := fun c₀ ↦ by
      rw [integral_const, smul_eq_mul, inv_mul_cancel_left₀ measureReal_univ_ne_zero]
    constructor
    · rw [← hconst_int (c - η)]; simp only [g, average_eq, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_mono (integrable_const _) hint fun θ ↦ (hpt θ).1) hinv_nn
    · rw [← hconst_int (c + η)]; simp only [g, average_eq, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_mono hint (integrable_const _) fun θ ↦ (hpt θ).2) hinv_nn
  have hlo : b * (c - η) * r ^ (2 * m) ≤ pizzettiBallRemainder μ m u x₀ r := by
    rw [← hball_const (c - η) r hr_pos, pizzettiBallRemainder_def]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr_pos.le
      (((continuousOn_pow _).mul (continuousOn_radialPizzettiOp_iterate hn hr_pos.le m
        continuousOn_const)).intervalIntegrable_of_Icc hr_pos.le)
      (((continuousOn_pow _).mul (continuousOn_radialPizzettiOp_iterate hn hr_pos.le m
        hg_cont)).intervalIntegrable_of_Icc hr_pos.le)
      fun s hs ↦ mul_le_mul_of_nonneg_left (radialPizzettiOp_iterate_mono hn hr_pos.le m
        continuousOn_const hg_cont (fun t ht ↦ (hbounds t ht).1) s hs) (pow_nonneg hs.1 _))
      (by positivity)
  have hhi : pizzettiBallRemainder μ m u x₀ r ≤ b * (c + η) * r ^ (2 * m) := by
    rw [← hball_const (c + η) r hr_pos, pizzettiBallRemainder_def]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr_pos.le
      (((continuousOn_pow _).mul (continuousOn_radialPizzettiOp_iterate hn hr_pos.le m
        hg_cont)).intervalIntegrable_of_Icc hr_pos.le)
      (((continuousOn_pow _).mul (continuousOn_radialPizzettiOp_iterate hn hr_pos.le m
        continuousOn_const)).intervalIntegrable_of_Icc hr_pos.le)
      fun s hs ↦ mul_le_mul_of_nonneg_left (radialPizzettiOp_iterate_mono hn hr_pos.le m
        hg_cont continuousOn_const (fun t ht ↦ (hbounds t ht).2) s hs) (pow_nonneg hs.1 _))
      (by positivity)
  have hr2m : 0 < r ^ (2 * m) := pow_pos hr_pos (2 * m)
  rw [Real.dist_eq, abs_lt]
  have hlo' : b * (c - η) ≤ pizzettiBallRemainder μ m u x₀ r / r ^ (2 * m) :=
    (le_div_iff₀ hr2m).mpr hlo
  have hhi' : pizzettiBallRemainder μ m u x₀ r / r ^ (2 * m) ≤ b * (c + η) :=
    (div_le_iff₀ hr2m).mpr hhi
  have hbη : b * η = ε / 2 := by simp only [η]; field_simp
  constructor <;> linarith

end GreenPizzetti

end InnerProductSpace
