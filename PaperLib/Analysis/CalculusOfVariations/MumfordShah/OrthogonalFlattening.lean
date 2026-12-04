/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcGeometry
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
public import TauCeti.Analysis.PDE.EnergyForm.HyperplaneReflection

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcHolder
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Orthogonalized $C^{1, 1/2}$ Boundary Flattening and Reflected Elliptic Coefficients

Given a local $C^{1, 1/2}$ graph `y = φ(s)` with `φ 0 = deriv φ 0 = 0`, this module:
1. Smoothly cuts off `φ` to a global $C^{1, 1/2}$ function `φg` with arbitrarily small slope
   (`exists_global_c1Half_cutoff`).
2. Constructs the orthogonalized $C^{1, 1/2}$ flattening diffeomorphism
   `Φ(s, t) = (s - t ∫ θ(y) φg'(s + t y) dy, φg(s) + t)` whose pullback divergence-form
   elliptic coefficient `a = pullbackPrincipal Φ 1` equals the identity matrix along `{t = 0}`
   and whose even-reflected coefficient `reflectPrincipal e2Unit 0 a` is globally `(1/2)`-Hölder
   continuous and uniformly elliptic on every disk (`exists_orthogonal_flattening_c1Half`).

## Main declarations

- `PaperLib.MumfordShah.exists_global_c1Half_cutoff`
- `PaperLib.MumfordShah.exists_orthogonal_flattening_c1Half`

## References

* C. De Lellis and M. Focardi, *The Mumford–Shah Conjecture in Dimension Two*, EMS Tracts in
  Mathematics, Vol. 39, European Mathematical Society, Berlin, 2025, Chapter 3, Section 3.1.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Berlin, 2001, Chapter 8.
-/

public section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff

namespace PaperLib.MumfordShah

/-! ### Elementary Hölder-algebra helpers -/

private theorem holderWith_of_dist_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {C r : ℝ≥0} {f : α → β} (h : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderWith C r f :=
  holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ h x y)

/-- A function that is Lipschitz on a bounded set is `(1 / 2)`-Hölder on that set. -/
private theorem holderOnWith_half_of_lipschitzOnWith {α : Type*} [PseudoMetricSpace α]
    {f : α → ℝ} {s : Set α} {L D : ℝ} (hL : 0 ≤ L) (_hD : 0 ≤ D)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (hlip : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * dist x y) :
    HolderOnWith ⟨L * Real.sqrt D, by positivity⟩ (1 / 2 : ℝ≥0) f s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.dist_eq, show dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) = Real.sqrt (dist x y) by
    rw [Real.sqrt_eq_rpow]; norm_num]
  have hsqrt : Real.sqrt (dist x y) ≤ Real.sqrt D := Real.sqrt_le_sqrt (hdiam x hx y hy)
  calc |f x - f y| ≤ L * dist x y := hlip x hx y hy
    _ = L * Real.sqrt (dist x y) * Real.sqrt (dist x y) := by
        rw [mul_assoc, Real.mul_self_sqrt dist_nonneg]
    _ ≤ L * Real.sqrt D * Real.sqrt (dist x y) := by gcongr

/-- Sum of two `(1 / 2)`-Hölder real functions on a set `s`. -/
private theorem holderOnWith_add_real {α : Type*} [PseudoMetricSpace α]
    {f g : α → ℝ} {s : Set α} {Kf Kg : ℝ≥0}
    (hf : HolderOnWith Kf (1 / 2 : ℝ≥0) f s) (hg : HolderOnWith Kg (1 / 2 : ℝ≥0) g s) :
    HolderOnWith (Kf + Kg) (1 / 2 : ℝ≥0) (fun x ↦ f x + g x) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have h1 := hf.dist_le hx hy; have h2 := hg.dist_le hx hy; rw [Real.dist_eq] at h1 h2 ⊢
  rw [show (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) by ring]
  exact (abs_add_le _ _).trans <| (add_le_add h1 h2).trans_eq (by push_cast; ring)

/-- Product of two bounded `(1 / 2)`-Hölder real functions on a set `s`. -/
private theorem holderOnWith_mul_real {α : Type*} [PseudoMetricSpace α]
    {f g : α → ℝ} {s : Set α} {Kf Kg : ℝ≥0} {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf_bd : ∀ x ∈ s, |f x| ≤ Mf) (hg_bd : ∀ x ∈ s, |g x| ≤ Mg)
    (hf : HolderOnWith Kf (1 / 2 : ℝ≥0) f s) (hg : HolderOnWith Kg (1 / 2 : ℝ≥0) g s) :
    HolderOnWith ⟨Mg * Kf + Mf * Kg, by positivity⟩ (1 / 2 : ℝ≥0) (fun x ↦ f x * g x) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have h1 := hf.dist_le hx hy; have h2 := hg.dist_le hx hy; rw [Real.dist_eq] at h1 h2 ⊢
  rw [show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  calc |(f x - f y) * g x + f y * (g x - g y)|
      ≤ |f x - f y| * |g x| + |f y| * |g x - g y| := by
        simpa [abs_mul] using abs_add_le ((f x - f y) * g x) (f y * (g x - g y))
    _ ≤ ((Kf : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) * Mg +
          Mf * ((Kg : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) :=
        add_le_add (mul_le_mul h1 (hg_bd x hx) (abs_nonneg _) (by positivity))
          (mul_le_mul (hf_bd y hy) h2 (abs_nonneg _) hMf)
    _ = (Mg * Kf + Mf * Kg) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by ring

/-- Quotient of a bounded `(1 / 2)`-Hölder function by a `(1 / 2)`-Hölder function bounded below
away from zero. -/
private theorem holderWith_div_real {α : Type*} [PseudoMetricSpace α]
    {f g : α → ℝ} {Kf Kg : ℝ≥0} {Mf c : ℝ} (hMf : 0 ≤ Mf) (hc : 0 < c)
    (hf_bd : ∀ x, |f x| ≤ Mf) (hg_ge : ∀ x, c ≤ g x)
    (hf : HolderWith Kf (1 / 2 : ℝ≥0) f) (hg : HolderWith Kg (1 / 2 : ℝ≥0) g) :
    HolderWith ⟨Kf / c + Mf * Kg / c ^ 2, by positivity⟩ (1 / 2 : ℝ≥0) (fun x ↦ f x / g x) := by
  refine holderWith_of_dist_le fun x y ↦ ?_
  have h1 := hf.dist_le x y; have h2 := hg.dist_le x y; rw [Real.dist_eq] at h1 h2 ⊢
  have hgx : 0 < g x := lt_of_lt_of_le hc (hg_ge x)
  have hgy : 0 < g y := lt_of_lt_of_le hc (hg_ge y)
  rw [show f x / g x - f y / g y = ((f x - f y) * g y - f y * (g x - g y)) / (g x * g y) by
    field_simp [hgx.ne', hgy.ne']; ring, abs_div, abs_of_pos (mul_pos hgx hgy)]
  have hnum : |(f x - f y) * g y - f y * (g x - g y)| ≤
      |f x - f y| * g y + |f y| * |g x - g y| := by
    simpa [abs_mul, abs_of_pos hgy] using abs_sub ((f x - f y) * g y) (f y * (g x - g y))
  have hterm1 : |f x - f y| * g y / (g x * g y) ≤
      (Kf : ℝ) / c * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [mul_div_mul_right _ _ hgy.ne']
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hc (hg_ge x)).trans <|
      (div_le_div_of_nonneg_right h1 hc.le).trans_eq (by ring)
  have hterm2 : |f y| * |g x - g y| / (g x * g y) ≤
      Mf * (Kg : ℝ) / c ^ 2 * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    have hden : c ^ 2 ≤ g x * g y := by nlinarith [hg_ge x, hg_ge y]
    exact (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      hden).trans <| (div_le_div_of_nonneg_right (mul_le_mul (hf_bd y) h2 (abs_nonneg _) hMf)
      (by positivity)).trans_eq (by ring)
  calc |(f x - f y) * g y - f y * (g x - g y)| / (g x * g y)
      ≤ |f x - f y| * g y / (g x * g y) + |f y| * |g x - g y| / (g x * g y) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hnum (mul_pos hgx hgy).le
    _ ≤ ((Kf : ℝ) / c + Mf * (Kg : ℝ) / c ^ 2) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        linarith [hterm1, hterm2]

/-! ### Step 1: Global $C^{1, 1/2}$ cutoff with arbitrarily small slope -/

/-- Given a local $C^{1, 1/2}$ graph `φ` with `φ 0 = 0`, `deriv φ 0 = 0`, and target slope bound
`ε > 0`, there exist `δ₃ ∈ (0, δ₂ / 4]` and a global $C^1$ function `φg` agreeing with `φ` on
`[-δ₃, δ₃]` such that `|deriv φg s| ≤ ε` globally and `deriv φg` is globally `(1 / 2)`-Hölder. -/
theorem exists_global_c1Half_cutoff {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ0 : φ 0 = 0) (hφ'0 : deriv φ 0 = 0) {δ₂ : ℝ} (hδ₂ : 0 < δ₂) {Kφ : ℝ≥0}
    (hφ'_hol : HolderOnWith Kφ (1 / 2 : ℝ≥0) (deriv φ) (Icc (-δ₂) δ₂))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₃ : ℝ, ∃ φg : ℝ → ℝ, ∃ K_glob : ℝ≥0,
      0 < δ₃ ∧ δ₃ ≤ δ₂ / 4 ∧ ContDiff ℝ 1 φg ∧ φg 0 = 0 ∧ deriv φg 0 = 0 ∧
      (∀ s : ℝ, |s| ≤ δ₃ → φg s = φ s) ∧
      (∀ s : ℝ, |deriv φg s| ≤ ε) ∧
      HolderWith K_glob (1 / 2 : ℝ≥0) (deriv φg) := by
  obtain ⟨χ, hχ_cd, hχ_bd, hχ_one, hχ_zero, M_χ, hM_χ, hχ'⟩ := exists_smooth_bump_unit
  let c₀ : ℝ := ε / ((1 + 2 * M_χ) * ((Kφ : ℝ) + 1))
  have hc₀_pos : 0 < c₀ := div_pos hε (by positivity)
  let δ₃ : ℝ := min (δ₂ / 4) (c₀ ^ 2 / 2)
  have hδ₃_pos : 0 < δ₃ := lt_min (by positivity) (by positivity)
  have hδ₃_le : δ₃ ≤ δ₂ / 4 := min_le_left _ _
  have h2δ₃_le : 2 * δ₃ ≤ δ₂ := by linarith
  have h2δ₃_c₀ : 2 * δ₃ ≤ c₀ ^ 2 := by linarith [min_le_right (δ₂ / 4) (c₀ ^ 2 / 2)]
  let φg : ℝ → ℝ := fun s ↦ χ (s / δ₃) * φ s
  have hχs_cd : ContDiff ℝ 1 (fun s : ℝ ↦ χ (s / δ₃)) :=
    (hχ_cd.of_le (by simp)).comp (contDiff_id.div_const δ₃)
  have hφg_cd : ContDiff ℝ 1 φg := hχs_cd.mul hφ_cd
  have hφg0 : φg 0 = 0 := by simp [φg, hφ0]
  have hφg_eq : ∀ s : ℝ, |s| ≤ δ₃ → φg s = φ s := fun s hs ↦ by
    have hdiv : s / δ₃ ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ hδ₃_pos, div_le_iff₀ hδ₃_pos]
      have := abs_le.1 hs; constructor <;> linarith
    simp [φg, hχ_one _ hdiv]
  have hφg'0 : deriv φg 0 = 0 := by
    have hev : φg =ᶠ[𝓝 (0 : ℝ)] φ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₃_pos] with s hs
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      exact hφg_eq s hs.le
    rw [hev.deriv_eq, hφ'0]
  have hφg_deriv : ∀ s : ℝ,
      deriv φg s = (1 / δ₃) * deriv χ (s / δ₃) * φ s + χ (s / δ₃) * deriv φ s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ χ (t / δ₃)) (deriv χ (s / δ₃) * (1 / δ₃)) s := by
      have ha : HasDerivAt (fun t : ℝ ↦ t / δ₃) (1 / δ₃) s := by
        simpa using (hasDerivAt_id s).div_const δ₃
      exact ((hχ_cd.differentiable (by simp) (s / δ₃)).hasDerivAt).comp s ha
    have h2 : HasDerivAt φ (deriv φ s) s := (hφ_cd.differentiable one_ne_zero s).hasDerivAt
    have hmul : HasDerivAt φg (deriv χ (s / δ₃) * (1 / δ₃) * φ s + χ (s / δ₃) * deriv φ s) s :=
      h1.mul h2
    rw [hmul.deriv]; ring
  have hφg'_zero_out : ∀ s : ℝ, 2 * δ₃ ≤ |s| → deriv φg s = 0 := by
    have hgt : ∀ s : ℝ, 2 * δ₃ < |s| → deriv φg s = 0 := fun s hs ↦ by
      have hev : φg =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with t ht
        have hdiv : 2 ≤ |t / δ₃| := by
          rw [abs_div, abs_of_pos hδ₃_pos, le_div_iff₀ hδ₃_pos]; linarith
        simp [φg, hχ_zero _ hdiv]
      rw [hev.deriv_eq, deriv_const]
    intro s hs
    rcases hs.lt_or_eq with hlt | heq
    · exact hgt s hlt
    · have hcont : ContinuousAt (deriv φg) s := (hφg_cd.continuous_deriv le_rfl).continuousAt
      by_cases hs0 : 0 ≤ s
      · have hs_eq : s = 2 * δ₃ := by rw [abs_of_nonneg hs0] at heq; linarith
        have hseq : Tendsto (fun n : ℕ ↦ s + 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
          simpa only [add_zero] using
            (tendsto_const_nhds (x := s)).add tendsto_one_div_add_atTop_nhds_zero_nat
        have hval : ∀ n : ℕ, deriv φg (s + 1 / ((n : ℝ) + 1)) = 0 := fun n ↦
          hgt _ (by
            have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            rw [abs_of_pos (by linarith)]; linarith)
        have hlim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (deriv φg s)) :=
          (hcont.tendsto.comp hseq).congr fun n ↦ hval n
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      · push Not at hs0
        have hs_eq : s = -(2 * δ₃) := by rw [abs_of_neg hs0] at heq; linarith
        have hseq : Tendsto (fun n : ℕ ↦ s - 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
          simpa only [sub_zero] using
            (tendsto_const_nhds (x := s)).sub tendsto_one_div_add_atTop_nhds_zero_nat
        have hval : ∀ n : ℕ, deriv φg (s - 1 / ((n : ℝ) + 1)) = 0 := fun n ↦
          hgt _ (by
            have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            rw [abs_of_neg (by linarith)]; linarith)
        have hlim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (deriv φg s)) :=
          (hcont.tendsto.comp hseq).congr fun n ↦ hval n
        exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- Derivative bound `|deriv φ s| ≤ ε / (1 + 2 M_χ)` on `[-2 δ₃, 2 δ₃]`.
  have hφ'_small : ∀ s ∈ Icc (-(2 * δ₃)) (2 * δ₃), |deriv φ s| ≤ ε / (1 + 2 * M_χ) := by
    intro s hs
    have hs_in : s ∈ Icc (-δ₂) δ₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h0_in : (0 : ℝ) ∈ Icc (-δ₂) δ₂ := ⟨by linarith, by linarith⟩
    have hd := hφ'_hol.dist_le hs_in h0_in
    rw [Real.dist_eq, Real.dist_eq, hφ'0, sub_zero, sub_zero] at hd
    have hsr : |s| ^ ((1 / 2 : ℝ≥0) : ℝ) = Real.sqrt |s| := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [hsr] at hd
    have hs_le : |s| ≤ 2 * δ₃ := abs_le.2 hs
    have hsq : Real.sqrt |s| ≤ c₀ := by
      rw [Real.sqrt_le_left hc₀_pos.le]; linarith
    calc |deriv φ s| ≤ (Kφ : ℝ) * Real.sqrt |s| := hd
      _ ≤ ((Kφ : ℝ) + 1) * c₀ :=
          mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by positivity)
      _ = ε / (1 + 2 * M_χ) := by simp only [c₀]; field_simp
  -- MVT bound `|φ s| ≤ (ε / (1 + 2 M_χ)) * (2 δ₃)` on `[-2 δ₃, 2 δ₃]`.
  have hφ_small : ∀ s ∈ Icc (-(2 * δ₃)) (2 * δ₃), |φ s| ≤ (ε / (1 + 2 * M_χ)) * (2 * δ₃) := by
    intro s hs
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ)
      (s := Icc (-(2 * δ₃)) (2 * δ₃)) (C := ε / (1 + 2 * M_χ)) (x := (0 : ℝ)) (y := s)
      (fun t _ ↦ (hφ_cd.differentiable one_ne_zero) t)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hφ'_small t ht)
      (convex_Icc _ _) ⟨by linarith, by linarith⟩ hs
    rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_le.2 hs) (by positivity))
  have hφg'_bd : ∀ s : ℝ, |deriv φg s| ≤ ε := by
    intro s
    by_cases hs : 2 * δ₃ ≤ |s|
    · rw [hφg'_zero_out s hs, abs_zero]; exact hε.le
    · push Not at hs
      have hsI : s ∈ Icc (-(2 * δ₃)) (2 * δ₃) := abs_le.1 hs.le
      rw [hφg_deriv s]
      calc |(1 / δ₃) * deriv χ (s / δ₃) * φ s + χ (s / δ₃) * deriv φ s|
          ≤ |(1 / δ₃) * deriv χ (s / δ₃) * φ s| + |χ (s / δ₃) * deriv φ s| := abs_add_le _ _
        _ = (1 / δ₃) * |deriv χ (s / δ₃)| * |φ s| + χ (s / δ₃) * |deriv φ s| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ₃),
              abs_of_nonneg (hχ_bd _).1]
        _ ≤ (1 / δ₃) * M_χ * ((ε / (1 + 2 * M_χ)) * (2 * δ₃)) +
              1 * (ε / (1 + 2 * M_χ)) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul (mul_le_mul_of_nonneg_left (hχ' _) (by positivity))
                (hφ_small s hsI) (abs_nonneg _) (by positivity)
            · exact mul_le_mul (hχ_bd _).2 (hφ'_small s hsI) (abs_nonneg _) zero_le_one
        _ = ε := by field_simp [hδ₃_pos.ne']; ring
  -- Local `(1 / 2)`-Hölder of `deriv φg` on `Icc (-(2 * δ₃)) (2 * δ₃)`.
  set J : Set ℝ := Icc (-(2 * δ₃)) (2 * δ₃)
  have hdiamJ : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ 4 * δ₃ := fun x hx y hy ↦ by
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hχs_hol : HolderOnWith ⟨(M_χ / δ₃) * Real.sqrt (4 * δ₃), by positivity⟩ (1 / 2 : ℝ≥0)
      (fun s ↦ χ (s / δ₃)) J :=
    holderOnWith_half_of_lipschitzOnWith (by positivity) (by positivity) hdiamJ fun x _ y _ ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s ↦ χ (s / δ₃))
        (s := univ) (C := M_χ / δ₃)
        (fun t _ ↦ (hχs_cd.differentiable one_ne_zero) t)
        (fun t _ ↦ by
          have hd : HasDerivAt (fun r ↦ χ (r / δ₃)) (deriv χ (t / δ₃) * (1 / δ₃)) t :=
            ((hχ_cd.differentiable (by simp) (t / δ₃)).hasDerivAt).comp t
              (by simpa using (hasDerivAt_id t).div_const δ₃)
          rw [Real.norm_eq_abs, hd.deriv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ₃)]
          calc |deriv χ (t / δ₃)| * (1 / δ₃) ≤ M_χ * (1 / δ₃) :=
                mul_le_mul_of_nonneg_right (hχ' _) (by positivity)
            _ = M_χ / δ₃ := by ring)
        convex_univ (mem_univ y) (mem_univ x)
      simpa [Real.norm_eq_abs, Real.dist_eq] using hmvt
  have hχ'_cd : ContDiff ℝ 1 (deriv χ) :=
    (contDiff_succ_iff_deriv.mp
      (hχ_cd.of_le (WithTop.coe_le_coe.2 (le_top : (1 + 1 : ℕ∞) ≤ ⊤)))).2.2
  have hχ''_cont : Continuous (deriv (deriv χ)) := hχ'_cd.continuous_deriv le_rfl
  obtain ⟨M_χ2, hM_χ2⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hχ''_cont.continuousOn
  have hχ''_bd : ∀ t ∈ Icc (-2 : ℝ) 2, |deriv (deriv χ) t| ≤ max M_χ2 0 := fun t ht ↦ by
    have h1 := hM_χ2 t ht; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
  have hdχs_hol : HolderOnWith
      ⟨(max M_χ2 0 / δ₃ ^ 2) * Real.sqrt (4 * δ₃), by positivity⟩ (1 / 2 : ℝ≥0)
      (fun s ↦ (1 / δ₃) * deriv χ (s / δ₃)) J :=
    holderOnWith_half_of_lipschitzOnWith (by positivity) (by positivity) hdiamJ fun x hx y hy ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := fun s ↦ (1 / δ₃) * deriv χ (s / δ₃)) (s := J) (C := max M_χ2 0 / δ₃ ^ 2)
        (fun t _ ↦ ((hχ'_cd.differentiable one_ne_zero (t / δ₃)).comp t
          ((differentiableAt_id).div_const δ₃)).const_mul (1 / δ₃))
        (fun t ht ↦ by
          have hd : HasDerivAt (fun r ↦ (1 / δ₃) * deriv χ (r / δ₃))
              ((1 / δ₃) * (deriv (deriv χ) (t / δ₃) * (1 / δ₃))) t := by
            have hlin : HasDerivAt (fun r : ℝ ↦ r / δ₃) (1 / δ₃) t := by
              simpa using (hasDerivAt_id t).div_const δ₃
            have hcomp : HasDerivAt (fun r : ℝ ↦ deriv χ (r / δ₃))
                (deriv (deriv χ) (t / δ₃) * (1 / δ₃)) t := by
              simpa only [Function.comp_def] using
                (hχ'_cd.differentiable one_ne_zero (t / δ₃)).hasDerivAt.comp t hlin
            simpa only [Function.comp_apply] using hcomp.const_mul (1 / δ₃)
          have htI : t / δ₃ ∈ Icc (-2 : ℝ) 2 := by
            rw [mem_Icc, le_div_iff₀ hδ₃_pos, div_le_iff₀ hδ₃_pos]
            constructor <;> linarith [ht.1, ht.2]
          rw [Real.norm_eq_abs, hd.deriv, abs_mul, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / δ₃)]
          calc 1 / δ₃ * (|deriv (deriv χ) (t / δ₃)| * (1 / δ₃))
              ≤ 1 / δ₃ * (max M_χ2 0 * (1 / δ₃)) := by gcongr; exact hχ''_bd _ htI
            _ = max M_χ2 0 / δ₃ ^ 2 := by ring)
        (convex_Icc _ _) hy hx
      simpa [Real.norm_eq_abs, Real.dist_eq] using hmvt
  have hφ_holJ : HolderOnWith ⟨(ε / (1 + 2 * M_χ)) * Real.sqrt (4 * δ₃), by positivity⟩
      (1 / 2 : ℝ≥0) φ J :=
    holderOnWith_half_of_lipschitzOnWith (by positivity) (by positivity) hdiamJ fun x hx y hy ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := J)
        (C := ε / (1 + 2 * M_χ)) (fun t _ ↦ (hφ_cd.differentiable one_ne_zero) t)
        (fun t ht ↦ by simpa [Real.norm_eq_abs] using hφ'_small t ht) (convex_Icc _ _) hy hx
      simpa [Real.norm_eq_abs, Real.dist_eq] using hmvt
  have hφ'_holJ : HolderOnWith Kφ (1 / 2 : ℝ≥0) (deriv φ) J :=
    hφ'_hol.mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hterm1 := holderOnWith_mul_real (by positivity : 0 ≤ M_χ / δ₃)
    (by positivity : 0 ≤ (ε / (1 + 2 * M_χ)) * (2 * δ₃))
    (fun s _ ↦ by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ₃)]
      calc 1 / δ₃ * |deriv χ (s / δ₃)| ≤ 1 / δ₃ * M_χ :=
            mul_le_mul_of_nonneg_left (hχ' _) (by positivity)
        _ = M_χ / δ₃ := by ring)
    hφ_small hdχs_hol hφ_holJ
  have hterm2 := holderOnWith_mul_real zero_le_one (by positivity : 0 ≤ ε / (1 + 2 * M_χ))
    (fun s _ ↦ by rw [abs_of_nonneg (hχ_bd _).1]; exact (hχ_bd _).2)
    hφ'_small hχs_hol hφ'_holJ
  have hloc := holderOnWith_add_real hterm1 hterm2
  -- Extend from `J = [-2 δ₃, 2 δ₃]` to all of `ℝ` using vanishing outside `J`.
  obtain ⟨K_glob, hloc'⟩ : ∃ K_glob : ℝ≥0, HolderOnWith K_glob (1 / 2 : ℝ≥0) (deriv φg) J :=
    ⟨_, HolderOnWith.of_dist_le fun x hx y hy ↦ by
      simpa only [hφg_deriv] using hloc.dist_le hx hy⟩
  refine ⟨δ₃, φg, K_glob, hδ₃_pos, hδ₃_le, hφg_cd, hφg0, hφg'0, hφg_eq, hφg'_bd, ?_⟩
  refine holderWith_of_dist_le fun x y ↦ ?_
  let clamp : ℝ → ℝ := fun s ↦ max (-(2 * δ₃)) (min (2 * δ₃) s)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ J := fun s ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_val : ∀ s : ℝ, deriv φg (clamp s) = deriv φg s := fun s ↦ by
    by_cases h1 : s < -(2 * δ₃)
    · have hc : clamp s = -(2 * δ₃) := by
        simp only [clamp, min_eq_right (by linarith : s ≤ 2 * δ₃), max_eq_left h1.le]
      rw [hc, hφg'_zero_out (-(2 * δ₃)) (by rw [abs_neg, abs_of_pos (by positivity)]),
        hφg'_zero_out s (by rw [abs_of_neg (by linarith)]; linarith)]
    · push Not at h1
      by_cases h2 : 2 * δ₃ < s
      · have hc : clamp s = 2 * δ₃ := by
          simp only [clamp, min_eq_left h2.le, max_eq_right (by linarith : -(2 * δ₃) ≤ 2 * δ₃)]
        rw [hc, hφg'_zero_out (2 * δ₃) (by rw [abs_of_pos (by positivity)]),
          hφg'_zero_out s (by rw [abs_of_pos (by linarith)]; linarith)]
      · push Not at h2
        have hc : clamp s = s := by simp only [clamp, min_eq_right h2, max_eq_right h1]
        rw [hc]
  have hclamp_dist : dist (clamp x) (clamp y) ≤ dist x y := by
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    have hle1 : clamp x - clamp y ≤ |x - y| := by
      simp only [clamp]
      have hx : min (2 * δ₃) x ≤ min (2 * δ₃) y + |x - y| := by
        rcases le_total (2 * δ₃) y with hy | hy
        · rw [min_eq_left hy]; linarith [min_le_left (2 * δ₃) x, abs_nonneg (x - y)]
        · rw [min_eq_right hy]; linarith [min_le_right (2 * δ₃) x, le_abs_self (x - y)]
      rcases le_total (-(2 * δ₃)) (min (2 * δ₃) x) with hmx | hmx
      · rw [max_eq_right hmx]; linarith [le_max_right (-(2 * δ₃)) (min (2 * δ₃) y)]
      · rw [max_eq_left hmx]
        linarith [le_max_left (-(2 * δ₃)) (min (2 * δ₃) y), abs_nonneg (x - y)]
    have hle2 : clamp y - clamp x ≤ |x - y| := by
      simp only [clamp]
      have hy : min (2 * δ₃) y ≤ min (2 * δ₃) x + |x - y| := by
        rcases le_total (2 * δ₃) x with hx | hx
        · rw [min_eq_left hx]; linarith [min_le_left (2 * δ₃) y, abs_nonneg (x - y)]
        · rw [min_eq_right hx]; linarith [min_le_right (2 * δ₃) y, neg_le_abs (x - y)]
      rcases le_total (-(2 * δ₃)) (min (2 * δ₃) y) with hmy | hmy
      · rw [max_eq_right hmy]; linarith [le_max_right (-(2 * δ₃)) (min (2 * δ₃) x)]
      · rw [max_eq_left hmy]
        linarith [le_max_left (-(2 * δ₃)) (min (2 * δ₃) x), abs_nonneg (x - y)]
    exact ⟨by linarith, hle1⟩
  rw [← hclamp_val x, ← hclamp_val y]
  exact (hloc'.dist_le (hclamp_mem x) (hclamp_mem y)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hclamp_dist (by positivity)) K_glob.coe_nonneg)

/-! ### Step 2: Orthogonalized $C^{1, 1/2}$ flattening and reflected elliptic coefficient -/

/-- Operator norm bound for a `2 × 2` matrix bilinear form in terms of entrywise absolute values. -/
private theorem opNorm_matrixBilinearForm_sub_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖TauCeti.PDE.matrixBilinearForm A - TauCeti.PDE.matrixBilinearForm B‖ ≤
      |A 0 0 - B 0 0| + |A 0 1 - B 0 1| + |A 1 0 - B 1 0| + |A 1 1 - B 1 1| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  have hdiff : (TauCeti.PDE.matrixBilinearForm A - TauCeti.PDE.matrixBilinearForm B) ξ η =
      (A 0 0 - B 0 0) * ξ 0 * η 0 + (A 0 1 - B 0 1) * ξ 0 * η 1 +
      (A 1 0 - B 1 0) * ξ 1 * η 0 + (A 1 1 - B 1 1) * ξ 1 * η 1 := by
    simp only [sub_apply, TauCeti.PDE.matrixBilinearForm_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  rw [Real.norm_eq_abs, hdiff]
  have hξ0 : |ξ 0| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ 0
  have hξ1 : |ξ 1| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ 1
  have hη0 : |η 0| ≤ ‖η‖ := by simpa using PiLp.norm_apply_le η 0
  have hη1 : |η 1| ≤ ‖η‖ := by simpa using PiLp.norm_apply_le η 1
  have hterm : ∀ c a b : ℝ, |a| ≤ ‖ξ‖ → |b| ≤ ‖η‖ → |c * a * b| ≤ |c| * ‖ξ‖ * ‖η‖ := by
    intro c a b ha hb
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hb (abs_nonneg _)
      (by positivity)
  have htri1 := abs_add_le
    ((A 0 0 - B 0 0) * ξ 0 * η 0 + (A 0 1 - B 0 1) * ξ 0 * η 1 + (A 1 0 - B 1 0) * ξ 1 * η 0)
    ((A 1 1 - B 1 1) * ξ 1 * η 1)
  have htri2 := abs_add_le
    ((A 0 0 - B 0 0) * ξ 0 * η 0 + (A 0 1 - B 0 1) * ξ 0 * η 1)
    ((A 1 0 - B 1 0) * ξ 1 * η 0)
  have htri3 := abs_add_le ((A 0 0 - B 0 0) * ξ 0 * η 0) ((A 0 1 - B 0 1) * ξ 0 * η 1)
  linarith [hterm (A 0 0 - B 0 0) (ξ 0) (η 0) hξ0 hη0, hterm (A 0 1 - B 0 1) (ξ 0) (η 1) hξ0 hη1,
    hterm (A 1 0 - B 1 0) (ξ 1) (η 0) hξ1 hη0, hterm (A 1 1 - B 1 1) (ξ 1) (η 1) hξ1 hη1]

/-- Explicit formula for `pullbackPrincipal Φ (fun _ ↦ 1) x` when `fderiv ℝ Φ x` is represented
by the `2 × 2` matrix `!![p, q; r, 1]` with positive determinant `p - q * r > 0`. -/
private theorem pullbackPrincipal_one_of_matrix {Φ : E2 → E2} {x : E2} {p q r : ℝ}
    (hd : 0 < p - q * r)
    (hfd : fderiv ℝ Φ x = Matrix.toEuclideanCLM (𝕜 := ℝ) !![p, q; r, 1]) :
    TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1) x =
      (p - q * r)⁻¹ • !![1 + q ^ 2, -(r + p * q); -(r + p * q), r ^ 2 + p ^ 2] := by
  rw [TauCeti.PDE.pullbackPrincipal_apply, hfd, Matrix.det_toEuclideanCLM,
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, abs_of_pos hd]
  have hinv : (!![p, q; r, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = (p - q * r)⁻¹ • !![1, -q; -r, p] := by
    rw [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]; simp
  rw [hinv, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    show (p - q * r) * (p - q * r)⁻¹ * (p - q * r)⁻¹ = (p - q * r)⁻¹ by field_simp [hd.ne']]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem integral_comp_mul_add_real (g : ℝ → ℝ) (a b : ℝ) :
    (∫ y : ℝ, g (a * y + b)) = |a|⁻¹ * ∫ u : ℝ, g u := by
  have h1 : (∫ y : ℝ, g (a * y + b)) = ∫ y : ℝ, (fun t ↦ g (t + b)) (a * y) := rfl
  rw [h1, Measure.integral_comp_mul_left (fun t ↦ g (t + b)) a, smul_eq_mul, abs_inv,
    integral_add_right_eq_self]

private theorem integrable_comp_mul_add_real {g : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Integrable (fun y : ℝ ↦ g (a * y + b)) volume ↔ Integrable g volume := by
  have h1 : (fun y : ℝ ↦ g (a * y + b)) = fun y ↦ (fun t ↦ g (t + b)) (a * y) := rfl
  rw [h1, integrable_comp_mul_left_iff (g := fun t ↦ g (t + b)) ha]
  exact (measurePreserving_add_right volume b).integrable_comp_emb (measurableEmbedding_addRight b)

private theorem orthogonalFlattening_H_hasFDeriv {θ φg : ℝ → ℝ} {K_glob : ℝ≥0}
    (hθ_cd : ContDiff ℝ (⊤ : ℕ∞) θ) (hθ_nn : ∀ u, 0 ≤ θ u)
    (hθ_zero : ∀ u, (1 / 2 : ℝ) ≤ |u| → θ u = 0)
    (hθ_int : ∫ u, θ u = 1) (hθ'_int : ∫ u, deriv θ u = 0)
    (hθ'u_int : ∫ u, u * deriv θ u = -1)
    (hφg'_cont : Continuous (deriv φg)) (hφg'_16 : ∀ s, |deriv φg s| ≤ 1 / 16)
    (hφg'_hol : HolderWith K_glob (1 / 2 : ℝ≥0) (deriv φg))
    (hdθ_cont : Continuous (deriv θ)) (hdθ_zero : ∀ u, (1 / 2 : ℝ) < |u| → deriv θ u = 0)
    (hθ_int_L1 : Integrable θ volume)
    (hH_int : ∀ x : E2, Integrable (fun y ↦ θ y * deriv φg (x 0 + x 1 * y)) volume)
    (hHs_int : ∀ x : E2, Integrable (fun y ↦ deriv θ y * deriv φg (x 0 + x 1 * y)) volume)
    (hHt_int : ∀ x : E2, Integrable (fun y ↦ (y * deriv θ y) * deriv φg (x 0 + x 1 * y)) volume) :
    ∀ x : E2,
      HasFDerivAt (fun z : E2 ↦ z 1 * ∫ y, θ y * deriv φg (z 0 + z 1 * y))
        ((-(∫ y, deriv θ y * deriv φg (x 0 + x 1 * y))) •
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ) +
          (-(∫ y, (y * deriv θ y) * deriv φg (x 0 + x 1 * y))) •
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ)) x := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 : ∀ v : E2, p0 v = v 0 := fun _ ↦ rfl
  have hp1 : ∀ v : E2, p1 v = v 1 := fun _ ↦ rfl
  let H : E2 → ℝ := fun x ↦ x 1 * ∫ y, θ y * deriv φg (x 0 + x 1 * y)
  let Hs : E2 → ℝ := fun x ↦ -(∫ y, deriv θ y * deriv φg (x 0 + x 1 * y))
  let Ht : E2 → ℝ := fun x ↦ -(∫ y, (y * deriv θ y) * deriv φg (x 0 + x 1 * y))
  have hHs_axis : ∀ x : E2, x 1 = 0 → Hs x = 0 := fun x hx1 ↦ by
    simp [Hs, hx1, integral_mul_const, hθ'_int]
  have hHt_axis : ∀ x : E2, x 1 = 0 → Ht x = deriv φg (x 0) := fun x hx1 ↦ by
    simp [Ht, hx1, integral_mul_const, hθ'u_int]
  intro x₀
  change HasFDerivAt H (Hs x₀ • p0 + Ht x₀ • p1) x₀
  by_cases ht0 : x₀ 1 = 0
  · rw [hHs_axis x₀ ht0, hHt_axis x₀ ht0, zero_smul, zero_add]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    let δ : ℝ := (c / (Real.sqrt 2 * ((K_glob : ℝ) + 1))) ^ 2
    have hδ : 0 < δ := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : E2) hδ] with h hh
    rw [mem_ball, dist_zero_right] at hh
    have hH0 : H x₀ = 0 := by simp [H, ht0]
    have hx1 : (x₀ + h) 1 = h 1 := by simp [ht0]
    have hx0 : (x₀ + h) 0 = x₀ 0 + h 0 := by simp
    have hH_add_int : Integrable (fun y ↦ θ y * deriv φg (x₀ 0 + h 0 + h 1 * y)) volume := by
      simpa [hx0, hx1] using hH_int (x₀ + h)
    have hrem : H (x₀ + h) - H x₀ - (deriv φg (x₀ 0) • p1) h =
        h 1 * ∫ y, θ y * (deriv φg (x₀ 0 + h 0 + h 1 * y) - deriv φg (x₀ 0)) := by
      rw [hH0, sub_zero]
      simp only [H, hx1, hx0, smul_apply, hp1, smul_eq_mul]
      have hconst : deriv φg (x₀ 0) = ∫ y, θ y * deriv φg (x₀ 0) := by
        rw [integral_mul_const, hθ_int, one_mul]
      have hsub_eq : (∫ y, θ y * deriv φg (x₀ 0 + h 0 + h 1 * y)) -
          ∫ y, θ y * deriv φg (x₀ 0) =
          ∫ y, θ y * (deriv φg (x₀ 0 + h 0 + h 1 * y) - deriv φg (x₀ 0)) := by
        rw [← integral_sub hH_add_int (hθ_int_L1.mul_const _)]
        congr 1; funext y; ring
      calc h 1 * (∫ y, θ y * deriv φg (x₀ 0 + h 0 + h 1 * y)) - deriv φg (x₀ 0) * h 1
          = h 1 * ((∫ y, θ y * deriv φg (x₀ 0 + h 0 + h 1 * y)) -
              ∫ y, θ y * deriv φg (x₀ 0)) := by rw [← hconst]; ring
        _ = h 1 * ∫ y, θ y * (deriv φg (x₀ 0 + h 0 + h 1 * y) - deriv φg (x₀ 0)) := by
            rw [hsub_eq]
    rw [Real.norm_eq_abs, hrem, abs_mul]
    have h1_le : |h 1| ≤ ‖h‖ := by simpa using PiLp.norm_apply_le h 1
    have h0_le : |h 0| ≤ ‖h‖ := by simpa using PiLp.norm_apply_le h 0
    have hint_le : |∫ y, θ y * (deriv φg (x₀ 0 + h 0 + h 1 * y) - deriv φg (x₀ 0))| ≤
        (K_glob : ℝ) * Real.sqrt 2 * Real.sqrt ‖h‖ := by
      calc |∫ y, θ y * (deriv φg (x₀ 0 + h 0 + h 1 * y) - deriv φg (x₀ 0))|
          ≤ ∫ y, |θ y * (deriv φg (x₀ 0 + h 0 + h 1 * y) - deriv φg (x₀ 0))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y, ((K_glob : ℝ) * Real.sqrt 2 * Real.sqrt ‖h‖) * θ y := by
            have hsub_int : Integrable
                (fun y ↦ θ y * (deriv φg (x₀ 0 + h 0 + h 1 * y) - deriv φg (x₀ 0))) volume :=
              (hH_add_int.sub (hθ_int_L1.mul_const _)).congr
                (Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
            refine integral_mono hsub_int.abs (hθ_int_L1.const_mul _) fun y ↦ ?_
            by_cases hy : (1 / 2 : ℝ) ≤ |y|
            · simp [hθ_zero y hy]
            · push Not at hy
              rw [abs_mul, abs_of_nonneg (hθ_nn y), mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (hθ_nn y)
              have hd := hφg'_hol.dist_le (x₀ 0 + h 0 + h 1 * y) (x₀ 0)
              rw [Real.dist_eq, Real.dist_eq] at hd
              have hdiff : |(x₀ 0 + h 0 + h 1 * y) - x₀ 0| ≤ 2 * ‖h‖ := by
                rw [show x₀ 0 + h 0 + h 1 * y - x₀ 0 = h 0 + h 1 * y by ring]
                calc |h 0 + h 1 * y| ≤ |h 0| + |h 1| * |y| := by
                      simpa [abs_mul] using abs_add_le (h 0) (h 1 * y)
                  _ ≤ ‖h‖ + ‖h‖ * (1 / 2) :=
                      add_le_add h0_le (mul_le_mul h1_le hy.le (abs_nonneg _) (norm_nonneg _))
                  _ ≤ 2 * ‖h‖ := by linarith [norm_nonneg h]
              have hsr : |(x₀ 0 + h 0 + h 1 * y) - x₀ 0| ^ ((1 / 2 : ℝ≥0) : ℝ) =
                  Real.sqrt |(x₀ 0 + h 0 + h 1 * y) - x₀ 0| := by
                rw [Real.sqrt_eq_rpow]; norm_num
              rw [hsr] at hd
              have hsq : Real.sqrt |(x₀ 0 + h 0 + h 1 * y) - x₀ 0| ≤
                  Real.sqrt 2 * Real.sqrt ‖h‖ := by
                rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
                exact Real.sqrt_le_sqrt hdiff
              exact hd.trans (by nlinarith [K_glob.coe_nonneg])
        _ = ((K_glob : ℝ) * Real.sqrt 2 * Real.sqrt ‖h‖) * ∫ y, θ y := integral_const_mul _ _
        _ = (K_glob : ℝ) * Real.sqrt 2 * Real.sqrt ‖h‖ := by rw [hθ_int, mul_one]
    have hsq_h : Real.sqrt ‖h‖ ≤ c / (Real.sqrt 2 * ((K_glob : ℝ) + 1)) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hh.le
    calc |h 1| * |∫ y, θ y * (deriv φg (x₀ 0 + h 0 + h 1 * y) - deriv φg (x₀ 0))|
        ≤ ‖h‖ * ((K_glob : ℝ) * Real.sqrt 2 * Real.sqrt ‖h‖) :=
          mul_le_mul h1_le hint_le (abs_nonneg _) (norm_nonneg _)
      _ ≤ ‖h‖ * (((K_glob : ℝ) + 1) * Real.sqrt 2 *
            (c / (Real.sqrt 2 * ((K_glob : ℝ) + 1)))) := by
          gcongr; linarith
      _ = c * ‖h‖ := by
          have hne1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
          have hne2 : (K_glob : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne1, hne2]
  · set r₀ : ℝ := |x₀ 1| / 2
    have hr₀_def : r₀ = |x₀ 1| / 2 := rfl
    have hr₀ : 0 < r₀ := half_pos (abs_pos.2 ht0)
    set sgn : ℝ := x₀ 1 / |x₀ 1|
    have hsgn_eq : ∀ x ∈ ball x₀ r₀, x 1 / |x 1| = sgn ∧ x 1 ≠ 0 ∧ r₀ ≤ |x 1| := by
      intro x hx
      have h1 : |x 1 - x₀ 1| < r₀ := lt_of_le_of_lt
        (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - x₀) 1) (mem_ball.1 hx)
      have hge : r₀ < |x 1| := by
        have := abs_sub_abs_le_abs_sub (x₀ 1) (x 1)
        rw [abs_sub_comm] at this
        linarith [hr₀_def]
      have hne : x 1 ≠ 0 := abs_pos.1 (hr₀.trans hge)
      refine ⟨?_, hne, hge.le⟩
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have hxneg : x 1 < 0 := by
          have h1' : |x 1 - x₀ 1| < -x₀ 1 / 2 := by rwa [hr₀_def, abs_of_neg hneg] at h1
          linarith [(abs_lt.1 h1').2]
        simp [sgn, abs_of_neg hneg, abs_of_neg hxneg, div_neg,
          div_self hneg.ne, div_self hxneg.ne]
      · have hxpos : 0 < x 1 := by
          have h1' : |x 1 - x₀ 1| < x₀ 1 / 2 := by rwa [hr₀_def, abs_of_pos hpos] at h1
          linarith [(abs_lt.1 h1').1]
        simp [sgn, abs_of_pos hpos, abs_of_pos hxpos, div_self hpos.ne', div_self hxpos.ne']
    let F : E2 → ℝ → ℝ := fun x u ↦ sgn * θ ((u - x 0) / x 1) * deriv φg u
    have hH_eq_F : ∀ x ∈ ball x₀ r₀, H x = ∫ u, F x u := fun x hx ↦ by
      obtain ⟨hsgnx, hxne, -⟩ := hsgn_eq x hx
      have hch := integral_comp_mul_add_real
        (fun u ↦ θ ((u - x 0) / x 1) * deriv φg u) (x 1) (x 0)
      have hsimp : (fun y ↦ θ ((x 1 * y + x 0 - x 0) / x 1) * deriv φg (x 1 * y + x 0)) =
          fun y ↦ θ y * deriv φg (x 0 + x 1 * y) := by
        funext y
        rw [add_sub_cancel_right, mul_div_cancel_left₀ y hxne, add_comm]
      rw [hsimp] at hch
      dsimp only [H, F]
      rw [hch, ← mul_assoc, ← div_eq_mul_inv, hsgnx]
      simp_rw [mul_assoc]; rw [integral_const_mul]
    let F' : E2 → ℝ → E2 →L[ℝ] ℝ := fun x u ↦
      (-(1 / |x 1|) * deriv θ ((u - x 0) / x 1) * deriv φg u) • p0 +
      (-(1 / |x 1|) * ((u - x 0) / x 1) * deriv θ ((u - x 0) / x 1) * deriv φg u) • p1
    have hF_diff : ∀ u : ℝ, ∀ x ∈ ball x₀ r₀, HasFDerivAt (F · u) (F' x u) x := by
      intro u x hx
      obtain ⟨hsgnx, hxne, -⟩ := hsgn_eq x hx
      have harg : HasFDerivAt (fun w : E2 ↦ (u - w 0) / w 1)
          ((-(1 / x 1)) • p0 + (-((u - x 0) / x 1 ^ 2)) • p1) x := by
        have hnum : HasFDerivAt (fun w : E2 ↦ u - w 0) (-p0) x := by
          have h := (hasFDerivAt_const u x).sub p0.hasFDerivAt
          rwa [zero_sub] at h
        have hden : HasFDerivAt (fun w : E2 ↦ w 1) p1 x := p1.hasFDerivAt
        have hinv : HasFDerivAt (fun w : E2 ↦ (w 1)⁻¹) (-(x 1 ^ 2)⁻¹ • p1) x := by
          have h := (hasDerivAt_inv hxne).comp_hasFDerivAt x hden
          rw [show -(x 1 ^ 2)⁻¹ • p1 = (-(x 1 ^ 2)⁻¹) • p1 by rfl]
          simpa only [Function.comp_def] using h
        have hmul := hnum.mul hinv
        rw [show (-(1 / x 1)) • p0 + (-((u - x 0) / x 1 ^ 2)) • p1 =
            (u - x 0) • (-(x 1 ^ 2)⁻¹ • p1) + (x 1)⁻¹ • (-p0) by
          ext v; simp [hp0, hp1, div_eq_mul_inv]; ring]
        rw [show (fun w : E2 ↦ (u - w 0) / w 1) = (fun w ↦ u - w 0) * (fun w ↦ (w 1)⁻¹) from
          funext fun _ ↦ div_eq_mul_inv _ _]
        exact hmul
      have hcomp :=
        (((hθ_cd.differentiable (by simp) ((u - x 0) / x 1)).hasDerivAt).comp_hasFDerivAt x harg)
      have hmul := (hcomp.const_mul sgn).mul_const (deriv φg u)
      have h1 : sgn / x 1 = 1 / |x 1| := by
        rw [← hsgnx]; field_simp [hxne, (abs_pos.2 hxne).ne']
      have hfderiv_eq : F' x u =
          deriv φg u • (sgn • (deriv θ ((u - x 0) / x 1) •
            ((-(1 / x 1)) • p0 + (-((u - x 0) / x 1 ^ 2)) • p1))) := by
        ext v
        simp only [F', add_apply, smul_apply, hp0, hp1, smul_eq_mul]
        rw [← h1]; field_simp [hxne]
      rw [hfderiv_eq]
      exact hmul
    set M_u : ℝ := |x₀ 0| + r₀ + (|x₀ 1| + r₀)
    obtain ⟨B_dθ, hB_dθ⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hdθ_cont.continuousOn
    have hdθ_max : ∀ t : ℝ, |deriv θ t| ≤ max B_dθ 0 := fun t ↦ by
      by_cases ht : t ∈ Icc (-1 : ℝ) 1
      · have h := hB_dθ t ht; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      · have h0 : deriv θ t = 0 := hdθ_zero t (by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith)
        rw [h0, abs_zero]; exact le_max_right _ _
    let C_dom : ℝ := 2 * (1 / r₀) * max B_dθ 0 * (1 / 16)
    let bound : ℝ → ℝ := (Icc (-M_u) M_u).indicator (fun _ ↦ C_dom)
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hF'_bound : ∀ u : ℝ, ∀ x ∈ ball x₀ r₀, ‖F' x u‖ ≤ bound u := by
      intro u x hx
      obtain ⟨-, hxne, hxr₀⟩ := hsgn_eq x hx
      by_cases harg : (1 / 2 : ℝ) < |(u - x 0) / x 1|
      · have h0 : F' x u = 0 := by ext v; simp [F', hdθ_zero _ harg]
        rw [h0, norm_zero]
        by_cases hu : u ∈ Icc (-M_u) M_u
        · simp only [bound, indicator_of_mem hu, C_dom]; positivity
        · simp [bound, hu]
      · push Not at harg
        have hx0_d : |x 0 - x₀ 0| ≤ r₀ := le_trans
          (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - x₀) 0) (mem_ball.1 hx).le
        have hx1_d : |x 1 - x₀ 1| ≤ r₀ := le_trans
          (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - x₀) 1) (mem_ball.1 hx).le
        have hu_abs : |u| ≤ M_u := by
          have hsub : |u - x 0| ≤ (1 / 2) * |x 1| := by
            rwa [abs_div, div_le_iff₀ (abs_pos.2 hxne)] at harg
          have h1 : |x 0| ≤ |x₀ 0| + r₀ := by linarith [abs_sub_abs_le_abs_sub (x 0) (x₀ 0)]
          have h2 : |x 1| ≤ |x₀ 1| + r₀ := by linarith [abs_sub_abs_le_abs_sub (x 1) (x₀ 1)]
          have h3 : |u| ≤ |u - x 0| + |x 0| := by linarith [abs_sub_abs_le_abs_sub u (x 0)]
          linarith [abs_nonneg (x 1)]
        have huI : u ∈ Icc (-M_u) M_u := abs_le.1 hu_abs
        rw [show bound u = C_dom by simp [bound, huI]]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        have hv0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 0
        have hv1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
        rw [Real.norm_eq_abs]
        simp only [F', add_apply, smul_apply, hp0, hp1, smul_eq_mul]
        have hinv_le : 1 / |x 1| ≤ 1 / r₀ := one_div_le_one_div_of_le hr₀ hxr₀
        have hca : |-(1 / |x 1|) * deriv θ ((u - x 0) / x 1) * deriv φg u| ≤
            (1 / r₀) * max B_dθ 0 * (1 / 16) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / |x 1|)]
          exact mul_le_mul (mul_le_mul hinv_le (hdθ_max _) (abs_nonneg _) (by positivity))
            (hφg'_16 u) (abs_nonneg _) (by positivity)
        have hcb : |-(1 / |x 1|) * ((u - x 0) / x 1) * deriv θ ((u - x 0) / x 1) *
            deriv φg u| ≤ (1 / r₀) * max B_dθ 0 * (1 / 16) := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / |x 1|)]
          calc 1 / |x 1| * |(u - x 0) / x 1| * |deriv θ ((u - x 0) / x 1)| * |deriv φg u|
              ≤ 1 / r₀ * (1 / 2) * max B_dθ 0 * (1 / 16) := by
                gcongr
                · exact hdθ_max _
                · exact hφg'_16 u
            _ ≤ (1 / r₀) * max B_dθ 0 * (1 / 16) := by
                have : 0 ≤ (1 / r₀) * max B_dθ 0 * (1 / 16) := by positivity
                linarith
        calc |(-(1 / |x 1|) * deriv θ ((u - x 0) / x 1) * deriv φg u) * v 0 +
              (-(1 / |x 1|) * ((u - x 0) / x 1) * deriv θ ((u - x 0) / x 1) * deriv φg u) *
                v 1|
            ≤ |-(1 / |x 1|) * deriv θ ((u - x 0) / x 1) * deriv φg u| * |v 0| +
              |-(1 / |x 1|) * ((u - x 0) / x 1) * deriv θ ((u - x 0) / x 1) * deriv φg u| *
                |v 1| := by
              simpa [abs_mul] using abs_add_le
                ((-(1 / |x 1|) * deriv θ ((u - x 0) / x 1) * deriv φg u) * v 0)
                ((-(1 / |x 1|) * ((u - x 0) / x 1) * deriv θ ((u - x 0) / x 1) * deriv φg u) * v 1)
          _ ≤ ((1 / r₀) * max B_dθ 0 * (1 / 16)) * ‖v‖ +
              ((1 / r₀) * max B_dθ 0 * (1 / 16)) * ‖v‖ :=
              add_le_add (mul_le_mul hca hv0 (abs_nonneg _) (by positivity))
                (mul_le_mul hcb hv1 (abs_nonneg _) (by positivity))
          _ = C_dom * ‖v‖ := by dsimp only [C_dom]; ring
    have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume := by
      filter_upwards [ball_mem_nhds x₀ hr₀] with x _
      exact ((continuous_const.mul (hθ_cd.continuous.comp
        ((continuous_id.sub continuous_const).div_const (x 1)))).mul
        hφg'_cont).aestronglyMeasurable
    have hF_int0 : Integrable (F x₀) volume := by
      have hcomp : Integrable (fun y ↦ sgn * θ y * deriv φg (x₀ 0 + x₀ 1 * y)) volume := by
        simpa [mul_assoc] using (hH_int x₀).const_mul sgn
      exact (integrable_comp_mul_add_real ht0 (x₀ 0)).1 <| by
        convert hcomp using 1; funext y
        simp [F, mul_div_cancel_left₀ y ht0, add_comm]
    have hF'_meas0 : AEStronglyMeasurable (F' x₀) volume := by
      have hc0 : Continuous
          (fun u : ℝ ↦ -(1 / |x₀ 1|) * deriv θ ((u - x₀ 0) / x₀ 1) * deriv φg u) :=
        (continuous_const.mul (hdθ_cont.comp ((continuous_id.sub continuous_const).div_const
          (x₀ 1)))).mul hφg'_cont
      have hc1 : Continuous (fun u : ℝ ↦
          -(1 / |x₀ 1|) * ((u - x₀ 0) / x₀ 1) * deriv θ ((u - x₀ 0) / x₀ 1) * deriv φg u) :=
        ((continuous_const.mul ((continuous_id.sub continuous_const).div_const (x₀ 1))).mul
          (hdθ_cont.comp ((continuous_id.sub continuous_const).div_const (x₀ 1)))).mul hφg'_cont
      exact ((hc0.smul continuous_const).add (hc1.smul continuous_const)).aestronglyMeasurable
    have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ hr₀)
      hF_meas hF_int0 hF'_meas0 (Eventually.of_forall hF'_bound) hbound_int
      (Eventually.of_forall hF_diff)
    have hH_ev : H =ᶠ[𝓝 x₀] (fun x ↦ ∫ u, F x u) := by
      filter_upwards [ball_mem_nhds x₀ hr₀] with x hx; exact hH_eq_F x hx
    have hparam' := hparam.congr_of_eventuallyEq hH_ev
    convert hparam' using 1
    have hF'_int0 : Integrable (F' x₀) volume :=
      hbound_int.mono' hF'_meas0
        (Eventually.of_forall fun u ↦ hF'_bound u x₀ (mem_ball_self hr₀))
    ext v
    rw [ContinuousLinearMap.integral_apply hF'_int0 v]
    have h_ev : (fun u ↦ F' x₀ u v) =
        (fun u ↦ (-(1 / |x₀ 1|) * deriv θ ((u - x₀ 0) / x₀ 1) * deriv φg u) * v 0 +
          (-(1 / |x₀ 1|) * ((u - x₀ 0) / x₀ 1) * deriv θ ((u - x₀ 0) / x₀ 1) * deriv φg u) *
            v 1) := by
      funext u; simp [F', hp0, hp1]
    rw [h_ev]
    have hint_a : Integrable
        (fun u ↦ -(1 / |x₀ 1|) * deriv θ ((u - x₀ 0) / x₀ 1) * deriv φg u) volume :=
      (integrable_comp_mul_add_real ht0 (x₀ 0)).1 <| by
        convert (hHs_int x₀).const_mul (-(1 / |x₀ 1|)) using 1
        funext y; simp [mul_div_cancel_left₀ y ht0, add_comm, mul_assoc]
    have hint_b : Integrable
        (fun u ↦ -(1 / |x₀ 1|) * ((u - x₀ 0) / x₀ 1) * deriv θ ((u - x₀ 0) / x₀ 1) *
          deriv φg u) volume :=
      (integrable_comp_mul_add_real ht0 (x₀ 0)).1 <| by
        convert (hHt_int x₀).const_mul (-(1 / |x₀ 1|)) using 1
        funext y; simp [mul_div_cancel_left₀ y ht0, add_comm, mul_assoc]
    rw [integral_add (hint_a.mul_const (v 0)) (hint_b.mul_const (v 1)),
      integral_mul_const, integral_mul_const]
    have hsub_a : (∫ u, -(1 / |x₀ 1|) * deriv θ ((u - x₀ 0) / x₀ 1) * deriv φg u) = Hs x₀ := by
      have hch := integral_comp_mul_add_real
        (fun u ↦ deriv θ ((u - x₀ 0) / x₀ 1) * deriv φg u) (x₀ 1) (x₀ 0)
      have hsimp : (fun y ↦ deriv θ ((x₀ 1 * y + x₀ 0 - x₀ 0) / x₀ 1) *
          deriv φg (x₀ 1 * y + x₀ 0)) =
          fun y ↦ deriv θ y * deriv φg (x₀ 0 + x₀ 1 * y) := by
        funext y; rw [add_sub_cancel_right, mul_div_cancel_left₀ y ht0, add_comm]
      rw [hsimp] at hch
      simp_rw [mul_assoc]
      rw [integral_const_mul, one_div, neg_mul, ← hch]
    have hsub_b : (∫ u, -(1 / |x₀ 1|) * ((u - x₀ 0) / x₀ 1) * deriv θ ((u - x₀ 0) / x₀ 1) *
        deriv φg u) = Ht x₀ := by
      have hch := integral_comp_mul_add_real
        (fun u ↦ ((u - x₀ 0) / x₀ 1) * deriv θ ((u - x₀ 0) / x₀ 1) * deriv φg u) (x₀ 1) (x₀ 0)
      have hsimp : (fun y ↦ ((x₀ 1 * y + x₀ 0 - x₀ 0) / x₀ 1) *
          deriv θ ((x₀ 1 * y + x₀ 0 - x₀ 0) / x₀ 1) * deriv φg (x₀ 1 * y + x₀ 0)) =
          fun y ↦ (y * deriv θ y) * deriv φg (x₀ 0 + x₀ 1 * y) := by
        funext y; rw [add_sub_cancel_right, mul_div_cancel_left₀ y ht0, add_comm]
      rw [hsimp] at hch
      have hrew : (fun u ↦ -(1 / |x₀ 1|) * ((u - x₀ 0) / x₀ 1) * deriv θ ((u - x₀ 0) / x₀ 1) *
          deriv φg u) = fun u ↦ -(1 / |x₀ 1|) * (((u - x₀ 0) / x₀ 1) *
            deriv θ ((u - x₀ 0) / x₀ 1) * deriv φg u) := funext fun u ↦ by ring
      rw [hrew, integral_const_mul, one_div, neg_mul, ← hch]
    rw [hsub_a, hsub_b]; simp [hp0, hp1]

private theorem holderWith_reflectPrincipal_of_axis_eq_one
    {a : E2 → Matrix (Fin 2) (Fin 2) ℝ} {Ka₀ : ℝ≥0}
    (ha_axis : ∀ x : E2, x 1 = 0 → a x = 1)
    (ha_hol : HolderWith Ka₀ (1 / 2 : ℝ≥0) (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x))) :
    HolderWith (2 * Ka₀) (1 / 2 : ℝ≥0)
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (TauCeti.PDE.reflectPrincipal e2Unit 0 a x)) := by
  let a_ref : E2 → Matrix (Fin 2) (Fin 2) ℝ := TauCeti.PDE.reflectPrincipal e2Unit 0 a
  set ρ : E2 → E2 := ⇑(TauCeti.hyperplaneReflection e2Unit 0)
  set R : E2 ≃ₗᵢ[ℝ] E2 := (Submodule.span ℝ {e2Unit})ᗮ.reflection
  have hmb1 : ∀ u v : E2,
      TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ) u v = ⟪u, v⟫_ℝ :=
    fun u v ↦ by
      rw [TauCeti.PDE.matrixBilinearForm_apply, Matrix.one_mulVec,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hρ_bilin : ∀ x : E2, x 1 < 0 → ∀ ξ η : E2,
      TauCeti.PDE.matrixBilinearForm (a_ref x) ξ η =
        TauCeti.PDE.matrixBilinearForm (a (ρ x)) (R ξ) (R η) := fun x hx ξ η ↦ by
    have hinner : ⟪x, e2Unit⟫_ℝ < 0 := by rwa [inner_e2Unit]
    have h1 := TauCeti.PDE.energyIntegrand_pullback_hyperplaneReflection
      (ν := e2Unit) (c₀ := 0) (a := a) (b := 0) (c := 0) (x := x) (0, η) (0, ξ)
    rw [show a_ref x = TauCeti.PDE.pullbackPrincipal (TauCeti.hyperplaneReflection e2Unit 0) a x
      from TauCeti.PDE.reflectPrincipal_of_lt hinner]
    simpa [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.driftForm_apply,
      TauCeti.PDE.massForm_apply, TauCeti.PDE.pullbackDrift_apply,
      TauCeti.PDE.pullbackDensity_apply, ρ, R] using h1
  have hρ_dist : ∀ x y : E2, dist (ρ x) (ρ y) = dist x y := fun x y ↦ by
    simp [ρ, dist_eq_norm, hyperplaneReflection_e2Unit_apply, EuclideanSpace.norm_eq,
      Fin.sum_univ_two, sq]
    congr 1; ring
  have hneg_neg : ∀ x y : E2, x 1 < 0 → y 1 < 0 →
      dist (TauCeti.PDE.matrixBilinearForm (a_ref x))
        (TauCeti.PDE.matrixBilinearForm (a_ref y)) ≤
        (Ka₀ : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := fun x y hx hy ↦ by
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
    rw [Real.norm_eq_abs, sub_apply, sub_apply, hρ_bilin x hx ξ η, hρ_bilin y hy ξ η]
    have hle := (TauCeti.PDE.matrixBilinearForm (a (ρ x)) -
      TauCeti.PDE.matrixBilinearForm (a (ρ y))).le_opNorm₂ (R ξ) (R η)
    simp only [sub_apply, Real.norm_eq_abs, R.norm_map] at hle
    have hhol := ha_hol.dist_le (ρ x) (ρ y)
    rw [dist_eq_norm, hρ_dist] at hhol
    exact hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhol (norm_nonneg _))
      (norm_nonneg _))
  have hneg_axis : ∀ x p : E2, x 1 < 0 → p 1 = 0 →
      dist (TauCeti.PDE.matrixBilinearForm (a_ref x))
        (TauCeti.PDE.matrixBilinearForm (a_ref p)) ≤
        (Ka₀ : ℝ) * dist x p ^ ((1 / 2 : ℝ≥0) : ℝ) := fun x p hx hp ↦ by
    rw [dist_eq_norm]
    have hap : a_ref p = 1 := by
      rw [show a_ref p = a p from TauCeti.PDE.reflectPrincipal_of_le (by rw [inner_e2Unit, hp]),
        ha_axis p hp]
    have hap' : a p = 1 := ha_axis p hp
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
    rw [Real.norm_eq_abs, sub_apply, sub_apply, hρ_bilin x hx ξ η, hap,
      hmb1, ← R.inner_map_map ξ η, ← hmb1 (R ξ) (R η), ← hap']
    have hle := (TauCeti.PDE.matrixBilinearForm (a (ρ x)) -
      TauCeti.PDE.matrixBilinearForm (a p)).le_opNorm₂ (R ξ) (R η)
    simp only [sub_apply, Real.norm_eq_abs, R.norm_map] at hle
    have hρp : ρ p = p := by
      ext i; fin_cases i <;> simp [ρ, hyperplaneReflection_e2Unit_apply, hp]
    have hdist : dist (ρ x) p = dist x p := by simpa [hρp] using hρ_dist x p
    have hhol := ha_hol.dist_le (ρ x) p
    rw [dist_eq_norm, hdist] at hhol
    exact hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhol (norm_nonneg _))
      (norm_nonneg _))
  have hcross : ∀ x y : E2, 0 ≤ x 1 → y 1 < 0 →
      dist (TauCeti.PDE.matrixBilinearForm (a_ref x))
        (TauCeti.PDE.matrixBilinearForm (a_ref y)) ≤
        ((2 * Ka₀ : ℝ≥0) : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := fun x y hx hy ↦ by
    let p : E2 := WithLp.toLp 2 ![x 0, 0]
    have hp0 : p 1 = 0 := rfl
    have hdxp : dist x p ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_self, norm_zero, zero_pow two_ne_zero, zero_add, sub_zero,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0 - y 0)]
    have hdyp : dist y p ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [show (y 0 - x 0) ^ 2 = (x 0 - y 0) ^ 2 by ring]
    have h1 : dist (TauCeti.PDE.matrixBilinearForm (a_ref x))
        (TauCeti.PDE.matrixBilinearForm (a_ref p)) ≤
        (Ka₀ : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      rw [show a_ref x = a x from TauCeti.PDE.reflectPrincipal_of_le (by rwa [inner_e2Unit]),
        show a_ref p = a p from TauCeti.PDE.reflectPrincipal_of_le (by rw [inner_e2Unit, hp0])]
      exact (ha_hol.dist_le x p).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hdxp (by positivity)) Ka₀.coe_nonneg)
    have h2 : dist (TauCeti.PDE.matrixBilinearForm (a_ref p))
        (TauCeti.PDE.matrixBilinearForm (a_ref y)) ≤
        (Ka₀ : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      rw [dist_comm]
      exact (hneg_axis y p hy hp0).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hdyp (by positivity)) Ka₀.coe_nonneg)
    calc dist (TauCeti.PDE.matrixBilinearForm (a_ref x))
          (TauCeti.PDE.matrixBilinearForm (a_ref y))
        ≤ dist (TauCeti.PDE.matrixBilinearForm (a_ref x))
            (TauCeti.PDE.matrixBilinearForm (a_ref p)) +
          dist (TauCeti.PDE.matrixBilinearForm (a_ref p))
            (TauCeti.PDE.matrixBilinearForm (a_ref y)) := dist_triangle _ _ _
      _ ≤ (Ka₀ : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) +
          (Ka₀ : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := add_le_add h1 h2
      _ = ((2 * Ka₀ : ℝ≥0) : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_mul, NNReal.coe_ofNat]; ring
  refine holderWith_of_dist_le fun x y ↦ ?_
  by_cases hx : 0 ≤ x 1
  · by_cases hy : 0 ≤ y 1
    · rw [TauCeti.PDE.reflectPrincipal_of_le (by rwa [inner_e2Unit]),
        TauCeti.PDE.reflectPrincipal_of_le (by rwa [inner_e2Unit])]
      exact (ha_hol.dist_le x y).trans (by
        rw [NNReal.coe_mul, NNReal.coe_ofNat]
        nlinarith [Ka₀.coe_nonneg,
          Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) ((1 / 2 : ℝ≥0) : ℝ)])
    · exact hcross x y hx (not_le.1 hy)
  · by_cases hy : 0 ≤ y 1
    · rw [dist_comm, dist_comm x y]; exact hcross y x hy (not_le.1 hx)
    · exact (hneg_neg x y (not_le.1 hx) (not_le.1 hy)).trans (by
        rw [NNReal.coe_mul, NNReal.coe_ofNat]
        nlinarith [Ka₀.coe_nonneg,
          Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) ((1 / 2 : ℝ≥0) : ℝ)])

/-- **Orthogonalized $C^{1, 1/2}$ flattening diffeomorphism.** Given a smooth mollifier `θ`
from `exists_normalized_smooth_mollifier` and a global $C^{1, 1/2}$ function `φg` with sufficiently
small slope, `Φ(s, t) = (s - t ∫ θ(y) φg'(s + t y) dy, φg(s) + t)` is a global $C^1$ diffeomorphism
with inverse `Ψ`, satisfying `0 < x 1 ↔ φg ((Φ x) 0) < (Φ x) 1`, such that
`a := pullbackPrincipal Φ 1` equals `1` on `{x 1 = 0}`, is globally `(1 / 2)`-Hölder, and its
hyperplane reflection `reflectPrincipal e2Unit 0 a` is uniformly elliptic on every disk `ball 0 R`
and globally `(1 / 2)`-Hölder. -/
theorem exists_orthogonal_flattening_c1Half {θ : ℝ → ℝ}
    (hθ_cd : ContDiff ℝ (⊤ : ℕ∞) θ) (hθ_nn : ∀ u, 0 ≤ θ u)
    (hθ_zero : ∀ u, (1 / 2 : ℝ) ≤ |u| → θ u = 0)
    (hθ_int : ∫ u, θ u = 1) (hθ'_int : ∫ u, deriv θ u = 0)
    (hθ'u_int : ∫ u, u * deriv θ u = -1) :
    ∃ ε_flat > 0, ∀ {φg : ℝ → ℝ} {K_glob : ℝ≥0},
      ContDiff ℝ 1 φg → φg 0 = 0 → deriv φg 0 = 0 →
      (∀ s, |deriv φg s| ≤ ε_flat) → HolderWith K_glob (1 / 2 : ℝ≥0) (deriv φg) →
      ∃ Φ Ψ : E2 → E2, ∃ Ka : ℝ≥0,
        ContDiff ℝ 1 Φ ∧ ContDiff ℝ 1 Ψ ∧
        (∀ x, Ψ (Φ x) = x) ∧ (∀ y, Φ (Ψ y) = y) ∧
        Φ 0 = 0 ∧ Ψ 0 = 0 ∧
        (∀ x, ‖Φ x‖ ≤ (5 / 4 : ℝ) * ‖x‖) ∧
        (∀ y, ‖Ψ y‖ ≤ (4 / 3 : ℝ) * ‖y‖) ∧
        (∀ x, ‖fderiv ℝ Φ x‖ ≤ 5 / 4) ∧
        (∀ x, (1 / 2 : ℝ) ≤ |(fderiv ℝ Φ x).det|) ∧
        (∀ x, 0 < x 1 ↔ φg ((Φ x) 0) < (Φ x) 1) ∧
        (∀ R > 0, TauCeti.PDE.UniformlyEllipticOn (ball (0 : E2) R)
          (TauCeti.PDE.reflectPrincipal e2Unit 0 (TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1)))
          (8 / 25) (25 / 9)) ∧
        (∀ x, ‖TauCeti.PDE.matrixBilinearForm (TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1) x)‖ ≤
          25 / 9) ∧
        Continuous (TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1)) ∧
        HolderWith Ka (1 / 2 : ℝ≥0) (fun x ↦
          TauCeti.PDE.matrixBilinearForm
            (TauCeti.PDE.reflectPrincipal e2Unit 0
              (TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1)) x)) := by
  have hdθ_cont : Continuous (deriv θ) := hθ_cd.continuous_deriv (by simp)
  have hdθ_zero : ∀ u : ℝ, (1 / 2 : ℝ) < |u| → deriv θ u = 0 := fun u hu ↦ by
    have hev : θ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with t ht
      exact hθ_zero t ht.le
    rw [hev.deriv_eq, deriv_const]
  have hdθ_supp : ∀ u : ℝ, u ∉ Icc (-1 : ℝ) 1 → deriv θ u = 0 := fun u hu ↦
    hdθ_zero u (by
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith)
  have hdθ_int : Integrable (fun u : ℝ ↦ |deriv θ u|) volume :=
    (hdθ_cont.abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        fun u hu ↦ by by_contra hnot; exact hu (by simp [hdθ_supp u hnot]))
  have hudθ_int : Integrable (fun u : ℝ ↦ |u * deriv θ u|) volume :=
    ((continuous_id.mul hdθ_cont).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        fun u hu ↦ by by_contra hnot; exact hu (by simp [hdθ_supp u hnot]))
  let I₁ : ℝ := ∫ u, |deriv θ u|
  let I₂ : ℝ := ∫ u, |u * deriv θ u|
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ abs_nonneg _
  let L_θ : ℝ := max 1 (I₁ + I₂)
  have hL_θ : 1 ≤ L_θ := le_max_left _ _
  refine ⟨1 / (16 * L_θ), by positivity, fun {φg K_glob} hφg_cd hφg0 hφg'0 hφg'_bd hφg'_hol ↦ ?_⟩
  have hε_le : 1 / (16 * L_θ) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hφg'_16 : ∀ s, |deriv φg s| ≤ 1 / 16 := fun s ↦ (hφg'_bd s).trans hε_le
  have hφg'_cont : Continuous (deriv φg) := hφg_cd.continuous_deriv le_rfl
  -- Define `H(x)`, its partial derivatives `Hs(x)` and `Ht(x)`, and `Φ(x)`.
  let H : E2 → ℝ := fun x ↦ x 1 * ∫ y, θ y * deriv φg (x 0 + x 1 * y)
  let Hs : E2 → ℝ := fun x ↦ -(∫ y, deriv θ y * deriv φg (x 0 + x 1 * y))
  let Ht : E2 → ℝ := fun x ↦ -(∫ y, (y * deriv θ y) * deriv φg (x 0 + x 1 * y))
  let Φ : E2 → E2 := fun x ↦ WithLp.toLp 2 ![x 0 - H x, φg (x 0) + x 1]
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 : ∀ v : E2, p0 v = v 0 := fun _ ↦ rfl
  have hp1 : ∀ v : E2, p1 v = v 1 := fun _ ↦ rfl
  have hθ_supp : ∀ u : ℝ, u ∉ Icc (-1 : ℝ) 1 → θ u = 0 := fun u hu ↦
    hθ_zero u (by
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith)
  have hθ_int_L1 : Integrable θ volume :=
    hθ_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        fun u hu ↦ by by_contra hnot; exact hu (hθ_supp u hnot))
  have hH_int : ∀ x : E2, Integrable (fun y ↦ θ y * deriv φg (x 0 + x 1 * y)) volume := fun x ↦
    (hθ_int_L1.const_mul (1 / 16 : ℝ)).mono'
      (hθ_cd.continuous.mul (hφg'_cont.comp (continuous_const.add (continuous_const.mul
        continuous_id)))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ_nn y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hφg'_16 _) (hθ_nn y))
  have hHs_int : ∀ x : E2, Integrable (fun y ↦ deriv θ y * deriv φg (x 0 + x 1 * y)) volume :=
    fun x ↦ (hdθ_int.const_mul (1 / (16 * L_θ))).mono'
      (hdθ_cont.mul (hφg'_cont.comp (continuous_const.add (continuous_const.mul
        continuous_id)))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hφg'_bd _) (abs_nonneg _))
  have hHt_int : ∀ x : E2,
      Integrable (fun y ↦ (y * deriv θ y) * deriv φg (x 0 + x 1 * y)) volume := fun x ↦
    (hudθ_int.const_mul (1 / (16 * L_θ))).mono'
      ((continuous_id.mul hdθ_cont).mul (hφg'_cont.comp (continuous_const.add (continuous_const.mul
        continuous_id)))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hφg'_bd _) (abs_nonneg _))
  -- Bounds on `Hs` and `Ht`.
  have hHs_bd : ∀ x : E2, |Hs x| ≤ 1 / 16 := fun x ↦ by
    dsimp only [Hs]; rw [abs_neg]
    calc |∫ y, deriv θ y * deriv φg (x 0 + x 1 * y)|
        ≤ ∫ y, |deriv θ y * deriv φg (x 0 + x 1 * y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, (1 / (16 * L_θ)) * |deriv θ y| := by
          refine integral_mono (hHs_int x).abs (hdθ_int.const_mul _) fun y ↦ ?_
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hφg'_bd _) (abs_nonneg _)
      _ = (1 / (16 * L_θ)) * I₁ := integral_const_mul _ _
      _ ≤ (1 / (16 * L_θ)) * L_θ := by
        gcongr; exact (le_add_of_nonneg_right hI₂_nn).trans (le_max_right _ _)
      _ = 1 / 16 := by field_simp [(show 0 < L_θ by linarith).ne']
  have hHt_bd : ∀ x : E2, |Ht x| ≤ 1 / 16 := fun x ↦ by
    dsimp only [Ht]; rw [abs_neg]
    calc |∫ y, (y * deriv θ y) * deriv φg (x 0 + x 1 * y)|
        ≤ ∫ y, |(y * deriv θ y) * deriv φg (x 0 + x 1 * y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, (1 / (16 * L_θ)) * |y * deriv θ y| := by
          refine integral_mono (hHt_int x).abs (hudθ_int.const_mul _) fun y ↦ ?_
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hφg'_bd _) (abs_nonneg _)
      _ = (1 / (16 * L_θ)) * I₂ := integral_const_mul _ _
      _ ≤ (1 / (16 * L_θ)) * L_θ := by
        gcongr; exact (le_add_of_nonneg_left hI₁_nn).trans (le_max_right _ _)
      _ = 1 / 16 := by field_simp [(show 0 < L_θ by linarith).ne']
  -- Global `(1 / 2)`-Hölder regularity of `Hs` and `Ht`.
  have harg_dist : ∀ (x₁ x₂ : E2) (y : ℝ), |y| ≤ 1 / 2 →
      dist (x₁ 0 + x₁ 1 * y) (x₂ 0 + x₂ 1 * y) ≤ 2 * dist x₁ x₂ := fun x₁ x₂ y hy ↦ by
    rw [Real.dist_eq]
    have h0 : |x₁ 0 - x₂ 0| ≤ dist x₁ x₂ := by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (x₁ - x₂) 0
    have h1 : |x₁ 1 - x₂ 1| ≤ dist x₁ x₂ := by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (x₁ - x₂) 1
    have heq : (x₁ 0 + x₁ 1 * y) - (x₂ 0 + x₂ 1 * y) = (x₁ 0 - x₂ 0) + (x₁ 1 - x₂ 1) * y := by
      ring
    rw [heq]
    calc |(x₁ 0 - x₂ 0) + (x₁ 1 - x₂ 1) * y|
        ≤ |x₁ 0 - x₂ 0| + |(x₁ 1 - x₂ 1) * y| := abs_add_le _ _
      _ = |x₁ 0 - x₂ 0| + |x₁ 1 - x₂ 1| * |y| := by rw [abs_mul]
      _ ≤ dist x₁ x₂ + dist x₁ x₂ * (1 / 2) :=
          add_le_add h0 (mul_le_mul h1 hy (abs_nonneg _) dist_nonneg)
      _ ≤ 2 * dist x₁ x₂ := by linarith [dist_nonneg (x := x₁) (y := x₂)]
  have hHs_hol : HolderWith ⟨I₁ * (K_glob : ℝ) * Real.sqrt 2, by positivity⟩ (1 / 2 : ℝ≥0) Hs := by
    refine holderWith_of_dist_le fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq]
    dsimp only [Hs]
    rw [show (-∫ y, deriv θ y * deriv φg (x₁ 0 + x₁ 1 * y)) -
        (-∫ y, deriv θ y * deriv φg (x₂ 0 + x₂ 1 * y)) =
        ∫ y, deriv θ y * (deriv φg (x₂ 0 + x₂ 1 * y) - deriv φg (x₁ 0 + x₁ 1 * y)) by
      rw [sub_neg_eq_add, neg_add_eq_sub, ← integral_sub (hHs_int x₂) (hHs_int x₁)]
      congr 1; funext y; ring]
    calc |∫ y, deriv θ y * (deriv φg (x₂ 0 + x₂ 1 * y) - deriv φg (x₁ 0 + x₁ 1 * y))|
        ≤ ∫ y, |deriv θ y * (deriv φg (x₂ 0 + x₂ 1 * y) - deriv φg (x₁ 0 + x₁ 1 * y))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, ((K_glob : ℝ) * Real.sqrt 2 * dist x₁ x₂ ^ ((1 / 2 : ℝ≥0) : ℝ)) * |deriv θ y| := by
          refine integral_mono (((hHs_int x₂).sub (hHs_int x₁)).congr
              (Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)).abs
            (hdθ_int.const_mul _) fun y ↦ ?_
          by_cases hy : (1 / 2 : ℝ) < |y|
          · simp [hdθ_zero y hy]
          · push Not at hy
            rw [abs_mul, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hd := hφg'_hol.dist_le (x₂ 0 + x₂ 1 * y) (x₁ 0 + x₁ 1 * y)
            rw [Real.dist_eq, dist_comm] at hd
            have hle := Real.rpow_le_rpow dist_nonneg (harg_dist x₁ x₂ y hy) (by positivity :
              (0 : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ))
            have hmul : (2 * dist x₁ x₂) ^ ((1 / 2 : ℝ≥0) : ℝ) =
                Real.sqrt 2 * dist x₁ x₂ ^ ((1 / 2 : ℝ≥0) : ℝ) := by
              rw [Real.mul_rpow (by norm_num) dist_nonneg, Real.sqrt_eq_rpow]; norm_num
            rw [hmul] at hle
            exact hd.trans (by nlinarith [K_glob.coe_nonneg])
      _ = ((K_glob : ℝ) * Real.sqrt 2 * dist x₁ x₂ ^ ((1 / 2 : ℝ≥0) : ℝ)) * I₁ :=
          integral_const_mul _ _
      _ = (I₁ * (K_glob : ℝ) * Real.sqrt 2) * dist x₁ x₂ ^ ((1 / 2 : ℝ≥0) : ℝ) := by ring
  have hHt_hol : HolderWith ⟨I₂ * (K_glob : ℝ) * Real.sqrt 2, by positivity⟩ (1 / 2 : ℝ≥0) Ht := by
    refine holderWith_of_dist_le fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq]
    dsimp only [Ht]
    rw [show (-∫ y, (y * deriv θ y) * deriv φg (x₁ 0 + x₁ 1 * y)) -
        (-∫ y, (y * deriv θ y) * deriv φg (x₂ 0 + x₂ 1 * y)) =
        ∫ y, (y * deriv θ y) * (deriv φg (x₂ 0 + x₂ 1 * y) - deriv φg (x₁ 0 + x₁ 1 * y)) by
      rw [sub_neg_eq_add, neg_add_eq_sub, ← integral_sub (hHt_int x₂) (hHt_int x₁)]
      congr 1; funext y; ring]
    calc |∫ y, (y * deriv θ y) * (deriv φg (x₂ 0 + x₂ 1 * y) - deriv φg (x₁ 0 + x₁ 1 * y))|
        ≤ ∫ y, |(y * deriv θ y) * (deriv φg (x₂ 0 + x₂ 1 * y) - deriv φg (x₁ 0 + x₁ 1 * y))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, ((K_glob : ℝ) * Real.sqrt 2 * dist x₁ x₂ ^ ((1 / 2 : ℝ≥0) : ℝ)) *
            |y * deriv θ y| := by
          refine integral_mono (((hHt_int x₂).sub (hHt_int x₁)).congr
              (Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)).abs
            (hudθ_int.const_mul _) fun y ↦ ?_
          by_cases hy : (1 / 2 : ℝ) < |y|
          · simp [hdθ_zero y hy]
          · push Not at hy
            rw [abs_mul, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hd := hφg'_hol.dist_le (x₂ 0 + x₂ 1 * y) (x₁ 0 + x₁ 1 * y)
            rw [Real.dist_eq, dist_comm] at hd
            have hle := Real.rpow_le_rpow dist_nonneg (harg_dist x₁ x₂ y hy) (by positivity :
              (0 : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ))
            have hmul : (2 * dist x₁ x₂) ^ ((1 / 2 : ℝ≥0) : ℝ) =
                Real.sqrt 2 * dist x₁ x₂ ^ ((1 / 2 : ℝ≥0) : ℝ) := by
              rw [Real.mul_rpow (by norm_num) dist_nonneg, Real.sqrt_eq_rpow]; norm_num
            rw [hmul] at hle
            exact hd.trans (by nlinarith [K_glob.coe_nonneg])
      _ = ((K_glob : ℝ) * Real.sqrt 2 * dist x₁ x₂ ^ ((1 / 2 : ℝ≥0) : ℝ)) * I₂ :=
          integral_const_mul _ _
      _ = (I₂ * (K_glob : ℝ) * Real.sqrt 2) * dist x₁ x₂ ^ ((1 / 2 : ℝ≥0) : ℝ) := by ring
  -- Values of `Hs` and `Ht` on `{x 1 = 0}`.
  have hHs_axis : ∀ x : E2, x 1 = 0 → Hs x = 0 := fun x hx1 ↦ by
    simp [Hs, hx1, integral_mul_const, hθ'_int]
  have hHt_axis : ∀ x : E2, x 1 = 0 → Ht x = deriv φg (x 0) := fun x hx1 ↦ by
    simp [Ht, hx1, integral_mul_const, hθ'u_int]
  -- Fréchet differentiability of `H` everywhere on `E2`.
  have hH_fderiv : ∀ x : E2, HasFDerivAt H (Hs x • p0 + Ht x • p1) x :=
    orthogonalFlattening_H_hasFDeriv hθ_cd hθ_nn hθ_zero hθ_int hθ'_int hθ'u_int hφg'_cont
      hφg'_16 hφg'_hol hdθ_cont hdθ_zero hθ_int_L1 hH_int hHs_int hHt_int
  -- Explicit Jacobian matrix of `Φ` at every `x : E2`.
  let M_Φ : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ !![1 - Hs x, -Ht x; deriv φg (x 0), 1]
  have hΦ_hasFDeriv : ∀ x : E2, HasFDerivAt Φ (Matrix.toEuclideanCLM (𝕜 := ℝ) (M_Φ x)) x := by
    intro x
    have h0 : HasFDerivAt (fun w : E2 ↦ w 0 - H w) ((1 - Hs x) • p0 + (-Ht x) • p1) x := by
      have hsub := p0.hasFDerivAt.sub (hH_fderiv x)
      rw [show (1 - Hs x) • p0 + (-Ht x) • p1 = p0 - (Hs x • p0 + Ht x • p1) by
        ext v; simp [hp0, hp1]; ring]
      exact hsub
    have h1 : HasFDerivAt (fun w : E2 ↦ φg (w 0) + w 1) ((deriv φg (x 0)) • p0 + p1) x :=
      (((hφg_cd.differentiable one_ne_zero (x 0)).hasDerivAt).comp_hasFDerivAt x
        p0.hasFDerivAt).add p1.hasFDerivAt
    have hpi : HasFDerivAt
        (fun w : E2 ↦ fun i : Fin 2 ↦ match i with | 0 => w 0 - H w | 1 => φg (w 0) + w 1)
        (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
          | 0 => (1 - Hs x) • p0 + (-Ht x) • p1 | 1 => deriv φg (x 0) • p0 + p1) x :=
      hasFDerivAt_pi.2 fun i ↦ match i with | 0 => h0 | 1 => h1
    have hcomp :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x hpi
    have hfun : Φ = (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv ∘
        fun w : E2 ↦ fun i : Fin 2 ↦ match i with | 0 => w 0 - H w | 1 => φg (w 0) + w 1 := by
      funext w; ext i; fin_cases i <;> rfl
    rw [hfun]
    have hder : Matrix.toEuclideanCLM (𝕜 := ℝ) (M_Φ x) =
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
            | 0 => (1 - Hs x) • p0 + (-Ht x) • p1 | 1 => deriv φg (x 0) • p0 + p1) := by
      ext v i
      fin_cases i <;>
        simp [M_Φ, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          hp0, hp1]
    rw [hder]; exact hcomp
  have hΦ_fderiv : ∀ x : E2, fderiv ℝ Φ x = Matrix.toEuclideanCLM (𝕜 := ℝ) (M_Φ x) :=
    fun x ↦ (hΦ_hasFDeriv x).fderiv
  have hM_Φ_cont : Continuous M_Φ := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const.sub (hHs_hol.continuous (by norm_num))
    · exact (hHt_hol.continuous (by norm_num)).neg
    · exact hφg'_cont.comp p0.continuous
    · exact continuous_const
  have hΦ_cd : ContDiff ℝ 1 Φ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hΦ_hasFDeriv x).differentiableAt, ?_⟩
    rw [show fderiv ℝ Φ = fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M_Φ x) from funext hΦ_fderiv]
    exact (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)).toAlgEquiv.toLinearMap).comp hM_Φ_cont
  -- Contraction bound `‖fderiv ℝ Φ x - 1‖ ≤ 1 / 4` and global inverse `Ψ`.
  have hΦ_sub_norm : ∀ x : E2, ‖fderiv ℝ Φ x - ContinuousLinearMap.id ℝ E2‖ ≤ 1 / 4 := by
    intro x
    rw [hΦ_fderiv x]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hv0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 0
    have hv1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
    set w : E2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) (M_Φ x) - ContinuousLinearMap.id ℝ E2) v
    have hw0 : w 0 = -(Hs x) * v 0 - Ht x * v 1 := by
      simp [w, M_Φ, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hw1 : w 1 = deriv φg (x 0) * v 0 := by
      simp [w, M_Φ, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have ha0 : |w 0| ≤ (1 / 8 : ℝ) * ‖v‖ := by
      rw [hw0]
      calc |-(Hs x) * v 0 - Ht x * v 1|
          ≤ |-(Hs x) * v 0| + |Ht x * v 1| := abs_sub _ _
        _ = |Hs x| * |v 0| + |Ht x| * |v 1| := by rw [abs_mul, abs_mul, abs_neg]
        _ ≤ (1 / 16) * ‖v‖ + (1 / 16) * ‖v‖ :=
            add_le_add (mul_le_mul (hHs_bd x) hv0 (abs_nonneg _) (by norm_num))
              (mul_le_mul (hHt_bd x) hv1 (abs_nonneg _) (by norm_num))
        _ = (1 / 8 : ℝ) * ‖v‖ := by ring
    have ha1 : |w 1| ≤ (1 / 16 : ℝ) * ‖v‖ := by
      rw [hw1, abs_mul]
      exact mul_le_mul (hφg'_16 _) hv0 (abs_nonneg _) (by norm_num)
    have hsq : ‖w‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|w 0|), sq_nonneg (|w 1|), sq_nonneg ‖v‖, abs_nonneg (w 0),
        abs_nonneg (w 1), norm_nonneg v]
    exact le_of_sq_le_sq hsq (by positivity)
  have hΦ_sub_lip : LipschitzWith (1 / 4 : ℝ≥0) (fun x : E2 ↦ Φ x - x) := by
    refine lipschitzWith_of_nnNorm_fderiv_le
      ((hΦ_cd.sub contDiff_id).differentiable one_ne_zero) fun x ↦ ?_
    change ‖fderiv ℝ (fun w ↦ Φ w - w) x‖ ≤ (1 / 4 : ℝ)
    have hfd : HasFDerivAt (fun w ↦ Φ w - w) (fderiv ℝ Φ x - ContinuousLinearMap.id ℝ E2) x :=
      (hΦ_cd.differentiable one_ne_zero x).hasFDerivAt.sub (hasFDerivAt_id x)
    rw [hfd.fderiv]
    exact hΦ_sub_norm x
  obtain ⟨Ψ, hΨ_cd, hΨΦ, hΦΨ⟩ := exists_global_c1_inverse_of_contraction hΦ_cd
    (by norm_num : (1 / 4 : ℝ≥0) < 1) hΦ_sub_lip
  have hΦ0 : Φ 0 = 0 := by ext i; fin_cases i <;> simp [Φ, H, hφg0]
  have hΨ0 : Ψ 0 = 0 := by simpa [hΦ0] using hΨΦ 0
  have hΦ_norm : ∀ x : E2, ‖Φ x‖ ≤ (5 / 4 : ℝ) * ‖x‖ := fun x ↦ by
    have h1 := hΦ_sub_lip.dist_le_mul x 0
    rw [dist_eq_norm, dist_zero_right, hΦ0, sub_zero, sub_zero] at h1
    push_cast at h1
    calc ‖Φ x‖ = ‖(Φ x - x) + x‖ := by abel_nf
      _ ≤ ‖Φ x - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ (1 / 4 : ℝ) * ‖x‖ + ‖x‖ := by linarith [h1]
      _ = (5 / 4 : ℝ) * ‖x‖ := by ring
  have hΨ_norm : ∀ y : E2, ‖Ψ y‖ ≤ (4 / 3 : ℝ) * ‖y‖ := fun y ↦ by
    set x : E2 := Ψ y
    have h1 := hΦ_sub_lip.dist_le_mul x 0
    rw [dist_eq_norm, dist_zero_right, hΦ0, sub_zero, sub_zero, hΦΨ y] at h1
    push_cast at h1
    have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
      calc ‖x‖ = ‖y - (y - x)‖ := by abel_nf
        _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
    linarith [h1]
  have hΦ_op : ∀ x : E2, ‖fderiv ℝ Φ x‖ ≤ 5 / 4 := fun x ↦ by
    calc ‖fderiv ℝ Φ x‖ = ‖(fderiv ℝ Φ x - ContinuousLinearMap.id ℝ E2) +
          ContinuousLinearMap.id ℝ E2‖ := by abel_nf
      _ ≤ ‖fderiv ℝ Φ x - ContinuousLinearMap.id ℝ E2‖ + ‖ContinuousLinearMap.id ℝ E2‖ :=
          norm_add_le _ _
      _ ≤ 1 / 4 + 1 := add_le_add (hΦ_sub_norm x) ContinuousLinearMap.norm_id_le
      _ = 5 / 4 := by norm_num
  have hΦ_coerc : ∀ x : E2, ∀ v : E2, ‖v‖ ≤ (4 / 3 : ℝ) * ‖fderiv ℝ Φ x v‖ := fun x v ↦ by
    have h1 : ‖fderiv ℝ Φ x v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
      have := (fderiv ℝ Φ x - ContinuousLinearMap.id ℝ E2).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right (hΦ_sub_norm x) (norm_nonneg v))
    have h2 : ‖v‖ - ‖fderiv ℝ Φ x v‖ ≤ ‖fderiv ℝ Φ x v - v‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    linarith
  have hdet_eq : ∀ x : E2, (fderiv ℝ Φ x).det = (1 - Hs x) + Ht x * deriv φg (x 0) := fun x ↦ by
    rw [hΦ_fderiv x, Matrix.det_toEuclideanCLM, Matrix.det_fin_two]
    simp [M_Φ]
  have hdet_ge : ∀ x : E2, (1 / 2 : ℝ) ≤ (fderiv ℝ Φ x).det := fun x ↦ by
    rw [hdet_eq x]
    have h1 : |Hs x| ≤ 1 / 16 := hHs_bd x
    have h2 : |Ht x * deriv φg (x 0)| ≤ 1 / 256 := by
      rw [abs_mul]
      nlinarith [hHt_bd x, hφg'_16 (x 0), abs_nonneg (Ht x), abs_nonneg (deriv φg (x 0))]
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
  have hdet_abs_ge : ∀ x : E2, (1 / 2 : ℝ) ≤ |(fderiv ℝ Φ x).det| := fun x ↦
    (hdet_ge x).trans (le_abs_self _)
  -- Sign preservation: `0 < x 1 ↔ φg ((Φ x) 0) < (Φ x) 1`.
  have hΦ_pos : ∀ x : E2, 0 < x 1 ↔ φg ((Φ x) 0) < (Φ x) 1 := by
    intro x
    have hH_le : |H x| ≤ (1 / 16 : ℝ) * |x 1| := by
      dsimp only [H]; rw [abs_mul]
      have hint : |∫ y, θ y * deriv φg (x 0 + x 1 * y)| ≤ 1 / 16 := by
        calc |∫ y, θ y * deriv φg (x 0 + x 1 * y)|
            ≤ ∫ y, |θ y * deriv φg (x 0 + x 1 * y)| := abs_integral_le_integral_abs
          _ ≤ ∫ y, (1 / 16 : ℝ) * θ y := by
              refine integral_mono (hH_int x).abs (hθ_int_L1.const_mul _) fun y ↦ ?_
              rw [abs_mul, abs_of_nonneg (hθ_nn y), mul_comm]
              exact mul_le_mul_of_nonneg_right (hφg'_16 _) (hθ_nn y)
          _ = 1 / 16 := by rw [integral_const_mul, hθ_int, mul_one]
      nlinarith [abs_nonneg (x 1)]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := φg) (s := univ) (C := 1 / 16)
      (fun t _ ↦ (hφg_cd.differentiable one_ne_zero) t)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using hφg'_16 t)
      convex_univ (mem_univ (x 0 - H x)) (mem_univ (x 0))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel] at hmvt
    have herr : |φg (x 0) - φg (x 0 - H x)| ≤ (1 / 2 : ℝ) * |x 1| := by linarith [abs_nonneg (x 1)]
    have hdiff : (Φ x) 1 - φg ((Φ x) 0) = x 1 + (φg (x 0) - φg (x 0 - H x)) := by
      simp [Φ]; ring
    constructor
    · intro hx1
      rw [abs_of_pos hx1] at herr
      linarith [(abs_le.1 herr).1, hdiff]
    · intro hlt
      by_contra hle; push Not at hle
      rw [abs_of_nonpos hle] at herr
      linarith [(abs_le.1 herr).2, hdiff]
  -- Properties of `a := pullbackPrincipal Φ (fun _ ↦ 1)` and its reflection `a_ref`.
  let a : E2 → Matrix (Fin 2) (Fin 2) ℝ := TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1)
  let a_ref : E2 → Matrix (Fin 2) (Fin 2) ℝ := TauCeti.PDE.reflectPrincipal e2Unit 0 a
  have ha_ell_univ : TauCeti.PDE.UniformlyEllipticOn univ a (8 / 25) (25 / 9) := by
    have h1 : TauCeti.PDE.UniformlyEllipticOn (univ : Set E2)
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 :=
      TauCeti.PDE.uniformlyEllipticOn_iff.2 ⟨zero_lt_one, le_rfl, fun _ _ ↦
        ⟨fun ξ ↦ by simp [sq],
         fun η ξ ↦ by
          rw [one_mul, Matrix.one_mulVec, dotProduct_comm]
          simpa [EuclideanSpace.inner_eq_star_dotProduct, mul_comm] using
            abs_real_inner_le_norm ξ η⟩⟩
    have hpb := h1.pullbackPrincipal (Φ := Φ) (s := univ) (L := 5 / 4) (L' := 4 / 3) (c := 1 / 2)
      (mapsTo_univ _ _) univ_nonempty (fun x _ ↦ hΦ_op x) (fun x _ v ↦ hΦ_coerc x v)
      (by norm_num) (fun x _ ↦ hdet_abs_ge x)
    convert hpb using 1 <;> norm_num
  have ha_bd : ∀ x : E2, ‖TauCeti.PDE.matrixBilinearForm (a x)‖ ≤ 25 / 9 := fun x ↦ by
    have h := (TauCeti.PDE.uniformlyEllipticOn_iff.1 ha_ell_univ).2.2 (mem_univ x)
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun η ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, TauCeti.PDE.matrixBilinearForm_apply]; exact h.2 η ξ
  have haref_ell :
      ∀ R > 0, TauCeti.PDE.UniformlyEllipticOn (ball (0 : E2) R) a_ref (8 / 25) (25 / 9) :=
    fun R _ ↦ TauCeti.PDE.UniformlyEllipticOn.reflectPrincipal e2Unit_ne_zero
      (TauCeti.PDE.uniformlyEllipticOn_iff.2
        ⟨(TauCeti.PDE.uniformlyEllipticOn_iff.1 ha_ell_univ).1,
         (TauCeti.PDE.uniformlyEllipticOn_iff.1 ha_ell_univ).2.1,
         fun x _ ↦ (TauCeti.PDE.uniformlyEllipticOn_iff.1 ha_ell_univ).2.2 (mem_univ x)⟩)
      (fun x hx ↦ by
        simp only [mem_ball, dist_zero_right] at hx ⊢
        have hnorm : ‖TauCeti.hyperplaneReflection e2Unit 0 x‖ = ‖x‖ := by
          simp [hyperplaneReflection_e2Unit_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two, sq]
        rwa [hnorm])
  -- Explicit formula for `a x`, identity on `{x 1 = 0}`, continuity, and global `(1 / 2)`-Hölder.
  let d : E2 → ℝ := fun x ↦ (1 - Hs x) - (-Ht x) * deriv φg (x 0)
  have hd_ge : ∀ x : E2, (1 / 2 : ℝ) ≤ d x := fun x ↦ by
    have h := hdet_ge x; rw [hdet_eq x] at h; dsimp only [d]; linarith
  have ha_eq : ∀ x : E2, a x =
      (d x)⁻¹ • !![1 + (-Ht x) ^ 2, -(deriv φg (x 0) + (1 - Hs x) * (-Ht x));
        -(deriv φg (x 0) + (1 - Hs x) * (-Ht x)), deriv φg (x 0) ^ 2 + (1 - Hs x) ^ 2] :=
    fun x ↦ pullbackPrincipal_one_of_matrix (lt_of_lt_of_le (by norm_num) (hd_ge x)) (hΦ_fderiv x)
  have ha_axis : ∀ x : E2, x 1 = 0 → a x = 1 := fun x hx1 ↦ by
    rw [ha_eq x]
    have hs0 := hHs_axis x hx1
    have ht0 := hHt_axis x hx1
    have hd_val : d x = 1 + deriv φg (x 0) ^ 2 := by simp [d, hs0, ht0]; ring
    have hd_ne : 1 + deriv φg (x 0) ^ 2 ≠ 0 := by positivity
    rw [hs0, ht0, hd_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hd_ne]; ring
  have hHs_cont : Continuous Hs := hHs_hol.continuous (by norm_num)
  have hHt_cont : Continuous Ht := hHt_hol.continuous (by norm_num)
  have ha_cont : Continuous a := by
    rw [show a = fun x ↦ (d x)⁻¹ • !![1 + (-Ht x) ^ 2, -(deriv φg (x 0) + (1 - Hs x) * (-Ht x));
        -(deriv φg (x 0) + (1 - Hs x) * (-Ht x)), deriv φg (x 0) ^ 2 + (1 - Hs x) ^ 2] from
      funext ha_eq]
    have hd_cont : Continuous d :=
      (continuous_const.sub hHs_cont).sub (hHt_cont.neg.mul (hφg'_cont.comp p0.continuous))
    refine (hd_cont.inv₀ fun x ↦ (lt_of_lt_of_le (by norm_num) (hd_ge x)).ne').smul ?_
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const.add (hHt_cont.neg.pow 2)
    · exact ((hφg'_cont.comp p0.continuous).add ((continuous_const.sub hHs_cont).mul
        hHt_cont.neg)).neg
    · exact ((hφg'_cont.comp p0.continuous).add ((continuous_const.sub hHs_cont).mul
        hHt_cont.neg)).neg
    · exact ((hφg'_cont.comp p0.continuous).pow 2).add ((continuous_const.sub hHs_cont).pow 2)
  -- Global `(1 / 2)`-Hölder of `fun x ↦ matrixBilinearForm (a x)`.
  obtain ⟨K1Hs, h1Hs_hol⟩ : ∃ K : ℝ≥0, HolderWith K (1 / 2 : ℝ≥0) (fun x : E2 ↦ 1 - Hs x) :=
    ⟨_, holderWith_of_dist_le fun x y ↦ by
      rw [Real.dist_eq, show (1 - Hs x) - (1 - Hs y) = -(Hs x - Hs y) by ring, abs_neg]
      simpa [Real.dist_eq] using hHs_hol.dist_le x y⟩
  obtain ⟨KnHt, hnHt_hol⟩ : ∃ K : ℝ≥0, HolderWith K (1 / 2 : ℝ≥0) (fun x : E2 ↦ -Ht x) :=
    ⟨_, holderWith_of_dist_le fun x y ↦ by
      rw [Real.dist_eq, show -Ht x - -Ht y = -(Ht x - Ht y) by ring, abs_neg]
      simpa [Real.dist_eq] using hHt_hol.dist_le x y⟩
  have hr_hol : HolderWith K_glob (1 / 2 : ℝ≥0) (fun x : E2 ↦ deriv φg (x 0)) :=
    holderWith_of_dist_le fun x y ↦
      (hφg'_hol.dist_le (x 0) (y 0)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg
          (by simpa [dist_eq_norm, Real.dist_eq] using PiLp.norm_apply_le (x - y) 0)
          (by positivity)) K_glob.coe_nonneg)
  have h1Hs_bd : ∀ x : E2, |1 - Hs x| ≤ 2 := fun x ↦ by
    have := abs_le.1 (hHs_bd x); rw [abs_le]; constructor <;> linarith
  have hnHt_bd : ∀ x : E2, |-Ht x| ≤ 1 := fun x ↦ by rw [abs_neg]; linarith [hHt_bd x]
  have hr_bd : ∀ x : E2, |deriv φg (x 0)| ≤ 1 := fun x ↦ by linarith [hφg'_16 (x 0)]
  have hmul_hol : ∀ {f g : E2 → ℝ} {Kf Kg : ℝ≥0} {Mf Mg : ℝ}, 0 ≤ Mf → 0 ≤ Mg →
      (∀ x, |f x| ≤ Mf) → (∀ x, |g x| ≤ Mg) →
      HolderWith Kf (1 / 2 : ℝ≥0) f → HolderWith Kg (1 / 2 : ℝ≥0) g →
      ∃ K : ℝ≥0, HolderWith K (1 / 2 : ℝ≥0) (fun x ↦ f x * g x) :=
    fun hMf hMg hf_b hg_b hf_h hg_h ↦ ⟨_, (holderOnWith_univ (f := fun x ↦ _)).1
      (holderOnWith_mul_real hMf hMg (fun x _ ↦ hf_b x) (fun x _ ↦ hg_b x)
        (holderOnWith_univ.2 hf_h) (holderOnWith_univ.2 hg_h))⟩
  have hadd_hol : ∀ {f g : E2 → ℝ} {Kf Kg : ℝ≥0},
      HolderWith Kf (1 / 2 : ℝ≥0) f → HolderWith Kg (1 / 2 : ℝ≥0) g →
      ∃ K : ℝ≥0, HolderWith K (1 / 2 : ℝ≥0) (fun x ↦ f x + g x) :=
    fun hf_h hg_h ↦ ⟨_, (holderOnWith_univ (f := fun x ↦ _)).1
      (holderOnWith_add_real (holderOnWith_univ.2 hf_h) (holderOnWith_univ.2 hg_h))⟩
  obtain ⟨Kd1, hKd1⟩ := hmul_hol zero_le_one zero_le_one hnHt_bd hr_bd hnHt_hol hr_hol
  obtain ⟨Kd, hd_hol⟩ : ∃ K : ℝ≥0, HolderWith K (1 / 2 : ℝ≥0) d :=
    ⟨K1Hs + Kd1, holderWith_of_dist_le fun x y ↦ by
      have h1 := h1Hs_hol.dist_le x y
      have h2 := hKd1.dist_le x y
      rw [Real.dist_eq] at h1 h2 ⊢
      have heq : d x - d y = ((1 - Hs x) - (1 - Hs y)) - ((-Ht x) * deriv φg (x 0) -
          (-Ht y) * deriv φg (y 0)) := by dsimp only [d]; ring
      rw [heq]
      calc |((1 - Hs x) - (1 - Hs y)) - ((-Ht x) * deriv φg (x 0) - (-Ht y) * deriv φg (y 0))|
          ≤ |(1 - Hs x) - (1 - Hs y)| + |(-Ht x) * deriv φg (x 0) - (-Ht y) * deriv φg (y 0)| :=
            abs_sub _ _
        _ ≤ _ := add_le_add h1 h2
        _ = _ := by rw [NNReal.coe_add, add_mul]⟩
  -- Each of the 4 entries of `a` is globally `(1 / 2)`-Hölder.
  obtain ⟨Kq2, hKq2⟩ := hmul_hol zero_le_one zero_le_one hnHt_bd hnHt_bd hnHt_hol hnHt_hol
  obtain ⟨Kpq, hKpq⟩ := hmul_hol (by norm_num) zero_le_one h1Hs_bd hnHt_bd h1Hs_hol hnHt_hol
  obtain ⟨Kr2, hKr2⟩ := hmul_hol zero_le_one zero_le_one hr_bd hr_bd hr_hol hr_hol
  obtain ⟨Kp2, hKp2⟩ := hmul_hol (by norm_num) (by norm_num) h1Hs_bd h1Hs_bd h1Hs_hol h1Hs_hol
  obtain ⟨Knum01, hKnum01⟩ := hadd_hol hr_hol hKpq
  obtain ⟨Knum11, hKnum11⟩ := hadd_hol hKr2 hKp2
  have hnum00_hol : HolderWith Kq2 (1 / 2 : ℝ≥0) (fun x : E2 ↦ 1 + (-Ht x) ^ 2) :=
    holderWith_of_dist_le fun x y ↦ by simpa [Real.dist_eq, sq] using hKq2.dist_le x y
  have hnum01_hol : HolderWith Knum01 (1 / 2 : ℝ≥0)
      (fun x : E2 ↦ -(deriv φg (x 0) + (1 - Hs x) * (-Ht x))) :=
    holderWith_of_dist_le fun x y ↦ by
      rw [Real.dist_eq, show -(deriv φg (x 0) + (1 - Hs x) * (-Ht x)) -
        -(deriv φg (y 0) + (1 - Hs y) * (-Ht y)) =
        -((deriv φg (x 0) + (1 - Hs x) * (-Ht x)) - (deriv φg (y 0) + (1 - Hs y) * (-Ht y))) by
          ring, abs_neg]
      simpa [Real.dist_eq] using hKnum01.dist_le x y
  have hnum11_hol : HolderWith Knum11 (1 / 2 : ℝ≥0)
      (fun x : E2 ↦ deriv φg (x 0) ^ 2 + (1 - Hs x) ^ 2) :=
    holderWith_of_dist_le fun x y ↦ by simpa [sq] using hKnum11.dist_le x y
  obtain ⟨K00, ha00_hol⟩ : ∃ K : ℝ≥0,
      HolderWith K (1 / 2 : ℝ≥0) (fun x : E2 ↦ (1 + (-Ht x) ^ 2) / d x) :=
    ⟨_, holderWith_div_real (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (fun x ↦ by
        rw [abs_of_nonneg (by positivity)]; have := abs_le.1 (hnHt_bd x); nlinarith)
      hd_ge hnum00_hol hd_hol⟩
  obtain ⟨K01, ha01_hol⟩ : ∃ K : ℝ≥0,
      HolderWith K (1 / 2 : ℝ≥0)
        (fun x : E2 ↦ -(deriv φg (x 0) + (1 - Hs x) * (-Ht x)) / d x) :=
    ⟨_, holderWith_div_real (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 1 / 2)
      (fun x ↦ by
        rw [abs_neg]
        calc |deriv φg (x 0) + (1 - Hs x) * (-Ht x)|
            ≤ |deriv φg (x 0)| + |1 - Hs x| * |-Ht x| := by
              simpa [abs_mul] using abs_add_le (deriv φg (x 0)) ((1 - Hs x) * (-Ht x))
          _ ≤ 1 + 2 * 1 := add_le_add (hr_bd x) (mul_le_mul (h1Hs_bd x) (hnHt_bd x)
              (abs_nonneg _) (by norm_num))
          _ = 3 := by norm_num)
      hd_ge hnum01_hol hd_hol⟩
  obtain ⟨K11, ha11_hol⟩ : ∃ K : ℝ≥0,
      HolderWith K (1 / 2 : ℝ≥0) (fun x : E2 ↦ (deriv φg (x 0) ^ 2 + (1 - Hs x) ^ 2) / d x) :=
    ⟨_, holderWith_div_real (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) < 1 / 2)
      (fun x ↦ by
        rw [abs_of_nonneg (by positivity)]
        have := abs_le.1 (hr_bd x); have := abs_le.1 (h1Hs_bd x); nlinarith)
      hd_ge hnum11_hol hd_hol⟩
  set Ka₀ : ℝ≥0 := K00 + K01 + K01 + K11
  have ha_hol : HolderWith Ka₀ (1 / 2 : ℝ≥0) (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)) := by
    refine holderWith_of_dist_le fun x y ↦ ?_
    rw [dist_eq_norm]
    have hsub := opNorm_matrixBilinearForm_sub_le (a x) (a y)
    have h00 : |a x 0 0 - a y 0 0| ≤ (K00 : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      have h := ha00_hol.dist_le x y; rw [Real.dist_eq] at h
      simpa [ha_eq, div_eq_inv_mul] using h
    have h01 : |a x 0 1 - a y 0 1| ≤ (K01 : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      have h := ha01_hol.dist_le x y; rw [Real.dist_eq] at h
      simpa [ha_eq, div_eq_inv_mul] using h
    have h10 : |a x 1 0 - a y 1 0| ≤ (K01 : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      have h := ha01_hol.dist_le x y; rw [Real.dist_eq] at h
      simpa [ha_eq, div_eq_inv_mul] using h
    have h11 : |a x 1 1 - a y 1 1| ≤ (K11 : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      have h := ha11_hol.dist_le x y; rw [Real.dist_eq] at h
      simpa [ha_eq, div_eq_inv_mul] using h
    have hsum : |a x 0 0 - a y 0 0| + |a x 0 1 - a y 0 1| + |a x 1 0 - a y 1 0| +
        |a x 1 1 - a y 1 1| ≤ (Ka₀ : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      rw [show (Ka₀ : ℝ) = (K00 : ℝ) + K01 + K01 + K11 by simp [Ka₀]]; linarith
    exact hsub.trans hsum
  have haref_hol : HolderWith (2 * Ka₀) (1 / 2 : ℝ≥0)
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (a_ref x)) :=
    holderWith_reflectPrincipal_of_axis_eq_one ha_axis ha_hol
  exact ⟨Φ, Ψ, 2 * Ka₀, hΦ_cd, hΨ_cd, hΨΦ, hΦΨ, hΦ0, hΨ0, hΦ_norm, hΨ_norm, hΦ_op, hdet_abs_ge,
    hΦ_pos, haref_ell, ha_bd, ha_cont, haref_hol⟩

end PaperLib.MumfordShah
