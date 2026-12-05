/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ContourShift
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.LSeries.Uncompleted
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.Analysis.Complex.FiniteOrder
import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Vertical-Strip Regularization, Dedekind Zeta Strip Growth, and Multi-Pole Contour Shifts

This module develops vertical-strip polynomial growth and Schwartz rapid-decay classes on closed
strips `a ≤ Re s ≤ b` (for individual functions and uniformly over indexed families), and applies
them to finite Euler-factor products, the entire regularized Dedekind zeta function
`(s - 1) ζ_K(s)`, Mellin transforms of Schwartz functions, and multi-pole vertical contour shifts.

## Main declarations

* `IdelicZeta.IsVerticalStripPolyGrowthOn`, `IdelicZeta.IsVerticalStripSchwartzOn`,
  `IdelicZeta.IsUniformVerticalStripSchwartzOn`, `IdelicZeta.IsVerticalStripDerivBoundedOn`:
  vertical-strip growth, decay, and derivative-bound classes with closure, integrability, and
  uniform Mellin bounds.
* `IdelicZeta.isVerticalStripDerivBoundedOn_of_periodic`,
  `IdelicZeta.isVerticalStripDerivBoundedOn_one_sub_rpow_neg`,
  `IdelicZeta.isVerticalStripDerivBoundedOn_prod_eulerInv`: derivative bounds for vertically
  periodic entire functions and finite inverse Euler-factor products.
* `IdelicZeta.dedekindZetaRegularized`, `IdelicZeta.differentiable_dedekindZetaRegularized`,
  `IdelicZeta.isVerticalStripPolyGrowthOn_dedekindZetaRegularized`: entire regularization of
  `(s - 1) ζ_K(s)` and polynomial growth on every closed vertical strip.
* `IdelicZeta.mellin_schwartz_eq_neg_inv_mul_mellin_deriv`,
  `IdelicZeta.differentiableOn_mellin_schwartz`,
  `IdelicZeta.isVerticalStripSchwartzOn_mellin_schwartz`,
  `IdelicZeta.isUniformVerticalStripSchwartzOn_mellin_schwartz`: holomorphy, integration by parts,
  and uniform vertical-strip rapid decay for Mellin transforms of Schwartz functions.
* `IdelicZeta.regularizationProduct`,
  `IdelicZeta.isVerticalStripSchwartzOn_regularizationProduct`,
  `IdelicZeta.isUniformVerticalStripSchwartzOn_regularizationProduct`: rapid vertical decay of
  regularized products.
* `IdelicZeta.vertical_contour_shift_finset_simple_poles`,
  `IdelicZeta.uniform_mellin_residue_asymptotic_decay`: multi-pole vertical Mellin contour shift
  and uniform asymptotic remainder bounds, plus concrete Gaussian witnesses over `ℚ`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  PaperLib.LSeries Set TauCeti.GlobalNumberFields Topology
open scoped BigOperators ComplexConjugate NumberField Real

namespace IdelicZeta

/-! ### Part 1: Vertical-Strip Function Classes -/

section VerticalStripClasses

/-- Polynomial growth in vertical height `1 + |Im s|` on the closed vertical strip
`a ≤ Re s ≤ b`. -/
@[expose] def IsVerticalStripPolyGrowthOn (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * (1 + |s.im|) ^ k

/-- Rapid (Schwartz) decay in vertical height `1 + |Im s|` on the closed vertical strip
`a ≤ Re s ≤ b`. -/
@[expose] def IsVerticalStripSchwartzOn (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b → (1 + |s.im|) ^ m * ‖f s‖ ≤ C

/-- Uniform rapid (Schwartz) decay in vertical height on the closed strip `a ≤ Re s ≤ b` across an
indexed subset `B`. -/
@[expose]
def IsUniformVerticalStripSchwartzOn {ι : Type*} (F : ι → ℂ → ℂ) (B : Set ι) (a b : ℝ) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ i ∈ B, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → (1 + |s.im|) ^ m * ‖F i s‖ ≤ C

/-- Uniform boundedness of every complex iterated derivative `iteratedDeriv n f` on the closed
vertical strip `a ≤ Re s ≤ b`. -/
@[expose] def IsVerticalStripDerivBoundedOn (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖iteratedDeriv n f s‖ ≤ C

@[simp]
theorem isVerticalStripPolyGrowthOn_const (c : ℂ) (a b : ℝ) :
    IsVerticalStripPolyGrowthOn (fun _ ↦ c) a b :=
  ⟨0, ‖c‖, norm_nonneg c, fun _ _ _ ↦ by simp⟩

@[simp]
theorem isVerticalStripPolyGrowthOn_zero (a b : ℝ) :
    IsVerticalStripPolyGrowthOn (0 : ℂ → ℂ) a b :=
  ⟨0, 0, le_rfl, fun _ _ _ ↦ by simp⟩

@[simp]
theorem isVerticalStripPolyGrowthOn_id (a b : ℝ) :
    IsVerticalStripPolyGrowthOn id a b := by
  refine ⟨1, max |a| |b| + 1, by positivity, fun s ha hb ↦ ?_⟩
  have hre : |s.re| ≤ max |a| |b| := abs_le_max_abs_abs ha hb
  have hnorm : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
  have hmax : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  simp only [id_eq, pow_one]; nlinarith [abs_nonneg s.im]

/-- Restricting polynomial vertical-strip growth to a narrower strip. -/
theorem IsVerticalStripPolyGrowthOn.mono {f : ℂ → ℂ} {a b a' b' : ℝ}
    (hf : IsVerticalStripPolyGrowthOn f a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsVerticalStripPolyGrowthOn f a' b' :=
  let ⟨k, C, hC, hbd⟩ := hf; ⟨k, C, hC, fun s ha' hb' ↦ hbd s (ha.trans ha') (hb'.trans hb)⟩

/-- Polynomial vertical-strip growth is closed under pointwise addition. -/
theorem IsVerticalStripPolyGrowthOn.add {f g : ℂ → ℂ} {a b : ℝ}
    (hf : IsVerticalStripPolyGrowthOn f a b) (hg : IsVerticalStripPolyGrowthOn g a b) :
    IsVerticalStripPolyGrowthOn (fun s ↦ f s + g s) a b := by
  obtain ⟨kf, Cf, hCf, hbf⟩ := hf; obtain ⟨kg, Cg, hCg, hbg⟩ := hg
  refine ⟨max kf kg, Cf + Cg, add_nonneg hCf hCg, fun s ha hb ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + |s.im| := le_add_of_nonneg_right (abs_nonneg _)
  rw [add_mul]
  exact (norm_add_le _ _).trans <| add_le_add
    ((hbf s ha hb).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hCf))
    ((hbg s ha hb).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hCg))

/-- Polynomial vertical-strip growth is closed under pointwise multiplication. -/
theorem IsVerticalStripPolyGrowthOn.mul {f g : ℂ → ℂ} {a b : ℝ}
    (hf : IsVerticalStripPolyGrowthOn f a b) (hg : IsVerticalStripPolyGrowthOn g a b) :
    IsVerticalStripPolyGrowthOn (fun s ↦ f s * g s) a b := by
  obtain ⟨kf, Cf, hCf, hbf⟩ := hf; obtain ⟨kg, Cg, hCg, hbg⟩ := hg
  refine ⟨kf + kg, Cf * Cg, mul_nonneg hCf hCg, fun s ha hb ↦ ?_⟩
  rw [norm_mul]
  exact (mul_le_mul (hbf s ha hb) (hbg s ha hb) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [pow_add]; ring)

/-- Polynomial vertical-strip growth is closed under natural powers. -/
theorem IsVerticalStripPolyGrowthOn.pow {f : ℂ → ℂ} {a b : ℝ}
    (hf : IsVerticalStripPolyGrowthOn f a b) (n : ℕ) :
    IsVerticalStripPolyGrowthOn (fun s ↦ f s ^ n) a b := by
  induction n with
  | zero => simpa only [pow_zero] using isVerticalStripPolyGrowthOn_const (1 : ℂ) a b
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Every complex polynomial has polynomial vertical-strip growth on every closed strip. -/
theorem isVerticalStripPolyGrowthOn_polynomial_eval (p : Polynomial ℂ) (a b : ℝ) :
    IsVerticalStripPolyGrowthOn (fun s ↦ p.eval s) a b := by
  induction p using Polynomial.induction_on with
  | C c => simpa only [Polynomial.eval_C] using isVerticalStripPolyGrowthOn_const c a b
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n c _ =>
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      id_eq] using (isVerticalStripPolyGrowthOn_const c a b).mul
        ((isVerticalStripPolyGrowthOn_id a b).pow (n + 1))

@[simp]
theorem isVerticalStripSchwartzOn_zero (a b : ℝ) : IsVerticalStripSchwartzOn (0 : ℂ → ℂ) a b :=
  fun _ ↦ ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩

@[simp]
theorem isUniformVerticalStripSchwartzOn_zero {ι : Type*} (B : Set ι) (a b : ℝ) :
    IsUniformVerticalStripSchwartzOn (fun _ : ι ↦ (0 : ℂ → ℂ)) B a b :=
  fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp⟩

/-- Restricting rapid vertical-strip decay to a narrower strip. -/
theorem IsVerticalStripSchwartzOn.mono {f : ℂ → ℂ} {a b a' b' : ℝ}
    (hf : IsVerticalStripSchwartzOn f a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsVerticalStripSchwartzOn f a' b' := fun m ↦
  let ⟨C, hC, hbd⟩ := hf m; ⟨C, hC, fun s ha' hb' ↦ hbd s (ha.trans ha') (hb'.trans hb)⟩

/-- Restricting uniform rapid vertical-strip decay to a narrower strip. -/
theorem IsUniformVerticalStripSchwartzOn.mono {ι : Type*} {F : ι → ℂ → ℂ} {B : Set ι}
    {a b a' b' : ℝ} (hF : IsUniformVerticalStripSchwartzOn F B a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsUniformVerticalStripSchwartzOn F B a' b' := fun m ↦
  let ⟨C, hC, hbd⟩ := hF m; ⟨C, hC, fun i hi s ha' hb' ↦ hbd i hi s (ha.trans ha') (hb'.trans hb)⟩

/-- Evaluating a uniformly Schwartz vertical-strip family at a member of `B`. -/
theorem IsUniformVerticalStripSchwartzOn.apply {ι : Type*} {F : ι → ℂ → ℂ} {B : Set ι}
    {a b : ℝ} (hF : IsUniformVerticalStripSchwartzOn F B a b) {i : ι} (hi : i ∈ B) :
    IsVerticalStripSchwartzOn (F i) a b := fun m ↦
  let ⟨C, hC, hbd⟩ := hF m; ⟨C, hC, fun s ha hb ↦ hbd i hi s ha hb⟩

/-- Multiplying a uniformly vertical-strip Schwartz family by a fixed function of polynomial
vertical-strip growth preserves uniform rapid vertical decay. -/
theorem IsUniformVerticalStripSchwartzOn.mul_polyGrowth {ι : Type*} {F : ι → ℂ → ℂ} {g : ℂ → ℂ}
    {B : Set ι} {a b : ℝ} (hF : IsUniformVerticalStripSchwartzOn F B a b)
    (hg : IsVerticalStripPolyGrowthOn g a b) :
    IsUniformVerticalStripSchwartzOn (fun i s ↦ F i s * g s) B a b := by
  obtain ⟨k, Cg, hCg, hbg⟩ := hg
  intro m; obtain ⟨Cf, hCf, hbf⟩ := hF (m + k)
  refine ⟨Cg * Cf, mul_nonneg hCg hCf, fun i hi s ha hb ↦ ?_⟩
  calc (1 + |s.im|) ^ m * ‖F i s * g s‖ = (1 + |s.im|) ^ m * ‖F i s‖ * ‖g s‖ := by
        rw [norm_mul, mul_assoc]
    _ ≤ (1 + |s.im|) ^ m * ‖F i s‖ * (Cg * (1 + |s.im|) ^ k) :=
        mul_le_mul_of_nonneg_left (hbg s ha hb) (by positivity)
    _ = Cg * ((1 + |s.im|) ^ (m + k) * ‖F i s‖) := by rw [pow_add]; ring
    _ ≤ Cg * Cf := mul_le_mul_of_nonneg_left (hbf i hi s ha hb) hCg

/-- Multiplying a vertical-strip Schwartz function by a function of polynomial vertical-strip
growth preserves rapid vertical decay. -/
theorem IsVerticalStripSchwartzOn.mul_polyGrowth {f g : ℂ → ℂ} {a b : ℝ}
    (hf : IsVerticalStripSchwartzOn f a b) (hg : IsVerticalStripPolyGrowthOn g a b) :
    IsVerticalStripSchwartzOn (fun s ↦ f s * g s) a b :=
  (IsUniformVerticalStripSchwartzOn.mul_polyGrowth (F := fun _ : Unit ↦ f) (B := Set.univ)
    (fun m ↦ let ⟨C, hC, h⟩ := hf m; ⟨C, hC, fun _ _ ↦ h⟩) hg).apply (Set.mem_univ ())

private lemma norm_le_mul_inv_one_add_sq_of_sq_bound {f : ℂ → ℂ} {a b σ C : ℝ}
    (hbd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → (1 + |s.im|) ^ 2 * ‖f s‖ ≤ C)
    (hσ : σ ∈ Set.Icc a b) (t : ℝ) :
    ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  have hst := hbd ((σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ.1) (by simpa using hσ.2)
  rw [show ((σ : ℂ) + (t : ℂ) * Complex.I).im = t by simp] at hst
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
    have habs : |t| ^ 2 = t ^ 2 := sq_abs t; nlinarith [abs_nonneg t]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2), mul_comm]
  exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans hst

/-- A vertical-strip Schwartz function that is continuous along the vertical line `Re s = σ`
(`σ ∈ [a, b]`) is integrable along that vertical line. -/
theorem IsVerticalStripSchwartzOn.integrable_vertical {f : ℂ → ℂ} {a b σ : ℝ}
    (hf : IsVerticalStripSchwartzOn f a b) (hσ : σ ∈ Set.Icc a b)
    (hcont : Continuous (fun t : ℝ ↦ f ((σ : ℂ) + (t : ℂ) * Complex.I))) :
    Integrable (fun t : ℝ ↦ f ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
  let ⟨C, _, hbound⟩ := hf 2
  (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ norm_le_mul_inv_one_add_sq_of_sq_bound hbound hσ t)

/-- Uniform Mellin vertical-line integral bound for a uniformly vertical-strip Schwartz family on
`Re s = σ` (`σ ∈ [a, b]`): `‖∫ F i (σ + it) * x^(-(σ + it)) dt‖ ≤ C * x ^ (-σ)` for all `i ∈ B`
and `x > 0`. -/
theorem IsUniformVerticalStripSchwartzOn.exists_uniform_vertical_mellin_bound {ι : Type*}
    {F : ι → ℂ → ℂ} {B : Set ι} {a b σ : ℝ}
    (hF : IsUniformVerticalStripSchwartzOn F B a b) (hσ : σ ∈ Set.Icc a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ B,
      Continuous (fun t : ℝ ↦ F i ((σ : ℂ) + (t : ℂ) * Complex.I)) →
      ∀ x : ℝ, 0 < x →
        ‖∫ t : ℝ, F i ((σ : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ C * x ^ (-σ) := by
  obtain ⟨M, hM, hbound⟩ := hF 2
  refine ⟨M * Real.pi, mul_nonneg hM Real.pi_pos.le, fun i hi _ x hx ↦ ?_⟩
  calc _ ≤ ∫ t : ℝ, (M * x ^ (-σ)) * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
          (Eventually.of_forall fun t ↦ by
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
              show (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ by simp]
            exact (mul_le_mul_of_nonneg_right
              (norm_le_mul_inv_one_add_sq_of_sq_bound (hbound i hi) hσ t)
              (Real.rpow_nonneg hx.le _)).trans_eq (by ring))
    _ = (M * x ^ (-σ)) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_const_mul _ _
    _ = (M * Real.pi) * x ^ (-σ) := by rw [integral_univ_inv_one_add_sq]; ring

end VerticalStripClasses

/-! ### Part 2: Vertically Periodic Entire Functions and Finite Euler-Factor Products -/

section PeriodicAndEuler

private lemma iteratedDeriv_differentiable_and_periodic {g : ℂ → ℂ} {p : ℂ}
    (hg : Differentiable ℂ g) (hper : ∀ s : ℂ, g (s + p) = g s) (n : ℕ) :
    Differentiable ℂ (iteratedDeriv n g) ∧
      ∀ s : ℂ, iteratedDeriv n g (s + p) = iteratedDeriv n g s := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using ⟨hg, hper⟩
  | succ n ih =>
    refine ⟨by rw [iteratedDeriv_succ]; exact ih.1.deriv, fun s ↦ ?_⟩
    rw [iteratedDeriv_succ, ← deriv_comp_add_const]; congr 1; exact funext ih.2

private lemma periodic_add_int_mul {h : ℂ → ℂ} {p : ℂ} (hper : ∀ s : ℂ, h (s + p) = h s)
    (k : ℤ) (s : ℂ) : h (s + (k : ℂ) * p) = h s := by
  have hstep (z : ℂ) : h (z - p) = h z := by simpa [sub_add_cancel] using (hper (z - p)).symm
  induction k generalizing s with
  | zero => simp
  | succ n ih =>
    rw [show s + (((n : ℤ) + 1 : ℤ) : ℂ) * p = (s + ((n : ℤ) : ℂ) * p) + p by push_cast; ring,
      hper, ih]
  | pred n ih =>
    rw [show s + ((-(n : ℤ) - 1 : ℤ) : ℂ) * p = (s + ((-(n : ℤ) : ℤ) : ℂ) * p) - p by
      push_cast; ring, hstep, ih]

/-- Every vertically periodic entire function has uniformly bounded derivatives of all orders on
every closed vertical strip `a ≤ Re s ≤ b`. -/
theorem isVerticalStripDerivBoundedOn_of_periodic {g : ℂ → ℂ} {T : ℝ} (hT : 0 < T)
    (hg : Differentiable ℂ g) (hper : ∀ s : ℂ, g (s + Complex.I * (T : ℂ)) = g s) (a b : ℝ) :
    IsVerticalStripDerivBoundedOn g a b := fun n ↦ by
  obtain ⟨hd, hp⟩ := iteratedDeriv_differentiable_and_periodic hg hper n
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop :
    Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I)).exists_bound_of_continuousOn
      hd.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s ha hb ↦ ?_⟩
  let k : ℤ := ⌊s.im / T⌋; let w : ℂ := s - (k : ℂ) * (Complex.I * (T : ℂ))
  have hw_re : w.re = s.re := by simp [w]
  have hw_im : w.im = s.im - (k : ℝ) * T := by simp [w]
  have hw_mem : w ∈ (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ''
      (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    ⟨(w.re, w.im), ⟨⟨hw_re ▸ ha, hw_re ▸ hb⟩,
      ⟨by rw [hw_im]; linarith [(le_div_iff₀ hT).mp (Int.floor_le (s.im / T))],
       by rw [hw_im]; linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (s.im / T))]⟩⟩,
      Complex.re_add_im w⟩
  rw [show iteratedDeriv n g s = iteratedDeriv n g w by
    rw [show s = w + (k : ℂ) * (Complex.I * (T : ℂ)) by simp [w]]
    exact periodic_add_int_mul hp k w]
  exact (hC w hw_mem).trans (le_max_left _ _)

@[simp]
theorem isVerticalStripDerivBoundedOn_const (c : ℂ) (a b : ℝ) :
    IsVerticalStripDerivBoundedOn (fun _ ↦ c) a b := fun n ↦ by
  cases n with
  | zero => exact ⟨‖c‖, norm_nonneg c, fun _ _ _ ↦ by simp⟩
  | succ n => refine ⟨0, le_rfl, fun s _ _ ↦ ?_⟩; rw [iteratedDeriv_succ']; simp

/-- Uniform vertical-strip derivative boundedness is closed under multiplication of entire
functions. -/
theorem IsVerticalStripDerivBoundedOn.mul {f g : ℂ → ℂ} {a b : ℝ}
    (hf_diff : Differentiable ℂ f) (hg_diff : Differentiable ℂ g)
    (hf : IsVerticalStripDerivBoundedOn f a b) (hg : IsVerticalStripDerivBoundedOn g a b) :
    IsVerticalStripDerivBoundedOn (fun s ↦ f s * g s) a b := fun n ↦ by
  choose Cf hCf hbf using hf; choose Cg hCg hbg using hg
  refine ⟨∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Cf k * Cg (n - k),
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf k)) (hCg (n - k)),
    fun s ha hb ↦ ?_⟩
  rw [iteratedDeriv_fun_mul ((hf_diff.contDiff (n := (n : WithTop ℕ∞))).contDiffAt)
    ((hg_diff.contDiff (n := (n : WithTop ℕ∞))).contDiffAt)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hbf k s ha hb) (Nat.cast_nonneg _))
    (hbg (n - k) s ha hb) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hCf k))

/-- Every inverse Euler factor `s ↦ 1 - q ^ (-s)` with `q > 1` is vertically periodic and has all
derivatives uniformly bounded on every closed vertical strip. -/
theorem isVerticalStripDerivBoundedOn_one_sub_rpow_neg {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    IsVerticalStripDerivBoundedOn (fun s : ℂ ↦ 1 - (q : ℂ) ^ (-s)) a b := by
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq
  have hlog : 0 < Real.log q := Real.log_pos hq
  let T : ℝ := 2 * Real.pi / Real.log q
  have hqne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hdiff : Differentiable ℂ (fun s : ℂ ↦ 1 - (q : ℂ) ^ (-s)) :=
    (differentiable_id.neg.const_cpow (Or.inl hqne)).const_sub 1
  refine isVerticalStripDerivBoundedOn_of_periodic (div_pos (mul_pos two_pos Real.pi_pos) hlog)
    hdiff (fun s ↦ ?_) a b
  have hper_pow : (q : ℂ) ^ (-(Complex.I * (T : ℂ))) = 1 := by
    rw [Complex.cpow_def_of_ne_zero hqne, ← Complex.ofReal_log hq0.le,
      show (Real.log q : ℂ) * -(Complex.I * (T : ℂ)) = -(2 * (Real.pi : ℂ) * Complex.I) by
        simp only [T]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hlog.ne'],
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [show -(s + Complex.I * (T : ℂ)) = -s + -(Complex.I * (T : ℂ)) by ring,
    Complex.cpow_add _ _ hqne, hper_pow, mul_one]

/-- Every finite product of inverse Euler factors `∏ v ∈ S, (1 - N(v) ^ (-s))` has uniformly
bounded derivatives of all orders on every closed vertical strip. -/
theorem isVerticalStripDerivBoundedOn_prod_eulerInv {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a b : ℝ) :
    IsVerticalStripDerivBoundedOn
      (fun s : ℂ ↦ ∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) a b := by
  classical
  have hdiff_fac (v : HeightOneSpectrum (𝓞 K)) :
      Differentiable ℂ (fun s : ℂ ↦ 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) :=
    (differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr
      (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'))).const_sub 1
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using isVerticalStripDerivBoundedOn_const (1 : ℂ) a b
  | insert v S hv ih =>
    rw [show (fun s : ℂ ↦ ∏ w ∈ insert v S, (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))) =
        (fun s : ℂ ↦ (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) *
          ∏ w ∈ S, (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))) from
      funext fun s ↦ Finset.prod_insert hv]
    have hbd_v : IsVerticalStripDerivBoundedOn
        (fun s : ℂ ↦ 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) a b := by
      simpa only [Complex.ofReal_natCast] using isVerticalStripDerivBoundedOn_one_sub_rpow_neg
        (Nat.one_lt_cast.mpr (HeightOneSpectrum.one_lt_absNorm v)) a b
    exact hbd_v.mul (hdiff_fac v) (Differentiable.fun_finsetProd fun w _ ↦ hdiff_fac w) ih

/-- Uniform derivative boundedness on a vertical strip implies polynomial growth (of degree `0`). -/
theorem IsVerticalStripDerivBoundedOn.polyGrowth {f : ℂ → ℂ} {a b : ℝ}
    (hf : IsVerticalStripDerivBoundedOn f a b) : IsVerticalStripPolyGrowthOn f a b :=
  let ⟨C, hC, hbd⟩ := hf 0
  ⟨0, C, hC, fun s ha hb ↦ by simpa only [pow_zero, mul_one, iteratedDeriv_zero] using hbd s ha hb⟩

end PeriodicAndEuler

/-! ### Part 3: Regularized Dedekind Zeta Function and Strip Polynomial Growth -/

section DedekindZetaRegularized

/-- Entire regularization of `(s - 1) ζ_K(s)` for a number field `K`, defined as
`(s - 1) * dedekindZetaC K s` for `s ≠ 1` and `dedekindZeta_residue K` at `s = 1`. -/
def dedekindZetaRegularized (K : Type*) [Field K] [NumberField K] : ℂ → ℂ :=
  Function.update (fun s ↦ (s - 1) * TauCeti.LFunctions.dedekindZetaC K s) 1
    (NumberField.dedekindZeta_residue K : ℂ)

@[simp]
theorem dedekindZetaRegularized_one (K : Type*) [Field K] [NumberField K] :
    dedekindZetaRegularized K 1 = (NumberField.dedekindZeta_residue K : ℂ) :=
  Function.update_self 1 _ _

/-- Away from `s = 1`, `dedekindZetaRegularized K s = (s - 1) * dedekindZetaC K s`. -/
theorem dedekindZetaRegularized_of_ne_one (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaRegularized K s = (s - 1) * TauCeti.LFunctions.dedekindZetaC K s :=
  Function.update_of_ne hs _ _

/-- The regularized Dedekind zeta function `(s - 1) ζ_K(s)` is entire on `ℂ`. -/
theorem differentiable_dedekindZetaRegularized (K : Type*) [Field K] [NumberField K] :
    Differentiable ℂ (dedekindZetaRegularized K) := fun s ↦ by
  by_cases hs : s = 1
  · subst hs
    obtain ⟨G, hG_diff, hG_eq⟩ := TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K
    let U : Set ℂ := {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hU_conv : Convex ℝ U :=
      (convex_Ioi (1 - 1 / (Module.finrank ℚ K : ℝ))).linear_preimage Complex.reCLM.toLinearMap
    let H : ℂ → ℂ := fun z ↦ (z - 1) * G z + (NumberField.dedekindZeta_residue K : ℂ)
    have hH_diff : DifferentiableOn ℂ H U :=
      ((differentiableOn_id.sub_const 1).mul hG_diff).add_const _
    have hF_mer : MeromorphicOn (fun z ↦ (z - 1) * TauCeti.LFunctions.dedekindZetaC K z) U :=
      ((analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn).mul
        fun z _ ↦ (TauCeti.LFunctions.meromorphicNFOn_dedekindZetaC K).meromorphicOn z (mem_univ z)
    have hFH_nhds1 : (fun z ↦ (z - 1) * TauCeti.LFunctions.dedekindZetaC K z) =ᶠ[𝓝[≠] (1 : ℂ)] H :=
      hF_mer.eventuallyEq_of_isPreconnected (hH_diff.analyticOnNhd hU_open).meromorphicOn
        hU_conv.isPreconnected
        (TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by norm_num))
        (TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by simp)) <|
        (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by norm_num : (1 : ℝ) < (2 : ℂ).re)) fun z hz ↦ by
            have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz
            simp only [H, TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta hz, hG_eq z hz]
            field_simp [hz1]; ring).filter_mono nhdsWithin_le_nhds
    have h1U : (1 : ℂ) ∈ U :=
      TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by simp)
    exact (hH_diff.differentiableAt (hU_open.mem_nhds h1U)).congr_of_eventuallyEq <|
      eventuallyEq_nhds_of_eventuallyEq_nhdsNE (by
        filter_upwards [hFH_nhds1, self_mem_nhdsWithin] with z hzeq hzne
        rw [dedekindZetaRegularized_of_ne_one K hzne]; exact hzeq) (by simp [H])
  · exact ((differentiableAt_id.sub_const 1).mul
      (TauCeti.LFunctions.analyticOnNhd_dedekindZetaC_compl_one s hs).differentiableAt
      ).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hs)
        fun z hz ↦ dedekindZetaRegularized_of_ne_one K hz

open TauCeti.LFunctions in
private lemma rayClassLFunctionData_one_lFunction_eq_dedekindZetaC
    (K : Type*) [Field K] [NumberField K] :
    lFunction (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)) = dedekindZetaC K := by
  let d := rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)
  refine TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane (meromorphicNFOn_lFunction d)
    (meromorphicNFOn_dedekindZetaC K) (σ := 1) fun s hs ↦ ?_
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [HasDirichletAgreement.lFunction_eq_LSeries (rayClassLFunctionData_hasDirichletAgreement _)
      (rayClassLFunctionData_hasMeromorphicContinuation _) hs
      (by simp [Ne.symm hs0, Ne.symm hs1])
      (rayClassLFunctionData_gammaFactor_ne_zero _ (zero_lt_one.trans hs)),
    dedekindZetaC_eq_dedekindZeta hs, rayClassLFunctionData_coeff,
    PrimitiveRayClassCharacter.character_one,
    RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
    TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]

private lemma exists_bound_dedekindZetaC_of_two_le_re (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re → ‖TauCeti.LFunctions.dedekindZetaC K s‖ ≤ C := by
  have hsumm := (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K (s := 2)).mpr (by norm_num)
  refine ⟨∑' n : ℕ, ‖LSeries.term (fun k ↦ (TauCeti.dedekindZetaCoeff K k : ℂ)) 2 n‖,
    tsum_nonneg fun _ ↦ norm_nonneg _, fun s hs ↦ ?_⟩
  have hs1 : 1 < s.re := by linarith
  rw [TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta hs1,
    TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries]
  have hsumm_s := (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr hs1
  refine (norm_tsum_le_tsum_norm hsumm_s.norm).trans
    (hsumm_s.norm.tsum_le_tsum (fun n ↦ ?_) hsumm.norm)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos
      (Nat.pos_of_ne_zero hn), re_ofNat]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)) hs)

private lemma arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ 1 / (1 + x ^ 2)) hpos
      (fun _ _ ↦ Real.continuous_arctan.continuousWithinAt) (fun x _ ↦ Real.hasDerivAt_arctan x)
    rw [Real.arctan_zero, sub_zero, sub_zero] at hc
    exact (div_le_one hpos).mp (by rw [← hc, one_div]; exact inv_le_one_of_one_le₀ (by nlinarith))

private lemma im_mul_arg_ge_pi_div_two_mul_abs_sub_re {z : ℂ} (hre : 0 < z.re) (him : z.im ≠ 0) :
    (Real.pi / 2) * |z.im| - z.re ≤ z.im * z.arg := by
  have harg_lt : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have harg_eq : z.arg = Real.arctan (z.im / z.re) := by
    rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp harg_lt).1 (abs_lt.mp harg_lt).2]
  have hpos_case (y : ℝ) (hy : 0 < y) :
      (Real.pi / 2) * y - z.re ≤ y * Real.arctan (y / z.re) := by
    have hinv : Real.pi / 2 - Real.arctan (y / z.re) = Real.arctan (z.re / y) := by
      rw [← Real.arctan_inv_of_pos (div_pos hy hre), inv_div]
    have hmul := mul_le_mul_of_nonneg_left
      (hinv ▸ arctan_le_self_of_nonneg (div_pos hre hy).le) hy.le
    rw [mul_div_cancel₀ _ hy.ne'] at hmul; linarith
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have h1 := hpos_case (-z.im) (neg_pos.mpr hneg)
    rw [abs_of_neg hneg, harg_eq, show z.im / z.re = -(-z.im / z.re) by ring, Real.arctan_neg]
    linarith
  · rw [abs_of_pos hpos, harg_eq]; exact hpos_case z.im hpos

private lemma norm_Gamma_stirling_le {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ (M : ℝ) → 1 ≤ |z.im| →
      ‖Complex.Gamma z‖ ≤ C * (1 + |z.im|) ^ M * Real.exp (-(Real.pi / 2) * |z.im|) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  refine ⟨Real.exp ((M : ℝ) * Real.log (M : ℝ) + Real.log (2 * Real.pi) / 2 + 2),
    Real.exp_pos _, fun z hre1 hreM him1 ↦ ?_⟩
  have hre0 : 0 < z.re := by linarith
  have him0 : z.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at him1; linarith
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hre0; exact lt_irrefl 0 hre0
  have hznorm1 : 1 ≤ ‖z‖ := hre1.trans (Complex.re_le_norm z)
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := z) (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)
    (by rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
        exact Complex.abs_arg_le_pi_div_two_iff.mpr hre0.le) hz0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have hnorm_le : ‖z‖ ≤ (M : ℝ) * (1 + |z.im|) := by
    have htri := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hre0] at htri; nlinarith [abs_nonneg z.im]
  have hlog_norm_le : Real.log ‖z‖ ≤ Real.log (M : ℝ) + Real.log (1 + |z.im|) :=
    (Real.log_le_log (by linarith) hnorm_le).trans_eq (Real.log_mul (by linarith) (by positivity))
  have h1 := mul_le_mul_of_nonneg_right (show z.re - 1 / 2 ≤ (M : ℝ) by linarith)
    (Real.log_nonneg hznorm1)
  have h2 := mul_le_mul_of_nonneg_left hlog_norm_le (show (0 : ℝ) ≤ (M : ℝ) by linarith)
  have hterm2 := im_mul_arg_ge_pi_div_two_mul_abs_sub_re hre0 him0
  have hterm3 : 2 / ‖z‖ ≤ 2 := div_le_self (by norm_num) hznorm1
  rw [← Real.exp_log (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hre0)),
    show (1 + |z.im|) ^ M = Real.exp ((M : ℝ) * Real.log (1 + |z.im|)) by
      rw [← Real.log_pow, Real.exp_log (by positivity)],
    ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hst).2])

private lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
  have h1 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simpa using le_abs_self w.im)
  have h2 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simpa using neg_le_abs w.im)
  linarith [norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))]

private lemma inv_Gamma_eq_mul_sin_div_pi {w : ℂ} (him : w.im ≠ 0) :
    (Complex.Gamma w)⁻¹ = Complex.Gamma (1 - w) * Complex.sin (Real.pi * w) / Real.pi := by
  have hsin_ne : Complex.sin (Real.pi * w) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    have him' := congrArg Complex.im hk
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, intCast_re, intCast_im,
      mul_zero] at him'
    exact him (by nlinarith [Real.pi_pos])
  refine inv_eq_of_mul_eq_one_right ?_
  calc Complex.Gamma w * (Complex.Gamma (1 - w) * Complex.sin (Real.pi * w) / Real.pi)
      = (Complex.Gamma w * Complex.Gamma (1 - w)) * Complex.sin (Real.pi * w) / Real.pi := by ring
    _ = (Real.pi / Complex.sin (Real.pi * w)) * Complex.sin (Real.pi * w) / Real.pi := by
        rw [Complex.Gamma_mul_Gamma_one_sub]
    _ = 1 := by field_simp [hsin_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma norm_Gamma_mul_inv_Gamma_le {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ z w : ℂ, 1 ≤ z.re → z.re ≤ (M : ℝ) → 1 ≤ (1 - w).re →
      (1 - w).re ≤ (M : ℝ) → |z.im| = |w.im| → 1 ≤ |w.im| →
      ‖Complex.Gamma z‖ * ‖(Complex.Gamma w)⁻¹‖ ≤ C * (1 + |w.im|) ^ (2 * M) := by
  obtain ⟨Cg, hCg, hst⟩ := norm_Gamma_stirling_le hM
  refine ⟨Cg ^ 2 / Real.pi, by positivity, fun z w hz1 hzM hw1 hwM him_eq hw_im ↦ ?_⟩
  have him0 : w.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at hw_im; linarith
  have hz_bd : ‖Complex.Gamma z‖ ≤ Cg * (1 + |w.im|) ^ M * Real.exp (-(Real.pi / 2) * |w.im|) := by
    simpa only [him_eq] using hst z hz1 hzM (him_eq ▸ hw_im)
  have hw_bd : ‖Complex.Gamma (1 - w)‖ ≤
      Cg * (1 + |w.im|) ^ M * Real.exp (-(Real.pi / 2) * |w.im|) := by
    have h := hst (1 - w) hw1 hwM (by simpa using hw_im); simpa using h
  have hsin : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ≤ Real.exp (Real.pi * |w.im|) := by
    simpa [abs_mul, abs_of_pos Real.pi_pos] using norm_sin_le_exp_abs_im ((Real.pi : ℂ) * w)
  have hinv_bd : ‖(Complex.Gamma w)⁻¹‖ ≤ Cg * (1 + |w.im|) ^ M *
      Real.exp (-(Real.pi / 2) * |w.im|) * Real.exp (Real.pi * |w.im|) / Real.pi := by
    rw [inv_Gamma_eq_mul_sin_div_pi him0, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact div_le_div_of_nonneg_right (mul_le_mul hw_bd hsin (norm_nonneg _) (by positivity))
      Real.pi_pos.le
  have hexp : Real.exp (-(Real.pi / 2) * |w.im|) *
      (Real.exp (-(Real.pi / 2) * |w.im|) * Real.exp (Real.pi * |w.im|)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  exact (mul_le_mul hz_bd hinv_bd (norm_nonneg _) (by positivity)).trans_eq <| by
    rw [← mul_one ((Cg ^ 2 / Real.pi) * (1 + |w.im|) ^ (2 * M)), ← hexp, two_mul, pow_add]; ring

private lemma norm_Gammaℂ_ratio_le {A : ℝ} (hA : A ≤ -1) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ s : ℂ, s.re = A → 2 ≤ |s.im| →
      ‖Complex.Gammaℂ (conj (1 - s))‖ * ‖(Complex.Gammaℂ s)⁻¹‖ ≤ C * (1 + |s.im|) ^ k := by
  let M : ℕ := ⌈1 - A⌉₊ + 1
  have hMge : 1 - A ≤ (M : ℝ) := by have := Nat.le_ceil (1 - A); push_cast [M]; linarith
  obtain ⟨C₀, hC₀, hΓ⟩ := norm_Gamma_mul_inv_Gamma_le (M := M) (by omega)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨2 * M, (2 * Real.pi) ^ (2 * A - 1 : ℝ) * C₀, by positivity, fun s hs him ↦ ?_⟩
  have h2piC : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have h1 : ‖Complex.Gammaℂ (conj (1 - s))‖ =
      2 * (2 * Real.pi) ^ (-(1 - A)) * ‖Complex.Gamma (conj (1 - s))‖ := by
    rw [Complex.Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two, h2piC,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi]; simp [hs]
  have h2 : ‖(Complex.Gammaℂ s)⁻¹‖ = 2⁻¹ * (2 * Real.pi) ^ A * ‖(Complex.Gamma s)⁻¹‖ := by
    rw [Complex.Gammaℂ_def, mul_inv, mul_inv, norm_mul, norm_mul, norm_inv, Complex.norm_two,
      ← Complex.cpow_neg, neg_neg, h2piC, Complex.norm_cpow_eq_rpow_re_of_pos h2pi]; simp [hs]
  have hpow : (2 * Real.pi) ^ (-(1 - A)) * (2 * Real.pi) ^ A = (2 * Real.pi) ^ (2 * A - 1) := by
    rw [← Real.rpow_add h2pi]; congr 1; ring
  rw [h1, h2]
  calc _ = (2 * Real.pi) ^ (2 * A - 1) *
            (‖Complex.Gamma (conj (1 - s))‖ * ‖(Complex.Gamma s)⁻¹‖) := by rw [← hpow]; ring
    _ ≤ ((2 * Real.pi) ^ (2 * A - 1) * C₀) * (1 + |s.im|) ^ (2 * M) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hΓ (conj (1 - s)) s (by simp [hs]; linarith) (by simp [hs]; linarith)
            (by simp [hs]; linarith) (by simp [hs]; linarith) (by simp) (by linarith))
          (by positivity)

private lemma norm_Gammaℝ_ratio_le {A : ℝ} (hA : A ≤ -1) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ s : ℂ, s.re = A → 2 ≤ |s.im| →
      ‖Complex.Gammaℝ (conj (1 - s))‖ * ‖(Complex.Gammaℝ s)⁻¹‖ ≤ C * (1 + |s.im|) ^ k := by
  let M : ℕ := ⌈1 - A / 2⌉₊ + 1
  have hMge : 1 - A / 2 ≤ (M : ℝ) := by have := Nat.le_ceil (1 - A / 2); push_cast [M]; linarith
  obtain ⟨C₀, hC₀, hΓ⟩ := norm_Gamma_mul_inv_Gamma_le (M := M) (by omega)
  refine ⟨2 * M, Real.pi ^ (A - 1 / 2 : ℝ) * C₀, by positivity, fun s hs him ↦ ?_⟩
  have h1 : ‖Complex.Gammaℝ (conj (1 - s))‖ =
      Real.pi ^ (-(1 - A) / 2) * ‖Complex.Gamma (conj (1 - s) / 2)‖ := by
    rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]; simp [hs]
  have h2 : ‖(Complex.Gammaℝ s)⁻¹‖ = Real.pi ^ (A / 2) * ‖(Complex.Gamma (s / 2))⁻¹‖ := by
    rw [Complex.Gammaℝ_def, mul_inv, norm_mul, ← Complex.cpow_neg, neg_div, neg_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]; simp [hs]
  have hpow : Real.pi ^ (-(1 - A) / 2) * Real.pi ^ (A / 2) = Real.pi ^ (A - 1 / 2) := by
    rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
  have hbd := hΓ (conj (1 - s) / 2) (s / 2) (by simp [hs]; linarith) (by simp [hs]; linarith)
    (by simp [hs]; linarith) (by simp [hs]; linarith) (by simp [abs_div])
    (by simp only [div_ofNat_im, abs_div, Nat.abs_ofNat]; linarith)
  have hhalf : 1 + |(s / 2).im| ≤ 1 + |s.im| := by
    simp only [div_ofNat_im, abs_div, Nat.abs_ofNat]; linarith [abs_nonneg s.im]
  rw [h1, h2]
  calc _ = Real.pi ^ (A - 1 / 2) *
            (‖Complex.Gamma (conj (1 - s) / 2)‖ * ‖(Complex.Gamma (s / 2))⁻¹‖) := by
        rw [← hpow]; ring
    _ ≤ Real.pi ^ (A - 1 / 2) * (C₀ * (1 + |(s / 2).im|) ^ (2 * M)) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ ≤ (Real.pi ^ (A - 1 / 2) * C₀) * (1 + |s.im|) ^ (2 * M) := by rw [mul_assoc]; gcongr

private lemma isFiniteOrder_pow {f : ℂ → ℂ} (hf : TauCeti.IsFiniteOrder f) (n : ℕ) :
    TauCeti.IsFiniteOrder (fun s ↦ f s ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using TauCeti.isFiniteOrder_const (1 : ℂ)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private lemma isFiniteOrder_dedekindZetaRegularized (K : Type*) [Field K] [NumberField K] :
    TauCeti.IsFiniteOrder (dedekindZetaRegularized K) := by
  let d := TauCeti.LFunctions.rayClassLFunctionData
    (1 : TauCeti.LFunctions.PrimitiveRayClassCharacter K)
  have hM := TauCeti.LFunctions.rayClassLFunctionData_hasMeromorphicContinuation
    (1 : TauCeti.LFunctions.PrimitiveRayClassCharacter K)
  have hlFun := rayClassLFunctionData_one_lFunction_eq_dedekindZetaC K
  have hpol (z : ℂ) : d.polarPolynomial.eval z = z * (z - 1) := by
    rw [TauCeti.LFunctions.AnalyticLFunctionData.polarPolynomial_eval]
    have hsupp : d.polarOrder.support = {0, 1} := by
      ext p; simp only [d, TauCeti.LFunctions.rayClassLFunctionData_polarOrder, ↓reduceIte,
        Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hp0 : p = 0
      · subst hp0; simp
      · by_cases hp1 : p = 1
        · subst hp1; simp
        · simp [Ne.symm hp0, Ne.symm hp1, hp0, hp1]
    rw [hsupp, Finset.prod_pair (by norm_num : (0 : ℂ) ≠ 1)]; simp [d]
  let F : ℂ → ℂ := fun z ↦
    ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.entireCompletion z
  have hNpos : (0 : ℝ) < (d.conductor : ℕ) := Nat.cast_pos.mpr d.conductor.pos
  have hF_cont : Continuous F :=
    (((continuous_id.neg.div_const 2).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hNpos.ne'))).mul
      d.differentiable_invGammaFactor.continuous).mul hM.differentiable_entireCompletion.continuous
  have hL_cont : Continuous (fun z : ℂ ↦ z * dedekindZetaRegularized K z) :=
    continuous_id.mul (differentiable_dedekindZetaRegularized K).continuous
  have hEq : (fun z : ℂ ↦ z * dedekindZetaRegularized K z) = F := funext fun z ↦ by
    have hne (c : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ≠ c := by
      by_cases h : z = c
      · subst h; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isClosed_singleton.isOpen_compl.mem_nhds h)
    have hmem : (fun w ↦ w * dedekindZetaRegularized K w) =ᶠ[𝓝[≠] z] F := by
      filter_upwards [(hne 0).and (hne 1)] with w ⟨hw0, hw1⟩
      have hpz : d.polarOrder w = 0 := by simp [d, Ne.symm hw0, Ne.symm hw1]
      rw [dedekindZetaRegularized_of_ne_one K hw1, ← hlFun,
        HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM hpz]
      simp only [F]; rw [hM.entireCompletion_eq hpz, hpol]; ring
    exact tendsto_nhds_unique (hL_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hmem.symm)
  have hFO_powN : TauCeti.IsFiniteOrder (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2)) := by
    rw [show (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2)) =
        fun z : ℂ ↦ Complex.exp ((-(Complex.log ((d.conductor : ℕ) : ℂ)) / 2) * z + 0) from
      funext fun z ↦ by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr d.conductor.ne_zero)]; congr 1; ring]
    exact TauCeti.isFiniteOrder_cexp.comp_mul_add _ 0
  have hFO_invGamma : TauCeti.IsFiniteOrder d.invGammaFactor := by
    have hS : (1 : TauCeti.LFunctions.PrimitiveRayClassCharacter K).conductor.infinitePart = ∅ := by
      simp [TauCeti.LFunctions.PrimitiveRayClassCharacter.conductor_one]
    rw [show d.invGammaFactor = fun z : ℂ ↦
        (Complex.Gammaℝ z)⁻¹ ^ nrRealPlaces K * (Complex.Gammaℂ z)⁻¹ ^ nrComplexPlaces K from
      funext fun z ↦ by
        rw [d.invGammaFactor_def, TauCeti.LFunctions.rayClassLFunctionData_gammaFactor, hS]
        simp [inv_pow, mul_comm]]
    exact (isFiniteOrder_pow (TauCeti.orderLE_one_of_norm_le_exp_mul_log
        Complex.norm_inv_Gammaℝ_le_exp_mul_log).isFiniteOrder _).mul
      (isFiniteOrder_pow (TauCeti.orderLE_one_of_norm_le_exp_mul_log
        Complex.norm_inv_Gammaℂ_le_exp_mul_log).isFiniteOrder _)
  rw [← TauCeti.isFiniteOrder_polynomial_mul_iff (Polynomial.X_ne_zero (R := ℂ))]
  simpa only [Polynomial.eval_X, hEq] using
    (hFO_powN.mul hFO_invGamma).mul (TauCeti.LFunctions.rayClassLFunctionData_isFiniteOrder _)

private lemma norm_sub_one_le_of_re_eq {w : ℂ} {σ : ℝ} (hw : w.re = σ) :
    ‖w - 1‖ ≤ (|σ - 1| + 1) * (1 + |w.im|) := by
  have htri := Complex.norm_le_abs_re_add_abs_im (w - 1)
  simp only [sub_re, one_re, sub_im, one_im, sub_zero, hw] at htri
  nlinarith [abs_nonneg (σ - 1), abs_nonneg w.im]

private lemma left_edge_poly_bound_dedekindZetaRegularized (K : Type*) [Field K] [NumberField K]
    {A : ℝ} (hA : A ≤ -1) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : ℂ, w.re = A →
      ‖dedekindZetaRegularized K w‖ ≤ C * (1 + |w.im|) ^ k := by
  let d := TauCeti.LFunctions.rayClassLFunctionData
    (1 : TauCeti.LFunctions.PrimitiveRayClassCharacter K)
  have hM := TauCeti.LFunctions.rayClassLFunctionData_hasMeromorphicContinuation
    (1 : TauCeti.LFunctions.PrimitiveRayClassCharacter K)
  have hFE := TauCeti.LFunctions.rayClassLFunctionData_hasFunctionalEquation
    (1 : TauCeti.LFunctions.PrimitiveRayClassCharacter K)
  have hlFun := rayClassLFunctionData_one_lFunction_eq_dedekindZetaC K
  obtain ⟨CR, hCR, hboundR⟩ := exists_bound_dedekindZetaC_of_two_le_re K
  obtain ⟨kR, CγR, hCγR, hγR⟩ := norm_Gammaℝ_ratio_le hA
  obtain ⟨kC, CγC, hCγC, hγC⟩ := norm_Gammaℂ_ratio_le hA
  obtain ⟨Mseg, hMseg⟩ := (isCompact_Icc.image (by fun_prop :
    Continuous fun t : ℝ ↦ (A : ℂ) + (t : ℂ) * Complex.I)).exists_bound_of_continuousOn
    (differentiable_dedekindZetaRegularized K).continuous.continuousOn
  have hNpos : (0 : ℝ) < (d.conductor : ℕ) := Nat.cast_pos.mpr d.conductor.pos
  let ktot : ℕ := kR * nrRealPlaces K + kC * nrComplexPlaces K + 1
  let Ctail : ℝ := (|A - 1| + 1) * ((d.conductor : ℕ) : ℝ) ^ (1 / 2 - A) *
      CγR ^ nrRealPlaces K * CγC ^ nrComplexPlaces K * CR
  refine ⟨ktot, max Mseg Ctail, le_trans (by positivity) (le_max_right _ _), fun w hw ↦ ?_⟩
  by_cases him : |w.im| ≤ 2
  · exact ((hMseg w ⟨w.im, abs_le.mp him, by rw [← hw]; exact Complex.re_add_im w⟩).trans
      (le_max_left _ _)).trans <| le_mul_of_one_le_right
      (le_trans (by positivity) (le_max_right _ _)) (one_le_pow₀ (by linarith [abs_nonneg w.im]))
  · push Not at him
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw; linarith
    have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_re] at hw; linarith
    have hγ_dual : d.dual.gammaFactor (1 - w) ≠ 0 := by
      rw [d.gammaFactor_dual, ne_eq, map_eq_zero]
      exact TauCeti.LFunctions.rayClassLFunctionData_gammaFactor_ne_zero _ (by simp [hw]; linarith)
    rw [dedekindZetaRegularized_of_ne_one K hw1, ← hlFun,
      HasFunctionalEquation.lFunction_eq_mul_dual_lFunction_one_sub hFE hM
        (by simp [Ne.symm hw0, Ne.symm hw1]) hγ_dual,
      norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hFE.norm_rootNumber, one_mul]
    have hpowN : ‖((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - w)‖ =
        ((d.conductor : ℕ) : ℝ) ^ (1 / 2 - A) := by
      rw [show ((d.conductor : ℕ) : ℂ) = (((d.conductor : ℕ) : ℝ) : ℂ) from rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hNpos]; simp [hw]
    have hdual_L : ‖lFunction d.dual (1 - w)‖ ≤ CR := by
      rw [dual_lFunction d, Complex.norm_conj, hlFun]; exact hboundR _ (by simp [hw]; linarith)
    have hS : (1 : TauCeti.LFunctions.PrimitiveRayClassCharacter K).conductor.infinitePart = ∅ := by
      simp [TauCeti.LFunctions.PrimitiveRayClassCharacter.conductor_one]
    have hγ_prod : ‖d.invGammaFactor w‖ * ‖d.dual.gammaFactor (1 - w)‖ ≤
        CγR ^ nrRealPlaces K * CγC ^ nrComplexPlaces K *
          (1 + |w.im|) ^ (kR * nrRealPlaces K + kC * nrComplexPlaces K) := by
      rw [d.invGammaFactor_def, d.gammaFactor_dual, Complex.norm_conj,
        TauCeti.LFunctions.rayClassLFunctionData_gammaFactor,
        TauCeti.LFunctions.rayClassLFunctionData_gammaFactor, hS]
      simp only [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one, mul_inv, norm_mul, norm_inv,
        norm_pow]
      rw [show (‖Complex.Gammaℝ w‖ ^ nrRealPlaces K)⁻¹ *
            (‖Complex.Gammaℂ w‖ ^ nrComplexPlaces K)⁻¹ *
            (‖Complex.Gammaℝ (conj (1 - w))‖ ^ nrRealPlaces K *
              ‖Complex.Gammaℂ (conj (1 - w))‖ ^ nrComplexPlaces K) =
          (‖Complex.Gammaℝ (conj (1 - w))‖ * ‖(Complex.Gammaℝ w)⁻¹‖) ^ nrRealPlaces K *
            (‖Complex.Gammaℂ (conj (1 - w))‖ * ‖(Complex.Gammaℂ w)⁻¹‖) ^ nrComplexPlaces K by
        rw [norm_inv, norm_inv, mul_pow, mul_pow, inv_pow, inv_pow]; ring]
      exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (hγR w hw him.le) _)
        (pow_le_pow_left₀ (by positivity) (hγC w hw him.le) _) (by positivity)
        (by positivity)).trans_eq (by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring)
    have hw_sub := norm_sub_one_le_of_re_eq hw
    rw [hpowN]
    calc _ = ‖w - 1‖ * ((d.conductor : ℕ) : ℝ) ^ (1 / 2 - A) *
            (‖d.invGammaFactor w‖ * ‖d.dual.gammaFactor (1 - w)‖) *
            ‖lFunction d.dual (1 - w)‖ := by ring
      _ ≤ ((|A - 1| + 1) * (1 + |w.im|)) * ((d.conductor : ℕ) : ℝ) ^ (1 / 2 - A) *
            (CγR ^ nrRealPlaces K * CγC ^ nrComplexPlaces K *
              (1 + |w.im|) ^ (kR * nrRealPlaces K + kC * nrComplexPlaces K)) * CR := by gcongr
      _ = Ctail * (1 + |w.im|) ^ ktot := by simp only [Ctail, ktot, pow_succ]; ring
      _ ≤ max Mseg Ctail * (1 + |w.im|) ^ ktot := by gcongr; exact le_max_right _ _

/-- The entire regularized Dedekind zeta function `(s - 1) ζ_K(s)` has polynomial growth in
vertical height on every closed vertical strip `a ≤ Re s ≤ b`. -/
theorem isVerticalStripPolyGrowthOn_dedekindZetaRegularized (K : Type*) [Field K] [NumberField K]
    (a b : ℝ) : IsVerticalStripPolyGrowthOn (dedekindZetaRegularized K) a b := by
  let A : ℝ := min a (-1); let B : ℝ := max b 2
  have hA : A ≤ -1 := min_le_right a (-1); have hB : 2 ≤ B := le_max_right b 2
  have hAB : A < B := by linarith
  suffices hAB_poly : IsVerticalStripPolyGrowthOn (dedekindZetaRegularized K) A B from
    hAB_poly.mono (min_le_left a (-1)) (le_max_left b 2)
  obtain ⟨kL, CL, hCL, hleft⟩ := left_edge_poly_bound_dedekindZetaRegularized K hA
  obtain ⟨CR0, hCR0, hright0⟩ := exists_bound_dedekindZetaC_of_two_le_re K
  let CR : ℝ := (|B - 1| + 1) * CR0
  have hright (w : ℂ) (hw : w.re = B) : ‖dedekindZetaRegularized K w‖ ≤ CR * (1 + |w.im|) := by
    rw [dedekindZetaRegularized_of_ne_one K (fun h ↦ by rw [h, one_re] at hw; linarith), norm_mul]
    exact (mul_le_mul (norm_sub_one_le_of_re_eq hw) (hright0 w (by linarith))
      (norm_nonneg _) (by positivity)).trans_eq (by simp only [CR]; ring)
  let M : ℕ := max kL 1
  let g : ℂ → ℂ := fun s ↦ dedekindZetaRegularized K s / (s - ((A - 1 : ℝ) : ℂ)) ^ M
  have hshift_ge (s : ℂ) (hs : A ≤ s.re) : 1 ≤ ‖s - ((A - 1 : ℝ) : ℂ)‖ :=
    (show (1 : ℝ) ≤ (s - ((A - 1 : ℝ) : ℂ)).re by simp; linarith).trans (Complex.re_le_norm _)
  have hhd : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo A B) := by
    have hdiff : DifferentiableOn ℂ g (Complex.re ⁻¹' Icc A B) := fun s hs ↦
      (((differentiable_dedekindZetaRegularized K) s).div ((differentiableAt_id.sub_const _).pow M)
        (pow_ne_zero M (norm_pos_iff.mp
          (lt_of_lt_of_le zero_lt_one (hshift_ge s hs.1))))).differentiableWithinAt
    exact ⟨hdiff.mono (preimage_mono Ioo_subset_Icc_self),
      hdiff.continuousOn.mono ((isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
        (preimage_mono Ioo_subset_Icc_self))⟩
  obtain ⟨α, hα⟩ := TauCeti.isFiniteOrder_def.mp (isFiniteOrder_dedekindZetaRegularized K)
  have hgrowth : ∃ E₀ B₀ : ℝ, g =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo A B)]
      (fun w ↦ Real.exp (B₀ * ‖w‖ ^ E₀)) := by
    have h1 : g =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo A B)]
        dedekindZetaRegularized K :=
      Asymptotics.IsBigO.of_bound 1 <| by
        rw [Filter.eventually_inf_principal]
        refine Filter.Eventually.of_forall fun w hw ↦ ?_
        rw [one_mul]; change ‖dedekindZetaRegularized K w / (w - ((A - 1 : ℝ) : ℂ)) ^ M‖ ≤ _
        rw [norm_div]
        exact div_le_self (norm_nonneg _)
          (by rw [norm_pow]; exact one_le_pow₀ (hshift_ge w hw.1.le))
    exact ⟨α + 1, 1, h1.trans (by
      simpa only [one_mul] using (hα.isBigO (by linarith : α < α + 1)).mono inf_le_left)⟩
  let Bedge : ℝ := max CL CR * 2 ^ M
  have hmax_nn : 0 ≤ max CL CR := le_trans hCL (le_max_left _ _)
  have hedge_bound (w : ℂ) (hw : A ≤ w.re) (hbound : ‖dedekindZetaRegularized K w‖ ≤
      max CL CR * (1 + |w.im|) ^ M) : ‖g w‖ ≤ Bedge := by
    have hshift_im : 1 + |w.im| ≤ 2 * ‖w - ((A - 1 : ℝ) : ℂ)‖ := by
      have h1 := hshift_ge w hw
      have h2 : |w.im| ≤ ‖w - ((A - 1 : ℝ) : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (w - ((A - 1 : ℝ) : ℂ))
      linarith
    change ‖dedekindZetaRegularized K w / (w - ((A - 1 : ℝ) : ℂ)) ^ M‖ ≤ Bedge
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one (hshift_ge w hw)) M)]
    exact (hbound.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hshift_im M) hmax_nn)).trans_eq (by
      simp only [Bedge, mul_pow]; ring)
  have hBedge_nn : 0 ≤ Bedge := by positivity
  refine ⟨M, Bedge * (B - A + 1) ^ M, by positivity, fun s hsA hsB ↦ ?_⟩
  have hgb := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow hAB hhd hgrowth
    (fun w hw ↦ hedge_bound w hw.ge <| (hleft w hw).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (le_max_left _ _))
      (by positivity) hmax_nn))
    (fun w hw ↦ hedge_bound w (hw ▸ hAB.le) <| (hright w hw).trans (mul_le_mul (le_max_right _ _)
      (by simpa only [pow_one] using
        pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (le_max_right kL 1))
      (by positivity) hmax_nn))
    ⟨hsA, hsB⟩
  change ‖dedekindZetaRegularized K s / (s - ((A - 1 : ℝ) : ℂ)) ^ M‖ ≤ Bedge at hgb
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one (hshift_ge s hsA)) M)]
    at hgb
  have hnorm_s : ‖s - ((A - 1 : ℝ) : ℂ)‖ ≤ (B - A + 1) * (1 + |s.im|) := by
    have htri := Complex.norm_le_abs_re_add_abs_im (s - ((A - 1 : ℝ) : ℂ))
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at htri
    rw [abs_of_nonneg (by linarith)] at htri; nlinarith [abs_nonneg s.im]
  exact (hgb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_s M)
    hBedge_nn)).trans_eq (by rw [mul_pow]; ring)

end DedekindZetaRegularized

/-! ### Part 4: Mellin Transform of Schwartz Functions and Uniform Rapid Decay -/

section MellinSchwartz

private lemma schwartz_isBigO_zero (f : SchwartzMap ℝ ℂ) :
    (f : ℝ → ℂ) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) :=
  Asymptotics.IsBigO.of_bound (SchwartzMap.seminorm ℝ 0 0 f) <|
    Filter.eventually_of_mem self_mem_nhdsWithin fun t _ ↦ by
      simpa using SchwartzMap.norm_le_seminorm ℝ f t

private lemma schwartz_isBigO_atTop (f : SchwartzMap ℝ ℂ) (N : ℕ) :
    (f : ℝ → ℂ) =O[atTop] (fun t : ℝ ↦ t ^ (-(N : ℝ))) :=
  Asymptotics.IsBigO.of_bound (SchwartzMap.seminorm ℝ N 0 f) <|
    Filter.eventually_of_mem (eventually_ge_atTop (1 : ℝ)) fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_neg ht0.le, Real.rpow_natCast,
        ← div_eq_mul_inv, le_div_iff₀ (pow_pos ht0 N), mul_comm]
      have hsem := SchwartzMap.norm_pow_mul_le_seminorm ℝ f N t
      rwa [Real.norm_of_nonneg ht0.le] at hsem

private lemma mellinConvergent_schwartz (f : SchwartzMap ℝ ℂ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent f s :=
  mellinConvergent_of_isBigO_rpow (f.continuous.locallyIntegrable.locallyIntegrableOn _)
    (schwartz_isBigO_atTop f (⌈s.re⌉₊ + 1)) (by push_cast; linarith [Nat.le_ceil s.re])
    (schwartz_isBigO_zero f) hs

/-- The Mellin transform of a Schwartz function `f : SchwartzMap ℝ ℂ` is holomorphic on the right
half-plane `Re s > 0`. -/
theorem differentiableOn_mellin_schwartz (f : SchwartzMap ℝ ℂ) :
    DifferentiableOn ℂ (mellin f) {s : ℂ | 0 < s.re} := fun s hs ↦
  (mellin_differentiableAt_of_isBigO_rpow (f.continuous.locallyIntegrable.locallyIntegrableOn _)
    (schwartz_isBigO_atTop f (⌈s.re⌉₊ + 1)) (by push_cast; linarith [Nat.le_ceil s.re])
    (schwartz_isBigO_zero f) hs).differentiableWithinAt

/-- Integration by parts for the Mellin transform of a Schwartz function on `Re s > 0`:
`mellin f s = -(s⁻¹) * mellin (SchwartzMap.derivCLM ℝ ℂ f) (s + 1)`. -/
theorem mellin_schwartz_eq_neg_inv_mul_mellin_deriv (f : SchwartzMap ℝ ℂ) {s : ℂ} (hs : 0 < s.re) :
    mellin f s = -(s⁻¹) * mellin (SchwartzMap.derivCLM ℝ ℂ f) (s + 1) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  let u : ℝ → ℂ := fun t ↦ (t : ℂ) ^ s / s
  let u' : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1)
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := fun t ht ↦ by
    have hc := (hasDerivAt_id (t : ℂ)).cpow_const (c := s) (Or.inl (by simpa using ht))
    simpa [u, u', mul_div_cancel_left₀ _ hs0] using hc.comp_ofReal.div_const s
  have huv' : IntegrableOn (u * (deriv f)) (Ioi 0) := by
    rw [show (u * deriv f) = fun t : ℝ ↦ s⁻¹ * ((t : ℂ) ^ ((s + 1) - 1) •
        (SchwartzMap.derivCLM ℝ ℂ f) t) from funext fun t ↦ by
      simp only [Pi.mul_apply, u, SchwartzMap.derivCLM_apply, smul_eq_mul, add_sub_cancel_right,
        div_eq_mul_inv]; ring]
    exact (mellinConvergent_schwartz (SchwartzMap.derivCLM ℝ ℂ f) (by simp; linarith)).const_mul s⁻¹
  have hzero : Tendsto (u * (f : ℝ → ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hcpow0 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ s) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal : Tendsto (fun t : ℝ ↦ t ^ s.re) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hs.ne'] using
          ((Real.continuousAt_rpow_const 0 s.re (Or.inr hs.le)).tendsto).mono_left
            nhdsWithin_le_nhds
      exact hreal.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht
                             exact (Complex.norm_cpow_eq_rpow_re_of_pos ht s).symm)
    simpa [u, Pi.mul_def] using
      ((hcpow0.div_const s).mul (f.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have hinfty : Tendsto (u * (f : ℝ → ℂ)) atTop (𝓝 0) := by
    let k : ℕ := ⌈s.re⌉₊ + 1
    have hsk : s.re + 1 ≤ (k : ℝ) := by push_cast [k]; linarith [Nat.le_ceil s.re]
    refine squeeze_zero_norm' ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (‖s‖⁻¹ * SchwartzMap.seminorm ℝ k 0 f))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    simp only [Pi.mul_apply, u, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hsem := SchwartzMap.norm_pow_mul_le_seminorm ℝ f k t
    rw [Real.norm_of_nonneg ht0.le] at hsem
    have htk : t ^ ((k : ℝ) - 1) * ‖f t‖ = (t ^ k * ‖f t‖) * t⁻¹ := by
      rw [Real.rpow_sub ht0, Real.rpow_natCast, Real.rpow_one, div_eq_mul_inv]; ring
    calc t ^ s.re / ‖s‖ * ‖f t‖ = ‖s‖⁻¹ * (t ^ s.re * ‖f t‖) := by ring
      _ ≤ ‖s‖⁻¹ * (t ^ ((k : ℝ) - 1) * ‖f t‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (norm_nonneg _)) (by positivity)
      _ = ‖s‖⁻¹ * ((t ^ k * ‖f t‖) * t⁻¹) := by rw [htk]
      _ ≤ ‖s‖⁻¹ * (SchwartzMap.seminorm ℝ k 0 f * t⁻¹) := by gcongr
      _ = ‖s‖⁻¹ * SchwartzMap.seminorm ℝ k 0 f * t⁻¹ := by ring
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu (fun t _ ↦ f.hasDerivAt t)
    huv' (by simpa [u', MellinConvergent, Pi.mul_def, smul_eq_mul] using
      mellinConvergent_schwartz f hs) hzero hinfty
  simp only [sub_self, zero_sub] at hibp
  have hlhs : ∫ t : ℝ in Ioi 0, u t * deriv f t =
      s⁻¹ * mellin (SchwartzMap.derivCLM ℝ ℂ f) (s + 1) := by
    rw [mellin, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [u, SchwartzMap.derivCLM_apply, smul_eq_mul, add_sub_cancel_right, div_eq_mul_inv]
    ring
  rw [hlhs, show ∫ t : ℝ in Ioi 0, u' t * f t = mellin f s by simp only [u', mellin, smul_eq_mul]]
    at hibp
  linear_combination hibp

private lemma seminorm_derivCLM_iterate_le (f : SchwartzMap ℝ ℂ) (k l m : ℕ) :
    SchwartzMap.seminorm ℝ k l ((SchwartzMap.derivCLM ℝ ℂ)^[m] f) ≤
      SchwartzMap.seminorm ℝ k (l + m) f := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hstep : SchwartzMap.seminorm ℝ k l
          (SchwartzMap.derivCLM ℝ ℂ ((SchwartzMap.derivCLM ℝ ℂ)^[m] f)) ≤
        SchwartzMap.seminorm ℝ k (l + 1) ((SchwartzMap.derivCLM ℝ ℂ)^[m] f) :=
      SchwartzMap.seminorm_le_bound' ℝ k l _ (apply_nonneg _ _) fun x ↦ by
        rw [show iteratedDeriv l
              (SchwartzMap.derivCLM ℝ ℂ ((SchwartzMap.derivCLM ℝ ℂ)^[m] f)) x =
            iteratedDeriv (l + 1) ((SchwartzMap.derivCLM ℝ ℂ)^[m] f) x by
          rw [iteratedDeriv_succ']; rfl]
        exact SchwartzMap.le_seminorm' ℝ k (l + 1) _ x
    exact (hstep.trans (ih (l + 1))).trans_eq (by rw [add_assoc, add_comm 1 m])

private lemma mellin_schwartz_iterate_deriv (f : SchwartzMap ℝ ℂ) {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    mellin f s = (-1 : ℂ) ^ m * (∏ j ∈ Finset.range m, (s + (j : ℂ))⁻¹) *
        mellin ((SchwartzMap.derivCLM ℝ ℂ)^[m] f) (s + (m : ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, mellin_schwartz_eq_neg_inv_mul_mellin_deriv ((SchwartzMap.derivCLM ℝ ℂ)^[m] f)
      (by simp; linarith), Finset.prod_range_succ, Function.iterate_succ_apply',
      Nat.cast_add, Nat.cast_one, pow_succ, show s + (m : ℂ) + 1 = s + ((m : ℂ) + 1) by ring]
    ring

private lemma norm_mellin_schwartz_le (f : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) {s : ℂ}
    (hsa : a ≤ s.re) (hsb : s.re ≤ b) :
    ‖mellin f s‖ ≤
      a⁻¹ * SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ (⌈b⌉₊ + 2) 0 f := by
  let k : ℕ := ⌈b⌉₊ + 2
  have hk_ge : b + 1 ≤ (k : ℝ) - 1 := by push_cast [k]; linarith [Nat.le_ceil b]
  have hconv := mellinConvergent_schwartz f (lt_of_lt_of_le ha hsa)
  rw [mellin, (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hconv.mono_set Ioc_subset_Ioi_self) (hconv.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h1 : ‖∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) • f t‖ ≤
      a⁻¹ * SchwartzMap.seminorm ℝ 0 0 f := by
    have hIoc_int : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine (norm_integral_le_of_norm_le (hIoc_int.mul_const (SchwartzMap.seminorm ℝ 0 0 f))
      ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, sub_re, one_re]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith))
        (SchwartzMap.norm_le_seminorm ℝ f t) (norm_nonneg _) (Real.rpow_nonneg ht.1.le _)
    · rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith))]; simp [Real.zero_rpow ha.ne', one_div]
  have h2 : ‖∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) • f t‖ ≤ SchwartzMap.seminorm ℝ k 0 f := by
    refine (norm_integral_le_of_norm_le
      ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) zero_lt_one).mul_const
        (SchwartzMap.seminorm ℝ k 0 f)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re]
      have hsem := SchwartzMap.norm_pow_mul_le_seminorm ℝ f k t
      rw [Real.norm_of_nonneg ht0.le] at hsem
      rw [show t ^ (s.re - 1) * ‖f t‖ = t ^ (s.re - 1 - (k : ℝ)) * (t ^ k * ‖f t‖) by
        rw [← Real.rpow_natCast t k, ← mul_assoc, ← Real.rpow_add ht0, sub_add_cancel]]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) hsem
        (by positivity) (Real.rpow_nonneg ht0.le _)
    · rw [integral_mul_const, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma vertical_mellin_schwartz_quantitative_bound (f : SchwartzMap ℝ ℂ) {a b : ℝ}
    (ha : 0 < a) (m : ℕ) {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) :
    (1 + |s.im|) ^ m * ‖mellin f s‖ ≤ (2 / min a 1) ^ m *
      ((a + (m : ℝ))⁻¹ * SchwartzMap.seminorm ℝ 0 m f +
        SchwartzMap.seminorm ℝ (⌈b + (m : ℝ)⌉₊ + 2) m f) := by
  let c : ℝ := min a 1; have hc : 0 < c := lt_min ha zero_lt_one
  rw [mellin_schwartz_iterate_deriv f (lt_of_lt_of_le ha hsa) m, norm_mul, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, norm_prod, ← mul_assoc]
  have hprod_le : (1 + |s.im|) ^ m * ∏ j ∈ Finset.range m, ‖(s + (j : ℂ))⁻¹‖ ≤ (2 / c) ^ m := by
    rw [show (1 + |s.im|) ^ m = ∏ _j ∈ Finset.range m, (1 + |s.im|) by
        rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib,
      show (2 / c) ^ m = ∏ _j ∈ Finset.range m, (2 / c) by
        rw [Finset.prod_const, Finset.card_range]]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
      have hre_j : a ≤ ‖s + (j : ℂ)‖ :=
        (show a ≤ (s + (j : ℂ)).re by simp; linarith [Nat.cast_nonneg (α := ℝ) j]).trans
          (Complex.re_le_norm _)
      have him_j : |s.im| ≤ ‖s + (j : ℂ)‖ := by simpa using Complex.abs_im_le_norm (s + (j : ℂ))
      have hc1 : c ≤ 1 := min_le_right a 1; have hca : c ≤ a := min_le_left a 1
      rw [norm_inv, ← div_eq_mul_inv, div_le_div_iff₀ (lt_of_lt_of_le ha hre_j) hc]
      nlinarith [abs_nonneg s.im]
  have hre_add : (s + (m : ℂ)).re = s.re + (m : ℝ) := by simp
  have h1 := norm_mellin_schwartz_le ((SchwartzMap.derivCLM ℝ ℂ)^[m] f)
    (a := a + (m : ℝ)) (b := b + (m : ℝ)) (by positivity) (by linarith) (by linarith)
  have hs1 := seminorm_derivCLM_iterate_le f 0 0 m
  have hs2 := seminorm_derivCLM_iterate_le f (⌈b + (m : ℝ)⌉₊ + 2) 0 m
  simp only [zero_add] at hs1 hs2
  exact mul_le_mul hprod_le (h1.trans (add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity))
    hs2)) (norm_nonneg _) (by positivity)

/-- The Mellin transform of any Schwartz function `f : SchwartzMap ℝ ℂ` has rapid vertical decay on
every closed strip `0 < a ≤ Re s ≤ b`. -/
theorem isVerticalStripSchwartzOn_mellin_schwartz (f : SchwartzMap ℝ ℂ) {a b : ℝ} (ha : 0 < a) :
    IsVerticalStripSchwartzOn (mellin f) a b := fun m ↦ by
  have hc : 0 < min a 1 := lt_min ha zero_lt_one
  exact ⟨(2 / min a 1) ^ m * ((a + (m : ℝ))⁻¹ * SchwartzMap.seminorm ℝ 0 m f +
      SchwartzMap.seminorm ℝ (⌈b + (m : ℝ)⌉₊ + 2) m f),
    mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (by positivity) (apply_nonneg _ _)) (apply_nonneg _ _)),
    fun s hsa hsb ↦ vertical_mellin_schwartz_quantitative_bound f ha m hsa hsb⟩

/-- For any family of Schwartz functions bounded in every Schwartz seminorm on `B`, their Mellin
transforms are uniformly vertical-strip Schwartz on every strip `0 < a ≤ Re s ≤ b`. -/
theorem isUniformVerticalStripSchwartzOn_mellin_schwartz {ι : Type*}
    (F : ι → SchwartzMap ℝ ℂ) (B : Set ι)
    (hB : ∀ k l : ℕ, ∃ M : ℝ, ∀ i ∈ B, SchwartzMap.seminorm ℝ k l (F i) ≤ M)
    {a b : ℝ} (ha : 0 < a) :
    IsUniformVerticalStripSchwartzOn (fun i s ↦ mellin (F i) s) B a b := fun m ↦ by
  obtain ⟨M0, hM0⟩ := hB 0 m; obtain ⟨Mk, hMk⟩ := hB (⌈b + (m : ℝ)⌉₊ + 2) m
  have hc : 0 < min a 1 := lt_min ha zero_lt_one
  refine ⟨(2 / min a 1) ^ m * ((a + (m : ℝ))⁻¹ * max M0 0 + max Mk 0), by positivity,
    fun i hi s hsa hsb ↦ (vertical_mellin_schwartz_quantitative_bound (F i) ha m hsa hsb).trans ?_⟩
  gcongr
  · exact (hM0 i hi).trans (le_max_left _ _)
  · exact (hMk i hi).trans (le_max_left _ _)

end MellinSchwartz

/-! ### Part 5: Regularization Product and Multi-Pole Vertical Mellin Contour Shift -/

section RegularizationAndContourShift

/-- Regularization product combining a local factor `Z_S`, finite inverse Euler factors over `S_f`,
a complex polynomial `p`, the linear factor `s`, and the entire regularized Dedekind zeta function
`(s - 1) ζ_K(s)`. -/
def regularizationProduct (K : Type*) [Field K] [NumberField K] (Z_S : ℂ → ℂ)
    (S_f : Finset (HeightOneSpectrum (𝓞 K))) (p : Polynomial ℂ) (s : ℂ) : ℂ :=
  Z_S s * (∏ v ∈ S_f, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) * p.eval s * s *
    dedekindZetaRegularized K s

@[simp]
theorem regularizationProduct_zero (K : Type*) [Field K] [NumberField K]
    (S_f : Finset (HeightOneSpectrum (𝓞 K))) (p : Polynomial ℂ) :
    regularizationProduct K 0 S_f p = 0 :=
  funext fun s ↦ by simp [regularizationProduct]

/-- The regularization product preserves vertical-strip rapid decay on every closed strip
`a ≤ Re s ≤ b`. -/
theorem isVerticalStripSchwartzOn_regularizationProduct (K : Type*) [Field K] [NumberField K]
    {Z_S : ℂ → ℂ} {S_f : Finset (HeightOneSpectrum (𝓞 K))} {p : Polynomial ℂ} {a b : ℝ}
    (hZ : IsVerticalStripSchwartzOn Z_S a b) :
    IsVerticalStripSchwartzOn (regularizationProduct K Z_S S_f p) a b :=
  (((hZ.mul_polyGrowth
    (isVerticalStripDerivBoundedOn_prod_eulerInv S_f a b).polyGrowth).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_polynomial_eval p a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_id a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_dedekindZetaRegularized K a b)

/-- The regularization product preserves uniform vertical-strip rapid decay across a family `Z_S`
on every closed strip `a ≤ Re s ≤ b`. -/
theorem isUniformVerticalStripSchwartzOn_regularizationProduct (K : Type*) [Field K] [NumberField K]
    {ι : Type*} {Z_S : ι → ℂ → ℂ} {B : Set ι}
    {S_f : Finset (HeightOneSpectrum (𝓞 K))} {p : Polynomial ℂ} {a b : ℝ}
    (hZ : IsUniformVerticalStripSchwartzOn Z_S B a b) :
    IsUniformVerticalStripSchwartzOn (fun i ↦ regularizationProduct K (Z_S i) S_f p) B a b :=
  (((hZ.mul_polyGrowth
    (isVerticalStripDerivBoundedOn_prod_eulerInv S_f a b).polyGrowth).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_polynomial_eval p a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_id a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_dedekindZetaRegularized K a b)

private lemma vertical_contour_shift_simple_pole_ref {Φ Ψ : ℂ → ℂ} {a b : ℝ} {s₀ R : ℂ}
    (hs₀_lo : a < s₀.re) (hs₀_hi : s₀.re < b)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Icc a b))
    (hΨ_eq : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ≠ s₀ →
      Ψ s = Φ s - R * ((s - s₀)⁻¹ - (s - ((a - 1 : ℝ) : ℂ))⁻¹))
    (hdecay : ∃ B T₀ : ℝ, 0 < B ∧ |s₀.im| + 1 ≤ T₀ ∧
      ∀ σ t : ℝ, σ ∈ Icc a b → T₀ ≤ |t| →
        ‖Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦ Φ ((b : ℂ) + (t : ℂ) * Complex.I)) ∧
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I)) ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, Φ ((b : ℂ) + (t : ℂ) * Complex.I) =
      R + ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) := by
  let c : ℂ := ((a + 1 : ℝ) : ℂ); obtain ⟨B, T₀, hB, hT₀, hdec⟩ := hdecay
  have hshift := TauCeti.LFunctions.vertical_contour_shift_simple_pole
    (Φ := fun w ↦ Φ (w + c)) (Ψ := fun w ↦ Ψ (w + c)) (a := -1) (b := b - a - 1)
    (s₀ := s₀ - c) (R := R) (by linarith) (by simp [c]; linarith) (by simp [c]; linarith)
    (by norm_num)
    (hΨ_diff.comp (differentiableOn_id.add_const c) fun w hw ↦ by
      simp only [mem_preimage, mem_Icc, add_re, c, ofReal_re] at hw ⊢
      exact ⟨by linarith, by linarith⟩)
    (fun w hlo hhi hne ↦ by
      have h1 := hΨ_eq (w + c) (by simp [c]; linarith) (by simp [c]; linarith)
        (fun h ↦ hne (eq_sub_of_add_eq h))
      simpa only [show w + c - s₀ = w - (s₀ - c) by ring,
        show w + c - ((a - 1 : ℝ) : ℂ) = w + 2 by simp only [c]; push_cast; ring] using h1)
    ⟨B, T₀, hB, by simpa [c] using hT₀, fun σ t hσ ht ↦ by
      simpa only [show ((σ : ℂ) + (t : ℂ) * Complex.I) + c =
          (((σ + a + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) by simp only [c]; push_cast; ring] using
        hdec (σ + a + 1) t ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ ht⟩
  have hb_eq (t : ℝ) : Φ (((b - a - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I + c) =
      Φ ((b : ℂ) + (t : ℂ) * Complex.I) := by simp only [c]; congr 1; push_cast; ring
  have ha_eq (t : ℝ) : Φ (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I + c) =
      Φ ((a : ℂ) + (t : ℂ) * Complex.I) := by simp only [c]; congr 1; push_cast; ring
  simpa only [hb_eq, ha_eq] using hshift

private lemma norm_simple_pole_kernel_le {a b : ℝ} {p₀ R₀ : ℂ} {σ t : ℝ}
    (hσ : σ ∈ Icc a b) (ht : 2 * |p₀.im| + 1 ≤ |t|) :
    ‖R₀ * (((σ : ℂ) + (t : ℂ) * Complex.I - p₀)⁻¹ -
        ((σ : ℂ) + (t : ℂ) * Complex.I - ((a - 1 : ℝ) : ℂ))⁻¹)‖ ≤
      (4 * ‖R₀‖ * ‖p₀ - ((a - 1 : ℝ) : ℂ)‖ + 1) / (1 + t ^ 2) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have ht1 : 1 ≤ |t| := by linarith [abs_nonneg p₀.im]
  have htsq : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by rw [sq_abs]; nlinarith [sq_abs t]
  have hsp : |t| / 2 ≤ ‖s - p₀‖ := by
    have htri := abs_sub_abs_le_abs_sub t p₀.im
    have him : |t - p₀.im| ≤ ‖s - p₀‖ := by simpa [s] using Complex.abs_im_le_norm (s - p₀)
    linarith
  have hsa : |t| ≤ ‖s - ((a - 1 : ℝ) : ℂ)‖ := by
    simpa [s] using Complex.abs_im_le_norm (s - ((a - 1 : ℝ) : ℂ))
  have hs1 : s - p₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hs2 : s - ((a - 1 : ℝ) : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [s] at hre; linarith [hσ.1]
  rw [inv_sub_inv hs1 hs2, show s - ((a - 1 : ℝ) : ℂ) - (s - p₀) = p₀ - ((a - 1 : ℝ) : ℂ) by ring,
    norm_mul, norm_div, norm_mul, ← mul_div_assoc]
  have hden_ge : (1 + t ^ 2) / 4 ≤ ‖s - p₀‖ * ‖s - ((a - 1 : ℝ) : ℂ)‖ := by
    have := mul_le_mul hsp hsa (abs_nonneg t) (by positivity); linarith
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans <|
    (by rw [div_div_eq_mul_div]; ring : (‖R₀‖ * ‖p₀ - ((a - 1 : ℝ) : ℂ)‖) / ((1 + t ^ 2) / 4) =
      (4 * ‖R₀‖ * ‖p₀ - ((a - 1 : ℝ) : ℂ)‖) / (1 + t ^ 2)).trans_le
      (div_le_div_of_nonneg_right (by linarith) (by positivity))

private lemma vertical_contour_shift_finset_simple_poles_one {a b : ℝ} {P : Finset ℂ}
    {R Φ Ψ : ℂ → ℂ} (hab : a < b) (hP : ∀ p ∈ P, a < p.re ∧ p.re < b)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Icc a b))
    (hΨ_eq : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ∉ P →
      Ψ s = Φ s - ∑ p ∈ P, R p * ((s - p)⁻¹ - (s - ((a - 1 : ℝ) : ℂ))⁻¹))
    (hdecay : ∃ B T₀ : ℝ, 0 < B ∧ 1 ≤ T₀ ∧ (∀ p ∈ P, |p.im| + 1 ≤ T₀) ∧
      ∀ σ t : ℝ, σ ∈ Icc a b → T₀ ≤ |t| →
        ‖Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦ Φ ((b : ℂ) + (t : ℂ) * Complex.I)) ∧
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I)) ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, Φ ((b : ℂ) + (t : ℂ) * Complex.I) =
      (∑ p ∈ P, R p) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) := by
  classical
  induction P using Finset.induction_on generalizing Φ with
  | empty =>
    obtain ⟨B, T₀, hB, hT₀, _, hdec⟩ := hdecay; let s₀ : ℂ := (((a + b) / 2 : ℝ) : ℂ)
    simpa using vertical_contour_shift_simple_pole_ref (Φ := Φ) (Ψ := Ψ) (a := a) (b := b)
      (s₀ := s₀) (R := 0) (by simp [s₀]; linarith) (by simp [s₀]; linarith) hΨ_diff
      (fun s hlo hhi _ ↦ by simpa using hΨ_eq s hlo hhi (Finset.notMem_empty s))
      ⟨B, T₀, hB, by simpa [s₀] using hT₀, hdec⟩
  | insert p₀ P' hp₀ ih =>
    obtain ⟨hp₀_lo, hp₀_hi⟩ := hP p₀ (Finset.mem_insert_self p₀ P')
    let g₀ : ℂ → ℂ := fun s ↦ R p₀ * ((s - p₀)⁻¹ - (s - ((a - 1 : ℝ) : ℂ))⁻¹)
    let Φ₁ : ℂ → ℂ := fun s ↦
      if s = p₀ then Ψ p₀ + ∑ p ∈ P', R p * ((p₀ - p)⁻¹ - (p₀ - ((a - 1 : ℝ) : ℂ))⁻¹)
      else Φ s - g₀ s
    obtain ⟨B, T₀, hB, hT₀, hT₀_P, hdec⟩ := hdecay
    let B₀ : ℝ := 4 * ‖R p₀‖ * ‖p₀ - ((a - 1 : ℝ) : ℂ)‖ + 1
    obtain ⟨hΦ₁_int_b, hΦ₁_int_a, hΦ₁_shift⟩ :=
      ih (Φ := Φ₁) (fun p hp ↦ hP p (Finset.mem_insert_of_mem hp))
        (fun s hlo hhi hsP' ↦ by
          by_cases hsp₀ : s = p₀
          · subst hsp₀; simp [Φ₁]
          · have h1 := hΨ_eq s hlo hhi (by simp [hsp₀, hsP'])
            rw [Finset.sum_insert hp₀] at h1; simp only [Φ₁, ite_eq_right hsp₀, g₀]; rw [h1]; ring)
        ⟨B + B₀, max T₀ (2 * |p₀.im| + 1), by positivity, le_trans hT₀ (le_max_left _ _),
          fun p hp ↦ (hT₀_P p (Finset.mem_insert_of_mem hp)).trans (le_max_left _ _),
          fun σ t hσ ht ↦ by
            have ht_p₀ : 2 * |p₀.im| + 1 ≤ |t| := (le_max_right _ _).trans ht
            have hne_p₀ : (σ : ℂ) + (t : ℂ) * Complex.I ≠ p₀ := fun h ↦ by
              have him : t = p₀.im := by simpa using congrArg Complex.im h
              rw [him] at ht_p₀; linarith [abs_nonneg p₀.im]
            simp only [Φ₁, ite_eq_right hne_p₀]
            exact (norm_sub_le _ _).trans <|
              (add_le_add (hdec σ t hσ ((le_max_left _ _).trans ht))
                (norm_simple_pole_kernel_le hσ ht_p₀)).trans_eq (add_div _ _ _).symm⟩
    obtain ⟨hg₀_int_b, hg₀_int_a, hg₀_eq⟩ := vertical_contour_shift_simple_pole_ref (Φ := g₀)
      (Ψ := fun _ ↦ (0 : ℂ)) (a := a) (b := b) (s₀ := p₀) (R := R p₀) hp₀_lo hp₀_hi
      (differentiableOn_const 0) (fun s _ _ _ ↦ by simp [g₀])
      ⟨B₀, 2 * |p₀.im| + 1, by positivity, by linarith [abs_nonneg p₀.im],
        fun σ t hσ ht ↦ norm_simple_pole_kernel_le hσ ht⟩
    have hsplit (c : ℝ) (hc : c ≠ p₀.re) : (fun t : ℝ ↦ Φ ((c : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ Φ₁ ((c : ℂ) + (t : ℂ) * Complex.I) + g₀ ((c : ℂ) + (t : ℂ) * Complex.I) :=
      funext fun t ↦ by
        have hne : (c : ℂ) + (t : ℂ) * Complex.I ≠ p₀ := fun h ↦
          hc (by have hre := congrArg Complex.re h; simpa using hre)
        simp [Φ₁, ite_eq_right hne]
    rw [hsplit b hp₀_hi.ne', hsplit a hp₀_lo.ne]
    refine ⟨hΦ₁_int_b.add hg₀_int_b, hΦ₁_int_a.add hg₀_int_a, ?_⟩
    rw [MeasureTheory.integral_add hΦ₁_int_b hg₀_int_b,
      MeasureTheory.integral_add hΦ₁_int_a hg₀_int_a,
      mul_add, mul_add, hΦ₁_shift, hg₀_eq, Finset.sum_insert hp₀]
    ring

/-- **Multi-pole vertical Mellin contour shift**: if `Z` has simple poles in a finite set
`P ⊆ {s | a < Re s < b}` with residues `R p`, so that subtracting
`∑ p ∈ P, R p * ((s - p)⁻¹ - (s - (a - 1))⁻¹)` yields a function `Ψ` holomorphic on
`a ≤ Re s ≤ b`, and `Z (σ + it)` decays quadratically in `t` above all poles, then for every
`x > 0` shifting the Mellin vertical integral from `Re s = b` to `Re s = a` picks up the residue
sum `∑ p ∈ P, R p * x ^ (-p)`. -/
theorem vertical_contour_shift_finset_simple_poles {a b : ℝ} {P : Finset ℂ}
    {R Z Ψ : ℂ → ℂ} (hab : a < b) (hP : ∀ p ∈ P, a < p.re ∧ p.re < b)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Icc a b))
    (hΨ_eq : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ∉ P →
      Ψ s = Z s - ∑ p ∈ P, R p * ((s - p)⁻¹ - (s - ((a - 1 : ℝ) : ℂ))⁻¹))
    (hdecay : ∃ B T₀ : ℝ, 0 < B ∧ 1 ≤ T₀ ∧ (∀ p ∈ P, |p.im| + 1 ≤ T₀) ∧
      ∀ σ t : ℝ, σ ∈ Icc a b → T₀ ≤ |t| →
        ‖Z ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2))
    {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ Z ((b : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))) ∧
    Integrable (fun t : ℝ ↦ Z ((a : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))) ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, Z ((b : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))) =
      (∑ p ∈ P, R p * (x : ℂ) ^ (-p)) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t : ℝ, Z ((a : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))) := by
  let E : ℂ → ℂ := fun z ↦ (x : ℂ) ^ (-z)
  have hE_diff : Differentiable ℂ E :=
    differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  obtain ⟨B, T₀, hB, hT₀, hT₀P, hdec⟩ := hdecay
  let Mx : ℝ := max (x ^ (-a)) (x ^ (-b))
  have hMx : 0 < Mx := lt_of_lt_of_le (Real.rpow_pos_of_pos hx (-a)) (le_max_left _ _)
  exact vertical_contour_shift_finset_simple_poles_one (Φ := fun s ↦ Z s * E s)
    (R := fun p ↦ R p * E p)
    (Ψ := fun s ↦ Ψ s * E s +
      ∑ p ∈ P, R p * (dslope E p s - (E s - E p) * (s - ((a - 1 : ℝ) : ℂ))⁻¹))
    hab hP
    ((hΨ_diff.mul hE_diff.differentiableOn).add (DifferentiableOn.fun_sum fun p _ ↦ by
      have hdslope : DifferentiableOn ℂ (dslope E p) (Complex.re ⁻¹' Icc a b) :=
        ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hE_diff.differentiableOn).mono
          (subset_univ _)
      have hinv : DifferentiableOn ℂ (fun s : ℂ ↦ (s - ((a - 1 : ℝ) : ℂ))⁻¹)
          (Complex.re ⁻¹' Icc a b) :=
        (differentiableOn_id.sub_const _).inv fun s hs h0 ↦ by
          have hre := congrArg Complex.re h0; simp only [sub_re, ofReal_re, zero_re] at hre
          linarith [hs.1]
      exact (hdslope.sub ((hE_diff.differentiableOn.sub_const (E p)).mul hinv)).const_mul (R p)))
    (fun s hlo hhi hsP ↦ by
      have hsum_eq : ∑ p ∈ P, R p * (dslope E p s - (E s - E p) * (s - ((a - 1 : ℝ) : ℂ))⁻¹) =
          ∑ p ∈ P, (R p * ((s - p)⁻¹ - (s - ((a - 1 : ℝ) : ℂ))⁻¹) * E s -
            R p * E p * ((s - p)⁻¹ - (s - ((a - 1 : ℝ) : ℂ))⁻¹)) :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [dslope_of_ne _ (fun h ↦ hsP (by rwa [h])), slope_def_field]; ring
      rw [hΨ_eq s hlo hhi hsP, hsum_eq, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]; ring)
    ⟨B * Mx, T₀, mul_pos hB hMx, hT₀, hT₀P, fun σ t hσ ht ↦ by
      have hEx : ‖E ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Mx := by
        simp only [E]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,
          show (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ by simp]
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hσ.1)).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (neg_le_neg hσ.2)).trans
            (le_max_right _ _)
      rw [norm_mul]
      exact (mul_le_mul (hdec σ t hσ ht) hEx (norm_nonneg _) (by positivity)).trans_eq (by ring)⟩

/-- **Uniform Mellin residue asymptotic remainder bound**: for a family `Z : ι → ℂ → ℂ` over
`B : Set ι` with simple poles in `P ⊆ {s | a < Re s < b}` and residues `R i p`, uniformly Schwartz
along the left boundary line `Re s = a` and quadratically decaying in height on `a ≤ Re s ≤ b`,
the shifted Mellin remainder is uniformly `O(x ^ (-a))` for all `i ∈ B` and `x > 0`. -/
theorem uniform_mellin_residue_asymptotic_decay {ι : Type*} {Z : ι → ℂ → ℂ} {B : Set ι}
    {a b : ℝ} {P : Finset ℂ} {R : ι → ℂ → ℂ} (hab : a < b)
    (hP : ∀ p ∈ P, a < p.re ∧ p.re < b)
    (hZ_edge : IsUniformVerticalStripSchwartzOn Z B a a)
    (hZ_tail : ∀ i ∈ B, ∃ M T₀ : ℝ, 0 < M ∧ 1 ≤ T₀ ∧ (∀ p ∈ P, |p.im| + 1 ≤ T₀) ∧
      ∀ σ t : ℝ, σ ∈ Icc a b → T₀ ≤ |t| →
        ‖Z i ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2))
    (hholo : ∀ i ∈ B, ∃ Ψ : ℂ → ℂ,
      DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Icc a b) ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ∉ P →
        Ψ s = Z i s - ∑ p ∈ P, R i p * ((s - p)⁻¹ - (s - ((a - 1 : ℝ) : ℂ))⁻¹)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ B, ∀ x : ℝ, 0 < x →
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t : ℝ, Z i ((b : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))) -
        ∑ p ∈ P, R i p * (x : ℂ) ^ (-p)‖ ≤ C * x ^ (-a) := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    hZ_edge.exists_uniform_vertical_mellin_bound (Set.left_mem_Icc.mpr le_rfl)
  refine ⟨C₀ / (2 * Real.pi), by positivity, fun i hi x hx ↦ ?_⟩
  obtain ⟨Ψ, hΨ_diff, hΨ_eq⟩ := hholo i hi
  have hshift := (vertical_contour_shift_finset_simple_poles hab hP hΨ_diff hΨ_eq
    (hZ_tail i hi) hx).2.2
  have hcont_a : Continuous (fun t : ℝ ↦ Z i ((a : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [show (fun t : ℝ ↦ Z i ((a : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ Ψ ((a : ℂ) + (t : ℂ) * Complex.I) +
          ∑ p ∈ P, R i p * (((a : ℂ) + (t : ℂ) * Complex.I - p)⁻¹ -
            ((a : ℂ) + (t : ℂ) * Complex.I - ((a - 1 : ℝ) : ℂ))⁻¹) from funext fun t ↦ by
      have hnotP : (a : ℂ) + (t : ℂ) * Complex.I ∉ P := fun hmem ↦ by
        have := (hP _ hmem).1; simp at this
      linear_combination -(hΨ_eq ((a : ℂ) + (t : ℂ) * Complex.I) (by simp)
        (by simp [hab.le]) hnotP)]
    refine (hΨ_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
      simp [mem_preimage, mem_Icc, hab.le]).add (continuous_finsetSum P fun p hp ↦ ?_)
    have hne1 (t : ℝ) : (a : ℂ) + (t : ℂ) * Complex.I - p ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [(hP p hp).1]
    have hne2 (t : ℝ) : (a : ℂ) + (t : ℂ) * Complex.I - ((a - 1 : ℝ) : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre
    exact continuous_const.mul (((by fun_prop : Continuous fun t : ℝ ↦
      (a : ℂ) + (t : ℂ) * Complex.I - p).inv₀ hne1).sub
      ((by fun_prop : Continuous fun t : ℝ ↦
        (a : ℂ) + (t : ℂ) * Complex.I - ((a - 1 : ℝ) : ℂ)).inv₀ hne2))
  rw [sub_eq_of_eq_add' hshift, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hbound i hi hcont_a x hx) (by positivity)).trans_eq (by ring)

end RegularizationAndContourShift

/-! ### Non-Vacuity Witnesses over `ℚ` -/

section ConcreteWitnesses

/-- The Mellin transform of the standard Gaussian Schwartz function `x ↦ exp(-x²)` has rapid
vertical decay on the closed strip `1 / 2 ≤ Re s ≤ 2`. -/
theorem isVerticalStripSchwartzOn_mellin_gaussian :
    IsVerticalStripSchwartzOn
      (mellin (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num))) (1 / 2) 2 :=
  isVerticalStripSchwartzOn_mellin_schwartz _ (by norm_num)

/-- The regularization product over `ℚ` formed from the Mellin transform of the standard Gaussian
Schwartz function, empty prime set, and polynomial `1` has rapid vertical decay on
`1 / 2 ≤ Re s ≤ 2`. -/
theorem isVerticalStripSchwartzOn_regularizationProduct_rat_gaussian :
    IsVerticalStripSchwartzOn
      (regularizationProduct ℚ
        (mellin (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num))) ∅ 1) (1 / 2) 2 :=
  isVerticalStripSchwartzOn_regularizationProduct ℚ isVerticalStripSchwartzOn_mellin_gaussian

/-- Concrete non-vacuity witness with a nonzero residue: for the standard Gaussian Schwartz
function `g` on `ℝ`, the product `Z(s) = mellin g s * dedekindZetaC ℚ s` has a simple pole at
`s = 1` with nonzero residue `mellin g 1 * dedekindZeta_residue ℚ`, and satisfies the
`O(x ^ (-1 / 2))` Mellin remainder bound from `uniform_mellin_residue_asymptotic_decay`. -/
theorem uniform_mellin_residue_asymptotic_decay_rat_gaussian :
    let g : SchwartzMap ℝ ℂ := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
    let Z : ℂ → ℂ := fun s ↦ mellin g s * TauCeti.LFunctions.dedekindZetaC ℚ s
    let R₁ : ℂ := mellin g 1 * (NumberField.dedekindZeta_residue ℚ : ℂ)
    R₁ ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t : ℝ, Z ((2 : ℝ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) -
        R₁ * (x : ℂ) ^ (-(1 : ℂ))‖ ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  let g : SchwartzMap ℝ ℂ := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  let Z : ℂ → ℂ := fun s ↦ mellin g s * TauCeti.LFunctions.dedekindZetaC ℚ s
  let R₁ : ℂ := mellin g 1 * (NumberField.dedekindZeta_residue ℚ : ℂ)
  have hm1_val : mellin g 1 = ((√Real.pi / 2 : ℝ) : ℂ) := by
    rw [mellin, show (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) • g t) =
        fun t : ℝ ↦ ((Real.exp (-1 * t ^ 2) : ℝ) : ℂ) from funext fun t ↦ by
      simp only [g, sub_self, Complex.cpow_zero, one_smul, SchwartzMap.gaussian_apply,
        Real.norm_eq_abs, neg_mul, one_mul, Complex.ofReal_exp, Complex.ofReal_neg,
        ← Complex.ofReal_pow, sq_abs], integral_complex_ofReal, integral_gaussian_Ioi 1]; simp
  refine ⟨mul_ne_zero (by rw [hm1_val, Complex.ofReal_ne_zero]; positivity)
    (Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero ℚ)), ?_⟩
  have hprod_schwartz :
      IsVerticalStripSchwartzOn (fun s ↦ mellin g s * dedekindZetaRegularized ℚ s) (1 / 2) 2 :=
    isVerticalStripSchwartzOn_mellin_gaussian.mul_polyGrowth
      (isVerticalStripPolyGrowthOn_dedekindZetaRegularized ℚ (1 / 2) 2)
  have hZeq (s : ℂ) (hs1 : s ≠ 1) : Z s = (mellin g s * dedekindZetaRegularized ℚ s) / (s - 1) := by
    simp only [Z, dedekindZetaRegularized_of_ne_one ℚ hs1]; field_simp [sub_ne_zero.mpr hs1]
  obtain ⟨C, hC, hbound⟩ := uniform_mellin_residue_asymptotic_decay
    (Z := fun _ : Unit ↦ Z) (B := Set.univ) (a := 1 / 2) (b := 2) (P := {(1 : ℂ)})
    (R := fun _ _ ↦ R₁) (by norm_num)
    (fun p hp ↦ by rw [Finset.mem_singleton.mp hp]; norm_num)
    (fun m ↦ by
      obtain ⟨C, hC, hbd⟩ := hprod_schwartz m
      refine ⟨2 * C, by positivity, fun _ _ s hsa hsb ↦ ?_⟩
      have hsre : s.re = 1 / 2 := le_antisymm hsb hsa
      have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hsre; norm_num at hsre
      have hnorm1 : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
        have h := Complex.abs_re_le_norm (s - 1)
        simp only [sub_re, one_re, hsre] at h; norm_num at h; exact h
      dsimp only; rw [hZeq s hs1, norm_div, ← mul_div_assoc]
      exact (div_le_div₀ hC (hbd s (by linarith) (by linarith)) (by norm_num) hnorm1).trans_eq
        (by ring))
    (fun _ _ ↦ by
      obtain ⟨C, hC, hbd⟩ := hprod_schwartz 2
      refine ⟨C + 1, 1, by positivity, le_rfl, fun p hp ↦ by simp [Finset.mem_singleton.mp hp],
        fun σ t hσ ht ↦ ?_⟩
      set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      have hnorm1 : 1 ≤ ‖s - 1‖ := ht.trans (by simpa [s] using Complex.abs_im_le_norm (s - 1))
      have hs1 : s ≠ 1 := fun h ↦ by
        have him : t = 0 := by simpa [s] using congrArg Complex.im h
        rw [him, abs_zero] at ht; linarith
      rw [hZeq s hs1, norm_div]
      exact (div_le_self (norm_nonneg _) hnorm1).trans <|
        ((norm_le_mul_inv_one_add_sq_of_sq_bound hbd hσ t).trans_eq (div_eq_mul_inv _ _).symm).trans
          (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    (fun _ _ ↦ by
      let N : ℂ → ℂ := fun s ↦ mellin g s * dedekindZetaRegularized ℚ s
      refine ⟨fun s ↦ dslope N 1 s + R₁ * (s - (((1 / 2 : ℝ) - 1 : ℝ) : ℂ))⁻¹,
        ?_, fun s _ _ hs1 ↦ ?_⟩
      · have hd1 := ((Complex.differentiableOn_dslope (c := (1 : ℂ))
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by norm_num : (0 : ℝ) < (1 : ℂ).re))).mpr
          ((differentiableOn_mellin_schwartz g).mul
            (differentiable_dedekindZetaRegularized ℚ).differentiableOn)).mono
          (fun z (hz : z ∈ Complex.re ⁻¹' Icc (1 / 2 : ℝ) 2) ↦ by
            have h1 : (1 / 2 : ℝ) ≤ z.re := hz.1; change 0 < z.re; linarith)
        have hd2 : DifferentiableOn ℂ (fun s : ℂ ↦ R₁ * (s - (((1 / 2 : ℝ) - 1 : ℝ) : ℂ))⁻¹)
            (Complex.re ⁻¹' Icc (1 / 2) 2) :=
          ((differentiableOn_id.sub_const _).inv fun z hz h0 ↦ by
            have hre := congrArg Complex.re h0; simp only [sub_re, ofReal_re, zero_re] at hre
            have h1 : (1 / 2 : ℝ) ≤ z.re := hz.1; linarith).const_mul R₁
        exact hd1.add hd2
      · have hsne : s ≠ 1 := by simpa using hs1
        have hN1 : N 1 = R₁ := by simp [N, R₁]
        simp only [Finset.sum_singleton, dslope_of_ne _ hsne, slope_def_field, hN1, N, Z,
          dedekindZetaRegularized_of_ne_one ℚ hsne]
        field_simp [sub_ne_zero.mpr hsne]; ring)
  exact ⟨C, hC, fun x hx ↦ by
    simpa only [Finset.sum_singleton] using hbound () (Set.mem_univ ()) x hx⟩
end ConcreteWitnesses
end IdelicZeta
