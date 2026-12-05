/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fractional Dirichlet Forms, Radial Cutoff Scaling, and Caffarelli–Kohn–Nirenberg Interpolation

For a finite-dimensional real normed space `E` (`d = Module.finrank ℝ E`) with Borel `σ`-algebra
and additive Haar measure `ν`, and `α ∈ (0, 2)`, this module develops the symmetric `α`-stable
Dirichlet form `D(f, g)`, radial cutoff scaling, domain-parameterized fractional Hardy/Sobolev
inequalities, fractional CKN interpolation (`-α / 2 ≤ γ ≤ 0`) with `C_c^∞` positive-weight
counterexamples (`γ > 0`), and weighted Nash inequalities.

## Main declarations

* `MeasureTheory.fractionalKernelConst`, `MeasureTheory.fractionalKernelConst_pos`,
  `MeasureTheory.fractionalDirichletForm`, `MeasureTheory.MemFractionalDirichletDomain`,
  `MeasureTheory.fractionalDirichletForm_add_le`, `MeasureTheory.fractionalDirichletForm_sub_le`,
  `MeasureTheory.fractionalDirichletForm_comp_sub`,
  `MeasureTheory.fractionalDirichletForm_comp_smul`,
  `MeasureTheory.not_memFractionalDirichletDomain_norm`.
* `MeasureTheory.radialCutoff`, `MeasureTheory.lipschitzWith_radialCutoff`,
  `MeasureTheory.memFractionalDirichletDomain_of_lipschitzWith_of_hasCompactSupport`,
  `MeasureTheory.memFractionalDirichletDomain_of_contDiff_of_hasCompactSupport`,
  `MeasureTheory.memFractionalDirichletDomain_radialCutoff`,
  `MeasureTheory.fractionalDirichletForm_radialCutoff_eq`,
  `MeasureTheory.fractionalDirichletForm_radialCutoff_one_pos`.
* `MeasureTheory.SatisfiesFractionalHardy`, `MeasureTheory.SatisfiesFractionalSobolev`,
  `MeasureTheory.exists_satisfiesFractionalHardy_radialCutoffSpan`,
  `MeasureTheory.exists_satisfiesFractionalSobolev_radialCutoffSpan`,
  `MeasureTheory.not_satisfiesFractionalHardy_of_const_mem`,
  `MeasureTheory.not_satisfiesFractionalSobolev_of_const_mem`,
  `MeasureTheory.not_satisfiesFractionalHardy_of_nonpos`,
  `MeasureTheory.not_satisfiesFractionalSobolev_of_nonpos`.
* `MeasureTheory.fractionalCKN_of_hardy_and_sobolev`,
  `MeasureTheory.exists_fractionalCKN_pos_weight`,
  `MeasureTheory.not_fractionalCKN_of_pos_weight`, `MeasureTheory.weightedNash_of_rpow_bound`,
  `MeasureTheory.weightedNash_of_fractionalSobolev`, `MeasureTheory.weightedNash_of_fractionalCKN`.
-/

@[expose] public section
noncomputable section
open Metric Set
open scoped ENNReal

namespace MeasureTheory

/-- Normalizing constant `α 2^{α - 1} Γ((d + α) / 2) / (π^{d / 2} Γ(1 - α / 2))` of `(-Δ)^{α/2}`. -/
def fractionalKernelConst (d : ℕ) (α : ℝ) : ℝ :=
  α * (2 : ℝ) ^ (α - 1) * Real.Gamma (((d : ℝ) + α) / 2) /
    (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 - α / 2))

lemma fractionalKernelConst_def (d : ℕ) (α : ℝ) : fractionalKernelConst d α =
    α * (2 : ℝ) ^ (α - 1) * Real.Gamma (((d : ℝ) + α) / 2) /
      (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 - α / 2)) := rfl

/-- For every `d : ℕ` and `0 < α < 2`, `fractionalKernelConst d α` is strictly positive. -/
theorem fractionalKernelConst_pos (d : ℕ) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < fractionalKernelConst d α := by
  rw [fractionalKernelConst_def]
  have := Real.Gamma_pos_of_pos (by positivity : 0 < ((d : ℝ) + α) / 2)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α / 2)
  have := Real.rpow_pos_of_pos Real.pi_pos ((d : ℝ) / 2)
  have := Real.rpow_pos_of_pos two_pos (α - 1); positivity

private lemma aemeasurable_div_norm_sub_rpow {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ν : Measure E} {F : E × E → ℝ}
    (hF : AEStronglyMeasurable F (ν.prod ν)) (s : ℝ) :
    AEStronglyMeasurable (fun z : E × E ↦ F z / ‖z.1 - z.2‖ ^ s) (ν.prod ν) :=
  (hF.aemeasurable.div ((continuous_fst.sub
    continuous_snd).norm.measurable.pow_const s).aemeasurable).aestronglyMeasurable

private lemma sub_norm_le_norm_sub {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖y‖ - ‖x‖ ≤ ‖x - y‖ :=
  (le_abs_self _).trans ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x))

section FormBasic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
/-- The fractional Dirichlet form of order `α` associated with a measure `ν` on `E`. -/
def fractionalDirichletForm (ν : Measure E) (α : ℝ) (f g : E → ℝ) : ℝ :=
  (1 / 2) * fractionalKernelConst (Module.finrank ℝ E) α * ∫ z : E × E,
    (f z.1 - f z.2) * (g z.1 - g z.2) / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α) ∂(ν.prod ν)

lemma fractionalDirichletForm_def (ν : Measure E) (α : ℝ) (f g : E → ℝ) :
    fractionalDirichletForm ν α f g = (1 / 2) * fractionalKernelConst (Module.finrank ℝ E) α *
      ∫ z : E × E, (f z.1 - f z.2) * (g z.1 - g z.2) /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α) ∂(ν.prod ν) := rfl

lemma fractionalDirichletForm_self_eq (ν : Measure E) (α : ℝ) (f : E → ℝ) :
    fractionalDirichletForm ν α f f = (1 / 2) * fractionalKernelConst (Module.finrank ℝ E) α *
      ∫ z : E × E, (f z.1 - f z.2) ^ 2 /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α) ∂(ν.prod ν) := by
  simp only [fractionalDirichletForm_def, sq]

/-- Membership in the extended domain of the fractional Dirichlet form of order `α`. -/
def MemFractionalDirichletDomain (ν : Measure E) (α : ℝ) (f : E → ℝ) : Prop :=
  AEStronglyMeasurable f ν ∧ Integrable (fun z : E × E ↦
    (f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) (ν.prod ν)

@[simp, grind =] lemma memFractionalDirichletDomain_iff (ν : Measure E) (α : ℝ) (f : E → ℝ) :
    MemFractionalDirichletDomain ν α f ↔ AEStronglyMeasurable f ν ∧ Integrable (fun z : E × E ↦
      (f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) (ν.prod ν) := Iff.rfl

lemma MemFractionalDirichletDomain.aestronglyMeasurable {ν : Measure E} {α : ℝ} {f : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) : AEStronglyMeasurable f ν := hf.1

lemma MemFractionalDirichletDomain.integrable_energy {ν : Measure E} {α : ℝ} {f : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) : Integrable (fun z : E × E ↦
      (f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) (ν.prod ν) := hf.2

@[simp] lemma fractionalDirichletForm_zero_left (ν : Measure E) (α : ℝ) (g : E → ℝ) :
    fractionalDirichletForm ν α 0 g = 0 := by simp [fractionalDirichletForm_def]

@[simp] lemma fractionalDirichletForm_zero_right (ν : Measure E) (α : ℝ) (f : E → ℝ) :
    fractionalDirichletForm ν α f 0 = 0 := by simp [fractionalDirichletForm_def]

@[simp] lemma fractionalDirichletForm_const_left (ν : Measure E) (α c : ℝ) (g : E → ℝ) :
    fractionalDirichletForm ν α (fun _ ↦ c) g = 0 := by simp [fractionalDirichletForm_def]

@[simp] lemma fractionalDirichletForm_const_right (ν : Measure E) (α c : ℝ) (f : E → ℝ) :
    fractionalDirichletForm ν α f (fun _ ↦ c) = 0 := by simp [fractionalDirichletForm_def]

/-- Symmetry of the fractional Dirichlet form: `D(f, g) = D(g, f)`. -/
theorem fractionalDirichletForm_comm (ν : Measure E) (α : ℝ) (f g : E → ℝ) :
    fractionalDirichletForm ν α f g = fractionalDirichletForm ν α g f := by
  simp only [fractionalDirichletForm_def, mul_comm (f _ - f _)]

/-- Nonnegativity of `D(f, f)` for `0 < α < 2`. -/
theorem fractionalDirichletForm_self_nonneg (ν : Measure E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : E → ℝ) : 0 ≤ fractionalDirichletForm ν α f f :=
  mul_nonneg (by have := fractionalKernelConst_pos (Module.finrank ℝ E) hα0 hα2; positivity)
    (integral_nonneg fun z ↦ div_nonneg (mul_self_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))

lemma fractionalDirichletForm_const_smul_left (ν : Measure E) (α c : ℝ) (f g : E → ℝ) :
    fractionalDirichletForm ν α (c • f) g = c * fractionalDirichletForm ν α f g := by
  rw [fractionalDirichletForm_def, fractionalDirichletForm_def,
    show (fun z : E × E ↦ ((c • f) z.1 - (c • f) z.2) * (g z.1 - g z.2) /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) = fun z ↦
        c * ((f z.1 - f z.2) * (g z.1 - g z.2) / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) by
      ext z; simp only [Pi.smul_apply, smul_eq_mul]; ring, integral_const_mul]; ring

lemma fractionalDirichletForm_const_smul_right (ν : Measure E) (α c : ℝ) (f g : E → ℝ) :
    fractionalDirichletForm ν α f (c • g) = c * fractionalDirichletForm ν α f g := by
  rw [fractionalDirichletForm_comm, fractionalDirichletForm_const_smul_left,
    fractionalDirichletForm_comm]

lemma fractionalDirichletForm_const_smul_self (ν : Measure E) (α c : ℝ) (f : E → ℝ) :
    fractionalDirichletForm ν α (c • f) (c • f) = c ^ 2 * fractionalDirichletForm ν α f f := by
  rw [fractionalDirichletForm_const_smul_left, fractionalDirichletForm_const_smul_right]; ring

@[simp] lemma fractionalDirichletForm_neg_left (ν : Measure E) (α : ℝ) (f g : E → ℝ) :
    fractionalDirichletForm ν α (-f) g = -fractionalDirichletForm ν α f g := by
  simpa using fractionalDirichletForm_const_smul_left ν α (-1) f g

@[simp] lemma fractionalDirichletForm_neg_right (ν : Measure E) (α : ℝ) (f g : E → ℝ) :
    fractionalDirichletForm ν α f (-g) = -fractionalDirichletForm ν α f g := by
  simpa using fractionalDirichletForm_const_smul_right ν α (-1) f g

lemma fractionalDirichletForm_neg_self (ν : Measure E) (α : ℝ) (f : E → ℝ) :
    fractionalDirichletForm ν α (-f) (-f) = fractionalDirichletForm ν α f f := by simp

lemma MemFractionalDirichletDomain.zero (ν : Measure E) (α : ℝ) :
    MemFractionalDirichletDomain ν α 0 := ⟨aestronglyMeasurable_zero, by simp⟩

lemma MemFractionalDirichletDomain.const (ν : Measure E) (α c : ℝ) :
    MemFractionalDirichletDomain ν α (fun _ ↦ c) := ⟨aestronglyMeasurable_const, by simp⟩

lemma MemFractionalDirichletDomain.const_smul {ν : Measure E} {α : ℝ} {f : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) (c : ℝ) :
    MemFractionalDirichletDomain ν α (c • f) := ⟨hf.1.const_smul c, by
  rw [show (fun z : E × E ↦ ((c • f) z.1 - (c • f) z.2) ^ 2 /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) = fun z ↦
        c ^ 2 * ((f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) by
      ext z; simp only [Pi.smul_apply, smul_eq_mul]; ring]; exact hf.2.const_mul (c ^ 2)⟩

lemma MemFractionalDirichletDomain.neg {ν : Measure E} {α : ℝ} {f : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) : MemFractionalDirichletDomain ν α (-f) := by
  simpa using hf.const_smul (-1)

/-- For functions in the fractional Dirichlet domain, the bilinear integrand is integrable. -/
theorem MemFractionalDirichletDomain.integrable_bilinear {ν : Measure E} [BorelSpace E]
    [SecondCountableTopology E] {α : ℝ} {f g : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) (hg : MemFractionalDirichletDomain ν α g) :
    Integrable (fun z : E × E ↦ (f z.1 - f z.2) * (g z.1 - g z.2) /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) (ν.prod ν) := by
  refine ((hf.2.add hg.2).const_mul (1 / 2)).mono' (aemeasurable_div_norm_sub_rpow
    ((hf.1.comp_fst.sub hf.1.comp_snd).mul (hg.1.comp_fst.sub hg.1.comp_snd)) _)
    (ae_of_all _ fun z ↦ ?_)
  have hk := Real.rpow_nonneg (norm_nonneg (z.1 - z.2)) ((Module.finrank ℝ E : ℝ) + α)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hk, abs_mul]
  exact (div_le_div_of_nonneg_right (show |f z.1 - f z.2| * |g z.1 - g z.2| ≤
    ((f z.1 - f z.2) ^ 2 + (g z.1 - g z.2) ^ 2) / 2 by
      nlinarith [sq_nonneg (|f z.1 - f z.2| - |g z.1 - g z.2|), sq_abs (f z.1 - f z.2),
        sq_abs (g z.1 - g z.2)]) hk).trans_eq (by simp only [Pi.add_apply]; ring)

/-- The fractional Dirichlet domain is closed under addition. -/
theorem MemFractionalDirichletDomain.add {ν : Measure E} [BorelSpace E]
    [SecondCountableTopology E] {α : ℝ} {f g : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) (hg : MemFractionalDirichletDomain ν α g) :
    MemFractionalDirichletDomain ν α (f + g) := by
  have hfg := hf.1.add hg.1
  refine ⟨hfg, ((hf.2.add hg.2).const_mul 2).mono'
    (aemeasurable_div_norm_sub_rpow ((hfg.comp_fst.sub hfg.comp_snd).pow 2) _)
    (ae_of_all _ fun z ↦ ?_)⟩
  have hk := Real.rpow_nonneg (norm_nonneg (z.1 - z.2)) ((Module.finrank ℝ E : ℝ) + α)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hk)]
  exact (div_le_div_of_nonneg_right (show ((f + g) z.1 - (f + g) z.2) ^ 2 ≤
    2 * ((f z.1 - f z.2) ^ 2 + (g z.1 - g z.2) ^ 2) by
      simp only [Pi.add_apply]; nlinarith [sq_nonneg ((f z.1 - f z.2) - (g z.1 - g z.2))])
    hk).trans_eq (by simp only [Pi.add_apply]; ring)

/-- The fractional Dirichlet domain is closed under subtraction. -/
theorem MemFractionalDirichletDomain.sub {ν : Measure E} [BorelSpace E]
    [SecondCountableTopology E] {α : ℝ} {f g : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) (hg : MemFractionalDirichletDomain ν α g) :
    MemFractionalDirichletDomain ν α (f - g) := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Markovian contraction: `f ∈ MemFractionalDirichletDomain ν α` implies `|f|` is too. -/
theorem MemFractionalDirichletDomain.abs {ν : Measure E} [BorelSpace E]
    [SecondCountableTopology E] {α : ℝ} {f : E → ℝ} (hf : MemFractionalDirichletDomain ν α f) :
    MemFractionalDirichletDomain ν α (fun x ↦ |f x|) := by
  have ha : AEStronglyMeasurable (fun x ↦ |f x|) ν := hf.1.norm
  refine ⟨ha, hf.2.mono' (aemeasurable_div_norm_sub_rpow ((ha.comp_fst.sub ha.comp_snd).pow 2) _)
    (ae_of_all _ fun z ↦ ?_)⟩
  have hk := Real.rpow_nonneg (norm_nonneg (z.1 - z.2)) ((Module.finrank ℝ E : ℝ) + α)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hk)]
  exact div_le_div_of_nonneg_right (by
    rw [← sq_abs (|f z.1| - |f z.2|), ← sq_abs (f z.1 - f z.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (f z.1) (f z.2)) 2) hk

/-- Left additivity of the fractional Dirichlet form on its domain. -/
theorem fractionalDirichletForm_add_left {ν : Measure E} [BorelSpace E]
    [SecondCountableTopology E] {α : ℝ} {f₁ f₂ g : E → ℝ}
    (hf₁ : MemFractionalDirichletDomain ν α f₁) (hf₂ : MemFractionalDirichletDomain ν α f₂)
    (hg : MemFractionalDirichletDomain ν α g) : fractionalDirichletForm ν α (f₁ + f₂) g =
      fractionalDirichletForm ν α f₁ g + fractionalDirichletForm ν α f₂ g := by
  rw [fractionalDirichletForm_def, fractionalDirichletForm_def, fractionalDirichletForm_def,
    show (fun z : E × E ↦ ((f₁ + f₂) z.1 - (f₁ + f₂) z.2) * (g z.1 - g z.2) /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) = fun z ↦
        (f₁ z.1 - f₁ z.2) * (g z.1 - g z.2) / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α) +
        (f₂ z.1 - f₂ z.2) * (g z.1 - g z.2) / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α) by
      ext z; simp only [Pi.add_apply]; ring,
    integral_add (hf₁.integrable_bilinear hg) (hf₂.integrable_bilinear hg)]; ring

/-- Right additivity of the fractional Dirichlet form on its domain. -/
theorem fractionalDirichletForm_add_right {ν : Measure E} [BorelSpace E]
    [SecondCountableTopology E] {α : ℝ} {f g₁ g₂ : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) (hg₁ : MemFractionalDirichletDomain ν α g₁)
    (hg₂ : MemFractionalDirichletDomain ν α g₂) : fractionalDirichletForm ν α f (g₁ + g₂) =
      fractionalDirichletForm ν α f g₁ + fractionalDirichletForm ν α f g₂ := by
  rw [fractionalDirichletForm_comm, fractionalDirichletForm_add_left hg₁ hg₂ hf,
    fractionalDirichletForm_comm, fractionalDirichletForm_comm ν α g₂ f]

/-- Parallelogram upper bound for sums: `D(f + g, f + g) ≤ 2 (D(f, f) + D(g, g))`. -/
theorem fractionalDirichletForm_add_le {ν : Measure E} [BorelSpace E] [SecondCountableTopology E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {f g : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) (hg : MemFractionalDirichletDomain ν α g) :
    fractionalDirichletForm ν α (f + g) (f + g) ≤
      2 * (fractionalDirichletForm ν α f f + fractionalDirichletForm ν α g g) := by
  have hsub := fractionalDirichletForm_self_nonneg ν hα0 hα2 (f + -g)
  have hexp : ∀ h : E → ℝ, MemFractionalDirichletDomain ν α h →
      fractionalDirichletForm ν α (f + h) (f + h) = fractionalDirichletForm ν α f f +
        2 * fractionalDirichletForm ν α f h + fractionalDirichletForm ν α h h := fun h hh ↦ by
    rw [fractionalDirichletForm_add_left hf hh (hf.add hh),
      fractionalDirichletForm_add_right hf hf hh, fractionalDirichletForm_add_right hh hf hh,
      fractionalDirichletForm_comm ν α h f]; ring
  have h1 := hexp g hg; have h2 := hexp (-g) hg.neg
  rw [fractionalDirichletForm_neg_right, fractionalDirichletForm_neg_self] at h2; linarith

/-- Parallelogram upper bound for differences: `D(f - g, f - g) ≤ 2 (D(f, f) + D(g, g))`. -/
theorem fractionalDirichletForm_sub_le {ν : Measure E} [BorelSpace E] [SecondCountableTopology E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {f g : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) (hg : MemFractionalDirichletDomain ν α g) :
    fractionalDirichletForm ν α (f - g) (f - g) ≤
      2 * (fractionalDirichletForm ν α f f + fractionalDirichletForm ν α g g) := by
  simpa [sub_eq_add_neg, fractionalDirichletForm_neg_self] using
    fractionalDirichletForm_add_le hα0 hα2 hf hg.neg
end FormBasic

private lemma norm_sub_rpow_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (s : ℝ) (x y : E) :
    (‖x - y‖ ^ s)⁻¹ = r ^ (-s) * (‖r⁻¹ • x - r⁻¹ • y‖ ^ s)⁻¹ := by
  rw [show ‖x - y‖ = r * ‖r⁻¹ • x - r⁻¹ • y‖ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul],
    Real.mul_rpow hr.le (norm_nonneg _), mul_inv, Real.rpow_neg hr.le]

private lemma prod_inv_smul_measurableEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r : ℝ} (hr : 0 < r) :
    MeasurableEmbedding (Prod.map (r⁻¹ • · : E → E) (r⁻¹ • · : E → E)) :=
  let u := (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit
  ((Homeomorph.smul u).toMeasurableEquiv.prodCongr
    (Homeomorph.smul u).toMeasurableEquiv).measurableEmbedding

section Symmetries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
/-- Translation invariance of the fractional Dirichlet form under an additive Haar measure. -/
theorem fractionalDirichletForm_comp_sub (α : ℝ) (f g : E → ℝ) (x₀ : E) :
    fractionalDirichletForm ν α (fun x ↦ f (x - x₀)) (fun x ↦ g (x - x₀)) =
      fractionalDirichletForm ν α f g := by
  rw [fractionalDirichletForm_def, fractionalDirichletForm_def]; congr 1
  let Φ : E × E → ℝ := fun w ↦
    (f w.1 - f w.2) * (g w.1 - g w.2) / ‖w.1 - w.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)
  rw [show (fun z : E × E ↦ (f (z.1 - x₀) - f (z.2 - x₀)) * (g (z.1 - x₀) - g (z.2 - x₀)) /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) = fun z ↦ Φ (Prod.map (· - x₀) (· - x₀) z)
      by ext ⟨x, y⟩; simp [Φ, sub_sub_sub_cancel_right]]
  exact ((measurePreserving_sub_right ν x₀).prod (measurePreserving_sub_right ν x₀)).integral_comp
    ((MeasurableEquiv.subRight x₀).prodCongr (MeasurableEquiv.subRight x₀)).measurableEmbedding Φ

/-- Translation invariance of the fractional Dirichlet domain under an additive Haar measure. -/
theorem MemFractionalDirichletDomain.comp_sub {α : ℝ} {f : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) (x₀ : E) :
    MemFractionalDirichletDomain ν α (fun x ↦ f (x - x₀)) := by
  have hmp1 := measurePreserving_sub_right ν x₀
  refine ⟨hf.1.comp_quasiMeasurePreserving hmp1.quasiMeasurePreserving, ?_⟩
  rw [show (fun z : E × E ↦ (f (z.1 - x₀) - f (z.2 - x₀)) ^ 2 /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) =
      (fun w : E × E ↦ (f w.1 - f w.2) ^ 2 / ‖w.1 - w.2‖ ^ ((Module.finrank ℝ E : ℝ) + α)) ∘
        Prod.map (· - x₀) (· - x₀) by ext ⟨x, y⟩; simp [sub_sub_sub_cancel_right],
    (hmp1.prod hmp1).integrable_comp_emb
      ((MeasurableEquiv.subRight x₀).prodCongr (MeasurableEquiv.subRight x₀)).measurableEmbedding]
  exact hf.2

private lemma map_prod_inv_smul_addHaar (ν : Measure E) [ν.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    (ν.prod ν).map (Prod.map (r⁻¹ • ·) (r⁻¹ • ·)) =
      ENNReal.ofReal (r ^ (2 * Module.finrank ℝ E)) • (ν.prod ν) := by
  have hmap1 : ν.map (r⁻¹ • ·) = ENNReal.ofReal (r ^ Module.finrank ℝ E) • ν := by
    rw [Measure.map_addHaar_smul ν (inv_ne_zero hr.ne'), inv_pow, inv_inv,
      abs_of_pos (pow_pos hr _)]
  rw [← Measure.map_prod_map ν ν (measurable_const_smul r⁻¹) (measurable_const_smul r⁻¹),
    hmap1, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← pow_add, two_mul]

/-- Exact dilation scaling: for `r > 0`, `D(f(r⁻¹ • ·), g(r⁻¹ • ·)) = r^{d - α} D(f, g)`. -/
theorem fractionalDirichletForm_comp_smul (α : ℝ) (f g : E → ℝ) {r : ℝ} (hr : 0 < r) :
    fractionalDirichletForm ν α (fun x ↦ f (r⁻¹ • x)) (fun x ↦ g (r⁻¹ • x)) =
      r ^ ((Module.finrank ℝ E : ℝ) - α) * fractionalDirichletForm ν α f g := by
  rw [fractionalDirichletForm_def, fractionalDirichletForm_def]; set d := Module.finrank ℝ E
  let Φ : E × E → ℝ := fun w ↦ (f w.1 - f w.2) * (g w.1 - g w.2) / ‖w.1 - w.2‖ ^ ((d : ℝ) + α)
  rw [show (fun z : E × E ↦ (f (r⁻¹ • z.1) - f (r⁻¹ • z.2)) *
        (g (r⁻¹ • z.1) - g (r⁻¹ • z.2)) / ‖z.1 - z.2‖ ^ ((d : ℝ) + α)) =
        fun z : E × E ↦ r ^ (-((d : ℝ) + α)) * Φ (Prod.map (r⁻¹ • ·) (r⁻¹ • ·) z) by
      ext ⟨x, y⟩; simp only [Φ, Prod.map_apply, div_eq_mul_inv]
      rw [norm_sub_rpow_inv_smul hr ((d : ℝ) + α) x y]; ring,
    integral_const_mul, ← (prod_inv_smul_measurableEmbedding hr).integral_map Φ,
    map_prod_inv_smul_addHaar ν hr, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), smul_eq_mul,
    show (1 / 2) * fractionalKernelConst d α *
      (r ^ (-((d : ℝ) + α)) * (r ^ (2 * d) * ∫ w, Φ w ∂(ν.prod ν))) =
      (r ^ (-((d : ℝ) + α)) * r ^ (2 * d)) *
        ((1 / 2) * fractionalKernelConst d α * ∫ w, Φ w ∂(ν.prod ν)) by ring,
    ← Real.rpow_natCast r (2 * d), ← Real.rpow_add hr]
  congr 2; push_cast; ring

/-- Forward dilation scaling: for `r > 0`, `D(f(r • ·), g(r • ·)) = r^{α - d} D(f, g)`. -/
theorem fractionalDirichletForm_comp_pos_smul (α : ℝ) (f g : E → ℝ) {r : ℝ} (hr : 0 < r) :
    fractionalDirichletForm ν α (fun x ↦ f (r • x)) (fun x ↦ g (r • x)) =
      r ^ (α - (Module.finrank ℝ E : ℝ)) * fractionalDirichletForm ν α f g := by
  have h := fractionalDirichletForm_comp_smul (ν := ν) α f g (inv_pos.mpr hr)
  simp only [inv_inv] at h; rw [h, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_sub]

/-- Dilation invariance of the fractional Dirichlet domain under `x ↦ r⁻¹ • x` (`r > 0`). -/
theorem MemFractionalDirichletDomain.comp_inv_smul {α : ℝ} {f : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) {r : ℝ} (hr : 0 < r) :
    MemFractionalDirichletDomain ν α (fun x ↦ f (r⁻¹ • x)) := by
  refine ⟨hf.1.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul ν (inv_ne_zero hr.ne')), ?_⟩
  set d := Module.finrank ℝ E
  let Ψ : E × E → ℝ := fun w ↦ (f w.1 - f w.2) ^ 2 / ‖w.1 - w.2‖ ^ ((d : ℝ) + α)
  rw [show (fun z : E × E ↦ (f (r⁻¹ • z.1) - f (r⁻¹ • z.2)) ^ 2 / ‖z.1 - z.2‖ ^ ((d : ℝ) + α)) =
        fun z : E × E ↦ r ^ (-((d : ℝ) + α)) * (Ψ ∘ Prod.map (r⁻¹ • ·) (r⁻¹ • ·)) z by
      ext ⟨x, y⟩; simp only [Function.comp_apply, Ψ, Prod.map_apply, div_eq_mul_inv]
      rw [norm_sub_rpow_inv_smul hr ((d : ℝ) + α) x y]; ring]
  refine Integrable.const_mul (((prod_inv_smul_measurableEmbedding hr).integrable_map_iff
    (g := Ψ)).mp ?_) _
  rw [map_prod_inv_smul_addHaar ν hr]; exact hf.2.smul_measure ENNReal.ofReal_ne_top

/-- Dilation invariance of the fractional Dirichlet domain under `x ↦ r • x` (`r > 0`). -/
theorem MemFractionalDirichletDomain.comp_smul {α : ℝ} {f : E → ℝ}
    (hf : MemFractionalDirichletDomain ν α f) {r : ℝ} (hr : 0 < r) :
    MemFractionalDirichletDomain ν α (fun x ↦ f (r • x)) := by
  simpa using hf.comp_inv_smul (inv_pos.mpr hr)

/-- Non-tautology witness: `x ↦ ‖x‖` is not in `MemFractionalDirichletDomain ν α` (`0 < α ≤ 2`). -/
theorem not_memFractionalDirichletDomain_norm [Nontrivial E] {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ¬ MemFractionalDirichletDomain ν α (fun x ↦ ‖x‖) := by
  intro h; set d := Module.finrank ℝ E; obtain ⟨x, hx_int⟩ := h.2.prod_right_ae.exists
  let R : ℝ := 2 * (‖x‖ + 1); have hR : 0 < R := by positivity
  let C : ℝ := 4 * (2 : ℝ) ^ ((d : ℝ) + α)
  have hC : 0 < C := mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)
  have htail : IntegrableOn (fun y : E ↦ ‖y‖ ^ (2 - ((d : ℝ) + α))) (closedBall 0 R)ᶜ ν := by
    refine (hx_int.integrableOn.const_mul C).mono'
      (measurable_norm.pow_const _).aestronglyMeasurable
      ((ae_restrict_mem isClosed_closedBall.measurableSet.compl).mono fun y hy ↦ ?_)
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
    have hy0 : 0 < ‖y‖ := by linarith [norm_nonneg x]
    have hxy : 0 < ‖x - y‖ := by linarith [sub_norm_le_norm_sub x y, norm_nonneg x]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
    calc ‖y‖ ^ (2 - ((d : ℝ) + α)) = C * ((2⁻¹ * ‖y‖) ^ 2 / (2 * ‖y‖) ^ ((d : ℝ) + α)) := by
          simp only [C]; rw [Real.mul_rpow two_pos.le hy0.le, Real.rpow_sub hy0, Real.rpow_two]
          field_simp [(Real.rpow_pos_of_pos two_pos ((d : ℝ) + α)).ne',
            (Real.rpow_pos_of_pos hy0 ((d : ℝ) + α)).ne']; ring
      _ ≤ C * ((‖x‖ - ‖y‖) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + α)) := mul_le_mul_of_nonneg_left
          (div_le_div₀ (sq_nonneg _) (by nlinarith) (Real.rpow_pos_of_pos hxy _)
            (Real.rpow_le_rpow hxy.le (by linarith [norm_sub_le x y]) (by positivity))) hC.le
  linarith [(TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := ν) hR).mp htail]
end Symmetries

section RadialCutoff
/-- Radial piecewise-linear cutoff `max 0 (min 1 (2 - ‖x‖ / l))` (`1` on `closedBall 0 l`, `0`
outside `ball 0 (2 * l)`). -/
def radialCutoff {E : Type*} [Norm E] (l : ℝ) (x : E) : ℝ := max 0 (min 1 (2 - ‖x‖ / l))

lemma radialCutoff_def {E : Type*} [Norm E] (l : ℝ) (x : E) :
    radialCutoff l x = max 0 (min 1 (2 - ‖x‖ / l)) := rfl

@[simp] lemma radialCutoff_nonneg {E : Type*} [Norm E] (l : ℝ) (x : E) : 0 ≤ radialCutoff l x :=
  le_max_left _ _

@[simp] lemma radialCutoff_le_one {E : Type*} [Norm E] (l : ℝ) (x : E) : radialCutoff l x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma radialCutoff_eq_one_of_norm_le {E : Type*} [Norm E] {l : ℝ} (hl : 0 < l)
    {x : E} (hx : ‖x‖ ≤ l) : radialCutoff l x = 1 := by
  rw [radialCutoff_def, min_eq_left (by linarith [(div_le_one hl).mpr hx]),
    max_eq_right zero_le_one]

lemma radialCutoff_eq_one_of_mem_ball {E : Type*} [SeminormedAddCommGroup E] {l : ℝ} (hl : 0 < l)
    {x : E} (hx : x ∈ ball (0 : E) l) : radialCutoff l x = 1 :=
  radialCutoff_eq_one_of_norm_le hl (mem_ball_zero_iff.mp hx).le

lemma radialCutoff_eq_zero_of_le_norm {E : Type*} [Norm E] {l : ℝ} (hl : 0 < l)
    {x : E} (hx : 2 * l ≤ ‖x‖) : radialCutoff l x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith [(le_div_iff₀ hl).mpr hx]))

lemma radialCutoff_eq_zero_of_notMem_ball {E : Type*} [SeminormedAddCommGroup E]
    {l : ℝ} (hl : 0 < l) {x : E} (hx : x ∉ ball (0 : E) (2 * l)) : radialCutoff l x = 0 :=
  radialCutoff_eq_zero_of_le_norm hl (by rwa [mem_ball_zero_iff, not_lt] at hx)

lemma radialCutoff_eq_of_mem_annulus {E : Type*} [Norm E] {l : ℝ} (hl : 0 < l) {x : E}
    (hlo : l ≤ ‖x‖) (hhi : ‖x‖ ≤ 2 * l) : radialCutoff l x = 2 - ‖x‖ / l := by
  rw [radialCutoff_def, min_eq_right (by linarith [(one_le_div hl).mpr hlo]),
    max_eq_right (by linarith [(div_le_iff₀ hl).mpr hhi])]

lemma sub_div_le_radialCutoff {E : Type*} [Norm E] {l : ℝ} (hl : 0 < l) {x : E}
    (hlo : l ≤ ‖x‖) (hhi : ‖x‖ ≤ 2 * l) : 2 - ‖x‖ / l ≤ radialCutoff l x :=
  (radialCutoff_eq_of_mem_annulus hl hlo hhi).ge

lemma radialCutoff_mono_radius {E : Type*} [Norm E] {l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (h : l₁ ≤ l₂) (x : E) : radialCutoff l₁ x ≤ radialCutoff l₂ x := by
  rcases le_or_gt 0 ‖x‖ with hx | hx
  · exact max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_left
      (div_le_div_of_nonneg_left hx hl₁ h) 2))
  · rw [radialCutoff_def, radialCutoff_def,
      min_eq_left (by linarith [div_neg_of_neg_of_pos hx hl₁]),
      min_eq_left (by linarith [div_neg_of_neg_of_pos hx (hl₁.trans_le h)])]

lemma radialCutoff_scale {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℝ} (hl : 0 < l) (x : E) : radialCutoff l x = radialCutoff 1 (l⁻¹ • x) := by
  simp only [radialCutoff_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le), div_one,
    inv_mul_eq_div]

lemma radialCutoff_comp_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l r : ℝ} (hr : 0 < r) (x : E) : radialCutoff l (r • x) = radialCutoff (l / r) x := by
  simp only [radialCutoff_def, norm_smul, Real.norm_of_nonneg hr.le, div_div_eq_mul_div,
    mul_comm r ‖x‖]

lemma radialCutoff_mul_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c l : ℝ} (hc : 0 < c) (x : E) : radialCutoff (c * l) (c • x) = radialCutoff l x := by
  rw [radialCutoff_comp_smul hc, mul_div_cancel_left₀ l hc.ne']

lemma abs_radialCutoff_sub_le {E : Type*} [SeminormedAddCommGroup E] {l : ℝ} (hl : 0 < l)
    (x y : E) : |radialCutoff l x - radialCutoff l y| ≤ ‖x - y‖ / l := by
  have h1 : |radialCutoff l x - radialCutoff l y| ≤
      |min (1 : ℝ) (2 - ‖x‖ / l) - min 1 (2 - ‖y‖ / l)| := by
    rw [radialCutoff_def, radialCutoff_def, max_comm (0 : ℝ), max_comm (0 : ℝ)]
    exact abs_max_sub_max_le_abs _ _ 0
  have h2 : ∀ a b : ℝ, |min (1 : ℝ) a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rw [show min (1 : ℝ) a - min 1 b = -(max (-a) (-1) - max (-b) (-1)) by
      rw [max_neg_neg, max_neg_neg, min_comm a 1, min_comm b 1]; ring, abs_neg]
    simpa [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm] using abs_max_sub_max_le_abs (-a) (-b) (-1)
  refine h1.trans ((h2 _ _).trans ?_)
  rw [show (2 - ‖x‖ / l) - (2 - ‖y‖ / l) = -(‖x‖ - ‖y‖) / l by ring, abs_div, abs_neg,
    abs_of_pos hl]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hl.le

/-- `radialCutoff l` is `l⁻¹`-Lipschitz for every `l > 0`. -/
theorem lipschitzWith_radialCutoff {E : Type*} [SeminormedAddCommGroup E] {l : ℝ} (hl : 0 < l) :
    LipschitzWith (Real.toNNReal l⁻¹) (radialCutoff (E := E) l) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hl.le), inv_mul_eq_div]
    exact abs_radialCutoff_sub_le hl x y

lemma continuous_radialCutoff {E : Type*} [SeminormedAddCommGroup E] (l : ℝ) :
    Continuous (radialCutoff (E := E) l) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_norm.div_const l)))

/-- On a proper space, `radialCutoff l` has compact support for every `l > 0`. -/
theorem hasCompactSupport_radialCutoff {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {l : ℝ} (hl : 0 < l) : HasCompactSupport (radialCutoff (E := E) l) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * l)) fun x hx ↦
    by_contra fun h ↦ hx (radialCutoff_eq_zero_of_le_norm hl
      (not_le.mp (by rwa [mem_closedBall_zero_iff] at h)).le)

lemma radialCutoff_le_indicator_ball {E : Type*} [SeminormedAddCommGroup E] {l : ℝ} (hl : 0 < l)
    (x : E) : radialCutoff l x ≤ (ball (0 : E) (2 * l)).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ ball (0 : E) (2 * l) <;> simp [hx, radialCutoff_eq_zero_of_notMem_ball hl]

lemma indicator_ball_le_radialCutoff {E : Type*} [SeminormedAddCommGroup E] {l : ℝ} (hl : 0 < l)
    (x : E) : (ball (0 : E) l).indicator (fun _ ↦ (1 : ℝ)) x ≤ radialCutoff l x := by
  by_cases hx : x ∈ ball (0 : E) l <;> simp [hx, radialCutoff_eq_one_of_mem_ball hl]
end RadialCutoff

section RadialCutoffEnergy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
/-- Every compactly supported Lipschitz function on a nontrivial finite-dimensional real normed
space lies in `MemFractionalDirichletDomain ν α` for `0 < α < 2`. -/
theorem memFractionalDirichletDomain_of_lipschitzWith_of_hasCompactSupport [Nontrivial E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {K : NNReal} {f : E → ℝ}
    (hlip : LipschitzWith K f) (hsupp : HasCompactSupport f) :
    MemFractionalDirichletDomain ν α f := by
  set d := Module.finrank ℝ E; refine ⟨hlip.continuous.aestronglyMeasurable, ?_⟩
  obtain ⟨R, hRsub⟩ := hsupp.isBounded.subset_ball (0 : E)
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hlip.continuous
  have hf_zero : ∀ x, x ∉ ball (0 : E) R → f x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun htx ↦ hx (hRsub htx)
  let S : Set (E × E) := ball (0 : E) R ×ˢ (Set.univ : Set E)
  let Φ : E × E → ℝ := fun z ↦ (f z.1 - f z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((d : ℝ) + α)
  let G : E × E → ℝ := S.indicator Φ
  have hΦ_meas : AEStronglyMeasurable Φ (ν.prod ν) := aemeasurable_div_norm_sub_rpow
    (((hlip.continuous.comp continuous_fst).sub
      (hlip.continuous.comp continuous_snd)).pow 2).aestronglyMeasurable _
  have hG_meas : AEStronglyMeasurable G (ν.prod ν) :=
    hΦ_meas.indicator (measurableSet_ball.prod MeasurableSet.univ)
  have hG_int : Integrable G (ν.prod ν) := by
    refine ⟨hG_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦
      indicator_nonneg (fun z _ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
        z)).mpr ?_⟩
    let Cnear : ℝ≥0∞ := ∫⁻ y in ball (0 : E) 1,
      ENNReal.ofReal ((K : ℝ) ^ 2 * ‖y‖ ^ (2 - ((d : ℝ) + α))) ∂ν
    let Cfar : ℝ≥0∞ := ∫⁻ y in (closedBall (0 : E) 1)ᶜ,
      ENNReal.ofReal ((2 * M) ^ 2 * ‖y‖ ^ (-((d : ℝ) + α))) ∂ν
    have hlt : ∀ {t : Set E} {g : E → ℝ}, (∀ y, 0 ≤ g y) → IntegrableOn g t ν →
        (∫⁻ y in t, ENNReal.ofReal (g y) ∂ν) < ∞ := fun hnn h ↦
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mp h.hasFiniteIntegral
    have hCnear_lt : Cnear < ∞ := hlt (fun y ↦ mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _)) ((TauCeti.integrableOn_norm_rpow_ball (mu := ν)
      (s := 2 - ((d : ℝ) + α)) (by linarith) (R := 1)).const_mul ((K : ℝ) ^ 2))
    have hCfar_lt : Cfar < ∞ := hlt (fun y ↦ mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (mu := ν) (s := -((d : ℝ) + α)) one_pos).mpr (by linarith)).const_mul ((2 * M) ^ 2))
    rw [lintegral_prod _ hG_meas.aemeasurable.ennreal_ofReal]
    have hslice : ∀ x : E, ∫⁻ y : E, ENNReal.ofReal (G (x, y)) ∂ν ≤
        (ball (0 : E) R).indicator (fun _ ↦ Cnear + Cfar) x := fun x ↦ by
      by_cases hx : x ∈ ball (0 : E) R
      · simp_rw [show ∀ y : E, G (x, y) = Φ (x, y) from fun y ↦
          indicator_of_mem (show (x, y) ∈ S from ⟨hx, trivial⟩) Φ, indicator_of_mem hx]
        rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := 1))]
        have hshift : ∀ (c s : ℝ) {t : Set E}, MeasurableSet ((· + x) ⁻¹' t) →
            ∫⁻ y in t, ENNReal.ofReal (c * ‖x - y‖ ^ s) ∂ν =
              ∫⁻ z in (· + x) ⁻¹' t, ENNReal.ofReal (c * ‖z‖ ^ s) ∂ν := fun c s {t} ht ↦ by
          rw [← (measurePreserving_add_right ν x).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding]
          exact setLIntegral_congr_fun ht fun z _ ↦ by rw [sub_add_cancel_right, norm_neg]
        refine add_le_add ((setLIntegral_mono_ae
            (g := fun y ↦ ENNReal.ofReal ((K : ℝ) ^ 2 * ‖x - y‖ ^ (2 - ((d : ℝ) + α))))
            (by fun_prop) (ae_of_all _ fun y _ ↦ ENNReal.ofReal_le_ofReal ?_)).trans ?_)
          ((setLIntegral_mono_ae
            (g := fun y ↦ ENNReal.ofReal ((2 * M) ^ 2 * ‖x - y‖ ^ (-((d : ℝ) + α))))
            (by fun_prop) (ae_of_all _ fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)).trans ?_)
        · rcases eq_or_ne x y with rfl | hxy
          · simp only [Φ, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              zero_div]; exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
          · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
            have hlip_sq : (f x - f y) ^ 2 ≤ (K : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
              rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
                (by simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul x y) 2
            exact (div_le_div_of_nonneg_right hlip_sq (Real.rpow_nonneg hpos.le _)).trans_eq
              (by rw [mul_div_assoc, ← Real.rpow_two ‖x - y‖, ← Real.rpow_sub hpos])
        · have hpre : (· + x) ⁻¹' ball x 1 = ball (0 : E) 1 := by ext z; simp [mem_ball]
          rw [hshift _ _ (by rw [hpre]; exact measurableSet_ball), hpre]
        · have hdiff : (f x - f y) ^ 2 ≤ (2 * M) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub (f x) (f y)).trans (by
              have hxM : |f x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
              have hyM : |f y| ≤ M := by simpa [Real.norm_eq_abs] using hM y
              linarith)) 2
          have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le one_pos
            (by rwa [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy)
          exact (div_le_div_of_nonneg_right hdiff (Real.rpow_nonneg hpos.le _)).trans_eq
            (by rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le])
        · have hpre : (· + x) ⁻¹' (closedBall x 1)ᶜ = (closedBall (0 : E) 1)ᶜ := by
            ext z; simp [mem_closedBall]
          rw [Measure.restrict_congr_set (ν.addHaar_closedBall_ae_eq_ball x 1).symm.compl,
            hshift _ _ (by rw [hpre]; exact isClosed_closedBall.measurableSet.compl), hpre]
      · simp [show ∀ y : E, G (x, y) = 0 from fun y ↦
          indicator_of_notMem (show (x, y) ∉ S from fun h ↦ hx h.1) Φ, hx]
    exact (lintegral_mono hslice).trans_lt (by
      rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hCnear_lt, hCfar_lt⟩) measure_ball_lt_top)
  refine (hG_int.add ((Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr hG_int)).mono' hΦ_meas
    (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  have hΦ_nn : 0 ≤ Φ (x, y) := div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hΦ_sym : Φ (y, x) = Φ (x, y) := by simp only [Φ, norm_sub_rev]; ring_nf
  rw [Real.norm_of_nonneg hΦ_nn]
  simp only [Pi.add_apply, Function.comp_apply, Prod.swap_prod_mk, G]
  by_cases hx : x ∈ ball (0 : E) R <;> by_cases hy : y ∈ ball (0 : E) R
  · simp only [indicator_of_mem (show (x, y) ∈ S from ⟨hx, trivial⟩),
      indicator_of_mem (show (y, x) ∈ S from ⟨hy, trivial⟩), hΦ_sym]; linarith
  · simp [show (x, y) ∈ S from ⟨hx, trivial⟩, show (y, x) ∉ S from fun h ↦ hy h.1]
  · simp [show (x, y) ∉ S from fun h ↦ hx h.1, show (y, x) ∈ S from ⟨hy, trivial⟩, hΦ_sym]
  · simp [S, hx, hy, Φ, hf_zero x hx, hf_zero y hy]

/-- Compactly supported `C^n` (`n ≠ 0`, e.g. `C^1` or `C^∞`) functions lie in the domain. -/
theorem memFractionalDirichletDomain_of_contDiff_of_hasCompactSupport [Nontrivial E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {n : WithTop ℕ∞} (hn : n ≠ 0) {f : E → ℝ}
    (hf : ContDiff ℝ n f) (hsupp : HasCompactSupport f) : MemFractionalDirichletDomain ν α f :=
  let ⟨_, hK⟩ := hf.lipschitzWith_of_hasCompactSupport hsupp hn
  memFractionalDirichletDomain_of_lipschitzWith_of_hasCompactSupport hα0 hα2 hK hsupp

/-- `radialCutoff l` (`l > 0`) lies in `MemFractionalDirichletDomain ν α` (`0 < α < 2`). -/
theorem memFractionalDirichletDomain_radialCutoff [Nontrivial E]
    {α l : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hl : 0 < l) :
    MemFractionalDirichletDomain ν α (radialCutoff l) :=
  memFractionalDirichletDomain_of_lipschitzWith_of_hasCompactSupport hα0 hα2
    (lipschitzWith_radialCutoff hl) (hasCompactSupport_radialCutoff hl)

/-- Exact energy scaling: `D(radialCutoff l, radialCutoff l) = l^{d - α} D(radialCutoff 1, ·)`. -/
theorem fractionalDirichletForm_radialCutoff_eq (α : ℝ) {l : ℝ} (hl : 0 < l) :
    fractionalDirichletForm ν α (radialCutoff l) (radialCutoff l) = l ^ ((Module.finrank ℝ E : ℝ) -
      α) * fractionalDirichletForm ν α (radialCutoff 1) (radialCutoff 1) := by
  rw [show radialCutoff (E := E) l = fun x ↦ radialCutoff 1 (l⁻¹ • x) from
    funext (radialCutoff_scale hl),
    fractionalDirichletForm_comp_smul α (radialCutoff 1) (radialCutoff 1) hl]

/-- On a nontrivial space, `radialCutoff 1` has strictly positive fractional Dirichlet energy for
`0 < α < 2`. -/
theorem fractionalDirichletForm_radialCutoff_one_pos [Nontrivial E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < fractionalDirichletForm ν α (radialCutoff 1) (radialCutoff 1) := by
  rw [fractionalDirichletForm_def]; set d := Module.finrank ℝ E
  refine mul_pos (by have := fractionalKernelConst_pos d hα0 hα2; positivity) ?_
  let U : Set (E × E) := ball 0 1 ×ˢ (ball 0 3 \ closedBall 0 2)
  have hU_open : IsOpen U := isOpen_ball.prod (isOpen_ball.sdiff isClosed_closedBall)
  have hU_ne : U.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine (nonempty_ball.mpr one_pos).prod ⟨((5 / 2 : ℝ) * ‖v‖⁻¹) • v, ?_, ?_⟩ <;>
      simp [norm_smul, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)] <;> norm_num
  have hU_lt : (ν.prod ν) U < ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_ball_lt_top
      ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top)
  have hint : Integrable (fun z : E × E ↦
      (radialCutoff 1 z.1 - radialCutoff 1 z.2) * (radialCutoff 1 z.1 - radialCutoff 1 z.2) /
        ‖z.1 - z.2‖ ^ ((d : ℝ) + α)) (ν.prod ν) := by
    simpa [sq] using
      (memFractionalDirichletDomain_radialCutoff (ν := ν) hα0 hα2 one_pos).integrable_energy
  calc (0 : ℝ) < (ν.prod ν).real U * (4 : ℝ) ^ (-((d : ℝ) + α)) :=
        mul_pos (ENNReal.toReal_pos (hU_open.measure_pos (ν.prod ν) hU_ne).ne' hU_lt.ne)
          (Real.rpow_pos_of_pos (by norm_num) _)
    _ = ∫ _ in U, (4 : ℝ) ^ (-((d : ℝ) + α)) ∂(ν.prod ν) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ z in U, (radialCutoff 1 z.1 - radialCutoff 1 z.2) *
          (radialCutoff 1 z.1 - radialCutoff 1 z.2) / ‖z.1 - z.2‖ ^ ((d : ℝ) + α) ∂(ν.prod ν) := by
        refine setIntegral_mono_on (integrableOn_const hU_lt.ne) hint.integrableOn
          hU_open.measurableSet fun ⟨x, y⟩ ⟨hx, hy1, hy2⟩ ↦ ?_
        have hfx := radialCutoff_eq_one_of_mem_ball one_pos hx
        rw [mem_ball_zero_iff] at hx hy1; rw [mem_closedBall_zero_iff, not_le] at hy2
        rw [hfx, radialCutoff_eq_zero_of_le_norm one_pos (by linarith), sub_zero, mul_one,
          Real.rpow_neg (by norm_num), one_div]
        have hxy : 0 < ‖x - y‖ := by linarith [sub_norm_le_norm_sub x y]
        exact inv_anti₀ (Real.rpow_pos_of_pos hxy _) (Real.rpow_le_rpow hxy.le
          ((norm_sub_le x y).trans (by linarith)) (by positivity))
    _ ≤ ∫ z : E × E, (radialCutoff 1 z.1 - radialCutoff 1 z.2) *
          (radialCutoff 1 z.1 - radialCutoff 1 z.2) / ‖z.1 - z.2‖ ^ ((d : ℝ) + α) ∂(ν.prod ν) :=
        setIntegral_le_integral hint (ae_of_all _ fun z ↦
          div_nonneg (mul_self_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
end RadialCutoffEnergy

section HardySobolevDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
/-- Predicate asserting that `ν` satisfies the fractional Hardy inequality of order `α` with
constant `C_H` on a function domain `𝒟`. -/
def SatisfiesFractionalHardy (ν : Measure E) (α : ℝ) (𝒟 : Set (E → ℝ)) (C_H : ℝ) : Prop :=
  ∀ f ∈ 𝒟, Integrable (fun x ↦ f x ^ 2 / ‖x‖ ^ α) ν ∧
    ∫ x, f x ^ 2 / ‖x‖ ^ α ∂ν ≤ C_H * fractionalDirichletForm ν α f f

lemma satisfiesFractionalHardy_def (ν : Measure E) (α : ℝ) (𝒟 : Set (E → ℝ)) (C_H : ℝ) :
    SatisfiesFractionalHardy ν α 𝒟 C_H = (∀ f ∈ 𝒟, Integrable (fun x ↦ f x ^ 2 / ‖x‖ ^ α) ν ∧
      ∫ x, f x ^ 2 / ‖x‖ ^ α ∂ν ≤ C_H * fractionalDirichletForm ν α f f) := rfl

@[simp, grind =] lemma satisfiesFractionalHardy_iff (ν : Measure E) (α : ℝ)
    (𝒟 : Set (E → ℝ)) (C_H : ℝ) :
    SatisfiesFractionalHardy ν α 𝒟 C_H ↔ ∀ f ∈ 𝒟, Integrable (fun x ↦ f x ^ 2 / ‖x‖ ^ α) ν ∧
      ∫ x, f x ^ 2 / ‖x‖ ^ α ∂ν ≤ C_H * fractionalDirichletForm ν α f f := Iff.rfl

lemma SatisfiesFractionalHardy.mono_domain {ν : Measure E} {α C_H : ℝ}
    {𝒟₁ 𝒟₂ : Set (E → ℝ)} (h : SatisfiesFractionalHardy ν α 𝒟₂ C_H) (hsub : 𝒟₁ ⊆ 𝒟₂) :
    SatisfiesFractionalHardy ν α 𝒟₁ C_H := fun f hf ↦ h f (hsub hf)

lemma SatisfiesFractionalHardy.mono_const {ν : Measure E} {α C₁ C₂ : ℝ} {𝒟 : Set (E → ℝ)}
    (hα0 : 0 < α) (hα2 : α < 2) (h : SatisfiesFractionalHardy ν α 𝒟 C₁) (hle : C₁ ≤ C₂) :
    SatisfiesFractionalHardy ν α 𝒟 C₂ := fun f hf ↦
  ⟨(h f hf).1, (h f hf).2.trans (mul_le_mul_of_nonneg_right hle
    (fractionalDirichletForm_self_nonneg ν hα0 hα2 f))⟩

/-- Predicate asserting that `ν` satisfies the fractional Sobolev inequality of order `α` with
constant `C_S` on a function domain `𝒟`. -/
def SatisfiesFractionalSobolev (ν : Measure E) (α : ℝ) (𝒟 : Set (E → ℝ)) (C_S : ℝ) : Prop :=
  ∀ f ∈ 𝒟, Integrable (fun x ↦ |f x| ^ (2 * (Module.finrank ℝ E : ℝ) /
      ((Module.finrank ℝ E : ℝ) - α))) ν ∧
    (∫ x, |f x| ^ (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - α)) ∂ν) ^
      (((Module.finrank ℝ E : ℝ) - α) / (Module.finrank ℝ E : ℝ)) ≤
      C_S * fractionalDirichletForm ν α f f

lemma satisfiesFractionalSobolev_def (ν : Measure E) (α : ℝ) (𝒟 : Set (E → ℝ)) (C_S : ℝ) :
    SatisfiesFractionalSobolev ν α 𝒟 C_S =
      (∀ f ∈ 𝒟, Integrable (fun x ↦ |f x| ^ (2 * (Module.finrank ℝ E : ℝ) /
          ((Module.finrank ℝ E : ℝ) - α))) ν ∧
        (∫ x, |f x| ^ (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - α)) ∂ν) ^
          (((Module.finrank ℝ E : ℝ) - α) / (Module.finrank ℝ E : ℝ)) ≤
          C_S * fractionalDirichletForm ν α f f) := rfl

@[simp, grind =] lemma satisfiesFractionalSobolev_iff (ν : Measure E) (α : ℝ)
    (𝒟 : Set (E → ℝ)) (C_S : ℝ) :
    SatisfiesFractionalSobolev ν α 𝒟 C_S ↔ ∀ f ∈ 𝒟,
      Integrable (fun x ↦ |f x| ^ (2 * (Module.finrank ℝ E : ℝ) /
          ((Module.finrank ℝ E : ℝ) - α))) ν ∧
        (∫ x, |f x| ^ (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - α)) ∂ν) ^
          (((Module.finrank ℝ E : ℝ) - α) / (Module.finrank ℝ E : ℝ)) ≤
          C_S * fractionalDirichletForm ν α f f := Iff.rfl

lemma SatisfiesFractionalSobolev.mono_domain {ν : Measure E} {α C_S : ℝ}
    {𝒟₁ 𝒟₂ : Set (E → ℝ)} (h : SatisfiesFractionalSobolev ν α 𝒟₂ C_S) (hsub : 𝒟₁ ⊆ 𝒟₂) :
    SatisfiesFractionalSobolev ν α 𝒟₁ C_S := fun f hf ↦ h f (hsub hf)

lemma SatisfiesFractionalSobolev.mono_const {ν : Measure E} {α C₁ C₂ : ℝ} {𝒟 : Set (E → ℝ)}
    (hα0 : 0 < α) (hα2 : α < 2) (h : SatisfiesFractionalSobolev ν α 𝒟 C₁) (hle : C₁ ≤ C₂) :
    SatisfiesFractionalSobolev ν α 𝒟 C₂ := fun f hf ↦
  ⟨(h f hf).1, (h f hf).2.trans (mul_le_mul_of_nonneg_right hle
    (fractionalDirichletForm_self_nonneg ν hα0 hα2 f))⟩
end HardySobolevDefs

private lemma integrable_and_integral_rpow_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : ℝ} (hpq : p.HolderConjugate q) {u v : α → ℝ}
    (hu_nn : 0 ≤ᵐ[μ] u) (hv_nn : 0 ≤ᵐ[μ] v) (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun x ↦ u x ^ (1 / p) * v x ^ (1 / q)) μ ∧ ∫ x, u x ^ (1 / p) * v x ^ (1 / q) ∂μ ≤
      (∫ x, u x ∂μ) ^ (1 / p) * (∫ x, v x ∂μ) ^ (1 / q) := by
  have hp0 := hpq.pos; have hq0 := hpq.symm.pos
  have mkLp : ∀ {r : ℝ} (hr : 0 < r) {w : α → ℝ}, 0 ≤ᵐ[μ] w → Integrable w μ →
      MemLp (fun x ↦ w x ^ (1 / r)) (ENNReal.ofReal r) μ := fun {r} hr {w} hw_nn hw ↦ by
    have hm := (hw.aestronglyMeasurable.aemeasurable.pow_const (1 / r)).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hm (by simp [hr]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr.le]
    exact hw.congr (hw_nn.mono fun x hx ↦ by
      dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _), ← Real.rpow_mul hx,
        one_div_mul_cancel hr.ne', Real.rpow_one])
  have hu_lp := mkLp hp0 hu_nn hu; have hv_lp := mkLp hq0 hv_nn hv
  refine ⟨((hu.div_const p).add (hv.div_const q)).mono'
    (hu_lp.aestronglyMeasurable.mul hv_lp.aestronglyMeasurable)
    (by filter_upwards [hu_nn, hv_nn] with x hxu hxv
        have ha := Real.rpow_nonneg hxu (1 / p); have hb := Real.rpow_nonneg hxv (1 / q)
        rw [Real.norm_of_nonneg (mul_nonneg ha hb)]
        have hy := Real.young_inequality_of_nonneg ha hb hpq
        rwa [← Real.rpow_mul hxu, one_div_mul_cancel hp0.ne', Real.rpow_one,
          ← Real.rpow_mul hxv, one_div_mul_cancel hq0.ne', Real.rpow_one] at hy), ?_⟩
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (hu_nn.mono fun x hx ↦ Real.rpow_nonneg hx _)
    (hv_nn.mono fun x hx ↦ Real.rpow_nonneg hx _) hu_lp hv_lp
  have hlu : ∫ x, (u x ^ (1 / p)) ^ p ∂μ = ∫ x, u x ∂μ := integral_congr_ae (hu_nn.mono fun x hx ↦
    by dsimp only; rw [← Real.rpow_mul hx, one_div_mul_cancel hp0.ne', Real.rpow_one])
  have hlv : ∫ x, (v x ^ (1 / q)) ^ q ∂μ = ∫ x, v x ∂μ := integral_congr_ae (hv_nn.mono fun x hx ↦
    by dsimp only; rw [← Real.rpow_mul hx, one_div_mul_cancel hq0.ne', Real.rpow_one])
  rwa [hlu, hlv] at hholder

section FractionalCKNUnconditional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [Nontrivial E] {ν : Measure E}
/-- **Fractional Caffarelli–Kohn–Nirenberg (CKN) inequality via Hardy–Sobolev interpolation.** -/
theorem fractionalCKN_of_hardy_and_sobolev
    {𝒟 : Set (E → ℝ)} {α γ τ C_H C_S : ℝ} (hα0 : 0 < α) (hαd : α < (Module.finrank ℝ E : ℝ))
    (hγ_lo : -α / 2 ≤ γ) (hγ_hi : γ ≤ 0) (hτ0 : 0 < τ)
    (hscale : 1 / τ + γ / (Module.finrank ℝ E : ℝ) = 1 / 2 - α / (2 * (Module.finrank ℝ E : ℝ)))
    (hCH : 0 < C_H) (hCS : 0 < C_S)
    (hH : SatisfiesFractionalHardy ν α 𝒟 C_H) (hS : SatisfiesFractionalSobolev ν α 𝒟 C_S)
    {f : E → ℝ} (hf_mem : f ∈ 𝒟) :
    Integrable (fun x ↦ (‖x‖ ^ γ * |f x|) ^ τ) ν ∧ (∫ x, (‖x‖ ^ γ * |f x|) ^ τ ∂ν) ^ (2 / τ) ≤
      (C_H ^ (-2 * γ / α) * C_S ^ (1 + 2 * γ / α)) * fractionalDirichletForm ν α f f := by
  set d : ℝ := (Module.finrank ℝ E : ℝ); have hd0 : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hdα : 0 < d - α := sub_pos.mpr hαd
  obtain ⟨hHint, hHle⟩ := hH f hf_mem; obtain ⟨hSint, hSle⟩ := hS f hf_mem
  rcases eq_or_lt_of_le hγ_hi with rfl | hγ_neg
  · have hτ_eq : τ = 2 * d / (d - α) := by
      have h1 : 1 / τ = (d - α) / (2 * d) := by
        rw [zero_div, add_zero] at hscale; rw [hscale]; field_simp
      simpa [one_div, inv_div] using congrArg Inv.inv h1
    rw [show (fun x : E ↦ (‖x‖ ^ (0 : ℝ) * |f x|) ^ τ) = fun x ↦ |f x| ^ (2 * d / (d - α)) by
      ext x; simp [hτ_eq], show 2 / τ = (d - α) / d by rw [hτ_eq]; field_simp]
    simpa using And.intro hSint hSle
  rcases eq_or_lt_of_le hγ_lo with rfl | hγ_gt
  · have hτ_eq : τ = 2 := by
      have h1 : 1 / τ = 1 / 2 := by linarith [show -α / 2 / d = -(α / (2 * d)) by ring]
      field_simp at h1; linarith
    have hfun : (fun x : E ↦ (‖x‖ ^ (-α / 2) * |f x|) ^ τ) = fun x ↦ f x ^ 2 / ‖x‖ ^ α := by
      ext x; rw [hτ_eq]; rcases eq_or_ne x 0 with rfl | hx
      · simp [Real.zero_rpow (by linarith : -α / 2 ≠ 0), Real.zero_rpow hα0.ne']
      · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [Real.mul_rpow (Real.rpow_nonneg hx0.le _) (abs_nonneg _), ← Real.rpow_mul hx0.le,
          show (-α / 2) * 2 = -α by ring, Real.rpow_neg hx0.le, Real.rpow_two, sq_abs,
          inv_mul_eq_div]
    rw [hfun, hτ_eq, div_self two_ne_zero, Real.rpow_one, show -2 * (-α / 2) / α = 1 by field_simp,
      show 1 + 2 * (-α / 2) / α = 0 by field_simp; ring, Real.rpow_one, Real.rpow_zero, mul_one]
    exact ⟨hHint, hHle⟩
  set θ : ℝ := -2 * γ / α; have hθ0 : 0 < θ := div_pos (by linarith) hα0
  have h1θ : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hα0).mpr (by linarith))
  set s : ℝ := 2 * d / (d - α); have hs0 : s ≠ 0 := by simp only [s]; positivity
  set p : ℝ := 2 / (θ * τ); set q : ℝ := s / ((1 - θ) * τ)
  have ⟨hp0, hq0⟩ : 0 < p ∧ 0 < q := ⟨by simp only [p]; positivity, by simp only [q, s]; positivity⟩
  have hpq : p.HolderConjugate q := by
    have hinv_sum : 1 / p + 1 / q = 1 := by
      rw [show 1 / p + 1 / q = τ * (θ / 2 + (1 - θ) / s) by simp only [p, q]; field_simp,
        show θ / 2 + (1 - θ) / s = (d - α - 2 * γ) / (2 * d) by
          simp only [s]; field_simp; nlinarith [show θ * α = -2 * γ from div_mul_cancel₀ _ hα0.ne'],
        show (d - α - 2 * γ) / (2 * d) = 1 / τ by
          rw [show 1 / τ = 1 / 2 - α / (2 * d) - γ / d by linarith]; field_simp,
        mul_one_div_cancel hτ0.ne']
    exact Real.holderConjugate_iff.mpr ⟨(div_lt_one hp0).mp (by linarith [one_div_pos.mpr hq0]),
      by simpa [one_div] using hinv_sum⟩
  have hpt : (fun x : E ↦ (‖x‖ ^ γ * |f x|) ^ τ) =
      fun x : E ↦ (f x ^ 2 / ‖x‖ ^ α) ^ (1 / p) * (|f x| ^ s) ^ (1 / q) := by
    ext x; rcases eq_or_ne x 0 with rfl | hx
    · simp [Real.zero_rpow hγ_neg.ne, Real.zero_rpow hτ0.ne', Real.zero_rpow hα0.ne',
        Real.zero_rpow (inv_ne_zero hp0.ne')]
    · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rcases eq_or_ne (f x) 0 with hfx | hfx
      · simp [hfx, Real.zero_rpow hτ0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
      · have hfx0 : 0 < |f x| := abs_pos.mpr hfx
        rw [Real.mul_rpow (Real.rpow_nonneg hx0.le _) (abs_nonneg _), ← Real.rpow_mul hx0.le,
          ← sq_abs (f x), div_eq_mul_inv, ← Real.rpow_neg hx0.le,
          Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hx0.le _), ← Real.rpow_two |f x|,
          ← Real.rpow_mul hfx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hfx0.le,
          show -α * (1 / p) = γ * τ by simp only [p, θ]; field_simp,
          ← show 2 * (1 / p) + s * (1 / q) = τ by simp only [p, q]; field_simp [hs0]; ring,
          Real.rpow_add hfx0]; ring
  obtain ⟨hint, hholder⟩ := integrable_and_integral_rpow_mul_le hpq
    (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) hHint hSint
  rw [← hpt] at hint hholder; refine ⟨hint, ?_⟩
  have hI1_nn : 0 ≤ ∫ x, f x ^ 2 / ‖x‖ ^ α ∂ν :=
    integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hI2_nn : 0 ≤ ∫ x, |f x| ^ s ∂ν := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hD_nn : 0 ≤ fractionalDirichletForm ν α f f := by_contra fun hneg ↦ by
    linarith [lt_of_le_of_lt hHle (mul_neg_of_pos_of_neg hCH (not_le.mp hneg))]
  calc (∫ x, (‖x‖ ^ γ * |f x|) ^ τ ∂ν) ^ (2 / τ)
      ≤ ((∫ x, f x ^ 2 / ‖x‖ ^ α ∂ν) ^ (1 / p) * (∫ x, |f x| ^ s ∂ν) ^ (1 / q)) ^ (2 / τ) :=
        Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)) _)
          hholder (by positivity)
    _ = (∫ x, f x ^ 2 / ‖x‖ ^ α ∂ν) ^ θ * ((∫ x, |f x| ^ s ∂ν) ^ ((d - α) / d)) ^ (1 - θ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hI1_nn _) (Real.rpow_nonneg hI2_nn _),
          ← Real.rpow_mul hI1_nn, show (1 / p) * (2 / τ) = θ by simp only [p]; field_simp,
          ← Real.rpow_mul hI2_nn,
          show (1 / q) * (2 / τ) = ((d - α) / d) * (1 - θ) by simp only [q, s]; field_simp,
          Real.rpow_mul hI2_nn]
    _ ≤ (C_H * fractionalDirichletForm ν α f f) ^ θ *
          (C_S * fractionalDirichletForm ν α f f) ^ (1 - θ) :=
        mul_le_mul (Real.rpow_le_rpow hI1_nn hHle hθ0.le)
          (Real.rpow_le_rpow (Real.rpow_nonneg hI2_nn _) hSle h1θ.le)
          (Real.rpow_nonneg (Real.rpow_nonneg hI2_nn _) _)
          (Real.rpow_nonneg (mul_nonneg hCH.le hD_nn) _)
    _ = (C_H ^ (-2 * γ / α) * C_S ^ (1 + 2 * γ / α)) * fractionalDirichletForm ν α f f := by
        rw [Real.mul_rpow hCH.le hD_nn, Real.mul_rpow hCS.le hD_nn,
          show C_H ^ θ * fractionalDirichletForm ν α f f ^ θ *
              (C_S ^ (1 - θ) * fractionalDirichletForm ν α f f ^ (1 - θ)) =
              (C_H ^ θ * C_S ^ (1 - θ)) * (fractionalDirichletForm ν α f f ^ θ *
                fractionalDirichletForm ν α f f ^ (1 - θ)) by ring,
          show fractionalDirichletForm ν α f f ^ θ *
              fractionalDirichletForm ν α f f ^ (1 - θ) = fractionalDirichletForm ν α f f by
            rcases eq_or_lt_of_le hD_nn with hD0 | hDpos
            · rw [← hD0, Real.zero_rpow hθ0.ne', zero_mul]
            · rw [← Real.rpow_add hDpos, add_sub_cancel, Real.rpow_one],
          show 1 - θ = 1 + 2 * γ / α by simp only [θ]; ring]
end FractionalCKNUnconditional

private lemma integral_pos_of_one_le_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
    {g : E → ℝ} (hg : Integrable g ν) (hnn : 0 ≤ᵐ[ν] g)
    (h1 : ∀ᵐ x ∂ν.restrict (ball (0 : E) 1), (1 : ℝ) ≤ g x) : 0 < ∫ x, g x ∂ν :=
  (ENNReal.toReal_pos (measure_ball_pos ν 0 one_pos).ne' measure_ball_lt_top.ne).trans_le
    (((by rw [setIntegral_const, smul_eq_mul, mul_one] :
      ν.real (ball (0 : E) 1) = ∫ _ in ball (0 : E) 1, (1 : ℝ) ∂ν).trans_le
        (setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
          hg.integrableOn h1)).trans (setIntegral_le_integral hg hnn))

private lemma ae_one_le_div_norm_rpow_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {ν : Measure E}
    [ν.IsAddHaarMeasure] {α : ℝ} (hα0 : 0 < α) :
    ∀ᵐ x ∂ν.restrict (ball (0 : E) 1), (1 : ℝ) ≤ 1 / ‖x‖ ^ α := by
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (μ := ν) (0 : E)))] with x hx hx0
  exact (one_le_div (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) _)).mpr
    (Real.rpow_le_one (norm_nonneg x) (mem_ball_zero_iff.mp hx).le hα0.le)

private lemma integral_radialCutoff_one_sq_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
    [ν.IsAddHaarMeasure] : 0 < ∫ x, radialCutoff (1 : ℝ) x ^ 2 ∂ν :=
  integral_pos_of_one_le_ball (((continuous_radialCutoff 1).pow 2).integrable_of_hasCompactSupport
    ((hasCompactSupport_radialCutoff one_pos).comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)))
    (ae_of_all _ fun _ ↦ sq_nonneg _)
    ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
      simp [radialCutoff_eq_one_of_mem_ball one_pos hx])

section HardySobolevWitnesses
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {ν : Measure E} [ν.IsAddHaarMeasure]
/-- Positive witness: `SatisfiesFractionalHardy` holds on `span {radialCutoff 1}` (`C_H > 0`). -/
theorem exists_satisfiesFractionalHardy_radialCutoffSpan
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hαd : α < (Module.finrank ℝ E : ℝ)) :
    let 𝒟₀ : Set (E → ℝ) := Set.range fun c : ℝ ↦ c • radialCutoff (1 : ℝ)
    radialCutoff (1 : ℝ) ∈ 𝒟₀ ∧ 0 < ∫ x, radialCutoff (1 : ℝ) x ^ 2 ∂ν ∧
      ∃ C_H > 0, SatisfiesFractionalHardy ν α 𝒟₀ C_H := by
  intro 𝒟₀
  have h1_int : Integrable (fun x : E ↦ radialCutoff (1 : ℝ) x ^ 2 / ‖x‖ ^ α) ν := by
    refine ((integrable_indicator_iff measurableSet_ball).mpr
      (TauCeti.integrableOn_norm_rpow_ball (mu := ν) (s := -α) (by linarith) (R := 2))).mono'
      (((continuous_radialCutoff 1).pow 2).aestronglyMeasurable.aemeasurable.div
        (continuous_norm.measurable.pow_const α).aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    by_cases hx : x ∈ ball (0 : E) 2
    · rw [indicator_of_mem hx, Real.rpow_neg (norm_nonneg x), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))
        (by nlinarith [radialCutoff_nonneg 1 x, radialCutoff_le_one 1 x])
    · simp [hx, radialCutoff_eq_zero_of_notMem_ball one_pos (by rwa [mul_one])]
  have hDpos := fractionalDirichletForm_radialCutoff_one_pos (ν := ν) hα0 hα2
  have hIpos : 0 < ∫ x, radialCutoff (1 : ℝ) x ^ 2 / ‖x‖ ^ α ∂ν := integral_pos_of_one_le_ball
    h1_int (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) (by
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_one_le_div_norm_rpow_ball hα0]
        with x hx hdiv; rwa [radialCutoff_eq_one_of_mem_ball one_pos hx, one_pow])
  refine ⟨⟨1, one_smul ℝ _⟩, integral_radialCutoff_one_sq_pos,
    (∫ x, radialCutoff (1 : ℝ) x ^ 2 / ‖x‖ ^ α ∂ν) /
      fractionalDirichletForm ν α (radialCutoff 1) (radialCutoff 1), div_pos hIpos hDpos, ?_⟩
  rintro _ ⟨c, rfl⟩
  rw [show (fun x : E ↦ (c • radialCutoff (1 : ℝ)) x ^ 2 / ‖x‖ ^ α) = fun x ↦
      c ^ 2 * (radialCutoff (1 : ℝ) x ^ 2 / ‖x‖ ^ α) by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring,
    integral_const_mul, fractionalDirichletForm_const_smul_self]
  exact ⟨h1_int.const_mul (c ^ 2), by rw [mul_left_comm, div_mul_cancel₀ _ hDpos.ne']⟩

/-- Positive witness: `SatisfiesFractionalSobolev` holds on `span {radialCutoff 1}` (`C_S > 0`). -/
theorem exists_satisfiesFractionalSobolev_radialCutoffSpan
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hαd : α < (Module.finrank ℝ E : ℝ)) :
    let 𝒟₀ : Set (E → ℝ) := Set.range fun c : ℝ ↦ c • radialCutoff (1 : ℝ)
    radialCutoff (1 : ℝ) ∈ 𝒟₀ ∧ 0 < ∫ x, radialCutoff (1 : ℝ) x ^ 2 ∂ν ∧
      ∃ C_S > 0, SatisfiesFractionalSobolev ν α 𝒟₀ C_S := by
  intro 𝒟₀; set d : ℝ := (Module.finrank ℝ E : ℝ); have hd0 : 0 < d := hα0.trans hαd
  have hdα : 0 < d - α := sub_pos.mpr hαd; set s : ℝ := 2 * d / (d - α)
  have hs0 : 0 < s := by positivity
  have h1_int : Integrable (fun x : E ↦ |radialCutoff (1 : ℝ) x| ^ s) ν :=
    (((continuous_radialCutoff 1).abs).rpow_const
      fun _ ↦ Or.inr hs0.le).integrable_of_hasCompactSupport ((hasCompactSupport_radialCutoff
      one_pos).comp_left (g := fun t : ℝ ↦ |t| ^ s) (by simp [Real.zero_rpow hs0.ne']))
  have hDpos := fractionalDirichletForm_radialCutoff_one_pos (ν := ν) hα0 hα2
  have hIpos : 0 < ∫ x, |radialCutoff (1 : ℝ) x| ^ s ∂ν := integral_pos_of_one_le_ball h1_int
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ((ae_restrict_mem
      measurableSet_ball).mono fun x hx ↦ by simp [radialCutoff_eq_one_of_mem_ball one_pos hx])
  refine ⟨⟨1, one_smul ℝ _⟩, integral_radialCutoff_one_sq_pos,
    (∫ x, |radialCutoff (1 : ℝ) x| ^ s ∂ν) ^ ((d - α) / d) /
      fractionalDirichletForm ν α (radialCutoff 1) (radialCutoff 1),
    div_pos (Real.rpow_pos_of_pos hIpos _) hDpos, ?_⟩
  rintro _ ⟨c, rfl⟩
  rw [show (fun x : E ↦ |(c • radialCutoff (1 : ℝ)) x| ^ s) = fun x ↦
      |c| ^ s * |radialCutoff (1 : ℝ) x| ^ s by ext x; simp [Pi.smul_apply, smul_eq_mul, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)],
    integral_const_mul, fractionalDirichletForm_const_smul_self]
  refine ⟨h1_int.const_mul (|c| ^ s), ?_⟩
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) hIpos.le, ← Real.rpow_mul (abs_nonneg c),
    show s * ((d - α) / d) = 2 by simp only [s]; field_simp, Real.rpow_two, sq_abs,
    mul_left_comm, div_mul_cancel₀ _ hDpos.ne']

/-- Negative witness: no constant satisfies `SatisfiesFractionalHardy` if `(fun _ ↦ 1) ∈ 𝒟`. -/
theorem not_satisfiesFractionalHardy_of_const_mem {𝒟 : Set (E → ℝ)} {α C_H : ℝ} (hα0 : 0 < α)
    (h1 : (fun _ ↦ (1 : ℝ)) ∈ 𝒟) : ¬ SatisfiesFractionalHardy ν α 𝒟 C_H := fun hH ↦ by
  obtain ⟨hint, hle⟩ := hH (fun _ ↦ (1 : ℝ)) h1; rw [fractionalDirichletForm_const_left] at hle
  linarith [integral_pos_of_one_le_ball hint
    (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    ((ae_one_le_div_norm_rpow_ball hα0).mono fun _ h ↦ by simpa using h)]

/-- Negative witness: no `C_H ≤ 0` satisfies `SatisfiesFractionalHardy` if `radialCutoff 1 ∈ 𝒟`. -/
theorem not_satisfiesFractionalHardy_of_nonpos {𝒟 : Set (E → ℝ)} {α C_H : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (h1 : radialCutoff (1 : ℝ) ∈ 𝒟) (hC : C_H ≤ 0) :
    ¬ SatisfiesFractionalHardy ν α 𝒟 C_H := fun hH ↦ by
  obtain ⟨hint, hle⟩ := hH (radialCutoff 1) h1
  have hDpos := fractionalDirichletForm_radialCutoff_one_pos (ν := ν) hα0 hα2
  have hlow := integral_pos_of_one_le_ball hint
    (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) (by
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_one_le_div_norm_rpow_ball hα0]
        with x hx hdiv; rwa [radialCutoff_eq_one_of_mem_ball one_pos hx, one_pow])
  nlinarith

/-- Negative witness: no `C_S ≤ 0` satisfies `SatisfiesFractionalSobolev` when
`radialCutoff 1 ∈ 𝒟`. -/
theorem not_satisfiesFractionalSobolev_of_nonpos {𝒟 : Set (E → ℝ)} {α C_S : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (hαd : α < (Module.finrank ℝ E : ℝ)) (h1 : radialCutoff (1 : ℝ) ∈ 𝒟)
    (hC : C_S ≤ 0) : ¬ SatisfiesFractionalSobolev ν α 𝒟 C_S := fun hS ↦ by
  obtain ⟨hint, hle⟩ := hS (radialCutoff 1) h1
  have hDpos := fractionalDirichletForm_radialCutoff_one_pos (ν := ν) hα0 hα2
  have hIpos := integral_pos_of_one_le_ball hint
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) ((ae_restrict_mem
      measurableSet_ball).mono fun x hx ↦ by simp [radialCutoff_eq_one_of_mem_ball one_pos hx])
  have := hα0.trans hαd
  linarith [Real.rpow_pos_of_pos hIpos (((Module.finrank ℝ E : ℝ) - α) / (Module.finrank ℝ E : ℝ)),
    mul_nonpos_of_nonpos_of_nonneg hC hDpos.le]
end HardySobolevWitnesses

/-- Negative witness: no constant satisfies `SatisfiesFractionalSobolev` if `(fun _ ↦ 1) ∈ 𝒟`. -/
theorem not_satisfiesFractionalSobolev_of_const_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
    {𝒟 : Set (E → ℝ)} {α C_S : ℝ} (hα0 : 0 < α) (hαd : α < (Module.finrank ℝ E : ℝ))
    (h1 : (fun _ ↦ (1 : ℝ)) ∈ 𝒟) : ¬ SatisfiesFractionalSobolev ν α 𝒟 C_S := fun hS ↦ by
  obtain ⟨hint, hle⟩ := hS (fun _ ↦ (1 : ℝ)) h1; rw [fractionalDirichletForm_const_left] at hle
  have hIpos := integral_pos_of_one_le_ball hint
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    ((ae_restrict_mem measurableSet_ball).mono fun _ _ ↦ by simp)
  have := hα0.trans hαd
  linarith [Real.rpow_pos_of_pos hIpos (((Module.finrank ℝ E : ℝ) - α) / (Module.finrank ℝ E : ℝ))]

section FractionalCKNCounterexamples
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {ν : Measure E} [ν.IsAddHaarMeasure]
/-- Smooth `C_c^∞` translation counterexample for positive weights `γ > 0`. -/
theorem exists_fractionalCKN_pos_weight {α γ τ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hγ : 0 < γ)
    (hτ : 0 < τ) (C : ℝ) : ∃ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      MemFractionalDirichletDomain ν α f ∧ Integrable (fun x ↦ (‖x‖ ^ γ * |f x|) ^ τ) ν ∧
      C * fractionalDirichletForm ν α f f < (∫ x, (‖x‖ ^ γ * |f x|) ^ τ ∂ν) ^ (2 / τ) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E); let e : E := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let D1 : ℝ := fractionalDirichletForm ν α b b
  have hω : 0 < ν.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos ν 0 one_pos).ne' measure_ball_lt_top.ne
  have hω_pow : 0 < ν.real (ball (0 : E) 1) ^ (2 / τ) := Real.rpow_pos_of_pos hω _
  let M : ℝ := max 0 (C * D1) + 1; have hM : 0 < M := by positivity
  let R : ℝ := 1 + (M / ν.real (ball (0 : E) 1) ^ (2 / τ)) ^ (1 / (2 * γ))
  have hR_sub : 0 < R - 1 := by
    simp only [R, add_sub_cancel_left]; exact Real.rpow_pos_of_pos (div_pos hM hω_pow) _
  let x₀ : E := R • e; let f : E → ℝ := fun x ↦ b (x - x₀)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := b.contDiff.comp (contDiff_id.sub contDiff_const)
  have hf_supp : HasCompactSupport f := b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x₀)
  have hf_int : Integrable (fun x ↦ (‖x‖ ^ γ * |f x|) ^ τ) ν :=
    (((continuous_norm.rpow_const fun _ ↦ Or.inr hγ.le).mul
      ((b.continuous.comp (continuous_id.sub continuous_const)).abs)).rpow_const
      fun _ ↦ Or.inr hτ.le).integrable_of_hasCompactSupport
      (((hf_supp.comp_left (g := abs) abs_zero).mul_left).comp_left (g := fun t : ℝ ↦ t ^ τ)
        (Real.zero_rpow hτ.ne'))
  refine ⟨f, hf_smooth, hf_supp, memFractionalDirichletDomain_of_contDiff_of_hasCompactSupport
    hα0 hα2 (by simp) hf_smooth hf_supp, hf_int, ?_⟩
  rw [fractionalDirichletForm_comp_sub]
  have hlow_ball : (R - 1) ^ (γ * τ) * ν.real (ball (0 : E) 1) ≤
      ∫ x, (‖x‖ ^ γ * |f x|) ^ τ ∂ν :=
    calc (R - 1) ^ (γ * τ) * ν.real (ball (0 : E) 1) = ∫ _ in ball x₀ 1, (R - 1) ^ (γ * τ) ∂ν := by
          rw [setIntegral_const, smul_eq_mul, ν.addHaar_real_ball_of_pos x₀ one_pos, one_pow,
            one_mul, mul_comm]
      _ ≤ ∫ x in ball x₀ 1, (‖x‖ ^ γ * |f x|) ^ τ ∂ν :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hf_int.integrableOn
            measurableSet_ball fun x hx ↦ by
            have hdist : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
            have hx₀ : ‖x₀‖ = R := by
              simp [x₀, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R), he_norm]
            rw [show f x = 1 from b.one_of_mem_closedBall (by simpa [mem_closedBall_zero_iff] using
              hdist.le), abs_one, mul_one, ← Real.rpow_mul (norm_nonneg x)]
            exact Real.rpow_le_rpow hR_sub.le
              (by linarith [sub_norm_le_norm_sub x x₀, norm_sub_rev x x₀]) (by positivity)
      _ ≤ ∫ x, (‖x‖ ^ γ * |f x|) ^ τ ∂ν := setIntegral_le_integral hf_int (ae_of_all _ fun x ↦
          Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)) _)
  calc C * D1 < M := by simp only [M]; linarith [le_max_right (0 : ℝ) (C * D1)]
    _ = ((R - 1) ^ (γ * τ) * ν.real (ball (0 : E) 1)) ^ (2 / τ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hR_sub.le _) hω.le, ← Real.rpow_mul hR_sub.le,
          show γ * τ * (2 / τ) = 2 * γ by field_simp, show R - 1 = (M / ν.real (ball (0 : E) 1) ^
            (2 / τ)) ^ (1 / (2 * γ)) by simp only [R, add_sub_cancel_left],
          ← Real.rpow_mul (div_nonneg hM.le hω_pow.le), one_div_mul_cancel (by positivity),
          Real.rpow_one, div_mul_cancel₀ M hω_pow.ne']
    _ ≤ (∫ x, (‖x‖ ^ γ * |f x|) ^ τ ∂ν) ^ (2 / τ) := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg hR_sub.le _) hω.le) hlow_ball (by positivity)

/-- **Sharp `C_c^∞` counterexample to unrestricted fractional CKN at the scaling exponent.** -/
theorem not_fractionalCKN_of_pos_weight {α γ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hαd : α < (Module.finrank ℝ E : ℝ)) (hγ0 : 0 < γ)
    (hγ_hi : γ < ((Module.finrank ℝ E : ℝ) - α) / 2) :
    let d : ℝ := (Module.finrank ℝ E : ℝ); let τ : ℝ := 2 * d / (d - α - 2 * γ)
    0 < τ ∧ 1 / τ + γ / d = 1 / 2 - α / (2 * d) ∧ ∀ C : ℝ, ∃ f : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      MemFractionalDirichletDomain ν α f ∧ Integrable (fun x ↦ (‖x‖ ^ γ * |f x|) ^ τ) ν ∧
      C * fractionalDirichletForm ν α f f < (∫ x, (‖x‖ ^ γ * |f x|) ^ τ ∂ν) ^ (2 / τ) := by
  intro d τ; have hd0 : 0 < d := hα0.trans hαd
  have hτ0 : 0 < τ := div_pos (by positivity) (by linarith)
  exact ⟨hτ0, by simp only [τ]; field_simp; ring,
    fun C ↦ exists_fractionalCKN_pos_weight hα0 hα2 hγ0 hτ0 C⟩
end FractionalCKNCounterexamples

section WeightedNashGeneral
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
/-- **General Hölder interpolation for weighted Nash inequalities.** -/
theorem weightedNash_of_rpow_bound {ν : Measure E} {γ τ : ℝ} (hτ : 2 < τ)
    {f w ψ : E → ℝ} (hf_meas : AEStronglyMeasurable f ν) (hw_meas : AEStronglyMeasurable w ν)
    (hw_nn : 0 ≤ᵐ[ν] w) (hψ_nn : 0 ≤ᵐ[ν] ψ)
    (hwt : ∀ᵐ x ∂ν, w x ^ (τ - 1) ≤ ‖x‖ ^ (γ * τ) * ψ x ^ (τ - 2))
    (hckn_int : Integrable (fun x ↦ (‖x‖ ^ γ * |f x|) ^ τ) ν)
    (hL1_int : Integrable (fun x ↦ |f x| * ψ x) ν) :
    Integrable (fun x ↦ f x ^ 2 * w x) ν ∧ (∫ x, f x ^ 2 * w x ∂ν) ^ (2 * (τ - 1) / τ) ≤
      (∫ x, (‖x‖ ^ γ * |f x|) ^ τ ∂ν) ^ (2 / τ) * (∫ x, |f x| * ψ x ∂ν) ^ (2 * (τ - 2) / τ) := by
  have ⟨hτ0, hτ1, hτ2⟩ : 0 < τ ∧ 0 < τ - 1 ∧ 0 < τ - 2 := ⟨by linarith, by linarith, by linarith⟩
  let p : ℝ := τ - 1; let q : ℝ := (τ - 1) / (τ - 2); have hp0 : p ≠ 0 := hτ1.ne'
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨by simp only [p]; linarith, by simp only [p, q]; field_simp [hτ1.ne', hτ2.ne']; ring⟩
  obtain ⟨hprod_int, hholder⟩ := integrable_and_integral_rpow_mul_le hpq (ae_of_all _ fun x ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)) _)
    (hψ_nn.mono fun x hx ↦ mul_nonneg (abs_nonneg _) hx) hckn_int hL1_int
  have hdom : ∀ᵐ x ∂ν, f x ^ 2 * w x ≤
      ((‖x‖ ^ γ * |f x|) ^ τ) ^ (1 / p) * (|f x| * ψ x) ^ (1 / q) := by
    filter_upwards [hw_nn, hψ_nn, hwt] with x hwx hψx hbx
    have hw_bound : w x ≤ ((‖x‖ ^ γ) ^ τ) ^ (1 / p) * ψ x ^ (1 / q) := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hwx _) hbx (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul hwx, mul_one_div_cancel hτ1.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hψx _),
        Real.rpow_mul (norm_nonneg x), ← Real.rpow_mul hψx,
        show (τ - 2) * (1 / p) = 1 / q by simp only [p, q]; field_simp [hτ1.ne', hτ2.ne']] at hr
    have hf_split : f x ^ 2 = (|f x| ^ τ) ^ (1 / p) * |f x| ^ (1 / q) := by
      rcases eq_or_ne (f x) 0 with hfx | hfx
      · simp [hfx, Real.zero_rpow hτ0.ne', Real.zero_rpow (inv_ne_zero hp0)]
      · have hfx0 : 0 < |f x| := abs_pos.mpr hfx
        rw [← sq_abs (f x), ← Real.rpow_two |f x|, ← Real.rpow_mul hfx0.le, ← Real.rpow_add hfx0]
        congr 1; simp only [p, q]; field_simp [hτ1.ne', hτ2.ne']; ring
    calc f x ^ 2 * w x ≤ f x ^ 2 * (((‖x‖ ^ γ) ^ τ) ^ (1 / p) * ψ x ^ (1 / q)) := by gcongr
      _ = (((‖x‖ ^ γ) ^ τ) ^ (1 / p) * (|f x| ^ τ) ^ (1 / p)) *
            (|f x| ^ (1 / q) * ψ x ^ (1 / q)) := by rw [hf_split]; ring
      _ = ((‖x‖ ^ γ * |f x|) ^ τ) ^ (1 / p) * (|f x| * ψ x) ^ (1 / q) := by
          rw [← Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)
              (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _),
            ← Real.mul_rpow (abs_nonneg _) hψx]
  have hf2w_int : Integrable (fun x ↦ f x ^ 2 * w x) ν := hprod_int.mono' ((hf_meas.pow 2).mul
    hw_meas) (by filter_upwards [hw_nn, hdom] with x hwx hx
                 rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hwx)])
  refine ⟨hf2w_int, ?_⟩
  have hI1_nn : 0 ≤ ∫ x, (‖x‖ ^ γ * |f x|) ^ τ ∂ν := integral_nonneg fun x ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)) _
  have hI2_nn : 0 ≤ ∫ x, |f x| * ψ x ∂ν :=
    integral_nonneg_of_ae (hψ_nn.mono fun x hx ↦ mul_nonneg (abs_nonneg _) hx)
  calc (∫ x, f x ^ 2 * w x ∂ν) ^ (2 * (τ - 1) / τ) ≤ ((∫ x, (‖x‖ ^ γ * |f x|) ^ τ ∂ν) ^ (1 / p) *
          (∫ x, |f x| * ψ x ∂ν) ^ (1 / q)) ^ (2 * (τ - 1) / τ) :=
        Real.rpow_le_rpow
          (integral_nonneg_of_ae (hw_nn.mono fun x hx ↦ mul_nonneg (sq_nonneg _) hx))
          ((integral_mono_ae hf2w_int hprod_int hdom).trans hholder) (by positivity)
    _ = (∫ x, (‖x‖ ^ γ * |f x|) ^ τ ∂ν) ^ (2 / τ) * (∫ x, |f x| * ψ x ∂ν) ^ (2 * (τ - 2) / τ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hI1_nn _) (Real.rpow_nonneg hI2_nn _),
          ← Real.rpow_mul hI1_nn,
          show (1 / p) * (2 * (τ - 1) / τ) = 2 / τ by simp only [p]; field_simp [hτ1.ne', hτ0.ne'],
          ← Real.rpow_mul hI2_nn, show (1 / q) * (2 * (τ - 1) / τ) = 2 * (τ - 2) / τ by
            simp only [q]; field_simp [hτ1.ne', hτ2.ne', hτ0.ne']]
end WeightedNashGeneral

section WeightedNashFractional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [Nontrivial E]
/-- **Weighted Nash inequality from the fractional Sobolev inequality.** -/
theorem weightedNash_of_fractionalSobolev {ν : Measure E} {𝒟 : Set (E → ℝ)} {α C_S : ℝ}
    (hα0 : 0 < α) (hαd : α < (Module.finrank ℝ E : ℝ)) (hS : SatisfiesFractionalSobolev ν α 𝒟 C_S)
    {f w ψ : E → ℝ} (hf_mem : f ∈ 𝒟) (hf : MemFractionalDirichletDomain ν α f)
    (hw_meas : AEStronglyMeasurable w ν) (hw_nn : 0 ≤ᵐ[ν] w) (hψ_nn : 0 ≤ᵐ[ν] ψ)
    (hwt : ∀ᵐ x ∂ν, w x ^ (((Module.finrank ℝ E : ℝ) + α) / (2 * α)) ≤ ψ x)
    (hL1_int : Integrable (fun x ↦ |f x| * ψ x) ν) :
    Integrable (fun x ↦ f x ^ 2 * w x) ν ∧
      (∫ x, f x ^ 2 * w x ∂ν) ^ (((Module.finrank ℝ E : ℝ) + α) / (Module.finrank ℝ E : ℝ)) ≤
        C_S * fractionalDirichletForm ν α f f *
          (∫ x, |f x| * ψ x ∂ν) ^ (2 * α / (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ); have hd0 : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hdα : 0 < d - α := sub_pos.mpr hαd; let τ : ℝ := 2 * d / (d - α)
  have hτ : 2 < τ := (lt_div_iff₀ hdα).mpr (by linarith)
  have hτ1 : τ - 1 = (d + α) / (d - α) := by simp only [τ]; field_simp [hdα.ne']; ring
  have hτ2 : τ - 2 = 2 * α / (d - α) := by simp only [τ]; field_simp [hdα.ne']; ring
  have hwt' : ∀ᵐ x ∂ν, w x ^ (τ - 1) ≤ ‖x‖ ^ ((0 : ℝ) * τ) * ψ x ^ (τ - 2) := by
    filter_upwards [hw_nn, hψ_nn, hwt] with x hwx _ hx; rw [zero_mul, Real.rpow_zero, one_mul]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hwx _) hx (by linarith : 0 ≤ τ - 2)
    rwa [← Real.rpow_mul hwx,
      show (d + α) / (2 * α) * (τ - 2) = τ - 1 by rw [hτ1, hτ2]; field_simp] at hpow
  obtain ⟨hSint, hSle⟩ := hS f hf_mem
  obtain ⟨hint, hnash⟩ := weightedNash_of_rpow_bound hτ hf.aestronglyMeasurable hw_meas hw_nn hψ_nn
    hwt' (by simpa [τ] using hSint) hL1_int
  rw [show 2 * (τ - 1) / τ = (d + α) / d by rw [hτ1]; simp only [τ]; field_simp,
    show 2 / τ = (d - α) / d by simp only [τ]; field_simp,
    show 2 * (τ - 2) / τ = 2 * α / d by rw [hτ2]; simp only [τ]; field_simp] at hnash
  exact ⟨hint, hnash.trans (by simpa [τ, d] using mul_le_mul_of_nonneg_right hSle (Real.rpow_nonneg
    (integral_nonneg_of_ae (hψ_nn.mono fun x hx ↦ mul_nonneg (abs_nonneg _) hx)) _))⟩

/-- **Weighted Nash inequality from the fractional Caffarelli–Kohn–Nirenberg inequality.** -/
theorem weightedNash_of_fractionalCKN {ν : Measure E} {𝒟 : Set (E → ℝ)} {α γ τ C_H C_S : ℝ}
    (hα0 : 0 < α) (hαd : α < (Module.finrank ℝ E : ℝ)) (hγ_lo : -α / 2 ≤ γ) (hγ_hi : γ ≤ 0)
    (hτ : 2 < τ) (hscale : 1 / τ + γ / (Module.finrank ℝ E : ℝ) =
      1 / 2 - α / (2 * (Module.finrank ℝ E : ℝ))) (hCH : 0 < C_H) (hCS : 0 < C_S)
    (hH : SatisfiesFractionalHardy ν α 𝒟 C_H) (hS : SatisfiesFractionalSobolev ν α 𝒟 C_S)
    {f w ψ : E → ℝ} (hf_mem : f ∈ 𝒟) (hf : MemFractionalDirichletDomain ν α f)
    (hw_meas : AEStronglyMeasurable w ν) (hw_nn : 0 ≤ᵐ[ν] w) (hψ_nn : 0 ≤ᵐ[ν] ψ)
    (hwt : ∀ᵐ x ∂ν, w x ^ (τ - 1) ≤ ‖x‖ ^ (γ * τ) * ψ x ^ (τ - 2))
    (hL1_int : Integrable (fun x ↦ |f x| * ψ x) ν) :
    Integrable (fun x ↦ f x ^ 2 * w x) ν ∧ (∫ x, f x ^ 2 * w x ∂ν) ^ (2 * (τ - 1) / τ) ≤
      (C_H ^ (-2 * γ / α) * C_S ^ (1 + 2 * γ / α)) * fractionalDirichletForm ν α f f *
        (∫ x, |f x| * ψ x ∂ν) ^ (2 * (τ - 2) / τ) := by
  obtain ⟨hckn_int, hckn_le⟩ := fractionalCKN_of_hardy_and_sobolev hα0 hαd hγ_lo hγ_hi (by linarith)
    hscale hCH hCS hH hS hf_mem
  obtain ⟨hint, hnash⟩ := weightedNash_of_rpow_bound hτ hf.aestronglyMeasurable hw_meas hw_nn hψ_nn
    hwt hckn_int hL1_int
  exact ⟨hint, hnash.trans (mul_le_mul_of_nonneg_right hckn_le (Real.rpow_nonneg
    (integral_nonneg_of_ae (hψ_nn.mono fun x hx ↦ mul_nonneg (abs_nonneg _) hx)) _))⟩
end WeightedNashFractional

end MeasureTheory
