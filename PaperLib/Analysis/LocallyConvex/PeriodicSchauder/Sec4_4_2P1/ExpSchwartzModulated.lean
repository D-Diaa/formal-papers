/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.CompactSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.DiscreteSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.ModulatedGroup
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.PeriodizationBase
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.QuotientMeasure
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.SmoothPeriodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.LocallyConvex.FinalTopology
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponentially Decaying Bruhat–Schwartz Space $S_E(G)$ on Modulated LCA Groups

This module constructs the exponentially decaying Bruhat–Schwartz space $S_E(G)$
(`ExpSchwartzModulated mod τ hτ`) on a second-countable $\mathbb{R}_{>0}$-modulated locally
compact abelian group $G$ equipped with a continuous homomorphic section $\tau : \mathbb{R}_{>0}
\to G$ (`Function.RightInverse τ mod`), establishes its fiberwise $G^1$-Fourier inversion,
inductive-limit locally convex topology, and section independence.

## Main declarations

- **Fiberwise $G^1$-Fourier modes**: `fiberFourierMode`, `fiberFourierMode_zero`,
  `fiberFourierMode_add`, `fiberFourierMode_smul`, `fiberFourierMode_mul_normOne`,
  `fiberFourierMode_mul_left`, `fiberFourierMode_pureTensor`.
- **Step spaces**: `IsExpSchwartzStepOn`, `IsExpSchwartzStepOn.fourierInversion`,
  `IsExpSchwartzStepOn.hasExpDecay`, `ExpSchwartzModulatedStep`, `expModStepSeminorm`,
  `ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm`, `expModStepInclCLM`,
  `expModStepEvalCLM`.
- **Section independence**: `sectionRatio`, `sectionPhaseSlope`, `fiberFourierMode_changeSection`,
  `isExpSchwartzStepOn_changeSection`, `stepChangeSectionCLM`,
  `isExpSchwartzModulated_iff_of_section`, `ExpSchwartzModulated.changeSectionCLE`.
- **Full space $S_E(G)$**: `IsExpSchwartzModulated`, `ExpSchwartzModulated`,
  `ExpSchwartzModulated.ofStep`, `ExpSchwartzModulated.ofStepCLM`,
  `ExpSchwartzModulated.evalCLM`, `ExpSchwartzModulated.continuous`,
  `ExpSchwartzModulated.hasExpDecay`, `ExpSchwartzModulated.integrable`.
-/

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

@[expose] public section

noncomputable section

namespace LocallyConvex.PeriodicSchauder

/-! ### Fiberwise $G^1$-Fourier modes -/

section FiberFourier

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Fiberwise $G^1$-Fourier mode of `φ : G → ℂ` at character
`ω : PontryaginDual (normOneSubgroup mod)` and log-modulus `u : ℝ`, computed with respect to the
normalized Haar probability measure `TauCeti.haarProb (normOneSubgroup mod)`. -/
def fiberFourierMode (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G) (φ : G → ℂ)
    (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) : ℂ :=
  compactFourierCoeff (fun g : normOneSubgroup mod ↦
    φ ((g : G) * τ (posRealExpEquiv (Multiplicative.ofAdd u)))) ω

/-- Definitional unfolding of `fiberFourierMode`. -/
theorem fiberFourierMode_def (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G) (φ : G → ℂ)
    (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    fiberFourierMode mod τ φ ω u =
      ∫ g : normOneSubgroup mod,
        φ ((g : G) * τ (posRealExpEquiv (Multiplicative.ofAdd u))) * star (ω g : ℂ)
        ∂(TauCeti.haarProb (normOneSubgroup mod)) := rfl

@[simp] theorem fiberFourierMode_zero (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G)
    (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    fiberFourierMode mod τ (0 : G → ℂ) ω u = 0 := compactFourierCoeff_zero ω

/-- Additivity of `fiberFourierMode` on continuous functions. -/
theorem fiberFourierMode_add (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G)
    {φ ψ : G → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    fiberFourierMode mod τ (φ + ψ) ω u =
      fiberFourierMode mod τ φ ω u + fiberFourierMode mod τ ψ ω u :=
  compactFourierCoeff_add (hφ.comp (continuous_subtype_val.mul continuous_const))
    (hψ.comp (continuous_subtype_val.mul continuous_const)) ω

/-- Negation formula for `fiberFourierMode`. -/
theorem fiberFourierMode_neg (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G)
    (φ : G → ℂ) (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    fiberFourierMode mod τ (-φ) ω u = -fiberFourierMode mod τ φ ω u := by
  rw [fiberFourierMode_def, fiberFourierMode_def]
  simp only [Pi.neg_apply, neg_mul, integral_neg]

/-- Scalar multiplication linearity of `fiberFourierMode`. -/
theorem fiberFourierMode_smul (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G)
    (c : ℂ) (φ : G → ℂ) (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    fiberFourierMode mod τ (fun x ↦ c * φ x) ω u = c * fiberFourierMode mod τ φ ω u :=
  compactFourierCoeff_smul c (fun g : normOneSubgroup mod ↦
    φ ((g : G) * τ (posRealExpEquiv (Multiplicative.ofAdd u)))) ω

/-- Left translation by `h : normOneSubgroup mod` multiplies the `ω`-mode by `ω h`. -/
theorem fiberFourierMode_mul_normOne (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G)
    (φ : G → ℂ) (h : normOneSubgroup mod) (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    fiberFourierMode mod τ (fun x ↦ φ ((h : G) * x)) ω u =
      (ω h : ℂ) * fiberFourierMode mod τ φ ω u := by
  rw [fiberFourierMode_def, fiberFourierMode_def, ← MeasureTheory.integral_const_mul]
  let t : G := τ (posRealExpEquiv (Multiplicative.ofAdd u))
  calc ∫ g : normOneSubgroup mod, φ ((h : G) * ((g : G) * t)) * star (ω g : ℂ)
          ∂(TauCeti.haarProb (normOneSubgroup mod))
      = ∫ g : normOneSubgroup mod,
          (ω h : ℂ) * (φ (((h * g : normOneSubgroup mod) : G) * t) * star (ω (h * g) : ℂ))
          ∂(TauCeti.haarProb (normOneSubgroup mod)) := by
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
        dsimp only
        have hunit : (ω h : ℂ) * star (ω h : ℂ) = 1 := by
          change (ω h : ℂ) * (starRingEnd ℂ) (ω h : ℂ) = 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
        have hmul : (ω (h * g) : ℂ) = (ω h : ℂ) * (ω g : ℂ) := by
          rw [map_mul]; exact Circle.coe_mul (ω h) (ω g)
        rw [Subgroup.coe_mul, mul_assoc, hmul, star_mul']
        calc φ ((h : G) * ((g : G) * t)) * star (ω g : ℂ)
            = ((ω h : ℂ) * star (ω h : ℂ)) * (φ ((h : G) * ((g : G) * t)) * star (ω g : ℂ)) := by
              rw [hunit, one_mul]
          _ = (ω h : ℂ) * (φ ((h : G) * ((g : G) * t)) * (star (ω g : ℂ) * star (ω h : ℂ))) := by
              ring
          _ = (ω h : ℂ) * (φ ((h : G) * ((g : G) * t)) * (star (ω h : ℂ) * star (ω g : ℂ))) := by
              ring
    _ = ∫ g : normOneSubgroup mod, (ω h : ℂ) * (φ ((g : G) * t) * star (ω g : ℂ))
          ∂(TauCeti.haarProb (normOneSubgroup mod)) :=
        MeasureTheory.integral_mul_left_eq_self
          (fun g : normOneSubgroup mod ↦ (ω h : ℂ) * (φ ((g : G) * t) * star (ω g : ℂ))) h

/-- Left translation by any `a : G` multiplies the `ω`-mode by `ω (splittingEquiv a).1` and
shifts the log-modulus argument by `Real.log (normVal mod a)`. -/
theorem fiberFourierMode_mul_left (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod) (φ : G → ℂ) (a : G)
    (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    fiberFourierMode mod τ (fun x ↦ φ (a * x)) ω u =
      (ω (splittingEquiv mod τ hτ a).1 : ℂ) *
        fiberFourierMode mod τ φ ω (Real.log (normVal mod a) + u) := by
  let h : normOneSubgroup mod := (splittingEquiv mod τ hτ a).1
  let v : ℝ := Real.log (normVal mod a)
  have ha : a = (h : G) * τ (posRealExpEquiv (Multiplicative.ofAdd v)) := by
    have hpos : posRealExpEquiv (Multiplicative.ofAdd v) = mod a := by
      dsimp only [v]; rw [normVal_def, ← posRealExpEquiv_symm_apply (mod a)]
      exact posRealExpEquiv.apply_symm_apply (mod a)
    rw [hpos, ← splittingEquiv_snd mod τ hτ a, ← splittingEquiv_symm_apply mod τ hτ]
    exact ((splittingEquiv mod τ hτ).symm_apply_apply a).symm
  have hshift : ∀ g : normOneSubgroup mod,
      a * ((g : G) * τ (posRealExpEquiv (Multiplicative.ofAdd u))) =
        (h : G) * ((g : G) * τ (posRealExpEquiv (Multiplicative.ofAdd (v + u)))) := fun g ↦ by
    have hexp : τ (posRealExpEquiv (Multiplicative.ofAdd v)) *
        τ (posRealExpEquiv (Multiplicative.ofAdd u)) =
        τ (posRealExpEquiv (Multiplicative.ofAdd (v + u))) := by
      rw [← map_mul, ← map_mul, ofAdd_add]
    calc a * ((g : G) * τ (posRealExpEquiv (Multiplicative.ofAdd u)))
        = ((h : G) * τ (posRealExpEquiv (Multiplicative.ofAdd v))) *
            ((g : G) * τ (posRealExpEquiv (Multiplicative.ofAdd u))) := by rw [← ha]
      _ = (h : G) * ((g : G) * (τ (posRealExpEquiv (Multiplicative.ofAdd v)) *
            τ (posRealExpEquiv (Multiplicative.ofAdd u)))) := by ac_rfl
      _ = (h : G) * ((g : G) * τ (posRealExpEquiv (Multiplicative.ofAdd (v + u)))) := by rw [hexp]
  have heq : fiberFourierMode mod τ (fun x ↦ φ (a * x)) ω u =
      fiberFourierMode mod τ (fun x ↦ φ ((h : G) * x)) ω (v + u) :=
    MeasureTheory.integral_congr_ae (Eventually.of_forall fun g ↦ by dsimp only; rw [hshift g])
  rw [heq, fiberFourierMode_mul_normOne]

/-- Fiberwise Fourier mode of a pure tensor `(ω₀, f)` selects `f u` at `ω = ω₀` and
`0` elsewhere. -/
theorem fiberFourierMode_pureTensor (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (ω₀ ω : PontryaginDual (normOneSubgroup mod)) [Decidable (ω = ω₀)] (f : ℝ → ℂ) (u : ℝ) :
    fiberFourierMode mod τ
      (fun x ↦ (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) * f (Real.log (normVal mod x))) ω u =
      if ω = ω₀ then f u else 0 := by
  classical
  rw [fiberFourierMode_def]
  let t : ℝ≥0ˣ := posRealExpEquiv (Multiplicative.ofAdd u)
  have hEq : (fun g : normOneSubgroup mod ↦
      (ω₀ (splittingEquiv mod τ hτ ((g : G) * τ t)).1 : ℂ) *
        f (Real.log (normVal mod ((g : G) * τ t))) * star (ω g : ℂ)) =
      fun g : normOneSubgroup mod ↦ f u * ((ω₀ g : ℂ) * star (ω g : ℂ)) := funext fun g ↦ by
    have hfst : (splittingEquiv mod τ hτ ((g : G) * τ t)).1 = g := by
      have hsymm := (splittingEquiv mod τ hτ).apply_symm_apply (g, t)
      rw [splittingEquiv_symm_apply] at hsymm; exact congrArg Prod.fst hsymm
    have hnorm : normVal mod ((g : G) * τ t) = Real.exp u := by
      rw [normVal_mul, normVal_eq_one_of_mem_normOneSubgroup mod g.2, one_mul, normVal_def, hτ,
        coe_posRealExpEquiv_apply, toAdd_ofAdd]
    rw [hfst, hnorm, Real.log_exp]; ring
  rw [hEq, MeasureTheory.integral_const_mul, integral_mul_star_pontryaginDual_compact]
  by_cases h : ω = ω₀
  · simp [h]
  · have hne : ω₀ ≠ ω := Ne.symm h; simp [h, hne]

end FiberFourier

/-! ### Step spaces $S_{E,S}(G)$ and fiberwise Fourier inversion -/

section StepSpace

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Step-space membership predicate `IsExpSchwartzStepOn mod τ S φ`: `φ` is continuous, its
fiberwise $G^1$-Fourier modes vanish outside `fgSubgroup S`, are $C^\infty$ on `ℝ`, and decay
simultaneously rapidly in `wordLen S ω` and exponentially in `|u|` for all derivatives. -/
def IsExpSchwartzStepOn (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G)
    (S : Finset (PontryaginDual (normOneSubgroup mod))) (φ : G → ℂ) : Prop :=
  Continuous φ ∧
    (∀ ω, ω ∉ fgSubgroup S → ∀ u : ℝ, fiberFourierMode mod τ φ ω u = 0) ∧
    (∀ ω ∈ fgSubgroup S, ContDiff ℝ (⊤ : ℕ∞) (fiberFourierMode mod τ φ ω)) ∧
    (∀ d N k : ℕ, ∃ C : ℝ, ∀ ω ∈ fgSubgroup S, ∀ u : ℝ,
      (1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
        ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) u‖ ≤ C)

/-- Definitional unfolding of `IsExpSchwartzStepOn`. -/
theorem isExpSchwartzStepOn_def (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G)
    (S : Finset (PontryaginDual (normOneSubgroup mod))) (φ : G → ℂ) :
    IsExpSchwartzStepOn mod τ S φ =
      (Continuous φ ∧
        (∀ ω, ω ∉ fgSubgroup S → ∀ u : ℝ, fiberFourierMode mod τ φ ω u = 0) ∧
        (∀ ω ∈ fgSubgroup S, ContDiff ℝ (⊤ : ℕ∞) (fiberFourierMode mod τ φ ω)) ∧
        (∀ d N k : ℕ, ∃ C : ℝ, ∀ ω ∈ fgSubgroup S, ∀ u : ℝ,
          (1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
            ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) u‖ ≤ C)) := rfl

/-- Summability of `ω ↦ ‖fiberFourierMode mod τ φ ω u‖` for `IsExpSchwartzStepOn mod τ S φ`. -/
theorem IsExpSchwartzStepOn.summable_norm_fiberFourierMode {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    {τ : ℝ≥0ˣ →ₜ* G} {S : Finset (PontryaginDual (normOneSubgroup mod))} {φ : G → ℂ}
    (hφ : IsExpSchwartzStepOn mod τ S φ) (u : ℝ) :
    Summable (fun ω : PontryaginDual (normOneSubgroup mod) ↦ ‖fiberFourierMode mod τ φ ω u‖) := by
  obtain ⟨C, hC⟩ := hφ.2.2.2 (S.card + 2) 0 0; let C' : ℝ := max C 0
  have hsub : Summable (fun ω : fgSubgroup S ↦ ‖fiberFourierMode mod τ φ (ω : _) u‖) := by
    refine ((summable_inv_one_add_wordLen_pow S (p := S.card + 2) le_rfl).mul_left
      C').of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ω ↦ ?_
    have hp : (0 : ℝ) < (1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2) := by positivity
    have hb : (1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2) *
        ‖fiberFourierMode mod τ φ (ω : _) u‖ ≤ C' := by
      have h1 := (hC ω ω.2 u).trans (le_max_left C 0)
      simpa only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, iteratedDeriv_zero] using h1
    calc ‖fiberFourierMode mod τ φ (ω : _) u‖
        = ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2) *
            ‖fiberFourierMode mod τ φ (ω : _) u‖) *
            ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹ := by field_simp [hp.ne']
      _ ≤ C' * ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hb (by positivity)
  have hsupp : Function.support
      (fun ω : PontryaginDual (normOneSubgroup mod) ↦ ‖fiberFourierMode mod τ φ ω u‖) ⊆
      (fgSubgroup S : Set (PontryaginDual (normOneSubgroup mod))) := fun ω hω ↦ by
    by_contra hnot
    exact hω (by change ‖fiberFourierMode mod τ φ ω u‖ = 0; rw [hφ.2.1 ω hnot u, norm_zero])
  exact let ⟨L, hL⟩ := hsub; ⟨L, (hasSum_subtype_iff_of_support_subset hsupp).mp hL⟩

/-- **Fiberwise Fourier inversion** for `IsExpSchwartzStepOn`: every `φ` is recovered from its
fiberwise $G^1$-Fourier modes by the absolutely convergent series
`φ x = ∑' ω, fiberFourierMode mod τ φ ω (log (normVal mod x)) * (ω (splittingEquiv x).1 : ℂ)`. -/
theorem IsExpSchwartzStepOn.fourierInversion {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    {τ : ℝ≥0ˣ →ₜ* G} (hτ : Function.RightInverse τ mod)
    {S : Finset (PontryaginDual (normOneSubgroup mod))} {φ : G → ℂ}
    (hφ : IsExpSchwartzStepOn mod τ S φ) (x : G) :
    φ x = ∑' ω : PontryaginDual (normOneSubgroup mod),
      fiberFourierMode mod τ φ ω (Real.log (normVal mod x)) *
        (ω (splittingEquiv mod τ hτ x).1 : ℂ) := by
  let u : ℝ := Real.log (normVal mod x)
  let g₀ : normOneSubgroup mod := (splittingEquiv mod τ hτ x).1
  have hx_eq : (g₀ : G) * τ (posRealExpEquiv (Multiplicative.ofAdd u)) = x := by
    have hpos : posRealExpEquiv (Multiplicative.ofAdd u) = mod x := by
      dsimp only [u]; rw [normVal_def, ← posRealExpEquiv_symm_apply (mod x)]
      exact posRealExpEquiv.apply_symm_apply (mod x)
    rw [hpos, ← splittingEquiv_snd mod τ hτ x, ← splittingEquiv_symm_apply mod τ hτ]
    exact (splittingEquiv mod τ hτ).symm_apply_apply x
  let a : DiscreteSchwartz (PontryaginDual (normOneSubgroup mod)) :=
    ⟨fun ω ↦ fiberFourierMode mod τ φ ω u, S, fun ω hω ↦ hφ.2.1 ω hω u, fun d ↦
      let ⟨C, hC⟩ := hφ.2.2.2 d 0 0
      ⟨C, fun ω hω ↦ by
        simpa only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, iteratedDeriv_zero] using
          hC ω hω u⟩⟩
  have h1 : Continuous (fun g : normOneSubgroup mod ↦
      φ ((g : G) * τ (posRealExpEquiv (Multiplicative.ofAdd u)))) :=
    hφ.1.comp (continuous_subtype_val.mul continuous_const)
  have h2 : Continuous (fourierSynthesisFun a) := continuous_fourierSynthesisFun a
  have heq : (fun g : normOneSubgroup mod ↦
      φ ((g : G) * τ (posRealExpEquiv (Multiplicative.ofAdd u)))) = fourierSynthesisFun a :=
    eq_of_compactFourierCoeff_eq h1 h2 fun ω ↦ by
      rw [compactFourierCoeff_fourierSynthesisFun a ω]; rfl
  simpa only [hx_eq, fourierSynthesisFun_def, a] using congrFun heq g₀

private theorem exp_mul_norm_le_of_step {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    {τ : ℝ≥0ˣ →ₜ* G} (hτ : Function.RightInverse τ mod)
    {S : Finset (PontryaginDual (normOneSubgroup mod))} {φ : G → ℂ}
    (hφ : IsExpSchwartzStepOn mod τ S φ) {N : ℕ} {B : ℝ}
    (hB : ∀ ω ∈ fgSubgroup S, ∀ u : ℝ,
      (1 + (wordLen S ω : ℝ)) ^ (S.card + 2) * Real.exp ((N : ℝ) * |u|) *
        ‖fiberFourierMode mod τ φ ω u‖ ≤ B) (x : G) :
    Real.exp ((N : ℝ) * |Real.log (normVal mod x)|) * ‖φ x‖ ≤
      B * ∑' ω : fgSubgroup S, ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹ := by
  let u : ℝ := Real.log (normVal mod x)
  have hsumW := summable_inv_one_add_wordLen_pow S (p := S.card + 2) le_rfl
  rw [hφ.fourierInversion hτ x]
  have hnorm_sum : Summable (fun ω : PontryaginDual (normOneSubgroup mod) ↦
      ‖fiberFourierMode mod τ φ ω u * (ω (splittingEquiv mod τ hτ x).1 : ℂ)‖) :=
    (hφ.summable_norm_fiberFourierMode u).congr fun ω ↦ by rw [norm_mul, Circle.norm_coe, mul_one]
  have hle1 : ‖∑' ω : PontryaginDual (normOneSubgroup mod),
        fiberFourierMode mod τ φ ω u * (ω (splittingEquiv mod τ hτ x).1 : ℂ)‖ ≤
      ∑' ω : PontryaginDual (normOneSubgroup mod), ‖fiberFourierMode mod τ φ ω u‖ :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans_eq <|
      tsum_congr fun ω ↦ by rw [norm_mul, Circle.norm_coe, mul_one]
  have hsupp : Function.support
      (fun ω : PontryaginDual (normOneSubgroup mod) ↦ ‖fiberFourierMode mod τ φ ω u‖) ⊆
      (fgSubgroup S : Set (PontryaginDual (normOneSubgroup mod))) := fun ω hω ↦ by
    by_contra hnot
    exact hω (by change ‖fiberFourierMode mod τ φ ω u‖ = 0; rw [hφ.2.1 ω hnot u, norm_zero])
  have hsub_sum : Summable (fun ω : fgSubgroup S ↦ ‖fiberFourierMode mod τ φ (ω : _) u‖) :=
    let ⟨L, hL⟩ := hφ.summable_norm_fiberFourierMode u
    ⟨L, (hasSum_subtype_iff_of_support_subset hsupp).mpr hL⟩
  calc Real.exp ((N : ℝ) * |u|) * ‖∑' ω : PontryaginDual (normOneSubgroup mod),
          fiberFourierMode mod τ φ ω u * (ω (splittingEquiv mod τ hτ x).1 : ℂ)‖
      ≤ Real.exp ((N : ℝ) * |u|) *
          ∑' ω : PontryaginDual (normOneSubgroup mod), ‖fiberFourierMode mod τ φ ω u‖ :=
        mul_le_mul_of_nonneg_left hle1 (Real.exp_nonneg _)
    _ = ∑' ω : fgSubgroup S, Real.exp ((N : ℝ) * |u|) * ‖fiberFourierMode mod τ φ (ω : _) u‖ := by
        rw [← tsum_subtype_eq_of_support_subset hsupp, ← tsum_mul_left]; rfl
    _ ≤ ∑' ω : fgSubgroup S, B * ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹ := by
        refine (hsub_sum.mul_left _).tsum_le_tsum (fun ω ↦ ?_) (hsumW.mul_left B)
        have hp : (0 : ℝ) < (1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2) := by positivity
        calc Real.exp ((N : ℝ) * |u|) * ‖fiberFourierMode mod τ φ (ω : _) u‖
            = ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2) * Real.exp ((N : ℝ) * |u|) *
                ‖fiberFourierMode mod τ φ (ω : _) u‖) *
                ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹ := by field_simp [hp.ne']
          _ ≤ B * ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹ :=
              mul_le_mul_of_nonneg_right (hB ω ω.2 u) (by positivity)
    _ = B * ∑' ω : fgSubgroup S, ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹ :=
        tsum_mul_left

/-- Every function satisfying `IsExpSchwartzStepOn mod τ S φ` has `HasExpDecay mod φ`. -/
theorem IsExpSchwartzStepOn.hasExpDecay {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    {τ : ℝ≥0ˣ →ₜ* G} (hτ : Function.RightInverse τ mod)
    {S : Finset (PontryaginDual (normOneSubgroup mod))} {φ : G → ℂ}
    (hφ : IsExpSchwartzStepOn mod τ S φ) : HasExpDecay mod φ := fun N ↦ by
  obtain ⟨C, hC⟩ := hφ.2.2.2 (S.card + 2) N 0
  exact ⟨max C 0 * ∑' ω : fgSubgroup S, ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹,
    fun x ↦ exp_mul_norm_le_of_step hτ hφ
      (fun ω hω u ↦ by simpa only [iteratedDeriv_zero] using (hC ω hω u).trans (le_max_left C 0)) x⟩

/-- Step space $S_{E,S}(G)$ of functions satisfying `IsExpSchwartzStepOn mod τ S`. -/
@[ext]
structure ExpSchwartzModulatedStep (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (_hτ : Function.RightInverse τ mod)
    (S : Finset (PontryaginDual (normOneSubgroup mod))) where
  /-- The underlying continuous function `G → ℂ`. -/
  toFun : G → ℂ
  /-- Proof of `IsExpSchwartzStepOn mod τ S`. -/
  isStep : IsExpSchwartzStepOn mod τ S toFun

namespace ExpSchwartzModulatedStep

variable {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod] {τ : ℝ≥0ˣ →ₜ* G}
  {hτ : Function.RightInverse τ mod} {S : Finset (PontryaginDual (normOneSubgroup mod))}

/-- Coercion of `ExpSchwartzModulatedStep` to `G → ℂ`. -/
instance instCoeFun : CoeFun (ExpSchwartzModulatedStep mod τ hτ S) (fun _ ↦ G → ℂ) :=
  ⟨ExpSchwartzModulatedStep.toFun⟩

@[simp] theorem coe_mk (f : G → ℂ) (hf : IsExpSchwartzStepOn mod τ S f) :
    ⇑(ExpSchwartzModulatedStep.mk f hf : ExpSchwartzModulatedStep mod τ hτ S) = f := rfl

/-- Pointwise extensionality for `ExpSchwartzModulatedStep`. -/
theorem ext_of_forall {φ ψ : ExpSchwartzModulatedStep mod τ hτ S} (h : ∀ x : G, φ x = ψ x) :
    φ = ψ := ExpSchwartzModulatedStep.ext (funext h)

/-- Continuity of every element of `ExpSchwartzModulatedStep`. -/
theorem continuous (φ : ExpSchwartzModulatedStep mod τ hτ S) : Continuous φ := φ.isStep.1

/-- Exponential decay of every element of `ExpSchwartzModulatedStep`. -/
theorem hasExpDecay (φ : ExpSchwartzModulatedStep mod τ hτ S) : HasExpDecay mod φ :=
  φ.isStep.hasExpDecay hτ

/-- The `ω`-th fiberwise Fourier mode of `φ : ExpSchwartzModulatedStep` as an `ExpSchwartzReal`. -/
def mode (φ : ExpSchwartzModulatedStep mod τ hτ S)
    (ω : PontryaginDual (normOneSubgroup mod)) : ExpSchwartzReal where
  toFun := fiberFourierMode mod τ φ ω
  smooth := by
    by_cases hω : ω ∈ fgSubgroup S
    · exact φ.isStep.2.2.1 ω hω
    · rw [show fiberFourierMode mod τ φ ω = 0 from funext fun u ↦ φ.isStep.2.1 ω hω u]
      exact contDiff_const
  expDecay N k := by
    by_cases hω : ω ∈ fgSubgroup S
    · obtain ⟨C, hC⟩ := φ.isStep.2.2.2 0 N k
      exact ⟨C, fun u ↦ by simpa only [pow_zero, one_mul] using hC ω hω u⟩
    · exact ⟨0, fun u ↦ by
        simp [show fiberFourierMode mod τ φ ω = 0 from funext fun t ↦ φ.isStep.2.1 ω hω t]⟩

@[simp] theorem mode_apply (φ : ExpSchwartzModulatedStep mod τ hτ S)
    (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    φ.mode ω u = fiberFourierMode mod τ φ ω u := rfl

/-- Zero element of `ExpSchwartzModulatedStep`. -/
instance instZero : Zero (ExpSchwartzModulatedStep mod τ hτ S) :=
  ⟨⟨0, continuous_const, fun ω _ u ↦ fiberFourierMode_zero mod τ ω u,
    fun ω _ ↦ by
      rw [show fiberFourierMode mod τ (0 : G → ℂ) ω = 0 from funext (fiberFourierMode_zero mod τ ω)]
      exact contDiff_const,
    fun _ _ _ ↦ ⟨0, fun ω _ u ↦ by
      rw [show fiberFourierMode mod τ (0 : G → ℂ) ω = 0 from funext (fiberFourierMode_zero mod τ ω)]
      simp⟩⟩⟩

/-- Inhabited instance for `ExpSchwartzModulatedStep`. -/
instance instInhabited : Inhabited (ExpSchwartzModulatedStep mod τ hτ S) := ⟨0⟩

@[simp] theorem coe_zero (x : G) : (0 : ExpSchwartzModulatedStep mod τ hτ S) x = 0 := rfl

/-- Pointwise addition on `ExpSchwartzModulatedStep`. -/
instance instAdd : Add (ExpSchwartzModulatedStep mod τ hτ S) where
  add φ ψ := ⟨φ.toFun + ψ.toFun, φ.continuous.add ψ.continuous,
    fun ω hω u ↦ by
      rw [fiberFourierMode_add mod τ φ.continuous ψ.continuous, φ.isStep.2.1 ω hω u,
        ψ.isStep.2.1 ω hω u, add_zero],
    fun ω hω ↦ by
      rw [show fiberFourierMode mod τ (φ.toFun + ψ.toFun) ω =
          fiberFourierMode mod τ φ ω + fiberFourierMode mod τ ψ ω from
        funext fun u ↦ fiberFourierMode_add mod τ φ.continuous ψ.continuous ω u]
      exact (φ.isStep.2.2.1 ω hω).add (ψ.isStep.2.2.1 ω hω),
    fun d N k ↦ by
      obtain ⟨C₁, hC₁⟩ := φ.isStep.2.2.2 d N k; obtain ⟨C₂, hC₂⟩ := ψ.isStep.2.2.2 d N k
      refine ⟨C₁ + C₂, fun ω hω u ↦ ?_⟩
      rw [show fiberFourierMode mod τ (φ.toFun + ψ.toFun) ω =
          fiberFourierMode mod τ φ ω + fiberFourierMode mod τ ψ ω from
        funext fun t ↦ fiberFourierMode_add mod τ φ.continuous ψ.continuous ω t,
        iteratedDeriv_add ((φ.isStep.2.2.1 ω hω).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          ((ψ.isStep.2.2.1 ω hω).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
      have h1 := mul_le_mul_of_nonneg_left (norm_add_le
        (iteratedDeriv k (fiberFourierMode mod τ φ ω) u)
        (iteratedDeriv k (fiberFourierMode mod τ ψ ω) u))
        (by positivity : 0 ≤ (1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|))
      linarith [hC₁ ω hω u, hC₂ ω hω u]⟩

@[simp] theorem coe_add (φ ψ : ExpSchwartzModulatedStep mod τ hτ S) (x : G) :
    (φ + ψ) x = φ x + ψ x := rfl

/-- Pointwise negation on `ExpSchwartzModulatedStep`. -/
instance instNeg : Neg (ExpSchwartzModulatedStep mod τ hτ S) where
  neg φ := ⟨-φ.toFun, φ.continuous.neg,
    fun ω hω u ↦ by rw [fiberFourierMode_neg, φ.isStep.2.1 ω hω u, neg_zero],
    fun ω hω ↦ by
      rw [show fiberFourierMode mod τ (-φ.toFun) ω = -fiberFourierMode mod τ φ ω from
        funext fun u ↦ fiberFourierMode_neg mod τ φ ω u]
      exact (φ.isStep.2.2.1 ω hω).neg,
    fun d N k ↦ by
      obtain ⟨C, hC⟩ := φ.isStep.2.2.2 d N k; refine ⟨C, fun ω hω u ↦ ?_⟩
      rw [show fiberFourierMode mod τ (-φ.toFun) ω = -fiberFourierMode mod τ φ ω from
        funext fun t ↦ fiberFourierMode_neg mod τ φ ω t, iteratedDeriv_neg, norm_neg]
      exact hC ω hω u⟩

@[simp] theorem coe_neg (φ : ExpSchwartzModulatedStep mod τ hτ S) (x : G) : (-φ) x = -φ x := rfl

/-- Pointwise subtraction on `ExpSchwartzModulatedStep`. -/
instance instSub : Sub (ExpSchwartzModulatedStep mod τ hτ S) where
  sub φ ψ := ⟨φ.toFun - ψ.toFun, by rw [sub_eq_add_neg]; exact (φ + (-ψ)).isStep⟩

@[simp] theorem coe_sub (φ ψ : ExpSchwartzModulatedStep mod τ hτ S) (x : G) :
    (φ - ψ) x = φ x - ψ x := rfl

/-- Pointwise scalar multiplication on `ExpSchwartzModulatedStep`. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R (ExpSchwartzModulatedStep mod τ hτ S) where
  smul r φ :=
    let c : ℂ := r • (1 : ℂ)
    have hfun : (fun x ↦ r • φ.toFun x) = fun x ↦ c * φ.toFun x :=
      funext fun x ↦ by dsimp only [c]; rw [smul_mul_assoc, one_mul]
    ⟨fun x ↦ r • φ.toFun x, hfun ▸ continuous_const.mul φ.continuous,
      fun ω hω u ↦ by rw [hfun, fiberFourierMode_smul, φ.isStep.2.1 ω hω u, mul_zero],
      fun ω hω ↦ by
        rw [show fiberFourierMode mod τ (fun x ↦ r • φ.toFun x) ω =
            c • fiberFourierMode mod τ φ ω from
          funext fun u ↦ by rw [hfun, fiberFourierMode_smul]; rfl]
        exact (φ.isStep.2.2.1 ω hω).const_smul c,
      fun d N k ↦ by
        obtain ⟨C, hC⟩ := φ.isStep.2.2.2 d N k; refine ⟨‖c‖ * max C 0, fun ω hω u ↦ ?_⟩
        rw [show fiberFourierMode mod τ (fun x ↦ r • φ.toFun x) ω =
            c • fiberFourierMode mod τ φ ω from
          funext fun t ↦ by rw [hfun, fiberFourierMode_smul]; rfl,
          iteratedDeriv_const_smul_field, norm_smul]
        calc (1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
              (‖c‖ * ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) u‖)
            = ‖c‖ * ((1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
                ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) u‖) := by ring
          _ ≤ ‖c‖ * max C 0 :=
              mul_le_mul_of_nonneg_left ((hC ω hω u).trans (le_max_left C 0)) (norm_nonneg _)⟩

@[simp] theorem coe_smul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    (r : R) (φ : ExpSchwartzModulatedStep mod τ hτ S) (x : G) : (r • φ) x = r • φ x := rfl

/-- Additive commutative group structure on `ExpSchwartzModulatedStep`. -/
instance instAddCommGroup : AddCommGroup (ExpSchwartzModulatedStep mod τ hτ S) :=
  Function.Injective.addCommGroup
    (fun φ : ExpSchwartzModulatedStep mod τ hτ S ↦ (φ : G → ℂ))
    (fun _ _ h ↦ ExpSchwartzModulatedStep.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `ExpSchwartzModulatedStep` over any `R` acting compatibly on `ℂ`. -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (ExpSchwartzModulatedStep mod τ hτ S) :=
  Function.Injective.module R
    { toFun := fun φ : ExpSchwartzModulatedStep mod τ hτ S ↦ (φ : G → ℂ),
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ExpSchwartzModulatedStep.ext h) (fun _ _ ↦ rfl)

/-- Scalar tower instance on `ExpSchwartzModulatedStep`. -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] :
    IsScalarTower R₁ R₂ (ExpSchwartzModulatedStep mod τ hτ S) where
  smul_assoc r₁ r₂ φ := ext_of_forall fun x ↦ smul_assoc r₁ r₂ (φ x)

/-- Boundedness of the weighted derivative family on `fgSubgroup S × ℝ`. -/
theorem bddAbove_stepWeight (φ : ExpSchwartzModulatedStep mod τ hτ S) (d N k : ℕ) :
    BddAbove (Set.range fun p : fgSubgroup S × ℝ ↦
      (1 + (wordLen S (p.1 : _) : ℝ)) ^ d * Real.exp ((N : ℝ) * |p.2|) *
        ‖iteratedDeriv k (fiberFourierMode mod τ φ p.1) p.2‖) := by
  obtain ⟨C, hC⟩ := φ.isStep.2.2.2 d N k; exact ⟨C, by rintro _ ⟨p, rfl⟩; exact hC p.1 p.1.2 p.2⟩

end ExpSchwartzModulatedStep

/-- The `(d, N, k)`-th seminorm on `ExpSchwartzModulatedStep mod τ hτ S`. -/
def expModStepSeminorm (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (S : Finset (PontryaginDual (normOneSubgroup mod))) (d N k : ℕ) :
    Seminorm ℂ (ExpSchwartzModulatedStep mod τ hτ S) where
  toFun φ := ⨆ p : fgSubgroup S × ℝ,
    (1 + (wordLen S (p.1 : _) : ℝ)) ^ d * Real.exp ((N : ℝ) * |p.2|) *
      ‖iteratedDeriv k (fiberFourierMode mod τ φ p.1) p.2‖
  map_zero' := by
    have h0 : ∀ p : fgSubgroup S × ℝ,
        (1 + (wordLen S (p.1 : _) : ℝ)) ^ d * Real.exp ((N : ℝ) * |p.2|) *
          ‖iteratedDeriv k (fiberFourierMode mod τ
            (0 : ExpSchwartzModulatedStep mod τ hτ S) p.1) p.2‖ = 0 := fun p ↦ by
      simp [show fiberFourierMode mod τ (0 : ExpSchwartzModulatedStep mod τ hτ S) p.1 = 0 from
        funext (fiberFourierMode_zero mod τ p.1)]
    simp [h0]
  add_le' φ ψ := ciSup_le fun p ↦ by
    have hadd : fiberFourierMode mod τ (φ + ψ : ExpSchwartzModulatedStep mod τ hτ S) p.1 =
        fiberFourierMode mod τ φ p.1 + fiberFourierMode mod τ ψ p.1 :=
      funext fun t ↦ fiberFourierMode_add mod τ φ.continuous ψ.continuous p.1 t
    rw [hadd, iteratedDeriv_add ((φ.isStep.2.2.1 p.1 p.1.2).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      ((ψ.isStep.2.2.1 p.1 p.1.2).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
    have h1 := mul_le_mul_of_nonneg_left (norm_add_le
      (iteratedDeriv k (fiberFourierMode mod τ φ p.1) p.2)
      (iteratedDeriv k (fiberFourierMode mod τ ψ p.1) p.2))
      (by positivity : 0 ≤ (1 + (wordLen S (p.1 : _) : ℝ)) ^ d * Real.exp ((N : ℝ) * |p.2|))
    linarith [le_ciSup (φ.bddAbove_stepWeight d N k) p, le_ciSup (ψ.bddAbove_stepWeight d N k) p]
  neg' φ := iSup_congr fun p ↦ by
    have hneg : fiberFourierMode mod τ (-φ : ExpSchwartzModulatedStep mod τ hτ S) p.1 =
        -fiberFourierMode mod τ φ p.1 := funext fun t ↦ fiberFourierMode_neg mod τ φ p.1 t
    rw [hneg, iteratedDeriv_neg, norm_neg]
  smul' c φ := by
    have hEq : (fun p : fgSubgroup S × ℝ ↦
        (1 + (wordLen S (p.1 : _) : ℝ)) ^ d * Real.exp ((N : ℝ) * |p.2|) *
          ‖iteratedDeriv k (fiberFourierMode mod τ
            (c • φ : ExpSchwartzModulatedStep mod τ hτ S) p.1) p.2‖) =
        fun p : fgSubgroup S × ℝ ↦ ‖c‖ *
          ((1 + (wordLen S (p.1 : _) : ℝ)) ^ d * Real.exp ((N : ℝ) * |p.2|) *
            ‖iteratedDeriv k (fiberFourierMode mod τ φ p.1) p.2‖) := funext fun p ↦ by
      have hsm : fiberFourierMode mod τ (c • φ : ExpSchwartzModulatedStep mod τ hτ S) p.1 =
          c • fiberFourierMode mod τ φ p.1 :=
        funext fun t ↦ fiberFourierMode_smul mod τ c φ p.1 t
      rw [hsm, iteratedDeriv_const_smul_field, norm_smul]; ring
    rw [hEq, ← Real.mul_iSup_of_nonneg (norm_nonneg c)]

/-- Evaluation formula for `expModStepSeminorm`. -/
theorem expModStepSeminorm_apply (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (S : Finset (PontryaginDual (normOneSubgroup mod))) (d N k : ℕ)
    (φ : ExpSchwartzModulatedStep mod τ hτ S) :
    expModStepSeminorm mod τ hτ S d N k φ =
      ⨆ p : fgSubgroup S × ℝ,
        (1 + (wordLen S (p.1 : _) : ℝ)) ^ d * Real.exp ((N : ℝ) * |p.2|) *
          ‖iteratedDeriv k (fiberFourierMode mod τ φ p.1) p.2‖ := rfl

/-- Pointwise bound by `expModStepSeminorm`. -/
theorem weight_mul_norm_iteratedDeriv_le_expModStepSeminorm {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    {τ : ℝ≥0ˣ →ₜ* G} {hτ : Function.RightInverse τ mod}
    {S : Finset (PontryaginDual (normOneSubgroup mod))}
    (φ : ExpSchwartzModulatedStep mod τ hτ S) (d N k : ℕ) (ω : fgSubgroup S) (u : ℝ) :
    (1 + (wordLen S (ω : _) : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
      ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) u‖ ≤
      expModStepSeminorm mod τ hτ S d N k φ :=
  le_ciSup (φ.bddAbove_stepWeight d N k) (ω, u)

namespace ExpSchwartzModulatedStep

variable {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod] {τ : ℝ≥0ˣ →ₜ* G}
  {hτ : Function.RightInverse τ mod} {S : Finset (PontryaginDual (normOneSubgroup mod))}

/-- Canonical uniform structure on `ExpSchwartzModulatedStep mod τ hτ S`. -/
instance instUniformSpace : UniformSpace (ExpSchwartzModulatedStep mod τ hτ S) :=
  (SeminormFamily.moduleFilterBasis (fun i : ℕ × ℕ × ℕ ↦
    expModStepSeminorm mod τ hτ S i.1 i.2.1 i.2.2)).toAddGroupFilterBasis.uniformSpace

/-- `ExpSchwartzModulatedStep` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (ExpSchwartzModulatedStep mod τ hτ S) :=
  (SeminormFamily.moduleFilterBasis (fun i : ℕ × ℕ × ℕ ↦
    expModStepSeminorm mod τ hτ S i.1 i.2.1 i.2.2)).toAddGroupFilterBasis.isUniformAddGroup

/-- `WithSeminorms` characterization of `ExpSchwartzModulatedStep`. -/
theorem withSeminorms_expModStepSeminorm :
    WithSeminorms (fun i : ℕ × ℕ × ℕ ↦ expModStepSeminorm mod τ hτ S i.1 i.2.1 i.2.2) := ⟨rfl⟩

/-- Complex scalar multiplication is continuous on `ExpSchwartzModulatedStep`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (ExpSchwartzModulatedStep mod τ hτ S) :=
  (withSeminorms_expModStepSeminorm (mod := mod) (τ := τ) (hτ := hτ) (S := S)).continuousSMul

/-- Real scalar multiplication is continuous on `ExpSchwartzModulatedStep`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (ExpSchwartzModulatedStep mod τ hτ S) :=
  IsScalarTower.continuousSMul ℂ

/-- `ExpSchwartzModulatedStep` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ExpSchwartzModulatedStep mod τ hτ S) :=
  (withSeminorms_expModStepSeminorm (mod := mod) (τ := τ) (hτ := hτ) (S := S)).toLocallyConvexSpace

/-- `ExpSchwartzModulatedStep` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (ExpSchwartzModulatedStep mod τ hτ S) := by
  have : T1Space (ExpSchwartzModulatedStep mod τ hτ S) :=
    (withSeminorms_expModStepSeminorm (mod := mod) (τ := τ) (hτ := hτ) (S := S)).T1_of_separating
      fun φ hφ ↦ by
      by_contra hzero; push Not at hzero; refine hφ (ext_of_forall fun x ↦ ?_)
      rw [φ.isStep.fourierInversion hτ x, coe_zero]
      have hall : ∀ ω : PontryaginDual (normOneSubgroup mod),
          fiberFourierMode mod τ φ ω (Real.log (normVal mod x)) *
            (ω (splittingEquiv mod τ hτ x).1 : ℂ) = 0 := fun ω ↦ by
        by_cases hω : ω ∈ fgSubgroup S
        · have hle := weight_mul_norm_iteratedDeriv_le_expModStepSeminorm φ 0 0 0 ⟨ω, hω⟩
            (Real.log (normVal mod x))
          simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, Real.exp_zero, iteratedDeriv_zero,
            hzero (0, 0, 0)] at hle
          rw [norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)), zero_mul]
        · rw [φ.isStep.2.1 ω hω _, zero_mul]
      simp [hall]
  infer_instance

end ExpSchwartzModulatedStep

/-- Monotonicity of `IsExpSchwartzStepOn` under `fgSubgroup S₁ ≤ fgSubgroup S₂`. -/
theorem IsExpSchwartzStepOn.mono {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    {τ : ℝ≥0ˣ →ₜ* G} {S₁ S₂ : Finset (PontryaginDual (normOneSubgroup mod))}
    (h : fgSubgroup S₁ ≤ fgSubgroup S₂) {φ : G → ℂ} (hφ : IsExpSchwartzStepOn mod τ S₁ φ) :
    IsExpSchwartzStepOn mod τ S₂ φ := by
  obtain ⟨C, hC1, hC⟩ := exists_wordLen_le_const_mul_of_fgSubgroup_le h
  have h1le : ∀ ω ∈ fgSubgroup S₁,
      1 + (wordLen S₂ ω : ℝ) ≤ (C : ℝ) * (1 + (wordLen S₁ ω : ℝ)) := fun ω hω ↦ by
    have hCR : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC1
    have hw : (wordLen S₂ ω : ℝ) ≤ (C : ℝ) * (wordLen S₁ ω : ℝ) := by exact_mod_cast hC ω hω
    linarith
  refine ⟨hφ.1, fun ω hω u ↦ hφ.2.1 ω (fun h1 ↦ hω (h h1)) u, fun ω _ ↦ ?_, fun d N k ↦ ?_⟩
  · by_cases h1 : ω ∈ fgSubgroup S₁
    · exact hφ.2.2.1 ω h1
    · rw [show fiberFourierMode mod τ φ ω = 0 from funext fun u ↦ hφ.2.1 ω h1 u]
      exact contDiff_const
  · obtain ⟨M, hM⟩ := hφ.2.2.2 d N k; refine ⟨(C : ℝ) ^ d * max M 0, fun ω _ u ↦ ?_⟩
    by_cases h1 : ω ∈ fgSubgroup S₁
    · have hpow : (1 + (wordLen S₂ ω : ℝ)) ^ d ≤ (C : ℝ) ^ d * (1 + (wordLen S₁ ω : ℝ)) ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (h1le ω h1) d
      calc (1 + (wordLen S₂ ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
              ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) u‖
          ≤ ((C : ℝ) ^ d * (1 + (wordLen S₁ ω : ℝ)) ^ d) * Real.exp ((N : ℝ) * |u|) *
              ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) u‖ := by gcongr
        _ = (C : ℝ) ^ d * ((1 + (wordLen S₁ ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
              ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) u‖) := by ring
        _ ≤ (C : ℝ) ^ d * max M 0 :=
            mul_le_mul_of_nonneg_left ((hM ω h1 u).trans (le_max_left M 0)) (by positivity)
    · rw [show fiberFourierMode mod τ φ ω = 0 from funext fun t ↦ hφ.2.1 ω h1 t,
        iteratedDeriv_const_zero, norm_zero, mul_zero]; positivity

/-- Continuous inclusion `expModStepInclCLM` for `fgSubgroup S₁ ≤ fgSubgroup S₂`. -/
def expModStepInclCLM {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    {τ : ℝ≥0ˣ →ₜ* G} {hτ : Function.RightInverse τ mod}
    {S₁ S₂ : Finset (PontryaginDual (normOneSubgroup mod))} (h : fgSubgroup S₁ ≤ fgSubgroup S₂) :
    ExpSchwartzModulatedStep mod τ hτ S₁ →L[ℂ] ExpSchwartzModulatedStep mod τ hτ S₂ :=
  let C : ℕ := (exists_wordLen_le_const_mul_of_fgSubgroup_le h).choose
  have h1le : ∀ ω ∈ fgSubgroup S₁,
      1 + (wordLen S₂ ω : ℝ) ≤ (C : ℝ) * (1 + (wordLen S₁ ω : ℝ)) := fun ω hω ↦ by
    have hCR : (1 : ℝ) ≤ (C : ℝ) := by
      exact_mod_cast (exists_wordLen_le_const_mul_of_fgSubgroup_le h).choose_spec.1
    have hw : (wordLen S₂ ω : ℝ) ≤ (C : ℝ) * (wordLen S₁ ω : ℝ) := by
      exact_mod_cast (exists_wordLen_le_const_mul_of_fgSubgroup_le h).choose_spec.2 ω hω
    linarith
  let f : ExpSchwartzModulatedStep mod τ hτ S₁ →ₗ[ℂ] ExpSchwartzModulatedStep mod τ hτ S₂ :=
    { toFun := fun φ ↦ ⟨φ.toFun, φ.isStep.mono h⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ ExpSchwartzModulatedStep.ext_of_forall fun _ ↦ rfl }
  { __ := f
    cont :=
      (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm (mod := mod) (τ := τ) (hτ := hτ)
        (S := S₁)).continuous_of_isBounded
        (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm (mod := mod) (τ := τ) (hτ := hτ)
          (S := S₂)) f fun ⟨d, N, k⟩ ↦
        ⟨{(d, N, k)}, ⟨(C : ℝ) ^ d, by positivity⟩, fun φ ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton]
          change expModStepSeminorm mod τ hτ S₂ d N k (f φ) ≤
            (C : ℝ) ^ d * expModStepSeminorm mod τ hτ S₁ d N k φ
          rw [expModStepSeminorm_apply]; refine ciSup_le fun ⟨ω, u⟩ ↦ ?_
          by_cases h1 : ω.1 ∈ fgSubgroup S₁
          · have hpow : (1 + (wordLen S₂ ω.1 : ℝ)) ^ d ≤
                (C : ℝ) ^ d * (1 + (wordLen S₁ ω.1 : ℝ)) ^ d := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (h1le ω.1 h1) d
            calc (1 + (wordLen S₂ ω.1 : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
                    ‖iteratedDeriv k (fiberFourierMode mod τ φ ω.1) u‖
                ≤ ((C : ℝ) ^ d * (1 + (wordLen S₁ ω.1 : ℝ)) ^ d) * Real.exp ((N : ℝ) * |u|) *
                    ‖iteratedDeriv k (fiberFourierMode mod τ φ ω.1) u‖ := by gcongr
              _ = (C : ℝ) ^ d * ((1 + (wordLen S₁ ω.1 : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
                    ‖iteratedDeriv k (fiberFourierMode mod τ φ ω.1) u‖) := by ring
              _ ≤ (C : ℝ) ^ d * expModStepSeminorm mod τ hτ S₁ d N k φ :=
                  mul_le_mul_of_nonneg_left
                    (weight_mul_norm_iteratedDeriv_le_expModStepSeminorm φ d N k ⟨ω.1, h1⟩ u)
                    (by positivity)
          · have hz : fiberFourierMode mod τ (f φ) ω.1 = 0 :=
              funext fun t ↦ φ.isStep.2.1 ω.1 h1 t
            rw [hz, iteratedDeriv_const_zero, norm_zero, mul_zero]
            exact mul_nonneg (by positivity) (apply_nonneg _ _)⟩ }

@[simp] theorem expModStepInclCLM_apply {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    {τ : ℝ≥0ˣ →ₜ* G} {hτ : Function.RightInverse τ mod}
    {S₁ S₂ : Finset (PontryaginDual (normOneSubgroup mod))} (h : fgSubgroup S₁ ≤ fgSubgroup S₂)
    (φ : ExpSchwartzModulatedStep mod τ hτ S₁) (x : G) :
    expModStepInclCLM h φ x = φ x := rfl

/-- Point evaluation `φ ↦ φ x` as a continuous linear functional on `ExpSchwartzModulatedStep`. -/
def expModStepEvalCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (S : Finset (PontryaginDual (normOneSubgroup mod))) (x : G) :
    ExpSchwartzModulatedStep mod τ hτ S →L[ℂ] ℂ :=
  let f : ExpSchwartzModulatedStep mod τ hτ S →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ φ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let K : ℝ := ∑' ω : fgSubgroup S, ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹
  { __ := f
    cont :=
      (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm (mod := mod) (τ := τ) (hτ := hτ)
        (S := S)).continuous_of_isBounded (norm_withSeminorms ℂ ℂ) f fun _ ↦
        ⟨{(S.card + 2, 0, 0)}, ⟨K, tsum_nonneg fun _ ↦ by positivity⟩, fun φ ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, coe_normSeminorm]
          change ‖φ x‖ ≤ K * expModStepSeminorm mod τ hτ S (S.card + 2) 0 0 φ
          have h := exp_mul_norm_le_of_step hτ φ.isStep (N := 0)
            (fun ω hω u ↦ by
              simpa only [iteratedDeriv_zero] using
                weight_mul_norm_iteratedDeriv_le_expModStepSeminorm φ (S.card + 2) 0 0 ⟨ω, hω⟩ u) x
          simpa only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, mul_comm K] using h⟩ }

@[simp] theorem expModStepEvalCLM_apply (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (S : Finset (PontryaginDual (normOneSubgroup mod))) (x : G)
    (φ : ExpSchwartzModulatedStep mod τ hτ S) :
    expModStepEvalCLM mod τ hτ S x φ = φ x := rfl

end StepSpace

/-! ### Section independence -/

section SectionIndependence

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma iteratedDeriv_cexp_const_mul (c : ℂ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) u =
      c ^ k * Complex.exp (c * (u : ℂ)) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) =
      fun t : ℝ ↦ c ^ k * Complex.exp (c * (t : ℂ)) from funext ih]
    have hd : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
    rw [(hd.cexp.const_mul (c ^ k)).deriv, pow_succ]; ring

/-- Underlying group homomorphism of `sectionRatio`. -/
def sectionRatioHom (mod : G →ₜ* ℝ≥0ˣ) (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G)
    (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod) :
    ℝ≥0ˣ →* normOneSubgroup mod where
  toFun t := ⟨τ₂ t * (τ₁ t)⁻¹, by
    rw [mem_normOneSubgroup_iff, map_mul, map_inv, hτ₂ t, hτ₁ t, mul_inv_cancel]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' s t := Subtype.ext (by
    change τ₂ (s * t) * (τ₁ (s * t))⁻¹ = (τ₂ s * (τ₁ s)⁻¹) * (τ₂ t * (τ₁ t)⁻¹)
    rw [map_mul, map_mul, mul_inv]; ac_rfl)

/-- Continuous homomorphism `t ↦ ⟨τ₂ t * (τ₁ t)⁻¹, _⟩ : ℝ≥0ˣ →ₜ* normOneSubgroup mod` measuring
the discrepancy between two continuous homomorphic sections of `mod`. -/
def sectionRatio (mod : G →ₜ* ℝ≥0ˣ) (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G)
    (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod) :
    ℝ≥0ˣ →ₜ* normOneSubgroup mod where
  toMonoidHom := sectionRatioHom mod τ₁ τ₂ hτ₁ hτ₂
  continuous_toFun := (τ₂.continuous.mul τ₁.continuous.inv).subtype_mk _

@[simp] theorem coe_sectionRatio_apply (mod : G →ₜ* ℝ≥0ˣ) (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G)
    (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod) (t : ℝ≥0ˣ) :
    (sectionRatio mod τ₁ τ₂ hτ₁ hτ₂ t : G) = τ₂ t * (τ₁ t)⁻¹ := rfl

/-- Real phase slope `sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω` such that
`ω (τ₂ (exp u) * (τ₁ (exp u))⁻¹) = exp (i * slope * u)`. -/
def sectionPhaseSlope (mod : G →ₜ* ℝ≥0ˣ) (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G)
    (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod)
    (ω : PontryaginDual (normOneSubgroup mod)) : ℝ :=
  (existsUnique_posRealChar (ω.comp (sectionRatio mod τ₁ τ₂ hτ₁ hτ₂))).choose

private theorem sectionPhaseSlope_spec (mod : G →ₜ* ℝ≥0ˣ) (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G)
    (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod)
    (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    (ω (sectionRatio mod τ₁ τ₂ hτ₁ hτ₂ (posRealExpEquiv (Multiplicative.ofAdd u))) : ℂ) =
      Complex.exp ((sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω * Complex.I) * (u : ℂ)) := by
  have hspec := (existsUnique_posRealChar (ω.comp (sectionRatio mod τ₁ τ₂ hτ₁ hτ₂))).choose_spec.1
  have happ := congrArg (fun η : PontryaginDual ℝ≥0ˣ ↦
    (η (posRealExpEquiv (Multiplicative.ofAdd u)) : ℂ)) hspec
  change (ω (sectionRatio mod τ₁ τ₂ hτ₁ hτ₂ (posRealExpEquiv (Multiplicative.ofAdd u))) : ℂ) =
    (posRealChar (sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω)
      (posRealExpEquiv (Multiplicative.ofAdd u)) : ℂ) at happ
  rw [happ, coe_posRealChar_apply, coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp]
  congr 1; ring

private theorem sectionPhaseSlope_mul (mod : G →ₜ* ℝ≥0ˣ) (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G)
    (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod)
    (ω₁ ω₂ : PontryaginDual (normOneSubgroup mod)) :
    sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ (ω₁ * ω₂) =
      sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω₁ + sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω₂ := by
  have huniq := (existsUnique_posRealChar
    ((ω₁ * ω₂).comp (sectionRatio mod τ₁ τ₂ hτ₁ hτ₂))).choose_spec.2
  refine (huniq (sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω₁ + sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω₂)
    ?_).symm
  dsimp only
  rw [posRealChar_add]
  have h1 := (existsUnique_posRealChar (ω₁.comp (sectionRatio mod τ₁ τ₂ hτ₁ hτ₂))).choose_spec.1
  have h2 := (existsUnique_posRealChar (ω₂.comp (sectionRatio mod τ₁ τ₂ hτ₁ hτ₂))).choose_spec.1
  exact PontryaginDual.ext fun t ↦ by
    have h1' := congrArg (fun η : PontryaginDual ℝ≥0ˣ ↦ η t) h1
    have h2' := congrArg (fun η : PontryaginDual ℝ≥0ˣ ↦ η t) h2
    exact congrArg₂ (· * ·) h1' h2'

private theorem exists_abs_sectionPhaseSlope_le (mod : G →ₜ* ℝ≥0ˣ) (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G)
    (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod)
    (S : Finset (PontryaginDual (normOneSubgroup mod))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω ∈ fgSubgroup S,
      |sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω| ≤ M * (wordLen S ω : ℝ) := by
  let M : ℝ := ∑ s : S, |sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ (s : _)|
  have hone : sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ 1 = 0 := by
    have h := sectionPhaseSlope_mul mod τ₁ τ₂ hτ₁ hτ₂ 1 1; rw [mul_one] at h; linarith
  let f : PontryaginDual (normOneSubgroup mod) →* Multiplicative ℝ :=
    { toFun := fun η ↦ Multiplicative.ofAdd (sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ η)
      map_one' := by simp [hone]
      map_mul' := fun η₁ η₂ ↦ by simp [sectionPhaseSlope_mul, ofAdd_add] }
  refine ⟨M, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun ω hω ↦ ?_⟩
  obtain ⟨n, hprod, hsum⟩ := exists_coeff_wordLen hω
  have hlin : sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω =
      ∑ s : S, (n s : ℝ) * sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ (s : _) := by
    have h1 := congrArg Multiplicative.toAdd
      (hprod ▸ map_prod f (fun s : S ↦ (s : PontryaginDual (normOneSubgroup mod)) ^ n s)
        Finset.univ)
    rw [toAdd_prod] at h1; change Multiplicative.toAdd (f ω) = _; rw [h1]
    exact Finset.sum_congr rfl fun s _ ↦ by
      have hz := congrArg Multiplicative.toAdd
        (map_zpow f (s : PontryaginDual (normOneSubgroup mod)) (n s))
      simpa [f, toAdd_zpow, zsmul_eq_mul] using hz
  rw [hlin]
  calc |∑ s : S, (n s : ℝ) * sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ (s : _)|
      ≤ ∑ s : S, |(n s : ℝ) * sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ (s : _)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : S, ((n s).natAbs : ℝ) * |sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ (s : _)| :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ ≤ ∑ s : S, ((n s).natAbs : ℝ) * M := Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun t : S ↦ |sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ (t : _)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)) (Nat.cast_nonneg _)
    _ = M * (wordLen S ω : ℝ) := by rw [← Finset.sum_mul, mul_comm]; congr 1; exact_mod_cast hsum

variable [MeasurableSpace G] [BorelSpace G]

/-- Exact change-of-section formula for `fiberFourierMode`: changing section from `τ₁` to `τ₂`
multiplies the `ω`-mode by the unitary phase `u ↦ Complex.exp (c_ω * I * u)`. -/
theorem fiberFourierMode_changeSection (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G) (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod)
    (φ : G → ℂ) (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    fiberFourierMode mod τ₂ φ ω u =
      Complex.exp ((sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω * Complex.I) * (u : ℂ)) *
        fiberFourierMode mod τ₁ φ ω u := by
  let t : ℝ≥0ˣ := posRealExpEquiv (Multiplicative.ofAdd u)
  let h : normOneSubgroup mod := sectionRatio mod τ₁ τ₂ hτ₁ hτ₂ t
  have hmul : ∀ g : normOneSubgroup mod, (g : G) * τ₂ t = (h : G) * ((g : G) * τ₁ t) := fun g ↦ by
    dsimp only [h]; rw [coe_sectionRatio_apply]
    calc (g : G) * τ₂ t = τ₂ t * (τ₁ t)⁻¹ * τ₁ t * (g : G) := by
          rw [inv_mul_cancel_right, mul_comm]
      _ = (τ₂ t * (τ₁ t)⁻¹) * ((g : G) * τ₁ t) := by
          rw [mul_assoc, mul_comm (τ₁ t) (g : G)]
  have h1 : fiberFourierMode mod τ₂ φ ω u =
      fiberFourierMode mod τ₁ (fun x ↦ φ ((h : G) * x)) ω u :=
    MeasureTheory.integral_congr_ae (Eventually.of_forall fun g ↦ by dsimp only; rw [hmul g])
  rw [h1, fiberFourierMode_mul_normOne, sectionPhaseSlope_spec mod τ₁ τ₂ hτ₁ hτ₂ ω u]

private theorem changeSection_leibniz_bound {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G) (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod)
    {S : Finset (PontryaginDual (normOneSubgroup mod))} {φ : G → ℂ} {M : ℝ}
    (hM : ∀ ω ∈ fgSubgroup S, |sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω| ≤ M * (wordLen S ω : ℝ))
    (hdiff : ∀ ω ∈ fgSubgroup S, ContDiff ℝ (⊤ : ℕ∞) (fiberFourierMode mod τ₁ φ ω))
    (d N k : ℕ) {ω : PontryaginDual (normOneSubgroup mod)} (hω : ω ∈ fgSubgroup S) (u : ℝ) :
    (1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
        ‖iteratedDeriv k (fiberFourierMode mod τ₂ φ ω) u‖ ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (max M 1) ^ j *
        ((1 + (wordLen S ω : ℝ)) ^ (d + k) * Real.exp ((N : ℝ) * |u|) *
          ‖iteratedDeriv (k - j) (fiberFourierMode mod τ₁ φ ω) u‖) := by
  let M' : ℝ := max M 1
  have hM'_pos : 0 ≤ M' := le_trans zero_le_one (le_max_right M 1)
  set c : ℂ := (sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω : ℂ) * Complex.I
  have hc_le : ‖c‖ ≤ M' * (1 + (wordLen S ω : ℝ)) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc |sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω|
        ≤ M * (wordLen S ω : ℝ) := hM ω hω
      _ ≤ M' * (wordLen S ω : ℝ) := mul_le_mul_of_nonneg_right (le_max_left M 1) (Nat.cast_nonneg _)
      _ ≤ M' * (1 + (wordLen S ω : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hM'_pos
  have heq : fiberFourierMode mod τ₂ φ ω =
      (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) * fiberFourierMode mod τ₁ φ ω :=
    funext fun t ↦ fiberFourierMode_changeSection mod τ₁ τ₂ hτ₁ hτ₂ φ ω t
  have hcd_exp : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hleib : iteratedDeriv k (fiberFourierMode mod τ₂ φ ω) u =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (c ^ j * Complex.exp (c * (u : ℂ))) *
        iteratedDeriv (k - j) (fiberFourierMode mod τ₁ φ ω) u := by
    rw [heq, iteratedDeriv_mul
      (hcd_exp.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      ((hdiff ω hω).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [iteratedDeriv_cexp_const_mul]
  have hexp_norm : ‖Complex.exp (c * (u : ℂ))‖ = 1 := by
    have harg : c * (u : ℂ) = ((sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω * u : ℝ) : ℂ) * Complex.I :=
      by dsimp only [c]; push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hleib]
  calc (1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
          ‖∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (c ^ j * Complex.exp (c * (u : ℂ))) *
            iteratedDeriv (k - j) (fiberFourierMode mod τ₁ φ ω) u‖
      ≤ (1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
          ∑ j ∈ Finset.range (k + 1), ‖(k.choose j : ℂ) * (c ^ j * Complex.exp (c * (u : ℂ))) *
            iteratedDeriv (k - j) (fiberFourierMode mod τ₁ φ ω) u‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ‖c‖ ^ j *
          ((1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
            ‖iteratedDeriv (k - j) (fiberFourierMode mod τ₁ φ ω) u‖) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hexp_norm, mul_one]; ring
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M' ^ j *
          ((1 + (wordLen S ω : ℝ)) ^ (d + k) * Real.exp ((N : ℝ) * |u|) *
            ‖iteratedDeriv (k - j) (fiberFourierMode mod τ₁ φ ω) u‖) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcj : ‖c‖ ^ j ≤ M' ^ j * (1 + (wordLen S ω : ℝ)) ^ j := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hc_le j
        have hpow_le : (1 + (wordLen S ω : ℝ)) ^ j * (1 + (wordLen S ω : ℝ)) ^ d ≤
            (1 + (wordLen S ω : ℝ)) ^ (d + k) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (wordLen S ω)]) (by omega)
        calc (k.choose j : ℝ) * ‖c‖ ^ j * ((1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
                ‖iteratedDeriv (k - j) (fiberFourierMode mod τ₁ φ ω) u‖)
            ≤ (k.choose j : ℝ) * (M' ^ j * (1 + (wordLen S ω : ℝ)) ^ j) *
                ((1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
                  ‖iteratedDeriv (k - j) (fiberFourierMode mod τ₁ φ ω) u‖) := by gcongr
          _ = (k.choose j : ℝ) * M' ^ j *
                (((1 + (wordLen S ω : ℝ)) ^ j * (1 + (wordLen S ω : ℝ)) ^ d) *
                  Real.exp ((N : ℝ) * |u|) *
                  ‖iteratedDeriv (k - j) (fiberFourierMode mod τ₁ φ ω) u‖) := by ring
          _ ≤ (k.choose j : ℝ) * M' ^ j * ((1 + (wordLen S ω : ℝ)) ^ (d + k) *
                Real.exp ((N : ℝ) * |u|) *
                ‖iteratedDeriv (k - j) (fiberFourierMode mod τ₁ φ ω) u‖) := by gcongr

/-- Step-level section independence:
`IsExpSchwartzStepOn mod τ₁ S φ → IsExpSchwartzStepOn mod τ₂ S φ`. -/
theorem isExpSchwartzStepOn_changeSection {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G) (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod)
    {S : Finset (PontryaginDual (normOneSubgroup mod))} {φ : G → ℂ}
    (hφ : IsExpSchwartzStepOn mod τ₁ S φ) : IsExpSchwartzStepOn mod τ₂ S φ := by
  obtain ⟨M, -, hM⟩ := exists_abs_sectionPhaseSlope_le mod τ₁ τ₂ hτ₁ hτ₂ S
  refine ⟨hφ.1, fun ω hω u ↦ by rw [fiberFourierMode_changeSection mod τ₁ τ₂ hτ₁ hτ₂,
      hφ.2.1 ω hω u, mul_zero], fun ω hω ↦ ?_, fun d N k ↦ ?_⟩
  · rw [show fiberFourierMode mod τ₂ φ ω =
      (fun u : ℝ ↦ Complex.exp ((sectionPhaseSlope mod τ₁ τ₂ hτ₁ hτ₂ ω * Complex.I) * (u : ℂ))) *
        fiberFourierMode mod τ₁ φ ω from
      funext fun u ↦ fiberFourierMode_changeSection mod τ₁ τ₂ hτ₁ hτ₂ φ ω u]
    exact (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul
      (hφ.2.2.1 ω hω)
  · choose C hC using fun j : ℕ ↦ hφ.2.2.2 (d + k) N j
    refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (max M 1) ^ j * max (C (k - j)) 0,
      fun ω hω u ↦ (changeSection_leibniz_bound τ₁ τ₂ hτ₁ hτ₂ hM hφ.2.2.1 d N k hω u).trans <|
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          ((hC (k - j) ω hω u).trans (le_max_left _ 0))
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _))⟩

/-- Continuous linear map between step spaces induced by changing section from `τ₁` to `τ₂`. -/
def stepChangeSectionCLM {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G) (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod)
    (S : Finset (PontryaginDual (normOneSubgroup mod))) :
    ExpSchwartzModulatedStep mod τ₁ hτ₁ S →L[ℂ] ExpSchwartzModulatedStep mod τ₂ hτ₂ S :=
  let f : ExpSchwartzModulatedStep mod τ₁ hτ₁ S →ₗ[ℂ] ExpSchwartzModulatedStep mod τ₂ hτ₂ S :=
    { toFun := fun φ ↦ ⟨φ.toFun, isExpSchwartzStepOn_changeSection τ₁ τ₂ hτ₁ hτ₂ φ.isStep⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ ExpSchwartzModulatedStep.ext_of_forall fun _ ↦ rfl }
  { __ := f
    cont :=
      (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm (mod := mod) (τ := τ₁) (hτ := hτ₁)
        (S := S)).continuous_of_isBounded
        (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm (mod := mod) (τ := τ₂)
          (hτ := hτ₂) (S := S)) f
        fun ⟨d, N, k⟩ ↦ by
        obtain ⟨M, -, hM⟩ := exists_abs_sectionPhaseSlope_le mod τ₁ τ₂ hτ₁ hτ₂ S
        let gIdx : ℕ → ℕ × ℕ × ℕ := fun j ↦ (d + k, N, k - j)
        let s : Finset (ℕ × ℕ × ℕ) := (Finset.range (k + 1)).image gIdx
        let K : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (max M 1) ^ j
        have hM1 : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
        refine ⟨s, ⟨K, Finset.sum_nonneg fun _ _ ↦ by positivity⟩, fun φ ↦ ?_⟩
        simp only [Seminorm.comp_apply]
        change expModStepSeminorm mod τ₂ hτ₂ S d N k (f φ) ≤
          K * (s.sup (fun i : ℕ × ℕ × ℕ ↦ expModStepSeminorm mod τ₁ hτ₁ S i.1 i.2.1 i.2.2)) φ
        rw [expModStepSeminorm_apply]; refine ciSup_le fun ⟨ω, u⟩ ↦ ?_
        rw [Finset.sum_mul]
        exact (changeSection_leibniz_bound τ₁ τ₂ hτ₁ hτ₂ hM φ.isStep.2.2.1 d N k ω.2 u).trans <|
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            ((weight_mul_norm_iteratedDeriv_le_expModStepSeminorm φ (d + k) N (k - j) ω u).trans
              (Seminorm.le_finset_sup_apply
                (p := fun i : ℕ × ℕ × ℕ ↦ expModStepSeminorm mod τ₁ hτ₁ S i.1 i.2.1 i.2.2)
                (Finset.mem_image_of_mem gIdx hj))) (by positivity) }

end SectionIndependence

/-! ### Full exponentially decaying Bruhat–Schwartz space $S_E(G)$ -/

section FullSpace

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Membership predicate `IsExpSchwartzModulated mod τ φ` for $S_E(G)$. -/
def IsExpSchwartzModulated (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G)
    (φ : G → ℂ) : Prop :=
  ∃ S : Finset (PontryaginDual (normOneSubgroup mod)), IsExpSchwartzStepOn mod τ S φ

/-- Definitional unfolding of `IsExpSchwartzModulated`. -/
theorem isExpSchwartzModulated_def (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G)
    (φ : G → ℂ) :
    IsExpSchwartzModulated mod τ φ =
      (∃ S : Finset (PontryaginDual (normOneSubgroup mod)), IsExpSchwartzStepOn mod τ S φ) := rfl

@[simp] theorem isExpSchwartzModulated_iff {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    {τ : ℝ≥0ˣ →ₜ* G} {φ : G → ℂ} :
    IsExpSchwartzModulated mod τ φ ↔
      ∃ S : Finset (PontryaginDual (normOneSubgroup mod)), IsExpSchwartzStepOn mod τ S φ := Iff.rfl

/-- **Section independence of $S_E(G)$**: `IsExpSchwartzModulated` is independent
of the choice of continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G`. -/
theorem isExpSchwartzModulated_iff_of_section (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G) (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod)
    (φ : G → ℂ) :
    IsExpSchwartzModulated mod τ₁ φ ↔ IsExpSchwartzModulated mod τ₂ φ :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨S, isExpSchwartzStepOn_changeSection τ₁ τ₂ hτ₁ hτ₂ hS⟩,
    fun ⟨S, hS⟩ ↦ ⟨S, isExpSchwartzStepOn_changeSection τ₂ τ₁ hτ₂ hτ₁ hS⟩⟩

/-- The exponentially decaying Bruhat–Schwartz space $S_E(G)$ on an $\mathbb{R}_{>0}$-modulated
LCA group `G`, equipped with the inductive-limit locally convex topology from its step spaces
`ExpSchwartzModulatedStep mod τ hτ S`. -/
@[ext]
structure ExpSchwartzModulated (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (_hτ : Function.RightInverse τ mod) where
  /-- The underlying continuous function `G → ℂ`. -/
  toFun : G → ℂ
  /-- Proof that `toFun` lies in some step space `ExpSchwartzModulatedStep mod τ hτ S`. -/
  isExpSchwartz : IsExpSchwartzModulated mod τ toFun

namespace ExpSchwartzModulated

variable {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod] {τ : ℝ≥0ˣ →ₜ* G}
  {hτ : Function.RightInverse τ mod}

/-- Coercion of `ExpSchwartzModulated` to `G → ℂ`. -/
instance instCoeFun : CoeFun (ExpSchwartzModulated mod τ hτ) (fun _ ↦ G → ℂ) :=
  ⟨ExpSchwartzModulated.toFun⟩

@[simp] theorem coe_mk (f : G → ℂ) (hf : IsExpSchwartzModulated mod τ f) :
    ⇑(ExpSchwartzModulated.mk f hf : ExpSchwartzModulated mod τ hτ) = f := rfl

/-- Pointwise extensionality for `ExpSchwartzModulated`. -/
theorem ext_of_forall {φ ψ : ExpSchwartzModulated mod τ hτ} (h : ∀ x : G, φ x = ψ x) :
    φ = ψ := ExpSchwartzModulated.ext (funext h)

/-- Every element of `ExpSchwartzModulated` is continuous. -/
theorem continuous (φ : ExpSchwartzModulated mod τ hτ) : Continuous φ :=
  let ⟨_, hS⟩ := φ.isExpSchwartz; hS.1

/-- Every element of `ExpSchwartzModulated` satisfies `HasExpDecay mod`. -/
theorem hasExpDecay (φ : ExpSchwartzModulated mod τ hτ) : HasExpDecay mod φ :=
  let ⟨_, hS⟩ := φ.isExpSchwartz; hS.hasExpDecay hτ

/-- Every element of `ExpSchwartzModulated` is integrable against `modulatedHaarMeasure`. -/
theorem integrable (φ : ExpSchwartzModulated mod τ hτ)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] :
    Integrable φ (modulatedHaarMeasure mod τ hτ μ₁) :=
  φ.hasExpDecay.integrable τ hτ μ₁ φ.continuous

/-- Zero element of `ExpSchwartzModulated`. -/
instance instZero : Zero (ExpSchwartzModulated mod τ hτ) :=
  ⟨⟨0, ∅, (0 : ExpSchwartzModulatedStep mod τ hτ ∅).isStep⟩⟩

/-- Inhabited instance for `ExpSchwartzModulated`. -/
instance instInhabited : Inhabited (ExpSchwartzModulated mod τ hτ) := ⟨0⟩

@[simp] theorem coe_zero (x : G) : (0 : ExpSchwartzModulated mod τ hτ) x = 0 := rfl

/-- Pointwise addition on `ExpSchwartzModulated`. -/
instance instAdd : Add (ExpSchwartzModulated mod τ hτ) where
  add φ ψ := ⟨φ.toFun + ψ.toFun, by
    classical
    obtain ⟨S₁, h₁⟩ := φ.isExpSchwartz; obtain ⟨S₂, h₂⟩ := ψ.isExpSchwartz
    let φ' : ExpSchwartzModulatedStep mod τ hτ (S₁ ∪ S₂) :=
      ⟨φ.toFun, h₁.mono (fgSubgroup_mono Finset.subset_union_left)⟩
    let ψ' : ExpSchwartzModulatedStep mod τ hτ (S₁ ∪ S₂) :=
      ⟨ψ.toFun, h₂.mono (fgSubgroup_mono Finset.subset_union_right)⟩
    exact ⟨S₁ ∪ S₂, (show (φ' + ψ').toFun = φ.toFun + ψ.toFun from rfl) ▸ (φ' + ψ').isStep⟩⟩

@[simp] theorem coe_add (φ ψ : ExpSchwartzModulated mod τ hτ) (x : G) :
    (φ + ψ) x = φ x + ψ x := rfl

/-- Pointwise negation on `ExpSchwartzModulated`. -/
instance instNeg : Neg (ExpSchwartzModulated mod τ hτ) where
  neg φ := ⟨-φ.toFun, let ⟨S, hS⟩ := φ.isExpSchwartz
    ⟨S, (-(⟨φ.toFun, hS⟩ : ExpSchwartzModulatedStep mod τ hτ S)).isStep⟩⟩

@[simp] theorem coe_neg (φ : ExpSchwartzModulated mod τ hτ) (x : G) : (-φ) x = -φ x := rfl

/-- Pointwise subtraction on `ExpSchwartzModulated`. -/
instance instSub : Sub (ExpSchwartzModulated mod τ hτ) where
  sub φ ψ := ⟨φ.toFun - ψ.toFun, by rw [sub_eq_add_neg]; exact (φ + (-ψ)).isExpSchwartz⟩

@[simp] theorem coe_sub (φ ψ : ExpSchwartzModulated mod τ hτ) (x : G) :
    (φ - ψ) x = φ x - ψ x := rfl

/-- Pointwise scalar multiplication on `ExpSchwartzModulated`. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R (ExpSchwartzModulated mod τ hτ) where
  smul r φ := ⟨fun x ↦ r • φ.toFun x, let ⟨S, hS⟩ := φ.isExpSchwartz
    ⟨S, (r • (⟨φ.toFun, hS⟩ : ExpSchwartzModulatedStep mod τ hτ S)).isStep⟩⟩

@[simp] theorem coe_smul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    (r : R) (φ : ExpSchwartzModulated mod τ hτ) (x : G) : (r • φ) x = r • φ x := rfl

/-- Additive commutative group structure on `ExpSchwartzModulated`. -/
instance instAddCommGroup : AddCommGroup (ExpSchwartzModulated mod τ hτ) :=
  Function.Injective.addCommGroup (fun φ : ExpSchwartzModulated mod τ hτ ↦ (φ : G → ℂ))
    (fun _ _ h ↦ ExpSchwartzModulated.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `ExpSchwartzModulated` over any `R` acting compatibly on `ℂ`. -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (ExpSchwartzModulated mod τ hτ) :=
  Function.Injective.module R
    { toFun := fun φ : ExpSchwartzModulated mod τ hτ ↦ (φ : G → ℂ),
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ExpSchwartzModulated.ext h) (fun _ _ ↦ rfl)

/-- Scalar tower instance on `ExpSchwartzModulated`. -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] :
    IsScalarTower R₁ R₂ (ExpSchwartzModulated mod τ hτ) where
  smul_assoc r₁ r₂ φ := ext_of_forall fun x ↦ smul_assoc r₁ r₂ (φ x)

/-- Canonical `ℂ`-linear inclusion of step space `S` into `ExpSchwartzModulated`. -/
def ofStep (S : Finset (PontryaginDual (normOneSubgroup mod))) :
    ExpSchwartzModulatedStep mod τ hτ S →ₗ[ℂ] ExpSchwartzModulated mod τ hτ where
  toFun φ := ⟨φ.toFun, ⟨S, φ.isStep⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := ext_of_forall fun _ ↦ rfl

@[simp] theorem ofStep_apply (S : Finset (PontryaginDual (normOneSubgroup mod)))
    (φ : ExpSchwartzModulatedStep mod τ hτ S) (x : G) : ofStep S φ x = φ x := rfl

/-- Final locally convex topology on `ExpSchwartzModulated mod τ hτ`. -/
instance instTopologicalSpace : TopologicalSpace (ExpSchwartzModulated mod τ hτ) :=
  TauCeti.finalLocallyConvexTopology
    (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦ (ofStep S).restrictScalars ℝ)

/-- `ExpSchwartzModulated` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ExpSchwartzModulated mod τ hτ) :=
  inferInstanceAs (@IsTopologicalAddGroup (ExpSchwartzModulated mod τ hτ)
    (TauCeti.finalLocallyConvexTopology
      (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦ (ofStep S).restrictScalars ℝ)) _)

/-- Scalar multiplication by `ℝ` is continuous on `ExpSchwartzModulated`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (ExpSchwartzModulated mod τ hτ) :=
  inferInstanceAs (@ContinuousSMul ℝ (ExpSchwartzModulated mod τ hτ) _ _
    (TauCeti.finalLocallyConvexTopology
      (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦ (ofStep S).restrictScalars ℝ)))

/-- Scalar multiplication by `ℂ` is continuous on `ExpSchwartzModulated`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (ExpSchwartzModulated mod τ hτ) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul
    (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦ ofStep S)

/-- `ExpSchwartzModulated` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (ExpSchwartzModulated mod τ hτ) :=
  inferInstanceAs (@LocallyConvexSpace ℝ (ExpSchwartzModulated mod τ hτ) _ _ _ _
    (TauCeti.finalLocallyConvexTopology
      (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦ (ofStep S).restrictScalars ℝ)))

/-- `ExpSchwartzModulated` is polynormable over `ℝ`. -/
instance instPolynormableSpaceReal : PolynormableSpace ℝ (ExpSchwartzModulated mod τ hτ) :=
  TauCeti.FinalLocallyConvexTopology.polynormableSpace
    (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦ (ofStep S).restrictScalars ℝ)

/-- Continuous step inclusion `ofStepCLM S`. -/
def ofStepCLM (S : Finset (PontryaginDual (normOneSubgroup mod))) :
    ExpSchwartzModulatedStep mod τ hτ S →L[ℂ] ExpSchwartzModulated mod τ hτ where
  __ := ofStep S
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun T : Finset (PontryaginDual (normOneSubgroup mod)) ↦ (ofStep T).restrictScalars ℝ) S

@[simp] theorem ofStepCLM_apply (S : Finset (PontryaginDual (normOneSubgroup mod)))
    (φ : ExpSchwartzModulatedStep mod τ hτ S) (x : G) : ofStepCLM S φ x = φ x := rfl

/-- Point evaluation `φ ↦ φ x` as a continuous linear functional on `ExpSchwartzModulated`. -/
def evalCLM (x : G) : ExpSchwartzModulated mod τ hτ →L[ℂ] ℂ :=
  let f : ExpSchwartzModulated mod τ hτ →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ φ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { __ := f
    cont := (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦ (ofStep S).restrictScalars ℝ) f).mpr
      fun S ↦ (expModStepEvalCLM mod τ hτ S x).continuous.congr fun φ ↦
        expModStepEvalCLM_apply mod τ hτ S x φ }

@[simp] theorem evalCLM_apply (x : G) (φ : ExpSchwartzModulated mod τ hτ) :
    evalCLM x φ = φ x := rfl

/-- `ExpSchwartzModulated` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (ExpSchwartzModulated mod τ hτ) where
  t2 φ ψ hne := by
    have hex : ∃ x : G, φ x ≠ ψ x := by by_contra h; push Not at h; exact hne (ext_of_forall h)
    obtain ⟨x, hx⟩ := hex; obtain ⟨U, V, hUo, hVo, hφU, hψV, hdisj⟩ := t2_separation hx
    exact ⟨evalCLM x ⁻¹' U, evalCLM x ⁻¹' V, hUo.preimage (evalCLM x).continuous,
      hVo.preimage (evalCLM x).continuous, hφU, hψV, hdisj.preimage (evalCLM x)⟩

/-- **Topological section independence**: changing the continuous homomorphic
section from `τ₁` to `τ₂` induces a canonical topological linear isomorphism
`ExpSchwartzModulated mod τ₁ hτ₁ ≃L[ℂ] ExpSchwartzModulated mod τ₂ hτ₂` equal to the identity on
underlying functions `G → ℂ`. -/
def changeSectionCLE (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G)
    (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod) :
    ExpSchwartzModulated mod τ₁ hτ₁ ≃L[ℂ] ExpSchwartzModulated mod τ₂ hτ₂ :=
  let f : ExpSchwartzModulated mod τ₁ hτ₁ →ₗ[ℂ] ExpSchwartzModulated mod τ₂ hτ₂ :=
    { toFun := fun φ ↦ ⟨φ.toFun, (isExpSchwartzModulated_iff_of_section mod τ₁ τ₂ hτ₁ hτ₂ _).mp
        φ.isExpSchwartz⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ ext_of_forall fun _ ↦ rfl }
  let g : ExpSchwartzModulated mod τ₂ hτ₂ →ₗ[ℂ] ExpSchwartzModulated mod τ₁ hτ₁ :=
    { toFun := fun φ ↦ ⟨φ.toFun, (isExpSchwartzModulated_iff_of_section mod τ₂ τ₁ hτ₂ hτ₁ _).mp
        φ.isExpSchwartz⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ ext_of_forall fun _ ↦ rfl }
  { toLinearEquiv :=
      { __ := f, invFun := g, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    continuous_toFun :=
      (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
        (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦
          (ofStep S).restrictScalars ℝ) f).mpr
        fun S ↦ ((ofStepCLM S).comp (stepChangeSectionCLM τ₁ τ₂ hτ₁ hτ₂ S)).continuous
    continuous_invFun :=
      (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
        (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦
          (ofStep S).restrictScalars ℝ) g).mpr
        fun S ↦ ((ofStepCLM S).comp (stepChangeSectionCLM τ₂ τ₁ hτ₂ hτ₁ S)).continuous }

@[simp] theorem changeSectionCLE_apply (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G)
    (hτ₁ : Function.RightInverse τ₁ mod) (hτ₂ : Function.RightInverse τ₂ mod)
    (φ : ExpSchwartzModulated mod τ₁ hτ₁) (x : G) :
    changeSectionCLE τ₁ τ₂ hτ₁ hτ₂ φ x = φ x := rfl

end ExpSchwartzModulated

end FullSpace

end LocallyConvex.PeriodicSchauder
