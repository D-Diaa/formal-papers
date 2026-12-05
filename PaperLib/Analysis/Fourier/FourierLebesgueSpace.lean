/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Weighted Fourier–Lebesgue Spaces on Euclidean Vector Spaces

For a finite-dimensional real inner product space `E`, complete complex normed space `F`, `s : ℝ`,
and `1 ≤ p ≤ ∞`, the weighted Fourier–Lebesgue space $\mathcal{F}L^p_s(E, F)$ consists of
`f : 𝓢'(E, F)` whose Japanese-bracket-weighted Fourier transform
`ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 f ξ` lies in `Lp F p volume`, normed by that frequency-space
`Lp` norm. All declarations are proved under standard Lean axioms.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators II*, Springer, 1983, §10.1.
* H. G. Feichtinger, *Banach convolution algebras of Wiener type*, Colloq. Math. Soc. János
  Bolyai 35, North-Holland, 1983, 509–545.
-/

public noncomputable section

open FourierTransform MeasureTheory
open scoped ENNReal SchwartzMap BesselPotentialSpace Real

namespace TemperedDistribution

section Weight
variable {E : Type*} [NormedAddCommGroup E]

/-- The Japanese-bracket Fourier weight `ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℂ)` of real order `s`. -/
def fourierBesselWeight (s : ℝ) (ξ : E) : ℂ := (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)

theorem fourierBesselWeight_def (s : ℝ) :
    fourierBesselWeight (E := E) s = fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := by rfl

theorem fourierBesselWeight_apply (s : ℝ) (ξ : E) :
    fourierBesselWeight s ξ = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := by rfl

@[simp] theorem fourierBesselWeight_zero : fourierBesselWeight (E := E) 0 = fun _ ↦ 1 := by
  ext ξ; simp [fourierBesselWeight_apply]

@[simp] theorem fourierBesselWeight_zero_apply (ξ : E) : fourierBesselWeight 0 ξ = 1 := by
  simp [fourierBesselWeight_apply]

@[simp] theorem fourierBesselWeight_at_zero (s : ℝ) : fourierBesselWeight s (0 : E) = 1 := by
  simp [fourierBesselWeight_apply]

@[simp] theorem fourierBesselWeight_mul (s t : ℝ) :
    fourierBesselWeight (E := E) s * fourierBesselWeight t = fourierBesselWeight (s + t) := by
  ext ξ; rw [Pi.mul_apply, fourierBesselWeight_apply, fourierBesselWeight_apply,
    fourierBesselWeight_apply, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity), add_div]

@[simp] theorem fourierBesselWeight_mul_apply (s t : ℝ) (ξ : E) :
    fourierBesselWeight s ξ * fourierBesselWeight t ξ = fourierBesselWeight (s + t) ξ :=
  congrFun (fourierBesselWeight_mul s t) ξ

@[simp] theorem norm_fourierBesselWeight (s : ℝ) (ξ : E) :
    ‖fourierBesselWeight s ξ‖ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
  rw [fourierBesselWeight_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem continuous_fourierBesselWeight (s : ℝ) : Continuous (fourierBesselWeight (E := E) s) := by
  rw [fourierBesselWeight_def]
  exact Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun x ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)).ne')

@[simp, fun_prop] theorem hasTemperateGrowth_fourierBesselWeight [InnerProductSpace ℝ E] (s : ℝ) :
    (fourierBesselWeight (E := E) s).HasTemperateGrowth := by
  rw [fourierBesselWeight_def]; fun_prop

private theorem norm_fourierBesselWeight_sub_le_one {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (ξ : E) :
    ‖fourierBesselWeight (s₁ - s₂) ξ‖ ≤ 1 := by
  rw [norm_fourierBesselWeight]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖])
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) zero_le_two)
end Weight

section Membership
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem besselPotential_eq_fourierMultiplierCLM (t : ℝ) :
    besselPotential E F t = fourierMultiplierCLM F (fourierBesselWeight t) := by rfl

@[simp] theorem fourier_besselPotential_eq (t : ℝ) (f : 𝓢'(E, F)) :
    𝓕 (besselPotential E F t f) = smulLeftCLM F (fourierBesselWeight t) (𝓕 f) := by
  rw [besselPotential_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply, fourier_fourierInv_eq]

variable [CompleteSpace F]

/-- Unbundled weighted Fourier–Lebesgue membership: `f : 𝓢'(E, F)` has `s`-weighted distributional
Fourier transform represented by an element of `Lp F p volume`. -/
def MemFourierLebesgue (s : ℝ) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : 𝓢'(E, F)) : Prop :=
  ∃ g : Lp F p (volume : Measure E),
    smulLeftCLM F (fourierBesselWeight s) (𝓕 f) = (g : 𝓢'(E, F))

theorem memFourierLebesgue_def (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemFourierLebesgue (E := E) (F := F) s p = fun f ↦ ∃ g : Lp F p (volume : Measure E),
      smulLeftCLM F (fourierBesselWeight s) (𝓕 f) = (g : 𝓢'(E, F)) := by rfl

theorem memFourierLebesgue_iff {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : 𝓢'(E, F)} :
    f.MemFourierLebesgue s p ↔ ∃ g : Lp F p (volume : Measure E),
      smulLeftCLM F (fourierBesselWeight s) (𝓕 f) = (g : 𝓢'(E, F)) := by rfl

theorem memFourierLebesgue_zero_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : 𝓢'(E, F)} :
    f.MemFourierLebesgue 0 p ↔ ∃ g : Lp F p (volume : Measure E), 𝓕 f = (g : 𝓢'(E, F)) := by
  simp [memFourierLebesgue_iff]

@[simp] theorem MemFourierLebesgue.zero (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (0 : 𝓢'(E, F)).MemFourierLebesgue s p := ⟨0, by ext ψ; simp⟩

theorem MemFourierLebesgue.add {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f₁ f₂ : 𝓢'(E, F)}
    (h₁ : f₁.MemFourierLebesgue s p) (h₂ : f₂.MemFourierLebesgue s p) :
    (f₁ + f₂).MemFourierLebesgue s p := by
  obtain ⟨g₁, hg₁⟩ := h₁; obtain ⟨g₂, hg₂⟩ := h₂
  exact ⟨g₁ + g₂, by
    rw [← Lp.toTemperedDistributionCLM_apply]
    simp [FourierTransform.fourier_add, map_add, hg₁, hg₂]⟩

theorem MemFourierLebesgue.smul {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) {f : 𝓢'(E, F)}
    (hf : f.MemFourierLebesgue s p) : (c • f).MemFourierLebesgue s p := by
  obtain ⟨g, hg⟩ := hf
  exact ⟨c • g, by
    rw [← Lp.toTemperedDistributionCLM_apply]; simp [FourierTransform.fourier_smul, hg]⟩

theorem MemFourierLebesgue.neg {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : 𝓢'(E, F)}
    (hf : f.MemFourierLebesgue s p) : (-f).MemFourierLebesgue s p := by
  simpa using hf.smul (-1 : ℂ)

theorem MemFourierLebesgue.sub {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f₁ f₂ : 𝓢'(E, F)}
    (h₁ : f₁.MemFourierLebesgue s p) (h₂ : f₂.MemFourierLebesgue s p) :
    (f₁ - f₂).MemFourierLebesgue s p := sub_eq_add_neg f₁ f₂ ▸ h₁.add h₂.neg

@[simp] theorem memFourierLebesgue_besselPotential_iff {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : 𝓢'(E, F)} :
    (besselPotential E F t f).MemFourierLebesgue s p ↔ f.MemFourierLebesgue (s + t) p := by
  rw [memFourierLebesgue_iff, memFourierLebesgue_iff, fourier_besselPotential_eq,
    smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop), fourierBesselWeight_mul, add_comm]

theorem memFourierLebesgue_two_iff_memSobolev {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {s : ℝ} {f : 𝓢'(E, H)} :
    f.MemFourierLebesgue s 2 ↔ f.MemSobolev s 2 := by
  rw [memFourierLebesgue_iff, memSobolev_iff_exists_smulLeftCLM_fourier]; rfl
end Membership

/-- The weighted Fourier–Lebesgue Banach space $\mathcal{F}L^p_s(E, F)$ (`s : ℝ`, `1 ≤ p ≤ ∞`),
bundling `toDistr : 𝓢'(E, F)` with its `s`-weighted frequency representative
`toFourierLp : Lp F p volume`. -/
structure FourierLebesgueSpace (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (s : ℝ) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] where
  /-- The underlying tempered distribution. -/
  toDistr : 𝓢'(E, F)
  /-- The `s`-weighted distributional Fourier transform as an `Lp` function on frequency space. -/
  toFourierLp : Lp F p (volume : Measure E)
  /-- Compatibility between `toDistr` and `toFourierLp` on frequency space. -/
  smul_fourier_toDistr_eq :
    smulLeftCLM F (fourierBesselWeight s) (𝓕 toDistr) = (toFourierLp : 𝓢'(E, F))

attribute [coe] FourierLebesgueSpace.toDistr

namespace FourierLebesgueSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

section BanachSpace
variable {s : ℝ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

instance instCoeHead : CoeHead (FourierLebesgueSpace E F s p) 𝓢'(E, F) := ⟨toDistr⟩

private theorem ext_fields {u v : FourierLebesgueSpace E F s p}
    (h₁ : u.toDistr = v.toDistr) (h₂ : u.toFourierLp = v.toFourierLp) : u = v := by
  cases u; cases v; congr

theorem memFourierLebesgue_toDistr (u : FourierLebesgueSpace E F s p) :
    u.toDistr.MemFourierLebesgue s p := ⟨u.toFourierLp, u.smul_fourier_toDistr_eq⟩

theorem toFourierLp_unique {f : 𝓢'(E, F)} {g₁ g₂ : Lp F p (volume : Measure E)}
    (h₁ : smulLeftCLM F (fourierBesselWeight s) (𝓕 f) = (g₁ : 𝓢'(E, F)))
    (h₂ : smulLeftCLM F (fourierBesselWeight s) (𝓕 f) = (g₂ : 𝓢'(E, F))) : g₁ = g₂ := by
  refine LinearMap.ker_eq_bot.mp (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := F) (μ := volume) (p := p)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ← h₁, ← h₂]

@[ext] theorem ext {u v : FourierLebesgueSpace E F s p} (h : u.toDistr = v.toDistr) : u = v :=
  ext_fields h (toFourierLp_unique u.smul_fourier_toDistr_eq (h ▸ v.smul_fourier_toDistr_eq))

@[simp] theorem fourierInv_smul_neg_toFourierLp_eq (u : FourierLebesgueSpace E F s p) :
    𝓕⁻ (smulLeftCLM F (fourierBesselWeight (-s)) (u.toFourierLp : 𝓢'(E, F))) = u.toDistr := by
  rw [← u.smul_fourier_toDistr_eq, smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop),
    fourierBesselWeight_mul, add_neg_cancel, fourierBesselWeight_zero, smulLeftCLM_const,
    one_smul, fourierInv_fourier_eq]

theorem injective_toFourierLp :
    Function.Injective (toFourierLp (E := E) (F := F) (s := s) (p := p)) := fun u v huv ↦
  ext_fields (by rw [← u.fourierInv_smul_neg_toFourierLp_eq, huv,
    v.fourierInv_smul_neg_toFourierLp_eq]) huv

instance instZero : Zero (FourierLebesgueSpace E F s p) where zero := ⟨0, 0, by ext ψ; simp⟩

@[simp, norm_cast] theorem toDistr_zero : (0 : FourierLebesgueSpace E F s p).toDistr = 0 := by rfl

@[simp] theorem toFourierLp_zero : (0 : FourierLebesgueSpace E F s p).toFourierLp = 0 := by rfl

instance instAdd : Add (FourierLebesgueSpace E F s p) where
  add u v := ⟨u.toDistr + v.toDistr, u.toFourierLp + v.toFourierLp, by
    rw [← Lp.toTemperedDistributionCLM_apply]
    simp [FourierTransform.fourier_add, map_add, u.smul_fourier_toDistr_eq,
      v.smul_fourier_toDistr_eq]⟩

@[simp, norm_cast] theorem toDistr_add (u v : FourierLebesgueSpace E F s p) :
    (u + v).toDistr = u.toDistr + v.toDistr := by rfl

@[simp] theorem toFourierLp_add (u v : FourierLebesgueSpace E F s p) :
    (u + v).toFourierLp = u.toFourierLp + v.toFourierLp := by rfl

instance instSMul : SMul ℂ (FourierLebesgueSpace E F s p) where
  smul c u := ⟨c • u.toDistr, c • u.toFourierLp, by
    rw [← Lp.toTemperedDistributionCLM_apply]
    simp [FourierTransform.fourier_smul, u.smul_fourier_toDistr_eq]⟩

@[simp, norm_cast] theorem toDistr_smul (c : ℂ) (u : FourierLebesgueSpace E F s p) :
    (c • u).toDistr = c • u.toDistr := by rfl

@[simp] theorem toFourierLp_smul (c : ℂ) (u : FourierLebesgueSpace E F s p) :
    (c • u).toFourierLp = c • u.toFourierLp := by rfl

instance instNeg : Neg (FourierLebesgueSpace E F s p) where
  neg u := ⟨-u.toDistr, -u.toFourierLp, by
    have hneg : 𝓕 (-u.toDistr) = -𝓕 u.toDistr := by
      rw [← neg_one_smul ℂ u.toDistr, FourierTransform.fourier_smul, neg_one_smul]
    rw [← Lp.toTemperedDistributionCLM_apply]; simp [hneg, map_neg, u.smul_fourier_toDistr_eq]⟩

@[simp, norm_cast] theorem toDistr_neg (u : FourierLebesgueSpace E F s p) :
    (-u).toDistr = -u.toDistr := by rfl

@[simp] theorem toFourierLp_neg (u : FourierLebesgueSpace E F s p) :
    (-u).toFourierLp = -u.toFourierLp := by rfl

instance instSub : Sub (FourierLebesgueSpace E F s p) where
  sub u v := ⟨u.toDistr - v.toDistr, u.toFourierLp - v.toFourierLp, by
    have hsub : 𝓕 (u.toDistr - v.toDistr) = 𝓕 u.toDistr - 𝓕 v.toDistr := by
      rw [sub_eq_add_neg, FourierTransform.fourier_add, ← neg_one_smul ℂ v.toDistr,
        FourierTransform.fourier_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [← Lp.toTemperedDistributionCLM_apply]
    simp [hsub, map_sub, u.smul_fourier_toDistr_eq, v.smul_fourier_toDistr_eq]⟩

@[simp, norm_cast] theorem toDistr_sub (u v : FourierLebesgueSpace E F s p) :
    (u - v).toDistr = u.toDistr - v.toDistr := by rfl

@[simp] theorem toFourierLp_sub (u v : FourierLebesgueSpace E F s p) :
    (u - v).toFourierLp = u.toFourierLp - v.toFourierLp := by rfl

instance instSMulNat : SMul ℕ (FourierLebesgueSpace E F s p) where smul n u := (n : ℂ) • u

instance instSMulInt : SMul ℤ (FourierLebesgueSpace E F s p) where smul z u := (z : ℂ) • u

instance instAddCommGroup : AddCommGroup (FourierLebesgueSpace E F s p) :=
  fast_instance% (injective_toFourierLp (E := E) (F := F) (s := s) (p := p)).addCommGroup
    toFourierLp (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl) (fun _ _ ↦ by rfl)
    (fun u n ↦ Nat.cast_smul_eq_nsmul ℂ n u.toFourierLp)
    (fun u z ↦ Int.cast_smul_eq_zsmul ℂ z u.toFourierLp)

/-- Coercion to `𝓢'(E, F)` as an additive monoid homomorphism. -/
def coeAddMonoidHom : FourierLebesgueSpace E F s p →+ 𝓢'(E, F) where
  toFun := toDistr
  map_zero' := by rfl
  map_add' _ _ := by rfl

theorem coeAddMonoidHom_injective :
    Function.Injective (coeAddMonoidHom (E := E) (F := F) (s := s) (p := p)) := fun _ _ h ↦ ext h

instance instModule : Module ℂ (FourierLebesgueSpace E F s p) :=
  fast_instance% coeAddMonoidHom_injective.module ℂ coeAddMonoidHom fun _ _ ↦ by rfl

/-- The `ℂ`-linear map sending `u` to `u.toFourierLp`. -/
def toFourierLpₗ : FourierLebesgueSpace E F s p →ₗ[ℂ] Lp F p (volume : Measure E) where
  toFun := toFourierLp
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

variable (s) in
/-- Construct an element of `FourierLebesgueSpace E F s p` from `g : Lp F p volume`. -/
def ofFourierLp (g : Lp F p (volume : Measure E)) : FourierLebesgueSpace E F s p where
  toDistr := 𝓕⁻ (smulLeftCLM F (fourierBesselWeight (-s)) (g : 𝓢'(E, F)))
  toFourierLp := g
  smul_fourier_toDistr_eq := by
    rw [fourier_fourierInv_eq, smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop),
      fourierBesselWeight_mul, neg_add_cancel, fourierBesselWeight_zero, smulLeftCLM_const,
      one_smul]

variable (s) in
@[simp] theorem toFourierLp_ofFourierLp (g : Lp F p (volume : Measure E)) :
    (ofFourierLp s g).toFourierLp = g := by rfl

variable (s) in
@[simp] theorem toDistr_ofFourierLp (g : Lp F p (volume : Measure E)) :
    (ofFourierLp s g).toDistr =
      𝓕⁻ (smulLeftCLM F (fourierBesselWeight (-s)) (g : 𝓢'(E, F))) := by rfl

@[simp] theorem ofFourierLp_toFourierLp (u : FourierLebesgueSpace E F s p) :
    ofFourierLp s u.toFourierLp = u := injective_toFourierLp (by rfl)

instance instNormedAddCommGroup : NormedAddCommGroup (FourierLebesgueSpace E F s p) :=
  fast_instance% NormedAddCommGroup.induced (FourierLebesgueSpace E F s p)
    (Lp F p (volume : Measure E)) toFourierLpₗ (by exact injective_toFourierLp)

theorem norm_def (u : FourierLebesgueSpace E F s p) : ‖u‖ = ‖u.toFourierLp‖ := by rfl

@[simp] theorem norm_toFourierLp_eq (u : FourierLebesgueSpace E F s p) :
    ‖u.toFourierLp‖ = ‖u‖ := by rfl

instance instNormedSpace : NormedSpace ℂ (FourierLebesgueSpace E F s p) where
  norm_smul_le c u := by rw [norm_def, toFourierLp_smul, norm_smul, norm_toFourierLp_eq]

variable (s p) in
/-- Canonical `ℂ`-linear isometric isomorphism identifying `FourierLebesgueSpace E F s p` with
`Lp F p volume`. -/
def toFourierLpₗᵢ : FourierLebesgueSpace E F s p ≃ₗᵢ[ℂ] Lp F p (volume : Measure E) where
  toFun := toFourierLp
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun := ofFourierLp s
  left_inv := ofFourierLp_toFourierLp
  right_inv := toFourierLp_ofFourierLp s
  norm_map' _ := by rfl

variable (s p) in
@[simp] theorem toFourierLpₗᵢ_apply (u : FourierLebesgueSpace E F s p) :
    toFourierLpₗᵢ s p u = u.toFourierLp := by rfl

variable (s p) in
@[simp] theorem toFourierLpₗᵢ_symm_apply (g : Lp F p (volume : Measure E)) :
    (toFourierLpₗᵢ s p).symm g = ofFourierLp s g := by rfl

instance instCompleteSpace : CompleteSpace (FourierLebesgueSpace E F s p) :=
  (toFourierLpₗᵢ s p).toIsometryEquiv.completeSpace
end BanachSpace

section Shifts
variable (s t : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Isometric weight-shift equivalence $\mathcal{F}L^p_{s+t}(E, F) \simeq_{\mathrm{li}}
\mathcal{F}L^p_t(E, F)$ acting on `toDistr` via `besselPotential E F s`. -/
def weightShiftₗᵢ : FourierLebesgueSpace E F (s + t) p ≃ₗᵢ[ℂ] FourierLebesgueSpace E F t p where
  toFun u := ⟨besselPotential E F s u.toDistr, u.toFourierLp, by
    rw [fourier_besselPotential_eq, smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop),
      fourierBesselWeight_mul, u.smul_fourier_toDistr_eq]⟩
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp
  invFun v := ⟨besselPotential E F (-s) v.toDistr, v.toFourierLp, by
    rw [fourier_besselPotential_eq, smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop),
      fourierBesselWeight_mul, neg_add_cancel_left, v.smul_fourier_toDistr_eq]⟩
  left_inv _ := by ext1; simp
  right_inv _ := by ext1; simp
  norm_map' _ := by rfl

@[simp] theorem toDistr_weightShiftₗᵢ (u : FourierLebesgueSpace E F (s + t) p) :
    (weightShiftₗᵢ s t p u).toDistr = besselPotential E F s u.toDistr := by rfl

@[simp] theorem toFourierLp_weightShiftₗᵢ (u : FourierLebesgueSpace E F (s + t) p) :
    (weightShiftₗᵢ s t p u).toFourierLp = u.toFourierLp := by rfl

@[simp] theorem toDistr_weightShiftₗᵢ_symm (v : FourierLebesgueSpace E F t p) :
    ((weightShiftₗᵢ s t p).symm v).toDistr = besselPotential E F (-s) v.toDistr := by rfl

@[simp] theorem toFourierLp_weightShiftₗᵢ_symm (v : FourierLebesgueSpace E F t p) :
    ((weightShiftₗᵢ s t p).symm v).toFourierLp = v.toFourierLp := by rfl

/-- Isometric equivalence $\mathcal{F}L^p_s(E, F) \simeq_{\mathrm{li}} \mathcal{F}L^p_0(E, F)$
with the unweighted Fourier–Lebesgue space. -/
def toUnweightedₗᵢ : FourierLebesgueSpace E F s p ≃ₗᵢ[ℂ] FourierLebesgueSpace E F 0 p where
  toFun u := ⟨besselPotential E F s u.toDistr, u.toFourierLp, by
    rw [fourier_besselPotential_eq, fourierBesselWeight_zero, smulLeftCLM_const, one_smul,
      u.smul_fourier_toDistr_eq]⟩
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp
  invFun v := ⟨besselPotential E F (-s) v.toDistr, v.toFourierLp, by
    have hv : 𝓕 v.toDistr = (v.toFourierLp : 𝓢'(E, F)) := by simpa using v.smul_fourier_toDistr_eq
    rw [fourier_besselPotential_eq, smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop),
      fourierBesselWeight_mul, neg_add_cancel, fourierBesselWeight_zero, smulLeftCLM_const,
      one_smul, hv]⟩
  left_inv _ := by ext1; simp
  right_inv _ := by ext1; simp
  norm_map' _ := by rfl

@[simp] theorem toDistr_toUnweightedₗᵢ (u : FourierLebesgueSpace E F s p) :
    (toUnweightedₗᵢ s p u).toDistr = besselPotential E F s u.toDistr := by rfl

@[simp] theorem toFourierLp_toUnweightedₗᵢ (u : FourierLebesgueSpace E F s p) :
    (toUnweightedₗᵢ s p u).toFourierLp = u.toFourierLp := by rfl

@[simp] theorem toDistr_toUnweightedₗᵢ_symm (v : FourierLebesgueSpace E F 0 p) :
    ((toUnweightedₗᵢ s p).symm v).toDistr = besselPotential E F (-s) v.toDistr := by rfl

@[simp] theorem toFourierLp_toUnweightedₗᵢ_symm (v : FourierLebesgueSpace E F 0 p) :
    ((toUnweightedₗᵢ s p).symm v).toFourierLp = v.toFourierLp := by rfl
end Shifts

private theorem inclusionMemLp {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    MemLp (fourierBesselWeight (s₁ - s₂)) ∞ (volume : Measure E) :=
  memLp_top_of_bound (continuous_fourierBesselWeight (s₁ - s₂)).aestronglyMeasurable 1
    (.of_forall (norm_fourierBesselWeight_sub_le_one h))

private def inclusionLinearMap {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    FourierLebesgueSpace E F s₂ p →ₗ[ℂ] FourierLebesgueSpace E F s₁ p where
  toFun u := ⟨u.toDistr, (inclusionMemLp h).toLp _ • u.toFourierLp, by
    rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq (by fun_prop),
      ← u.smul_fourier_toDistr_eq, smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop),
      fourierBesselWeight_mul, add_sub_cancel]⟩
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp

private theorem norm_inclusionLinearMap_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : FourierLebesgueSpace E F s₂ p) : ‖inclusionLinearMap h p u‖ ≤ 1 * ‖u‖ := by
  have hw : ‖(inclusionMemLp (E := E) h).toLp _‖ ≤ 1 := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top (inclusionMemLp h).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (eLpNormEssSup_le_of_ae_bound (.of_forall (norm_fourierBesselWeight_sub_le_one h)))
  exact (Lp.norm_smul_le _ u.toFourierLp).trans
    (by rw [norm_toFourierLp_eq]; exact mul_le_mul_of_nonneg_right hw (norm_nonneg u))

/-- Continuous linear inclusion $\mathcal{F}L^p_{s_2}(E, F) \to \mathcal{F}L^p_{s_1}(E, F)$ for
`s₁ ≤ s₂` (`1 ≤ p ≤ ∞`) preserving `toDistr` with operator norm at most `1`. -/
def inclusionCLM {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    FourierLebesgueSpace E F s₂ p →L[ℂ] FourierLebesgueSpace E F s₁ p :=
  (inclusionLinearMap h p).mkContinuous 1 (norm_inclusionLinearMap_le h p)

@[simp] theorem toDistr_inclusionCLM {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : FourierLebesgueSpace E F s₂ p) : (inclusionCLM h p u).toDistr = u.toDistr := by rfl

theorem norm_inclusionCLM_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖inclusionCLM (E := E) (F := F) h p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (norm_inclusionLinearMap_le h p)

theorem norm_inclusionCLM_apply_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : FourierLebesgueSpace E F s₂ p) : ‖inclusionCLM h p u‖ ≤ ‖u‖ :=
  ((inclusionCLM h p).le_opNorm u).trans
    (by simpa using mul_le_mul_of_nonneg_right (norm_inclusionCLM_le h p) (norm_nonneg u))

/-- Plancherel linear isometric equivalence between `FourierLebesgueSpace E H s 2` and
`BesselPotentialSpace E H s 2` for any complex Hilbert space `H`. -/
def equivBesselPotentialSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (s : ℝ) :
    FourierLebesgueSpace E H s 2 ≃ₗᵢ[ℂ] BesselPotentialSpace E H s 2 where
  toFun u := ⟨u.toDistr, 𝓕⁻ u.toFourierLp, by
    rw [besselPotential_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply,
      u.smul_fourier_toDistr_eq, Lp.fourierInv_toTemperedDistribution_eq]⟩
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp
  invFun v := ⟨v.toDistr, 𝓕 v.toLp, by
    rw [← fourier_besselPotential_eq, v.bessel_toDistr_eq_toLp,
      Lp.fourier_toTemperedDistribution_eq]⟩
  left_inv _ := by ext1; rfl
  right_inv _ := by ext1; rfl
  norm_map' u := by
    rw [← BesselPotentialSpace.norm_toLp_eq]
    exact (Lp.fourierTransformₗᵢ E H).symm.norm_map u.toFourierLp

@[simp] theorem toDistr_equivBesselPotentialSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (s : ℝ) (u : FourierLebesgueSpace E H s 2) :
    (equivBesselPotentialSpace s u).toDistr = u.toDistr := by rfl

/-- Scalar-valued Plancherel linear isometric isomorphism between
`FourierLebesgueSpace E ℂ s 2` and `BesselPotentialSpace E ℂ s 2` preserving `toDistr`. -/
def equivBesselPotentialSpaceTwo (s : ℝ) :
    FourierLebesgueSpace E ℂ s 2 ≃ₗᵢ[ℂ] BesselPotentialSpace E ℂ s 2 :=
  equivBesselPotentialSpace s

@[simp] theorem toDistr_equivBesselPotentialSpaceTwo (s : ℝ) (u : FourierLebesgueSpace E ℂ s 2) :
    (equivBesselPotentialSpaceTwo s u).toDistr = u.toDistr := by rfl

@[simp] theorem toLp_equivBesselPotentialSpaceTwo (s : ℝ) (u : FourierLebesgueSpace E ℂ s 2) :
    (equivBesselPotentialSpaceTwo s u).toLp = 𝓕⁻ u.toFourierLp := by rfl

@[simp] theorem toDistr_equivBesselPotentialSpaceTwo_symm (s : ℝ)
    (v : BesselPotentialSpace E ℂ s 2) :
    ((equivBesselPotentialSpaceTwo s).symm v).toDistr = v.toDistr := by rfl

@[simp] theorem toFourierLp_equivBesselPotentialSpaceTwo_symm (s : ℝ)
    (v : BesselPotentialSpace E ℂ s 2) :
    ((equivBesselPotentialSpaceTwo s).symm v).toFourierLp = 𝓕 v.toLp := by rfl

section ConjOperator
variable {E' G : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  (s t : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (S : Lp F p (volume : Measure E) →L[ℂ] Lp G q (volume : Measure E'))

/-- Conjugate `S : Lp F p volume →L[ℂ] Lp G q volume` into a continuous linear operator between
weighted Fourier–Lebesgue spaces via `toFourierLpₗᵢ`. -/
def conjFourierLpCLM : FourierLebesgueSpace E F s p →L[ℂ] FourierLebesgueSpace E' G t q :=
  (toFourierLpₗᵢ (E := E') (F := G) t q).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    S ∘L (toFourierLpₗᵢ (E := E) (F := F) s p).toContinuousLinearEquiv.toContinuousLinearMap

theorem conjFourierLpCLM_def : conjFourierLpCLM s t S =
    (toFourierLpₗᵢ (E := E') (F := G) t q).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      S ∘L
      (toFourierLpₗᵢ (E := E) (F := F) s p).toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

@[simp] theorem toFourierLp_conjFourierLpCLM (u : FourierLebesgueSpace E F s p) :
    (conjFourierLpCLM s t S u).toFourierLp = S u.toFourierLp := by rfl

@[simp] theorem toDistr_conjFourierLpCLM (u : FourierLebesgueSpace E F s p) :
    (conjFourierLpCLM s t S u).toDistr =
      𝓕⁻ (smulLeftCLM G (fourierBesselWeight (-t)) (S u.toFourierLp : 𝓢'(E', G))) := by rfl

theorem norm_conjFourierLpCLM_le : ‖conjFourierLpCLM s t S‖ ≤ ‖S‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun u ↦ by
    rw [norm_def, toFourierLp_conjFourierLpCLM, ← norm_toFourierLp_eq u]
    exact S.le_opNorm u.toFourierLp

@[simp] theorem norm_conjFourierLpCLM_eq : ‖conjFourierLpCLM s t S‖ = ‖S‖ :=
  le_antisymm (norm_conjFourierLpCLM_le s t S) <|
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ by
      simpa [norm_def] using (conjFourierLpCLM s t S).le_opNorm (ofFourierLp s g)

@[simp] theorem conjFourierLpCLM_id :
    conjFourierLpCLM s s (ContinuousLinearMap.id ℂ (Lp F p (volume : Measure E))) =
      ContinuousLinearMap.id ℂ (FourierLebesgueSpace E F s p) := by
  ext1 u; exact injective_toFourierLp (by simp)
end ConjOperator
end FourierLebesgueSpace

section LiftAndMono
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {s s₁ s₂ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Lift `hf : f.MemFourierLebesgue s p` to `FourierLebesgueSpace E F s p`. -/
def MemFourierLebesgue.toFourierLebesgueSpace {f : 𝓢'(E, F)}
    (hf : f.MemFourierLebesgue s p) : FourierLebesgueSpace E F s p := ⟨f, hf.choose, hf.choose_spec⟩

@[simp] theorem MemFourierLebesgue.toDistr_toFourierLebesgueSpace {f : 𝓢'(E, F)}
    (hf : f.MemFourierLebesgue s p) : hf.toFourierLebesgueSpace.toDistr = f := by rfl

theorem MemFourierLebesgue.mono (h : s₁ ≤ s₂) {f : 𝓢'(E, F)} (hf : f.MemFourierLebesgue s₂ p) :
    f.MemFourierLebesgue s₁ p := by
  simpa using (FourierLebesgueSpace.inclusionCLM h p
    hf.toFourierLebesgueSpace).memFourierLebesgue_toDistr
end LiftAndMono
end TemperedDistribution

namespace SchwartzMap
section Embedding
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem smulLeftCLM_toTemperedDistribution_eq {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (φ : 𝓢(E, F)) : ((smulLeftCLM F g φ : 𝓢(E, F)) : 𝓢'(E, F)) =
      TemperedDistribution.smulLeftCLM F g (φ : 𝓢'(E, F)) := by
  ext ψ; change toTemperedDistributionCLM E F volume (smulLeftCLM F g φ) ψ =
    toTemperedDistributionCLM E F volume φ (smulLeftCLM ℂ g ψ)
  simp only [toTemperedDistributionCLM_apply_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [smulLeftCLM_apply_apply hg, smulLeftCLM_apply_apply hg, smul_smul, smul_eq_mul, mul_comm]

theorem memFourierLebesgue (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : 𝓢(E, F)) :
    (u : 𝓢'(E, F)).MemFourierLebesgue s p :=
  ⟨(smulLeftCLM F (TemperedDistribution.fourierBesselWeight s) (𝓕 u)).toLp p volume, by
    rw [Lp.toTemperedDistribution_toLp_eq, smulLeftCLM_toTemperedDistribution_eq (by fun_prop),
      TemperedDistribution.fourier_toTemperedDistributionCLM_eq]⟩

/-- Continuous linear embedding of `𝓢(E, F)` into `FourierLebesgueSpace E F s p`. -/
def toFourierLebesgueSpaceCLM (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    𝓢(E, F) →L[ℂ] TemperedDistribution.FourierLebesgueSpace E F s p :=
  (TemperedDistribution.FourierLebesgueSpace.toFourierLpₗᵢ s p
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    toLpCLM ℂ F p volume ∘L smulLeftCLM F (TemperedDistribution.fourierBesselWeight s) ∘L
    fourierCLM ℂ 𝓢(E, F)

@[simp] theorem toFourierLp_toFourierLebesgueSpaceCLM (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢(E, F)) : (toFourierLebesgueSpaceCLM s p u).toFourierLp =
      (smulLeftCLM F (TemperedDistribution.fourierBesselWeight s) (𝓕 u)).toLp p volume := by rfl

@[simp] theorem toDistr_toFourierLebesgueSpaceCLM (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢(E, F)) : (toFourierLebesgueSpaceCLM s p u).toDistr = (u : 𝓢'(E, F)) := by
  have h : toFourierLebesgueSpaceCLM s p u =
      TemperedDistribution.FourierLebesgueSpace.ofFourierLp s
        ((smulLeftCLM F (TemperedDistribution.fourierBesselWeight s) (𝓕 u)).toLp p volume) := by
    rfl
  rw [h, TemperedDistribution.FourierLebesgueSpace.toDistr_ofFourierLp,
    Lp.toTemperedDistribution_toLp_eq, smulLeftCLM_toTemperedDistribution_eq (by fun_prop),
    ← TemperedDistribution.fourier_toTemperedDistributionCLM_eq,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop),
    TemperedDistribution.fourierBesselWeight_mul, add_neg_cancel,
    TemperedDistribution.fourierBesselWeight_zero, TemperedDistribution.smulLeftCLM_const,
    one_smul, fourierInv_fourier_eq]

theorem coeFn_toFourierLp_toFourierLebesgueSpaceCLM (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢(E, F)) : (toFourierLebesgueSpaceCLM s p u).toFourierLp =ᵐ[volume]
      fun ξ ↦ TemperedDistribution.fourierBesselWeight s ξ • 𝓕 u ξ := by
  rw [toFourierLp_toFourierLebesgueSpaceCLM]
  filter_upwards [coeFn_toLp
    (smulLeftCLM F (TemperedDistribution.fourierBesselWeight s) (𝓕 u)) p volume] with ξ hξ
  rw [hξ, smulLeftCLM_apply_apply (by fun_prop)]

theorem norm_toFourierLebesgueSpaceCLM (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : 𝓢(E, F)) :
    ‖toFourierLebesgueSpaceCLM s p u‖ = (eLpNorm (fun ξ ↦
      TemperedDistribution.fourierBesselWeight s ξ • 𝓕 u ξ) p volume).toReal := by
  rw [TemperedDistribution.FourierLebesgueSpace.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_toFourierLp_toFourierLebesgueSpaceCLM s p u)]

/-- Schwartz functions are dense in `FourierLebesgueSpace E F s p` whenever `p ≠ ∞`. -/
theorem denseRange_toFourierLebesgueSpaceCLM (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (toFourierLebesgueSpaceCLM (E := E) (F := F) s p) := by
  have hfourier : Function.Surjective (fourierCLM ℂ 𝓢(E, F)) := fun ψ ↦ ⟨𝓕⁻ ψ, by simp⟩
  have hsmul : Function.Surjective
      (smulLeftCLM F (TemperedDistribution.fourierBesselWeight (E := E) s)) := fun ψ ↦
    ⟨smulLeftCLM F (TemperedDistribution.fourierBesselWeight (-s)) ψ, by
      ext ξ; rw [smulLeftCLM_apply_apply (by fun_prop), smulLeftCLM_apply_apply (by fun_prop),
        smul_smul, mul_comm, TemperedDistribution.fourierBesselWeight_mul_apply, neg_add_cancel,
        TemperedDistribution.fourierBesselWeight_zero_apply, one_smul]⟩
  have hcomp₂ : DenseRange (toLpCLM ℂ F p volume ∘
      (smulLeftCLM F (TemperedDistribution.fourierBesselWeight s) ∘ fourierCLM ℂ 𝓢(E, F))) :=
    (denseRange_toLpCLM (F := F) hp).comp (hsmul.comp hfourier).denseRange
      (toLpCLM ℂ F p volume).continuous
  let iso := (TemperedDistribution.FourierLebesgueSpace.toFourierLpₗᵢ (E := E) (F := F) s p).symm
  exact iso.surjective.denseRange.comp hcomp₂ iso.continuous
end Embedding

/-- Simultaneous positive-norm Schwartz witness across all `s : ℝ` and `1 ≤ p ≤ ∞`. -/
theorem exists_pos_norm_toFourierLebesgueSpaceCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ u : 𝓢(E, ℂ), ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
      0 < ‖toFourierLebesgueSpaceCLM s p u‖ := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u : 𝓢(E, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨u, fun s p _ ↦ norm_pos_iff.mpr fun hu ↦ ?_⟩
  have hdist : (u : 𝓢'(E, ℂ)) = 0 := by
    simpa using congrArg TemperedDistribution.FourierLebesgueSpace.toDistr hu
  have hlp : u.toLp 2 (volume : Measure E) = 0 := by
    refine LinearMap.ker_eq_bot.mp
      (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2)) ?_
    ext ψ; have h1 : ((u.toLp 2 (volume : Measure E) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) ψ = 0 := by
      rw [Lp.toTemperedDistribution_toLp_eq, hdist]; rfl
    simpa using h1
  have hae : (u : E → ℂ) =ᵐ[volume] 0 :=
    (u.coeFn_toLp 2 volume).symm.trans (hlp ▸ Lp.coeFn_zero ℂ 2 volume)
  have hu0 : u 0 = 0 := congrFun ((u.continuous.ae_eq_iff_eq volume continuous_zero).mp hae) 0
  have hu1 : u 0 = 1 := by
    change (b (0 : E) : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one]
  exact one_ne_zero (hu1.symm.trans hu0)
end SchwartzMap

namespace TemperedDistribution.FourierLebesgueSpace
theorem continuousLinearMap_ext {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] [AddCommMonoid G] [Module ℂ G] [TopologicalSpace G]
    [T2Space G] {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {T₁ T₂ : FourierLebesgueSpace E F s p →L[ℂ] G}
    (h : ∀ u : 𝓢(E, F), T₁ (SchwartzMap.toFourierLebesgueSpaceCLM s p u) =
      T₂ (SchwartzMap.toFourierLebesgueSpaceCLM s p u)) : T₁ = T₂ :=
  ContinuousLinearMap.ext fun f ↦ congrFun
    ((SchwartzMap.denseRange_toFourierLebesgueSpaceCLM s hp).equalizer
      T₁.continuous T₂.continuous (funext h)) f
end TemperedDistribution.FourierLebesgueSpace

namespace TemperedDistribution

/-- Explicit evaluation of `𝓕 (Set.indicator (Set.Ioo (-1 : ℝ) 1) 1)` on `ℝ`. -/
theorem fourier_indicator_Ioo_neg_one_one (ξ : ℝ) :
    𝓕 (Set.indicator (Set.Ioo (-1 : ℝ) 1) (1 : ℝ → ℂ)) ξ =
      if ξ = 0 then 2 else ((Real.sin (2 * π * ξ) / (π * ξ) : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  have hrestrict : (∫ v : ℝ, 𝐞 (-inner ℝ v ξ) •
      Set.indicator (Set.Ioo (-1 : ℝ) 1) (1 : ℝ → ℂ) v) =
      ∫ x in (-1 : ℝ)..1, Complex.exp ((-2 * π * ξ * Complex.I) * x) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := (-1 : ℝ)) (b := 1)] with x hx_eq
    by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
    · have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := by rwa [hx_eq]
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx', Pi.one_apply, Circle.smul_def,
        Real.fourierChar_apply, smul_eq_mul, mul_one]; congr 1; simp; ring
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hx_eq.mp hx)]
  rw [hrestrict]; split_ifs with hξ
  · subst hξ; simp [sub_neg_eq_add]; norm_num
  · have hc : (-2 * π * ξ * Complex.I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hξ)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hexp : Complex.exp ((-2 * π * ξ * Complex.I) * (1 : ℝ)) -
        Complex.exp ((-2 * π * ξ * Complex.I) * (-1 : ℝ)) =
        -2 * Complex.I * ((Real.sin (2 * π * ξ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin,
        show (-2 * π * ξ * Complex.I : ℂ) * (1 : ℝ) = -((2 * π * ξ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        show (-2 * π * ξ * Complex.I : ℂ) * (-1 : ℝ) = ((2 * π * ξ : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
      field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
    rw [hexp]; push_cast
    field_simp [hc, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hξ,
      Complex.I_ne_zero]

/-- The sinc-type kernel `ξ ↦ sin (2 * π * ξ) / (π * ξ)` is not Lebesgue integrable on `ℝ`. -/
theorem not_integrable_sin_two_pi_mul_div_pi_mul :
    ¬ Integrable (fun ξ : ℝ ↦ Real.sin (2 * π * ξ) / (π * ξ)) volume := by
  intro hint
  have hnorm : Integrable (fun ξ : ℝ ↦ ‖Real.sin (2 * π * ξ) / (π * ξ)‖) volume := hint.norm
  have hpi : 0 < π := Real.pi_pos
  have hlower_k : ∀ k : ℕ, (1 / (6 * π)) * ((k + 1 : ℝ)⁻¹) ≤
      ∫ ξ in (k : ℝ)..(k + 1 : ℝ), ‖Real.sin (2 * π * ξ) / (π * ξ)‖ := fun k ↦ by
    rw [intervalIntegral.integral_of_le (by linarith : (k : ℝ) ≤ k + 1)]
    let I := Set.Ioc ((k : ℝ) + 1 / 12) ((k : ℝ) + 5 / 12)
    have hsub : I ⊆ Set.Ioc (k : ℝ) (k + 1 : ℝ) :=
      fun _ hξ ↦ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hpt : ∀ ξ ∈ I, (1 / (2 * π)) * ((k + 1 : ℝ)⁻¹) ≤ ‖Real.sin (2 * π * ξ) / (π * ξ)‖ :=
      fun ξ hξ ↦ by
        have hξ_pos : 0 < ξ := by linarith [hξ.1, Nat.cast_nonneg (α := ℝ) k]
        have hξ_le : ξ ≤ k + 1 := by linarith [hξ.2]
        set θ : ℝ := 2 * π * (ξ - k)
        have hsin_eq : Real.sin (2 * π * ξ) = Real.sin θ := by
          rw [show 2 * π * ξ = θ + k * (2 * π) by simp [θ]; ring, Real.sin_add_nat_mul_two_pi]
        have hsin_ge : 1 / 2 ≤ Real.sin θ := by
          have hlo : π / 6 ≤ θ := by simp only [θ]; nlinarith [hξ.1, hpi]
          have hhi : θ ≤ 5 * π / 6 := by simp only [θ]; nlinarith [hξ.2, hpi]
          rcases le_total θ (π / 2) with hhalf | hhalf
          · rw [← Real.sin_pi_div_six]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hlo
          · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_six]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        rw [Real.norm_of_nonneg (div_nonneg (by linarith [hsin_eq]) (by positivity)), hsin_eq]
        exact (show (1 / (2 * π)) * ((k + 1 : ℝ)⁻¹) = (1 / 2) / (π * (k + 1)) by
          field_simp).trans_le (by gcongr)
    have hconst : (1 / (6 * π)) * ((k + 1 : ℝ)⁻¹) =
        ∫ _ in I, (1 / (2 * π)) * ((k + 1 : ℝ)⁻¹) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]; ring
    exact hconst.trans_le ((MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
      hnorm.integrableOn measurableSet_Ioc hpt).trans (MeasureTheory.setIntegral_mono_set
        hnorm.integrableOn (.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset))
  have hsum_bdd : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℝ)⁻¹) ≤
      (6 * π) * ∫ ξ : ℝ, ‖Real.sin (2 * π * ξ) / (π * ξ)‖ := fun N ↦ by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun ξ : ℝ ↦ ‖Real.sin (2 * π * ξ) / (π * ξ)‖) (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ)) (n := N) fun _ _ ↦ hnorm.intervalIntegrable
    have hsum_le : (1 / (6 * π)) * ∑ k ∈ Finset.range N, ((k + 1 : ℝ)⁻¹) ≤
        ∫ ξ : ℝ, ‖Real.sin (2 * π * ξ) / (π * ξ)‖ := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ ↦ hlower_k k).trans ?_
      have hN : (∑ k ∈ Finset.range N, ∫ ξ in (k : ℝ)..(k + 1 : ℝ),
          ‖Real.sin (2 * π * ξ) / (π * ξ)‖) =
          ∫ ξ in Set.Ioc (0 : ℝ) (N : ℝ), ‖Real.sin (2 * π * ξ) / (π * ξ)‖ := by
        rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
        simpa [Nat.cast_add, Nat.cast_one] using hadj
      exact hN.trans_le (MeasureTheory.setIntegral_le_integral hnorm
        (.of_forall fun _ ↦ norm_nonneg _))
    exact (show ∑ k ∈ Finset.range N, ((k + 1 : ℝ)⁻¹) =
      (6 * π) * ((1 / (6 * π)) * ∑ k ∈ Finset.range N, ((k + 1 : ℝ)⁻¹)) by
        field_simp [hpi.ne']).trans_le (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp <| by
    simpa [Nat.cast_add, Nat.cast_one] using
      summable_of_sum_range_le (fun _ ↦ by positivity) hsum_bdd)

theorem not_integrable_fourier_indicator_Ioo_neg_one_one :
    ¬ Integrable (𝓕 (Set.indicator (Set.Ioo (-1 : ℝ) 1) (1 : ℝ → ℂ))) volume := by
  intro hint; apply not_integrable_sin_two_pi_mul_div_pi_mul
  have hae : (fun ξ : ℝ ↦ ((Real.sin (2 * π * ξ) / (π * ξ) : ℝ) : ℂ)) =ᵐ[volume]
      𝓕 (Set.indicator (Set.Ioo (-1 : ℝ) 1) (1 : ℝ → ℂ)) := by
    filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (0 : ℝ))] with ξ hξ
    rw [fourier_indicator_Ioo_neg_one_one]; simp [Set.mem_compl_singleton_iff.mp hξ]
  exact Complex.reCLM.integrable_comp (hint.congr hae.symm)

theorem memLp_indicator_Ioo_neg_one_one (p : ℝ≥0∞) :
    MemLp (Set.indicator (Set.Ioo (-1 : ℝ) 1) (1 : ℝ → ℂ)) p (volume : Measure ℝ) :=
  memLp_indicator_const p measurableSet_Ioo.nullMeasurableSet (1 : ℂ)
    (Or.inr (by simp [Real.volume_Ioo]))

theorem memFourierLebesgue_indicator_Ioo_neg_one_one_two :
    (((memLp_indicator_Ioo_neg_one_one 2).toLp _ : Lp ℂ 2 (volume : Measure ℝ)) :
      𝓢'(ℝ, ℂ)).MemFourierLebesgue 0 2 :=
  memFourierLebesgue_zero_iff.mpr ⟨𝓕 ((memLp_indicator_Ioo_neg_one_one 2).toLp _),
    Lp.fourier_toTemperedDistribution_eq _⟩

/-- Separation witness: `Set.indicator (Set.Ioo (-1 : ℝ) 1) 1` lies in
$\mathcal{F}L^2_0(\mathbb{R})$ but its tempered distribution does not belong to
$\mathcal{F}L^1_0(\mathbb{R})$. -/
theorem not_memFourierLebesgue_indicator_Ioo_neg_one_one_one :
    ¬ (((memLp_indicator_Ioo_neg_one_one 2).toLp _ : Lp ℂ 2 (volume : Measure ℝ)) :
      𝓢'(ℝ, ℂ)).MemFourierLebesgue 0 1 := by
  rw [memFourierLebesgue_zero_iff]; rintro ⟨g₁, hg₁⟩
  apply not_integrable_fourier_indicator_Ioo_neg_one_one
  set f₀ : ℝ → ℂ := Set.indicator (Set.Ioo (-1 : ℝ) 1) 1
  have hf₀_int : Integrable f₀ volume :=
    memLp_one_iff_integrable.mp (memLp_indicator_Ioo_neg_one_one 1)
  have hg₁_int : Integrable g₁ volume := memLp_one_iff_integrable.mp (Lp.memLp g₁)
  have hF_cont : Continuous (𝓕 f₀) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf₀_int
  have hdiff_loc : LocallyIntegrable (fun ξ : ℝ ↦ 𝓕 f₀ ξ - g₁ ξ) volume :=
    hF_cont.locallyIntegrable.sub hg₁_int.locallyIntegrable
  have hae_sub : (fun ξ : ℝ ↦ 𝓕 f₀ ξ - g₁ ξ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun ψ hψ_smooth hψ_cpt ↦ ?_
    let φ : 𝓢(ℝ, ℂ) := (hψ_cpt.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hψ_smooth)
    have hφ_eval : ∀ ξ : ℝ, (φ : ℝ → ℂ) ξ = (ψ ξ : ℂ) := fun _ ↦ rfl
    have h₁ : ∫ ξ : ℝ, ψ ξ • 𝓕 f₀ ξ =
        (𝓕 (Lp.toTemperedDistribution (μ := volume)
          ((memLp_indicator_Ioo_neg_one_one 2).toLp f₀))) φ := by
      rw [fourier_apply, Lp.toTemperedDistribution_apply]
      have hcongr : ∫ x : ℝ, (𝓕 φ x : ℂ) • ((memLp_indicator_Ioo_neg_one_one 2).toLp f₀ x) =
          ∫ x : ℝ, 𝓕 φ x • f₀ x := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_indicator_Ioo_neg_one_one 2).coeFn_toLp] with x hx; rw [hx]
      rw [hcongr]
      have hfeq : ∀ g : ℝ → ℂ, ∀ w : ℝ,
          VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) g w = 𝓕 g w := fun g w ↦ by
        rw [Real.fourier_real_eq, VectorFourier.fourierIntegral]; simp [mul_comm]
      have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner (φ.integrable (μ := volume)) hf₀_int
      simp_rw [flip_innerₗ, hfeq] at hflip
      have hφ_int : ∀ ξ : ℝ, (ψ ξ : ℝ) • 𝓕 f₀ ξ = (φ ξ : ℂ) • 𝓕 f₀ ξ :=
        fun ξ ↦ by rw [hφ_eval, Complex.coe_smul]
      simp_rw [hφ_int]; simpa [SchwartzMap.fourier_coe] using hflip.symm
    have h₂ : ∫ ξ : ℝ, ψ ξ • (g₁ ξ : ℂ) = Lp.toTemperedDistribution (μ := volume) g₁ φ := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      change (ψ ξ : ℝ) • (g₁ ξ : ℂ) = ((φ : ℝ → ℂ) ξ) • (g₁ ξ : ℂ); rw [hφ_eval, Complex.coe_smul]
    have hint₁ : Integrable (fun ξ : ℝ ↦ ψ ξ • 𝓕 f₀ ξ) volume :=
      (hψ_smooth.continuous.smul hF_cont).integrable_of_hasCompactSupport hψ_cpt.smul_right
    have hint₂ : Integrable (fun ξ : ℝ ↦ ψ ξ • (g₁ ξ : ℂ)) volume := by
      obtain ⟨C, hC⟩ := hψ_smooth.continuous.bounded_above_of_compact_support hψ_cpt
      refine (hg₁_int.norm.const_mul C).mono'
        (hψ_smooth.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g₁)) ?_
      filter_upwards with ξ; rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)
    have hsub_fn : (fun ξ : ℝ ↦ ψ ξ • (𝓕 f₀ ξ - g₁ ξ)) =
        (fun ξ : ℝ ↦ ψ ξ • 𝓕 f₀ ξ - ψ ξ • (g₁ ξ : ℂ)) := funext fun _ ↦ smul_sub _ _ _
    change ∫ ξ : ℝ, ψ ξ • (𝓕 f₀ ξ - g₁ ξ) = 0
    rw [hsub_fn, integral_sub hint₁ hint₂, h₁, h₂, hg₁, sub_self]
  exact hg₁_int.congr (Filter.EventuallyEq.symm <| hae_sub.mono fun _ hξ ↦ sub_eq_zero.mp hξ)

end TemperedDistribution
