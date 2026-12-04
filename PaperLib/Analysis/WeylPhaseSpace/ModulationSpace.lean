/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WeylPhaseSpace.WignerTransform
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Short-Time Fourier Transform, Sjöstrand Modulation Space, and Coherent Wigner Kernels

This module develops the short-time Fourier transform (STFT) on vector-valued tempered
distributions, the Sjöstrand modulation space `M_{∞,1}(ℝ^N; X)`, the exact cross-Wigner function
of coherent states, and the embedding of smooth bounded-derivative functions `C^{N+1}_b(ℝ^N, X)`
into `M_{∞,1}(ℝ^N; X)`:

1. **STFT window and distributional STFT**: `SchwartzMap.stftWindow` (`w ↦ exp(-2πi ⟪ζ, w⟫) *
   star (Φ (w - z))`) with joint Schwartz continuity (`SchwartzMap.continuous_stftWindow`), and
   `TemperedDistribution.stft` (`(z, ζ) ↦ f (stftWindow Φ z ζ)`) with joint continuity
   (`TemperedDistribution.continuous_stft`) and Bochner integral evaluation on polynomially bounded
   functions (`TemperedDistribution.stft_ofPolyBound`).
2. **Sjöstrand modulation space `M_{∞,1}(ℝ^N; X)`**: `TemperedDistribution.InModulationSpaceInfOne`
   and `TemperedDistribution.modulationInfOneNorm` (`∫ ζ, sup_z ‖V_Φ f(z, ζ)‖`), together with
   vector-space closure, seminorm homogeneity/subadditivity, and translation invariance under
   `TemperedDistribution.compSubConstCLM`.
3. **Cross-Wigner function of coherent states**:
   `SchwartzMap.wignerSchwartz_hermitePiSchwartz_zero`,
   `SchwartzMap.wignerSchwartz_weylOpCLE_hermitePiSchwartz_zero`, and
   `SchwartzMap.norm_wignerSchwartz_weylOpCLE_hermitePiSchwartz_zero`, establishing the explicit
   Gaussian and symplectic phase formula for `W(W_{w₁} Ψ_0, W_{w₂} Ψ_0)`.
4. **Smooth bounded-derivative embedding**:
   `TemperedDistribution.inModulationSpaceInfOne_of_contDiff_bounded`,
   proving `C^{N+1}_b(ℝ^N, X) ⊆ M_{∞,1}(ℝ^N; X)` by repeated directional integration by parts,
   plus non-vacuity witnesses on scalar and operator-valued Gaussians.

## Main declarations

- `SchwartzMap.stftWindow`, `SchwartzMap.stftWindow_apply`, `SchwartzMap.stftWindow_eq_weylOpCLE`,
  `SchwartzMap.continuous_stftWindow`, `SchwartzMap.compSubConstCLM_neg_stftWindow`
- `TemperedDistribution.stft`, `TemperedDistribution.stft_apply`, `TemperedDistribution.stft_add`,
  `TemperedDistribution.stft_smul`, `TemperedDistribution.stft_neg`,
  `TemperedDistribution.stft_sub`, `TemperedDistribution.stft_zero`,
  `TemperedDistribution.continuous_stft`, `TemperedDistribution.stft_ofPolyBound`,
  `TemperedDistribution.compSubConstCLM`, `TemperedDistribution.compSubConstCLM_apply_apply`,
  `TemperedDistribution.stft_compSubConstCLM`
- `TemperedDistribution.InModulationSpaceInfOne`,
  `TemperedDistribution.inModulationSpaceInfOne_def`,
  `TemperedDistribution.inModulationSpaceInfOne_iff`,
  `TemperedDistribution.modulationInfOneNorm`,
  `TemperedDistribution.modulationInfOneNorm_def`,
  `TemperedDistribution.modulationInfOneNorm_nonneg`,
  `TemperedDistribution.norm_stft_le_sSup`,
  `TemperedDistribution.InModulationSpaceInfOne.zero`,
  `TemperedDistribution.modulationInfOneNorm_zero`,
  `TemperedDistribution.InModulationSpaceInfOne.neg`,
  `TemperedDistribution.modulationInfOneNorm_neg`,
  `TemperedDistribution.InModulationSpaceInfOne.smul`,
  `TemperedDistribution.modulationInfOneNorm_smul`,
  `TemperedDistribution.InModulationSpaceInfOne.add`,
  `TemperedDistribution.modulationInfOneNorm_add_le`,
  `TemperedDistribution.InModulationSpaceInfOne.sub`,
  `TemperedDistribution.modulationInfOneNorm_sub_le`,
  `TemperedDistribution.InModulationSpaceInfOne.compSubConst`,
  `TemperedDistribution.modulationInfOneNorm_compSubConst`
- `SchwartzMap.wignerSchwartz_hermitePiSchwartz_zero`,
  `SchwartzMap.wignerSchwartz_weylOpCLE_hermitePiSchwartz_zero`,
  `SchwartzMap.norm_wignerSchwartz_weylOpCLE_hermitePiSchwartz_zero`
- `TemperedDistribution.inModulationSpaceInfOne_of_contDiff_bounded`,
  `TemperedDistribution.inModulationSpaceInfOne_gaussian`,
  `TemperedDistribution.gaussian_toTemperedDistribution_ne_zero`,
  `TemperedDistribution.modulationInfOneNorm_gaussian_pos`,
  `TemperedDistribution.inModulationSpaceInfOne_gaussian_op`,
  `TemperedDistribution.ofPolyBound_gaussian_op_ne_zero`,
  `TemperedDistribution.modulationInfOneNorm_gaussian_op_pos`
-/

@[expose] public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Module Real Set Topology
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv NNReal
  RealInnerProductSpace SchwartzMap

/-! ### 1. STFT window and short-time Fourier transform on tempered distributions -/

namespace SchwartzMap

section StftWindow

variable {N : ℕ}
local notation "EuclN" => EuclideanSpace ℝ (Fin N)

private lemma hasTemperateGrowth_stftMod (ζ : EuclN) :
    (fun w : EuclN ↦ Complex.exp (-2 * π * Complex.I * (⟪ζ, w⟫_ℝ : ℂ))).HasTemperateGrowth := by
  have h : (fun w : EuclN ↦ Complex.exp (-2 * π * Complex.I * (⟪ζ, w⟫_ℝ : ℂ))) =
      fun w ↦ Complex.exp ((((-2 * π * ⟪ζ, w⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
    ext w; congr 1; push_cast; ring
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((Function.HasTemperateGrowth.const (-2 * π)).mul (innerSL ℝ ζ).hasTemperateGrowth)

/-- The modulated, translated, conjugated STFT test window
`w ↦ exp(-2πi ⟪ζ, w⟫_ℝ) * star (Φ (w - z))` in `𝓢(EuclideanSpace ℝ (Fin N), ℂ)`. -/
def stftWindow (Φ : 𝓢(EuclN, ℂ)) (z ζ : EuclN) : 𝓢(EuclN, ℂ) :=
  smulLeftCLM ℂ
    (fun w : EuclN ↦ Complex.exp (-2 * π * Complex.I * (⟪ζ, w⟫_ℝ : ℂ)))
    (compSubConstCLM ℂ z (conjCLE EuclN Φ))

/-- Pointwise evaluation formula for `SchwartzMap.stftWindow`. -/
@[simp, grind =]
theorem stftWindow_apply (Φ : 𝓢(EuclN, ℂ)) (z ζ w : EuclN) :
    stftWindow Φ z ζ w = Complex.exp (-2 * π * Complex.I * (⟪ζ, w⟫_ℝ : ℂ)) * star (Φ (w - z)) := by
  rw [stftWindow, smulLeftCLM_apply_apply (hasTemperateGrowth_stftMod ζ), compSubConstCLM_apply,
    conjCLE_apply, smul_eq_mul]

/-- Relation between `SchwartzMap.stftWindow` and the Weyl displacement operator `weylOpCLE`. -/
theorem stftWindow_eq_weylOpCLE (Φ : 𝓢(EuclN, ℂ)) (z ζ : EuclN) :
    stftWindow Φ z ζ =
      Complex.exp (-π * Complex.I * (⟪ζ, z⟫_ℝ : ℂ)) •
        weylOpCLE (-z, (2 * π) • ζ) (conjCLE EuclN Φ) := by
  ext w
  rw [stftWindow_apply, smul_apply, weylOpCLE_apply, weylOpFun_apply, conjCLE_apply, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← Complex.exp_add, ← sub_eq_add_neg]
  congr 2
  simp only [real_inner_smul_right, inner_neg_left, real_inner_comm w ζ, real_inner_comm z ζ]
  push_cast; ring

/-- Joint continuity of `(z, ζ) ↦ stftWindow Φ z ζ` in the Schwartz topology on `𝓢(ℝ^N, ℂ)`. -/
@[fun_prop]
theorem continuous_stftWindow (Φ : 𝓢(EuclN, ℂ)) :
    Continuous fun p : EuclN × EuclN ↦ stftWindow Φ p.1 p.2 := by
  have heq : (fun p : EuclN × EuclN ↦ stftWindow Φ p.1 p.2) = fun p ↦
      Complex.exp (-π * Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ)) •
        weylOpCLE (-p.1, (2 * π) • p.2) (conjCLE EuclN Φ) := by
    ext1 p; exact stftWindow_eq_weylOpCLE Φ p.1 p.2
  rw [heq]
  have hscalar : Continuous fun p : EuclN × EuclN ↦
      Complex.exp (-π * Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ)) := by fun_prop
  have hweyl : Continuous fun p : EuclN × EuclN ↦
      weylOpCLE (-p.1, (2 * π) • p.2) (conjCLE EuclN Φ) :=
    (continuous_weylOpCLE_apply (conjCLE EuclN Φ)).comp (by fun_prop)
  exact hscalar.smul hweyl

/-- Translation of `stftWindow Φ z ζ` by `-a` shifts the center `z` to `z - a` up to a unit-modulus
modulation factor. -/
theorem compSubConstCLM_neg_stftWindow (Φ : 𝓢(EuclN, ℂ)) (z ζ a : EuclN) :
    compSubConstCLM ℂ (-a) (stftWindow Φ z ζ) =
      Complex.exp (-2 * π * Complex.I * (⟪ζ, a⟫_ℝ : ℂ)) • stftWindow Φ (z - a) ζ := by
  ext w
  rw [compSubConstCLM_apply, smul_apply, stftWindow_apply, stftWindow_apply, sub_neg_eq_add,
    smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  have hw : w + a - z = w - (z - a) := by abel
  rw [hw]; congr 2
  simp only [inner_add_right, Complex.ofReal_add]; ring

end StftWindow

end SchwartzMap

namespace TemperedDistribution

section Stft

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
local notation "EuclN" => EuclideanSpace ℝ (Fin N)

/-- The short-time Fourier transform `(V_Φ f)(z, ζ) = ⟨f, stftWindow Φ z ζ⟩` of a vector-valued
tempered distribution `f : 𝓢'(EuclideanSpace ℝ (Fin N), X)` with window `Φ : 𝓢(ℝ^N, ℂ)`. -/
def stft (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) (z ζ : EuclN) : X :=
  f (SchwartzMap.stftWindow Φ z ζ)

/-- Evaluation formula for `TemperedDistribution.stft`. -/
@[grind =]
theorem stft_apply (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) (z ζ : EuclN) :
    stft Φ f z ζ = f (SchwartzMap.stftWindow Φ z ζ) := rfl

/-- Additivity of `TemperedDistribution.stft` in the distribution argument. -/
@[simp, grind =]
theorem stft_add (Φ : 𝓢(EuclN, ℂ)) (f g : 𝓢'(EuclN, X)) (z ζ : EuclN) :
    stft Φ (f + g) z ζ = stft Φ f z ζ + stft Φ g z ζ := rfl

/-- Complex scalar homogeneity of `TemperedDistribution.stft` in the distribution argument. -/
@[simp, grind =]
theorem stft_smul (Φ : 𝓢(EuclN, ℂ)) (c : ℂ) (f : 𝓢'(EuclN, X)) (z ζ : EuclN) :
    stft Φ (c • f) z ζ = c • stft Φ f z ζ := rfl

/-- Negation of the distribution in `TemperedDistribution.stft`. -/
@[simp, grind =]
theorem stft_neg (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) (z ζ : EuclN) :
    stft Φ (-f) z ζ = -stft Φ f z ζ := rfl

/-- Subtraction of distributions in `TemperedDistribution.stft`. -/
@[simp, grind =]
theorem stft_sub (Φ : 𝓢(EuclN, ℂ)) (f g : 𝓢'(EuclN, X)) (z ζ : EuclN) :
    stft Φ (f - g) z ζ = stft Φ f z ζ - stft Φ g z ζ := rfl

/-- Vanishing of `TemperedDistribution.stft` on the zero distribution. -/
@[simp, grind =]
theorem stft_zero (Φ : 𝓢(EuclN, ℂ)) (z ζ : EuclN) :
    stft Φ (0 : 𝓢'(EuclN, X)) z ζ = 0 := rfl

/-- Joint continuity of `(z, ζ) ↦ stft Φ f z ζ` on phase space `ℝ^N × ℝ^N`. -/
@[fun_prop]
theorem continuous_stft (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) :
    Continuous fun p : EuclN × EuclN ↦ stft Φ f p.1 p.2 :=
  f.continuous.comp (SchwartzMap.continuous_stftWindow Φ)

/-- Bochner integral formula for `TemperedDistribution.stft` applied to a continuous
polynomially bounded function `ofPolyBound g hg_cont hg_poly`. -/
theorem stft_ofPolyBound (Φ : 𝓢(EuclN, ℂ)) {g : EuclN → X} (hg_cont : Continuous g)
    (hg_poly : HasPolyBound g) (z ζ : EuclN) :
    stft Φ (ofPolyBound g hg_cont hg_poly) z ζ =
      ∫ w : EuclN,
        (Complex.exp (-2 * π * Complex.I * (⟪ζ, w⟫_ℝ : ℂ)) * star (Φ (w - z))) • g w := by
  rw [stft_apply, ofPolyBound_apply]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [SchwartzMap.stftWindow_apply]

/-- Translation `(T_a f)(φ) = f(w ↦ φ(w + a))` on tempered distributions `𝓢'(E, F)`, dual to
`SchwartzMap.compSubConstCLM`. -/
def compSubConstCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul ℂ F] (a : E) :
    𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  PointwiseConvergenceCLM.precomp F (SchwartzMap.compSubConstCLM ℂ (-a))

/-- Pointwise evaluation of `TemperedDistribution.compSubConstCLM`. -/
@[simp, grind =]
theorem compSubConstCLM_apply_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul ℂ F] (a : E) (f : 𝓢'(E, F)) (φ : 𝓢(E, ℂ)) :
    compSubConstCLM a f φ = f (SchwartzMap.compSubConstCLM ℂ (-a) φ) := rfl

/-- Translation covariance of `TemperedDistribution.stft`. -/
theorem stft_compSubConstCLM (Φ : 𝓢(EuclN, ℂ)) (a : EuclN) (f : 𝓢'(EuclN, X)) (z ζ : EuclN) :
    stft Φ (compSubConstCLM a f) z ζ =
      Complex.exp (-2 * π * Complex.I * (⟪ζ, a⟫_ℝ : ℂ)) • stft Φ f (z - a) ζ := by
  rw [stft_apply, compSubConstCLM_apply_apply, SchwartzMap.compSubConstCLM_neg_stftWindow,
    map_smul, stft_apply]

end Stft

end TemperedDistribution

/-! ### 2. Sjöstrand modulation space `M_{∞,1}(ℝ^N; X)` -/

namespace TemperedDistribution

section ModulationSpaceInfOne

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
local notation "EuclN" => EuclideanSpace ℝ (Fin N)

private lemma norm_cexp_neg_two_pi_I_mul (r : ℝ) :
    ‖Complex.exp (-2 * π * Complex.I * (r : ℂ))‖ = 1 := by
  have h : (-2 * π * Complex.I * (r : ℂ)) = (((-2 * π * r : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma sSup_norm_stft_eq_iSup (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X))
    (hbdd : ∀ ζ : EuclN, BddAbove (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) (ζ : EuclN) :
    sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖) =
      ⨆ n : ℕ, ‖stft Φ f (TopologicalSpace.denseSeq EuclN n) ζ‖ := by
  let D := TopologicalSpace.denseSeq EuclN
  have hbdd_n : BddAbove (Set.range fun n : ℕ ↦ ‖stft Φ f (D n) ζ‖) := by
    obtain ⟨M, hM⟩ := hbdd ζ
    exact ⟨M, forall_mem_range.2 fun n ↦ hM ⟨D n, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) (forall_mem_range.2 fun z ↦ ?_)
    have hcont : Continuous fun w : EuclN ↦ ‖stft Φ f w ζ‖ :=
      ((continuous_stft Φ f).comp (continuous_id.prodMk continuous_const)).norm
    have hclosed : IsClosed {w : EuclN | ‖stft Φ f w ζ‖ ≤ ⨆ n : ℕ, ‖stft Φ f (D n) ζ‖} :=
      isClosed_le hcont continuous_const
    have hsub : Set.range D ⊆ {w : EuclN | ‖stft Φ f w ζ‖ ≤ ⨆ n : ℕ, ‖stft Φ f (D n) ζ‖} := by
      rintro _ ⟨n, rfl⟩
      exact le_ciSup hbdd_n n
    have huniv : {w : EuclN | ‖stft Φ f w ζ‖ ≤ ⨆ n : ℕ, ‖stft Φ f (D n) ζ‖} = Set.univ :=
      Set.eq_univ_of_forall fun w ↦ by
        have hw : w ∈ closure (Set.range D) := (TopologicalSpace.denseRange_denseSeq EuclN) w
        exact hclosed.closure_subset_iff.mpr hsub hw
    exact Set.eq_univ_iff_forall.mp huniv z
  · exact ciSup_le fun n ↦ le_csSup (hbdd ζ) ⟨D n, rfl⟩

private lemma aestronglyMeasurable_sSup_norm_stft (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X))
    (hbdd : ∀ ζ : EuclN, BddAbove (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) :
    AEStronglyMeasurable
      (fun ζ : EuclN ↦ sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) volume := by
  have heq : (fun ζ : EuclN ↦ sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) =
      fun ζ ↦ ⨆ n : ℕ, ‖stft Φ f (TopologicalSpace.denseSeq EuclN n) ζ‖ :=
    funext (sSup_norm_stft_eq_iSup Φ f hbdd)
  rw [heq]
  refine Measurable.aestronglyMeasurable (Measurable.iSup fun n ↦ Continuous.measurable ?_)
  exact ((continuous_stft Φ f).comp (continuous_const.prodMk continuous_id)).norm

/-- Membership of a tempered distribution `f : 𝓢'(EuclideanSpace ℝ (Fin N), X)` in the Sjöstrand
modulation space `M_{∞,1}(ℝ^N; X)` with respect to the window `Φ : 𝓢(ℝ^N, ℂ)`: for each frequency
`ζ`, `z ↦ ‖stft Φ f z ζ‖` is bounded above, and `ζ ↦ sup_z ‖stft Φ f z ζ‖` is integrable. -/
def InModulationSpaceInfOne (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) : Prop :=
  (∀ ζ : EuclN, BddAbove (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) ∧
    Integrable (fun ζ : EuclN ↦ sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) volume

/-- Definitional equivalence for `TemperedDistribution.InModulationSpaceInfOne`. -/
theorem inModulationSpaceInfOne_def (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) :
    InModulationSpaceInfOne Φ f ↔
      (∀ ζ : EuclN, BddAbove (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) ∧
        Integrable (fun ζ : EuclN ↦ sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) volume :=
  Iff.rfl

/-- Characterization of `TemperedDistribution.InModulationSpaceInfOne`. -/
theorem inModulationSpaceInfOne_iff (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) :
    InModulationSpaceInfOne Φ f ↔
      (∀ ζ : EuclN, BddAbove (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) ∧
        Integrable (fun ζ : EuclN ↦ sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) volume :=
  Iff.rfl

/-- The Sjöstrand `M_{∞,1}(ℝ^N; X)` seminorm `∫ ζ, sup_z ‖stft Φ f z ζ‖`. -/
def modulationInfOneNorm (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) : ℝ :=
  ∫ ζ : EuclN, sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)

/-- Definitional evaluation formula for `TemperedDistribution.modulationInfOneNorm`. -/
theorem modulationInfOneNorm_def (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) :
    modulationInfOneNorm Φ f = ∫ ζ : EuclN, sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖) :=
  rfl

/-- Nonnegativity of `TemperedDistribution.modulationInfOneNorm`. -/
theorem modulationInfOneNorm_nonneg (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) :
    0 ≤ modulationInfOneNorm Φ f := by
  refine integral_nonneg fun ζ ↦ Real.sSup_nonneg ?_
  rintro _ ⟨z, rfl⟩
  exact norm_nonneg _

/-- Pointwise bound on `‖stft Φ f z ζ‖` by the spatial supremum `sSup` for `f ∈ M_{∞,1}`. -/
theorem norm_stft_le_sSup {Φ : 𝓢(EuclN, ℂ)} {f : 𝓢'(EuclN, X)}
    (hf : InModulationSpaceInfOne Φ f) (z ζ : EuclN) :
    ‖stft Φ f z ζ‖ ≤ sSup (Set.range fun z' : EuclN ↦ ‖stft Φ f z' ζ‖) :=
  le_csSup (hf.1 ζ) ⟨z, rfl⟩

/-- The zero distribution belongs to `M_{∞,1}(ℝ^N; X)`. -/
theorem InModulationSpaceInfOne.zero (Φ : 𝓢(EuclN, ℂ)) :
    InModulationSpaceInfOne Φ (0 : 𝓢'(EuclN, X)) := by
  refine ⟨fun _ ↦ ⟨0, forall_mem_range.2 fun _ ↦ by simp⟩, ?_⟩
  have h0 : (fun ζ : EuclN ↦ sSup (Set.range fun z : EuclN ↦ ‖stft Φ (0 : 𝓢'(EuclN, X)) z ζ‖)) =
      fun _ ↦ 0 := by
    ext ζ; simp
  rw [h0]
  exact integrable_zero EuclN ℝ volume

/-- The `M_{∞,1}` norm of the zero distribution is `0`. -/
@[simp, grind =]
theorem modulationInfOneNorm_zero (Φ : 𝓢(EuclN, ℂ)) :
    modulationInfOneNorm Φ (0 : 𝓢'(EuclN, X)) = 0 := by
  simp [modulationInfOneNorm]

/-- `M_{∞,1}(ℝ^N; X)` is closed under negation. -/
theorem InModulationSpaceInfOne.neg {Φ : 𝓢(EuclN, ℂ)} {f : 𝓢'(EuclN, X)}
    (hf : InModulationSpaceInfOne Φ f) : InModulationSpaceInfOne Φ (-f) := by
  simpa only [InModulationSpaceInfOne, stft_neg, norm_neg] using hf

/-- Negation invariance of `TemperedDistribution.modulationInfOneNorm`. -/
@[simp, grind =]
theorem modulationInfOneNorm_neg (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) :
    modulationInfOneNorm Φ (-f) = modulationInfOneNorm Φ f := by
  simp [modulationInfOneNorm]

private lemma sSup_range_norm_smul (Φ : 𝓢(EuclN, ℂ)) (c : ℂ) (f : 𝓢'(EuclN, X)) (ζ : EuclN)
    (hbdd : BddAbove (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) :
    sSup (Set.range fun z : EuclN ↦ ‖stft Φ (c • f) z ζ‖) =
      ‖c‖ * sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖) := by
  simp only [stft_smul, norm_smul]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) (forall_mem_range.2 fun z ↦ ?_)
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨z, rfl⟩) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hc_pos]
      refine csSup_le (Set.range_nonempty _) (forall_mem_range.2 fun z ↦ ?_)
      rw [le_div_iff₀' hc_pos]
      have hbdd_c : BddAbove (Set.range fun w : EuclN ↦ ‖c‖ * ‖stft Φ f w ζ‖) := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨‖c‖ * M, forall_mem_range.2 fun w ↦
          mul_le_mul_of_nonneg_left (hM ⟨w, rfl⟩) (norm_nonneg c)⟩
      exact le_csSup hbdd_c ⟨z, rfl⟩

/-- `M_{∞,1}(ℝ^N; X)` is closed under complex scalar multiplication. -/
theorem InModulationSpaceInfOne.smul {Φ : 𝓢(EuclN, ℂ)} (c : ℂ) {f : 𝓢'(EuclN, X)}
    (hf : InModulationSpaceInfOne Φ f) : InModulationSpaceInfOne Φ (c • f) := by
  refine ⟨fun ζ ↦ ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.1 ζ
    refine ⟨‖c‖ * M, forall_mem_range.2 fun z ↦ ?_⟩
    rw [stft_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hM ⟨z, rfl⟩) (norm_nonneg c)
  · have heq : (fun ζ : EuclN ↦ sSup (Set.range fun z : EuclN ↦ ‖stft Φ (c • f) z ζ‖)) =
        fun ζ ↦ ‖c‖ * sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖) :=
      funext fun ζ ↦ sSup_range_norm_smul Φ c f ζ (hf.1 ζ)
    rw [heq]
    exact hf.2.const_mul ‖c‖

/-- Absolute homogeneity of `TemperedDistribution.modulationInfOneNorm` for `f ∈ M_{∞,1}`. -/
theorem modulationInfOneNorm_smul {Φ : 𝓢(EuclN, ℂ)} (c : ℂ) {f : 𝓢'(EuclN, X)}
    (hf : InModulationSpaceInfOne Φ f) :
    modulationInfOneNorm Φ (c • f) = ‖c‖ * modulationInfOneNorm Φ f := by
  have heq : (fun ζ : EuclN ↦ sSup (Set.range fun z : EuclN ↦ ‖stft Φ (c • f) z ζ‖)) =
      fun ζ ↦ ‖c‖ * sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖) :=
    funext fun ζ ↦ sSup_range_norm_smul Φ c f ζ (hf.1 ζ)
  rw [modulationInfOneNorm, modulationInfOneNorm, heq, integral_const_mul]

/-- `M_{∞,1}(ℝ^N; X)` is closed under addition. -/
theorem InModulationSpaceInfOne.add {Φ : 𝓢(EuclN, ℂ)} {f g : 𝓢'(EuclN, X)}
    (hf : InModulationSpaceInfOne Φ f) (hg : InModulationSpaceInfOne Φ g) :
    InModulationSpaceInfOne Φ (f + g) := by
  have hbdd : ∀ ζ : EuclN, BddAbove (Set.range fun z : EuclN ↦ ‖stft Φ (f + g) z ζ‖) := by
    intro ζ
    obtain ⟨M₁, hM₁⟩ := hf.1 ζ
    obtain ⟨M₂, hM₂⟩ := hg.1 ζ
    refine ⟨M₁ + M₂, forall_mem_range.2 fun z ↦ ?_⟩
    rw [stft_add]
    exact (norm_add_le _ _).trans (add_le_add (hM₁ ⟨z, rfl⟩) (hM₂ ⟨z, rfl⟩))
  refine ⟨hbdd, ?_⟩
  refine (hf.2.add hg.2).mono' (aestronglyMeasurable_sSup_norm_stft Φ (f + g) hbdd)
    (.of_forall fun ζ ↦ ?_)
  have hnonneg : 0 ≤ sSup (Set.range fun z : EuclN ↦ ‖stft Φ (f + g) z ζ‖) :=
    (norm_nonneg _).trans (le_csSup (hbdd ζ) ⟨0, rfl⟩)
  rw [Real.norm_of_nonneg hnonneg]
  refine csSup_le (Set.range_nonempty _) (forall_mem_range.2 fun z ↦ ?_)
  rw [stft_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_stft_le_sSup hf z ζ) (norm_stft_le_sSup hg z ζ))

/-- Triangle inequality for `TemperedDistribution.modulationInfOneNorm` on `M_{∞,1}`. -/
theorem modulationInfOneNorm_add_le {Φ : 𝓢(EuclN, ℂ)} {f g : 𝓢'(EuclN, X)}
    (hf : InModulationSpaceInfOne Φ f) (hg : InModulationSpaceInfOne Φ g) :
    modulationInfOneNorm Φ (f + g) ≤ modulationInfOneNorm Φ f + modulationInfOneNorm Φ g := by
  simp only [modulationInfOneNorm]
  rw [← integral_add hf.2 hg.2]
  refine integral_mono (hf.add hg).2 (hf.2.add hg.2) fun ζ ↦ ?_
  refine csSup_le (Set.range_nonempty _) (forall_mem_range.2 fun z ↦ ?_)
  rw [stft_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_stft_le_sSup hf z ζ) (norm_stft_le_sSup hg z ζ))

/-- `M_{∞,1}(ℝ^N; X)` is closed under subtraction. -/
theorem InModulationSpaceInfOne.sub {Φ : 𝓢(EuclN, ℂ)} {f g : 𝓢'(EuclN, X)}
    (hf : InModulationSpaceInfOne Φ f) (hg : InModulationSpaceInfOne Φ g) :
    InModulationSpaceInfOne Φ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Subadditivity of `TemperedDistribution.modulationInfOneNorm` under subtraction. -/
theorem modulationInfOneNorm_sub_le {Φ : 𝓢(EuclN, ℂ)} {f g : 𝓢'(EuclN, X)}
    (hf : InModulationSpaceInfOne Φ f) (hg : InModulationSpaceInfOne Φ g) :
    modulationInfOneNorm Φ (f - g) ≤ modulationInfOneNorm Φ f + modulationInfOneNorm Φ g := by
  rw [sub_eq_add_neg, ← modulationInfOneNorm_neg Φ g]
  exact modulationInfOneNorm_add_le hf hg.neg

private lemma range_norm_stft_compSubConstCLM (Φ : 𝓢(EuclN, ℂ)) (a : EuclN)
    (f : 𝓢'(EuclN, X)) (ζ : EuclN) :
    (Set.range fun z : EuclN ↦ ‖stft Φ (compSubConstCLM a f) z ζ‖) =
      Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖ := by
  ext r
  simp only [Set.mem_range, stft_compSubConstCLM, norm_smul, norm_cexp_neg_two_pi_I_mul, one_mul]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z - a, rfl⟩
  · rintro ⟨z, rfl⟩; exact ⟨z + a, by rw [add_sub_cancel_right]⟩

/-- Translation invariance of `M_{∞,1}(ℝ^N; X)`. -/
theorem InModulationSpaceInfOne.compSubConst {Φ : 𝓢(EuclN, ℂ)} {f : 𝓢'(EuclN, X)}
    (hf : InModulationSpaceInfOne Φ f) (a : EuclN) :
    InModulationSpaceInfOne Φ (compSubConstCLM a f) := by
  simp only [InModulationSpaceInfOne, range_norm_stft_compSubConstCLM]
  exact hf

/-- Translation invariance of `TemperedDistribution.modulationInfOneNorm`. -/
@[simp, grind =]
theorem modulationInfOneNorm_compSubConst (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) (a : EuclN) :
    modulationInfOneNorm Φ (compSubConstCLM a f) = modulationInfOneNorm Φ f := by
  simp only [modulationInfOneNorm, range_norm_stft_compSubConstCLM]

end ModulationSpaceInfOne

end TemperedDistribution

/-! ### 3. Cross-Wigner function of coherent states -/

namespace SchwartzMap

section CoherentWigner

variable {d : ℕ}
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private noncomputable def hermiteGroundNormConst (d : ℕ) : ℝ :=
  (Real.sqrt (Real.sqrt Real.pi)) ^ d

private lemma hermiteGroundNormConst_pos (d : ℕ) : 0 < hermiteGroundNormConst d :=
  pow_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 Real.pi_pos)) d

private lemma hermiteGroundNormConst_sq (d : ℕ) :
    hermiteGroundNormConst d ^ 2 = (Real.sqrt Real.pi) ^ d := by
  rw [hermiteGroundNormConst, ← pow_mul, mul_comm d 2, pow_mul,
    Real.sq_sqrt (Real.sqrt_pos.2 Real.pi_pos).le]

private lemma hermitePiSchwartz_zero_apply_exp (x : Eucl) :
    hermitePiSchwartz d 0 x =
      ((hermiteGroundNormConst d : ℂ))⁻¹ * Complex.exp (-((‖x‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [hermitePiSchwartz_apply]
  simp only [Pi.zero_apply, TauCeti.hermiteFunction_zero, Complex.ofReal_div,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod : (∏ i : Fin d, ((Real.exp (-(x i ^ 2 / 2)) : ℝ) : ℂ)) =
      Complex.exp (-((‖x‖ ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, Complex.ofReal_exp, EuclideanSpace.norm_sq_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, Finset.sum_neg_distrib, Finset.sum_div]
    push_cast; rfl
  rw [hprod, div_eq_mul_inv, mul_comm]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, hermiteGroundNormConst, Complex.ofReal_pow]

private lemma fourier_const_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (c : ℂ) (f : V → ℂ) (ξ : V) :
    𝓕 (fun v ↦ c * f v) ξ = c * 𝓕 f ξ := by
  simp only [Real.fourier_eq', smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  ring

private lemma fourier_gaussian_quarter (ξ : Eucl) :
    𝓕 (fun v : Eucl ↦ Complex.exp (-(1 / 4 : ℂ) * (‖v‖ : ℂ) ^ 2)) ((2 * π)⁻¹ • ξ) =
      ((2 ^ d * (Real.sqrt Real.pi) ^ d : ℝ) : ℂ) * Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  have hb : (0 : ℝ) < (1 / 4 : ℂ).re := by norm_num
  have hf := fourier_gaussian_innerProductSpace (V := Eucl) hb ((2 * π)⁻¹ • ξ)
  have hdim : Module.finrank ℝ Eucl = d := finrank_euclideanSpace_fin
  rw [hdim] at hf
  have hbase : (Real.pi / (1 / 4 : ℂ)) = (((4 * Real.pi : ℝ)) : ℂ) := by push_cast; ring
  have hcpow : (((4 * Real.pi : ℝ)) : ℂ) ^ ((d : ℂ) / 2) =
      ((2 ^ d * (Real.sqrt Real.pi) ^ d : ℝ) : ℂ) := by
    have hpow_eq : (((4 * Real.pi : ℝ)) : ℂ) ^ ((d : ℂ) / 2) =
        (((4 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
      rw [show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity)]
    rw [hpow_eq]; congr 1
    rw [Real.mul_rpow (by positivity) Real.pi_pos.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by norm_num; ring, Real.rpow_natCast,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) d,
      ← Real.rpow_mul Real.pi_pos.le,
      show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring]
  have hexp : (-Real.pi ^ 2 * (‖(2 * π)⁻¹ • ξ‖ : ℂ) ^ 2 / (1 / 4 : ℂ)) =
      -((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 two_pi_pos.le)]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    push_cast; field_simp [hpi]; ring
  convert hf using 1
  rw [hbase, hcpow, hexp]

/-- Explicit Gaussian formula for the diagonal Wigner function of the ground Hermite state
`hermitePiSchwartz d 0`: `W(Ψ_0, Ψ_0)(z) = π^{-d} exp(-‖z‖²)`. -/
theorem wignerSchwartz_hermitePiSchwartz_zero (z : EuclideanSpace ℝ (Fin (2 * d))) :
    wignerSchwartz (hermitePiSchwartz d 0) (hermitePiSchwartz d 0) z =
      ((Real.pi ^ d : ℝ) : ℂ)⁻¹ * Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  have hz : z = (phaseCoordCLE d).symm (phaseCoordCLE d z) :=
    ((phaseCoordCLE d).symm_apply_apply z).symm
  rcases hcoord : phaseCoordCLE d z with ⟨u, ξ⟩
  rw [hz, hcoord, wignerSchwartz_phaseCoordCLE_symm]
  have hfn : (fun v : Eucl ↦
      hermitePiSchwartz d 0 (u + (2 : ℝ)⁻¹ • v) *
        star (hermitePiSchwartz d 0 (u - (2 : ℝ)⁻¹ • v))) =
      fun v : Eucl ↦
        (((hermiteGroundNormConst d ^ 2 : ℝ) : ℂ)⁻¹ * Complex.exp (-((‖u‖ ^ 2 : ℝ) : ℂ))) *
          Complex.exp (-(1 / 4 : ℂ) * (‖v‖ : ℂ) ^ 2) := by
    funext v
    rw [hermitePiSchwartz_zero_apply_exp, hermitePiSchwartz_zero_apply_exp, star_mul,
      star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-((‖u - (2 : ℝ)⁻¹ • v‖ ^ 2 / 2 : ℝ) : ℂ)) =
        -((‖u - (2 : ℝ)⁻¹ • v‖ ^ 2 / 2 : ℝ) : ℂ) := by
      rw [map_neg, Complex.conj_ofReal]
    rw [hconj]
    have hpar := parallelogram_law_with_norm ℝ u ((2 : ℝ)⁻¹ • v)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hpar
    have hsq : ‖u + (2 : ℝ)⁻¹ • v‖ ^ 2 / 2 + ‖u - (2 : ℝ)⁻¹ • v‖ ^ 2 / 2 =
        ‖u‖ ^ 2 + (1 / 4) * ‖v‖ ^ 2 := by linarith
    calc ((hermiteGroundNormConst d : ℂ))⁻¹ *
            Complex.exp (-((‖u + (2 : ℝ)⁻¹ • v‖ ^ 2 / 2 : ℝ) : ℂ)) *
          (Complex.exp (-((‖u - (2 : ℝ)⁻¹ • v‖ ^ 2 / 2 : ℝ) : ℂ)) *
            ((hermiteGroundNormConst d : ℂ))⁻¹)
        = (((hermiteGroundNormConst d : ℂ))⁻¹ * ((hermiteGroundNormConst d : ℂ))⁻¹) *
            (Complex.exp (-((‖u + (2 : ℝ)⁻¹ • v‖ ^ 2 / 2 : ℝ) : ℂ)) *
              Complex.exp (-((‖u - (2 : ℝ)⁻¹ • v‖ ^ 2 / 2 : ℝ) : ℂ))) := by ring
      _ = (((hermiteGroundNormConst d ^ 2 : ℝ) : ℂ))⁻¹ *
            Complex.exp
              (-((‖u + (2 : ℝ)⁻¹ • v‖ ^ 2 / 2 + ‖u - (2 : ℝ)⁻¹ • v‖ ^ 2 / 2 : ℝ) : ℂ)) := by
          rw [← mul_inv, ← sq, Complex.ofReal_pow, ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = (((hermiteGroundNormConst d ^ 2 : ℝ) : ℂ)⁻¹ * Complex.exp (-((‖u‖ ^ 2 : ℝ) : ℂ))) *
            Complex.exp (-(1 / 4 : ℂ) * (‖v‖ : ℂ) ^ 2) := by
          rw [hsq, mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
  rw [hfn, fourier_const_mul, fourier_gaussian_quarter, hermiteGroundNormConst_sq]
  have h2 : (2 : ℂ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  have hsqrt : (((Real.sqrt Real.pi) ^ d : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero d (Real.sqrt_pos.2 Real.pi_pos).ne')
  have hnorm_z : ‖(phaseCoordCLE d).symm (u, ξ)‖ ^ 2 = ‖u‖ ^ 2 + ‖ξ‖ ^ 2 := by
    have h := norm_sq_phaseCoordCLE d ((phaseCoordCLE d).symm (u, ξ))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  rw [hnorm_z]
  calc ((2 * π) ^ d : ℂ)⁻¹ *
          ((((Real.sqrt Real.pi) ^ d : ℝ) : ℂ)⁻¹ * Complex.exp (-((‖u‖ ^ 2 : ℝ) : ℂ)) *
            (((2 ^ d * (Real.sqrt Real.pi) ^ d : ℝ) : ℂ) *
              Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ))))
      = (((2 * π) ^ d : ℂ)⁻¹ * (((Real.sqrt Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
          ((2 ^ d * (Real.sqrt Real.pi) ^ d : ℝ) : ℂ)) *
          (Complex.exp (-((‖u‖ ^ 2 : ℝ) : ℂ)) * Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by ring
    _ = ((Real.pi ^ d : ℝ) : ℂ)⁻¹ * Complex.exp (-((‖u‖ ^ 2 + ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        · push_cast; field_simp [h2, hsqrt]; rw [mul_pow]
        · congr 1; push_cast; ring

private lemma wignerSchwartz_weylOpCLE_delta_hermite_zero (δ : Eucl × Eucl)
    (z' : EuclideanSpace ℝ (Fin (2 * d))) :
    wignerSchwartz (weylOpCLE δ (hermitePiSchwartz d 0))
        (weylOpCLE (-δ) (hermitePiSchwartz d 0)) z' =
      ((Real.pi ^ d : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I * ((2 * PhaseSpace.sympForm δ (phaseCoordCLE d z') : ℝ) : ℂ)) *
        Complex.exp (-((‖z'‖ ^ 2 : ℝ) : ℂ)) := by
  have hz' : z' = (phaseCoordCLE d).symm (phaseCoordCLE d z') :=
    ((phaseCoordCLE d).symm_apply_apply z').symm
  rcases hcoord : phaseCoordCLE d z' with ⟨u, ξ⟩
  rw [hz', hcoord, wignerSchwartz_phaseCoordCLE_symm]
  have hfn : (fun v : Eucl ↦
      weylOpCLE δ (hermitePiSchwartz d 0) (u + (2 : ℝ)⁻¹ • v) *
        star (weylOpCLE (-δ) (hermitePiSchwartz d 0) (u - (2 : ℝ)⁻¹ • v))) =
      fun v : Eucl ↦
        (((hermiteGroundNormConst d ^ 2 : ℝ) : ℂ)⁻¹ *
          Complex.exp (-2 * Complex.I * (⟪u, δ.2⟫_ℝ : ℂ)) *
          Complex.exp (-((‖u‖ ^ 2 + ‖δ.1‖ ^ 2 : ℝ) : ℂ))) *
          Complex.exp (-(1 / 4 : ℂ) * (‖v‖ : ℂ) ^ 2 - (⟪δ.1, v⟫_ℝ : ℂ)) := by
    funext v
    rw [weylOpCLE_apply, weylOpFun_apply, weylOpCLE_apply, weylOpFun_apply,
      hermitePiSchwartz_zero_apply_exp, hermitePiSchwartz_zero_apply_exp]
    simp only [Prod.fst_neg, Prod.snd_neg, smul_eq_mul, star_mul, star_inv₀, Complex.star_def,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj1 (r : ℝ) : (starRingEnd ℂ) (-Complex.I * (r : ℂ)) = Complex.I * (r : ℂ) := by
      rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
    have hconj2 (r : ℝ) : (starRingEnd ℂ) (-((r : ℝ) : ℂ)) = -((r : ℝ) : ℂ) := by
      rw [map_neg, Complex.conj_ofReal]
    rw [hconj1, hconj2]
    have hpar := parallelogram_law_with_norm ℝ u (δ.1 + (2 : ℝ)⁻¹ • v)
    have hnorm_sum : ‖δ.1 + (2 : ℝ)⁻¹ • v‖ ^ 2 =
        ‖δ.1‖ ^ 2 + ⟪δ.1, v⟫_ℝ + (1 / 4) * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), real_inner_smul_right]
      ring
    have hu1 : u + (2 : ℝ)⁻¹ • v + δ.1 = u + (δ.1 + (2 : ℝ)⁻¹ • v) := by abel
    have hu2 : u - (2 : ℝ)⁻¹ • v + -δ.1 = u - (δ.1 + (2 : ℝ)⁻¹ • v) := by abel
    rw [hu1, hu2]
    have hsq : ‖u + (δ.1 + (2 : ℝ)⁻¹ • v)‖ ^ 2 / 2 + ‖u - (δ.1 + (2 : ℝ)⁻¹ • v)‖ ^ 2 / 2 =
        ‖u‖ ^ 2 + ‖δ.1‖ ^ 2 + ⟪δ.1, v⟫_ℝ + (1 / 4) * ‖v‖ ^ 2 := by linarith
    set C₀ := ((hermiteGroundNormConst d : ℂ))⁻¹
    set E₁ := Complex.exp (-Complex.I * ((⟪u + (2 : ℝ)⁻¹ • v, δ.2⟫_ℝ +
      (2 : ℝ)⁻¹ * ⟪δ.1, δ.2⟫_ℝ : ℝ) : ℂ))
    set E₂ := Complex.exp (Complex.I * ((⟪u - (2 : ℝ)⁻¹ • v, -δ.2⟫_ℝ +
      (2 : ℝ)⁻¹ * ⟪-δ.1, -δ.2⟫_ℝ : ℝ) : ℂ))
    set G₁ := Complex.exp (-((‖u + (δ.1 + (2 : ℝ)⁻¹ • v)‖ ^ 2 / 2 : ℝ) : ℂ))
    set G₂ := Complex.exp (-((‖u - (δ.1 + (2 : ℝ)⁻¹ • v)‖ ^ 2 / 2 : ℝ) : ℂ))
    calc (E₁ * (C₀ * G₁)) * ((G₂ * C₀) * E₂)
        = (C₀ * C₀) * (E₁ * E₂) * (G₁ * G₂) := by ring
      _ = (((hermiteGroundNormConst d ^ 2 : ℝ) : ℂ)⁻¹ *
            Complex.exp (-2 * Complex.I * (⟪u, δ.2⟫_ℝ : ℂ)) *
            Complex.exp (-((‖u‖ ^ 2 + ‖δ.1‖ ^ 2 : ℝ) : ℂ))) *
            Complex.exp (-(1 / 4 : ℂ) * (‖v‖ : ℂ) ^ 2 - (⟪δ.1, v⟫_ℝ : ℂ)) := by
          have hCC : C₀ * C₀ = ((hermiteGroundNormConst d ^ 2 : ℝ) : ℂ)⁻¹ := by
            dsimp only [C₀]; rw [← mul_inv, ← sq, Complex.ofReal_pow]
          have hEE : E₁ * E₂ = Complex.exp (-2 * Complex.I * (⟪u, δ.2⟫_ℝ : ℂ)) := by
            dsimp only [E₁, E₂]; rw [← Complex.exp_add]; congr 2
            simp only [inner_add_left, inner_sub_left, inner_neg_left, inner_neg_right,
              real_inner_smul_left]
            push_cast; ring
          have hGG : G₁ * G₂ =
              Complex.exp (-((‖u‖ ^ 2 + ‖δ.1‖ ^ 2 : ℝ) : ℂ)) *
                Complex.exp (-(1 / 4 : ℂ) * (‖v‖ : ℂ) ^ 2 - (⟪δ.1, v⟫_ℝ : ℂ)) := by
            dsimp only [G₁, G₂]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
            rw [← neg_add, ← Complex.ofReal_add, hsq]
            push_cast; ring
          rw [hCC, hEE, hGG]; ring
  rw [hfn, fourier_const_mul]
  have hshift : 𝓕 (fun v : Eucl ↦ Complex.exp (-(1 / 4 : ℂ) * (‖v‖ : ℂ) ^ 2 - (⟪δ.1, v⟫_ℝ : ℂ)))
      ((2 * π)⁻¹ • ξ) =
      Complex.exp (((‖δ.1‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (⟪δ.1, ξ⟫_ℝ : ℂ)) *
        𝓕 (fun v' : Eucl ↦ Complex.exp (-(1 / 4 : ℂ) * (‖v'‖ : ℂ) ^ 2)) ((2 * π)⁻¹ • ξ) := by
    simp only [Real.fourier_eq', smul_eq_mul]
    rw [← integral_const_mul]
    have htr := integral_add_right_eq_self (μ := (volume : Measure Eucl))
      (fun v' : Eucl ↦ Complex.exp (((‖δ.1‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (⟪δ.1, ξ⟫_ℝ : ℂ)) *
        (Complex.exp (((-2 * π * ⟪v', (2 * π)⁻¹ • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(1 / 4 : ℂ) * (‖v'‖ : ℂ) ^ 2)))
      ((2 : ℝ) • δ.1)
    refine (integral_congr_ae (.of_forall fun v ↦ ?_)).trans htr
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hnorm_sq : ((‖v + (2 : ℝ) • δ.1‖ : ℂ) ^ 2) =
        ((‖v‖ ^ 2 + 4 * ⟪δ.1, v⟫_ℝ + 4 * ‖δ.1‖ ^ 2 : ℝ) : ℂ) := by
      have hr : ‖v + (2 : ℝ) • δ.1‖ ^ 2 = ‖v‖ ^ 2 + 4 * ⟪δ.1, v⟫_ℝ + 4 * ‖δ.1‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
          real_inner_smul_right, real_inner_comm v δ.1]
        ring
      exact_mod_cast hr
    rw [hnorm_sq]
    have h2pi : (2 * π : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right]
    push_cast; field_simp [h2pi]; ring
  rw [hshift, fourier_gaussian_quarter, hermiteGroundNormConst_sq]
  have h2 : (2 : ℂ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  have hsqrt : (((Real.sqrt Real.pi) ^ d : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero d (Real.sqrt_pos.2 Real.pi_pos).ne')
  have hnorm_z' : ‖(phaseCoordCLE d).symm (u, ξ)‖ ^ 2 = ‖u‖ ^ 2 + ‖ξ‖ ^ 2 := by
    have h := norm_sq_phaseCoordCLE d ((phaseCoordCLE d).symm (u, ξ))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  rw [hnorm_z']
  set A := ((2 * π) ^ d : ℂ)⁻¹
  set B := (((Real.sqrt Real.pi) ^ d : ℝ) : ℂ)⁻¹
  set C := ((2 ^ d * (Real.sqrt Real.pi) ^ d : ℝ) : ℂ)
  calc A * ((B * Complex.exp (-2 * Complex.I * (⟪u, δ.2⟫_ℝ : ℂ)) *
            Complex.exp (-((‖u‖ ^ 2 + ‖δ.1‖ ^ 2 : ℝ) : ℂ))) *
          (Complex.exp (((‖δ.1‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (⟪δ.1, ξ⟫_ℝ : ℂ)) *
            (C * Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ)))))
      = (A * B * C) *
          (Complex.exp (-2 * Complex.I * (⟪u, δ.2⟫_ℝ : ℂ)) *
            Complex.exp (-((‖u‖ ^ 2 + ‖δ.1‖ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (((‖δ.1‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (⟪δ.1, ξ⟫_ℝ : ℂ)) *
            Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by ring
    _ = ((Real.pi ^ d : ℝ) : ℂ)⁻¹ *
          Complex.exp (Complex.I * ((2 * PhaseSpace.sympForm δ (u, ξ) : ℝ) : ℂ)) *
          Complex.exp (-((‖u‖ ^ 2 + ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
        have hABC : A * B * C = ((Real.pi ^ d : ℝ) : ℂ)⁻¹ := by
          dsimp only [A, B, C]; push_cast; field_simp [h2, hsqrt]; rw [mul_pow]
        rw [hABC, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        rw [mul_assoc (((Real.pi ^ d : ℝ) : ℂ)⁻¹), ← Complex.exp_add]
        congr 2; simp only [PhaseSpace.sympForm_apply]; push_cast; ring

/-- Exact formula for the cross-Wigner function
`wignerSchwartz (weylOpCLE w₁ Ψ_0) (weylOpCLE w₂ Ψ_0)` of two coherent states at phase-space
points `w₁, w₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem wignerSchwartz_weylOpCLE_hermitePiSchwartz_zero
    (w₁ w₂ : Eucl × Eucl) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    wignerSchwartz (weylOpCLE w₁ (hermitePiSchwartz d 0))
        (weylOpCLE w₂ (hermitePiSchwartz d 0)) z =
      ((Real.pi ^ d : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I * (((2 : ℝ)⁻¹ * PhaseSpace.sympForm w₁ w₂ +
          PhaseSpace.sympForm (w₁ - w₂) (phaseCoordCLE d z) : ℝ) : ℂ)) *
        Complex.exp (-((‖z + (2 : ℝ)⁻¹ • ((phaseCoordCLE d).symm (w₁ + w₂))‖ ^ 2 : ℝ) : ℂ)) := by
  let m : Eucl × Eucl := (2 : ℝ)⁻¹ • (w₁ + w₂)
  let δ : Eucl × Eucl := (2 : ℝ)⁻¹ • (w₁ - w₂)
  have hw₁ : m + δ = w₁ := by
    refine Prod.ext ?_ ?_ <;> dsimp only [m, δ, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub] <;> module
  have hw₂ : m - δ = w₂ := by
    refine Prod.ext ?_ ?_ <;> dsimp only [m, δ, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_add, Prod.snd_add] <;> module
  have h1 : weylOpCLE w₁ (hermitePiSchwartz d 0) =
      Complex.exp ((Complex.I / 2) * (PhaseSpace.sympForm m δ : ℂ)) •
        weylOpCLE m (weylOpCLE δ (hermitePiSchwartz d 0)) := by
    rw [weylOpCLE_apply_weylOpCLE, hw₁, smul_smul, ← Complex.exp_add]
    have h0 : (Complex.I / 2) * (PhaseSpace.sympForm m δ : ℂ) +
        -(Complex.I / 2) * (PhaseSpace.sympForm m δ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  have h2 : weylOpCLE w₂ (hermitePiSchwartz d 0) =
      Complex.exp (-(Complex.I / 2) * (PhaseSpace.sympForm m δ : ℂ)) •
        weylOpCLE m (weylOpCLE (-δ) (hermitePiSchwartz d 0)) := by
    rw [weylOpCLE_apply_weylOpCLE, ← sub_eq_add_neg, hw₂, PhaseSpace.sympForm_neg_right,
      smul_smul, ← Complex.exp_add]
    have h0 : -(Complex.I / 2) * (PhaseSpace.sympForm m δ : ℂ) +
        -(Complex.I / 2) * ((-PhaseSpace.sympForm m δ : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_smul]
  rw [h1, h2, wignerSchwartz_smul_left, wignerSchwartz_smul_right]
  have hcov : wignerSchwartz (weylOpCLE m (weylOpCLE δ (hermitePiSchwartz d 0)))
      (weylOpCLE m (weylOpCLE (-δ) (hermitePiSchwartz d 0))) =
      compSubConstCLM ℂ ((phaseCoordCLE d).symm (-m))
        (wignerSchwartz (weylOpCLE δ (hermitePiSchwartz d 0))
          (weylOpCLE (-δ) (hermitePiSchwartz d 0))) := by
    simpa only [neg_neg] using wignerSchwartz_weylOpCLE_neg (-m)
      (weylOpCLE δ (hermitePiSchwartz d 0)) (weylOpCLE (-δ) (hermitePiSchwartz d 0))
  rw [hcov, smul_apply, smul_apply, compSubConstCLM_apply, map_neg, sub_neg_eq_add,
    wignerSchwartz_weylOpCLE_delta_hermite_zero]
  have hcoord_shift : phaseCoordCLE d (z + (phaseCoordCLE d).symm m) =
      phaseCoordCLE d z + m := by
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
  have hshift_eq : z + (phaseCoordCLE d).symm m =
      z + (2 : ℝ)⁻¹ • ((phaseCoordCLE d).symm (w₁ + w₂)) := by
    dsimp only [m]; rw [map_smul]
  rw [hcoord_shift, hshift_eq]
  have hstar : star (Complex.exp (-(Complex.I / 2) * (PhaseSpace.sympForm m δ : ℂ))) =
      Complex.exp ((Complex.I / 2) * (PhaseSpace.sympForm m δ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_neg, map_div₀, Complex.conj_I, map_ofNat, Complex.conj_ofReal]
    congr 1; ring
  rw [hstar]
  simp only [smul_eq_mul]
  have hrearr (a b c d' : ℂ) : a * (a * (b * c * d')) = b * (a * a * c) * d' := by ring
  rw [hrearr, ← Complex.exp_add, ← Complex.exp_add]
  have hsymp_md : PhaseSpace.sympForm m δ = -(2 : ℝ)⁻¹ * PhaseSpace.sympForm w₁ w₂ := by
    dsimp only [m, δ]
    simp only [sub_eq_add_neg, PhaseSpace.sympForm_smul_left, PhaseSpace.sympForm_smul_right,
      PhaseSpace.sympForm_add_left, PhaseSpace.sympForm_add_right, PhaseSpace.sympForm_neg_right,
      PhaseSpace.sympForm_self]
    rw [PhaseSpace.sympForm_skew w₂ w₁]; ring
  have hsymp_δ : 2 * PhaseSpace.sympForm δ (phaseCoordCLE d z + m) =
      PhaseSpace.sympForm (w₁ - w₂) (phaseCoordCLE d z) + PhaseSpace.sympForm w₁ w₂ := by
    dsimp only [m, δ]
    simp only [sub_eq_add_neg, PhaseSpace.sympForm_smul_left, PhaseSpace.sympForm_add_right,
      PhaseSpace.sympForm_smul_right, PhaseSpace.sympForm_add_left, PhaseSpace.sympForm_neg_left,
      PhaseSpace.sympForm_self]
    rw [PhaseSpace.sympForm_skew w₂ w₁]; ring
  congr 2; congr 1
  rw [hsymp_md, hsymp_δ]; push_cast; ring

/-- Pointwise modulus of the cross-Wigner function of two coherent states:
`‖wignerSchwartz (weylOpCLE w₁ Ψ_0) (weylOpCLE w₂ Ψ_0) z‖ = π^{-d} exp(-‖z + 2⁻¹(w₁ + w₂)‖²)`. -/
theorem norm_wignerSchwartz_weylOpCLE_hermitePiSchwartz_zero
    (w₁ w₂ : Eucl × Eucl) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    ‖wignerSchwartz (weylOpCLE w₁ (hermitePiSchwartz d 0))
        (weylOpCLE w₂ (hermitePiSchwartz d 0)) z‖ =
      (Real.pi ^ d)⁻¹ *
        Real.exp (-‖z + (2 : ℝ)⁻¹ • ((phaseCoordCLE d).symm (w₁ + w₂))‖ ^ 2) := by
  rw [wignerSchwartz_weylOpCLE_hermitePiSchwartz_zero, norm_mul, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg Real.pi_pos.le d),
    Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]

end CoherentWigner

end SchwartzMap

/-! ### 4. Smooth bounded-derivative embedding `C^{N+1}_b(ℝ^N, X) ⊆ M_{∞,1}(ℝ^N; X)` -/

namespace TemperedDistribution

section SmoothBoundedEmbedding

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
local notation "EuclN" => EuclideanSpace ℝ (Fin N)

private def stftPairingIntegral (ψ : 𝓢(EuclN, ℂ)) (g : EuclN → X) (z ζ : EuclN) : X :=
  ∫ w : EuclN,
    (Complex.exp (-2 * π * Complex.I * (⟪ζ, w⟫_ℝ : ℂ)) * star (ψ (w - z))) • g w

omit [NormedSpace ℂ X] in
private lemma hasPolyBound_of_bound {g : EuclN → X} {B : ℝ} (hB : ∀ w, ‖g w‖ ≤ B) :
    HasPolyBound g :=
  HasPolyBound.of_bound hB

private lemma integrable_stft_integrand (ψ : 𝓢(EuclN, ℂ)) {g : EuclN → X}
    (hg_cont : Continuous g) {B : ℝ} (hB : ∀ w, ‖g w‖ ≤ B) (z ζ : EuclN) :
    Integrable (fun w : EuclN ↦
      (Complex.exp (-2 * π * Complex.I * (⟪ζ, w⟫_ℝ : ℂ)) * star (ψ (w - z))) • g w) volume := by
  have hsch : Integrable (fun w : EuclN ↦
      (SchwartzMap.stftWindow ψ z ζ w) • g w) volume :=
    (hasPolyBound_of_bound hB).integrable_smul hg_cont (SchwartzMap.stftWindow ψ z ζ) volume
  refine hsch.congr (.of_forall fun w ↦ ?_)
  dsimp only
  rw [SchwartzMap.stftWindow_apply]

private lemma stftPairingIntegral_ibp (ψ : 𝓢(EuclN, ℂ)) {g : EuclN → X}
    (hg1 : ContDiff ℝ 1 g) {B : ℝ} (hB0 : ∀ w, ‖g w‖ ≤ B)
    (hB1 : ∀ w, ‖iteratedFDeriv ℝ 1 g w‖ ≤ B) (z ζ : EuclN) (j : Fin N) :
    (2 * π * Complex.I * (ζ j : ℂ)) • stftPairingIntegral ψ g z ζ =
      stftPairingIntegral (∂_{EuclideanSpace.single j (1 : ℝ)} ψ) g z ζ +
        stftPairingIntegral ψ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j (1 : ℝ))) z ζ := by
  let ej : EuclN := EuclideanSpace.single j (1 : ℝ)
  let c_ζ : ℂ := -2 * π * Complex.I * (ζ j : ℂ)
  let E : EuclN → ℂ := fun w ↦ Complex.exp (-2 * π * Complex.I * (⟪ζ, w⟫_ℝ : ℂ))
  let H : EuclN → X := fun w ↦ star (ψ (w - z)) • g w
  let H' : EuclN → X := fun w ↦
    star ((∂_{ej} ψ) (w - z)) • g w + star (ψ (w - z)) • (fderiv ℝ g w ej)
  have hE_fd (w : EuclN) :
      HasFDerivAt E
        (E w • ((-2 * π * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ζ)))) w := by
    have hinner : HasFDerivAt (fun u : EuclN ↦ -2 * π * Complex.I * (⟪ζ, u⟫_ℝ : ℂ))
        ((-2 * π * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ζ))) w :=
      ((Complex.ofRealCLM.hasFDerivAt.comp w (innerSL ℝ ζ).hasFDerivAt).const_mul
        (-2 * π * Complex.I)).congr_fderiv (by ext u; simp)
    exact (Complex.hasDerivAt_exp _).comp_hasFDerivAt w hinner
  have hE_fderiv (w : EuclN) : fderiv ℝ E w ej = c_ζ * E w := by
    rw [(hE_fd w).fderiv]
    simp only [c_ζ, E, ej, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply ℝ, EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul]
    ring
  have hH_fd (w : EuclN) :
      HasFDerivAt H
        (star (ψ (w - z)) • fderiv ℝ g w +
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (⇑ψ) (w - z))).smulRight (g w)) w := by
    have haff : HasFDerivAt (fun u : EuclN ↦ u - z) (ContinuousLinearMap.id ℝ EuclN) w :=
      (hasFDerivAt_id w).sub_const z
    have hψ_fd : HasFDerivAt (fun u : EuclN ↦ star (ψ (u - z)))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (⇑ψ) (w - z))) w := by
      have h1 : HasFDerivAt (fun u : EuclN ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (ψ (u - z)))
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
            ((fderiv ℝ (⇑ψ) (w - z)).comp (ContinuousLinearMap.id ℝ EuclN))) w :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp w
          ((ψ.differentiableAt (x := w - z)).hasFDerivAt.comp w haff)
      simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def,
        ContinuousLinearMap.comp_id] using h1
    have hg_fd : HasFDerivAt g (fderiv ℝ g w) w :=
      (hg1.differentiable one_ne_zero w).hasFDerivAt
    exact hψ_fd.smul hg_fd
  have hH_fderiv (w : EuclN) : fderiv ℝ H w ej = H' w := by
    rw [(hH_fd w).fderiv]
    simp only [H', add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ← Complex.star_def, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [add_comm]
  have hB_gj : ∀ w, ‖fderiv ℝ g w ej‖ ≤ B := fun w ↦ by
    calc ‖fderiv ℝ g w ej‖ ≤ ‖fderiv ℝ g w‖ * ‖ej‖ := (fderiv ℝ g w).le_opNorm ej
      _ = ‖iteratedFDeriv ℝ 1 g w‖ * 1 := by
          rw [norm_iteratedFDeriv_one]; simp [ej]
      _ ≤ B := by rw [mul_one]; exact hB1 w
  have hint_EH' : Integrable (fun w : EuclN ↦ E w • H' w) volume := by
    have h1 := integrable_stft_integrand (∂_{ej} ψ) (hg1.continuous) hB0 z ζ
    have h2 := integrable_stft_integrand ψ
      ((hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const) hB_gj z ζ
    refine (h1.add h2).congr (.of_forall fun w ↦ ?_)
    dsimp only [E, H', Pi.add_apply]; rw [smul_add, ← mul_smul, ← mul_smul]
  have hint_E'H : Integrable (fun w : EuclN ↦ (c_ζ * E w) • H w) volume := by
    have h0 := integrable_stft_integrand ψ (hg1.continuous) hB0 z ζ
    refine (h0.smul c_ζ).congr (.of_forall fun w ↦ ?_)
    dsimp only [E, H, Pi.smul_apply]
    rw [smul_smul, smul_smul]
    congr 1; simp only [mul_assoc]
  have hint_EH : Integrable (fun w : EuclN ↦ E w • H w) volume := by
    have h0 := integrable_stft_integrand ψ (hg1.continuous) hB0 z ζ
    refine h0.congr (.of_forall fun w ↦ ?_)
    dsimp only [E, H]; rw [mul_smul]
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := E) (g := H) (v := ej)
    (hint_E'H.congr (.of_forall fun w ↦ by dsimp only; rw [hE_fderiv]))
    (hint_EH'.congr (.of_forall fun w ↦ by dsimp only; rw [hH_fderiv]))
    hint_EH
    (fun w _ ↦ (hE_fd w).differentiableAt)
    (fun w _ ↦ (hH_fd w).differentiableAt)
  simp_rw [hE_fderiv, hH_fderiv] at hibp
  have hlhs : ∫ w : EuclN, E w • H' w =
      stftPairingIntegral (∂_{ej} ψ) g z ζ +
        stftPairingIntegral ψ (fun w ↦ fderiv ℝ g w ej) z ζ := by
    have h1 := integrable_stft_integrand (∂_{ej} ψ) (hg1.continuous) hB0 z ζ
    have h2 := integrable_stft_integrand ψ
      ((hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const) hB_gj z ζ
    dsimp only [stftPairingIntegral]
    rw [← integral_add h1 h2]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [E, H']; rw [smul_add, ← mul_smul, ← mul_smul]
  have hrhs : -∫ w : EuclN, (c_ζ * E w) • H w =
      (2 * π * Complex.I * (ζ j : ℂ)) • stftPairingIntegral ψ g z ζ := by
    have heq : (fun w : EuclN ↦ (c_ζ * E w) • H w) =
        fun w ↦ c_ζ • ((E w * star (ψ (w - z))) • g w) := by
      funext w; dsimp only [E, H]
      rw [← mul_smul (c_ζ * E w), mul_assoc, mul_smul c_ζ]
    rw [heq, integral_smul, ← neg_smul]
    congr 1; dsimp only [c_ζ]; ring
  rw [← hlhs, hibp, hrhs]

private lemma exists_seminorm_stftPairingIntegral_le (m : ℕ) {B : ℝ} (hB_nonneg : 0 ≤ B) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (ψ : 𝓢(EuclN, ℂ)) {g : EuclN → X},
        ContDiff ℝ m g → (∀ k ≤ m, ∀ w, ‖iteratedFDeriv ℝ k g w‖ ≤ B) →
        ∀ (z ζ : EuclN),
          ‖ζ‖ ^ m * ‖stftPairingIntegral ψ g z ζ‖ ≤
            C * (s.sup (schwartzSeminormFamily ℂ EuclN ℂ)) ψ := by
  induction m with
  | zero =>
    set P := (volume : Measure EuclN).integrablePower
    let I₀ : ℝ := ∫ u : EuclN, (1 + ‖u‖) ^ (-(P : ℝ))
    have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
    refine ⟨Finset.Iic (P, 0), B * (2 ^ P * I₀), by positivity, fun ψ {g} hg hBd z ζ ↦ ?_⟩
    set S := (Finset.Iic (P, 0)).sup (schwartzSeminormFamily ℂ EuclN ℂ) ψ
    have hpt (w : EuclN) :
        ‖(Complex.exp (-2 * π * Complex.I * (⟪ζ, w⟫_ℝ : ℂ)) * star (ψ (w - z))) • g w‖ ≤
          B * ‖ψ (w - z)‖ := by
      rw [norm_smul, norm_mul, norm_cexp_neg_two_pi_I_mul, one_mul, norm_star, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [norm_iteratedFDeriv_zero] using hBd 0 le_rfl w)
        (norm_nonneg (ψ (w - z)))
    have hint_g := integrable_stft_integrand ψ hg.continuous
      (fun w ↦ by simpa only [norm_iteratedFDeriv_zero] using hBd 0 le_rfl w) z ζ
    have hint_ψ : Integrable (fun u : EuclN ↦ ‖ψ u‖) volume := ψ.integrable.norm
    have hint_shift : Integrable (fun w : EuclN ↦ B * ‖ψ (w - z)‖) volume :=
      (hint_ψ.comp_sub_right z).const_mul B
    have hint_eq : ∫ w : EuclN, B * ‖ψ (w - z)‖ = B * ∫ u : EuclN, ‖ψ u‖ := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ ‖ψ u‖) z]
    have hψ_int : ∫ u : EuclN, ‖ψ u‖ ≤ (2 ^ P * I₀) * S := by
      have hdom : ∀ u : EuclN, ‖ψ u‖ ≤ (2 ^ P * S) * (1 + ‖u‖) ^ (-(P : ℝ)) := fun u ↦ by
        have h1u : 0 < 1 + ‖u‖ := by positivity
        have hsup := ψ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (P, 0)) le_rfl le_rfl u
        rw [norm_iteratedFDeriv_zero] at hsup
        calc ‖ψ u‖ = (1 + ‖u‖) ^ (-(P : ℝ)) * ((1 + ‖u‖) ^ P * ‖ψ u‖) := by
              rw [Real.rpow_neg h1u.le, Real.rpow_natCast]; field_simp
          _ ≤ (1 + ‖u‖) ^ (-(P : ℝ)) * (2 ^ P * S) :=
              mul_le_mul_of_nonneg_left hsup (by positivity)
          _ = (2 ^ P * S) * (1 + ‖u‖) ^ (-(P : ℝ)) := mul_comm _ _
      calc ∫ u : EuclN, ‖ψ u‖
          ≤ ∫ u : EuclN, (2 ^ P * S) * (1 + ‖u‖) ^ (-(P : ℝ)) :=
            integral_mono hint_ψ ((Measure.integrable_pow_neg_integrablePower _).const_mul _) hdom
        _ = (2 ^ P * I₀) * S := by rw [integral_const_mul]; dsimp only [I₀]; ring
    simp only [pow_zero, one_mul]
    calc ‖stftPairingIntegral ψ g z ζ‖
        ≤ ∫ w : EuclN, ‖(Complex.exp (-2 * π * Complex.I * (⟪ζ, w⟫_ℝ : ℂ)) *
            star (ψ (w - z))) • g w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w : EuclN, B * ‖ψ (w - z)‖ := integral_mono hint_g.norm hint_shift hpt
      _ = B * ∫ u : EuclN, ‖ψ u‖ := hint_eq
      _ ≤ B * ((2 ^ P * I₀) * S) := mul_le_mul_of_nonneg_left hψ_int hB_nonneg
      _ = (B * (2 ^ P * I₀)) * S := by ring
  | succ m ih =>
    obtain ⟨s₀, C₀, hC₀, hih⟩ := ih
    let p₀ : Seminorm ℂ 𝓢(EuclN, ℂ) := s₀.sup (schwartzSeminormFamily ℂ EuclN ℂ)
    have hp₀ : Continuous p₀ := (schwartz_withSeminorms ℂ EuclN ℂ).continuous_finsetSup_seminorm s₀
    have hstep (j : Fin N) :
        ∃ (sj : Finset (ℕ × ℕ)) (Dj : ℝ), 0 ≤ Dj ∧
          ∀ ψ : 𝓢(EuclN, ℂ), p₀ (∂_{EuclideanSpace.single j (1 : ℝ)} ψ) ≤
            Dj * (sj.sup (schwartzSeminormFamily ℂ EuclN ℂ)) ψ := by
      let L := LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclN, ℂ) (EuclideanSpace.single j (1 : ℝ))
      obtain ⟨sj, Dj, -, hDj⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ EuclN ℂ)
        (p₀.comp L.toLinearMap) (hp₀.comp L.continuous)
      exact ⟨sj, Dj, Dj.2, hDj⟩
    choose sj Dj hDj_nonneg hDj using hstep
    let s : Finset (ℕ × ℕ) := s₀ ∪ Finset.univ.biUnion sj
    let D_max : ℝ := ∑ j : Fin N, Dj j
    have hD_nonneg : 0 ≤ D_max := Finset.sum_nonneg fun j _ ↦ hDj_nonneg j
    refine ⟨s, C₀ * (D_max + (N : ℝ)), by positivity, fun ψ {g} hg hBd z ζ ↦ ?_⟩
    set S := (s.sup (schwartzSeminormFamily ℂ EuclN ℂ)) ψ
    have hp₀_le : p₀ ψ ≤ S :=
      Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun q hq ↦ by
        simpa only [SchwartzMap.schwartzSeminormFamily_apply] using
          (Finset.le_sup (f := schwartzSeminormFamily ℂ EuclN ℂ)
            (Finset.mem_union_left _ hq)) ψ
    have hζ_le : ‖ζ‖ ≤ ∑ j : Fin N, |ζ j| := by
      have hrepr : ζ = ∑ j : Fin N, ζ j • EuclideanSpace.single j (1 : ℝ) := by
        simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr ζ).symm
      calc ‖ζ‖ = ‖∑ j : Fin N, ζ j • EuclideanSpace.single j (1 : ℝ)‖ := by rw [← hrepr]
        _ ≤ ∑ j : Fin N, ‖ζ j • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, |ζ j| := by simp [norm_smul, Real.norm_eq_abs]
    have hterm (j : Fin N) :
        ‖ζ‖ ^ m * (|ζ j| * ‖stftPairingIntegral ψ g z ζ‖) ≤ C₀ * (Dj j + 1) * S := by
      let ej := EuclideanSpace.single j (1 : ℝ)
      let gj : EuclN → X := fun w ↦ fderiv ℝ g w ej
      have hfd_cd : ContDiff ℝ m (fderiv ℝ g) := hg.fderiv_right (by exact_mod_cast le_rfl)
      have hgj_cd : ContDiff ℝ m gj := hfd_cd.clm_apply contDiff_const
      have hgj_bd : ∀ k ≤ m, ∀ w, ‖iteratedFDeriv ℝ k gj w‖ ≤ B := fun k hk w ↦ by
        let ev : (EuclN →L[ℝ] X) →L[ℝ] X :=
          (ContinuousLinearMap.id ℝ (EuclN →L[ℝ] X)).flip ej
        have hev_norm : ‖ev‖ ≤ 1 := by
          refine ev.opNorm_le_bound zero_le_one fun A ↦ ?_
          rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, one_mul]
          exact (A.le_opNorm ej).trans_eq (by simp [ej])
        have hcomp : gj = ev ∘ fderiv ℝ g := rfl
        rw [hcomp, ev.iteratedFDeriv_comp_left hfd_cd.contDiffAt (by exact_mod_cast hk)]
        calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ g) w)‖
            ≤ ‖ev‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ g) w‖ :=
              ev.norm_compContinuousMultilinearMap_le _
          _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) g w‖ := by
              rw [norm_iteratedFDeriv_fderiv]
              exact mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
          _ ≤ B := by rw [one_mul]; exact hBd (k + 1) (Nat.succ_le_succ hk) w
      have hibp := stftPairingIntegral_ibp ψ (hg.of_le (by exact_mod_cast Nat.le_add_left 1 m))
        (fun w ↦ by simpa only [norm_iteratedFDeriv_zero] using hBd 0 (Nat.zero_le _) w)
        (fun w ↦ hBd 1 (Nat.succ_le_succ (Nat.zero_le _)) w) z ζ j
      have h2pi_ge : (1 : ℝ) ≤ 2 * π := by nlinarith [two_le_pi]
      have hnorm_mul : |ζ j| * ‖stftPairingIntegral ψ g z ζ‖ ≤
          ‖stftPairingIntegral (∂_{ej} ψ) g z ζ‖ + ‖stftPairingIntegral ψ gj z ζ‖ := by
        calc |ζ j| * ‖stftPairingIntegral ψ g z ζ‖
            ≤ (2 * π * |ζ j|) * ‖stftPairingIntegral ψ g z ζ‖ :=
              mul_le_mul_of_nonneg_right
                (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h2pi_ge (abs_nonneg _))
                (norm_nonneg _)
          _ = ‖(2 * π * Complex.I * (ζ j : ℂ)) • stftPairingIntegral ψ g z ζ‖ := by
              rw [norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
                Complex.norm_real, Real.norm_of_nonneg pi_pos.le, Complex.norm_I,
                Complex.norm_real, Real.norm_eq_abs, mul_one]
          _ = ‖stftPairingIntegral (∂_{ej} ψ) g z ζ + stftPairingIntegral ψ gj z ζ‖ := by
              rw [hibp]
          _ ≤ ‖stftPairingIntegral (∂_{ej} ψ) g z ζ‖ + ‖stftPairingIntegral ψ gj z ζ‖ :=
              norm_add_le _ _
      have hsj_le : (sj j).sup (schwartzSeminormFamily ℂ EuclN ℂ) ψ ≤ S :=
        Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun q hq ↦ by
          simpa only [SchwartzMap.schwartzSeminormFamily_apply] using
            (Finset.le_sup (f := schwartzSeminormFamily ℂ EuclN ℂ)
              (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hq⟩))) ψ
      have hb1 : ‖ζ‖ ^ m * ‖stftPairingIntegral (∂_{ej} ψ) g z ζ‖ ≤ C₀ * (Dj j * S) :=
        (hih (∂_{ej} ψ) (hg.of_le (by exact_mod_cast Nat.le_add_right m 1))
          (fun k hk w ↦ hBd k (hk.trans (Nat.le_add_right m 1)) w) z ζ).trans
          (mul_le_mul_of_nonneg_left ((hDj j ψ).trans
            (mul_le_mul_of_nonneg_left hsj_le (hDj_nonneg j))) hC₀)
      have hb2 : ‖ζ‖ ^ m * ‖stftPairingIntegral ψ gj z ζ‖ ≤ C₀ * S :=
        (hih ψ hgj_cd hgj_bd z ζ).trans (mul_le_mul_of_nonneg_left hp₀_le hC₀)
      calc ‖ζ‖ ^ m * (|ζ j| * ‖stftPairingIntegral ψ g z ζ‖)
          ≤ ‖ζ‖ ^ m * (‖stftPairingIntegral (∂_{ej} ψ) g z ζ‖ +
              ‖stftPairingIntegral ψ gj z ζ‖) :=
            mul_le_mul_of_nonneg_left hnorm_mul (by positivity)
        _ = ‖ζ‖ ^ m * ‖stftPairingIntegral (∂_{ej} ψ) g z ζ‖ +
              ‖ζ‖ ^ m * ‖stftPairingIntegral ψ gj z ζ‖ := mul_add _ _ _
        _ ≤ C₀ * (Dj j * S) + C₀ * S := add_le_add hb1 hb2
        _ = C₀ * (Dj j + 1) * S := by ring
    calc ‖ζ‖ ^ (m + 1) * ‖stftPairingIntegral ψ g z ζ‖
        = ‖ζ‖ ^ m * (‖ζ‖ * ‖stftPairingIntegral ψ g z ζ‖) := by rw [pow_succ]; ring
      _ ≤ ‖ζ‖ ^ m * ((∑ j : Fin N, |ζ j|) * ‖stftPairingIntegral ψ g z ζ‖) := by gcongr
      _ = ∑ j : Fin N, ‖ζ‖ ^ m * (|ζ j| * ‖stftPairingIntegral ψ g z ζ‖) := by
          rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ ∑ j : Fin N, C₀ * (Dj j + 1) * S := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = C₀ * (D_max + (N : ℝ)) * S := by
          simp_rw [mul_add, mul_one, add_mul, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          dsimp only [D_max]; ring

/-- Smooth functions on `ℝ^N` with uniformly bounded derivatives up to order `N + 1` belong to
the Sjöstrand modulation space `M_{∞,1}(ℝ^N; X)` for every Schwartz window `Φ`. -/
theorem inModulationSpaceInfOne_of_contDiff_bounded (Φ : 𝓢(EuclN, ℂ)) {g : EuclN → X}
    (hg_cd : ContDiff ℝ (N + 1) g)
    (hg_bd : ∀ k ≤ N + 1, ∃ B : ℝ, ∀ w : EuclN, ‖iteratedFDeriv ℝ k g w‖ ≤ B) :
    InModulationSpaceInfOne Φ
      (ofPolyBound g hg_cd.continuous
        (let ⟨B, hB⟩ := hg_bd 0 (Nat.zero_le _)
         HasPolyBound.of_bound (C := B) fun w ↦ by
           simpa only [norm_iteratedFDeriv_zero] using hB w)) := by
  let M := N + 1
  choose Bk hBk using fun k : Fin (M + 1) ↦ hg_bd k (Nat.lt_succ_iff.mp k.2)
  let B : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty Bk)
  have hB_nonneg : 0 ≤ B := le_max_left _ _
  have hB : ∀ k ≤ M, ∀ w : EuclN, ‖iteratedFDeriv ℝ k g w‖ ≤ B := fun k hk w ↦ by
    have hk' : k < M + 1 := Nat.lt_succ_of_le hk
    exact (hBk ⟨k, hk'⟩ w).trans
      ((Finset.le_sup' Bk (Finset.mem_univ (⟨k, hk'⟩ : Fin (M + 1)))).trans (le_max_right _ _))
  obtain ⟨s₀, C₀, hC₀, hb0⟩ := exists_seminorm_stftPairingIntegral_le (N := N) (X := X) 0 hB_nonneg
  obtain ⟨sM, CM, hCM, hbM⟩ := exists_seminorm_stftPairingIntegral_le (N := N) (X := X) M hB_nonneg
  let K : ℝ := 2 ^ M * (C₀ * (s₀.sup (schwartzSeminormFamily ℂ EuclN ℂ)) Φ +
    CM * (sM.sup (schwartzSeminormFamily ℂ EuclN ℂ)) Φ)
  have hK_nonneg : 0 ≤ K := by positivity
  let f := ofPolyBound g hg_cd.continuous
    (let ⟨B₀, hB₀⟩ := hg_bd 0 (Nat.zero_le _)
     HasPolyBound.of_bound (C := B₀) fun w ↦ by
       simpa only [norm_iteratedFDeriv_zero] using hB₀ w)
  have hpt (z ζ : EuclN) : ‖stft Φ f z ζ‖ ≤ K * (1 + ‖ζ‖) ^ (-(M : ℝ)) := by
    have h1ζ : 0 < 1 + ‖ζ‖ := by positivity
    have hpow_le : (1 + ‖ζ‖) ^ M ≤ 2 ^ M * (1 + ‖ζ‖ ^ M) := by
      have hm : 1 + ‖ζ‖ ≤ 2 * max 1 ‖ζ‖ := by
        rcases le_total 1 ‖ζ‖ with h | h <;>
          [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
      calc (1 + ‖ζ‖) ^ M ≤ (2 * max 1 ‖ζ‖) ^ M := by gcongr
        _ = 2 ^ M * (max 1 ‖ζ‖) ^ M := mul_pow _ _ _
        _ ≤ 2 ^ M * (1 + ‖ζ‖ ^ M) := by
            gcongr
            rcases le_total 1 ‖ζ‖ with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg ζ) M]
    have hstft_eq : stft Φ f z ζ = stftPairingIntegral Φ g z ζ := stft_ofPolyBound Φ _ _ z ζ
    rw [hstft_eq]
    have h0' := hb0 Φ (hg_cd.of_le (by simp)) (fun k hk w ↦ hB k (hk.trans (Nat.zero_le M)) w) z ζ
    rw [pow_zero, one_mul] at h0'
    have hM' := hbM Φ hg_cd hB z ζ
    have hprod : (1 + ‖ζ‖) ^ M * ‖stftPairingIntegral Φ g z ζ‖ ≤ K := by
      calc (1 + ‖ζ‖) ^ M * ‖stftPairingIntegral Φ g z ζ‖
          ≤ (2 ^ M * (1 + ‖ζ‖ ^ M)) * ‖stftPairingIntegral Φ g z ζ‖ := by gcongr
        _ = 2 ^ M * (‖stftPairingIntegral Φ g z ζ‖ + ‖ζ‖ ^ M * ‖stftPairingIntegral Φ g z ζ‖) := by
            ring
        _ ≤ 2 ^ M * (C₀ * (s₀.sup (schwartzSeminormFamily ℂ EuclN ℂ)) Φ +
              CM * (sM.sup (schwartzSeminormFamily ℂ EuclN ℂ)) Φ) := by
            gcongr
        _ = K := rfl
    calc ‖stftPairingIntegral Φ g z ζ‖
        = (1 + ‖ζ‖) ^ (-(M : ℝ)) * ((1 + ‖ζ‖) ^ M * ‖stftPairingIntegral Φ g z ζ‖) := by
          rw [Real.rpow_neg h1ζ.le, Real.rpow_natCast]; field_simp
      _ ≤ (1 + ‖ζ‖) ^ (-(M : ℝ)) * K := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = K * (1 + ‖ζ‖) ^ (-(M : ℝ)) := mul_comm _ _
  have hbdd : ∀ ζ : EuclN, BddAbove (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖) := fun ζ ↦
    ⟨K * (1 + ‖ζ‖) ^ (-(M : ℝ)), forall_mem_range.2 fun z ↦ hpt z ζ⟩
  refine ⟨hbdd, ?_⟩
  have hint_weight : Integrable (fun ζ : EuclN ↦ (1 + ‖ζ‖) ^ (-(M : ℝ))) volume := by
    have hdim : (finrank ℝ EuclN : ℝ) < (M : ℝ) := by simp [M]
    exact integrable_one_add_norm hdim
  refine (hint_weight.const_mul K).mono' (aestronglyMeasurable_sSup_norm_stft Φ f hbdd)
    (.of_forall fun ζ ↦ ?_)
  have hnonneg : 0 ≤ sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖) :=
    (norm_nonneg _).trans (le_csSup (hbdd ζ) ⟨0, rfl⟩)
  rw [Real.norm_of_nonneg hnonneg]
  exact csSup_le (Set.range_nonempty _) (forall_mem_range.2 fun z ↦ hpt z ζ)

end SmoothBoundedEmbedding

/-! ### 5. Non-vacuity witnesses -/

section NonVacuity

variable {N : ℕ}
local notation "EuclN" => EuclideanSpace ℝ (Fin N)

private lemma contDiff_gaussian_one :
    ContDiff ℝ (N + 1)
      (⇑(SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num) : 𝓢(EuclN, ℂ))) :=
  ((SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)).smooth ⊤).of_le
    (mod_cast le_top)

private lemma exists_bound_iteratedFDeriv_gaussian_one (k : ℕ) :
    ∃ B : ℝ, ∀ w : EuclN,
      ‖iteratedFDeriv ℝ k
        (⇑(SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num) : 𝓢(EuclN, ℂ))) w‖ ≤
        B := by
  obtain ⟨B, _, hB⟩ :=
    (SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)).decay 0 k
  exact ⟨B, fun w ↦ by simpa only [pow_zero, one_mul] using hB w⟩

/-- Non-vacuity witness: the standard Gaussian `x ↦ exp(-‖x‖²)` on `EuclideanSpace ℝ (Fin N)`
belongs to `M_{∞,1}(ℝ^N; ℂ)` for every Schwartz window `Φ`. -/
theorem inModulationSpaceInfOne_gaussian (Φ : 𝓢(EuclN, ℂ)) :
    InModulationSpaceInfOne Φ
      ((SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num) : 𝓢(EuclN, ℂ)) :
        𝓢'(EuclN, ℂ)) := by
  let g₀ := SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)
  have hmem := inModulationSpaceInfOne_of_contDiff_bounded (N := N) (X := ℂ) Φ
    (contDiff_gaussian_one (N := N))
    (fun k _ ↦ exists_bound_iteratedFDeriv_gaussian_one (N := N) k)
  have heq : (g₀ : 𝓢'(EuclN, ℂ)) =
      ofPolyBound (⇑g₀) (contDiff_gaussian_one (N := N)).continuous
        (let ⟨B, hB⟩ := exists_bound_iteratedFDeriv_gaussian_one (N := N) 0
         HasPolyBound.of_bound (C := B) fun w ↦ by
           simpa only [norm_iteratedFDeriv_zero] using hB w) := by
    ext ψ; simp
  rwa [heq]

private lemma integral_norm_sq_gaussian_one_pos :
    0 < ∫ w : EuclN,
      ‖(SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num) : 𝓢(EuclN, ℂ)) w‖ ^ 2 := by
  let g₀ := SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)
  let h : EuclN → ℝ := fun w ↦ ‖g₀ w‖ ^ 2
  have hcont : Continuous h := g₀.continuous.norm.pow 2
  have hnonneg : ∀ w : EuclN, 0 ≤ h w := fun w ↦ sq_nonneg _
  have hint : Integrable h volume := by
    have hprod : Integrable (fun w : EuclN ↦ g₀ w * star (g₀ w)) volume :=
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) g₀
        (SchwartzMap.conjCLE EuclN g₀)).integrable
    refine hprod.norm.congr (.of_forall fun w ↦ ?_)
    simp [h, sq]
  have hge : 0 ≤ ∫ w : EuclN, h w := integral_nonneg hnonneg
  refine lt_of_le_of_ne hge (fun hzero ↦ ?_)
  have h0 := congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hnonneg hint).mp hzero.symm)) 0
  simp [h, g₀] at h0

/-- Non-vacuity witness: the tempered distribution of `SchwartzMap.gaussian 1` is nonzero. -/
theorem gaussian_toTemperedDistribution_ne_zero :
    ((SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num) : 𝓢(EuclN, ℂ)) :
      𝓢'(EuclN, ℂ)) ≠ 0 := by
  intro h0
  let g₀ := SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)
  have heval := DFunLike.congr_fun h0 (SchwartzMap.conjCLE EuclN g₀)
  rw [SchwartzMap.coe_apply, zero_apply] at heval
  have hfn : (fun w : EuclN ↦ (SchwartzMap.conjCLE EuclN g₀) w • g₀ w) =
      fun w ↦ ((‖g₀ w‖ ^ 2 : ℝ) : ℂ) := by
    funext w; simp [SchwartzMap.conjCLE_apply, Complex.conj_mul']
  rw [hfn, integral_complex_ofReal, Complex.ofReal_eq_zero] at heval
  exact (integral_norm_sq_gaussian_one_pos (N := N)).ne' heval

private lemma modulationInfOneNorm_pos_of_stft_zero_ne_zero
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, Y)) (hmem : InModulationSpaceInfOne Φ f)
    (h0 : stft Φ f 0 0 ≠ 0) :
    0 < modulationInfOneNorm Φ f := by
  let φ : EuclN → ℝ := fun ζ ↦ ‖stft Φ f 0 ζ‖
  have hφ_cont : Continuous φ :=
    ((continuous_stft Φ f).comp (continuous_const.prodMk continuous_id)).norm
  have hφ_nonneg : ∀ ζ : EuclN, 0 ≤ φ ζ := fun ζ ↦ norm_nonneg _
  have hφ_le (ζ : EuclN) : φ ζ ≤ sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖) :=
    norm_stft_le_sSup hmem 0 ζ
  have hφ_int : Integrable φ volume :=
    hmem.2.mono' hφ_cont.aestronglyMeasurable
      (.of_forall fun ζ ↦ by rw [Real.norm_of_nonneg (hφ_nonneg ζ)]; exact hφ_le ζ)
  have hφ0_pos : 0 < φ 0 := norm_pos_iff.mpr h0
  have hφ_int_pos : 0 < ∫ ζ : EuclN, φ ζ := by
    refine lt_of_le_of_ne (integral_nonneg hφ_nonneg) (fun hz ↦ ?_)
    have hzero := congrFun ((hφ_cont.ae_eq_iff_eq volume continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg hφ_nonneg hφ_int).mp hz.symm)) 0
    simp [hzero] at hφ0_pos
  exact hφ_int_pos.trans_le (integral_mono hφ_int hmem.2 hφ_le)

/-- Non-vacuity witness: the `M_{∞,1}` norm of `SchwartzMap.gaussian 1` with Gaussian window is
strictly positive. -/
theorem modulationInfOneNorm_gaussian_pos :
    0 < modulationInfOneNorm
      (SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num))
      ((SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num) : 𝓢(EuclN, ℂ)) :
        𝓢'(EuclN, ℂ)) := by
  let g₀ := SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)
  let f₀ : 𝓢'(EuclN, ℂ) := (g₀ : 𝓢'(EuclN, ℂ))
  have hmem := inModulationSpaceInfOne_gaussian (N := N) g₀
  refine modulationInfOneNorm_pos_of_stft_zero_ne_zero g₀ f₀ hmem ?_
  have hval : stft g₀ f₀ 0 0 = ((∫ w : EuclN, ‖g₀ w‖ ^ 2 : ℝ) : ℂ) := by
    rw [stft_apply, SchwartzMap.coe_apply]
    have hfn : (fun w : EuclN ↦ SchwartzMap.stftWindow g₀ 0 0 w • g₀ w) =
        fun w ↦ ((‖g₀ w‖ ^ 2 : ℝ) : ℂ) := by
      funext w; simp [SchwartzMap.stftWindow_apply, Complex.conj_mul']
    rw [hfn, integral_complex_ofReal]
  rw [hval, ne_eq, Complex.ofReal_eq_zero]
  exact (integral_norm_sq_gaussian_one_pos (N := N)).ne'

private lemma contDiff_and_bound_gaussian_op (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℂ K] :
    let g₀ := SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)
    let G₀ : EuclN → (K →L[ℂ] K) := fun w ↦ g₀ w • ContinuousLinearMap.id ℂ K
    ContDiff ℝ (N + 1) G₀ ∧
      (∀ k ≤ N + 1, ∃ B : ℝ, ∀ w : EuclN, ‖iteratedFDeriv ℝ k G₀ w‖ ≤ B) := by
  intro g₀ G₀
  refine ⟨(contDiff_gaussian_one (N := N)).smul contDiff_const, fun k _ ↦ ?_⟩
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_gaussian_one (N := N) k
  let L : ℂ →L[ℝ] (K →L[ℂ] K) :=
    ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) (ContinuousLinearMap.id ℂ K)
  refine ⟨‖L‖ * B, fun w ↦ ?_⟩
  have hcomp : G₀ = L ∘ ⇑g₀ := by ext w x; simp [G₀, L]
  rw [hcomp, L.iteratedFDeriv_comp_left (g₀.smooth ⊤).contDiffAt (mod_cast le_top)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hB w) (norm_nonneg L))

private lemma stft_gaussian_op_zero_zero_ne_zero (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    {hcont : Continuous (fun w : EuclN ↦
      (SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)) w •
        ContinuousLinearMap.id ℂ K)}
    {hpoly : HasPolyBound (fun w : EuclN ↦
      (SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)) w •
        ContinuousLinearMap.id ℂ K)} :
    let g₀ := SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)
    stft g₀ (ofPolyBound (fun w ↦ g₀ w • ContinuousLinearMap.id ℂ K) hcont hpoly) 0 0 ≠ 0 := by
  intro g₀ hzero
  rw [stft_ofPolyBound] at hzero
  have hfn : (fun w : EuclN ↦
      (Complex.exp (-2 * π * Complex.I * (⟪(0 : EuclN), w⟫_ℝ : ℂ)) * star (g₀ (w - 0))) •
        (g₀ w • ContinuousLinearMap.id ℂ K)) =
      fun w ↦ ((‖g₀ w‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ K := by
    funext w; simp [smul_smul, Complex.conj_mul']
  rw [hfn, integral_smul_const, integral_complex_ofReal] at hzero
  have hnorm := congrArg norm hzero
  rw [norm_smul, norm_zero, Complex.norm_real,
    Real.norm_of_nonneg (integral_norm_sq_gaussian_one_pos (N := N)).le,
    ContinuousLinearMap.norm_id, mul_one] at hnorm
  exact (integral_norm_sq_gaussian_one_pos (N := N)).ne' hnorm

/-- Non-vacuity witness: the operator-valued Gaussian `w ↦ exp(-‖w‖²) • id_K` belongs to
`M_{∞,1}(ℝ^N; K →L[ℂ] K)` for every complex normed space `K`. -/
theorem inModulationSpaceInfOne_gaussian_op (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℂ K] (Φ : 𝓢(EuclN, ℂ)) :
    let g₀ := SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)
    let G₀ : EuclN → (K →L[ℂ] K) := fun w ↦ g₀ w • ContinuousLinearMap.id ℂ K
    InModulationSpaceInfOne Φ
      (ofPolyBound G₀ (g₀.continuous.smul continuous_const)
        ((g₀.decay 0 0).elim fun C ⟨_, hC⟩ ↦
          (HasPolyBound.of_bound (C := C) (f := ⇑g₀) fun w ↦ by
            simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hC w).smul
            (HasPolyBound.const (ContinuousLinearMap.id ℂ K)))) := by
  obtain ⟨hcd, hbd⟩ := contDiff_and_bound_gaussian_op (N := N) K
  exact inModulationSpaceInfOne_of_contDiff_bounded Φ hcd hbd

/-- Non-vacuity witness: for any nontrivial complex Banach space `K`, the operator-valued Gaussian
tempered distribution `ofPolyBound (w ↦ exp(-‖w‖²) • id_K)` is nonzero. -/
theorem ofPolyBound_gaussian_op_ne_zero (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K] [Nontrivial K] :
    let g₀ := SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)
    let G₀ : EuclN → (K →L[ℂ] K) := fun w ↦ g₀ w • ContinuousLinearMap.id ℂ K
    ofPolyBound G₀ (g₀.continuous.smul continuous_const)
      ((g₀.decay 0 0).elim fun C ⟨_, hC⟩ ↦
        (HasPolyBound.of_bound (C := C) (f := ⇑g₀) fun w ↦ by
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hC w).smul
          (HasPolyBound.const (ContinuousLinearMap.id ℂ K))) ≠
      0 := by
  intro g₀ G₀ hzero
  have heval := congrArg (fun T : 𝓢'(EuclN, K →L[ℂ] K) ↦ stft g₀ T 0 0) hzero
  rw [stft_zero] at heval
  dsimp only [g₀, G₀] at heval
  exact stft_gaussian_op_zero_zero_ne_zero (N := N) K heval

/-- Non-vacuity witness: for any nontrivial complex Banach space `K`, the `M_{∞,1}` norm of the
operator-valued Gaussian `w ↦ exp(-‖w‖²) • id_K` is strictly positive. -/
theorem modulationInfOneNorm_gaussian_op_pos (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K] [Nontrivial K] :
    let g₀ := SchwartzMap.gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)
    let G₀ : EuclN → (K →L[ℂ] K) := fun w ↦ g₀ w • ContinuousLinearMap.id ℂ K
    (0 : ℝ) < modulationInfOneNorm g₀
      (ofPolyBound G₀ (g₀.continuous.smul continuous_const)
        ((g₀.decay 0 0).elim fun C ⟨_, hC⟩ ↦
          (HasPolyBound.of_bound (C := C) (f := ⇑g₀) fun w ↦ by
            simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hC w).smul
            (HasPolyBound.const (ContinuousLinearMap.id ℂ K)))) := by
  intro g₀ G₀
  obtain ⟨hcd, hbd⟩ := contDiff_and_bound_gaussian_op (N := N) K
  have hmem := inModulationSpaceInfOne_of_contDiff_bounded g₀ hcd hbd
  have hpos := modulationInfOneNorm_pos_of_stft_zero_ne_zero g₀ _ hmem
    (stft_gaussian_op_zero_zero_ne_zero (N := N) K)
  convert hpos using 2

end NonVacuity

end TemperedDistribution
