module

public import PaperLib.Optimization.Control.DiskControlSingularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Calculus.ContinuousMap.Local
public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Regularized Blow-Up and Smooth Local Separatrices for Disk-Control Singularities

This module builds on `PaperLib.Optimization.Control.DiskControlSingularity` to construct
smooth incoming and outgoing extremal separatrices through the hyperbolic singular stratum `Σ₋`
via a regularized integral-equation blow-up in the Banach space of continuous paths.

## Main declarations

- `Dynamics.unitScaleAvg`: continuous linear averaging operator `(A f)(τ) = ∫ s in 0..1, f(s τ)`
  on continuous paths `C(Icc (0 : ℝ) 1, F)`.
- `Dynamics.diskBlowupControl`: rotated unit control `U_s(z₀, σ) = (u₀ + σ v₀) / √(1 + σ²)`
  parameterizing directions around the hyperbolic limit control `u_±(z₀)`.
- `Dynamics.contDiffAt_diskExtremalField`: joint `C^n` regularity of `diskExtremalField` in
  `(z, u)` when `F₀, F₁, F₂` are `C^(n+1)`.
- `Dynamics.exists_contDiffOn_diskSeparatrix`: smooth (`C^(n+1)`) incoming (`s = 1`, `t ≤ 0`) and
  outgoing (`s = -1`, `t ≥ 0`) extremal separatrix families `(z₀, t) ↦ Φ(z₀, t)` emanating from
  every point `z₀ ∈ Σ₋` near a base point `z̄ ∈ Σ₋`, solving the maximized Hamiltonian ODE
  `d/dt Φ(z₀, t) = X_{H^{max}}(Φ(z₀, t))` away from `t = 0` with explicit one-sided velocity limits
  `diskExtremalField F₀ F₁ F₂ z₀ (u_±(z₀))` at `t = 0`.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Topology

noncomputable section

namespace Dynamics

/-! ### Continuous linear path-averaging operator `(A f)(τ) = ∫ α in 0..1, f(α τ)` -/

section UnitScaleAvg

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bounded linear averaging operator `(unitScaleAvg f)(τ) = ∫ α in 0..1, f(α τ)` on
continuous paths `C(Icc (0 : ℝ) 1, F)`. -/
@[expose]
def unitScaleAvg : C(Icc (0 : ℝ) 1, F) →L[ℝ] C(Icc (0 : ℝ) 1, F) := by
  let L : C(Icc (0 : ℝ) 1, F) →ₗ[ℝ] C(Icc (0 : ℝ) 1, F) :=
    { toFun := fun f ↦
        ⟨fun τ ↦ ∫ α in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one (α * τ)), by
          have hcont : Continuous (Function.uncurry
              fun (τ : Icc (0 : ℝ) 1) (α : ℝ) ↦ f (projIcc 0 1 zero_le_one (α * τ))) :=
            f.continuous.comp (continuous_projIcc.comp (continuous_snd.mul
              (continuous_subtype_val.comp continuous_fst)))
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1⟩
      map_add' := fun f g ↦ by
        ext τ
        change ∫ α in (0 : ℝ)..1, (f (projIcc 0 1 zero_le_one (α * τ)) +
            g (projIcc 0 1 zero_le_one (α * τ))) =
          (∫ α in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one (α * τ))) +
            ∫ α in (0 : ℝ)..1, g (projIcc 0 1 zero_le_one (α * τ))
        refine intervalIntegral.integral_add ?_ ?_
        · exact (f.continuous.comp (continuous_projIcc.comp
            (continuous_id.mul continuous_const))).intervalIntegrable 0 1
        · exact (g.continuous.comp (continuous_projIcc.comp
            (continuous_id.mul continuous_const))).intervalIntegrable 0 1
      map_smul' := fun c f ↦ by
        ext τ
        change ∫ α in (0 : ℝ)..1, c • f (projIcc 0 1 zero_le_one (α * τ)) =
          c • ∫ α in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one (α * τ))
        exact intervalIntegral.integral_smul c _ }
  refine LinearMap.mkContinuous L 1 fun f ↦ ?_
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun τ ↦ ?_
  change ‖∫ α in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one (α * τ))‖ ≤ ‖f‖
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖f‖) fun α _ ↦ f.norm_coe_le_norm (projIcc 0 1 zero_le_one (α * τ))
  simpa using hle

@[simp, grind =]
theorem unitScaleAvg_apply (f : C(Icc (0 : ℝ) 1, F)) (τ : Icc (0 : ℝ) 1) :
    unitScaleAvg f τ = ∫ α in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one (α * τ)) := rfl

@[simp, grind =]
theorem unitScaleAvg_const [CompleteSpace F] (c : F) :
    unitScaleAvg (ContinuousMap.const _ c) = ContinuousMap.const _ c := by
  ext τ
  rw [unitScaleAvg_apply]
  simp only [ContinuousMap.const_apply, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Change of variables `r = α τ`: for `τ ∈ [0, 1]`,
`τ • (unitScaleAvg f τ) = ∫ r in 0..τ, f(projIcc 0 1 r)`. -/
theorem smul_unitScaleAvg_apply [CompleteSpace F] (f : C(Icc (0 : ℝ) 1, F)) (τ : Icc (0 : ℝ) 1) :
    (τ : ℝ) • unitScaleAvg f τ = ∫ r in (0 : ℝ)..(τ : ℝ), f (projIcc 0 1 zero_le_one r) := by
  rw [unitScaleAvg_apply]
  by_cases hτ : (τ : ℝ) = 0
  · simp [hτ]
  · have hcomp := intervalIntegral.integral_comp_mul_right
      (fun r : ℝ ↦ f (projIcc 0 1 zero_le_one r)) (a := (0 : ℝ)) (b := 1) hτ
    simp only [zero_mul, one_mul] at hcomp
    have hsmul : (τ : ℝ) • ((τ : ℝ)⁻¹ • ∫ r in (0 : ℝ)..(τ : ℝ), f (projIcc 0 1 zero_le_one r)) =
        ∫ r in (0 : ℝ)..(τ : ℝ), f (projIcc 0 1 zero_le_one r) := by
      rw [smul_smul, mul_inv_cancel₀ hτ, one_smul]
    rw [hcomp, hsmul]

end UnitScaleAvg

/-! ### Smooth incoming and outgoing separatrices from `Σ₋` -/

section Separatrices

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev pbr (F G : E → E) (z : E × StrongDual ℝ E) : ℝ :=
  strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F) (linearHamiltonian G) z

/-- Rotated unit control `U_s(z₀, σ) = (u₀ + σ v₀) / √(1 + σ²)`, where
`u₀ = diskLimitControl s (H₀₁ z₀) (H₀₂ z₀) (H₁₂ z₀)` and `v₀ = (-u₀.2, u₀.1)`. -/
@[expose]
def diskBlowupControl (F₀ F₁ F₂ : E → E) (s : ℝ) (z₀ : E × StrongDual ℝ E) (σ : ℝ) : ℝ × ℝ :=
  let u₀ := diskLimitControl s
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₁) z₀)
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₂) z₀)
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) z₀)
  let r := Real.sqrt (1 + σ ^ 2)
  ((u₀.1 - σ * u₀.2) / r, (u₀.2 + σ * u₀.1) / r)

theorem diskBlowupControl_def (F₀ F₁ F₂ : E → E) (s : ℝ) (z₀ : E × StrongDual ℝ E) (σ : ℝ) :
    diskBlowupControl F₀ F₁ F₂ s z₀ σ =
      let u₀ := diskLimitControl s
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) z₀)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) z₀)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) z₀)
      let r := Real.sqrt (1 + σ ^ 2)
      ((u₀.1 - σ * u₀.2) / r, (u₀.2 + σ * u₀.1) / r) :=
  rfl

@[simp, grind =]
theorem diskBlowupControl_zero (F₀ F₁ F₂ : E → E) (s : ℝ) (z₀ : E × StrongDual ℝ E) :
    diskBlowupControl F₀ F₁ F₂ s z₀ 0 =
      diskLimitControl s
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₁) z₀)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₀) (linearHamiltonian F₂) z₀)
        (strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) z₀) := by
  simp [diskBlowupControl]

/-- Parallel switching derivative `g_∥(z₀, w, σ) = ⟨u₀(z₀), F_H(w, U_s(z₀, σ))⟩`. -/
private def blowupGPar (F₀ F₁ F₂ : E → E) (s : ℝ)
    (z₀ w : E × StrongDual ℝ E) (σ : ℝ) : ℝ :=
  let u₀ := diskLimitControl s (pbr F₀ F₁ z₀) (pbr F₀ F₂ z₀) (pbr F₁ F₂ z₀)
  let u := diskBlowupControl F₀ F₁ F₂ s z₀ σ
  u₀.1 * (-pbr F₀ F₁ w + u.2 * pbr F₁ F₂ w) + u₀.2 * (-pbr F₀ F₂ w - u.1 * pbr F₁ F₂ w)

/-- Transverse switching derivative `g_⊥(z₀, w, σ) = ⟨v₀(z₀), F_H(w, U_s(z₀, σ))⟩`. -/
private def blowupGPerp (F₀ F₁ F₂ : E → E) (s : ℝ)
    (z₀ w : E × StrongDual ℝ E) (σ : ℝ) : ℝ :=
  let u₀ := diskLimitControl s (pbr F₀ F₁ z₀) (pbr F₀ F₂ z₀) (pbr F₁ F₂ z₀)
  let u := diskBlowupControl F₀ F₁ F₂ s z₀ σ
  (-u₀.2) * (-pbr F₀ F₁ w + u.2 * pbr F₁ F₂ w) + u₀.1 * (-pbr F₀ F₂ w - u.1 * pbr F₁ F₂ w)

private lemma diskLimitControl_spec' {F₀ F₁ F₂ : E → E} {z : E × StrongDual ℝ E} {s : ℝ}
    (hs : s ^ 2 = 1) (hhyp : (pbr F₁ F₂ z) ^ 2 < (pbr F₀ F₁ z) ^ 2 + (pbr F₀ F₂ z) ^ 2) :
    let u := diskLimitControl s (pbr F₀ F₁ z) (pbr F₀ F₂ z) (pbr F₁ F₂ z)
    u.1 ^ 2 + u.2 ^ 2 = 1 ∧ pbr F₀ F₁ z * u.2 - pbr F₀ F₂ z * u.1 = pbr F₁ F₂ z ∧
      -(pbr F₀ F₁ z * u.1 + pbr F₀ F₂ z * u.2) =
        -s * Real.sqrt ((pbr F₀ F₁ z) ^ 2 + (pbr F₀ F₂ z) ^ 2 - (pbr F₁ F₂ z) ^ 2) := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simpa [diskIncomingControl_def] using
      diskIncomingControl_spec (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) hhyp
  · simpa [diskOutgoingControl_def] using
      diskOutgoingControl_spec (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) hhyp

private lemma contDiffAt_diskLimitControl' {n : ℕ∞} {F₀ F₁ F₂ : E → E} {z : E × StrongDual ℝ E}
    {s : ℝ} (hs : s ^ 2 = 1) (hF₀ : ContDiffAt ℝ (n + 1) F₀ z.1)
    (hF₁ : ContDiffAt ℝ (n + 1) F₁ z.1) (hF₂ : ContDiffAt ℝ (n + 1) F₂ z.1)
    (hhyp : (pbr F₁ F₂ z) ^ 2 < (pbr F₀ F₁ z) ^ 2 + (pbr F₀ F₂ z) ^ 2) :
    ContDiffAt ℝ n (fun w ↦ diskLimitControl s (pbr F₀ F₁ w) (pbr F₀ F₂ w) (pbr F₁ F₂ w)) z := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simpa only [← diskIncomingControl_def] using contDiffAt_diskIncomingControl hF₀ hF₁ hF₂ hhyp
  · simpa only [← diskOutgoingControl_def] using contDiffAt_diskOutgoingControl hF₀ hF₁ hF₂ hhyp

private lemma blowupGPar_self_zero {F₀ F₁ F₂ : E → E} {z₀ : E × StrongDual ℝ E} {s : ℝ}
    (hs : s ^ 2 = 1) (hhyp : (pbr F₁ F₂ z₀) ^ 2 < (pbr F₀ F₁ z₀) ^ 2 + (pbr F₀ F₂ z₀) ^ 2) :
    blowupGPar F₀ F₁ F₂ s z₀ z₀ 0 =
      -s * Real.sqrt ((pbr F₀ F₁ z₀) ^ 2 + (pbr F₀ F₂ z₀) ^ 2 - (pbr F₁ F₂ z₀) ^ 2) := by
  have hspec := (diskLimitControl_spec' (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) hs hhyp).2.2
  dsimp only [blowupGPar, diskBlowupControl]
  have hzero : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hzero, add_zero, Real.sqrt_one]
  simp only [zero_mul, sub_zero, add_zero, div_one]
  linarith

private lemma blowupGPerp_self {F₀ F₁ F₂ : E → E} {z₀ : E × StrongDual ℝ E} {s : ℝ}
    (hs : s ^ 2 = 1) (hhyp : (pbr F₁ F₂ z₀) ^ 2 < (pbr F₀ F₁ z₀) ^ 2 + (pbr F₀ F₂ z₀) ^ 2)
    (σ : ℝ) :
    blowupGPerp F₀ F₁ F₂ s z₀ z₀ σ = pbr F₁ F₂ z₀ * (1 - 1 / Real.sqrt (1 + σ ^ 2)) := by
  have hspec := diskLimitControl_spec' (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) hs hhyp
  dsimp only [blowupGPerp, diskBlowupControl]
  set u₀ := diskLimitControl s (pbr F₀ F₁ z₀) (pbr F₀ F₂ z₀) (pbr F₁ F₂ z₀)
  set a := pbr F₀ F₁ z₀
  set b := pbr F₀ F₂ z₀
  set h := pbr F₁ F₂ z₀
  set r := Real.sqrt (1 + σ ^ 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hr]
  calc -(u₀.2 * (-(a * r) + (u₀.2 + σ * u₀.1) * h)) + u₀.1 * (-(r * b) - h * (u₀.1 - u₀.2 * σ))
      = r * (a * u₀.2 - b * u₀.1) - h * (u₀.1 ^ 2 + u₀.2 ^ 2) := by ring
    _ = h * (r - 1) := by rw [hspec.2.1, hspec.1]; ring

private lemma hasDerivAt_blowupGPerp_self_zero {F₀ F₁ F₂ : E → E} {z₀ : E × StrongDual ℝ E}
    {s : ℝ} (hs : s ^ 2 = 1)
    (hhyp : (pbr F₁ F₂ z₀) ^ 2 < (pbr F₀ F₁ z₀) ^ 2 + (pbr F₀ F₂ z₀) ^ 2) :
    HasDerivAt (fun σ : ℝ ↦ blowupGPerp F₀ F₁ F₂ s z₀ z₀ σ) 0 0 := by
  have heq : (fun σ : ℝ ↦ blowupGPerp F₀ F₁ F₂ s z₀ z₀ σ) =
      fun σ ↦ pbr F₁ F₂ z₀ * (1 - (Real.sqrt (1 + σ ^ 2))⁻¹) := by
    funext σ; simpa [one_div] using blowupGPerp_self hs hhyp σ
  rw [heq]
  have hinner : HasDerivAt (fun σ : ℝ ↦ 1 + σ ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (1 : ℝ)
  have hsqrt : HasDerivAt (fun σ : ℝ ↦ Real.sqrt (1 + σ ^ 2)) 0 0 := by
    simpa using hinner.sqrt (by norm_num : (1 : ℝ) + 0 ^ 2 ≠ 0)
  have hinv : HasDerivAt (fun σ : ℝ ↦ (Real.sqrt (1 + σ ^ 2))⁻¹) 0 0 := by
    simpa using hsqrt.fun_inv (by norm_num : Real.sqrt ((1 : ℝ) + 0 ^ 2) ≠ 0)
  simpa using (hinv.const_sub (1 : ℝ)).const_mul (pbr F₁ F₂ z₀)

/-- Smoothness of `diskExtremalField` jointly in `(z, u)` when `F₀, F₁, F₂` are `C^(n+1)`. -/
theorem contDiffAt_diskExtremalField {n : ℕ∞} {F₀ F₁ F₂ : E → E}
    {z : E × StrongDual ℝ E} {u : ℝ × ℝ}
    (hF₀ : ContDiffAt ℝ (n + 1) F₀ z.1) (hF₁ : ContDiffAt ℝ (n + 1) F₁ z.1)
    (hF₂ : ContDiffAt ℝ (n + 1) F₂ z.1) :
    ContDiffAt ℝ n (fun p : (E × StrongDual ℝ E) × (ℝ × ℝ) ↦
      diskExtremalField F₀ F₁ F₂ p.1 p.2) (z, u) := by
  have hX : ∀ F : E → E, ContDiffAt ℝ (n + 1) F z.1 →
      ContDiffAt ℝ n (fun w : E × StrongDual ℝ E ↦
        strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F) w) z := by
    intro F hF
    have hev : (fun w : E × StrongDual ℝ E ↦
          strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F) w) =ᶠ[𝓝 z]
        fun w ↦ (F w.1, -(w.2.comp (fderiv ℝ F w.1))) := by
      have hd : ∀ᶠ x in 𝓝 z.1, DifferentiableAt ℝ F x :=
        ((hF.of_le (by simp : (1 : WithTop ℕ∞) ≤ n + 1)).eventually (by simp)).mono
          fun _ hx ↦ hx.differentiableAt one_ne_zero
      filter_upwards [continuousAt_fst.eventually hd] with w hw
      exact hamiltonianVectorField_linearHamiltonian hw
    have hcomp : ContDiffAt ℝ n (fun w : E × StrongDual ℝ E ↦
        -(w.2.comp (fderiv ℝ F w.1))) z := by
      have hbil : ContDiff ℝ n (fun p : StrongDual ℝ E × (E →L[ℝ] E) ↦ p.1.comp p.2) :=
        (ContinuousLinearMap.compL ℝ E E ℝ).isBoundedBilinearMap.contDiff
      exact (hbil.contDiffAt.comp z
        (contDiffAt_snd.prodMk ((hF.fderiv_right le_rfl).comp z contDiffAt_fst))).neg
    exact (((hF.of_le (by simp)).comp z contDiffAt_fst).prodMk hcomp).congr_of_eventuallyEq hev
  have h0 := (hX F₀ hF₀).comp (z, u) contDiffAt_fst
  have h1 := (hX F₁ hF₁).comp (z, u) contDiffAt_fst
  have h2 := (hX F₂ hF₂).comp (z, u) contDiffAt_fst
  exact (h0.add ((contDiffAt_fst.comp (z, u) contDiffAt_snd).smul h1)).add
    ((contDiffAt_snd.comp (z, u) contDiffAt_snd).smul h2)

omit [FiniteDimensional ℝ E] in
private def blowupInput :
    ((E × StrongDual ℝ E) × ℝ) ×
        (C(Icc (0 : ℝ) 1, E × StrongDual ℝ E) × C(Icc (0 : ℝ) 1, ℝ)) →L[ℝ]
      C(Icc (0 : ℝ) 1, (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ) :=
  let Z := E × StrongDual ℝ E
  let P := Z × ℝ
  let X := C(Icc (0 : ℝ) 1, Z) × C(Icc (0 : ℝ) 1, ℝ)
  let c0 : P × X →L[ℝ] C(Icc (0 : ℝ) 1, Z) :=
    (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp
      ((ContinuousLinearMap.fst ℝ Z ℝ).comp (ContinuousLinearMap.fst ℝ P X))
  let cz : P × X →L[ℝ] C(Icc (0 : ℝ) 1, Z) :=
    (ContinuousLinearMap.fst ℝ C(Icc (0 : ℝ) 1, Z) C(Icc (0 : ℝ) 1, ℝ)).comp
      (ContinuousLinearMap.snd ℝ P X)
  let cσ : P × X →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
    (ContinuousLinearMap.snd ℝ C(Icc (0 : ℝ) 1, Z) C(Icc (0 : ℝ) 1, ℝ)).comp
      (ContinuousLinearMap.snd ℝ P X)
  let i1 : Z →L[ℝ] Z × Z × ℝ := ContinuousLinearMap.inl ℝ Z (Z × ℝ)
  let i2 : Z →L[ℝ] Z × Z × ℝ :=
    (ContinuousLinearMap.inr ℝ Z (Z × ℝ)).comp (ContinuousLinearMap.inl ℝ Z ℝ)
  let i3 : ℝ →L[ℝ] Z × Z × ℝ :=
    (ContinuousLinearMap.inr ℝ Z (Z × ℝ)).comp (ContinuousLinearMap.inr ℝ Z ℝ)
  (i1.compLeftContinuous ℝ _).comp c0 + (i2.compLeftContinuous ℝ _).comp cz +
    (i3.compLeftContinuous ℝ _).comp cσ

omit [FiniteDimensional ℝ E] in
private lemma blowupInput_apply
    (p : ((E × StrongDual ℝ E) × ℝ) ×
      (C(Icc (0 : ℝ) 1, E × StrongDual ℝ E) × C(Icc (0 : ℝ) 1, ℝ)))
    (τ : Icc (0 : ℝ) 1) :
    blowupInput p τ = (p.1.1, p.2.1 τ, p.2.2 τ) := by
  simp [blowupInput]

/-- The regularized blow-up residual operator `R((z₀, δ), (z, σ)) = (R_z, R_σ)` on
`(Z × ℝ) × (C([0,1], Z) × C([0,1], ℝ))`. -/
private def blowupResidual (F₀ F₁ F₂ : E → E) (s : ℝ)
    (p : ((E × StrongDual ℝ E) × ℝ) ×
      (C(Icc (0 : ℝ) 1, E × StrongDual ℝ E) × C(Icc (0 : ℝ) 1, ℝ))) :
    C(Icc (0 : ℝ) 1, E × StrongDual ℝ E) × C(Icc (0 : ℝ) 1, ℝ) :=
  let fz : C(Icc (0 : ℝ) 1, E × StrongDual ℝ E) :=
    ContinuousMap.mkD
      (fun τ ↦ diskExtremalField F₀ F₁ F₂ (blowupInput p τ).2.1
        (diskBlowupControl F₀ F₁ F₂ s (blowupInput p τ).1 (blowupInput p τ).2.2)) 0
  let fgPar : C(Icc (0 : ℝ) 1, ℝ) :=
    ContinuousMap.mkD
      (fun τ ↦ blowupGPar F₀ F₁ F₂ s (blowupInput p τ).1 (blowupInput p τ).2.1
        (blowupInput p τ).2.2) 0
  let fgPerp : C(Icc (0 : ℝ) 1, ℝ) :=
    ContinuousMap.mkD
      (fun τ ↦ blowupGPerp F₀ F₁ F₂ s (blowupInput p τ).1 (blowupInput p τ).2.1
        (blowupInput p τ).2.2) 0
  (p.2.1 - ContinuousMap.const _ p.1.1 - p.1.2 • ContinuousMap.unitIntervalIntegral fz,
    p.2.2 * unitScaleAvg fgPar - unitScaleAvg fgPerp)

private lemma blowupResidual_const_zero {F₀ F₁ F₂ : E → E} {s : ℝ} (hs : s ^ 2 = 1)
    {z₀ : E × StrongDual ℝ E}
    (hhyp : (pbr F₁ F₂ z₀) ^ 2 < (pbr F₀ F₁ z₀) ^ 2 + (pbr F₀ F₂ z₀) ^ 2) :
    blowupResidual F₀ F₁ F₂ s ((z₀, 0), (ContinuousMap.const _ z₀, 0)) = 0 := by
  let CR := C(Icc (0 : ℝ) 1, ℝ)
  apply Prod.ext
  · apply ContinuousMap.ext; intro τ; simp [blowupResidual]
  · apply ContinuousMap.ext; intro τ
    have hperp0 : blowupGPerp F₀ F₁ F₂ s z₀ z₀ 0 = 0 := by
      rw [blowupGPerp_self hs hhyp 0]; norm_num
    have hmk0 : ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦
        blowupGPerp F₀ F₁ F₂ s
          (blowupInput ((z₀, 0), (ContinuousMap.const _ z₀, (0 : CR))) τ).1
          (blowupInput ((z₀, 0), (ContinuousMap.const _ z₀, (0 : CR))) τ).2.1
          (blowupInput ((z₀, 0), (ContinuousMap.const _ z₀, (0 : CR))) τ).2.2)
        0 = 0 := by
      apply ContinuousMap.ext; intro t
      have heq : (fun τ : Icc (0 : ℝ) 1 ↦
          blowupGPerp F₀ F₁ F₂ s
            (blowupInput ((z₀, 0), (ContinuousMap.const _ z₀, (0 : CR))) τ).1
            (blowupInput ((z₀, 0), (ContinuousMap.const _ z₀, (0 : CR))) τ).2.1
            (blowupInput ((z₀, 0), (ContinuousMap.const _ z₀, (0 : CR))) τ).2.2) =
          (0 : Icc (0 : ℝ) 1 → ℝ) := by
        funext r; simp [blowupInput_apply, hperp0]
      rw [heq, ← ContinuousMap.coe_zero, ContinuousMap.mkD_eq_self]
    change (((0 : CR) * _ - unitScaleAvg _) : CR) τ = 0
    rw [hmk0, zero_mul, map_zero, sub_zero]
    rfl

private lemma contDiffAt_blowupMaps {n : ℕ∞} {F₀ F₁ F₂ : E → E} {s : ℝ} (hs : s ^ 2 = 1)
    {z₀ w : E × StrongDual ℝ E} {σ : ℝ}
    (hF₀z : ContDiffAt ℝ (n + 1) F₀ z₀.1) (hF₁z : ContDiffAt ℝ (n + 1) F₁ z₀.1)
    (hF₂z : ContDiffAt ℝ (n + 1) F₂ z₀.1)
    (hF₀w : ContDiffAt ℝ (n + 1) F₀ w.1) (hF₁w : ContDiffAt ℝ (n + 1) F₁ w.1)
    (hF₂w : ContDiffAt ℝ (n + 1) F₂ w.1)
    (hhyp : (pbr F₁ F₂ z₀) ^ 2 < (pbr F₀ F₁ z₀) ^ 2 + (pbr F₀ F₂ z₀) ^ 2) :
    ContDiffAt ℝ n (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      diskExtremalField F₀ F₁ F₂ q.2.1 (diskBlowupControl F₀ F₁ F₂ s q.1 q.2.2)) (z₀, w, σ) ∧
    ContDiffAt ℝ n (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      blowupGPar F₀ F₁ F₂ s q.1 q.2.1 q.2.2) (z₀, w, σ) ∧
    ContDiffAt ℝ n (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      blowupGPerp F₀ F₁ F₂ s q.1 q.2.1 q.2.2) (z₀, w, σ) := by
  let q₀ : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ := (z₀, w, σ)
  have hu₀ := (contDiffAt_diskLimitControl' hs hF₀z hF₁z hF₂z hhyp).comp q₀ contDiffAt_fst
  have hσ : ContDiffAt ℝ n
      (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦ q.2.2) q₀ :=
    contDiffAt_snd.comp q₀ contDiffAt_snd
  have hr : ContDiffAt ℝ n
      (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦ Real.sqrt (1 + q.2.2 ^ 2)) q₀ :=
    (contDiffAt_const.add (hσ.pow 2)).sqrt (by positivity)
  have hr0 : Real.sqrt (1 + σ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hU : ContDiffAt ℝ n (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      diskBlowupControl F₀ F₁ F₂ s q.1 q.2.2) q₀ :=
    (((hu₀.fst.sub (hσ.mul hu₀.snd)).div hr hr0).prodMk
      ((hu₀.snd.add (hσ.mul hu₀.fst)).div hr hr0))
  have hw : ContDiffAt ℝ n
      (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦ q.2.1) q₀ :=
    contDiffAt_fst.comp q₀ contDiffAt_snd
  have hha := (contDiffAt_poissonBracket_linearHamiltonian hF₀w hF₁w).comp q₀ hw
  have hhb := (contDiffAt_poissonBracket_linearHamiltonian hF₀w hF₂w).comp q₀ hw
  have hhh := (contDiffAt_poissonBracket_linearHamiltonian hF₁w hF₂w).comp q₀ hw
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiffAt_diskExtremalField hF₀w hF₁w hF₂w).comp q₀ (hw.prodMk hU)
  · exact (hu₀.fst.mul (hha.neg.add (hU.snd.mul hhh))).add
      (hu₀.snd.mul (hhb.neg.sub (hU.fst.mul hhh)))
  · exact (hu₀.snd.neg.mul (hha.neg.add (hU.snd.mul hhh))).add
      (hu₀.fst.mul (hhb.neg.sub (hU.fst.mul hhh)))

private lemma contDiffAt_blowupResidual {n : ℕ∞} {F₀ F₁ F₂ : E → E} {s : ℝ}
    {S : Set ((E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ)} (hS : IsOpen S)
    (hS_fz : ContDiffOn ℝ (n : ℕ∞ω) (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      diskExtremalField F₀ F₁ F₂ q.2.1 (diskBlowupControl F₀ F₁ F₂ s q.1 q.2.2)) S)
    (hS_par : ContDiffOn ℝ (n : ℕ∞ω) (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      blowupGPar F₀ F₁ F₂ s q.1 q.2.1 q.2.2) S)
    (hS_perp : ContDiffOn ℝ (n : ℕ∞ω) (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      blowupGPerp F₀ F₁ F₂ s q.1 q.2.1 q.2.2) S)
    {p : ((E × StrongDual ℝ E) × ℝ) ×
      (C(Icc (0 : ℝ) 1, E × StrongDual ℝ E) × C(Icc (0 : ℝ) 1, ℝ))}
    (hp : ∀ τ : Icc (0 : ℝ) 1, (p.1.1, p.2.1 τ, p.2.2 τ) ∈ S) :
    ContDiffAt ℝ (n : ℕ∞ω) (blowupResidual F₀ F₁ F₂ s) p := by
  have hpi : ∀ τ, blowupInput p τ ∈ S := fun τ ↦ by simpa [blowupInput_apply] using hp τ
  have hinp : ContDiffAt ℝ (n : ℕ∞ω) (blowupInput (E := E)) p :=
    (blowupInput (E := E)).contDiff.contDiffAt
  have hfz := (ContinuousMap.contDiffAt_mkD_comp n hS hS_fz hpi 0).comp p hinp
  have hpar := (ContinuousMap.contDiffAt_mkD_comp n hS hS_par hpi 0).comp p hinp
  have hperp := (ContinuousMap.contDiffAt_mkD_comp n hS hS_perp hpi 0).comp p hinp
  have hc0 : ContDiffAt ℝ (n : ℕ∞ω)
      (fun q : ((E × StrongDual ℝ E) × ℝ) ×
          (C(Icc (0 : ℝ) 1, E × StrongDual ℝ E) × C(Icc (0 : ℝ) 1, ℝ)) ↦
        ContinuousMap.const (Icc (0 : ℝ) 1) q.1.1) p :=
    (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).contDiff.contDiffAt.comp p
      (contDiffAt_fst.comp p contDiffAt_fst)
  have hI : ContDiff ℝ (n : ℕ∞ω)
      (ContinuousMap.unitIntervalIntegral :
        C(Icc (0 : ℝ) 1, E × StrongDual ℝ E) → C(Icc (0 : ℝ) 1, E × StrongDual ℝ E)) :=
    ContinuousLinearMap.contDiff _
  have hA : ContDiff ℝ (n : ℕ∞ω)
      (unitScaleAvg : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ)) :=
    ContinuousLinearMap.contDiff _
  have hR1 : ContDiffAt ℝ (n : ℕ∞ω) (fun q ↦ (blowupResidual F₀ F₁ F₂ s q).1) p :=
    ((contDiffAt_fst.comp p contDiffAt_snd).sub hc0).sub
      ((contDiffAt_snd.comp p contDiffAt_fst).smul (hI.comp_contDiffAt p hfz))
  have hR2 : ContDiffAt ℝ (n : ℕ∞ω) (fun q ↦ (blowupResidual F₀ F₁ F₂ s q).2) p :=
    ((contDiffAt_snd.comp p contDiffAt_snd).mul (hA.comp_contDiffAt p hpar)).sub
      (hA.comp_contDiffAt p hperp)
  exact hR1.prodMk hR2

/-- Invertibility of the partial Fréchet derivative of `blowupResidual` with respect to `(z, σ)`
at `((z₀, 0), (const z₀, 0))` for any hyperbolic point `z₀`. -/
private lemma isInvertible_fderiv_blowupResidual_path {F₀ F₁ F₂ : E → E} {s : ℝ}
    (hs : s ^ 2 = 1) {z₀ : E × StrongDual ℝ E}
    (hhyp : (pbr F₁ F₂ z₀) ^ 2 < (pbr F₀ F₁ z₀) ^ 2 + (pbr F₀ F₂ z₀) ^ 2)
    {S : Set ((E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ)} (hS : IsOpen S)
    (hbase : (z₀, z₀, (0 : ℝ)) ∈ S)
    (hS_fz : ContDiffOn ℝ (1 : ℕ∞ω) (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      diskExtremalField F₀ F₁ F₂ q.2.1 (diskBlowupControl F₀ F₁ F₂ s q.1 q.2.2)) S)
    (hS_par : ContDiffOn ℝ (1 : ℕ∞ω) (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      blowupGPar F₀ F₁ F₂ s q.1 q.2.1 q.2.2) S)
    (hS_perp : ContDiffOn ℝ (1 : ℕ∞ω) (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      blowupGPerp F₀ F₁ F₂ s q.1 q.2.1 q.2.2) S) :
    (fderiv ℝ (blowupResidual F₀ F₁ F₂ s)
        ((z₀, 0), (ContinuousMap.const (Icc (0 : ℝ) 1) z₀, (0 : C(Icc (0 : ℝ) 1, ℝ)))) ∘L
      ContinuousLinearMap.inr ℝ ((E × StrongDual ℝ E) × ℝ)
        (C(Icc (0 : ℝ) 1, E × StrongDual ℝ E) × C(Icc (0 : ℝ) 1, ℝ))).IsInvertible := by
  let Z := E × StrongDual ℝ E
  let CZ := C(Icc (0 : ℝ) 1, Z)
  let CR := C(Icc (0 : ℝ) 1, ℝ)
  let u0 : (Z × ℝ) × (CZ × CR) := ((z₀, 0), (ContinuousMap.const _ z₀, 0))
  let c0 := blowupGPar F₀ F₁ F₂ s z₀ z₀ 0
  have hc0_ne : c0 ≠ 0 := by
    rw [show c0 = -s * Real.sqrt ((pbr F₀ F₁ z₀) ^ 2 + (pbr F₀ F₂ z₀) ^ 2 - (pbr F₁ F₂ z₀) ^ 2)
      from blowupGPar_self_zero hs hhyp]
    have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
    exact mul_ne_zero (neg_ne_zero.mpr hs_ne) (Real.sqrt_pos.mpr (by linarith)).ne'
  have hR_diff : DifferentiableAt ℝ (blowupResidual F₀ F₁ F₂ s) u0 :=
    (contDiffAt_blowupResidual (n := 1) hS hS_fz hS_par hS_perp (fun _ ↦ hbase)).differentiableAt
      one_ne_zero
  let D : (CZ × CR) →L[ℝ] (CZ × CR) :=
    fderiv ℝ (blowupResidual F₀ F₁ F₂ s) u0 ∘L ContinuousLinearMap.inr ℝ (Z × ℝ) (CZ × CR)
  have hD : HasFDerivAt (fun x : CZ × CR ↦ blowupResidual F₀ F₁ F₂ s ((z₀, 0), x)) D
      (ContinuousMap.const _ z₀, 0) :=
    hR_diff.hasFDerivAt.comp (ContinuousMap.const (Icc (0 : ℝ) 1) z₀, (0 : CR))
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (z₀, (0 : ℝ))
        (ContinuousMap.const (Icc (0 : ℝ) 1) z₀, (0 : CR)))
  have hD1 : HasFDerivAt (fun x : CZ × CR ↦ (blowupResidual F₀ F₁ F₂ s ((z₀, 0), x)).1)
      (ContinuousLinearMap.fst ℝ CZ CR) (ContinuousMap.const _ z₀, 0) := by
    have heq : (fun x : CZ × CR ↦ (blowupResidual F₀ F₁ F₂ s ((z₀, 0), x)).1) =
        fun x ↦ x.1 - ContinuousMap.const _ z₀ := by
      funext x; simp [blowupResidual]
    rw [heq]
    exact (hasFDerivAt_fst (𝕜 := ℝ) (E := CZ) (F := CR)
      (p := (ContinuousMap.const _ z₀, (0 : CR)))).sub_const _
  have hD_fst : (ContinuousLinearMap.fst ℝ CZ CR).comp D = ContinuousLinearMap.fst ℝ CZ CR :=
    (hasFDerivAt_fst.comp _ hD).unique hD1
  have hD2_σ : HasFDerivAt
      (fun σ : CR ↦ (blowupResidual F₀ F₁ F₂ s ((z₀, 0), (ContinuousMap.const _ z₀, σ))).2)
      (c0 • ContinuousLinearMap.id ℝ CR) 0 := by
    let gPar0 : ℝ → ℝ := fun σ ↦ blowupGPar F₀ F₁ F₂ s z₀ z₀ σ
    let gPerp0 : ℝ → ℝ := fun σ ↦ blowupGPerp F₀ F₁ F₂ s z₀ z₀ σ
    let S0 : Set ℝ := (fun σ : ℝ ↦ (z₀, z₀, σ)) ⁻¹' S
    have hS0 : IsOpen S0 := hS.preimage
      (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
        Continuous (fun σ : ℝ ↦ (z₀, z₀, σ)))
    have hpar_cd : ContDiffOn ℝ 1 gPar0 S0 :=
      (hS_par.of_le le_rfl).comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
        fun _ h ↦ h
    have hperp_cd : ContDiffOn ℝ 1 gPerp0 S0 :=
      (hS_perp.of_le le_rfl).comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
        fun _ h ↦ h
    have hnear : ∀ᶠ σ : CR in 𝓝 0, ∀ τ : Icc (0 : ℝ) 1, (z₀, z₀, σ τ) ∈ S := by
      filter_upwards [ContinuousMap.eventually_mapsTo isCompact_univ hS0 (fun _ _ ↦ hbase)]
        with σ hσ τ
      exact hσ (mem_univ τ)
    have hpar_diff : HasFDerivAt
        (fun σ : CR ↦ unitScaleAvg (ContinuousMap.mkD (fun τ ↦ gPar0 (σ τ)) 0))
        (unitScaleAvg.comp (ContinuousMap.applyContinuousLinearMap
          ⟨fun _ ↦ fderiv ℝ gPar0 0, continuous_const⟩)) 0 := by
      have hmk := ContinuousMap.hasFDerivAt_of_eventually_apply_eq (𝕜 := ℝ) hS0 hpar_cd
        (g := (0 : CR)) (Θ := fun σ : CR ↦ ContinuousMap.mkD (fun τ ↦ gPar0 (σ τ)) 0)
        (fun _ ↦ hbase)
        (hnear.mono fun σ hσ τ ↦ ContinuousMap.mkD_apply_of_continuous
          (hpar_cd.continuousOn.comp_continuous σ.continuous hσ))
      exact HasFDerivAt.comp (𝕜 := ℝ) (0 : CR) (unitScaleAvg (F := ℝ)).hasFDerivAt hmk
    have hperp_diff : HasFDerivAt
        (fun σ : CR ↦ unitScaleAvg (ContinuousMap.mkD (fun τ ↦ gPerp0 (σ τ)) 0))
        (0 : CR →L[ℝ] CR) (0 : CR) := by
      have hmk := ContinuousMap.hasFDerivAt_of_eventually_apply_eq (𝕜 := ℝ) hS0 hperp_cd
        (g := (0 : CR)) (Θ := fun σ : CR ↦ ContinuousMap.mkD (fun τ ↦ gPerp0 (σ τ)) 0)
        (fun _ ↦ hbase)
        (hnear.mono fun σ hσ τ ↦ ContinuousMap.mkD_apply_of_continuous
          (hperp_cd.continuousOn.comp_continuous σ.continuous hσ))
      have hfd0 : fderiv ℝ gPerp0 0 = 0 := by
        rw [(hasDerivAt_blowupGPerp_self_zero hs hhyp).hasFDerivAt.fderiv]; ext; simp
      have hmk0 : HasFDerivAt
          (fun σ : CR ↦ ContinuousMap.mkD (fun τ ↦ gPerp0 (σ τ)) 0)
          (0 : CR →L[ℝ] CR) (0 : CR) := by
        refine hmk.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro σ; ext t
        rw [ContinuousMap.applyContinuousLinearMap_apply]
        change fderiv ℝ gPerp0 0 (σ t) = 0; rw [hfd0]; rfl
      refine (HasFDerivAt.comp (𝕜 := ℝ) (0 : CR) (unitScaleAvg (F := ℝ)).hasFDerivAt
        hmk0).congr_fderiv (by simp)
    have hpar_val0 : unitScaleAvg (ContinuousMap.mkD (fun _ : Icc (0 : ℝ) 1 ↦ gPar0 0) 0) =
        ContinuousMap.const _ c0 := by
      have hconst : ContinuousMap.mkD (fun _ : Icc (0 : ℝ) 1 ↦ gPar0 0) 0 =
          ContinuousMap.const _ c0 := by
        ext τ; exact ContinuousMap.mkD_apply_of_continuous continuous_const
      rw [hconst, unitScaleAvg_const]
    have hmul_deriv : HasFDerivAt
        (fun σ : CR ↦ σ * unitScaleAvg (ContinuousMap.mkD (fun τ ↦ gPar0 (σ τ)) 0))
        (c0 • ContinuousLinearMap.id ℝ CR) 0 := by
      refine ((hasFDerivAt_id (0 : CR)).mul hpar_diff).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro σ; ext τ
      have h0 : unitScaleAvg (ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦ gPar0 ((0 : CR) τ)) 0) =
          ContinuousMap.const _ c0 := hpar_val0
      simp only [smul_apply, ContinuousLinearMap.id_apply, h0, id_eq, zero_smul, zero_add]
      rfl
    have heq : (fun σ : CR ↦
          (blowupResidual F₀ F₁ F₂ s ((z₀, 0), (ContinuousMap.const _ z₀, σ))).2) =
        fun σ ↦ σ * unitScaleAvg (ContinuousMap.mkD (fun τ ↦ gPar0 (σ τ)) 0) -
          unitScaleAvg (ContinuousMap.mkD (fun τ ↦ gPerp0 (σ τ)) 0) := by
      funext σ
      simp only [blowupResidual, blowupInput_apply, ContinuousMap.const_apply, gPar0, gPerp0]
    rw [heq]
    simpa using hmul_deriv.fun_sub hperp_diff
  have hD_snd_inr : ((ContinuousLinearMap.snd ℝ CZ CR).comp D).comp
      (ContinuousLinearMap.inr ℝ CZ CR) = c0 • ContinuousLinearMap.id ℝ CR :=
    ((hasFDerivAt_snd.comp _ hD).comp (0 : CR)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (ContinuousMap.const _ z₀) (0 : CR))).unique hD2_σ
  let L : CZ →L[ℝ] CR :=
    ((ContinuousLinearMap.snd ℝ CZ CR).comp D).comp (ContinuousLinearMap.inl ℝ CZ CR)
  have hD_apply (x : CZ × CR) : D x = (x.1, L x.1 + c0 • x.2) := by
    have hx : x = ContinuousLinearMap.inl ℝ CZ CR x.1 + ContinuousLinearMap.inr ℝ CZ CR x.2 := by
      ext <;> simp
    have h1 : (D x).1 = x.1 := DFunLike.congr_fun hD_fst x
    have h2 : (D x).2 = L x.1 + c0 • x.2 := by
      have hlin := congrArg (fun y ↦ (D y).2) hx
      rw [map_add, Prod.snd_add] at hlin
      have h2b : (D (ContinuousLinearMap.inr ℝ CZ CR x.2)).2 = c0 • x.2 := by
        simpa [ContinuousLinearMap.comp_apply, smul_apply] using DFunLike.congr_fun hD_snd_inr x.2
      rw [show (D (ContinuousLinearMap.inl ℝ CZ CR x.1)).2 = L x.1 from rfl, h2b] at hlin
      exact hlin
    exact Prod.ext h1 h2
  let Dinv : (CZ × CR) →L[ℝ] (CZ × CR) :=
    (ContinuousLinearMap.fst ℝ CZ CR).prod
      (c0⁻¹ • (ContinuousLinearMap.snd ℝ CZ CR - L.comp (ContinuousLinearMap.fst ℝ CZ CR)))
  refine ⟨ContinuousLinearEquiv.equivOfInverse D Dinv (fun x ↦ ?_) (fun y ↦ ?_), rfl⟩
  · apply Prod.ext
    · simp [Dinv, hD_apply]
    · simp [Dinv, hD_apply, smul_smul, inv_mul_cancel₀ hc0_ne]
  · apply Prod.ext
    · simp [Dinv, hD_apply]
    · simp [Dinv, hD_apply, smul_smul, mul_inv_cancel₀ hc0_ne]

/-- Verification lemma: a solution `(z, σ)` of the blow-up integral system with `z₀ ∈ Σ`,
`s * δ < 0`, and `(-s) * (unitScaleAvg g_∥) > 0` avoids `Σ` for `τ ∈ (0, 1]` and matches the
exact disk maximizer. -/
private lemma blowupSolution_is_maximized_extremal {F₀ F₁ F₂ : E → E} {s : ℝ} (hs : s ^ 2 = 1)
    {z₀ : E × StrongDual ℝ E} (hz₀Sig : z₀ ∈ diskSingularLocus F₁ F₂)
    (hhyp : (pbr F₁ F₂ z₀) ^ 2 < (pbr F₀ F₁ z₀) ^ 2 + (pbr F₀ F₂ z₀) ^ 2)
    {δ : ℝ} (hsδ : s * δ < 0)
    {z : C(Icc (0 : ℝ) 1, E × StrongDual ℝ E)} {σ : C(Icc (0 : ℝ) 1, ℝ)}
    (hF₁ : ∀ τ : Icc (0 : ℝ) 1, DifferentiableAt ℝ F₁ (z τ).1)
    (hF₂ : ∀ τ : Icc (0 : ℝ) 1, DifferentiableAt ℝ F₂ (z τ).1)
    (hcont_par : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ blowupGPar F₀ F₁ F₂ s z₀ (z τ) (σ τ)))
    (hcont_perp : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ blowupGPerp F₀ F₁ F₂ s z₀ (z τ) (σ τ)))
    (hz0 : z ⟨0, left_mem_Icc.mpr zero_le_one⟩ = z₀)
    (hode : ∀ τ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r ↦ z (projIcc 0 1 zero_le_one r))
        (δ • diskExtremalField F₀ F₁ F₂ (z (projIcc 0 1 zero_le_one τ))
          (diskBlowupControl F₀ F₁ F₂ s z₀ (σ (projIcc 0 1 zero_le_one τ)))) τ)
    (hσeq : ∀ τ : Icc (0 : ℝ) 1,
      σ τ * unitScaleAvg ⟨fun r ↦ blowupGPar F₀ F₁ F₂ s z₀ (z r) (σ r), hcont_par⟩ τ =
        unitScaleAvg ⟨fun r ↦ blowupGPerp F₀ F₁ F₂ s z₀ (z r) (σ r), hcont_perp⟩ τ)
    (hpar_sign : ∀ τ : Icc (0 : ℝ) 1,
      0 < (-s) * unitScaleAvg ⟨fun r ↦ blowupGPar F₀ F₁ F₂ s z₀ (z r) (σ r), hcont_par⟩ τ)
    {τ : Icc (0 : ℝ) 1} (hτpos : 0 < (τ : ℝ)) :
    z τ ∉ diskSingularLocus F₁ F₂ ∧
      diskBlowupControl F₀ F₁ F₂ s z₀ (σ τ) =
        diskMaximizer (linearHamiltonian F₁ (z τ)) (linearHamiltonian F₂ (z τ)) := by
  set u₀ := diskLimitControl s (pbr F₀ F₁ z₀) (pbr F₀ F₂ z₀) (pbr F₁ F₂ z₀)
  have hu₀_norm : u₀.1 ^ 2 + u₀.2 ^ 2 = 1 :=
    (diskLimitControl_spec' (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) hs hhyp).1
  set γ : ℝ → E × StrongDual ℝ E := fun r ↦ z (projIcc 0 1 zero_le_one r)
  set xPar : ℝ → ℝ := fun r ↦ u₀.1 * linearHamiltonian F₁ (γ r) + u₀.2 * linearHamiltonian F₂ (γ r)
  set xPerp : ℝ → ℝ :=
    fun r ↦ (-u₀.2) * linearHamiltonian F₁ (γ r) + u₀.1 * linearHamiltonian F₂ (γ r)
  let fgPar : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun r ↦ blowupGPar F₀ F₁ F₂ s z₀ (z r) (σ r), hcont_par⟩
  let fgPerp : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun r ↦ blowupGPerp F₀ F₁ F₂ s z₀ (z r) (σ r), hcont_perp⟩
  have hderiv_pair : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt xPar (δ * fgPar (projIcc 0 1 zero_le_one r)) r ∧
      HasDerivAt xPerp (δ * fgPerp (projIcc 0 1 zero_le_one r)) r := by
    intro r hr
    have hd1 := (differentiableAt_linearHamiltonian
      (hF₁ (projIcc 0 1 zero_le_one r))).hasFDerivAt.comp_hasDerivAt r (hode r hr)
    have hd2 := (differentiableAt_linearHamiltonian
      (hF₂ (projIcc 0 1 zero_le_one r))).hasFDerivAt.comp_hasDerivAt r (hode r hr)
    have h1' : HasDerivAt (fun t ↦ linearHamiltonian F₁ (γ t))
        (δ * (-pbr F₀ F₁ (γ r) +
          (diskBlowupControl F₀ F₁ F₂ s z₀ (σ (projIcc 0 1 zero_le_one r))).2 *
            pbr F₁ F₂ (γ r))) r := by
      refine hd1.congr_deriv ?_
      simp only [map_smul, smul_eq_mul, diskExtremalField_def, map_add,
        ← SymplecticForm.poissonBracket_eq_fderiv, SymplecticForm.poissonBracket_self, mul_zero,
        add_zero]
      have hanti01 := SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
        (linearHamiltonian F₀) (linearHamiltonian F₁) (γ r)
      dsimp only [pbr, γ] at hanti01 ⊢
      rw [show strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₁)
          (linearHamiltonian F₀) (z (projIcc 0 1 zero_le_one r)) =
          -strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀)
            (linearHamiltonian F₁) (z (projIcc 0 1 zero_le_one r)) by linarith]
    have h2' : HasDerivAt (fun t ↦ linearHamiltonian F₂ (γ t))
        (δ * (-pbr F₀ F₂ (γ r) -
          (diskBlowupControl F₀ F₁ F₂ s z₀ (σ (projIcc 0 1 zero_le_one r))).1 *
            pbr F₁ F₂ (γ r))) r := by
      refine hd2.congr_deriv ?_
      simp only [map_smul, smul_eq_mul, diskExtremalField_def, map_add,
        ← SymplecticForm.poissonBracket_eq_fderiv, SymplecticForm.poissonBracket_self, mul_zero,
        add_zero]
      have h02 := SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
        (linearHamiltonian F₀) (linearHamiltonian F₂) (γ r)
      have h12 := SymplecticForm.neg_poissonBracket strongDualCotangentSymplecticForm
        (linearHamiltonian F₁) (linearHamiltonian F₂) (γ r)
      dsimp only [pbr, γ] at h02 h12 ⊢
      rw [show strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₂)
          (linearHamiltonian F₀) (γ r) = -pbr F₀ F₂ (γ r) by linarith,
        show strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₂)
          (linearHamiltonian F₁) (γ r) = -pbr F₁ F₂ (γ r) by linarith]; ring
    refine ⟨((h1'.const_mul u₀.1).add (h2'.const_mul u₀.2)).congr_deriv ?_,
      ((h1'.const_mul (-u₀.2)).add (h2'.const_mul u₀.1)).congr_deriv ?_⟩
    · simp only [fgPar, ContinuousMap.coe_mk, blowupGPar, γ, u₀]; ring
    · simp only [fgPerp, ContinuousMap.coe_mk, blowupGPerp, γ, u₀]; ring
  have hH_c (F : E → E) (hF : ∀ t, DifferentiableAt ℝ F (z t).1) :
      Continuous (fun r ↦ linearHamiltonian F (γ r)) :=
    (show ContinuousOn (linearHamiltonian F) (Set.range z) from fun _ ⟨t, ht⟩ ↦
      ht ▸ (differentiableAt_linearHamiltonian (hF t)).continuousAt.continuousWithinAt
    ).comp_continuous (z.continuous.comp continuous_projIcc) fun _ ↦ ⟨_, rfl⟩
  have hγ0 : γ 0 = z₀ := by simpa [γ, projIcc_left] using hz0
  have hsubIoo : Ioo (0 : ℝ) (τ : ℝ) ⊆ Ioo 0 1 := fun r hr ↦ ⟨hr.1, lt_of_lt_of_le hr.2 τ.2.2⟩
  have hftc_eq (f : ℝ → ℝ) (g : C(Icc (0 : ℝ) 1, ℝ)) (hfc : Continuous f) (hf0 : f 0 = 0)
      (hfd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (δ * g (projIcc 0 1 zero_le_one r)) r) :
      f (τ : ℝ) = δ * ((τ : ℝ) * unitScaleAvg g τ) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le τ.2.1 hfc.continuousOn
      (fun r hr ↦ hfd r (hsubIoo hr))
      ((continuous_const.mul (g.continuous.comp continuous_projIcc)).intervalIntegrable 0 τ)
    rw [hf0, sub_zero, intervalIntegral.integral_const_mul] at hftc
    rw [← hftc, ← smul_eq_mul (a := (τ : ℝ)), smul_unitScaleAvg_apply]
  have hxPar_eq : xPar (τ : ℝ) = δ * ((τ : ℝ) * unitScaleAvg fgPar τ) :=
    hftc_eq xPar fgPar
      ((continuous_const.mul (hH_c F₁ hF₁)).add (continuous_const.mul (hH_c F₂ hF₂)))
      (by simp [xPar, hγ0, hz₀Sig.1, hz₀Sig.2]) fun r hr ↦ (hderiv_pair r hr).1
  have hxPerp_eq : xPerp (τ : ℝ) = δ * ((τ : ℝ) * unitScaleAvg fgPerp τ) :=
    hftc_eq xPerp fgPerp
      ((continuous_const.mul (hH_c F₁ hF₁)).add (continuous_const.mul (hH_c F₂ hF₂)))
      (by simp [xPerp, hγ0, hz₀Sig.1, hz₀Sig.2]) fun r hr ↦ (hderiv_pair r hr).2
  have hγτ : γ (τ : ℝ) = z τ := by simp [γ, projIcc_of_mem zero_le_one τ.2]
  have hxPar_pos : 0 < xPar (τ : ℝ) := by
    rw [hxPar_eq]
    have hmul : 0 < ((-s) * δ) * ((-s) * unitScaleAvg fgPar τ) :=
      mul_pos (by linarith) (hpar_sign τ)
    have hprod : ((-s) * δ) * ((-s) * unitScaleAvg fgPar τ) = δ * unitScaleAvg fgPar τ := by
      calc ((-s) * δ) * ((-s) * unitScaleAvg fgPar τ)
          = s ^ 2 * (δ * unitScaleAvg fgPar τ) := by ring
        _ = δ * unitScaleAvg fgPar τ := by rw [hs, one_mul]
    rw [hprod] at hmul
    nlinarith [mul_pos hτpos hmul]
  have hxPerp_rel : xPerp (τ : ℝ) = σ τ * xPar (τ : ℝ) := by
    rw [hxPerp_eq, hxPar_eq, ← hσeq τ]; ring
  set h1 := linearHamiltonian F₁ (z τ)
  set h2 := linearHamiltonian F₂ (z τ)
  have hpar_def : u₀.1 * h1 + u₀.2 * h2 = xPar (τ : ℝ) := by simp [xPar, hγτ, h1, h2]
  have hperp_def : (-u₀.2) * h1 + u₀.1 * h2 = xPerp (τ : ℝ) := by simp [xPerp, hγτ, h1, h2]
  have hh1 : h1 = xPar (τ : ℝ) * (u₀.1 - σ τ * u₀.2) := by
    have : (u₀.1 ^ 2 + u₀.2 ^ 2) * h1 =
        u₀.1 * (u₀.1 * h1 + u₀.2 * h2) - u₀.2 * ((-u₀.2) * h1 + u₀.1 * h2) := by ring
    rw [hu₀_norm, one_mul, hpar_def, hperp_def, hxPerp_rel] at this; linarith
  have hh2 : h2 = xPar (τ : ℝ) * (u₀.2 + σ τ * u₀.1) := by
    have : (u₀.1 ^ 2 + u₀.2 ^ 2) * h2 =
        u₀.2 * (u₀.1 * h1 + u₀.2 * h2) + u₀.1 * ((-u₀.2) * h1 + u₀.1 * h2) := by ring
    rw [hu₀_norm, one_mul, hpar_def, hperp_def, hxPerp_rel] at this; linarith
  have hsq : h1 ^ 2 + h2 ^ 2 = (xPar (τ : ℝ)) ^ 2 * (1 + (σ τ) ^ 2) := by
    rw [hh1, hh2]
    calc _ = (xPar (τ : ℝ)) ^ 2 * ((u₀.1 ^ 2 + u₀.2 ^ 2) * (1 + (σ τ) ^ 2)) := by ring
      _ = _ := by rw [hu₀_norm, one_mul]
  have hsqrt : Real.sqrt (h1 ^ 2 + h2 ^ 2) = xPar (τ : ℝ) * Real.sqrt (1 + (σ τ) ^ 2) := by
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hxPar_pos.le]
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · linarith [show xPar (τ : ℝ) = 0 by rw [← hpar_def]; simp [h1, h2, hmem.1, hmem.2]]
  · ext
    · simp only [diskBlowupControl, diskMaximizer_fst, hsqrt]
      rw [hh1, mul_div_mul_left _ _ hxPar_pos.ne']
    · simp only [diskBlowupControl, diskMaximizer_snd, hsqrt]
      rw [hh2, mul_div_mul_left _ _ hxPar_pos.ne']

/-- Time-rescaling invariance of `blowupResidual`: if `R((z₀, t), (z, σ)) = 0` with image inside
`S`, then for any `lam ∈ [0, 1]`, the rescaled pair `(z(lam ·), σ(lam ·))` solves
`R((z₀, lam * t), ·) = 0`. -/
private lemma blowupResidual_rescale {F₀ F₁ F₂ : E → E} {s : ℝ}
    {S : Set ((E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ)}
    (hS_fz : ContinuousOn (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      diskExtremalField F₀ F₁ F₂ q.2.1 (diskBlowupControl F₀ F₁ F₂ s q.1 q.2.2)) S)
    (hS_par : ContinuousOn (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      blowupGPar F₀ F₁ F₂ s q.1 q.2.1 q.2.2) S)
    (hS_perp : ContinuousOn (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      blowupGPerp F₀ F₁ F₂ s q.1 q.2.1 q.2.2) S)
    {z₀ : E × StrongDual ℝ E} {t : ℝ}
    {z : C(Icc (0 : ℝ) 1, E × StrongDual ℝ E)} {σ : C(Icc (0 : ℝ) 1, ℝ)}
    (hΩt : ∀ τ : Icc (0 : ℝ) 1, (z₀, z τ, σ τ) ∈ S)
    (hRt : blowupResidual F₀ F₁ F₂ s ((z₀, t), (z, σ)) = 0) (lam : Icc (0 : ℝ) 1) :
    let sc : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
      ⟨fun τ ↦ projIcc 0 1 zero_le_one ((lam : ℝ) * τ),
        continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)⟩
    blowupResidual F₀ F₁ F₂ s ((z₀, (lam : ℝ) * t), (z.comp sc, σ.comp sc)) = 0 := by
  intro sc
  have hsc_val (τ : Icc (0 : ℝ) 1) : (sc τ : ℝ) = (lam : ℝ) * (τ : ℝ) := by
    simpa [sc] using congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨mul_nonneg lam.2.1 τ.2.1, by nlinarith [lam.2.1, lam.2.2, τ.2.1, τ.2.2]⟩)
  have hpath : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ (z₀, z τ, σ τ)) :=
    continuous_const.prodMk (z.continuous.prodMk σ.continuous)
  have hfz_cont := hS_fz.comp_continuous hpath hΩt
  have hpar_cont := hS_par.comp_continuous hpath hΩt
  have hperp_cont := hS_perp.comp_continuous hpath hΩt
  have hmk_fz : ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦
      diskExtremalField F₀ F₁ F₂ (z τ) (diskBlowupControl F₀ F₁ F₂ s z₀ (σ τ))) 0 =
      ⟨fun τ ↦ diskExtremalField F₀ F₁ F₂ (z τ) (diskBlowupControl F₀ F₁ F₂ s z₀ (σ τ)),
        hfz_cont⟩ :=
    ContinuousMap.ext fun _ ↦ ContinuousMap.mkD_apply_of_continuous hfz_cont
  have hmk_fz_sc : ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦
      diskExtremalField F₀ F₁ F₂ (z (sc τ)) (diskBlowupControl F₀ F₁ F₂ s z₀ (σ (sc τ)))) 0 =
      ⟨fun τ ↦ diskExtremalField F₀ F₁ F₂ (z (sc τ)) (diskBlowupControl F₀ F₁ F₂ s z₀ (σ (sc τ))),
        hfz_cont.comp sc.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ ContinuousMap.mkD_apply_of_continuous (hfz_cont.comp sc.continuous)
  have hmk_par : ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦
      blowupGPar F₀ F₁ F₂ s z₀ (z τ) (σ τ)) 0 =
      ⟨fun τ ↦ blowupGPar F₀ F₁ F₂ s z₀ (z τ) (σ τ), hpar_cont⟩ :=
    ContinuousMap.ext fun _ ↦ ContinuousMap.mkD_apply_of_continuous hpar_cont
  have hmk_par_sc : ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦
      blowupGPar F₀ F₁ F₂ s z₀ (z (sc τ)) (σ (sc τ))) 0 =
      ⟨fun τ ↦ blowupGPar F₀ F₁ F₂ s z₀ (z (sc τ)) (σ (sc τ)), hpar_cont.comp sc.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ ContinuousMap.mkD_apply_of_continuous (hpar_cont.comp sc.continuous)
  have hmk_perp : ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦
      blowupGPerp F₀ F₁ F₂ s z₀ (z τ) (σ τ)) 0 =
      ⟨fun τ ↦ blowupGPerp F₀ F₁ F₂ s z₀ (z τ) (σ τ), hperp_cont⟩ :=
    ContinuousMap.ext fun _ ↦ ContinuousMap.mkD_apply_of_continuous hperp_cont
  have hmk_perp_sc : ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦
      blowupGPerp F₀ F₁ F₂ s z₀ (z (sc τ)) (σ (sc τ))) 0 =
      ⟨fun τ ↦ blowupGPerp F₀ F₁ F₂ s z₀ (z (sc τ)) (σ (sc τ)), hperp_cont.comp sc.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ ContinuousMap.mkD_apply_of_continuous (hperp_cont.comp sc.continuous)
  apply Prod.ext
  · apply ContinuousMap.ext; intro τ
    have hRt1 := congrArg (fun x : C(Icc (0 : ℝ) 1, _) × C(Icc (0 : ℝ) 1, ℝ) ↦ x.1 (sc τ)) hRt
    simp only [blowupResidual, blowupInput_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
      Prod.fst_zero, ContinuousMap.zero_apply, sub_eq_zero] at hRt1 ⊢
    rw [hmk_fz, ContinuousMap.unitIntervalIntegral_apply] at hRt1
    rw [hmk_fz_sc, ContinuousMap.unitIntervalIntegral_apply]
    rw [sub_eq_iff_eq_add] at hRt1 ⊢
    change z (sc τ) = (((lam : ℝ) * t) • ∫ r in (0 : ℝ)..(τ : ℝ),
        diskExtremalField F₀ F₁ F₂ (z (sc (projIcc 0 1 zero_le_one r)))
          (diskBlowupControl F₀ F₁ F₂ s z₀ (σ (sc (projIcc 0 1 zero_le_one r))))) + z₀
    rw [hRt1]; congr 1
    by_cases hlam : (lam : ℝ) = 0
    · simp [hlam, show (sc τ : ℝ) = 0 by rw [hsc_val, hlam, zero_mul]]
    · have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ diskExtremalField F₀ F₁ F₂ (z (projIcc 0 1 zero_le_one u))
          (diskBlowupControl F₀ F₁ F₂ s z₀ (σ (projIcc 0 1 zero_le_one u))))
        (a := (0 : ℝ)) (b := (τ : ℝ)) hlam
      have hcongr : ∫ r in (0 : ℝ)..(τ : ℝ),
          diskExtremalField F₀ F₁ F₂ (z (sc (projIcc 0 1 zero_le_one r)))
            (diskBlowupControl F₀ F₁ F₂ s z₀ (σ (sc (projIcc 0 1 zero_le_one r)))) =
          ∫ r in (0 : ℝ)..(τ : ℝ),
            diskExtremalField F₀ F₁ F₂ (z (projIcc 0 1 zero_le_one ((lam : ℝ) * r)))
              (diskBlowupControl F₀ F₁ F₂ s z₀ (σ (projIcc 0 1 zero_le_one ((lam : ℝ) * r)))) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [Set.uIcc_of_le τ.2.1] at hr
          simp [sc, projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans τ.2.2⟩]
      rw [hcongr, hcomp, mul_zero, ← hsc_val τ, smul_smul,
        show (lam : ℝ) * t * (lam : ℝ)⁻¹ = t by field_simp [hlam]]
      rfl
  · apply ContinuousMap.ext; intro τ
    have hRt2 := congrArg (fun x : C(Icc (0 : ℝ) 1, _) × C(Icc (0 : ℝ) 1, ℝ) ↦ x.2 (sc τ)) hRt
    simp only [blowupResidual, blowupInput_apply, ContinuousMap.sub_apply,
      ContinuousMap.mul_apply, ContinuousMap.comp_apply, Prod.snd_zero,
      ContinuousMap.zero_apply, sub_eq_zero] at hRt2 ⊢
    rw [hmk_par, hmk_perp, unitScaleAvg_apply, unitScaleAvg_apply] at hRt2
    rw [hmk_par_sc, hmk_perp_sc, unitScaleAvg_apply, unitScaleAvg_apply]
    simp only [ContinuousMap.coe_mk] at hRt2 ⊢
    have hsc_assoc (α : ℝ) (hα : α ∈ Set.uIcc (0 : ℝ) 1) :
        sc (projIcc 0 1 zero_le_one (α * (τ : ℝ))) = projIcc 0 1 zero_le_one (α * (sc τ : ℝ)) := by
      rw [Set.uIcc_of_le zero_le_one] at hα
      apply Subtype.ext
      have hlamτ_le : (lam : ℝ) * (τ : ℝ) ≤ 1 := by
        nlinarith [lam.2.1, lam.2.2, τ.2.1, τ.2.2]
      have hαlamτ_le : α * ((lam : ℝ) * (τ : ℝ)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hlamτ_le hα.1).trans (by linarith [hα.2])
      rw [hsc_val, projIcc_of_mem zero_le_one
        ⟨mul_nonneg hα.1 τ.2.1, by nlinarith [hα.1, hα.2, τ.2.1, τ.2.2]⟩, hsc_val]
      have hp' := congrArg Subtype.val (projIcc_of_mem zero_le_one
        ⟨mul_nonneg hα.1 (mul_nonneg lam.2.1 τ.2.1), hαlamτ_le⟩)
      rw [hp']; ring
    have hI_par : ∫ α in (0 : ℝ)..1,
        blowupGPar F₀ F₁ F₂ s z₀ (z (sc (projIcc 0 1 zero_le_one (α * (τ : ℝ)))))
          (σ (sc (projIcc 0 1 zero_le_one (α * (τ : ℝ))))) =
        ∫ α in (0 : ℝ)..1,
          blowupGPar F₀ F₁ F₂ s z₀ (z (projIcc 0 1 zero_le_one (α * (sc τ : ℝ))))
            (σ (projIcc 0 1 zero_le_one (α * (sc τ : ℝ)))) :=
      intervalIntegral.integral_congr fun α hα ↦ by rw [hsc_assoc α hα]
    have hI_perp : ∫ α in (0 : ℝ)..1,
        blowupGPerp F₀ F₁ F₂ s z₀ (z (sc (projIcc 0 1 zero_le_one (α * (τ : ℝ)))))
          (σ (sc (projIcc 0 1 zero_le_one (α * (τ : ℝ))))) =
        ∫ α in (0 : ℝ)..1,
          blowupGPerp F₀ F₁ F₂ s z₀ (z (projIcc 0 1 zero_le_one (α * (sc τ : ℝ))))
            (σ (projIcc 0 1 zero_le_one (α * (sc τ : ℝ)))) :=
      intervalIntegral.integral_congr fun α hα ↦ by rw [hsc_assoc α hα]
    rw [hI_par, hI_perp]
    exact hRt2

/-- Local open neighborhood `S` of `(zBar, zBar, 0)` on which the blow-up maps are `C^(n+1)`,
`z₀` stays hyperbolic, `F₀, F₁, F₂` are differentiable at `w.1`, and `(-s) * g_∥ > 0`. -/
private lemma exists_blowupDomain {n : ℕ∞} {F₀ F₁ F₂ : E → E} {s : ℝ} (hs : s ^ 2 = 1)
    {zBar : E × StrongDual ℝ E} (hzBar : zBar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    {U_E : Set E} (hU_E : IsOpen U_E) (hzBar_E : zBar.1 ∈ U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E) :
    ∃ S : Set ((E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ),
      IsOpen S ∧ (zBar, zBar, (0 : ℝ)) ∈ S ∧
      ContDiffOn ℝ ((n + 1 : ℕ∞) : ℕ∞ω)
        (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
          diskExtremalField F₀ F₁ F₂ q.2.1 (diskBlowupControl F₀ F₁ F₂ s q.1 q.2.2)) S ∧
      ContDiffOn ℝ ((n + 1 : ℕ∞) : ℕ∞ω)
        (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
          blowupGPar F₀ F₁ F₂ s q.1 q.2.1 q.2.2) S ∧
      ContDiffOn ℝ ((n + 1 : ℕ∞) : ℕ∞ω)
        (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
          blowupGPerp F₀ F₁ F₂ s q.1 q.2.1 q.2.2) S ∧
      (∀ q ∈ S, (pbr F₁ F₂ q.1) ^ 2 < (pbr F₀ F₁ q.1) ^ 2 + (pbr F₀ F₂ q.1) ^ 2 ∧
        DifferentiableAt ℝ F₀ q.2.1.1 ∧ DifferentiableAt ℝ F₁ q.2.1.1 ∧
        DifferentiableAt ℝ F₂ q.2.1.1 ∧ 0 < (-s) * blowupGPar F₀ F₁ F₂ s q.1 q.2.1 q.2.2) := by
  have h1le2 : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 :=
    le_trans (by norm_num) (le_add_left le_rfl)
  have hplus : ((n + 1 : ℕ∞) : WithTop ℕ∞) + 1 = (n : WithTop ℕ∞) + 2 := by
    rw [show ((n + 1 : ℕ∞) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp, add_assoc]; norm_num
  have hF₀_at := hF₀.contDiffAt (hU_E.mem_nhds hzBar_E)
  have hF₁_at := hF₁.contDiffAt (hU_E.mem_nhds hzBar_E)
  have hF₂_at := hF₂.contDiffAt (hU_E.mem_nhds hzBar_E)
  have hmaps_at := contDiffAt_blowupMaps (n := n + 1) hs
    (hplus.symm ▸ hF₀_at) (hplus.symm ▸ hF₁_at) (hplus.symm ▸ hF₂_at)
    (hplus.symm ▸ hF₀_at) (hplus.symm ▸ hF₁_at) (hplus.symm ▸ hF₂_at) hzBar.2 (σ := 0)
  have hUE_z0 : ∀ᶠ q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ in 𝓝 (zBar, zBar, 0),
      q.1.1 ∈ U_E ∧ q.2.1.1 ∈ U_E := by
    have hp1 : ContinuousAt (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦ q.1.1)
        (zBar, zBar, 0) := continuousAt_fst.comp continuousAt_fst
    have hp2 : ContinuousAt (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦ q.2.1.1)
        (zBar, zBar, 0) := continuousAt_fst.comp (continuousAt_fst.comp continuousAt_snd)
    exact (hp1.eventually (hU_E.mem_nhds hzBar_E)).and (hp2.eventually (hU_E.mem_nhds hzBar_E))
  have hhyp_open : ∀ᶠ q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ in 𝓝 (zBar, zBar, 0),
      (pbr F₁ F₂ q.1) ^ 2 < (pbr F₀ F₁ q.1) ^ 2 + (pbr F₀ F₂ q.1) ^ 2 := by
    have hfst : ContinuousAt (Prod.fst : (E × StrongDual ℝ E) × _ → E × StrongDual ℝ E)
        (zBar, zBar, (0 : ℝ)) := continuousAt_fst
    have ha := (contDiffAt_poissonBracket_linearHamiltonian (n := 0)
      (hF₀_at.of_le h1le2) (hF₁_at.of_le h1le2)).continuousAt.comp hfst
    have hb := (contDiffAt_poissonBracket_linearHamiltonian (n := 0)
      (hF₀_at.of_le h1le2) (hF₂_at.of_le h1le2)).continuousAt.comp hfst
    have hh := (contDiffAt_poissonBracket_linearHamiltonian (n := 0)
      (hF₁_at.of_le h1le2) (hF₂_at.of_le h1le2)).continuousAt.comp hfst
    have hpos : 0 < (pbr F₀ F₁ zBar) ^ 2 + (pbr F₀ F₂ zBar) ^ 2 - (pbr F₁ F₂ zBar) ^ 2 := by
      linarith [hzBar.2]
    filter_upwards [(((ha.pow 2).add (hb.pow 2)).sub (hh.pow 2)).eventually
      (Ioi_mem_nhds hpos)] with q hq
    have hq' : 0 < (pbr F₀ F₁ q.1) ^ 2 + (pbr F₀ F₂ q.1) ^ 2 - (pbr F₁ F₂ q.1) ^ 2 := hq
    linarith
  have hpar_pos_at : 0 < (-s) * blowupGPar F₀ F₁ F₂ s zBar zBar 0 := by
    rw [blowupGPar_self_zero hs hzBar.2]
    have hrad := Real.sqrt_pos.mpr (by linarith [hzBar.2] :
      0 < (pbr F₀ F₁ zBar) ^ 2 + (pbr F₀ F₂ zBar) ^ 2 - (pbr F₁ F₂ zBar) ^ 2)
    nlinarith [hs]
  have hpar_pos_ev : ∀ᶠ q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ in 𝓝 (zBar, zBar, 0),
      0 < (-s) * blowupGPar F₀ F₁ F₂ s q.1 q.2.1 q.2.2 :=
    (continuousAt_const.mul hmaps_at.2.1.continuousAt).eventually (Ioi_mem_nhds hpar_pos_at)
  obtain ⟨S, hSsub, hSopen, hSbase⟩ := mem_nhds_iff.mp (hUE_z0.and (hhyp_open.and hpar_pos_ev))
  have hcd (q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ) (hq : q ∈ S) :=
    contDiffAt_blowupMaps (n := n + 1) hs
      (hplus.symm ▸ hF₀.contDiffAt (hU_E.mem_nhds (hSsub hq).1.1))
      (hplus.symm ▸ hF₁.contDiffAt (hU_E.mem_nhds (hSsub hq).1.1))
      (hplus.symm ▸ hF₂.contDiffAt (hU_E.mem_nhds (hSsub hq).1.1))
      (hplus.symm ▸ hF₀.contDiffAt (hU_E.mem_nhds (hSsub hq).1.2))
      (hplus.symm ▸ hF₁.contDiffAt (hU_E.mem_nhds (hSsub hq).1.2))
      (hplus.symm ▸ hF₂.contDiffAt (hU_E.mem_nhds (hSsub hq).1.2)) (hSsub hq).2.1 (σ := q.2.2)
  refine ⟨S, hSopen, hSbase, fun q hq ↦ (hcd q hq).1.contDiffWithinAt,
    fun q hq ↦ (hcd q hq).2.1.contDiffWithinAt, fun q hq ↦ (hcd q hq).2.2.contDiffWithinAt,
    fun q hq ↦ ⟨(hSsub hq).2.1,
      ((hF₀.contDiffAt (hU_E.mem_nhds (hSsub hq).1.2)).of_le h1le2).differentiableAt one_ne_zero,
      ((hF₁.contDiffAt (hU_E.mem_nhds (hSsub hq).1.2)).of_le h1le2).differentiableAt one_ne_zero,
      ((hF₂.contDiffAt (hU_E.mem_nhds (hSsub hq).1.2)).of_le h1le2).differentiableAt one_ne_zero,
      (hSsub hq).2.2⟩⟩

/-- Verification helper for `exists_contDiffOn_diskSeparatrix`: once
`Φ (z₀, lam * t) = (ψ (z₀, t)).1 lam` holds for the implicit blow-up solution `ψ`, every point
with `z₀ ∈ Σ` and `s * t < 0` avoids `Σ` and solves the maximized Hamiltonian ODE. -/
private lemma diskSeparatrix_ode_of_rescaled {F₀ F₁ F₂ : E → E} {p0 s : ℝ} (hs : s ^ 2 = 1)
    {S : Set ((E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ)}
    (hS_fz : ContinuousOn (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      diskExtremalField F₀ F₁ F₂ q.2.1 (diskBlowupControl F₀ F₁ F₂ s q.1 q.2.2)) S)
    (hS_par : ContinuousOn (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      blowupGPar F₀ F₁ F₂ s q.1 q.2.1 q.2.2) S)
    (hS_perp : ContinuousOn (fun q : (E × StrongDual ℝ E) × (E × StrongDual ℝ E) × ℝ ↦
      blowupGPerp F₀ F₁ F₂ s q.1 q.2.1 q.2.2) S)
    (hSprop : ∀ q ∈ S, (pbr F₁ F₂ q.1) ^ 2 < (pbr F₀ F₁ q.1) ^ 2 + (pbr F₀ F₂ q.1) ^ 2 ∧
      DifferentiableAt ℝ F₀ q.2.1.1 ∧ DifferentiableAt ℝ F₁ q.2.1.1 ∧
      DifferentiableAt ℝ F₂ q.2.1.1 ∧ 0 < (-s) * blowupGPar F₀ F₁ F₂ s q.1 q.2.1 q.2.2)
    {ψ : (E × StrongDual ℝ E) × ℝ →
      C(Icc (0 : ℝ) 1, E × StrongDual ℝ E) × C(Icc (0 : ℝ) 1, ℝ)}
    {Φ : (E × StrongDual ℝ E) × ℝ → E × StrongDual ℝ E} {ε : ℝ} {z₀ : E × StrongDual ℝ E}
    (hz₀Sig : z₀ ∈ diskSingularLocus F₁ F₂)
    (hres : ∀ t ∈ Ioo (-ε) ε, blowupResidual F₀ F₁ F₂ s ((z₀, t), ψ (z₀, t)) = 0 ∧
      ∀ τ : Icc (0 : ℝ) 1, (z₀, (ψ (z₀, t)).1 τ, (ψ (z₀, t)).2 τ) ∈ S)
    (hscale : ∀ t ∈ Ioo (-ε) ε, ∀ lam : Icc (0 : ℝ) 1, Φ (z₀, (lam : ℝ) * t) = (ψ (z₀, t)).1 lam)
    {t : ℝ} (ht : t ∈ Ioo (-ε) ε) (hst : s * t < 0) :
    Φ (z₀, t) ∉ diskSingularLocus F₁ F₂ ∧
      HasDerivAt (fun r ↦ Φ (z₀, r))
        (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (Φ (z₀, t))) t := by
  have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hst; exact lt_irrefl 0 hst
  obtain ⟨t₁, ht₁_mem, hst₁, hlam_pos, hlam_lt1⟩ :
      ∃ t₁ ∈ Ioo (-ε) ε, s * t₁ < 0 ∧ 0 < t / t₁ ∧ t / t₁ < 1 := by
    rcases lt_or_gt_of_ne ht_ne with htneg | htpos
    · refine ⟨(t - ε) / 2, ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, ?_,
        div_pos_of_neg_of_neg htneg (by linarith [ht.1, ht.2]),
        (div_lt_one_of_neg (by linarith [ht.1, ht.2])).2 (by linarith [ht.1, ht.2])⟩
      have hspos : 0 < s := by nlinarith
      nlinarith [ht.1, ht.2]
    · refine ⟨(t + ε) / 2, ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, ?_,
        div_pos htpos (by linarith [ht.1, ht.2]),
        (div_lt_one (by linarith [ht.1, ht.2])).2 (by linarith [ht.1, ht.2])⟩
      have hsneg : s < 0 := by nlinarith
      nlinarith [ht.1, ht.2]
  have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hst₁; exact lt_irrefl 0 hst₁
  let lam₀ : Icc (0 : ℝ) 1 := ⟨t / t₁, hlam_pos.le, hlam_lt1.le⟩
  have ⟨hR1, hΩ1⟩ := hres t₁ ht₁_mem
  set z := (ψ (z₀, t₁)).1
  set σ := (ψ (z₀, t₁)).2
  have hpath : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ (z₀, z τ, σ τ)) :=
    continuous_const.prodMk (z.continuous.prodMk σ.continuous)
  have hfz_cont := hS_fz.comp_continuous hpath hΩ1
  have hpar_cont := hS_par.comp_continuous hpath hΩ1
  have hperp_cont := hS_perp.comp_continuous hpath hΩ1
  have hmk_fz : ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦
      diskExtremalField F₀ F₁ F₂ (z τ) (diskBlowupControl F₀ F₁ F₂ s z₀ (σ τ))) 0 =
      ⟨_, hfz_cont⟩ :=
    ContinuousMap.ext fun _ ↦ ContinuousMap.mkD_apply_of_continuous hfz_cont
  have hmk_par : ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦
      blowupGPar F₀ F₁ F₂ s z₀ (z τ) (σ τ)) 0 = ⟨_, hpar_cont⟩ :=
    ContinuousMap.ext fun _ ↦ ContinuousMap.mkD_apply_of_continuous hpar_cont
  have hmk_perp : ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦
      blowupGPerp F₀ F₁ F₂ s z₀ (z τ) (σ τ)) 0 = ⟨_, hperp_cont⟩ :=
    ContinuousMap.ext fun _ ↦ ContinuousMap.mkD_apply_of_continuous hperp_cont
  have hz_picard (τ : Icc (0 : ℝ) 1) : z τ = z₀ + t₁ • ∫ r in (0 : ℝ)..(τ : ℝ),
      diskExtremalField F₀ F₁ F₂ (z (projIcc 0 1 zero_le_one r))
        (diskBlowupControl F₀ F₁ F₂ s z₀ (σ (projIcc 0 1 zero_le_one r))) := by
    have h := congrArg (fun x : C(Icc (0 : ℝ) 1, _) × C(Icc (0 : ℝ) 1, ℝ) ↦ x.1 τ) hR1
    simp only [blowupResidual, blowupInput_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, ContinuousMap.smul_apply, Prod.fst_zero,
      ContinuousMap.zero_apply, sub_eq_zero] at h
    rw [hmk_fz, ContinuousMap.unitIntervalIntegral_apply] at h
    dsimp only [ContinuousMap.coe_mk, Function.comp_apply] at h
    rw [sub_eq_iff_eq_add] at h; rw [h, add_comm]
  have hz_ode (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun r ↦ z (projIcc 0 1 zero_le_one r))
        (t₁ • diskExtremalField F₀ F₁ F₂ (z (projIcc 0 1 zero_le_one τ))
          (diskBlowupControl F₀ F₁ F₂ s z₀ (σ (projIcc 0 1 zero_le_one τ)))) τ := by
    have hderiv :=
      (((hfz_cont.comp (continuous_projIcc (h := zero_le_one))).integral_hasStrictDerivAt
        0 τ).hasDerivAt.const_smul t₁).const_add z₀
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with r hr
    simpa [projIcc_of_mem zero_le_one hr] using hz_picard ⟨r, hr⟩
  have hσeq (τ : Icc (0 : ℝ) 1) :
      σ τ * unitScaleAvg ⟨fun r ↦ blowupGPar F₀ F₁ F₂ s z₀ (z r) (σ r), hpar_cont⟩ τ =
        unitScaleAvg ⟨fun r ↦ blowupGPerp F₀ F₁ F₂ s z₀ (z r) (σ r), hperp_cont⟩ τ := by
    have h := congrArg (fun x : C(Icc (0 : ℝ) 1, _) × C(Icc (0 : ℝ) 1, ℝ) ↦ x.2 τ) hR1
    simp only [blowupResidual, blowupInput_apply, ContinuousMap.sub_apply,
      ContinuousMap.mul_apply, Prod.snd_zero, ContinuousMap.zero_apply, sub_eq_zero] at h
    rw [hmk_par, hmk_perp] at h
    exact h
  have hpar_sign (τ : Icc (0 : ℝ) 1) :
      0 < (-s) * unitScaleAvg ⟨fun r ↦ blowupGPar F₀ F₁ F₂ s z₀ (z r) (σ r), hpar_cont⟩ τ := by
    rw [unitScaleAvg_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_pos zero_lt_one
      (continuous_const.mul (hpar_cont.comp (continuous_projIcc.comp
        (continuous_id.mul continuous_const)))).continuousOn
      (fun _ _ ↦ (hSprop _ (hΩ1 _)).2.2.2.2.le) ⟨0, left_mem_Icc.mpr zero_le_one,
        (hSprop _ (hΩ1 _)).2.2.2.2⟩
  have hmax := blowupSolution_is_maximized_extremal hs hz₀Sig
    (hSprop _ (hΩ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩)).1 hst₁
    (fun τ ↦ (hSprop _ (hΩ1 τ)).2.2.1) (fun τ ↦ (hSprop _ (hΩ1 τ)).2.2.2.1)
    hpar_cont hperp_cont (by simpa using hz_picard ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    hz_ode hσeq hpar_sign (τ := lam₀) hlam_pos
  have hΦ_eq_lam : Φ (z₀, t) = z lam₀ := by
    simpa [lam₀, div_mul_cancel₀ t ht₁_ne] using hscale t₁ ht₁_mem lam₀
  refine ⟨hΦ_eq_lam.symm ▸ hmax.1, ?_⟩
  have hΦ_ev : (fun r : ℝ ↦ Φ (z₀, r)) =ᶠ[𝓝 t] fun r ↦ z (projIcc 0 1 zero_le_one (r / t₁)) := by
    filter_upwards [(continuousAt_id.div_const t₁).eventually (Ioo_mem_nhds hlam_pos hlam_lt1)]
      with r hr
    let lamr : Icc (0 : ℝ) 1 := ⟨r / t₁, hr.1.le, hr.2.le⟩
    simpa [lamr, div_mul_cancel₀ r ht₁_ne, projIcc_of_mem zero_le_one lamr.2] using
      hscale t₁ ht₁_mem lamr
  have hd_comp : HasDerivAt (fun r : ℝ ↦ z (projIcc 0 1 zero_le_one (r / t₁)))
      (diskExtremalField F₀ F₁ F₂ (z lam₀) (diskBlowupControl F₀ F₁ F₂ s z₀ (σ lam₀))) t := by
    have hd2 : HasDerivAt (fun r : ℝ ↦ r / t₁) t₁⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const t₁⁻¹
    refine ((hz_ode (t / t₁) ⟨hlam_pos, hlam_lt1⟩).scomp t hd2).congr_deriv ?_
    rw [projIcc_of_mem zero_le_one lam₀.2, smul_smul, inv_mul_cancel₀ ht₁_ne, one_smul]
  rw [hΦ_eq_lam, hamiltonianVectorField_diskMaxHamiltonian_of_notMem hmax.1
    (hSprop _ (hΩ1 lam₀)).2.1 (hSprop _ (hΩ1 lam₀)).2.2.1 (hSprop _ (hΩ1 lam₀)).2.2.2.1, ← hmax.2]
  exact hd_comp.congr_of_eventuallyEq hΦ_ev

/-- **Smooth incoming and outgoing separatrices from `Σ₋`.**
Around any point `z̄ ∈ Σ₋` of a `C^(n+2)` control-affine disk system (`n : ℕ∞`, including `n = ⊤`)
defined on an open neighborhood `U_E` of `z̄.1`, for `s = -1` (outgoing, `t > 0`) and `s = 1`
(incoming, `t < 0`), there exist an open neighborhood `U` of `z̄`, a horizon `ε > 0`, and a
`C^(n+1)` map `Φ : (E × StrongDual ℝ E) × ℝ → E × StrongDual ℝ E` on `U × (-ε, ε)` such that for
every `z₀ ∈ U ∩ Σ`:
1. `Φ (z₀, 0) = z₀`;
2. `HasDerivAt (fun t ↦ Φ (z₀, t)) (diskExtremalField F₀ F₁ F₂ z₀ u₀) 0` where
   `u₀ = diskLimitControl s (H₀₁ z₀) (H₀₂ z₀) (H₁₂ z₀)` (`u_-(z₀)` for `s = 1`, `u_+(z₀)` for
   `s = -1`);
3. for every `t ∈ (-ε, ε)` with `s * t < 0` (i.e., `t ∈ (0, ε)` when `s = -1` and `t ∈ (-ε, 0)` when
   `s = 1`), `Φ (z₀, t) ∉ Σ` and `t ↦ Φ (z₀, t)` solves the maximized Hamiltonian ODE
   `d/dt Φ(z₀, t) = X_{H^{max}}(Φ(z₀, t))`. -/
theorem exists_contDiffOn_diskSeparatrix {n : ℕ∞} {F₀ F₁ F₂ : E → E} {p0 : ℝ} {s : ℝ}
    (hs : s ^ 2 = 1) {zBar : E × StrongDual ℝ E} (hzBar : zBar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    {U_E : Set E} (hU_E : IsOpen U_E) (hzBar_E : zBar.1 ∈ U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E) :
    ∃ (Φ : (E × StrongDual ℝ E) × ℝ → E × StrongDual ℝ E)
      (U : Set (E × StrongDual ℝ E)) (ε : ℝ),
      IsOpen U ∧ zBar ∈ U ∧ 0 < ε ∧
      ContDiffOn ℝ (n + 1 : ℕ∞ω) Φ (U ×ˢ Ioo (-ε) ε) ∧
      (∀ z₀ ∈ U, Φ (z₀, 0) = z₀) ∧
      (∀ z₀ ∈ U, HasDerivAt (fun t ↦ Φ (z₀, t))
        (diskExtremalField F₀ F₁ F₂ z₀
          (diskLimitControl s
            (strongDualCotangentSymplecticForm.poissonBracket
              (linearHamiltonian F₀) (linearHamiltonian F₁) z₀)
            (strongDualCotangentSymplecticForm.poissonBracket
              (linearHamiltonian F₀) (linearHamiltonian F₂) z₀)
            (strongDualCotangentSymplecticForm.poissonBracket
              (linearHamiltonian F₁) (linearHamiltonian F₂) z₀))) 0) ∧
      (∀ z₀ ∈ U ∩ diskSingularLocus F₁ F₂, ∀ t ∈ Ioo (-ε) ε, s * t < 0 →
        Φ (z₀, t) ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ Φ (z₀, r))
          (strongDualCotangentSymplecticForm.hamiltonianVectorField
            (diskMaxHamiltonian F₀ F₁ F₂ p0) (Φ (z₀, t))) t) := by
  let Z := E × StrongDual ℝ E
  let CZ := C(Icc (0 : ℝ) 1, Z)
  let CR := C(Icc (0 : ℝ) 1, ℝ)
  obtain ⟨S, hSopen, hSbase, hS_fz, hS_par, hS_perp, hSprop⟩ :=
    exists_blowupDomain (n := n) hs hzBar hU_E hzBar_E hF₀ hF₁ hF₂
  let R := blowupResidual F₀ F₁ F₂ s
  let u0 : (Z × ℝ) × (CZ × CR) := ((zBar, 0), (ContinuousMap.const _ zBar, 0))
  let Ω : Set ((Z × ℝ) × (CZ × CR)) := {p | ∀ τ : Icc (0 : ℝ) 1, (p.1.1, p.2.1 τ, p.2.2 τ) ∈ S}
  have hΩopen : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun p hp ↦ by
    filter_upwards [(blowupInput (E := E)).continuous.continuousAt.eventually
      (ContinuousMap.eventually_mapsTo isCompact_univ hSopen fun τ _ ↦ by
        simpa [blowupInput_apply] using hp τ)] with q hq τ
    simpa [blowupInput_apply] using hq (mem_univ τ)
  have hu0Ω : u0 ∈ Ω := fun _ ↦ hSbase
  have hR_on : ContDiffOn ℝ ((n + 1 : ℕ∞) : ℕ∞ω) R Ω := fun p hp ↦
    (contDiffAt_blowupResidual (n := n + 1) hSopen hS_fz hS_par hS_perp hp).contDiffWithinAt
  have hR_at : ContDiffAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω) R u0 := hR_on.contDiffAt (hΩopen.mem_nhds hu0Ω)
  have hn1 : ((n + 1 : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  have h1le : (1 : ℕ∞ω) ≤ ((n + 1 : ℕ∞) : ℕ∞ω) := by exact_mod_cast le_add_left (le_refl 1)
  have hinv := isInvertible_fderiv_blowupResidual_path hs hzBar.2 hSopen hSbase
    (hS_fz.of_le h1le) (hS_par.of_le h1le) (hS_perp.of_le h1le)
  have hR_base : R u0 = 0 := blowupResidual_const_zero hs hzBar.2
  let ψ : (Z × ℝ) → (CZ × CR) := hR_at.implicitFunction hn1 hinv
  obtain ⟨W0, hW0open, hbaseW0, hψ_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hR_on hΩopen hu0Ω hn1 hinv
  have hψ_at : ContDiffAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω) ψ (zBar, 0) :=
    hψ_cd.contDiffAt (hW0open.mem_nhds hbaseW0)
  have hψ_self : ψ (zBar, 0) = (ContinuousMap.const _ zBar, 0) :=
    hR_at.implicitFunction_apply_self hn1 hinv
  have hψ_eq : ∀ᶠ p in 𝓝 (zBar, (0 : ℝ)), R (p, ψ p) = 0 :=
    (hR_at.eventually_apply_implicitFunction hn1 hinv).mono fun _ hp ↦ hp.trans hR_base
  have hψ_Ω : ∀ᶠ p in 𝓝 (zBar, (0 : ℝ)), (p, ψ p) ∈ Ω := by
    have hmem : ((zBar, (0 : ℝ)), ψ (zBar, 0)) ∈ Ω := by rw [hψ_self]; exact hu0Ω
    exact (continuousAt_id.prodMk hψ_at.continuousAt).eventually (hΩopen.mem_nhds hmem)
  have huniq : ∀ᶠ v : (Z × ℝ) × (CZ × CR) in 𝓝 u0, R v = 0 ↔ ψ v.1 = v.2 := by
    filter_upwards [hR_at.eventually_apply_eq_iff_implicitFunction hn1 hinv] with v hv
    rw [← hR_base]; exact hv
  obtain ⟨ρu, hρu_pos, hρu_ball⟩ := Metric.mem_nhds_iff.mp huniq
  have hψ_near : ∀ᶠ p : Z × ℝ in 𝓝 (zBar, 0),
      dist p (zBar, 0) < ρu ∧ dist (ψ p) (ContinuousMap.const _ zBar, (0 : CR)) < ρu := by
    have h1 : ∀ᶠ p : Z × ℝ in 𝓝 (zBar, 0), dist p (zBar, 0) < ρu :=
      Metric.ball_mem_nhds (zBar, 0) hρu_pos
    exact h1.and (hψ_at.continuousAt.eventually
      (by rw [hψ_self]; exact Metric.ball_mem_nhds _ hρu_pos))
  have hW0_ev : ∀ᶠ p : Z × ℝ in 𝓝 (zBar, 0), p ∈ W0 := hW0open.mem_nhds hbaseW0
  obtain ⟨U0, hU0_nhds, V0, hV0_nhds, hUV_sub⟩ := mem_nhds_prod_iff.mp
    (hW0_ev.and (hψ_eq.and (hψ_Ω.and hψ_near)))
  obtain ⟨U, hUsub, hUopen, hzBarU⟩ := mem_nhds_iff.mp hU0_nhds
  obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.mp hV0_nhds
  have hrect : ∀ z₀ ∈ U, ∀ t ∈ Ioo (-ε) ε,
      (z₀, t) ∈ W0 ∧ R ((z₀, t), ψ (z₀, t)) = 0 ∧ ((z₀, t), ψ (z₀, t)) ∈ Ω ∧
      dist (z₀, t) (zBar, 0) < ρu ∧
      dist (ψ (z₀, t)) (ContinuousMap.const _ zBar, (0 : CR)) < ρu := fun z₀ hz₀ t ht ↦
    hUV_sub ⟨hUsub hz₀, hεball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)⟩
  let τ1 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let Φ : Z × ℝ → Z := fun p ↦ (ψ p).1 τ1
  have hΦ_cd : ContDiffOn ℝ (n + 1 : ℕ∞ω) Φ (U ×ˢ Ioo (-ε) ε) := by
    have hsub : U ×ˢ Ioo (-ε) ε ⊆ W0 := fun p hp ↦ (hrect p.1 hp.1 p.2 hp.2).1
    have hcomp := (((ContinuousMap.evalCLM ℝ τ1).comp (ContinuousLinearMap.fst ℝ CZ CR)).contDiff
      (n := ((n + 1 : ℕ∞) : ℕ∞ω))).comp_contDiffOn (hψ_cd.mono hsub)
    exact (show ((n + 1 : ℕ∞) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp) ▸ hcomp
  have hscale (z₀) (hz₀ : z₀ ∈ U) (t) (ht : t ∈ Ioo (-ε) ε) (lam : Icc (0 : ℝ) 1) :
      Φ (z₀, (lam : ℝ) * t) = (ψ (z₀, t)).1 lam := by
    have hinfo := hrect z₀ hz₀ t ht
    let sc : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
      ⟨fun τ ↦ projIcc 0 1 zero_le_one ((lam : ℝ) * τ),
        continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)⟩
    have hRL := blowupResidual_rescale hS_fz.continuousOn hS_par.continuousOn hS_perp.continuousOn
      hinfo.2.2.1 hinfo.2.1 lam
    have hdist_p : dist (z₀, (lam : ℝ) * t) (zBar, (0 : ℝ)) < ρu := by
      have hp := hinfo.2.2.2.1; rw [Prod.dist_eq, max_lt_iff] at hp ⊢
      refine ⟨hp.1, ?_⟩; rw [Real.dist_eq, sub_zero] at hp ⊢
      calc |(lam : ℝ) * t| = (lam : ℝ) * |t| := by rw [abs_mul, abs_of_nonneg lam.2.1]
        _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right lam.2.2 (abs_nonneg t)
        _ < ρu := by simpa using hp.2
    have hdist_x : dist ((ψ (z₀, t)).1.comp sc, (ψ (z₀, t)).2.comp sc)
        (ContinuousMap.const _ zBar, (0 : CR)) < ρu := by
      have hx := hinfo.2.2.2.2; rw [Prod.dist_eq, max_lt_iff] at hx ⊢
      exact ⟨(ContinuousMap.dist_lt_iff hρu_pos).2 fun τ ↦
          (ContinuousMap.dist_apply_le_dist (sc τ)).trans_lt hx.1,
        (ContinuousMap.dist_lt_iff hρu_pos).2 fun τ ↦
          (ContinuousMap.dist_apply_le_dist (sc τ)).trans_lt hx.2⟩
    have hψ_eqL := (hρu_ball
      (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hdist_p, hdist_x⟩)).mp hRL
    change (ψ (z₀, (lam : ℝ) * t)).1 τ1 = (ψ (z₀, t)).1 lam
    rw [hψ_eqL]
    have hsc1 : sc τ1 = lam := Subtype.ext (by simp [sc, τ1, projIcc_of_mem zero_le_one lam.2])
    change (ψ (z₀, t)).1 (sc τ1) = (ψ (z₀, t)).1 lam; rw [hsc1]
  refine ⟨Φ, U, ε, hUopen, hzBarU, hεpos, hΦ_cd, ?_, ?_, ?_⟩
  · intro z₀ hz₀
    have h0 := congrArg (fun x : CZ × CR ↦ x.1 τ1) (hrect z₀ hz₀ 0 (by simp [hεpos])).2.1
    change (ψ (z₀, 0)).1 τ1 - z₀ - (0 : ℝ) • _ = 0 at h0
    simpa [sub_eq_zero] using h0
  · intro z₀ hz₀
    have hinfo0 := hrect z₀ hz₀ 0 (by simp [hεpos])
    have hz0_const : (ψ (z₀, 0)).1 = ContinuousMap.const _ z₀ := ContinuousMap.ext fun τ ↦ by
      have h := congrArg (fun x : CZ × CR ↦ x.1 τ) hinfo0.2.1
      change (ψ (z₀, 0)).1 τ - z₀ - (0 : ℝ) • _ = 0 at h; simpa [sub_eq_zero] using h
    have hσ0_zero : (ψ (z₀, 0)).2 = 0 := by
      have hR_zero := blowupResidual_const_zero hs
        (hSprop _ (hinfo0.2.2.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩)).1
      have hdist_x : dist (ContinuousMap.const (Icc (0 : ℝ) 1) z₀, (0 : CR))
          (ContinuousMap.const _ zBar, (0 : CR)) < ρu := by
        have hp := hinfo0.2.2.2.1; rw [Prod.dist_eq, max_lt_iff] at hp ⊢
        exact ⟨(ContinuousMap.dist_lt_iff hρu_pos).2 fun _ ↦ by simpa using hp.1,
          by simpa using hρu_pos⟩
      exact congrArg Prod.snd ((hρu_ball
        (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨hinfo0.2.2.2.1, hdist_x⟩)).mp hR_zero)
    let F_int : ℝ → Z := fun t ↦ (ContinuousMap.unitIntervalIntegral (ContinuousMap.mkD (fun τ ↦
      diskExtremalField F₀ F₁ F₂ ((ψ (z₀, t)).1 τ)
        (diskBlowupControl F₀ F₁ F₂ s z₀ ((ψ (z₀, t)).2 τ))) 0)) τ1
    have hΦ_eq_ev : (fun t ↦ Φ (z₀, t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ z₀ + t • F_int t := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hεpos) hεpos] with t ht
      have h1 := congrArg (fun x : CZ × CR ↦ x.1 τ1) (hrect z₀ hz₀ t ht).2.1
      simp only [R, blowupResidual, blowupInput_apply] at h1
      change Φ (z₀, t) - z₀ - t • F_int t = 0 at h1
      rw [sub_eq_zero, sub_eq_iff_eq_add] at h1; rw [h1, add_comm]
    have hF_int_cont : ContinuousAt F_int 0 := by
      have hpair : ContDiffAt ℝ (1 : ℕ∞ω) (fun t : ℝ ↦ (z₀, t)) 0 :=
        (contDiffAt_const (c := z₀)).prodMk contDiffAt_id
      have hψ_at0 : ContDiffAt ℝ (1 : ℕ∞ω) ψ (z₀, 0) :=
        (hψ_cd.contDiffAt (hW0open.mem_nhds hinfo0.1)).of_le h1le
      have hcomp_in : ContDiffAt ℝ (1 : ℕ∞ω) (fun t : ℝ ↦ blowupInput ((z₀, t), ψ (z₀, t))) 0 :=
        (blowupInput (E := E)).contDiff.contDiffAt.comp (0 : ℝ)
          (hpair.prodMk (hψ_at0.comp 0 hpair))
      have hmk_cd := (ContinuousMap.contDiffAt_mkD_comp 1 hSopen (hS_fz.of_le h1le)
        (fun τ ↦ by simpa [blowupInput_apply] using hinfo0.2.2.1 τ) 0).comp 0 hcomp_in
      have hcd := ((ContinuousMap.evalCLM ℝ τ1).contDiff (n := (1 : ℕ∞ω))).comp_contDiffAt 0
        (((ContinuousMap.unitIntervalIntegral : CZ →L[ℝ] CZ).contDiff
          (n := (1 : ℕ∞ω))).comp_contDiffAt 0 hmk_cd)
      simpa only [F_int, Function.comp_def, ContinuousMap.evalCLM_apply, blowupInput_apply] using
        hcd.continuousAt
    have hF_int_0 : F_int 0 = diskExtremalField F₀ F₁ F₂ z₀
        (diskLimitControl s (pbr F₀ F₁ z₀) (pbr F₀ F₂ z₀) (pbr F₁ F₂ z₀)) := by
      have hfn : (fun τ : Icc (0 : ℝ) 1 ↦ diskExtremalField F₀ F₁ F₂ ((ψ (z₀, 0)).1 τ)
            (diskBlowupControl F₀ F₁ F₂ s z₀ ((ψ (z₀, 0)).2 τ))) =
          fun _ ↦ diskExtremalField F₀ F₁ F₂ z₀
            (diskLimitControl s (pbr F₀ F₁ z₀) (pbr F₀ F₂ z₀) (pbr F₁ F₂ z₀)) := by
        funext τ; rw [hz0_const, hσ0_zero]
        change diskExtremalField F₀ F₁ F₂ z₀ (diskBlowupControl F₀ F₁ F₂ s z₀ 0) = _
        simp [diskBlowupControl]
      have hconst_mk : ContinuousMap.mkD (fun τ : Icc (0 : ℝ) 1 ↦
            diskExtremalField F₀ F₁ F₂ ((ψ (z₀, 0)).1 τ)
              (diskBlowupControl F₀ F₁ F₂ s z₀ ((ψ (z₀, 0)).2 τ))) 0 =
          ContinuousMap.const _ (diskExtremalField F₀ F₁ F₂ z₀
            (diskLimitControl s (pbr F₀ F₁ z₀) (pbr F₀ F₂ z₀) (pbr F₁ F₂ z₀))) := by
        rw [hfn]
        exact ContinuousMap.ext fun _ ↦ ContinuousMap.mkD_apply_of_continuous continuous_const
      dsimp only [F_int]
      rw [hconst_mk, ContinuousMap.unitIntervalIntegral_apply]
      simp [τ1, intervalIntegral.integral_const]
    have hd_smul : HasDerivAt (fun t : ℝ ↦ z₀ + t • F_int t) (F_int 0) 0 := by
      refine (hasDerivAt_iff_tendsto_slope_zero.mpr ?_).const_add z₀
      refine (hF_int_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp [smul_smul, inv_mul_cancel₀ ht]
    rw [hF_int_0] at hd_smul
    exact hd_smul.congr_of_eventuallyEq hΦ_eq_ev
  · intro z₀ ⟨hz₀U, hz₀Sig⟩ t ht hst
    exact diskSeparatrix_ode_of_rescaled hs hS_fz.continuousOn hS_par.continuousOn
      hS_perp.continuousOn hSprop hz₀Sig
      (fun r hr ↦ ⟨(hrect z₀ hz₀U r hr).2.1, (hrect z₀ hz₀U r hr).2.2.1⟩)
      (hscale z₀ hz₀U) ht hst

end Separatrices

end Dynamics

end
