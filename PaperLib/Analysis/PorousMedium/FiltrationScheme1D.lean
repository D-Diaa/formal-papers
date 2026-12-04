/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicViscosity.BarlesSouganidis1D
public import PaperLib.Analysis.ParabolicViscosity.OneDimViscosity
public import PaperLib.Analysis.PorousMedium.FiltrationDistributional1D
public import PaperLib.Analysis.PorousMedium.FiltrationGrid1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.ParabolicViscosity.OneDimComparison
import PaperLib.Analysis.PorousMedium.CrandallLiggett
import PaperLib.Analysis.PorousMedium.FiltrationLimit1D
import PaperLib.Analysis.PorousMedium.FiltrationUniqueness1D
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth-Data Distributional-to-Viscosity Correspondence via Coupled Finite Differences

Pure-proof under standard Lean axioms of the smooth-data distributional-to-viscosity
correspondence, bridging
`SmoothBoundedSubsol1D` to `IsParabolicViscositySubsol1D` and proving that for `Ψ ∈ C²(ℝ)`
nondecreasing (`Ψ 0 = 0`) and nonnegative `u₀ ∈ C_c^∞(ℝ)`, the spatial antiderivative
`v(x, t) = ∫_{-∞}^x u(y, t) dy` of the distributional solution `u` is the bounded uniformly
continuous viscosity solution of `v_t - Ψ'(v_x) v_{xx} = 0` with initial datum
`v₀(x) = ∫_{-∞}^x u₀(y) dy`.

## Main declarations

- `PorousMedium.isParabolicViscositySubsol1D_of_smoothBoundedSubsol1D`,
  `PorousMedium.isParabolicViscositySupersol1D_of_smoothBoundedSubsol1D_neg`: viscosity bridge
  lemmas upgrading `TauCeti.PDE.SmoothBoundedSubsol1D` (with semicontinuity and continuous
  operator) to `IsParabolicViscositySubsol1D` / `IsParabolicViscositySupersol1D`.
- `PorousMedium.vScheme_tendstoLocallyUniformly_viscSol`,
  `PorousMedium.isParabolicViscositySol1D_modPsi_to_Psi`: locally uniform Barles–Souganidis
  convergence of the potential scheme and transfer from clamped `modΨ` to `Ψ`.
- `PorousMedium.filtration_visc_of_smooth`: smooth-data distributional-to-viscosity correspondence
  (`UniformContinuousOn`, global bound, and `TauCeti.PDE.IsParabolicViscositySol1D`).
- Positive and negative witnesses for the viscosity bridge lemmas and `filtration_visc_of_smooth`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Semijet Bridge from `SmoothBoundedSubsol1D` to `IsParabolicViscositySubsol1D` -/

section ViscosityBridge

private lemma spatial_c2_taylor_1d {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x₀ : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ, |y - x₀| < δ →
      |f y - (f x₀ + deriv f x₀ * (y - x₀) +
        (1 / 2 : ℝ) * deriv (deriv f) x₀ * (y - x₀) ^ 2)| ≤ ε * (y - x₀) ^ 2 := by
  intro ε hε
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have hf2_cont : Continuous (deriv (deriv f)) := (hf1.deriv' (n := 0)).continuous
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hf2_cont.continuousAt (x := x₀)) ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  set h := y - x₀
  set d1 := deriv f x₀
  set d2 := deriv (deriv f) x₀
  set g : ℝ → ℝ := fun s ↦ f (x₀ + s * h) - f x₀ - s * h * d1 - (1 / 2 : ℝ) * s ^ 2 * h ^ 2 * d2
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((deriv f (x₀ + s * h) - d1 - s * h * d2) * h) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ f (x₀ + τ * h)) (deriv f (x₀ + s * h) * h) s := by
      have hid : HasDerivAt (fun τ : ℝ ↦ x₀ + τ * h) h s := by
        simpa using ((hasDerivAt_id' s).mul_const h).const_add x₀
      exact (hf.differentiable (by norm_num) (x₀ + s * h)).hasDerivAt.comp s hid
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * h * d1) (h * d1) s := by
      simpa [mul_assoc] using ((hasDerivAt_id' s).mul_const (h * d1))
    have h3 : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ ^ 2 * h ^ 2 * d2) (s * h ^ 2 * d2) s := by
      have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      exact ((hp.const_mul (1 / 2 : ℝ)).mul_const (h ^ 2 * d2)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by ring) |>.congr_deriv (by ring)
    exact (((h1.sub_const (f x₀)).sub h2).sub h3).congr_deriv (by ring)
  have hg_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(deriv f (x₀ + s * h) - d1 - s * h * d2) * h‖ ≤ ε * h ^ 2 := fun s hs ↦ by
    have hder : ∀ τ ∈ Set.Icc (0 : ℝ) s,
        HasDerivAt (fun u : ℝ ↦ deriv f (x₀ + u * h) - d1 - u * h * d2)
          ((deriv (deriv f) (x₀ + τ * h) - d2) * h) τ := fun τ _ ↦ by
      have hid : HasDerivAt (fun u : ℝ ↦ x₀ + u * h) h τ := by
        simpa using ((hasDerivAt_id' τ).mul_const h).const_add x₀
      have ha := (hf1.differentiable one_ne_zero (x₀ + τ * h)).hasDerivAt.comp τ hid
      have hb : HasDerivAt (fun u : ℝ ↦ u * h * d2) (h * d2) τ := by
        simpa [mul_assoc] using (hasDerivAt_id' τ).mul_const (h * d2)
      exact ((ha.sub_const d1).sub hb).congr_deriv (by ring)
    have hder_bd : ∀ τ ∈ Set.Icc (0 : ℝ) s,
        ‖(deriv (deriv f) (x₀ + τ * h) - d2) * h‖ ≤ ε * |h| := fun τ hτ ↦ by
      have hdist : dist (x₀ + τ * h) x₀ < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (abs_nonneg h) (hτ.2.trans hs.2)).trans_lt hy
      have h2 := (hδ_ball hdist).le
      rw [Real.dist_eq] at h2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg h)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hder τ hτ).hasDerivWithinAt) hder_bd (convex_Icc 0 s)
      (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
    have h0 : deriv f (x₀ + 0 * h) - d1 - 0 * h * d2 = 0 := by simp [d1]
    rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmvt
    rw [Real.norm_eq_abs, abs_mul]
    calc |deriv f (x₀ + s * h) - d1 - s * h * d2| * |h|
        ≤ (ε * |h| * s) * |h| := mul_le_mul_of_nonneg_right hmvt (abs_nonneg h)
      _ = ε * s * (|h| * |h|) := by ring
      _ = ε * s * h ^ 2 := by rw [abs_mul_abs_self]; ring
      _ ≤ ε * 1 * h ^ 2 := by gcongr; exact hs.2
      _ = ε * h ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) hg_bd (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = f y - (f x₀ + d1 * h + (1 / 2 : ℝ) * d2 * h ^ 2) := by
    dsimp only [g, h]
    rw [one_mul, one_pow, mul_one, add_sub_cancel]
    ring
  rw [hg0, hg1, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  exact hmvt

private lemma parabolic_taylor_1d_of_testFun {φ : ℝ → ℝ → ℝ} {T : ℝ}
    (hφ : TauCeti.PDE.IsParabolicTestFun1D φ T) {x₀ t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 T) :
    let a := derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀
    let p := deriv (fun y ↦ φ y t₀) x₀
    let X := deriv (deriv (fun y ↦ φ y t₀)) x₀
    ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ, ∀ t ∈ Set.Ioc 0 T, t ≤ t₀ →
      |y - x₀| < δ → t₀ - t < δ →
        |φ y t - (φ x₀ t₀ + a * (t - t₀) + p * (y - x₀) + (1 / 2 : ℝ) * X * (y - x₀) ^ 2)| ≤
          ε * ((t₀ - t) + (y - x₀) ^ 2) := by
  intro a p X ε hε
  rcases TauCeti.PDE.isParabolicTestFun1D_iff.mp hφ with ⟨hφ_c, hφ_x2, hφ_t, hφ_tc, -, -⟩
  obtain ⟨δ₁, hδ₁, hdt_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hφ_tc (x₀, t₀) ⟨trivial, ht₀⟩) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hsp_bd⟩ := spatial_c2_taylor_1d (hφ_x2 t₀ ht₀) x₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y t ht htle hyx hdt ↦ ?_⟩
  have htime : |φ y t - (φ y t₀ + a * (t - t₀))| ≤ (ε / 2) * (t₀ - t) := by
    rcases htle.eq_or_lt with rfl | htlt
    · simp
    · have hsub_Ioc : Set.Icc t t₀ ⊆ Set.Ioc 0 T := fun s hs ↦
        ⟨lt_of_lt_of_le ht.1 hs.1, hs.2.trans ht₀.2⟩
      have hcont : ContinuousOn (fun s ↦ φ y s - a * s) (Set.Icc t t₀) :=
        ((hφ_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨trivial, hsub_Ioc hs⟩).sub (continuousOn_const.mul continuousOn_id))
      have hder : ∀ s ∈ Set.Icc t t₀, HasDerivWithinAt (fun τ ↦ φ y τ - a * τ)
          (derivWithin (fun τ ↦ φ y τ) (Set.Ioc 0 T) s - a) (Set.Icc t t₀) s := fun s hs ↦ by
        have h1 := (hφ_t y s (hsub_Ioc hs)).hasDerivWithinAt.mono hsub_Ioc
        have h2 : HasDerivWithinAt (fun τ : ℝ ↦ a * τ) a (Set.Icc t t₀) s := by
          simpa using ((hasDerivAt_id' s).const_mul a).hasDerivWithinAt
        exact h1.sub h2
      have hbd : ∀ s ∈ Set.Icc t t₀,
          ‖derivWithin (fun τ ↦ φ y τ) (Set.Ioc 0 T) s - a‖ ≤ ε / 2 := fun s hs ↦ by
        have hdist : dist (y, s) (x₀, t₀) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨by simpa [Real.dist_eq] using hyx.trans_le (min_le_left _ _), ?_⟩
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
          exact (by linarith [hs.1] : t₀ - s ≤ t₀ - t).trans_lt (hdt.trans_le (min_le_left _ _))
        have hb := (hdt_ball ⟨trivial, hsub_Ioc hs⟩ hdist).le
        simpa [Real.norm_eq_abs, Real.dist_eq, a] using hb
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc t t₀)
        (Set.left_mem_Icc.mpr htlt.le) (Set.right_mem_Icc.mpr htlt.le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr htlt)] at hmvt
      have heq : (φ y t₀ - a * t₀) - (φ y t - a * t) = -(φ y t - (φ y t₀ + a * (t - t₀))) := by
        ring
      rwa [heq, abs_neg] at hmvt
  have hsp := hsp_bd y (hyx.trans_le (min_le_right _ _))
  have hsplit : φ y t - (φ x₀ t₀ + a * (t - t₀) + p * (y - x₀) +
      (1 / 2 : ℝ) * X * (y - x₀) ^ 2) =
      (φ y t - (φ y t₀ + a * (t - t₀))) +
      (φ y t₀ - (φ x₀ t₀ + p * (y - x₀) + (1 / 2 : ℝ) * X * (y - x₀) ^ 2)) := by ring
  rw [hsplit]
  have htot : (ε / 2) * (t₀ - t) + (ε / 2) * (y - x₀) ^ 2 ≤ ε * ((t₀ - t) + (y - x₀) ^ 2) := by
    nlinarith [sub_nonneg.mpr htle, sq_nonneg (y - x₀)]
  exact (abs_add_le _ _).trans ((add_le_add htime hsp).trans htot)

/-- **Viscosity subsolution bridge**: any upper semicontinuous `SmoothBoundedSubsol1D` for a
continuous operator `G` is a `1D` parabolic viscosity subsolution (`IsParabolicViscositySubsol1D`)
against all `C^{2,1}` parabolic test functions. -/
theorem isParabolicViscositySubsol1D_of_smoothBoundedSubsol1D {w G : ℝ → ℝ → ℝ} {T : ℝ}
    (hw_sub : TauCeti.PDE.SmoothBoundedSubsol1D w G T)
    (hw_usc : UpperSemicontinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Ioc 0 T))
    (hG_cont : Continuous (Function.uncurry G)) :
    TauCeti.PDE.IsParabolicViscositySubsol1D w G T := by
  rw [TauCeti.PDE.isParabolicViscositySubsol1D_iff]
  intro φ hφ x₀ t₀ ht₀ hmax
  set a := derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀
  set p := deriv (fun y ↦ φ y t₀) x₀
  set Xval := deriv (deriv (fun y ↦ φ y t₀)) x₀
  set pE : EuclideanSpace ℝ (Fin 1) := TauCeti.PDE.toEuclidean1 p
  set X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ Xval
  have hX_symm : X.IsSymm := by
    ext i j; fin_cases i; fin_cases j; rfl
  obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmax)
  have htay := parabolic_taylor_1d_of_testFun hφ (x₀ := x₀) ht₀
  have hjet : (a, pE, X) ∈ TauCeti.PDE.parabolicSuperjet1 Set.univ (Set.Ioc 0 T)
      (fun x t ↦ w (x 0) t) (TauCeti.PDE.toEuclidean1 x₀) t₀ := by
    refine TauCeti.PDE.mem_parabolicSuperjet1_iff.mpr ⟨hX_symm, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hT⟩ := htay ε hε
    refine ⟨min r δ, lt_min hr hδ, fun x _ t ht htle hdx hdt ↦ ?_⟩
    have hx_eq : x - TauCeti.PDE.toEuclidean1 x₀ = TauCeti.PDE.toEuclidean1 (x 0 - x₀) := by
      ext i; fin_cases i; simp
    have hdx' : |x 0 - x₀| < min r δ := by
      rwa [hx_eq, TauCeti.PDE.norm_toEuclidean1] at hdx
    have hdist : dist (x 0, t) (x₀, t₀) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [Real.dist_eq] using hdx'.trans_le (min_le_left _ _), ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htle), neg_sub]
      exact hdt.trans_le (min_le_left _ _)
    have hw_max := hloc hdist ⟨trivial, ht⟩
    change w (x 0) t - φ (x 0) t ≤ w x₀ t₀ - φ x₀ t₀ at hw_max
    have hφ_err := (abs_le.mp (hT (x 0) t ht htle (hdx'.trans_le (min_le_right _ _))
      (hdt.trans_le (min_le_right _ _)))).2
    have hpe : ⟪pE, x - TauCeti.PDE.toEuclidean1 x₀⟫ = p * (x 0 - x₀) := by
      rw [hx_eq, TauCeti.PDE.inner_toEuclidean1]
    have hXe : (x - TauCeti.PDE.toEuclidean1 x₀).ofLp ⬝ᵥ
        (Matrix.mulVec X (x - TauCeti.PDE.toEuclidean1 x₀).ofLp) = Xval * (x 0 - x₀) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, X]; ring
    have hnm : ‖x - TauCeti.PDE.toEuclidean1 x₀‖ ^ 2 = (x 0 - x₀) ^ 2 := by
      rw [hx_eq, TauCeti.PDE.norm_toEuclidean1, sq_abs]
    simp only [TauCeti.PDE.toEuclidean1_apply, hpe, hXe, hnm] at *
    linarith
  have hcl := TauCeti.PDE.le_zero_of_mem_parabolicSuperjet1Closure_of_smoothSubsol
    hw_sub hw_usc hG_cont (TauCeti.PDE.mem_parabolicSuperjet1Closure_of_mem
      (Set.mem_univ _) ht₀ hjet)
  simpa [a, pE, X, p, Xval] using hcl

/-- **Viscosity supersolution bridge**: dual sign version of
`isParabolicViscositySubsol1D_of_smoothBoundedSubsol1D`. -/
theorem isParabolicViscositySupersol1D_of_smoothBoundedSubsol1D_neg {w G : ℝ → ℝ → ℝ} {T : ℝ}
    (hw_sup : TauCeti.PDE.SmoothBoundedSubsol1D (fun x t ↦ -w x t) (TauCeti.PDE.dualOp1D G) T)
    (hw_lsc : LowerSemicontinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Ioc 0 T))
    (hG_cont : Continuous (Function.uncurry G)) :
    TauCeti.PDE.IsParabolicViscositySupersol1D w G T :=
  TauCeti.PDE.isParabolicViscositySupersol1D_iff_neg.mpr
    (isParabolicViscositySubsol1D_of_smoothBoundedSubsol1D hw_sup hw_lsc.neg
      (TauCeti.PDE.continuous_dualOp1D hG_cont))

/-- Positive witness for `isParabolicViscositySubsol1D_of_smoothBoundedSubsol1D`: the quadratic
caloric profile `w(x, t) = x² + 2t` is a viscosity subsolution of `v_t - v_{xx} = 0`. -/
theorem smoothBoundedSubsol1D_quadratic_witness :
    TauCeti.PDE.IsParabolicViscositySubsol1D (fun x t ↦ x ^ 2 + 2 * t) (fun _ X ↦ -X) 1 :=
  isParabolicViscositySubsol1D_of_smoothBoundedSubsol1D
    (TauCeti.PDE.smoothBoundedSubsol1D_of_subsol
      (TauCeti.PDE.isParabolicViscositySol1D_iff.mp
        TauCeti.PDE.heat_quadratic_isParabolicViscositySol1D).1)
    ((by change ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ 2 + 2 * q.2) _; fun_prop) :
        ContinuousOn _ _).upperSemicontinuousOn
    (by change Continuous (fun q : ℝ × ℝ ↦ -q.2); fun_prop)

/-- Negative witness showing the `SmoothBoundedSubsol1D` hypothesis cannot be dropped:
`w(x, t) = t` is continuous and `G = 0` is continuous, yet `w` is not a viscosity subsolution. -/
theorem not_smoothBoundedSubsol1D_time_linear :
    ¬ TauCeti.PDE.SmoothBoundedSubsol1D (fun _ t ↦ t) (fun _ _ ↦ 0) 1 := by
  intro h
  exact TauCeti.PDE.not_isParabolicViscositySubsol1D_time_linear
    (isParabolicViscositySubsol1D_of_smoothBoundedSubsol1D h
      ((by change ContinuousOn (fun q : ℝ × ℝ ↦ q.2) _; fun_prop) :
          ContinuousOn _ _).upperSemicontinuousOn
      continuous_const)

end ViscosityBridge

/-! ### 2. Barles–Souganidis Convergence of the Potential Scheme -/

section BarlesSouganidisLimit

private lemma contDiff2_spatial_derivs_cont {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun z ↦ φ z q.2) q.1) ∧
    Continuous (fun q : ℝ × ℝ ↦ deriv (deriv (fun z ↦ φ z q.2)) q.1) := by
  have hf1 : Continuous (fderiv ℝ (Function.uncurry φ)) := hφ.continuous_fderiv (by norm_num)
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry φ))) :=
    (hφ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have h1 : (fun q : ℝ × ℝ ↦ deriv (fun z ↦ φ z q.2) q.1) =
      fun q ↦ fderiv ℝ (Function.uncurry φ) q (1, 0) := funext fun ⟨x, t⟩ ↦
    (by simpa [Function.comp_def] using
      ((hφ.differentiable (by norm_num) (x, t)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).hasDerivAt :
      HasDerivAt (fun z ↦ φ z t) (fderiv ℝ (Function.uncurry φ) (x, t) (1, 0)) x).deriv
  have h2 : (fun q : ℝ × ℝ ↦ deriv (deriv (fun z ↦ φ z q.2)) q.1) =
      fun q ↦ fderiv ℝ (fderiv ℝ (Function.uncurry φ)) q (1, 0) (1, 0) := funext fun ⟨x, t⟩ ↦ by
    change deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x = _
    have h1' : (fun y ↦ deriv (fun z ↦ φ z t) y) =
        fun y ↦ fderiv ℝ (Function.uncurry φ) (y, t) (1, 0) := funext fun y ↦
      (by simpa [Function.comp_def] using
        ((hφ.differentiable (by norm_num) (y, t)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))).hasDerivAt :
        HasDerivAt (fun z ↦ φ z t) (fderiv ℝ (Function.uncurry φ) (y, t) (1, 0)) y).deriv
    rw [h1']
    have hd := (by simpa [Function.comp_def] using
      (((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (x, t)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).hasDerivAt :
      HasDerivAt (fun y ↦ fderiv ℝ (Function.uncurry φ) (y, t))
        (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, t) (1, 0)) x)
    simpa using (hd.clm_apply (hasDerivAt_const x (1, 0))).deriv
  exact ⟨h1 ▸ (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp hf1,
    h2 ▸ ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ (1, 0)).continuous.comp hf2))⟩

private lemma local_c2_quad_approx {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {y h X₀ ε₁ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hbound : ∀ z ∈ Set.uIcc y (y + h), |deriv (deriv f) z - X₀| ≤ ε₁) :
    |f (y + h) - f y - deriv f y * h - (1 / 2 : ℝ) * X₀ * h ^ 2| ≤ ε₁ * h ^ 2 := by
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  set d1 := deriv f y
  set g : ℝ → ℝ := fun s ↦ f (y + s * h) - f y - s * h * d1 - (1 / 2 : ℝ) * s ^ 2 * h ^ 2 * X₀
  have hg_der : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((deriv f (y + s * h) - d1 - s * h * X₀) * h) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ f (y + τ * h)) (deriv f (y + s * h) * h) s :=
      (hf.differentiable (by norm_num) _).hasDerivAt.comp s
        (by simpa using ((hasDerivAt_id' s).mul_const h).const_add y)
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * h * d1) (h * d1) s := by
      simpa [mul_assoc] using (hasDerivAt_id' s).mul_const (h * d1)
    have h3 : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ ^ 2 * h ^ 2 * X₀) (s * h ^ 2 * X₀) s := by
      have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      exact ((hp.const_mul (1 / 2 : ℝ)).mul_const (h ^ 2 * X₀)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by ring) |>.congr_deriv (by ring)
    exact (((h1.sub_const (f y)).sub h2).sub h3).congr_deriv (by ring)
  have hg_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(deriv f (y + s * h) - d1 - s * h * X₀) * h‖ ≤ ε₁ * h ^ 2 := fun s hs ↦ by
    have hder : ∀ τ ∈ Set.Icc (0 : ℝ) s,
        HasDerivAt (fun u : ℝ ↦ deriv f (y + u * h) - d1 - u * h * X₀)
          ((deriv (deriv f) (y + τ * h) - X₀) * h) τ := fun τ _ ↦ by
      have ha := (hf1.differentiable one_ne_zero (y + τ * h)).hasDerivAt.comp τ
        (((hasDerivAt_const τ y).add ((hasDerivAt_id' τ).mul_const h)).congr_deriv (by ring))
      have hb : HasDerivAt (fun u : ℝ ↦ u * h * X₀) (h * X₀) τ := by
        simpa [mul_assoc] using (hasDerivAt_id' τ).mul_const (h * X₀)
      exact ((ha.sub_const d1).sub hb).congr_deriv (by ring)
    have hder_bd : ∀ τ ∈ Set.Icc (0 : ℝ) s,
        ‖(deriv (deriv f) (y + τ * h) - X₀) * h‖ ≤ ε₁ * |h| := fun τ hτ ↦ by
      have hτ01 : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hs.2⟩
      have hmem : y + τ * h ∈ Set.uIcc y (y + h) := by
        rcases le_total h 0 with hh | hh
        · rw [Set.uIcc_of_ge (by linarith)]
          exact ⟨by nlinarith [hτ01.2], by nlinarith [hτ01.1]⟩
        · rw [Set.uIcc_of_le (by linarith)]
          exact ⟨by nlinarith [hτ01.1], by nlinarith [hτ01.2]⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound _ hmem) (abs_nonneg h)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hder τ hτ).hasDerivWithinAt) hder_bd (convex_Icc 0 s)
      (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
    have h0 : deriv f (y + 0 * h) - d1 - 0 * h * X₀ = 0 := by simp [d1]
    rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmvt
    rw [Real.norm_eq_abs, abs_mul]
    calc |deriv f (y + s * h) - d1 - s * h * X₀| * |h|
        ≤ (ε₁ * |h| * s) * |h| := mul_le_mul_of_nonneg_right hmvt (abs_nonneg h)
      _ = ε₁ * s * (|h| * |h|) := by ring
      _ = ε₁ * s * h ^ 2 := by rw [abs_mul_abs_self]; ring
      _ ≤ ε₁ * 1 * h ^ 2 := by gcongr; exact hs.2
      _ = ε₁ * h ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hg_der s hs).hasDerivWithinAt) hg_bd (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = f (y + h) - f y - d1 * h - (1 / 2 : ℝ) * X₀ * h ^ 2 := by
    dsimp only [g]; rw [one_mul, one_pow, mul_one]; ring
  rw [hg0, hg1, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  exact hmvt

private lemma schemeGN_consistent {modΨ : ℝ → ℝ} (hmod_cd : ContDiff ℝ 2 modΨ)
    (φ : ℝ → ℝ → ℝ) (hφ_cd : ContDiff ℝ 2 (Function.uncurry φ)) (x t : ℝ) :
    Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦
      schemeGN modΨ (schemeDx q.1)
        (φ (q.2.1 - schemeDx q.1) q.2.2.1 + q.2.2.2)
        (φ q.2.1 q.2.2.1 + q.2.2.2)
        (φ (q.2.1 + schemeDx q.1) q.2.2.1 + q.2.2.2))
      (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0)
      (𝓝 (-(deriv modΨ (deriv (fun z ↦ φ z t) x)) * deriv (deriv (fun z ↦ φ z t)) x)) := by
  simp_rw [schemeGN_shift]
  obtain ⟨hφx_cont, hφxx_cont⟩ := contDiff2_spatial_derivs_cont hφ_cd
  have hmod_der_cont : Continuous (deriv modΨ) := (hmod_cd.deriv' (n := 1)).continuous
  set p₀ := deriv (fun z ↦ φ z t) x
  set X₀ := deriv (deriv (fun z ↦ φ z t)) x
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε₁ : ℝ := min (ε / (4 * (|deriv modΨ p₀| + 1))) 1
  set ε₂ : ℝ := ε / (2 * (|X₀| + 3))
  have hε₁ : 0 < ε₁ := lt_min (div_pos hε (by positivity)) zero_lt_one
  have hε₂ : 0 < ε₂ := div_pos hε (by positivity)
  obtain ⟨δ₂, hδ₂, hmod_ball⟩ :=
    Metric.continuousAt_iff.mp (hmod_der_cont.continuousAt (x := p₀)) ε₂ hε₂
  obtain ⟨δx, hδx, hpx_ball⟩ :=
    Metric.continuousAt_iff.mp (hφx_cont.continuousAt (x := (x, t))) (δ₂ / 2) (half_pos hδ₂)
  obtain ⟨δxx, hδxx, hpxx_ball⟩ :=
    Metric.continuousAt_iff.mp (hφxx_cont.continuousAt (x := (x, t))) ε₁ hε₁
  set r₀ : ℝ := min (min δx (δxx / 2)) ((δ₂ / 2) / (|X₀| / 2 + ε₁ + 1))
  have hr₀ : 0 < r₀ := lt_min (lt_min hδx (half_pos hδxx)) (div_pos (half_pos hδ₂) (by positivity))
  have hev : ∀ᶠ q : ℕ × ℝ × ℝ × ℝ in atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0,
      schemeDx q.1 < r₀ ∧ |q.2.1 - x| < r₀ ∧ |q.2.2.1 - t| < r₀ := by
    refine (tendsto_fst.eventually (tendsto_schemeDx.eventually (Iio_mem_nhds hr₀))).and ?_
    refine ((tendsto_snd.fst.eventually (Metric.ball_mem_nhds x hr₀)).mono fun _ h ↦ by
      simpa [Real.dist_eq] using h).and ?_
    exact (tendsto_snd.snd.fst.eventually (Metric.ball_mem_nhds t hr₀)).mono fun _ h ↦ by
      simpa [Real.dist_eq] using h
  refine hev.mono ?_
  rintro ⟨N, y, s, _⟩ ⟨hh, hy, hs⟩
  dsimp only at hh hy hs
  set h := schemeDx N
  have hh0 : 0 < h := schemeDx_pos N
  have hfs : ContDiff ℝ 2 (fun z ↦ φ z s) := hφ_cd.comp (contDiff_id.prodMk contDiff_const)
  have hr_xx : r₀ ≤ δxx / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hxx_bd : ∀ z, |z - y| ≤ h → |deriv (deriv (fun w ↦ φ w s)) z - X₀| ≤ ε₁ := fun z hz ↦ by
    have hdist : dist (z, s) (x, t) < δxx := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      have hzx : |z - x| ≤ |z - y| + |y - x| := by
        simpa [sub_add_sub_cancel] using abs_add_le (z - y) (y - x)
      exact ⟨by linarith, by linarith⟩
    simpa [Real.dist_eq, X₀] using (hpxx_ball hdist).le
  have hp_mem : ∀ z ∈ Set.uIcc y (y + h), |z - y| ≤ h := fun z hz ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hz
    exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hm_mem : ∀ z ∈ Set.uIcc y (y - h), |z - y| ≤ h := fun z hz ↦ by
    rw [Set.uIcc_of_ge (by linarith)] at hz
    exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have htay_p := local_c2_quad_approx hfs hε₁.le fun z hz ↦ hxx_bd z (hp_mem z hz)
  have htay_m := local_c2_quad_approx (h := -h) hfs hε₁.le fun z hz ↦
    hxx_bd z (hm_mem z (by simpa [sub_eq_add_neg] using hz))
  set d₁ := (φ (y + h) s - φ y s) / h
  set d₂ := (φ y s - φ (y - h) s) / h
  set py := deriv (fun z ↦ φ z s) y
  have hd₁ : |d₁ - (py + (1 / 2 : ℝ) * X₀ * h)| ≤ ε₁ * h := by
    have hdiv : d₁ - (py + (1 / 2 : ℝ) * X₀ * h) =
        (φ (y + h) s - φ y s - py * h - (1 / 2 : ℝ) * X₀ * h ^ 2) / h := by
      dsimp only [d₁]; field_simp [hh0.ne']; ring
    rw [hdiv, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    exact htay_p.trans_eq (by ring)
  have hd₂ : |d₂ - (py - (1 / 2 : ℝ) * X₀ * h)| ≤ ε₁ * h := by
    have hdiv : d₂ - (py - (1 / 2 : ℝ) * X₀ * h) =
        -((φ (y + -h) s - φ y s - py * (-h) - (1 / 2 : ℝ) * X₀ * (-h) ^ 2) / h) := by
      dsimp only [d₂]; rw [← sub_eq_add_neg]; field_simp [hh0.ne']; ring
    rw [hdiv, abs_neg, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    simpa [neg_sq] using htay_m.trans_eq (by ring)
  have hddiff : |(d₁ - d₂) / h - X₀| ≤ 2 * ε₁ := by
    have hsum : (d₁ - d₂) / h - X₀ =
        ((d₁ - (py + (1 / 2 : ℝ) * X₀ * h)) - (d₂ - (py - (1 / 2 : ℝ) * X₀ * h))) / h := by
      field_simp [hh0.ne']; ring
    rw [hsum, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    exact (abs_sub _ _).trans ((add_le_add hd₁ hd₂).trans_eq (by ring))
  have hpy_p0 : |py - p₀| < δ₂ / 2 := by
    have hdist : dist (y, s) (x, t) < δx := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hy.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
        hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    simpa [Real.dist_eq, py, p₀] using hpx_ball hdist
  have hr_bd : (|X₀| / 2 + ε₁) * h < δ₂ / 2 := by
    have hhr : h < (δ₂ / 2) / (|X₀| / 2 + ε₁ + 1) := hh.trans_le (min_le_right _ _)
    calc (|X₀| / 2 + ε₁) * h ≤ (|X₀| / 2 + ε₁ + 1) * h := by nlinarith [hh0.le]
      _ < (|X₀| / 2 + ε₁ + 1) * ((δ₂ / 2) / (|X₀| / 2 + ε₁ + 1)) :=
          mul_lt_mul_of_pos_left hhr (by positivity)
      _ = δ₂ / 2 := by field_simp [show |X₀| / 2 + ε₁ + 1 ≠ 0 by positivity]
  have hd₁_ball : |d₁ - p₀| < δ₂ := by
    have h1 : |d₁ - py| ≤ (|X₀| / 2 + ε₁) * h := by
      have htri : |d₁ - py| ≤ |d₁ - (py + (1 / 2 : ℝ) * X₀ * h)| + |(1 / 2 : ℝ) * X₀ * h| := by
        simpa [sub_eq_add_neg, add_assoc] using
          abs_add_le (d₁ - (py + (1 / 2 : ℝ) * X₀ * h)) ((1 / 2 : ℝ) * X₀ * h)
      have hhalf : |(1 / 2 : ℝ) * X₀ * h| = (|X₀| / 2) * h := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hh0]; ring
      linarith [htri, hd₁, hhalf]
    calc |d₁ - p₀| ≤ |d₁ - py| + |py - p₀| := by
          simpa [sub_add_sub_cancel] using abs_add_le (d₁ - py) (py - p₀)
      _ < δ₂ / 2 + δ₂ / 2 := add_lt_add (h1.trans_lt hr_bd) hpy_p0
      _ = δ₂ := add_halves δ₂
  have hd₂_ball : |d₂ - p₀| < δ₂ := by
    have h1 : |d₂ - py| ≤ (|X₀| / 2 + ε₁) * h := by
      have htri : |d₂ - py| ≤ |d₂ - (py - (1 / 2 : ℝ) * X₀ * h)| + |-(1 / 2 : ℝ) * X₀ * h| := by
        simpa [sub_eq_add_neg, add_assoc] using
          abs_add_le (d₂ - (py - (1 / 2 : ℝ) * X₀ * h)) (-(1 / 2 : ℝ) * X₀ * h)
      have hhalf : |-(1 / 2 : ℝ) * X₀ * h| = (|X₀| / 2) * h := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos hh0]; ring
      linarith [htri, hd₂, hhalf]
    calc |d₂ - p₀| ≤ |d₂ - py| + |py - p₀| := by
          simpa [sub_add_sub_cancel] using abs_add_le (d₂ - py) (py - p₀)
      _ < δ₂ / 2 + δ₂ / 2 := add_lt_add (h1.trans_lt hr_bd) hpy_p0
      _ = δ₂ := add_halves δ₂
  have hmvt_mod : |modΨ d₁ - modΨ d₂ - deriv modΨ p₀ * (d₁ - d₂)| ≤ ε₂ * |d₁ - d₂| := by
    let ψ : ℝ → ℝ := fun r ↦ modΨ r - deriv modΨ p₀ * r
    have hder : ∀ r ∈ Set.uIcc d₂ d₁, HasDerivAt ψ (deriv modΨ r - deriv modΨ p₀) r := fun r _ ↦
      (hmod_cd.differentiable (by norm_num) r).hasDerivAt.sub
        ((hasDerivAt_id' r).const_mul (deriv modΨ p₀) |>.congr_deriv (by ring))
    have hbd : ∀ r ∈ Set.uIcc d₂ d₁, ‖deriv modΨ r - deriv modΨ p₀‖ ≤ ε₂ := fun r hr ↦ by
      have hr_dist : |r - p₀| < δ₂ := by
        rcases le_total d₂ d₁ with h12 | h12
        · rw [Set.uIcc_of_le h12] at hr
          exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hd₂_ball).1, hr.1],
            by linarith [(abs_lt.mp hd₁_ball).2, hr.2]⟩
        · rw [Set.uIcc_of_ge h12] at hr
          exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hd₁_ball).1, hr.1],
            by linarith [(abs_lt.mp hd₂_ball).2, hr.2]⟩
      have hmb := (hmod_ball hr_dist).le
      rwa [Real.dist_eq] at hmb
    have hm := (convex_uIcc d₂ d₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hder r hr).hasDerivWithinAt) hbd Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    have heq : ψ d₁ - ψ d₂ = modΨ d₁ - modΨ d₂ - deriv modΨ p₀ * (d₁ - d₂) := by
      dsimp only [ψ]; ring
    rwa [heq] at hm
  have hquot : |(modΨ d₁ - modΨ d₂) / h - deriv modΨ p₀ * ((d₁ - d₂) / h)| ≤
      ε₂ * |(d₁ - d₂) / h| := by
    have h1 : (modΨ d₁ - modΨ d₂) / h - deriv modΨ p₀ * ((d₁ - d₂) / h) =
        (modΨ d₁ - modΨ d₂ - deriv modΨ p₀ * (d₁ - d₂)) / h := by ring
    rw [h1, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    exact hmvt_mod.trans_eq (by rw [abs_div, abs_of_pos hh0]; field_simp [hh0.ne'])
  have hdx_abs : |(d₁ - d₂) / h| ≤ |X₀| + 2 := by
    have htri : |(d₁ - d₂) / h| ≤ |(d₁ - d₂) / h - X₀| + |X₀| := by
      simpa [sub_add_cancel] using abs_add_le ((d₁ - d₂) / h - X₀) X₀
    linarith [min_le_right (ε / (4 * (|deriv modΨ p₀| + 1))) 1]
  have hterm1 : ε₂ * |(d₁ - d₂) / h| < ε / 2 := by
    calc ε₂ * |(d₁ - d₂) / h| ≤ (ε / (2 * (|X₀| + 3))) * (|X₀| + 2) :=
          mul_le_mul_of_nonneg_left hdx_abs hε₂.le
      _ < (ε / (2 * (|X₀| + 3))) * (|X₀| + 3) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [show |X₀| + 3 ≠ 0 by positivity]
  have hterm2 : |deriv modΨ p₀| * |(d₁ - d₂) / h - X₀| < ε / 2 := by
    have hε₁_le : ε₁ ≤ ε / (4 * (|deriv modΨ p₀| + 1)) := min_le_left _ _
    calc |deriv modΨ p₀| * |(d₁ - d₂) / h - X₀| ≤ |deriv modΨ p₀| * (2 * ε₁) :=
          mul_le_mul_of_nonneg_left hddiff (abs_nonneg _)
      _ ≤ |deriv modΨ p₀| * (2 * (ε / (4 * (|deriv modΨ p₀| + 1)))) := by gcongr
      _ < (|deriv modΨ p₀| + 1) * (2 * (ε / (4 * (|deriv modΨ p₀| + 1)))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [show |deriv modΨ p₀| + 1 ≠ 0 by positivity]; ring
  rw [Real.dist_eq]
  dsimp only
  rw [schemeGN_def]
  have hneg : -((modΨ d₁ - modΨ d₂) / h) - -deriv modΨ p₀ * X₀ =
      -(((modΨ d₁ - modΨ d₂) / h - deriv modΨ p₀ * ((d₁ - d₂) / h)) +
        deriv modΨ p₀ * ((d₁ - d₂) / h - X₀)) := by
    dsimp only [d₁, d₂, h]; ring
  rw [hneg, abs_neg]
  calc |((modΨ d₁ - modΨ d₂) / h - deriv modΨ p₀ * ((d₁ - d₂) / h)) +
        deriv modΨ p₀ * ((d₁ - d₂) / h - X₀)|
      ≤ |(modΨ d₁ - modΨ d₂) / h - deriv modΨ p₀ * ((d₁ - d₂) / h)| +
        |deriv modΨ p₀ * ((d₁ - d₂) / h - X₀)| := abs_add_le _ _
    _ ≤ ε₂ * |(d₁ - d₂) / h| + |deriv modΨ p₀| * |(d₁ - d₂) / h - X₀| := by
        rw [abs_mul]; exact add_le_add hquot le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

private lemma continuousOn_of_uscOn_of_lscOn {α : Type*} [TopologicalSpace α] {s : Set α}
    {f : α → ℝ} (husc : UpperSemicontinuousOn f s) (hlsc : LowerSemicontinuousOn f s) :
    ContinuousOn f s := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ y in 𝓝[s] x, f y < f x + ε := husc x hx (f x + ε) (by linarith)
  have h2 : ∀ᶠ y in 𝓝[s] x, f x - ε < f y := hlsc x hx (f x - ε) (by linarith)
  filter_upwards [h1, h2] with y hy1 hy2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Locally uniform convergence of the potential finite-difference scheme `v^N` for a clamped
globally Lipschitz flux `modΨ`, together with uniform spatial Lipschitz, temporal Lipschitz,
global uniform continuity, and parabolic viscosity solution properties of `vLim`. -/
theorem vScheme_tendstoLocallyUniformly_viscSol {modΨ u₀ : ℝ → ℝ}
    (hmod0 : modΨ 0 = 0) (hmod_cd : ContDiff ℝ 2 modΨ) {L M R₀ T : ℝ} (hL : 1 ≤ L)
    (hR₀ : 0 < R₀) (hT : 0 < T)
    (hmod_deriv : ∀ r, 0 ≤ deriv modΨ r ∧ deriv modΨ r ≤ L)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    (hu₀_cd : ContDiff ℝ ∞ u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ M)
    (hu₀_supp : ∀ x, R₀ ≤ |x| → u₀ x = 0) :
    let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
    let vN : ℕ → ℝ → ℝ → ℝ := fun N x t ↦
      TauCeti.PDE.fdScheme1D (schemeDt L N) (schemeDx N) (schemeGN modΨ (schemeDx N)) v₀ x t
    let vLim : ℝ → ℝ → ℝ := TauCeti.PDE.upperHalfLim1D vN T
    TendstoLocallyUniformlyOn (fun N (q : ℝ × ℝ) ↦ vN N q.1 q.2)
      (Function.uncurry vLim) atTop (Set.univ ×ˢ Set.Icc 0 T) ∧
    (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ vLim x t ∧ vLim x t ≤ ∫ y, u₀ y) ∧
    (∀ {x y : ℝ}, x ≤ y → ∀ t ∈ Set.Icc 0 T,
      0 ≤ vLim y t - vLim x t ∧ vLim y t - vLim x t ≤ M * (y - x)) ∧
    (∃ C_t ≥ 0, ∀ x, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |vLim x t₁ - vLim x t₂| ≤ C_t * |t₁ - t₂|) ∧
    UniformContinuousOn (Function.uncurry vLim) (Set.univ ×ˢ Set.Icc 0 T) ∧
    TauCeti.PDE.IsParabolicViscositySol1D vLim (fun p X ↦ -deriv modΨ p * X) v₀ T := by
  intro v₀ vN vLim
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hu₀_int : Integrable u₀ :=
    integrable_of_bounded_supp hu₀_cd.continuous hu₀_supp
  have hM0 : 0 ≤ M := (hu₀_nn 0).trans (hu₀_le 0)
  obtain ⟨_, C_t, -, hCt0, htv⟩ := uGrid_tv_and_time_bounds hmod0 hmod_cd hL_pos.le hR₀ hmod
    hu₀_cd hu₀_nn hu₀_le hu₀_supp
  have hv_grid_bd : ∀ N : ℕ,
      (∀ n x, 0 ≤ vGrid modΨ (schemeDt L N) (schemeDx N) v₀ n x ∧
        vGrid modΨ (schemeDt L N) (schemeDx N) v₀ n x ≤ ∫ y, u₀ y) ∧
      (∀ n {x y : ℝ}, x ≤ y →
        0 ≤ vGrid modΨ (schemeDt L N) (schemeDx N) v₀ n y -
          vGrid modΨ (schemeDt L N) (schemeDx N) v₀ n x ∧
        vGrid modΨ (schemeDt L N) (schemeDx N) v₀ n y -
          vGrid modΨ (schemeDt L N) (schemeDx N) v₀ n x ≤ M * (y - x + schemeDx N)) ∧
      (∀ n₁ n₂ x, |vGrid modΨ (schemeDt L N) (schemeDx N) v₀ n₁ x -
          vGrid modΨ (schemeDt L N) (schemeDx N) v₀ n₂ x| ≤
        C_t * |(n₁ : ℝ) - n₂| * schemeDt L N) := fun N ↦ by
    have hdx := schemeDx_pos N
    have hdt := schemeDt_pos hL_pos N
    have hcfl : 2 * L * schemeDt L N ≤ (schemeDx N) ^ 2 := by
      rw [schemeDt_def]; field_simp [hL_pos.ne']; rfl
    have hz := uGrid_zero_bounds modΨ (schemeDt L N) hdx hu₀_int hu₀_nn hu₀_le hu₀_supp
    exact vGrid_bounds_and_equicont modΨ hmod0 hdx hdt.le hcfl hmod hz.1 hz.2.1 hz.2.2.1
      hz.2.2.2 (fun n ↦ (htv hdx (schemeDx_le_one N) hdt.le hcfl n).2) hCt0
  have hvN_bd : ∀ N x t, 0 ≤ vN N x t ∧ vN N x t ≤ ∫ y, u₀ y := by
    intro N x t
    dsimp only [vN]
    rw [TauCeti.PDE.fdScheme1D_apply, ← vGrid_def]
    exact (hv_grid_bd N).1 ⌊t / schemeDt L N⌋₊ x
  have hvN_abs : ∀ N x t, 0 ≤ vN N x t ∧ vN N x t ≤ ∫ y, u₀ y := hvN_bd
  have hstab : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |vN N x t| ≤ ∫ y, u₀ y :=
    Eventually.of_forall fun N x t _ ↦
      abs_le.mpr ⟨by linarith [(hvN_abs N x t).1, (hvN_abs N x t).2], (hvN_abs N x t).2⟩
  have hdt_pos : ∀ᶠ N in atTop, 0 < schemeDt L N := Eventually.of_forall (schemeDt_pos hL_pos)
  have hdx_pos : ∀ᶠ N in atTop, 0 < schemeDx N := Eventually.of_forall schemeDx_pos
  have hdt_lim : Tendsto (schemeDt L) atTop (𝓝 0) := tendsto_schemeDt L
  have hdx_lim : Tendsto schemeDx atTop (𝓝 0) := tendsto_schemeDx
  have hmono : ∀ᶠ N in atTop, ∀ a b c a' b' c' : ℝ,
      |b - a| ≤ 1 → |c - b| ≤ 1 → |b' - a'| ≤ 1 → |c' - b'| ≤ 1 →
      a ≤ a' → b ≤ b' → c ≤ c' →
        TauCeti.PDE.fdStep1D (schemeDt L N) (schemeGN modΨ (schemeDx N)) a b c ≤
          TauCeti.PDE.fdStep1D (schemeDt L N) (schemeGN modΨ (schemeDx N)) a' b' c' :=
    Eventually.of_forall fun N a b c a' b' c' _ _ _ _ ha hb hc ↦ by
      have hcfl : 2 * L * schemeDt L N ≤ (schemeDx N) ^ 2 := by
        rw [schemeDt_def]; field_simp [hL_pos.ne']; rfl
      exact fdStep1D_schemeGN_mono (schemeDx_pos N) (schemeDt_pos hL_pos N).le hcfl hmod ha hb hc
  have hinc : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |vN N (x + schemeDx N) t - vN N x t| ≤ 1 := by
    have hev : ∀ᶠ N in atTop, 2 * M * schemeDx N ≤ 1 := by
      rcases eq_or_lt_of_le hM0 with rfl | hMpos
      · exact Eventually.of_forall fun _ ↦ by norm_num
      · exact (hdx_lim.eventually (Iio_mem_nhds (by positivity : 0 < 1 / (2 * M)))).mono
          fun N hN ↦ by
            have h1 : 2 * M * schemeDx N < 2 * M * (1 / (2 * M)) :=
              mul_lt_mul_of_pos_left hN (by positivity)
            linarith [show 2 * M * (1 / (2 * M)) = 1 by field_simp [hMpos.ne']]
    filter_upwards [hev] with N hN x t _
    have hsp := (hv_grid_bd N).2.1 ⌊t / schemeDt L N⌋₊ (x := x) (y := x + schemeDx N)
      (by linarith [schemeDx_pos N])
    dsimp only [vN]
    simp_rw [TauCeti.PDE.fdScheme1D_apply, ← vGrid_def]
    rw [abs_of_nonneg hsp.1]
    exact hsp.2.trans (by linarith [hN])
  let G : ℝ → ℝ → ℝ := fun p X ↦ -deriv modΨ p * X
  have hcons : ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) →
      (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) →
      ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T, Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦
        schemeGN modΨ (schemeDx q.1) (φ (q.2.1 - schemeDx q.1) q.2.2.1 + q.2.2.2)
          (φ q.2.1 q.2.2.1 + q.2.2.2) (φ (q.2.1 + schemeDx q.1) q.2.2.1 + q.2.2.2))
        (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0)
        (𝓝 (G (deriv (fun z ↦ φ z t) x) (deriv (deriv (fun z ↦ φ z t)) x))) :=
    fun φ hφ _ x t _ ↦ schemeGN_consistent hmod_cd φ hφ x t
  have hG_deg : TauCeti.PDE.IsDegenerateElliptic1D G :=
    TauCeti.PDE.isDegenerateElliptic1D_iff.mpr fun p a b hab ↦ by
      dsimp only [G]
      simpa [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hab (hmod_deriv p).1)
  have hG_cont : Continuous (Function.uncurry G) := by
    change Continuous (fun q : ℝ × ℝ ↦ -deriv modΨ q.1 * q.2)
    exact ((hmod_cd.deriv' (n := 1)).continuous.comp continuous_fst).neg.mul continuous_snd
  have hv_upper_sub := TauCeti.PDE.upperHalfLim1D_smoothBoundedSubsol1D (G := G) zero_lt_one
    hdt_pos hdx_pos hdt_lim hdx_lim hstab hmono hinc hcons
  have hv_lower_sup := TauCeti.PDE.lowerHalfLim1D_smoothBoundedSupersol1D (G := G) zero_lt_one
    hdt_pos hdx_pos hdt_lim hdx_lim hstab hmono hinc hcons
  let vLower : ℝ → ℝ → ℝ := TauCeti.PDE.lowerHalfLim1D vN T
  have hv₀_diff : ∀ {x y : ℝ}, x ≤ y → 0 ≤ v₀ y - v₀ x ∧ v₀ y - v₀ x ≤ M * (y - x) := by
    intro x y hxy
    dsimp only [v₀]
    rw [integral_Iic_sub_Iic hu₀_int hxy]
    refine ⟨intervalIntegral.integral_nonneg hxy fun z _ ↦ hu₀_nn z, ?_⟩
    calc ∫ z in x..y, u₀ z ≤ ∫ _ in x..y, M :=
          intervalIntegral.integral_mono_on hxy hu₀_int.intervalIntegrable
            intervalIntegrable_const fun z _ ↦ hu₀_le z
      _ = M * (y - x) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hv₀_lip : ∀ x y : ℝ, |v₀ x - v₀ y| ≤ M * |x - y| := fun x y ↦ by
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (hv₀_diff h).1,
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact (hv₀_diff h).2
    · rw [abs_of_nonneg (hv₀_diff h).1, abs_of_nonneg (sub_nonneg.mpr h)]
      exact (hv₀_diff h).2
  have hvN_init_err : ∀ (N : ℕ) (x x₀ : ℝ), ∀ t ∈ Set.Icc 0 T,
      |vN N x t - v₀ x₀| ≤ M * |x - x₀| + C_t * t + 2 * M * schemeDx N := fun N x x₀ t ht ↦ by
    have hdxN := schemeDx_pos N
    have hdtN := schemeDt_pos hL_pos N
    have htime : |vN N x t - vGrid modΨ (schemeDt L N) (schemeDx N) v₀ 0 x| ≤ C_t * t := by
      dsimp only [vN]
      rw [TauCeti.PDE.fdScheme1D_apply, ← vGrid_def]
      have h1 := (hv_grid_bd N).2.2 ⌊t / schemeDt L N⌋₊ 0 x
      simp only [Nat.cast_zero, sub_zero, Nat.abs_cast] at h1
      have hfl : (⌊t / schemeDt L N⌋₊ : ℝ) * schemeDt L N ≤ t :=
        (le_div_iff₀ hdtN).mp (Nat.floor_le (div_nonneg ht.1 hdtN.le))
      calc |vGrid modΨ (schemeDt L N) (schemeDx N) v₀ ⌊t / schemeDt L N⌋₊ x -
              vGrid modΨ (schemeDt L N) (schemeDx N) v₀ 0 x|
          ≤ C_t * (⌊t / schemeDt L N⌋₊ : ℝ) * schemeDt L N := h1
        _ = C_t * ((⌊t / schemeDt L N⌋₊ : ℝ) * schemeDt L N) := by ring
        _ ≤ C_t * t := mul_le_mul_of_nonneg_left hfl hCt0
    have hsp0 : |vGrid modΨ (schemeDt L N) (schemeDx N) v₀ 0 x - v₀ x₀| ≤
        M * |x - x₀| + 2 * M * schemeDx N := by
      rw [vGrid_def, TauCeti.PDE.fdGrid1D_zero]
      have hfl1 : (⌊x / schemeDx N⌋ : ℝ) * schemeDx N ≤ x :=
        (le_div_iff₀ hdxN).mp (Int.floor_le _)
      have hfl2 : x < ((⌊x / schemeDx N⌋ : ℝ) + 1) * schemeDx N :=
        (div_lt_iff₀ hdxN).mp (Int.lt_floor_add_one _)
      have hdist : |((⌊x / schemeDx N⌋ : ℝ) * schemeDx N) - x₀| ≤ |x - x₀| + schemeDx N := by
        have h1 : |((⌊x / schemeDx N⌋ : ℝ) * schemeDx N) - x| ≤ schemeDx N :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        exact (abs_sub_le _ x x₀).trans (by linarith [h1])
      exact (hv₀_lip _ _).trans ((mul_le_mul_of_nonneg_left hdist hM0).trans (by
        nlinarith [schemeDx_pos N]))
    exact (abs_sub_le (vN N x t) _ (v₀ x₀)).trans (by linarith)
  have hinit_pt : ∀ δ > 0, ∃ r > 0, ∀ x t, t ∈ Set.Icc 0 T → t < r →
      |vLim x t - v₀ x| ≤ δ / 3 ∧ |vLower x t - v₀ x| ≤ δ / 3 := by
    intro δ hδ
    set K := M + C_t + 1
    have hK : 0 < K := by positivity
    set r := δ / (12 * K)
    have hr : 0 < r := by positivity
    have hdx_ev : ∀ᶠ N in atTop, 2 * M * schemeDx N ≤ δ / 12 := by
      rcases eq_or_lt_of_le hM0 with rfl | hMpos
      · exact Eventually.of_forall fun _ ↦ by norm_num; positivity
      · exact (hdx_lim.eventually (Iio_mem_nhds (by positivity : 0 < (δ / 12) / (2 * M)))).mono
          fun N hN ↦ by
            have h1 : 2 * M * schemeDx N < 2 * M * ((δ / 12) / (2 * M)) :=
              mul_lt_mul_of_pos_left hN (by positivity)
            linarith [show 2 * M * ((δ / 12) / (2 * M)) = δ / 12 by field_simp [hMpos.ne']]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hdx_ev
    refine ⟨r, hr, fun x t ht htr ↦ ?_⟩
    have hball_bd : ∀ N ≥ N₀, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, dist (x', t') (x, t) < r →
        |vN N x' t' - v₀ x| ≤ δ / 3 := fun N hN x' t' ht' hdist ↦ by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
      have hMx' : M * |x' - x| ≤ δ / 12 := by
        calc M * |x' - x| ≤ K * r := mul_le_mul (by linarith) hdist.1.le (abs_nonneg _) hK.le
          _ = δ / 12 := by dsimp [r]; field_simp [hK.ne']
      have hCt_t' : C_t * t' ≤ δ / 6 := by
        have ht'_le : t' ≤ 2 * r := by linarith [(abs_lt.mp hdist.2).2, htr]
        calc C_t * t' ≤ K * (2 * r) := mul_le_mul (by linarith) ht'_le ht'.1 hK.le
          _ = δ / 6 := by dsimp [r]; field_simp [hK.ne']; ring
      exact (hvN_init_err N x' x t' ht').trans (by linarith [hN₀ N hN])
    have hup_hi : vLim x t ≤ v₀ x + δ / 3 :=
      TauCeti.PDE.upperHalfLim1D_le_of_eventually_le ht hstab
        ⟨r, hr, N₀, fun N hN x' t' ht' hdist ↦ by
          linarith [(abs_le.mp (hball_bd N hN x' t' ht' hdist)).2]⟩
    have hlo_lo : v₀ x - δ / 3 ≤ vLower x t := by
      have hstab_neg : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |-vN N x' t'| ≤ ∫ y, u₀ y :=
        hstab.mono fun N hN x' t' ht' ↦ by simpa only [abs_neg] using hN x' t' ht'
      have hneg_up : TauCeti.PDE.upperHalfLim1D (fun N x' t' ↦ -vN N x' t') T x t ≤
          -v₀ x + δ / 3 :=
        TauCeti.PDE.upperHalfLim1D_le_of_eventually_le ht hstab_neg
          ⟨r, hr, N₀, fun N hN x' t' ht' hdist ↦ by
            have := (abs_le.mp (hball_bd N hN x' t' ht' hdist)).1; linarith⟩
      dsimp only [vLower]; rw [TauCeti.PDE.lowerHalfLim1D_apply]; linarith
    have hle : vLower x t ≤ vLim x t :=
      TauCeti.PDE.lowerHalfLim1D_le_upperHalfLim1D (x := x) ht hstab
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hup_le_lo : ∀ x, ∀ t ∈ Set.Ioc 0 T, vLim x t ≤ vLower x t := by
    refine TauCeti.PDE.parabolic_comparison_1D_core hT hG_deg hG_cont hv_upper_sub hv_lower_sup
      ((TauCeti.PDE.uscOn_upperHalfLim1D hstab).mono (Set.prod_mono_right Set.Ioc_subset_Icc_self))
      ((TauCeti.PDE.lscOn_lowerHalfLim1D hstab).mono (Set.prod_mono_right Set.Ioc_subset_Icc_self))
      ⟨∫ y, u₀ y, fun x t ht ↦ ⟨TauCeti.PDE.abs_upperHalfLim1D_le ⟨ht.1.le, ht.2⟩ hstab,
        TauCeti.PDE.abs_lowerHalfLim1D_le ⟨ht.1.le, ht.2⟩ hstab⟩⟩ fun δ hδ ↦ ?_
    obtain ⟨r₁, hr₁, hpt⟩ := hinit_pt δ hδ
    set K := M + C_t + 1
    have hK : 0 < K := by positivity
    refine ⟨min r₁ (δ / (12 * K)), lt_min hr₁ (by positivity), fun x y t s ht hs hxy htr hsr ↦ ?_⟩
    have h1 := (abs_le.mp (hpt x t ⟨ht.1.le, ht.2⟩ (htr.trans_le (min_le_left _ _))).1).2
    have h2 := (abs_le.mp (hpt y s ⟨hs.1.le, hs.2⟩ (hsr.trans_le (min_le_left _ _))).2).1
    have h3 : |v₀ x - v₀ y| ≤ δ / 12 := by
      calc |v₀ x - v₀ y| ≤ M * |x - y| := hv₀_lip x y
        _ ≤ K * (δ / (12 * K)) := mul_le_mul (by linarith) (hxy.trans_le (min_le_right _ _)).le
            (abs_nonneg _) hK.le
        _ = δ / 12 := by field_simp [hK.ne']
    linarith [(abs_le.mp h3).2]
  have hv0_eq : ∀ x, vLim x 0 = v₀ x := fun x ↦
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ by
      obtain ⟨r, hr, hpt⟩ := hinit_pt δ hδ
      linarith [(hpt x 0 (Set.left_mem_Icc.mpr hT.le) hr).1]) (abs_nonneg _)))
  have hv_eq_lo : ∀ x, ∀ t ∈ Set.Icc 0 T, vLower x t = vLim x t := fun x t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · have hv0_lo : vLower x 0 = v₀ x :=
        sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ by
          obtain ⟨r, hr, hpt⟩ := hinit_pt δ hδ
          linarith [(hpt x 0 (Set.left_mem_Icc.mpr hT.le) hr).2]) (abs_nonneg _)))
      rw [hv0_eq x, hv0_lo]
    · exact le_antisymm (TauCeti.PDE.lowerHalfLim1D_le_upperHalfLim1D ht hstab)
        (hup_le_lo x t ⟨htpos, ht.2⟩)
  have hv_cont : ContinuousOn (Function.uncurry vLim) (Set.univ ×ˢ Set.Icc 0 T) := by
    have hlsc : LowerSemicontinuousOn (Function.uncurry vLim) (Set.univ ×ˢ Set.Icc 0 T) := by
      intro ⟨x, t⟩ ⟨_, ht⟩ c hc
      have hc' : c < vLower x t := by rwa [hv_eq_lo x t ht]
      have hmem := TauCeti.PDE.lscOn_lowerHalfLim1D hstab (x, t) ⟨trivial, ht⟩ c hc'
      rw [eventually_nhdsWithin_iff] at hmem ⊢
      exact hmem.mono fun q hq hqmem ↦ by
        change c < vLim q.1 q.2
        rw [← hv_eq_lo q.1 q.2 hqmem.2]
        exact hq hqmem
    exact continuousOn_of_uscOn_of_lscOn (TauCeti.PDE.uscOn_upperHalfLim1D hstab) hlsc
  have hv_tend := TauCeti.PDE.tendstoLocallyUniformlyOn_of_upperHalfLim1D_eq_lowerHalfLim1D
    hstab hv_cont (fun _ _ _ ↦ rfl) hv_eq_lo
  have hv_pt : ∀ x, ∀ t ∈ Set.Icc 0 T, Tendsto (fun N ↦ vN N x t) atTop (𝓝 (vLim x t)) :=
    fun x t ht ↦ hv_tend.tendsto_at (a := (x, t)) ⟨trivial, ht⟩
  have hv_bd : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ vLim x t ∧ vLim x t ≤ ∫ y, u₀ y := fun x t ht ↦
    ⟨ge_of_tendsto (hv_pt x t ht) (Eventually.of_forall fun N ↦ (hvN_bd N x t).1),
     le_of_tendsto (hv_pt x t ht) (Eventually.of_forall fun N ↦ (hvN_bd N x t).2)⟩
  have hv_sp : ∀ {x y : ℝ}, x ≤ y → ∀ t ∈ Set.Icc 0 T,
      0 ≤ vLim y t - vLim x t ∧ vLim y t - vLim x t ≤ M * (y - x) := fun {x y} hxy t ht ↦ by
    have hdiff := (hv_pt y t ht).sub (hv_pt x t ht)
    refine ⟨ge_of_tendsto hdiff (Eventually.of_forall fun N ↦ ?_), ?_⟩
    · dsimp only [vN]; simp_rw [TauCeti.PDE.fdScheme1D_apply, ← vGrid_def]
      exact ((hv_grid_bd N).2.1 ⌊t / schemeDt L N⌋₊ hxy).1
    have hrhs : Tendsto (fun N ↦ M * (y - x + schemeDx N)) atTop (𝓝 (M * (y - x))) := by
      simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.sub tendsto_const_nhds).add
        hdx_lim))
    refine le_of_tendsto_of_tendsto hdiff hrhs (Eventually.of_forall fun N ↦ ?_)
    dsimp only [vN]; simp_rw [TauCeti.PDE.fdScheme1D_apply, ← vGrid_def]
    exact ((hv_grid_bd N).2.1 ⌊t / schemeDt L N⌋₊ hxy).2
  have hv_tm : ∀ x, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |vLim x t₁ - vLim x t₂| ≤ C_t * |t₁ - t₂| := fun x t₁ ht₁ t₂ ht₂ ↦ by
    have hdiff := ((hv_pt x t₁ ht₁).sub (hv_pt x t₂ ht₂)).abs
    have hbd_N : ∀ N : ℕ, |vN N x t₁ - vN N x t₂| ≤ C_t * (|t₁ - t₂| + schemeDt L N) := fun N ↦ by
      have hdtN := schemeDt_pos hL_pos N
      set n₁ := ⌊t₁ / schemeDt L N⌋₊
      set n₂ := ⌊t₂ / schemeDt L N⌋₊
      have hn1_lo : t₁ - schemeDt L N < (n₁ : ℝ) * schemeDt L N := by
        have := Nat.lt_floor_add_one (t₁ / schemeDt L N)
        linarith [(div_lt_iff₀ hdtN).mp this]
      have hn1_hi : (n₁ : ℝ) * schemeDt L N ≤ t₁ :=
        (le_div_iff₀ hdtN).mp (Nat.floor_le (div_nonneg ht₁.1 hdtN.le))
      have hn2_lo : t₂ - schemeDt L N < (n₂ : ℝ) * schemeDt L N := by
        have := Nat.lt_floor_add_one (t₂ / schemeDt L N)
        linarith [(div_lt_iff₀ hdtN).mp this]
      have hn2_hi : (n₂ : ℝ) * schemeDt L N ≤ t₂ :=
        (le_div_iff₀ hdtN).mp (Nat.floor_le (div_nonneg ht₂.1 hdtN.le))
      have hndiff : |(n₁ : ℝ) - n₂| * schemeDt L N ≤ |t₁ - t₂| + schemeDt L N := by
        have hpos : |(n₁ : ℝ) * schemeDt L N - n₂ * schemeDt L N| ≤ |t₁ - t₂| + schemeDt L N := by
          rw [abs_le]
          rcases le_total t₁ t₂ with h12 | h12
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
            constructor <;> linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
            constructor <;> linarith
        rw [← sub_mul, abs_mul, abs_of_pos hdtN] at hpos
        exact hpos
      calc |vN N x t₁ - vN N x t₂|
          ≤ C_t * |(n₁ : ℝ) - n₂| * schemeDt L N := by
              dsimp only [vN]
              simp_rw [TauCeti.PDE.fdScheme1D_apply, ← vGrid_def]
              exact (hv_grid_bd N).2.2 n₁ n₂ x
        _ = C_t * (|(n₁ : ℝ) - n₂| * schemeDt L N) := by ring
        _ ≤ C_t * (|t₁ - t₂| + schemeDt L N) := mul_le_mul_of_nonneg_left hndiff hCt0
    have hrhs : Tendsto (fun N ↦ C_t * (|t₁ - t₂| + schemeDt L N)) atTop (𝓝 (C_t * |t₁ - t₂|)) := by
      simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.add hdt_lim))
    exact le_of_tendsto_of_tendsto hdiff hrhs (Eventually.of_forall hbd_N)
  have hv_uc : UniformContinuousOn (Function.uncurry vLim) (Set.univ ×ˢ Set.Icc 0 T) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε / (M + C_t + 1), by positivity, fun ⟨x₁, t₁⟩ h1 ⟨x₂, t₂⟩ h2 hdist ↦ ?_⟩
    have hsp_abs : |vLim x₁ t₁ - vLim x₂ t₁| ≤ M * |x₁ - x₂| := by
      rcases le_total x₁ x₂ with h | h
      · rw [abs_sub_comm, abs_sub_comm x₁ x₂, abs_of_nonneg (hv_sp h t₁ h1.2).1,
          abs_of_nonneg (sub_nonneg.mpr h)]
        exact (hv_sp h t₁ h1.2).2
      · rw [abs_of_nonneg (hv_sp h t₁ h1.2).1, abs_of_nonneg (sub_nonneg.mpr h)]
        exact (hv_sp h t₁ h1.2).2
    have htot : |vLim x₁ t₁ - vLim x₂ t₂| ≤ (M + C_t) * dist (x₁, t₁) (x₂, t₂) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist ⊢
      have hx : |x₁ - x₂| ≤ max |x₁ - x₂| |t₁ - t₂| := le_max_left _ _
      have ht : |t₁ - t₂| ≤ max |x₁ - x₂| |t₁ - t₂| := le_max_right _ _
      calc |vLim x₁ t₁ - vLim x₂ t₂|
          ≤ |vLim x₁ t₁ - vLim x₂ t₁| + |vLim x₂ t₁ - vLim x₂ t₂| := abs_sub_le _ _ _
        _ ≤ M * |x₁ - x₂| + C_t * |t₁ - t₂| := add_le_add hsp_abs (hv_tm x₂ t₁ h1.2 t₂ h2.2)
        _ ≤ (M + C_t) * max |x₁ - x₂| |t₁ - t₂| := by nlinarith [hM0, hCt0]
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq]
    calc |vLim x₁ t₁ - vLim x₂ t₂| ≤ (M + C_t) * dist (x₁, t₁) (x₂, t₂) := htot
      _ < (M + C_t + 1) * (ε / (M + C_t + 1)) := by
          have hnn : 0 ≤ dist (x₁, t₁) (x₂, t₂) := dist_nonneg
          nlinarith
      _ = ε := by field_simp [show M + C_t + 1 ≠ 0 by positivity]
  have hv_sub_visc : TauCeti.PDE.IsParabolicViscositySubsol1D vLim G T :=
    isParabolicViscositySubsol1D_of_smoothBoundedSubsol1D hv_upper_sub
      ((TauCeti.PDE.uscOn_upperHalfLim1D hstab).mono (Set.prod_mono_right Set.Ioc_subset_Icc_self))
      hG_cont
  have hv_neg_sub : TauCeti.PDE.SmoothBoundedSubsol1D (fun x t ↦ -vLim x t)
      (TauCeti.PDE.dualOp1D G) T := by
    rw [TauCeti.PDE.smoothBoundedSubsol1D_iff]
    intro φ hφ ⟨Cφ, hφ_bd⟩ x₀ t₀ ht₀ hmax
    have hmax' : IsLocalMaxOn (fun q : ℝ × ℝ ↦ -vLower q.1 q.2 - φ q.1 q.2)
        (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
      refine hmax.mono fun q hq hqmem ↦ ?_
      change -vLower q.1 q.2 - φ q.1 q.2 ≤ -vLower x₀ t₀ - φ x₀ t₀
      rw [hv_eq_lo q.1 q.2 ⟨hqmem.2.1.le, hqmem.2.2⟩, hv_eq_lo x₀ t₀ ⟨ht₀.1.le, ht₀.2⟩]
      exact hq hqmem
    exact (TauCeti.PDE.smoothBoundedSubsol1D_iff.mp hv_lower_sup) φ hφ ⟨Cφ, hφ_bd⟩ x₀ t₀ ht₀ hmax'
  have hv_sup_visc : TauCeti.PDE.IsParabolicViscositySupersol1D vLim G T :=
    isParabolicViscositySupersol1D_of_smoothBoundedSubsol1D_neg hv_neg_sub
      (hv_cont.mono (Set.prod_mono_right Set.Ioc_subset_Icc_self)).lowerSemicontinuousOn
      hG_cont
  have hv_init_visc : ∀ x : ℝ, Tendsto (Function.uncurry vLim)
      (𝓝[Set.univ ×ˢ Set.Icc 0 T] (x, 0)) (𝓝 (v₀ x)) := fun x ↦ by
    have hct := hv_cont (x, 0) ⟨trivial, Set.left_mem_Icc.mpr hT.le⟩
    rw [ContinuousWithinAt, Function.uncurry_apply_pair, hv0_eq x] at hct
    exact hct
  exact ⟨hv_tend, hv_bd, fun hxy t ht ↦ hv_sp hxy t ht, ⟨C_t, hCt0, hv_tm⟩, hv_uc,
    TauCeti.PDE.isParabolicViscositySol1D_iff.mpr ⟨hv_sub_visc, hv_sup_visc, hv_init_visc⟩⟩

private lemma deriv_mem_Icc_of_localMaxOn_space_lip {v φ : ℝ → ℝ → ℝ} {T M x₀ t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hφ : TauCeti.PDE.IsParabolicTestFun1D φ T)
    (hmax : IsLocalMaxOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2) (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀))
    (hlip : ∀ {x y : ℝ}, x ≤ y → 0 ≤ v y t₀ - v x t₀ ∧ v y t₀ - v x t₀ ≤ M * (y - x)) :
    deriv (fun y ↦ φ y t₀) x₀ ∈ Set.Icc 0 M := by
  obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmax)
  have hcd : ContDiff ℝ 2 (fun y ↦ φ y t₀) :=
    (TauCeti.PDE.isParabolicTestFun1D_iff.mp hφ).2.1 t₀ ht₀
  have hder : HasDerivAt (fun y ↦ φ y t₀) (deriv (fun y ↦ φ y t₀) x₀) x₀ :=
    (hcd.differentiable (by norm_num) x₀).hasDerivAt
  have hp0 : 0 ≤ deriv (fun y ↦ φ y t₀) x₀ := by
    have hle : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun y ↦ φ y t₀) x₀ (x₀ + h) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with h hh
      have hdist : dist (x₀ + h, t₀) (x₀, t₀) < r := by
        rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos hh.1]
        exact ⟨by linarith [hh.2], hr⟩
      have hm := hloc hdist ⟨trivial, ht₀⟩
      change v (x₀ + h) t₀ - φ (x₀ + h) t₀ ≤ v x₀ t₀ - φ x₀ t₀ at hm
      have h0 := (hlip (by linarith [hh.1] : x₀ ≤ x₀ + h)).1
      rw [slope_def_field, add_sub_cancel_left]
      exact div_nonneg (by linarith) hh.1.le
    have htend : Tendsto (fun h ↦ slope (fun y ↦ φ y t₀) x₀ (x₀ + h)) (𝓝[>] 0)
        (𝓝 (deriv (fun y ↦ φ y t₀) x₀)) := by
      have hmap : Tendsto (fun h : ℝ ↦ x₀ + h) (𝓝[>] 0) (𝓝[≠] x₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by simp [hh.ne']⟩
        simpa using ((by fun_prop : Continuous (fun h : ℝ ↦ x₀ + h)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      exact (hasDerivAt_iff_tendsto_slope.mp hder).comp hmap
    exact ge_of_tendsto htend hle
  have hpM : deriv (fun y ↦ φ y t₀) x₀ ≤ M := by
    have hle : ∀ᶠ h in 𝓝[>] (0 : ℝ), slope (fun y ↦ φ y t₀) x₀ (x₀ - h) ≤ M := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with h hh
      have hdist : dist (x₀ - h, t₀) (x₀, t₀) < r := by
        rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos hh.1]
        exact ⟨by linarith [hh.2], hr⟩
      have hm := hloc hdist ⟨trivial, ht₀⟩
      change v (x₀ - h) t₀ - φ (x₀ - h) t₀ ≤ v x₀ t₀ - φ x₀ t₀ at hm
      have hsp := (hlip (by linarith [hh.1] : x₀ - h ≤ x₀)).2
      rw [slope_def_field, sub_sub_cancel_left, div_neg, ← neg_div, neg_sub]
      exact (div_le_iff₀ hh.1).mpr (by linarith)
    have htend : Tendsto (fun h ↦ slope (fun y ↦ φ y t₀) x₀ (x₀ - h)) (𝓝[>] 0)
        (𝓝 (deriv (fun y ↦ φ y t₀) x₀)) := by
      have hmap : Tendsto (fun h : ℝ ↦ x₀ - h) (𝓝[>] 0) (𝓝[≠] x₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by simp [hh.ne']⟩
        simpa using ((by fun_prop : Continuous (fun h : ℝ ↦ x₀ - h)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      exact (hasDerivAt_iff_tendsto_slope.mp hder).comp hmap
    exact le_of_tendsto htend hle
  exact ⟨hp0, hpM⟩

private lemma deriv_mem_Icc_of_localMinOn_space_lip {v φ : ℝ → ℝ → ℝ} {T M x₀ t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hφ : TauCeti.PDE.IsParabolicTestFun1D φ T)
    (hmin : IsLocalMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2) (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀))
    (hlip : ∀ {x y : ℝ}, x ≤ y → 0 ≤ v y t₀ - v x t₀ ∧ v y t₀ - v x t₀ ≤ M * (y - x)) :
    deriv (fun y ↦ φ y t₀) x₀ ∈ Set.Icc 0 M := by
  obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmin)
  have hcd : ContDiff ℝ 2 (fun y ↦ φ y t₀) :=
    (TauCeti.PDE.isParabolicTestFun1D_iff.mp hφ).2.1 t₀ ht₀
  have hder : HasDerivAt (fun y ↦ φ y t₀) (deriv (fun y ↦ φ y t₀) x₀) x₀ :=
    (hcd.differentiable (by norm_num) x₀).hasDerivAt
  have hp0 : 0 ≤ deriv (fun y ↦ φ y t₀) x₀ := by
    have hle : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun y ↦ φ y t₀) x₀ (x₀ - h) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with h hh
      have hdist : dist (x₀ - h, t₀) (x₀, t₀) < r := by
        rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos hh.1]
        exact ⟨by linarith [hh.2], hr⟩
      have hm := hloc hdist ⟨trivial, ht₀⟩
      change v x₀ t₀ - φ x₀ t₀ ≤ v (x₀ - h) t₀ - φ (x₀ - h) t₀ at hm
      have h0 := (hlip (by linarith [hh.1] : x₀ - h ≤ x₀)).1
      rw [slope_def_field, sub_sub_cancel_left, div_neg, ← neg_div, neg_sub]
      exact div_nonneg (by linarith) hh.1.le
    have htend : Tendsto (fun h ↦ slope (fun y ↦ φ y t₀) x₀ (x₀ - h)) (𝓝[>] 0)
        (𝓝 (deriv (fun y ↦ φ y t₀) x₀)) := by
      have hmap : Tendsto (fun h : ℝ ↦ x₀ - h) (𝓝[>] 0) (𝓝[≠] x₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by simp [hh.ne']⟩
        simpa using ((by fun_prop : Continuous (fun h : ℝ ↦ x₀ - h)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      exact (hasDerivAt_iff_tendsto_slope.mp hder).comp hmap
    exact ge_of_tendsto htend hle
  have hpM : deriv (fun y ↦ φ y t₀) x₀ ≤ M := by
    have hle : ∀ᶠ h in 𝓝[>] (0 : ℝ), slope (fun y ↦ φ y t₀) x₀ (x₀ + h) ≤ M := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with h hh
      have hdist : dist (x₀ + h, t₀) (x₀, t₀) < r := by
        rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos hh.1]
        exact ⟨by linarith [hh.2], hr⟩
      have hm := hloc hdist ⟨trivial, ht₀⟩
      change v x₀ t₀ - φ x₀ t₀ ≤ v (x₀ + h) t₀ - φ (x₀ + h) t₀ at hm
      have hsp := (hlip (by linarith [hh.1] : x₀ ≤ x₀ + h)).2
      rw [slope_def_field, add_sub_cancel_left]
      exact (div_le_iff₀ hh.1).mpr (by linarith)
    have htend : Tendsto (fun h ↦ slope (fun y ↦ φ y t₀) x₀ (x₀ + h)) (𝓝[>] 0)
        (𝓝 (deriv (fun y ↦ φ y t₀) x₀)) := by
      have hmap : Tendsto (fun h : ℝ ↦ x₀ + h) (𝓝[>] 0) (𝓝[≠] x₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by simp [hh.ne']⟩
        simpa using ((by fun_prop : Continuous (fun h : ℝ ↦ x₀ + h)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      exact (hasDerivAt_iff_tendsto_slope.mp hder).comp hmap
    exact le_of_tendsto htend hle
  exact ⟨hp0, hpM⟩

/-- Transfers `IsParabolicViscositySol1D` from the clamped operator `fun p X ↦ -deriv modΨ p * X`
to the original operator `fun p X ↦ -(deriv Ψ p) * X` whenever `deriv modΨ = deriv Ψ` on `[0, M]`
and `v_sol` has spatial slope in `[0, M]`. -/
theorem isParabolicViscositySol1D_modPsi_to_Psi {Ψ modΨ v₀ : ℝ → ℝ}
    {v_sol : ℝ → ℝ → ℝ} {M T : ℝ}
    (heq : ∀ r ∈ Set.Icc 0 M, deriv modΨ r = deriv Ψ r)
    (hlip : ∀ {x y : ℝ}, x ≤ y → ∀ t ∈ Set.Icc 0 T,
      0 ≤ v_sol y t - v_sol x t ∧ v_sol y t - v_sol x t ≤ M * (y - x))
    (hsol : TauCeti.PDE.IsParabolicViscositySol1D v_sol (fun p X ↦ -deriv modΨ p * X) v₀ T) :
    TauCeti.PDE.IsParabolicViscositySol1D v_sol (fun p X ↦ -(deriv Ψ p) * X) v₀ T := by
  rw [TauCeti.PDE.isParabolicViscositySol1D_iff] at hsol ⊢
  refine ⟨?_, ?_, hsol.2.2⟩
  · rw [TauCeti.PDE.isParabolicViscositySubsol1D_iff]
    intro φ hφ x₀ t₀ ht₀ hmax
    have hsub := TauCeti.PDE.isParabolicViscositySubsol1D_iff.mp hsol.1 φ hφ x₀ t₀ ht₀ hmax
    have hp := deriv_mem_Icc_of_localMaxOn_space_lip ht₀ hφ hmax
      (fun {x y} hxy ↦ hlip hxy t₀ ⟨ht₀.1.le, ht₀.2⟩)
    simpa [heq _ hp] using hsub
  · rw [TauCeti.PDE.isParabolicViscositySupersol1D_iff]
    intro φ hφ x₀ t₀ ht₀ hmin
    have hsup := TauCeti.PDE.isParabolicViscositySupersol1D_iff.mp hsol.2.1 φ hφ x₀ t₀ ht₀ hmin
    have hp := deriv_mem_Icc_of_localMinOn_space_lip ht₀ hφ hmin
      (fun {x y} hxy ↦ hlip hxy t₀ ⟨ht₀.1.le, ht₀.2⟩)
    simpa [heq _ hp] using hsup

/-- **Smooth-data distributional-to-viscosity correspondence (`t.id`, smooth case)**:
if `Ψ ∈ C²(ℝ)` is nondecreasing with `Ψ 0 = 0`, `u₀ ∈ C_c^∞(ℝ)` is nonnegative with
`supp u₀ ⊆ (-R₀, R₀)`, `T > 0`, and `u` is a distributional solution of `u_t - (Ψ(u))_{xx} = 0`
on `ℝ × (0, T]` with initial datum `u₀`, then the spatial antiderivative
`v(x, t) = ∫_{-∞}^x u(y, t) dy` satisfies `0 ≤ v(x, t) ≤ ∫ u₀`, is uniformly continuous on
`ℝ × [0, T]`, and is a viscosity solution (`TauCeti.PDE.IsParabolicViscositySol1D`) of
`v_t - Ψ'(v_x) v_{xx} = 0` on `ℝ × (0, T]` with initial value `v₀(x) = ∫_{-∞}^x u₀(y) dy`. -/
theorem filtration_visc_of_smooth {Ψ u₀ : ℝ → ℝ} (hΨ0 : Ψ 0 = 0)
    (hΨ_cd : ContDiff ℝ 2 Ψ) (hΨ_mono : Monotone Ψ) {R₀ T : ℝ} (hR₀ : 0 < R₀) (hT : 0 < T)
    (hu₀_cd : ContDiff ℝ ∞ u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_supp : ∀ x, R₀ ≤ |x| → u₀ x = 0)
    {u : ℝ → ℝ → ℝ} (hu_sol : IsDistributionalFiltrationSol1D Ψ u₀ u T) :
    let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
    let v : ℝ → ℝ → ℝ := fun x t ↦ ∫ y in Set.Iic x, u y t
    (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t ∧ v x t ≤ ∫ y, u₀ y) ∧
    UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) ∧
    TauCeti.PDE.IsParabolicViscositySol1D v (fun p X ↦ -(deriv Ψ p) * X) v₀ T := by
  intro v₀ v
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn
    hu₀_cd.continuous.continuousOn
  set M := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hu₀_le : ∀ x, u₀ x ≤ M := fun x ↦ by
    by_cases hx : R₀ ≤ |x|
    · simpa [hu₀_supp x hx] using hM0
    · push Not at hx
      have hxI : x ∈ Set.Icc (-R₀) R₀ := abs_le.mp hx.le
      have h1 := hM₀ x hxI
      rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn x)] at h1
      exact h1.trans (le_max_left M₀ 0)
  let modΨ : ℝ → ℝ := fun r ↦ Ψ (smoothClamp M r)
  obtain ⟨hmod_cd, -, hmod_eq_Icc, L, hL, hmod_deriv, hmod_lip⟩ :=
    deriv_modPsi_global_bound hΨ_cd hΨ_mono hM0
  have hmod0 : modΨ 0 = 0 := (hmod_eq_Icc 0 ⟨le_rfl, hM0⟩).1.trans hΨ0
  let vN : ℕ → ℝ → ℝ → ℝ := fun N x t ↦
    TauCeti.PDE.fdScheme1D (schemeDt L N) (schemeDx N) (schemeGN modΨ (schemeDx N)) v₀ x t
  let vLim : ℝ → ℝ → ℝ := TauCeti.PDE.upperHalfLim1D vN T
  obtain ⟨hv_tend, hv_bd, hv_sp, -, hv_uc, hv_visc_mod⟩ :=
    vScheme_tendstoLocallyUniformly_viscSol hmod0 hmod_cd hL hR₀ hT hmod_deriv hmod_lip
      hu₀_cd hu₀_nn hu₀_le hu₀_supp
  have hv_visc_lim : TauCeti.PDE.IsParabolicViscositySol1D vLim
      (fun p X ↦ -(deriv Ψ p) * X) v₀ T :=
    isParabolicViscositySol1D_modPsi_to_Psi (fun r hr ↦ (hmod_eq_Icc r hr).2) hv_sp hv_visc_mod
  have hv_pt : ∀ x, ∀ t ∈ Set.Icc 0 T, Tendsto (fun N ↦ vN N x t) atTop (𝓝 (vLim x t)) :=
    fun x t ht ↦ hv_tend.tendsto_at (a := (x, t)) ⟨trivial, ht⟩
  obtain ⟨u_bar, hu_bar_sol, hv_bar_eq⟩ :=
    exists_distributional_sol_of_uScheme hmod0 hmod_cd hL hR₀ hT hmod_lip
      (fun r hr ↦ (hmod_eq_Icc r hr).1) hu₀_cd hu₀_nn hu₀_le hu₀_supp hv_pt
  have hu_uniq := filtration_distributional_uniqueness_1D hΨ_cd.continuous hΨ_mono hT
    hu_sol hu_bar_sol
  have hv_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, v x t = vLim x t := fun x t ht ↦ by
    dsimp only [v]
    rw [hv_bar_eq x t ht]
    exact MeasureTheory.integral_congr_ae (ae_restrict_of_ae (hu_uniq t ht))
  refine ⟨fun x t ht ↦ ?_, ?_, ?_⟩
  · rw [hv_eq x t ht]
    exact hv_bd x t ht
  · exact hv_uc.congr fun q hq ↦ (hv_eq q.1 q.2 hq.2).symm
  · rw [TauCeti.PDE.isParabolicViscositySol1D_iff] at hv_visc_lim ⊢
    rcases hv_visc_lim with ⟨hv_sub, hv_sup, hv_init⟩
    refine ⟨?_, ?_, fun x ↦ ?_⟩
    · rw [TauCeti.PDE.isParabolicViscositySubsol1D_iff] at hv_sub ⊢
      intro φ hφ x₀ t₀ ht₀ hmax
      refine hv_sub φ hφ x₀ t₀ ht₀ ?_
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
      refine hmax.mono fun q hq hqmem ↦ ?_
      change vLim q.1 q.2 - φ q.1 q.2 ≤ vLim x₀ t₀ - φ x₀ t₀
      rw [← hv_eq q.1 q.2 ⟨hqmem.2.1.le, hqmem.2.2⟩, ← hv_eq x₀ t₀ ⟨ht₀.1.le, ht₀.2⟩]
      exact hq hqmem
    · rw [TauCeti.PDE.isParabolicViscositySupersol1D_iff] at hv_sup ⊢
      intro φ hφ x₀ t₀ ht₀ hmin
      refine hv_sup φ hφ x₀ t₀ ht₀ ?_
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
      refine hmin.mono fun q hq hqmem ↦ ?_
      change vLim x₀ t₀ - φ x₀ t₀ ≤ vLim q.1 q.2 - φ q.1 q.2
      rw [← hv_eq q.1 q.2 ⟨hqmem.2.1.le, hqmem.2.2⟩, ← hv_eq x₀ t₀ ⟨ht₀.1.le, ht₀.2⟩]
      exact hq hqmem
    · exact (hv_init x).congr' (eventually_nhdsWithin_of_forall fun q hq ↦ by
        rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hv_eq q.1 q.2 hq.2])

end BarlesSouganidisLimit

/-! ### 3. Positive and Negative Witnesses for `filtration_visc_of_smooth` -/

section SchemeWitnesses

/-- Positive witness for `filtration_visc_of_smooth`: for `Ψ = 0` and the nontrivial bump initial
datum `u₀(x) = smoothTransition (1 - x²)`, the stationary solution `u(x, t) = u₀(x)` produces a
nontrivial bounded uniformly continuous viscosity solution `v(x, t) = ∫_{-∞}^x u₀(y) dy` with
strictly positive total mass `0 < ∫ u₀`. -/
theorem filtration_visc_of_smooth_zero_nonlinearity_witness :
    ∃ u₀ : ℝ → ℝ, 0 < ∫ y, u₀ y ∧
      let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ v₀ x ∧ v₀ x ≤ ∫ y, u₀ y) ∧
      UniformContinuousOn (Function.uncurry fun x _ ↦ v₀ x) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
      TauCeti.PDE.IsParabolicViscositySol1D (fun x _ ↦ v₀ x)
        (fun p X ↦ -(deriv (fun _ : ℝ ↦ (0 : ℝ)) p) * X) v₀ 1 := by
  let u₀ : ℝ → ℝ := fun x ↦ Real.smoothTransition (1 - x ^ 2)
  have hu₀_cd : ContDiff ℝ ∞ u₀ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hu₀_nn : ∀ x, 0 ≤ u₀ x := fun x ↦ Real.smoothTransition.nonneg _
  have hu₀_supp : ∀ x, 1 ≤ |x| → u₀ x = 0 := fun x hx ↦
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])
  have hu₀_int : Integrable u₀ := integrable_of_bounded_supp hu₀_cd.continuous hu₀_supp
  have hu_sol : IsDistributionalFiltrationSol1D (fun _ ↦ 0) u₀ (fun x _ ↦ u₀ x) 1 :=
    isDistributionalFiltrationSol1D_of_classical continuous_const zero_lt_one
      (fun _ _ ↦ hu₀_int) (fun _ _ ↦ by simpa using tendsto_const_nhds)
      ⟨1, fun _ _ ↦ Eventually.of_forall fun x ↦ by
        rw [abs_of_nonneg (hu₀_nn x)]
        exact Real.smoothTransition.le_one _⟩
      (Eventually.of_forall fun _ ↦ rfl) (u_t := fun _ _ ↦ 0) (p_x := fun _ _ ↦ 0)
      continuousOn_const (fun _ _ _ ↦ hasDerivAt_const _ _)
      (fun _ _ _ ↦ hasDerivAt_const _ _) (fun _ _ _ ↦ hasDerivAt_const _ _)
  have hvisc := filtration_visc_of_smooth rfl contDiff_const monotone_const zero_lt_one zero_lt_one
    hu₀_cd hu₀_nn hu₀_supp hu_sol
  have hpos : 0 < ∫ y, u₀ y := by
    have hsp : ∫ y, u₀ y = ∫ y in (-1 : ℝ)..1, u₀ y := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Set.Ioc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        have h1 : 1 ≤ |y| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
          rcases hy with hy | hy
          · exact le_trans (by linarith) (neg_le_abs y)
          · exact le_trans hy.le (le_abs_self y)
        exact hu₀_supp y h1
    rw [hsp]
    exact intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hu₀_cd.continuous.continuousOn
      (fun y _ ↦ hu₀_nn y) ⟨0, ⟨by norm_num, by norm_num⟩, by simp [u₀]⟩
  exact ⟨u₀, hpos, hvisc⟩

/-- Negative witness showing the distributional solution hypothesis `hu_sol` in
`filtration_visc_of_smooth` cannot be dropped: for the nontrivial bump `u₀` and `Ψ = 0`, the zero
field `u = 0` has antiderivative `v = 0` which fails `IsParabolicViscositySol1D` at `t = 0`. -/
theorem not_isParabolicViscositySol1D_zero_of_nontrivial_u0 :
    ∃ u₀ : ℝ → ℝ,
      let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
      ¬ TauCeti.PDE.IsParabolicViscositySol1D (fun _ _ ↦ 0)
        (fun p X ↦ -(deriv (fun _ : ℝ ↦ (0 : ℝ)) p) * X) v₀ 1 := by
  let u₀ : ℝ → ℝ := fun x ↦ Real.smoothTransition (1 - x ^ 2)
  refine ⟨u₀, fun hsol ↦ ?_⟩
  have h0 := TauCeti.PDE.eq_initial_of_isParabolicViscositySol1D zero_le_one hsol
    continuousOn_const 1
  have hu₀_cd : ContDiff ℝ ∞ u₀ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hu₀_nn : ∀ x, 0 ≤ u₀ x := fun x ↦ Real.smoothTransition.nonneg _
  have hu₀_supp : ∀ x, 1 ≤ |x| → u₀ x = 0 := fun x hx ↦
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])
  have hu₀_int : Integrable u₀ := integrable_of_bounded_supp hu₀_cd.continuous hu₀_supp
  have hv0_pos : 0 < ∫ y in Set.Iic (1 : ℝ), u₀ y := by
    have hle : ∫ y in (-1 : ℝ)..1, u₀ y ≤ ∫ y in Set.Iic (1 : ℝ), u₀ y := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact setIntegral_mono_set hu₀_int.integrableOn (Eventually.of_forall hu₀_nn)
        (Eventually.of_forall fun _ hy ↦ hy.2)
    have hpos : 0 < ∫ y in (-1 : ℝ)..1, u₀ y :=
      intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hu₀_cd.continuous.continuousOn
        (fun y _ ↦ hu₀_nn y) ⟨0, ⟨by norm_num, by norm_num⟩, by simp [u₀]⟩
    exact hpos.trans_le hle
  linarith

end SchemeWitnesses

end PorousMedium

