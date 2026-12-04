/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicViscosity.ParabolicMaxPrinciple

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Matrix.Order

/-!
# One-Dimensional Parabolic Viscosity Solutions, Consistency, and Stability

Foundations (under standard Lean axioms) for one-dimensional parabolic viscosity solutions of
`v_t + G(v_x, v_{xx}) = 0` on `ℝ × (0, T]`, semijet bridge to `parabolicSuperjet1Closure`,
classical-to-viscosity consistency, and Crandall--Lions stability.

## Main declarations

* `TauCeti.PDE.IsDegenerateElliptic1D`, `TauCeti.PDE.dualOp1D`, `TauCeti.PDE.IsParabolicTestFun1D`,
  `TauCeti.PDE.IsParabolicViscositySubsol1D`, `TauCeti.PDE.IsParabolicViscositySupersol1D`,
  `TauCeti.PDE.IsParabolicViscositySol1D`: 1D parabolic viscosity definitions and sign duality.
* `TauCeti.PDE.SmoothBoundedSubsol1D`,
  `TauCeti.PDE.le_zero_of_mem_parabolicSuperjet1Closure_of_subsol`,
  `TauCeti.PDE.zero_le_of_mem_parabolicSubjet1Closure_of_supersol`: semijet closure bridges.
* `TauCeti.PDE.isParabolicViscositySubsol1D_of_classical`,
  `TauCeti.PDE.isParabolicViscositySupersol1D_of_classical`,
  `TauCeti.PDE.isParabolicViscositySol1D_of_classical`,
  `TauCeti.PDE.isParabolicViscositySubsol1D_of_tendstoLocallyUniformly`,
  `TauCeti.PDE.isParabolicViscositySupersol1D_of_tendstoLocallyUniformly`: classical-to-viscosity
  consistency and Crandall--Lions stability.
* `TauCeti.PDE.isDegenerateElliptic1D_neg_snd`, `TauCeti.PDE.not_isDegenerateElliptic1D_snd`,
  `TauCeti.PDE.not_isParabolicViscositySubsol1D_time_linear`,
  `TauCeti.PDE.heat_quadratic_isParabolicViscositySol1D`: non-vacuity and separation witnesses.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Matrix Metric Set Topology
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Part 1: 1D Parabolic Viscosity Solutions and Semijet Bridges -/

section Definitions

/-- One-dimensional degenerate ellipticity of `G : ℝ → ℝ → ℝ`:
`a ≤ b → G p b ≤ G p a` for all `p, a, b : ℝ`. -/
def IsDegenerateElliptic1D (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ p a b : ℝ, a ≤ b → G p b ≤ G p a

/-- Definitional unfolding of `TauCeti.PDE.IsDegenerateElliptic1D`. -/
theorem isDegenerateElliptic1D_def (G : ℝ → ℝ → ℝ) :
    IsDegenerateElliptic1D G = ∀ p a b : ℝ, a ≤ b → G p b ≤ G p a := by
  rw [IsDegenerateElliptic1D]

/-- Characterization of `TauCeti.PDE.IsDegenerateElliptic1D`. -/
@[simp, grind =]
theorem isDegenerateElliptic1D_iff {G : ℝ → ℝ → ℝ} :
    IsDegenerateElliptic1D G ↔ ∀ p a b : ℝ, a ≤ b → G p b ≤ G p a := by
  rw [isDegenerateElliptic1D_def]

/-- Antitonicity of `G p` under `IsDegenerateElliptic1D G`. -/
theorem IsDegenerateElliptic1D.antitone {G : ℝ → ℝ → ℝ} (hG : IsDegenerateElliptic1D G)
    (p : ℝ) : Antitone (G p) :=
  fun _ _ hab ↦ hG p _ _ hab

/-- Dual operator `G^*(p, X) = -G(-p, -X)` for supersolution-to-subsolution sign duality. -/
def dualOp1D (G : ℝ → ℝ → ℝ) (p X : ℝ) : ℝ := -G (-p) (-X)

/-- Definitional unfolding of `TauCeti.PDE.dualOp1D`. -/
theorem dualOp1D_def (G : ℝ → ℝ → ℝ) (p X : ℝ) :
    dualOp1D G p X = -G (-p) (-X) := by
  rw [dualOp1D]

@[simp, grind =]
theorem dualOp1D_apply (G : ℝ → ℝ → ℝ) (p X : ℝ) :
    dualOp1D G p X = -G (-p) (-X) :=
  dualOp1D_def G p X

/-- `dualOp1D` preserves degenerate ellipticity. -/
theorem isDegenerateElliptic1D_dualOp1D_iff {G : ℝ → ℝ → ℝ} :
    IsDegenerateElliptic1D (dualOp1D G) ↔ IsDegenerateElliptic1D G := by
  simp only [isDegenerateElliptic1D_iff, dualOp1D_apply, neg_le_neg_iff]
  refine ⟨fun h p a b hab ↦ ?_, fun h p a b hab ↦ h (-p) (-b) (-a) (neg_le_neg hab)⟩
  simpa using h (-p) (-b) (-a) (neg_le_neg hab)

/-- `dualOp1D` preserves continuity. -/
theorem continuous_dualOp1D {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G)) :
    Continuous (Function.uncurry (dualOp1D G)) := by
  change Continuous (fun q : ℝ × ℝ ↦ dualOp1D G q.1 q.2)
  simp only [dualOp1D_apply]
  exact (hG.comp (continuous_fst.neg.prodMk continuous_snd.neg)).neg

/-- Admissible `C^{2,1}` parabolic test function `φ : ℝ → ℝ → ℝ` on `ℝ × Ioc 0 T`:
jointly continuous on `ℝ × Ioc 0 T`, `C²` in space for each `t ∈ Ioc 0 T`, differentiable in time
within `Ioc 0 T`, with jointly continuous `φ_t`, `φ_x`, and `φ_{xx}` on `ℝ × Ioc 0 T`. -/
def IsParabolicTestFun1D (φ : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn (Function.uncurry φ) (Set.univ ×ˢ Set.Ioc 0 T) ∧
  (∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (fun x ↦ φ x t)) ∧
  (∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T, DifferentiableWithinAt ℝ (fun s ↦ φ x s) (Set.Ioc 0 T) t) ∧
  ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ φ q.1 s) (Set.Ioc 0 T) q.2)
    (Set.univ ×ˢ Set.Ioc 0 T) ∧
  ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ φ y q.2) q.1) (Set.univ ×ˢ Set.Ioc 0 T) ∧
  ContinuousOn (fun q : ℝ × ℝ ↦ deriv (deriv (fun y ↦ φ y q.2)) q.1)
    (Set.univ ×ˢ Set.Ioc 0 T)

/-- Definitional unfolding of `TauCeti.PDE.IsParabolicTestFun1D`. -/
theorem isParabolicTestFun1D_def (φ : ℝ → ℝ → ℝ) (T : ℝ) :
    IsParabolicTestFun1D φ T =
      (ContinuousOn (Function.uncurry φ) (Set.univ ×ˢ Set.Ioc 0 T) ∧
      (∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (fun x ↦ φ x t)) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T, DifferentiableWithinAt ℝ (fun s ↦ φ x s) (Set.Ioc 0 T) t) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ φ q.1 s) (Set.Ioc 0 T) q.2)
        (Set.univ ×ˢ Set.Ioc 0 T) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ φ y q.2) q.1) (Set.univ ×ˢ Set.Ioc 0 T) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ deriv (deriv (fun y ↦ φ y q.2)) q.1)
        (Set.univ ×ˢ Set.Ioc 0 T)) := by
  rw [IsParabolicTestFun1D]

/-- Characterization of `TauCeti.PDE.IsParabolicTestFun1D`. -/
@[grind =]
theorem isParabolicTestFun1D_iff {φ : ℝ → ℝ → ℝ} {T : ℝ} :
    IsParabolicTestFun1D φ T ↔
      ContinuousOn (Function.uncurry φ) (Set.univ ×ˢ Set.Ioc 0 T) ∧
      (∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (fun x ↦ φ x t)) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T, DifferentiableWithinAt ℝ (fun s ↦ φ x s) (Set.Ioc 0 T) t) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ φ q.1 s) (Set.Ioc 0 T) q.2)
        (Set.univ ×ˢ Set.Ioc 0 T) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ φ y q.2) q.1) (Set.univ ×ˢ Set.Ioc 0 T) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ deriv (deriv (fun y ↦ φ y q.2)) q.1)
        (Set.univ ×ˢ Set.Ioc 0 T) := by
  rw [isParabolicTestFun1D_def]

private lemma continuousOn_deriv_uncurry {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2) ∧
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun y ↦ φ y q.2) q.1) ∧
    Continuous (fun q : ℝ × ℝ ↦ deriv (deriv (fun y ↦ φ y q.2)) q.1) := by
  have hf1 : Continuous (fderiv ℝ (Function.uncurry φ)) := hφ.continuous_fderiv (by norm_num)
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry φ))) :=
    (hφ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hdt : (fun q : ℝ × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2) =
      fun q ↦ fderiv ℝ (Function.uncurry φ) q (0, 1) := by
    ext q
    have hline : HasDerivAt (fun s : ℝ ↦ (q.1, s)) (0, 1) q.2 := by
      simpa using ((hasDerivAt_const q.2 q.1).hasFDerivAt.prodMk
        (hasDerivAt_id q.2).hasFDerivAt).hasDerivAt
    exact ((hφ.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt q.2 hline).deriv
  have hdx : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ φ y q.2) q.1) =
      fun q ↦ fderiv ℝ (Function.uncurry φ) q (1, 0) := by
    ext q
    have hline : HasDerivAt (fun y : ℝ ↦ (y, q.2)) (1, 0) q.1 := by
      simpa using ((hasDerivAt_id q.1).hasFDerivAt.prodMk
        (hasDerivAt_const q.1 q.2).hasFDerivAt).hasDerivAt
    exact ((hφ.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt q.1 hline).deriv
  have hdxx : (fun q : ℝ × ℝ ↦ deriv (deriv (fun y ↦ φ y q.2)) q.1) =
      fun q ↦ fderiv ℝ (fderiv ℝ (Function.uncurry φ)) q (1, 0) (1, 0) := by
    ext q
    have hfn : deriv (fun y ↦ φ y q.2) =
        fun y ↦ fderiv ℝ (Function.uncurry φ) (y, q.2) (1, 0) := by
      ext y; exact congrFun hdx (y, q.2)
    rw [hfn]
    have hline : HasDerivAt (fun y : ℝ ↦ (y, q.2)) (1, 0) q.1 := by
      simpa using ((hasDerivAt_id q.1).hasFDerivAt.prodMk
        (hasDerivAt_const q.1 q.2).hasFDerivAt).hasDerivAt
    have hd2 : HasDerivAt (fun y ↦ fderiv ℝ (Function.uncurry φ) (y, q.2))
        (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) q (1, 0)) q.1 :=
      (((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero q).hasFDerivAt.comp_hasDerivAt
        q.1 hline)
    simpa using (hd2.clm_apply (hasDerivAt_const q.1 (1, 0))).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [hdt]; exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp hf1
  · rw [hdx]; exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp hf1
  · rw [hdxx]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ (1, 0)).continuous.comp hf2)

/-- Any jointly `C²` function on `ℝ × ℝ` is a `1D` parabolic test function. -/
theorem IsParabolicTestFun1D.of_contDiff {φ : ℝ → ℝ → ℝ} {T : ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    IsParabolicTestFun1D φ T := by
  obtain ⟨hct, hcx, hcxx⟩ := continuousOn_deriv_uncurry hφ
  have hdt_eq : Set.EqOn (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ φ q.1 s) (Set.Ioc 0 T) q.2)
      (fun q ↦ deriv (fun s ↦ φ q.1 s) q.2) (Set.univ ×ˢ Set.Ioc 0 T) := by
    intro q hq
    have hdiff : DifferentiableAt ℝ (fun s ↦ φ q.1 s) q.2 :=
      (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) q.2
    exact hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T q.2 hq.2)
  rw [isParabolicTestFun1D_iff]
  refine ⟨hφ.continuous.continuousOn, fun t _ ↦ hφ.comp (contDiff_id.prodMk contDiff_const),
    fun x t _ ↦ ((hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num) t).differentiableWithinAt,
    hct.continuousOn.congr hdt_eq, hcx.continuousOn, hcxx.continuousOn⟩

/-- Negation preserves `IsParabolicTestFun1D`. -/
theorem IsParabolicTestFun1D.neg {φ : ℝ → ℝ → ℝ} {T : ℝ} (hφ : IsParabolicTestFun1D φ T) :
    IsParabolicTestFun1D (fun x t ↦ -φ x t) T := by
  rw [isParabolicTestFun1D_iff] at hφ ⊢
  rcases hφ with ⟨h0, h2, hdt, hdtc, hdxc, hdxxc⟩
  refine ⟨h0.neg, fun t ht ↦ (h2 t ht).neg, fun x t ht ↦ (hdt x t ht).neg,
    hdtc.neg.congr fun q hq ↦ ((hdt q.1 q.2 hq.2).hasDerivWithinAt.neg).derivWithin
      (uniqueDiffOn_Ioc 0 T q.2 hq.2),
    hdxc.neg.congr fun q hq ↦ by simp,
    hdxxc.neg.congr fun q hq ↦ ?_⟩
  have h1 : (fun y ↦ deriv (fun z ↦ -φ z q.2) y) = fun y ↦ -deriv (fun z ↦ φ z q.2) y := by
    ext y; exact deriv.neg
  change deriv (fun y ↦ deriv (fun z ↦ -φ z q.2) y) q.1 = -deriv (deriv (fun y ↦ φ y q.2)) q.1
  rw [h1]
  exact deriv.neg

/-- Addition preserves `IsParabolicTestFun1D`. -/
theorem IsParabolicTestFun1D.add {φ ψ : ℝ → ℝ → ℝ} {T : ℝ}
    (hφ : IsParabolicTestFun1D φ T) (hψ : IsParabolicTestFun1D ψ T) :
    IsParabolicTestFun1D (fun x t ↦ φ x t + ψ x t) T := by
  rw [isParabolicTestFun1D_iff] at hφ hψ ⊢
  rcases hφ with ⟨h0, h2, hdt, hdtc, hdxc, hdxxc⟩
  rcases hψ with ⟨g0, g2, gdt, gdtc, gdxc, gdxxc⟩
  refine ⟨h0.add g0, fun t ht ↦ (h2 t ht).add (g2 t ht),
    fun x t ht ↦ (hdt x t ht).add (gdt x t ht),
    (hdtc.add gdtc).congr fun q hq ↦ ((hdt q.1 q.2 hq.2).hasDerivWithinAt.add
      (gdt q.1 q.2 hq.2).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ioc 0 T q.2 hq.2),
    (hdxc.add gdxc).congr fun q hq ↦ ?_,
    (hdxxc.add gdxxc).congr fun q hq ↦ ?_⟩
  · exact (((h2 q.2 hq.2).differentiable (by norm_num) q.1).hasDerivAt.add
      ((g2 q.2 hq.2).differentiable (by norm_num) q.1).hasDerivAt).deriv
  · have hsum : (fun y ↦ deriv (fun z ↦ φ z q.2 + ψ z q.2) y) =
        fun y ↦ deriv (fun z ↦ φ z q.2) y + deriv (fun z ↦ ψ z q.2) y := by
      ext y
      exact (((h2 q.2 hq.2).differentiable (by norm_num) y).hasDerivAt.add
        ((g2 q.2 hq.2).differentiable (by norm_num) y).hasDerivAt).deriv
    change deriv (fun y ↦ deriv (fun z ↦ φ z q.2 + ψ z q.2) y) q.1 = _
    rw [hsum]
    have hd1 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ φ z q.2) y) q.1 :=
      ((h2 q.2 hq.2).deriv' (n := 1)).differentiable one_ne_zero q.1
    have hd2 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z q.2) y) q.1 :=
      ((g2 q.2 hq.2).deriv' (n := 1)).differentiable one_ne_zero q.1
    exact (hd1.hasDerivAt.add hd2.hasDerivAt).deriv

/-- Subtraction preserves `IsParabolicTestFun1D`. -/
theorem IsParabolicTestFun1D.sub {φ ψ : ℝ → ℝ → ℝ} {T : ℝ}
    (hφ : IsParabolicTestFun1D φ T) (hψ : IsParabolicTestFun1D ψ T) :
    IsParabolicTestFun1D (fun x t ↦ φ x t - ψ x t) T := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

private lemma deriv_shift_right {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h x : ℝ) :
    deriv (fun y ↦ f (y + h)) x = deriv f (x + h) := by
  simpa [Function.comp_def] using
    ((hf (x + h)).hasDerivAt.comp x ((hasDerivAt_id x).add_const h)).deriv

/-- Spatial translation preserves `IsParabolicTestFun1D`. -/
theorem IsParabolicTestFun1D.comp_add_left {φ : ℝ → ℝ → ℝ} {T : ℝ}
    (hφ : IsParabolicTestFun1D φ T) (h : ℝ) :
    IsParabolicTestFun1D (fun x t ↦ φ (x + h) t) T := by
  rw [isParabolicTestFun1D_iff] at hφ ⊢
  rcases hφ with ⟨h0, h2, hdt, hdtc, hdxc, hdxxc⟩
  have htr : Continuous (fun q : ℝ × ℝ ↦ (q.1 + h, q.2)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (q.1 + h, q.2))
      (Set.univ ×ˢ Set.Ioc 0 T) (Set.univ ×ˢ Set.Ioc 0 T) := fun _ hq ↦ ⟨trivial, hq.2⟩
  refine ⟨h0.comp htr.continuousOn hmaps,
    fun t ht ↦ (h2 t ht).comp (contDiff_id.add contDiff_const),
    fun x t ht ↦ hdt (x + h) t ht, hdtc.comp htr.continuousOn hmaps, ?_, ?_⟩
  · refine (hdxc.comp htr.continuousOn hmaps).congr fun q hq ↦ ?_
    change deriv (fun y ↦ φ (y + h) q.2) q.1 = deriv (fun y ↦ φ y q.2) (q.1 + h)
    exact deriv_shift_right ((h2 q.2 hq.2).differentiable (by norm_num)) h q.1
  · refine (hdxxc.comp htr.continuousOn hmaps).congr fun q hq ↦ ?_
    have hfn : (fun y ↦ deriv (fun z ↦ φ (z + h) q.2) y) =
        fun y ↦ deriv (fun z ↦ φ z q.2) (y + h) := by
      ext y; exact deriv_shift_right ((h2 q.2 hq.2).differentiable (by norm_num)) h y
    change deriv (fun y ↦ deriv (fun z ↦ φ (z + h) q.2) y) q.1 =
      deriv (deriv (fun y ↦ φ y q.2)) (q.1 + h)
    rw [hfn]
    exact deriv_shift_right (((h2 q.2 hq.2).deriv' (n := 1)).differentiable one_ne_zero) h q.1

/-- One-dimensional parabolic viscosity subsolution of `v_t + G(v_x, v_{xx}) ≤ 0` on
`ℝ × (0, T]`: for every `C^{2,1}` test function `φ`, if `v - φ` attains a local maximum on
`ℝ × Ioc 0 T` at `(x₀, t₀) ∈ ℝ × Ioc 0 T`, then
`φ_t(x₀, t₀) + G(φ_x(x₀, t₀), φ_{xx}(x₀, t₀)) ≤ 0`. -/
def IsParabolicViscositySubsol1D (v : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ → ℝ), IsParabolicTestFun1D φ T →
    ∀ x₀ : ℝ, ∀ t₀ ∈ Set.Ioc 0 T,
      IsLocalMaxOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2) (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) →
        derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ +
          G (deriv (fun y ↦ φ y t₀) x₀) (deriv (deriv (fun y ↦ φ y t₀)) x₀) ≤ 0

/-- Definitional unfolding of `TauCeti.PDE.IsParabolicViscositySubsol1D`. -/
theorem isParabolicViscositySubsol1D_def (v : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) (T : ℝ) :
    IsParabolicViscositySubsol1D v G T =
      (∀ (φ : ℝ → ℝ → ℝ), IsParabolicTestFun1D φ T →
        ∀ x₀ : ℝ, ∀ t₀ ∈ Set.Ioc 0 T,
          IsLocalMaxOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2)
            (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) →
            derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ +
              G (deriv (fun y ↦ φ y t₀) x₀) (deriv (deriv (fun y ↦ φ y t₀)) x₀) ≤ 0) := by
  rw [IsParabolicViscositySubsol1D]

/-- Characterization of `TauCeti.PDE.IsParabolicViscositySubsol1D`. -/
@[grind =]
theorem isParabolicViscositySubsol1D_iff {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ} :
    IsParabolicViscositySubsol1D v G T ↔
      ∀ (φ : ℝ → ℝ → ℝ), IsParabolicTestFun1D φ T →
        ∀ x₀ : ℝ, ∀ t₀ ∈ Set.Ioc 0 T,
          IsLocalMaxOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2)
            (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) →
            derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ +
              G (deriv (fun y ↦ φ y t₀) x₀) (deriv (deriv (fun y ↦ φ y t₀)) x₀) ≤ 0 := by
  rw [isParabolicViscositySubsol1D_def]

/-- One-dimensional parabolic viscosity supersolution of `v_t + G(v_x, v_{xx}) ≥ 0` on
`ℝ × (0, T]`: for every `C^{2,1}` test function `φ`, if `v - φ` attains a local minimum on
`ℝ × Ioc 0 T` at `(x₀, t₀) ∈ ℝ × Ioc 0 T`, then
`0 ≤ φ_t(x₀, t₀) + G(φ_x(x₀, t₀), φ_{xx}(x₀, t₀))`. -/
def IsParabolicViscositySupersol1D (v : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ → ℝ), IsParabolicTestFun1D φ T →
    ∀ x₀ : ℝ, ∀ t₀ ∈ Set.Ioc 0 T,
      IsLocalMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2) (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) →
        0 ≤ derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ +
          G (deriv (fun y ↦ φ y t₀) x₀) (deriv (deriv (fun y ↦ φ y t₀)) x₀)

/-- Definitional unfolding of `TauCeti.PDE.IsParabolicViscositySupersol1D`. -/
theorem isParabolicViscositySupersol1D_def (v : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) (T : ℝ) :
    IsParabolicViscositySupersol1D v G T =
      (∀ (φ : ℝ → ℝ → ℝ), IsParabolicTestFun1D φ T →
        ∀ x₀ : ℝ, ∀ t₀ ∈ Set.Ioc 0 T,
          IsLocalMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2)
            (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) →
            0 ≤ derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ +
              G (deriv (fun y ↦ φ y t₀) x₀) (deriv (deriv (fun y ↦ φ y t₀)) x₀)) := by
  rw [IsParabolicViscositySupersol1D]

/-- Characterization of `TauCeti.PDE.IsParabolicViscositySupersol1D`. -/
@[grind =]
theorem isParabolicViscositySupersol1D_iff {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ} :
    IsParabolicViscositySupersol1D v G T ↔
      ∀ (φ : ℝ → ℝ → ℝ), IsParabolicTestFun1D φ T →
        ∀ x₀ : ℝ, ∀ t₀ ∈ Set.Ioc 0 T,
          IsLocalMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2)
            (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) →
            0 ≤ derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ +
              G (deriv (fun y ↦ φ y t₀) x₀) (deriv (deriv (fun y ↦ φ y t₀)) x₀) := by
  rw [isParabolicViscositySupersol1D_def]

/-- Sign duality between 1D parabolic viscosity supersolutions and subsolutions: `v` is a
supersolution for `G` if and only if `-v` is a subsolution for `dualOp1D G`. -/
theorem isParabolicViscositySupersol1D_iff_neg {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ} :
    IsParabolicViscositySupersol1D v G T ↔
      IsParabolicViscositySubsol1D (fun x t ↦ -v x t) (dualOp1D G) T := by
  rw [isParabolicViscositySupersol1D_iff, isParabolicViscositySubsol1D_iff]
  constructor
  · intro h φ hφ x₀ t₀ ht₀ hmax
    have hmin : IsLocalMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - (-φ q.1 q.2))
        (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) := by
      have hfn : (fun q : ℝ × ℝ ↦ v q.1 q.2 - (-φ q.1 q.2)) =
          fun q ↦ -(-v q.1 q.2 - φ q.1 q.2) := by ext q; ring
      rw [hfn]; exact IsLocalMaxOn.neg hmax
    have hsup := h (fun x t ↦ -φ x t) hφ.neg x₀ t₀ ht₀ hmin
    have hdt : derivWithin (fun s ↦ -φ x₀ s) (Set.Ioc 0 T) t₀ =
        -derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ :=
      ((hφ.2.2.1 x₀ t₀ ht₀).hasDerivWithinAt.neg).derivWithin (uniqueDiffOn_Ioc 0 T t₀ ht₀)
    have hdx : deriv (fun y ↦ -φ y t₀) x₀ = -deriv (fun y ↦ φ y t₀) x₀ := deriv.neg
    have hdxx : deriv (fun y ↦ deriv (fun z ↦ -φ z t₀) y) x₀ =
        -deriv (fun y ↦ deriv (fun z ↦ φ z t₀) y) x₀ := by
      rw [show (fun y ↦ deriv (fun z ↦ -φ z t₀) y) = fun y ↦ -deriv (fun z ↦ φ z t₀) y from
        funext fun _ ↦ deriv.neg]
      exact deriv.neg
    rw [hdt, hdx, hdxx] at hsup
    simp only [dualOp1D_apply]
    linarith
  · intro h φ hφ x₀ t₀ ht₀ hmin
    have hmax : IsLocalMaxOn (fun q : ℝ × ℝ ↦ -v q.1 q.2 - (-φ q.1 q.2))
        (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) := by
      have hfn : (fun q : ℝ × ℝ ↦ -v q.1 q.2 - (-φ q.1 q.2)) =
          fun q ↦ -(v q.1 q.2 - φ q.1 q.2) := by ext q; ring
      rw [hfn]; exact IsLocalMinOn.neg hmin
    have hsub := h (fun x t ↦ -φ x t) hφ.neg x₀ t₀ ht₀ hmax
    have hdt : derivWithin (fun s ↦ -φ x₀ s) (Set.Ioc 0 T) t₀ =
        -derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ :=
      ((hφ.2.2.1 x₀ t₀ ht₀).hasDerivWithinAt.neg).derivWithin (uniqueDiffOn_Ioc 0 T t₀ ht₀)
    have hdx : deriv (fun y ↦ -φ y t₀) x₀ = -deriv (fun y ↦ φ y t₀) x₀ := deriv.neg
    have hdxx : deriv (fun y ↦ deriv (fun z ↦ -φ z t₀) y) x₀ =
        -deriv (fun y ↦ deriv (fun z ↦ φ z t₀) y) x₀ := by
      rw [show (fun y ↦ deriv (fun z ↦ -φ z t₀) y) = fun y ↦ -deriv (fun z ↦ φ z t₀) y from
        funext fun _ ↦ deriv.neg]
      exact deriv.neg
    rw [hdt, hdx, hdxx] at hsub
    simp only [dualOp1D_apply, neg_neg] at hsub
    linarith

/-- One-dimensional parabolic viscosity solution of `v_t + G(v_x, v_{xx}) = 0` on `ℝ × (0, T]`
with initial value `v₀` at `t = 0`: `v` is both a viscosity subsolution and supersolution, and
satisfies initial-boundary continuity `v(y, t) → v₀(x)` as `(y, t) → (x, 0)` within
`ℝ × [0, T]` for every `x : ℝ`. -/
def IsParabolicViscositySol1D (v : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) (T : ℝ) : Prop :=
  IsParabolicViscositySubsol1D v G T ∧
  IsParabolicViscositySupersol1D v G T ∧
  ∀ x : ℝ, Tendsto (Function.uncurry v) (𝓝[Set.univ ×ˢ Set.Icc 0 T] (x, 0)) (𝓝 (v₀ x))

/-- Definitional unfolding of `TauCeti.PDE.IsParabolicViscositySol1D`. -/
theorem isParabolicViscositySol1D_def (v : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) (T : ℝ) :
    IsParabolicViscositySol1D v G v₀ T =
      (IsParabolicViscositySubsol1D v G T ∧
       IsParabolicViscositySupersol1D v G T ∧
       ∀ x : ℝ, Tendsto (Function.uncurry v) (𝓝[Set.univ ×ˢ Set.Icc 0 T] (x, 0)) (𝓝 (v₀ x))) := by
  rw [IsParabolicViscositySol1D]

/-- Characterization of `TauCeti.PDE.IsParabolicViscositySol1D`. -/
@[grind =]
theorem isParabolicViscositySol1D_iff {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {v₀ : ℝ → ℝ} {T : ℝ} :
    IsParabolicViscositySol1D v G v₀ T ↔
      IsParabolicViscositySubsol1D v G T ∧
      IsParabolicViscositySupersol1D v G T ∧
      ∀ x : ℝ, Tendsto (Function.uncurry v) (𝓝[Set.univ ×ˢ Set.Icc 0 T] (x, 0)) (𝓝 (v₀ x)) := by
  rw [isParabolicViscositySol1D_def]

/-- Dual sign characterization for 1D parabolic viscosity subsolutions. -/
theorem isParabolicViscositySubsol1D_iff_neg {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ} :
    IsParabolicViscositySubsol1D v G T ↔
      IsParabolicViscositySupersol1D (fun x t ↦ -v x t) (dualOp1D G) T := by
  have h1 : (fun x t ↦ -(-v x t)) = v := by ext x t; ring
  have h2 : dualOp1D (dualOp1D G) = G := by ext p X; simp [dualOp1D_apply]
  simpa [h1, h2] using (isParabolicViscositySupersol1D_iff_neg (v := fun x t ↦ -v x t)
    (G := dualOp1D G) (T := T)).symm

/-- A continuous 1D parabolic viscosity solution attains its initial condition `v₀` at `t = 0`. -/
theorem eq_initial_of_isParabolicViscositySol1D {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {v₀ : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hsol : IsParabolicViscositySol1D v G v₀ T)
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T)) (x : ℝ) :
    v x 0 = v₀ x := by
  have hmem : (x, (0 : ℝ)) ∈ Set.univ ×ˢ Set.Icc 0 T := ⟨trivial, Set.left_mem_Icc.mpr hT⟩
  have h1 : Tendsto (Function.uncurry v) (𝓝[Set.univ ×ˢ Set.Icc 0 T] (x, 0)) (𝓝 (v x 0)) :=
    hv_cont (x, 0) hmem
  have h2 := hsol.2.2 x
  have : NeBot (𝓝[Set.univ ×ˢ Set.Icc 0 T] (x, (0 : ℝ))) :=
    nhdsWithin_neBot_of_mem hmem
  exact tendsto_nhds_unique h1 h2

/-- Spatial translation invariance of 1D parabolic viscosity subsolutions. -/
theorem IsParabolicViscositySubsol1D.comp_add_left {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : IsParabolicViscositySubsol1D v G T) (h : ℝ) :
    IsParabolicViscositySubsol1D (fun x t ↦ v (x + h) t) G T := by
  intro φ hφ x₀ t₀ ht₀ hmax
  have hmax' : IsLocalMaxOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ (q.1 - h) q.2)
      (Set.univ ×ˢ Set.Ioc 0 T) (x₀ + h, t₀) := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
    obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp hmax
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun q hq hqI ↦ ?_⟩
    have hq' : dist (q.1 - h, q.2) (x₀, t₀) < r := by
      simpa [Prod.dist_eq, Real.dist_eq, sub_sub_eq_add_sub, add_comm] using hq
    simpa [sub_add_cancel] using hloc hq' ⟨trivial, hqI.2⟩
  have hφ' : IsParabolicTestFun1D (fun x t ↦ φ (x - h) t) T := by
    simpa [sub_eq_add_neg] using hφ.comp_add_left (-h)
  have hsub := hv (fun x t ↦ φ (x - h) t) hφ' (x₀ + h) t₀ ht₀ hmax'
  have hdx : deriv (fun y ↦ φ (y - h) t₀) (x₀ + h) = deriv (fun y ↦ φ y t₀) x₀ := by
    simpa [sub_eq_add_neg, add_sub_cancel_right] using deriv_shift_right
      ((isParabolicTestFun1D_iff.mp hφ).2.1 t₀ ht₀ |>.differentiable (by norm_num)) (-h) (x₀ + h)
  have hdxx : deriv (fun y ↦ deriv (fun z ↦ φ (z - h) t₀) y) (x₀ + h) =
      deriv (fun y ↦ deriv (fun z ↦ φ z t₀) y) x₀ := by
    have hfn : (fun y ↦ deriv (fun z ↦ φ (z - h) t₀) y) =
        fun y ↦ deriv (fun z ↦ φ z t₀) (y + (-h)) := funext fun y ↦ by
      simpa [sub_eq_add_neg] using deriv_shift_right
        ((isParabolicTestFun1D_iff.mp hφ).2.1 t₀ ht₀ |>.differentiable (by norm_num)) (-h) y
    change deriv (fun y ↦ deriv (fun z ↦ φ (z - h) t₀) y) (x₀ + h) = _
    rw [hfn]
    simpa [add_neg_cancel_right] using deriv_shift_right
      (((isParabolicTestFun1D_iff.mp hφ).2.1 t₀ ht₀ |>.deriv' (n := 1)).differentiable
        one_ne_zero) (-h) (x₀ + h)
  simpa [add_sub_cancel_right, hdx, hdxx] using hsub

/-- Constant-shift invariance of 1D parabolic viscosity subsolutions. -/
theorem IsParabolicViscositySubsol1D.add_const {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : IsParabolicViscositySubsol1D v G T) (c : ℝ) :
    IsParabolicViscositySubsol1D (fun x t ↦ v x t + c) G T := by
  intro φ hφ x₀ t₀ ht₀ hmax
  refine hv φ hφ x₀ t₀ ht₀ ?_
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
  exact hmax.mono fun q hq hqI ↦ by dsimp only at hq ⊢; linarith [hq hqI]

/-- Constant-shift invariance of 1D parabolic viscosity supersolutions. -/
theorem IsParabolicViscositySupersol1D.add_const {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : IsParabolicViscositySupersol1D v G T) (c : ℝ) :
    IsParabolicViscositySupersol1D (fun x t ↦ v x t + c) G T := by
  rw [isParabolicViscositySupersol1D_iff_neg] at hv ⊢
  simpa only [neg_add] using hv.add_const (-c)

/-- Positive non-vacuity witness: the heat operator `G(p, X) = -X` is degenerate elliptic. -/
theorem isDegenerateElliptic1D_neg_snd : IsDegenerateElliptic1D (fun _ X ↦ -X) :=
  fun _ _ _ hab ↦ neg_le_neg hab

/-- Negative separation witness: the backward heat operator `G(p, X) = X` is not degenerate
elliptic. -/
theorem not_isDegenerateElliptic1D_snd : ¬ IsDegenerateElliptic1D (fun _ X ↦ X) := by
  intro h
  have := h 0 0 1 zero_le_one
  linarith

/-- Negative separation witness: `v(x, t) = t` is not a viscosity subsolution of `v_t ≤ 0`. -/
theorem not_isParabolicViscositySubsol1D_time_linear :
    ¬ IsParabolicViscositySubsol1D (fun _ t ↦ t) (fun _ _ ↦ 0) 1 := by
  intro h
  let φ : ℝ → ℝ → ℝ := fun _ t ↦ t
  have hφ : IsParabolicTestFun1D φ 1 := by
    refine IsParabolicTestFun1D.of_contDiff ?_
    change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.2)
    fun_prop
  have hmax : IsLocalMaxOn (fun q : ℝ × ℝ ↦ q.2 - φ q.1 q.2)
      (Set.univ ×ˢ Set.Ioc 0 1) (0, 1) := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun q _ ↦ by simp [φ]
  have hle := h φ hφ 0 1 ⟨zero_lt_one, le_rfl⟩ hmax
  have hdt : derivWithin (fun s : ℝ ↦ s) (Set.Ioc 0 1) 1 = 1 :=
    (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ioc 0 1 1 ⟨zero_lt_one, le_rfl⟩)
  change derivWithin (fun s : ℝ ↦ s) (Set.Ioc 0 1) 1 + 0 ≤ 0 at hle
  rw [hdt] at hle
  linarith

end Definitions

section SemijetBridge

/-- Canonical embedding of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
def toEuclidean1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ x)

@[simp]
theorem toEuclidean1_apply (x : ℝ) (i : Fin 1) : toEuclidean1 x i = x := by
  rw [toEuclidean1]

@[simp]
theorem toEuclidean1_sub (x y : ℝ) : toEuclidean1 x - toEuclidean1 y = toEuclidean1 (x - y) := by
  ext i; simp

@[simp]
theorem norm_toEuclidean1 (x : ℝ) : ‖toEuclidean1 x‖ = |x| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

@[simp]
theorem inner_toEuclidean1 (x y : ℝ) : ⟪toEuclidean1 x, toEuclidean1 y⟫ = x * y := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma quadPoly1D_props (c a p X C x₀ t₀ T : ℝ) :
    let ψ : ℝ → ℝ → ℝ := fun x t ↦
      c + a * (t - t₀) + p * (x - x₀) + (1 / 2 : ℝ) * X * (x - x₀) ^ 2 + C * (t - t₀) ^ 2
    ContDiff ℝ 2 (Function.uncurry ψ) ∧
    (∀ x, ∀ t ∈ Set.Ioc 0 T,
      derivWithin (fun s ↦ ψ x s) (Set.Ioc 0 T) t = a + 2 * C * (t - t₀) ∧
      deriv (fun y ↦ ψ y t) x = p + X * (x - x₀) ∧
      deriv (deriv (fun y ↦ ψ y t)) x = X) := by
  intro ψ
  refine ⟨by change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
    c + a * (q.2 - t₀) + p * (q.1 - x₀) + (1 / 2 : ℝ) * X * (q.1 - x₀) ^ 2 +
      C * (q.2 - t₀) ^ 2); fun_prop, fun x t ht ↦ ?_⟩
  have hdt : HasDerivAt (fun s ↦ ψ x s) (a + 2 * C * (t - t₀)) t := by
    have h1 : HasDerivAt (fun s ↦ a * (s - t₀)) a t :=
      (((hasDerivAt_id' t).sub_const t₀).const_mul a).congr_deriv (mul_one _)
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2) (2 * (t - t₀)) t :=
      (((hasDerivAt_id' t).sub_const t₀).pow 2).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s ↦ C * (s - t₀) ^ 2) (2 * C * (t - t₀)) t :=
      (hsq.const_mul C).congr_deriv (by ring)
    exact (((h1.const_add c).add_const
      (p * (x - x₀) + (1 / 2 : ℝ) * X * (x - x₀) ^ 2)).add h2).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp only [ψ, Pi.add_apply]; ring)
  have hdx : ∀ y, HasDerivAt (fun z ↦ ψ z t) (p + X * (y - x₀)) y := fun y ↦ by
    have h1 : HasDerivAt (fun z ↦ p * (z - x₀)) p y :=
      (((hasDerivAt_id' y).sub_const x₀).const_mul p).congr_deriv (mul_one _)
    have hsq : HasDerivAt (fun z : ℝ ↦ (z - x₀) ^ 2) (2 * (y - x₀)) y :=
      (((hasDerivAt_id' y).sub_const x₀).pow 2).congr_deriv (by simp)
    have h2 : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * X * (z - x₀) ^ 2) (X * (y - x₀)) y :=
      (hsq.const_mul ((1 / 2 : ℝ) * X)).congr_deriv (by ring)
    exact ((h1.const_add (c + a * (t - t₀) + C * (t - t₀) ^ 2)).add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp only [ψ, Pi.add_apply]; ring)
  refine ⟨hdt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T t ht), (hdx x).deriv, ?_⟩
  have hfn : deriv (fun z ↦ ψ z t) = fun y ↦ p + X * (y - x₀) := funext fun y ↦ (hdx y).deriv
  change deriv (deriv (fun z ↦ ψ z t)) x = X
  rw [hfn]
  simp only [(((hasDerivAt_id' x).sub_const x₀).const_mul X).const_add p |>.deriv, mul_one]

/-- Subtracting a continuous function preserves upper semicontinuity on `s`. -/
theorem uscOn_sub_cont {α : Type*} [TopologicalSpace α] {s : Set α} {u φ : α → ℝ}
    (hu : UpperSemicontinuousOn u s) (hφ : ContinuousOn φ s) :
    UpperSemicontinuousOn (fun q ↦ u q - φ q) s := by
  intro q hq c hc
  change u q - φ q < c at hc
  let ε : ℝ := (c + φ q - u q) / 2
  have hε : 0 < ε := half_pos (by linarith [sub_pos.mpr hc])
  have h1 : ∀ᶠ y in 𝓝[s] q, u y < u q + ε := hu q hq (u q + ε) (by linarith)
  have h2 : ∀ᶠ y in 𝓝[s] q, φ q - ε < φ y :=
    (hφ q hq).eventually (Ioi_mem_nhds (by linarith))
  refine (h1.and h2).mono fun y ⟨hy1, hy2⟩ ↦ ?_
  change u y - φ y < c
  dsimp only [ε] at hy1 hy2
  linarith

/-- Smooth bounded subsolution property on `ℝ × Ioc 0 T`, shared by `IsParabolicViscositySubsol1D`
and Barles--Souganidis upper half-relaxed limits. -/
def SmoothBoundedSubsol1D (u G : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) → (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) →
    ∀ x₀ : ℝ, ∀ t₀ ∈ Set.Ioc 0 T,
      IsLocalMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) →
        derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ +
          G (deriv (fun y ↦ φ y t₀) x₀) (deriv (deriv (fun y ↦ φ y t₀)) x₀) ≤ 0

/-- Definitional unfolding of `TauCeti.PDE.SmoothBoundedSubsol1D`. -/
theorem smoothBoundedSubsol1D_def (u G : ℝ → ℝ → ℝ) (T : ℝ) :
    SmoothBoundedSubsol1D u G T =
      (∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) →
        (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) →
        ∀ x₀ : ℝ, ∀ t₀ ∈ Set.Ioc 0 T,
          IsLocalMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2)
            (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) →
            derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ +
              G (deriv (fun y ↦ φ y t₀) x₀) (deriv (deriv (fun y ↦ φ y t₀)) x₀) ≤ 0) := by
  rw [SmoothBoundedSubsol1D]

/-- Characterization of `TauCeti.PDE.SmoothBoundedSubsol1D`. -/
@[grind =]
theorem smoothBoundedSubsol1D_iff {u G : ℝ → ℝ → ℝ} {T : ℝ} :
    SmoothBoundedSubsol1D u G T ↔
      ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) →
        (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) →
        ∀ x₀ : ℝ, ∀ t₀ ∈ Set.Ioc 0 T,
          IsLocalMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2)
            (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) →
            derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ +
              G (deriv (fun y ↦ φ y t₀) x₀) (deriv (deriv (fun y ↦ φ y t₀)) x₀) ≤ 0 := by
  rw [smoothBoundedSubsol1D_def]

/-- Any `IsParabolicViscositySubsol1D` satisfies `SmoothBoundedSubsol1D`. -/
theorem smoothBoundedSubsol1D_of_subsol {u G : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsParabolicViscositySubsol1D u G T) :
    SmoothBoundedSubsol1D u G T :=
  fun φ hφ _ x₀ t₀ ht₀ hmax ↦ hu φ (IsParabolicTestFun1D.of_contDiff hφ) x₀ t₀ ht₀ hmax

private lemma quadPoly1D_cutoff {u G : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : SmoothBoundedSubsol1D u G T)
    {ψ : ℝ → ℝ → ℝ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    {x₀ t₀ R : ℝ} (hR : 0 < R) {q : ℝ × ℝ} (hq_ball : q ∈ Metric.ball (x₀, t₀) R)
    (hqT : q.2 ∈ Set.Ioc 0 T)
    (hmax : IsLocalMaxOn (fun p : ℝ × ℝ ↦ u p.1 p.2 - ψ p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T) q) :
    derivWithin (fun s ↦ ψ q.1 s) (Set.Ioc 0 T) q.2 +
      G (deriv (fun y ↦ ψ y q.2) q.1) (deriv (deriv (fun y ↦ ψ y q.2)) q.1) ≤ 0 := by
  let χ : ContDiffBump (x₀, t₀) := ⟨R, R + 1, hR, by linarith⟩
  let φ : ℝ → ℝ → ℝ := fun x t ↦ χ (x, t) * ψ x t
  have hφ_cd : ContDiff ℝ 2 (Function.uncurry φ) := (χ.contDiff (n := (2 : ℕ∞))).mul hψ
  have hφ_bd : ∃ C : ℝ, ∀ x t, |φ x t| ≤ C := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (x₀, t₀) (R + 1)).exists_bound_of_continuousOn
      hψ.continuous.continuousOn
    refine ⟨max B 0, fun x t ↦ ?_⟩
    by_cases hmem : (x, t) ∈ Metric.closedBall (x₀, t₀) (R + 1)
    · have h1 := hB (x, t) hmem
      rw [Real.norm_eq_abs] at h1
      rw [show φ x t = χ (x, t) * ψ x t from rfl, abs_mul, abs_of_nonneg χ.nonneg]
      calc χ (x, t) * |ψ x t| ≤ 1 * max B 0 :=
            mul_le_mul χ.le_one (h1.trans (le_max_left B 0)) (abs_nonneg _) zero_le_one
        _ = max B 0 := one_mul _
    · rw [Metric.mem_closedBall, not_le] at hmem
      simp [φ, χ.zero_of_le_dist hmem.le]
  have hev_nhds : ∀ᶠ p in 𝓝 q, φ p.1 p.2 = ψ p.1 p.2 :=
    (χ.eventuallyEq_one_of_mem_ball hq_ball).mono fun p hp ↦ by simp [φ, hp]
  have hev_t : (fun s ↦ φ q.1 s) =ᶠ[𝓝 q.2] (fun s ↦ ψ q.1 s) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hev_nhds
  have hev_x_open : ∀ᶠ y in 𝓝 q.1, (y, q.2) ∈ Metric.ball (x₀, t₀) R :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hq_ball)
  have hev_x : (fun y ↦ φ y q.2) =ᶠ[𝓝 q.1] (fun y ↦ ψ y q.2) :=
    hev_x_open.mono fun y hy ↦ by
      simp [φ, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  have hev_dx : (fun y ↦ deriv (fun z ↦ φ z q.2) y) =ᶠ[𝓝 q.1]
      (fun y ↦ deriv (fun z ↦ ψ z q.2) y) := by
    refine hev_x_open.mono fun y hy ↦ Filter.EventuallyEq.deriv_eq ?_
    exact ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hy)).mono fun z hz ↦ by
        have hz' : (z, q.2) ∈ Metric.closedBall (x₀, t₀) R := Metric.ball_subset_closedBall hz
        dsimp only
        rw [show φ z q.2 = χ (z, q.2) * ψ z q.2 from rfl, χ.one_of_mem_closedBall hz', one_mul]
  have hmaxφ : IsLocalMaxOn (fun p : ℝ × ℝ ↦ u p.1 p.2 - φ p.1 p.2)
      (Set.univ ×ˢ Set.Ioc 0 T) q := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
    have hq_eq : φ q.1 q.2 = ψ q.1 q.2 := by
      simp [φ, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hq_ball)]
    refine (hmax.and hev_nhds).mono fun p ⟨hp, hp_eq⟩ hS ↦ ?_
    have hpS := hp hS
    change u p.1 p.2 - ψ p.1 p.2 ≤ u q.1 q.2 - ψ q.1 q.2 at hpS
    change u p.1 p.2 - φ p.1 p.2 ≤ u q.1 q.2 - φ q.1 q.2
    linarith [hpS, hp_eq, hq_eq]
  have hsub := hu φ hφ_cd hφ_bd q.1 q.2 hqT hmaxφ
  have hdtφ : derivWithin (fun s ↦ φ q.1 s) (Set.Ioc 0 T) q.2 = deriv (fun s ↦ φ q.1 s) q.2 :=
    ((hφ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num) q.2).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T q.2 hqT)
  have hdtψ : derivWithin (fun s ↦ ψ q.1 s) (Set.Ioc 0 T) q.2 = deriv (fun s ↦ ψ q.1 s) q.2 :=
    ((hψ.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num) q.2).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T q.2 hqT)
  rwa [hdtφ, hev_t.deriv_eq, ← hdtψ, hev_x.deriv_eq, hev_dx.deriv_eq] at hsub

private lemma le_zero_of_mem_parabolicSuperjet1_lt {u : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ}
    (hu_sub : SmoothBoundedSubsol1D u G T)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioc 0 T))
    {x₀ t₀ a p' X' ε δ δ₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 T) (ht₀lt : t₀ < T)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ₀ : 0 < δ₀) (hδ_lt : δ < δ₀)
    (hGpos_x : ∀ x, |x - x₀| ≤ δ → 0 < (a - ε) + G (p' + (X' + 3 * ε) * (x - x₀)) (X' + 3 * ε))
    (hback : ∀ x t, t ∈ Set.Ioc 0 T → t ≤ t₀ → |x - x₀| < δ₀ → t₀ - t < δ₀ →
      u x t - (u x₀ t₀ + (a - ε) * (t - t₀) + p' * (x - x₀) +
        (1 / 2 : ℝ) * (X' + 3 * ε) * (x - x₀) ^ 2) ≤
        -(ε / 2) * (t₀ - t) - ε * (x - x₀) ^ 2) :
    False := by
  let ψ₀ : ℝ → ℝ → ℝ := fun x t ↦
    u x₀ t₀ + (a - ε) * (t - t₀) + p' * (x - x₀) +
      (1 / 2 : ℝ) * (X' + 3 * ε) * (x - x₀) ^ 2 + 0 * (t - t₀) ^ 2
  obtain ⟨hψ₀_cd, _⟩ := quadPoly1D_props (u x₀ t₀) (a - ε) p' (X' + 3 * ε) 0 x₀ t₀ T
  have hdiff_usc : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - ψ₀ q.1 q.2)
      (Set.univ ×ˢ Set.Ioc 0 T) :=
    uscOn_sub_cont hu_usc hψ₀_cd.continuous.continuousOn
  have hright_neg : u (x₀ + δ) t₀ - ψ₀ (x₀ + δ) t₀ < 0 := by
    have hb := hback (x₀ + δ) t₀ ht₀ le_rfl
      (by simpa [abs_of_pos hδ] using hδ_lt) (by simpa using hδ₀)
    simp only [ψ₀, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    nlinarith [sq_pos_of_pos hδ]
  have hleft_neg : u (x₀ - δ) t₀ - ψ₀ (x₀ - δ) t₀ < 0 := by
    have hb := hback (x₀ - δ) t₀ ht₀ le_rfl
      (by simpa [abs_of_neg (neg_lt_zero.mpr hδ)] using hδ_lt) (by simpa using hδ₀)
    simp only [ψ₀, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    nlinarith [sq_pos_of_pos hδ]
  obtain ⟨rR, hrR, hR_neg⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hdiff_usc (x₀ + δ, t₀) ⟨trivial, ht₀⟩ 0 hright_neg))
  obtain ⟨rL, hrL, hL_neg⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hdiff_usc (x₀ - δ, t₀) ⟨trivial, ht₀⟩ 0 hleft_neg))
  set δ₁ := min (min (T - t₀) (δ₀ / 2)) (min (rR / 2) (rL / 2))
  have hδ₁ : 0 < δ₁ := lt_min (lt_min (sub_pos.mpr ht₀lt) (half_pos hδ₀))
    (lt_min (half_pos hrR) (half_pos hrL))
  let K : Set (ℝ × ℝ) := Set.Icc (x₀ - δ) (x₀ + δ) ×ˢ Set.Icc t₀ (t₀ + δ₁)
  have hK_sub : K ⊆ Set.univ ×ˢ Set.Ioc 0 T := fun q hq ↦ by
    have hδ₁_le : δ₁ ≤ T - t₀ := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨trivial, lt_of_lt_of_le ht₀.1 hq.2.1, hq.2.2.trans (by linarith)⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(x₀, t₀), ⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  obtain ⟨qM, _, hqMmax⟩ := (hdiff_usc.mono hK_sub).exists_isMaxOn hK_ne hK_comp
  set M := max 0 (u qM.1 qM.2 - ψ₀ qM.1 qM.2)
  set C := (M + 1) / δ₁ ^ 2
  have hC : 0 < C := div_pos (by linarith [le_max_left 0 (u qM.1 qM.2 - ψ₀ qM.1 qM.2)])
    (sq_pos_of_pos hδ₁)
  let ψ : ℝ → ℝ → ℝ := fun x t ↦
    u x₀ t₀ + (a - ε) * (t - t₀) + p' * (x - x₀) +
      (1 / 2 : ℝ) * (X' + 3 * ε) * (x - x₀) ^ 2 + C * (t - t₀) ^ 2
  obtain ⟨hψ_cd, hψ_deriv⟩ := quadPoly1D_props (u x₀ t₀) (a - ε) p' (X' + 3 * ε) C x₀ t₀ T
  have hdiff_usc2 : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - ψ q.1 q.2) K :=
    uscOn_sub_cont (hu_usc.mono hK_sub) hψ_cd.continuous.continuousOn
  obtain ⟨qS, hqSK, hqSmax⟩ := hdiff_usc2.exists_isMaxOn hK_ne hK_comp
  have hqS_ge0 : 0 ≤ u qS.1 qS.2 - ψ qS.1 qS.2 := by
    have h0 : u x₀ t₀ - ψ x₀ t₀ = 0 := by simp [ψ]
    exact h0 ▸ @hqSmax (x₀, t₀) ⟨⟨by linarith [hδ], by linarith [hδ]⟩, ⟨le_rfl, by linarith [hδ₁]⟩⟩
  have hqS_t_ne_top : qS.2 ≠ t₀ + δ₁ := fun htop ↦ by
    have h2 : u qS.1 qS.2 - ψ₀ qS.1 qS.2 ≤ M := (hqMmax hqSK).trans (le_max_right _ _)
    have h3 : u qS.1 qS.2 - ψ qS.1 qS.2 = (u qS.1 qS.2 - ψ₀ qS.1 qS.2) - C * δ₁ ^ 2 := by
      simp only [ψ, ψ₀, htop]; ring
    have hCeq : C * δ₁ ^ 2 = M + 1 := by simp only [C]; field_simp [hδ₁.ne']
    linarith
  have hψ_le_ψ₀ : ∀ q : ℝ × ℝ, u q.1 q.2 - ψ q.1 q.2 ≤ u q.1 q.2 - ψ₀ q.1 q.2 := fun q ↦ by
    simp only [ψ, ψ₀, zero_mul, add_zero]
    linarith [mul_nonneg hC.le (sq_nonneg (q.2 - t₀))]
  have hqS_x_ne_right : qS.1 ≠ x₀ + δ := fun hxR ↦ by
    have hdist : dist qS (x₀ + δ, t₀) < rR := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [hxR] using hrR, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqSK.2.1)]
      exact (by linarith [hqSK.2.2] : qS.2 - t₀ ≤ δ₁).trans_lt (by
        have := (min_le_right (min (T - t₀) (δ₀ / 2)) (min (rR / 2) (rL / 2))).trans
          (min_le_left _ _); linarith)
    linarith [hR_neg hdist (hK_sub hqSK), hψ_le_ψ₀ qS]
  have hqS_x_ne_left : qS.1 ≠ x₀ - δ := fun hxL ↦ by
    have hdist : dist qS (x₀ - δ, t₀) < rL := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [hxL] using hrL, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqSK.2.1)]
      exact (by linarith [hqSK.2.2] : qS.2 - t₀ ≤ δ₁).trans_lt (by
        have := (min_le_right (min (T - t₀) (δ₀ / 2)) (min (rR / 2) (rL / 2))).trans
          (min_le_right _ _); linarith)
    linarith [hL_neg hdist (hK_sub hqSK), hψ_le_ψ₀ qS]
  set R := max δ δ₁ + 1
  have hR : 0 < R := by positivity
  have hqS_t_eq : qS.2 = t₀ := by
    by_contra hne
    have hK_nhds : K ∈ 𝓝 qS := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod
        (Icc_mem_nhds (lt_of_le_of_ne hqSK.1.1 (Ne.symm hqS_x_ne_left))
          (lt_of_le_of_ne hqSK.1.2 hqS_x_ne_right))
        (Icc_mem_nhds (lt_of_le_of_ne hqSK.2.1 (Ne.symm hne))
          (lt_of_le_of_ne hqSK.2.2 hqS_t_ne_top))
    have hmaxS : IsLocalMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - ψ q.1 q.2)
        (Set.univ ×ˢ Set.Ioc 0 T) qS := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
      exact Filter.mem_of_superset hK_nhds fun q hqK _ ↦ hqSmax hqK
    have hqS_ball : qS ∈ Metric.ball (x₀, t₀) R := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · have h1 : |qS.1 - x₀| ≤ δ := abs_le.mpr ⟨by linarith [hqSK.1.1], by linarith [hqSK.1.2]⟩
        rw [Real.dist_eq]; linarith [le_max_left δ δ₁]
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqSK.2.1)]
        linarith [hqSK.2.2, le_max_right δ δ₁]
    have hsubS := quadPoly1D_cutoff hu_sub hψ_cd hR hqS_ball (hK_sub hqSK).2 hmaxS
    obtain ⟨htd, hxd, hxxd⟩ := hψ_deriv qS.1 qS.2 (hK_sub hqSK).2
    rw [htd, hxd, hxxd] at hsubS
    have hGx := hGpos_x qS.1 (abs_le.mpr ⟨by linarith [hqSK.1.1], by linarith [hqSK.1.2]⟩)
    have hCterm : 0 ≤ 2 * C * (qS.2 - t₀) := by nlinarith [hqSK.2.1]
    linarith
  have hqS_val_le0 : u qS.1 qS.2 - ψ qS.1 qS.2 ≤ 0 := by
    rw [hqS_t_eq]
    have hdx_lt : |qS.1 - x₀| < δ₀ :=
      (abs_le.mpr ⟨by linarith [hqSK.1.1], by linarith [hqSK.1.2]⟩).trans_lt hδ_lt
    have hb := hback qS.1 t₀ ht₀ le_rfl hdx_lt (by simpa using hδ₀)
    simp only [ψ, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    nlinarith [sq_nonneg (qS.1 - x₀)]
  have hmax_all : IsLocalMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - ψ q.1 q.2)
      (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    refine Metric.eventually_nhds_iff.mpr ⟨min δ δ₁, lt_min hδ hδ₁, fun q hqdist hqIoc ↦ ?_⟩
    have hqx : |q.1 - x₀| < min δ δ₁ := by
      simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp hqdist).1
    have hqt : |q.2 - t₀| < min δ δ₁ := by
      simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp hqdist).2
    rw [show u x₀ t₀ - ψ x₀ t₀ = 0 by simp [ψ]]
    rcases le_or_gt q.2 t₀ with hle | hlt
    · have hdt0 : t₀ - q.2 < δ₀ := by
        have := hqt.trans_le (min_le_right _ _)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at this
        exact this.trans_le ((min_le_left _ _).trans
          ((min_le_right _ _).trans (half_le_self hδ₀.le)))
      have hb := hback q.1 q.2 hqIoc.2 hle
        (lt_of_lt_of_le (lt_of_lt_of_le hqx (min_le_left _ _)) hδ_lt.le) hdt0
      have hC0 : 0 ≤ C * (q.2 - t₀) ^ 2 := mul_nonneg hC.le (sq_nonneg _)
      simp only [ψ]
      nlinarith [sub_nonneg.mpr hle, sq_nonneg (q.1 - x₀)]
    · exact (hqSmax ⟨⟨by linarith [(abs_lt.mp hqx).1, min_le_left δ δ₁],
          by linarith [(abs_lt.mp hqx).2, min_le_left δ δ₁]⟩,
        ⟨hlt.le, by linarith [(abs_lt.mp hqt).2, min_le_right δ δ₁]⟩⟩).trans hqS_val_le0
  have hsub := quadPoly1D_cutoff hu_sub hψ_cd hR (Metric.mem_ball_self hR) ht₀ hmax_all
  obtain ⟨htd, hxd, hxxd⟩ := hψ_deriv x₀ t₀ ht₀
  rw [htd, hxd, hxxd] at hsub
  have hGx := hGpos_x x₀ (by simp [hδ.le])
  simp only [sub_self, mul_zero, add_zero] at hGx hsub
  linarith

private lemma le_zero_of_mem_parabolicSuperjet1_of_smoothSubsol {u : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {T : ℝ} (hu_sub : SmoothBoundedSubsol1D u G T)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioc 0 T))
    (hG : Continuous (Function.uncurry G))
    {x₀ t₀ a : ℝ} {pE : EuclideanSpace ℝ (Fin 1)} {X : Matrix (Fin 1) (Fin 1) ℝ}
    (ht₀ : t₀ ∈ Set.Ioc 0 T)
    (hjet : (a, pE, X) ∈ parabolicSuperjet1 Set.univ (Set.Ioc 0 T)
      (fun x t ↦ u (x 0) t) (toEuclidean1 x₀) t₀) :
    a + G (pE 0) (X 0 0) ≤ 0 := by
  by_contra! hpos
  have hGcont : Continuous (fun q : ℝ × ℝ ↦ (a - q.1) + G (pE 0 + (X 0 0 + 3 * q.1) * q.2)
      (X 0 0 + 3 * q.1)) := by
    have hp : Continuous (fun q : ℝ × ℝ ↦ (pE 0 + (X 0 0 + 3 * q.1) * q.2, X 0 0 + 3 * q.1)) := by
      fun_prop
    exact (continuous_const.sub continuous_fst).add (hG.comp hp)
  obtain ⟨η, hη, hGball⟩ := Metric.continuousAt_iff.mp (hGcont.continuousAt (x := (0, 0)))
    ((a + G (pE 0) (X 0 0)) / 2) (half_pos hpos)
  set ε := min (η / 4) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  obtain ⟨δ₀, hδ₀, hquad⟩ := (mem_parabolicSuperjet1_iff.mp hjet).2 (ε / 2) (half_pos hε)
  set δ := min (δ₀ / 2) (min (η / 4) 1)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (lt_min (by positivity) zero_lt_one)
  have hGpos_x : ∀ x, |x - x₀| ≤ δ →
      0 < (a - ε) + G (pE 0 + (X 0 0 + 3 * ε) * (x - x₀)) (X 0 0 + 3 * ε) := fun x hx ↦ by
    have hdist : dist (ε, x - x₀) (0, 0) < η := by
      have hε_lt : ε < η := lt_of_le_of_lt (min_le_left (η / 4) 1) (by linarith)
      have hx_lt : |x - x₀| < η :=
        lt_of_le_of_lt hx (lt_of_le_of_lt (min_le_right _ _)
          (lt_of_le_of_lt (min_le_left (η / 4) 1) (by linarith)))
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq, abs_of_pos hε] using hε_lt,
        by simpa [Real.dist_eq] using hx_lt⟩
    have hbd := (abs_lt.mp (by simpa [Real.dist_eq] using hGball hdist)).1
    linarith
  have hback : ∀ x t, t ∈ Set.Ioc 0 T → t ≤ t₀ → |x - x₀| < δ₀ → t₀ - t < δ₀ →
      u x t - (u x₀ t₀ + (a - ε) * (t - t₀) + pE 0 * (x - x₀) +
        (1 / 2 : ℝ) * (X 0 0 + 3 * ε) * (x - x₀) ^ 2) ≤
        -(ε / 2) * (t₀ - t) - ε * (x - x₀) ^ 2 := fun x t ht htle hdx hdt ↦ by
    have hq := hquad (toEuclidean1 x) trivial t ht htle
      (by simpa [toEuclidean1_sub, norm_toEuclidean1] using hdx) hdt
    have hin : ⟪pE, toEuclidean1 x - toEuclidean1 x₀⟫ = pE 0 * (x - x₀) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hqd : (toEuclidean1 x - toEuclidean1 x₀).ofLp ⬝ᵥ
        (X *ᵥ (toEuclidean1 x - toEuclidean1 x₀).ofLp) = X 0 0 * (x - x₀) ^ 2 := by
      simp [dotProduct, Matrix.mulVec]; ring
    have hnm : ‖toEuclidean1 x - toEuclidean1 x₀‖ ^ 2 = (x - x₀) ^ 2 := by
      rw [toEuclidean1_sub, norm_toEuclidean1, sq_abs]
    rw [hin, hqd, hnm] at hq
    simp only [toEuclidean1_apply] at hq
    linarith
  rcases eq_or_lt_of_le ht₀.2 with ht₀eq | ht₀lt
  · let ψ₀ : ℝ → ℝ → ℝ := fun x t ↦
      u x₀ t₀ + (a - ε) * (t - t₀) + pE 0 * (x - x₀) +
        (1 / 2 : ℝ) * (X 0 0 + 3 * ε) * (x - x₀) ^ 2 + 0 * (t - t₀) ^ 2
    obtain ⟨hψ₀_cd, hψ₀_deriv⟩ := quadPoly1D_props (u x₀ t₀) (a - ε) (pE 0) (X 0 0 + 3 * ε)
      0 x₀ t₀ T
    have hmax : IsLocalMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - ψ₀ q.1 q.2)
        (Set.univ ×ˢ Set.Ioc 0 T) (x₀, t₀) := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun q hqmem hqIoc ↦ ?_⟩
      have hqx : |q.1 - x₀| < δ₀ := by
        have hd1 : |q.1 - x₀| < δ := by
          simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp hqmem).1
        exact hd1.trans_le ((min_le_left _ _).trans (half_le_self hδ₀.le))
      have hqt : t₀ - q.2 < δ₀ := by
        have hd2 : |q.2 - t₀| < δ := by
          simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp hqmem).2
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ht₀eq ▸ hqIoc.2.2))] at hd2
        exact hd2.trans_le ((min_le_left _ _).trans (half_le_self hδ₀.le))
      have hb := hback q.1 q.2 hqIoc.2 (ht₀eq ▸ hqIoc.2.2) hqx hqt
      simp only [ψ₀, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero]
      nlinarith [sub_nonneg.mpr (ht₀eq ▸ hqIoc.2.2), sq_nonneg (q.1 - x₀)]
    have hsub := quadPoly1D_cutoff hu_sub hψ₀_cd zero_lt_one (Metric.mem_ball_self zero_lt_one)
      ht₀ hmax
    obtain ⟨htd, hxd, hxxd⟩ := hψ₀_deriv x₀ t₀ ht₀
    rw [htd, hxd, hxxd] at hsub
    have hGx := hGpos_x x₀ (by simp [hδ.le])
    simp only [sub_self, mul_zero, add_zero] at hGx hsub
    linarith
  · exact le_zero_of_mem_parabolicSuperjet1_lt hu_sub hu_usc ht₀ ht₀lt hε hδ hδ₀
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)) hGpos_x hback

/-- Any `SmoothBoundedSubsol1D` that is upper semicontinuous satisfies the one-sided
`parabolicSuperjet1Closure` inequality when `G` is continuous. -/
theorem le_zero_of_mem_parabolicSuperjet1Closure_of_smoothSubsol {u : ℝ → ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {T : ℝ} (hu_sub : SmoothBoundedSubsol1D u G T)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioc 0 T))
    (hG : Continuous (Function.uncurry G))
    {x₀ t₀ a : ℝ} {pE : EuclideanSpace ℝ (Fin 1)} {X : Matrix (Fin 1) (Fin 1) ℝ}
    (hjet : (a, pE, X) ∈ parabolicSuperjet1Closure Set.univ (Set.Ioc 0 T)
      (fun x t ↦ u (x 0) t) (toEuclidean1 x₀) t₀) :
    a + G (pE 0) (X 0 0) ≤ 0 := by
  obtain ⟨_, x, t, aSeq, pSeq, XSeq, _, htI, _, hjetSeq, _, _, _, ha, hp, hX⟩ :=
    mem_parabolicSuperjet1Closure_iff.mp hjet
  have hle : ∀ n, aSeq n + G (pSeq n 0) (XSeq n 0 0) ≤ 0 := fun n ↦ by
    have hx_eq : toEuclidean1 (x n 0) = x n := by ext i; fin_cases i; simp
    exact le_zero_of_mem_parabolicSuperjet1_of_smoothSubsol hu_sub hu_usc hG (htI n)
      (hx_eq ▸ hjetSeq n)
  have hp0 : Tendsto (fun n ↦ pSeq n 0) atTop (𝓝 (pE 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.tendsto.comp hp
  have hX0 : Tendsto (fun n ↦ XSeq n 0 0) atTop (𝓝 (X 0 0)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hX) 0)) 0
  have hsum : Tendsto (fun n ↦ aSeq n + G (pSeq n 0) (XSeq n 0 0)) atTop
      (𝓝 (a + G (pE 0) (X 0 0))) := by
    simpa [Function.uncurry] using ha.add (hG.continuousAt.tendsto.comp (hp0.prodMk_nhds hX0))
  exact le_of_tendsto hsum (Eventually.of_forall hle)

/-- Any `IsParabolicViscositySubsol1D` that is upper semicontinuous satisfies the one-sided
`parabolicSuperjet1Closure` inequality when `G` is continuous. -/
theorem le_zero_of_mem_parabolicSuperjet1Closure_of_subsol {u : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {T : ℝ} (hu_sub : IsParabolicViscositySubsol1D u G T)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioc 0 T))
    (hG : Continuous (Function.uncurry G))
    {x₀ t₀ a : ℝ} {pE : EuclideanSpace ℝ (Fin 1)} {X : Matrix (Fin 1) (Fin 1) ℝ}
    (hjet : (a, pE, X) ∈ parabolicSuperjet1Closure Set.univ (Set.Ioc 0 T)
      (fun x t ↦ u (x 0) t) (toEuclidean1 x₀) t₀) :
    a + G (pE 0) (X 0 0) ≤ 0 :=
  le_zero_of_mem_parabolicSuperjet1Closure_of_smoothSubsol (smoothBoundedSubsol1D_of_subsol hu_sub)
    hu_usc hG hjet

/-- Any `IsParabolicViscositySupersol1D` that is lower semicontinuous satisfies the one-sided
`parabolicSubjet1Closure` inequality when `G` is continuous. -/
theorem zero_le_of_mem_parabolicSubjet1Closure_of_supersol {u : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {T : ℝ} (hu_sup : IsParabolicViscositySupersol1D u G T)
    (hu_lsc : LowerSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioc 0 T))
    (hG : Continuous (Function.uncurry G))
    {x₀ t₀ a : ℝ} {pE : EuclideanSpace ℝ (Fin 1)} {X : Matrix (Fin 1) (Fin 1) ℝ}
    (hjet : (a, pE, X) ∈ parabolicSubjet1Closure Set.univ (Set.Ioc 0 T)
      (fun x t ↦ u (x 0) t) (toEuclidean1 x₀) t₀) :
    0 ≤ a + G (pE 0) (X 0 0) := by
  have hsub : IsParabolicViscositySubsol1D (fun x t ↦ -u x t) (dualOp1D G) T :=
    isParabolicViscositySupersol1D_iff_neg.mp hu_sup
  have husc : UpperSemicontinuousOn (Function.uncurry (fun x t ↦ -u x t))
      (Set.univ ×ˢ Set.Ioc 0 T) := hu_lsc.neg
  have hneg : (-a, -pE, -X) ∈ parabolicSuperjet1Closure Set.univ (Set.Ioc 0 T)
      (fun x t ↦ -(fun y s ↦ u (y 0) s) x t) (toEuclidean1 x₀) t₀ :=
    mem_parabolicSubjet1Closure_iff_neg.mp hjet
  have hle := le_zero_of_mem_parabolicSuperjet1Closure_of_subsol hsub husc
    (continuous_dualOp1D hG) hneg
  simp only [PiLp.neg_apply, Matrix.neg_apply, dualOp1D_apply, neg_neg] at hle
  linarith

end SemijetBridge

/-! ### Part 2: Classical-to-Viscosity Consistency and Crandall–Lions Stability -/

section ClassicalAndStability

private lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x₀) :
    deriv (deriv f) x₀ ≤ 0 := by
  by_contra! hpos
  have hderiv0 : deriv f x₀ = 0 := hmax.deriv_eq_zero
  have hc2 : Continuous (deriv (deriv f)) := ((hf.deriv' (n := 1)).deriv' (n := 0)).continuous
  obtain ⟨r₁, hr₁, hpos_ball⟩ := Metric.continuousAt_iff.mp (hc2.continuousAt (x := x₀))
    (deriv (deriv f) x₀ / 2) (half_pos hpos)
  obtain ⟨r₂, hr₂, hloc⟩ := Metric.eventually_nhds_iff.mp hmax
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hmono1 : StrictMonoOn (deriv f) (Set.Icc x₀ (x₀ + r / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hf.deriv' (n := 1)).continuous.continuousOn) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    have hy_ball : dist y x₀ < r₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      exact (by linarith [hy.2] : y - x₀ < r / 2).trans_le ((half_le_self hr.le).trans
        (min_le_left _ _))
    have hbd := (abs_lt.mp (by simpa [Real.dist_eq] using hpos_ball hy_ball)).1
    linarith
  have hmono2 : StrictMonoOn f (Set.Icc x₀ (x₀ + r / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn fun y hy ↦ ?_
    rw [interior_Icc] at hy
    exact hderiv0 ▸ hmono1 (Set.left_mem_Icc.mpr (by linarith)) ⟨hy.1.le, hy.2.le⟩ hy.1
  have hgt := hmono2 (Set.left_mem_Icc.mpr (by linarith))
    (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  have hle : f (x₀ + r / 2) ≤ f x₀ := hloc (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact (half_lt_self hr).trans_le (min_le_right _ _))
  linarith

/-- **Classical-to-viscosity subsolution consistency**: a `C^{2,1}` classical subsolution of
`v_t + G(v_x, v_{xx}) ≤ 0` for degenerate elliptic `G` is a 1D parabolic viscosity subsolution. -/
theorem isParabolicViscositySubsol1D_of_classical {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ}
    (hG : IsDegenerateElliptic1D G)
    (hv_x2 : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (fun x ↦ v x t))
    (hv_t : ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T,
      DifferentiableWithinAt ℝ (fun s ↦ v x s) (Set.Ioc 0 T) t)
    (hpde : ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T,
      derivWithin (fun s ↦ v x s) (Set.Ioc 0 T) t +
        G (deriv (fun y ↦ v y t) x) (deriv (deriv (fun y ↦ v y t)) x) ≤ 0) :
    IsParabolicViscositySubsol1D v G T := by
  intro φ hφ x₀ t₀ ht₀ hmax
  rcases isParabolicTestFun1D_iff.mp hφ with ⟨_, hφ_x2, hφ_t, _, _, _⟩
  have hmax_x : IsLocalMax (fun y ↦ v y t₀ - φ y t₀) x₀ := by
    rw [IsLocalMax, IsMaxFilter]
    obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmax)
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun y hy ↦ hloc (y := (y, t₀)) ?_ ⟨trivial, ht₀⟩⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hy, by simpa using hr⟩
  have hd_eq : deriv (fun y ↦ v y t₀) x₀ = deriv (fun y ↦ φ y t₀) x₀ := by
    have h0 := hmax_x.deriv_eq_zero
    have h1 := ((hv_x2 t₀ ht₀).differentiable (by norm_num) x₀).hasDerivAt
    have h2 := ((hφ_x2 t₀ ht₀).differentiable (by norm_num) x₀).hasDerivAt
    change deriv ((fun y ↦ v y t₀) - fun y ↦ φ y t₀) x₀ = 0 at h0
    rw [(h1.sub h2).deriv] at h0
    linarith
  have hdxx_le : deriv (deriv (fun y ↦ v y t₀)) x₀ ≤ deriv (deriv (fun y ↦ φ y t₀)) x₀ := by
    have h2nd := second_deriv_nonpos_of_isLocalMax ((hv_x2 t₀ ht₀).sub (hφ_x2 t₀ ht₀)) hmax_x
    have hfn : deriv (fun y ↦ v y t₀ - φ y t₀) =
        fun y ↦ deriv (fun z ↦ v z t₀) y - deriv (fun z ↦ φ z t₀) y := funext fun y ↦
      (((hv_x2 t₀ ht₀).differentiable (by norm_num) y).hasDerivAt.sub
        ((hφ_x2 t₀ ht₀).differentiable (by norm_num) y).hasDerivAt).deriv
    rw [hfn] at h2nd
    have h1 := (((hv_x2 t₀ ht₀).deriv' (n := 1)).differentiable one_ne_zero x₀).hasDerivAt
    have h2 := (((hφ_x2 t₀ ht₀).deriv' (n := 1)).differentiable one_ne_zero x₀).hasDerivAt
    change deriv ((deriv fun z ↦ v z t₀) - deriv fun z ↦ φ z t₀) x₀ ≤ 0 at h2nd
    rw [(h1.sub h2).deriv] at h2nd
    linarith
  have hdt_ge : derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ ≤
      derivWithin (fun s ↦ v x₀ s) (Set.Ioc 0 T) t₀ := by
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
      ((hv_t x₀ t₀ ht₀).hasDerivWithinAt.sub (hφ_t x₀ t₀ ht₀).hasDerivWithinAt)
    have hle_slope : ∀ᶠ s in 𝓝[<] t₀, 0 ≤ slope (fun u ↦ v x₀ u - φ x₀ u) t₀ s := by
      obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmax)
      refine Filter.mem_of_superset (Ioo_mem_nhdsLT (max_lt ht₀.1 (sub_lt_self t₀ hr)))
        fun s hs ↦ ?_
      have hdist : dist (x₀, s) (x₀, t₀) < r := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa [dist_self] using hr, ?_⟩
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
        linarith [le_max_right 0 (t₀ - r), hs.1]
      have hle := hloc hdist ⟨trivial, (le_max_left 0 _).trans_lt hs.1, hs.2.le.trans ht₀.2⟩
      change 0 ≤ slope (fun u ↦ v x₀ u - φ x₀ u) t₀ s
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (by dsimp only at hle; linarith) (sub_neg.mpr hs.2).le
    have hsub_tend : Tendsto (slope (fun u ↦ v x₀ u - φ x₀ u) t₀) (𝓝[<] t₀)
        (𝓝 (derivWithin (fun s ↦ v x₀ s) (Set.Ioc 0 T) t₀ -
          derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀)) :=
      hslope.mono_left (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀.1)
        fun _ hs ↦ ⟨⟨hs.1, hs.2.le.trans ht₀.2⟩, hs.2.ne⟩))
    linarith [ge_of_tendsto hsub_tend hle_slope]
  have hG_le := hG (deriv (fun y ↦ φ y t₀) x₀) _ _ hdxx_le
  have hp := hpde x₀ t₀ ht₀
  rw [hd_eq] at hp
  linarith

/-- **Classical-to-viscosity supersolution consistency**: a `C^{2,1}` classical supersolution of
`v_t + G(v_x, v_{xx}) ≥ 0` for degenerate elliptic `G` is a 1D parabolic viscosity supersolution. -/
theorem isParabolicViscositySupersol1D_of_classical {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ}
    (hG : IsDegenerateElliptic1D G)
    (hv_x2 : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (fun x ↦ v x t))
    (hv_t : ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T,
      DifferentiableWithinAt ℝ (fun s ↦ v x s) (Set.Ioc 0 T) t)
    (hpde : ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T,
      0 ≤ derivWithin (fun s ↦ v x s) (Set.Ioc 0 T) t +
        G (deriv (fun y ↦ v y t) x) (deriv (deriv (fun y ↦ v y t)) x)) :
    IsParabolicViscositySupersol1D v G T := by
  rw [isParabolicViscositySupersol1D_iff_neg]
  refine isParabolicViscositySubsol1D_of_classical (isDegenerateElliptic1D_dualOp1D_iff.mpr hG)
    (fun t ht ↦ (hv_x2 t ht).neg) (fun x t ht ↦ (hv_t x t ht).neg) fun x t ht ↦ ?_
  have hdt : derivWithin (fun s ↦ -v x s) (Set.Ioc 0 T) t =
      -derivWithin (fun s ↦ v x s) (Set.Ioc 0 T) t :=
    ((hv_t x t ht).hasDerivWithinAt.neg).derivWithin (uniqueDiffOn_Ioc 0 T t ht)
  have hdx : deriv (fun y ↦ -v y t) x = -deriv (fun y ↦ v y t) x := deriv.neg
  have hdxx : deriv (fun y ↦ deriv (fun z ↦ -v z t) y) x =
      -deriv (fun y ↦ deriv (fun z ↦ v z t) y) x := by
    rw [show (fun y ↦ deriv (fun z ↦ -v z t) y) = fun y ↦ -deriv (fun z ↦ v z t) y from
      funext fun _ ↦ deriv.neg]
    exact deriv.neg
  rw [hdt, hdx, hdxx, dualOp1D_apply, neg_neg, neg_neg]
  linarith [hpde x t ht]

/-- **Classical-to-viscosity consistency**: any classical `C^{2,1}(ℝ × (0, T]) ∩ C(ℝ × [0, T])`
solution of `v_t + G(v_x, v_{xx}) = 0` with `v(·, 0) = v₀` for a degenerate elliptic operator `G`
is a 1D parabolic viscosity solution. -/
theorem isParabolicViscositySol1D_of_classical {v : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {v₀ : ℝ → ℝ}
    {T : ℝ} (hG : IsDegenerateElliptic1D G)
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_x2 : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (fun x ↦ v x t))
    (hv_t : ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T,
      DifferentiableWithinAt ℝ (fun s ↦ v x s) (Set.Ioc 0 T) t)
    (hpde : ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T,
      derivWithin (fun s ↦ v x s) (Set.Ioc 0 T) t +
        G (deriv (fun y ↦ v y t) x) (deriv (deriv (fun y ↦ v y t)) x) = 0)
    (hv₀ : ∀ x : ℝ, v x 0 = v₀ x) :
    IsParabolicViscositySol1D v G v₀ T := by
  rw [isParabolicViscositySol1D_iff]
  refine ⟨isParabolicViscositySubsol1D_of_classical hG hv_x2 hv_t (fun x t ht ↦ (hpde x t ht).le),
    isParabolicViscositySupersol1D_of_classical hG hv_x2 hv_t (fun x t ht ↦ (hpde x t ht).ge),
    fun x ↦ ?_⟩
  by_cases hT : 0 ≤ T
  · rw [← hv₀ x]; exact hv_cont (x, 0) ⟨trivial, Set.left_mem_Icc.mpr hT⟩
  · simp [Set.Icc_eq_empty hT]

/-- Non-vacuity witness: `v(x, t) = x² + 2t` is a 1D parabolic viscosity solution of the heat
equation `v_t - v_{xx} = 0` with initial value `v₀(x) = x²`. -/
theorem heat_quadratic_isParabolicViscositySol1D :
    IsParabolicViscositySol1D (fun x t ↦ x ^ 2 + 2 * t) (fun _ X ↦ -X) (fun x ↦ x ^ 2) 1 := by
  refine isParabolicViscositySol1D_of_classical isDegenerateElliptic1D_neg_snd ?_ ?_ ?_ ?_
    (fun x ↦ by ring)
  · change ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ 2 + 2 * q.2) _; fun_prop
  · intro t _; fun_prop
  · intro x t _; fun_prop
  · intro x t ht
    have hdt : derivWithin (fun s ↦ x ^ 2 + 2 * s) (Set.Ioc 0 1) t = 2 := by
      have hd : HasDerivAt (fun s : ℝ ↦ x ^ 2 + 2 * s) 2 t :=
        (((hasDerivAt_id' t).const_mul 2).const_add (x ^ 2)).congr_deriv (by ring)
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 1 t ht)
    have hdx : (fun y : ℝ ↦ deriv (fun z ↦ z ^ 2 + 2 * t) y) = fun y ↦ 2 * y := funext fun y ↦ by
      simp [((hasDerivAt_pow 2 y).add_const (2 * t)).deriv]
    change derivWithin (fun s ↦ x ^ 2 + 2 * s) (Set.Ioc 0 1) t +
      -deriv (fun y ↦ deriv (fun z ↦ z ^ 2 + 2 * t) y) x = 0
    rw [hdt, hdx]
    have h2 : deriv (fun y : ℝ ↦ 2 * y) x = 2 := by
      simp [((hasDerivAt_id' x).const_mul 2).deriv]
    rw [h2]; ring

/-- Pointwise limits preserve one-dimensional degenerate ellipticity. -/
theorem isDegenerateElliptic1D_of_tendsto {Gₙ : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hGₙ : ∀ n, IsDegenerateElliptic1D (Gₙ n))
    (hG_tend : ∀ p X, Tendsto (fun n ↦ Gₙ n p X) atTop (𝓝 (G p X))) :
    IsDegenerateElliptic1D G :=
  fun p a b hab ↦ le_of_tendsto_of_tendsto (hG_tend p b) (hG_tend p a)
    (Eventually.of_forall fun n ↦ hGₙ n p a b hab)

private lemma bump42_derivs (x₀ t₀ : ℝ) :
    let bump : ℝ → ℝ → ℝ := fun x t ↦ (x - x₀) ^ 4 + (t - t₀) ^ 2
    ContDiff ℝ 2 (Function.uncurry bump) ∧
    deriv (fun s ↦ bump x₀ s) t₀ = 0 ∧
    (∀ y, deriv (fun z ↦ bump z t₀) y = 4 * (y - x₀) ^ 3) ∧
    deriv (fun y ↦ deriv (fun z ↦ bump z t₀) y) x₀ = 0 := by
  intro bump
  have hcd : ContDiff ℝ 2 (Function.uncurry bump) := by
    change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 - x₀) ^ 4 + (q.2 - t₀) ^ 2); fun_prop
  have hdt : deriv (fun s ↦ bump x₀ s) t₀ = 0 := by
    simp [bump]
  have hdx : ∀ y, deriv (fun z ↦ bump z t₀) y = 4 * (y - x₀) ^ 3 := fun y ↦ by
    simp [bump]
  have hdxx : deriv (fun y ↦ deriv (fun z ↦ bump z t₀) y) x₀ = 0 := by
    rw [show (fun y ↦ deriv (fun z ↦ bump z t₀) y) = fun y ↦ 4 * (y - x₀) ^ 3 from funext hdx]
    simp
  exact ⟨hcd, hdt, hdx, hdxx⟩

/-- **Crandall–Lions stability for 1D parabolic viscosity subsolutions**: if `v_n` are USC
viscosity subsolutions for `G_n` on `ℝ × (0, T]`, `v_n → v` locally uniformly on `ℝ × (0, T]`,
and `G_n → G` locally uniformly to a continuous operator `G`, then `v` is a viscosity subsolution
for `G`. -/
theorem isParabolicViscositySubsol1D_of_tendstoLocallyUniformly
    {vₙ : ℕ → ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ} {Gₙ : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ}
    (hvn_sub : ∀ n, IsParabolicViscositySubsol1D (vₙ n) (Gₙ n) T)
    (hvn_usc : ∀ n, UpperSemicontinuousOn (Function.uncurry (vₙ n)) (Set.univ ×ˢ Set.Ioc 0 T))
    (hG_cont : Continuous (Function.uncurry G))
    (hv_conv : TendstoLocallyUniformlyOn (fun n q ↦ vₙ n q.1 q.2) (Function.uncurry v) atTop
      (Set.univ ×ˢ Set.Ioc 0 T))
    (hG_conv : TendstoLocallyUniformly (fun n q ↦ Gₙ n q.1 q.2) (Function.uncurry G) atTop) :
    IsParabolicViscositySubsol1D v G T := by
  intro φ hφ x₀ t₀ ht₀ hmax
  obtain ⟨r₁, hr₁, hloc⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmax)
  set δ := min (r₁ / 2) (t₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hr₁) (half_pos ht₀.1)
  let K : Set (ℝ × ℝ) := Set.Icc (x₀ - δ) (x₀ + δ) ×ˢ Set.Icc (t₀ - δ) (min T (t₀ + δ))
  have hK_sub : K ⊆ Set.univ ×ˢ Set.Ioc 0 T := fun q hq ↦ ⟨trivial,
    lt_of_lt_of_le (by linarith [min_le_right (r₁ / 2) (t₀ / 2)]) hq.2.1,
    hq.2.2.trans (min_le_left _ _)⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h0_mem : (x₀, t₀) ∈ K := ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, le_min ht₀.2 (by linarith)⟩⟩
  have hK_ne : K.Nonempty := ⟨(x₀, t₀), h0_mem⟩
  let bump : ℝ → ℝ → ℝ := fun x t ↦ (x - x₀) ^ 4 + (t - t₀) ^ 2
  obtain ⟨hbump_cd, hbt0, hbx, hbxx⟩ := bump42_derivs x₀ t₀
  let ψ : ℝ → ℝ → ℝ := fun x t ↦ φ x t + bump x t
  have hψ_test : IsParabolicTestFun1D ψ T := hφ.add (IsParabolicTestFun1D.of_contDiff hbump_cd)
  have hφ' := isParabolicTestFun1D_iff.mp hφ
  have hψ_deriv_eq :
      derivWithin (fun s ↦ ψ x₀ s) (Set.Ioc 0 T) t₀ =
        derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ ∧
      deriv (fun y ↦ ψ y t₀) x₀ = deriv (fun y ↦ φ y t₀) x₀ ∧
      deriv (deriv (fun y ↦ ψ y t₀)) x₀ = deriv (deriv (fun y ↦ φ y t₀)) x₀ := by
    have hdt_eq : derivWithin (fun s ↦ ψ x₀ s) (Set.Ioc 0 T) t₀ =
        derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ := by
      have hb_diff : DifferentiableAt ℝ (fun s ↦ bump x₀ s) t₀ := by dsimp only [bump]; fun_prop
      have h1 := ((hφ'.2.2.1 x₀ t₀ ht₀).hasDerivWithinAt.add
        hb_diff.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ioc 0 T t₀ ht₀)
      change derivWithin ((fun s ↦ φ x₀ s) + fun s ↦ bump x₀ s) (Set.Ioc 0 T) t₀ =
        derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ + deriv (fun s ↦ bump x₀ s) t₀ at h1
      rw [hbt0, add_zero] at h1; exact h1
    have hdx_fn : ∀ y, deriv (fun z ↦ ψ z t₀) y =
        deriv (fun z ↦ φ z t₀) y + deriv (fun z ↦ bump z t₀) y := fun y ↦ by
      have hb_diff : DifferentiableAt ℝ (fun z ↦ bump z t₀) y := by dsimp only [bump]; fun_prop
      exact (((hφ'.2.1 t₀ ht₀).differentiable (by norm_num) y).hasDerivAt.add
        hb_diff.hasDerivAt).deriv
    refine ⟨hdt_eq, by rw [hdx_fn, hbx, sub_self]; ring, ?_⟩
    change deriv (fun y ↦ deriv (fun z ↦ ψ z t₀) y) x₀ = _
    rw [funext hdx_fn]
    have hd1 := (((hφ'.2.1 t₀ ht₀).deriv' (n := 1)).differentiable one_ne_zero x₀).hasDerivAt
    have hd2 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ bump z t₀) y) x₀ := by
      rw [funext hbx]; fun_prop
    change deriv ((deriv fun z ↦ φ z t₀) + fun y ↦ deriv (fun z ↦ bump z t₀) y) x₀ = _
    rw [(hd1.add hd2.hasDerivAt).deriv, hbxx, add_zero]
  choose qn hqnK hqnmax using fun n ↦ (uscOn_sub_cont ((hvn_usc n).mono hK_sub)
    ((isParabolicTestFun1D_iff.mp hψ_test).1.mono hK_sub)).exists_isMaxOn hK_ne hK_comp
  have hv_unif : TendstoUniformlyOn (fun n q ↦ vₙ n q.1 q.2) (Function.uncurry v) atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_comp).mp (hv_conv.mono hK_sub)
  have hqn_tend : Tendsto qn atTop (𝓝 (x₀, t₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η := min (min ε (δ / 2)) 1
    have hη : 0 < η := lt_min (lt_min hε (half_pos hδ)) zero_lt_one
    set c := min (η ^ 4) (η ^ 2)
    have hc : 0 < c := lt_min (pow_pos hη 4) (pow_pos hη 2)
    refine ((Metric.tendstoUniformlyOn_iff.mp hv_unif) (c / 3) (by positivity)).mono fun n hn ↦ ?_
    by_contra! hfar
    have hbump_ge : c ≤ bump (qn n).1 (qn n).2 := by
      rw [Prod.dist_eq, le_max_iff] at hfar
      rcases hfar with h1 | h2
      · have h1' : η ≤ |(qn n).1 - x₀| :=
          ((min_le_left _ _).trans (min_le_left _ _)).trans (by simpa [Real.dist_eq] using h1)
        have h4 : η ^ 4 ≤ ((qn n).1 - x₀) ^ 4 := by
          have := pow_le_pow_left₀ hη.le h1' 4
          rwa [show ((qn n).1 - x₀) ^ 4 = |(qn n).1 - x₀| ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
        exact (min_le_left _ _).trans (h4.trans (le_add_of_nonneg_right (sq_nonneg _)))
      · have h2' : η ≤ |(qn n).2 - t₀| :=
          ((min_le_left _ _).trans (min_le_left _ _)).trans (by simpa [Real.dist_eq] using h2)
        have hsq : η ^ 2 ≤ ((qn n).2 - t₀) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ hη.le h2' 2
        exact (min_le_right _ _).trans (hsq.trans (le_add_of_nonneg_left (by positivity)))
    have hqK_r1 : dist (qn n) (x₀, t₀) < r₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      have h1 : |(qn n).1 - x₀| ≤ δ := abs_le.mpr ⟨by linarith [(hqnK n).1.1],
        by linarith [(hqnK n).1.2]⟩
      have h2 : |(qn n).2 - t₀| ≤ δ := abs_le.mpr ⟨by linarith [(hqnK n).2.1],
        by linarith [(hqnK n).2.2.trans (min_le_right _ _)]⟩
      have hδ_lt : δ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
      exact ⟨by simpa [Real.dist_eq] using h1.trans_lt hδ_lt,
        by simpa [Real.dist_eq] using h2.trans_lt hδ_lt⟩
    have hv_le := hloc hqK_r1 (hK_sub (hqnK n))
    have hqn_bd := hn (qn n) (hqnK n); have h0_bd := hn (x₀, t₀) h0_mem
    rw [Real.dist_eq, abs_lt] at hqn_bd h0_bd
    have hmax_0 : vₙ n x₀ t₀ - ψ x₀ t₀ ≤ vₙ n (qn n).1 (qn n).2 - ψ (qn n).1 (qn n).2 :=
      hqnmax n h0_mem
    have hb0 : bump x₀ t₀ = 0 := by simp [bump]
    dsimp only [Function.uncurry] at hv_le hqn_bd h0_bd
    simp only [ψ, hb0, add_zero] at hmax_0
    linarith
  have hev_ineq : ∀ᶠ n in atTop,
      derivWithin (fun s ↦ ψ (qn n).1 s) (Set.Ioc 0 T) (qn n).2 +
        Gₙ n (deriv (fun y ↦ ψ y (qn n).2) (qn n).1)
          (deriv (deriv (fun y ↦ ψ y (qn n).2)) (qn n).1) ≤ 0 := by
    refine (hqn_tend.eventually (Metric.ball_mem_nhds (x₀, t₀) (half_pos hδ))).mono fun n hn ↦ ?_
    refine hvn_sub n ψ hψ_test (qn n).1 (qn n).2 (hK_sub (hqnK n)).2 ?_
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    refine Metric.eventually_nhds_iff.mpr ⟨δ / 2, half_pos hδ, fun q hq hqIoc ↦ ?_⟩
    have hqd : dist q (x₀, t₀) < δ := (dist_triangle q (qn n) (x₀, t₀)).trans_lt
      (add_lt_add hq (by simpa [dist_comm] using hn) |>.trans_eq (add_halves δ))
    have hq1 : |q.1 - x₀| < δ := by simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp hqd).1
    have hq2 : |q.2 - t₀| < δ := by simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp hqd).2
    exact hqnmax n ⟨⟨by linarith [(abs_lt.mp hq1).1], by linarith [(abs_lt.mp hq1).2]⟩,
      ⟨by linarith [(abs_lt.mp hq2).1], le_min hqIoc.2.2 (by linarith [(abs_lt.mp hq2).2])⟩⟩
  have hψ' := isParabolicTestFun1D_iff.mp hψ_test
  have hqn_within : Tendsto qn atTop (𝓝[Set.univ ×ˢ Set.Ioc 0 T] (x₀, t₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqn_tend
      (Eventually.of_forall fun n ↦ hK_sub (hqnK n))
  have ht_tend : Tendsto (fun n ↦ derivWithin (fun s ↦ ψ (qn n).1 s) (Set.Ioc 0 T) (qn n).2)
      atTop (𝓝 (derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀)) := by
    rw [← hψ_deriv_eq.1]; exact (hψ'.2.2.2.1 (x₀, t₀) ⟨trivial, ht₀⟩).tendsto.comp hqn_within
  have hpn_tend : Tendsto (fun n ↦ (deriv (fun y ↦ ψ y (qn n).2) (qn n).1,
      deriv (deriv (fun y ↦ ψ y (qn n).2)) (qn n).1)) atTop
      (𝓝 (deriv (fun y ↦ φ y t₀) x₀, deriv (deriv (fun y ↦ φ y t₀)) x₀)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · rw [← hψ_deriv_eq.2.1]; exact (hψ'.2.2.2.2.1 (x₀, t₀) ⟨trivial, ht₀⟩).tendsto.comp hqn_within
    · rw [← hψ_deriv_eq.2.2]; exact (hψ'.2.2.2.2.2 (x₀, t₀) ⟨trivial, ht₀⟩).tendsto.comp hqn_within
  have hG_tend : Tendsto (fun n ↦ Gₙ n (deriv (fun y ↦ ψ y (qn n).2) (qn n).1)
      (deriv (deriv (fun y ↦ ψ y (qn n).2)) (qn n).1)) atTop
      (𝓝 (G (deriv (fun y ↦ φ y t₀) x₀) (deriv (deriv (fun y ↦ φ y t₀)) x₀))) := by
    let p₀ := (deriv (fun y ↦ φ y t₀) x₀, deriv (deriv (fun y ↦ φ y t₀)) x₀)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hGunif : TendstoUniformlyOn (fun n q ↦ Gₙ n q.1 q.2) (Function.uncurry G) atTop
        (Metric.closedBall p₀ 1) :=
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hG_conv) _ (isCompact_closedBall _ _)
    refine (((Metric.tendstoUniformlyOn_iff.mp hGunif) (ε / 2) (half_pos hε)).and
      ((hpn_tend.eventually ((hG_cont.continuousAt (x := p₀)).tendsto.eventually
        (Metric.ball_mem_nhds _ (half_pos hε)))).and
        (hpn_tend.eventually (Metric.closedBall_mem_nhds p₀ zero_lt_one)))).mono
      fun n ⟨hn1, hn2, hn3⟩ ↦ ?_
    let pn := (deriv (fun y ↦ ψ y (qn n).2) (qn n).1,
      deriv (deriv (fun y ↦ ψ y (qn n).2)) (qn n).1)
    have hd1 : dist (Gₙ n pn.1 pn.2) (G pn.1 pn.2) < ε / 2 := by
      simpa [Function.uncurry, dist_comm] using hn1 pn hn3
    exact (dist_triangle _ (G pn.1 pn.2) _).trans_lt (add_lt_add hd1 hn2 |>.trans_eq (add_halves ε))
  exact le_of_tendsto (ht_tend.add hG_tend) hev_ineq

/-- **Crandall–Lions stability for 1D parabolic viscosity supersolutions**. -/
theorem isParabolicViscositySupersol1D_of_tendstoLocallyUniformly
    {vₙ : ℕ → ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ} {Gₙ : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {T : ℝ}
    (hvn_sup : ∀ n, IsParabolicViscositySupersol1D (vₙ n) (Gₙ n) T)
    (hvn_lsc : ∀ n, LowerSemicontinuousOn (Function.uncurry (vₙ n)) (Set.univ ×ˢ Set.Ioc 0 T))
    (hG_cont : Continuous (Function.uncurry G))
    (hv_conv : TendstoLocallyUniformlyOn (fun n q ↦ vₙ n q.1 q.2) (Function.uncurry v) atTop
      (Set.univ ×ˢ Set.Ioc 0 T))
    (hG_conv : TendstoLocallyUniformly (fun n q ↦ Gₙ n q.1 q.2) (Function.uncurry G) atTop) :
    IsParabolicViscositySupersol1D v G T := by
  rw [isParabolicViscositySupersol1D_iff_neg]
  refine isParabolicViscositySubsol1D_of_tendstoLocallyUniformly
    (fun n ↦ isParabolicViscositySupersol1D_iff_neg.mp (hvn_sup n))
    (fun n ↦ (hvn_lsc n).neg) (continuous_dualOp1D hG_cont) ?_ ?_
  · exact uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hv_conv
  · rw [tendstoLocallyUniformly_iff_forall_isCompact] at hG_conv ⊢
    intro K hK
    have hU := Metric.tendstoUniformlyOn_iff.mp
      (hG_conv _ (hK.image (continuous_fst.neg.prodMk continuous_snd.neg)))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine (hU ε hε).mono fun n hn q hq ↦ ?_
    have hnq := hn (-q.1, -q.2) ⟨q, hq, rfl⟩
    simp only [Function.uncurry, dualOp1D_apply, Real.dist_eq] at hnq ⊢
    rwa [show -G (-q.1) (-q.2) - -Gₙ n (-q.1) (-q.2) = -(G (-q.1) (-q.2) - Gₙ n (-q.1) (-q.2)) by
      ring, abs_neg]

end ClassicalAndStability

end TauCeti.PDE
