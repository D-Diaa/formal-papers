module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Geometry.Symplectic.Cotangent.Graph
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Poincaré–Cartan Calibration, Jacobi Fields, and Symplectic Riccati Monotonicity

Reusable symplectic and variational foundations for second-order sufficient optimality in
continuous-time optimal control on finite-dimensional real normed spaces `E` and cotangent spaces
`E × StrongDual ℝ E` equipped with `TauCeti.strongDualCotangentSymplecticForm` and
`TauCeti.cotangentLiouvilleForm`.

## Main declarations

- **Sec. 1**: `controlCost`, `pseudoHamiltonian`, `IsMaximizedHamiltonianOn`,
  `isMaximizedHamiltonianOn_sSup`, `IsC1AdmissibleControlTrajOn`, `IsCaratheodoryAdmissibleOn`,
  `IsC1AdmissibleControlTrajOn.isCaratheodoryAdmissibleOn`,
  `isCaratheodoryAdmissibleOn_of_isPiecewiseC1On`.
- **Sec. 2**: `IsHamiltonianExtremalOn`, `IsJacobiFieldOn`, `IsVerticalAt`, `IsConjugateTime`,
  `strongDualFinEquiv`, `cotangentSumEquiv`, `fderiv_hamiltonianVectorField_eq_neg_J_mulVec`,
  `isJacobiFieldOn_fderiv_param`, `isConjugateTime_iff_not_injective_fderiv_fst`.
- **Sec. 3**: `poincareCartanAction`, `hasFDerivAt_poincareCartanAction`,
  `brokenPoincareCartanAction`, `continuousAt_brokenPoincareCartanAction`,
  `hasFDerivAt_brokenPoincareCartanAction_lt`, `hasFDerivAt_brokenPoincareCartanAction_gt`.
- **Sec. 4**: `integral_fderiv_comp_caratheodory_eq_sub`,
  `integral_fderiv_time_comp_caratheodory_eq_sub`,
  `controlCost_le_of_poincareCartan_calibration_fixedTime`,
  `controlCost_le_of_poincareCartan_calibration_freeTime`,
  `finalTime_le_of_poincareCartan_calibration_freeTime`.
- **Sec. 5**: `quadraticLagrangianPotential`, `hasFDerivAt_quadraticLagrangianPotential`,
  `isLagrangian_hessian_quadraticLagrangianPotential`,
  `hessian_sub_nonneg_of_isMaximizedHamiltonian`, `posSemidef_sub_of_posSemidef_deriv`,
  `posDef_of_posSemidef_deriv`, `hasDerivAt_symplecticRiccatiQuotient`,
  `posSemidef_symplecticRiccatiDeriv`.
- **Sec. 6**: `isMaximizedHamiltonianOn_unitInterval_minTime`,
  `not_isMaximizedHamiltonianOn_unitInterval_suboptimal`, `minTime_unitInterval_optimal`,
  `harmonicOscillatorH`, `isConjugateTime_harmonicOscillator_pi`,
  `not_isConjugateTime_harmonicOscillator_lt_pi`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TauCeti
open scoped Matrix Interval

namespace Dynamics

/-! ### 1. Pseudo-Hamiltonian, Maximized Hamiltonian, and Admissible Trajectories -/

section ControlCost
variable {X U : Type*}
/-- The **running cost functional** `∫ t in a..b, φ (x t) (u t)` of `(x, u)` over `a..b`. -/
noncomputable def controlCost (φ : X → U → ℝ) (x : ℝ → X) (u : ℝ → U) (a b : ℝ) : ℝ :=
  ∫ t in a..b, φ (x t) (u t)

@[simp, grind =] lemma controlCost_apply (φ : X → U → ℝ) (x : ℝ → X) (u : ℝ → U) (a b : ℝ) :
    controlCost φ x u a b = ∫ t in a..b, φ (x t) (u t) := rfl
end ControlCost

section PseudoHamiltonian
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Pontryagin pseudo-Hamiltonian** `H(x, p, p₀, u) = p(f(x, u)) + p₀ * φ(x, u)`. -/
def pseudoHamiltonian (f : E → U → E) (φ : E → U → ℝ) (p0 : ℝ)
    (z : E × StrongDual ℝ E) (u : U) : ℝ := z.2 (f z.1 u) + p0 * φ z.1 u

lemma pseudoHamiltonian_def (f : E → U → E) (φ : E → U → ℝ) (p0 : ℝ) :
    pseudoHamiltonian f φ p0 = fun z u ↦ z.2 (f z.1 u) + p0 * φ z.1 u := rfl

@[simp, grind =] lemma pseudoHamiltonian_apply (f : E → U → E) (φ : E → U → ℝ) (p0 : ℝ)
    (z : E × StrongDual ℝ E) (u : U) :
    pseudoHamiltonian f φ p0 z u = z.2 (f z.1 u) + p0 * φ z.1 u := rfl

/-- `Hmax` is the **maximized Hamiltonian** of `(f, φ, p0)` over `Uset` on `Ω`. -/
def IsMaximizedHamiltonianOn (f : E → U → E) (φ : E → U → ℝ) (p0 : ℝ)
    (Uset : Set U) (Ω : Set (E × StrongDual ℝ E)) (Hmax : E × StrongDual ℝ E → ℝ) : Prop :=
  ∀ z ∈ Ω, (∀ u ∈ Uset, pseudoHamiltonian f φ p0 z u ≤ Hmax z) ∧
    ∃ u ∈ Uset, pseudoHamiltonian f φ p0 z u = Hmax z

@[simp, grind =] lemma isMaximizedHamiltonianOn_iff {f : E → U → E} {φ : E → U → ℝ} {p0 : ℝ}
    {Uset : Set U} {Ω : Set (E × StrongDual ℝ E)} {Hmax : E × StrongDual ℝ E → ℝ} :
    IsMaximizedHamiltonianOn f φ p0 Uset Ω Hmax ↔
      ∀ z ∈ Ω, (∀ u ∈ Uset, pseudoHamiltonian f φ p0 z u ≤ Hmax z) ∧
        ∃ u ∈ Uset, pseudoHamiltonian f φ p0 z u = Hmax z := Iff.rfl

/-- On compact nonempty `Uset`, continuous `f, φ` realize the maximized Hamiltonian via `sSup`. -/
theorem isMaximizedHamiltonianOn_sSup [TopologicalSpace U]
    {f : E → U → E} {φ : E → U → ℝ} {p0 : ℝ} {Uset : Set U} {Ω : Set (E × StrongDual ℝ E)}
    (hU_compact : IsCompact Uset) (hU_nonempty : Uset.Nonempty)
    (hf : ∀ z ∈ Ω, ContinuousOn (fun u ↦ f z.1 u) Uset)
    (hφ : ∀ z ∈ Ω, ContinuousOn (fun u ↦ φ z.1 u) Uset) :
    IsMaximizedHamiltonianOn f φ p0 Uset Ω
      (fun z ↦ sSup (pseudoHamiltonian f φ p0 z '' Uset)) := by
  intro z hz
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := hU_compact.exists_isMaxOn hU_nonempty
    (show ContinuousOn (pseudoHamiltonian f φ p0 z) Uset from
      (z.2.continuous.comp_continuousOn (hf z hz)).add (continuousOn_const.mul (hφ z hz)))
  have hsup_eq : sSup (pseudoHamiltonian f φ p0 z '' Uset) = pseudoHamiltonian f φ p0 z u₀ :=
    le_antisymm
      (csSup_le (hU_nonempty.image _) fun _ ⟨_, hu, hy⟩ ↦ hy ▸ show _ ≤ _ from hu₀_max hu)
      (le_csSup ⟨_, fun _ ⟨_, hu, hy⟩ ↦ hy ▸ show _ ≤ _ from hu₀_max hu⟩ ⟨u₀, hu₀_mem, rfl⟩)
  exact ⟨fun u hu ↦ by dsimp only; rw [hsup_eq]; exact hu₀_max hu, u₀, hu₀_mem, hsup_eq.symm⟩

/-- A pair `(x, u)` is a **$C^1$ admissible control trajectory** on `[a, b]` for `(f, φ, Uset)`. -/
def IsC1AdmissibleControlTrajOn (f : E → U → E) (φ : E → U → ℝ) (Uset : Set U)
    (a b : ℝ) (x : ℝ → E) (u : ℝ → U) : Prop :=
  a ≤ b ∧ ContDiffOn ℝ 1 x (Icc a b) ∧ (∀ t ∈ Icc a b, u t ∈ Uset) ∧
    (∀ t ∈ Ioo a b, HasDerivAt x (f (x t) (u t)) t) ∧
    IntervalIntegrable (fun t ↦ f (x t) (u t)) volume a b ∧
    IntervalIntegrable (fun t ↦ φ (x t) (u t)) volume a b

@[simp, grind =] lemma isC1AdmissibleControlTrajOn_iff {f : E → U → E} {φ : E → U → ℝ}
    {Uset : Set U} {a b : ℝ} {x : ℝ → E} {u : ℝ → U} :
    IsC1AdmissibleControlTrajOn f φ Uset a b x u ↔
      a ≤ b ∧ ContDiffOn ℝ 1 x (Icc a b) ∧ (∀ t ∈ Icc a b, u t ∈ Uset) ∧
        (∀ t ∈ Ioo a b, HasDerivAt x (f (x t) (u t)) t) ∧
        IntervalIntegrable (fun t ↦ f (x t) (u t)) volume a b ∧
        IntervalIntegrable (fun t ↦ φ (x t) (u t)) volume a b := Iff.rfl

/-- A pair `(x, u)` is a **Carathéodory admissible control trajectory** on `[a, b]`. -/
def IsCaratheodoryAdmissibleOn (f : E → U → E) (φ : E → U → ℝ) (Uset : Set U)
    (a b : ℝ) (x : ℝ → E) (u : ℝ → U) : Prop :=
  a ≤ b ∧ ContinuousOn x (Icc a b) ∧ (∀ᵐ t ∂volume.restrict (Icc a b), u t ∈ Uset) ∧
    IntervalIntegrable (fun t ↦ f (x t) (u t)) volume a b ∧
    IntervalIntegrable (fun t ↦ φ (x t) (u t)) volume a b ∧
    ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, f (x s) (u s)

@[simp, grind =] lemma isCaratheodoryAdmissibleOn_iff {f : E → U → E} {φ : E → U → ℝ}
    {Uset : Set U} {a b : ℝ} {x : ℝ → E} {u : ℝ → U} :
    IsCaratheodoryAdmissibleOn f φ Uset a b x u ↔
      a ≤ b ∧ ContinuousOn x (Icc a b) ∧ (∀ᵐ t ∂volume.restrict (Icc a b), u t ∈ Uset) ∧
        IntervalIntegrable (fun t ↦ f (x t) (u t)) volume a b ∧
        IntervalIntegrable (fun t ↦ φ (x t) (u t)) volume a b ∧
        ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, f (x s) (u s) := Iff.rfl

/-- Every piecewise-`C¹` trajectory solving the ODE off a finite set is Carathéodory admissible. -/
theorem isCaratheodoryAdmissibleOn_of_isPiecewiseC1On [CompleteSpace E]
    {f : E → U → E} {φ : E → U → ℝ} {Uset : Set U} {a b : ℝ} (hab : a ≤ b)
    {x : ℝ → E} {u : ℝ → U} (hx_pw : TauCeti.IsPiecewiseC1On x a b) (hu : ∀ t ∈ Icc a b, u t ∈ Uset)
    (hf_int : IntervalIntegrable (fun t ↦ f (x t) (u t)) volume a b)
    (hφ_int : IntervalIntegrable (fun t ↦ φ (x t) (u t)) volume a b)
    {F : Finset ℝ} (hode : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt x (f (x t) (u t)) t) :
    IsCaratheodoryAdmissibleOn f φ Uset a b x u := by
  have hcont : ContinuousOn x (Icc a b) := (uIcc_of_le hab) ▸ hx_pw.continuousOn
  refine ⟨hab, hcont, (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hu),
    hf_int, hφ_int, fun t ht ↦ ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    (hcont.mono ((uIcc_of_le ht.1).symm ▸ Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hode s ⟨⟨by simpa only [min_eq_left ht.1] using hs.1.1,
      (by simpa only [max_eq_right ht.1] using hs.1.2 : s < t).trans_le ht.2⟩, hs.2⟩)
    (hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hab).symm ▸ ht))),
    add_sub_cancel]

/-- Every `C¹` admissible control trajectory in a real Banach space is Carathéodory admissible. -/
theorem IsC1AdmissibleControlTrajOn.isCaratheodoryAdmissibleOn [CompleteSpace E]
    {f : E → U → E} {φ : E → U → ℝ} {Uset : Set U} {a b : ℝ} {x : ℝ → E} {u : ℝ → U}
    (h : IsC1AdmissibleControlTrajOn f φ Uset a b x u) :
    IsCaratheodoryAdmissibleOn f φ Uset a b x u :=
  isCaratheodoryAdmissibleOn_of_isPiecewiseC1On h.1
    (TauCeti.IsPiecewiseC1On.of_contDiffOn ((uIcc_of_le h.1).symm ▸ h.2.1))
    h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 (F := ∅) fun t ht ↦ h.2.2.2.1 t ht.1

/-- A Carathéodory admissible trajectory is absolutely continuous and solves the ODE a.e. -/
theorem IsCaratheodoryAdmissibleOn.absolutelyContinuousOnInterval_and_ae_hasDerivAt
    [CompleteSpace E] {f : E → U → E} {φ : E → U → ℝ} {Uset : Set U}
    {a b : ℝ} {x : ℝ → E} {u : ℝ → U} (h : IsCaratheodoryAdmissibleOn f φ Uset a b x u) :
    AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f (x t) (u t)) t :=
  (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral h.1
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h.1).mp h.2.2.2.1)).mpr h.2.2.2.2.2
end PseudoHamiltonian

/-! ### 2. Hamiltonian Extremals, Jacobi Fields, and Conjugate Times -/

section VerticalTangent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A variation `δz : ℝ → E × StrongDual ℝ E` is **vertical at time `t`** if `(δz t).1 = 0`. -/
def IsVerticalAt (δz : ℝ → E × StrongDual ℝ E) (t : ℝ) : Prop := (δz t).1 = 0

@[simp, grind =] lemma isVerticalAt_iff {δz : ℝ → E × StrongDual ℝ E} {t : ℝ} :
    IsVerticalAt δz t ↔ (δz t).1 = 0 := Iff.rfl
end VerticalTangent

section HamiltonianJacobi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A curve `z : ℝ → E × StrongDual ℝ E` is a **Hamiltonian extremal** of `H` on `s ⊆ ℝ`. -/
def IsHamiltonianExtremalOn (H : E × StrongDual ℝ E → ℝ) (z : ℝ → E × StrongDual ℝ E)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt z
    ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H (z t)) t

@[simp, grind =] lemma isHamiltonianExtremalOn_iff {H : E × StrongDual ℝ E → ℝ}
    {z : ℝ → E × StrongDual ℝ E} {s : Set ℝ} : IsHamiltonianExtremalOn H z s ↔
      ∀ t ∈ s, HasDerivAt z
        ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H (z t)) t := Iff.rfl

/-- Along `z`, `δz` is a **Jacobi field** of `H` on `s ⊆ ℝ` if `δz' = d(X_H)(z) δz`. -/
def IsJacobiFieldOn (H : E × StrongDual ℝ E → ℝ) (z δz : ℝ → E × StrongDual ℝ E)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt δz (fderiv ℝ
    ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H) (z t) (δz t)) t

@[simp, grind =] lemma isJacobiFieldOn_iff {H : E × StrongDual ℝ E → ℝ}
    {z δz : ℝ → E × StrongDual ℝ E} {s : Set ℝ} : IsJacobiFieldOn H z δz s ↔ ∀ t ∈ s,
      HasDerivAt δz (fderiv ℝ
        ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H) (z t) (δz t)) t :=
  Iff.rfl

/-- `tc` is a **conjugate time** to `t₀` along `z` if some Jacobi field `δz` on `uIcc t₀ tc` is
nonzero at `t₀` and vertical at `t₀` and `tc`. -/
def IsConjugateTime (H : E × StrongDual ℝ E → ℝ) (z : ℝ → E × StrongDual ℝ E)
    (t₀ tc : ℝ) : Prop :=
  ∃ δz, IsJacobiFieldOn H z δz (uIcc t₀ tc) ∧ δz t₀ ≠ 0 ∧ IsVerticalAt δz t₀ ∧ IsVerticalAt δz tc

@[simp, grind =] lemma isConjugateTime_iff {H : E × StrongDual ℝ E → ℝ}
    {z : ℝ → E × StrongDual ℝ E} {t₀ tc : ℝ} : IsConjugateTime H z t₀ tc ↔
      ∃ δz, IsJacobiFieldOn H z δz (uIcc t₀ tc) ∧ δz t₀ ≠ 0 ∧
        IsVerticalAt δz t₀ ∧ IsVerticalAt δz tc := Iff.rfl

/-- **Parametric variation of a `C²` extremal family is a Jacobi field.** -/
theorem isJacobiFieldOn_fderiv_param {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : E × StrongDual ℝ E → ℝ} {Z : ℝ × W → E × StrongDual ℝ E} {s : Set ℝ} {s₀ : W}
    (hZ : ∀ t ∈ s, ContDiffAt ℝ 2 Z (t, s₀)) (hH : ∀ t ∈ s, ContDiffAt ℝ 2 H (Z (t, s₀)))
    (hext : ∀ t ∈ s, ∀ᶠ s' in 𝓝 s₀, HasDerivAt (fun r ↦ Z (r, s'))
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H (Z (t, s'))) t)
    (v : W) :
    IsJacobiFieldOn H (fun t ↦ Z (t, s₀)) (fun t ↦ fderiv ℝ (fun s' ↦ Z (t, s')) s₀ v) s := by
  intro t ht; let sf := strongDualCotangentSymplecticForm (V := E)
  have hZ2 : ContDiffAt ℝ (minSmoothness ℝ 2) Z (t, s₀) := by
    simpa [minSmoothness_of_isRCLikeNormedField] using hZ t ht
  have hXH_diff : DifferentiableAt ℝ (sf.hamiltonianVectorField H) (Z (t, s₀)) := by
    rw [show sf.hamiltonianVectorField H =
      sf.toBilinForm.toContinuousBilinearMap.inverse ∘ fderiv ℝ H from
      funext (sf.hamiltonianVectorField_def H)]
    exact (sf.toBilinForm.toContinuousBilinearMap.inverse.contDiff.contDiffAt.comp (Z (t, s₀))
      ((hH t ht).fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hZs_diff : DifferentiableAt ℝ (fun s' ↦ Z (t, s')) s₀ :=
    ((hZ t ht).differentiableAt two_ne_zero).comp s₀
      ((differentiableAt_const t).prodMk differentiableAt_id)
  refine ((hZ2.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt (hext t ht)).clm_apply
    (hasDerivAt_const t v)).congr_deriv ?_
  simp only [map_zero, add_zero]
  exact congrArg (fun L : W →L[ℝ] E × StrongDual ℝ E ↦ L v)
    (hXH_diff.hasFDerivAt.comp s₀ hZs_diff.hasFDerivAt).fderiv

/-- **Conjugate time characterization for a `C²` extremal family with fixed basepoint.** -/
theorem isConjugateTime_iff_not_injective_fderiv_fst
    {H : E × StrongDual ℝ E → ℝ} {Z : ℝ × StrongDual ℝ E → E × StrongDual ℝ E}
    {t₀ tc : ℝ} {x₀ : E} {p₀ : StrongDual ℝ E}
    (hZ : ∀ t ∈ uIcc t₀ tc, ContDiffAt ℝ 2 Z (t, p₀)) (hH : ContDiff ℝ 2 H)
    (hext : ∀ t ∈ uIcc t₀ tc, ∀ᶠ p in 𝓝 p₀, HasDerivAt (fun r ↦ Z (r, p))
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H (Z (t, p))) t)
    (hinit : ∀ p : StrongDual ℝ E, Z (t₀, p) = (x₀, p)) :
    IsConjugateTime H (fun t ↦ Z (t, p₀)) t₀ tc ↔
      ¬ Function.Injective (fderiv ℝ (fun p ↦ (Z (tc, p)).1) p₀) := by
  let XH := (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H
  have hXH_c1 : ContDiff ℝ 1 XH :=
    (strongDualCotangentSymplecticForm (V := E)).contDiff_hamiltonianVectorField
      (by simpa [one_add_one_eq_two] using hH : ContDiff ℝ (1 + 1) H)
  have hinit_fderiv : ∀ v : StrongDual ℝ E, fderiv ℝ (fun p ↦ Z (t₀, p)) p₀ v = (0, v) := fun v ↦ by
    have hd : HasFDerivAt (fun p : StrongDual ℝ E ↦ (x₀, p))
        (ContinuousLinearMap.inr ℝ E (StrongDual ℝ E)) p₀ :=
      (hasFDerivAt_const x₀ p₀).prodMk (hasFDerivAt_id p₀)
    rw [funext hinit, hd.fderiv]; rfl
  have hfst_fderiv : ∀ v : StrongDual ℝ E,
      fderiv ℝ (fun p ↦ (Z (tc, p)).1) p₀ v = (fderiv ℝ (fun p ↦ Z (tc, p)) p₀ v).1 := fun v ↦ by
    have hdiff : DifferentiableAt ℝ (fun p ↦ Z (tc, p)) p₀ :=
      ((hZ tc right_mem_uIcc).differentiableAt two_ne_zero).comp p₀
        ((differentiableAt_const tc).prodMk differentiableAt_id)
    exact congrArg (fun L : StrongDual ℝ E →L[ℝ] E ↦ L v)
      ((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt.comp p₀ hdiff.hasFDerivAt).fderiv
  constructor
  · rintro ⟨δz, hjac, hne, hv0, hvc⟩ hinj
    set w : StrongDual ℝ E := (δz t₀).2; have hw_ne : w ≠ 0 := fun hw0 ↦ hne (Prod.ext hv0 hw0)
    let η : ℝ → E × StrongDual ℝ E := fun t ↦ fderiv ℝ (fun p ↦ Z (t, p)) p₀ w
    have hη_jac := isJacobiFieldOn_fderiv_param hZ (fun t _ ↦ hH.contDiffAt) hext w
    have hη_init : η t₀ = δz t₀ := by simp only [η, hinit_fderiv w]; exact Prod.ext hv0.symm rfl
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      ((hXH_c1.continuous_fderiv one_ne_zero).comp_continuousOn fun t ht ↦
        ((hZ t ht).continuousAt.comp (f := fun r : ℝ ↦ (r, p₀))
          (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)
    let K : NNReal := Real.toNNReal (max C 0)
    have hLip : ∀ t ∈ uIcc t₀ tc,
        LipschitzWith K (fun y : E × StrongDual ℝ E ↦ fderiv ℝ XH (Z (t, p₀)) y) := fun t ht ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        calc ‖fderiv ℝ XH (Z (t, p₀)) (x - y)‖
            ≤ ‖fderiv ℝ XH (Z (t, p₀))‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max C 0 * ‖x - y‖ := by gcongr; exact (hC t ht).trans (le_max_left _ _)
          _ = (K : ℝ) * ‖x - y‖ := by rw [Real.coe_toNNReal _ (le_max_right _ _)]
    have hη_eq : η tc = δz tc := by
      rcases le_total t₀ tc with hle | hle
      · have hu := uIcc_of_le hle
        exact ODE_solution_unique_of_mem_Icc_right (K := K) (s := fun _ ↦ Set.univ)
          (fun t ht ↦ (hLip t (hu ▸ Ico_subset_Icc_self ht)).lipschitzOnWith)
          (fun t ht ↦ (hη_jac t (hu ▸ ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hη_jac t (hu ▸ Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ ↦ trivial)
          (fun t ht ↦ (hjac t (hu ▸ ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hjac t (hu ▸ Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ ↦ trivial)
          hη_init (right_mem_Icc.mpr hle)
      · have hu := uIcc_of_ge hle
        exact ODE_solution_unique_of_mem_Icc_left (K := K) (s := fun _ ↦ Set.univ)
          (fun t ht ↦ (hLip t (hu ▸ Ioc_subset_Icc_self ht)).lipschitzOnWith)
          (fun t ht ↦ (hη_jac t (hu ▸ ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hη_jac t (hu ▸ Ioc_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ ↦ trivial)
          (fun t ht ↦ (hjac t (hu ▸ ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hjac t (hu ▸ Ioc_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ ↦ trivial)
          hη_init (left_mem_Icc.mpr hle)
    exact hw_ne (hinj (by rw [hfst_fderiv w, map_zero]; change (η tc).1 = 0; rw [hη_eq]; exact hvc))
  · intro hnot_inj
    have hker : ∃ w : StrongDual ℝ E, w ≠ 0 ∧ fderiv ℝ (fun p ↦ (Z (tc, p)).1) p₀ w = 0 := by
      by_contra hall; push Not at hall
      exact hnot_inj fun u v huv ↦ by_contra fun hne ↦
        hall (u - v) (sub_ne_zero.mpr hne) (by rw [map_sub, huv, sub_self])
    obtain ⟨w, hw_ne, hw_ker⟩ := hker
    exact ⟨fun t ↦ fderiv ℝ (fun p ↦ Z (t, p)) p₀ w,
      isJacobiFieldOn_fderiv_param hZ (fun t _ ↦ hH.contDiffAt) hext w,
      fun h0 ↦ hw_ne (by simpa [hinit_fderiv w] using congrArg Prod.snd h0),
      by simp only [isVerticalAt_iff, hinit_fderiv w],
      by simp only [isVerticalAt_iff, ← hfst_fderiv w, hw_ker]⟩

end HamiltonianJacobi

section CoordinateHamiltonian

/-- Canonical continuous linear equivalence between `StrongDual ℝ (Fin d → ℝ)` and `Fin d → ℝ`. -/
noncomputable def strongDualFinEquiv (d : ℕ) : StrongDual ℝ (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  (LinearEquiv.ofLinearMap
    ({ toFun := fun α i ↦ α (Pi.single i 1)
       map_add' := fun _ _ ↦ by ext i; simp
       map_smul' := fun _ _ ↦ by ext i; simp } : StrongDual ℝ (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    ({ toFun := fun p ↦ LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ p ⬝ᵥ x
          map_add' := dotProduct_add p
          map_smul' := fun c x ↦ by simp [dotProduct_smul] }
       map_add' := fun _ _ ↦ by ext x; simp [add_dotProduct]
       map_smul' := fun _ _ ↦ by ext x; simp [smul_dotProduct] } :
      (Fin d → ℝ) →ₗ[ℝ] StrongDual ℝ (Fin d → ℝ))
    (LinearMap.ext fun p ↦ funext fun i ↦ by change p ⬝ᵥ Pi.single i (1 : ℝ) = p i; simp)
    (LinearMap.ext fun α ↦ ContinuousLinearMap.ext fun x ↦ by
      change (fun i ↦ α (Pi.single i 1)) ⬝ᵥ x = α x
      have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      simp only [dotProduct, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)).toContinuousLinearEquiv

@[simp] lemma strongDualFinEquiv_apply {d : ℕ} (α : StrongDual ℝ (Fin d → ℝ)) (i : Fin d) :
    strongDualFinEquiv d α i = α (Pi.single i 1) := rfl

@[simp] lemma strongDualFinEquiv_symm_apply {d : ℕ} (p x : Fin d → ℝ) :
    (strongDualFinEquiv d).symm p x = p ⬝ᵥ x := rfl

/-- Canonical equivalence `(Fin d → ℝ) × StrongDual ℝ (Fin d → ℝ) ≃L[ℝ] (Fin d ⊕ Fin d → ℝ)`. -/
noncomputable def cotangentSumEquiv (d : ℕ) :
    ((Fin d → ℝ) × StrongDual ℝ (Fin d → ℝ)) ≃L[ℝ] (Fin d ⊕ Fin d → ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)).prodCongr (strongDualFinEquiv d)).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin d) ℝ ℝ).symm.toContinuousLinearEquiv

@[simp] lemma cotangentSumEquiv_apply_inl {d : ℕ}
    (z : (Fin d → ℝ) × StrongDual ℝ (Fin d → ℝ)) (i : Fin d) :
    cotangentSumEquiv d z (Sum.inl i) = z.1 i := rfl

@[simp] lemma cotangentSumEquiv_apply_inr {d : ℕ}
    (z : (Fin d → ℝ) × StrongDual ℝ (Fin d → ℝ)) (i : Fin d) :
    cotangentSumEquiv d z (Sum.inr i) = z.2 (Pi.single i 1) := rfl

@[simp] lemma cotangentSumEquiv_symm_fst {d : ℕ} (v : Fin d ⊕ Fin d → ℝ) (i : Fin d) :
    ((cotangentSumEquiv d).symm v).1 i = v (Sum.inl i) := rfl

@[simp] lemma cotangentSumEquiv_symm_snd {d : ℕ} (v : Fin d ⊕ Fin d → ℝ) (x : Fin d → ℝ) :
    ((cotangentSumEquiv d).symm v).2 x = (fun i ↦ v (Sum.inr i)) ⬝ᵥ x := rfl

/-- In `Fin d ⊕ Fin d → ℝ` coordinates, `ω(u, v) = u ⬝ᵥ (-(Matrix.J (Fin d) ℝ) *ᵥ v)`. -/
lemma strongDualCotangentSymplecticForm_cotangentSumEquiv_symm {d : ℕ} (u v : Fin d ⊕ Fin d → ℝ) :
    strongDualCotangentSymplecticForm ((cotangentSumEquiv d).symm u)
        ((cotangentSumEquiv d).symm v) = u ⬝ᵥ (-(Matrix.J (Fin d) ℝ) *ᵥ v) := by
  rw [strongDualCotangentSymplecticForm_apply, cotangentSumEquiv_symm_snd,
    cotangentSumEquiv_symm_snd, Matrix.neg_mulVec, dotProduct_neg]
  simp only [Matrix.J, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, neg_add_rev, cotangentSumEquiv_symm_fst]
  rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (v (Sum.inr i)) (u (Sum.inl i))]
  simp_rw [mul_neg, Finset.sum_neg_distrib]; ring

/-- **Coordinate formula for the linearized Hamiltonian vector field:**
`d(X_H)(z) u = -(Matrix.J (Fin d) ℝ) * ∇²(H ∘ (cotangentSumEquiv d).symm) u`. -/
theorem fderiv_hamiltonianVectorField_eq_neg_J_mulVec {d : ℕ}
    {H : (Fin d → ℝ) × StrongDual ℝ (Fin d → ℝ) → ℝ}
    {z : (Fin d → ℝ) × StrongDual ℝ (Fin d → ℝ)}
    (hH : ContDiffAt ℝ 2 H z) (u : Fin d ⊕ Fin d → ℝ) :
    cotangentSumEquiv d
      (fderiv ℝ ((strongDualCotangentSymplecticForm (V := Fin d → ℝ)).hamiltonianVectorField H)
        z ((cotangentSumEquiv d).symm u)) =
      -(Matrix.J (Fin d) ℝ) *ᵥ
        ((Matrix.of fun i j ↦
          fderiv ℝ (fderiv ℝ (H ∘ (cotangentSumEquiv d).symm)) (cotangentSumEquiv d z)
            (Pi.single i 1) (Pi.single j 1)) *ᵥ u) := by
  set e := cotangentSumEquiv d; set z₀ := e z; set Hc := H ∘ e.symm
  set A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ Hc) z₀ (Pi.single i 1) (Pi.single j 1)
  set lhs : Fin d ⊕ Fin d → ℝ := e (fderiv ℝ
    ((strongDualCotangentSymplecticForm (V := Fin d → ℝ)).hamiltonianVectorField H) z (e.symm u))
  have hH_d2 : DifferentiableAt ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hz0 : e.symm z₀ = z := e.symm_apply_apply z
  have hHc : ContDiffAt ℝ 2 Hc z₀ := (hz0.symm ▸ hH).comp z₀ e.symm.contDiff.contDiffAt
  have hHc_fderiv : ∀ v w : Fin d ⊕ Fin d → ℝ,
      fderiv ℝ (fderiv ℝ H) z (e.symm v) (e.symm w) = fderiv ℝ (fderiv ℝ Hc) z₀ v w := fun v w ↦ by
    let compRight := (ContinuousLinearMap.compL ℝ (Fin d ⊕ Fin d → ℝ)
      ((Fin d → ℝ) × StrongDual ℝ (Fin d → ℝ)) ℝ).flip (e.symm : _ →L[ℝ] _)
    have h1 : fderiv ℝ Hc = (compRight : _ → _) ∘ fderiv ℝ H ∘ (e.symm : _ → _) := by
      funext y; simp only [Function.comp_apply]
      by_cases hd : DifferentiableAt ℝ H (e.symm y)
      · exact (hd.hasFDerivAt.comp y e.symm.hasFDerivAt).fderiv
      · have hnd : ¬ DifferentiableAt ℝ Hc y := fun hc ↦ hd <| by
          have hcomp := (by simpa using hc : DifferentiableAt ℝ Hc (e (e.symm y))).comp
            (e.symm y) e.hasFDerivAt.differentiableAt
          rwa [show Hc ∘ e = H by ext x; simp [Hc] ] at hcomp
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
        simp [compRight]
    rw [h1, (compRight.hasFDerivAt.comp z₀
      ((hz0.symm ▸ hH_d2.hasFDerivAt).comp z₀ e.symm.hasFDerivAt)).fderiv]; simp [compRight, hz0]
  have hsymm_A : Aᵀ = A := by
    ext i j; exact hHc.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])
      (Pi.single j 1) (Pi.single i 1)
  have hA_quad : ∀ v w : Fin d ⊕ Fin d → ℝ, v ⬝ᵥ (A *ᵥ w) = fderiv ℝ (fderiv ℝ Hc) z₀ v w := by
    intro v w
    have hbasis : ∀ x : Fin d ⊕ Fin d → ℝ, x = ∑ i, x i • Pi.single i (1 : ℝ) := fun x ↦ by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hbasis v, hbasis w]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, A, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h_eq_vec : Matrix.J (Fin d) ℝ *ᵥ lhs = A *ᵥ u := by
    ext j
    have hj : lhs ⬝ᵥ (-(Matrix.J (Fin d) ℝ) *ᵥ Pi.single j 1) = u ⬝ᵥ (A *ᵥ Pi.single j 1) := by
      rw [← strongDualCotangentSymplecticForm_cotangentSumEquiv_symm lhs (Pi.single j 1),
        show e.symm lhs = fderiv ℝ ((strongDualCotangentSymplecticForm
          (V := Fin d → ℝ)).hamiltonianVectorField H) z (e.symm u) from e.symm_apply_apply _,
        (strongDualCotangentSymplecticForm
          (V := Fin d → ℝ)).apply_fderiv_hamiltonianVectorField hH_d2,
        hHc_fderiv u (Pi.single j 1), hA_quad u (Pi.single j 1)]
    rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose (-(Matrix.J (Fin d) ℝ)),
      Matrix.vecMul_transpose, Matrix.transpose_neg, Matrix.J_transpose, neg_neg,
      dotProduct_single, mul_one, Matrix.dotProduct_mulVec, ← hsymm_A, Matrix.vecMul_transpose,
      dotProduct_single, mul_one] at hj
    exact hj
  have hfinal := congrArg (fun v ↦ -(Matrix.J (Fin d) ℝ) *ᵥ v) h_eq_vec
  rwa [Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.J_squared, neg_neg, Matrix.one_mulVec] at hfinal

end CoordinateHamiltonian

/-! ### 3. Exactness of the Poincaré–Cartan 1-Form (Smooth & Broken Sheets) -/

section PoincareCartanDefs
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Poincaré–Cartan action function** on a family `Z : ℝ × W → E × StrongDual ℝ E`. -/
noncomputable def poincareCartanAction (H : E × StrongDual ℝ E → ℝ) (ψ : W → ℝ)
    (Z : ℝ × W → E × StrongDual ℝ E) (t : ℝ) (s : W) : ℝ :=
  ψ s + ∫ r in (0 : ℝ)..t, ((Z (r, s)).2 (deriv (fun τ ↦ (Z (τ, s)).1) r) - H (Z (r, s)))

@[simp, grind =] lemma poincareCartanAction_zero (H : E × StrongDual ℝ E → ℝ) (ψ : W → ℝ)
    (Z : ℝ × W → E × StrongDual ℝ E) (s : W) : poincareCartanAction H ψ Z 0 s = ψ s := by
  simp [poincareCartanAction]

/-- The **two-piece broken Poincaré–Cartan action** glued across `t = τ(s)`. -/
noncomputable def brokenPoincareCartanAction (H₁ H₂ : E × StrongDual ℝ E → ℝ) (ψ : W → ℝ)
    (τ : W → ℝ) (Z₁ Z₂ : ℝ × W → E × StrongDual ℝ E) (t : ℝ) (s : W) : ℝ :=
  if t ≤ τ s then poincareCartanAction H₁ ψ Z₁ t s
  else poincareCartanAction H₁ ψ Z₁ (τ s) s +
    ∫ r in (τ s)..t, ((Z₂ (r, s)).2 (deriv (fun τ' ↦ (Z₂ (τ', s)).1) r) - H₂ (Z₂ (r, s)))

@[simp, grind =] lemma brokenPoincareCartanAction_of_le (H₁ H₂ : E × StrongDual ℝ E → ℝ)
    (ψ : W → ℝ) (τ : W → ℝ) (Z₁ Z₂ : ℝ × W → E × StrongDual ℝ E) {t : ℝ} {s : W} (ht : t ≤ τ s) :
    brokenPoincareCartanAction H₁ H₂ ψ τ Z₁ Z₂ t s = poincareCartanAction H₁ ψ Z₁ t s :=
  ite_eq_left ht

lemma brokenPoincareCartanAction_of_gt (H₁ H₂ : E × StrongDual ℝ E → ℝ) (ψ : W → ℝ) (τ : W → ℝ)
    (Z₁ Z₂ : ℝ × W → E × StrongDual ℝ E) {t : ℝ} {s : W} (ht : τ s < t) :
    brokenPoincareCartanAction H₁ H₂ ψ τ Z₁ Z₂ t s =
      poincareCartanAction H₁ ψ Z₁ (τ s) s +
        ∫ r in (τ s)..t,
          ((Z₂ (r, s)).2 (deriv (fun τ' ↦ (Z₂ (τ', s)).1) r) - H₂ (Z₂ (r, s))) :=
  ite_eq_right (not_le.mpr ht)

end PoincareCartanDefs

section PoincareCartanExactness
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma uIcc_subset_of_ball {I : Set ℝ} {t₀ δ x : ℝ}
    (hδ : Metric.ball t₀ δ ⊆ I) (hx : x ∈ Metric.ball t₀ δ) : uIcc t₀ x ⊆ I := fun _ hr ↦
  hδ <| Metric.mem_ball.mpr <|
    (dist_comm t₀ x ▸ Real.dist_le_of_mem_uIcc hr left_mem_uIcc).trans_lt (Metric.mem_ball.mp hx)

private lemma hasDerivAt_liouville_slice_eq_fderiv_integrand
    {H : E × StrongDual ℝ E → ℝ} {Z : ℝ × W → E × StrongDual ℝ E} {r : ℝ} {s : W}
    (hZ : ContDiffAt ℝ 2 Z (r, s)) (hH : DifferentiableAt ℝ H (Z (r, s)))
    (hext : ∀ᶠ s' in 𝓝 s, HasDerivAt (fun τ ↦ Z (τ, s'))
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H (Z (r, s'))) r)
    (v : W) :
    HasDerivAt (fun τ ↦ (Z (τ, s)).2 (fderiv ℝ (fun s' ↦ (Z (τ, s')).1) s v))
      (fderiv ℝ (fun s' ↦
        (Z (r, s')).2 (deriv (fun τ ↦ (Z (τ, s')).1) r) - H (Z (r, s'))) s v) r := by
  let sf := strongDualCotangentSymplecticForm (V := E); let XH := sf.hamiltonianVectorField H
  have hZ_s_diff : DifferentiableAt ℝ (fun s' ↦ Z (r, s')) s :=
    (hZ.differentiableAt two_ne_zero).comp s ((differentiableAt_const r).prodMk differentiableAt_id)
  have hZ_r_ext : HasDerivAt (fun τ ↦ Z (τ, s)) (XH (Z (r, s))) r := hext.self_of_nhds
  have hp_r : HasDerivAt (fun τ ↦ (Z (τ, s)).2) (XH (Z (r, s))).2 r := hZ_r_ext.snd
  have hx_c2 : ContDiffAt ℝ (minSmoothness ℝ 2) (fun q : ℝ × W ↦ (Z q).1) (r, s) := by
    simpa [minSmoothness_of_isRCLikeNormedField] using hZ.fst
  have hdx_r : HasDerivAt (fun τ ↦ fderiv ℝ (fun s' ↦ (Z (τ, s')).1) s v)
      (fderiv ℝ (fun s' ↦ deriv (fun τ ↦ (Z (τ, s')).1) r) s v) r := by
    refine (by simpa only [map_zero, add_zero] using
      (hx_c2.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt (hext.mono fun s' hs' ↦ by
        have hx' : HasDerivAt (fun τ ↦ (Z (τ, s')).1) (XH (Z (r, s'))).1 r := hs'.fst
        rw [hx'.deriv]; exact hx')).clm_apply (hasDerivAt_const r v))
  have hp_s := (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).hasFDerivAt.comp s
    hZ_s_diff.hasFDerivAt
  have hdt_x_c1 : DifferentiableAt ℝ (fun s' ↦ deriv (fun τ ↦ (Z (τ, s')).1) r) s :=
    (TauCeti.contDiffAt_deriv_slice_left (by simpa [one_add_one_eq_two] using hZ.fst :
      ContDiffAt ℝ (1 + 1) (fun q : ℝ × W ↦ (Z q).1) (r, s))).differentiableAt one_ne_zero
  have hsub : HasFDerivAt
      (fun s' ↦ (Z (r, s')).2 (deriv (fun τ ↦ (Z (τ, s')).1) r) - H (Z (r, s'))) _ s :=
    (hp_s.clm_apply hdt_x_c1.hasFDerivAt).sub (hH.hasFDerivAt.comp s hZ_s_diff.hasFDerivAt)
  refine (hp_r.clm_apply hdx_r).congr_deriv ?_
  rw [hsub.fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd']
  have hdx_eq : fderiv ℝ (fun s' ↦ (Z (r, s')).1) s v = (fderiv ℝ (fun s' ↦ Z (r, s')) s v).1 :=
    congrArg (fun L : W →L[ℝ] E ↦ L v)
      ((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt.comp s
        hZ_s_diff.hasFDerivAt).fderiv
  have hdt_eq : deriv (fun τ ↦ (Z (τ, s)).1) r = (XH (Z (r, s))).1 :=
    (show HasDerivAt (fun τ ↦ (Z (τ, s)).1) (XH (Z (r, s))).1 r from hZ_r_ext.fst).deriv
  have hham : fderiv ℝ H (Z (r, s)) (fderiv ℝ (fun s' ↦ Z (r, s')) s v) =
      (fderiv ℝ (fun s' ↦ Z (r, s')) s v).2 (XH (Z (r, s))).1 -
      (XH (Z (r, s))).2 (fderiv ℝ (fun s' ↦ Z (r, s')) s v).1 := by
    rw [← sf.apply_hamiltonianVectorField H (Z (r, s)), strongDualCotangentSymplecticForm_apply]
  rw [hdx_eq, hdt_eq, hham]; ring

private lemma hasFDerivAt_intervalIntegral_varUpper_at_same
    {F : W → ℝ → ℝ} {t₀ : ℝ} {s₀ : W} {I : Set ℝ} {U : Set W}
    (hI : IsOpen I) (hU : IsOpen U) (ht₀ : t₀ ∈ I) (hs₀ : s₀ ∈ U)
    (hF_cont : ContinuousOn F.uncurry (U ×ˢ I)) :
    HasFDerivAt (fun q : ℝ × W ↦ ∫ r in t₀..q.1, F q.2 r)
      (F s₀ t₀ • ContinuousLinearMap.fst ℝ ℝ W) (t₀, s₀) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (hF_cont.continuousAt (x := (s₀, t₀)) ((hU.prod hI).mem_nhds ⟨hs₀, ht₀⟩)) c hc
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
  set δ := min (min δ₁ δ₂) δ₃
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × W) (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h.1‖ < δ := (norm_fst_le h).trans_lt hh
  have hh2 : ‖h.2‖ < δ := (norm_snd_le h).trans_lt hh
  have hsubI : uIcc t₀ (t₀ + h.1) ⊆ I := uIcc_subset_of_ball hδ₂ (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hh1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hs_mem : s₀ + h.2 ∈ U := hδ₃ (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hh2.trans_le (min_le_right _ _))
  have hint_F : IntervalIntegrable (fun r ↦ F (s₀ + h.2) r) volume t₀ (t₀ + h.1) :=
    (hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun r hr ↦ ⟨hs_mem, hsubI hr⟩).intervalIntegrable
  have hsub_eq : ((∫ r in t₀..((t₀, s₀) + h).1, F ((t₀, s₀) + h).2 r) -
      ∫ r in t₀..t₀, F s₀ r) - (F s₀ t₀ • ContinuousLinearMap.fst ℝ ℝ W) h =
      ∫ r in t₀..(t₀ + h.1), (F (s₀ + h.2) r - F s₀ t₀) := by
    simp only [Prod.fst_add, Prod.snd_add, intervalIntegral.integral_same, sub_zero, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul,
      intervalIntegral.integral_sub hint_F intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left]; ring
  rw [Real.norm_eq_abs, hsub_eq]
  have hbound : ∀ r ∈ uIoc t₀ (t₀ + h.1), ‖F (s₀ + h.2) r - F s₀ t₀‖ ≤ c := fun r hr ↦ by
    have hdist_r : dist r t₀ < δ₁ := by
      have hd := Real.dist_le_of_mem_uIcc (uIoc_subset_uIcc hr) left_mem_uIcc
      rw [dist_comm t₀] at hd
      exact (by simpa using hd : dist r t₀ ≤ ‖h.1‖).trans_lt
        (hh1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hdist_s : dist (s₀ + h.2) s₀ < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hh2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hlt := hδ₁ (x := (s₀ + h.2, r)) (by rw [Prod.dist_eq]; exact max_lt hdist_s hdist_r)
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm] at hlt; exact hlt.le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hle
  exact hle.trans (by rw [← Real.norm_eq_abs]; gcongr; exact norm_fst_le h)

private lemma hasFDerivAt_parametric_intervalIntegral_varUpper
    {F : W → ℝ → ℝ} {a t₀ : ℝ} {s₀ : W} {I : Set ℝ} {U : Set W}
    (hI : IsOpen I) (hU : IsOpen U) (hI_sub : uIcc a t₀ ⊆ I) (hs₀ : s₀ ∈ U)
    (hF_c1 : ContDiffOn ℝ 1 F.uncurry (U ×ˢ I)) :
    HasFDerivAt (fun q : ℝ × W ↦ ∫ r in a..q.1, F q.2 r)
      (F s₀ t₀ • ContinuousLinearMap.fst ℝ ℝ W +
        (∫ r in a..t₀, fderiv ℝ (fun s ↦ F s r) s₀).comp (ContinuousLinearMap.snd ℝ ℝ W))
      (t₀, s₀) := by
  have ht₀I : t₀ ∈ I := hI_sub right_mem_uIcc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hI t₀ ht₀I
  have hsplit : (fun q : ℝ × W ↦ ∫ r in a..q.1, F q.2 r) =ᶠ[𝓝 (t₀, s₀)]
      fun q : ℝ × W ↦ (∫ r in a..t₀, F q.2 r) + ∫ r in t₀..q.1, F q.2 r := by
    filter_upwards [(Metric.isOpen_ball.prod hU).mem_nhds ⟨Metric.mem_ball_self hδ_pos, hs₀⟩]
      with q hq
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hF_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr ↦ ⟨hq.2, hI_sub hr⟩).intervalIntegrable
      (hF_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr ↦ ⟨hq.2, uIcc_subset_of_ball hδ hq.1 hr⟩).intervalIntegrable).symm
  have hpart1 := HasFDerivAt.comp (g := fun s : W ↦ ∫ r in a..t₀, F s r) (f := Prod.snd) (t₀, s₀)
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (hU.mem_nhds hs₀)
      (hF_c1.mono (prod_mono_right hI_sub))) (hasFDerivAt_snd (𝕜 := ℝ) (p := (t₀, s₀)))
  have hpart2 := hasFDerivAt_intervalIntegral_varUpper_at_same hI hU ht₀I hs₀ hF_c1.continuousOn
  exact ((hpart1.add hpart2).congr_of_eventuallyEq hsplit).congr_fderiv (add_comm _ _)

omit [FiniteDimensional ℝ E] in
private lemma exists_tube_poincareCartanIntegrand_contDiffOn
    {H : E × StrongDual ℝ E → ℝ} {Z : ℝ × W → E × StrongDual ℝ E}
    {Ω : Set (ℝ × W)} {a t₀ : ℝ} {s₀ : W}
    (hΩ : IsOpen Ω) (hseg : ∀ r ∈ uIcc a t₀, (r, s₀) ∈ Ω)
    (hZ : ContDiffOn ℝ 2 Z Ω) (hH : ∀ r ∈ uIcc a t₀, ContDiffAt ℝ 1 H (Z (r, s₀))) :
    ∃ (I : Set ℝ) (U : Set W), IsOpen I ∧ IsOpen U ∧ uIcc a t₀ ⊆ I ∧ s₀ ∈ U ∧ I ×ˢ U ⊆ Ω ∧
      ContDiffOn ℝ 1 (Function.uncurry fun s r ↦
        (Z (r, s)).2 (deriv (fun τ ↦ (Z (τ, s)).1) r) - H (Z (r, s))) (U ×ˢ I) := by
  let Wopen : Set (ℝ × W) :=
    ⋃ (V : {V : Set (ℝ × W) // IsOpen V ∧ V ⊆ Ω ∧ ContDiffOn ℝ 1 (H ∘ Z) V}), V.1
  have hWopen_HZ : ContDiffOn ℝ 1 (H ∘ Z) Wopen := fun q hq ↦ by
    obtain ⟨V, hqV⟩ := mem_iUnion.mp hq
    exact (V.2.2.2.contDiffAt (V.2.1.mem_nhds hqV)).contDiffWithinAt
  have htube_sub : uIcc a t₀ ×ˢ ({s₀} : Set W) ⊆ Wopen := by
    rintro ⟨r, s⟩ ⟨hr, rfl⟩
    have hHZ_at :=
      (hH r hr).comp (r, s) ((hZ.contDiffAt (hΩ.mem_nhds (hseg r hr))).of_le one_le_two)
    obtain ⟨V₁, hV₁_nhds, hV₁_c1⟩ := hHZ_at.contDiffOn (m := 1) le_rfl (by simp)
    obtain ⟨V₂, hV₂_sub, hV₂_open, hV₂_mem⟩ := mem_nhds_iff.mp hV₁_nhds
    exact mem_iUnion.mpr ⟨⟨V₂ ∩ Ω, hV₂_open.inter hΩ, inter_subset_right,
      hV₁_c1.mono (inter_subset_left.trans hV₂_sub)⟩, ⟨hV₂_mem, hseg r hr⟩⟩
  obtain ⟨I, U, hI_open, hU_open, hI_sub, hU_sub, hIU_sub⟩ := generalized_tube_lemma isCompact_uIcc
    isCompact_singleton (isOpen_iUnion fun V ↦ V.2.1) htube_sub
  have hIU_Ω : I ×ˢ U ⊆ Ω := hIU_sub.trans (iUnion_subset fun V ↦ V.2.2.1)
  refine ⟨I, U, hI_open, hU_open, hI_sub, hU_sub rfl, hIU_Ω, ?_⟩
  have hswap : ContDiffOn ℝ 2 (fun q : W × ℝ ↦ Z (q.2, q.1)) (U ×ˢ I) :=
    hZ.comp (contDiffOn_snd.prodMk contDiffOn_fst) fun q hq ↦ hIU_Ω ⟨hq.2, hq.1⟩
  have hp_c1 : ContDiffOn ℝ 1 (fun q : W × ℝ ↦ (Z (q.2, q.1)).2) (U ×ˢ I) :=
    ((ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).contDiff.comp_contDiffOn hswap).of_le one_le_two
  have hHZ_c1 : ContDiffOn ℝ 1 (fun q : W × ℝ ↦ H (Z (q.2, q.1))) (U ×ˢ I) :=
    hWopen_HZ.comp (contDiffOn_snd.prodMk contDiffOn_fst) fun q hq ↦ hIU_sub ⟨hq.2, hq.1⟩
  have hdx_c1 : ContDiffOn ℝ 1 (fun q : W × ℝ ↦ deriv (fun τ ↦ (Z (τ, q.1)).1) q.2) (U ×ˢ I) := by
    have hfst_c2 : ContDiffOn ℝ 2 (fun q : ℝ × W ↦ (Z q).1) Ω :=
      (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).contDiff.comp_contDiffOn hZ
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ (fun p ↦ (Z p).1)) Ω := fun p hp ↦
      ((hfst_c2.contDiffAt (hΩ.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).contDiffWithinAt
    refine ((hfd.comp (contDiffOn_snd.prodMk contDiffOn_fst) (s := U ×ˢ I) (t := Ω)
      fun q hq ↦ hIU_Ω ⟨hq.2, hq.1⟩).clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : W))))).congr
      fun q hq ↦ ?_
    simpa only [Function.comp_apply, timeFDeriv_apply] using (hasDerivAt_parameterCurve
      ((hfst_c2.contDiffAt (hΩ.mem_nhds (hIU_Ω ⟨hq.2, hq.1⟩))).differentiableAt two_ne_zero)).deriv
  exact (hp_c1.clm_apply hdx_c1).sub hHZ_c1

private lemma integral_fderiv_poincareCartanIntegrand_eq_sub
    {H : E × StrongDual ℝ E → ℝ} {Z : ℝ × W → E × StrongDual ℝ E}
    {Ω : Set (ℝ × W)} {I : Set ℝ} {U : Set W} {a t₀ : ℝ} {s₀ : W}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hU : IsOpen U) (hI_sub : uIcc a t₀ ⊆ I) (hs₀ : s₀ ∈ U)
    (hIU_Ω : I ×ˢ U ⊆ Ω) (hZ : ContDiffOn ℝ 2 Z Ω)
    (hH : ∀ r ∈ uIcc a t₀, ContDiffAt ℝ 1 H (Z (r, s₀)))
    (hext : ∀ q ∈ Ω, HasDerivAt (fun τ ↦ Z (τ, q.2))
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H (Z q)) q.1)
    (hF_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s r ↦
      (Z (r, s)).2 (deriv (fun τ ↦ (Z (τ, s)).1) r) - H (Z (r, s))) (U ×ˢ I)) :
    (∫ r in a..t₀, fderiv ℝ (fun s ↦
        (Z (r, s)).2 (deriv (fun τ ↦ (Z (τ, s)).1) r) - H (Z (r, s))) s₀) =
      (Z (t₀, s₀)).2.comp (fderiv ℝ (fun s' ↦ (Z (t₀, s')).1) s₀) -
      (Z (a, s₀)).2.comp (fderiv ℝ (fun s' ↦ (Z (a, s')).1) s₀) := by
  let F : W → ℝ → ℝ := fun s r ↦ (Z (r, s)).2 (deriv (fun τ ↦ (Z (τ, s)).1) r) - H (Z (r, s))
  have hF_fd_cont : ContinuousOn (fun r ↦ fderiv ℝ (fun s ↦ F s r) s₀) (uIcc a t₀) := by
    have hfd : ContinuousOn (fderiv ℝ F.uncurry) (U ×ˢ I) := fun p hp ↦
      ((hF_c1.contDiffAt ((hU.prod hI).mem_nhds hp)).continuousAt_fderiv
        one_ne_zero).continuousWithinAt
    refine (((ContinuousLinearMap.compL ℝ W (W × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ W ℝ)).continuous.comp_continuousOn
      (hfd.comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr ↦ ⟨hs₀, hI_sub hr⟩)).congr fun r hr ↦ ?_
    exact (((hF_c1.contDiffAt ((hU.prod hI).mem_nhds ⟨hs₀, hI_sub hr⟩)).differentiableAt
      one_ne_zero).hasFDerivAt.comp s₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) s₀ r)).fderiv
  ext v; rw [ContinuousLinearMap.intervalIntegral_apply hF_fd_cont.intervalIntegrable]
  simp only [sub_apply, ContinuousLinearMap.comp_apply]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ ↦ (Z (τ, s₀)).2 (fderiv ℝ (fun s' ↦ (Z (τ, s')).1) s₀ v))
    (fun r hr ↦ hasDerivAt_liouville_slice_eq_fderiv_integrand
      (hZ.contDiffAt (hΩ.mem_nhds (hIU_Ω ⟨hI_sub hr, hs₀⟩)))
      ((hH r hr).differentiableAt one_ne_zero)
      (by filter_upwards [hU.mem_nhds hs₀] with s' hs'; exact hext (r, s') (hIU_Ω ⟨hI_sub hr, hs'⟩))
      v)
    (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hF_fd_cont).intervalIntegrable)

omit [FiniteDimensional ℝ E] in
private lemma fderiv_fst_comp_split {Z : ℝ × W → E × StrongDual ℝ E} {t₀ : ℝ} {s₀ : W}
    (hZ : DifferentiableAt ℝ Z (t₀, s₀)) (δt : ℝ) (δs : W) :
    fderiv ℝ (fun q ↦ (Z q).1) (t₀, s₀) (δt, δs) =
      δt • deriv (fun τ ↦ (Z (τ, s₀)).1) t₀ + fderiv ℝ (fun s' ↦ (Z (t₀, s')).1) s₀ δs := by
  have hx_diff : DifferentiableAt ℝ (fun q ↦ (Z q).1) (t₀, s₀) := hZ.fst
  rw [show (δt, δs) = δt • ((1 : ℝ), (0 : W)) + (0, δs) by simp, map_add, map_smul,
    show fderiv ℝ (fun q ↦ (Z q).1) (t₀, s₀) (1, 0) = deriv (fun τ ↦ (Z (τ, s₀)).1) t₀ by
      simpa only [timeFDeriv_apply] using (hasDerivAt_parameterCurve hx_diff).deriv.symm,
    show fderiv ℝ (fun q ↦ (Z q).1) (t₀, s₀) (0, δs) = fderiv ℝ (fun s' ↦ (Z (t₀, s')).1) s₀ δs by
      simpa only [spatialFDeriv_apply] using
        congrArg (fun L : W →L[ℝ] E ↦ L δs) (fderiv_timeSlice hx_diff).symm]

/-- **Exactness of the Poincaré–Cartan 1-form on a smooth sheet of extremals.** -/
theorem hasFDerivAt_poincareCartanAction
    {H : E × StrongDual ℝ E → ℝ} {ψ : W → ℝ} {Z : ℝ × W → E × StrongDual ℝ E}
    {Ω : Set (ℝ × W)} {t₀ : ℝ} {s₀ : W}
    (hΩ : IsOpen Ω) (hseg : ∀ r ∈ uIcc (0 : ℝ) t₀, (r, s₀) ∈ Ω)
    (hZ : ContDiffOn ℝ 2 Z Ω) (hH : ∀ r ∈ uIcc (0 : ℝ) t₀, ContDiffAt ℝ 1 H (Z (r, s₀)))
    (hext : ∀ q ∈ Ω, HasDerivAt (fun τ ↦ Z (τ, q.2))
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H (Z q)) q.1)
    (hψ : HasFDerivAt ψ ((Z (0, s₀)).2.comp (fderiv ℝ (fun s' ↦ (Z (0, s')).1) s₀)) s₀) :
    HasFDerivAt (Function.uncurry (poincareCartanAction H ψ Z))
      ((Z (t₀, s₀)).2.comp (fderiv ℝ (fun q ↦ (Z q).1) (t₀, s₀)) -
        H (Z (t₀, s₀)) • ContinuousLinearMap.fst ℝ ℝ W) (t₀, s₀) := by
  obtain ⟨I, U, hI, hU, hI_sub, hs₀, hIU_Ω, hF_c1⟩ :=
    exists_tube_poincareCartanIntegrand_contDiffOn hΩ hseg hZ hH
  have hFTC := integral_fderiv_poincareCartanIntegrand_eq_sub
    hΩ hI hU hI_sub hs₀ hIU_Ω hZ hH hext hF_c1
  have hZ_diff : DifferentiableAt ℝ Z (t₀, s₀) :=
    (hZ.contDiffAt (hΩ.mem_nhds (hseg t₀ right_mem_uIcc))).differentiableAt two_ne_zero
  refine ((hψ.comp (t₀, s₀) (hasFDerivAt_snd (𝕜 := ℝ) (p := (t₀, s₀)))).add
    (hasFDerivAt_parametric_intervalIntegral_varUpper hI hU hI_sub hs₀ hF_c1)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨δt, δs⟩ ↦ ?_)
  rw [hFTC]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    fderiv_fst_comp_split hZ_diff δt δs, map_add, map_smul]; ring

omit [FiniteDimensional ℝ E] in
/-- **Continuity of the broken Poincaré–Cartan action across `t = τ(s)`.** -/
theorem continuousAt_brokenPoincareCartanAction
    {H₁ H₂ : E × StrongDual ℝ E → ℝ} {ψ : W → ℝ} {τ : W → ℝ}
    {Z₁ Z₂ : ℝ × W → E × StrongDual ℝ E} {Ω₁ Ω₂ : Set (ℝ × W)} {s₀ : W}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hseg₁ : ∀ r ∈ uIcc (0 : ℝ) (τ s₀), (r, s₀) ∈ Ω₁) (hmem₂ : (τ s₀, s₀) ∈ Ω₂)
    (hZ₁ : ContDiffOn ℝ 2 Z₁ Ω₁) (hZ₂ : ContDiffOn ℝ 2 Z₂ Ω₂)
    (hH₁ : ∀ r ∈ uIcc (0 : ℝ) (τ s₀), ContDiffAt ℝ 1 H₁ (Z₁ (r, s₀)))
    (hH₂ : ContDiffAt ℝ 1 H₂ (Z₂ (τ s₀, s₀)))
    (hψ_cont : ContinuousAt ψ s₀) (hτ_cont : ContinuousAt τ s₀) :
    ContinuousAt (Function.uncurry (brokenPoincareCartanAction H₁ H₂ ψ τ Z₁ Z₂)) (τ s₀, s₀) := by
  obtain ⟨I₁, U₁, hI₁, hU₁, hI₁_sub, hs₀₁, -, hF₁_c1⟩ :=
    exists_tube_poincareCartanIntegrand_contDiffOn hΩ₁ hseg₁ hZ₁ hH₁
  obtain ⟨I₂, U₂, hI₂, hU₂, hI₂_sub, hs₀₂, -, hF₂_c1⟩ :=
    exists_tube_poincareCartanIntegrand_contDiffOn (a := τ s₀) (t₀ := τ s₀) hΩ₂
      (fun r hr ↦ by rw [uIcc_self, mem_singleton_iff] at hr; exact hr ▸ hmem₂) hZ₂
      (fun r hr ↦ by rw [uIcc_self, mem_singleton_iff] at hr; exact hr ▸ hH₂)
  let F₂ : W → ℝ → ℝ := fun s r ↦
    (Z₂ (r, s)).2 (deriv (fun τ' ↦ (Z₂ (τ', s)).1) r) - H₂ (Z₂ (r, s))
  have hA₁_cont : ContinuousAt (Function.uncurry (poincareCartanAction H₁ ψ Z₁)) (τ s₀, s₀) :=
    (hψ_cont.comp (f := Prod.snd) continuousAt_snd).add
      (hasFDerivAt_parametric_intervalIntegral_varUpper hI₁ hU₁ hI₁_sub hs₀₁ hF₁_c1).continuousAt
  let mapSw : ℝ × W → ℝ × W := fun q ↦ (τ q.2, q.2)
  have hmap_sw : ContinuousAt mapSw (τ s₀, s₀) :=
    (hτ_cont.comp (f := Prod.snd) continuousAt_snd).prodMk continuousAt_snd
  have hA₁_sw_cont : ContinuousAt (fun q : ℝ × W ↦ poincareCartanAction H₁ ψ Z₁ (τ q.2) q.2)
      (τ s₀, s₀) := ContinuousAt.comp
    (g := Function.uncurry (poincareCartanAction H₁ ψ Z₁)) (f := mapSw) hA₁_cont hmap_sw
  have hInt₂_cont : ContinuousAt (fun q : ℝ × W ↦ ∫ r in τ q.2..q.1, F₂ q.2 r) (τ s₀, s₀) := by
    have ht₀I₂ : τ s₀ ∈ I₂ := hI₂_sub left_mem_uIcc
    have h2_upper := (hasFDerivAt_intervalIntegral_varUpper_at_same hI₂ hU₂ ht₀I₂ hs₀₂
      hF₂_c1.continuousOn).continuousAt
    have h2_lower := ContinuousAt.comp (g := fun q : ℝ × W ↦ ∫ r in τ s₀..q.1, F₂ q.2 r)
      (f := mapSw) h2_upper hmap_sw
    have hsub_eq : (fun q : ℝ × W ↦ ∫ r in τ q.2..q.1, F₂ q.2 r) =ᶠ[𝓝 (τ s₀, s₀)]
        fun q : ℝ × W ↦ (∫ r in τ s₀..q.1, F₂ q.2 r) - ∫ r in τ s₀..τ q.2, F₂ q.2 r := by
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hI₂ (τ s₀) ht₀I₂
      filter_upwards [(Metric.isOpen_ball.prod hU₂).mem_nhds ⟨Metric.mem_ball_self hδ_pos, hs₀₂⟩,
        (hτ_cont.comp (f := Prod.snd) continuousAt_snd).eventually (Metric.ball_mem_nhds _ hδ_pos)]
        with q hq hτq
      exact (intervalIntegral.integral_interval_sub_left
        (hF₂_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun r hr ↦ ⟨hq.2, uIcc_subset_of_ball hδ hq.1 hr⟩).intervalIntegrable
        (hF₂_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun r hr ↦ ⟨hq.2, uIcc_subset_of_ball hδ hτq hr⟩).intervalIntegrable).symm
    exact (h2_upper.sub h2_lower).congr hsub_eq.symm
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hA₁_cont.tendsto ε hε,
    Metric.tendsto_nhds.mp (hA₁_sw_cont.add hInt₂_cont).tendsto ε hε] with ⟨t, s⟩ hq1 hq2
  simp only [Function.uncurry_apply_pair, brokenPoincareCartanAction, le_refl, ↓reduceIte]
    at hq1 hq2 ⊢
  split_ifs with hle
  · exact hq1
  · simpa [intervalIntegral.integral_same] using hq2

/-- **Exactness of the broken Poincaré–Cartan action before the switch (`t₀ < τ s₀`).** -/
theorem hasFDerivAt_brokenPoincareCartanAction_lt
    {H₁ H₂ : E × StrongDual ℝ E → ℝ} {ψ : W → ℝ} {τ : W → ℝ}
    {Z₁ Z₂ : ℝ × W → E × StrongDual ℝ E} {Ω₁ : Set (ℝ × W)} {t₀ : ℝ} {s₀ : W}
    (hlt : t₀ < τ s₀) (hτ_cont : ContinuousAt τ s₀)
    (hΩ₁ : IsOpen Ω₁) (hseg₁ : ∀ r ∈ uIcc (0 : ℝ) t₀, (r, s₀) ∈ Ω₁)
    (hZ₁ : ContDiffOn ℝ 2 Z₁ Ω₁) (hH₁ : ∀ r ∈ uIcc (0 : ℝ) t₀, ContDiffAt ℝ 1 H₁ (Z₁ (r, s₀)))
    (hext₁ : ∀ q ∈ Ω₁, HasDerivAt (fun r ↦ Z₁ (r, q.2))
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H₁ (Z₁ q)) q.1)
    (hψ : HasFDerivAt ψ ((Z₁ (0, s₀)).2.comp (fderiv ℝ (fun s' ↦ (Z₁ (0, s')).1) s₀)) s₀) :
    HasFDerivAt (Function.uncurry (brokenPoincareCartanAction H₁ H₂ ψ τ Z₁ Z₂))
      ((Z₁ (t₀, s₀)).2.comp (fderiv ℝ (fun q ↦ (Z₁ q).1) (t₀, s₀)) -
        H₁ (Z₁ (t₀, s₀)) • ContinuousLinearMap.fst ℝ ℝ W) (t₀, s₀) := by
  refine (hasFDerivAt_poincareCartanAction hΩ₁ hseg₁ hZ₁ hH₁ hext₁ hψ).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually_lt
    (hτ_cont.comp (f := Prod.snd) continuousAt_snd) hlt] with q hq
  exact brokenPoincareCartanAction_of_le H₁ H₂ ψ τ Z₁ Z₂ hq.le

/-- **Exactness of the broken Poincaré–Cartan action after a differentiable switch
(`τ s₀ < t₀`).** -/
theorem hasFDerivAt_brokenPoincareCartanAction_gt
    {H₁ H₂ : E × StrongDual ℝ E → ℝ} {ψ : W → ℝ} {τ : W → ℝ}
    {Z₁ Z₂ : ℝ × W → E × StrongDual ℝ E} {Ω₁ Ω₂ : Set (ℝ × W)} {t₀ : ℝ} {s₀ : W}
    (hgt : τ s₀ < t₀) (hτ_diff : DifferentiableAt ℝ τ s₀)
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hseg₁ : ∀ r ∈ uIcc (0 : ℝ) (τ s₀), (r, s₀) ∈ Ω₁)
    (hseg₂ : ∀ r ∈ uIcc (τ s₀) t₀, (r, s₀) ∈ Ω₂)
    (hZ₁ : ContDiffOn ℝ 2 Z₁ Ω₁) (hZ₂ : ContDiffOn ℝ 2 Z₂ Ω₂)
    (hH₁ : ∀ r ∈ uIcc (0 : ℝ) (τ s₀), ContDiffAt ℝ 1 H₁ (Z₁ (r, s₀)))
    (hH₂ : ∀ r ∈ uIcc (τ s₀) t₀, ContDiffAt ℝ 1 H₂ (Z₂ (r, s₀)))
    (hext₁ : ∀ q ∈ Ω₁, HasDerivAt (fun r ↦ Z₁ (r, q.2))
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H₁ (Z₁ q)) q.1)
    (hext₂ : ∀ q ∈ Ω₂, HasDerivAt (fun r ↦ Z₂ (r, q.2))
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H₂ (Z₂ q)) q.1)
    (hψ : HasFDerivAt ψ ((Z₁ (0, s₀)).2.comp (fderiv ℝ (fun s' ↦ (Z₁ (0, s')).1) s₀)) s₀)
    (hglue_Z : ∀ᶠ s in 𝓝 s₀, Z₁ (τ s, s) = Z₂ (τ s, s))
    (hglue_H : H₁ (Z₁ (τ s₀, s₀)) = H₂ (Z₂ (τ s₀, s₀))) :
    HasFDerivAt (Function.uncurry (brokenPoincareCartanAction H₁ H₂ ψ τ Z₁ Z₂))
      ((Z₂ (t₀, s₀)).2.comp (fderiv ℝ (fun q ↦ (Z₂ q).1) (t₀, s₀)) -
        H₂ (Z₂ (t₀, s₀)) • ContinuousLinearMap.fst ℝ ℝ W) (t₀, s₀) := by
  obtain ⟨I₂, U₂, hI₂, hU₂, hI₂_sub, hs₀₂, hIU₂_Ω, hF₂_c1⟩ :=
    exists_tube_poincareCartanIntegrand_contDiffOn hΩ₂ hseg₂ hZ₂ hH₂
  let F₂ : W → ℝ → ℝ := fun s r ↦
    (Z₂ (r, s)).2 (deriv (fun τ' ↦ (Z₂ (τ', s)).1) r) - H₂ (Z₂ (r, s))
  let gτ : W → ℝ × W := fun s ↦ (τ s, s)
  have hgraph_τ : HasFDerivAt gτ ((fderiv ℝ τ s₀).prod (ContinuousLinearMap.id ℝ W)) s₀ :=
    hτ_diff.hasFDerivAt.prodMk (hasFDerivAt_id s₀)
  have hA₁_sw := HasFDerivAt.comp (g := Function.uncurry (poincareCartanAction H₁ ψ Z₁)) (f := gτ)
    s₀ (hasFDerivAt_poincareCartanAction hΩ₁ hseg₁ hZ₁ hH₁ hext₁ hψ) hgraph_τ
  have hInt₂_upper := hasFDerivAt_parametric_intervalIntegral_varUpper hI₂ hU₂ hI₂_sub hs₀₂ hF₂_c1
  have hInt₂_lower_var := HasFDerivAt.comp (g := fun q : ℝ × W ↦ ∫ r in τ s₀..q.1, F₂ q.2 r)
    (f := gτ) s₀ (hasFDerivAt_intervalIntegral_varUpper_at_same hI₂ hU₂
      (hI₂_sub left_mem_uIcc) hs₀₂ hF₂_c1.continuousOn) hgraph_τ
  have hFTC₂ := integral_fderiv_poincareCartanIntegrand_eq_sub
    hΩ₂ hI₂ hU₂ hI₂_sub hs₀₂ hIU₂_Ω hZ₂ hH₂ hext₂ hF₂_c1
  have hev : Function.uncurry (brokenPoincareCartanAction H₁ H₂ ψ τ Z₁ Z₂) =ᶠ[𝓝 (t₀, s₀)]
      fun q : ℝ × W ↦ (poincareCartanAction H₁ ψ Z₁ (τ q.2) q.2 -
        ∫ r in τ s₀..τ q.2, F₂ q.2 r) + ∫ r in τ s₀..q.1, F₂ q.2 r := by
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hI₂ (τ s₀) (hI₂_sub left_mem_uIcc)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hI₂ t₀ (hI₂_sub right_mem_uIcc)
    filter_upwards [(hτ_diff.continuousAt.comp (f := Prod.snd) continuousAt_snd).eventually_lt
        continuousAt_fst hgt,
      (hτ_diff.continuousAt.comp (f := Prod.snd) continuousAt_snd).eventually
        (Metric.ball_mem_nhds (τ s₀) hδ₁_pos),
      (Metric.isOpen_ball.prod hU₂).mem_nhds ⟨Metric.mem_ball_self hδ₂_pos, hs₀₂⟩]
      with q hq_gt hτq hq_ball
    rw [Function.uncurry_apply_pair, brokenPoincareCartanAction_of_gt H₁ H₂ ψ τ Z₁ Z₂ hq_gt]
    have hsub_t : uIcc (τ s₀) q.1 ⊆ I₂ := fun r hr ↦ by
      by_cases hrt : r ∈ uIcc (τ s₀) t₀
      · exact hI₂_sub hrt
      · refine uIcc_subset_of_ball hδ₂ hq_ball.1 ?_
        rw [mem_uIcc] at hr hrt ⊢; push Not at hrt
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by linarith [hrt.1 h1], h2⟩
        · exact Or.inr ⟨h1, by linarith [hgt, h2]⟩
    have hi1 : IntervalIntegrable (fun r ↦ F₂ q.2 r) volume (τ s₀) q.1 :=
      (hF₂_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr ↦ ⟨hq_ball.2, hsub_t hr⟩).intervalIntegrable
    have hi2 : IntervalIntegrable (fun r ↦ F₂ q.2 r) volume (τ s₀) (τ q.2) :=
      (hF₂_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr ↦ ⟨hq_ball.2, uIcc_subset_of_ball hδ₁ hτq hr⟩).intervalIntegrable
    linarith [intervalIntegral.integral_interval_sub_left hi1 hi2]
  have hZ₁_diff_sw : DifferentiableAt ℝ Z₁ (τ s₀, s₀) :=
    (hZ₁.contDiffAt (hΩ₁.mem_nhds (hseg₁ (τ s₀) right_mem_uIcc))).differentiableAt two_ne_zero
  have hZ₂_diff_sw : DifferentiableAt ℝ Z₂ (τ s₀, s₀) :=
    (hZ₂.contDiffAt (hΩ₂.mem_nhds (hseg₂ (τ s₀) left_mem_uIcc))).differentiableAt two_ne_zero
  have hZ₂_diff_t0 : DifferentiableAt ℝ Z₂ (t₀, s₀) :=
    (hZ₂.contDiffAt (hΩ₂.mem_nhds (hseg₂ t₀ right_mem_uIcc))).differentiableAt two_ne_zero
  have hglue_x_fderiv : ∀ δs : W,
      fderiv ℝ (fun q ↦ (Z₁ q).1) (τ s₀, s₀) (fderiv ℝ τ s₀ δs, δs) =
      fderiv ℝ (fun q ↦ (Z₂ q).1) (τ s₀, s₀) (fderiv ℝ τ s₀ δs, δs) := fun δs ↦ by
    have heq_ev : (fun s ↦ (Z₁ (τ s, s)).1) =ᶠ[𝓝 s₀] fun s ↦ (Z₂ (τ s, s)).1 :=
      hglue_Z.mono fun _ hs ↦ congrArg Prod.fst hs
    exact congrArg (fun L : W →L[ℝ] E ↦ L δs)
      (((HasFDerivAt.comp (g := fun q ↦ (Z₁ q).1) (f := gτ) s₀ hZ₁_diff_sw.fst.hasFDerivAt
          hgraph_τ).congr_of_eventuallyEq heq_ev.symm).unique
        (HasFDerivAt.comp (g := fun q ↦ (Z₂ q).1) (f := gτ) s₀ hZ₂_diff_sw.fst.hasFDerivAt
          hgraph_τ))
  have htot := (((hA₁_sw.sub hInt₂_lower_var).comp (t₀, s₀)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (t₀, s₀)))).add hInt₂_upper).congr_of_eventuallyEq hev
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun ⟨δt, δs⟩ ↦ ?_)
  rw [hFTC₂]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, F₂]
  rw [hglue_x_fderiv δs, hglue_H, hglue_Z.self_of_nhds,
    fderiv_fst_comp_split hZ₂_diff_sw (fderiv ℝ τ s₀ δs) δs,
    fderiv_fst_comp_split hZ₂_diff_t0 δt δs, map_add, map_smul, map_add, map_smul]; ring

end PoincareCartanExactness

/-! ### 4. Poincaré–Cartan Calibration Optimality (Fixed-Time & Free-Final-Time) -/

section PoincareCartanCalibration
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma intervalIntegrable_strongDual_apply {a b : ℝ} (hab : a ≤ b)
    {q : ℝ → StrongDual ℝ E} {v : ℝ → E}
    (hq : ContinuousOn q (Icc a b)) (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun t ↦ q t (v t)) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  refine (hv.norm.const_mul (max M 0)).mono_fun'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (((hq.mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc).prodMk hv.aestronglyMeasurable_restrict_uIoc)) ?_
  change ∀ᵐ t ∂volume.restrict (uIoc a b), ‖q t (v t)‖ ≤ max M 0 * ‖v t‖
  rw [ae_restrict_iff' measurableSet_uIoc]; filter_upwards with t ht
  exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
    gcongr; exact (hM t (uIcc_of_le hab ▸ uIoc_subset_uIcc ht)).trans (le_max_left _ _)

/-- **Chain-rule FTC along a Carathéodory admissible trajectory for a `C¹` potential.** -/
theorem integral_fderiv_comp_caratheodory_eq_sub [CompleteSpace E]
    {f : E → U → E} {φ : E → U → ℝ} {Uset : Set U} {a b : ℝ} {x : ℝ → E} {u : ℝ → U}
    {V : Set E} {S : E → ℝ} (hadm : IsCaratheodoryAdmissibleOn f φ Uset a b x u)
    (hV : IsOpen V) (hS : ContDiffOn ℝ 1 S V) (hmaps : MapsTo x (Icc a b) V) :
    ∫ t in a..b, fderiv ℝ S (x t) (f (x t) (u t)) = S (x b) - S (x a) := by
  obtain ⟨hx_ac, hx_ae⟩ := hadm.absolutelyContinuousOnInterval_and_ae_hasDerivAt
  refine Eq.trans (intervalIntegral.integral_congr_ae ?_)
    (hx_ac.comp_of_contDiffAt fun _ ⟨t, ht, h⟩ ↦
      h ▸ hS.contDiffAt (hV.mem_nhds (hmaps (uIcc_of_le hadm.1 ▸ ht)))).integral_deriv_eq_sub
  rw [ae_restrict_iff' measurableSet_Icc] at hx_ae; filter_upwards [hx_ae] with t ht ht_uIoc
  have ht_Icc : t ∈ Icc a b := uIcc_of_le hadm.1 ▸ uIoc_subset_uIcc ht_uIoc
  exact (((hS.contDiffAt (hV.mem_nhds (hmaps ht_Icc))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (ht ht_Icc)).deriv.symm

/-- **Time-dependent chain-rule FTC along a Carathéodory admissible trajectory.** -/
theorem integral_fderiv_time_comp_caratheodory_eq_sub [CompleteSpace E]
    {f : E → U → E} {φ : E → U → ℝ} {Uset : Set U} {a b : ℝ} {x : ℝ → E} {u : ℝ → U}
    {V : Set (ℝ × E)} {W : ℝ × E → ℝ} (hadm : IsCaratheodoryAdmissibleOn f φ Uset a b x u)
    (hV : IsOpen V) (hW : ContDiffOn ℝ 1 W V) (hmaps : ∀ t ∈ Icc a b, (t, x t) ∈ V) :
    ∫ t in a..b, fderiv ℝ W (t, x t) (1, f (x t) (u t)) = W (b, x b) - W (a, x a) := by
  obtain ⟨hx_ac, hx_ae⟩ := hadm.absolutelyContinuousOnInterval_and_ae_hasDerivAt
  refine Eq.trans (intervalIntegral.integral_congr_ae ?_)
    ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.prodMk
      hx_ac).comp_of_contDiffAt fun _ ⟨t, ht, h⟩ ↦
      h ▸ hW.contDiffAt (hV.mem_nhds (hmaps t (uIcc_of_le hadm.1 ▸ ht)))).integral_deriv_eq_sub
  rw [ae_restrict_iff' measurableSet_Icc] at hx_ae; filter_upwards [hx_ae] with t ht ht_uIoc
  have ht_Icc : t ∈ Icc a b := uIcc_of_le hadm.1 ▸ uIoc_subset_uIcc ht_uIoc
  exact (((hW.contDiffAt (hV.mem_nhds (hmaps t ht_Icc))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (ht ht_Icc))).deriv.symm

/-- **Fixed-horizon Poincaré–Cartan calibration optimality.** -/
theorem controlCost_le_of_poincareCartan_calibration_fixedTime [CompleteSpace E]
    {f : E → U → E} {φ : E → U → ℝ} {p0 : ℝ} (hp0 : p0 < 0)
    {Uset : Set U} {Ω : Set (E × StrongDual ℝ E)} {Hmax : E × StrongDual ℝ E → ℝ}
    (hHmax : IsMaximizedHamiltonianOn f φ p0 Uset Ω Hmax)
    {V : Set (ℝ × E)} (hV : IsOpen V) {W : ℝ × E → ℝ} {p : ℝ × E → StrongDual ℝ E}
    (hW : ContDiffOn ℝ 1 W V) (hp_cont : ContinuousOn p V)
    (hHmax_cont : ContinuousOn (fun q ↦ Hmax (q.2, p q)) V)
    (hmem_Ω : ∀ q ∈ V, (q.2, p q) ∈ Ω)
    (hHJ : ∀ q ∈ V, ∀ (δt : ℝ) (δx : E), fderiv ℝ W q (δt, δx) = p q δx - Hmax (q.2, p q) * δt)
    {a b : ℝ} {x_ref x : ℝ → E} {u_ref u : ℝ → U}
    (href : IsCaratheodoryAdmissibleOn f φ Uset a b x_ref u_ref)
    (hadm : IsCaratheodoryAdmissibleOn f φ Uset a b x u)
    (href_V : ∀ t ∈ Icc a b, (t, x_ref t) ∈ V) (hadm_V : ∀ t ∈ Icc a b, (t, x t) ∈ V)
    (hstart : x a = x_ref a) (hend : x b = x_ref b)
    (href_max : ∀ᵐ t ∂volume.restrict (Icc a b),
      pseudoHamiltonian f φ p0 (x_ref t, p (t, x_ref t)) (u_ref t) =
        Hmax (x_ref t, p (t, x_ref t))) :
    controlCost φ x_ref u_ref a b ≤ controlCost φ x u a b := by
  have hgr : ContinuousOn (fun t ↦ (t, x t)) (Icc a b) := continuousOn_id.prodMk hadm.2.1
  have hint_adm :
      IntervalIntegrable (fun t ↦ fderiv ℝ W (t, x t) (1, f (x t) (u t))) volume a b := by
    refine ((intervalIntegrable_strongDual_apply hadm.1 (hp_cont.comp hgr hadm_V) hadm.2.2.2.1).sub
      (uIcc_of_le hadm.1 ▸ (hHmax_cont.comp hgr hadm_V)).intervalIntegrable).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun t ht ↦ ?_)
    simpa only [Function.comp_apply, mul_one] using
      (hHJ (t, x t) (hadm_V t (uIcc_of_le hadm.1 ▸ uIoc_subset_uIcc ht)) 1 (f (x t) (u t))).symm
  have href_eq : -p0 * controlCost φ x_ref u_ref a b = W (b, x_ref b) - W (a, x_ref a) := by
    rw [← integral_fderiv_time_comp_caratheodory_eq_sub href hV hW href_V, controlCost_apply,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at href_max; filter_upwards [href_max] with t ht ht_uIoc
    have ht_Icc : t ∈ Icc a b := uIcc_of_le hadm.1 ▸ uIoc_subset_uIcc ht_uIoc
    have hmax_t := ht ht_Icc; simp only [pseudoHamiltonian_apply] at hmax_t
    rw [hHJ (t, x_ref t) (href_V t ht_Icc) 1 (f (x_ref t) (u_ref t)), mul_one]; linarith
  have hadm_le : W (b, x b) - W (a, x a) ≤ -p0 * controlCost φ x u a b := by
    rw [← integral_fderiv_time_comp_caratheodory_eq_sub hadm hV hW hadm_V, controlCost_apply,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict hadm.1 hint_adm
      (hadm.2.2.2.2.1.const_mul (-p0)) ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hadm.2.2.1] with t ht ht_Icc
    have hle := (hHmax (x t, p (t, x t)) (hmem_Ω (t, x t) (hadm_V t ht_Icc))).1 (u t) (ht ht_Icc)
    simp only [pseudoHamiltonian_apply] at hle
    rw [hHJ (t, x t) (hadm_V t ht_Icc) 1 (f (x t) (u t)), mul_one]; linarith
  rw [hstart, hend] at hadm_le; nlinarith

/-- **Free-final-time zero-Hamiltonian Poincaré–Cartan calibration optimality.** -/
theorem controlCost_le_of_poincareCartan_calibration_freeTime [CompleteSpace E]
    {f : E → U → E} {φ : E → U → ℝ} {p0 : ℝ} (hp0 : p0 < 0)
    {Uset : Set U} {Ω : Set (E × StrongDual ℝ E)} {Hmax : E × StrongDual ℝ E → ℝ}
    (hHmax : IsMaximizedHamiltonianOn f φ p0 Uset Ω Hmax)
    {V : Set E} (hV : IsOpen V) {S_pot : E → ℝ} {p : E → StrongDual ℝ E}
    (hS : ContDiffOn ℝ 1 S_pot V) (hp_cont : ContinuousOn p V)
    (hmem_Ω : ∀ y ∈ V, (y, p y) ∈ Ω) (hgrad : ∀ y ∈ V, fderiv ℝ S_pot y = p y)
    (hHzero : ∀ y ∈ V, Hmax (y, p y) = 0)
    {a b_ref b : ℝ} {x_ref x : ℝ → E} {u_ref u : ℝ → U}
    (href : IsCaratheodoryAdmissibleOn f φ Uset a b_ref x_ref u_ref)
    (hadm : IsCaratheodoryAdmissibleOn f φ Uset a b x u)
    (href_V : MapsTo x_ref (Icc a b_ref) V) (hadm_V : MapsTo x (Icc a b) V)
    (hstart : x a = x_ref a) (hend : x b = x_ref b_ref)
    (href_max : ∀ᵐ t ∂volume.restrict (Icc a b_ref),
      pseudoHamiltonian f φ p0 (x_ref t, p (x_ref t)) (u_ref t) = 0) :
    controlCost φ x_ref u_ref a b_ref ≤ controlCost φ x u a b := by
  have hint_adm : IntervalIntegrable (fun t ↦ fderiv ℝ S_pot (x t) (f (x t) (u t))) volume a b := by
    refine (intervalIntegrable_strongDual_apply hadm.1 (hp_cont.comp hadm.2.1 hadm_V)
      hadm.2.2.2.1).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun t ht ↦ ?_))
    simp only [Function.comp_apply, hgrad (x t) (hadm_V (uIcc_of_le hadm.1 ▸ uIoc_subset_uIcc ht))]
  have href_eq :
      -p0 * controlCost φ x_ref u_ref a b_ref = S_pot (x_ref b_ref) - S_pot (x_ref a) := by
    rw [← integral_fderiv_comp_caratheodory_eq_sub href hV hS href_V, controlCost_apply,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at href_max; filter_upwards [href_max] with t ht ht_uIoc
    have ht_Icc : t ∈ Icc a b_ref := uIcc_of_le href.1 ▸ uIoc_subset_uIcc ht_uIoc
    have h0 := ht ht_Icc; simp only [pseudoHamiltonian_apply] at h0
    rw [hgrad (x_ref t) (href_V ht_Icc)]; linarith
  have hadm_le : S_pot (x b) - S_pot (x a) ≤ -p0 * controlCost φ x u a b := by
    rw [← integral_fderiv_comp_caratheodory_eq_sub hadm hV hS hadm_V, controlCost_apply,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict hadm.1 hint_adm
      (hadm.2.2.2.2.1.const_mul (-p0)) ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hadm.2.2.1] with t ht ht_Icc
    have hle := (hHmax (x t, p (x t)) (hmem_Ω (x t) (hadm_V ht_Icc))).1 (u t) (ht ht_Icc)
    rw [hHzero (x t) (hadm_V ht_Icc), pseudoHamiltonian_apply] at hle
    rw [hgrad (x t) (hadm_V ht_Icc)]; linarith
  rw [hstart, hend] at hadm_le; nlinarith

/-- **Minimum-time free-final-time Poincaré–Cartan calibration optimality** (`φ ≡ 1`, `a = 0`). -/
theorem finalTime_le_of_poincareCartan_calibration_freeTime [CompleteSpace E]
    {f : E → U → E} {p0 : ℝ} (hp0 : p0 < 0)
    {Uset : Set U} {Ω : Set (E × StrongDual ℝ E)} {Hmax : E × StrongDual ℝ E → ℝ}
    (hHmax : IsMaximizedHamiltonianOn f (fun _ _ ↦ (1 : ℝ)) p0 Uset Ω Hmax)
    {V : Set E} (hV : IsOpen V) {S_pot : E → ℝ} {p : E → StrongDual ℝ E}
    (hS : ContDiffOn ℝ 1 S_pot V) (hp_cont : ContinuousOn p V)
    (hmem_Ω : ∀ y ∈ V, (y, p y) ∈ Ω) (hgrad : ∀ y ∈ V, fderiv ℝ S_pot y = p y)
    (hHzero : ∀ y ∈ V, Hmax (y, p y) = 0)
    {b_ref b : ℝ} {x_ref x : ℝ → E} {u_ref u : ℝ → U}
    (href : IsCaratheodoryAdmissibleOn f (fun _ _ ↦ (1 : ℝ)) Uset 0 b_ref x_ref u_ref)
    (hadm : IsCaratheodoryAdmissibleOn f (fun _ _ ↦ (1 : ℝ)) Uset 0 b x u)
    (href_V : MapsTo x_ref (Icc 0 b_ref) V) (hadm_V : MapsTo x (Icc 0 b) V)
    (hstart : x 0 = x_ref 0) (hend : x b = x_ref b_ref)
    (href_max : ∀ᵐ t ∂volume.restrict (Icc 0 b_ref),
      pseudoHamiltonian f (fun _ _ ↦ (1 : ℝ)) p0 (x_ref t, p (x_ref t)) (u_ref t) = 0) :
    b_ref ≤ b := by
  simpa only [controlCost_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one] using controlCost_le_of_poincareCartan_calibration_freeTime hp0 hHmax hV hS hp_cont
      hmem_Ω hgrad hHzero href hadm href_V hadm_V hstart hend href_max

end PoincareCartanCalibration

/-! ### 5. Symmetric Matrix Riccati Perturbation Lemma -/

section SymplecticRiccati

/-- **Exact quadratic Lagrangian potential** on `Fin d → ℝ` associated with `(x₀, p₀)` and `S₀`. -/
noncomputable def quadraticLagrangianPotential {d : ℕ}
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (x₀ p₀ x : Fin d → ℝ) : ℝ :=
  p₀ ⬝ᵥ (x - x₀) + (1 / 2 : ℝ) * ((x - x₀) ⬝ᵥ (S₀⁻¹ *ᵥ (x - x₀)))

@[simp, grind =] lemma quadraticLagrangianPotential_self {d : ℕ}
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (x₀ p₀ : Fin d → ℝ) :
    quadraticLagrangianPotential S₀ x₀ p₀ x₀ = 0 := by simp [quadraticLagrangianPotential]

/-- The differential of `quadraticLagrangianPotential S₀ x₀ p₀` at `x` for symmetric `S₀`. -/
theorem hasFDerivAt_quadraticLagrangianPotential {d : ℕ}
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.IsSymm) (x₀ p₀ x : Fin d → ℝ) :
    HasFDerivAt (quadraticLagrangianPotential S₀ x₀ p₀)
      ((strongDualFinEquiv d).symm (p₀ + S₀⁻¹ *ᵥ (x - x₀))) x := by
  have hSinv : S₀⁻¹.IsSymm := hS₀.inv
  let L₁ : (Fin d → ℝ) →L[ℝ] ℝ := (strongDualFinEquiv d).symm p₀
  let B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (strongDualFinEquiv d).symm (S₀⁻¹ *ᵥ u)
      map_add' := fun _ _ ↦ by ext w; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext w; simp [Matrix.mulVec_smul] }
  have hsub : HasFDerivAt (fun y : Fin d → ℝ ↦ y - x₀) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hd1 := (L₁.hasFDerivAt.comp x hsub).congr_fderiv (ContinuousLinearMap.comp_id L₁)
  have hB_bilin : HasFDerivAt (fun y : Fin d → ℝ ↦ B (y - x₀) (y - x₀))
      (B (x - x₀) + B.flip (x - x₀)) x :=
    ((B.hasFDerivAt.comp x hsub).clm_apply hsub).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  rw [show quadraticLagrangianPotential S₀ x₀ p₀ =
      fun y ↦ L₁ (y - x₀) + (1 / 2 : ℝ) * B (y - x₀) (y - x₀) from funext fun y ↦ by
    change p₀ ⬝ᵥ (y - x₀) + (1 / 2 : ℝ) * ((y - x₀) ⬝ᵥ (S₀⁻¹ *ᵥ (y - x₀))) =
      p₀ ⬝ᵥ (y - x₀) + (1 / 2 : ℝ) * ((S₀⁻¹ *ᵥ (y - x₀)) ⬝ᵥ (y - x₀))
    rw [dotProduct_comm (y - x₀)] ]
  refine (hd1.add (hB_bilin.const_mul (1 / 2 : ℝ))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  change p₀ ⬝ᵥ v + (1 / 2 : ℝ) * ((S₀⁻¹ *ᵥ (x - x₀)) ⬝ᵥ v + (S₀⁻¹ *ᵥ v) ⬝ᵥ (x - x₀)) =
    (p₀ + S₀⁻¹ *ᵥ (x - x₀)) ⬝ᵥ v
  have hsym : (S₀⁻¹ *ᵥ v) ⬝ᵥ (x - x₀) = (S₀⁻¹ *ᵥ (x - x₀)) ⬝ᵥ v := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hSinv.eq, Matrix.vecMul_transpose, hSinv.eq]
  rw [hsym, add_dotProduct]; ring

/-- The Hessian graph of `quadraticLagrangianPotential S₀ x₀ p₀` at every `x` is Lagrangian. -/
theorem isLagrangian_hessian_quadraticLagrangianPotential {d : ℕ}
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.IsSymm) (x₀ p₀ x : Fin d → ℝ) :
    (strongDualCotangentSymplecticForm (V := Fin d → ℝ)).IsLagrangian
      (fderiv ℝ (fderiv ℝ (quadraticLagrangianPotential S₀ x₀ p₀)) x).toLinearMap.graph := by
  have hSinv : S₀⁻¹.IsSymm := hS₀.inv
  let A : (Fin d → ℝ) →L[ℝ] StrongDual ℝ (Fin d → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (strongDualFinEquiv d).symm (S₀⁻¹ *ᵥ v)
      map_add' := fun _ _ ↦ by ext w; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext w; simp [Matrix.mulVec_smul] }
  have hA_eq : fderiv ℝ (fderiv ℝ (quadraticLagrangianPotential S₀ x₀ p₀)) x = A := by
    rw [show fderiv ℝ (quadraticLagrangianPotential S₀ x₀ p₀) =
        fun y ↦ (strongDualFinEquiv d).symm p₀ + A (y - x₀) from funext fun y ↦ by
      rw [(hasFDerivAt_quadraticLagrangianPotential hS₀ x₀ p₀ y).fderiv]; ext w; simp [A] ]
    exact (((A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).const_add
      ((strongDualFinEquiv d).symm p₀)).congr_fderiv (ContinuousLinearMap.comp_id A)).fderiv
  rw [hA_eq, isLagrangian_strongDualCotangent_graph_iff]; intro u v
  change (S₀⁻¹ *ᵥ u) ⬝ᵥ v = (S₀⁻¹ *ᵥ v) ⬝ᵥ u
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hSinv.eq, Matrix.vecMul_transpose, hSinv.eq]

/-- **Second-order Hessian positivity of `Hmax - H_u` at a maximizing point.** -/
theorem hessian_sub_nonneg_of_isMaximizedHamiltonian {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Hmax Hu : F → ℝ} {z₀ : F}
    (hHmax : ContDiffAt ℝ 2 Hmax z₀) (hHu : ContDiffAt ℝ 2 Hu z₀)
    (hle : ∀ᶠ z in 𝓝 z₀, Hu z ≤ Hmax z) (heq : Hu z₀ = Hmax z₀) (v : F) :
    0 ≤ fderiv ℝ (fderiv ℝ (Hmax - Hu)) z₀ v v := by
  obtain ⟨u, hu, hfu⟩ := ((hHmax.sub hHu).of_le one_le_two).contDiffOn (m := 1) le_rfl (by simp)
  exact TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
    ((hfu.differentiableOn one_ne_zero).eventually_differentiableAt hu)
    (by filter_upwards [hle] with z hz; simp only [heq, sub_self]; linarith) v

end SymplecticRiccati

section SymplecticRiccatiMatrix
open scoped Matrix.Norms.Elementwise

/-- **Loewner monotonicity of symmetric matrix curves.** -/
theorem posSemidef_sub_of_posSemidef_deriv {d : ℕ}
    {S : ℝ → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ t ∈ Icc 0 ε, DifferentiableAt ℝ S t) (hsymm : ∀ t ∈ Icc 0 ε, (S t).IsSymm)
    (hderiv_psd : ∀ t ∈ Icc 0 ε, (deriv S t).PosSemidef) {t : ℝ} (ht : t ∈ Icc 0 ε) :
    (S t - S 0).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
    ((hsymm t ht).sub (hsymm 0 (left_mem_Icc.mpr hε)))) fun v ↦ ?_
  let g : ℝ → ℝ := fun r ↦ v ⬝ᵥ (S r *ᵥ v)
  have hg_deriv : ∀ r ∈ Icc 0 t, HasDerivAt g (v ⬝ᵥ (deriv S r *ᵥ v)) r := fun r hr ↦ by
    change HasDerivAt (fun τ ↦ ∑ i, v i * ∑ j, S τ i j * v j)
      (∑ i, v i * ∑ j, deriv S r i j * v j) r
    exact HasDerivAt.fun_sum fun i _ ↦ (HasDerivAt.fun_sum fun j _ ↦
      ((hasDerivAt_pi.mp <| hasDerivAt_pi.mp
        (hdiff r ⟨hr.1, hr.2.trans ht.2⟩).hasDerivAt i) j).mul_const (v j)).const_mul (v i)
  have hmono : MonotoneOn g (Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun r hr ↦ (hg_deriv r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hg_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    fun r hr ↦ by
      rw [(hg_deriv r (interior_subset hr)).deriv]
      have hp := hderiv_psd r ⟨(interior_subset hr).1, (interior_subset hr).2.trans ht.2⟩
      simpa only [star_trivial] using hp.dotProduct_mulVec_nonneg v
  simpa only [g, star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using
    hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1

/-- Positive-definiteness and invertibility corollary of `posSemidef_sub_of_posSemidef_deriv`. -/
theorem posDef_of_posSemidef_deriv {d : ℕ}
    {S : ℝ → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ t ∈ Icc 0 ε, DifferentiableAt ℝ S t) (hsymm : ∀ t ∈ Icc 0 ε, (S t).IsSymm)
    (hS0 : (S 0).PosDef) (hderiv_psd : ∀ t ∈ Icc 0 ε, (deriv S t).PosSemidef)
    {t : ℝ} (ht : t ∈ Icc 0 ε) : (S t).PosDef ∧ IsUnit (S t) :=
  have hpd : (S t).PosDef := by
    rw [show S t = S 0 + (S t - S 0) by abel]
    exact hS0.add_posSemidef (posSemidef_sub_of_posSemidef_deriv hε hdiff hsymm hderiv_psd ht)
  ⟨hpd, hpd.isUnit⟩

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Fintype m] [Finite l] [Finite n]
    {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ}
    {A' : Matrix l m ℝ} {B' : Matrix m n ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun r ↦ A r * B r) (A' * B t + A t * B') t := by
  have _ := Fintype.ofFinite l; have _ := Fintype.ofFinite n
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hsum : HasDerivAt (fun r ↦ ∑ k, A r i k * B r k j)
      (∑ k, (A' i k * B t k j + A t i k * B' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) k).mul
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB k) j)
  simpa only [Matrix.add_apply, Matrix.mul_apply, dotProduct, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {P : ℝ → Matrix n n ℝ} {P' : Matrix n n ℝ} {t : ℝ}
    (hP : HasDerivAt P P' t) (hunit : IsUnit (P t)) :
    HasDerivAt (fun r ↦ (P r)⁻¹) (-(P t)⁻¹ * P' * (P t)⁻¹) t := by
  have hdet_diff : DifferentiableAt ℝ (fun r ↦ (P r).det) t := by
    rw [show (fun r ↦ (P r).det) =
      fun r ↦ ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i, P r (σ i) i from
      funext fun r ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul] ]
    exact DifferentiableAt.fun_sum fun σ _ ↦ (HasDerivAt.fun_finsetProd fun i _ ↦
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hP (σ i)) i).differentiableAt.const_mul _
  have hdet_ne : (P t).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (P t)).mp hunit)
  have hadj_diff : ∀ i j, DifferentiableAt ℝ (fun r ↦ (P r).adjugate i j) t := fun i j ↦ by
    rw [show (fun r ↦ (P r).adjugate i j) = fun r ↦ ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) *
        ∏ k, if σ k = j then Pi.single i (1 : ℝ) k else P r (σ k) k from funext fun r ↦ by
      simp [Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_apply,
        Units.smul_def, zsmul_eq_mul] ]
    refine DifferentiableAt.fun_sum fun σ _ ↦
      (HasDerivAt.fun_finsetProd (f' := fun k ↦ if σ k = j then (0 : ℝ) else P' (σ k) k)
        fun k _ ↦ ?_).differentiableAt.const_mul _
    split_ifs
    · exact hasDerivAt_const t _
    · exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hP (σ k)) k
  have hinv_diff : DifferentiableAt ℝ (fun r ↦ (P r)⁻¹) t :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ by
      rw [show (fun r ↦ (P r)⁻¹ i j) = fun r ↦ ((P r).det)⁻¹ * (P r).adjugate i j from
        funext fun r ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv'] ]
      exact (hdet_diff.inv hdet_ne).mul (hadj_diff i j)
  have heq0 : deriv (fun r ↦ (P r)⁻¹) t * P t + (P t)⁻¹ * P' = 0 :=
    (hasDerivAt_matrix_mul hinv_diff.hasDerivAt hP).unique
      ((hasDerivAt_const t (1 : Matrix n n ℝ)).congr_of_eventuallyEq
        ((hdet_diff.continuousAt.eventually_ne hdet_ne).mono fun r hr ↦
          Matrix.nonsing_inv_mul (P r) (isUnit_iff_ne_zero.mpr hr)))
  have hderiv_eq : deriv (fun r ↦ (P r)⁻¹) t = -(P t)⁻¹ * P' * (P t)⁻¹ := by
    calc deriv (fun r ↦ (P r)⁻¹) t
        = (deriv (fun r ↦ (P r)⁻¹) t * P t) * (P t)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (P t) (isUnit_iff_ne_zero.mpr hdet_ne),
            Matrix.mul_one]
      _ = -(P t)⁻¹ * P' * (P t)⁻¹ := by
          rw [eq_neg_of_add_eq_zero_left heq0]; simp only [Matrix.neg_mul]
  exact hderiv_eq ▸ hinv_diff.hasDerivAt

private lemma symplecticRiccati_block_alg {d : ℕ}
    (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (X₀ P₀ : Matrix (Fin d) (Fin d) ℝ)
    (hP₀_inv : P₀ * P₀⁻¹ = 1) (hS_symm : (X₀ * P₀⁻¹).IsSymm) :
    (M.toBlocks₂₁ * X₀ + M.toBlocks₂₂ * P₀) * P₀⁻¹ +
      X₀ * (-P₀⁻¹ * -(M.toBlocks₁₁ * X₀ + M.toBlocks₁₂ * P₀) * P₀⁻¹) =
      (Matrix.of fun i j ↦ Sum.elim (fun k ↦ (X₀ * P₀⁻¹) i k)
        (fun k ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i k) j) * M *
      (Matrix.of fun i j ↦ Sum.elim (fun k ↦ (X₀ * P₀⁻¹) i k)
        (fun k ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i k) j)ᵀ := by
  set S₀ := X₀ * P₀⁻¹
  have h1 : (M.toBlocks₂₁ * X₀ + M.toBlocks₂₂ * P₀) * P₀⁻¹ = M.toBlocks₂₁ * S₀ + M.toBlocks₂₂ := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hP₀_inv, Matrix.mul_one]
  have h2 : X₀ * (-P₀⁻¹ * -(M.toBlocks₁₁ * X₀ + M.toBlocks₁₂ * P₀) * P₀⁻¹) =
      S₀ * M.toBlocks₁₁ * S₀ + S₀ * M.toBlocks₁₂ := by
    calc X₀ * (-P₀⁻¹ * -(M.toBlocks₁₁ * X₀ + M.toBlocks₁₂ * P₀) * P₀⁻¹)
        = S₀ * (M.toBlocks₁₁ * X₀ * P₀⁻¹ + M.toBlocks₁₂ * (P₀ * P₀⁻¹)) := by
            simp only [S₀, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_assoc, neg_add]
      _ = S₀ * M.toBlocks₁₁ * S₀ + S₀ * M.toBlocks₁₂ := by
            rw [hP₀_inv, Matrix.mul_one]; simp only [S₀, Matrix.mul_add, Matrix.mul_assoc]
  rw [h1, h2]; ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
  have hS_T : ∀ a b : Fin d, S₀ b a = S₀ a b := fun a b ↦ by
    simpa only [Matrix.transpose_apply] using
      congrArg (fun N : Matrix (Fin d) (Fin d) ℝ ↦ N a b) hS_symm.eq
  simp_rw [hS_T _ j]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, mul_assoc]
  rw [show ∑ x : Fin d, (if i = x then (1 : ℝ) else 0) * M (Sum.inr x) (Sum.inr j) =
      M (Sum.inr i) (Sum.inr j) by simp [ite_mul, Finset.sum_ite_eq],
    show ∑ x : Fin d, ∑ y : Fin d,
      (if i = y then (1 : ℝ) else 0) * (M (Sum.inr y) (Sum.inl x) * S₀ x j) =
      ∑ x : Fin d, M (Sum.inr i) (Sum.inl x) * S₀ x j from
      Finset.sum_congr rfl fun _ _ ↦ by simp [ite_mul, Finset.sum_ite_eq] ]; ring

/-- **Symplectic Riccati derivative formula** for the pulled-back Jacobi quotient
`S(t) = X̃(t) P̃(t)⁻¹` along a symplectic fundamental matrix `Φ`. -/
theorem hasDerivAt_symplecticRiccatiQuotient {d : ℕ}
    {Φ : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {Z : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d) ℝ}
    {A_u A_max : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} {t : ℝ}
    (hΦ_symp : Φ t ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (hΦ_deriv : HasDerivAt Φ (-(Matrix.J (Fin d) ℝ) * A_u * Φ t) t)
    (hZ_deriv : HasDerivAt Z (-(Matrix.J (Fin d) ℝ) * A_max * Z t) t)
    (hP_unit : IsUnit (((Φ t)⁻¹ * Z t).submatrix Sum.inr id))
    (hS_symm : ((((Φ t)⁻¹ * Z t).submatrix Sum.inl id) *
        (((Φ t)⁻¹ * Z t).submatrix Sum.inr id)⁻¹).IsSymm) :
    let Xtilde : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦ ((Φ r)⁻¹ * Z r).submatrix Sum.inl id
    let Ptilde : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦ ((Φ r)⁻¹ * Z r).submatrix Sum.inr id
    let S : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦ Xtilde r * (Ptilde r)⁻¹
    let M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := (Φ t)ᵀ * (A_max - A_u) * Φ t
    let B : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ :=
      Matrix.of fun i j ↦ Sum.elim (fun k ↦ S t i k) (fun k ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i k) j
    HasDerivAt S (B * M * Bᵀ) t := by
  dsimp only; set J := Matrix.J (Fin d) ℝ; set M := (Φ t)ᵀ * (A_max - A_u) * Φ t
  have hΦ_unit : IsUnit (Φ t) :=
    (Matrix.isUnit_iff_isUnit_det (Φ t)).mpr (SymplecticGroup.symplectic_det hΦ_symp)
  have hΦ_inv_mul : (Φ t)⁻¹ * Φ t = 1 :=
    Matrix.nonsing_inv_mul (Φ t) ((Matrix.isUnit_iff_isUnit_det (Φ t)).mp hΦ_unit)
  have hΦ_mul_inv : Φ t * (Φ t)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Φ t) ((Matrix.isUnit_iff_isUnit_det (Φ t)).mp hΦ_unit)
  have hsymp_comm : (Φ t)⁻¹ * (-J) = (-J) * (Φ t)ᵀ := by
    calc (Φ t)⁻¹ * (-J) = (Φ t)⁻¹ * (-(Φ t * J * (Φ t)ᵀ)) := by
            rw [SymplecticGroup.mem_iff.mp hΦ_symp]
      _ = (-J) * (Φ t)ᵀ := by simp [Matrix.mul_assoc, ← Matrix.mul_assoc (Φ t)⁻¹ (Φ t), hΦ_inv_mul]
  have hZtilde_deriv : HasDerivAt (fun r ↦ (Φ r)⁻¹ * Z r) ((-J) * M * ((Φ t)⁻¹ * Z t)) t := by
    refine (hasDerivAt_matrix_mul (hasDerivAt_matrix_inv hΦ_deriv hΦ_unit) hZ_deriv).congr_deriv ?_
    have hterm1 : -(Φ t)⁻¹ * (-J * A_u * Φ t) * (Φ t)⁻¹ * Z t = -((Φ t)⁻¹ * (-J) * A_u * Z t) := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Φ t) (Φ t)⁻¹, hΦ_mul_inv, Matrix.one_mul]
    rw [hterm1, show -((Φ t)⁻¹ * (-J) * A_u * Z t) + (Φ t)⁻¹ * (-J * A_max * Z t) =
      (Φ t)⁻¹ * (-J) * (A_max - A_u) * Z t by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel, hsymp_comm]
    calc -J * (Φ t)ᵀ * (A_max - A_u) * Z t
        = -J * (Φ t)ᵀ * (A_max - A_u) * ((Φ t * (Φ t)⁻¹) * Z t) := by
            rw [hΦ_mul_inv, Matrix.one_mul]
      _ = -J * M * ((Φ t)⁻¹ * Z t) := by simp only [M, Matrix.mul_assoc]
  have hX_deriv : HasDerivAt (fun r ↦ ((Φ r)⁻¹ * Z r).submatrix Sum.inl id)
      ((-J * M * ((Φ t)⁻¹ * Z t)).submatrix Sum.inl id) t := hasDerivAt_pi.mpr fun i ↦
    hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hZtilde_deriv (Sum.inl i)) j
  have hP_deriv : HasDerivAt (fun r ↦ ((Φ r)⁻¹ * Z r).submatrix Sum.inr id)
      ((-J * M * ((Φ t)⁻¹ * Z t)).submatrix Sum.inr id) t := hasDerivAt_pi.mpr fun i ↦
    hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hZtilde_deriv (Sum.inr i)) j
  set X₀ := ((Φ t)⁻¹ * Z t).submatrix Sum.inl id; set P₀ := ((Φ t)⁻¹ * Z t).submatrix Sum.inr id
  have hP₀_inv : P₀ * P₀⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P₀ ((Matrix.isUnit_iff_isUnit_det P₀).mp hP_unit)
  refine (hasDerivAt_matrix_mul hX_deriv (hasDerivAt_matrix_inv hP_deriv hP_unit)).congr_deriv ?_
  have htop_eq : (-J * M * ((Φ t)⁻¹ * Z t)).submatrix Sum.inl id =
      M.toBlocks₂₁ * X₀ + M.toBlocks₂₂ * P₀ := by
    ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.neg_apply, J, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, Matrix.one_apply, neg_zero, zero_mul, Finset.sum_const_zero, zero_add,
      neg_neg, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.add_apply,
      X₀, P₀, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply]
  have hbot_eq : (-J * M * ((Φ t)⁻¹ * Z t)).submatrix Sum.inr id =
      -(M.toBlocks₁₁ * X₀ + M.toBlocks₁₂ * P₀) := by
    ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.neg_apply, J, Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
      ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.add_apply, X₀, P₀,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.of_apply, Finset.sum_neg_distrib]
  rw [htop_eq, hbot_eq]; exact symplecticRiccati_block_alg M X₀ P₀ hP₀_inv hS_symm

/-- The Riccati derivative `B * (Φᵀ * Δ * Φ) * Bᵀ` is positive semidefinite whenever `Δ` is. -/
theorem posSemidef_symplecticRiccatiDeriv {d : ℕ}
    (Φ Δ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (B : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ) (hΔ : Δ.PosSemidef) :
    (B * (Φᵀ * Δ * Φ) * Bᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hΔ.conjTranspose_mul_mul_same Φ).mul_mul_conjTranspose_same B
end SymplecticRiccatiMatrix
/-! ### 6. Domain-Authentic `[Nontrivial]` Witnesses -/
section Witnesses

/-- **Positive maximized-Hamiltonian witness** for 1D minimum-time control `x' = u ∈ [-1, 1]`. -/
theorem isMaximizedHamiltonianOn_unitInterval_minTime :
    IsMaximizedHamiltonianOn (E := ℝ) (U := ℝ) (fun _ u ↦ u) (fun _ _ ↦ (1 : ℝ)) (-1)
      (Icc (-1 : ℝ) 1) Set.univ (fun z ↦ |z.2 1| - 1) := by
  intro z _
  have hz_eval : ∀ u : ℝ, z.2 u = u * z.2 1 := fun u ↦ by
    simpa only [smul_eq_mul, mul_one] using z.2.map_smul u (1 : ℝ)
  constructor
  · intro u hu; rw [pseudoHamiltonian_apply, hz_eval u]
    have habs : u * z.2 1 ≤ |z.2 1| := (le_abs_self _).trans <| by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (abs_le.mpr hu) (abs_nonneg _)
    linarith
  · by_cases hpos : 0 ≤ z.2 1
    · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simp [pseudoHamiltonian_apply, abs_of_nonneg hpos]; ring⟩
    · refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
      dsimp only; rw [pseudoHamiltonian_apply, hz_eval (-1), abs_of_neg (not_le.mp hpos)]; ring

/-- **Negative maximized-Hamiltonian witness:** `z ↦ -1` fails for `x' = u ∈ [-1, 1]`. -/
theorem not_isMaximizedHamiltonianOn_unitInterval_suboptimal :
    ¬ IsMaximizedHamiltonianOn (E := ℝ) (U := ℝ) (fun _ u ↦ u) (fun _ _ ↦ (1 : ℝ)) (-1)
      (Icc (-1 : ℝ) 1) Set.univ (fun _ ↦ -1) := fun h ↦ by
  have hle := (h (0, ContinuousLinearMap.id ℝ ℝ) (Set.mem_univ _)).1 1 ⟨by norm_num, le_rfl⟩
  simp [pseudoHamiltonian_apply] at hle; linarith

/-- **Concrete 1D minimum-time calibration optimality witness.** -/
theorem minTime_unitInterval_optimal {T b : ℝ} (hT : 0 ≤ T) {x u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (fun _ v ↦ v) (fun _ _ ↦ (1 : ℝ)) (Icc (-1 : ℝ) 1) 0 b x u)
    (hx0 : x 0 = 0) (hxb : x b = T) : T ≤ b :=
  finalTime_le_of_poincareCartan_calibration_freeTime (p0 := -1) (by norm_num)
    isMaximizedHamiltonianOn_unitInterval_minTime isOpen_univ (S_pot := id)
    (p := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) contDiffOn_id continuousOn_const
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ fderiv_id) (fun _ _ ↦ by simp)
    (IsC1AdmissibleControlTrajOn.isCaratheodoryAdmissibleOn ⟨hT, contDiffOn_id,
      fun _ _ ↦ ⟨by norm_num, le_rfl⟩, fun t _ ↦ hasDerivAt_id t,
      intervalIntegrable_const, intervalIntegrable_const⟩) hadm (fun _ _ ↦ Set.mem_univ _)
    (fun _ _ ↦ Set.mem_univ _) (by simp [hx0]) (by simp [hxb]) (ae_of_all _ fun _ ↦ by simp)

/-- The 1D harmonic oscillator Hamiltonian `H(x, p) = (1/2) * (x² + p(1)²)`. -/
noncomputable def harmonicOscillatorH (z : ℝ × StrongDual ℝ ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z.1 ^ 2 + (z.2 1) ^ 2)

private lemma hamiltonianVectorField_harmonicOscillatorH (z : ℝ × StrongDual ℝ ℝ) :
    (strongDualCotangentSymplecticForm (V := ℝ)).hamiltonianVectorField harmonicOscillatorH z =
      (z.2 1, (-z.1) • ContinuousLinearMap.id ℝ ℝ) := by
  symm; rw [SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  let fstL : (ℝ × StrongDual ℝ ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ)
  let ev1 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have h1 : HasFDerivAt (fun w : ℝ × StrongDual ℝ ℝ ↦ (fstL w) ^ 2) ((2 * z.1) • fstL) z :=
    (fstL.hasFDerivAt.pow 2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [fstL])
  have h2 : HasFDerivAt (fun w : ℝ × StrongDual ℝ ℝ ↦ (ev1 w) ^ 2) ((2 * z.2 1) • ev1) z :=
    (ev1.hasFDerivAt.pow 2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [ev1])
  have hfd : HasFDerivAt harmonicOscillatorH (z.1 • fstL + z.2 1 • ev1) z :=
    ((h1.add h2).const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
      simp only [smul_apply, add_apply, fstL, ev1, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]; ring)
  rw [hfd.fderiv, strongDualCotangentSymplecticForm_apply]
  have hv2 : v.2 (z.2 1) = z.2 1 * v.2 1 := by
    simpa only [smul_eq_mul, mul_one] using v.2.map_smul (z.2 1) (1 : ℝ)
  simp only [add_apply, smul_apply, fstL, ev1, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, hv2]; ring

private lemma fderiv_hamiltonianVectorField_harmonicOscillatorH (z v : ℝ × StrongDual ℝ ℝ) :
    fderiv ℝ ((strongDualCotangentSymplecticForm (V := ℝ)).hamiltonianVectorField
        harmonicOscillatorH) z v = (v.2 1, (-v.1) • ContinuousLinearMap.id ℝ ℝ) := by
  let L : (ℝ × StrongDual ℝ ℝ) →L[ℝ] (ℝ × StrongDual ℝ ℝ) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ))).prod
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (ContinuousLinearMap.id ℝ ℝ)).comp (-(ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ))))
  rw [show (strongDualCotangentSymplecticForm (V := ℝ)).hamiltonianVectorField
      harmonicOscillatorH = L from funext fun w ↦ by
    rw [hamiltonianVectorField_harmonicOscillatorH]; ext <;> simp [L], L.fderiv]; ext <;> simp [L]

/-- **Positive conjugate-time witness:** `t_c = π` is conjugate to `0` along `z ≡ 0`. -/
theorem isConjugateTime_harmonicOscillator_pi :
    IsConjugateTime harmonicOscillatorH (fun _ ↦ (0 : ℝ × StrongDual ℝ ℝ)) 0 Real.pi := by
  refine ⟨fun t ↦ (Real.sin t, Real.cos t • ContinuousLinearMap.id ℝ ℝ), ?_,
    fun h0 ↦ by simpa using congrArg (fun q : ℝ × StrongDual ℝ ℝ ↦ q.2 1) h0,
    by simp [isVerticalAt_iff], by simp [isVerticalAt_iff]⟩
  intro t _; rw [fderiv_hamiltonianVectorField_harmonicOscillatorH]
  simp only [smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, mul_one]
  exact (Real.hasDerivAt_sin t).prodMk
    ((Real.hasDerivAt_cos t).smul_const (ContinuousLinearMap.id ℝ ℝ))

/-- **Negative conjugate-time witness:** no `t ∈ (0, π)` is conjugate to `0` along `z ≡ 0`. -/
theorem not_isConjugateTime_harmonicOscillator_lt_pi {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    ¬ IsConjugateTime harmonicOscillatorH (fun _ ↦ (0 : ℝ × StrongDual ℝ ℝ)) 0 t := by
  rintro ⟨δz, hjac, hne, hv0, hvt⟩
  have hv0' : (δz 0).1 = 0 := hv0; have hvt' : (δz t).1 = 0 := hvt
  set c : ℝ := (δz 0).2 1
  have hc_ne : c ≠ 0 := fun hc0 ↦ hne <| Prod.ext hv0' <| ContinuousLinearMap.ext fun y ↦ by
    have hy : (δz 0).2 y = y * (δz 0).2 1 := by simpa using (δz 0).2.map_smul y (1 : ℝ)
    rw [hy, show (δz 0).2 1 = 0 from hc0, mul_zero]; rfl
  have hdx : ∀ r ∈ Icc 0 t, HasDerivAt (fun τ ↦ (δz τ).1) ((δz r).2 1) r := fun r hr ↦ by
    have hd := hjac r (uIcc_of_le ht0.le ▸ hr)
    rw [fderiv_hamiltonianVectorField_harmonicOscillatorH] at hd; exact hd.fst
  have hdp : ∀ r ∈ Icc 0 t, HasDerivAt (fun τ ↦ (δz τ).2 1) (-(δz r).1) r := fun r hr ↦ by
    have hd := hjac r (uIcc_of_le ht0.le ▸ hr)
    rw [fderiv_hamiltonianVectorField_harmonicOscillatorH] at hd
    have h2 : HasDerivAt (fun τ ↦ (δz τ).2) ((-(δz r).1) • ContinuousLinearMap.id ℝ ℝ) r := hd.snd
    exact (h2.clm_apply (hasDerivAt_const r (1 : ℝ))).congr_deriv (by simp)
  have hconst : ∀ f : ℝ → ℝ, (∀ r ∈ Icc 0 t, HasDerivAt f 0 r) → f t = f 0 := fun f hf ↦ by
    simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun _ ↦ 0) (C := 0) (fun r hr ↦ (hf r hr).hasDerivWithinAt)
      (fun _ _ ↦ by simp) (convex_Icc 0 t) (left_mem_Icc.mpr ht0.le) (right_mem_Icc.mpr ht0.le)
  have hgt : -(δz t).2 1 * Real.sin t = 0 := by
    have heq := hconst (fun r ↦ (δz r).1 * Real.cos r - (δz r).2 1 * Real.sin r) fun r hr ↦
      (((hdx r hr).mul (Real.hasDerivAt_cos r)).sub
        ((hdp r hr).mul (Real.hasDerivAt_sin r))).congr_deriv (by ring)
    simp only [hv0', hvt', zero_mul, Real.sin_zero, mul_zero, sub_self, zero_sub] at heq; linarith
  have hht : (δz t).2 1 * Real.cos t = c := by
    have heq := hconst (fun r ↦ (δz r).1 * Real.sin r + (δz r).2 1 * Real.cos r) fun r hr ↦
      (((hdx r hr).mul (Real.hasDerivAt_sin r)).add
        ((hdp r hr).mul (Real.hasDerivAt_cos r))).congr_deriv (by ring)
    simp only [hv0', hvt', zero_mul, Real.cos_zero, mul_one, zero_add] at heq; exact heq
  have hpt0 : (δz t).2 1 = 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi ht0 htpi; cases mul_eq_zero.mp hgt <;> linarith
  rw [hpt0, zero_mul] at hht; exact hc_ne hht.symm
end Witnesses
end Dynamics
