module

public import PaperLib.Analysis.ODE.Ermakov
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coupled Ray–Reid Ermakov Systems and First Integrals

Real scalar theory of the classical coupled two-dimensional Ray–Reid Ermakov system
`X''(t) + ωsq(t) * X(t) = f(Y(t) / X(t)) / (X(t) ^ 2 * Y(t))`,
`Y''(t) + ωsq(t) * Y(t) = g(X(t) / Y(t)) / (X(t) * Y(t) ^ 2)`,
introduced by V. P. Ermakov (1880) and generalized to coupled nonlinear oscillators by J. R. Ray and
J. L. Reid (1979), together with its conserved Ray–Reid invariant in both antiderivative and
definite-integral forms, its reduction to the classical Ermakov–Pinney equation and Ermakov–Lewis
invariant, explicit non-vacuity witnesses, and sharpness of the antiderivative relation.

All theorems are proved under standard Lean axioms.

## Main declarations

* `ODE.IsRayReidErmakovSolOn`, `ODE.IsRayReidErmakovSol`: local and global solution predicates for
  the coupled Ray–Reid Ermakov ODE system, with monotonicity, simultaneous sign-reflection
  symmetry, component-swap symmetry, and reduction to `ODE.IsErmakovSolOn` and
  `ODE.IsHillLinearSolOn`.
* `ODE.rayReidErmakovInvariant`, `ODE.rayReidErmakovIntegralInvariant`: antiderivative and
  interval-integral forms of the Ray–Reid first integral, together with its
  `TauCeti.scalarWronskian` representation and bridge
  `ODE.ermakovInvariant_eq_two_mul_rayReidErmakovInvariant`.
* `ODE.hasDerivAt_rayReidErmakovInvariant`, `ODE.hasDerivAt_rayReidErmakovInvariant_eq_zero`,
  `ODE.rayReidErmakovInvariant_eq_of_isRayReidErmakovSolOn`,
  `ODE.rayReidErmakovInvariant_eq_of_isRayReidErmakovSolOn_convex`,
  `ODE.rayReidErmakovInvariant_eq_of_isRayReidErmakovSol`: exact derivative identity and interval
  and global conservation laws for the Ray–Reid invariant.
* `ODE.hasDerivAt_rayReidErmakovIntegralInvariant_eq_zero`,
  `ODE.hasDerivAt_rayReidErmakovIntegralInvariant_eq_zero_of_continuous`,
  `ODE.rayReidErmakovIntegralInvariant_eq_of_isRayReidErmakovSolOn`,
  `ODE.rayReidErmakovIntegralInvariant_eq_of_isRayReidErmakovSolOn_convex`,
  `ODE.rayReidErmakovIntegralInvariant_eq_of_isRayReidErmakovSolOn_of_continuous`,
  `ODE.rayReidErmakovIntegralInvariant_eq_of_isRayReidErmakovSol`: conservation laws for the
  integral form via the fundamental theorem of calculus on open domains and on `ℝ`.
* `ODE.isRayReidErmakovSolOn_cos_sin`, `ODE.rayReidErmakovInvariant_cos_sin`,
  `ODE.isRayReidErmakovSolOn_sqrt_sq_add_one_id`,
  `ODE.rayReidErmakovInvariant_sqrt_sq_add_one_id`,
  `ODE.deriv_rayReidErmakovInvariant_sqrt_sq_add_one_id_zero_ne_zero`: harmonic-oscillator and
  Pinney–line witnesses and sharpness of the antiderivative hypothesis `F' = f`.
-/

public section

open Filter Set
open scoped Topology

namespace ODE

open PaperLib.ODE

/-! ### 1. Coupled Ray–Reid Ermakov System -/

/-- A pair of real functions `(X, Y)` solves the coupled **Ray–Reid Ermakov system** with frequency
coefficient `ωsq` and nonlinearities `f, g` on `S ⊆ ℝ` if at every `t ∈ S`, both `X t` and `Y t`
are nonzero, `X`, `Y`, `deriv X`, and `deriv Y` are differentiable at `t`, and
`X''(t) + ωsq(t) * X(t) = f(Y(t) / X(t)) / (X(t) ^ 2 * Y(t))`,
`Y''(t) + ωsq(t) * Y(t) = g(X(t) / Y(t)) / (X(t) * Y(t) ^ 2)`. -/
def IsRayReidErmakovSolOn (ωsq f g X Y : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, X t ≠ 0 ∧ Y t ≠ 0 ∧ DifferentiableAt ℝ X t ∧ DifferentiableAt ℝ Y t ∧
    DifferentiableAt ℝ (deriv X) t ∧ DifferentiableAt ℝ (deriv Y) t ∧
    deriv (deriv X) t + ωsq t * X t = f (Y t / X t) / (X t ^ 2 * Y t) ∧
    deriv (deriv Y) t + ωsq t * Y t = g (X t / Y t) / (X t * Y t ^ 2)

/-- Definitional unfolding of `ODE.IsRayReidErmakovSolOn`. -/
theorem isRayReidErmakovSolOn_def (ωsq f g X Y : ℝ → ℝ) (S : Set ℝ) :
    IsRayReidErmakovSolOn ωsq f g X Y S =
      (∀ t ∈ S, X t ≠ 0 ∧ Y t ≠ 0 ∧ DifferentiableAt ℝ X t ∧ DifferentiableAt ℝ Y t ∧
        DifferentiableAt ℝ (deriv X) t ∧ DifferentiableAt ℝ (deriv Y) t ∧
        deriv (deriv X) t + ωsq t * X t = f (Y t / X t) / (X t ^ 2 * Y t) ∧
        deriv (deriv Y) t + ωsq t * Y t = g (X t / Y t) / (X t * Y t ^ 2)) := by rfl

/-- Pointwise characterization of `ODE.IsRayReidErmakovSolOn`. -/
@[simp, grind =]
theorem isRayReidErmakovSolOn_iff {ωsq f g X Y : ℝ → ℝ} {S : Set ℝ} :
    IsRayReidErmakovSolOn ωsq f g X Y S ↔
      ∀ t ∈ S, X t ≠ 0 ∧ Y t ≠ 0 ∧ DifferentiableAt ℝ X t ∧ DifferentiableAt ℝ Y t ∧
        DifferentiableAt ℝ (deriv X) t ∧ DifferentiableAt ℝ (deriv Y) t ∧
        deriv (deriv X) t + ωsq t * X t = f (Y t / X t) / (X t ^ 2 * Y t) ∧
        deriv (deriv Y) t + ωsq t * Y t = g (X t / Y t) / (X t * Y t ^ 2) := Iff.rfl

/-- Global coupled **Ray–Reid Ermakov system** solution predicate on `ℝ`. -/
def IsRayReidErmakovSol (ωsq f g X Y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, X t ≠ 0 ∧ Y t ≠ 0 ∧ DifferentiableAt ℝ X t ∧ DifferentiableAt ℝ Y t ∧
    DifferentiableAt ℝ (deriv X) t ∧ DifferentiableAt ℝ (deriv Y) t ∧
    deriv (deriv X) t + ωsq t * X t = f (Y t / X t) / (X t ^ 2 * Y t) ∧
    deriv (deriv Y) t + ωsq t * Y t = g (X t / Y t) / (X t * Y t ^ 2)

/-- Definitional unfolding of `ODE.IsRayReidErmakovSol`. -/
theorem isRayReidErmakovSol_def (ωsq f g X Y : ℝ → ℝ) :
    IsRayReidErmakovSol ωsq f g X Y =
      (∀ t : ℝ, X t ≠ 0 ∧ Y t ≠ 0 ∧ DifferentiableAt ℝ X t ∧ DifferentiableAt ℝ Y t ∧
        DifferentiableAt ℝ (deriv X) t ∧ DifferentiableAt ℝ (deriv Y) t ∧
        deriv (deriv X) t + ωsq t * X t = f (Y t / X t) / (X t ^ 2 * Y t) ∧
        deriv (deriv Y) t + ωsq t * Y t = g (X t / Y t) / (X t * Y t ^ 2)) := by rfl

/-- Pointwise characterization of `ODE.IsRayReidErmakovSol`. -/
@[simp, grind =]
theorem isRayReidErmakovSol_iff {ωsq f g X Y : ℝ → ℝ} :
    IsRayReidErmakovSol ωsq f g X Y ↔
      ∀ t : ℝ, X t ≠ 0 ∧ Y t ≠ 0 ∧ DifferentiableAt ℝ X t ∧ DifferentiableAt ℝ Y t ∧
        DifferentiableAt ℝ (deriv X) t ∧ DifferentiableAt ℝ (deriv Y) t ∧
        deriv (deriv X) t + ωsq t * X t = f (Y t / X t) / (X t ^ 2 * Y t) ∧
        deriv (deriv Y) t + ωsq t * Y t = g (X t / Y t) / (X t * Y t ^ 2) := Iff.rfl

/-- Solving the coupled Ray–Reid Ermakov system on `Set.univ` is equivalent to solving it globally
on `ℝ`. -/
theorem isRayReidErmakovSolOn_univ {ωsq f g X Y : ℝ → ℝ} :
    IsRayReidErmakovSolOn ωsq f g X Y Set.univ ↔ IsRayReidErmakovSol ωsq f g X Y := by
  simp [isRayReidErmakovSolOn_iff, isRayReidErmakovSol_iff]

/-- Restriction of a global Ray–Reid Ermakov solution to any subset `S ⊆ ℝ`. -/
theorem IsRayReidErmakovSol.isRayReidErmakovSolOn {ωsq f g X Y : ℝ → ℝ}
    (h : IsRayReidErmakovSol ωsq f g X Y) (S : Set ℝ) :
    IsRayReidErmakovSolOn ωsq f g X Y S := fun t _ ↦ h t

/-- Subset monotonicity of `ODE.IsRayReidErmakovSolOn`. -/
theorem IsRayReidErmakovSolOn.mono {ωsq f g X Y : ℝ → ℝ} {S T : Set ℝ}
    (h : IsRayReidErmakovSolOn ωsq f g X Y T) (hST : S ⊆ T) :
    IsRayReidErmakovSolOn ωsq f g X Y S := fun t ht ↦ h t (hST ht)

/-- Simultaneous sign-reflection invariance of `ODE.IsRayReidErmakovSolOn`: `(-X, -Y)` solves the
same Ray–Reid Ermakov system on `S`. -/
theorem IsRayReidErmakovSolOn.neg {ωsq f g X Y : ℝ → ℝ} {S : Set ℝ}
    (h : IsRayReidErmakovSolOn ωsq f g X Y S) :
    IsRayReidErmakovSolOn ωsq f g (-X) (-Y) S := by
  intro t ht
  obtain ⟨hX, hY, hdX, hdY, hdX', hdY', hodeX, hodeY⟩ := h t ht
  have hnegX : deriv (-X) = -deriv X := funext fun _ ↦ deriv.neg
  have hnegY : deriv (-Y) = -deriv Y := funext fun _ ↦ deriv.neg
  refine ⟨neg_ne_zero.mpr hX, neg_ne_zero.mpr hY, hdX.neg, hdY.neg,
    hnegX ▸ hdX'.neg, hnegY ▸ hdY'.neg, ?_, ?_⟩
  · rw [hnegX, deriv.neg, Pi.neg_apply, Pi.neg_apply, neg_div_neg_eq, neg_sq,
      mul_neg (X t ^ 2), div_neg]
    linarith
  · rw [hnegY, deriv.neg, Pi.neg_apply, Pi.neg_apply, neg_div_neg_eq, neg_sq,
      neg_mul (X t), div_neg]
    linarith

/-- Global simultaneous sign-reflection invariance of `ODE.IsRayReidErmakovSol`. -/
theorem IsRayReidErmakovSol.neg {ωsq f g X Y : ℝ → ℝ} (h : IsRayReidErmakovSol ωsq f g X Y) :
    IsRayReidErmakovSol ωsq f g (-X) (-Y) :=
  isRayReidErmakovSolOn_univ.mp (h.isRayReidErmakovSolOn Set.univ).neg

/-- Component-swap symmetry of `ODE.IsRayReidErmakovSolOn`: `(Y, X)` solves with swapped
nonlinearities `(g, f)`. -/
theorem IsRayReidErmakovSolOn.swap {ωsq f g X Y : ℝ → ℝ} {S : Set ℝ}
    (h : IsRayReidErmakovSolOn ωsq f g X Y S) :
    IsRayReidErmakovSolOn ωsq g f Y X S := by
  intro t ht
  obtain ⟨hX, hY, hdX, hdY, hdX', hdY', hodeX, hodeY⟩ := h t ht
  refine ⟨hY, hX, hdY, hdX, hdY', hdX', ?_, ?_⟩
  · simpa only [mul_comm (X t) (Y t ^ 2)] using hodeY
  · simpa only [mul_comm (Y t) (X t ^ 2)] using hodeX

/-- Global component-swap symmetry of `ODE.IsRayReidErmakovSol`. -/
theorem IsRayReidErmakovSol.swap {ωsq f g X Y : ℝ → ℝ} (h : IsRayReidErmakovSol ωsq f g X Y) :
    IsRayReidErmakovSol ωsq g f Y X :=
  isRayReidErmakovSolOn_univ.mp (h.isRayReidErmakovSolOn Set.univ).swap

/-- **Bridge to the classical Ermakov–Pinney equation**: when `f(s) = k * s`, the first component
`X` of a Ray–Reid Ermakov solution solves `ODE.IsErmakovSolOn ωsq k X S`. -/
theorem isErmakovSolOn_of_isRayReidErmakovSolOn {ωsq g X Y : ℝ → ℝ} {k : ℝ} {S : Set ℝ}
    (h : IsRayReidErmakovSolOn ωsq (fun s ↦ k * s) g X Y S) :
    IsErmakovSolOn ωsq k X S := by
  rw [isErmakovSolOn_iff_div_pow_three]
  intro t ht
  obtain ⟨hX, hY, hdX, _, hdX', _, hodeX, _⟩ := h t ht
  refine ⟨hX, hdX, hdX', ?_⟩
  rw [hodeX]
  field_simp [hX, hY]

/-- When `g = 0`, the second component `Y` of a Ray–Reid Ermakov solution solves the homogeneous
Hill linear equation `ODE.IsHillLinearSolOn ωsq Y S`. -/
theorem isHillLinearSolOn_of_isRayReidErmakovSolOn {ωsq f X Y : ℝ → ℝ} {S : Set ℝ}
    (h : IsRayReidErmakovSolOn ωsq f 0 X Y S) :
    IsHillLinearSolOn ωsq Y S := by
  intro t ht
  obtain ⟨_, _, _, hdY, _, hdY', _, hodeY⟩ := h t ht
  refine ⟨hdY, hdY', ?_⟩
  simpa only [Pi.zero_apply, zero_div] using hodeY

/-! ### 2. Ray–Reid Invariant in Antiderivative and Integral Forms -/

/-- The **Ray–Reid Ermakov invariant** with antiderivative potentials `F, G`:
`I(t) = (1 / 2) * (X t * Y' t - Y t * X' t) ^ 2 + F (Y t / X t) + G (X t / Y t)`. -/
noncomputable def rayReidErmakovInvariant (F G X X' Y Y' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (X t * Y' t - Y t * X' t) ^ 2 + F (Y t / X t) + G (X t / Y t)

/-- Function-level unfolding of `ODE.rayReidErmakovInvariant`. -/
theorem rayReidErmakovInvariant_def (F G X X' Y Y' : ℝ → ℝ) :
    rayReidErmakovInvariant F G X X' Y Y' =
      fun t ↦ (1 / 2 : ℝ) * (X t * Y' t - Y t * X' t) ^ 2 + F (Y t / X t) + G (X t / Y t) := by
  rfl

/-- Pointwise evaluation of `ODE.rayReidErmakovInvariant`. -/
@[simp, grind =]
theorem rayReidErmakovInvariant_apply (F G X X' Y Y' : ℝ → ℝ) (t : ℝ) :
    rayReidErmakovInvariant F G X X' Y Y' t =
      (1 / 2 : ℝ) * (X t * Y' t - Y t * X' t) ^ 2 + F (Y t / X t) + G (X t / Y t) := by rfl

/-- Expression of `ODE.rayReidErmakovInvariant` in terms of `TauCeti.scalarWronskian`. -/
theorem rayReidErmakovInvariant_eq_scalarWronskian_sq_add (F G X X' Y Y' : ℝ → ℝ) (t : ℝ) :
    rayReidErmakovInvariant F G X X' Y Y' t =
      (1 / 2 : ℝ) * (TauCeti.scalarWronskian X X' Y Y' t) ^ 2 +
        F (Y t / X t) + G (X t / Y t) := by
  rw [rayReidErmakovInvariant_apply, TauCeti.scalarWronskian_apply]
  ring

/-- Integral form of the **Ray–Reid Ermakov invariant** with lower limits `a, b : ℝ`:
`(1 / 2) * (X t * Y' t - Y t * X' t) ^ 2 + (∫ s in a..(Y t / X t), f s) +
(∫ s in b..(X t / Y t), g s)`. -/
noncomputable def rayReidErmakovIntegralInvariant (f g X X' Y Y' : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (X t * Y' t - Y t * X' t) ^ 2 +
    (∫ s in a..(Y t / X t), f s) + (∫ s in b..(X t / Y t), g s)

/-- Function-level unfolding of `ODE.rayReidErmakovIntegralInvariant`. -/
theorem rayReidErmakovIntegralInvariant_def (f g X X' Y Y' : ℝ → ℝ) (a b : ℝ) :
    rayReidErmakovIntegralInvariant f g X X' Y Y' a b =
      fun t ↦ (1 / 2 : ℝ) * (X t * Y' t - Y t * X' t) ^ 2 +
        (∫ s in a..(Y t / X t), f s) + (∫ s in b..(X t / Y t), g s) := by rfl

/-- Pointwise evaluation of `ODE.rayReidErmakovIntegralInvariant`. -/
@[simp, grind =]
theorem rayReidErmakovIntegralInvariant_apply (f g X X' Y Y' : ℝ → ℝ) (a b t : ℝ) :
    rayReidErmakovIntegralInvariant f g X X' Y Y' a b t =
      (1 / 2 : ℝ) * (X t * Y' t - Y t * X' t) ^ 2 +
        (∫ s in a..(Y t / X t), f s) + (∫ s in b..(X t / Y t), g s) := by rfl

/-- Identification of `ODE.rayReidErmakovIntegralInvariant` as a special case of
`ODE.rayReidErmakovInvariant` with definite-integral potentials. -/
theorem rayReidErmakovIntegralInvariant_eq_rayReidErmakovInvariant
    (f g X X' Y Y' : ℝ → ℝ) (a b t : ℝ) :
    rayReidErmakovIntegralInvariant f g X X' Y Y' a b t =
      rayReidErmakovInvariant (fun u ↦ ∫ s in a..u, f s) (fun u ↦ ∫ s in b..u, g s)
        X X' Y Y' t := by rfl

/-- **Bridge to the Ermakov–Lewis invariant**: `ODE.ermakovInvariant k Y Y' X X'` equals twice the
Ray–Reid invariant with `F(s) = k * s ^ 2 / 2` and `G = 0`. -/
theorem ermakovInvariant_eq_two_mul_rayReidErmakovInvariant
    (k : ℝ) (X X' Y Y' : ℝ → ℝ) (t : ℝ) :
    ermakovInvariant k Y Y' X X' t =
      2 * rayReidErmakovInvariant (fun s ↦ k * s ^ 2 / 2) 0 X X' Y Y' t := by
  rw [ermakovInvariant_apply, rayReidErmakovInvariant_apply, Pi.zero_apply]
  ring

/-! ### 3. Conservation Theorems -/

private lemma eq_of_hasDerivAt_zero_Icc {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hφ : ∀ w ∈ Icc a b, HasDerivAt φ 0 w) : φ a = φ b := by
  have hcont : ContinuousOn φ (Icc a b) := fun w hw ↦ (hφ w hw).continuousAt.continuousWithinAt
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hab hcont
    fun w hw ↦ hφ w (Ioo_subset_Icc_self hw)
  have hsub : φ b - φ a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')
  linarith

private lemma eq_of_hasDerivAt_zero_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {φ : ℝ → ℝ} (hφ : ∀ w ∈ J, HasDerivAt φ 0 w) {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    φ t = φ t₀ := by
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact eq_of_hasDerivAt_zero_Icc hlt fun w hw ↦ hφ w (hJ.out ht ht₀ hw)
  · rfl
  · exact (eq_of_hasDerivAt_zero_Icc hgt fun w hw ↦ hφ w (hJ.out ht₀ ht hw)).symm

/-- **Exact pointwise derivative of the Ray–Reid functional** along a solution of the coupled
Ray–Reid Ermakov system, isolating the antiderivative mismatches `dF - f(Y t / X t)` and
`dG - g(X t / Y t)`. -/
theorem hasDerivAt_rayReidErmakovInvariant {ωsq f g F G X Y : ℝ → ℝ} {S : Set ℝ} {t dF dG : ℝ}
    (hsol : IsRayReidErmakovSolOn ωsq f g X Y S) (ht : t ∈ S)
    (hF : HasDerivAt F dF (Y t / X t)) (hG : HasDerivAt G dG (X t / Y t)) :
    HasDerivAt (rayReidErmakovInvariant F G X (deriv X) Y (deriv Y))
      ((X t * deriv Y t - Y t * deriv X t) *
        ((dF - f (Y t / X t)) / X t ^ 2 - (dG - g (X t / Y t)) / Y t ^ 2)) t := by
  obtain ⟨hX, hY, hdX, hdY, hdX', hdY', hodeX, hodeY⟩ := hsol t ht
  have hX'' : deriv (deriv X) t = -ωsq t * X t + f (Y t / X t) / (X t ^ 2 * Y t) := by linarith
  have hY'' : deriv (deriv Y) t = -ωsq t * Y t + g (X t / Y t) / (X t * Y t ^ 2) := by linarith
  have hW : HasDerivAt (fun s ↦ X s * deriv Y s - Y s * deriv X s)
      (g (X t / Y t) / Y t ^ 2 - f (Y t / X t) / X t ^ 2) t := by
    refine ((hdX.hasDerivAt.mul hdY'.hasDerivAt).sub
      (hdY.hasDerivAt.mul hdX'.hasDerivAt)).congr_deriv ?_
    rw [hX'', hY'']
    field_simp [hX, hY]
    ring
  have hWsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (X s * deriv Y s - Y s * deriv X s) ^ 2)
      ((X t * deriv Y t - Y t * deriv X t) *
        (g (X t / Y t) / Y t ^ 2 - f (Y t / X t) / X t ^ 2)) t := by
    refine ((hW.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    ring
  have hYX : HasDerivAt (fun s ↦ Y s / X s) ((X t * deriv Y t - Y t * deriv X t) / X t ^ 2) t := by
    refine (hdY.hasDerivAt.div hdX.hasDerivAt hX).congr_deriv ?_
    ring
  have hXY : HasDerivAt (fun s ↦ X s / Y s) (-(X t * deriv Y t - Y t * deriv X t) / Y t ^ 2) t := by
    refine (hdX.hasDerivAt.div hdY.hasDerivAt hY).congr_deriv ?_
    ring
  have hFcomp : HasDerivAt (fun s ↦ F (Y s / X s))
      (dF * ((X t * deriv Y t - Y t * deriv X t) / X t ^ 2)) t := hF.comp t hYX
  have hGcomp : HasDerivAt (fun s ↦ G (X s / Y s))
      (dG * (-(X t * deriv Y t - Y t * deriv X t) / Y t ^ 2)) t := hG.comp t hXY
  rw [rayReidErmakovInvariant_def]
  refine ((hWsq.add hFcomp).add hGcomp).congr_deriv ?_
  ring

/-- **Pointwise Ray–Reid conservation law**: the Ray–Reid invariant has zero derivative at `t ∈ S`
when `F'(Y t / X t) = f(Y t / X t)` and `G'(X t / Y t) = g(X t / Y t)`. -/
theorem hasDerivAt_rayReidErmakovInvariant_eq_zero {ωsq f g F G X Y : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hsol : IsRayReidErmakovSolOn ωsq f g X Y S) (ht : t ∈ S)
    (hF : HasDerivAt F (f (Y t / X t)) (Y t / X t))
    (hG : HasDerivAt G (g (X t / Y t)) (X t / Y t)) :
    HasDerivAt (rayReidErmakovInvariant F G X (deriv X) Y (deriv Y)) 0 t := by
  simpa only [sub_self, zero_div, mul_zero] using
    hasDerivAt_rayReidErmakovInvariant hsol ht hF hG

/-- **Ray–Reid invariant constancy on order-connected subsets** `J ⊆ ℝ`. -/
theorem rayReidErmakovInvariant_eq_of_isRayReidErmakovSolOn {J : Set ℝ} (hJ : J.OrdConnected)
    {ωsq f g F G X Y : ℝ → ℝ} (hsol : IsRayReidErmakovSolOn ωsq f g X Y J)
    (hF : ∀ t ∈ J, HasDerivAt F (f (Y t / X t)) (Y t / X t))
    (hG : ∀ t ∈ J, HasDerivAt G (g (X t / Y t)) (X t / Y t))
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    rayReidErmakovInvariant F G X (deriv X) Y (deriv Y) t =
      rayReidErmakovInvariant F G X (deriv X) Y (deriv Y) t₀ :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun w hw ↦ hasDerivAt_rayReidErmakovInvariant_eq_zero hsol hw (hF w hw) (hG w hw)) ht ht₀

/-- **Ray–Reid invariant constancy on convex subsets** `J ⊆ ℝ`. -/
theorem rayReidErmakovInvariant_eq_of_isRayReidErmakovSolOn_convex {J : Set ℝ} (hJ : Convex ℝ J)
    {ωsq f g F G X Y : ℝ → ℝ} (hsol : IsRayReidErmakovSolOn ωsq f g X Y J)
    (hF : ∀ t ∈ J, HasDerivAt F (f (Y t / X t)) (Y t / X t))
    (hG : ∀ t ∈ J, HasDerivAt G (g (X t / Y t)) (X t / Y t))
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    rayReidErmakovInvariant F G X (deriv X) Y (deriv Y) t =
      rayReidErmakovInvariant F G X (deriv X) Y (deriv Y) t₀ :=
  rayReidErmakovInvariant_eq_of_isRayReidErmakovSolOn hJ.ordConnected hsol hF hG ht ht₀

/-- **Global Ray–Reid invariant constancy** on `ℝ`. -/
theorem rayReidErmakovInvariant_eq_of_isRayReidErmakovSol {ωsq f g F G X Y : ℝ → ℝ}
    (hsol : IsRayReidErmakovSol ωsq f g X Y)
    (hF : ∀ t : ℝ, HasDerivAt F (f (Y t / X t)) (Y t / X t))
    (hG : ∀ t : ℝ, HasDerivAt G (g (X t / Y t)) (X t / Y t)) (t t₀ : ℝ) :
    rayReidErmakovInvariant F G X (deriv X) Y (deriv Y) t =
      rayReidErmakovInvariant F G X (deriv X) Y (deriv Y) t₀ :=
  rayReidErmakovInvariant_eq_of_isRayReidErmakovSolOn ordConnected_univ
    (hsol.isRayReidErmakovSolOn Set.univ) (fun w _ ↦ hF w) (fun w _ ↦ hG w)
    (mem_univ t) (mem_univ t₀)

private lemma hasDerivAt_intervalIntegral_of_continuousOn {φ : ℝ → ℝ} {U : Set ℝ} {a u : ℝ}
    (hU : IsOpen U) (hφ : ContinuousOn φ U) (hsub : uIcc a u ⊆ U) :
    HasDerivAt (fun x ↦ ∫ s in a..x, φ s) (φ u) u := by
  have hu : u ∈ U := hsub right_mem_uIcc
  exact intervalIntegral.integral_hasDerivAt_right
    (hφ.mono hsub).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter hU hφ u hu)
    (hφ.continuousAt (hU.mem_nhds hu))

/-- **Pointwise conservation law for the integral Ray–Reid invariant** on open domains `U, V ⊆ ℝ`
where `f` and `g` are continuous. -/
theorem hasDerivAt_rayReidErmakovIntegralInvariant_eq_zero {ωsq f g X Y : ℝ → ℝ}
    {S U V : Set ℝ} {a b t : ℝ}
    (hsol : IsRayReidErmakovSolOn ωsq f g X Y S) (ht : t ∈ S)
    (hU : IsOpen U) (hf : ContinuousOn f U) (hUa : uIcc a (Y t / X t) ⊆ U)
    (hV : IsOpen V) (hg : ContinuousOn g V) (hVb : uIcc b (X t / Y t) ⊆ V) :
    HasDerivAt (rayReidErmakovIntegralInvariant f g X (deriv X) Y (deriv Y) a b) 0 t := by
  have heq : rayReidErmakovIntegralInvariant f g X (deriv X) Y (deriv Y) a b =
      rayReidErmakovInvariant (fun u ↦ ∫ s in a..u, f s) (fun u ↦ ∫ s in b..u, g s)
        X (deriv X) Y (deriv Y) := rfl
  rw [heq]
  exact hasDerivAt_rayReidErmakovInvariant_eq_zero hsol ht
    (hasDerivAt_intervalIntegral_of_continuousOn hU hf hUa)
    (hasDerivAt_intervalIntegral_of_continuousOn hV hg hVb)

/-- **Pointwise conservation law for the integral Ray–Reid invariant** when `f` and `g` are
globally continuous on `ℝ`. -/
theorem hasDerivAt_rayReidErmakovIntegralInvariant_eq_zero_of_continuous {ωsq f g X Y : ℝ → ℝ}
    {S : Set ℝ} {a b t : ℝ} (hsol : IsRayReidErmakovSolOn ωsq f g X Y S) (ht : t ∈ S)
    (hf : Continuous f) (hg : Continuous g) :
    HasDerivAt (rayReidErmakovIntegralInvariant f g X (deriv X) Y (deriv Y) a b) 0 t :=
  hasDerivAt_rayReidErmakovIntegralInvariant_eq_zero hsol ht
    isOpen_univ hf.continuousOn (subset_univ _) isOpen_univ hg.continuousOn (subset_univ _)

/-- **Integral Ray–Reid invariant constancy on order-connected subsets** `J ⊆ ℝ` with open
continuity domains `U, V` for `f, g`. -/
theorem rayReidErmakovIntegralInvariant_eq_of_isRayReidErmakovSolOn {J U V : Set ℝ}
    (hJ : J.OrdConnected) {ωsq f g X Y : ℝ → ℝ} {a b : ℝ}
    (hsol : IsRayReidErmakovSolOn ωsq f g X Y J)
    (hU : IsOpen U) (hf : ContinuousOn f U) (hUa : ∀ t ∈ J, uIcc a (Y t / X t) ⊆ U)
    (hV : IsOpen V) (hg : ContinuousOn g V) (hVb : ∀ t ∈ J, uIcc b (X t / Y t) ⊆ V)
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    rayReidErmakovIntegralInvariant f g X (deriv X) Y (deriv Y) a b t =
      rayReidErmakovIntegralInvariant f g X (deriv X) Y (deriv Y) a b t₀ :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun w hw ↦ hasDerivAt_rayReidErmakovIntegralInvariant_eq_zero hsol hw
      hU hf (hUa w hw) hV hg (hVb w hw)) ht ht₀

/-- **Integral Ray–Reid invariant constancy on convex subsets** `J ⊆ ℝ` with open continuity
domains `U, V` for `f, g`. -/
theorem rayReidErmakovIntegralInvariant_eq_of_isRayReidErmakovSolOn_convex {J U V : Set ℝ}
    (hJ : Convex ℝ J) {ωsq f g X Y : ℝ → ℝ} {a b : ℝ}
    (hsol : IsRayReidErmakovSolOn ωsq f g X Y J)
    (hU : IsOpen U) (hf : ContinuousOn f U) (hUa : ∀ t ∈ J, uIcc a (Y t / X t) ⊆ U)
    (hV : IsOpen V) (hg : ContinuousOn g V) (hVb : ∀ t ∈ J, uIcc b (X t / Y t) ⊆ V)
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    rayReidErmakovIntegralInvariant f g X (deriv X) Y (deriv Y) a b t =
      rayReidErmakovIntegralInvariant f g X (deriv X) Y (deriv Y) a b t₀ :=
  rayReidErmakovIntegralInvariant_eq_of_isRayReidErmakovSolOn hJ.ordConnected hsol
    hU hf hUa hV hg hVb ht ht₀

/-- **Integral Ray–Reid invariant constancy on order-connected subsets** `J ⊆ ℝ` for globally
continuous `f` and `g`. -/
theorem rayReidErmakovIntegralInvariant_eq_of_isRayReidErmakovSolOn_of_continuous {J : Set ℝ}
    (hJ : J.OrdConnected) {ωsq f g X Y : ℝ → ℝ} {a b : ℝ}
    (hsol : IsRayReidErmakovSolOn ωsq f g X Y J) (hf : Continuous f) (hg : Continuous g)
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    rayReidErmakovIntegralInvariant f g X (deriv X) Y (deriv Y) a b t =
      rayReidErmakovIntegralInvariant f g X (deriv X) Y (deriv Y) a b t₀ :=
  rayReidErmakovIntegralInvariant_eq_of_isRayReidErmakovSolOn hJ hsol
    isOpen_univ hf.continuousOn (fun _ _ ↦ subset_univ _)
    isOpen_univ hg.continuousOn (fun _ _ ↦ subset_univ _) ht ht₀

/-- **Global integral Ray–Reid invariant constancy** on `ℝ` for globally continuous `f` and `g`. -/
theorem rayReidErmakovIntegralInvariant_eq_of_isRayReidErmakovSol {ωsq f g X Y : ℝ → ℝ} {a b : ℝ}
    (hsol : IsRayReidErmakovSol ωsq f g X Y) (hf : Continuous f) (hg : Continuous g) (t t₀ : ℝ) :
    rayReidErmakovIntegralInvariant f g X (deriv X) Y (deriv Y) a b t =
      rayReidErmakovIntegralInvariant f g X (deriv X) Y (deriv Y) a b t₀ :=
  rayReidErmakovIntegralInvariant_eq_of_isRayReidErmakovSolOn_of_continuous ordConnected_univ
    (hsol.isRayReidErmakovSolOn Set.univ) hf hg (mem_univ t) (mem_univ t₀)

/-! ### 4. Non-Vacuity Witnesses and Sharpness of the Antiderivative Relation -/

/-- **Non-vacuity witness 1 (harmonic oscillator)**: `(Real.cos, Real.sin)` solves the coupled
Ray–Reid Ermakov system with `ωsq = 1` and `f = g = 0` on `(0, π / 2)`. -/
theorem isRayReidErmakovSolOn_cos_sin :
    IsRayReidErmakovSolOn (fun _ ↦ 1) 0 0 Real.cos Real.sin (Ioo 0 (Real.pi / 2)) := by
  intro t ht
  have hcos : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).ne'
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1
    (by linarith [ht.2, Real.pi_pos])).ne'
  have hdcos : deriv Real.cos = fun s ↦ -Real.sin s := funext fun s ↦ (Real.hasDerivAt_cos s).deriv
  have hdsin : deriv Real.sin = Real.cos := funext fun s ↦ (Real.hasDerivAt_sin s).deriv
  refine ⟨hcos, hsin, Real.differentiableAt_cos, Real.differentiableAt_sin,
    hdcos ▸ Real.differentiableAt_sin.neg, hdsin ▸ Real.differentiableAt_cos, ?_, ?_⟩
  · rw [hdcos, show deriv (fun s ↦ -Real.sin s) t = -Real.cos t from
      (Real.hasDerivAt_sin t).neg.deriv]
    simp only [Pi.zero_apply, zero_div]
    ring
  · rw [hdsin, (Real.hasDerivAt_cos t).deriv]
    simp only [Pi.zero_apply, zero_div]
    ring

/-- On the harmonic-oscillator pair `(Real.cos, Real.sin)`, the zero-potential Ray–Reid invariant
takes the constant value `1 / 2`. -/
theorem rayReidErmakovInvariant_cos_sin (t : ℝ) :
    rayReidErmakovInvariant 0 0 Real.cos (deriv Real.cos) Real.sin (deriv Real.sin) t = 1 / 2 := by
  rw [rayReidErmakovInvariant_apply, (Real.hasDerivAt_cos t).deriv, (Real.hasDerivAt_sin t).deriv,
    Pi.zero_apply, Pi.zero_apply]
  have htrig : Real.cos t * Real.cos t - Real.sin t * -Real.sin t = 1 := by
    linarith [Real.cos_sq_add_sin_sq t]
  rw [htrig]
  ring

private lemma hasDerivAt_sqrt_sq_add_one (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) (t / Real.sqrt (t ^ 2 + 1)) t := by
  have hpos : (0 : ℝ) < t ^ 2 + 1 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
    simpa only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
      (hasDerivAt_pow 2 t).add_const (1 : ℝ)
  refine (hsq.sqrt hpos.ne').congr_deriv ?_
  have hne : Real.sqrt (t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]

private lemma hasDerivAt_deriv_sqrt_sq_add_one (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)))
      (1 / Real.sqrt (t ^ 2 + 1) ^ 3) t := by
  have hderiv : deriv (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) =
      fun s ↦ s / Real.sqrt (s ^ 2 + 1) := funext fun s ↦ (hasDerivAt_sqrt_sq_add_one s).deriv
  rw [hderiv]
  have hpos : (0 : ℝ) < t ^ 2 + 1 := by positivity
  have hne : Real.sqrt (t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ((hasDerivAt_id' t).div (hasDerivAt_sqrt_sq_add_one t) hne).congr_deriv ?_
  have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt hpos.le
  field_simp [hne]
  linarith [hsq]

/-- **Non-vacuity witness 2 (Pinney–line pair)**: `(t ↦ √(t ^ 2 + 1), id)` solves the coupled
Ray–Reid Ermakov system with `ωsq = 0`, `f(s) = s`, and `g = 0` on `(0, ∞)`. -/
theorem isRayReidErmakovSolOn_sqrt_sq_add_one_id :
    IsRayReidErmakovSolOn (fun _ ↦ 0) (fun s ↦ s) 0
      (fun t ↦ Real.sqrt (t ^ 2 + 1)) (fun t ↦ t) (Ioi 0) := by
  intro t ht
  have htne : t ≠ 0 := ne_of_gt ht
  have hpos : (0 : ℝ) < t ^ 2 + 1 := by positivity
  have hXne : Real.sqrt (t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd_id : deriv (fun s : ℝ ↦ s) = fun _ ↦ 1 := funext fun s ↦ (hasDerivAt_id' s).deriv
  refine ⟨hXne, htne, (hasDerivAt_sqrt_sq_add_one t).differentiableAt, differentiableAt_id,
    (hasDerivAt_deriv_sqrt_sq_add_one t).differentiableAt,
    hd_id ▸ differentiableAt_const (1 : ℝ), ?_, ?_⟩
  · rw [(hasDerivAt_deriv_sqrt_sq_add_one t).deriv]
    field_simp [hXne, htne]
    ring
  · rw [hd_id, deriv_const]
    simp only [Pi.zero_apply, zero_div, zero_mul, add_zero]

/-- On the Pinney–line pair `(t ↦ √(t ^ 2 + 1), id)`, the Ray–Reid invariant with antiderivative
`F(s) = s ^ 2 / 2` and `G = 0` takes the constant value `1 / 2`. -/
theorem rayReidErmakovInvariant_sqrt_sq_add_one_id (t : ℝ) :
    rayReidErmakovInvariant (fun s ↦ s ^ 2 / 2) 0
      (fun s ↦ Real.sqrt (s ^ 2 + 1)) (deriv (fun s ↦ Real.sqrt (s ^ 2 + 1)))
      (fun s ↦ s) (deriv (fun s ↦ s)) t = 1 / 2 := by
  have hpos : (0 : ℝ) < t ^ 2 + 1 := by positivity
  have hne : Real.sqrt (t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt hpos.le
  rw [rayReidErmakovInvariant_apply, (hasDerivAt_sqrt_sq_add_one t).deriv,
    (hasDerivAt_id' t).deriv, Pi.zero_apply]
  field_simp [hne]
  nlinarith [hsq]

/-- **Sharpness witness for the antiderivative hypothesis `F' = f`**: along the Pinney–line
Ray–Reid Ermakov solution `(t ↦ √(t ^ 2 + 1), id)` with `f(s) = s` and `g = 0`, replacing the
antiderivative `F(s) = s ^ 2 / 2` by `F = 0` (`F' = 0 ≠ f`) breaks conservation at every `t > 0`,
with nonzero derivative `-t / (t ^ 2 + 1) ^ 2`. -/
theorem deriv_rayReidErmakovInvariant_sqrt_sq_add_one_id_zero_ne_zero {t : ℝ} (ht : 0 < t) :
    deriv (rayReidErmakovInvariant 0 0
      (fun s ↦ Real.sqrt (s ^ 2 + 1)) (deriv (fun s ↦ Real.sqrt (s ^ 2 + 1)))
      (fun s ↦ s) (deriv (fun s ↦ s))) t ≠ 0 := by
  have hd0 : ∀ u : ℝ, HasDerivAt (0 : ℝ → ℝ) 0 u := fun u ↦ hasDerivAt_const u (0 : ℝ)
  have hd := hasDerivAt_rayReidErmakovInvariant isRayReidErmakovSolOn_sqrt_sq_add_one_id ht
    (hd0 (t / Real.sqrt (t ^ 2 + 1))) (hd0 (Real.sqrt (t ^ 2 + 1) / t))
  rw [hd.deriv, (hasDerivAt_sqrt_sq_add_one t).deriv, (hasDerivAt_id' t).deriv, Pi.zero_apply]
  have hpos : (0 : ℝ) < t ^ 2 + 1 := by positivity
  have hne : Real.sqrt (t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt hpos.le
  have hval : (Real.sqrt (t ^ 2 + 1) * 1 - t * (t / Real.sqrt (t ^ 2 + 1))) *
      ((0 - t / Real.sqrt (t ^ 2 + 1)) / Real.sqrt (t ^ 2 + 1) ^ 2 -
        (0 - 0) / t ^ 2) = -t / (t ^ 2 + 1) ^ 2 := by
    field_simp [hne, hpos.ne']
    rw [show Real.sqrt (t ^ 2 + 1) ^ 4 = (Real.sqrt (t ^ 2 + 1) ^ 2) ^ 2 by ring, hsq]
    ring
  rw [hval]
  exact div_ne_zero (neg_ne_zero.mpr ht.ne') (pow_ne_zero 2 hpos.ne')

end ODE
