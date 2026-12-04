module

public import PaperLib.Analysis.Calculus.VectorCalculus
public import PaperLib.Analysis.PDE.PeriodicCube

import PaperLib.Analysis.PDE.PeriodicCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Dimensional Periodic Incompressible Ideal Magnetohydrodynamics

This module develops the classical differential, transport, and conservation-law structure of
three-dimensional periodic incompressible ideal magnetohydrodynamics (MHD) on
`Vec3 = EuclideanSpace ℝ (Fin 3)` over periodicity cubes `PDE.periodicCube 3 L`:

- Spacetime time derivatives `timeDeriv` and `iterTimeDeriv`, Banach-valued spatial directional
  convection `dirDerivSpace3D`, spacetime transport operators `transportDeriv`, Elsässer fields
  `elsasserPlus` and `elsasserMinus` ($z^\pm = v \pm B$), and Alfvén transport operators
  `alfvenPlus` and `alfvenMinus` ($\mathcal{A}^\pm = \partial_t + z^\pm \cdot \nabla$).
- Classical Faraday--Ohm magnetic induction `IsFaradayOhm` and classical periodic ideal MHD
  `IsClassicalIdealMHD`.
- Alfvén transport operator commutation: for $C^1$ divergence-free solutions $(v, B)$ of the
  Faraday--Ohm system, $\partial_t B + [v, B] = 0$ and $\mathcal{A}^+ \mathcal{A}^- f =
  \mathcal{A}^- \mathcal{A}^+ f$ for every $C^2$ Banach-valued spacetime field $f$.
- Periodic integration by parts for `div3D`, `curl3D`, `grad3D`, and `matDiv3D`, quadratic ideal
  invariants (`kineticEnergy`, `magneticEnergy`, `totalEnergy`, `crossHelicity`,
  `IsWeakCurlPotential3D`, `magneticHelicitySlice`), classical conservation of total energy and
  cross-helicity, gauge invariance of magnetic helicity, and a stationary Beltrami MHD witness on
  $[0, 2\pi]^3$ with positive magnetic helicity $(2\pi)^3$.

## Main declarations

- `IdealMHD.timeDeriv`, `IdealMHD.iterTimeDeriv`, `IdealMHD.dirDerivSpace3D`,
  `IdealMHD.transportDeriv`, `IdealMHD.elsasserPlus`, `IdealMHD.elsasserMinus`,
  `IdealMHD.alfvenPlus`, `IdealMHD.alfvenMinus`.
- `IdealMHD.IsFaradayOhm`, `IdealMHD.IsClassicalIdealMHD`.
- `IdealMHD.IsFaradayOhm.timeDeriv_add_lieBracketVec3D_eq_zero`,
  `IdealMHD.transportDeriv_sub_comm`, `IdealMHD.IsFaradayOhm.alfvenPlus_alfvenMinus_comm`.
- `IdealMHD.integral_div3D_periodicCube_eq_zero`,
  `IdealMHD.integral_inner_curl3D_periodicCube`,
  `IdealMHD.integral_inner_grad3D_periodicCube`,
  `IdealMHD.integral_inner_matDiv3D_periodicCube`.
- `IdealMHD.kineticEnergy`, `IdealMHD.magneticEnergy`, `IdealMHD.totalEnergy`,
  `IdealMHD.crossHelicity`, `IdealMHD.IsWeakCurlPotential3D`, `IdealMHD.magneticHelicitySlice`,
  `IdealMHD.IsClassicalIdealMHD.totalEnergy_eq`,
  `IdealMHD.IsClassicalIdealMHD.crossHelicity_eq`,
  `IdealMHD.isWeakCurlPotential3D_of_curl3D_eq`,
  `IdealMHD.magneticHelicitySlice_eq_of_sub_eq_grad3D`,
  `IdealMHD.beltramiMagneticField`, `IdealMHD.beltrami_classicalIdealMHD_witness`.

## Source correspondence

- `\label{def:imhd-elsasser-alfven}`:
  `IdealMHD.timeDeriv`, `IdealMHD.iterTimeDeriv`, `IdealMHD.dirDerivSpace3D`,
  `IdealMHD.transportDeriv`, `IdealMHD.elsasserPlus`, `IdealMHD.elsasserMinus`,
  `IdealMHD.alfvenPlus`, `IdealMHD.alfvenMinus`.
- `\label{lem:imhd-elsasser-identities}`:
  `IdealMHD.add_elsasserPlus_elsasserMinus`, `IdealMHD.sub_elsasserPlus_elsasserMinus`,
  `IdealMHD.norm_elsasserPlus_sq_add_norm_elsasserMinus_sq`,
  `IdealMHD.norm_elsasserPlus_sq_sub_norm_elsasserMinus_sq`,
  `IdealMHD.dirDerivSpace3D_scalar_eq_scalarConvect3D`,
  `IdealMHD.dirDerivSpace3D_vec_eq_convect3D`.
- `\label{def:imhd-classical-systems}`:
  `IdealMHD.IsFaradayOhm`, `IdealMHD.IsClassicalIdealMHD`.
- `\label{thm:imhd-commutation}`:
  `IdealMHD.IsFaradayOhm.timeDeriv_add_lieBracketVec3D_eq_zero`,
  `IdealMHD.transportDeriv_sub_comm`,
  `IdealMHD.IsFaradayOhm.alfvenPlus_alfvenMinus_comm`.
- `\label{lem:imhd-periodic-ibp}`:
  `IdealMHD.integral_div3D_periodicCube_eq_zero`,
  `IdealMHD.integral_inner_curl3D_periodicCube`,
  `IdealMHD.integral_inner_grad3D_periodicCube`,
  `IdealMHD.integral_inner_matDiv3D_periodicCube`.
- `\label{def:imhd-invariants}`:
  `IdealMHD.kineticEnergy`, `IdealMHD.magneticEnergy`, `IdealMHD.totalEnergy`,
  `IdealMHD.crossHelicity`, `IdealMHD.IsWeakCurlPotential3D`, `IdealMHD.magneticHelicitySlice`.
- `\label{thm:imhd-conservation-helicity}`:
  `IdealMHD.IsClassicalIdealMHD.totalEnergy_eq`,
  `IdealMHD.IsClassicalIdealMHD.crossHelicity_eq`,
  `IdealMHD.isWeakCurlPotential3D_of_curl3D_eq`,
  `IdealMHD.magneticHelicitySlice_eq_of_sub_eq_grad3D`.
- `\label{prop:imhd-beltrami-witness}`:
  `IdealMHD.beltramiMagneticField`,
  `IdealMHD.beltrami_classicalIdealMHD_witness`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric PDE Set TopologicalSpace VectorCalculus3D
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

namespace IdealMHD

/-! ### 1. Spacetime Derivatives, Elsässer Fields, and Alfvén Transport Operators -/

/-- Partial time derivative $\partial_t f(x, t)$ of a Banach-valued spacetime field
$f : \mathbb{R}^3 \to \mathbb{R} \to F$. -/
def timeDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → ℝ → F) (x : Vec3) (t : ℝ) : F :=
  deriv (fun s ↦ f x s) t

lemma timeDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → ℝ → F) :
    timeDeriv f = fun x t ↦ deriv (fun s ↦ f x s) t := by rfl

@[simp, grind =] lemma timeDeriv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → ℝ → F) (x : Vec3) (t : ℝ) :
    timeDeriv f x t = deriv (fun s ↦ f x s) t := by rfl

theorem timeDeriv_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Vec3 → F) (x : Vec3) (t : ℝ) :
    timeDeriv (fun y _ ↦ g y) x t = 0 := by
  simp [timeDeriv_apply]

/-- Iterated partial time derivative $\partial_t^j f$ of order $j \in \mathbb{N}$. -/
def iterTimeDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (f : Vec3 → ℝ → F) : Vec3 → ℝ → F :=
  timeDeriv^[j] f

lemma iterTimeDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (f : Vec3 → ℝ → F) :
    iterTimeDeriv j f = timeDeriv^[j] f := by rfl

@[simp] theorem iterTimeDeriv_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → ℝ → F) : iterTimeDeriv 0 f = f := by rfl

@[simp] theorem iterTimeDeriv_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → ℝ → F) : iterTimeDeriv 1 f = timeDeriv f := by rfl

/-- Banach-valued spatial directional convection $(b \cdot \nabla g)(x)
= \sum_{j=0}^2 b_j(x)\,\partial_j g(x)$ along a vector field $b : \mathbb{R}^3 \to \mathbb{R}^3$. -/
def dirDerivSpace3D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Vec3 → Vec3) (g : Vec3 → F) (x : Vec3) : F :=
  ∑ j : Fin 3, b x j • partialDeriv3D j g x

lemma dirDerivSpace3D_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Vec3 → Vec3) (g : Vec3 → F) :
    dirDerivSpace3D b g = fun x ↦ ∑ j : Fin 3, b x j • partialDeriv3D j g x := by rfl

@[simp, grind =] lemma dirDerivSpace3D_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Vec3 → Vec3) (g : Vec3 → F) (x : Vec3) :
    dirDerivSpace3D b g x = ∑ j : Fin 3, b x j • partialDeriv3D j g x := by rfl

/-- On scalar functions, `dirDerivSpace3D` agrees with `scalarConvect3D`. -/
theorem dirDerivSpace3D_scalar_eq_scalarConvect3D (b : Vec3 → Vec3) (g : Vec3 → ℝ) (x : Vec3) :
    dirDerivSpace3D b g x = scalarConvect3D b g x := by
  rw [dirDerivSpace3D_apply, scalarConvect3D_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- On vector fields, `dirDerivSpace3D` agrees with `convect3D` for differentiable maps. -/
theorem dirDerivSpace3D_vec_eq_convect3D {b g : Vec3 → Vec3} {x : Vec3}
    (hg : DifferentiableAt ℝ g x) :
    dirDerivSpace3D b g x = convect3D b g x := by
  ext i
  rw [dirDerivSpace3D_apply, convect3D_apply]
  have hsum : (∑ j : Fin 3, b x j • partialDeriv3D j g x) i =
      ∑ j : Fin 3, b x j * (partialDeriv3D j g x i) := by
    simp [Fin.sum_univ_three]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoord : partialDeriv3D j (fun y ↦ g y i) x = partialDeriv3D j g x i := by
    have hp := ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp x hg.hasFDerivAt).fderiv
    rw [partialDeriv3D_apply, partialDeriv3D_apply]
    change (fderiv ℝ ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ∘ g) x) (basisVec3D j) = _
    rw [hp]; rfl
  rw [hcoord, mul_comm]

/-- Spacetime directional transport operator $(\partial_t + z \cdot \nabla)f(x, t)$ on a
Banach-valued field $f : \mathbb{R}^3 \to \mathbb{R} \to F$. -/
def transportDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) (x : Vec3) (t : ℝ) : F :=
  timeDeriv f x t + dirDerivSpace3D (fun y ↦ z y t) (fun y ↦ f y t) x

lemma transportDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) :
    transportDeriv z f =
      fun x t ↦ timeDeriv f x t + dirDerivSpace3D (fun y ↦ z y t) (fun y ↦ f y t) x := by rfl

@[simp, grind =] lemma transportDeriv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) (x : Vec3) (t : ℝ) :
    transportDeriv z f x t =
      timeDeriv f x t + dirDerivSpace3D (fun y ↦ z y t) (fun y ↦ f y t) x := by rfl

/-- Forward Elsässer variable $z^+(x, t) = v(x, t) + B(x, t)$. -/
def elsasserPlus (v B : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  v x t + B x t

lemma elsasserPlus_def (v B : Vec3 → ℝ → Vec3) :
    elsasserPlus v B = fun x t ↦ v x t + B x t := by rfl

@[simp, grind =] lemma elsasserPlus_apply (v B : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    elsasserPlus v B x t = v x t + B x t := by rfl

/-- Backward Elsässer variable $z^-(x, t) = v(x, t) - B(x, t)$. -/
def elsasserMinus (v B : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  v x t - B x t

lemma elsasserMinus_def (v B : Vec3 → ℝ → Vec3) :
    elsasserMinus v B = fun x t ↦ v x t - B x t := by rfl

@[simp, grind =] lemma elsasserMinus_apply (v B : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    elsasserMinus v B x t = v x t - B x t := by rfl

/-- Velocity reconstruction $z^+ + z^- = 2 v$ from Elsässer variables. -/
theorem add_elsasserPlus_elsasserMinus (v B : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    elsasserPlus v B x t + elsasserMinus v B x t = (2 : ℝ) • v x t := by
  ext i; simp; ring

/-- Magnetic reconstruction $z^+ - z^- = 2 B$ from Elsässer variables. -/
theorem sub_elsasserPlus_elsasserMinus (v B : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    elsasserPlus v B x t - elsasserMinus v B x t = (2 : ℝ) • B x t := by
  ext i; simp; ring

/-- Parallelogram energy identity $\|z^+\|^2 + \|z^-\|^2 = 2(\|v\|^2 + \|B\|^2)$. -/
theorem norm_elsasserPlus_sq_add_norm_elsasserMinus_sq (v B : Vec3 → ℝ → Vec3)
    (x : Vec3) (t : ℝ) :
    ‖elsasserPlus v B x t‖ ^ 2 + ‖elsasserMinus v B x t‖ ^ 2 =
      2 * (‖v x t‖ ^ 2 + ‖B x t‖ ^ 2) := by
  simp only [elsasserPlus_apply, elsasserMinus_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Polarization identity $\|z^+\|^2 - \|z^-\|^2 = 4 \langle B, v \rangle$. -/
theorem norm_elsasserPlus_sq_sub_norm_elsasserMinus_sq (v B : Vec3 → ℝ → Vec3)
    (x : Vec3) (t : ℝ) :
    ‖elsasserPlus v B x t‖ ^ 2 - ‖elsasserMinus v B x t‖ ^ 2 =
      4 * ⟪B x t, v x t⟫_ℝ := by
  simp only [elsasserPlus_apply, elsasserMinus_apply, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  ring

/-- Forward Alfvén transport operator
$\mathcal{A}^+_{(v, B)} = \partial_t + (v + B) \cdot \nabla$. -/
def alfvenPlus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v B : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) : Vec3 → ℝ → F :=
  transportDeriv (elsasserPlus v B) f

lemma alfvenPlus_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v B : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) :
    alfvenPlus v B f = transportDeriv (elsasserPlus v B) f := by rfl

@[simp, grind =] lemma alfvenPlus_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v B : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) (x : Vec3) (t : ℝ) :
    alfvenPlus v B f x t =
      timeDeriv f x t + dirDerivSpace3D (fun y ↦ v y t + B y t) (fun y ↦ f y t) x := by rfl

/-- Backward Alfvén transport operator
$\mathcal{A}^-_{(v, B)} = \partial_t + (v - B) \cdot \nabla$. -/
def alfvenMinus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v B : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) : Vec3 → ℝ → F :=
  transportDeriv (elsasserMinus v B) f

lemma alfvenMinus_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v B : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) :
    alfvenMinus v B f = transportDeriv (elsasserMinus v B) f := by rfl

@[simp, grind =] lemma alfvenMinus_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v B : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) (x : Vec3) (t : ℝ) :
    alfvenMinus v B f x t =
      timeDeriv f x t + dirDerivSpace3D (fun y ↦ v y t - B y t) (fun y ↦ f y t) x := by rfl

/-! ### 2. Faraday–Ohm Induction and Classical Periodic Ideal MHD -/

/-- Smooth divergence-free pair $(v, B)$ solving the Faraday--Ohm magnetic induction system
$\partial_t B + \mathrm{curl}(B \times v) = 0$, $\mathrm{div}\,v = \mathrm{div}\,B = 0$. -/
def IsFaradayOhm (v B : Vec3 → ℝ → Vec3) : Prop :=
  ContDiff ℝ 1 (Function.uncurry v) ∧
  ContDiff ℝ 1 (Function.uncurry B) ∧
  (∀ x t, div3D (fun y ↦ v y t) x = 0) ∧
  (∀ x t, div3D (fun y ↦ B y t) x = 0) ∧
  (∀ x t, timeDeriv B x t + curl3D (fun y ↦ cross3D (B y t) (v y t)) x = 0)

@[simp, grind =] lemma isFaradayOhm_iff (v B : Vec3 → ℝ → Vec3) :
    IsFaradayOhm v B ↔
      ContDiff ℝ 1 (Function.uncurry v) ∧
      ContDiff ℝ 1 (Function.uncurry B) ∧
      (∀ x t, div3D (fun y ↦ v y t) x = 0) ∧
      (∀ x t, div3D (fun y ↦ B y t) x = 0) ∧
      (∀ x t, timeDeriv B x t + curl3D (fun y ↦ cross3D (B y t) (v y t)) x = 0) := by rfl

/-- Classical spatially $L$-periodic $C^1$ solution $(v, B, p)$ of the three-dimensional
incompressible ideal MHD equations. -/
def IsClassicalIdealMHD (L : ℝ) (v B : Vec3 → ℝ → Vec3) (p : Vec3 → ℝ → ℝ) : Prop :=
  IsFaradayOhm v B ∧
  ContDiff ℝ 1 (Function.uncurry p) ∧
  (∀ t, IsCoordPeriodic L (fun x ↦ v x t)) ∧
  (∀ t, IsCoordPeriodic L (fun x ↦ B x t)) ∧
  (∀ t, IsCoordPeriodic L (fun x ↦ p x t)) ∧
  (∀ x t, timeDeriv v x t + convect3D (fun y ↦ v y t) (fun y ↦ v y t) x +
    grad3D (fun y ↦ p y t) x - convect3D (fun y ↦ B y t) (fun y ↦ B y t) x = 0)

@[simp, grind =] lemma isClassicalIdealMHD_iff (L : ℝ) (v B : Vec3 → ℝ → Vec3)
    (p : Vec3 → ℝ → ℝ) :
    IsClassicalIdealMHD L v B p ↔
      IsFaradayOhm v B ∧
      ContDiff ℝ 1 (Function.uncurry p) ∧
      (∀ t, IsCoordPeriodic L (fun x ↦ v x t)) ∧
      (∀ t, IsCoordPeriodic L (fun x ↦ B x t)) ∧
      (∀ t, IsCoordPeriodic L (fun x ↦ p x t)) ∧
      (∀ x t, timeDeriv v x t + convect3D (fun y ↦ v y t) (fun y ↦ v y t) x +
        grad3D (fun y ↦ p y t) x - convect3D (fun y ↦ B y t) (fun y ↦ B y t) x = 0) := by rfl

/-! ### 3. Alfvén Transport Commutation Theorem -/

private lemma partialDeriv3D_eq_partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (g : Vec3 → F) :
    partialDeriv3D j g = PaperLib.Analysis.PDE.partialDeriv j g := by
  ext x
  rw [partialDeriv3D_apply, PaperLib.Analysis.PDE.partialDeriv_apply, basisVec3D_def]

private lemma div3D_eq_spatialDiv (u : Vec3 → Vec3) :
    div3D u = PaperLib.Analysis.PDE.spatialDiv u := by
  ext x
  rw [div3D_apply, PaperLib.Analysis.PDE.spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv3D_apply, PaperLib.Analysis.PDE.partialDeriv_apply, basisVec3D_def]

private lemma contDiff_spaceSlice {n : ℕ∞ω} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → ℝ → F} (hf : ContDiff ℝ n (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ n (fun x ↦ f x t) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_timeSlice {n : ℕ∞ω} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → ℝ → F} (hf : ContDiff ℝ n (Function.uncurry f)) (x : Vec3) :
    ContDiff ℝ n (fun t ↦ f x t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma hasDerivAt_timeSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → ℝ → F} (hf : ContDiff ℝ 1 (Function.uncurry f)) (x : Vec3) (t : ℝ) :
    HasDerivAt (fun s ↦ f x s) (timeDeriv f x t) t :=
  ((contDiff_timeSlice hf x).differentiable one_ne_zero t).hasDerivAt

private lemma partialDeriv3D_comm_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Vec3 → F} {x : Vec3} (hg : ContDiff ℝ 2 g) (j k : Fin 3) :
    partialDeriv3D j (partialDeriv3D k g) x = partialDeriv3D k (partialDeriv3D j g) x := by
  simp only [partialDeriv3D_eq_partialDeriv]
  exact PaperLib.Analysis.PDE.partialDeriv_comm hg.contDiffAt j k

/-- Lie-transport reformulation of Faraday--Ohm: if $(v, B)$ solves `IsFaradayOhm`, then
$\partial_t B + [v, B] = 0$ pointwise on $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem IsFaradayOhm.timeDeriv_add_lieBracketVec3D_eq_zero {v B : Vec3 → ℝ → Vec3}
    (hFO : IsFaradayOhm v B) (x : Vec3) (t : ℝ) :
    timeDeriv B x t + lieBracketVec3D (fun y ↦ v y t) (fun y ↦ B y t) x = 0 := by
  rcases hFO with ⟨hv, hB, hdiv_v, hdiv_B, hind⟩
  have hdv : DifferentiableAt ℝ (fun y ↦ v y t) x :=
    (contDiff_spaceSlice hv t).differentiable one_ne_zero x
  have hdB : DifferentiableAt ℝ (fun y ↦ B y t) x :=
    (contDiff_spaceSlice hB t).differentiable one_ne_zero x
  have hcurl := curl3D_cross3D hdB hdv
  rw [hdiv_v x t, hdiv_B x t, zero_smul, zero_smul, add_zero, sub_zero] at hcurl
  rw [lieBracketVec3D_apply, ← hcurl]
  exact hind x t

/-- Exact commutator formula for two spacetime directional transport operators on a $C^2$
Banach-valued field $f : \mathbb{R}^3 \to \mathbb{R} \to F$:
$(\partial_t + w_1 \cdot \nabla)(\partial_t + w_2 \cdot \nabla)f
- (\partial_t + w_2 \cdot \nabla)(\partial_t + w_1 \cdot \nabla)f
= (\partial_t w_2 - \partial_t w_1 + [w_1, w_2]) \cdot \nabla f$. -/
theorem transportDeriv_sub_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w₁ w₂ : Vec3 → ℝ → Vec3} {f : Vec3 → ℝ → F}
    (hw₁ : ContDiff ℝ 1 (Function.uncurry w₁))
    (hw₂ : ContDiff ℝ 1 (Function.uncurry w₂))
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (x : Vec3) (t : ℝ) :
    transportDeriv w₁ (transportDeriv w₂ f) x t -
      transportDeriv w₂ (transportDeriv w₁ f) x t =
      dirDerivSpace3D
        (fun y ↦ timeDeriv w₂ y t - timeDeriv w₁ y t +
          lieBracketVec3D (fun z ↦ w₁ z t) (fun z ↦ w₂ z t) y)
        (fun y ↦ f y t) x := by
  have hf_sp (s : ℝ) : ContDiff ℝ 2 (fun y ↦ f y s) := contDiff_spaceSlice hf s
  have hf_tm : ContDiff ℝ (1 + 1) (fun s ↦ f x s) := contDiff_timeSlice hf x
  have hdf_tm_diff : DifferentiableAt ℝ (fun s ↦ timeDeriv f x s) t :=
    hf_tm.deriv'.differentiable one_ne_zero t
  have h_time_expand (w : Vec3 → ℝ → Vec3) (hw : ContDiff ℝ 1 (Function.uncurry w)) :
      timeDeriv (transportDeriv w f) x t =
        deriv (fun s ↦ timeDeriv f x s) t +
          ∑ k : Fin 3, (timeDeriv w x t k • partialDeriv3D k (fun y ↦ f y t) x +
            w x t k • partialDeriv3D k (fun y ↦ timeDeriv f y t) x) := by
    have hterm (k : Fin 3) : HasDerivAt
        (fun s ↦ w x s k • partialDeriv3D k (fun y ↦ f y s) x)
        (timeDeriv w x t k • partialDeriv3D k (fun y ↦ f y t) x +
          w x t k • partialDeriv3D k (fun y ↦ timeDeriv f y t) x) t := by
      have hwk : HasDerivAt (fun s ↦ w x s k) (timeDeriv w x t k) t := by
        simpa [Function.comp_def] using ((EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp t
          (hasDerivAt_timeSlice hw x t).hasFDerivAt).hasDerivAt
      have hpk : HasDerivAt (fun s ↦ partialDeriv3D k (fun y ↦ f y s) x)
          (partialDeriv3D k (fun y ↦ timeDeriv f y t) x) t := by
        simp only [partialDeriv3D_eq_partialDeriv, timeDeriv_apply]
        exact PDE.hasDerivAt_partialDeriv_space hf.contDiffAt k
      rw [add_comm]
      exact hwk.smul hpk
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
    exact (hdf_tm_diff.hasDerivAt.add hsum).deriv
  have h_space_expand (u : Vec3 → ℝ → Vec3) (hu : ContDiff ℝ 1 (Function.uncurry u)) (j : Fin 3) :
      partialDeriv3D j (fun y ↦ transportDeriv u f y t) x =
        partialDeriv3D j (fun y ↦ timeDeriv f y t) x +
          ∑ k : Fin 3, (partialDeriv3D j (fun y ↦ u y t k) x •
              partialDeriv3D k (fun y ↦ f y t) x +
            u x t k • partialDeriv3D j (partialDeriv3D k (fun y ↦ f y t)) x) := by
    have hdf_ut : DifferentiableAt ℝ (fun y ↦ timeDeriv f y t) x := by
      have h_ut : ContDiff ℝ 1 (fun w : Vec3 × ℝ ↦
          fderiv ℝ (Function.uncurry f) w (0, (1 : ℝ))) :=
        (ContinuousLinearMap.apply ℝ F ((0 : Vec3), (1 : ℝ))).contDiff.comp
          (hf.fderiv_right (m := 1) (by norm_num))
      have h_eq : (fun y ↦ timeDeriv f y t) =
          fun y ↦ fderiv ℝ (Function.uncurry f) (y, t) (0, (1 : ℝ)) := by
        ext y
        have hfa := (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable one_ne_zero (y, t)
        exact (hfa.hasFDerivAt.comp_hasDerivAt t
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) y t).hasDerivAt).deriv
      rw [h_eq]
      exact (h_ut.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
    have hterm (k : Fin 3) : HasFDerivAt
        (fun y ↦ u y t k • partialDeriv3D k (fun z ↦ f z t) y)
        ((fderiv ℝ (fun y ↦ u y t k) x).smulRight (partialDeriv3D k (fun z ↦ f z t) x) +
          u x t k • fderiv ℝ (partialDeriv3D k (fun z ↦ f z t)) x) x := by
      have huk : DifferentiableAt ℝ (fun y ↦ u y t k) x :=
        (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp x
          ((contDiff_spaceSlice hu t).differentiable one_ne_zero x)
      have hpk : DifferentiableAt ℝ (partialDeriv3D k (fun z ↦ f z t)) x := by
        rw [partialDeriv3D_def]
        exact (ContinuousLinearMap.apply ℝ F (basisVec3D k)).differentiableAt.comp x
          (((hf_sp t).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
      rw [add_comm]
      exact huk.hasFDerivAt.smul hpk.hasFDerivAt
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
    have htot := hdf_ut.hasFDerivAt.add hsum
    have h_unfold : (fun y ↦ transportDeriv u f y t) =
        (fun y ↦ timeDeriv f y t) +
          fun y ↦ ∑ k : Fin 3, u y t k • partialDeriv3D k (fun z ↦ f z t) y := by
      ext y; simp [transportDeriv_apply, dirDerivSpace3D_apply]
    rw [h_unfold, partialDeriv3D_apply, htot.fderiv]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, partialDeriv3D_apply]
  rw [transportDeriv_apply, transportDeriv_apply,
    h_time_expand w₂ hw₂, h_time_expand w₁ hw₁,
    dirDerivSpace3D_apply, dirDerivSpace3D_apply, dirDerivSpace3D_apply]
  simp only [h_space_expand w₂ hw₂, h_space_expand w₁ hw₁]
  have hcomm (j k : Fin 3) :
      partialDeriv3D j (partialDeriv3D k (fun y ↦ f y t)) x =
        partialDeriv3D k (partialDeriv3D j (fun y ↦ f y t)) x :=
    partialDeriv3D_comm_space (hf_sp t) j k
  simp only [Fin.sum_univ_three, hcomm 1 0, hcomm 2 0, hcomm 2 1,
    lieBracketVec3D_apply, convect3D_apply, PiLp.add_apply, PiLp.sub_apply,
    smul_add, add_smul, sub_smul, smul_smul]
  module

/-- **Alfvén operator commutation theorem**: for any $C^1$ Faraday--Ohm pair $(v, B)$ and any $C^2$
Banach-valued spacetime field $f : \mathbb{R}^3 \to \mathbb{R} \to F$,
$\mathcal{A}^+_{(v, B)}(\mathcal{A}^-_{(v, B)} f) =
\mathcal{A}^-_{(v, B)}(\mathcal{A}^+_{(v, B)} f)$. -/
theorem IsFaradayOhm.alfvenPlus_alfvenMinus_comm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v B : Vec3 → ℝ → Vec3} (hFO : IsFaradayOhm v B)
    {f : Vec3 → ℝ → F} (hf : ContDiff ℝ 2 (Function.uncurry f)) (x : Vec3) (t : ℝ) :
    alfvenPlus v B (alfvenMinus v B f) x t = alfvenMinus v B (alfvenPlus v B f) x t := by
  have hv := hFO.1
  have hB := hFO.2.1
  have hz_plus : ContDiff ℝ 1 (Function.uncurry (elsasserPlus v B)) := hv.add hB
  have hz_minus : ContDiff ℝ 1 (Function.uncurry (elsasserMinus v B)) := hv.sub hB
  simp only [alfvenPlus_def, alfvenMinus_def]
  rw [← sub_eq_zero, transportDeriv_sub_comm hz_plus hz_minus hf]
  have hcoeff : timeDeriv (elsasserMinus v B) x t - timeDeriv (elsasserPlus v B) x t +
      lieBracketVec3D (fun z ↦ elsasserPlus v B z t) (fun z ↦ elsasserMinus v B z t) x = 0 := by
    have hdt_plus : timeDeriv (elsasserPlus v B) x t = timeDeriv v x t + timeDeriv B x t :=
      ((hasDerivAt_timeSlice hv x t).add (hasDerivAt_timeSlice hB x t)).deriv
    have hdt_minus : timeDeriv (elsasserMinus v B) x t = timeDeriv v x t - timeDeriv B x t :=
      ((hasDerivAt_timeSlice hv x t).sub (hasDerivAt_timeSlice hB x t)).deriv
    have hdv (i : Fin 3) : DifferentiableAt ℝ (fun z ↦ v z t i) x :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x
        ((contDiff_spaceSlice hv t).differentiable one_ne_zero x)
    have hdB (i : Fin 3) : DifferentiableAt ℝ (fun z ↦ B z t i) x :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x
        ((contDiff_spaceSlice hB t).differentiable one_ne_zero x)
    have hlie : lieBracketVec3D (fun z ↦ elsasserPlus v B z t)
        (fun z ↦ elsasserMinus v B z t) x =
        (-2 : ℝ) • lieBracketVec3D (fun z ↦ v z t) (fun z ↦ B z t) x := by
      ext i
      simp only [lieBracketVec3D_apply, convect3D_apply, elsasserPlus_apply, elsasserMinus_apply,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      have hp_add (j : Fin 3) : partialDeriv3D j (fun y ↦ v y t i + B y t i) x =
          partialDeriv3D j (fun y ↦ v y t i) x + partialDeriv3D j (fun y ↦ B y t i) x := by
        rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
          fderiv_fun_add (hdv i) (hdB i), add_apply]
      have hp_sub (j : Fin 3) : partialDeriv3D j (fun y ↦ v y t i - B y t i) x =
          partialDeriv3D j (fun y ↦ v y t i) x - partialDeriv3D j (fun y ↦ B y t i) x := by
        rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
          fderiv_fun_sub (hdv i) (hdB i), sub_apply]
      rw [hp_add 0, hp_add 1, hp_add 2, hp_sub 0, hp_sub 1, hp_sub 2]
      ring
    have hind := hFO.timeDeriv_add_lieBracketVec3D_eq_zero x t
    rw [hdt_minus, hdt_plus, hlie]
    ext i
    have hi := congrArg (fun w : Vec3 ↦ w i) hind
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at hi ⊢
    linarith
  rw [dirDerivSpace3D_apply, hcoeff]
  simp

/-! ### 4. Periodic Integration by Parts on Three-Dimensional Cubes -/

private lemma contDiff_cross3D {n : ℕ∞ω} {F G : Vec3 → Vec3}
    (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (fun x ↦ cross3D (F x) (G x)) := by
  have hcF (i : Fin 3) : ContDiff ℝ n (fun x ↦ F x i) :=
    (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  have hcG (i : Fin 3) : ContDiff ℝ n (fun x ↦ G x i) :=
    (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hG
  refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun k ↦ ?_)
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]
  · exact ((hcF 1).mul (hcG 2)).sub ((hcF 2).mul (hcG 1))
  · exact ((hcF 2).mul (hcG 0)).sub ((hcF 0).mul (hcG 2))
  · exact ((hcF 0).mul (hcG 1)).sub ((hcF 1).mul (hcG 0))

private lemma continuous_curl3D_of_contDiff {G : Vec3 → Vec3} (hG : ContDiff ℝ 1 G) :
    Continuous (curl3D G) := by
  have hp (i j : Fin 3) : Continuous (partialDeriv3D i (fun y ↦ G y j)) := by
    rw [partialDeriv3D_def]
    have hj : ContDiff ℝ 1 (fun y ↦ G y j) :=
      (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hG
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3D i)).contDiff.comp
      (hj.fderiv_right (m := 0) le_rfl)).continuous
  refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun k ↦ ?_)
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
  · exact (hp 1 2).sub (hp 2 1)
  · exact (hp 2 0).sub (hp 0 2)
  · exact (hp 0 1).sub (hp 1 0)

private lemma continuous_grad3D_of_contDiff {q : Vec3 → ℝ} (hq : ContDiff ℝ 1 q) :
    Continuous (grad3D q) := by
  rw [grad3D_def]
  refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ ?_)
  rw [partialDeriv3D_def]
  exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3D i)).contDiff.comp
    (hq.fderiv_right (m := 0) le_rfl)).continuous

private lemma continuous_div3D_of_contDiff {φ : Vec3 → Vec3} (hφ : ContDiff ℝ 1 φ) :
    Continuous (div3D φ) := by
  have hp (i : Fin 3) : Continuous (partialDeriv3D i (fun y ↦ φ y i)) := by
    rw [partialDeriv3D_def]
    have hi : ContDiff ℝ 1 (fun y ↦ φ y i) :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hφ
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3D i)).contDiff.comp
      (hi.fderiv_right (m := 0) le_rfl)).continuous
  have heq : div3D φ = fun x ↦
      partialDeriv3D 0 (fun y ↦ φ y 0) x + partialDeriv3D 1 (fun y ↦ φ y 1) x +
        partialDeriv3D 2 (fun y ↦ φ y 2) x := by
    ext x; rw [div3D_apply, Fin.sum_univ_three]
  rw [heq]
  exact ((hp 0).add (hp 1)).add (hp 2)

private lemma continuous_convect3D_of_contDiff {a φ : Vec3 → Vec3}
    (ha : Continuous a) (hφ : ContDiff ℝ 1 φ) :
    Continuous (convect3D a φ) := by
  have hp (i j : Fin 3) : Continuous (fun x ↦ partialDeriv3D j (fun y ↦ φ y i) x * a x j) := by
    have hi : ContDiff ℝ 1 (fun y ↦ φ y i) :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hφ
    have hpd : Continuous (partialDeriv3D j (fun y ↦ φ y i)) := by
      rw [partialDeriv3D_def]
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3D j)).contDiff.comp
        (hi.fderiv_right (m := 0) le_rfl)).continuous
    exact hpd.mul ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp ha)
  refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ ?_)
  have heq : (fun x ↦ (convect3D a φ x).ofLp i) =
      fun x ↦ partialDeriv3D 0 (fun y ↦ φ y i) x * a x 0 +
        partialDeriv3D 1 (fun y ↦ φ y i) x * a x 1 +
        partialDeriv3D 2 (fun y ↦ φ y i) x * a x 2 := by
    ext x; rw [convect3D_apply, Fin.sum_univ_three]
  rw [heq]
  exact ((hp i 0).add (hp i 1)).add (hp i 2)

/-- Periodic Gauss--Green vanishing for `div3D` on `periodicCube 3 L` (`0 ≤ L`). -/
theorem integral_div3D_periodicCube_eq_zero {L : ℝ} (hL : 0 ≤ L) {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 1 u) (hu_per : IsCoordPeriodic L u) :
    ∫ x in periodicCube 3 L, div3D u x = 0 := by
  rw [div3D_eq_spatialDiv]
  exact PDE.integral_spatialDiv_periodicCube_eq_zero_of_contDiff hL hu hu_per

/-- Symmetry of `curl3D` under the $L^2$ inner product on `periodicCube 3 L` (`0 ≤ L`). -/
theorem integral_inner_curl3D_periodicCube {L : ℝ} (hL : 0 ≤ L) {F φ : Vec3 → Vec3}
    (hF : ContDiff ℝ 1 F) (hφ : ContDiff ℝ 1 φ)
    (hF_per : IsCoordPeriodic L F) (hφ_per : IsCoordPeriodic L φ) :
    ∫ x in periodicCube 3 L, ⟪curl3D F x, φ x⟫_ℝ =
      ∫ x in periodicCube 3 L, ⟪F x, curl3D φ x⟫_ℝ := by
  have hzero := integral_div3D_periodicCube_eq_zero hL (contDiff_cross3D hF hφ)
    (hF_per.comp₂ hφ_per cross3D)
  have hint1 : IntegrableOn (fun x ↦ ⟪curl3D F x, φ x⟫_ℝ) (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ)
      (Continuous.inner (𝕜 := ℝ) (continuous_curl3D_of_contDiff hF) hφ.continuous).continuousOn
  have hint2 : IntegrableOn (fun x ↦ ⟪F x, curl3D φ x⟫_ℝ) (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ)
      (Continuous.inner (𝕜 := ℝ) hF.continuous (continuous_curl3D_of_contDiff hφ)).continuousOn
  have heq : (fun x ↦ div3D (fun y ↦ cross3D (F y) (φ y)) x) =
      fun x ↦ ⟪curl3D F x, φ x⟫_ℝ - ⟪F x, curl3D φ x⟫_ℝ := by
    ext x
    rw [div3D_cross3D (hF.differentiable one_ne_zero x) (hφ.differentiable one_ne_zero x),
      real_inner_comm]
  rw [heq, integral_sub hint1 hint2, sub_eq_zero] at hzero
  exact hzero

/-- Periodic integration by parts between `grad3D` and `div3D` on `periodicCube 3 L` (`0 ≤ L`). -/
theorem integral_inner_grad3D_periodicCube {L : ℝ} (hL : 0 ≤ L) {p : Vec3 → ℝ} {φ : Vec3 → Vec3}
    (hp : ContDiff ℝ 1 p) (hφ : ContDiff ℝ 1 φ)
    (hp_per : IsCoordPeriodic L p) (hφ_per : IsCoordPeriodic L φ) :
    ∫ x in periodicCube 3 L, ⟪grad3D p x, φ x⟫_ℝ =
      -∫ x in periodicCube 3 L, p x * div3D φ x := by
  have hzero := integral_div3D_periodicCube_eq_zero hL (hp.smul hφ) (hp_per.smul hφ_per)
  have hint1 : IntegrableOn (fun x ↦ ⟪grad3D p x, φ x⟫_ℝ) (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ)
      (Continuous.inner (𝕜 := ℝ) (continuous_grad3D_of_contDiff hp) hφ.continuous).continuousOn
  have hint2 : IntegrableOn (fun x ↦ p x * div3D φ x) (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ)
      (hp.continuous.mul (continuous_div3D_of_contDiff hφ)).continuousOn
  have heq : div3D (p • φ) =
      fun x ↦ ⟪grad3D p x, φ x⟫_ℝ + p x * div3D φ x := by
    ext x
    have hdp := hp.differentiable one_ne_zero x
    have hdφ (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ φ y i) x :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x
        (hφ.differentiable one_ne_zero x)
    rw [div3D_apply, div3D_apply, PiLp.inner_apply]
    have hleib (i : Fin 3) : partialDeriv3D i (fun y ↦ ((p • φ) y).ofLp i) x =
        partialDeriv3D i p x * φ x i + p x * partialDeriv3D i (fun y ↦ φ y i) x := by
      change partialDeriv3D i (fun y ↦ p y * φ y i) x = _
      rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
        fderiv_fun_mul hdp (hdφ i)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    simp only [hleib, grad3D_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring
  rw [heq, integral_add hint1 hint2] at hzero
  linarith

/-- Periodic integration by parts for row-wise matrix divergence `matDiv3D` on `periodicCube 3 L`
(`0 ≤ L`) when every matrix entry $M_{ij}$ is $C^1$. -/
theorem integral_inner_matDiv3D_periodicCube {L : ℝ} (hL : 0 ≤ L) {M : Vec3 → Mat3}
    {φ : Vec3 → Vec3} (hM : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x ↦ M x i j))
    (hφ : ContDiff ℝ 1 φ) (hM_per : IsCoordPeriodic L M) (hφ_per : IsCoordPeriodic L φ) :
    ∫ x in periodicCube 3 L, ⟪matDiv3D M x, φ x⟫_ℝ =
      -∫ x in periodicCube 3 L,
        ∑ i : Fin 3, ∑ j : Fin 3, M x i j * partialDeriv3D j (fun y ↦ φ y i) x := by
  let u : Vec3 → Vec3 := fun x ↦ matAct3D (M x)ᵀ (φ x)
  have hφ_entry (i : Fin 3) : ContDiff ℝ 1 (fun x ↦ φ x i) :=
    (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hφ
  have hu_c1 : ContDiff ℝ 1 u := by
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun j ↦ ?_)
    have heq : (fun x ↦ (u x).ofLp j) = fun x ↦
        M x 0 j * φ x 0 + M x 1 j * φ x 1 + M x 2 j * φ x 2 := by
      ext x; change matAct3D (M x)ᵀ (φ x) j = _; simp [matAct3D_apply, Fin.sum_univ_three]
    rw [heq]
    exact (((hM 0 j).mul (hφ_entry 0)).add ((hM 1 j).mul (hφ_entry 1))).add
      ((hM 2 j).mul (hφ_entry 2))
  have hu_per : IsCoordPeriodic L u := hM_per.comp₂ hφ_per fun A v ↦ matAct3D Aᵀ v
  have hzero := integral_div3D_periodicCube_eq_zero hL hu_c1 hu_per
  have hmdiv_cont : Continuous (matDiv3D M) := by
    have hp (i j : Fin 3) : Continuous (partialDeriv3D j (fun y ↦ M y i j)) := by
      rw [partialDeriv3D_def]
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3D j)).contDiff.comp
        ((hM i j).fderiv_right (m := 0) le_rfl)).continuous
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i ↦ ?_)
    have heq : (fun x ↦ (matDiv3D M x).ofLp i) = fun x ↦
        partialDeriv3D 0 (fun y ↦ M y i 0) x + partialDeriv3D 1 (fun y ↦ M y i 1) x +
          partialDeriv3D 2 (fun y ↦ M y i 2) x := by
      ext x; rw [matDiv3D_apply, Fin.sum_univ_three]
    rw [heq]
    exact ((hp i 0).add (hp i 1)).add (hp i 2)
  have hrhs_cont : Continuous (fun x ↦
      ∑ i : Fin 3, ∑ j : Fin 3, M x i j * partialDeriv3D j (fun y ↦ φ y i) x) := by
    have ht (i j : Fin 3) :
        Continuous (fun x ↦ M x i j * partialDeriv3D j (fun y ↦ φ y i) x) := by
      have hp : Continuous (partialDeriv3D j (fun y ↦ φ y i)) := by
        rw [partialDeriv3D_def]
        exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3D j)).contDiff.comp
          ((hφ_entry i).fderiv_right (m := 0) le_rfl)).continuous
      exact (hM i j).continuous.mul hp
    have row_c (i : Fin 3) :
        Continuous (fun x ↦ ∑ j : Fin 3, M x i j * partialDeriv3D j (fun y ↦ φ y i) x) := by
      have heq_r : (fun x ↦ ∑ j : Fin 3, M x i j * partialDeriv3D j (fun y ↦ φ y i) x) =
          fun x ↦ M x i 0 * partialDeriv3D 0 (fun y ↦ φ y i) x +
            M x i 1 * partialDeriv3D 1 (fun y ↦ φ y i) x +
            M x i 2 * partialDeriv3D 2 (fun y ↦ φ y i) x := by
        ext x; rw [Fin.sum_univ_three]
      rw [heq_r]
      exact ((ht i 0).add (ht i 1)).add (ht i 2)
    have heq_s : (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        M x i j * partialDeriv3D j (fun y ↦ φ y i) x) =
        fun x ↦ (∑ j : Fin 3, M x 0 j * partialDeriv3D j (fun y ↦ φ y 0) x) +
          (∑ j : Fin 3, M x 1 j * partialDeriv3D j (fun y ↦ φ y 1) x) +
          (∑ j : Fin 3, M x 2 j * partialDeriv3D j (fun y ↦ φ y 2) x) := by
      ext x; rw [Fin.sum_univ_three]
    rw [heq_s]
    exact ((row_c 0).add (row_c 1)).add (row_c 2)
  have hint1 : IntegrableOn (fun x ↦ ⟪matDiv3D M x, φ x⟫_ℝ) (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ)
      (Continuous.inner (𝕜 := ℝ) hmdiv_cont hφ.continuous).continuousOn
  have hint2 : IntegrableOn (fun x ↦
      ∑ i : Fin 3, ∑ j : Fin 3, M x i j * partialDeriv3D j (fun y ↦ φ y i) x)
      (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) hrhs_cont.continuousOn
  have heq : div3D u = fun x ↦ ⟪matDiv3D M x, φ x⟫_ℝ +
      ∑ i : Fin 3, ∑ j : Fin 3, M x i j * partialDeriv3D j (fun y ↦ φ y i) x := by
    ext x
    rw [div3D_apply, PiLp.inner_apply]
    have hj_deriv (j : Fin 3) : partialDeriv3D j (fun y ↦ u y j) x =
        ∑ i : Fin 3, (partialDeriv3D j (fun y ↦ M y i j) x * φ x i +
          M x i j * partialDeriv3D j (fun y ↦ φ y i) x) := by
      have hterm (i : Fin 3) : HasFDerivAt (fun y ↦ M y i j * φ y i)
          (M x i j • fderiv ℝ (fun y ↦ φ y i) x + φ x i • fderiv ℝ (fun y ↦ M y i j) x) x :=
        ((hM i j).differentiable one_ne_zero x).hasFDerivAt.mul
          ((hφ_entry i).differentiable one_ne_zero x).hasFDerivAt
      have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
      have hu_eq : (fun y ↦ u y j) = fun y ↦ ∑ i : Fin 3, M y i j * φ y i := by
        ext y; simp [u, matAct3D_apply]
      rw [hu_eq, partialDeriv3D_apply, hsum.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
        smul_eq_mul, partialDeriv3D_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    simp only [hj_deriv, matDiv3D_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring
  rw [heq, integral_add hint1 hint2] at hzero
  linarith

/-! ### 5. Ideal MHD Invariants, Conservation Laws, and Magnetic Helicity Gauge Invariance -/

/-- Kinetic energy $\mathcal{E}_{\mathrm{kin}}(t) = \int_{[0, L]^3} \|v(x, t)\|^2\,dx$. -/
def kineticEnergy (L : ℝ) (v : Vec3 → ℝ → Vec3) (t : ℝ) : ℝ :=
  ∫ x in periodicCube 3 L, ‖v x t‖ ^ 2

lemma kineticEnergy_def (L : ℝ) (v : Vec3 → ℝ → Vec3) (t : ℝ) :
    kineticEnergy L v t = ∫ x in periodicCube 3 L, ‖v x t‖ ^ 2 := by rfl

@[simp, grind =] lemma kineticEnergy_apply (L : ℝ) (v : Vec3 → ℝ → Vec3) (t : ℝ) :
    kineticEnergy L v t = ∫ x in periodicCube 3 L, ‖v x t‖ ^ 2 := by rfl

/-- Magnetic energy $\mathcal{E}_{\mathrm{mag}}(t) = \int_{[0, L]^3} \|B(x, t)\|^2\,dx$. -/
def magneticEnergy (L : ℝ) (B : Vec3 → ℝ → Vec3) (t : ℝ) : ℝ :=
  ∫ x in periodicCube 3 L, ‖B x t‖ ^ 2

lemma magneticEnergy_def (L : ℝ) (B : Vec3 → ℝ → Vec3) (t : ℝ) :
    magneticEnergy L B t = ∫ x in periodicCube 3 L, ‖B x t‖ ^ 2 := by rfl

@[simp, grind =] lemma magneticEnergy_apply (L : ℝ) (B : Vec3 → ℝ → Vec3) (t : ℝ) :
    magneticEnergy L B t = ∫ x in periodicCube 3 L, ‖B x t‖ ^ 2 := by rfl

/-- Total magneto-fluid energy
$\mathcal{E}_{(v, B)}(t) = \int_{[0, L]^3} (\|v(x, t)\|^2 + \|B(x, t)\|^2)\,dx$. -/
def totalEnergy (L : ℝ) (v B : Vec3 → ℝ → Vec3) (t : ℝ) : ℝ :=
  ∫ x in periodicCube 3 L, (‖v x t‖ ^ 2 + ‖B x t‖ ^ 2)

lemma totalEnergy_def (L : ℝ) (v B : Vec3 → ℝ → Vec3) (t : ℝ) :
    totalEnergy L v B t = ∫ x in periodicCube 3 L, (‖v x t‖ ^ 2 + ‖B x t‖ ^ 2) := by rfl

@[simp, grind =] lemma totalEnergy_apply (L : ℝ) (v B : Vec3 → ℝ → Vec3) (t : ℝ) :
    totalEnergy L v B t = ∫ x in periodicCube 3 L, (‖v x t‖ ^ 2 + ‖B x t‖ ^ 2) := by rfl

/-- Cross-helicity $\mathcal{H}^\times_{(v, B)}(t) = \int_{[0, L]^3} \langle B(x, t), v(x, t)
\rangle\,dx$. -/
def crossHelicity (L : ℝ) (v B : Vec3 → ℝ → Vec3) (t : ℝ) : ℝ :=
  ∫ x in periodicCube 3 L, ⟪B x t, v x t⟫_ℝ

lemma crossHelicity_def (L : ℝ) (v B : Vec3 → ℝ → Vec3) (t : ℝ) :
    crossHelicity L v B t = ∫ x in periodicCube 3 L, ⟪B x t, v x t⟫_ℝ := by rfl

@[simp, grind =] lemma crossHelicity_apply (L : ℝ) (v B : Vec3 → ℝ → Vec3) (t : ℝ) :
    crossHelicity L v B t = ∫ x in periodicCube 3 L, ⟪B x t, v x t⟫_ℝ := by rfl

/-- Distributional periodic vector potential $A$ of a spatial magnetic field $b$ on
`periodicCube 3 L`: $\int_{[0, L]^3} \langle A, \mathrm{curl}\,\varphi \rangle =
\int_{[0, L]^3} \langle b, \varphi \rangle$ for all $C^1$ $L$-periodic test fields $\varphi$. -/
def IsWeakCurlPotential3D (L : ℝ) (b A : Vec3 → Vec3) : Prop :=
  Continuous A ∧
  IsCoordPeriodic L A ∧
  ∀ φ : Vec3 → Vec3, ContDiff ℝ 1 φ → IsCoordPeriodic L φ →
    ∫ x in periodicCube 3 L, ⟪A x, curl3D φ x⟫_ℝ =
      ∫ x in periodicCube 3 L, ⟪b x, φ x⟫_ℝ

@[simp, grind =] lemma isWeakCurlPotential3D_iff (L : ℝ) (b A : Vec3 → Vec3) :
    IsWeakCurlPotential3D L b A ↔
      Continuous A ∧
      IsCoordPeriodic L A ∧
      ∀ φ : Vec3 → Vec3, ContDiff ℝ 1 φ → IsCoordPeriodic L φ →
        ∫ x in periodicCube 3 L, ⟪A x, curl3D φ x⟫_ℝ =
          ∫ x in periodicCube 3 L, ⟪b x, φ x⟫_ℝ := by rfl

/-- Spatial magnetic helicity $\mathcal{H}_B = \int_{[0, L]^3} \langle A(x), b(x) \rangle\,dx$
with respect to a vector potential $A$. -/
def magneticHelicitySlice (L : ℝ) (A b : Vec3 → Vec3) : ℝ :=
  ∫ x in periodicCube 3 L, ⟪A x, b x⟫_ℝ

lemma magneticHelicitySlice_def (L : ℝ) (A b : Vec3 → Vec3) :
    magneticHelicitySlice L A b = ∫ x in periodicCube 3 L, ⟪A x, b x⟫_ℝ := by rfl

@[simp, grind =] lemma magneticHelicitySlice_apply (L : ℝ) (A b : Vec3 → Vec3) :
    magneticHelicitySlice L A b = ∫ x in periodicCube 3 L, ⟪A x, b x⟫_ℝ := by rfl

private lemma curl_cross_self_eq_convect_sub_half_grad_norm_sq {F : Vec3 → Vec3} {x : Vec3}
    (hF : DifferentiableAt ℝ F x) :
    cross3D (curl3D F x) (F x) =
      convect3D F F x - (1 / 2 : ℝ) • grad3D (fun y ↦ ⟪F y, F y⟫_ℝ) x := by
  have hcartan := lieDerivOneForm3D_eq_curl_cross_add_grad_inner hF hF
  have hgrad_half (i : Fin 3) :
      matAct3D (jacobianMat3D F x)ᵀ (F x) i =
        (1 / 2 : ℝ) * grad3D (fun y ↦ ⟪F y, F y⟫_ℝ) x i := by
    have hdF (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ F y j) x :=
      (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hF
    have h_inner_eq : (fun y ↦ ⟪F y, F y⟫_ℝ) =
        fun y ↦ F y 0 * F y 0 + F y 1 * F y 1 + F y 2 * F y 2 := by
      ext y; rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
    rw [grad3D_apply, h_inner_eq, matAct3D_apply, partialDeriv3D_apply]
    have hsum : HasFDerivAt (fun y ↦ F y 0 * F y 0 + F y 1 * F y 1 + F y 2 * F y 2)
        (((F x 0 • fderiv ℝ (fun y ↦ F y 0) x + F x 0 • fderiv ℝ (fun y ↦ F y 0) x) +
          (F x 1 • fderiv ℝ (fun y ↦ F y 1) x + F x 1 • fderiv ℝ (fun y ↦ F y 1) x)) +
          (F x 2 • fderiv ℝ (fun y ↦ F y 2) x + F x 2 • fderiv ℝ (fun y ↦ F y 2) x)) x :=
      (((hdF 0).hasFDerivAt.mul (hdF 0).hasFDerivAt).add
        ((hdF 1).hasFDerivAt.mul (hdF 1).hasFDerivAt)).add
        ((hdF 2).hasFDerivAt.mul (hdF 2).hasFDerivAt)
    rw [hsum.fderiv]
    simp only [Fin.sum_univ_three, Matrix.transpose_apply, jacobianMat3D_apply,
      add_apply, smul_apply, smul_eq_mul, partialDeriv3D_apply]
    ring
  ext i
  have hi := congrArg (fun w : Vec3 ↦ w i) hcartan
  simp only [lieDerivOneForm3D_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, hgrad_half i] at hi ⊢
  linarith

private lemma integral_inner_convect_self_eq_zero {L : ℝ} (hL : 0 ≤ L) {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 1 u) (hu_per : IsCoordPeriodic L u)
    (hdiv : ∀ x, div3D u x = 0) :
    ∫ x in periodicCube 3 L, ⟪convect3D u u x, u x⟫_ℝ = 0 := by
  let q : Vec3 → ℝ := fun y ↦ ⟪u y, u y⟫_ℝ
  have hq_c1 : ContDiff ℝ 1 q := hu.inner ℝ hu
  have hq_per : IsCoordPeriodic L q := hu_per.inner hu_per
  have hibp := integral_inner_grad3D_periodicCube hL hq_c1 hu hq_per hu_per
  simp only [hdiv, mul_zero, integral_zero, neg_zero] at hibp
  have hpt (x : Vec3) : ⟪convect3D u u x, u x⟫_ℝ = (1 / 2 : ℝ) * ⟪grad3D q x, u x⟫_ℝ := by
    have hc := curl_cross_self_eq_convect_sub_half_grad_norm_sq (hu.differentiable one_ne_zero x)
    have horth : ⟪cross3D (curl3D u x) (u x), u x⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact inner_cross3D_right _ _
    rw [hc, inner_sub_left, inner_smul_left] at horth
    simp only [q, conj_trivial] at horth ⊢
    linarith
  simp_rw [hpt, integral_const_mul, hibp, mul_zero]

/-- **Conservation of total energy**: for any classical $C^1$ spatially $L$-periodic solution
$(v, B, p)$ of Ideal MHD (`0 ≤ L`), $\mathcal{E}_{(v, B)}(t_1) = \mathcal{E}_{(v, B)}(t_2)$ for
all $t_1, t_2 \in \mathbb{R}$. -/
theorem IsClassicalIdealMHD.totalEnergy_eq {L : ℝ} (hL : 0 ≤ L)
    {v B : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (h : IsClassicalIdealMHD L v B p) (t₁ t₂ : ℝ) :
    totalEnergy L v B t₁ = totalEnergy L v B t₂ := by
  rcases h with ⟨⟨hv, hB, hdiv_v, hdiv_B, hind⟩, hp, hv_per, hB_per, hp_per, hmom⟩
  let f : Vec3 → ℝ → ℝ := fun x t ↦ ⟪v x t, v x t⟫_ℝ + ⟪B x t, B x t⟫_ℝ
  have hf_eq (x : Vec3) (t : ℝ) : ‖v x t‖ ^ 2 + ‖B x t‖ ^ 2 = f x t := by
    simp [f]
  simp_rw [totalEnergy_apply, hf_eq]
  refine PDE.integral_periodicCube_eq_const_of_deriv_eq_zero isOpen_univ convex_univ
    ((hv.inner ℝ hv).add (hB.inner ℝ hB)).contDiffOn (fun t _ ↦ ?_) trivial trivial
  have hderiv_pt (x : Vec3) :
      deriv (fun s ↦ f x s) t =
        2 * (⟪timeDeriv v x t, v x t⟫_ℝ + ⟪timeDeriv B x t, B x t⟫_ℝ) := by
    have hdv := hasDerivAt_timeSlice hv x t
    have hdB := hasDerivAt_timeSlice hB x t
    have hf_fun : (fun s ↦ f x s) =
        (fun s ↦ ⟪v x s, v x s⟫_ℝ) + fun s ↦ ⟪B x s, B x s⟫_ℝ := rfl
    have hd := ((hdv.inner ℝ hdv).add (hdB.inner ℝ hdB)).deriv
    rw [hf_fun, hd, real_inner_comm (v x t), real_inner_comm (B x t)]
    ring
  simp_rw [hderiv_pt, integral_const_mul]
  suffices hzero : ∫ x in periodicCube 3 L,
      (⟪timeDeriv v x t, v x t⟫_ℝ + ⟪timeDeriv B x t, B x t⟫_ℝ) = 0 by
    rw [hzero, mul_zero]
  have hv_t : ContDiff ℝ 1 (fun x ↦ v x t) := contDiff_spaceSlice hv t
  have hB_t : ContDiff ℝ 1 (fun x ↦ B x t) := contDiff_spaceSlice hB t
  have hp_t : ContDiff ℝ 1 (fun x ↦ p x t) := contDiff_spaceSlice hp t
  have hcross_t : ContDiff ℝ 1 (fun x ↦ cross3D (B x t) (v x t)) := contDiff_cross3D hB_t hv_t
  have hibp_curl := integral_inner_curl3D_periodicCube hL hcross_t hB_t
    ((hB_per t).comp₂ (hv_per t) cross3D) (hB_per t)
  have hibp_p := integral_inner_grad3D_periodicCube hL hp_t hv_t (hp_per t) (hv_per t)
  simp only [hdiv_v _ t, mul_zero, integral_zero, neg_zero] at hibp_p
  have hibp_Bnorm := integral_inner_grad3D_periodicCube hL (hB_t.inner ℝ hB_t) hv_t
    ((hB_per t).inner (hB_per t)) (hv_per t)
  simp only [hdiv_v _ t, mul_zero, integral_zero, neg_zero] at hibp_Bnorm
  have hconv_v := integral_inner_convect_self_eq_zero hL hv_t (hv_per t) (fun x ↦ hdiv_v x t)
  have htriple (x : Vec3) :
      ⟪cross3D (B x t) (v x t), curl3D (fun y ↦ B y t) x⟫_ℝ =
        ⟪convect3D (fun y ↦ B y t) (fun y ↦ B y t) x, v x t⟫_ℝ -
          (1 / 2 : ℝ) * ⟪grad3D (fun y ↦ ⟪B y t, B y t⟫_ℝ) x, v x t⟫_ℝ := by
    have hcyc : ⟪cross3D (B x t) (v x t), curl3D (fun y ↦ B y t) x⟫_ℝ =
        ⟪cross3D (curl3D (fun y ↦ B y t) x) (B x t), v x t⟫_ℝ := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]
      ring
    rw [hcyc, curl_cross_self_eq_convect_sub_half_grad_norm_sq (hB_t.differentiable one_ne_zero x),
      inner_sub_left, inner_smul_left]
    simp
  have hpt_mom (x : Vec3) :
      ⟪timeDeriv v x t, v x t⟫_ℝ =
        -⟪convect3D (fun y ↦ v y t) (fun y ↦ v y t) x, v x t⟫_ℝ -
          ⟪grad3D (fun y ↦ p y t) x, v x t⟫_ℝ +
          ⟪convect3D (fun y ↦ B y t) (fun y ↦ B y t) x, v x t⟫_ℝ := by
    have hm : timeDeriv v x t =
        -convect3D (fun y ↦ v y t) (fun y ↦ v y t) x -
          grad3D (fun y ↦ p y t) x +
          convect3D (fun y ↦ B y t) (fun y ↦ B y t) x := by
      ext i
      have hi := congrArg (fun w : Vec3 ↦ w i) (hmom x t)
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply] at hi ⊢
      linarith
    rw [hm, inner_add_left, inner_sub_left, inner_neg_left]
  have hpt_ind (x : Vec3) :
      ⟪timeDeriv B x t, B x t⟫_ℝ = -⟪curl3D (fun y ↦ cross3D (B y t) (v y t)) x, B x t⟫_ℝ := by
    have hi : timeDeriv B x t = -curl3D (fun y ↦ cross3D (B y t) (v y t)) x :=
      eq_neg_of_add_eq_zero_left (hind x t)
    rw [hi, inner_neg_left]
  let g₁ : Vec3 → ℝ := fun x ↦ ⟪convect3D (fun y ↦ v y t) (fun y ↦ v y t) x, v x t⟫_ℝ
  let g₂ : Vec3 → ℝ := fun x ↦ ⟪grad3D (fun y ↦ p y t) x, v x t⟫_ℝ
  let g₃ : Vec3 → ℝ := fun x ↦ ⟪convect3D (fun y ↦ B y t) (fun y ↦ B y t) x, v x t⟫_ℝ
  let g₄ : Vec3 → ℝ := fun x ↦ ⟪curl3D (fun y ↦ cross3D (B y t) (v y t)) x, B x t⟫_ℝ
  have hint_vv : IntegrableOn g₁ (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) (continuous_convect3D_of_contDiff hv_t.continuous hv_t)
        hv_t.continuous).continuousOn
  have hint_pv : IntegrableOn g₂ (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) (continuous_grad3D_of_contDiff hp_t) hv_t.continuous).continuousOn
  have hint_BBv : IntegrableOn g₃ (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) (continuous_convect3D_of_contDiff hB_t.continuous hB_t)
        hv_t.continuous).continuousOn
  have hint_curl : IntegrableOn g₄ (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) (continuous_curl3D_of_contDiff hcross_t)
        hB_t.continuous).continuousOn
  have hint_Bn := PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
    (Continuous.inner (𝕜 := ℝ) (continuous_grad3D_of_contDiff (hB_t.inner ℝ hB_t))
      hv_t.continuous).continuousOn
  have hcurl_eval :
      ∫ x in periodicCube 3 L, ⟪cross3D (B x t) (v x t), curl3D (fun y ↦ B y t) x⟫_ℝ =
        ∫ x in periodicCube 3 L, g₃ x := by
    simp_rw [htriple]
    exact (integral_sub hint_BBv (hint_Bn.const_mul (1 / 2))).trans
      (by rw [integral_const_mul, hibp_Bnorm]; ring)
  have h1 : ∫ x in periodicCube 3 L, (g₃ - g₄) x = 0 :=
    (integral_sub hint_BBv hint_curl).trans
      (by dsimp [g₄]; rw [hibp_curl, hcurl_eval, sub_self])
  have h2 : ∫ x in periodicCube 3 L, (g₁ + g₂) x = 0 :=
    (integral_add hint_vv hint_pv).trans
      (by dsimp [g₁, g₂]; rw [hconv_v, hibp_p, add_zero])
  have hcongr : ∫ x in periodicCube 3 L,
      (⟪timeDeriv v x t, v x t⟫_ℝ + ⟪timeDeriv B x t, B x t⟫_ℝ) =
      ∫ x in periodicCube 3 L, ((g₃ - g₄) x - (g₁ + g₂) x) := by
    refine setIntegral_congr_fun (PDE.measurableSet_periodicCube 3 L) fun x _ ↦ ?_
    dsimp [g₁, g₂, g₃, g₄]
    rw [hpt_mom, hpt_ind]
    ring
  rw [hcongr]
  exact (integral_sub (hint_BBv.sub hint_curl) (hint_vv.add hint_pv)).trans
    (by rw [h1, h2, sub_self])

/-- **Conservation of cross-helicity**: for any classical $C^1$ spatially $L$-periodic solution
$(v, B, p)$ of Ideal MHD (`0 ≤ L`), $\mathcal{H}^\times_{(v, B)}(t_1) =
\mathcal{H}^\times_{(v, B)}(t_2)$ for all $t_1, t_2 \in \mathbb{R}$. -/
theorem IsClassicalIdealMHD.crossHelicity_eq {L : ℝ} (hL : 0 ≤ L)
    {v B : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (h : IsClassicalIdealMHD L v B p) (t₁ t₂ : ℝ) :
    crossHelicity L v B t₁ = crossHelicity L v B t₂ := by
  rcases h with ⟨⟨hv, hB, hdiv_v, hdiv_B, hind⟩, hp, hv_per, hB_per, hp_per, hmom⟩
  refine PDE.integral_periodicCube_eq_const_of_deriv_eq_zero
    (f := fun x t ↦ ⟪B x t, v x t⟫_ℝ) isOpen_univ convex_univ
    (hB.inner ℝ hv).contDiffOn (fun t _ ↦ ?_) trivial trivial
  have hderiv_pt (x : Vec3) :
      deriv (fun s ↦ ⟪B x s, v x s⟫_ℝ) t =
        ⟪timeDeriv B x t, v x t⟫_ℝ + ⟪B x t, timeDeriv v x t⟫_ℝ := by
    rw [add_comm]
    exact ((hasDerivAt_timeSlice hB x t).inner ℝ (hasDerivAt_timeSlice hv x t)).deriv
  simp_rw [hderiv_pt]
  have hv_t : ContDiff ℝ 1 (fun x ↦ v x t) := contDiff_spaceSlice hv t
  have hB_t : ContDiff ℝ 1 (fun x ↦ B x t) := contDiff_spaceSlice hB t
  have hp_t : ContDiff ℝ 1 (fun x ↦ p x t) := contDiff_spaceSlice hp t
  have hcross_t : ContDiff ℝ 1 (fun x ↦ cross3D (B x t) (v x t)) := contDiff_cross3D hB_t hv_t
  have hibp_curl := integral_inner_curl3D_periodicCube hL hcross_t hv_t
    ((hB_per t).comp₂ (hv_per t) cross3D) (hv_per t)
  have hibp_p := integral_inner_grad3D_periodicCube hL hp_t hB_t (hp_per t) (hB_per t)
  simp only [hdiv_B _ t, mul_zero, integral_zero, neg_zero] at hibp_p
  have hibp_vnorm := integral_inner_grad3D_periodicCube hL (hv_t.inner ℝ hv_t) hB_t
    ((hv_per t).inner (hv_per t)) (hB_per t)
  simp only [hdiv_B _ t, mul_zero, integral_zero, neg_zero] at hibp_vnorm
  have hconv_B := integral_inner_convect_self_eq_zero hL hB_t (hB_per t) (fun x ↦ hdiv_B x t)
  have htriple (x : Vec3) :
      ⟪cross3D (B x t) (v x t), curl3D (fun y ↦ v y t) x⟫_ℝ =
        -⟪convect3D (fun y ↦ v y t) (fun y ↦ v y t) x, B x t⟫_ℝ +
          (1 / 2 : ℝ) * ⟪grad3D (fun y ↦ ⟪v y t, v y t⟫_ℝ) x, B x t⟫_ℝ := by
    have hcyc : ⟪cross3D (B x t) (v x t), curl3D (fun y ↦ v y t) x⟫_ℝ =
        -⟪cross3D (curl3D (fun y ↦ v y t) x) (v x t), B x t⟫_ℝ := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]
      ring
    rw [hcyc, curl_cross_self_eq_convect_sub_half_grad_norm_sq (hv_t.differentiable one_ne_zero x),
      inner_sub_left, inner_smul_left]
    simp; ring
  have hpt_mom (x : Vec3) :
      ⟪B x t, timeDeriv v x t⟫_ℝ =
        -⟪convect3D (fun y ↦ v y t) (fun y ↦ v y t) x, B x t⟫_ℝ -
          ⟪grad3D (fun y ↦ p y t) x, B x t⟫_ℝ +
          ⟪convect3D (fun y ↦ B y t) (fun y ↦ B y t) x, B x t⟫_ℝ := by
    have hm : timeDeriv v x t =
        -convect3D (fun y ↦ v y t) (fun y ↦ v y t) x -
          grad3D (fun y ↦ p y t) x +
          convect3D (fun y ↦ B y t) (fun y ↦ B y t) x := by
      ext i
      have hi := congrArg (fun w : Vec3 ↦ w i) (hmom x t)
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply] at hi ⊢
      linarith
    rw [hm, real_inner_comm, inner_add_left, inner_sub_left, inner_neg_left]
  have hpt_ind (x : Vec3) :
      ⟪timeDeriv B x t, v x t⟫_ℝ = -⟪curl3D (fun y ↦ cross3D (B y t) (v y t)) x, v x t⟫_ℝ := by
    have hi : timeDeriv B x t = -curl3D (fun y ↦ cross3D (B y t) (v y t)) x :=
      eq_neg_of_add_eq_zero_left (hind x t)
    rw [hi, inner_neg_left]
  let q₁ : Vec3 → ℝ := fun x ↦ ⟪convect3D (fun y ↦ v y t) (fun y ↦ v y t) x, B x t⟫_ℝ
  let q₂ : Vec3 → ℝ := fun x ↦ ⟪grad3D (fun y ↦ p y t) x, B x t⟫_ℝ
  let q₃ : Vec3 → ℝ := fun x ↦ ⟪convect3D (fun y ↦ B y t) (fun y ↦ B y t) x, B x t⟫_ℝ
  let q₄ : Vec3 → ℝ := fun x ↦ ⟪curl3D (fun y ↦ cross3D (B y t) (v y t)) x, v x t⟫_ℝ
  let q₅ : Vec3 → ℝ := fun x ↦ ⟪grad3D (fun y ↦ ⟪v y t, v y t⟫_ℝ) x, B x t⟫_ℝ
  have hint_vvB : IntegrableOn q₁ (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) (continuous_convect3D_of_contDiff hv_t.continuous hv_t)
        hB_t.continuous).continuousOn
  have hint_pB : IntegrableOn q₂ (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) (continuous_grad3D_of_contDiff hp_t) hB_t.continuous).continuousOn
  have hint_BBB : IntegrableOn q₃ (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) (continuous_convect3D_of_contDiff hB_t.continuous hB_t)
        hB_t.continuous).continuousOn
  have hint_curl : IntegrableOn q₄ (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) (continuous_curl3D_of_contDiff hcross_t)
        hv_t.continuous).continuousOn
  have hint_vn : IntegrableOn q₅ (periodicCube 3 L) volume :=
    PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) (continuous_grad3D_of_contDiff (hv_t.inner ℝ hv_t))
        hB_t.continuous).continuousOn
  have hcurl_eval :
      ∫ x in periodicCube 3 L, ⟪cross3D (B x t) (v x t), curl3D (fun y ↦ v y t) x⟫_ℝ =
        -∫ x in periodicCube 3 L, q₁ x := by
    simp_rw [htriple]
    exact (integral_add hint_vvB.neg (hint_vn.const_mul (1 / 2))).trans
      (by dsimp only [Pi.neg_apply]; rw [integral_neg, integral_const_mul]; dsimp [q₅];
          rw [hibp_vnorm]; ring)
  have h1 : ∫ x in periodicCube 3 L, (q₃ - q₄) x = ∫ x in periodicCube 3 L, q₁ x :=
    (integral_sub hint_BBB hint_curl).trans
      (by dsimp [q₃, q₄]; rw [hconv_B, hibp_curl, hcurl_eval]; ring)
  have h2 : ∫ x in periodicCube 3 L, (q₁ + q₂) x = ∫ x in periodicCube 3 L, q₁ x :=
    (integral_add hint_vvB hint_pB).trans
      (by dsimp [q₂]; rw [hibp_p, add_zero])
  have hcongr : ∫ x in periodicCube 3 L,
      (⟪timeDeriv B x t, v x t⟫_ℝ + ⟪B x t, timeDeriv v x t⟫_ℝ) =
      ∫ x in periodicCube 3 L, ((q₃ - q₄) x - (q₁ + q₂) x) := by
    refine setIntegral_congr_fun (PDE.measurableSet_periodicCube 3 L) fun x _ ↦ ?_
    dsimp [q₁, q₂, q₃, q₄]
    rw [hpt_ind, hpt_mom]
    ring
  rw [hcongr]
  exact (integral_sub (hint_BBB.sub hint_curl) (hint_vvB.add hint_pB)).trans
    (by rw [h1, h2, sub_self])

/-- Every classical $C^1$ $L$-periodic curl potential `curl3D A = b` (`0 ≤ L`) is a weak curl
potential `IsWeakCurlPotential3D L b A`. -/
theorem isWeakCurlPotential3D_of_curl3D_eq {L : ℝ} (hL : 0 ≤ L) {b A : Vec3 → Vec3}
    (hA : ContDiff ℝ 1 A) (hA_per : IsCoordPeriodic L A)
    (hcurl : ∀ x, curl3D A x = b x) :
    IsWeakCurlPotential3D L b A := by
  refine ⟨hA.continuous, hA_per, fun φ hφ hφ_per ↦ ?_⟩
  rw [← integral_inner_curl3D_periodicCube hL hA hφ hA_per hφ_per]
  simp_rw [hcurl]

/-- **Gauge invariance of magnetic helicity**: if $A_1$ and $A_2$ are continuous fields differing
by a $C^1$ $L$-periodic gradient $A_1 - A_2 = \nabla \chi$ and $b$ is continuous and weakly
divergence-free on `periodicCube 3 L`, then $\mathcal{H}_B(A_1) = \mathcal{H}_B(A_2)$. -/
theorem magneticHelicitySlice_eq_of_sub_eq_grad3D {L : ℝ} {A₁ A₂ b : Vec3 → Vec3}
    {χ : Vec3 → ℝ} (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) (hb : Continuous b)
    (hχ : ContDiff ℝ 1 χ) (hχ_per : IsCoordPeriodic L χ)
    (hdiv_b : ∀ ψ : Vec3 → ℝ, ContDiff ℝ 1 ψ → IsCoordPeriodic L ψ →
      ∫ x in periodicCube 3 L, ⟪b x, grad3D ψ x⟫_ℝ = 0)
    (hgauge : ∀ x, A₁ x - A₂ x = grad3D χ x) :
    magneticHelicitySlice L A₁ b = magneticHelicitySlice L A₂ b := by
  have hint1 := PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
    (Continuous.inner (𝕜 := ℝ) hA₁ hb).continuousOn
  have hint2 := PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
    (Continuous.inner (𝕜 := ℝ) hA₂ hb).continuousOn
  rw [magneticHelicitySlice_apply, magneticHelicitySlice_apply, ← sub_eq_zero,
    ← integral_sub hint1 hint2]
  have heq : (fun x ↦ ⟪A₁ x, b x⟫_ℝ - ⟪A₂ x, b x⟫_ℝ) = fun x ↦ ⟪b x, grad3D χ x⟫_ℝ := by
    ext x
    rw [← inner_sub_left, hgauge x, real_inner_comm]
  rw [heq]
  exact hdiv_b χ hχ hχ_per

/-! ### 6. Stationary Beltrami Ideal MHD Witness -/

/-- Stationary $2\pi$-periodic Beltrami magnetic field
$B(x, t) = (\sin x_2, \cos x_2, 0)$ on $\mathbb{R}^3 \times \mathbb{R}$. -/
def beltramiMagneticField (x : Vec3) (_t : ℝ) : Vec3 :=
  WithLp.toLp 2 ![Real.sin (x 2), Real.cos (x 2), 0]

lemma beltramiMagneticField_def (x : Vec3) (t : ℝ) :
    beltramiMagneticField x t = WithLp.toLp 2 ![Real.sin (x 2), Real.cos (x 2), 0] := by rfl

@[simp, grind =] lemma beltramiMagneticField_apply_zero (x : Vec3) (t : ℝ) :
    beltramiMagneticField x t 0 = Real.sin (x 2) := by rfl

@[simp, grind =] lemma beltramiMagneticField_apply_one (x : Vec3) (t : ℝ) :
    beltramiMagneticField x t 1 = Real.cos (x 2) := by rfl

@[simp, grind =] lemma beltramiMagneticField_apply_two (x : Vec3) (t : ℝ) :
    beltramiMagneticField x t 2 = 0 := by rfl

/-- Stationary Beltrami Ideal MHD witness on `[0, 2π]³`: $(v = 0, B = \mathrm{beltrami}, p = 0)$
is a classical $2\pi$-periodic solution of Ideal MHD, is its own weak curl potential, and has
strictly positive magnetic helicity $(2\pi)^3 > 0$. -/
theorem beltrami_classicalIdealMHD_witness :
    IsClassicalIdealMHD (2 * Real.pi) (fun _ _ ↦ 0) beltramiMagneticField (fun _ _ ↦ 0) ∧
    IsWeakCurlPotential3D (2 * Real.pi)
      (fun x ↦ beltramiMagneticField x 0) (fun x ↦ beltramiMagneticField x 0) ∧
    magneticHelicitySlice (2 * Real.pi)
      (fun x ↦ beltramiMagneticField x 0) (fun x ↦ beltramiMagneticField x 0) =
      (2 * Real.pi) ^ 3 ∧
    0 < magneticHelicitySlice (2 * Real.pi)
      (fun x ↦ beltramiMagneticField x 0) (fun x ↦ beltramiMagneticField x 0) := by
  have hhel := curl3D_helical_witness
  have hB_smooth : ContDiff ℝ ∞ (Function.uncurry beltramiMagneticField) := by
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun k ↦ ?_)
    have hx2 : ContDiff ℝ ∞ (fun w : Vec3 × ℝ ↦ w.1 2) :=
      (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
    fin_cases k
    · exact Real.contDiff_sin.comp hx2
    · exact Real.contDiff_cos.comp hx2
    · exact contDiff_const
  have hB_per (t : ℝ) : IsCoordPeriodic (2 * Real.pi) (fun x ↦ beltramiMagneticField x t) := by
    intro i x
    ext k
    fin_cases k <;> fin_cases i <;>
      simp [beltramiMagneticField_def, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hB_conv_zero (x : Vec3) (t : ℝ) :
      convect3D (fun y ↦ beltramiMagneticField y t)
        (fun y ↦ beltramiMagneticField y t) x = 0 := by
    ext i
    rw [convect3D_apply, Fin.sum_univ_three]
    have h2 : beltramiMagneticField x t 2 = 0 := rfl
    have hp0 (j : Fin 2) :
        partialDeriv3D (Fin.castSucc j) (fun y ↦ beltramiMagneticField y t i) x = 0 := by
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.castSucc_zero, beltramiMagneticField_apply_zero]
        have hd := (Real.hasDerivAt_sin (x 2)).hasFDerivAt.comp x
          (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt
        rw [partialDeriv3D_apply]
        change (fderiv ℝ (Real.sin ∘ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ)) x) (basisVec3D 0) = 0
        rw [hd.fderiv]; simp [basisVec3D_apply]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.castSucc_one, beltramiMagneticField_apply_zero]
        have hd := (Real.hasDerivAt_sin (x 2)).hasFDerivAt.comp x
          (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt
        rw [partialDeriv3D_apply]
        change (fderiv ℝ (Real.sin ∘ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ)) x) (basisVec3D 1) = 0
        rw [hd.fderiv]; simp [basisVec3D_apply]
      · simp only [Fin.mk_one, Fin.zero_eta, Fin.castSucc_zero, beltramiMagneticField_apply_one]
        have hd := (Real.hasDerivAt_cos (x 2)).hasFDerivAt.comp x
          (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt
        rw [partialDeriv3D_apply]
        change (fderiv ℝ (Real.cos ∘ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ)) x) (basisVec3D 0) = 0
        rw [hd.fderiv]; simp [basisVec3D_apply]
      · simp only [Fin.mk_one, Fin.castSucc_one, beltramiMagneticField_apply_one]
        have hd := (Real.hasDerivAt_cos (x 2)).hasFDerivAt.comp x
          (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt
        rw [partialDeriv3D_apply]
        change (fderiv ℝ (Real.cos ∘ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ)) x) (basisVec3D 1) = 0
        rw [hd.fderiv]; simp [basisVec3D_apply]
      · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.castSucc_zero,
          beltramiMagneticField_apply_two]
        rw [partialDeriv3D_const]; rfl
      · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.castSucc_one,
          beltramiMagneticField_apply_two]
        rw [partialDeriv3D_const]; rfl
    have h0 := hp0 0
    have h1 := hp0 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
    rw [h0, h1, h2]; simp
  have hB_c1 : ContDiff ℝ 1 (Function.uncurry beltramiMagneticField) :=
    hB_smooth.of_le (by simp)
  have hclass : IsClassicalIdealMHD (2 * Real.pi)
      (fun _ _ ↦ 0) beltramiMagneticField (fun _ _ ↦ 0) := by
    refine ⟨⟨contDiff_const, hB_c1, ?_, ?_, ?_⟩, contDiff_const,
      fun _ ↦ isCoordPeriodic_const _ 0, hB_per, fun _ ↦ isCoordPeriodic_const _ 0, ?_⟩
    · intro x _; simp [div3D_apply]
    · intro x _; exact hhel.2.1 x
    · intro x t
      have hdt : timeDeriv beltramiMagneticField x t = 0 := timeDeriv_const _ x t
      have hcr : (fun y ↦ cross3D (beltramiMagneticField y t) 0) = fun _ ↦ 0 := by
        ext y k; simp
      have hc0 : curl3D (fun _ : Vec3 ↦ (0 : Vec3)) x = 0 := by
        ext k; fin_cases k <;> simp [curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
      rw [hdt, hcr, hc0, add_zero]
    · intro x t
      have hdt : timeDeriv (fun _ _ ↦ (0 : Vec3)) x t = 0 := timeDeriv_const _ x t
      have hcv0 : convect3D (fun _ ↦ (0 : Vec3)) (fun _ ↦ (0 : Vec3)) x = 0 := by
        ext k; simp [convect3D_apply]
      have hgr0 : grad3D (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := by
        ext k; simp [grad3D_apply]
      rw [hdt, hcv0, hgr0, hB_conv_zero x t]; simp
  have hL_nonneg : 0 ≤ 2 * Real.pi := by positivity
  have hpot : IsWeakCurlPotential3D (2 * Real.pi)
      (fun x ↦ beltramiMagneticField x 0) (fun x ↦ beltramiMagneticField x 0) :=
    isWeakCurlPotential3D_of_curl3D_eq hL_nonneg
      (contDiff_spaceSlice hB_c1 0) (hB_per 0) hhel.1
  have hhel_val : magneticHelicitySlice (2 * Real.pi)
      (fun x ↦ beltramiMagneticField x 0) (fun x ↦ beltramiMagneticField x 0) =
      (2 * Real.pi) ^ 3 := by
    rw [magneticHelicitySlice_apply]
    have hnorm1 : (fun x : Vec3 ↦ ⟪beltramiMagneticField x 0, beltramiMagneticField x 0⟫_ℝ) =
        fun _ ↦ (1 : ℝ) := by
      ext x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, beltramiMagneticField_apply_zero,
        beltramiMagneticField_apply_one, beltramiMagneticField_apply_two, mul_zero, add_zero]
      have hsq := Real.sin_sq_add_cos_sq (x 2)
      linarith [sq (Real.sin (x 2)), sq (Real.cos (x 2))]
    rw [hnorm1, setIntegral_const, smul_eq_mul, mul_one,
      PDE.volume_real_periodicCube (d := 3) hL_nonneg]
  refine ⟨hclass, hpot, hhel_val, ?_⟩
  rw [hhel_val]
  positivity

end IdealMHD
