module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-!
# Galilean Group Geometry, Anisotropic Kinetic Cylinders, and Hörmander Commutators

This module develops the homogeneous Lie-group and sub-Riemannian phase-space geometry underlying
kinetic partial differential equations of Kolmogorov and Fokker--Planck type on
$\mathbb{R} \times E \times E$, where the coordinates $(t, x, v)$ represent time, position, and
velocity.

## Main declarations

* `KineticGeometry.galileanOne`, `KineticGeometry.galileanMul`, `KineticGeometry.galileanInv`,
  `KineticGeometry.GalileanGroup`: the non-commutative Galilean translation law
  $(t_1, x_1, v_1) \circ (t_2, x_2, v_2) = (t_1 + t_2, x_1 + x_2 + t_2 v_1, v_1 + v_2)$ and its
  bundled `Group` structure.
* `KineticGeometry.kineticDilation`, `KineticGeometry.pullbackKineticDilation`,
  `KineticGeometry.kineticHomDim`, `KineticGeometry.kineticCriticalExp`: the anisotropic kinetic
  scaling $\delta_r(t, x, v) = (r^2 t, r^3 x, r v)$, its compatibility with Galilean
  multiplication, the homogeneous dimension $2 + 4n$, and the critical Sobolev gain exponent
  $\kappa = 1 + \frac{1}{2n}$.
* `KineticGeometry.measurePreserving_galileanLeftMul`,
  `KineticGeometry.measurePreserving_galileanRightMul`,
  `KineticGeometry.volume_image_kineticDilation`: Lebesgue measure invariance under left and right
  Galilean translations and exact $r^{2+4n}$ homogeneous volume scaling on
  $\mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^n$.
* `KineticGeometry.kineticCylBack`, `KineticGeometry.kineticCylFwd`,
  `KineticGeometry.kineticCylSymm`, `KineticGeometry.isoKineticCylBack`,
  `KineticGeometry.isoKineticCylFwd`, `KineticGeometry.isoKineticCylSymm`: backward, forward, and
  two-sided sheared kinetic cylinders, their Galilean group and dilation characterizations,
  openness, boundedness, and exact positive finite Lebesgue volume.
* `KineticGeometry.kineticQuasiDist`, `KineticGeometry.IsKineticHolderWith`,
  `KineticGeometry.MemKineticHolder`, `KineticGeometry.kineticHolderSeminorm`: the Galilean
  left-invariant, dilation-$1$-homogeneous kinetic quasi-distance
  $d_{\mathrm{kin}}((t,x,v),(s,y,w)) = \|x - y - (t - s)v\|^{1/3} + \|v - w\| + |t - s|^{1/2}$
  and the homogeneous kinetic Hölder seminorm $[f]_{\dot{C}^\alpha_{\mathrm{kin}}(Q)}$.
* `KineticGeometry.kineticTransportOp`, `KineticGeometry.velDirectionalOp`,
  `KineticGeometry.posDirectionalOp`, `KineticGeometry.hormander_commutator_vel_transport`,
  `KineticGeometry.span_hormander_kinetic_directions`: the free-transport operator
  $X_0 = \partial_t + v \cdot \nabla_x$, directional velocity and position derivatives, the exact
  Hörmander commutator identity $[w \cdot \nabla_v, \partial_t + v \cdot \nabla_x] f = w \cdot
  \nabla_x f$, and full tangent-space generation at every phase-space point.

## References

* A. N. Kolmogorov, *Zufällige Bewegungen (zur Theorie der Brownschen Bewegung)*, Ann. of Math.
  (2) 35 (1934), 116--117.
* L. Hörmander, *Hypoelliptic second order differential equations*, Acta Math. 119 (1967),
  147--171.
* E. Lanconelli and S. Polidoro, *On a class of hypoelliptic evolution operators*, Rend. Sem. Mat.
  Univ. Politec. Torino 52 (1994), 29--63.
* F. Golse, C. Imbert, C. Mouhot, and A. F. Vasseur, *Harnack inequality for kinetic
  Fokker--Planck equations with rough coefficients and application to the Landau equation*, Ann.
  Sc. Norm. Super. Pisa Cl. Sci. (5) 19 (2019), 253--295.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Pointwise Topology

namespace KineticGeometry

universe u

/-! ### 1. Galilean Phase-Space Group and Anisotropic Dilation -/

section GalileanZero

variable {E : Type u} [Zero E]

/-- Identity element $(0, 0, 0)$ of the Galilean phase-space group on
$\mathbb{R} \times E \times E$. -/
def galileanOne : ℝ × E × E := (0, 0, 0)

/-- Definitional unfolding of `galileanOne`. -/
theorem galileanOne_def : (galileanOne : ℝ × E × E) = (0, 0, 0) := (rfl)

@[simp] theorem galileanOne_fst : (galileanOne : ℝ × E × E).1 = 0 := (rfl)

@[simp] theorem galileanOne_snd_fst : (galileanOne : ℝ × E × E).2.1 = 0 := (rfl)

@[simp] theorem galileanOne_snd_snd : (galileanOne : ℝ × E × E).2.2 = 0 := (rfl)

end GalileanZero

section GalileanGroupCarrier

/-- Bundled carrier equipping $\mathbb{R} \times E \times E$ with its non-commutative Galilean
`Group` instance without polluting the standard Cartesian product type. -/
@[ext]
structure GalileanGroup (E : Type u) where
  /-- Underlying phase-space triple $(t, x, v)$. -/
  toTriple : ℝ × E × E

/-- Equivalence between `GalileanGroup E` and the phase-space product `ℝ × E × E`. -/
def GalileanGroup.equivProd (E : Type u) : GalileanGroup E ≃ ℝ × E × E where
  toFun := GalileanGroup.toTriple
  invFun := GalileanGroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem GalileanGroup.equivProd_apply {E : Type u} (g : GalileanGroup E) :
    GalileanGroup.equivProd E g = g.toTriple := (rfl)

@[simp] theorem GalileanGroup.equivProd_symm_apply {E : Type u} (z : ℝ × E × E) :
    (GalileanGroup.equivProd E).symm z = ⟨z⟩ := (rfl)

end GalileanGroupCarrier

section GalileanAlgebra

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Non-commutative Galilean group law on $\mathbb{R} \times E \times E$:
$(t_1, x_1, v_1) \circ (t_2, x_2, v_2) = (t_1 + t_2, x_1 + x_2 + t_2 \cdot v_1, v_1 + v_2)$. -/
def galileanMul (z₁ z₂ : ℝ × E × E) : ℝ × E × E :=
  (z₁.1 + z₂.1, z₁.2.1 + z₂.2.1 + z₂.1 • z₁.2.2, z₁.2.2 + z₂.2.2)

/-- Definitional unfolding of `galileanMul`. -/
theorem galileanMul_def (z₁ z₂ : ℝ × E × E) :
    galileanMul z₁ z₂ = (z₁.1 + z₂.1, z₁.2.1 + z₂.2.1 + z₂.1 • z₁.2.2, z₁.2.2 + z₂.2.2) := (rfl)

@[simp] theorem galileanMul_fst (z₁ z₂ : ℝ × E × E) :
    (galileanMul z₁ z₂).1 = z₁.1 + z₂.1 := (rfl)

@[simp] theorem galileanMul_pos (z₁ z₂ : ℝ × E × E) :
    (galileanMul z₁ z₂).2.1 = z₁.2.1 + z₂.2.1 + z₂.1 • z₁.2.2 := (rfl)

@[simp] theorem galileanMul_vel (z₁ z₂ : ℝ × E × E) :
    (galileanMul z₁ z₂).2.2 = z₁.2.2 + z₂.2.2 := (rfl)

/-- Inverse $(t, x, v)^{-1} = (-t, -x + t \cdot v, -v)$ for the Galilean law on
$\mathbb{R} \times E \times E$. -/
def galileanInv (z : ℝ × E × E) : ℝ × E × E :=
  (-z.1, -z.2.1 + z.1 • z.2.2, -z.2.2)

/-- Definitional unfolding of `galileanInv`. -/
theorem galileanInv_def (z : ℝ × E × E) :
    galileanInv z = (-z.1, -z.2.1 + z.1 • z.2.2, -z.2.2) := (rfl)

@[simp] theorem galileanInv_fst (z : ℝ × E × E) : (galileanInv z).1 = -z.1 := (rfl)

@[simp] theorem galileanInv_pos (z : ℝ × E × E) :
    (galileanInv z).2.1 = -z.2.1 + z.1 • z.2.2 := (rfl)

@[simp] theorem galileanInv_vel (z : ℝ × E × E) : (galileanInv z).2.2 = -z.2.2 := (rfl)

/-- Associativity of the Galilean multiplication on $\mathbb{R} \times E \times E$. -/
theorem galileanMul_assoc (z₁ z₂ z₃ : ℝ × E × E) :
    galileanMul (galileanMul z₁ z₂) z₃ = galileanMul z₁ (galileanMul z₂ z₃) := by
  ext
  · simp [galileanMul, add_assoc]
  · simp [galileanMul, add_smul, smul_add]
    abel
  · simp [galileanMul, add_assoc]

/-- Left identity property for `galileanOne`. -/
@[simp] theorem galileanOne_galileanMul (z : ℝ × E × E) :
    galileanMul galileanOne z = z := by
  ext <;> simp [galileanMul, galileanOne]

/-- Right identity property for `galileanOne`. -/
@[simp] theorem galileanMul_galileanOne (z : ℝ × E × E) :
    galileanMul z galileanOne = z := by
  ext <;> simp [galileanMul, galileanOne]

/-- Left inverse property $z^{-1} \circ z = (0, 0, 0)$ for the Galilean group law. -/
@[simp] theorem galileanInv_galileanMul (z : ℝ × E × E) :
    galileanMul (galileanInv z) z = galileanOne := by
  ext
  · simp [galileanMul, galileanInv, galileanOne]
  · simp [galileanMul, galileanInv, galileanOne]
  · simp [galileanMul, galileanInv, galileanOne]

/-- Right inverse property $z \circ z^{-1} = (0, 0, 0)$ for the Galilean group law. -/
@[simp] theorem galileanMul_galileanInv (z : ℝ × E × E) :
    galileanMul z (galileanInv z) = galileanOne := by
  ext
  · simp [galileanMul, galileanInv, galileanOne]
  · simp [galileanMul, galileanInv, galileanOne]
  · simp [galileanMul, galileanInv, galileanOne]

/-- Involution property $(z^{-1})^{-1} = z$ for `galileanInv`. -/
@[simp] theorem galileanInv_galileanInv (z : ℝ × E × E) :
    galileanInv (galileanInv z) = z := by
  ext <;> simp [galileanInv]

/-- Non-commutativity of the Galilean law whenever the velocity space $E$ has a nonzero vector. -/
theorem exists_galileanMul_ne_comm (hE : ∃ v : E, v ≠ 0) :
    ∃ z₁ z₂ : ℝ × E × E, galileanMul z₁ z₂ ≠ galileanMul z₂ z₁ := by
  rcases hE with ⟨v, hv⟩
  refine ⟨(0, 0, v), (1, 0, 0), fun h ↦ hv ?_⟩
  have hx := congrArg (fun p : ℝ × E × E ↦ p.2.1) h
  simpa [galileanMul] using hx

/-- The Galilean `Group` structure on `GalileanGroup E`. -/
instance instGroupGalileanGroup : Group (GalileanGroup E) where
  mul a b := ⟨galileanMul a.toTriple b.toTriple⟩
  one := ⟨galileanOne⟩
  inv a := ⟨galileanInv a.toTriple⟩
  mul_assoc a b c := GalileanGroup.ext (galileanMul_assoc a.toTriple b.toTriple c.toTriple)
  one_mul a := GalileanGroup.ext (galileanOne_galileanMul a.toTriple)
  mul_one a := GalileanGroup.ext (galileanMul_galileanOne a.toTriple)
  inv_mul_cancel a := GalileanGroup.ext (galileanInv_galileanMul a.toTriple)

@[simp] theorem GalileanGroup.toTriple_one :
    (1 : GalileanGroup E).toTriple = galileanOne := (rfl)

@[simp] theorem GalileanGroup.toTriple_mul (a b : GalileanGroup E) :
    (a * b).toTriple = galileanMul a.toTriple b.toTriple := (rfl)

@[simp] theorem GalileanGroup.toTriple_inv (a : GalileanGroup E) :
    a⁻¹.toTriple = galileanInv a.toTriple := (rfl)

/-- Anisotropic kinetic dilation $\delta_r(t, x, v) = (r^2 t, r^3 \cdot x, r \cdot v)$. -/
def kineticDilation (r : ℝ) (z : ℝ × E × E) : ℝ × E × E :=
  (r ^ 2 * z.1, (r ^ 3) • z.2.1, r • z.2.2)

/-- Definitional unfolding of `kineticDilation`. -/
theorem kineticDilation_def (r : ℝ) (z : ℝ × E × E) :
    kineticDilation r z = (r ^ 2 * z.1, (r ^ 3) • z.2.1, r • z.2.2) := (rfl)

@[simp] theorem kineticDilation_fst (r : ℝ) (z : ℝ × E × E) :
    (kineticDilation r z).1 = r ^ 2 * z.1 := (rfl)

@[simp] theorem kineticDilation_pos (r : ℝ) (z : ℝ × E × E) :
    (kineticDilation r z).2.1 = (r ^ 3) • z.2.1 := (rfl)

@[simp] theorem kineticDilation_vel (r : ℝ) (z : ℝ × E × E) :
    (kineticDilation r z).2.2 = r • z.2.2 := (rfl)

/-- Functional pullback $[\delta_r f](t, x, v) = f(r^2 t, r^3 x, r v)$ along kinetic dilation. -/
def pullbackKineticDilation {α : Type*} (r : ℝ) (f : ℝ × E × E → α) (z : ℝ × E × E) : α :=
  f (kineticDilation r z)

/-- Definitional unfolding of `pullbackKineticDilation`. -/
theorem pullbackKineticDilation_def {α : Type*} (r : ℝ) (f : ℝ × E × E → α) (z : ℝ × E × E) :
    pullbackKineticDilation r f z = f (kineticDilation r z) := (rfl)

@[simp] theorem pullbackKineticDilation_apply {α : Type*} (r : ℝ) (f : ℝ × E × E → α)
    (z : ℝ × E × E) :
    pullbackKineticDilation r f z = f (kineticDilation r z) := (rfl)

@[simp] theorem kineticDilation_one (z : ℝ × E × E) :
    kineticDilation 1 z = z := by
  ext <;> simp [kineticDilation]

@[simp] theorem kineticDilation_galileanOne (r : ℝ) :
    kineticDilation r (galileanOne : ℝ × E × E) = galileanOne := by
  ext <;> simp [kineticDilation, galileanOne]

/-- Multiplicative semigroup law $\delta_{r s} = \delta_r \circ \delta_s$ for kinetic dilations. -/
theorem kineticDilation_mul (r s : ℝ) (z : ℝ × E × E) :
    kineticDilation (r * s) z = kineticDilation r (kineticDilation s z) := by
  ext <;> simp [kineticDilation, mul_pow, mul_assoc, mul_smul]

/-- Kinetic dilation is an endomorphism of the Galilean group law:
$\delta_r(z_1 \circ z_2) = \delta_r(z_1) \circ \delta_r(z_2)$. -/
theorem kineticDilation_galileanMul (r : ℝ) (z₁ z₂ : ℝ × E × E) :
    kineticDilation r (galileanMul z₁ z₂) =
      galileanMul (kineticDilation r z₁) (kineticDilation r z₂) := by
  ext
  · simp [kineticDilation, galileanMul, mul_add]
  · simp only [kineticDilation_pos, galileanMul_pos, kineticDilation_fst, kineticDilation_vel,
      smul_add, smul_smul]
    congr 1
    have hpow : r ^ 3 * z₂.1 = r ^ 2 * z₂.1 * r := by ring
    rw [hpow]
  · simp [kineticDilation, galileanMul, smul_add]

/-- Kinetic dilation commutes with `galileanInv`. -/
theorem kineticDilation_galileanInv (r : ℝ) (z : ℝ × E × E) :
    kineticDilation r (galileanInv z) = galileanInv (kineticDilation r z) := by
  ext
  · simp [kineticDilation, galileanInv]
  · simp only [kineticDilation_pos, galileanInv_pos, kineticDilation_fst, kineticDilation_vel,
      smul_add, smul_neg, smul_smul]
    congr 1
    have hpow : r ^ 3 * z.1 = r ^ 2 * z.1 * r := by ring
    rw [hpow]
  · simp [kineticDilation, galileanInv]

/-- Bundled multiplicative automorphism of `GalileanGroup E` induced by kinetic dilation for
$r \neq 0$. -/
def galileanDilationMulEquiv {r : ℝ} (hr : r ≠ 0) : GalileanGroup E ≃* GalileanGroup E where
  toFun g := ⟨kineticDilation r g.toTriple⟩
  invFun g := ⟨kineticDilation r⁻¹ g.toTriple⟩
  left_inv g := by
    ext1
    dsimp only
    rw [← kineticDilation_mul, inv_mul_cancel₀ hr, kineticDilation_one]
  right_inv g := by
    ext1
    dsimp only
    rw [← kineticDilation_mul, mul_inv_cancel₀ hr, kineticDilation_one]
  map_mul' a b := GalileanGroup.ext (kineticDilation_galileanMul r a.toTriple b.toTriple)

/-- Linear map realizing `kineticDilation r` on $\mathbb{R} \times E \times E$. -/
def kineticDilationLinearMap (r : ℝ) : (ℝ × E × E) →ₗ[ℝ] (ℝ × E × E) :=
  LinearMap.prodMap (r ^ 2 • LinearMap.id)
    (LinearMap.prodMap ((r ^ 3) • LinearMap.id) (r • LinearMap.id))

@[simp] theorem kineticDilationLinearMap_apply (r : ℝ) (z : ℝ × E × E) :
    kineticDilationLinearMap r z = kineticDilation r z := (rfl)

end GalileanAlgebra

section KineticExponents

/-- Homogeneous dimension $Q = 2 + 4n$ of the kinetic phase space $\mathbb{R} \times \mathbb{R}^n
\times \mathbb{R}^n$ under $\delta_r(t, x, v) = (r^2 t, r^3 x, r v)$. -/
def kineticHomDim (n : ℕ) : ℕ := 2 + 4 * n

/-- Definitional unfolding of `kineticHomDim`. -/
theorem kineticHomDim_def (n : ℕ) : kineticHomDim n = 2 + 4 * n := (rfl)

/-- Critical kinetic gain-of-integrability factor $\kappa = 1 + \frac{1}{2n}$, satisfying
$\frac{\kappa}{\kappa - 1} = 2n + 1 = \frac{Q}{2}$ for $n \ge 1$. -/
def kineticCriticalExp (n : ℕ) : ℝ := 1 + 1 / (2 * (n : ℝ))

/-- Definitional unfolding of `kineticCriticalExp`. -/
theorem kineticCriticalExp_def (n : ℕ) :
    kineticCriticalExp n = 1 + 1 / (2 * (n : ℝ)) := (rfl)

/-- Strict inequality $1 < \kappa$ for positive spatial dimension $n \ge 1$. -/
theorem one_lt_kineticCriticalExp {n : ℕ} [NeZero n] : 1 < kineticCriticalExp n := by
  rw [kineticCriticalExp_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  linarith [div_pos zero_lt_one (mul_pos two_pos hn)]

/-- Algebraic identity $\frac{\kappa}{\kappa - 1} = \frac{2 + 4n}{2} = 1 + 2n$ for $n \ge 1$. -/
theorem kineticCriticalExp_div_sub_one {n : ℕ} [NeZero n] :
    kineticCriticalExp n / (kineticCriticalExp n - 1) = 1 + 2 * (n : ℝ) := by
  rw [kineticCriticalExp_def]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn]
  ring

end KineticExponents

/-! ### 2. Euclidean Phase Space, Haar Measure Invariance, and Homogeneous Volume Scaling -/

section PhaseMeasure

/-- Standard Euclidean kinetic phase space $\mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^n$
modeled with `EuclideanSpace ℝ (Fin n)` spatial and velocity coordinates. -/
abbrev KineticPhaseSpace (n : ℕ) : Type :=
  ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

private lemma continuous_galileanLeftMul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : ℝ × E × E) :
    Continuous (galileanMul z₀) := by
  unfold galileanMul
  refine (continuous_const.add continuous_fst).prodMk ?_
  refine ((continuous_const.add (continuous_fst.comp continuous_snd)).add
    (continuous_fst.smul continuous_const)).prodMk
      (continuous_const.add (continuous_snd.comp continuous_snd))

private lemma continuous_galileanRightMul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : ℝ × E × E) :
    Continuous (fun z : ℝ × E × E ↦ galileanMul z z₀) := by
  unfold galileanMul
  refine (continuous_fst.add continuous_const).prodMk ?_
  refine (((continuous_fst.comp continuous_snd).add continuous_const).add
    (continuous_const.smul (continuous_snd.comp continuous_snd))).prodMk
      ((continuous_snd.comp continuous_snd).add continuous_const)

/-- Left Galilean translation $z \mapsto z_0 \circ z$ preserves product Lebesgue measure on
$\mathbb{R} \times E \times E$ for any finite-dimensional real normed space $E$. -/
theorem measurePreserving_galileanLeftMul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (z₀ : ℝ × E × E) :
    MeasurePreserving (galileanMul z₀)
      (volume : Measure (ℝ × E × E)) (volume : Measure (ℝ × E × E)) := by
  have hm_left : Measurable (galileanMul z₀) := (continuous_galileanLeftMul z₀).measurable
  refine ⟨hm_left, ?_⟩
  symm
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  have hm : MeasurableSet (galileanMul z₀ ⁻¹' (A ×ˢ B)) := hm_left (hA.prod hB)
  rw [Measure.map_apply hm_left (hA.prod hB), Measure.volume_eq_prod, Measure.prod_apply hm]
  have hslice : ∀ t : ℝ,
      volume ((Prod.mk t) ⁻¹' (galileanMul z₀ ⁻¹' (A ×ˢ B))) =
        Set.indicator ((fun s ↦ z₀.1 + s) ⁻¹' A) (fun _ ↦ volume B) t := by
    intro t
    by_cases ht : t ∈ (fun s ↦ z₀.1 + s) ⁻¹' A
    · have htA : z₀.1 + t ∈ A := ht
      have h1 : (Prod.mk t) ⁻¹' (galileanMul z₀ ⁻¹' (A ×ˢ B)) =
          (fun xv : E × E ↦ (z₀.2.1 + t • z₀.2.2, z₀.2.2) + xv) ⁻¹' B := by
        ext ⟨x, v⟩
        have heq : z₀.2.1 + x + t • z₀.2.2 = z₀.2.1 + t • z₀.2.2 + x := by abel
        constructor
        · intro h
          simpa [galileanMul, heq] using h.2
        · intro h
          exact ⟨htA, by simpa [galileanMul, heq] using h⟩
      have hmp_ee : MeasurePreserving
          (fun xv : E × E ↦ (z₀.2.1 + t • z₀.2.2, z₀.2.2) + xv) volume volume := by
        change MeasurePreserving
          (Prod.map (fun x : E ↦ z₀.2.1 + t • z₀.2.2 + x) (fun v : E ↦ z₀.2.2 + v))
          (volume.prod volume) (volume.prod volume)
        exact (measurePreserving_add_left (volume : Measure E) (z₀.2.1 + t • z₀.2.2)).prod
          (measurePreserving_add_left (volume : Measure E) z₀.2.2)
      rw [h1, Set.indicator_of_mem ht, hmp_ee.measure_preimage hB.nullMeasurableSet]
    · have htA : z₀.1 + t ∉ A := ht
      have h1 : (Prod.mk t) ⁻¹' (galileanMul z₀ ⁻¹' (A ×ˢ B)) = ∅ := by
        ext ⟨x, v⟩
        simp [galileanMul, htA]
      rw [h1, measure_empty, Set.indicator_of_notMem ht]
  simp_rw [hslice]
  rw [lintegral_indicator ((measurable_const_add z₀.1) hA), setLIntegral_const,
    measure_preimage_add, mul_comm]

/-- Right Galilean translation $z \mapsto z \circ z_0$ preserves product Lebesgue measure on
$\mathbb{R} \times E \times E$ for any finite-dimensional real normed space $E$. -/
theorem measurePreserving_galileanRightMul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (z₀ : ℝ × E × E) :
    MeasurePreserving (fun z : ℝ × E × E ↦ galileanMul z z₀)
      (volume : Measure (ℝ × E × E)) (volume : Measure (ℝ × E × E)) := by
  have hm_right : Measurable (fun z : ℝ × E × E ↦ galileanMul z z₀) :=
    (continuous_galileanRightMul z₀).measurable
  refine ⟨hm_right, ?_⟩
  symm
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  have hm : MeasurableSet ((fun z : ℝ × E × E ↦ galileanMul z z₀) ⁻¹' (A ×ˢ B)) :=
    hm_right (hA.prod hB)
  rw [Measure.map_apply hm_right (hA.prod hB), Measure.volume_eq_prod, Measure.prod_apply hm]
  have hm_sh : Measurable (fun xv : E × E ↦ (xv.1 + z₀.2.1 + z₀.1 • xv.2, xv.2 + z₀.2.2)) :=
    (((continuous_fst.add continuous_const).add
      (continuous_const.smul continuous_snd)).prodMk
        (continuous_snd.add continuous_const)).measurable
  have hshear : MeasurePreserving
      (fun xv : E × E ↦ (xv.1 + z₀.2.1 + z₀.1 • xv.2, xv.2 + z₀.2.2))
      (volume : Measure (E × E)) (volume : Measure (E × E)) := by
    refine ⟨hm_sh, ?_⟩
    symm
    refine Measure.prod_eq fun C D hC hD ↦ ?_
    rw [Measure.map_apply hm_sh (hC.prod hD), Measure.volume_eq_prod,
      Measure.prod_apply_symm (hm_sh (hC.prod hD))]
    have hv : ∀ v : E,
        volume ((fun x : E ↦ (x, v)) ⁻¹'
          ((fun xv : E × E ↦ (xv.1 + z₀.2.1 + z₀.1 • xv.2, xv.2 + z₀.2.2)) ⁻¹' (C ×ˢ D))) =
          Set.indicator ((fun w : E ↦ w + z₀.2.2) ⁻¹' D) (fun _ ↦ volume C) v := by
      intro v
      by_cases hvD : v ∈ (fun w : E ↦ w + z₀.2.2) ⁻¹' D
      · have hvD' : v + z₀.2.2 ∈ D := hvD
        have hx : (fun x : E ↦ (x, v)) ⁻¹'
            ((fun xv : E × E ↦ (xv.1 + z₀.2.1 + z₀.1 • xv.2, xv.2 + z₀.2.2)) ⁻¹' (C ×ˢ D)) =
            (fun x : E ↦ x + (z₀.2.1 + z₀.1 • v)) ⁻¹' C := by
          ext x
          simp [hvD', add_assoc]
        rw [hx, Set.indicator_of_mem hvD, measure_preimage_add_right]
      · have hvD' : v + z₀.2.2 ∉ D := hvD
        have hx : (fun x : E ↦ (x, v)) ⁻¹'
            ((fun xv : E × E ↦ (xv.1 + z₀.2.1 + z₀.1 • xv.2, xv.2 + z₀.2.2)) ⁻¹' (C ×ˢ D)) = ∅ := by
          ext x
          simp [hvD']
        rw [hx, measure_empty, Set.indicator_of_notMem hvD]
    simp_rw [hv]
    rw [lintegral_indicator ((measurable_add_const z₀.2.2) hD), setLIntegral_const,
      measure_preimage_add_right]
  have hslice : ∀ t : ℝ,
      volume ((Prod.mk t) ⁻¹' ((fun z : ℝ × E × E ↦ galileanMul z z₀) ⁻¹' (A ×ˢ B))) =
        Set.indicator ((fun s ↦ s + z₀.1) ⁻¹' A) (fun _ ↦ volume B) t := by
    intro t
    by_cases ht : t ∈ (fun s ↦ s + z₀.1) ⁻¹' A
    · have htA : t + z₀.1 ∈ A := ht
      have h1 : (Prod.mk t) ⁻¹' ((fun z : ℝ × E × E ↦ galileanMul z z₀) ⁻¹' (A ×ˢ B)) =
          (fun xv : E × E ↦ (xv.1 + z₀.2.1 + z₀.1 • xv.2, xv.2 + z₀.2.2)) ⁻¹' B := by
        ext ⟨x, v⟩
        simp [galileanMul, htA]
      rw [h1, Set.indicator_of_mem ht, hshear.measure_preimage hB.nullMeasurableSet]
    · have htA : t + z₀.1 ∉ A := ht
      have h1 : (Prod.mk t) ⁻¹' ((fun z : ℝ × E × E ↦ galileanMul z z₀) ⁻¹' (A ×ˢ B)) = ∅ := by
        ext ⟨x, v⟩
        simp [galileanMul, htA]
      rw [h1, measure_empty, Set.indicator_of_notMem ht]
  simp_rw [hslice]
  rw [lintegral_indicator ((measurable_add_const z₀.1) hA), setLIntegral_const,
    measure_preimage_add_right, mul_comm]

/-- Exact determinant $\det \delta_r = r^{2 + 4n}$ on `KineticPhaseSpace n`. -/
theorem det_kineticDilationLinearMap (n : ℕ) (r : ℝ) :
    LinearMap.det (kineticDilationLinearMap r : KineticPhaseSpace n →ₗ[ℝ] KineticPhaseSpace n) =
      r ^ kineticHomDim n := by
  unfold kineticDilationLinearMap kineticHomDim
  rw [LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
    LinearMap.det_smul, Module.finrank_self, finrank_euclideanSpace_fin]
  simp only [LinearMap.det_id, mul_one]
  ring

/-- Homogeneous Lebesgue volume scaling $|\delta_r(s)| = r^{2 + 4n} |s|$ for $r \ge 0$ on
`KineticPhaseSpace n`. -/
theorem volume_image_kineticDilation {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (s : Set (KineticPhaseSpace n)) :
    volume (kineticDilation r '' s) = ENNReal.ofReal (r ^ kineticHomDim n) * volume s := by
  have hEE : (volume : Measure
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  have hK : (volume : Measure (KineticPhaseSpace n)).IsAddHaarMeasure := by
    unfold KineticPhaseSpace
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  have himg : kineticDilation r '' s =
      (kineticDilationLinearMap r : KineticPhaseSpace n →ₗ[ℝ] KineticPhaseSpace n) '' s := rfl
  rw [himg, @Measure.addHaar_image_linearMap _ _ _ _ _ _ (volume : Measure (KineticPhaseSpace n))
    hK (kineticDilationLinearMap r) s, det_kineticDilationLinearMap,
    abs_of_nonneg (pow_nonneg hr _)]

end PhaseMeasure

/-! ### 3. Anisotropic Kinetic Cylinders -/

section KineticCylinders

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Backward-in-time kinetic cylinder $Q_{\mathbf{r}}(z_0)$ with radii
$\mathbf{r} = (r_1, r_2, r_3)$ centered at $z_0 = (t_0, x_0, v_0)$:
$\{(t, x, v) : -r_1^2 < t - t_0 < 0,\; \|x - x_0 - (t - t_0) v_0\| < r_2^3,\; \|v - v_0\| < r_3\}$.
-/
def kineticCylBack (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) : Set (ℝ × E × E) :=
  {z | -(r.1 ^ 2) < z.1 - z₀.1 ∧ z.1 - z₀.1 < 0 ∧
    ‖z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2‖ < r.2.1 ^ 3 ∧ ‖z.2.2 - z₀.2.2‖ < r.2.2}

/-- Definitional unfolding of `kineticCylBack`. -/
theorem kineticCylBack_def (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) :
    kineticCylBack r z₀ =
      {z | -(r.1 ^ 2) < z.1 - z₀.1 ∧ z.1 - z₀.1 < 0 ∧
        ‖z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2‖ < r.2.1 ^ 3 ∧
        ‖z.2.2 - z₀.2.2‖ < r.2.2} := (rfl)

@[simp] theorem mem_kineticCylBack_iff (r : ℝ × ℝ × ℝ) (z₀ z : ℝ × E × E) :
    z ∈ kineticCylBack r z₀ ↔
      -(r.1 ^ 2) < z.1 - z₀.1 ∧ z.1 - z₀.1 < 0 ∧
        ‖z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2‖ < r.2.1 ^ 3 ∧ ‖z.2.2 - z₀.2.2‖ < r.2.2 :=
  (Iff.rfl)

/-- Forward-in-time kinetic cylinder $Q'_{\mathbf{r}}(z_0)$ with radii
$\mathbf{r} = (r_1, r_2, r_3)$ centered at $z_0 = (t_0, x_0, v_0)$:
$\{(t, x, v) : 0 < t - t_0 < r_1^2,\; \|x - x_0 - (t - t_0) v_0\| < r_2^3,\; \|v - v_0\| < r_3\}$.
-/
def kineticCylFwd (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) : Set (ℝ × E × E) :=
  {z | 0 < z.1 - z₀.1 ∧ z.1 - z₀.1 < r.1 ^ 2 ∧
    ‖z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2‖ < r.2.1 ^ 3 ∧ ‖z.2.2 - z₀.2.2‖ < r.2.2}

/-- Definitional unfolding of `kineticCylFwd`. -/
theorem kineticCylFwd_def (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) :
    kineticCylFwd r z₀ =
      {z | 0 < z.1 - z₀.1 ∧ z.1 - z₀.1 < r.1 ^ 2 ∧
        ‖z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2‖ < r.2.1 ^ 3 ∧
        ‖z.2.2 - z₀.2.2‖ < r.2.2} := (rfl)

@[simp] theorem mem_kineticCylFwd_iff (r : ℝ × ℝ × ℝ) (z₀ z : ℝ × E × E) :
    z ∈ kineticCylFwd r z₀ ↔
      0 < z.1 - z₀.1 ∧ z.1 - z₀.1 < r.1 ^ 2 ∧
        ‖z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2‖ < r.2.1 ^ 3 ∧ ‖z.2.2 - z₀.2.2‖ < r.2.2 :=
  (Iff.rfl)

/-- Two-sided-in-time kinetic cylinder $\bar{Q}_{\mathbf{r}}(z_0)$ with radii
$\mathbf{r} = (r_1, r_2, r_3)$ centered at $z_0 = (t_0, x_0, v_0)$:
$\{(t, x, v) : |t - t_0| < r_1^2,\; \|x - x_0 - (t - t_0) v_0\| < r_2^3,\; \|v - v_0\| < r_3\}$. -/
def kineticCylSymm (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) : Set (ℝ × E × E) :=
  {z | |z.1 - z₀.1| < r.1 ^ 2 ∧
    ‖z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2‖ < r.2.1 ^ 3 ∧ ‖z.2.2 - z₀.2.2‖ < r.2.2}

/-- Definitional unfolding of `kineticCylSymm`. -/
theorem kineticCylSymm_def (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) :
    kineticCylSymm r z₀ =
      {z | |z.1 - z₀.1| < r.1 ^ 2 ∧
        ‖z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2‖ < r.2.1 ^ 3 ∧
        ‖z.2.2 - z₀.2.2‖ < r.2.2} := (rfl)

@[simp] theorem mem_kineticCylSymm_iff (r : ℝ × ℝ × ℝ) (z₀ z : ℝ × E × E) :
    z ∈ kineticCylSymm r z₀ ↔
      |z.1 - z₀.1| < r.1 ^ 2 ∧
        ‖z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2‖ < r.2.1 ^ 3 ∧ ‖z.2.2 - z₀.2.2‖ < r.2.2 :=
  (Iff.rfl)

/-- Isotropic backward kinetic cylinder $Q_r(z_0) = Q_{(r, r, r)}(z_0)$. -/
def isoKineticCylBack (r : ℝ) (z₀ : ℝ × E × E) : Set (ℝ × E × E) :=
  kineticCylBack (r, r, r) z₀

/-- Definitional unfolding of `isoKineticCylBack`. -/
theorem isoKineticCylBack_def (r : ℝ) (z₀ : ℝ × E × E) :
    isoKineticCylBack r z₀ = kineticCylBack (r, r, r) z₀ := (rfl)

/-- Isotropic forward kinetic cylinder $Q'_r(z_0) = Q'_{(r, r, r)}(z_0)$. -/
def isoKineticCylFwd (r : ℝ) (z₀ : ℝ × E × E) : Set (ℝ × E × E) :=
  kineticCylFwd (r, r, r) z₀

/-- Definitional unfolding of `isoKineticCylFwd`. -/
theorem isoKineticCylFwd_def (r : ℝ) (z₀ : ℝ × E × E) :
    isoKineticCylFwd r z₀ = kineticCylFwd (r, r, r) z₀ := (rfl)

/-- Isotropic two-sided kinetic cylinder $\bar{Q}_r(z_0) = \bar{Q}_{(r, r, r)}(z_0)$. -/
def isoKineticCylSymm (r : ℝ) (z₀ : ℝ × E × E) : Set (ℝ × E × E) :=
  kineticCylSymm (r, r, r) z₀

/-- Definitional unfolding of `isoKineticCylSymm`. -/
theorem isoKineticCylSymm_def (r : ℝ) (z₀ : ℝ × E × E) :
    isoKineticCylSymm r z₀ = kineticCylSymm (r, r, r) z₀ := (rfl)

private lemma galileanMul_galileanInv_left (z₀ z : ℝ × E × E) :
    galileanMul (galileanInv z₀) z =
      (z.1 - z₀.1, z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2, z.2.2 - z₀.2.2) := by
  ext
  · simp [galileanMul, galileanInv, sub_eq_neg_add]
  · simp [galileanMul, galileanInv, sub_smul, smul_neg]
    abel
  · simp [galileanMul, galileanInv, sub_eq_neg_add]

/-- Galilean group characterization $z \in Q_{\mathbf{r}}(z_0) \iff z_0^{-1} \circ z \in
Q_{\mathbf{r}}(0)$. -/
theorem mem_kineticCylBack_iff_galilean (r : ℝ × ℝ × ℝ) (z₀ z : ℝ × E × E) :
    z ∈ kineticCylBack r z₀ ↔ galileanMul (galileanInv z₀) z ∈ kineticCylBack r galileanOne := by
  rw [galileanMul_galileanInv_left]
  simp [kineticCylBack, galileanOne]

/-- Galilean group characterization $z \in Q'_{\mathbf{r}}(z_0) \iff z_0^{-1} \circ z \in
Q'_{\mathbf{r}}(0)$. -/
theorem mem_kineticCylFwd_iff_galilean (r : ℝ × ℝ × ℝ) (z₀ z : ℝ × E × E) :
    z ∈ kineticCylFwd r z₀ ↔ galileanMul (galileanInv z₀) z ∈ kineticCylFwd r galileanOne := by
  rw [galileanMul_galileanInv_left]
  simp [kineticCylFwd, galileanOne]

/-- Galilean group characterization $z \in \bar{Q}_{\mathbf{r}}(z_0) \iff z_0^{-1} \circ z \in
\bar{Q}_{\mathbf{r}}(0)$. -/
theorem mem_kineticCylSymm_iff_galilean (r : ℝ × ℝ × ℝ) (z₀ z : ℝ × E × E) :
    z ∈ kineticCylSymm r z₀ ↔ galileanMul (galileanInv z₀) z ∈ kineticCylSymm r galileanOne := by
  rw [galileanMul_galileanInv_left]
  simp [kineticCylSymm, galileanOne]

/-- Origin backward cylinder $Q_{\mathbf{r}}(0)$ is the Cartesian product
$(-r_1^2, 0) \times B_{r_2^3}(0) \times B_{r_3}(0)$. -/
theorem kineticCylBack_galileanOne (r : ℝ × ℝ × ℝ) :
    kineticCylBack r (galileanOne : ℝ × E × E) =
      Set.Ioo (-(r.1 ^ 2)) 0 ×ˢ (Metric.ball 0 (r.2.1 ^ 3) ×ˢ Metric.ball 0 r.2.2) := by
  ext ⟨t, x, v⟩
  simp [kineticCylBack, galileanOne, Metric.mem_ball, dist_zero_right, and_assoc]

/-- Origin forward cylinder $Q'_{\mathbf{r}}(0)$ is the Cartesian product
$(0, r_1^2) \times B_{r_2^3}(0) \times B_{r_3}(0)$. -/
theorem kineticCylFwd_galileanOne (r : ℝ × ℝ × ℝ) :
    kineticCylFwd r (galileanOne : ℝ × E × E) =
      Set.Ioo 0 (r.1 ^ 2) ×ˢ (Metric.ball 0 (r.2.1 ^ 3) ×ˢ Metric.ball 0 r.2.2) := by
  ext ⟨t, x, v⟩
  simp [kineticCylFwd, galileanOne, Metric.mem_ball, dist_zero_right, and_assoc]

/-- Origin two-sided cylinder $\bar{Q}_{\mathbf{r}}(0)$ is the Cartesian product
$(-r_1^2, r_1^2) \times B_{r_2^3}(0) \times B_{r_3}(0)$. -/
theorem kineticCylSymm_galileanOne (r : ℝ × ℝ × ℝ) :
    kineticCylSymm r (galileanOne : ℝ × E × E) =
      Set.Ioo (-(r.1 ^ 2)) (r.1 ^ 2) ×ˢ (Metric.ball 0 (r.2.1 ^ 3) ×ˢ Metric.ball 0 r.2.2) := by
  ext ⟨t, x, v⟩
  simp [kineticCylSymm, galileanOne, Metric.mem_ball, dist_zero_right, abs_lt, and_assoc]

/-- Every backward kinetic cylinder $Q_{\mathbf{r}}(z_0)$ is the left Galilean translate of
$Q_{\mathbf{r}}(0)$. -/
theorem kineticCylBack_eq_image_origin (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) :
    kineticCylBack r z₀ = galileanMul z₀ '' kineticCylBack r galileanOne := by
  ext z
  rw [mem_kineticCylBack_iff_galilean]
  constructor
  · intro hz
    refine ⟨galileanMul (galileanInv z₀) z, hz, ?_⟩
    rw [← galileanMul_assoc, galileanMul_galileanInv, galileanOne_galileanMul]
  · rintro ⟨w, hw, rfl⟩
    rwa [← galileanMul_assoc, galileanInv_galileanMul, galileanOne_galileanMul]

/-- Every forward kinetic cylinder $Q'_{\mathbf{r}}(z_0)$ is the left Galilean translate of
$Q'_{\mathbf{r}}(0)$. -/
theorem kineticCylFwd_eq_image_origin (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) :
    kineticCylFwd r z₀ = galileanMul z₀ '' kineticCylFwd r galileanOne := by
  ext z
  rw [mem_kineticCylFwd_iff_galilean]
  constructor
  · intro hz
    refine ⟨galileanMul (galileanInv z₀) z, hz, ?_⟩
    rw [← galileanMul_assoc, galileanMul_galileanInv, galileanOne_galileanMul]
  · rintro ⟨w, hw, rfl⟩
    rwa [← galileanMul_assoc, galileanInv_galileanMul, galileanOne_galileanMul]

/-- Every two-sided kinetic cylinder $\bar{Q}_{\mathbf{r}}(z_0)$ is the left Galilean translate of
$\bar{Q}_{\mathbf{r}}(0)$. -/
theorem kineticCylSymm_eq_image_origin (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) :
    kineticCylSymm r z₀ = galileanMul z₀ '' kineticCylSymm r galileanOne := by
  ext z
  rw [mem_kineticCylSymm_iff_galilean]
  constructor
  · intro hz
    refine ⟨galileanMul (galileanInv z₀) z, hz, ?_⟩
    rw [← galileanMul_assoc, galileanMul_galileanInv, galileanOne_galileanMul]
  · rintro ⟨w, hw, rfl⟩
    rwa [← galileanMul_assoc, galileanInv_galileanMul, galileanOne_galileanMul]

/-- Image of $Q_{\mathbf{r}}(z_0)$ under kinetic dilation $\delta_s$ ($s > 0$). -/
theorem image_kineticDilation_kineticCylBack {s : ℝ} (hs : 0 < s) (r : ℝ × ℝ × ℝ)
    (z₀ : ℝ × E × E) :
    kineticDilation s '' kineticCylBack r z₀ =
      kineticCylBack (s * r.1, s * r.2.1, s * r.2.2) (kineticDilation s z₀) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with ⟨ht1, ht2, hx, hv⟩
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    have hs3 : 0 < s ^ 3 := pow_pos hs 3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [kineticDilation_fst]
      nlinarith
    · simp only [kineticDilation_fst]
      nlinarith
    · simp only [kineticDilation_pos, kineticDilation_fst, kineticDilation_vel]
      have hfactor : (s ^ 3) • w.2.1 - (s ^ 3) • z₀.2.1 -
          (s ^ 2 * w.1 - s ^ 2 * z₀.1) • (s • z₀.2.2) =
          (s ^ 3) • (w.2.1 - z₀.2.1 - (w.1 - z₀.1) • z₀.2.2) := by
        rw [smul_sub, smul_sub, smul_smul, smul_smul]
        congr 1
        have hp : (s ^ 2 * w.1 - s ^ 2 * z₀.1) * s = s ^ 3 * (w.1 - z₀.1) := by ring
        rw [hp]
      rw [hfactor, norm_smul, Real.norm_of_nonneg hs3.le, mul_pow]
      exact mul_lt_mul_of_pos_left hx hs3
    · simp only [kineticDilation_vel, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_lt_mul_of_pos_left hv hs
  · intro hz
    refine ⟨kineticDilation s⁻¹ z, ?_, ?_⟩
    · rcases hz with ⟨ht1, ht2, hx, hv⟩
      have hsinv : 0 < s⁻¹ := inv_pos.mpr hs
      have hsinv2 : 0 < (s⁻¹) ^ 2 := sq_pos_of_pos hsinv
      have hsinv3 : 0 < (s⁻¹) ^ 3 := pow_pos hsinv 3
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [kineticDilation_fst] at ht1 ⊢
        have h1 : -((s⁻¹) ^ 2 * (s * r.1) ^ 2) < (s⁻¹) ^ 2 * (z.1 - s ^ 2 * z₀.1) := by
          linarith [mul_lt_mul_of_pos_left ht1 hsinv2]
        have h2 : (s⁻¹) ^ 2 * (s * r.1) ^ 2 = r.1 ^ 2 := by field_simp [hs.ne']
        have h3 : (s⁻¹) ^ 2 * (z.1 - s ^ 2 * z₀.1) = (s⁻¹) ^ 2 * z.1 - z₀.1 := by
          field_simp [hs.ne']
        linarith
      · simp only [kineticDilation_fst] at ht2 ⊢
        have h1 := mul_lt_mul_of_pos_left ht2 hsinv2
        have h3 : (s⁻¹) ^ 2 * (z.1 - s ^ 2 * z₀.1) = (s⁻¹) ^ 2 * z.1 - z₀.1 := by
          field_simp [hs.ne']
        linarith
      · simp only [kineticDilation_pos, kineticDilation_fst, kineticDilation_vel] at hx ⊢
        have hfactor : ((s⁻¹) ^ 3) • z.2.1 - z₀.2.1 - ((s⁻¹) ^ 2 * z.1 - z₀.1) • z₀.2.2 =
            ((s⁻¹) ^ 3) • (z.2.1 - (s ^ 3) • z₀.2.1 -
              (z.1 - s ^ 2 * z₀.1) • (s • z₀.2.2)) := by
          rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
          have ha : (s⁻¹) ^ 3 * s ^ 3 = 1 := by field_simp [hs.ne']
          have hb : (s⁻¹) ^ 3 * (z.1 - s ^ 2 * z₀.1) * s = (s⁻¹) ^ 2 * z.1 - z₀.1 := by
            field_simp [hs.ne']
          rw [ha, one_smul, hb]
        rw [hfactor, norm_smul, Real.norm_of_nonneg hsinv3.le]
        have h1 := mul_lt_mul_of_pos_left hx hsinv3
        have h2 : (s⁻¹) ^ 3 * (s * r.2.1) ^ 3 = r.2.1 ^ 3 := by field_simp [hs.ne']
        linarith
      · simp only [kineticDilation_vel] at hv ⊢
        have hfactor : s⁻¹ • z.2.2 - z₀.2.2 = s⁻¹ • (z.2.2 - s • z₀.2.2) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
        rw [hfactor, norm_smul, Real.norm_of_nonneg hsinv.le]
        have h1 := mul_lt_mul_of_pos_left hv hsinv
        have h2 : s⁻¹ * (s * r.2.2) = r.2.2 := by field_simp [hs.ne']
        linarith
    · rw [← kineticDilation_mul, mul_inv_cancel₀ hs.ne', kineticDilation_one]

/-- Backward kinetic cylinders are open sets in $\mathbb{R} \times E \times E$. -/
theorem isOpen_kineticCylBack (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) :
    IsOpen (kineticCylBack r z₀) := by
  rw [kineticCylBack_eq_image_origin, kineticCylBack_galileanOne]
  have heq : galileanMul z₀ '' (Set.Ioo (-(r.1 ^ 2)) 0 ×ˢ
      (Metric.ball (0 : E) (r.2.1 ^ 3) ×ˢ Metric.ball (0 : E) r.2.2)) =
      galileanMul (galileanInv z₀) ⁻¹' (Set.Ioo (-(r.1 ^ 2)) 0 ×ˢ
        (Metric.ball (0 : E) (r.2.1 ^ 3) ×ˢ Metric.ball (0 : E) r.2.2)) := by
    rw [← kineticCylBack_galileanOne, ← kineticCylBack_eq_image_origin]
    ext z
    exact mem_kineticCylBack_iff_galilean r z₀ z
  rw [heq]
  exact (isOpen_Ioo.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).preimage
    (continuous_galileanLeftMul (galileanInv z₀))

/-- Forward kinetic cylinders are open sets in $\mathbb{R} \times E \times E$. -/
theorem isOpen_kineticCylFwd (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) :
    IsOpen (kineticCylFwd r z₀) := by
  have heq : kineticCylFwd r z₀ =
      galileanMul (galileanInv z₀) ⁻¹' (Set.Ioo 0 (r.1 ^ 2) ×ˢ
        (Metric.ball (0 : E) (r.2.1 ^ 3) ×ˢ Metric.ball (0 : E) r.2.2)) := by
    rw [← kineticCylFwd_galileanOne]
    ext z
    exact mem_kineticCylFwd_iff_galilean r z₀ z
  rw [heq]
  exact (isOpen_Ioo.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).preimage
    (continuous_galileanLeftMul (galileanInv z₀))

/-- Two-sided kinetic cylinders are open sets in $\mathbb{R} \times E \times E$. -/
theorem isOpen_kineticCylSymm (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) :
    IsOpen (kineticCylSymm r z₀) := by
  have heq : kineticCylSymm r z₀ =
      galileanMul (galileanInv z₀) ⁻¹' (Set.Ioo (-(r.1 ^ 2)) (r.1 ^ 2) ×ˢ
        (Metric.ball (0 : E) (r.2.1 ^ 3) ×ˢ Metric.ball (0 : E) r.2.2)) := by
    rw [← kineticCylSymm_galileanOne]
    ext z
    exact mem_kineticCylSymm_iff_galilean r z₀ z
  rw [heq]
  exact (isOpen_Ioo.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).preimage
    (continuous_galileanLeftMul (galileanInv z₀))

/-- Backward kinetic cylinders are bounded in $\mathbb{R} \times E \times E$. -/
theorem isBounded_kineticCylBack (r : ℝ × ℝ × ℝ) (z₀ : ℝ × E × E) :
    Bornology.IsBounded (kineticCylBack r z₀) := by
  rw [Metric.isBounded_iff_subset_closedBall z₀]
  refine ⟨max 0 (r.1 ^ 2) + (max 0 (r.2.1 ^ 3) + max 0 (r.1 ^ 2) * ‖z₀.2.2‖) + max 0 r.2.2, ?_⟩
  intro z ⟨ht1, ht2, hx, hv⟩
  rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq]
  have ht_abs : dist z.1 z₀.1 ≤ max 0 (r.1 ^ 2) := by
    rw [Real.dist_eq, abs_of_neg ht2]
    linarith [le_max_right (0 : ℝ) (r.1 ^ 2)]
  have hx_norm : dist z.2.1 z₀.2.1 ≤ max 0 (r.2.1 ^ 3) + max 0 (r.1 ^ 2) * ‖z₀.2.2‖ := by
    rw [dist_eq_norm]
    have htri : ‖z.2.1 - z₀.2.1‖ ≤
        ‖z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2‖ + ‖(z.1 - z₀.1) • z₀.2.2‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (z.2.1 - z₀.2.1 - (z.1 - z₀.1) • z₀.2.2) ((z.1 - z₀.1) • z₀.2.2)
    have hdt : |z.1 - z₀.1| ≤ max 0 (r.1 ^ 2) := by
      rw [abs_of_neg ht2]
      linarith [le_max_right (0 : ℝ) (r.1 ^ 2)]
    rw [norm_smul, Real.norm_eq_abs] at htri
    nlinarith [le_max_right (0 : ℝ) (r.2.1 ^ 3), norm_nonneg z₀.2.2]
  have hv_norm : dist z.2.2 z₀.2.2 ≤ max 0 r.2.2 := by
    rw [dist_eq_norm]
    exact le_trans hv.le (le_max_right 0 r.2.2)
  have h0x : 0 ≤ max 0 (r.2.1 ^ 3) + max 0 (r.1 ^ 2) * ‖z₀.2.2‖ := by positivity
  have h0v : 0 ≤ max 0 r.2.2 := le_max_left 0 _
  have h0t : 0 ≤ max 0 (r.1 ^ 2) := le_max_left 0 _
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- Backward kinetic cylinder $Q_{\mathbf{r}}(z_0)$ is nonempty when $r_1 \neq 0$, $r_2 > 0$,
$r_3 > 0$. -/
theorem nonempty_kineticCylBack {r : ℝ × ℝ × ℝ} (hr1 : r.1 ≠ 0) (hr2 : 0 < r.2.1)
    (hr3 : 0 < r.2.2) (z₀ : ℝ × E × E) :
    (kineticCylBack r z₀).Nonempty := by
  refine ⟨(z₀.1 - r.1 ^ 2 / 2, z₀.2.1 - (r.1 ^ 2 / 2) • z₀.2.2, z₀.2.2), ?_⟩
  have hr1sq : 0 < r.1 ^ 2 := sq_pos_of_ne_zero hr1
  have hr2p : 0 < r.2.1 ^ 3 := pow_pos hr2 3
  refine ⟨by linarith, by linarith, ?_, by simpa using hr3⟩
  have hzero : z₀.2.1 - (r.1 ^ 2 / 2) • z₀.2.2 - z₀.2.1 -
      (z₀.1 - r.1 ^ 2 / 2 - z₀.1) • z₀.2.2 = 0 := by
    have hsub : z₀.1 - r.1 ^ 2 / 2 - z₀.1 = -(r.1 ^ 2 / 2) := by ring
    rw [hsub, neg_smul]
    abel
  simpa [hzero] using hr2p

/-- Forward kinetic cylinder $Q'_{\mathbf{r}}(z_0)$ is nonempty when $r_1 \neq 0$, $r_2 > 0$,
$r_3 > 0$. -/
theorem nonempty_kineticCylFwd {r : ℝ × ℝ × ℝ} (hr1 : r.1 ≠ 0) (hr2 : 0 < r.2.1)
    (hr3 : 0 < r.2.2) (z₀ : ℝ × E × E) :
    (kineticCylFwd r z₀).Nonempty := by
  refine ⟨(z₀.1 + r.1 ^ 2 / 2, z₀.2.1 + (r.1 ^ 2 / 2) • z₀.2.2, z₀.2.2), ?_⟩
  have hr1sq : 0 < r.1 ^ 2 := sq_pos_of_ne_zero hr1
  have hr2p : 0 < r.2.1 ^ 3 := pow_pos hr2 3
  refine ⟨by linarith, by linarith, ?_, by simpa using hr3⟩
  have hzero : z₀.2.1 + (r.1 ^ 2 / 2) • z₀.2.2 - z₀.2.1 -
      (z₀.1 + r.1 ^ 2 / 2 - z₀.1) • z₀.2.2 = 0 := by
    have hsub : z₀.1 + r.1 ^ 2 / 2 - z₀.1 = r.1 ^ 2 / 2 := by ring
    rw [hsub]
    abel
  simpa [hzero] using hr2p

/-- Monotonicity of backward kinetic cylinders with respect to radii. -/
theorem kineticCylBack_mono {r r' : ℝ × ℝ × ℝ} (h1 : |r.1| ≤ |r'.1|) (h2 : r.2.1 ≤ r'.2.1)
    (h3 : r.2.2 ≤ r'.2.2) (z₀ : ℝ × E × E) :
    kineticCylBack r z₀ ⊆ kineticCylBack r' z₀ := by
  intro z ⟨ht1, ht2, hx, hv⟩
  have hsq : r.1 ^ 2 ≤ r'.1 ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg r.1) h1 2
  have hcube : r.2.1 ^ 3 ≤ r'.2.1 ^ 3 := by
    have hr2pos : 0 < r.2.1 ^ 3 := lt_of_le_of_lt (norm_nonneg _) hx
    have hr2 : 0 < r.2.1 := by
      by_contra hle
      push Not at hle
      have : r.2.1 ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
      linarith
    exact pow_le_pow_left₀ hr2.le h2 3
  exact ⟨by linarith, ht2, lt_of_lt_of_le hx hcube, lt_of_lt_of_le hv h3⟩

end KineticCylinders

section KineticCylinderVolumes

/-- Translation-invariance of Lebesgue volume of backward kinetic cylinders on
`KineticPhaseSpace n`. -/
theorem volume_kineticCylBack_eq_origin {n : ℕ} (r : ℝ × ℝ × ℝ) (z₀ : KineticPhaseSpace n) :
    volume (kineticCylBack r z₀) =
      volume (kineticCylBack r (galileanOne : KineticPhaseSpace n)) := by
  have hpre : galileanMul (galileanInv z₀) ⁻¹'
      kineticCylBack r (galileanOne : KineticPhaseSpace n) = kineticCylBack r z₀ := by
    ext z
    exact (mem_kineticCylBack_iff_galilean r z₀ z).symm
  rw [← hpre]
  exact (measurePreserving_galileanLeftMul (galileanInv z₀)).measure_preimage
    (isOpen_kineticCylBack r galileanOne).measurableSet.nullMeasurableSet

/-- Strictly positive Lebesgue volume of backward kinetic cylinders for positive radii. -/
theorem volume_kineticCylBack_pos {n : ℕ} {r : ℝ × ℝ × ℝ} (hr1 : r.1 ≠ 0) (hr2 : 0 < r.2.1)
    (hr3 : 0 < r.2.2) (z₀ : KineticPhaseSpace n) :
    0 < volume (kineticCylBack r z₀) := by
  rw [volume_kineticCylBack_eq_origin, kineticCylBack_galileanOne, Measure.volume_eq_prod,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, Real.volume_Ioo, sub_neg_eq_add,
    zero_add]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hr1)).ne' ?_
  exact (ENNReal.mul_pos (Metric.measure_ball_pos volume 0 (pow_pos hr2 3)).ne'
    (Metric.measure_ball_pos volume 0 hr3).ne').ne'

/-- Finite Lebesgue volume of backward kinetic cylinders on `KineticPhaseSpace n`. -/
theorem volume_kineticCylBack_lt_top {n : ℕ} (r : ℝ × ℝ × ℝ) (z₀ : KineticPhaseSpace n) :
    volume (kineticCylBack r z₀) < ⊤ := by
  rw [volume_kineticCylBack_eq_origin, kineticCylBack_galileanOne, Measure.volume_eq_prod,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top
    (ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top)

/-- Strictly positive Lebesgue volume of forward kinetic cylinders for positive radii. -/
theorem volume_kineticCylFwd_pos {n : ℕ} {r : ℝ × ℝ × ℝ} (hr1 : r.1 ≠ 0) (hr2 : 0 < r.2.1)
    (hr3 : 0 < r.2.2) (z₀ : KineticPhaseSpace n) :
    0 < volume (kineticCylFwd r z₀) := by
  have hpre : galileanMul (galileanInv z₀) ⁻¹'
      kineticCylFwd r (galileanOne : KineticPhaseSpace n) = kineticCylFwd r z₀ := by
    ext z
    exact (mem_kineticCylFwd_iff_galilean r z₀ z).symm
  have hm := (measurePreserving_galileanLeftMul (galileanInv z₀)).measure_preimage
    (isOpen_kineticCylFwd r (galileanOne : KineticPhaseSpace n)).measurableSet.nullMeasurableSet
  rw [← hpre, hm, kineticCylFwd_galileanOne, Measure.volume_eq_prod, Measure.volume_eq_prod,
    Measure.prod_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hr1)).ne' ?_
  exact (ENNReal.mul_pos (Metric.measure_ball_pos volume 0 (pow_pos hr2 3)).ne'
    (Metric.measure_ball_pos volume 0 hr3).ne').ne'

/-- Finite Lebesgue volume of forward kinetic cylinders on `KineticPhaseSpace n`. -/
theorem volume_kineticCylFwd_lt_top {n : ℕ} (r : ℝ × ℝ × ℝ) (z₀ : KineticPhaseSpace n) :
    volume (kineticCylFwd r z₀) < ⊤ := by
  have hpre : galileanMul (galileanInv z₀) ⁻¹'
      kineticCylFwd r (galileanOne : KineticPhaseSpace n) = kineticCylFwd r z₀ := by
    ext z
    exact (mem_kineticCylFwd_iff_galilean r z₀ z).symm
  have hm := (measurePreserving_galileanLeftMul (galileanInv z₀)).measure_preimage
    (isOpen_kineticCylFwd r (galileanOne : KineticPhaseSpace n)).measurableSet.nullMeasurableSet
  rw [← hpre, hm, kineticCylFwd_galileanOne, Measure.volume_eq_prod, Measure.volume_eq_prod,
    Measure.prod_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top
    (ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top)

end KineticCylinderVolumes

/-! ### 4. Kinetic Quasi-Distance and Homogeneous Kinetic Hölder Seminorm -/

section KineticHolder

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kinetic quasi-distance
$d_{\mathrm{kin}}((t, x, v), (s, y, w)) = \|x - y - (t - s) v\|^{1/3} + \|v - w\| + |t - s|^{1/2}$
respecting left Galilean translations and kinetic dilations. -/
def kineticQuasiDist (z w : ℝ × E × E) : ℝ :=
  ‖z.2.1 - w.2.1 - (z.1 - w.1) • z.2.2‖ ^ ((1 : ℝ) / 3) + ‖z.2.2 - w.2.2‖ +
    |z.1 - w.1| ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `kineticQuasiDist`. -/
theorem kineticQuasiDist_def (z w : ℝ × E × E) :
    kineticQuasiDist z w =
      ‖z.2.1 - w.2.1 - (z.1 - w.1) • z.2.2‖ ^ ((1 : ℝ) / 3) + ‖z.2.2 - w.2.2‖ +
        |z.1 - w.1| ^ ((1 : ℝ) / 2) := (rfl)

/-- Non-negativity of `kineticQuasiDist`. -/
theorem kineticQuasiDist_nonneg (z w : ℝ × E × E) : 0 ≤ kineticQuasiDist z w := by
  rw [kineticQuasiDist_def]
  positivity

/-- Vanishing on the diagonal: $d_{\mathrm{kin}}(z, z) = 0$. -/
@[simp] theorem kineticQuasiDist_self (z : ℝ × E × E) : kineticQuasiDist z z = 0 := by
  rw [kineticQuasiDist_def]
  norm_num

/-- Separation of points: $d_{\mathrm{kin}}(z, w) = 0 \iff z = w$. -/
theorem kineticQuasiDist_eq_zero_iff (z w : ℝ × E × E) :
    kineticQuasiDist z w = 0 ↔ z = w := by
  constructor
  · intro h
    rw [kineticQuasiDist_def] at h
    have h1 : 0 ≤ ‖z.2.1 - w.2.1 - (z.1 - w.1) • z.2.2‖ ^ ((1 : ℝ) / 3) := by positivity
    have h2 : 0 ≤ ‖z.2.2 - w.2.2‖ := norm_nonneg _
    have h3 : 0 ≤ |z.1 - w.1| ^ ((1 : ℝ) / 2) := by positivity
    have ht0 : |z.1 - w.1| ^ ((1 : ℝ) / 2) = 0 := by linarith
    have hv0 : ‖z.2.2 - w.2.2‖ = 0 := by linarith
    have hx0 : ‖z.2.1 - w.2.1 - (z.1 - w.1) • z.2.2‖ ^ ((1 : ℝ) / 3) = 0 := by linarith
    have ht : z.1 = w.1 := by
      by_contra hne
      have hpos : 0 < |z.1 - w.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
      exact (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 2)).ne' ht0
    have hv : z.2.2 = w.2.2 := sub_eq_zero.mp (norm_eq_zero.mp hv0)
    have hx : z.2.1 = w.2.1 := by
      rw [ht, sub_self, zero_smul, sub_zero] at hx0
      by_contra hne
      have hpos : 0 < ‖z.2.1 - w.2.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 3)).ne' hx0
    ext <;> assumption
  · rintro rfl
    exact kineticQuasiDist_self z

/-- Left Galilean translation invariance of `kineticQuasiDist`:
$d_{\mathrm{kin}}(z_0 \circ z, z_0 \circ w) = d_{\mathrm{kin}}(z, w)$. -/
theorem kineticQuasiDist_galileanLeftMul (z₀ z w : ℝ × E × E) :
    kineticQuasiDist (galileanMul z₀ z) (galileanMul z₀ w) = kineticQuasiDist z w := by
  simp only [kineticQuasiDist_def, galileanMul_fst, galileanMul_pos, galileanMul_vel]
  have ht : z₀.1 + z.1 - (z₀.1 + w.1) = z.1 - w.1 := by ring
  have hv : z₀.2.2 + z.2.2 - (z₀.2.2 + w.2.2) = z.2.2 - w.2.2 := by abel
  have hx : z₀.2.1 + z.2.1 + z.1 • z₀.2.2 - (z₀.2.1 + w.2.1 + w.1 • z₀.2.2) -
      (z.1 - w.1) • (z₀.2.2 + z.2.2) = z.2.1 - w.2.1 - (z.1 - w.1) • z.2.2 := by
    rw [smul_add, sub_smul]
    abel
  rw [ht, hv, hx]

/-- Degree-$1$ homogeneity of `kineticQuasiDist` under kinetic dilation $\delta_r$ ($r \ge 0$):
$d_{\mathrm{kin}}(\delta_r z, \delta_r w) = r \, d_{\mathrm{kin}}(z, w)$. -/
theorem kineticQuasiDist_kineticDilation {r : ℝ} (hr : 0 ≤ r) (z w : ℝ × E × E) :
    kineticQuasiDist (kineticDilation r z) (kineticDilation r w) = r * kineticQuasiDist z w := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [kineticDilation, kineticQuasiDist_def]
  · simp only [kineticQuasiDist_def, kineticDilation_fst, kineticDilation_pos, kineticDilation_vel]
    have hx : (r ^ 3) • z.2.1 - (r ^ 3) • w.2.1 -
        (r ^ 2 * z.1 - r ^ 2 * w.1) • (r • z.2.2) =
        (r ^ 3) • (z.2.1 - w.2.1 - (z.1 - w.1) • z.2.2) := by
      rw [smul_sub, smul_sub, smul_smul, smul_smul]
      congr 1
      have hp : (r ^ 2 * z.1 - r ^ 2 * w.1) * r = r ^ 3 * (z.1 - w.1) := by ring
      rw [hp]
    have hv : r • z.2.2 - r • w.2.2 = r • (z.2.2 - w.2.2) := (smul_sub r z.2.2 w.2.2).symm
    have ht : |r ^ 2 * z.1 - r ^ 2 * w.1| = r ^ 2 * |z.1 - w.1| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg r)]
    have hr3 : (r ^ 3) ^ ((1 : ℝ) / 3) = r := by
      rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hrpos.le]
      norm_num
    have hr2 : (r ^ 2) ^ ((1 : ℝ) / 2) = r := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hrpos.le]
      norm_num
    rw [hx, hv, ht, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hrpos.le 3),
      Real.norm_of_nonneg hrpos.le,
      Real.mul_rpow (pow_nonneg hrpos.le 3) (norm_nonneg _),
      Real.mul_rpow (sq_nonneg r) (abs_nonneg _), hr3, hr2]
    ring

/-- Quantitative kinetic Hölder condition $|f(z) - f(w)| \le C \, d_{\mathrm{kin}}(z, w)^\alpha$
on $Q \subseteq \mathbb{R} \times E \times E$ with nonnegative constant $C \ge 0$. -/
def IsKineticHolderWith (α C : ℝ) (f : ℝ × E × E → ℝ) (Q : Set (ℝ × E × E)) : Prop :=
  0 ≤ C ∧ ∀ z ∈ Q, ∀ w ∈ Q, |f z - f w| ≤ C * kineticQuasiDist z w ^ α

/-- Definitional unfolding of `IsKineticHolderWith`. -/
@[simp] theorem isKineticHolderWith_iff (α C : ℝ) (f : ℝ × E × E → ℝ)
    (Q : Set (ℝ × E × E)) :
    IsKineticHolderWith α C f Q ↔
      0 ≤ C ∧ ∀ z ∈ Q, ∀ w ∈ Q, |f z - f w| ≤ C * kineticQuasiDist z w ^ α := (Iff.rfl)

/-- Membership in the homogeneous kinetic Hölder class $\dot{C}^\alpha_{\mathrm{kin}}(Q)$. -/
def MemKineticHolder (α : ℝ) (f : ℝ × E × E → ℝ) (Q : Set (ℝ × E × E)) : Prop :=
  ∃ C : ℝ, IsKineticHolderWith α C f Q

/-- Definitional unfolding of `MemKineticHolder`. -/
@[simp] theorem memKineticHolder_iff (α : ℝ) (f : ℝ × E × E → ℝ) (Q : Set (ℝ × E × E)) :
    MemKineticHolder α f Q ↔ ∃ C : ℝ, IsKineticHolderWith α C f Q := (Iff.rfl)

/-- Homogeneous kinetic Hölder seminorm $[f]_{\dot{C}^\alpha_{\mathrm{kin}}(Q)}$, defined as the
greatest lower bound of admissible constants $C \ge 0$ (whose defining set is bounded below by
$0$). -/
def kineticHolderSeminorm (α : ℝ) (f : ℝ × E × E → ℝ) (Q : Set (ℝ × E × E)) : ℝ :=
  sInf {C : ℝ | IsKineticHolderWith α C f Q}

/-- Definitional unfolding of `kineticHolderSeminorm`. -/
theorem kineticHolderSeminorm_def (α : ℝ) (f : ℝ × E × E → ℝ) (Q : Set (ℝ × E × E)) :
    kineticHolderSeminorm α f Q = sInf {C : ℝ | IsKineticHolderWith α C f Q} := (rfl)

private lemma bddBelow_isKineticHolderWith (α : ℝ) (f : ℝ × E × E → ℝ)
    (Q : Set (ℝ × E × E)) :
    BddBelow {C : ℝ | IsKineticHolderWith α C f Q} :=
  ⟨0, fun _ hC ↦ hC.1⟩

/-- Non-negativity of `kineticHolderSeminorm`. -/
theorem kineticHolderSeminorm_nonneg (α : ℝ) (f : ℝ × E × E → ℝ) (Q : Set (ℝ × E × E)) :
    0 ≤ kineticHolderSeminorm α f Q :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- For $f \in \dot{C}^\alpha_{\mathrm{kin}}(Q)$, the infimum
$[f]_{\dot{C}^\alpha_{\mathrm{kin}}(Q)}$ itself satisfies `IsKineticHolderWith`. -/
theorem isKineticHolderWith_kineticHolderSeminorm {α : ℝ} {f : ℝ × E × E → ℝ}
    {Q : Set (ℝ × E × E)} (hf : MemKineticHolder α f Q) :
    IsKineticHolderWith α (kineticHolderSeminorm α f Q) f Q := by
  refine ⟨kineticHolderSeminorm_nonneg α f Q, fun z hz w hw ↦ ?_⟩
  have hd : 0 ≤ kineticQuasiDist z w ^ α := Real.rpow_nonneg (kineticQuasiDist_nonneg z w) α
  rcases eq_or_lt_of_le hd with hd0 | hdpos
  · rcases hf with ⟨C, _, hC⟩
    have hzw := hC z hz w hw
    rw [← hd0, mul_zero] at hzw ⊢
    exact hzw
  · rw [← div_le_iff₀ hdpos]
    exact le_csInf hf fun C hC ↦ (div_le_iff₀ hdpos).mpr (hC.2 z hz w hw)

/-- Optimal-constant characterization of `kineticHolderSeminorm` for $f \in
\dot{C}^\alpha_{\mathrm{kin}}(Q)$. -/
theorem kineticHolderSeminorm_le_iff {α C : ℝ} {f : ℝ × E × E → ℝ} {Q : Set (ℝ × E × E)}
    (hf : MemKineticHolder α f Q) (hC0 : 0 ≤ C) :
    kineticHolderSeminorm α f Q ≤ C ↔ IsKineticHolderWith α C f Q := by
  constructor
  · intro hle
    have hmin := isKineticHolderWith_kineticHolderSeminorm hf
    refine ⟨hC0, fun z hz w hw ↦ (hmin.2 z hz w hw).trans ?_⟩
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (kineticQuasiDist_nonneg z w) α)
  · intro hC
    exact csInf_le (bddBelow_isKineticHolderWith α f Q) hC

end KineticHolder

/-! ### 5. Hörmander Kinetic Vector Fields and Bracket Generation -/

section HormanderCommutator

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Free-transport differential operator $X_0 f(t, x, v) = (\partial_t + v \cdot \nabla_x) f(t, x,
v)$ on $\mathbb{R} \times E \times E$. -/
def kineticTransportOp (f : ℝ × E × E → ℝ) (z : ℝ × E × E) : ℝ :=
  deriv (fun s : ℝ ↦ f (s, z.2.1, z.2.2)) z.1 +
    fderiv ℝ (fun x : E ↦ f (z.1, x, z.2.2)) z.2.1 z.2.2

/-- Definitional unfolding of `kineticTransportOp`. -/
theorem kineticTransportOp_def (f : ℝ × E × E → ℝ) (z : ℝ × E × E) :
    kineticTransportOp f z =
      deriv (fun s : ℝ ↦ f (s, z.2.1, z.2.2)) z.1 +
        fderiv ℝ (fun x : E ↦ f (z.1, x, z.2.2)) z.2.1 z.2.2 := (rfl)

/-- Directional velocity derivative $(w \cdot \nabla_v f)(t, x, v)$ along $w \in E$. -/
def velDirectionalOp (w : E) (f : ℝ × E × E → ℝ) (z : ℝ × E × E) : ℝ :=
  fderiv ℝ (fun v : E ↦ f (z.1, z.2.1, v)) z.2.2 w

/-- Definitional unfolding of `velDirectionalOp`. -/
theorem velDirectionalOp_def (w : E) (f : ℝ × E × E → ℝ) (z : ℝ × E × E) :
    velDirectionalOp w f z = fderiv ℝ (fun v : E ↦ f (z.1, z.2.1, v)) z.2.2 w := (rfl)

/-- Directional spatial derivative $(w \cdot \nabla_x f)(t, x, v)$ along $w \in E$. -/
def posDirectionalOp (w : E) (f : ℝ × E × E → ℝ) (z : ℝ × E × E) : ℝ :=
  fderiv ℝ (fun x : E ↦ f (z.1, x, z.2.2)) z.2.1 w

/-- Definitional unfolding of `posDirectionalOp`. -/
theorem posDirectionalOp_def (w : E) (f : ℝ × E × E → ℝ) (z : ℝ × E × E) :
    posDirectionalOp w f z = fderiv ℝ (fun x : E ↦ f (z.1, x, z.2.2)) z.2.1 w := (rfl)

/-- When $f$ is Fréchet differentiable at $z = (t, x, v)$, `kineticTransportOp f z` coincides with
the directional Fréchet derivative of $f$ along $(1, v, 0)$. -/
theorem kineticTransportOp_eq_fderiv {f : ℝ × E × E → ℝ} {z : ℝ × E × E}
    (hf : DifferentiableAt ℝ f z) :
    kineticTransportOp f z = fderiv ℝ f z (1, z.2.2, 0) := by
  have ht : HasDerivAt (fun s : ℝ ↦ f (s, z.2.1, z.2.2)) (fderiv ℝ f z (1, 0, 0)) z.1 := by
    have hp : HasDerivAt (fun s : ℝ ↦ (s, z.2.1, z.2.2)) (1, (0 : E), (0 : E)) z.1 :=
      (hasDerivAt_id z.1).prodMk ((hasDerivAt_const z.1 z.2.1).prodMk (hasDerivAt_const z.1 z.2.2))
    exact hf.hasFDerivAt.comp_hasDerivAt z.1 hp
  let Lx : E →L[ℝ] ℝ × E × E :=
    (0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))
  have hx : HasFDerivAt (fun x : E ↦ f (z.1, x, z.2.2)) ((fderiv ℝ f z).comp Lx) z.2.1 := by
    have hp : HasFDerivAt (fun x : E ↦ (z.1, x, z.2.2)) Lx z.2.1 :=
      (hasFDerivAt_const z.1 z.2.1).prodMk ((hasFDerivAt_id z.2.1).prodMk
        (hasFDerivAt_const z.2.2 z.2.1))
    exact hf.hasFDerivAt.comp z.2.1 hp
  rw [kineticTransportOp_def, ht.deriv, hx.fderiv]
  simp only [Lx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.id_apply, ← ContinuousLinearMap.map_add]
  congr 1
  ext <;> simp

/-- When $f$ is Fréchet differentiable at $z$, `velDirectionalOp w f z` coincides with the
directional Fréchet derivative of $f$ along $(0, 0, w)$. -/
theorem velDirectionalOp_eq_fderiv (w : E) {f : ℝ × E × E → ℝ} {z : ℝ × E × E}
    (hf : DifferentiableAt ℝ f z) :
    velDirectionalOp w f z = fderiv ℝ f z (0, 0, w) := by
  let Lv : E →L[ℝ] ℝ × E × E :=
    (0 : E →L[ℝ] ℝ).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))
  have hv : HasFDerivAt (fun v : E ↦ f (z.1, z.2.1, v)) ((fderiv ℝ f z).comp Lv) z.2.2 := by
    have hp : HasFDerivAt (fun v : E ↦ (z.1, z.2.1, v)) Lv z.2.2 :=
      (hasFDerivAt_const z.1 z.2.2).prodMk ((hasFDerivAt_const z.2.1 z.2.2).prodMk
        (hasFDerivAt_id z.2.2))
    exact hf.hasFDerivAt.comp z.2.2 hp
  rw [velDirectionalOp_def, hv.fderiv]
  rfl

/-- When $f$ is Fréchet differentiable at $z$, `posDirectionalOp w f z` coincides with the
directional Fréchet derivative of $f$ along $(0, w, 0)$. -/
theorem posDirectionalOp_eq_fderiv (w : E) {f : ℝ × E × E → ℝ} {z : ℝ × E × E}
    (hf : DifferentiableAt ℝ f z) :
    posDirectionalOp w f z = fderiv ℝ f z (0, w, 0) := by
  let Lx : E →L[ℝ] ℝ × E × E :=
    (0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))
  have hx : HasFDerivAt (fun x : E ↦ f (z.1, x, z.2.2)) ((fderiv ℝ f z).comp Lx) z.2.1 := by
    have hp : HasFDerivAt (fun x : E ↦ (z.1, x, z.2.2)) Lx z.2.1 :=
      (hasFDerivAt_const z.1 z.2.1).prodMk ((hasFDerivAt_id z.2.1).prodMk
        (hasFDerivAt_const z.2.2 z.2.1))
    exact hf.hasFDerivAt.comp z.2.1 hp
  rw [posDirectionalOp_def, hx.fderiv]
  rfl

/-- **Hörmander commutator identity for kinetic transport**: for every $C^2$ function
$f : \mathbb{R} \times E \times E \to \mathbb{R}$, velocity direction $w \in E$, and phase-space
point $z = (t, x, v)$,
$(w \cdot \nabla_v)((\partial_t + v \cdot \nabla_x) f)(z) -
(\partial_t + v \cdot \nabla_x)(w \cdot \nabla_v f)(z) = (w \cdot \nabla_x f)(z)$. -/
theorem hormander_commutator_vel_transport {f : ℝ × E × E → ℝ} (hf : ContDiff ℝ 2 f) (w : E)
    (z : ℝ × E × E) :
    velDirectionalOp w (kineticTransportOp f) z -
        kineticTransportOp (velDirectionalOp w f) z =
      posDirectionalOp w f z := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by decide)
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by decide)
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) z := (hf'.differentiable (by decide)) z
  have hsymm : IsSymmSndFDerivAt ℝ f z :=
    (hf.contDiffAt).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have h_eq1 : kineticTransportOp f = fun q : ℝ × E × E ↦ fderiv ℝ f q (1, q.2.2, 0) := by
    funext q
    exact kineticTransportOp_eq_fderiv (hdiff q)
  have h_eq2 : velDirectionalOp w f = fun q : ℝ × E × E ↦ fderiv ℝ f q (0, 0, w) := by
    funext q
    exact velDirectionalOp_eq_fderiv w (hdiff q)
  let Lq : (ℝ × E × E) →L[ℝ] ℝ × E × E :=
    (0 : (ℝ × E × E) →L[ℝ] ℝ).prod
      (((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))).prod
        (0 : (ℝ × E × E) →L[ℝ] E))
  have hvec1 : HasFDerivAt (fun q : ℝ × E × E ↦ ((1 : ℝ), q.2.2, (0 : E))) Lq z :=
    (hasFDerivAt_const (1 : ℝ) z).prodMk
      (((ContinuousLinearMap.snd ℝ E E).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × E))).hasFDerivAt.prodMk
        (hasFDerivAt_const (0 : E) z))
  have hd1 : HasFDerivAt (kineticTransportOp f)
      ((fderiv ℝ f z).comp Lq +
        (ContinuousLinearMap.apply ℝ ℝ (1, z.2.2, (0 : E))).comp (fderiv ℝ (fderiv ℝ f) z)) z := by
    rw [h_eq1]
    exact hdf'.hasFDerivAt.clm_apply hvec1
  have hd2 : HasFDerivAt (velDirectionalOp w f)
      ((fderiv ℝ f z).comp (0 : (ℝ × E × E) →L[ℝ] ℝ × E × E) +
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : E), w)).comp
          (fderiv ℝ (fderiv ℝ f) z)) z := by
    rw [h_eq2]
    exact hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (0 : E), w) z)
  rw [velDirectionalOp_eq_fderiv w hd1.differentiableAt,
    kineticTransportOp_eq_fderiv hd2.differentiableAt,
    posDirectionalOp_eq_fderiv w (hdiff z), hd1.fderiv, hd2.fderiv]
  have hLq : Lq (0, 0, w) = (0, w, 0) := rfl
  change fderiv ℝ f z (Lq (0, 0, w)) + fderiv ℝ (fderiv ℝ f) z (0, 0, w) (1, z.2.2, 0) -
      (fderiv ℝ f z 0 + fderiv ℝ (fderiv ℝ f) z (1, z.2.2, 0) (0, 0, w)) =
    fderiv ℝ f z (0, w, 0)
  rw [hLq, map_zero, zero_add, hsymm.eq (0, 0, w) (1, z.2.2, 0)]
  ring

/-- **Bracket-generating tangent-space theorem**: at every basepoint $z = (t, x, v) \in \mathbb{R}
\times E \times E$, the drift vector $(1, v, 0)$, the velocity directions $(0, 0, w)$ ($w \in E$),
and their first commutators $(0, u, 0)$ ($u \in E$) span the entire phase space
$\mathbb{R} \times E \times E$. -/
theorem span_hormander_kinetic_directions (z : ℝ × E × E) :
    Submodule.span ℝ
      ({((1 : ℝ), z.2.2, (0 : E))} ∪ (Set.range fun w : E ↦ ((0 : ℝ), (0 : E), w)) ∪
        (Set.range fun u : E ↦ ((0 : ℝ), u, (0 : E)))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨t, x, v⟩ _
  have h0 : ((1 : ℝ), z.2.2, (0 : E)) ∈ Submodule.span ℝ
      ({((1 : ℝ), z.2.2, (0 : E))} ∪ (Set.range fun w : E ↦ ((0 : ℝ), (0 : E), w)) ∪
        (Set.range fun u : E ↦ ((0 : ℝ), u, (0 : E)))) :=
    Submodule.subset_span (Or.inl (Or.inl rfl))
  have hv : ((0 : ℝ), (0 : E), v) ∈ Submodule.span ℝ
      ({((1 : ℝ), z.2.2, (0 : E))} ∪ (Set.range fun w : E ↦ ((0 : ℝ), (0 : E), w)) ∪
        (Set.range fun u : E ↦ ((0 : ℝ), u, (0 : E)))) :=
    Submodule.subset_span (Or.inl (Or.inr ⟨v, rfl⟩))
  have hx : ((0 : ℝ), x - t • z.2.2, (0 : E)) ∈ Submodule.span ℝ
      ({((1 : ℝ), z.2.2, (0 : E))} ∪ (Set.range fun w : E ↦ ((0 : ℝ), (0 : E), w)) ∪
        (Set.range fun u : E ↦ ((0 : ℝ), u, (0 : E)))) :=
    Submodule.subset_span (Or.inr ⟨x - t • z.2.2, rfl⟩)
  have hdecomp : (t, x, v) =
      t • ((1 : ℝ), z.2.2, (0 : E)) + ((0 : ℝ), x - t • z.2.2, (0 : E)) +
        ((0 : ℝ), (0 : E), v) := by
    ext <;> simp
  rw [hdecomp]
  exact add_mem (add_mem (Submodule.smul_mem _ t h0) hx) hv

end HormanderCommutator

end KineticGeometry
