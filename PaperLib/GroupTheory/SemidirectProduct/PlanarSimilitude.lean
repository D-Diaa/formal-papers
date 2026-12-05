module

public import PaperLib.Geometry.Euclidean.VisibilityReflection
public import PaperLib.GroupTheory.SemidirectProduct.AffineSemidirect
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.RingTheory.Complex

/-!
# Planar Similitude Group, Semidirect Decomposition, and Invariant Measures

This module formalizes the two-dimensional orientation-preserving Euclidean similitude group
$\mathrm{SIM}(2)$ in both its geometric realization $(\mathbb{R}_{>0} \times \mathbb{S}^1) \ltimes
\mathbb{R}^2$ acting on $\mathbb{R}^2$ and its complex phase-space realization
$\mathbb{C}^\times \ltimes \mathbb{C}$, proves their group isomorphisms with each other and with
`AffineSemidirectGroup ℂˣ ℂ`, establishes left-invariance of four-dimensional Lebesgue measure on
$\mathbb{C} \times \mathbb{C}$ and scale-inversion invariance of $|\mathbf{q}|^{-2}\,\mathrm{d}^2
\mathbf{q}$ on $\mathbb{C}$, and proves commutativity and associativity of two-dimensional affine
convolution.

## Main declarations

- `Similitude.circleAct`, `Similitude.rotMatrix2D`, `Similitude.circleAct_exp_eq_toEuclideanLin`:
  rotation action of $\mathbb{S}^1$ on $\mathbb{R}^2$ via `EuclideanGeometry.planarComplexEquiv`,
  and its matrix realization.
- `Similitude.SimilitudeGeom2D`: geometric planar similitude group
  $(\mathbb{R}_{>0} \times \mathbb{S}^1) \ltimes \mathbb{R}^2$ with its standard affine action on
  $\mathbb{R}^2$.
- `Similitude.Similitude2D`: complex phase-space similitude group $\mathbb{C}^\times \ltimes
  \mathbb{C}$ equipped with the product topology of $\mathbb{C}^\times \times \mathbb{C}$
  (`Similitude.Similitude2D.instTopologicalSpace`).
- `Similitude.similitudeGeomEquiv`, `Similitude.similitudeShiftDistribMulAction`,
  `Similitude.similitudeShiftAut`, `Similitude.similitudeEquivSemidirectProduct`,
  `Similitude.similitudeEquivAffineSemidirect`: group isomorphisms
  $\mathrm{SIM}_{\mathrm{geom}}(2) \simeq* \mathrm{SIM}(2)$ and semidirect product decompositions,
  together with non-commutativity witnesses `Similitude.Similitude2D.not_commute_witness` and
  `Similitude.SimilitudeGeom2D.not_commute_witness`.
- `Similitude.similitudeLeftAct`, `Similitude.integral_similitudeLeftAct`,
  `Similitude.integral_mul_div_normSq`, `Similitude.integral_inv_div_normSq`: left-invariance of
  Lebesgue measure on $\mathbb{C} \times \mathbb{C}$ under `Similitude.Similitude2D` and
  multiplicative/inversion invariance of $|\mathbf{q}|^{-2}\,\mathrm{d}^2\mathbf{q}$.
- `Similitude.affineConv2D`, `Similitude.affineConv2D_comm`, `Similitude.affineConv2D_assoc`:
  two-dimensional affine convolution and its commutativity and associativity laws.
-/

public section

open EuclideanGeometry MeasureTheory Set

namespace Similitude

section PlanarComplex

/-- Planar rotation of $x \in \mathbb{R}^2$ by a unit complex number $u \in \mathbb{S}^1$ induced by
complex multiplication under `EuclideanGeometry.planarComplexEquiv`. -/
noncomputable def circleAct (u : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarComplexEquiv.symm ((u : ℂ) * planarComplexEquiv x)

/-- Definitional unfolding of `circleAct`. -/
lemma circleAct_def (u : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    circleAct u x = planarComplexEquiv.symm ((u : ℂ) * planarComplexEquiv x) := by rfl

/-- Rotation by $1 \in \mathbb{S}^1$ acts as the identity on $\mathbb{R}^2$. -/
@[simp] lemma one_circleAct (x : EuclideanSpace ℝ (Fin 2)) : circleAct 1 x = x := by
  rw [circleAct_def, Circle.coe_one, one_mul, planarComplexEquiv.symm_apply_apply]

/-- Rotation by a product $u_1 u_2 \in \mathbb{S}^1$ is the composition of rotations by $u_1$ and
$u_2$. -/
@[simp] lemma mul_circleAct (u₁ u₂ : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    circleAct (u₁ * u₂) x = circleAct u₁ (circleAct u₂ x) := by
  rw [circleAct_def, circleAct_def, circleAct_def, planarComplexEquiv.apply_symm_apply,
    Circle.coe_mul, mul_assoc]

/-- Left cancellation of `circleAct` under circle inversion. -/
@[simp] lemma inv_circleAct (u : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    circleAct u⁻¹ (circleAct u x) = x := by
  rw [← mul_circleAct, inv_mul_cancel, one_circleAct]

/-- Right cancellation of `circleAct` under circle inversion. -/
@[simp] lemma circleAct_inv (u : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    circleAct u (circleAct u⁻¹ x) = x := by
  rw [← mul_circleAct, mul_inv_cancel, one_circleAct]

/-- Rotation by $u \in \mathbb{S}^1$ fixes the origin $0 \in \mathbb{R}^2$. -/
@[simp] lemma circleAct_zero (u : Circle) : circleAct u 0 = 0 := by
  rw [circleAct_def, map_zero, mul_zero, map_zero]

/-- Rotation by $u \in \mathbb{S}^1$ distributes over vector addition on $\mathbb{R}^2$. -/
@[simp] lemma circleAct_add (u : Circle) (x y : EuclideanSpace ℝ (Fin 2)) :
    circleAct u (x + y) = circleAct u x + circleAct u y := by
  rw [circleAct_def, map_add, mul_add, map_add, circleAct_def, circleAct_def]

/-- Rotation by $u \in \mathbb{S}^1$ commutes with negation on $\mathbb{R}^2$. -/
@[simp] lemma circleAct_neg (u : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    circleAct u (-x) = -circleAct u x := by
  rw [circleAct_def, map_neg, mul_neg, map_neg, circleAct_def]

/-- Rotation by $u \in \mathbb{S}^1$ commutes with subtraction on $\mathbb{R}^2$. -/
@[simp] lemma circleAct_sub (u : Circle) (x y : EuclideanSpace ℝ (Fin 2)) :
    circleAct u (x - y) = circleAct u x - circleAct u y := by
  rw [circleAct_def, map_sub, mul_sub, map_sub, circleAct_def, circleAct_def]

/-- Rotation by $u \in \mathbb{S}^1$ commutes with real scalar multiplication on $\mathbb{R}^2$. -/
@[simp] lemma circleAct_smul (u : Circle) (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleAct u (r • x) = r • circleAct u x := by
  rw [circleAct_def, map_smul, Complex.real_smul, mul_left_comm, ← Complex.real_smul, map_smul,
    circleAct_def]

/-- Rotation by $u \in \mathbb{S}^1$ preserves Euclidean norm on $\mathbb{R}^2$. -/
@[simp] lemma norm_circleAct (u : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖circleAct u x‖ = ‖x‖ := by
  rw [circleAct_def, LinearIsometryEquiv.norm_map, norm_mul, Circle.norm_coe, one_mul,
    LinearIsometryEquiv.norm_map]

/-- The standard $2 \times 2$ counter-clockwise rotation matrix $R(\theta)$ by angle
$\theta \in \mathbb{R}$. -/
noncomputable def rotMatrix2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `rotMatrix2D`. -/
lemma rotMatrix2D_def (θ : ℝ) :
    rotMatrix2D θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by rfl

/-- Rotation by angle $0$ gives the $2 \times 2$ identity matrix. -/
@[simp] lemma rotMatrix2D_zero : rotMatrix2D 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatrix2D_def]

/-- Matrix product of planar rotation matrices adds angles. -/
lemma rotMatrix2D_add (θ₁ θ₂ : ℝ) :
    rotMatrix2D (θ₁ + θ₂) = rotMatrix2D θ₁ * rotMatrix2D θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrix2D_def, Real.cos_add, Real.sin_add] <;> ring

/-- Every planar rotation matrix `rotMatrix2D θ` has determinant $1$. -/
lemma rotMatrix2D_det (θ : ℝ) : (rotMatrix2D θ).det = 1 := by
  rw [rotMatrix2D_def, Matrix.det_fin_two_of]; simp [← sq, Real.cos_sq_add_sin_sq]

/-- Planar rotation by `Circle.exp θ` coincides with the Euclidean linear map induced by
`rotMatrix2D θ`. -/
theorem circleAct_exp_eq_toEuclideanLin (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleAct (Circle.exp θ) x = Matrix.toEuclideanLin (rotMatrix2D θ) x := by
  ext i
  fin_cases i <;>
    simp [circleAct_def, rotMatrix2D_def, Circle.coe_exp, Complex.exp_mul_I,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct] <;>
    ring

end PlanarComplex

section SimilitudeGroups

/-- The geometric planar similitude group $(\mathbb{R}_{>0} \times \mathbb{S}^1) \ltimes
\mathbb{R}^2$ of orientation-preserving affine similarities of $\mathbb{R}^2$. -/
@[ext]
structure SimilitudeGeom2D where
  /-- Positive dilation factor $a \in \mathbb{R}_{>0}$. -/
  scale : {a : ℝ // 0 < a}
  /-- Planar rotation parameter $u \in \mathbb{S}^1$. -/
  rot : Circle
  /-- Translation vector $\mathbf{b} \in \mathbb{R}^2$. -/
  trans : EuclideanSpace ℝ (Fin 2)

namespace SimilitudeGeom2D

/-- Identity element $(1, 1, 0)$ of `SimilitudeGeom2D`. -/
noncomputable instance instOne : One SimilitudeGeom2D := ⟨⟨1, 1, 0⟩⟩

/-- Definitional unfolding of `1 : SimilitudeGeom2D`. -/
lemma one_def : (1 : SimilitudeGeom2D) = ⟨1, 1, 0⟩ := rfl

/-- Scale component of `1 : SimilitudeGeom2D`. -/
@[simp, grind =] lemma one_scale : (1 : SimilitudeGeom2D).scale = 1 := rfl

/-- Rotation component of `1 : SimilitudeGeom2D`. -/
@[simp, grind =] lemma one_rot : (1 : SimilitudeGeom2D).rot = 1 := rfl

/-- Translation component of `1 : SimilitudeGeom2D`. -/
@[simp, grind =] lemma one_trans : (1 : SimilitudeGeom2D).trans = 0 := rfl

/-- Group multiplication $(a_1, u_1, \mathbf{b}_1)(a_2, u_2, \mathbf{b}_2) =
(a_1 a_2, u_1 u_2, a_1 (u_1 \cdot \mathbf{b}_2) + \mathbf{b}_1)$ on `SimilitudeGeom2D`. -/
noncomputable instance instMul : Mul SimilitudeGeom2D :=
  ⟨fun g₁ g₂ ↦ ⟨g₁.scale * g₂.scale, g₁.rot * g₂.rot,
    g₁.scale.1 • circleAct g₁.rot g₂.trans + g₁.trans⟩⟩

/-- Definitional unfolding of multiplication on `SimilitudeGeom2D`. -/
lemma mul_def (g₁ g₂ : SimilitudeGeom2D) :
    g₁ * g₂ = ⟨g₁.scale * g₂.scale, g₁.rot * g₂.rot,
      g₁.scale.1 • circleAct g₁.rot g₂.trans + g₁.trans⟩ := rfl

/-- Scale component of a product in `SimilitudeGeom2D`. -/
@[simp, grind =] lemma mul_scale (g₁ g₂ : SimilitudeGeom2D) :
    (g₁ * g₂).scale = g₁.scale * g₂.scale := rfl

/-- Rotation component of a product in `SimilitudeGeom2D`. -/
@[simp, grind =] lemma mul_rot (g₁ g₂ : SimilitudeGeom2D) :
    (g₁ * g₂).rot = g₁.rot * g₂.rot := rfl

/-- Translation component of a product in `SimilitudeGeom2D`. -/
@[simp, grind =] lemma mul_trans (g₁ g₂ : SimilitudeGeom2D) :
    (g₁ * g₂).trans = g₁.scale.1 • circleAct g₁.rot g₂.trans + g₁.trans := rfl

/-- Group inverse $(a, u, \mathbf{b})^{-1} = (a^{-1}, u^{-1}, -a^{-1}(u^{-1} \cdot \mathbf{b}))$
on `SimilitudeGeom2D`. -/
noncomputable instance instInv : Inv SimilitudeGeom2D :=
  ⟨fun g ↦ ⟨g.scale⁻¹, g.rot⁻¹, -(g.scale.1⁻¹ • circleAct g.rot⁻¹ g.trans)⟩⟩

/-- Definitional unfolding of inversion on `SimilitudeGeom2D`. -/
lemma inv_def (g : SimilitudeGeom2D) :
    g⁻¹ = ⟨g.scale⁻¹, g.rot⁻¹, -(g.scale.1⁻¹ • circleAct g.rot⁻¹ g.trans)⟩ := rfl

/-- Scale component of the inverse in `SimilitudeGeom2D`. -/
@[simp, grind =] lemma inv_scale (g : SimilitudeGeom2D) : g⁻¹.scale = g.scale⁻¹ := rfl

/-- Rotation component of the inverse in `SimilitudeGeom2D`. -/
@[simp, grind =] lemma inv_rot (g : SimilitudeGeom2D) : g⁻¹.rot = g.rot⁻¹ := rfl

/-- Translation component of the inverse in `SimilitudeGeom2D`. -/
@[simp, grind =] lemma inv_trans (g : SimilitudeGeom2D) :
    g⁻¹.trans = -(g.scale.1⁻¹ • circleAct g.rot⁻¹ g.trans) := rfl

/-- Group structure on `SimilitudeGeom2D`. -/
noncomputable instance instGroup : Group SimilitudeGeom2D where
  mul_assoc g₁ g₂ g₃ := by
    ext1
    · exact mul_assoc g₁.scale g₂.scale g₃.scale
    · exact mul_assoc g₁.rot g₂.rot g₃.rot
    · simp [smul_smul, add_assoc]
  one_mul g := by ext1 <;> simp
  mul_one g := by ext1 <;> simp
  inv_mul_cancel g := by ext1 <;> simp

/-- `SimilitudeGeom2D` is nontrivial. -/
instance instNontrivial : Nontrivial SimilitudeGeom2D :=
  ⟨⟨1, ⟨1, 1, WithLp.toLp 2 ![1, 0]⟩, fun h ↦ by
    have ht := congr_arg (fun g : SimilitudeGeom2D ↦ g.trans 0) h; simp at ht⟩⟩

/-- Standard affine similarity action $(a, u, \mathbf{b}) \cdot \mathbf{x} =
a(u \cdot \mathbf{x}) + \mathbf{b}$ of `SimilitudeGeom2D` on $\mathbb{R}^2$. -/
noncomputable instance instSMul : SMul SimilitudeGeom2D (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun g x ↦ g.scale.1 • circleAct g.rot x + g.trans⟩

/-- Evaluation of the affine action of `SimilitudeGeom2D` on $\mathbb{R}^2$. -/
@[simp, grind =] lemma smul_def (g : SimilitudeGeom2D) (x : EuclideanSpace ℝ (Fin 2)) :
    g • x = g.scale.1 • circleAct g.rot x + g.trans := rfl

/-- `SimilitudeGeom2D` acts on $\mathbb{R}^2$ by left group action. -/
noncomputable instance instMulAction : MulAction SimilitudeGeom2D (EuclideanSpace ℝ (Fin 2)) where
  one_smul x := by simp
  mul_smul g₁ g₂ x := by simp [smul_smul, add_assoc]

end SimilitudeGeom2D

/-- The complex phase-space similitude group $\mathrm{SIM}(2) = \mathbb{C}^\times \ltimes
\mathbb{C}$ with multiplication $(\mathbf{q}_1, \mathbf{p}_1)(\mathbf{q}_2, \mathbf{p}_2) =
(\mathbf{q}_1 \mathbf{q}_2, \mathbf{p}_2 / \overline{\mathbf{q}_1} + \mathbf{p}_1)$. -/
@[ext]
structure Similitude2D where
  /-- Nonzero complex scale-rotation parameter $\mathbf{q} \in \mathbb{C}^\times$. -/
  scale : ℂˣ
  /-- Complex phase-space shift $\mathbf{p} \in \mathbb{C}$. -/
  shift : ℂ

namespace Similitude2D

/-- Identity element $(1, 0)$ of `Similitude2D`. -/
instance instOne : One Similitude2D := ⟨⟨1, 0⟩⟩

/-- Definitional unfolding of `1 : Similitude2D`. -/
lemma one_def : (1 : Similitude2D) = ⟨1, 0⟩ := rfl

/-- Scale component of `1 : Similitude2D`. -/
@[simp, grind =] lemma one_scale : (1 : Similitude2D).scale = 1 := rfl

/-- Shift component of `1 : Similitude2D`. -/
@[simp, grind =] lemma one_shift : (1 : Similitude2D).shift = 0 := rfl

/-- Group multiplication $(\mathbf{q}_1, \mathbf{p}_1)(\mathbf{q}_2, \mathbf{p}_2) =
(\mathbf{q}_1 \mathbf{q}_2, \mathbf{p}_2 / \overline{\mathbf{q}_1} + \mathbf{p}_1)$ on
`Similitude2D`. -/
noncomputable instance instMul : Mul Similitude2D :=
  ⟨fun g₁ g₂ ↦ ⟨g₁.scale * g₂.scale, g₂.shift / star (g₁.scale : ℂ) + g₁.shift⟩⟩

/-- Definitional unfolding of multiplication on `Similitude2D`. -/
lemma mul_def (g₁ g₂ : Similitude2D) :
    g₁ * g₂ = ⟨g₁.scale * g₂.scale, g₂.shift / star (g₁.scale : ℂ) + g₁.shift⟩ := rfl

/-- Scale component of a product in `Similitude2D`. -/
@[simp, grind =] lemma mul_scale (g₁ g₂ : Similitude2D) :
    (g₁ * g₂).scale = g₁.scale * g₂.scale := rfl

/-- Shift component of a product in `Similitude2D`. -/
@[simp, grind =] lemma mul_shift (g₁ g₂ : Similitude2D) :
    (g₁ * g₂).shift = g₂.shift / star (g₁.scale : ℂ) + g₁.shift := rfl

/-- Group inverse $(\mathbf{q}, \mathbf{p})^{-1} = (\mathbf{q}^{-1}, -\overline{\mathbf{q}}\,
\mathbf{p})$ on `Similitude2D`. -/
instance instInv : Inv Similitude2D :=
  ⟨fun g ↦ ⟨g.scale⁻¹, -star (g.scale : ℂ) * g.shift⟩⟩

/-- Definitional unfolding of inversion on `Similitude2D`. -/
lemma inv_def (g : Similitude2D) :
    g⁻¹ = ⟨g.scale⁻¹, -star (g.scale : ℂ) * g.shift⟩ := rfl

/-- Scale component of the inverse in `Similitude2D`. -/
@[simp, grind =] lemma inv_scale (g : Similitude2D) : g⁻¹.scale = g.scale⁻¹ := rfl

/-- Shift component of the inverse in `Similitude2D`. -/
@[simp, grind =] lemma inv_shift (g : Similitude2D) :
    g⁻¹.shift = -star (g.scale : ℂ) * g.shift := rfl

/-- Group structure on `Similitude2D`. -/
noncomputable instance instGroup : Group Similitude2D where
  mul_assoc g₁ g₂ g₃ := by
    ext1
    · exact mul_assoc g₁.scale g₂.scale g₃.scale
    · simp [add_div, div_div, star_mul, mul_comm, add_assoc]
  one_mul g := by ext1 <;> simp
  mul_one g := by ext1 <;> simp
  inv_mul_cancel g := by ext1; exacts [inv_mul_cancel g.scale, by simp [mul_comm]]

/-- `Similitude2D` is nontrivial. -/
instance instNontrivial : Nontrivial Similitude2D :=
  ⟨⟨1, ⟨1, 1⟩, fun h ↦ one_ne_zero (congr_arg Similitude2D.shift h).symm⟩⟩

/-- Product-induced topology on `Similitude2D` from `(g.scale, g.shift) ∈ ℂˣ × ℂ`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace Similitude2D :=
  TopologicalSpace.induced (fun g : Similitude2D ↦ (g.scale, g.shift)) inferInstance

end Similitude2D

end SimilitudeGroups

section Isomorphisms

private lemma star_coe_circle_eq_inv (u : Circle) : star (u : ℂ) = (u : ℂ)⁻¹ := by
  have hmul : (u : ℂ) * star (u : ℂ) = 1 := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (u : ℂ)
  exact eq_inv_of_mul_eq_one_right hmul

/-- Group isomorphism $\Phi : \mathrm{SIM}_{\mathrm{geom}}(2) \xrightarrow{\sim} \mathrm{SIM}(2)$
sending $(a, u, \mathbf{b})$ to $(a^{-1} u, \mathbf{b})$. -/
noncomputable def similitudeGeomEquiv : SimilitudeGeom2D ≃* Similitude2D where
  toFun g :=
    ⟨Units.mk0 ((g.scale.1⁻¹ : ℂ) * (g.rot : ℂ))
      (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr g.scale.2.ne'))
        (Circle.coe_ne_zero g.rot)),
      planarComplexEquiv g.trans⟩
  invFun g :=
    ⟨⟨‖(g.scale : ℂ)‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr g.scale.ne_zero)⟩,
      ⟨(g.scale : ℂ) / ‖(g.scale : ℂ)‖, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.mpr g.scale.ne_zero),
          div_self (norm_ne_zero_iff.mpr g.scale.ne_zero)])⟩,
      planarComplexEquiv.symm g.shift⟩
  left_inv g := by
    have hpos : (0 : ℝ) < g.scale.1 := g.scale.2
    have hnorm : ‖(g.scale.1⁻¹ : ℂ) * (g.rot : ℂ)‖ = g.scale.1⁻¹ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        mem_sphere_zero_iff_norm.mp g.rot.2, mul_one]
    ext1
    · exact Subtype.ext (by dsimp only; rw [Units.val_mk0, hnorm, inv_inv])
    · exact Subtype.ext (by
        dsimp only; rw [Units.val_mk0, hnorm, Complex.ofReal_inv,
          mul_div_cancel_left₀ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'))])
    · exact planarComplexEquiv.symm_apply_apply g.trans
  right_inv g := by
    have hnorm : (‖(g.scale : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr g.scale.ne_zero)
    ext1
    · exact Units.ext (by
        dsimp only; rw [Units.val_mk0, Complex.ofReal_inv, inv_inv]; exact mul_div_cancel₀ _ hnorm)
    · exact planarComplexEquiv.apply_symm_apply g.shift
  map_mul' g₁ g₂ := by
    have hstar : star ((g₁.scale.1⁻¹ : ℂ) * (g₁.rot : ℂ)) =
        ((g₁.scale.1 : ℂ) * (g₁.rot : ℂ))⁻¹ := by
      rw [star_mul, star_coe_circle_eq_inv]; simp [mul_comm]
    ext1
    · exact Units.ext (by simp [Circle.coe_mul]; ring)
    · simp only [SimilitudeGeom2D.mul_trans, map_add, map_smul, circleAct_def,
        planarComplexEquiv.apply_symm_apply, Similitude2D.mul_shift, Units.val_mk0, hstar,
        Complex.real_smul, div_inv_eq_mul]
      ring

/-- Forward evaluation of `similitudeGeomEquiv`. -/
@[simp, grind =] lemma similitudeGeomEquiv_apply (g : SimilitudeGeom2D) :
    similitudeGeomEquiv g =
      ⟨Units.mk0 ((g.scale.1⁻¹ : ℂ) * (g.rot : ℂ))
        (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr g.scale.2.ne'))
          (Circle.coe_ne_zero g.rot)),
        planarComplexEquiv g.trans⟩ := by rfl

/-- Inverse evaluation of `similitudeGeomEquiv`. -/
@[simp, grind =] lemma similitudeGeomEquiv_symm_apply (g : Similitude2D) :
    similitudeGeomEquiv.symm g =
      ⟨⟨‖(g.scale : ℂ)‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr g.scale.ne_zero)⟩,
        ⟨(g.scale : ℂ) / ‖(g.scale : ℂ)‖, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (norm_pos_iff.mpr g.scale.ne_zero),
            div_self (norm_ne_zero_iff.mpr g.scale.ne_zero)])⟩,
        planarComplexEquiv.symm g.shift⟩ := by rfl

/-- Distributive action $\mathbf{q} \bullet \mathbf{p} = \mathbf{p} / \overline{\mathbf{q}}$ of
$\mathbb{C}^\times$ on $\mathbb{C}$ governing the semidirect product law of `Similitude2D`. -/
@[instance_reducible]
noncomputable def similitudeShiftDistribMulAction : DistribMulAction ℂˣ ℂ where
  smul q p := p / star (q : ℂ)
  one_smul p := by change p / star ((1 : ℂˣ) : ℂ) = p; simp
  mul_smul q₁ q₂ p := by
    change p / star ((q₁ * q₂ : ℂˣ) : ℂ) = (p / star (q₂ : ℂ)) / star (q₁ : ℂ)
    simp [div_div, star_mul, mul_comm]
  smul_zero q := by change (0 : ℂ) / star (q : ℂ) = 0; simp
  smul_add q p₁ p₂ := by
    change (p₁ + p₂) / star (q : ℂ) = p₁ / star (q : ℂ) + p₂ / star (q : ℂ); simp [add_div]

/-- Definitional unfolding of `similitudeShiftDistribMulAction`. -/
lemma similitudeShiftDistribMulAction_def :
    similitudeShiftDistribMulAction =
      { smul := fun q p ↦ p / star (q : ℂ)
        one_smul := fun p ↦ by change p / star ((1 : ℂˣ) : ℂ) = p; simp
        mul_smul := fun q₁ q₂ p ↦ by
          change p / star ((q₁ * q₂ : ℂˣ) : ℂ) = (p / star (q₂ : ℂ)) / star (q₁ : ℂ)
          simp [div_div, star_mul, mul_comm]
        smul_zero := fun q ↦ by change (0 : ℂ) / star (q : ℂ) = 0; simp
        smul_add := fun q p₁ p₂ ↦ by
          change (p₁ + p₂) / star (q : ℂ) = p₁ / star (q : ℂ) + p₂ / star (q : ℂ)
          simp [add_div] } := by rfl

/-- Automorphism representation $\mathbb{C}^\times \to* \mathrm{MulAut}(\mathrm{Multiplicative}\,
\mathbb{C})$ sending $\mathbf{q}$ to multiplication by $\overline{\mathbf{q}}^{-1}$ in
$\mathrm{Multiplicative}\,\mathbb{C}$. -/
noncomputable def similitudeShiftAut : ℂˣ →* MulAut (Multiplicative ℂ) where
  toFun q :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x / star (q : ℂ))
      invFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x * star (q : ℂ))
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul, add_div, ofAdd_add] }
  map_one' := by ext x; simp
  map_mul' q₁ q₂ := by ext x; simp [div_div, star_mul, mul_comm]

/-- Evaluation of `similitudeShiftAut` at $\mathbf{q} \in \mathbb{C}^\times$ and
$x \in \mathrm{Multiplicative}\,\mathbb{C}$. -/
@[simp, grind =] lemma similitudeShiftAut_apply (q : ℂˣ) (x : Multiplicative ℂ) :
    similitudeShiftAut q x = Multiplicative.ofAdd (Multiplicative.toAdd x / star (q : ℂ)) := by rfl

/-- Canonical multiplicative isomorphism between `Similitude2D` and Mathlib's external semidirect
product $\mathrm{Multiplicative}\,\mathbb{C} \rtimes_{\varphi} \mathbb{C}^\times$. -/
noncomputable def similitudeEquivSemidirectProduct :
    Similitude2D ≃* Multiplicative ℂ ⋊[similitudeShiftAut] ℂˣ where
  toFun g := ⟨Multiplicative.ofAdd g.shift, g.scale⟩
  invFun p := ⟨p.right, Multiplicative.toAdd p.left⟩
  left_inv g := by ext <;> rfl
  right_inv p := by ext <;> rfl
  map_mul' g₁ g₂ := by
    ext
    · simp [SemidirectProduct.mul_left, ofAdd_add, add_comm]
    · rfl

/-- Definitional unfolding of `similitudeEquivSemidirectProduct`. -/
lemma similitudeEquivSemidirectProduct_def :
    similitudeEquivSemidirectProduct =
      { toFun := fun g ↦ ⟨Multiplicative.ofAdd g.shift, g.scale⟩
        invFun := fun p ↦ ⟨p.right, Multiplicative.toAdd p.left⟩
        left_inv := fun g ↦ by ext <;> rfl
        right_inv := fun p ↦ by ext <;> rfl
        map_mul' := fun g₁ g₂ ↦ by
          ext
          · simp [SemidirectProduct.mul_left, ofAdd_add, add_comm]
          · rfl } := by rfl

/-- Forward evaluation of `similitudeEquivSemidirectProduct`. -/
@[simp, grind =] lemma similitudeEquivSemidirectProduct_apply (g : Similitude2D) :
    similitudeEquivSemidirectProduct g = ⟨Multiplicative.ofAdd g.shift, g.scale⟩ := by rfl

/-- Inverse evaluation of `similitudeEquivSemidirectProduct`. -/
@[simp, grind =] lemma similitudeEquivSemidirectProduct_symm_apply
    (p : Multiplicative ℂ ⋊[similitudeShiftAut] ℂˣ) :
    similitudeEquivSemidirectProduct.symm p = ⟨p.right, Multiplicative.toAdd p.left⟩ := by rfl

/-- Canonical multiplicative isomorphism `Similitude2D ≃* AffineSemidirectGroup ℂˣ ℂ` sending
$(\mathbf{q}, \mathbf{p})$ to $(\overline{\mathbf{q}}^{-1}, \mathbf{p})$. -/
noncomputable def similitudeEquivAffineSemidirect :
    Similitude2D ≃* AffineSemidirectGroup ℂˣ ℂ where
  toFun g := ⟨(star g.scale)⁻¹, g.shift⟩
  invFun p := ⟨(star p.levi)⁻¹, p.rad⟩
  left_inv g := by ext <;> simp
  right_inv p := by ext <;> simp
  map_mul' g₁ g₂ := by
    ext
    · simp [mul_comm]
    · simp [Units.smul_def, div_eq_inv_mul, add_comm]

/-- Definitional unfolding of `similitudeEquivAffineSemidirect`. -/
lemma similitudeEquivAffineSemidirect_def :
    similitudeEquivAffineSemidirect =
      { toFun := fun g ↦ ⟨(star g.scale)⁻¹, g.shift⟩
        invFun := fun p ↦ ⟨(star p.levi)⁻¹, p.rad⟩
        left_inv := fun g ↦ by ext <;> simp
        right_inv := fun p ↦ by ext <;> simp
        map_mul' := fun g₁ g₂ ↦ by
          ext
          · simp [mul_comm]
          · simp [Units.smul_def, div_eq_inv_mul, add_comm] } := by rfl

/-- Forward evaluation of `similitudeEquivAffineSemidirect`. -/
@[simp, grind =] lemma similitudeEquivAffineSemidirect_apply (g : Similitude2D) :
    similitudeEquivAffineSemidirect g = ⟨(star g.scale)⁻¹, g.shift⟩ := by rfl

/-- Inverse evaluation of `similitudeEquivAffineSemidirect`. -/
@[simp, grind =] lemma similitudeEquivAffineSemidirect_symm_apply
    (p : AffineSemidirectGroup ℂˣ ℂ) :
    similitudeEquivAffineSemidirect.symm p = ⟨(star p.levi)⁻¹, p.rad⟩ := by rfl

/-- Concrete non-commutativity witness for `Similitude2D`: $(2, 0)$ and $(1, 1)$ do not commute. -/
theorem Similitude2D.not_commute_witness :
    ¬ Commute (⟨Units.mk0 2 two_ne_zero, 0⟩ : Similitude2D) ⟨1, 1⟩ := by
  intro hcomm; have hshift := congr_arg Similitude2D.shift hcomm.eq; norm_num at hshift

/-- Concrete non-commutativity witness for `SimilitudeGeom2D`: pure dilation by $2$ and pure
unit translation along the first coordinate axis do not commute. -/
theorem SimilitudeGeom2D.not_commute_witness :
    ¬ Commute (⟨⟨2, two_pos⟩, 1, 0⟩ : SimilitudeGeom2D) ⟨1, 1, WithLp.toLp 2 ![1, 0]⟩ := by
  intro hcomm; have htrans := congr_arg (fun g : SimilitudeGeom2D ↦ g.trans 0) hcomm.eq
  simp at htrans

end Isomorphisms

section InvariantMeasures

/-- Left phase-space action $L_{(\mathbf{q}_0, \mathbf{p}_0)}(\mathbf{q}, \mathbf{p}) =
(\mathbf{q}_0 \mathbf{q}, \mathbf{p} / \overline{\mathbf{q}_0} + \mathbf{p}_0)$ of
`Similitude2D` on $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def similitudeLeftAct (g₀ : Similitude2D) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((g₀.scale : ℂ) * z.1, z.2 / star (g₀.scale : ℂ) + g₀.shift)

/-- Definitional unfolding of `similitudeLeftAct`. -/
lemma similitudeLeftAct_def (g₀ : Similitude2D) (z : ℂ × ℂ) :
    similitudeLeftAct g₀ z =
      ((g₀.scale : ℂ) * z.1, z.2 / star (g₀.scale : ℂ) + g₀.shift) := by rfl

/-- First coordinate of `similitudeLeftAct`. -/
@[simp, grind =] lemma similitudeLeftAct_fst (g₀ : Similitude2D) (z : ℂ × ℂ) :
    (similitudeLeftAct g₀ z).1 = (g₀.scale : ℂ) * z.1 := by rfl

/-- Second coordinate of `similitudeLeftAct`. -/
@[simp, grind =] lemma similitudeLeftAct_snd (g₀ : Similitude2D) (z : ℂ × ℂ) :
    (similitudeLeftAct g₀ z).2 = z.2 / star (g₀.scale : ℂ) + g₀.shift := by rfl

/-- Identity element of `Similitude2D` acts trivially via `similitudeLeftAct`. -/
@[simp] lemma one_similitudeLeftAct (z : ℂ × ℂ) : similitudeLeftAct 1 z = z := by
  ext <;> simp

/-- `similitudeLeftAct` respects multiplication in `Similitude2D`. -/
@[simp] lemma mul_similitudeLeftAct (g₁ g₂ : Similitude2D) (z : ℂ × ℂ) :
    similitudeLeftAct (g₁ * g₂) z = similitudeLeftAct g₁ (similitudeLeftAct g₂ z) := by
  ext
  · simp [mul_assoc]
  · simp [add_div, div_div, star_mul, mul_comm, add_assoc]

@[fun_prop]
private lemma measurable_similitudeLeftAct (g₀ : Similitude2D) :
    Measurable (similitudeLeftAct g₀) :=
  (measurable_const.mul measurable_fst).prodMk ((measurable_snd.div_const _).add_const _)

private lemma map_mul_left_volume_complex {w : ℂ} (hw : w ≠ 0) :
    Measure.map (fun z : ℂ ↦ w * z) volume = ENNReal.ofReal (‖w‖ ^ 2)⁻¹ • volume := by
  let L : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ w
  have hdet : LinearMap.det L = ‖w‖ ^ 2 := by
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hdet_ne : LinearMap.det L ≠ 0 := hdet ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) hdet_ne
  rwa [hdet, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖w‖))] at hmap

private lemma integral_comp_mul_left_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {w : ℂ} (hw : w ≠ 0) :
    ∫ z : ℂ, f (w * z) = (‖w‖ ^ 2)⁻¹ • ∫ z : ℂ, f z := by
  let e : ℂ ≃ᵐ ℂ :=
    { toFun := fun z ↦ w * z, invFun := fun z ↦ w⁻¹ * z
      left_inv := fun z ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
      right_inv := fun z ↦ by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
      measurable_toFun := measurable_const.mul measurable_id
      measurable_invFun := measurable_const.mul measurable_id }
  calc
    ∫ z : ℂ, f (w * z) = ∫ z : ℂ, f z ∂Measure.map e volume := (integral_map_equiv e f).symm
    _ = ∫ z : ℂ, f z ∂(ENNReal.ofReal (‖w‖ ^ 2)⁻¹ • volume) := by
      rw [show (e : ℂ → ℂ) = fun z ↦ w * z from rfl, map_mul_left_volume_complex hw]
    _ = (‖w‖ ^ 2)⁻¹ • ∫ z : ℂ, f z := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg ‖w‖))]

/-- Left translation `similitudeLeftAct g₀` preserves four-dimensional Lebesgue measure on
$\mathbb{C} \times \mathbb{C}$. -/
theorem measurePreserving_similitudeLeftAct (g₀ : Similitude2D) :
    MeasurePreserving (similitudeLeftAct g₀) volume volume := by
  refine ⟨measurable_similitudeLeftAct g₀, ?_⟩
  let f₁ : ℂ → ℂ := fun z₁ ↦ (g₀.scale : ℂ) * z₁
  let f₂ : ℂ → ℂ := fun z₂ ↦ (star (g₀.scale : ℂ))⁻¹ * z₂ + g₀.shift
  have hcomp : similitudeLeftAct g₀ = Prod.map f₁ f₂ := by ext z <;> simp [f₁, f₂, div_eq_inv_mul]
  have hmap₁ : Measure.map f₁ volume = ENNReal.ofReal (‖(g₀.scale : ℂ)‖ ^ 2)⁻¹ • volume :=
    map_mul_left_volume_complex g₀.scale.ne_zero
  have hmap₂ : Measure.map f₂ volume = ENNReal.ofReal (‖(g₀.scale : ℂ)‖ ^ 2) • volume := by
    have hg : Measurable (fun z₂ : ℂ ↦ z₂ + g₀.shift) := by fun_prop
    have hf : Measurable (fun z₂ : ℂ ↦ (star (g₀.scale : ℂ))⁻¹ * z₂) := by fun_prop
    have hcomp₂ : f₂ = (fun z₂ ↦ z₂ + g₀.shift) ∘ (fun z₂ ↦ (star (g₀.scale : ℂ))⁻¹ * z₂) := rfl
    rw [hcomp₂, ← Measure.map_map hg hf,
      map_mul_left_volume_complex (inv_ne_zero (star_ne_zero.mpr g₀.scale.ne_zero)),
      Measure.map_smul _ hg.aemeasurable, map_add_right_eq_self]
    simp
  rw [hcomp, Measure.volume_eq_prod,
    ← Measure.map_prod_map volume volume (by fun_prop) (by fun_prop),
    hmap₁, hmap₂, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr g₀.scale.ne_zero)),
    ENNReal.ofReal_one, one_smul]

/-- Left-invariance of four-dimensional Lebesgue integral on $\mathbb{C} \times \mathbb{C}$ under
`similitudeLeftAct`. -/
theorem integral_similitudeLeftAct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g₀ : Similitude2D) (f : ℂ × ℂ → E) :
    ∫ z : ℂ × ℂ, f (similitudeLeftAct g₀ z) = ∫ z : ℂ × ℂ, f z := by
  let e : ℂ × ℂ ≃ᵐ ℂ × ℂ :=
    { toFun := similitudeLeftAct g₀, invFun := similitudeLeftAct g₀⁻¹
      left_inv := fun z ↦ by rw [← mul_similitudeLeftAct, inv_mul_cancel, one_similitudeLeftAct]
      right_inv := fun z ↦ by rw [← mul_similitudeLeftAct, mul_inv_cancel, one_similitudeLeftAct]
      measurable_toFun := measurable_similitudeLeftAct g₀
      measurable_invFun := measurable_similitudeLeftAct g₀⁻¹ }
  exact (measurePreserving_similitudeLeftAct g₀).integral_comp' (f := e) f

/-- Scale-invariance of the measure $|\mathbf{q}|^{-2}\,\mathrm{d}^2\mathbf{q}$ on $\mathbb{C}$
under multiplication by $\mathbf{q}_0 \in \mathbb{C}^\times$. -/
theorem integral_mul_div_normSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q₀ : ℂˣ) (f : ℂ → E) :
    ∫ q : ℂ, (‖q‖ ^ 2 : ℝ)⁻¹ • f ((q₀ : ℂ) * q) = ∫ q : ℂ, (‖q‖ ^ 2 : ℝ)⁻¹ • f q := by
  have hnorm : ‖(q₀ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr q₀.ne_zero
  have hrew : (fun q : ℂ ↦ (‖q‖ ^ 2 : ℝ)⁻¹ • f ((q₀ : ℂ) * q)) =
      fun q : ℂ ↦ ‖(q₀ : ℂ)‖ ^ 2 • ((‖(q₀ : ℂ) * q‖ ^ 2 : ℝ)⁻¹ • f ((q₀ : ℂ) * q)) := by
    ext q
    rw [smul_smul, norm_mul, mul_pow, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hnorm), one_mul]
  rw [hrew, integral_smul,
    integral_comp_mul_left_complex (fun z : ℂ ↦ (‖z‖ ^ 2 : ℝ)⁻¹ • f z) q₀.ne_zero, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hnorm), one_smul]

/-- Complex-valued scale-invariance of $|\mathbf{q}|^{-2}\,\mathrm{d}^2\mathbf{q}$ under
multiplication by $\mathbf{q}_0 \in \mathbb{C}^\times$. -/
theorem integral_mul_div_normSq_complex (q₀ : ℂˣ) (f : ℂ → ℂ) :
    ∫ q : ℂ, ((‖q‖ ^ 2 : ℝ) : ℂ)⁻¹ * f ((q₀ : ℂ) * q) =
      ∫ q : ℂ, ((‖q‖ ^ 2 : ℝ) : ℂ)⁻¹ * f q := by
  simp_rw [← Complex.ofReal_inv, ← Complex.real_smul]; exact integral_mul_div_normSq q₀ f

private noncomputable def fderivInvFlip (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-(p.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_invFlip {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1⁻¹, -q.2)) (fderivInvFlip p) p :=
  ((hasDerivAt_inv hp).comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
      (-ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

private lemma det_fderivInvFlip (p : ℝ × ℝ) : (fderivInvFlip p).det = (p.1 ^ 2)⁻¹ := by
  have hlin : (fderivInvFlip p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![-(p.1 ^ 2)⁻¹, 0; 0, -1] := by
    apply LinearMap.ext; rintro ⟨x₁, x₂⟩; simp [fderivInvFlip]
  rw [ContinuousLinearMap.det, hlin, LinearMap.det_toLin, Matrix.det_fin_two_of]; ring

private lemma polarCoord_symm_inv_eq (p : ℝ × ℝ) :
    (Complex.polarCoord.symm p)⁻¹ = Complex.polarCoord.symm (p.1⁻¹, -p.2) := by
  rw [Complex.polarCoord_symm_apply, Complex.polarCoord_symm_apply, mul_inv]
  congr 1
  · simp
  · apply (eq_inv_of_mul_eq_one_left _).symm
    rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    have htrig : (Real.cos p.2 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq p.2
    calc
      ((Real.cos p.2 : ℂ) + -(Real.sin p.2 : ℂ) * Complex.I) *
          ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I)
        = (Real.cos p.2 : ℂ) ^ 2 - (Real.sin p.2 : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (Real.cos p.2 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = 1 := htrig

private lemma integral_div_normSq_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℂ → E) :
    ∫ q : ℂ, (‖q‖ ^ 2 : ℝ)⁻¹ • h q =
      ∫ p in polarCoord.target, p.1⁻¹ • h (Complex.polarCoord.symm p) := by
  rw [← Complex.integral_comp_polarCoord_symm (fun q : ℂ ↦ (‖q‖ ^ 2 : ℝ)⁻¹ • h q)]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
  rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1, smul_smul,
    show p.1 * (p.1 ^ 2)⁻¹ = p.1⁻¹ by field_simp]

/-- Invariance of the measure $|\mathbf{q}|^{-2}\,\mathrm{d}^2\mathbf{q}$ on $\mathbb{C}$ under
complex inversion $\mathbf{q} \mapsto \mathbf{q}^{-1}$. -/
theorem integral_inv_div_normSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) :
    ∫ q : ℂ, (‖q‖ ^ 2 : ℝ)⁻¹ • f q⁻¹ = ∫ q : ℂ, (‖q‖ ^ 2 : ℝ)⁻¹ • f q := by
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1⁻¹, -p.2)
  let g : ℝ × ℝ → E := fun p ↦ p.1⁻¹ • f (Complex.polarCoord.symm p)
  have himg : ψ '' polarCoord.target = polarCoord.target := by
    change ψ '' (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) = Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi
    ext ⟨r, θ⟩; simp only [ψ, mem_image, mem_prod, mem_Ioi, mem_Ioo, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨r', θ', ⟨hr', hθ'₁, hθ'₂⟩, rfl, rfl⟩
      exact ⟨inv_pos.mpr hr', by linarith, by linarith⟩
    · rintro ⟨hr, hθ₁, hθ₂⟩; exact ⟨r⁻¹, -θ, ⟨inv_pos.mpr hr, by linarith, by linarith⟩, by simp⟩
  have hinj : InjOn ψ polarCoord.target := fun p₁ _ p₂ _ hp ↦
    Prod.ext (inv_injective (congr_arg Prod.fst hp)) (neg_injective (congr_arg Prod.snd hp))
  have hjac : ∫ p in polarCoord.target, g p =
      ∫ p in polarCoord.target, p.1⁻¹ • f (Complex.polarCoord.symm p)⁻¹ := by
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume polarCoord.open_target.measurableSet
      (fun p hp ↦ (hasFDerivAt_invFlip hp.1.ne').hasFDerivWithinAt) hinj g]
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
    have hr : 0 < p.1 := hp.1
    rw [det_fderivInvFlip, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg p.1))]
    simp only [g, inv_inv, polarCoord_symm_inv_eq, smul_smul]
    rw [show (p.1 ^ 2)⁻¹ * p.1 = p.1⁻¹ by field_simp]
  rw [integral_div_normSq_eq_polar (fun q ↦ f q⁻¹), ← hjac, integral_div_normSq_eq_polar f]

/-- Complex-valued inversion invariance of $|\mathbf{q}|^{-2}\,\mathrm{d}^2\mathbf{q}$. -/
theorem integral_inv_div_normSq_complex (f : ℂ → ℂ) :
    ∫ q : ℂ, ((‖q‖ ^ 2 : ℝ) : ℂ)⁻¹ * f q⁻¹ =
      ∫ q : ℂ, ((‖q‖ ^ 2 : ℝ) : ℂ)⁻¹ * f q := by
  simp_rw [← Complex.ofReal_inv, ← Complex.real_smul]; exact integral_inv_div_normSq f

/-- Two-dimensional affine convolution $(f_1 *_{\mathrm{aff}} f_2)(\mathbf{x}) =
\int_{\mathbb{C}} |\mathbf{y}|^{-2}\, f_1(\mathbf{y})\, f_2(\mathbf{x} / \mathbf{y})\,
\mathrm{d}^2\mathbf{y}$. -/
noncomputable def affineConv2D (f₁ f₂ : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∫ y : ℂ, ((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ * f₁ y * f₂ (x / y)

/-- Definitional unfolding of `affineConv2D`. -/
lemma affineConv2D_def (f₁ f₂ : ℂ → ℂ) (x : ℂ) :
    affineConv2D f₁ f₂ x = ∫ y : ℂ, ((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ * f₁ y * f₂ (x / y) := by rfl

/-- Commutativity of two-dimensional affine convolution for $\mathbf{x} \in \mathbb{C}^\times$. -/
theorem affineConv2D_comm (f₁ f₂ : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    affineConv2D f₁ f₂ x = affineConv2D f₂ f₁ x := by
  simp_rw [affineConv2D_def, mul_assoc]
  rw [← integral_inv_div_normSq_complex (fun y ↦ f₁ y * f₂ (x / y))]
  have hdiv (y : ℂ) : f₁ y⁻¹ * f₂ (x / y⁻¹) = f₂ (x * y) * f₁ (x / (x * y)) := by
    rw [div_inv_eq_mul, div_mul_cancel_left₀ hx, mul_comm (f₁ y⁻¹)]
  simp_rw [hdiv]
  exact integral_mul_div_normSq_complex (Units.mk0 x hx) (fun z ↦ f₂ z * f₁ (x / z))

/-- Associativity of two-dimensional affine convolution under joint integrability on
$\mathbb{C} \times \mathbb{C}$. -/
theorem affineConv2D_assoc (f₁ f₂ f₃ : ℂ → ℂ) (x : ℂ)
    (hf : Integrable (fun p : ℂ × ℂ ↦
      ((‖p.1‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖p.2‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        f₁ p.2 * f₂ (p.1 / p.2) * f₃ (x / p.1))) :
    affineConv2D (affineConv2D f₁ f₂) f₃ x = affineConv2D f₁ (affineConv2D f₂ f₃) x := by
  have hlhs : affineConv2D (affineConv2D f₁ f₂) f₃ x =
      ∫ z : ℂ, ∫ y : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        f₁ y * f₂ (z / y) * f₃ (x / z) := by
    simp only [affineConv2D_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); ring
  have hae : ∀ᵐ y : ℂ,
      ((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ * f₁ y *
        (∫ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ * f₂ w * f₃ ((x / y) / w)) =
      ∫ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        f₁ y * f₂ (z / y) * f₃ (x / z) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with y hy
    have hy₀ : y ≠ 0 := hy
    have hmul := integral_mul_div_normSq_complex (Units.mk0 y hy₀)
      (fun z ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ * f₁ y * f₂ (z / y) * f₃ (x / z))
    have hassoc : (∫ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        (((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ * f₁ y * f₂ (z / y) * f₃ (x / z))) =
        ∫ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ *
          f₁ y * f₂ (z / y) * f₃ (x / z) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    rw [← integral_const_mul]
    refine (Eq.trans ?_ hmul).trans hassoc
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [Units.val_mk0, mul_div_cancel_left₀ _ hy₀, div_mul_eq_div_div]; ring
  have hrhs : affineConv2D f₁ (affineConv2D f₂ f₃) x =
      ∫ y : ℂ, ∫ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        f₁ y * f₂ (z / y) * f₃ (x / z) := by
    simp only [affineConv2D_def]; exact integral_congr_ae hae
  rw [hlhs, hrhs]
  exact integral_integral_swap hf

end InvariantMeasures

end Similitude

