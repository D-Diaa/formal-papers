/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Geometry.IndexTheory.CartanLocalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Exterior-Algebra Clifford Action and Bott Symbol Algebra

This module develops the complex exterior-algebra Clifford action $\mathbf{c}(v) = m(v) - i(v)$
and Bott symbol algebra on any complex inner product space $W$, built directly on Mathlib's
`ExteriorAlgebra ℂ W = CliffordAlgebra (0 : QuadraticForm ℂ W)`, `CliffordAlgebra.contractLeft`,
`CliffordAlgebra.evenOdd`, `CliffordAlgebra.prodEquiv`, `innerSL ℂ`, and the alternating
exterior-power trace identity from `PaperLib.Geometry.IndexTheory.CartanLocalization`.

## Main definitions

* **Exterior Clifford action**: `PaperLib.Geometry.IndexTheory.exteriorMul`,
  `PaperLib.Geometry.IndexTheory.exteriorContract`,
  `PaperLib.Geometry.IndexTheory.exteriorCliffordOp`,
  `PaperLib.Geometry.IndexTheory.exteriorCliffordOpEquiv`.
* **Chiral $\mathbb{Z}/2$-graded Bott symbols**:
  `PaperLib.Geometry.IndexTheory.bottCliffordPos`,
  `PaperLib.Geometry.IndexTheory.bottCliffordNeg`,
  `PaperLib.Geometry.IndexTheory.bottCliffordPosEquiv`.
* **Graded product splitting**: `PaperLib.Geometry.IndexTheory.exteriorProdEquiv`,
  `PaperLib.Geometry.IndexTheory.gradedTensorCliffordOp`.
* **Rotation models for Bott supertrace evaluations**:
  `PaperLib.Geometry.IndexTheory.rotDiagComplex`, `PaperLib.Geometry.IndexTheory.rotRealTwo`.

## Main results

* **Exterior Clifford algebra and invertibility**:
  `PaperLib.Geometry.IndexTheory.exteriorMul_comp_self`,
  `PaperLib.Geometry.IndexTheory.exteriorContract_comp_self`,
  `PaperLib.Geometry.IndexTheory.exteriorMul_comp_exteriorContract_add`,
  `PaperLib.Geometry.IndexTheory.exteriorCliffordOp_comp_add`,
  `PaperLib.Geometry.IndexTheory.exteriorCliffordOp_comp_self`,
  `PaperLib.Geometry.IndexTheory.bijective_exteriorCliffordOp_iff`.
* **Chiral parity reversal and invertibility**:
  `PaperLib.Geometry.IndexTheory.exteriorMul_mapsTo_evenOdd`,
  `PaperLib.Geometry.IndexTheory.exteriorContract_mapsTo_evenOdd`,
  `PaperLib.Geometry.IndexTheory.exteriorCliffordOp_mapsTo_evenOdd`,
  `PaperLib.Geometry.IndexTheory.bottCliffordNeg_comp_pos`,
  `PaperLib.Geometry.IndexTheory.bottCliffordPos_comp_neg`,
  `PaperLib.Geometry.IndexTheory.bijective_bottCliffordPos_iff`,
  `PaperLib.Geometry.IndexTheory.bijective_bottCliffordNeg_iff`.
* **Unitary equivariance and graded product splitting**:
  `PaperLib.Geometry.IndexTheory.exteriorCliffordOp_comp_map_linearIsometry`,
  `PaperLib.Geometry.IndexTheory.exteriorCliffordOp_comp_map_linearIsometryEquiv`,
  `PaperLib.Geometry.IndexTheory.exteriorProdEquiv_comp_exteriorCliffordOp`,
  `PaperLib.Geometry.IndexTheory.gradedTensorCliffordOp_comp_self`.
* **Supertrace Bott evaluations and witnesses**:
  `PaperLib.Geometry.IndexTheory.det_id_sub_neg_id_complex`,
  `PaperLib.Geometry.IndexTheory.alternating_sum_trace_exteriorPower_neg_id_complex`,
  `PaperLib.Geometry.IndexTheory.bott_supertrace_quotient_neg_id_complex`,
  `PaperLib.Geometry.IndexTheory.alternating_sum_trace_exteriorPower_rotDiagComplex`,
  `PaperLib.Geometry.IndexTheory.alternating_sum_trace_exteriorPower_rotDiagComplex_eq_cos`,
  `PaperLib.Geometry.IndexTheory.det_id_sub_rotRealTwo`,
`PaperLib.Geometry.IndexTheory.alternating_sum_trace_exteriorPower_rotDiagComplex_eq_det_rotRealTwo`
  along with `PaperLib.Geometry.IndexTheory.det_id_sub_rotRealTwo_ne_zero_iff`,
  `PaperLib.Geometry.IndexTheory.bott_supertrace_quotient_rotDiagComplex`,
  `PaperLib.Geometry.IndexTheory.bijective_exteriorCliffordOp_complex_one`,
  `PaperLib.Geometry.IndexTheory.not_bijective_exteriorCliffordOp_complex_zero`,
  `PaperLib.Geometry.IndexTheory.bijective_bottCliffordPos_complex_one`,
  `PaperLib.Geometry.IndexTheory.not_bijective_bottCliffordPos_complex_zero`.

## References

* N. Berline, E. Getzler, and M. Vergne, *Heat Kernels and Dirac Operators*,
  Grundlehren der mathematischen Wissenschaften, vol. 298, Springer, 1992,
  `doi:10.1007/978-3-642-58088-8`.
* M. F. Atiyah, *Elliptic Operators and Compact Groups*, Lecture Notes in Mathematics,
  vol. 401, Springer, 1974, `doi:10.1007/bfb0057821`.
* M. F. Atiyah and I. M. Singer, *The Index of Elliptic Operators: I*, Annals of Mathematics
  87 (1968), 484–530, `doi:10.2307/1970715`.
* N. Berline and M. Vergne, *The Chern character of a transversally elliptic symbol and
  the equivariant index*, Inventiones Mathematicae 124 (1996), 11–49,
  `doi:10.1007/s002220050045`.
-/

public section

open scoped InnerProductSpace TensorProduct

namespace PaperLib.Geometry.IndexTheory

open TauCeti

/-! ### 1. Exterior multiplication, contraction, and Clifford operator -/

section ExteriorClifford

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Left exterior multiplication $m(v) : \Lambda_{\mathbb{C}} W \to \Lambda_{\mathbb{C}} W$,
sending $x \mapsto \iota(v) \cdot x$. -/
noncomputable def exteriorMul (v : W) : ExteriorAlgebra ℂ W →ₗ[ℂ] ExteriorAlgebra ℂ W :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v)

/-- Definitional unfolding of `PaperLib.Geometry.IndexTheory.exteriorMul`. -/
theorem exteriorMul_def (v : W) :
    exteriorMul v = LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) := by rfl

@[simp, grind =]
theorem exteriorMul_apply (v : W) (x : ExteriorAlgebra ℂ W) :
    exteriorMul v x = ExteriorAlgebra.ι ℂ v * x := by rfl

@[simp]
theorem exteriorMul_zero : exteriorMul (0 : W) = 0 :=
  LinearMap.ext fun x ↦ by simp

@[simp]
theorem exteriorMul_neg (v : W) : exteriorMul (-v) = -exteriorMul v :=
  LinearMap.ext fun x ↦ by simp

theorem exteriorMul_add (v w : W) : exteriorMul (v + w) = exteriorMul v + exteriorMul w :=
  LinearMap.ext fun x ↦ by simp [add_mul]

theorem exteriorMul_smul (c : ℂ) (v : W) : exteriorMul (c • v) = c • exteriorMul v :=
  LinearMap.ext fun x ↦ by simp

/-- Left exterior multiplication by any vector squares to zero: $m(v)^2 = 0$. -/
@[simp]
theorem exteriorMul_comp_self (v : W) : exteriorMul v ∘ₗ exteriorMul v = 0 :=
  LinearMap.ext fun x ↦ by simp [← mul_assoc]

/-- Left exterior multiplications by any two vectors anticommute:
$m(v) \circ m(w) + m(w) \circ m(v) = 0$. -/
theorem exteriorMul_comp_add (v w : W) :
    exteriorMul v ∘ₗ exteriorMul w + exteriorMul w ∘ₗ exteriorMul v = 0 :=
  LinearMap.ext fun x ↦ by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, exteriorMul_apply, LinearMap.zero_apply,
      ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]

/-- Left interior contraction $i(v) : \Lambda_{\mathbb{C}} W \to \Lambda_{\mathbb{C}} W$
induced by the continuous linear functional $w \mapsto \langle v, w \rangle_{\mathbb{C}}$. -/
noncomputable def exteriorContract (v : W) : ExteriorAlgebra ℂ W →ₗ[ℂ] ExteriorAlgebra ℂ W :=
  CliffordAlgebra.contractLeft (innerSL ℂ v).toLinearMap

/-- Definitional unfolding of `PaperLib.Geometry.IndexTheory.exteriorContract`. -/
theorem exteriorContract_def (v : W) :
    exteriorContract v = CliffordAlgebra.contractLeft (innerSL ℂ v).toLinearMap := by rfl

@[simp, grind =]
theorem exteriorContract_ι (v w : W) :
    exteriorContract v (ExteriorAlgebra.ι ℂ w) =
      algebraMap ℂ (ExteriorAlgebra ℂ W) ⟪v, w⟫_ℂ :=
  CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℂ W) (innerSL ℂ v).toLinearMap w

@[simp, grind =]
theorem exteriorContract_algebraMap (v : W) (c : ℂ) :
    exteriorContract v (algebraMap ℂ (ExteriorAlgebra ℂ W) c) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap (0 : QuadraticForm ℂ W) (innerSL ℂ v).toLinearMap c

@[simp, grind =]
theorem exteriorContract_one (v : W) : exteriorContract v 1 = 0 :=
  CliffordAlgebra.contractLeft_one (0 : QuadraticForm ℂ W) (innerSL ℂ v).toLinearMap

/-- Action of interior contraction on a left product by a generator:
$i(v)(\iota(w) \cdot x) = \langle v, w \rangle_{\mathbb{C}} \cdot x - \iota(w) \cdot i(v)(x)$. -/
theorem exteriorContract_ι_mul (v w : W) (x : ExteriorAlgebra ℂ W) :
    exteriorContract v (ExteriorAlgebra.ι ℂ w * x) =
      ⟪v, w⟫_ℂ • x - ExteriorAlgebra.ι ℂ w * exteriorContract v x :=
  CliffordAlgebra.contractLeft_ι_mul (innerSL ℂ v).toLinearMap w x

/-- Graded Leibniz rule for left interior contraction:
$i(v)(x \cdot y) = i(v)(x) \cdot y + \alpha(x) \cdot i(v)(y)$, where $\alpha$ is the grade
involution `CliffordAlgebra.involute`. -/
theorem exteriorContract_mul (v : W) (x y : ExteriorAlgebra ℂ W) :
    exteriorContract v (x * y) =
      exteriorContract v x * y + CliffordAlgebra.involute x * exteriorContract v y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [exteriorContract_algebraMap, zero_mul, zero_add, AlgHom.commutes,
      ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | add a b ha hb =>
    rw [add_mul, map_add, map_add, map_add, add_mul, add_mul, ha, hb]
    abel
  | ι_mul a w ha =>
    rw [mul_assoc, exteriorContract_ι_mul, ha, exteriorContract_ι_mul, map_mul,
      CliffordAlgebra.involute_ι, ← smul_mul_assoc, mul_add, sub_mul, neg_mul, neg_mul,
      mul_assoc, mul_assoc]
    abel

@[simp]
theorem exteriorContract_zero : exteriorContract (0 : W) = 0 := by
  rw [exteriorContract_def, map_zero, ContinuousLinearMap.toLinearMap_zero, map_zero]

@[simp]
theorem exteriorContract_neg (v : W) : exteriorContract (-v) = -exteriorContract v := by
  rw [exteriorContract_def, map_neg, ContinuousLinearMap.toLinearMap_neg, map_neg,
    exteriorContract_def]

theorem exteriorContract_add (v w : W) :
    exteriorContract (v + w) = exteriorContract v + exteriorContract w := by
  rw [exteriorContract_def, map_add, ContinuousLinearMap.toLinearMap_add, map_add,
    exteriorContract_def, exteriorContract_def]

theorem exteriorContract_smul (c : ℂ) (v : W) :
    exteriorContract (c • v) = star c • exteriorContract v := by
  have hlin : (innerSL ℂ (c • v)).toLinearMap = star c • (innerSL ℂ v).toLinearMap :=
    LinearMap.ext fun w ↦ by simp
  rw [exteriorContract_def, hlin, map_smul, exteriorContract_def]

/-- Left interior contraction by any vector squares to zero: $i(v)^2 = 0$. -/
@[simp]
theorem exteriorContract_comp_self (v : W) : exteriorContract v ∘ₗ exteriorContract v = 0 :=
  LinearMap.ext fun x ↦ CliffordAlgebra.contractLeft_contractLeft (innerSL ℂ v).toLinearMap x

/-- Left interior contractions by any two vectors anticommute:
$i(v) \circ i(w) + i(w) \circ i(v) = 0$. -/
theorem exteriorContract_comp_add (v w : W) :
    exteriorContract v ∘ₗ exteriorContract w + exteriorContract w ∘ₗ exteriorContract v = 0 :=
  LinearMap.ext fun x ↦ by
    dsimp [exteriorContract]
    rw [CliffordAlgebra.contractLeft_comm, neg_add_cancel]

/-- The **exterior-algebra Clifford operator**
$\mathbf{c}(v) = m(v) - i(v) : \Lambda_{\mathbb{C}} W \to \Lambda_{\mathbb{C}} W$
on a complex inner product space $W$. -/
noncomputable def exteriorCliffordOp (v : W) : ExteriorAlgebra ℂ W →ₗ[ℂ] ExteriorAlgebra ℂ W :=
  exteriorMul v - exteriorContract v

/-- Definitional unfolding of `PaperLib.Geometry.IndexTheory.exteriorCliffordOp`. -/
theorem exteriorCliffordOp_def (v : W) :
    exteriorCliffordOp v = exteriorMul v - exteriorContract v := by rfl

@[simp, grind =]
theorem exteriorCliffordOp_apply (v : W) (x : ExteriorAlgebra ℂ W) :
    exteriorCliffordOp v x = exteriorMul v x - exteriorContract v x := by rfl

@[simp]
theorem exteriorCliffordOp_zero : exteriorCliffordOp (0 : W) = 0 := by
  simp [exteriorCliffordOp_def]

@[simp]
theorem exteriorCliffordOp_neg (v : W) : exteriorCliffordOp (-v) = -exteriorCliffordOp v := by
  rw [exteriorCliffordOp_def, exteriorMul_neg, exteriorContract_neg, exteriorCliffordOp_def]; abel

theorem exteriorCliffordOp_add (v w : W) :
    exteriorCliffordOp (v + w) = exteriorCliffordOp v + exteriorCliffordOp w := by
  rw [exteriorCliffordOp_def, exteriorMul_add, exteriorContract_add, exteriorCliffordOp_def,
    exteriorCliffordOp_def]; abel

theorem exteriorCliffordOp_real_smul (r : ℝ) (v : W) :
    exteriorCliffordOp (r • v) = (r : ℂ) • exteriorCliffordOp v := by
  rw [show (r • v : W) = (r : ℂ) • v by simp, exteriorCliffordOp_def, exteriorMul_smul,
    exteriorContract_smul, Complex.star_def, Complex.conj_ofReal, exteriorCliffordOp_def]
  exact (smul_sub (r : ℂ) (exteriorMul v) (exteriorContract v)).symm

theorem exteriorCliffordOp_one (v : W) : exteriorCliffordOp v 1 = ExteriorAlgebra.ι ℂ v := by
  simp [exteriorCliffordOp_apply]

end ExteriorClifford

/-! ### 2. Cartan anticommutation, Bott–Clifford square identity, and invertibility off zero -/

section CartanCliffordSquare

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Cartan anticommutation relation**: for any $v, w \in W$,
$m(v) \circ i(w) + i(w) \circ m(v) = \langle w, v \rangle_{\mathbb{C}} \cdot \mathrm{Id}$. -/
theorem exteriorMul_comp_exteriorContract_add (v w : W) :
    exteriorMul v ∘ₗ exteriorContract w + exteriorContract w ∘ₗ exteriorMul v =
      ⟪w, v⟫_ℂ • LinearMap.id :=
  LinearMap.ext fun x ↦ by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, exteriorMul_apply,
      exteriorContract_ι_mul, LinearMap.smul_apply, LinearMap.id_apply]; abel

/-- **Clifford anticommutation relation**: for any $v, w \in W$,
$\mathbf{c}(v) \circ \mathbf{c}(w) + \mathbf{c}(w) \circ \mathbf{c}(v) =
-(\langle v, w \rangle_{\mathbb{C}} + \langle w, v \rangle_{\mathbb{C}}) \cdot \mathrm{Id}$. -/
theorem exteriorCliffordOp_comp_add (v w : W) :
    exteriorCliffordOp v ∘ₗ exteriorCliffordOp w +
      exteriorCliffordOp w ∘ₗ exteriorCliffordOp v =
      -(⟪v, w⟫_ℂ + ⟪w, v⟫_ℂ) • LinearMap.id := by
  have hrearr :
      exteriorCliffordOp v ∘ₗ exteriorCliffordOp w +
          exteriorCliffordOp w ∘ₗ exteriorCliffordOp v =
        (exteriorMul v ∘ₗ exteriorMul w + exteriorMul w ∘ₗ exteriorMul v) -
          (exteriorMul v ∘ₗ exteriorContract w + exteriorContract w ∘ₗ exteriorMul v) -
          (exteriorMul w ∘ₗ exteriorContract v + exteriorContract v ∘ₗ exteriorMul w) +
          (exteriorContract v ∘ₗ exteriorContract w +
            exteriorContract w ∘ₗ exteriorContract v) := by
    simp only [exteriorCliffordOp_def, LinearMap.sub_comp, LinearMap.comp_sub]; abel
  rw [hrearr, exteriorMul_comp_add, exteriorContract_comp_add,
    exteriorMul_comp_exteriorContract_add, exteriorMul_comp_exteriorContract_add,
    zero_sub, add_zero]
  let idMap : ExteriorAlgebra ℂ W →ₗ[ℂ] ExteriorAlgebra ℂ W := LinearMap.id
  calc
    -(⟪w, v⟫_ℂ • idMap) - ⟪v, w⟫_ℂ • idMap
      = (-⟪w, v⟫_ℂ) • idMap + (-⟪v, w⟫_ℂ) • idMap := by
          rw [sub_eq_add_neg]
          exact congrArg₂ (· + ·) (neg_smul ⟪w, v⟫_ℂ idMap).symm
            (neg_smul ⟪v, w⟫_ℂ idMap).symm
    _ = (-⟪w, v⟫_ℂ + -⟪v, w⟫_ℂ) • idMap := (add_smul (-⟪w, v⟫_ℂ) (-⟪v, w⟫_ℂ) idMap).symm
    _ = -(⟪v, w⟫_ℂ + ⟪w, v⟫_ℂ) • idMap := by rw [← neg_add_rev]

/-- **Bott–Clifford square identity**: for every $v \in W$,
$\mathbf{c}(v) \circ \mathbf{c}(v) = -\|v\|^2 \cdot \mathrm{Id}$. -/
theorem exteriorCliffordOp_comp_self (v : W) :
    exteriorCliffordOp v ∘ₗ exteriorCliffordOp v = (-(‖v‖ ^ 2 : ℂ)) • LinearMap.id := by
  have hrearr : exteriorCliffordOp v ∘ₗ exteriorCliffordOp v =
      exteriorMul v ∘ₗ exteriorMul v -
        (exteriorMul v ∘ₗ exteriorContract v + exteriorContract v ∘ₗ exteriorMul v) +
        exteriorContract v ∘ₗ exteriorContract v := by
    simp only [exteriorCliffordOp_def, LinearMap.sub_comp, LinearMap.comp_sub]; abel
  have hinner : ⟪v, v⟫_ℂ = (‖v‖ ^ 2 : ℂ) := by simp
  rw [hrearr, exteriorMul_comp_self, exteriorContract_comp_self,
    exteriorMul_comp_exteriorContract_add, hinner, zero_sub, add_zero]
  exact (neg_smul (‖v‖ ^ 2 : ℂ) (LinearMap.id : ExteriorAlgebra ℂ W →ₗ[ℂ] _)).symm

/-- Pointwise form of the Bott–Clifford square identity:
$\mathbf{c}(v)(\mathbf{c}(v)(x)) = -\|v\|^2 \cdot x$. -/
theorem exteriorCliffordOp_apply_self (v : W) (x : ExteriorAlgebra ℂ W) :
    exteriorCliffordOp v (exteriorCliffordOp v x) = (-(‖v‖ ^ 2 : ℂ)) • x := by
  simpa using LinearMap.congr_fun (exteriorCliffordOp_comp_self v) x

omit [InnerProductSpace ℂ W] in
private lemma neg_norm_sq_complex_ne_zero {v : W} (hv : v ≠ 0) : (-(‖v‖ ^ 2 : ℂ)) ≠ 0 :=
  neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)))

/-- For every nonzero $v \in W$, the exterior Clifford operator $\mathbf{c}(v)$ is a
$\mathbb{C}$-linear automorphism of $\Lambda_{\mathbb{C}} W$ with explicit inverse
$-\|v\|^{-2} \mathbf{c}(v)$. -/
noncomputable def exteriorCliffordOpEquiv (v : W) (hv : v ≠ 0) :
    ExteriorAlgebra ℂ W ≃ₗ[ℂ] ExteriorAlgebra ℂ W :=
  LinearEquiv.ofLinearMap (exteriorCliffordOp v) ((-(‖v‖ ^ 2 : ℂ))⁻¹ • exteriorCliffordOp v)
    (by
      rw [LinearMap.comp_smul, exteriorCliffordOp_comp_self, smul_smul,
        inv_mul_cancel₀ (neg_norm_sq_complex_ne_zero hv), one_smul])
    (by
      rw [LinearMap.smul_comp, exteriorCliffordOp_comp_self, smul_smul,
        inv_mul_cancel₀ (neg_norm_sq_complex_ne_zero hv), one_smul])

@[simp, grind =]
theorem exteriorCliffordOpEquiv_apply (v : W) (hv : v ≠ 0) (x : ExteriorAlgebra ℂ W) :
    exteriorCliffordOpEquiv v hv x = exteriorCliffordOp v x := by rfl

@[simp, grind =]
theorem exteriorCliffordOpEquiv_symm_apply (v : W) (hv : v ≠ 0) (x : ExteriorAlgebra ℂ W) :
    (exteriorCliffordOpEquiv v hv).symm x = (-(‖v‖ ^ 2 : ℂ))⁻¹ • exteriorCliffordOp v x := by
  rfl

/-- **Invertibility criterion for the exterior Clifford operator**:
$\mathbf{c}(v)$ is bijective on $\Lambda_{\mathbb{C}} W$ if and only if $v \neq 0$. -/
theorem bijective_exteriorCliffordOp_iff (v : W) :
    Function.Bijective (exteriorCliffordOp v) ↔ v ≠ 0 := by
  refine ⟨fun h hv ↦ ?_, fun hv ↦ (exteriorCliffordOpEquiv v hv).bijective⟩
  subst hv
  exact one_ne_zero (h.1 (by simp : exteriorCliffordOp (0 : W) 1 = exteriorCliffordOp 0 0))

end CartanCliffordSquare

/-! ### 3. $\mathbb{Z}/2$-grading parity reversal and chiral Bott operators -/

section ChiralBott

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Exterior multiplication reverses $\mathbb{Z}/2$-grading parity:
$x \in \Lambda^i W \implies m(v)(x) \in \Lambda^{i + 1} W$. -/
theorem exteriorMul_mapsTo_evenOdd (v : W) (i : ZMod 2) {x : ExteriorAlgebra ℂ W}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i) :
    exteriorMul v x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) (i + 1) := by
  rw [add_comm]
  exact SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℂ W) v) hx

private lemma exteriorContract_ι_mul_ι_mul_mem_evenOdd (v m₁ m₂ : W) {i : ZMod 2}
    {x : ExteriorAlgebra ℂ W} (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i)
    (ih : exteriorContract v x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) (i + 1)) :
    exteriorContract v (ExteriorAlgebra.ι ℂ m₁ * ExteriorAlgebra.ι ℂ m₂ * x) ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) (i + 1) := by
  have hstep : exteriorContract v (ExteriorAlgebra.ι ℂ m₁ * ExteriorAlgebra.ι ℂ m₂ * x) =
      ⟪v, m₁⟫_ℂ • (ExteriorAlgebra.ι ℂ m₂ * x) - ⟪v, m₂⟫_ℂ • (ExteriorAlgebra.ι ℂ m₁ * x) +
        (ExteriorAlgebra.ι ℂ m₁ * ExteriorAlgebra.ι ℂ m₂) * exteriorContract v x := by
    rw [mul_assoc, exteriorContract_ι_mul, exteriorContract_ι_mul, mul_sub, mul_smul_comm,
      mul_assoc]; abel
  rw [hstep]
  exact Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (exteriorMul_mapsTo_evenOdd m₂ i hx))
    (Submodule.smul_mem _ _ (exteriorMul_mapsTo_evenOdd m₁ i hx)))
    (by
      simpa [zero_add] using SetLike.mul_mem_graded
        (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (0 : QuadraticForm ℂ W) m₁ m₂) ih)

/-- Interior contraction reverses $\mathbb{Z}/2$-grading parity:
$x \in \Lambda^i W \implies i(v)(x) \in \Lambda^{i + 1} W$. -/
theorem exteriorContract_mapsTo_evenOdd (v : W) (i : ZMod 2) {x : ExteriorAlgebra ℂ W}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i) :
    exteriorContract v x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) (i + 1) := by
  fin_cases i
  · change exteriorContract v x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) (0 + 1)
    induction x, hx using CliffordAlgebra.even_induction with
    | algebraMap c => rw [exteriorContract_algebraMap]; exact Submodule.zero_mem _
    | add _ _ _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | ι_mul_ι_mul m₁ m₂ _ ha iha => exact exteriorContract_ι_mul_ι_mul_mem_evenOdd v m₁ m₂ ha iha
  · change exteriorContract v x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) (1 + 1)
    induction x, hx using CliffordAlgebra.odd_induction with
    | ι w =>
      rw [exteriorContract_ι, show (1 : ZMod 2) + 1 = 0 by decide]
      exact SetLike.algebraMap_mem_graded (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W)) _
    | add _ _ _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | ι_mul_ι_mul m₁ m₂ _ ha iha => exact exteriorContract_ι_mul_ι_mul_mem_evenOdd v m₁ m₂ ha iha

/-- The exterior Clifford operator $\mathbf{c}(v)$ reverses $\mathbb{Z}/2$-grading parity:
$x \in \Lambda^i W \implies \mathbf{c}(v)(x) \in \Lambda^{i + 1} W$. -/
theorem exteriorCliffordOp_mapsTo_evenOdd (v : W) (i : ZMod 2) {x : ExteriorAlgebra ℂ W}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i) :
    exteriorCliffordOp v x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) (i + 1) :=
  Submodule.sub_mem _ (exteriorMul_mapsTo_evenOdd v i hx) (exteriorContract_mapsTo_evenOdd v i hx)

/-- The **even-to-odd chiral Bott symbol**
$\mathbf{c}^+(v) : \Lambda^{\mathrm{even}} W \to \Lambda^{\mathrm{odd}} W$. -/
noncomputable def bottCliffordPos (v : W) :
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0 →ₗ[ℂ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1 :=
  (exteriorCliffordOp v ∘ₗ (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0).subtype).codRestrict
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1) fun x ↦ by
      simpa using exteriorCliffordOp_mapsTo_evenOdd v 0 x.2

/-- Definitional unfolding of `PaperLib.Geometry.IndexTheory.bottCliffordPos`. -/
theorem bottCliffordPos_def (v : W) :
    bottCliffordPos v =
      (exteriorCliffordOp v ∘ₗ
        (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0).subtype).codRestrict
        (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1)
        (fun x ↦ by simpa using exteriorCliffordOp_mapsTo_evenOdd v 0 x.2) := by rfl

@[simp, grind =]
theorem coe_bottCliffordPos_apply (v : W) (x : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0) :
    (bottCliffordPos v x : ExteriorAlgebra ℂ W) = exteriorCliffordOp v x.1 := by rfl

@[simp]
theorem bottCliffordPos_zero : bottCliffordPos (0 : W) = 0 := by ext x; simp

@[simp]
theorem bottCliffordPos_neg (v : W) : bottCliffordPos (-v) = -bottCliffordPos v := by ext x; simp

/-- The **odd-to-even chiral Bott symbol**
$\mathbf{c}^-(v) : \Lambda^{\mathrm{odd}} W \to \Lambda^{\mathrm{even}} W$. -/
noncomputable def bottCliffordNeg (v : W) :
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1 →ₗ[ℂ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0 :=
  (exteriorCliffordOp v ∘ₗ (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1).subtype).codRestrict
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0) fun x ↦ by
      simpa [show (1 : ZMod 2) + 1 = 0 by decide] using exteriorCliffordOp_mapsTo_evenOdd v 1 x.2

/-- Definitional unfolding of `PaperLib.Geometry.IndexTheory.bottCliffordNeg`. -/
theorem bottCliffordNeg_def (v : W) :
    bottCliffordNeg v =
      (exteriorCliffordOp v ∘ₗ
        (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1).subtype).codRestrict
        (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0)
        (fun x ↦ by
          simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
            exteriorCliffordOp_mapsTo_evenOdd v 1 x.2) := by rfl

@[simp, grind =]
theorem coe_bottCliffordNeg_apply (v : W) (x : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1) :
    (bottCliffordNeg v x : ExteriorAlgebra ℂ W) = exteriorCliffordOp v x.1 := by rfl

@[simp]
theorem bottCliffordNeg_zero : bottCliffordNeg (0 : W) = 0 := by ext x; simp

@[simp]
theorem bottCliffordNeg_neg (v : W) : bottCliffordNeg (-v) = -bottCliffordNeg v := by ext x; simp

/-- **Chiral Bott–Clifford square identity (even sector)**:
$\mathbf{c}^-(v) \circ \mathbf{c}^+(v) = -\|v\|^2 \cdot \mathrm{Id}$. -/
theorem bottCliffordNeg_comp_pos (v : W) :
    bottCliffordNeg v ∘ₗ bottCliffordPos v = (-(‖v‖ ^ 2 : ℂ)) • LinearMap.id := by
  ext x; exact exteriorCliffordOp_apply_self v x.1

/-- **Chiral Bott–Clifford square identity (odd sector)**:
$\mathbf{c}^+(v) \circ \mathbf{c}^-(v) = -\|v\|^2 \cdot \mathrm{Id}$. -/
theorem bottCliffordPos_comp_neg (v : W) :
    bottCliffordPos v ∘ₗ bottCliffordNeg v = (-(‖v‖ ^ 2 : ℂ)) • LinearMap.id := by
  ext x; exact exteriorCliffordOp_apply_self v x.1

/-- For every nonzero $v \in W$, $\mathbf{c}^+(v)$ is a $\mathbb{C}$-linear isomorphism
$\Lambda^{\mathrm{even}} W \simeq_{\mathbb{C}} \Lambda^{\mathrm{odd}} W$ with explicit inverse
$-\|v\|^{-2} \mathbf{c}^-(v)$. -/
noncomputable def bottCliffordPosEquiv (v : W) (hv : v ≠ 0) :
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0 ≃ₗ[ℂ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1 :=
  LinearEquiv.ofLinearMap (bottCliffordPos v) ((-(‖v‖ ^ 2 : ℂ))⁻¹ • bottCliffordNeg v)
    (by rw [LinearMap.comp_smul, bottCliffordPos_comp_neg, smul_smul,
      inv_mul_cancel₀ (neg_norm_sq_complex_ne_zero hv), one_smul])
    (by rw [LinearMap.smul_comp, bottCliffordNeg_comp_pos, smul_smul,
      inv_mul_cancel₀ (neg_norm_sq_complex_ne_zero hv), one_smul])

@[simp, grind =]
theorem bottCliffordPosEquiv_apply (v : W) (hv : v ≠ 0)
    (x : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0) :
    bottCliffordPosEquiv v hv x = bottCliffordPos v x := by rfl

@[simp, grind =]
theorem bottCliffordPosEquiv_symm_apply (v : W) (hv : v ≠ 0)
    (x : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1) :
    (bottCliffordPosEquiv v hv).symm x = (-(‖v‖ ^ 2 : ℂ))⁻¹ • bottCliffordNeg v x := by rfl

/-- **Invertibility criterion for $\mathbf{c}^+(v)$**: bijective if and only if $v \neq 0$. -/
theorem bijective_bottCliffordPos_iff (v : W) :
    Function.Bijective (bottCliffordPos v) ↔ v ≠ 0 := by
  refine ⟨fun h hv ↦ ?_, fun hv ↦ (bottCliffordPosEquiv v hv).bijective⟩
  subst hv
  let oneEven : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0 :=
    ⟨1, SetLike.one_mem_graded (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W))⟩
  exact one_ne_zero (congrArg Subtype.val
    (h.1 (by simp : bottCliffordPos 0 oneEven = bottCliffordPos 0 0)))

/-- **Invertibility criterion for $\mathbf{c}^-(v)$**: bijective if and only if $v \neq 0$. -/
theorem bijective_bottCliffordNeg_iff (v : W) :
    Function.Bijective (bottCliffordNeg v) ↔ v ≠ 0 := by
  refine ⟨fun h hv ↦ ?_, fun hv ↦ ?_⟩
  · subst hv
    obtain ⟨y, hy⟩ := h.2
      ⟨1, SetLike.one_mem_graded (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W))⟩
    simp only [bottCliffordNeg_zero, LinearMap.zero_apply] at hy
    exact one_ne_zero (congrArg Subtype.val hy).symm
  · let e : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1 ≃ₗ[ℂ]
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0 :=
      LinearEquiv.ofLinearMap (bottCliffordNeg v) ((-(‖v‖ ^ 2 : ℂ))⁻¹ • bottCliffordPos v)
        (by rw [LinearMap.comp_smul, bottCliffordNeg_comp_pos, smul_smul,
          inv_mul_cancel₀ (neg_norm_sq_complex_ne_zero hv), one_smul])
        (by rw [LinearMap.smul_comp, bottCliffordPos_comp_neg, smul_smul,
          inv_mul_cancel₀ (neg_norm_sq_complex_ne_zero hv), one_smul])
    exact e.bijective

end ChiralBott

/-! ### 4. Unitary equivariance and graded product splitting -/

section EquivarianceAndProduct

variable {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℂ W₂]

/-- Exterior multiplication is natural with respect to any $\mathbb{C}$-linear map
$f : W_1 \to W_2$. -/
theorem exteriorMul_comp_map (f : W₁ →ₗ[ℂ] W₂) (v : W₁) :
    (ExteriorAlgebra.map f).toLinearMap ∘ₗ exteriorMul v =
      exteriorMul (f v) ∘ₗ (ExteriorAlgebra.map f).toLinearMap :=
  LinearMap.ext fun x ↦ by simp [exteriorMul_apply]

private lemma exteriorContract_map_of_inner (f : W₁ →ₗ[ℂ] W₂) (v₁ : W₁) (v₂ : W₂)
    (hinner : ∀ w : W₁, ⟪v₂, f w⟫_ℂ = ⟪v₁, w⟫_ℂ) (x : ExteriorAlgebra ℂ W₁) :
    exteriorContract v₂ (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (exteriorContract v₁ x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [AlgHom.commutes, exteriorContract_algebraMap, exteriorContract_algebraMap, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | ι_mul a w ha =>
    rw [map_mul, ExteriorAlgebra.map_apply_ι, exteriorContract_ι_mul, exteriorContract_ι_mul,
      map_sub, map_smul, map_mul, ExteriorAlgebra.map_apply_ι, hinner, ha]

/-- Interior contraction is equivariant under any linear isometry
$u : W_1 \to_{\mathrm{li}} W_2$. -/
theorem exteriorContract_comp_map_linearIsometry (u : W₁ →ₗᵢ[ℂ] W₂) (v : W₁) :
    (ExteriorAlgebra.map u.toLinearMap).toLinearMap ∘ₗ exteriorContract v =
      exteriorContract (u v) ∘ₗ (ExteriorAlgebra.map u.toLinearMap).toLinearMap :=
  LinearMap.ext fun x ↦
    (exteriorContract_map_of_inner u.toLinearMap v (u v) (fun w ↦ u.inner_map_map v w) x).symm

/-- **Isometric equivariance of the exterior Clifford operator**: any linear isometry
$u : W_1 \to_{\mathrm{li}} W_2$ intertwines $\mathbf{c}(v)$ with $\mathbf{c}(u(v))$. -/
theorem exteriorCliffordOp_comp_map_linearIsometry (u : W₁ →ₗᵢ[ℂ] W₂) (v : W₁) :
    (ExteriorAlgebra.map u.toLinearMap).toLinearMap ∘ₗ exteriorCliffordOp v =
      exteriorCliffordOp (u v) ∘ₗ (ExteriorAlgebra.map u.toLinearMap).toLinearMap := by
  rw [exteriorCliffordOp_def, exteriorCliffordOp_def, LinearMap.comp_sub, LinearMap.sub_comp,
    exteriorMul_comp_map, exteriorContract_comp_map_linearIsometry]
  rfl

/-- **Unitary equivariance of the exterior Clifford operator**: any linear isometry equivalence
$u : W_1 \simeq_{\mathrm{li}} W_2$ satisfies
$\Lambda(u) \circ \mathbf{c}(v) = \mathbf{c}(u(v)) \circ \Lambda(u)$. -/
theorem exteriorCliffordOp_comp_map_linearIsometryEquiv (u : W₁ ≃ₗᵢ[ℂ] W₂) (v : W₁) :
    (ExteriorAlgebra.map u.toLinearMap).toLinearMap ∘ₗ exteriorCliffordOp v =
      exteriorCliffordOp (u v) ∘ₗ (ExteriorAlgebra.map u.toLinearMap).toLinearMap :=
  exteriorCliffordOp_comp_map_linearIsometry u.toLinearIsometry v

/-- Pointwise unitary equivariance of `PaperLib.Geometry.IndexTheory.exteriorCliffordOp`. -/
theorem map_exteriorCliffordOp_linearIsometryEquiv (u : W₁ ≃ₗᵢ[ℂ] W₂) (v : W₁)
    (x : ExteriorAlgebra ℂ W₁) :
    ExteriorAlgebra.map u.toLinearMap (exteriorCliffordOp v x) =
      exteriorCliffordOp (u v) (ExteriorAlgebra.map u.toLinearMap x) :=
  LinearMap.congr_fun (exteriorCliffordOp_comp_map_linearIsometryEquiv u v) x

/-- The canonical algebra equivalence
$\Lambda_{\mathbb{C}}(W_1 \oplus_{L^2} W_2) \simeq_{\mathbb{C}}
\Lambda_{\mathbb{C}}(W_1) \mathbin{\widehat{\otimes}}_{\mathbb{C}} \Lambda_{\mathbb{C}}(W_2)$
obtained by composing `CliffordAlgebra.prodEquiv` with the $L^2$-product identification. -/
noncomputable def exteriorProdEquiv (M₁ M₂ : Type*) [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] :
    ExteriorAlgebra ℂ (WithLp 2 (M₁ × M₂)) ≃ₐ[ℂ]
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ M₁) ᵍ⊗[ℂ]
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ M₂)) :=
  (CliffordAlgebra.equivOfIsometry
      ({ toLinearEquiv := WithLp.linearEquiv 2 ℂ (M₁ × M₂)
         map_app' := fun _ ↦ by simp } :
        (0 : QuadraticForm ℂ (WithLp 2 (M₁ × M₂))).IsometryEquiv
          ((0 : QuadraticForm ℂ M₁).prod (0 : QuadraticForm ℂ M₂)))).trans
    (CliffordAlgebra.prodEquiv (0 : QuadraticForm ℂ M₁) (0 : QuadraticForm ℂ M₂))

/-- Definitional unfolding of `PaperLib.Geometry.IndexTheory.exteriorProdEquiv`. -/
theorem exteriorProdEquiv_def (M₁ M₂ : Type*) [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] :
    exteriorProdEquiv M₁ M₂ =
      (CliffordAlgebra.equivOfIsometry
          ({ toLinearEquiv := WithLp.linearEquiv 2 ℂ (M₁ × M₂)
             map_app' := fun _ ↦ by simp } :
            (0 : QuadraticForm ℂ (WithLp 2 (M₁ × M₂))).IsometryEquiv
              ((0 : QuadraticForm ℂ M₁).prod (0 : QuadraticForm ℂ M₂)))).trans
        (CliffordAlgebra.prodEquiv (0 : QuadraticForm ℂ M₁) (0 : QuadraticForm ℂ M₂)) := by
  rfl

@[simp]
theorem exteriorProdEquiv_ι (v : WithLp 2 (W₁ × W₂)) :
    exteriorProdEquiv W₁ W₂ (ExteriorAlgebra.ι ℂ v) =
      ExteriorAlgebra.ι ℂ (WithLp.ofLp v).1 ᵍ⊗ₜ 1 +
        1 ᵍ⊗ₜ ExteriorAlgebra.ι ℂ (WithLp.ofLp v).2 := by
  simp only [exteriorProdEquiv, AlgEquiv.trans_apply, CliffordAlgebra.equivOfIsometry_apply,
    CliffordAlgebra.map_apply_ι, CliffordAlgebra.prodEquiv_apply]
  exact CliffordAlgebra.ofProd_ι_mk (0 : QuadraticForm ℂ W₁) (0 : QuadraticForm ℂ W₂)
    (WithLp.ofLp v).1 (WithLp.ofLp v).2

private def inlLp (M₁ M₂ : Type*) [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] : M₁ →ₗ[ℂ] WithLp 2 (M₁ × M₂) :=
  (WithLp.linearEquiv 2 ℂ (M₁ × M₂)).symm.toLinearMap ∘ₗ LinearMap.inl ℂ M₁ M₂

private def inrLp (M₁ M₂ : Type*) [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] : M₂ →ₗ[ℂ] WithLp 2 (M₁ × M₂) :=
  (WithLp.linearEquiv 2 ℂ (M₁ × M₂)).symm.toLinearMap ∘ₗ LinearMap.inr ℂ M₁ M₂

private lemma exteriorProdEquiv_symm_tmul_aux
    (a : ExteriorAlgebra ℂ W₁) (b : ExteriorAlgebra ℂ W₂) :
    (exteriorProdEquiv W₁ W₂).symm (a ᵍ⊗ₜ b) =
      ExteriorAlgebra.map (inlLp W₁ W₂) a * ExteriorAlgebra.map (inrLp W₁ W₂) b := by
  let eLp : (0 : QuadraticForm ℂ (WithLp 2 (W₁ × W₂))).IsometryEquiv
      ((0 : QuadraticForm ℂ W₁).prod (0 : QuadraticForm ℂ W₂)) :=
    { toLinearEquiv := WithLp.linearEquiv 2 ℂ (W₁ × W₂), map_app' := fun _ ↦ by simp }
  have hL : (CliffordAlgebra.equivOfIsometry eLp).symm.toAlgHom.comp
      (CliffordAlgebra.map (QuadraticMap.Isometry.inl (0 : QuadraticForm ℂ W₁)
        (0 : QuadraticForm ℂ W₂))) = ExteriorAlgebra.map (inlLp W₁ W₂) := by
    ext w₁; simp [eLp, inlLp]; rfl
  have hR : (CliffordAlgebra.equivOfIsometry eLp).symm.toAlgHom.comp
      (CliffordAlgebra.map (QuadraticMap.Isometry.inr (0 : QuadraticForm ℂ W₁)
        (0 : QuadraticForm ℂ W₂))) = ExteriorAlgebra.map (inrLp W₁ W₂) := by
    ext w₂; simp [eLp, inrLp]; rfl
  simp only [exteriorProdEquiv, AlgEquiv.symm_trans_apply, CliffordAlgebra.prodEquiv_symm_apply,
    CliffordAlgebra.toProd, GradedTensorProduct.lift_tmul, map_mul]
  exact congrArg₂ (· * ·) (AlgHom.congr_fun hL a) (AlgHom.congr_fun hR b)

/-- The **graded tensor product Clifford operator**
$\mathbf{c}(v_1) \mathbin{\widehat{\otimes}} 1 + 1 \mathbin{\widehat{\otimes}} \mathbf{c}(v_2)$
acting on $\Lambda_{\mathbb{C}} W_1 \mathbin{\widehat{\otimes}} \Lambda_{\mathbb{C}} W_2$ by
$a \mathbin{\widehat{\otimes}} b \mapsto \mathbf{c}(v_1)(a) \mathbin{\widehat{\otimes}} b +
\alpha(a) \mathbin{\widehat{\otimes}} \mathbf{c}(v_2)(b)$. -/
noncomputable def gradedTensorCliffordOp (v₁ : W₁) (v₂ : W₂) :
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁) ᵍ⊗[ℂ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₂)) →ₗ[ℂ]
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁) ᵍ⊗[ℂ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₂)) :=
  (GradedTensorProduct.of ℂ _ _).toLinearMap ∘ₗ
    (TensorProduct.map (exteriorCliffordOp v₁) LinearMap.id +
      TensorProduct.map CliffordAlgebra.involute.toLinearMap (exteriorCliffordOp v₂)) ∘ₗ
    (GradedTensorProduct.of ℂ _ _).symm.toLinearMap

/-- Definitional unfolding of `PaperLib.Geometry.IndexTheory.gradedTensorCliffordOp`. -/
theorem gradedTensorCliffordOp_def (v₁ : W₁) (v₂ : W₂) :
    gradedTensorCliffordOp v₁ v₂ =
      (GradedTensorProduct.of ℂ _ _).toLinearMap ∘ₗ
        (TensorProduct.map (exteriorCliffordOp v₁) LinearMap.id +
          TensorProduct.map CliffordAlgebra.involute.toLinearMap (exteriorCliffordOp v₂)) ∘ₗ
        (GradedTensorProduct.of ℂ _ _).symm.toLinearMap := by rfl

@[simp, grind =]
theorem gradedTensorCliffordOp_tmul (v₁ : W₁) (v₂ : W₂)
    (a : ExteriorAlgebra ℂ W₁) (b : ExteriorAlgebra ℂ W₂) :
    gradedTensorCliffordOp v₁ v₂ (a ᵍ⊗ₜ b) =
      exteriorCliffordOp v₁ a ᵍ⊗ₜ b +
        CliffordAlgebra.involute a ᵍ⊗ₜ exteriorCliffordOp v₂ b := by rfl

private lemma involute_map_exterior (f : W₁ →ₗ[ℂ] W₂) (a : ExteriorAlgebra ℂ W₁) :
    CliffordAlgebra.involute (ExteriorAlgebra.map f a) =
      ExteriorAlgebra.map f (CliffordAlgebra.involute a) :=
  AlgHom.congr_fun (by ext w; simp : CliffordAlgebra.involute.comp (ExteriorAlgebra.map f) =
    (ExteriorAlgebra.map f).comp CliffordAlgebra.involute) a

private lemma evenOdd_decomp (a : ExteriorAlgebra ℂ W₁) :
    ∃ a₀ ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁) 0,
      ∃ a₁ ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁) 1, a₀ + a₁ = a :=
  Submodule.mem_sup.mp (by
    rw [(CliffordAlgebra.evenOdd_isCompl (Q := (0 : QuadraticForm ℂ W₁))).codisjoint.eq_top]
    trivial)

private lemma ι_tmul_one_mul_tmul (v₁ : W₁) (a : ExteriorAlgebra ℂ W₁)
    (b : ExteriorAlgebra ℂ W₂) :
    (ExteriorAlgebra.ι ℂ v₁ ᵍ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ W₂) :
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁) ᵍ⊗[ℂ]
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₂)) * (a ᵍ⊗ₜ b) =
      (ExteriorAlgebra.ι ℂ v₁ * a) ᵍ⊗ₜ b := by
  obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := evenOdd_decomp a
  have h0 := GradedTensorProduct.tmul_one_mul_coe_tmul
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁))
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₂))
    (ExteriorAlgebra.ι ℂ v₁) (⟨a₀, ha₀⟩ : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁) 0) b
  have h1 := GradedTensorProduct.tmul_one_mul_coe_tmul
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁))
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₂))
    (ExteriorAlgebra.ι ℂ v₁) (⟨a₁, ha₁⟩ : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁) 1) b
  simp only [GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add, mul_add]
  exact congrArg₂ (· + ·) h0 h1

private lemma one_tmul_ι_mul_tmul (v₂ : W₂) (a : ExteriorAlgebra ℂ W₁)
    (b : ExteriorAlgebra ℂ W₂) :
    (1 ᵍ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ v₂ :
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁) ᵍ⊗[ℂ]
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₂)) * (a ᵍ⊗ₜ b) =
      CliffordAlgebra.involute a ᵍ⊗ₜ (ExteriorAlgebra.ι ℂ v₂ * b) := by
  obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := evenOdd_decomp a
  let v1 : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₂) 1 :=
    ⟨ExteriorAlgebra.ι ℂ v₂, CliffordAlgebra.ι_mem_evenOdd_one _ v₂⟩
  have h0 := GradedTensorProduct.tmul_coe_mul_zero_coe_tmul
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁))
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₂)) (1 : ExteriorAlgebra ℂ W₁) v1
    (⟨a₀, ha₀⟩ : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁) 0) b
  have h1 := GradedTensorProduct.tmul_coe_mul_coe_tmul
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁))
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₂)) (1 : ExteriorAlgebra ℂ W₁) v1
    (⟨a₁, ha₁⟩ : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W₁) 1) b
  simp only [v1, one_mul] at h0
  simp only [v1, one_mul, uzpow_one, Units.neg_smul, one_smul] at h1
  simp only [map_add, GradedTensorProduct.tmul, TensorProduct.add_tmul, mul_add]
  rw [CliffordAlgebra.involute_eq_of_mem_even ha₀, CliffordAlgebra.involute_eq_of_mem_odd ha₁]
  refine congrArg₂ (· + ·) h0 ?_
  simpa [GradedTensorProduct.tmul, TensorProduct.neg_tmul] using h1

/-- **Pointwise graded product splitting**: under
`PaperLib.Geometry.IndexTheory.exteriorProdEquiv`, $\mathbf{c}(v_1, v_2)$ acts on
$a \mathbin{\widehat{\otimes}} b$ as
$\mathbf{c}(v_1)(a) \mathbin{\widehat{\otimes}} b +
\alpha(a) \mathbin{\widehat{\otimes}} \mathbf{c}(v_2)(b)$. -/
theorem exteriorProdEquiv_exteriorCliffordOp_symm_tmul (v : WithLp 2 (W₁ × W₂))
    (a : ExteriorAlgebra ℂ W₁) (b : ExteriorAlgebra ℂ W₂) :
    exteriorProdEquiv W₁ W₂
        (exteriorCliffordOp v ((exteriorProdEquiv W₁ W₂).symm (a ᵍ⊗ₜ b))) =
      gradedTensorCliffordOp (WithLp.ofLp v).1 (WithLp.ofLp v).2 (a ᵍ⊗ₜ b) := by
  have hmul :
      exteriorProdEquiv W₁ W₂
          (exteriorMul v ((exteriorProdEquiv W₁ W₂).symm (a ᵍ⊗ₜ b))) =
        exteriorMul (WithLp.ofLp v).1 a ᵍ⊗ₜ b +
          CliffordAlgebra.involute a ᵍ⊗ₜ exteriorMul (WithLp.ofLp v).2 b := by
    rw [exteriorMul_apply, map_mul, AlgEquiv.apply_symm_apply, exteriorProdEquiv_ι, add_mul,
      ι_tmul_one_mul_tmul, one_tmul_ι_mul_tmul]
    rfl
  have hconL := exteriorContract_map_of_inner (inlLp W₁ W₂) (WithLp.ofLp v).1 v
    (fun w ↦ by simp [WithLp.prod_inner_apply, inlLp]) a
  have hconR := exteriorContract_map_of_inner (inrLp W₁ W₂) (WithLp.ofLp v).2 v
    (fun w ↦ by simp [WithLp.prod_inner_apply, inrLp]) b
  have hcon :
      exteriorProdEquiv W₁ W₂
          (exteriorContract v ((exteriorProdEquiv W₁ W₂).symm (a ᵍ⊗ₜ b))) =
        exteriorContract (WithLp.ofLp v).1 a ᵍ⊗ₜ b +
          CliffordAlgebra.involute a ᵍ⊗ₜ exteriorContract (WithLp.ofLp v).2 b := by
    rw [exteriorProdEquiv_symm_tmul_aux, exteriorContract_mul, hconL, hconR, involute_map_exterior,
      ← exteriorProdEquiv_symm_tmul_aux, ← exteriorProdEquiv_symm_tmul_aux, map_add,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  rw [exteriorCliffordOp_apply, map_sub, hmul, hcon, gradedTensorCliffordOp_tmul]
  simp only [exteriorCliffordOp_apply, GradedTensorProduct.tmul, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, map_sub]
  abel

/-- **Graded product splitting of the Bott–Clifford operator**:
`PaperLib.Geometry.IndexTheory.exteriorProdEquiv` intertwines $\mathbf{c}(v)$ on
$\Lambda_{\mathbb{C}}(W_1 \oplus_{L^2} W_2)$ with
$\mathbf{c}(v_1) \mathbin{\widehat{\otimes}} 1 + 1 \mathbin{\widehat{\otimes}} \mathbf{c}(v_2)$
on $\Lambda_{\mathbb{C}} W_1 \mathbin{\widehat{\otimes}} \Lambda_{\mathbb{C}} W_2$. -/
theorem exteriorProdEquiv_comp_exteriorCliffordOp (v : WithLp 2 (W₁ × W₂)) :
    (exteriorProdEquiv W₁ W₂).toLinearMap ∘ₗ exteriorCliffordOp v =
      gradedTensorCliffordOp (WithLp.ofLp v).1 (WithLp.ofLp v).2 ∘ₗ
        (exteriorProdEquiv W₁ W₂).toLinearMap := by
  have hcomp :
      ((exteriorProdEquiv W₁ W₂).toLinearMap ∘ₗ exteriorCliffordOp v) ∘ₗ
          (exteriorProdEquiv W₁ W₂).symm.toLinearMap =
        gradedTensorCliffordOp (WithLp.ofLp v).1 (WithLp.ofLp v).2 :=
    GradedTensorProduct.hom_ext _ _ <| TensorProduct.ext' fun a b ↦
      exteriorProdEquiv_exteriorCliffordOp_symm_tmul v a b
  exact LinearMap.ext fun x ↦ by
    simpa using LinearMap.congr_fun hcomp (exteriorProdEquiv W₁ W₂ x)

/-- Square identity for the graded tensor product Clifford operator:
$(\mathbf{c}(v_1) \mathbin{\widehat{\otimes}} 1 +
1 \mathbin{\widehat{\otimes}} \mathbf{c}(v_2))^2 = -(\|v_1\|^2 + \|v_2\|^2) \cdot \mathrm{Id}$. -/
theorem gradedTensorCliffordOp_comp_self (v₁ : W₁) (v₂ : W₂) :
    gradedTensorCliffordOp v₁ v₂ ∘ₗ gradedTensorCliffordOp v₁ v₂ =
      (-(‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 : ℂ)) • LinearMap.id := by
  let v : WithLp 2 (W₁ × W₂) := WithLp.toLp 2 (v₁, v₂)
  have hnorm : (‖v‖ ^ 2 : ℂ) = (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 : ℂ) := by
    have hr : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by simpa [v] using WithLp.prod_norm_sq_eq_of_L2 v
    exact_mod_cast hr
  have hinter : gradedTensorCliffordOp v₁ v₂ =
      (exteriorProdEquiv W₁ W₂).toLinearMap ∘ₗ exteriorCliffordOp v ∘ₗ
        (exteriorProdEquiv W₁ W₂).symm.toLinearMap :=
    LinearMap.ext fun x ↦ by
      simpa [v] using (LinearMap.congr_fun (exteriorProdEquiv_comp_exteriorCliffordOp v)
        ((exteriorProdEquiv W₁ W₂).symm x)).symm
  rw [hinter]
  exact LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply,
      exteriorCliffordOp_apply_self, map_smul, AlgEquiv.apply_symm_apply, hnorm,
      LinearMap.smul_apply, LinearMap.id_apply]

end EquivarianceAndProduct

/-! ### 5. Supertrace Bott evaluations and concrete non-vacuity witnesses -/

section BottSupertraceWitnesses

/-- The determinant $\det_{\mathbb{C}}(\mathrm{Id} - (-\mathrm{Id}))$ on $\mathbb{C}$ equals $2$. -/
theorem det_id_sub_neg_id_complex :
    LinearMap.det (LinearMap.id - (-LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = 2 := by
  have h2 : (LinearMap.id - (-LinearMap.id) : ℂ →ₗ[ℂ] ℂ) = (2 : ℂ) • LinearMap.id :=
    LinearMap.ext fun z ↦ by simp [two_smul]
  rw [h2, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]

/-- **1D $\mathbb{Z}_2$ Bott supertrace evaluation**: for $T = -\mathrm{Id}_{\mathbb{C}}$, the
alternating sum of exterior-power traces equals $2$. -/
theorem alternating_sum_trace_exteriorPower_neg_id_complex :
    ∑ k ∈ Finset.range (Module.finrank ℂ ℂ + 1),
      (-1 : ℂ) ^ k * LinearMap.trace ℂ (⋀[ℂ]^k ℂ)
        (exteriorPower.map k (-LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = 2 := by
  rw [alternating_sum_trace_exteriorPower_map (-LinearMap.id : ℂ →ₗ[ℂ] ℂ),
    det_id_sub_neg_id_complex]

/-- **1D $\mathbb{Z}_2$ Bott supertrace quotient**: the ratio of the alternating exterior trace of
$-\mathrm{Id}_{\mathbb{C}}$ to $\det_{\mathbb{C}}(\mathrm{Id} - (-\mathrm{Id})) = 2$ equals $1$. -/
theorem bott_supertrace_quotient_neg_id_complex :
    (∑ k ∈ Finset.range (Module.finrank ℂ ℂ + 1),
      (-1 : ℂ) ^ k * LinearMap.trace ℂ (⋀[ℂ]^k ℂ)
        (exteriorPower.map k (-LinearMap.id : ℂ →ₗ[ℂ] ℂ))) /
      LinearMap.det (LinearMap.id - (-LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = 1 := by
  rw [alternating_sum_trace_exteriorPower_neg_id_complex, det_id_sub_neg_id_complex]; norm_num

/-- Diagonal complexification $\mathrm{diag}(e^{i\theta}, e^{-i\theta})$ of the 2D rotation
$R_\theta$ acting on `Fin 2 → ℂ`. -/
noncomputable def rotDiagComplex (θ : ℝ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  Matrix.toLin' (Matrix.diagonal fun i : Fin 2 ↦
    if i = 0 then Complex.exp (θ * Complex.I) else Complex.exp (-(θ * Complex.I)))

/-- Definitional unfolding of `PaperLib.Geometry.IndexTheory.rotDiagComplex`. -/
theorem rotDiagComplex_def (θ : ℝ) :
    rotDiagComplex θ = Matrix.toLin' (Matrix.diagonal fun i : Fin 2 ↦
      if i = 0 then Complex.exp (θ * Complex.I) else Complex.exp (-(θ * Complex.I))) := by rfl

@[simp, grind =]
theorem rotDiagComplex_apply (θ : ℝ) (x : Fin 2 → ℂ) (i : Fin 2) :
    rotDiagComplex θ x i =
      (if i = 0 then Complex.exp (θ * Complex.I) else Complex.exp (-(θ * Complex.I))) * x i := by
  simp [rotDiagComplex_def, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

/-- Real 2D counterclockwise rotation $R_\theta = \begin{psmallmatrix} \cos\theta & -\sin\theta \\
\sin\theta & \cos\theta \end{psmallmatrix}$ acting on `Fin 2 → ℝ`. -/
noncomputable def rotRealTwo (θ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.toLin' (Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then Real.cos θ else if i = 0 ∧ j = 1 then -Real.sin θ
    else if i = 1 ∧ j = 0 then Real.sin θ else Real.cos θ)

/-- Definitional unfolding of `PaperLib.Geometry.IndexTheory.rotRealTwo`. -/
theorem rotRealTwo_def (θ : ℝ) :
    rotRealTwo θ = Matrix.toLin' (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then Real.cos θ else if i = 0 ∧ j = 1 then -Real.sin θ
      else if i = 1 ∧ j = 0 then Real.sin θ else Real.cos θ) := by rfl

@[simp, grind =]
theorem rotRealTwo_apply_zero (θ : ℝ) (x : Fin 2 → ℝ) :
    rotRealTwo θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by
  simp [rotRealTwo_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    sub_eq_add_neg]

@[simp, grind =]
theorem rotRealTwo_apply_one (θ : ℝ) (x : Fin 2 → ℝ) :
    rotRealTwo θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by
  simp [rotRealTwo_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **2D $S^1$ Bott supertrace evaluation (exponential form)**: for
$T_\theta = \mathrm{diag}(e^{i\theta}, e^{-i\theta})$ on $\mathbb{C}^2$, the alternating sum of
exterior-power traces equals $(1 - e^{i\theta})(1 - e^{-i\theta})$. -/
theorem alternating_sum_trace_exteriorPower_rotDiagComplex (θ : ℝ) :
    ∑ k ∈ Finset.range (Module.finrank ℂ (Fin 2 → ℂ) + 1),
      (-1 : ℂ) ^ k * LinearMap.trace ℂ (⋀[ℂ]^k (Fin 2 → ℂ))
        (exteriorPower.map k (rotDiagComplex θ)) =
      (1 - Complex.exp (θ * Complex.I)) * (1 - Complex.exp (-(θ * Complex.I))) := by
  rw [alternating_sum_trace_exteriorPower_map (rotDiagComplex θ), rotDiagComplex_def]
  have hsub :
      (LinearMap.id - Matrix.toLin' (Matrix.diagonal fun i : Fin 2 ↦
        if i = 0 then Complex.exp (θ * Complex.I) else Complex.exp (-(θ * Complex.I)))) =
      Matrix.toLin' (Matrix.diagonal fun i : Fin 2 ↦
        1 - if i = 0 then Complex.exp (θ * Complex.I) else Complex.exp (-(θ * Complex.I))) :=
    LinearMap.ext fun x ↦ funext fun i ↦ by
      fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, sub_mul]
  rw [hsub, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_two]; simp

/-- **2D $S^1$ Bott supertrace evaluation (trigonometric form)**:
$(1 - e^{i\theta})(1 - e^{-i\theta}) = 2(1 - \cos\theta)$. -/
theorem alternating_sum_trace_exteriorPower_rotDiagComplex_eq_cos (θ : ℝ) :
    ∑ k ∈ Finset.range (Module.finrank ℂ (Fin 2 → ℂ) + 1),
      (-1 : ℂ) ^ k * LinearMap.trace ℂ (⋀[ℂ]^k (Fin 2 → ℂ))
        (exteriorPower.map k (rotDiagComplex θ)) =
      2 * (1 - (Real.cos θ : ℂ)) := by
  rw [alternating_sum_trace_exteriorPower_rotDiagComplex]
  have hexp : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcos : (Real.cos θ : ℂ) =
      (Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
  rw [hcos]; linear_combination hexp

/-- The real Lefschetz determinant of $R_\theta$ equals
$\det_{\mathbb{R}}(I - R_\theta) = 2(1 - \cos\theta)$. -/
theorem det_id_sub_rotRealTwo (θ : ℝ) :
    LinearMap.det (LinearMap.id - rotRealTwo θ) = 2 * (1 - Real.cos θ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 - Real.cos θ else if i = 0 ∧ j = 1 then Real.sin θ
    else if i = 1 ∧ j = 0 then -Real.sin θ else 1 - Real.cos θ
  have hsub : LinearMap.id - rotRealTwo θ = Matrix.toLin' M := by
    ext x i; fin_cases i <;>
      simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hsub, LinearMap.det_toLin', Matrix.det_fin_two]
  simp only [M, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false,
    and_true, one_ne_zero]
  linear_combination Real.sin_sq_add_cos_sq θ

/-- The 2D $S^1$ complex Bott supertrace equals $\det_{\mathbb{R}}(I - R_\theta)$. -/
theorem alternating_sum_trace_exteriorPower_rotDiagComplex_eq_det_rotRealTwo (θ : ℝ) :
    ∑ k ∈ Finset.range (Module.finrank ℂ (Fin 2 → ℂ) + 1),
      (-1 : ℂ) ^ k * LinearMap.trace ℂ (⋀[ℂ]^k (Fin 2 → ℂ))
        (exteriorPower.map k (rotDiagComplex θ)) =
      ((LinearMap.det (LinearMap.id - rotRealTwo θ) : ℝ) : ℂ) := by
  rw [alternating_sum_trace_exteriorPower_rotDiagComplex_eq_cos, det_id_sub_rotRealTwo]
  push_cast; rfl

/-- **Nonvanishing criterion**: $\det_{\mathbb{R}}(I - R_\theta) \neq 0 \iff e^{i\theta} \neq 1$. -/
theorem det_id_sub_rotRealTwo_ne_zero_iff (θ : ℝ) :
    LinearMap.det (LinearMap.id - rotRealTwo θ) ≠ 0 ↔ Complex.exp (θ * Complex.I) ≠ 1 := by
  rw [det_id_sub_rotRealTwo, not_iff_not]
  constructor
  · intro h
    have hcos : Real.cos θ = 1 := by linarith
    have hsin : Real.sin θ = 0 :=
      sq_eq_zero_iff.mp (by have := Real.sin_sq_add_cos_sq θ; nlinarith)
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]; simp
  · intro h
    have hre := congrArg Complex.re h
    rw [Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero,
      Complex.one_re] at hre
    linarith

/-- **2D $S^1$ Bott supertrace quotient**: whenever $e^{i\theta} \neq 1$, the ratio of the
alternating exterior trace of $\mathrm{diag}(e^{i\theta}, e^{-i\theta})$ to
$\det_{\mathbb{R}}(I - R_\theta)$ equals $1$. -/
theorem bott_supertrace_quotient_rotDiagComplex (θ : ℝ) (hθ : Complex.exp (θ * Complex.I) ≠ 1) :
    (∑ k ∈ Finset.range (Module.finrank ℂ (Fin 2 → ℂ) + 1),
      (-1 : ℂ) ^ k * LinearMap.trace ℂ (⋀[ℂ]^k (Fin 2 → ℂ))
        (exteriorPower.map k (rotDiagComplex θ))) /
      ((LinearMap.det (LinearMap.id - rotRealTwo θ) : ℝ) : ℂ) = 1 := by
  rw [alternating_sum_trace_exteriorPower_rotDiagComplex_eq_det_rotRealTwo]
  exact div_self (Complex.ofReal_ne_zero.mpr ((det_id_sub_rotRealTwo_ne_zero_iff θ).mpr hθ))

/-- Positive concrete witness: on $\mathbb{C}$, $\mathbf{c}(1)$ is bijective. -/
theorem bijective_exteriorCliffordOp_complex_one :
    Function.Bijective (exteriorCliffordOp (1 : ℂ)) :=
  (bijective_exteriorCliffordOp_iff (1 : ℂ)).mpr one_ne_zero

/-- Negative concrete witness: on $\mathbb{C}$, $\mathbf{c}(0)$ is not bijective. -/
theorem not_bijective_exteriorCliffordOp_complex_zero :
    ¬ Function.Bijective (exteriorCliffordOp (0 : ℂ)) := by
  rw [bijective_exteriorCliffordOp_iff]; exact not_not.mpr rfl

/-- Positive concrete witness: on $\mathbb{C}$, $\mathbf{c}^+(1)$ is bijective. -/
theorem bijective_bottCliffordPos_complex_one :
    Function.Bijective (bottCliffordPos (1 : ℂ)) :=
  (bijective_bottCliffordPos_iff (1 : ℂ)).mpr one_ne_zero

/-- Negative concrete witness: on $\mathbb{C}$, $\mathbf{c}^+(0)$ is not bijective. -/
theorem not_bijective_bottCliffordPos_complex_zero :
    ¬ Function.Bijective (bottCliffordPos (0 : ℂ)) := by
  rw [bijective_bottCliffordPos_iff]; exact not_not.mpr rfl

/-- Active $S^1$ witness: at $\theta = \pi$, $e^{i\pi} \neq 1$ and
$\det_{\mathbb{R}}(I - R_\pi) = 4$. -/
theorem det_id_sub_rotRealTwo_pi :
    Complex.exp (Real.pi * Complex.I) ≠ 1 ∧
      LinearMap.det (LinearMap.id - rotRealTwo Real.pi) = 4 :=
  ⟨by rw [Complex.exp_pi_mul_I]; norm_num, by rw [det_id_sub_rotRealTwo, Real.cos_pi]; norm_num⟩

/-- Degenerate $S^1$ witness: at $\theta = 0$, $e^{i \cdot 0} = 1$ and
$\det_{\mathbb{R}}(I - R_0) = 0$. -/
theorem det_id_sub_rotRealTwo_zero :
    Complex.exp ((0 : ℝ) * Complex.I) = 1 ∧
      LinearMap.det (LinearMap.id - rotRealTwo 0) = 0 := by
  simp [det_id_sub_rotRealTwo]

end BottSupertraceWitnesses

end PaperLib.Geometry.IndexTheory
