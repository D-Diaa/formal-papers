/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Normed Lie Rings and Normed Lie Algebras

This module defines `PaperLib.NormedLieRing` and `PaperLib.NormedLieAlgebra` with diamond-free
additive/scalar-module inheritance and bounded Lie brackets (`‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖`),
together with associative normed ring/algebra bridges, continuity of the Lie bracket, bounded
bilinearity, the continuous adjoint/bracket operator `lieBracketCLM`, and a finite-dimensional
bilinear boundedness helper.

## Main declarations

* `PaperLib.NormedLieRing`: a normed additive commutative group equipped with a Lie bracket that is
  bounded in norm (`∃ C : ℝ, 0 < C ∧ ∀ x y, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖`).
* `PaperLib.NormedLieRing.ofNormedRing`: associative normed ring bridge (`C = 2`).
* `PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional`: finite-dimensional
  bilinear boundedness helper.
* `PaperLib.NormedLieRing.continuous_bracket`: joint continuity of the Lie bracket.
* `PaperLib.NormedLieAlgebra` and `PaperLib.NormedLieAlgebra.ofNormedAlgebra`: normed Lie algebras
  over a normed field and associative normed algebra bridge.
* `PaperLib.NormedLieAlgebra.isBoundedBilinearMap_bracket` and
  `PaperLib.NormedLieAlgebra.lieBracketCLM`: bounded bilinearity and continuous linear adjoint map.
-/

public section

namespace PaperLib

/-- A normed Lie ring is a normed additive commutative group equipped with a compatible Lie ring
bracket that is bounded with respect to the norm (`∃ C > 0, ∀ x y, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖`),
sharing a single underlying additive commutative group structure. -/
class NormedLieRing (𝔤 : Type*) extends NormedAddCommGroup 𝔤, LieRing 𝔤 where
  /-- The Lie bracket is bounded in norm by a constant multiple of the product of norms. -/
  exists_norm_lie_le : ∃ C : ℝ, 0 < C ∧ ∀ x y : 𝔤, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖

namespace NormedLieRing

/-- An associative normed ring becomes a normed Lie ring under the commutator bracket
`⁅a, b⁆ = a * b - b * a`, with bound constant `C = 2`. -/
@[expose, instance_reducible]
def ofNormedRing (A : Type*) [NormedRing A] : NormedLieRing A :=
  { (inferInstance : NormedAddCommGroup A), LieRing.ofAssociativeRing (A := A) with
    exists_norm_lie_le := ⟨2, by positivity, fun x y ↦ by
      change ‖x * y - y * x‖ ≤ 2 * ‖x‖ * ‖y‖
      calc ‖x * y - y * x‖ ≤ ‖x * y‖ + ‖y * x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖x‖ * ‖y‖ := by ring⟩ }

/-- Any `𝕜`-bilinear map on a finite-dimensional normed space over a complete nontrivially normed
field is bounded in norm. -/
theorem exists_norm_bilinear_le_of_finiteDimensional {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (B : E →ₗ[𝕜] E →ₗ[𝕜] F) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : E, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  let B' : E →L[𝕜] E →L[𝕜] F :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ LinearMap.toContinuousLinearMap (B x)
        map_add' := fun x y ↦ by ext z; simp
        map_smul' := fun c x ↦ by ext z; simp }
  refine ⟨‖B'‖ + 1, by positivity, fun x y ↦ ?_⟩
  have hB : ‖B' x y‖ ≤ ‖B'‖ * ‖x‖ * ‖y‖ := B'.le_opNorm₂ x y
  have hle : ‖B'‖ * ‖x‖ * ‖y‖ ≤ (‖B'‖ + 1) * ‖x‖ * ‖y‖ := by
    gcongr
    linarith
  exact hB.trans hle

/-- The Lie bracket on a `NormedLieRing` is jointly continuous. -/
theorem continuous_bracket {𝔤 : Type*} [NormedLieRing 𝔤] :
    Continuous (fun p : 𝔤 × 𝔤 ↦ ⁅p.1, p.2⁆) := by
  let ⟨C, hCpos, hC⟩ := exists_norm_lie_le (𝔤 := 𝔤)
  have hbdd : IsBoundedBilinearMap ℕ (fun p : 𝔤 × 𝔤 ↦ ⁅p.1, p.2⁆) :=
    { add_left := add_lie
      smul_left := fun c x y ↦ nsmul_lie x y c
      add_right := lie_add
      smul_right := fun c x y ↦ lie_nsmul x y c
      bound := ⟨C, hCpos, hC⟩ }
  exact hbdd.continuous

/-- Left multiplication in the Lie bracket `y ↦ ⁅x, y⁆` is continuous on a `NormedLieRing`. -/
theorem continuous_lie_left {𝔤 : Type*} [NormedLieRing 𝔤] (x : 𝔤) :
    Continuous (fun y : 𝔤 ↦ ⁅x, y⁆) :=
  continuous_bracket.comp (continuous_const.prodMk continuous_id)

/-- Right multiplication in the Lie bracket `x ↦ ⁅x, y⁆` is continuous on a `NormedLieRing`. -/
theorem continuous_lie_right {𝔤 : Type*} [NormedLieRing 𝔤] (y : 𝔤) :
    Continuous (fun x : 𝔤 ↦ ⁅x, y⁆) :=
  continuous_bracket.comp (continuous_id.prodMk continuous_const)

end NormedLieRing

/-- A normed Lie algebra over a normed field `𝕜` is a normed Lie ring equipped with a compatible
normed vector space and Lie algebra structure over `𝕜`, sharing a single `𝕜`-module structure. -/
class NormedLieAlgebra (𝕜 : Type*) [NormedField 𝕜] (𝔤 : Type*) [NormedLieRing 𝔤]
  extends NormedSpace 𝕜 𝔤, LieAlgebra 𝕜 𝔤

namespace NormedLieAlgebra

/-- An associative normed algebra over a normed field `𝕜` becomes a normed Lie algebra under the
commutator bracket `⁅a, b⁆ = a * b - b * a`. -/
@[expose, instance_reducible]
def ofNormedAlgebra (𝕜 A : Type*) [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] :
    @NormedLieAlgebra 𝕜 _ A (NormedLieRing.ofNormedRing A) :=
  let _ := NormedLieRing.ofNormedRing A
  { toModule := (inferInstance : Module 𝕜 A)
    norm_smul_le := fun c x ↦ norm_smul_le c x
    lie_smul := fun t x y ↦ by
      change x * (t • y) - (t • y) * x = t • (x * y - y * x)
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }

/-- On any `NormedLieAlgebra`, the Lie bracket is a bounded `𝕜`-bilinear map. -/
theorem isBoundedBilinearMap_bracket (𝕜 𝔤 : Type*) [NormedField 𝕜] [NormedLieRing 𝔤]
    [NormedLieAlgebra 𝕜 𝔤] :
    IsBoundedBilinearMap 𝕜 (fun p : 𝔤 × 𝔤 ↦ ⁅p.1, p.2⁆) where
  add_left := add_lie
  smul_left := smul_lie
  add_right := lie_add
  smul_right := lie_smul
  bound := NormedLieRing.exists_norm_lie_le

/-- The continuous `𝕜`-bilinear Lie bracket `x ↦ y ↦ ⁅x, y⁆` on a `NormedLieAlgebra`. -/
noncomputable def lieBracketCLM (𝕜 𝔤 : Type*) [NontriviallyNormedField 𝕜] [NormedLieRing 𝔤]
    [NormedLieAlgebra 𝕜 𝔤] : 𝔤 →L[𝕜] 𝔤 →L[𝕜] 𝔤 :=
  (isBoundedBilinearMap_bracket 𝕜 𝔤).toContinuousLinearMap

/-- Pointwise evaluation of `NormedLieAlgebra.lieBracketCLM`. -/
@[simp] theorem lieBracketCLM_apply {𝕜 𝔤 : Type*} [NontriviallyNormedField 𝕜] [NormedLieRing 𝔤]
    [NormedLieAlgebra 𝕜 𝔤] (x y : 𝔤) :
    lieBracketCLM 𝕜 𝔤 x y = ⁅x, y⁆ := by
  simp [lieBracketCLM]

end NormedLieAlgebra

end PaperLib
