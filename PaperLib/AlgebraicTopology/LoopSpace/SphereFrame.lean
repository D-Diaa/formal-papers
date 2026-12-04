module

public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.CoeffChange
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Geometry.Sphere.Circle

import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Topology.Covering.FundamentalGroupCircle
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import TauCeti.AlgebraicTopology.Singular.AddCircle
import TauCeti.AlgebraicTopology.Sphere.Equator
import TauCeti.AlgebraicTopology.Sphere.Puncture

/-!
# Explicit $\mathrm{SO}(3)$ Frames on $S^2$ and Degree-$-2$ Equatorial Clutching

This module constructs explicit stereographic/Rodrigues orthogonal frames on the two punctured
charts $U_+ = S^2 \setminus \{S\}$ and $U_- = S^2 \setminus \{N\}$ of `TopCat.sphere.{0} 2`
sending the north pole $e_3 = (0, 0, 1)$ to each point $x$, computes their equatorial transition
rotation $R_z(-\bar z^2)$ along $U_+ \cap U_- \simeq S^1$, and proves that its integral mapping
degree is $-2$ (hence $0$ in `ZMod 2`).

## Main declarations

- `TauCeti.FreeLoopSphere.northPt`, `southPt`, `UPlus`, `UMinus`: poles and open charts on
  `TopCat.sphere.{0} 2`, with contractibility (`contractibleSpace_uPlus`,
  `contractibleSpace_uMinus`) and equatorial homotopy equivalence (`equatorMap`,
  `equatorMapToInter`, `equatorHomotopyEquivSphereOne`).
- `TauCeti.FreeLoopSphere.rodriguesPlus`, `rodriguesMinus`, `rotXPi`, `rotZ`: explicit linear
  isometries of `EuclideanSpace ℝ (Fin 3)` with joint continuity (`continuous_rodriguesPlus`,
  `continuous_rodriguesPlus_symm`, `continuous_rodriguesMinus`, `continuous_rodriguesMinus_symm`,
  `continuous_rotZ`) and induced sphere homeomorphisms (`rodriguesPlusSphere`,
  `rodriguesMinusSphere`, `rotZSphere`).
- `TauCeti.FreeLoopSphere.transCircleSelf`, `transCircle_eq_rotZ`,
  `transCircleSphere_eq_rotZSphere`: equatorial clutching map $z \mapsto -\bar z^2$ of
  `TopCat.sphere.{0} 1`.
- `TauCeti.FreeLoopSphere.sphereIntDegree_transCircleSelf`,
  `sphereDegree_zmod2_transCircleSelf`: integral degree $-2$ and mod-$2$ degree $0$ of
  `transCircleSelf`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric AlgebraicTopology TopologicalSpace ContinuousMap Set
open scoped EuclideanSpace unitInterval

namespace TauCeti

namespace FreeLoopSphere

local instance : T2Space (TopCat.sphere.{0} 2) :=
  inferInstanceAs (T2Space (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))

/-- The north pole `(0, 0, 1)` of `TopCat.sphere.{0} 2`. -/
def northPt : TopCat.sphere.{0} 2 :=
  ⟨⟨EuclideanSpace.single 2 1, by simp⟩⟩

/-- The south pole `(0, 0, -1)` of `TopCat.sphere.{0} 2`. -/
def southPt : TopCat.sphere.{0} 2 :=
  ⟨⟨-EuclideanSpace.single 2 1, by simp⟩⟩

@[simp]
lemma southPt_down_val :
    (southPt.down : EuclideanSpace ℝ (Fin 3)) = -(northPt.down : EuclideanSpace ℝ (Fin 3)) := by
  simp [southPt, northPt]

/-- The open northern chart $U_+ = S^2 \setminus \{S\}$. -/
abbrev UPlus : Set (TopCat.sphere.{0} 2) := {southPt}ᶜ

/-- The open southern chart $U_- = S^2 \setminus \{N\}$. -/
abbrev UMinus : Set (TopCat.sphere.{0} 2) := {northPt}ᶜ

/-- The north and south poles of `TopCat.sphere.{0} 2` are distinct. -/
lemma northPt_ne_southPt : northPt ≠ southPt := by
  intro h
  have h2 := congrArg (fun p : TopCat.sphere.{0} 2 ↦ (p.down : EuclideanSpace ℝ (Fin 3)) 2) h
  norm_num [northPt, southPt] at h2

/-- The charts `UPlus` and `UMinus` cover `TopCat.sphere.{0} 2`. -/
lemma uPlus_union_uMinus : UPlus ∪ UMinus = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  by_cases hx : x = southPt
  · right; rintro rfl; exact northPt_ne_southPt hx
  · left; exact hx

/-- `northPt` lies in `UPlus`. -/
lemma northPt_mem_uPlus : northPt ∈ UPlus := northPt_ne_southPt

/-- `southPt` lies in `UMinus`. -/
lemma southPt_mem_uMinus : southPt ∈ UMinus := northPt_ne_southPt.symm

/-- `UPlus` is open in `TopCat.sphere.{0} 2`. -/
lemma isOpen_uPlus : IsOpen UPlus := isOpen_compl_singleton

/-- `UMinus` is open in `TopCat.sphere.{0} 2`. -/
lemma isOpen_uMinus : IsOpen UMinus := isOpen_compl_singleton

/-- The punctured northern chart $U_+ = S^2 \setminus \{S\}$ is contractible. -/
theorem contractibleSpace_uPlus : ContractibleSpace UPlus := by
  let e : UPlus ≃ₜ ({southPt.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    { toFun x := ⟨x.1.down, fun h ↦ x.2 (ULift.ext h)⟩
      invFun y := ⟨⟨y.1⟩, fun h ↦ y.2 (congrArg ULift.down h)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun :=
        (continuous_uliftDown.comp (continuous_subtype_val (p := (· ∈ UPlus)))).subtype_mk _
      continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
  have : ContractibleSpace
      ({southPt.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    TauCeti.contractibleSpace_sphere_compl_singleton southPt.down
  exact e.contractibleSpace

/-- The punctured southern chart $U_- = S^2 \setminus \{N\}$ is contractible. -/
theorem contractibleSpace_uMinus : ContractibleSpace UMinus := by
  let e : UMinus ≃ₜ ({northPt.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    { toFun x := ⟨x.1.down, fun h ↦ x.2 (ULift.ext h)⟩
      invFun y := ⟨⟨y.1⟩, fun h ↦ y.2 (congrArg ULift.down h)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun :=
        (continuous_uliftDown.comp (continuous_subtype_val (p := (· ∈ UMinus)))).subtype_mk _
      continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
  have : ContractibleSpace
      ({northPt.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    TauCeti.contractibleSpace_sphere_compl_singleton northPt.down
  exact e.contractibleSpace

private lemma sphere_sq_sum (x : TopCat.sphere.{0} 2) :
    (x.down : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (x.down : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x.down : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp x.down.2)
  rw [one_pow, EuclideanSpace.norm_sq_eq] at h
  simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc] using h

private lemma one_add_z_ne_zero (x : UPlus) :
    1 + (x.1.down : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by
  intro h
  have hz : (x.1.down : EuclideanSpace ℝ (Fin 3)) 2 = -1 := by linarith
  have hsq := sphere_sq_sum x.1; rw [hz] at hsq
  have hx0 : (x.1.down : EuclideanSpace ℝ (Fin 3)) 0 = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg ((x.1.down : EuclideanSpace ℝ (Fin 3)) 1)]) (sq_nonneg _))
  have hx1 : (x.1.down : EuclideanSpace ℝ (Fin 3)) 1 = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg ((x.1.down : EuclideanSpace ℝ (Fin 3)) 0)]) (sq_nonneg _))
  apply x.2; refine ULift.ext (Subtype.ext (PiLp.ext fun i ↦ ?_))
  fin_cases i <;> simp [southPt, hx0, hx1, hz]

private lemma rodrigues_left_inv_0 {x0 x1 x2 v0 v1 v2 : ℝ}
    (hsq : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hd : 1 + x2 ≠ 0) :
    let d := 1 + x2;
    let w0 := (1 - x0 ^ 2 / d) * v0 - (x0 * x1 / d) * v1 + x0 * v2;
    let w1 := -(x0 * x1 / d) * v0 + (1 - x1 ^ 2 / d) * v1 + x1 * v2;
    let w2 := -x0 * v0 - x1 * v1 + x2 * v2;
    (1 - x0 ^ 2 / d) * w0 - (x0 * x1 / d) * w1 - x0 * w2 = v0 := by
  dsimp only; field_simp
  linear_combination (x0 ^ 2 * v0 + x0 * x1 * v1 - (1 + x2) * x0 * v2) * hsq

private lemma rodrigues_left_inv_1 {x0 x1 x2 v0 v1 v2 : ℝ}
    (hsq : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hd : 1 + x2 ≠ 0) :
    let d := 1 + x2;
    let w0 := (1 - x0 ^ 2 / d) * v0 - (x0 * x1 / d) * v1 + x0 * v2;
    let w1 := -(x0 * x1 / d) * v0 + (1 - x1 ^ 2 / d) * v1 + x1 * v2;
    let w2 := -x0 * v0 - x1 * v1 + x2 * v2;
    -(x0 * x1 / d) * w0 + (1 - x1 ^ 2 / d) * w1 - x1 * w2 = v1 := by
  dsimp only; field_simp
  linear_combination (x0 * x1 * v0 + x1 ^ 2 * v1 - (1 + x2) * x1 * v2) * hsq

private lemma rodrigues_left_inv_2 {x0 x1 x2 v0 v1 v2 : ℝ}
    (hsq : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hd : 1 + x2 ≠ 0) :
    let d := 1 + x2;
    let w0 := (1 - x0 ^ 2 / d) * v0 - (x0 * x1 / d) * v1 + x0 * v2;
    let w1 := -(x0 * x1 / d) * v0 + (1 - x1 ^ 2 / d) * v1 + x1 * v2;
    let w2 := -x0 * v0 - x1 * v1 + x2 * v2;
    x0 * w0 + x1 * w1 + x2 * w2 = v2 := by
  dsimp only; field_simp
  linear_combination (-x0 * v0 - x1 * v1 + (1 + x2) * v2) * hsq

private lemma rodrigues_right_inv_0 {x0 x1 x2 v0 v1 v2 : ℝ}
    (hsq : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hd : 1 + x2 ≠ 0) :
    let d := 1 + x2;
    let w0 := (1 - x0 ^ 2 / d) * v0 - (x0 * x1 / d) * v1 - x0 * v2;
    let w1 := -(x0 * x1 / d) * v0 + (1 - x1 ^ 2 / d) * v1 - x1 * v2;
    let w2 := x0 * v0 + x1 * v1 + x2 * v2;
    (1 - x0 ^ 2 / d) * w0 - (x0 * x1 / d) * w1 + x0 * w2 = v0 := by
  dsimp only; field_simp
  linear_combination (x0 ^ 2 * v0 + x0 * x1 * v1 + (1 + x2) * x0 * v2) * hsq

private lemma rodrigues_right_inv_1 {x0 x1 x2 v0 v1 v2 : ℝ}
    (hsq : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hd : 1 + x2 ≠ 0) :
    let d := 1 + x2;
    let w0 := (1 - x0 ^ 2 / d) * v0 - (x0 * x1 / d) * v1 - x0 * v2;
    let w1 := -(x0 * x1 / d) * v0 + (1 - x1 ^ 2 / d) * v1 - x1 * v2;
    let w2 := x0 * v0 + x1 * v1 + x2 * v2;
    -(x0 * x1 / d) * w0 + (1 - x1 ^ 2 / d) * w1 + x1 * w2 = v1 := by
  dsimp only; field_simp
  linear_combination (x0 * x1 * v0 + x1 ^ 2 * v1 + (1 + x2) * x1 * v2) * hsq

private lemma rodrigues_right_inv_2 {x0 x1 x2 v0 v1 v2 : ℝ}
    (hsq : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hd : 1 + x2 ≠ 0) :
    let d := 1 + x2;
    let w0 := (1 - x0 ^ 2 / d) * v0 - (x0 * x1 / d) * v1 - x0 * v2;
    let w1 := -(x0 * x1 / d) * v0 + (1 - x1 ^ 2 / d) * v1 - x1 * v2;
    let w2 := x0 * v0 + x1 * v1 + x2 * v2;
    -x0 * w0 - x1 * w1 + x2 * w2 = v2 := by
  dsimp only; field_simp
  linear_combination (x0 * v0 + x1 * v1 + (1 + x2) * v2) * hsq

private lemma rodrigues_norm_sq {x0 x1 x2 v0 v1 v2 : ℝ}
    (hsq : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hd : 1 + x2 ≠ 0) :
    let d := 1 + x2;
    ((1 - x0 ^ 2 / d) * v0 - (x0 * x1 / d) * v1 + x0 * v2) ^ 2 +
      (-(x0 * x1 / d) * v0 + (1 - x1 ^ 2 / d) * v1 + x1 * v2) ^ 2 +
      (-x0 * v0 - x1 * v1 + x2 * v2) ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := by
  dsimp only; field_simp
  linear_combination (x0 * v0 + x1 * v1 - (1 + x2) * v2) ^ 2 * hsq

/-- Explicit Rodrigues/stereographic $\mathrm{SO}(3)$ frame on $U_+ = S^2 \setminus \{S\}$
carrying $e_3 = (0, 0, 1)$ to $x \in U_+$ and reducing to the identity at `northPt`. -/
def rodriguesPlus (x : UPlus) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let x0 := (x.1.down : EuclideanSpace ℝ (Fin 3)) 0
  let x1 := (x.1.down : EuclideanSpace ℝ (Fin 3)) 1
  let x2 := (x.1.down : EuclideanSpace ℝ (Fin 3)) 2
  let d := 1 + x2
  have hd : d ≠ 0 := one_add_z_ne_zero x
  have hsq : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1 := sphere_sq_sum x.1
  let fwd : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun v := !₂[
        (1 - x0 ^ 2 / d) * v 0 - (x0 * x1 / d) * v 1 + x0 * v 2,
        -(x0 * x1 / d) * v 0 + (1 - x1 ^ 2 / d) * v 1 + x1 * v 2,
        -x0 * v 0 - x1 * v 1 + x2 * v 2]
      map_add' v w := by ext i; fin_cases i <;> simp <;> ring
      map_smul' r v := by ext i; fin_cases i <;> simp <;> ring }
  let inv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun v := !₂[
        (1 - x0 ^ 2 / d) * v 0 - (x0 * x1 / d) * v 1 - x0 * v 2,
        -(x0 * x1 / d) * v 0 + (1 - x1 ^ 2 / d) * v 1 - x1 * v 2,
        x0 * v 0 + x1 * v 1 + x2 * v 2]
      map_add' v w := by ext i; fin_cases i <;> simp <;> ring
      map_smul' r v := by ext i; fin_cases i <;> simp <;> ring }
  { toLinearEquiv :=
      { toFun := fwd, invFun := inv, map_add' := fwd.map_add, map_smul' := fwd.map_smul
        left_inv v := by
          ext i; fin_cases i
          · exact rodrigues_left_inv_0 hsq hd
          · exact rodrigues_left_inv_1 hsq hd
          · exact rodrigues_left_inv_2 hsq hd
        right_inv v := by
          ext i; fin_cases i
          · exact rodrigues_right_inv_0 hsq hd
          · exact rodrigues_right_inv_1 hsq hd
          · exact rodrigues_right_inv_2 hsq hd }
    norm_map' v := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      exact rodrigues_norm_sq hsq hd }

private lemma rodriguesPlus_apply_zero (x : UPlus) (v : EuclideanSpace ℝ (Fin 3)) :
    rodriguesPlus x v 0 =
      (1 - ((x.1.down : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 /
          (1 + (x.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * v 0 -
        ((x.1.down : EuclideanSpace ℝ (Fin 3)) 0 * (x.1.down : EuclideanSpace ℝ (Fin 3)) 1 /
          (1 + (x.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * v 1 +
        (x.1.down : EuclideanSpace ℝ (Fin 3)) 0 * v 2 := rfl

private lemma rodriguesPlus_apply_one (x : UPlus) (v : EuclideanSpace ℝ (Fin 3)) :
    rodriguesPlus x v 1 =
      -((x.1.down : EuclideanSpace ℝ (Fin 3)) 0 * (x.1.down : EuclideanSpace ℝ (Fin 3)) 1 /
          (1 + (x.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * v 0 +
        (1 - ((x.1.down : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 /
          (1 + (x.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * v 1 +
        (x.1.down : EuclideanSpace ℝ (Fin 3)) 1 * v 2 := rfl

private lemma rodriguesPlus_apply_two (x : UPlus) (v : EuclideanSpace ℝ (Fin 3)) :
    rodriguesPlus x v 2 =
      -(x.1.down : EuclideanSpace ℝ (Fin 3)) 0 * v 0 -
        (x.1.down : EuclideanSpace ℝ (Fin 3)) 1 * v 1 +
        (x.1.down : EuclideanSpace ℝ (Fin 3)) 2 * v 2 := rfl

private lemma rodriguesPlus_symm_apply_zero (x : UPlus) (v : EuclideanSpace ℝ (Fin 3)) :
    (rodriguesPlus x).symm v 0 =
      (1 - ((x.1.down : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 /
          (1 + (x.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * v 0 -
        ((x.1.down : EuclideanSpace ℝ (Fin 3)) 0 * (x.1.down : EuclideanSpace ℝ (Fin 3)) 1 /
          (1 + (x.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * v 1 -
        (x.1.down : EuclideanSpace ℝ (Fin 3)) 0 * v 2 := rfl

private lemma rodriguesPlus_symm_apply_one (x : UPlus) (v : EuclideanSpace ℝ (Fin 3)) :
    (rodriguesPlus x).symm v 1 =
      -((x.1.down : EuclideanSpace ℝ (Fin 3)) 0 * (x.1.down : EuclideanSpace ℝ (Fin 3)) 1 /
          (1 + (x.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * v 0 +
        (1 - ((x.1.down : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 /
          (1 + (x.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * v 1 -
        (x.1.down : EuclideanSpace ℝ (Fin 3)) 1 * v 2 := rfl

private lemma rodriguesPlus_symm_apply_two (x : UPlus) (v : EuclideanSpace ℝ (Fin 3)) :
    (rodriguesPlus x).symm v 2 =
      (x.1.down : EuclideanSpace ℝ (Fin 3)) 0 * v 0 +
        (x.1.down : EuclideanSpace ℝ (Fin 3)) 1 * v 1 +
        (x.1.down : EuclideanSpace ℝ (Fin 3)) 2 * v 2 := rfl

/-- `rodriguesPlus x` maps $e_3 = (0, 0, 1)$ to $x$. -/
lemma rodriguesPlus_e3 (x : UPlus) :
    rodriguesPlus x (EuclideanSpace.single 2 1) = x.1.down := by
  ext i; fin_cases i <;> simp [rodriguesPlus]

/-- At the north pole, `rodriguesPlus` is the identity isometry. -/
lemma rodriguesPlus_northPt :
    rodriguesPlus ⟨northPt, northPt_mem_uPlus⟩ = LinearIsometryEquiv.refl ℝ _ := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_; ext i; fin_cases i <;> simp [rodriguesPlus, northPt]

/-- $180^\circ$ rotation around the $e_1$-axis in $\mathbb{R}^3$. -/
def rotXPi : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[v 0, -v 1, -v 2]
  invFun v := !₂[v 0, -v 1, -v 2]
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]

private def rotXPiSphere (x : UMinus) : UPlus :=
  ⟨⟨⟨rotXPi x.1.down, by simp⟩⟩, fun h ↦ by
    apply x.2; refine ULift.ext (Subtype.ext (PiLp.ext fun i ↦ ?_))
    have hi := congrArg (fun p : TopCat.sphere.{0} 2 ↦
      (p.down : EuclideanSpace ℝ (Fin 3)) i) h
    fin_cases i <;> simpa [rotXPi, southPt, northPt] using hi⟩

/-- Explicit $\mathrm{SO}(3)$ frame on $U_- = S^2 \setminus \{N\}$ sending $e_3$ to $x \in U_-$. -/
def rodriguesMinus (x : UMinus) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (rodriguesPlus (rotXPiSphere x)).trans rotXPi

/-- `rodriguesMinus x` maps $e_3 = (0, 0, 1)$ to $x$. -/
lemma rodriguesMinus_e3 (x : UMinus) :
    rodriguesMinus x (EuclideanSpace.single 2 1) = x.1.down := by
  have h1 : rotXPi (rotXPiSphere x).1.down = x.1.down := by
    ext i; fin_cases i <;> simp [rotXPiSphere, rotXPi]
  simpa [rodriguesMinus, rodriguesPlus_e3] using h1

private lemma continuous_uPlus_coord (i : Fin 3) :
    Continuous fun p : UPlus × EuclideanSpace ℝ (Fin 3) ↦
      (p.1.1.down : EuclideanSpace ℝ (Fin 3)) i :=
  (PiLp.continuous_apply _ _ i).comp
    (continuous_subtype_val.comp (continuous_uliftDown.comp
      ((continuous_subtype_val (p := (· ∈ UPlus))).comp continuous_fst)))

private lemma continuous_rodriguesPlus_aux (s : ℝ) :
    Continuous fun p : UPlus × EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 (fun i : Fin 3 ↦ ![
        (1 - ((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 0 -
          ((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 *
            (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 1 +
          s * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 * p.2 2,
        -((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 *
            (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 0 +
          (1 - ((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 1 +
          s * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 * p.2 2,
        -s * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 * p.2 0 -
          s * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 * p.2 1 +
          (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2 * p.2 2] i) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hd : ∀ x : UPlus, 1 + (x.1.down : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := one_add_z_ne_zero
  have hx0 := continuous_uPlus_coord 0
  have hx1 := continuous_uPlus_coord 1
  have hx2 := continuous_uPlus_coord 2
  have hv0 : Continuous fun p : UPlus × EuclideanSpace ℝ (Fin 3) ↦ p.2 0 :=
    (PiLp.continuous_apply _ _ 0).comp continuous_snd
  have hv1 : Continuous fun p : UPlus × EuclideanSpace ℝ (Fin 3) ↦ p.2 1 :=
    (PiLp.continuous_apply _ _ 1).comp continuous_snd
  have hv2 : Continuous fun p : UPlus × EuclideanSpace ℝ (Fin 3) ↦ p.2 2 :=
    (PiLp.continuous_apply _ _ 2).comp continuous_snd
  fin_cases i <;> dsimp <;> fun_prop (disch := exact fun p ↦ hd p.1)

/-- Joint continuity of `(x, v) ↦ rodriguesPlus x v`. -/
lemma continuous_rodriguesPlus :
    Continuous fun p : UPlus × EuclideanSpace ℝ (Fin 3) ↦ rodriguesPlus p.1 p.2 := by
  have heq : (fun p : UPlus × EuclideanSpace ℝ (Fin 3) ↦ rodriguesPlus p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ ![
        (1 - ((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 0 -
          ((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 *
            (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 1 +
          1 * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 * p.2 2,
        -((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 *
            (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 0 +
          (1 - ((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 1 +
          1 * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 * p.2 2,
        -(1 : ℝ) * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 * p.2 0 -
          1 * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 * p.2 1 +
          (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2 * p.2 2] i) := by
    funext p; ext i; fin_cases i <;> simp [rodriguesPlus]
  rw [heq]
  exact continuous_rodriguesPlus_aux 1

/-- Joint continuity of `(x, v) ↦ (rodriguesPlus x).symm v`. -/
lemma continuous_rodriguesPlus_symm :
    Continuous fun p : UPlus × EuclideanSpace ℝ (Fin 3) ↦ (rodriguesPlus p.1).symm p.2 := by
  have heq : (fun p : UPlus × EuclideanSpace ℝ (Fin 3) ↦ (rodriguesPlus p.1).symm p.2) =
      fun p ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ ![
        (1 - ((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 0 -
          ((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 *
            (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 1 +
          (-1 : ℝ) * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 * p.2 2,
        -((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 *
            (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 0 +
          (1 - ((p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 /
            (1 + (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2)) * p.2 1 +
          (-1 : ℝ) * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 * p.2 2,
        -(-1 : ℝ) * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 0 * p.2 0 -
          (-1 : ℝ) * (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 1 * p.2 1 +
          (p.1.1.down : EuclideanSpace ℝ (Fin 3)) 2 * p.2 2] i) := by
    funext p; ext i; fin_cases i
    · change (rodriguesPlus p.1).symm p.2 0 = _; rw [rodriguesPlus_symm_apply_zero]; simp; ring
    · change (rodriguesPlus p.1).symm p.2 1 = _; rw [rodriguesPlus_symm_apply_one]; simp; ring
    · change (rodriguesPlus p.1).symm p.2 2 = _; rw [rodriguesPlus_symm_apply_two]; simp
  rw [heq]
  exact continuous_rodriguesPlus_aux (-1)

private lemma continuous_rotXPiSphere : Continuous rotXPiSphere := by
  refine Continuous.subtype_mk (continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)) _
  exact rotXPi.continuous.comp
    (continuous_subtype_val.comp (continuous_uliftDown.comp
      (continuous_subtype_val (p := (· ∈ UMinus)))))

private lemma rodriguesMinus_apply (x : UMinus) (v : EuclideanSpace ℝ (Fin 3)) :
    rodriguesMinus x v = rotXPi (rodriguesPlus (rotXPiSphere x) v) := rfl

private lemma rodriguesMinus_symm_apply (x : UMinus) (v : EuclideanSpace ℝ (Fin 3)) :
    (rodriguesMinus x).symm v = (rodriguesPlus (rotXPiSphere x)).symm (rotXPi.symm v) := rfl

/-- Joint continuity of `(x, v) ↦ rodriguesMinus x v`. -/
lemma continuous_rodriguesMinus :
    Continuous fun p : UMinus × EuclideanSpace ℝ (Fin 3) ↦ rodriguesMinus p.1 p.2 := by
  simp_rw [rodriguesMinus_apply]
  have h0 : Continuous fun p : UMinus × EuclideanSpace ℝ (Fin 3) ↦ (rotXPiSphere p.1, p.2) :=
    (continuous_rotXPiSphere.comp continuous_fst).prodMk continuous_snd
  have h1 := Continuous.comp
    (g := fun p : UPlus × EuclideanSpace ℝ (Fin 3) ↦ rodriguesPlus p.1 p.2)
    (f := fun p : UMinus × EuclideanSpace ℝ (Fin 3) ↦ (rotXPiSphere p.1, p.2))
    continuous_rodriguesPlus h0
  exact Continuous.comp (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ rotXPi v) rotXPi.continuous h1

/-- Joint continuity of `(x, v) ↦ (rodriguesMinus x).symm v`. -/
lemma continuous_rodriguesMinus_symm :
    Continuous fun p : UMinus × EuclideanSpace ℝ (Fin 3) ↦ (rodriguesMinus p.1).symm p.2 := by
  simp_rw [rodriguesMinus_symm_apply]
  have h0 : Continuous fun p : UMinus × EuclideanSpace ℝ (Fin 3) ↦
      (rotXPiSphere p.1, rotXPi.symm p.2) :=
    (continuous_rotXPiSphere.comp continuous_fst).prodMk
      (rotXPi.symm.continuous.comp continuous_snd)
  exact Continuous.comp
    (g := fun p : UPlus × EuclideanSpace ℝ (Fin 3) ↦ (rodriguesPlus p.1).symm p.2)
    (f := fun p : UMinus × EuclideanSpace ℝ (Fin 3) ↦ (rotXPiSphere p.1, rotXPi.symm p.2))
    continuous_rodriguesPlus_symm h0

/-- Planar rotation around the $e_3$-axis by a unit complex scalar `z : Circle`. -/
def rotZ (z : Circle) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[(z : ℂ).re * v 0 - (z : ℂ).im * v 1,
    (z : ℂ).im * v 0 + (z : ℂ).re * v 1, v 2]
  invFun v := !₂[(z : ℂ).re * v 0 + (z : ℂ).im * v 1,
    -(z : ℂ).im * v 0 + (z : ℂ).re * v 1, v 2]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
    ext i; fin_cases i
    · simp; linear_combination v 0 * hz
    · simp; linear_combination v 1 * hz
    · simp
  right_inv v := by
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
    ext i; fin_cases i
    · simp; linear_combination v 0 * hz
    · simp; linear_combination v 1 * hz
    · simp
  norm_map' v := by
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    dsimp; linear_combination (v 0 ^ 2 + v 1 ^ 2) * hz

@[simp]
lemma rotZ_one : rotZ (1 : Circle) = LinearIsometryEquiv.refl ℝ _ := by
  ext v i; fin_cases i <;> simp [rotZ]

@[simp]
lemma rotZ_e3 (z : Circle) : rotZ z (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [rotZ, EuclideanSpace.single]

/-- Joint continuity of `(z, v) ↦ rotZ z v`. -/
lemma continuous_rotZ :
    Continuous fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦ rotZ p.1 p.2 := by
  change Continuous fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦
    WithLp.toLp 2 (fun i : Fin 3 ↦ rotZ p.1 p.2 i)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hre : Continuous fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦ (p.1 : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
  have him : Continuous fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦ (p.1 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  have hv0 : Continuous fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦ p.2 0 :=
    (PiLp.continuous_apply _ _ 0).comp continuous_snd
  have hv1 : Continuous fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦ p.2 1 :=
    (PiLp.continuous_apply _ _ 1).comp continuous_snd
  have hv2 : Continuous fun p : Circle × EuclideanSpace ℝ (Fin 3) ↦ p.2 2 :=
    (PiLp.continuous_apply _ _ 2).comp continuous_snd
  fin_cases i <;> dsimp [rotZ] <;> fun_prop

/-- Sphere homeomorphism of `TopCat.sphere.{0} 2` induced by a linear isometry of `ℝ³`. -/
def linearIsometryEquivToSphere (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    TopCat.sphere.{0} 2 ≃ₜ TopCat.sphere.{0} 2 where
  toFun p := ⟨⟨T p.down, by simp⟩⟩
  invFun p := ⟨⟨T.symm p.down, by simp⟩⟩
  left_inv p := ULift.ext (Subtype.ext (T.symm_apply_apply p.down))
  right_inv p := ULift.ext (Subtype.ext (T.apply_symm_apply p.down))
  continuous_toFun := continuous_uliftUp.comp
    ((T.continuous.comp (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _)
  continuous_invFun := continuous_uliftUp.comp
    ((T.symm.continuous.comp (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _)

/-- Sphere action of `rodriguesPlus x` on `TopCat.sphere.{0} 2`. -/
def rodriguesPlusSphere (x : UPlus) : TopCat.sphere.{0} 2 ≃ₜ TopCat.sphere.{0} 2 :=
  linearIsometryEquivToSphere (rodriguesPlus x)

/-- Sphere action of `rodriguesMinus x` on `TopCat.sphere.{0} 2`. -/
def rodriguesMinusSphere (x : UMinus) : TopCat.sphere.{0} 2 ≃ₜ TopCat.sphere.{0} 2 :=
  linearIsometryEquivToSphere (rodriguesMinus x)

/-- Sphere action of `rotZ z` on `TopCat.sphere.{0} 2`. -/
def rotZSphere (z : Circle) : TopCat.sphere.{0} 2 ≃ₜ TopCat.sphere.{0} 2 :=
  linearIsometryEquivToSphere (rotZ z)

@[simp]
lemma rodriguesPlusSphere_northPt (x : UPlus) : rodriguesPlusSphere x northPt = x.1 :=
  ULift.ext (Subtype.ext (rodriguesPlus_e3 x))

@[simp]
lemma rodriguesPlusSphere_symm_self (x : UPlus) :
    (rodriguesPlusSphere x).symm x.1 = northPt := by
  rw [Homeomorph.symm_apply_eq, rodriguesPlusSphere_northPt]

@[simp]
lemma rodriguesPlusSphere_at_northPt :
    rodriguesPlusSphere ⟨northPt, northPt_mem_uPlus⟩ = Homeomorph.refl _ := by
  ext p : 1
  exact ULift.ext (Subtype.ext (by
    change rodriguesPlus ⟨northPt, northPt_mem_uPlus⟩ p.down = p.down
    simp [rodriguesPlus_northPt]))

@[simp]
lemma rodriguesMinusSphere_northPt (x : UMinus) : rodriguesMinusSphere x northPt = x.1 :=
  ULift.ext (Subtype.ext (rodriguesMinus_e3 x))

@[simp]
lemma rodriguesMinusSphere_symm_self (x : UMinus) :
    (rodriguesMinusSphere x).symm x.1 = northPt := by
  rw [Homeomorph.symm_apply_eq, rodriguesMinusSphere_northPt]

@[simp]
lemma rotZSphere_one : rotZSphere (1 : Circle) = Homeomorph.refl _ := by
  ext p : 1
  exact ULift.ext (Subtype.ext (by
    change rotZ (1 : Circle) p.down = p.down
    simp))

@[simp]
lemma rotZSphere_northPt (z : Circle) : rotZSphere z northPt = northPt :=
  ULift.ext (Subtype.ext (rotZ_e3 z))

private lemma continuous_linearIsometryEquivToSphere {α : Type*} [TopologicalSpace α]
    (T : α → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (hT : Continuous fun p : α × EuclideanSpace ℝ (Fin 3) ↦ T p.1 p.2) :
    Continuous fun q : α × TopCat.sphere.{0} 2 ↦ linearIsometryEquivToSphere (T q.1) q.2 := by
  change Continuous fun q : α × TopCat.sphere.{0} 2 ↦
    (⟨⟨T q.1 q.2.down, by simp⟩⟩ : TopCat.sphere.{0} 2)
  refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
  exact hT.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)))

private lemma continuous_linearIsometryEquivToSphere_symm {α : Type*} [TopologicalSpace α]
    (T : α → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (hT : Continuous fun p : α × EuclideanSpace ℝ (Fin 3) ↦ (T p.1).symm p.2) :
    Continuous fun q : α × TopCat.sphere.{0} 2 ↦
      (linearIsometryEquivToSphere (T q.1)).symm q.2 := by
  change Continuous fun q : α × TopCat.sphere.{0} 2 ↦
    (⟨⟨(T q.1).symm q.2.down, by simp⟩⟩ : TopCat.sphere.{0} 2)
  refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
  exact hT.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)))

/-- Joint continuity of `(x, p) ↦ rodriguesPlusSphere x p`. -/
lemma continuous_rodriguesPlusSphere :
    Continuous fun q : UPlus × TopCat.sphere.{0} 2 ↦ rodriguesPlusSphere q.1 q.2 :=
  continuous_linearIsometryEquivToSphere rodriguesPlus continuous_rodriguesPlus

/-- Joint continuity of `(x, p) ↦ (rodriguesPlusSphere x).symm p`. -/
lemma continuous_rodriguesPlusSphere_symm :
    Continuous fun q : UPlus × TopCat.sphere.{0} 2 ↦ (rodriguesPlusSphere q.1).symm q.2 :=
  continuous_linearIsometryEquivToSphere_symm rodriguesPlus continuous_rodriguesPlus_symm

/-- Joint continuity of `(x, p) ↦ rodriguesMinusSphere x p`. -/
lemma continuous_rodriguesMinusSphere :
    Continuous fun q : UMinus × TopCat.sphere.{0} 2 ↦ rodriguesMinusSphere q.1 q.2 :=
  continuous_linearIsometryEquivToSphere rodriguesMinus continuous_rodriguesMinus

/-- Joint continuity of `(x, p) ↦ (rodriguesMinusSphere x).symm p`. -/
lemma continuous_rodriguesMinusSphere_symm :
    Continuous fun q : UMinus × TopCat.sphere.{0} 2 ↦ (rodriguesMinusSphere q.1).symm q.2 :=
  continuous_linearIsometryEquivToSphere_symm rodriguesMinus continuous_rodriguesMinus_symm

/-- Joint continuity of `(z, p) ↦ rotZSphere z p`. -/
lemma continuous_rotZSphere :
    Continuous fun q : Circle × TopCat.sphere.{0} 2 ↦ rotZSphere q.1 q.2 :=
  continuous_linearIsometryEquivToSphere rotZ continuous_rotZ

/-- Equatorial embedding $S^1 \longrightarrow S^2$, $(z_1, z_2) \mapsto (z_1, z_2, 0)$. -/
def equatorMap : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} 2) where
  toFun z := ⟨⟨!₂[(z.down : EuclideanSpace ℝ (Fin 2)) 0,
      (z.down : EuclideanSpace ℝ (Fin 2)) 1, 0], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq]
    have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp z.down.2)
    rw [one_pow, EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h⟩⟩
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    change Continuous fun z : TopCat.sphere.{0} 1 ↦
      WithLp.toLp 2 (fun i : Fin 3 ↦ ![((z.down : EuclideanSpace ℝ (Fin 2)) 0),
        ((z.down : EuclideanSpace ℝ (Fin 2)) 1), (0 : ℝ)] i)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have h0 : Continuous fun z : TopCat.sphere.{0} 1 ↦ (z.down : EuclideanSpace ℝ (Fin 2)) 0 :=
      (PiLp.continuous_apply _ _ 0).comp (continuous_subtype_val.comp continuous_uliftDown)
    have h1 : Continuous fun z : TopCat.sphere.{0} 1 ↦ (z.down : EuclideanSpace ℝ (Fin 2)) 1 :=
      (PiLp.continuous_apply _ _ 1).comp (continuous_subtype_val.comp continuous_uliftDown)
    fin_cases i <;> dsimp <;> fun_prop

/-- Every equatorial point lies in the overlap `UPlus ∩ UMinus`. -/
lemma equatorMap_mem_inter (z : TopCat.sphere.{0} 1) : equatorMap z ∈ UPlus ∩ UMinus := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congrArg (fun p : TopCat.sphere.{0} 2 ↦ (p.down : EuclideanSpace ℝ (Fin 3)) 2) h
    change (0 : ℝ) = -1 at h2; norm_num at h2
  · have h2 := congrArg (fun p : TopCat.sphere.{0} 2 ↦ (p.down : EuclideanSpace ℝ (Fin 3)) 2) h
    change (0 : ℝ) = 1 at h2; norm_num at h2

/-- The equatorial inclusion $S^1 \longrightarrow U_+ \cap U_-$. -/
def equatorMapToInter : C(TopCat.sphere.{0} 1, ↥(UPlus ∩ UMinus)) :=
  ⟨fun z ↦ ⟨equatorMap z, equatorMap_mem_inter z⟩, equatorMap.continuous.subtype_mk _⟩

/-- Underlying sphere point of `equatorMapToInter`. -/
@[simp]
lemma equatorMapToInter_val (z : TopCat.sphere.{0} 1) :
    (equatorMapToInter z).1 = equatorMap z := by rfl

private def orthoNorthEquiv :
    (ℝ ∙ (northPt.down : EuclideanSpace ℝ (Fin 3)))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[(v : EuclideanSpace ℝ (Fin 3)) 0, (v : EuclideanSpace ℝ (Fin 3)) 1]
  invFun w := ⟨!₂[w 0, w 1, 0], by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [northPt, PiLp.inner_apply]⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv v := by
    have hv2 : (v : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
      simpa [northPt, PiLp.inner_apply] using h
    refine Subtype.ext (PiLp.ext fun i ↦ ?_)
    fin_cases i <;> simp [hv2]
  right_inv w := by ext i; fin_cases i <;> rfl
  norm_map' v := by
    have hv2 : (v : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
      simpa [northPt, PiLp.inner_apply] using h
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖(!₂[(v : EuclideanSpace ℝ (Fin 3)) 0, (v : EuclideanSpace ℝ (Fin 3)) 1] :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖(v : EuclideanSpace ℝ (Fin 3))‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, hv2]

/-- Homotopy equivalence $U_+ \cap U_- \simeqₕ S^1$ whose homotopy inverse is
`equatorMapToInter`. -/
def equatorHomotopyEquivSphereOne :
    ↥(UPlus ∩ UMinus) ≃ₕ TopCat.sphere.{0} 1 := by
  let e1 : ↥(UPlus ∩ UMinus) ≃ₜ
      ({northPt.down}ᶜ ∩ {-northPt.down}ᶜ :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    { toFun x := ⟨x.1.down, ⟨fun h ↦ x.2.2 (ULift.ext h), fun h ↦ x.2.1 (ULift.ext h)⟩⟩
      invFun y := ⟨⟨y.1⟩, ⟨fun h ↦ y.2.2 (congrArg ULift.down h),
        fun h ↦ y.2.1 (congrArg ULift.down h)⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_uliftDown.comp
        (continuous_subtype_val (p := (· ∈ UPlus ∩ UMinus)))).subtype_mk _
      continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
  let e2 : Metric.sphere (0 : (ℝ ∙ (northPt.down : EuclideanSpace ℝ (Fin 3)))ᗮ) 1 ≃ₜ
      TopCat.sphere.{0} 1 :=
    { toFun y := ⟨⟨orthoNorthEquiv y.1, by simp⟩⟩
      invFun z := ⟨orthoNorthEquiv.symm z.down, by simp⟩
      left_inv y := Subtype.ext (orthoNorthEquiv.symm_apply_apply y.1)
      right_inv z := ULift.ext (Subtype.ext (orthoNorthEquiv.apply_symm_apply z.down))
      continuous_toFun := continuous_uliftUp.comp
        ((orthoNorthEquiv.continuous.comp continuous_subtype_val).subtype_mk (fun y ↦ by simp))
      continuous_invFun :=
        (orthoNorthEquiv.symm.continuous.comp
          (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk (fun z ↦ by simp) }
  exact e1.toHomotopyEquiv.trans ((TauCeti.equatorHomotopyEquiv northPt.down).trans
    e2.toHomotopyEquiv)

@[simp]
lemma equatorHomotopyEquivSphereOne_symm :
    equatorHomotopyEquivSphereOne.symm.toFun = equatorMapToInter := by
  ext z : 1
  refine Subtype.ext (ULift.ext (Subtype.ext ?_))
  change (((TauCeti.equatorHomotopyEquiv northPt.down).symm
      ⟨orthoNorthEquiv.symm z.down, by simp⟩ :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) = _
  rw [TauCeti.coe_equatorHomotopyEquiv_symm_apply]
  rfl

/-- Equatorial clutching self-map $z \mapsto -\bar z^2$ of `TopCat.sphere.{0} 1`. -/
def transCircleSelf : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} 1) where
  toFun z := sphereOneHomeomorphCircle.symm
    ⟨-((sphereOneHomeomorphCircle z).down ^ (-2 : ℤ))⟩
  continuous_toFun :=
    sphereOneHomeomorphCircle.symm.continuous.comp
      (continuous_uliftUp.comp (Continuous.neg ((continuous_zpow (-2 : ℤ)).comp
        (continuous_uliftDown.comp sphereOneHomeomorphCircle.continuous))))

@[simp]
lemma transCircleSelf_apply (z : TopCat.sphere.{0} 1) :
    sphereOneHomeomorphCircle (transCircleSelf z) =
      ⟨-((sphereOneHomeomorphCircle z).down ^ (-2 : ℤ))⟩ :=
  sphereOneHomeomorphCircle.apply_symm_apply _

/-- Along the equator, the transition between `rodriguesPlus` and `rodriguesMinus` is the
$e_3$-axis rotation `rotZ (-ζ⁻²)`. -/
lemma transCircle_eq_rotZ (z : TopCat.sphere.{0} 1) (v : EuclideanSpace ℝ (Fin 3)) :
    (rodriguesMinus ⟨equatorMap z, (equatorMap_mem_inter z).2⟩).symm
        (rodriguesPlus ⟨equatorMap z, (equatorMap_mem_inter z).1⟩ v) =
      rotZ (-((sphereOneHomeomorphCircle z).down ^ (-2 : ℤ))) v := by
  let c : ℝ := (z.down : EuclideanSpace ℝ (Fin 2)) 0
  let s : ℝ := (z.down : EuclideanSpace ℝ (Fin 2)) 1
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp z.down.2)
    rw [one_pow, EuclideanSpace.norm_sq_eq] at h
    simpa [c, s, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  let ζ := (sphereOneHomeomorphCircle z).down
  have h2 : Complex.orthonormalBasisOneI.repr.symm (z.down : EuclideanSpace ℝ (Fin 2)) =
      (c : ℂ) + (s : ℂ) * Complex.I := by simp [c, s]
  have hre : (ζ : ℂ).re = c := by
    have h1 := congrArg Complex.re (EuclideanSpace.coe_sphereHomeomorphCircle_apply z.down)
    change (ζ : ℂ).re = _
    rw [show ζ = EuclideanSpace.sphereHomeomorphCircle z.down from
      sphereOneHomeomorphCircle_apply_down z, h1, h2]
    simp
  have him : (ζ : ℂ).im = s := by
    have h1 := congrArg Complex.im (EuclideanSpace.coe_sphereHomeomorphCircle_apply z.down)
    change (ζ : ℂ).im = _
    rw [show ζ = EuclideanSpace.sphereHomeomorphCircle z.down from
      sphereOneHomeomorphCircle_apply_down z, h1, h2]
    simp
  let w : Circle := -(ζ ^ (-2 : ℤ))
  have hre_neg : (w : ℂ).re = s ^ 2 - c ^ 2 := by
    change ((-(ζ ^ (-2 : ℤ)) : Circle) : ℂ).re = _
    rw [Circle.coe_neg, zpow_neg, zpow_two, Circle.coe_inv_eq_conj, Circle.coe_mul,
      Complex.neg_re, Complex.conj_re, Complex.mul_re, hre, him]; ring
  have him_neg : (w : ℂ).im = 2 * c * s := by
    change ((-(ζ ^ (-2 : ℤ)) : Circle) : ℂ).im = _
    rw [Circle.coe_neg, zpow_neg, zpow_two, Circle.coe_inv_eq_conj, Circle.coe_mul,
      Complex.neg_im, Complex.conj_im, Complex.mul_im, hre, him]; ring
  let xP : UPlus := ⟨equatorMap z, (equatorMap_mem_inter z).1⟩
  let xM : UMinus := ⟨equatorMap z, (equatorMap_mem_inter z).2⟩
  have hx0 : (xP.1.down : EuclideanSpace ℝ (Fin 3)) 0 = c := rfl
  have hx1 : (xP.1.down : EuclideanSpace ℝ (Fin 3)) 1 = s := rfl
  have hx2 : (xP.1.down : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
  have hy0 : ((rotXPiSphere xM).1.down : EuclideanSpace ℝ (Fin 3)) 0 = c := rfl
  have hy1 : ((rotXPiSphere xM).1.down : EuclideanSpace ℝ (Fin 3)) 1 = -s := rfl
  have hy2 : ((rotXPiSphere xM).1.down : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
    change -(0 : ℝ) = 0; ring
  have hrx0 : (rotXPi.symm (rodriguesPlus xP v)) 0 = rodriguesPlus xP v 0 := rfl
  have hrx1 : (rotXPi.symm (rodriguesPlus xP v)) 1 = -(rodriguesPlus xP v 1) := rfl
  have hrx2 : (rotXPi.symm (rodriguesPlus xP v)) 2 = -(rodriguesPlus xP v 2) := rfl
  ext i
  fin_cases i
  · change ((rodriguesPlus (rotXPiSphere xM)).symm (rotXPi.symm (rodriguesPlus xP v))) 0 =
      rotZ w v 0
    rw [rodriguesPlus_symm_apply_zero, hrx0, hrx1, hrx2, rodriguesPlus_apply_zero,
      rodriguesPlus_apply_one, rodriguesPlus_apply_two, hx0, hx1, hx2, hy0, hy1, hy2]
    change _ = (w : ℂ).re * v 0 - (w : ℂ).im * v 1; rw [hre_neg, him_neg]
    linear_combination ((c ^ 2 - 1) * v 0 + c * s * v 1 - c * v 2) * hcs
  · change ((rodriguesPlus (rotXPiSphere xM)).symm (rotXPi.symm (rodriguesPlus xP v))) 1 =
      rotZ w v 1
    rw [rodriguesPlus_symm_apply_one, hrx0, hrx1, hrx2, rodriguesPlus_apply_zero,
      rodriguesPlus_apply_one, rodriguesPlus_apply_two, hx0, hx1, hx2, hy0, hy1, hy2]
    change _ = (w : ℂ).im * v 0 + (w : ℂ).re * v 1; rw [hre_neg, him_neg]
    linear_combination (-(c * s) * v 0 + (1 - s ^ 2) * v 1 + s * v 2) * hcs
  · change ((rodriguesPlus (rotXPiSphere xM)).symm (rotXPi.symm (rodriguesPlus xP v))) 2 =
      rotZ w v 2
    rw [rodriguesPlus_symm_apply_two, hrx0, hrx1, hrx2, rodriguesPlus_apply_zero,
      rodriguesPlus_apply_one, rodriguesPlus_apply_two, hx0, hx1, hx2, hy0, hy1, hy2]
    change _ = v 2
    linear_combination (-c * v 0 - s * v 1 + v 2) * hcs

/-- Sphere-level transition between `rodriguesPlusSphere` and `rodriguesMinusSphere` along the
equator factors through `transCircleSelf`. -/
lemma transCircleSphere_eq_rotZSphere (z : TopCat.sphere.{0} 1) (p : TopCat.sphere.{0} 2) :
    (rodriguesMinusSphere ⟨equatorMap z, (equatorMap_mem_inter z).2⟩).symm
        (rodriguesPlusSphere ⟨equatorMap z, (equatorMap_mem_inter z).1⟩ p) =
      rotZSphere (sphereOneHomeomorphCircle (transCircleSelf z)).down p := by
  refine ULift.ext (Subtype.ext ?_)
  have h1 : (sphereOneHomeomorphCircle (transCircleSelf z)).down =
      -((sphereOneHomeomorphCircle z).down ^ (-2 : ℤ)) := by
    simp [transCircleSelf]
  rw [h1]
  exact transCircle_eq_rotZ z p.down

/-- The equatorial clutching self-map `transCircleSelf` has integral mapping degree `-2`. -/
theorem sphereIntDegree_transCircleSelf :
    sphereIntDegree transCircleSelf = -2 := by
  let eC : TopCat.sphere.{0} 1 ≃ₜ AddCircle (1 : ℝ) :=
    sphereOneHomeomorphCircle.trans
      (Homeomorph.ulift.trans (AddCircle.homeomorphCircle one_ne_zero).symm)
  let mulNeg2 : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
    ⟨fun θ ↦ (-2 : ℤ) • θ, continuous_zsmul (-2)⟩
  let f₀ : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} 1) :=
    (eC.symm : C(AddCircle (1 : ℝ), TopCat.sphere.{0} 1)).comp
      (mulNeg2.comp (eC : C(TopCat.sphere.{0} 1, AddCircle (1 : ℝ))))
  have hf₀_apply : ∀ z : TopCat.sphere.{0} 1,
      f₀ z = sphereOneHomeomorphCircle.symm ⟨(sphereOneHomeomorphCircle z).down ^ (-2 : ℤ)⟩ := by
    intro z
    have hθ : AddCircle.homeomorphCircle one_ne_zero
        ((-2 : ℤ) • (AddCircle.homeomorphCircle one_ne_zero).symm
          (sphereOneHomeomorphCircle z).down) =
        (sphereOneHomeomorphCircle z).down ^ (-2 : ℤ) := by
      have hz := Circle.exp_angleDiff_mul (x := (1 : Circle))
        (y := (sphereOneHomeomorphCircle z).down)
      rw [mul_one] at hz
      set α := Circle.angleDiff 1 (sphereOneHomeomorphCircle z).down
      have hsymm : (AddCircle.homeomorphCircle one_ne_zero).symm
          (sphereOneHomeomorphCircle z).down = ((α / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
        rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply,
          AddCircle.toCircle_apply_mk, div_one, mul_div_cancel₀ _ (by positivity), hz]
      rw [hsymm, ← AddCircle.coe_zsmul, zsmul_eq_mul,
        AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
      ext1; rw [Circle.coe_zpow, ← hz, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
      congr 1; have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi_ne]
    apply sphereOneHomeomorphCircle.injective; apply ULift.ext
    change (sphereOneHomeomorphCircle (eC.symm (mulNeg2 (eC z)))).down = _
    dsimp only [eC, mulNeg2, Homeomorph.trans_apply, Homeomorph.symm_trans_apply]
    rw [Homeomorph.apply_symm_apply]
    change AddCircle.homeomorphCircle one_ne_zero
      ((-2 : ℤ) • (AddCircle.homeomorphCircle one_ne_zero).symm
        (sphereOneHomeomorphCircle z).down) = _
    rw [hθ]
    exact congrArg (·.down) (sphereOneHomeomorphCircle.apply_symm_apply _).symm
  have hpi : Circle.exp Real.pi = (-1 : Circle) := by
    ext1; rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]
  have hhom : transCircleSelf.Homotopy f₀ :=
    { toFun p := sphereOneHomeomorphCircle.symm
        ⟨Circle.exp (Real.pi * (1 - (p.1 : ℝ))) * (sphereOneHomeomorphCircle p.2).down ^ (-2 : ℤ)⟩
      continuous_toFun := sphereOneHomeomorphCircle.symm.continuous.comp
        (continuous_uliftUp.comp ((Circle.exp.continuous.comp (continuous_const.mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).mul
          ((continuous_zpow (-2 : ℤ)).comp
            (continuous_uliftDown.comp
              (sphereOneHomeomorphCircle.continuous.comp continuous_snd)))))
      map_zero_left z := by
        simp only [Set.Icc.coe_zero, sub_zero, mul_one, hpi, neg_mul, one_mul]; rfl
      map_one_left z := by
        simp only [Set.Icc.coe_one, sub_self, mul_zero, Circle.exp_zero, one_mul]
        exact (hf₀_apply z).symm }
  rw [sphereIntDegree_eq_of_homotopy hhom]
  have hfund_ne : AddCircle.fundamentalClass (1 : ℝ) ≠ 0 := by
    intro h0
    let wHom := Group.Abelianization.lift
      (AddCircle.windingNumberIso (0 : AddCircle (1 : ℝ))).toMonoidHom
    let ψ : Additive (Group.Abelianization
        (FundamentalGroup (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)))) →+ ℤ :=
      { toFun x := (wHom x.toMul).toAdd, map_zero' := by simp [wHom]
        map_add' x y := by simp [wHom] }
    let heq := TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of (AddCircle (1 : ℝ)))
      (0 : AddCircle (1 : ℝ))
    have hval := congrArg (fun z ↦ ψ (heq.symm z)) h0
    have hloop : heq (Additive.ofMul ((Group.Abelianization.of :
        FundamentalGroup (AddCircle (1 : ℝ)) 0 →* _)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1))))) =
        AddCircle.fundamentalClass (1 : ℝ) := by
      dsimp [heq]
      rw [TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk, AddCircle.fundamentalClass_def]
    rw [← hloop, AddEquiv.symm_apply_apply] at hval; simp only [map_zero] at hval
    have h1 : ψ (Additive.ofMul ((Group.Abelianization.of :
        FundamentalGroup (AddCircle (1 : ℝ)) 0 →* _)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1))))) =
        1 := by
      change (AddCircle.windingNumberIso (0 : AddCircle (1 : ℝ))
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1)))).toAdd = 1
      exact AddCircle.windingNumber_zsmulLoop (p := 1) 0 1
    exact one_ne_zero (h1.symm.trans hval)
  let eIso : TopCat.of (AddCircle (1 : ℝ)) ≅ TopCat.sphere.{0} 1 := TopCat.isoOfHomeo eC.symm
  let H1 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  let fc : H1.obj (TopCat.of (AddCircle (1 : ℝ))) := AddCircle.fundamentalClass 1
  let u : H1.obj (TopCat.sphere.{0} 1) := H1.map eIso.hom fc
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hIso : IsIso (H1.map eIso.hom) := Functor.map_isIso H1 eIso.hom
    have hMono : Mono (H1.map eIso.hom) := inferInstance
    exact hfund_ne ((ModuleCat.mono_iff_injective _).mp hMono (hu0.trans (map_zero _).symm))
  let fHom : TopCat.sphere.{0} 1 ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom f₀
  have hleft : H1.map fHom u = (-2 : ℤ) • u := by
    have hcomp1 : eIso.hom ≫ fHom = TopCat.ofHom mulNeg2 ≫ eIso.hom := by
      ext z; change f₀ (eC.symm z) = eC.symm (mulNeg2 z); simp [f₀]
    have hcomp1' := congrArg (fun φ ↦ H1.map φ fc) hcomp1
    rw [H1.map_comp, H1.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply] at hcomp1'
    have hm : H1.map (TopCat.ofHom mulNeg2) fc = (-2 : ℤ) • fc :=
      AddCircle.singularHomologyMap_zsmul_fundamentalClass (p := (1 : ℝ)) (-2 : ℤ)
    rw [hm] at hcomp1'
    exact hcomp1'.trans (map_zsmul (H1.map eIso.hom).hom (-2) fc)
  have hright : H1.map fHom u = sphereIntDegree f₀ • u := by
    have hs := TauCeti.singularHomologyFunctor_map_topCatSphere_eq_sphereDegree_smul
      0 (ModuleCat.of ℤ ℤ) f₀
    have hsu := ConcreteCategory.congr_hom hs u
    simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
      LinearMap.id_apply] at hsu
    rw [sphereIntDegree_def]
    exact hsu.trans (Int.cast_smul_eq_zsmul ℤ (sphereDegree ℤ f₀) u)
  have hisoZ : H1.obj (TopCat.sphere.{0} 1) ≃ₗ[ℤ] ℤ :=
    (((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 0).app
      (TopCat.sphere.{0} 1)).symm ≪≫
      TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) 1).toLinearEquiv.trans
      (LinearEquiv.refl ℤ ℤ)
  have heq : (sphereIntDegree f₀ - (-2 : ℤ)) • u = 0 := by
    rw [sub_zsmul, ← hright, hleft]; simp
  have hmul : (sphereIntDegree f₀ - (-2 : ℤ)) * hisoZ u = 0 := by
    simpa [smul_eq_mul] using (map_zsmul hisoZ (sphereIntDegree f₀ - (-2 : ℤ)) u).symm.trans
      (congrArg hisoZ heq)
  rcases mul_eq_zero.mp hmul with hdeg | huZ
  · exact sub_eq_zero.mp hdeg
  · exact absurd (hisoZ.injective (huZ.trans (map_zero hisoZ).symm)) hu_ne

/-- The equatorial clutching self-map `transCircleSelf` has mod-`2` mapping degree `0`. -/
theorem sphereDegree_zmod2_transCircleSelf :
    sphereDegree (ZMod 2) transCircleSelf = 0 := by
  rw [← TauCeti.map_sphereDegree (Int.castRingHom (ZMod 2)) transCircleSelf]
  have h : sphereDegree ℤ transCircleSelf = -2 := by
    rw [← sphereIntDegree_def]; exact sphereIntDegree_transCircleSelf
  rw [h]; decide

end FreeLoopSphere

end TauCeti
