/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Tactic.Ring

/-!
# Proper Holomorphic Ball Maps: Unitary Actions, Rationality, and Admissible Groups

This module sets up the foundational algebraic and analytic objects for proper holomorphic mappings
between complex Euclidean unit balls $\mathbb{B}^n \subseteq \mathbb{C}^n$ and
$\mathbb{B}^N \subseteq \mathbb{C}^N$ (modeled on `EuclideanSpace ℂ (Fin n)`):

1. The canonical `ℂ`-linear isometric action
   `PaperLib.ProperBallMap.unitaryLinearIsometryEquiv` of `Matrix.unitaryGroup (Fin n) ℂ` on
   `EuclideanSpace ℂ (Fin n)` preserving open balls, closed balls, and spheres centered at the
   origin.
2. The unitary invariant subgroup `PaperLib.ProperBallMap.unitaryInvariantSubgroup f` consisting
   of all unitary matrices `U` leaving `f` invariant on `Metric.ball 0 1`, and fixed-point-free
   unitary subgroups `PaperLib.ProperBallMap.IsFixedPointFreeUnitarySubgroup`.
3. Rational ball maps without poles `PaperLib.ProperBallMap.IsRationalBallMapOn f S` and their
   complex differentiability.
4. The three canonical diagonal root-of-unity generators
   (`PaperLib.ProperBallMap.scalarRootUnitary`, `PaperLib.ProperBallMap.twoBlockRootUnitary`,
   `PaperLib.ProperBallMap.threeBlockRootUnitary`) and Lichtblau–D'Angelo admissible rational
   unitary subgroups `PaperLib.ProperBallMap.IsAdmissibleRationalUnitaryGroup`, together with
   their conjugation invariance, cyclicity, finiteness, and fixed-point-freeness.

## Main definitions

* `PaperLib.ProperBallMap.unitaryLinearIsometryEquiv`: isometric linear action of
  `Matrix.unitaryGroup (Fin n) ℂ` on `EuclideanSpace ℂ (Fin n)`.
* `PaperLib.ProperBallMap.unitaryInvariantSubgroup`: subgroup of `Matrix.unitaryGroup (Fin n) ℂ`
  preserving a map `f` on `Metric.ball 0 1`.
* `PaperLib.ProperBallMap.IsFixedPointFreeUnitarySubgroup`: predicate that no non-identity group
  element fixes a nonzero vector in `EuclideanSpace ℂ (Fin n)`.
* `PaperLib.ProperBallMap.IsRationalBallMapOn`: predicate that `f` is given on `S` by
  multivariate polynomial quotients `P j / Q` with `Q` nonvanishing on `S`.
* `PaperLib.ProperBallMap.scalarRootUnitary`, `PaperLib.ProperBallMap.twoBlockRootUnitary`,
  `PaperLib.ProperBallMap.threeBlockRootUnitary`: canonical diagonal root-of-unity generators in
  `Matrix.unitaryGroup (Fin n) ℂ`.
* `PaperLib.ProperBallMap.IsAdmissibleRationalUnitaryGroup`: predicate that a unitary subgroup is
  unitarily conjugate to one of the three Lichtblau–D'Angelo cyclic root-of-unity families.

## Main results

* `PaperLib.ProperBallMap.IsAdmissibleRationalUnitaryGroup.conj`,
  `PaperLib.ProperBallMap.IsAdmissibleRationalUnitaryGroup.isCyclic`,
  `PaperLib.ProperBallMap.IsAdmissibleRationalUnitaryGroup.finite`,
  `PaperLib.ProperBallMap.IsAdmissibleRationalUnitaryGroup.isFixedPointFree`,
  `PaperLib.ProperBallMap.natCard_zpowers_scalarRootUnitary`,
  `PaperLib.ProperBallMap.natCard_zpowers_twoBlockRootUnitary`,
  `PaperLib.ProperBallMap.natCard_zpowers_threeBlockRootUnitary`: structural and exact-order
  properties of admissible rational unitary subgroups.
-/

public section

open Metric Set
open scoped Matrix

namespace PaperLib.ProperBallMap

/-! ### 1. Standard unitary action on `EuclideanSpace ℂ (Fin n)` -/

section UnitaryAction

/-- Unitary matrix-vector multiplication preserves the Euclidean `L²` norm on
`EuclideanSpace ℂ (Fin n)`. -/
theorem norm_toLp_mulVec_unitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ‖WithLp.toLp 2 (U.1 *ᵥ z.ofLp)‖ = ‖z‖ := by
  have hU : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hdot :
      dotProduct (U.1 *ᵥ z.ofLp) (star (U.1 *ᵥ z.ofLp)) = dotProduct z.ofLp (star z.ofLp) := by
    rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, hU, Matrix.vecMul_one, dotProduct_comm]
  have hinner :
      inner ℂ (WithLp.toLp 2 (U.1 *ᵥ z.ofLp)) (WithLp.toLp 2 (U.1 *ᵥ z.ofLp)) = inner ℂ z z := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    exact hdot
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) z, hinner]

/-- The standard `ℂ`-linear isometric equivalence of `EuclideanSpace ℂ (Fin n)` induced by a
unitary matrix `U : Matrix.unitaryGroup (Fin n) ℂ`, acting by `(U z).ofLp = U.1 *ᵥ z.ofLp`. -/
noncomputable def unitaryLinearIsometryEquiv {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun z := WithLp.toLp 2 (U.1 *ᵥ z.ofLp)
  invFun z := WithLp.toLp 2 ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 *ᵥ z.ofLp)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]
  left_inv z := by
    have hinv : (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * U.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel U)
    ext i
    change ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 *ᵥ (U.1 *ᵥ z.ofLp)) i = z i
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  right_inv z := by
    have hinv : U.1 * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel U)
    ext i
    change (U.1 *ᵥ ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 *ᵥ z.ofLp)) i = z i
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  norm_map' z := norm_toLp_mulVec_unitary U z

@[simp]
theorem unitaryLinearIsometryEquiv_ofLp {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    (unitaryLinearIsometryEquiv U z).ofLp = U.1 *ᵥ z.ofLp := by
  rfl

theorem unitaryLinearIsometryEquiv_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    unitaryLinearIsometryEquiv U z i = (U.1 *ᵥ z.ofLp) i := by
  rfl

@[simp]
theorem unitaryLinearIsometryEquiv_one {n : ℕ} :
    unitaryLinearIsometryEquiv (1 : Matrix.unitaryGroup (Fin n) ℂ) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin n)) := by
  ext z i
  simp [unitaryLinearIsometryEquiv_apply]

theorem unitaryLinearIsometryEquiv_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryLinearIsometryEquiv (U * V) =
      (unitaryLinearIsometryEquiv V).trans (unitaryLinearIsometryEquiv U) := by
  ext z i
  simp [unitaryLinearIsometryEquiv_apply, Matrix.mulVec_mulVec]

@[simp]
theorem unitaryLinearIsometryEquiv_mul_apply {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    unitaryLinearIsometryEquiv (U * V) z =
      unitaryLinearIsometryEquiv U (unitaryLinearIsometryEquiv V z) := by
  rw [unitaryLinearIsometryEquiv_mul, LinearIsometryEquiv.trans_apply]

@[simp]
theorem unitaryLinearIsometryEquiv_inv {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryLinearIsometryEquiv U⁻¹ = (unitaryLinearIsometryEquiv U).symm := by
  ext z i
  rfl

/-- Two unitary matrices inducing the same action on `EuclideanSpace ℂ (Fin n)` are equal. -/
theorem unitaryLinearIsometryEquiv_injective {n : ℕ} :
    Function.Injective (unitaryLinearIsometryEquiv (n := n)) := by
  intro U V hUV
  ext i j
  have h := congrArg (fun w : EuclideanSpace ℂ (Fin n) ↦ w i)
    (LinearIsometryEquiv.congr_fun hUV (EuclideanSpace.single j (1 : ℂ)))
  simpa [unitaryLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct, PiLp.single_apply] using h

theorem unitaryLinearIsometryEquiv_mem_ball {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (r : ℝ) :
    unitaryLinearIsometryEquiv U z ∈ Metric.ball 0 r ↔ z ∈ Metric.ball 0 r := by
  simp

theorem unitaryLinearIsometryEquiv_mem_closedBall {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (r : ℝ) :
    unitaryLinearIsometryEquiv U z ∈ Metric.closedBall 0 r ↔ z ∈ Metric.closedBall 0 r := by
  simp

theorem unitaryLinearIsometryEquiv_mem_sphere {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (r : ℝ) :
    unitaryLinearIsometryEquiv U z ∈ Metric.sphere 0 r ↔ z ∈ Metric.sphere 0 r := by
  simp

/-- Every unitary matrix maps the open unit ball `Metric.ball 0 1` into itself. -/
@[simp]
theorem mapsTo_unitaryLinearIsometryEquiv_ball {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Set.MapsTo (unitaryLinearIsometryEquiv U) (Metric.ball 0 1) (Metric.ball 0 1) :=
  fun _ hz ↦ (unitaryLinearIsometryEquiv_mem_ball U _ 1).2 hz

/-- Every unitary matrix maps the closed unit ball `Metric.closedBall 0 1` into itself. -/
@[simp]
theorem mapsTo_unitaryLinearIsometryEquiv_closedBall {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Set.MapsTo (unitaryLinearIsometryEquiv U) (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
  fun _ hz ↦ (unitaryLinearIsometryEquiv_mem_closedBall U _ 1).2 hz

/-- Every unitary matrix maps the unit sphere `Metric.sphere 0 1` into itself. -/
@[simp]
theorem mapsTo_unitaryLinearIsometryEquiv_sphere {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Set.MapsTo (unitaryLinearIsometryEquiv U) (Metric.sphere 0 1) (Metric.sphere 0 1) :=
  fun _ hz ↦ (unitaryLinearIsometryEquiv_mem_sphere U _ 1).2 hz

end UnitaryAction

/-! ### 2. Unitary invariant subgroups, fixed-point-free subgroups, and rational ball maps -/

section InvariantAndRational

/-- The subgroup of `Matrix.unitaryGroup (Fin n) ℂ` consisting of all unitary matrices `U` leaving
`f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)` invariant on the open unit ball
`Metric.ball 0 1`. -/
def unitaryInvariantSubgroup {n N : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)) :
    Subgroup (Matrix.unitaryGroup (Fin n) ℂ) where
  carrier := {U | ∀ z ∈ Metric.ball 0 1, f (unitaryLinearIsometryEquiv U z) = f z}
  one_mem' z _ := by simp
  mul_mem' {U V} hU hV z hz := by
    rw [unitaryLinearIsometryEquiv_mul_apply, hU _ (mapsTo_unitaryLinearIsometryEquiv_ball V hz),
      hV z hz]
  inv_mem' {U} hU z hz := by
    have h := hU (unitaryLinearIsometryEquiv U⁻¹ z) (mapsTo_unitaryLinearIsometryEquiv_ball U⁻¹ hz)
    rw [← unitaryLinearIsometryEquiv_mul_apply, mul_inv_cancel, unitaryLinearIsometryEquiv_one] at h
    exact h.symm

theorem unitaryInvariantSubgroup_def {n N : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)) :
    (unitaryInvariantSubgroup f : Set (Matrix.unitaryGroup (Fin n) ℂ)) =
      {U | ∀ z ∈ Metric.ball 0 1, f (unitaryLinearIsometryEquiv U z) = f z} := by
  rfl

theorem mem_unitaryInvariantSubgroup_iff {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    {U : Matrix.unitaryGroup (Fin n) ℂ} :
    U ∈ unitaryInvariantSubgroup f ↔
      ∀ z ∈ Metric.ball 0 1, f (unitaryLinearIsometryEquiv U z) = f z :=
  Iff.rfl

/-- Precomposing a map `f` with a unitary transformation `Q` conjugates `unitaryInvariantSubgroup f`
by `Q⁻¹`. -/
theorem unitaryInvariantSubgroup_comp_unitary {n N : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N))
    (Q : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryInvariantSubgroup (fun z ↦ f (unitaryLinearIsometryEquiv Q z)) =
      (unitaryInvariantSubgroup f).map (MulAut.conj Q⁻¹).toMonoidHom := by
  ext U
  rw [mem_unitaryInvariantSubgroup_iff, Subgroup.mem_map]
  constructor
  · intro h
    refine ⟨Q * U * Q⁻¹, fun w hw ↦ ?_, ?_⟩
    · simpa [unitaryLinearIsometryEquiv_mul_apply] using
        h (unitaryLinearIsometryEquiv Q⁻¹ w) (mapsTo_unitaryLinearIsometryEquiv_ball Q⁻¹ hw)
    · change Q⁻¹ * (Q * U * Q⁻¹) * (Q⁻¹)⁻¹ = U
      group
  · rintro ⟨V, hV, rfl⟩ z hz
    change f (unitaryLinearIsometryEquiv Q (unitaryLinearIsometryEquiv (Q⁻¹ * V * (Q⁻¹)⁻¹) z)) =
      f (unitaryLinearIsometryEquiv Q z)
    have hmul : Q * (Q⁻¹ * V * (Q⁻¹)⁻¹) = V * Q := by group
    rw [← unitaryLinearIsometryEquiv_mul_apply, hmul, unitaryLinearIsometryEquiv_mul_apply]
    exact hV (unitaryLinearIsometryEquiv Q z) (mapsTo_unitaryLinearIsometryEquiv_ball Q hz)

/-- A subgroup `G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ` is fixed-point-free if no non-identity element
of `G₀` fixes any nonzero vector in `EuclideanSpace ℂ (Fin n)`. -/
@[expose] def IsFixedPointFreeUnitarySubgroup {n : ℕ}
    (G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) : Prop :=
  ∀ U ∈ G₀, U ≠ 1 → ∀ v : EuclideanSpace ℂ (Fin n), v ≠ 0 → unitaryLinearIsometryEquiv U v ≠ v

theorem isFixedPointFreeUnitarySubgroup_def {n : ℕ}
    (G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
    IsFixedPointFreeUnitarySubgroup G₀ ↔
      ∀ U ∈ G₀, U ≠ 1 → ∀ v : EuclideanSpace ℂ (Fin n), v ≠ 0 →
        unitaryLinearIsometryEquiv U v ≠ v :=
  Iff.rfl

/-- A unitary subgroup is fixed-point-free if and only if no non-identity element fixes a point on
the unit sphere `Metric.sphere 0 1`. -/
theorem isFixedPointFreeUnitarySubgroup_iff_sphere {n : ℕ}
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} :
    IsFixedPointFreeUnitarySubgroup G₀ ↔
      ∀ U ∈ G₀, U ≠ 1 → ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        unitaryLinearIsometryEquiv U ζ ≠ ζ := by
  constructor
  · intro h U hU hU1 ζ hζ
    refine h U hU hU1 ζ ?_
    intro h0
    simp [h0] at hζ
  · intro h U hU hU1 v hv heq
    have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let ζ : EuclideanSpace ℂ (Fin n) := ((‖v‖ : ℂ)⁻¹) • v
    have hζ : ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, inv_mul_cancel₀ hnorm]
    refine h U hU hU1 ζ hζ ?_
    simp [ζ, map_smul, heq]

/-- Fixed-point-freeness of a unitary subgroup is preserved under conjugation in
`Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem IsFixedPointFreeUnitarySubgroup.map_conj {n : ℕ}
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hG₀ : IsFixedPointFreeUnitarySubgroup G₀) (Q : Matrix.unitaryGroup (Fin n) ℂ) :
    IsFixedPointFreeUnitarySubgroup (G₀.map (MulAut.conj Q).toMonoidHom) := by
  rintro _ ⟨U, hU, rfl⟩ hne v hv heq
  have hU1 : U ≠ 1 := by
    rintro rfl
    exact hne (map_one _)
  have hv' : unitaryLinearIsometryEquiv Q⁻¹ v ≠ 0 := by
    intro h0
    exact hv ((map_eq_zero_iff _ (unitaryLinearIsometryEquiv Q⁻¹).injective).mp h0)
  refine hG₀ U hU hU1 (unitaryLinearIsometryEquiv Q⁻¹ v) hv' ?_
  apply (unitaryLinearIsometryEquiv Q).injective
  simpa [MulAut.conj_apply, unitaryLinearIsometryEquiv_mul_apply] using heq

/-- A map `f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)` is rational without poles on a
subset `S` if there exist multivariate polynomials `P : Fin N → MvPolynomial (Fin n) ℂ` and
`Q : MvPolynomial (Fin n) ℂ` such that `Q` never vanishes on `S` and `f z j = P j (z) / Q(z)` for
all `z ∈ S` and `j : Fin N`. -/
@[expose] def IsRationalBallMapOn {n N : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N))
    (S : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∃ (P : Fin N → MvPolynomial (Fin n) ℂ) (Q : MvPolynomial (Fin n) ℂ),
    (∀ z ∈ S, MvPolynomial.eval (fun i ↦ z i) Q ≠ 0) ∧
    ∀ z ∈ S, ∀ j,
      f z j = MvPolynomial.eval (fun i ↦ z i) (P j) / MvPolynomial.eval (fun i ↦ z i) Q

theorem isRationalBallMapOn_def {n N : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N))
    (S : Set (EuclideanSpace ℂ (Fin n))) :
    IsRationalBallMapOn f S ↔
      ∃ (P : Fin N → MvPolynomial (Fin n) ℂ) (Q : MvPolynomial (Fin n) ℂ),
        (∀ z ∈ S, MvPolynomial.eval (fun i ↦ z i) Q ≠ 0) ∧
        ∀ z ∈ S, ∀ j,
          f z j = MvPolynomial.eval (fun i ↦ z i) (P j) / MvPolynomial.eval (fun i ↦ z i) Q :=
  Iff.rfl

/-- Monotonicity of `IsRationalBallMapOn` with respect to subset inclusion. -/
theorem IsRationalBallMapOn.mono {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    {S T : Set (EuclideanSpace ℂ (Fin n))} (hTS : T ⊆ S) (hf : IsRationalBallMapOn f S) :
    IsRationalBallMapOn f T := by
  rcases hf with ⟨P, Q, hQ, hPQ⟩
  exact ⟨P, Q, fun z hz ↦ hQ z (hTS hz), fun z hz ↦ hPQ z (hTS hz)⟩

/-- Multivariate polynomial evaluation on `EuclideanSpace ℂ (Fin n)` is complex differentiable
everywhere. -/
theorem differentiable_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.eval (fun i ↦ z i) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using differentiable_const c
  | add p q hp hq =>
    simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    have hproj : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).differentiable
    simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul hproj

/-- Every rational map without poles on `S` is complex differentiable on `S`. -/
theorem IsRationalBallMapOn.differentiableOn {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    {S : Set (EuclideanSpace ℂ (Fin n))} (hf : IsRationalBallMapOn f S) :
    DifferentiableOn ℂ f S := by
  rcases hf with ⟨P, Q, hQ, hPQ⟩
  refine (differentiableOn_piLp 2).mpr fun j ↦ ?_
  have hmul : DifferentiableOn ℂ
      (fun z : EuclideanSpace ℂ (Fin n) ↦
        MvPolynomial.eval (fun i ↦ z i) (P j) * (MvPolynomial.eval (fun i ↦ z i) Q)⁻¹) S :=
    ((differentiable_eval_mvPolynomial (P j)).differentiableOn).fun_mul
      (((differentiable_eval_mvPolynomial Q).differentiableOn).fun_inv hQ)
  exact hmul.congr fun z hz ↦ (hPQ z hz j).trans (div_eq_mul_inv _ _)

end InvariantAndRational

/-! ### 3. Canonical diagonal root-of-unity generators and admissible rational unitary groups -/

section AdmissibleUnitaryGroups

/-- A diagonal matrix over `ℂ` whose diagonal entries all have unit norm lies in
`Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem diagonal_mem_unitaryGroup {n : ℕ} (d : Fin n → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hconj : ∀ i, (starRingEnd ℂ) (d i) * d i = 1 := fun i ↦ by
    rw [Complex.conj_mul', hd i, Complex.ofReal_one, one_pow]
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  by_cases hij : i = j <;>
    simp [hij, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.one_apply, hconj]

/-- The scalar root-of-unity generator $\eta I_n \in \mathrm{U}(n)$ for `η : ℂ` with `‖η‖ = 1`. -/
def scalarRootUnitary (n : ℕ) (η : ℂ) (hη : ‖η‖ = 1) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal (fun _ ↦ η), diagonal_mem_unitaryGroup _ (fun _ ↦ hη)⟩

@[simp]
theorem scalarRootUnitary_val (n : ℕ) (η : ℂ) (hη : ‖η‖ = 1) :
    (scalarRootUnitary n η hη).1 = Matrix.diagonal (fun _ : Fin n ↦ η) := by
  rfl

/-- The two-block diagonal unitary generator $\mathrm{diag}(\eta I_j, \eta^2 I_k) \in \mathrm{U}(n)$
for `j + k = n` and `‖η‖ = 1`. -/
def twoBlockRootUnitary {n : ℕ} (j k : ℕ) (hjk : j + k = n) (η : ℂ) (hη : ‖η‖ = 1) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal (fun i ↦ if (i.cast hjk.symm).1 < j then η else η ^ 2),
    diagonal_mem_unitaryGroup _ fun i ↦ by
      split_ifs
      · exact hη
      · simp [hη]⟩

@[simp]
theorem twoBlockRootUnitary_val {n : ℕ} (j k : ℕ) (hjk : j + k = n) (η : ℂ) (hη : ‖η‖ = 1) :
    (twoBlockRootUnitary j k hjk η hη).1 =
      Matrix.diagonal (fun i : Fin n ↦ if i.1 < j then η else η ^ 2) := by
  rfl

/-- The three-block diagonal unitary generator
$\mathrm{diag}(\eta I_j, \eta^2 I_k, \eta^4 I_l) \in \mathrm{U}(n)$ for `j + k + l = n` and
`‖η‖ = 1`. -/
def threeBlockRootUnitary {n : ℕ} (j k l : ℕ) (hjkl : j + k + l = n) (η : ℂ) (hη : ‖η‖ = 1) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal fun i ↦
      let idx := (i.cast hjkl.symm).1
      if idx < j then η else if idx < j + k then η ^ 2 else η ^ 4,
    diagonal_mem_unitaryGroup _ fun i ↦ by
      dsimp only
      split_ifs <;> simp [hη]⟩

@[simp]
theorem threeBlockRootUnitary_val {n : ℕ} (j k l : ℕ) (hjkl : j + k + l = n) (η : ℂ)
    (hη : ‖η‖ = 1) :
    (threeBlockRootUnitary j k l hjkl η hη).1 =
      Matrix.diagonal (fun i : Fin n ↦
        if i.1 < j then η else if i.1 < j + k then η ^ 2 else η ^ 4) := by
  rfl

/-- A subgroup `G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ` is an **admissible rational unitary subgroup**
if some unitary conjugate `P G₀ P⁻¹` equals one of the three Lichtblau–D'Angelo cyclic root-of-unity
subgroups:
1. `⟨η I_n⟩` for a primitive `m`-th root of unity `η` with `1 ≤ m`;
2. `⟨diag(η I_j, η² I_k)⟩` for an odd `m`, `j + k = n`, and a primitive `m`-th root of unity `η`;
3. `⟨diag(η I_j, η² I_k, η⁴ I_l)⟩` for `1 ≤ n`, `j + k + l = n`, and a primitive `7`-th root of
   unity `η`. -/
@[expose] def IsAdmissibleRationalUnitaryGroup {n : ℕ}
    (G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) : Prop :=
  ∃ P : Matrix.unitaryGroup (Fin n) ℂ,
    (∃ (m : ℕ) (η : ℂ) (hη : ‖η‖ = 1),
      1 ≤ m ∧ IsPrimitiveRoot η m ∧
      G₀.map (MulAut.conj P).toMonoidHom = Subgroup.zpowers (scalarRootUnitary n η hη)) ∨
    (∃ (m j k : ℕ) (hjk : j + k = n) (η : ℂ) (hη : ‖η‖ = 1),
      Odd m ∧ IsPrimitiveRoot η m ∧
      G₀.map (MulAut.conj P).toMonoidHom = Subgroup.zpowers (twoBlockRootUnitary j k hjk η hη)) ∨
    (∃ (j k l : ℕ) (hjkl : j + k + l = n) (η : ℂ) (hη : ‖η‖ = 1),
      1 ≤ n ∧ IsPrimitiveRoot η 7 ∧
      G₀.map (MulAut.conj P).toMonoidHom =
        Subgroup.zpowers (threeBlockRootUnitary j k l hjkl η hη))

theorem isAdmissibleRationalUnitaryGroup_def {n : ℕ}
    (G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
    IsAdmissibleRationalUnitaryGroup G₀ ↔
      ∃ P : Matrix.unitaryGroup (Fin n) ℂ,
        (∃ (m : ℕ) (η : ℂ) (hη : ‖η‖ = 1),
          1 ≤ m ∧ IsPrimitiveRoot η m ∧
          G₀.map (MulAut.conj P).toMonoidHom = Subgroup.zpowers (scalarRootUnitary n η hη)) ∨
        (∃ (m j k : ℕ) (hjk : j + k = n) (η : ℂ) (hη : ‖η‖ = 1),
          Odd m ∧ IsPrimitiveRoot η m ∧
          G₀.map (MulAut.conj P).toMonoidHom =
            Subgroup.zpowers (twoBlockRootUnitary j k hjk η hη)) ∨
        (∃ (j k l : ℕ) (hjkl : j + k + l = n) (η : ℂ) (hη : ‖η‖ = 1),
          1 ≤ n ∧ IsPrimitiveRoot η 7 ∧
          G₀.map (MulAut.conj P).toMonoidHom =
            Subgroup.zpowers (threeBlockRootUnitary j k l hjkl η hη)) :=
  Iff.rfl

/-- `IsAdmissibleRationalUnitaryGroup` is preserved under conjugation by any unitary matrix `Q`. -/
theorem IsAdmissibleRationalUnitaryGroup.conj {n : ℕ}
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hG₀ : IsAdmissibleRationalUnitaryGroup G₀) (Q : Matrix.unitaryGroup (Fin n) ℂ) :
    IsAdmissibleRationalUnitaryGroup (G₀.map (MulAut.conj Q).toMonoidHom) := by
  rcases hG₀ with ⟨P, hcases⟩
  refine ⟨P * Q⁻¹, ?_⟩
  have hmap :
      (G₀.map (MulAut.conj Q).toMonoidHom).map (MulAut.conj (P * Q⁻¹)).toMonoidHom =
        G₀.map (MulAut.conj P).toMonoidHom := by
    rw [Subgroup.map_map]
    congr 1
    ext1 X
    change (P * Q⁻¹) * (Q * X * Q⁻¹) * (P * Q⁻¹)⁻¹ = P * X * P⁻¹
    group
  rwa [hmap]

private lemma diagonal_pow_val {n : ℕ} (D : Matrix.unitaryGroup (Fin n) ℂ)
    (d : Fin n → ℂ) (hD : D.1 = Matrix.diagonal d) (r : ℕ) :
    (D ^ r).1 = Matrix.diagonal (fun i ↦ d i ^ r) := by
  induction r with
  | zero =>
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  | succ r ih =>
    change (D ^ r).1 * D.1 = _
    rw [ih, hD, Matrix.diagonal_mul_diagonal]
    rfl

private lemma zpowers_diagonal_finite_and_fpf {n m : ℕ} (hm : 1 ≤ m)
    (D : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) (hD : D.1 = Matrix.diagonal d)
    (hpow_one : ∀ i, d i ^ m = 1)
    (hpow_ne_one : ∀ r : ℕ, 1 ≤ r → r < m → ∀ i, d i ^ r ≠ 1) :
    ((Subgroup.zpowers D : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite) ∧
      IsFixedPointFreeUnitarySubgroup (Subgroup.zpowers D) := by
  have hDm : D ^ m = 1 := by
    apply Subtype.ext
    rw [diagonal_pow_val D d hD m]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, hpow_one]
  have hDm_int : D ^ (m : ℤ) = 1 := zpow_natCast D m ▸ hDm
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hmod_rep : ∀ z : ℤ, ∃ r : ℕ, r < m ∧ D ^ z = D ^ r := fun z ↦ by
    have h0 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (ne_of_gt hm_pos)
    have hlt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z hm_pos
    refine ⟨(z % (m : ℤ)).toNat, (Int.toNat_lt h0).2 hlt, ?_⟩
    conv_lhs => rw [← Int.emod_add_mul_ediv z (m : ℤ)]
    rw [zpow_add, zpow_mul, hDm_int, one_zpow, mul_one]
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
  constructor
  · refine (Set.finite_range (fun r : Fin m ↦ D ^ (r : ℕ))).subset ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨r, hr, hDz⟩ := hmod_rep z
    exact ⟨⟨r, hr⟩, hDz.symm⟩
  · rintro U ⟨z, hUz⟩ hne v hv heq
    obtain ⟨r, hr, hDz⟩ := hmod_rep z
    have hUr : U = D ^ r := hUz.symm.trans hDz
    rw [hUr] at hne heq
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact False.elim (hne (pow_zero D))
      · exact hpos
    apply hv
    ext i
    have hcoord := congrArg (fun w : EuclideanSpace ℂ (Fin n) ↦ w i) heq
    have hval : (D ^ r).1 = Matrix.diagonal (fun j ↦ d j ^ r) := diagonal_pow_val D d hD r
    simp only [unitaryLinearIsometryEquiv_apply, hval, Matrix.mulVec_diagonal] at hcoord
    have hsub : (d i ^ r - 1) * v i = 0 := by linear_combination hcoord
    rcases mul_eq_zero.mp hsub with hdr | hvi
    · exact False.elim (hpow_ne_one r hr_pos hr i (sub_eq_zero.mp hdr))
    · exact hvi

private lemma natCard_zpowers_diagonal {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (D : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) (hD : D.1 = Matrix.diagonal d)
    (hpow_one : ∀ i, d i ^ m = 1)
    (hpow_ne_one : ∀ r : ℕ, 1 ≤ r → r < m → ∀ i, d i ^ r ≠ 1) :
    Nat.card (Subgroup.zpowers D) = m := by
  rw [Nat.card_zpowers, orderOf_eq_iff (Nat.succ_le_iff.mp hm)]
  refine ⟨?_, fun r hrm hr0 ↦ ?_⟩
  · apply Subtype.ext
    rw [diagonal_pow_val D d hD m]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, hpow_one]
  · intro hDr
    let i₀ : Fin n := ⟨0, hn⟩
    have h00 := congrArg (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦ U.1 i₀ i₀) hDr
    rw [diagonal_pow_val D d hD r] at h00
    simp only [Matrix.diagonal_apply_eq, Submonoid.coe_one, Matrix.one_apply_eq] at h00
    exact hpow_ne_one r (Nat.succ_le_iff.mpr hr0) hrm i₀ h00

/-- For `1 ≤ n` and a primitive `m`-th root of unity `η` (`1 ≤ m`), the cyclic subgroup generated
by `scalarRootUnitary n η hη` has cardinality `m`. -/
theorem natCard_zpowers_scalarRootUnitary {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {η : ℂ}
    (hη : ‖η‖ = 1) (hprim : IsPrimitiveRoot η m) :
    Nat.card (Subgroup.zpowers (scalarRootUnitary n η hη)) = m :=
  natCard_zpowers_diagonal hn hm _ _ (scalarRootUnitary_val n η hη)
    (fun _ ↦ hprim.pow_eq_one) fun r hr1 hrm _ h1 ↦
      Nat.not_dvd_of_pos_of_lt hr1 hrm ((hprim.pow_eq_one_iff_dvd r).mp h1)

/-- For `1 ≤ n`, `j + k = n`, odd `m`, and a primitive `m`-th root of unity `η`, the cyclic
subgroup generated by `twoBlockRootUnitary j k hjk η hη` has cardinality `m`. -/
theorem natCard_zpowers_twoBlockRootUnitary {n m j k : ℕ} (hn : 1 ≤ n) (hjk : j + k = n)
    (hodd : Odd m) {η : ℂ} (hη : ‖η‖ = 1) (hprim : IsPrimitiveRoot η m) :
    Nat.card (Subgroup.zpowers (twoBlockRootUnitary j k hjk η hη)) = m := by
  refine natCard_zpowers_diagonal hn (Odd.pos hodd) _ _
    (twoBlockRootUnitary_val j k hjk η hη) (fun i ↦ ?_) (fun r hr1 hrm i h1 ↦ ?_)
  · split_ifs
    · exact hprim.pow_eq_one
    · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  · refine Nat.not_dvd_of_pos_of_lt hr1 hrm ?_
    split_ifs at h1
    · exact (hprim.pow_eq_one_iff_dvd r).mp h1
    · rw [← pow_mul] at h1
      exact hodd.coprime_two_right.dvd_of_dvd_mul_left
        ((hprim.pow_eq_one_iff_dvd (2 * r)).mp h1)

/-- For `1 ≤ n`, `j + k + l = n`, and a primitive `7`-th root of unity `η`, the cyclic subgroup
generated by `threeBlockRootUnitary j k l hjkl η hη` has cardinality `7`. -/
theorem natCard_zpowers_threeBlockRootUnitary {n j k l : ℕ} (hn : 1 ≤ n) (hjkl : j + k + l = n)
    {η : ℂ} (hη : ‖η‖ = 1) (hprim : IsPrimitiveRoot η 7) :
    Nat.card (Subgroup.zpowers (threeBlockRootUnitary j k l hjkl η hη)) = 7 := by
  refine natCard_zpowers_diagonal hn (by decide : 1 ≤ 7) _ _
    (threeBlockRootUnitary_val j k l hjkl η hη) (fun i ↦ ?_) (fun r hr1 hrm i h1 ↦ ?_)
  · split_ifs
    · exact hprim.pow_eq_one
    · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  · refine Nat.not_dvd_of_pos_of_lt hr1 hrm ?_
    split_ifs at h1
    · exact (hprim.pow_eq_one_iff_dvd r).mp h1
    · rw [← pow_mul] at h1
      exact (by decide : Nat.Coprime 7 2).dvd_of_dvd_mul_left
        ((hprim.pow_eq_one_iff_dvd (2 * r)).mp h1)
    · rw [← pow_mul] at h1
      exact (by decide : Nat.Coprime 7 4).dvd_of_dvd_mul_left
        ((hprim.pow_eq_one_iff_dvd (4 * r)).mp h1)

private lemma isAdmissible_conj_finite_and_fpf {n : ℕ}
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hG₀ : IsAdmissibleRationalUnitaryGroup G₀) :
    ∃ P : Matrix.unitaryGroup (Fin n) ℂ,
      ((G₀.map (MulAut.conj P).toMonoidHom : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite) ∧
        IsFixedPointFreeUnitarySubgroup (G₀.map (MulAut.conj P).toMonoidHom) := by
  rcases hG₀ with ⟨P, hcases⟩
  refine ⟨P, ?_⟩
  rcases hcases with ⟨m, η, hη, hm, hprim, hEq⟩ | ⟨m, j, k, hjk, η, hη, hodd, hprim, hEq⟩ |
      ⟨j, k, l, hjkl, η, hη, _, hprim, hEq⟩
  · rw [hEq]
    refine zpowers_diagonal_finite_and_fpf hm _ _ (scalarRootUnitary_val n η hη)
      (fun _ ↦ hprim.pow_eq_one) (fun r hr1 hrm _ h1 ↦ ?_)
    exact Nat.not_dvd_of_pos_of_lt hr1 hrm ((hprim.pow_eq_one_iff_dvd r).mp h1)
  · rw [hEq]
    refine zpowers_diagonal_finite_and_fpf (Odd.pos hodd) _ _
      (twoBlockRootUnitary_val j k hjk η hη) (fun i ↦ ?_) (fun r hr1 hrm i h1 ↦ ?_)
    · split_ifs
      · exact hprim.pow_eq_one
      · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    · refine Nat.not_dvd_of_pos_of_lt hr1 hrm ?_
      split_ifs at h1
      · exact (hprim.pow_eq_one_iff_dvd r).mp h1
      · rw [← pow_mul] at h1
        exact hodd.coprime_two_right.dvd_of_dvd_mul_left
          ((hprim.pow_eq_one_iff_dvd (2 * r)).mp h1)
  · rw [hEq]
    refine zpowers_diagonal_finite_and_fpf (by decide : 1 ≤ 7) _ _
      (threeBlockRootUnitary_val j k l hjkl η hη) (fun i ↦ ?_) (fun r hr1 hrm i h1 ↦ ?_)
    · split_ifs
      · exact hprim.pow_eq_one
      · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    · refine Nat.not_dvd_of_pos_of_lt hr1 hrm ?_
      split_ifs at h1
      · exact (hprim.pow_eq_one_iff_dvd r).mp h1
      · rw [← pow_mul] at h1
        exact (by decide : Nat.Coprime 7 2).dvd_of_dvd_mul_left
          ((hprim.pow_eq_one_iff_dvd (2 * r)).mp h1)
      · rw [← pow_mul] at h1
        exact (by decide : Nat.Coprime 7 4).dvd_of_dvd_mul_left
          ((hprim.pow_eq_one_iff_dvd (4 * r)).mp h1)

/-- Every admissible rational unitary subgroup is cyclic. -/
theorem IsAdmissibleRationalUnitaryGroup.isCyclic {n : ℕ}
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hG₀ : IsAdmissibleRationalUnitaryGroup G₀) :
    IsCyclic G₀ := by
  rcases hG₀ with ⟨P, hcases⟩
  have hcyc_map : IsCyclic (G₀.map (MulAut.conj P).toMonoidHom) := by
    rcases hcases with ⟨m, η, hη, _, _, hEq⟩ | ⟨m, j, k, hjk, η, hη, _, _, hEq⟩ |
        ⟨j, k, l, hjkl, η, hη, _, _, hEq⟩ <;>
      · rw [hEq]
        infer_instance
  let e : G₀ ≃* G₀.map (MulAut.conj P).toMonoidHom :=
    G₀.equivMapOfInjective (MulAut.conj P).toMonoidHom (MulAut.conj P).injective
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- Every admissible rational unitary subgroup is finite. -/
theorem IsAdmissibleRationalUnitaryGroup.finite {n : ℕ}
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hG₀ : IsAdmissibleRationalUnitaryGroup G₀) :
    (G₀ : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite := by
  obtain ⟨P, hfin_map, _⟩ := isAdmissible_conj_finite_and_fpf hG₀
  refine (hfin_map.preimage (MulAut.conj P).injective.injOn).subset ?_
  intro U hU
  exact Subgroup.mem_map_of_mem _ hU

/-- Every admissible rational unitary subgroup is fixed-point-free. -/
theorem IsAdmissibleRationalUnitaryGroup.isFixedPointFree {n : ℕ}
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hG₀ : IsAdmissibleRationalUnitaryGroup G₀) :
    IsFixedPointFreeUnitarySubgroup G₀ := by
  obtain ⟨P, _, hfpf_map⟩ := isAdmissible_conj_finite_and_fpf hG₀
  have hback := hfpf_map.map_conj P⁻¹
  have hmap :
      (G₀.map (MulAut.conj P).toMonoidHom).map (MulAut.conj P⁻¹).toMonoidHom = G₀ := by
    rw [Subgroup.map_map]
    convert Subgroup.map_id G₀
    ext1 X
    change P⁻¹ * (P * X * P⁻¹) * (P⁻¹)⁻¹ = X
    group
  rwa [hmap] at hback

end AdmissibleUnitaryGroups

end PaperLib.ProperBallMap
