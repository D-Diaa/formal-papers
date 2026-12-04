module

public import PaperLib.Geometry.Toric.SimplicialCone
public import TauCeti.Geometry.Toric.Analytic.Fan.Comparison.ZeroCone

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Zero-Cone Analytic-Algebraic Torus Bridge, Dense Torus Orbit, and Simplicial Orbifold Quotient

Bridges the coordinate-free complex torus, the algebraic and analytic zero-cone toric varieties
`Φ₀ := Fan.ofCone hi (isToricCone_bot i)`, the dense torus orbit in regular affine charts, and the
finite abelian orbifold stabilizer of a simplicial toric cone, under standard Lean axioms:

1. **Zero-cone GAGA group isomorphism (`zeroCone_gagaTorus_groupIso`)**: Transporting the group
   law of `ComplexTorus N` along `Fan.zeroConeAlgebraicComplexPointEquiv` and
   `Fan.analyticZeroConeHomeomorph` yields topological `CommGroup` structures on
   `(Φ₀).AlgebraicComplexPoint` and `(Φ₀).analyticRealization h₀` compatible with global
   characters, making `Fan.algebraicAnalyticEquiv h₀` a topological group isomorphism.
2. **Torus equivariance of zero-cone biholomorphisms**: Equivariance and character evaluation for
   `Fan.analyticZeroConeDiffeomorph`, `Fan.zeroConeAlgebraicComplexPointHomeomorph`,
   `Fan.zeroConeAlgebraicComplexPointDiffeomorph`, and `Fan.analyticTorusPartialDiffeomorph`.
3. **Dense zero-cone orbit (`zeroConeOrbit_dense_in_affineCone`)**: In a regular affine chart,
   `affineConeOrbit hi (⊥ : σ.Face)` equals the `default` orbit (`zeroConeOrbit_eq_default_orbit`),
   is open and dense (`Set.univ` when `σ = ⊥`), with trivial stabilizer and `ComplexTorus N` chart.
4. **Simplicial orbifold quotient (`simplicialCone_finiteAbelianQuotient`)**:
   `raySublatticeInclusion` induces a surjective torus map with finite abelian kernel
   `simplicialConeOrbifoldStabilizer` of order `coneMultiplicity` isomorphic to
   `Multiplicative (simplicialConeOrbifoldGroup hi hσ)`, trivial iff `σ` is regular.
5. **Non-vacuity witnesses**: `quadricCone` (order `2`) and `⊥ ⊆ ℝ¹`.

## Main declarations

- `zeroConeAlgebraicCommGroup`, `zeroConeAnalyticCommGroup`, `zeroConeGagaTorusGroupIso`,
  `zeroCone_gagaTorus_groupIso`.
- `analyticZeroConeDiffeomorph_mul_eq_smul`, `analyticTorusPartialDiffeomorph_mul_eq_smul`,
  `zeroConeAlgebraicComplexPointDiffeomorph_mul_eq_smul`,
  `analyticZeroConeDiffeomorph_eq_algebraicAnalyticDiffeomorph`.
- `zeroConeOrbit_dense_in_affineCone`, `isOpen_zeroConeOrbit_in_affineCone`,
  `zeroConeOrbit_stabilizer_eq_bot`, `zeroConeOrbitHomeomorphTorus`.
- `simplicialConeOrbifoldGroup`, `simplicialConeOrbifoldStabilizer`,
  `simplicialConeOrbifoldStabilizerEquiv`, `simplicialCone_finiteAbelianQuotient`.

## Formalization notes

None.
-/

public section

namespace Geometry.ToricNewtonFanInterop

open Multiplicative Set TauCeti.Toric Topology
open scoped ContDiff Manifold

/-! ### 1. Zero-cone GAGA commutative group structures and isomorphism -/

section ZeroConeGroup

section AlgebraicGroup

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

local notation "Φ₀" => fun (hi : IsIntegralLattice i) ↦ Fan.ofCone hi (isToricCone_bot i)

/-- Explicit (non-instance) commutative group structure on `(Fan.ofCone hi _).AlgebraicComplexPoint`
transported from `ComplexTorus N` along `Fan.zeroConeAlgebraicComplexPointEquiv hi`. -/
@[instance_reducible]
noncomputable def zeroConeAlgebraicCommGroup (hi : IsIntegralLattice i) :
    CommGroup (Φ₀ hi).AlgebraicComplexPoint :=
  (Fan.zeroConeAlgebraicComplexPointEquiv hi).symm.commGroup

/-- The identity of `zeroConeAlgebraicCommGroup hi` is the distinguished point of `⊥`. -/
@[simp]
theorem zeroConeAlgebraic_one (hi : IsIntegralLattice i) :
    let _ := zeroConeAlgebraicCommGroup hi
    (1 : (Φ₀ hi).AlgebraicComplexPoint) = Fan.AlgebraicComplexPoint.distinguishedPoint
      ⟨⊥, (Fan.mem_ofCone_cones hi (isToricCone_bot i)).2 (PointedCone.IsFaceOf.refl ⊥)⟩ := by
  let _ := zeroConeAlgebraicCommGroup hi
  change (Fan.zeroConeAlgebraicComplexPointEquiv hi) 1 = _
  rw [Fan.zeroConeAlgebraicComplexPointEquiv_apply, Fan.AlgebraicComplexPoint.torusι_one]

/-- Multiplication in `zeroConeAlgebraicCommGroup hi` is the torus action of the left factor's
torus coordinate on the right factor. -/
@[simp]
theorem zeroConeAlgebraic_mul (hi : IsIntegralLattice i)
    (p q : (Φ₀ hi).AlgebraicComplexPoint) :
    let _ := zeroConeAlgebraicCommGroup hi
    p * q = (Fan.zeroConeAlgebraicComplexPointEquiv hi).symm p • q := by
  let _ := zeroConeAlgebraicCommGroup hi
  apply (Fan.zeroConeAlgebraicComplexPointEquiv hi).symm.injective
  have hpq : p * q = Fan.zeroConeAlgebraicComplexPointEquiv hi
      ((Fan.zeroConeAlgebraicComplexPointEquiv hi).symm p *
        (Fan.zeroConeAlgebraicComplexPointEquiv hi).symm q) := (rfl)
  rw [hpq, Equiv.symm_apply_apply, Fan.zeroConeAlgebraicComplexPointEquiv_symm_smul]

/-- Inversion in `zeroConeAlgebraicCommGroup hi` acts by the inverse torus coordinate on the
distinguished point of `⊥`. -/
@[simp]
theorem zeroConeAlgebraic_inv (hi : IsIntegralLattice i) (p : (Φ₀ hi).AlgebraicComplexPoint) :
    let _ := zeroConeAlgebraicCommGroup hi
    p⁻¹ = ((Fan.zeroConeAlgebraicComplexPointEquiv hi).symm p)⁻¹ •
      Fan.AlgebraicComplexPoint.distinguishedPoint
        ⟨⊥, (Fan.mem_ofCone_cones hi (isToricCone_bot i)).2 (PointedCone.IsFaceOf.refl ⊥)⟩ := by
  let _ := zeroConeAlgebraicCommGroup hi
  have hpinv : p⁻¹ = Fan.zeroConeAlgebraicComplexPointEquiv hi
      ((Fan.zeroConeAlgebraicComplexPointEquiv hi).symm p)⁻¹ := (rfl)
  apply (Fan.zeroConeAlgebraicComplexPointEquiv hi).symm.injective
  rw [hpinv, Equiv.symm_apply_apply, Fan.zeroConeAlgebraicComplexPointEquiv_symm_smul,
    ← zeroConeAlgebraic_one hi]
  change ((Fan.zeroConeAlgebraicComplexPointEquiv hi).symm p)⁻¹ =
    ((Fan.zeroConeAlgebraicComplexPointEquiv hi).symm p)⁻¹ *
      (Fan.zeroConeAlgebraicComplexPointEquiv hi).symm
        (Fan.zeroConeAlgebraicComplexPointEquiv hi 1)
  rw [Equiv.symm_apply_apply]; exact AddChar.ext _ _ fun _ ↦ by simp

/-- Every global algebraic character on the zero-cone scheme is multiplicative for
`zeroConeAlgebraicCommGroup hi`. -/
theorem character_mul_zeroConeAlgebraic (hi : IsIntegralLattice i) (m : IntegralCharacter N)
    (hm : ∀ σ : (Φ₀ hi).cones, m ∈ dualSemigroup hi σ.1)
    (p q : (Φ₀ hi).AlgebraicComplexPoint) :
    let _ := zeroConeAlgebraicCommGroup hi
    Fan.AlgebraicComplexPoint.character _ m hm (p * q) =
      Fan.AlgebraicComplexPoint.character _ m hm p *
        Fan.AlgebraicComplexPoint.character _ m hm q := by
  let _ := zeroConeAlgebraicCommGroup hi; simp

/-- Every global algebraic character sends `1` in `zeroConeAlgebraicCommGroup hi` to `1`. -/
theorem character_one_zeroConeAlgebraic (hi : IsIntegralLattice i) (m : IntegralCharacter N)
    (hm : ∀ σ : (Φ₀ hi).cones, m ∈ dualSemigroup hi σ.1) :
    let _ := zeroConeAlgebraicCommGroup hi
    Fan.AlgebraicComplexPoint.character _ m hm 1 = 1 := by
  let _ := zeroConeAlgebraicCommGroup hi
  simpa [Fan.AlgebraicComplexPoint.torusι_one] using
    Fan.AlgebraicComplexPoint.character_torusι m hm ⟨⟨⊥,
      (Fan.mem_ofCone_cones hi (isToricCone_bot i)).2 (PointedCone.IsFaceOf.refl ⊥)⟩⟩ 1

/-- Every global algebraic character sends `p⁻¹` in `zeroConeAlgebraicCommGroup hi` to the
complex inverse. -/
theorem character_inv_zeroConeAlgebraic (hi : IsIntegralLattice i) (m : IntegralCharacter N)
    (hm : ∀ σ : (Φ₀ hi).cones, m ∈ dualSemigroup hi σ.1)
    (p : (Φ₀ hi).AlgebraicComplexPoint) :
    let _ := zeroConeAlgebraicCommGroup hi
    Fan.AlgebraicComplexPoint.character _ m hm p⁻¹ =
      (Fan.AlgebraicComplexPoint.character _ m hm p)⁻¹ := by
  let _ := zeroConeAlgebraicCommGroup hi
  have h1 := character_mul_zeroConeAlgebraic hi m hm p p⁻¹; dsimp only at h1 ⊢
  rw [mul_inv_cancel, character_one_zeroConeAlgebraic hi m hm] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

/-- Canonical multiplicative isomorphism from `ComplexTorus N` to `(Φ₀).AlgebraicComplexPoint`
equipped with `zeroConeAlgebraicCommGroup hi`. -/
noncomputable def zeroConeAlgebraicMulEquiv (hi : IsIntegralLattice i) :
    let _ := zeroConeAlgebraicCommGroup hi
    ComplexTorus N ≃* (Φ₀ hi).AlgebraicComplexPoint :=
  let _ := zeroConeAlgebraicCommGroup hi
  { toEquiv := Fan.zeroConeAlgebraicComplexPointEquiv hi
    map_mul' s t := by
      change Fan.zeroConeAlgebraicComplexPointEquiv hi (s * t) =
        Fan.zeroConeAlgebraicComplexPointEquiv hi s * Fan.zeroConeAlgebraicComplexPointEquiv hi t
      rw [zeroConeAlgebraic_mul, Equiv.symm_apply_apply,
        Fan.zeroConeAlgebraicComplexPointEquiv_apply, Fan.zeroConeAlgebraicComplexPointEquiv_apply,
        Fan.AlgebraicComplexPoint.torusι_mul] }

@[simp]
theorem zeroConeAlgebraicMulEquiv_apply (hi : IsIntegralLattice i) (t : ComplexTorus N) :
    let _ := zeroConeAlgebraicCommGroup hi
    zeroConeAlgebraicMulEquiv hi t = Fan.zeroConeAlgebraicComplexPointEquiv hi t :=
  let _ := zeroConeAlgebraicCommGroup hi; (rfl)

@[simp]
theorem zeroConeAlgebraicMulEquiv_symm_apply (hi : IsIntegralLattice i)
    (p : (Φ₀ hi).AlgebraicComplexPoint) :
    let _ := zeroConeAlgebraicCommGroup hi
    (zeroConeAlgebraicMulEquiv hi).symm p = (Fan.zeroConeAlgebraicComplexPointEquiv hi).symm p :=
  let _ := zeroConeAlgebraicCommGroup hi; (rfl)

/-- The algebraic zero-cone complex points form a topological group under
`zeroConeAlgebraicCommGroup hi`. -/
theorem zeroConeAlgebraic_isTopologicalGroup (hi : IsIntegralLattice i) :
    let _ := zeroConeAlgebraicCommGroup hi
    IsTopologicalGroup (Φ₀ hi).AlgebraicComplexPoint := by
  let _ := zeroConeAlgebraicCommGroup hi
  have hfun : ⇑(zeroConeAlgebraicMulEquiv hi).symm.toMonoidHom =
      ⇑(Fan.zeroConeAlgebraicComplexPointHomeomorph hi).symm :=
    funext fun p ↦ (Fan.coe_zeroConeAlgebraicComplexPointHomeomorph_symm hi).symm ▸
      zeroConeAlgebraicMulEquiv_symm_apply hi p
  exact (hfun ▸ (Fan.zeroConeAlgebraicComplexPointHomeomorph hi).symm.isInducing).isTopologicalGroup
    (zeroConeAlgebraicMulEquiv hi).symm.toMonoidHom

end AlgebraicGroup

section AnalyticGroup

universe u

variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

local notation "Φ₀" => fun (hi : IsIntegralLattice i) ↦ Fan.ofCone hi (isToricCone_bot i)
local notation "h₀" => fun (hi : IsIntegralLattice i) ↦
  Fan.isRegular_ofCone hi (isRegularCone_bot hi)

/-- Explicit (non-instance) universe-polymorphic commutative group structure on the analytic
realization of the zero-cone fan, transported along `Fan.analyticZeroConeHomeomorph hi`. -/
@[instance_reducible]
noncomputable def zeroConeAnalyticCommGroup (hi : IsIntegralLattice i) :
    CommGroup ((Φ₀ hi).analyticRealization (h₀ hi)) :=
  (Fan.analyticZeroConeHomeomorph hi).toEquiv.symm.commGroup

/-- The identity of `zeroConeAnalyticCommGroup hi` is the analytic distinguished point of `⊥`. -/
@[simp]
theorem zeroConeAnalytic_one (hi : IsIntegralLattice i) :
    let _ := zeroConeAnalyticCommGroup hi
    (1 : (Φ₀ hi).analyticRealization (h₀ hi)) = Fan.analyticDistinguishedPoint _ (h₀ hi)
      ⟨⊥, (Fan.mem_ofCone_cones hi (isToricCone_bot i)).2 (PointedCone.IsFaceOf.refl ⊥)⟩ := by
  let _ := zeroConeAnalyticCommGroup hi
  change (Fan.analyticZeroConeHomeomorph hi) 1 = _
  rw [Fan.analyticZeroConeHomeomorph_apply, Fan.analyticTorusι_def]; exact one_smul _ _

private theorem analyticZeroConeHomeomorph_symm_smul_aux (hi : IsIntegralLattice i)
    (t : ComplexTorus N) (x : (Φ₀ hi).analyticRealization (h₀ hi)) :
    (Fan.analyticZeroConeHomeomorph hi).symm (t • x) =
      t * (Fan.analyticZeroConeHomeomorph hi).symm x := by
  apply (Fan.analyticZeroConeHomeomorph hi).injective
  rw [Homeomorph.apply_symm_apply, Fan.analyticZeroConeHomeomorph_apply,
    Fan.analyticTorusι_mul, ← Fan.analyticZeroConeHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- Multiplication in `zeroConeAnalyticCommGroup hi` is the torus action of the left factor's
torus coordinate on the right factor. -/
@[simp]
theorem zeroConeAnalytic_mul (hi : IsIntegralLattice i)
    (x y : (Φ₀ hi).analyticRealization (h₀ hi)) :
    let _ := zeroConeAnalyticCommGroup hi
    x * y = (Fan.analyticZeroConeHomeomorph hi).symm x • y := by
  let _ := zeroConeAnalyticCommGroup hi
  apply (Fan.analyticZeroConeHomeomorph hi).symm.injective
  have hxy : x * y = Fan.analyticZeroConeHomeomorph hi
      ((Fan.analyticZeroConeHomeomorph hi).symm x *
        (Fan.analyticZeroConeHomeomorph hi).symm y) := (rfl)
  rw [hxy, Homeomorph.symm_apply_apply, analyticZeroConeHomeomorph_symm_smul_aux]

/-- Inversion in `zeroConeAnalyticCommGroup hi` acts by the inverse torus coordinate on the
analytic distinguished point of `⊥`. -/
@[simp]
theorem zeroConeAnalytic_inv (hi : IsIntegralLattice i)
    (x : (Φ₀ hi).analyticRealization (h₀ hi)) :
    let _ := zeroConeAnalyticCommGroup hi
    x⁻¹ = ((Fan.analyticZeroConeHomeomorph hi).symm x)⁻¹ •
      Fan.analyticDistinguishedPoint _ (h₀ hi)
        ⟨⊥, (Fan.mem_ofCone_cones hi (isToricCone_bot i)).2 (PointedCone.IsFaceOf.refl ⊥)⟩ := by
  let _ := zeroConeAnalyticCommGroup hi
  change Fan.analyticZeroConeHomeomorph hi ((Fan.analyticZeroConeHomeomorph hi).symm x)⁻¹ = _
  rw [Fan.analyticZeroConeHomeomorph_apply, Fan.analyticTorusι_def]

/-- Every global analytic character on the zero-cone realization is multiplicative for
`zeroConeAnalyticCommGroup hi`. -/
theorem analyticCharacter_mul_zeroConeAnalytic (hi : IsIntegralLattice i) (m : IntegralCharacter N)
    (hm : ∀ σ : (Φ₀ hi).cones, m ∈ dualSemigroup hi σ.1)
    (x y : (Φ₀ hi).analyticRealization (h₀ hi)) :
    let _ := zeroConeAnalyticCommGroup hi
    (Φ₀ hi).analyticCharacter (h₀ hi) m hm (x * y) =
      (Φ₀ hi).analyticCharacter (h₀ hi) m hm x *
        (Φ₀ hi).analyticCharacter (h₀ hi) m hm y := by
  let _ := zeroConeAnalyticCommGroup hi
  obtain ⟨s, rfl⟩ := (Fan.analyticZeroConeHomeomorph hi).surjective x
  obtain ⟨t, rfl⟩ := (Fan.analyticZeroConeHomeomorph hi).surjective y; dsimp only
  rw [zeroConeAnalytic_mul, Homeomorph.symm_apply_apply, Fan.analyticCharacter_smul]
  congr 1; rw [Fan.analyticZeroConeHomeomorph_apply, Fan.analyticCharacter_analyticTorusι]

/-- Every global analytic character sends `1` in `zeroConeAnalyticCommGroup hi` to `1`. -/
theorem analyticCharacter_one_zeroConeAnalytic (hi : IsIntegralLattice i) (m : IntegralCharacter N)
    (hm : ∀ σ : (Φ₀ hi).cones, m ∈ dualSemigroup hi σ.1) :
    let _ := zeroConeAnalyticCommGroup hi
    (Φ₀ hi).analyticCharacter (h₀ hi) m hm 1 = 1 := by
  let _ := zeroConeAnalyticCommGroup hi
  let z₀ : (Φ₀ hi).cones :=
    ⟨⊥, (Fan.mem_ofCone_cones hi (isToricCone_bot i)).2 (PointedCone.IsFaceOf.refl ⊥)⟩
  simpa [Fan.analyticTorusι_def] using
    (Φ₀ hi).analyticCharacter_analyticTorusι (h₀ hi) m hm ⟨z₀⟩ 1

/-- Every global analytic character sends `x⁻¹` in `zeroConeAnalyticCommGroup hi` to the
complex inverse. -/
theorem analyticCharacter_inv_zeroConeAnalytic (hi : IsIntegralLattice i) (m : IntegralCharacter N)
    (hm : ∀ σ : (Φ₀ hi).cones, m ∈ dualSemigroup hi σ.1)
    (x : (Φ₀ hi).analyticRealization (h₀ hi)) :
    let _ := zeroConeAnalyticCommGroup hi
    (Φ₀ hi).analyticCharacter (h₀ hi) m hm x⁻¹ =
      ((Φ₀ hi).analyticCharacter (h₀ hi) m hm x)⁻¹ := by
  let _ := zeroConeAnalyticCommGroup hi
  have h1 := analyticCharacter_mul_zeroConeAnalytic hi m hm x x⁻¹; dsimp only at h1 ⊢
  rw [mul_inv_cancel, analyticCharacter_one_zeroConeAnalytic hi m hm] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

/-- Canonical universe-polymorphic multiplicative isomorphism from `ComplexTorus N` to the
analytic realization of the zero-cone fan equipped with `zeroConeAnalyticCommGroup hi`. -/
noncomputable def zeroConeAnalyticMulEquiv (hi : IsIntegralLattice i) :
    let _ := zeroConeAnalyticCommGroup hi
    ComplexTorus N ≃* (Φ₀ hi).analyticRealization (h₀ hi) :=
  let _ := zeroConeAnalyticCommGroup hi
  { toEquiv := (Fan.analyticZeroConeHomeomorph hi).toEquiv
    map_mul' s t := by
      change Fan.analyticZeroConeHomeomorph hi (s * t) =
        Fan.analyticZeroConeHomeomorph hi s * Fan.analyticZeroConeHomeomorph hi t
      rw [zeroConeAnalytic_mul, Homeomorph.symm_apply_apply, Fan.analyticZeroConeHomeomorph_apply,
        Fan.analyticZeroConeHomeomorph_apply, Fan.analyticTorusι_mul] }

@[simp]
theorem zeroConeAnalyticMulEquiv_apply (hi : IsIntegralLattice i) (t : ComplexTorus N) :
    let _ := zeroConeAnalyticCommGroup hi
    zeroConeAnalyticMulEquiv hi t = Fan.analyticZeroConeHomeomorph hi t :=
  let _ := zeroConeAnalyticCommGroup hi; (rfl)

@[simp]
theorem zeroConeAnalyticMulEquiv_symm_apply (hi : IsIntegralLattice i)
    (x : (Φ₀ hi).analyticRealization (h₀ hi)) :
    let _ := zeroConeAnalyticCommGroup hi
    (zeroConeAnalyticMulEquiv hi).symm x = (Fan.analyticZeroConeHomeomorph hi).symm x :=
  let _ := zeroConeAnalyticCommGroup hi; (rfl)

/-- The analytic realization of the zero-cone fan forms a topological group under
`zeroConeAnalyticCommGroup hi`. -/
theorem zeroConeAnalytic_isTopologicalGroup (hi : IsIntegralLattice i) :
    let _ := zeroConeAnalyticCommGroup hi
    IsTopologicalGroup ((Φ₀ hi).analyticRealization (h₀ hi)) := by
  let _ := zeroConeAnalyticCommGroup hi
  have hfun : ⇑(zeroConeAnalyticMulEquiv hi).symm.toMonoidHom =
      ⇑(Fan.analyticZeroConeHomeomorph hi).symm :=
    funext fun x ↦ zeroConeAnalyticMulEquiv_symm_apply hi x
  exact (hfun ▸ (Fan.analyticZeroConeHomeomorph hi).symm.isInducing).isTopologicalGroup
    (zeroConeAnalyticMulEquiv hi).symm.toMonoidHom

end AnalyticGroup

section GagaIso

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

local notation "Φ₀" => fun (hi : IsIntegralLattice i) ↦ Fan.ofCone hi (isToricCone_bot i)
local notation "h₀" => fun (hi : IsIntegralLattice i) ↦
  Fan.isRegular_ofCone hi (isRegularCone_bot hi)

/-- The algebraic-analytic comparison on the zero-cone fan is a group isomorphism between
`(Φ₀).AlgebraicComplexPoint` and `(Φ₀).analyticRealization h₀`. -/
noncomputable def zeroConeGagaTorusGroupIso (hi : IsIntegralLattice i) :
    let _ := zeroConeAlgebraicCommGroup hi
    let _ := zeroConeAnalyticCommGroup hi
    (Φ₀ hi).AlgebraicComplexPoint ≃* (Φ₀ hi).analyticRealization (h₀ hi) :=
  let _ := zeroConeAlgebraicCommGroup hi
  let _ := zeroConeAnalyticCommGroup hi
  { toEquiv := Fan.algebraicAnalyticEquiv (h₀ hi)
    map_mul' p q := by
      have hp : (Fan.zeroConeAlgebraicComplexPointEquiv hi).symm p =
          (Fan.analyticZeroConeHomeomorph hi).symm (Fan.algebraicAnalyticEquiv (h₀ hi) p) :=
        (Fan.analyticZeroConeHomeomorph_symm_algebraicAnalyticEquiv hi p).symm
      rw [zeroConeAlgebraic_mul, zeroConeAnalytic_mul, Equiv.toFun_as_coe,
        Fan.algebraicAnalyticEquiv_smul, hp] }

@[simp]
theorem zeroConeGagaTorusGroupIso_apply (hi : IsIntegralLattice i)
    (p : (Φ₀ hi).AlgebraicComplexPoint) :
    let _ := zeroConeAlgebraicCommGroup hi
    let _ := zeroConeAnalyticCommGroup hi
    zeroConeGagaTorusGroupIso hi p = Fan.algebraicAnalyticEquiv (h₀ hi) p :=
  let _ := zeroConeAlgebraicCommGroup hi; let _ := zeroConeAnalyticCommGroup hi; (rfl)

@[simp]
theorem zeroConeGagaTorusGroupIso_symm_apply (hi : IsIntegralLattice i)
    (x : (Φ₀ hi).analyticRealization (h₀ hi)) :
    let _ := zeroConeAlgebraicCommGroup hi
    let _ := zeroConeAnalyticCommGroup hi
    (zeroConeGagaTorusGroupIso hi).symm x = (Fan.algebraicAnalyticEquiv (h₀ hi)).symm x :=
  let _ := zeroConeAlgebraicCommGroup hi; let _ := zeroConeAnalyticCommGroup hi; (rfl)

/-- Triangle commutativity: composing `zeroConeAlgebraicMulEquiv` with
`zeroConeGagaTorusGroupIso` yields `zeroConeAnalyticMulEquiv`. -/
theorem zeroConeGagaTorusGroupIso_zeroConeAlgebraicMulEquiv (hi : IsIntegralLattice i)
    (t : ComplexTorus N) :
    let _ := zeroConeAlgebraicCommGroup hi
    let _ := zeroConeAnalyticCommGroup hi
    zeroConeGagaTorusGroupIso hi (zeroConeAlgebraicMulEquiv hi t) =
      zeroConeAnalyticMulEquiv hi t := by
  let _ := zeroConeAlgebraicCommGroup hi; let _ := zeroConeAnalyticCommGroup hi
  simp [Fan.zeroConeAlgebraicComplexPointEquiv_apply, Fan.analyticZeroConeHomeomorph_apply]

/-- Bundled triangle commutativity of `MulEquiv`s on the zero-cone fan. -/
theorem zeroConeAlgebraicMulEquiv_trans_zeroConeGagaTorusGroupIso (hi : IsIntegralLattice i) :
    let _ := zeroConeAlgebraicCommGroup hi
    let _ := zeroConeAnalyticCommGroup hi
    (zeroConeAlgebraicMulEquiv hi).trans (zeroConeGagaTorusGroupIso hi) =
      zeroConeAnalyticMulEquiv hi := by
  let _ := zeroConeAlgebraicCommGroup hi; let _ := zeroConeAnalyticCommGroup hi
  ext t; exact zeroConeGagaTorusGroupIso_zeroConeAlgebraicMulEquiv hi t

/-- Triangle commutativity for the inverse GAGA comparison isomorphism. -/
theorem zeroConeGagaTorusGroupIso_symm_zeroConeAnalyticMulEquiv (hi : IsIntegralLattice i)
    (t : ComplexTorus N) :
    let _ := zeroConeAlgebraicCommGroup hi
    let _ := zeroConeAnalyticCommGroup hi
    (zeroConeGagaTorusGroupIso hi).symm (zeroConeAnalyticMulEquiv hi t) =
      zeroConeAlgebraicMulEquiv hi t := by
  let _ := zeroConeAlgebraicCommGroup hi; let _ := zeroConeAnalyticCommGroup hi
  rw [MulEquiv.symm_apply_eq]
  exact (zeroConeGagaTorusGroupIso_zeroConeAlgebraicMulEquiv hi t).symm

/-- The underlying equivalence of `zeroConeGagaTorusGroupIso` equals
`Fan.algebraicAnalyticHomeomorph`. -/
theorem zeroConeGagaTorusGroupIso_toHomeomorph (hi : IsIntegralLattice i) :
    let _ := zeroConeAlgebraicCommGroup hi
    let _ := zeroConeAnalyticCommGroup hi
    (zeroConeGagaTorusGroupIso hi).toEquiv =
      (Fan.algebraicAnalyticHomeomorph (h₀ hi)).toEquiv := by
  let _ := zeroConeAlgebraicCommGroup hi; let _ := zeroConeAnalyticCommGroup hi
  ext p
  exact (Fan.coe_algebraicAnalyticHomeomorph (h₀ hi) ▸ rfl :
    (zeroConeGagaTorusGroupIso hi).toEquiv p = Fan.algebraicAnalyticHomeomorph (h₀ hi) p)

/-- `zeroConeGagaTorusGroupIso` is continuous. -/
theorem continuous_zeroConeGagaTorusGroupIso (hi : IsIntegralLattice i) :
    let _ := zeroConeAlgebraicCommGroup hi
    let _ := zeroConeAnalyticCommGroup hi
    Continuous (zeroConeGagaTorusGroupIso hi) := by
  let _ := zeroConeAlgebraicCommGroup hi; let _ := zeroConeAnalyticCommGroup hi
  have h : (⇑(zeroConeGagaTorusGroupIso hi) : _ → _) = Fan.algebraicAnalyticHomeomorph (h₀ hi) :=
    funext fun p ↦ (Fan.coe_algebraicAnalyticHomeomorph (h₀ hi) ▸ rfl)
  exact h ▸ (Fan.algebraicAnalyticHomeomorph (h₀ hi)).continuous

/-- The inverse of `zeroConeGagaTorusGroupIso` is continuous. -/
theorem continuous_zeroConeGagaTorusGroupIso_symm (hi : IsIntegralLattice i) :
    let _ := zeroConeAlgebraicCommGroup hi
    let _ := zeroConeAnalyticCommGroup hi
    Continuous (zeroConeGagaTorusGroupIso hi).symm := by
  let _ := zeroConeAlgebraicCommGroup hi; let _ := zeroConeAnalyticCommGroup hi
  have h : (⇑(zeroConeGagaTorusGroupIso hi).symm : _ → _) =
      (Fan.algebraicAnalyticHomeomorph (h₀ hi)).symm :=
    funext fun x ↦ (Fan.coe_algebraicAnalyticHomeomorph_symm (h₀ hi) ▸ rfl)
  exact h ▸ (Fan.algebraicAnalyticHomeomorph (h₀ hi)).symm.continuous

/-- The algebraic-analytic comparison on the zero-cone fan is a topological group isomorphism
whose underlying map and inverse coincide with `Fan.algebraicAnalyticEquiv`. -/
theorem zeroCone_gagaTorus_groupIso (hi : IsIntegralLattice i) :
    let _ := zeroConeAlgebraicCommGroup hi
    let _ := zeroConeAnalyticCommGroup hi
    ∃ e : (Φ₀ hi).AlgebraicComplexPoint ≃* (Φ₀ hi).analyticRealization (h₀ hi),
      (∀ p, e p = Fan.algebraicAnalyticEquiv (h₀ hi) p) ∧
      (∀ x, e.symm x = (Fan.algebraicAnalyticEquiv (h₀ hi)).symm x) ∧
      Continuous e ∧ Continuous e.symm :=
  let _ := zeroConeAlgebraicCommGroup hi
  let _ := zeroConeAnalyticCommGroup hi
  ⟨zeroConeGagaTorusGroupIso hi,
    fun p ↦ zeroConeGagaTorusGroupIso_apply hi p,
    fun x ↦ zeroConeGagaTorusGroupIso_symm_apply hi x,
    continuous_zeroConeGagaTorusGroupIso hi,
    continuous_zeroConeGagaTorusGroupIso_symm hi⟩

end GagaIso

end ZeroConeGroup

/-! ### 2. Torus equivariance and character compatibility of zero-cone biholomorphisms -/

section ZeroConeDiffeoEquivariance

section UniversePoly

universe u

variable {N V : Type u} {ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  [Fintype ι] {i : N →+ V}

local notation "Φ₀" => fun (hi : IsIntegralLattice i) ↦ Fan.ofCone hi (isToricCone_bot i)
local notation "h₀" => fun (hi : IsIntegralLattice i) ↦
  Fan.isRegular_ofCone hi (isRegularCone_bot hi)

/-- The analytic zero-cone biholomorphism is torus-equivariant. -/
theorem analyticZeroConeDiffeomorph_mul_eq_smul (hi : IsIntegralLattice i)
    (e : IntegralCharacter N ≃+ (ι →₀ ℤ)) (n : ℕ∞ω) (s t : ComplexTorus N) :
    let _ := complexTorusChartedSpace e
    let _ := (Φ₀ hi).analyticChartedSpace (h₀ hi)
    Fan.analyticZeroConeDiffeomorph hi e n (s * t) =
      s • Fan.analyticZeroConeDiffeomorph hi e n t := by
  let _ := complexTorusChartedSpace e; let _ := (Φ₀ hi).analyticChartedSpace (h₀ hi)
  rw [Fan.analyticZeroConeDiffeomorph_apply, Fan.analyticZeroConeDiffeomorph_apply,
    Fan.analyticTorusι_mul]

/-- The inverse analytic zero-cone biholomorphism is torus-equivariant. -/
theorem analyticZeroConeDiffeomorph_symm_smul (hi : IsIntegralLattice i)
    (e : IntegralCharacter N ≃+ (ι →₀ ℤ)) (n : ℕ∞ω) (s : ComplexTorus N)
    (x : (Φ₀ hi).analyticRealization (h₀ hi)) :
    let _ := complexTorusChartedSpace e
    let _ := (Φ₀ hi).analyticChartedSpace (h₀ hi)
    (Fan.analyticZeroConeDiffeomorph hi e n).symm (s • x) =
      s * (Fan.analyticZeroConeDiffeomorph hi e n).symm x := by
  let _ := complexTorusChartedSpace e; let _ := (Φ₀ hi).analyticChartedSpace (h₀ hi)
  apply (Fan.analyticZeroConeDiffeomorph hi e n).injective
  change Fan.analyticZeroConeDiffeomorph hi e n
      ((Fan.analyticZeroConeDiffeomorph hi e n).symm (s • x)) =
    Fan.analyticZeroConeDiffeomorph hi e n (s * (Fan.analyticZeroConeDiffeomorph hi e n).symm x)
  rw [Diffeomorph.apply_symm_apply, analyticZeroConeDiffeomorph_mul_eq_smul,
    Diffeomorph.apply_symm_apply]

/-- For any nonempty regular fan, `analyticTorusPartialDiffeomorph` is torus-equivariant. -/
theorem analyticTorusPartialDiffeomorph_mul_eq_smul (Φ : Fan i) (hΦ : Φ.IsRegular)
    (hΦ0 : Nonempty Φ.cones) (e : IntegralCharacter N ≃+ (ι →₀ ℤ)) (n : ℕ∞ω)
    (s t : ComplexTorus N) :
    let _ := complexTorusChartedSpace e
    let _ := Φ.analyticChartedSpace hΦ
    Φ.analyticTorusPartialDiffeomorph hΦ hΦ0 e n (s * t) =
      s • Φ.analyticTorusPartialDiffeomorph hΦ hΦ0 e n t := by
  let _ := complexTorusChartedSpace e; let _ := Φ.analyticChartedSpace hΦ
  simp [Fan.coe_analyticTorusPartialDiffeomorph, Fan.analyticTorusι_mul]

/-- Evaluating a global analytic character on `analyticZeroConeDiffeomorph` recovers `t m`. -/
theorem analyticCharacter_analyticZeroConeDiffeomorph (hi : IsIntegralLattice i)
    (e : IntegralCharacter N ≃+ (ι →₀ ℤ)) (n : ℕ∞ω) (m : IntegralCharacter N)
    (hm : ∀ σ : (Φ₀ hi).cones, m ∈ dualSemigroup hi σ.1) (t : ComplexTorus N) :
    let _ := complexTorusChartedSpace e
    let _ := (Φ₀ hi).analyticChartedSpace (h₀ hi)
    (Φ₀ hi).analyticCharacter (h₀ hi) m hm
        (Fan.analyticZeroConeDiffeomorph hi e n t) = (t m : ℂ) := by
  let _ := complexTorusChartedSpace e; let _ := (Φ₀ hi).analyticChartedSpace (h₀ hi)
  rw [Fan.analyticZeroConeDiffeomorph_apply, Fan.analyticCharacter_analyticTorusι]

/-- Evaluating a global analytic character on `analyticTorusPartialDiffeomorph` recovers `t m`. -/
theorem analyticCharacter_analyticTorusPartialDiffeomorph (Φ : Fan i) (hΦ : Φ.IsRegular)
    (hΦ0 : Nonempty Φ.cones) (e : IntegralCharacter N ≃+ (ι →₀ ℤ)) (n : ℕ∞ω)
    (m : IntegralCharacter N) (hm : ∀ σ : Φ.cones, m ∈ dualSemigroup Φ.lattice σ.1)
    (t : ComplexTorus N) :
    let _ := complexTorusChartedSpace e
    let _ := Φ.analyticChartedSpace hΦ
    Φ.analyticCharacter hΦ m hm (Φ.analyticTorusPartialDiffeomorph hΦ hΦ0 e n t) = (t m : ℂ) := by
  let _ := complexTorusChartedSpace e; let _ := Φ.analyticChartedSpace hΦ
  rw [Fan.coe_analyticTorusPartialDiffeomorph, Fan.analyticCharacter_analyticTorusι]

end UniversePoly

section TypeZero

variable {N V : Type} {ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

local notation "Φ₀" => fun (hi : IsIntegralLattice i) ↦ Fan.ofCone hi (isToricCone_bot i)
local notation "h₀" => fun (hi : IsIntegralLattice i) ↦
  Fan.isRegular_ofCone hi (isRegularCone_bot hi)

/-- The algebraic zero-cone identification is torus-equivariant. -/
theorem zeroConeAlgebraicComplexPointEquiv_mul_eq_smul (hi : IsIntegralLattice i)
    (s t : ComplexTorus N) :
    Fan.zeroConeAlgebraicComplexPointEquiv hi (s * t) =
      s • Fan.zeroConeAlgebraicComplexPointEquiv hi t := by
  simp [Fan.zeroConeAlgebraicComplexPointEquiv_apply, Fan.AlgebraicComplexPoint.torusι_mul]

/-- The algebraic zero-cone homeomorphism is torus-equivariant. -/
theorem zeroConeAlgebraicComplexPointHomeomorph_mul_eq_smul (hi : IsIntegralLattice i)
    (s t : ComplexTorus N) :
    Fan.zeroConeAlgebraicComplexPointHomeomorph hi (s * t) =
      s • Fan.zeroConeAlgebraicComplexPointHomeomorph hi t := by
  simp [Fan.coe_zeroConeAlgebraicComplexPointHomeomorph]

/-- The inverse algebraic zero-cone homeomorphism is torus-equivariant. -/
theorem zeroConeAlgebraicComplexPointHomeomorph_symm_smul (hi : IsIntegralLattice i)
    (s : ComplexTorus N) (p : (Φ₀ hi).AlgebraicComplexPoint) :
    (Fan.zeroConeAlgebraicComplexPointHomeomorph hi).symm (s • p) =
      s * (Fan.zeroConeAlgebraicComplexPointHomeomorph hi).symm p := by
  simp [Fan.coe_zeroConeAlgebraicComplexPointHomeomorph_symm]

/-- The algebraic zero-cone biholomorphism is torus-equivariant. -/
theorem zeroConeAlgebraicComplexPointDiffeomorph_mul_eq_smul [Fintype ι]
    (hi : IsIntegralLattice i) (e : IntegralCharacter N ≃+ (ι →₀ ℤ)) (n : ℕ∞ω)
    (s t : ComplexTorus N) :
    let _ := complexTorusChartedSpace e
    let _ := Fan.algebraicComplexPointChartedSpace (h₀ hi)
    Fan.zeroConeAlgebraicComplexPointDiffeomorph hi e n (s * t) =
      s • Fan.zeroConeAlgebraicComplexPointDiffeomorph hi e n t := by
  let _ := complexTorusChartedSpace e; let _ := Fan.algebraicComplexPointChartedSpace (h₀ hi)
  simp [Fan.coe_zeroConeAlgebraicComplexPointDiffeomorph]

/-- The inverse algebraic zero-cone biholomorphism is torus-equivariant. -/
theorem zeroConeAlgebraicComplexPointDiffeomorph_symm_smul [Fintype ι]
    (hi : IsIntegralLattice i) (e : IntegralCharacter N ≃+ (ι →₀ ℤ)) (n : ℕ∞ω)
    (s : ComplexTorus N) (p : (Φ₀ hi).AlgebraicComplexPoint) :
    let _ := complexTorusChartedSpace e
    let _ := Fan.algebraicComplexPointChartedSpace (h₀ hi)
    (Fan.zeroConeAlgebraicComplexPointDiffeomorph hi e n).symm (s • p) =
      s * (Fan.zeroConeAlgebraicComplexPointDiffeomorph hi e n).symm p := by
  let _ := complexTorusChartedSpace e; let _ := Fan.algebraicComplexPointChartedSpace (h₀ hi)
  simp [Fan.coe_zeroConeAlgebraicComplexPointDiffeomorph_symm]

/-- Evaluating a global algebraic character on `zeroConeAlgebraicComplexPointDiffeomorph`
recovers `t m`. -/
theorem character_zeroConeAlgebraicComplexPointDiffeomorph [Fintype ι]
    (hi : IsIntegralLattice i) (e : IntegralCharacter N ≃+ (ι →₀ ℤ)) (n : ℕ∞ω)
    (m : IntegralCharacter N) (hm : ∀ σ : (Φ₀ hi).cones, m ∈ dualSemigroup hi σ.1)
    (t : ComplexTorus N) :
    let _ := complexTorusChartedSpace e
    let _ := Fan.algebraicComplexPointChartedSpace (h₀ hi)
    Fan.AlgebraicComplexPoint.character _ m hm
        (Fan.zeroConeAlgebraicComplexPointDiffeomorph hi e n t) = (t m : ℂ) := by
  let _ := complexTorusChartedSpace e; let _ := Fan.algebraicComplexPointChartedSpace (h₀ hi)
  rw [Fan.coe_zeroConeAlgebraicComplexPointDiffeomorph,
    Fan.zeroConeAlgebraicComplexPointEquiv_apply, Fan.AlgebraicComplexPoint.character_torusι]

/-- GAGA compatibility of the zero-cone biholomorphisms with `Fan.algebraicAnalyticDiffeomorph`. -/
theorem analyticZeroConeDiffeomorph_eq_algebraicAnalyticDiffeomorph [Fintype ι]
    (hi : IsIntegralLattice i) (e : IntegralCharacter N ≃+ (ι →₀ ℤ)) (n : ℕ∞ω)
    (t : ComplexTorus N) :
    let _ := complexTorusChartedSpace e
    let _ := Fan.algebraicComplexPointChartedSpace (h₀ hi)
    let _ := (Φ₀ hi).analyticChartedSpace (h₀ hi)
    Fan.analyticZeroConeDiffeomorph hi e n t =
      Fan.algebraicAnalyticDiffeomorph (h₀ hi) n
        (Fan.zeroConeAlgebraicComplexPointDiffeomorph hi e n t) := by
  let _ := complexTorusChartedSpace e; let _ := Fan.algebraicComplexPointChartedSpace (h₀ hi)
  let _ := (Φ₀ hi).analyticChartedSpace (h₀ hi)
  rw [Fan.coe_algebraicAnalyticDiffeomorph, Fan.coe_zeroConeAlgebraicComplexPointDiffeomorph,
    Fan.zeroConeAlgebraicComplexPointEquiv_apply, Fan.algebraicAnalyticEquiv_torusι,
    Fan.analyticZeroConeDiffeomorph_apply]

end TypeZero

end ZeroConeDiffeoEquivariance

/-! ### 3. Dense zero-cone orbit in affine charts -/

section ZeroConeOrbit

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- For a regular cone `σ`, the stratum of `⊥ : σ.Face` equals the torus orbit of `default`. -/
theorem zeroConeOrbit_eq_default_orbit (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    affineConeOrbit hi (⊥ : σ.Face) =
      MulAction.orbit (ComplexTorus N)
        (default : AffineSemigroupComplexPoint (dualSemigroup hi σ)) := by
  rw [affineConeOrbit_eq_orbit hi hσ (⊥ : σ.Face), distinguishedPoint_bot]

/-- For a regular cone `σ` and generating family `g`, `affineConeOrbit hi (⊥ : σ.Face)` is dense
in the affine chart under `affinePointTopology g`. -/
theorem zeroConeOrbit_dense_in_affineCone (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) {s : ℕ}
    (g : AddGeneratingFamily (dualSemigroup hi σ) s) :
    let _ := affinePointTopology g
    Dense (affineConeOrbit hi (⊥ : σ.Face)) := by
  let _ := affinePointTopology g
  rw [zeroConeOrbit_eq_default_orbit hi hσ]
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  exact dense_orbit_complexTorus_default hi hσ.toIsToricCone hb g

/-- The closure of the zero-cone orbit in the affine chart is `Set.univ`. -/
theorem closure_zeroConeOrbit_eq_univ (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) {s : ℕ}
    (g : AddGeneratingFamily (dualSemigroup hi σ) s) :
    let _ := affinePointTopology g
    closure (affineConeOrbit hi (⊥ : σ.Face)) = Set.univ := by
  let _ := affinePointTopology g
  exact (zeroConeOrbit_dense_in_affineCone hi hσ g).closure_eq

/-- For a regular cone `σ`, the zero-cone orbit is open under `affinePointTopology g`. -/
theorem isOpen_zeroConeOrbit_in_affineCone (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) {s : ℕ}
    (g : AddGeneratingFamily (dualSemigroup hi σ) s) :
    let _ := affinePointTopology g
    IsOpen (affineConeOrbit hi (⊥ : σ.Face)) := by
  let _ := affinePointTopology g
  rw [zeroConeOrbit_eq_default_orbit hi hσ]
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  exact isOpen_orbit_complexTorus_default hi hσ.toIsToricCone hb g

/-- For the zero cone `σ = ⊥`, the zero-cone orbit fills the entire affine chart. -/
theorem zeroConeOrbit_bot_eq_univ (hi : IsIntegralLattice i) :
    affineConeOrbit hi (⊥ : (⊥ : PointedCone ℝ V).Face) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, mem_affineConeOrbit]
  intro m
  have hm0 : ∀ y, y ∈ (⊥ : (⊥ : PointedCone ℝ V).Face) →
      hi.realCharacter (m : N →+ ℤ) y = 0 := fun y hy ↦ by
    have hle : (⊥ : (⊥ : PointedCone ℝ V).Face).toPointedCone ≤ (⊥ : PointedCone ℝ V) :=
      PointedCone.Face.toPointedCone_le
    rw [(Submodule.mem_bot _).1 (hle ((PointedCone.Face.mem_toPointedCone y).2 hy)), map_zero]
  have hneg : -(m : N →+ ℤ) ∈ dualSemigroup hi (⊥ : PointedCone ℝ V) := by simp
  have hmul : x (MonoidAlgebra.single (ofAdd m) 1) *
      x (MonoidAlgebra.single (ofAdd ⟨-(m : N →+ ℤ), hneg⟩) 1) = 1 := by
    rw [← AffineSemigroupComplexPoint.apply_single_add]
    have h0 : m + ⟨-(m : N →+ ℤ), hneg⟩ = 0 := Subtype.ext (add_neg_cancel _)
    rw [h0, ofAdd_zero, ← MonoidAlgebra.one_def, map_one]
  exact iff_of_true (left_ne_zero_of_mul_eq_one hmul) hm0

/-- For a regular cone `σ`, the stabilizer of `distinguishedPoint hi (⊥ : σ.Face)` is trivial. -/
theorem zeroConeOrbit_stabilizer_eq_bot (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    MulAction.stabilizer (ComplexTorus N) (distinguishedPoint hi (⊥ : σ.Face)) = ⊥ := by
  ext t
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot, distinguishedPoint_bot]
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  exact ⟨fun h ↦ complexTorus_smul_default_injective hi hσ.toIsToricCone hb
    (h.trans (one_smul _ _).symm), fun h ↦ by rw [h, one_smul]⟩

private theorem smul_default_mem_zeroConeOrbit (hi : IsIntegralLattice i) (t : ComplexTorus N) :
    t • (default : AffineSemigroupComplexPoint (dualSemigroup hi σ)) ∈
      affineConeOrbit hi (⊥ : σ.Face) := by
  rw [← distinguishedPoint_bot hi (σ := σ), smul_mem_affineConeOrbit_iff]
  exact distinguishedPoint_mem_affineConeOrbit hi (⊥ : σ.Face)

/-- Equivariant bijection between `ComplexTorus N` and `affineConeOrbit hi (⊥ : σ.Face)`. -/
noncomputable def zeroConeOrbitEquivTorus (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    ComplexTorus N ≃ affineConeOrbit hi (⊥ : σ.Face) :=
  Equiv.ofBijective
    (fun t ↦ ⟨t • (default : AffineSemigroupComplexPoint (dualSemigroup hi σ)),
      smul_default_mem_zeroConeOrbit hi t⟩)
    ⟨fun s t h ↦ by
      obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
      exact complexTorus_smul_default_injective hi hσ.toIsToricCone hb (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ by
      rw [zeroConeOrbit_eq_default_orbit hi hσ] at hx
      obtain ⟨t, ht⟩ := hx
      exact ⟨t, Subtype.ext ht⟩⟩

@[simp]
theorem coe_zeroConeOrbitEquivTorus_apply (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (t : ComplexTorus N) :
    (zeroConeOrbitEquivTorus hi hσ t :
      AffineSemigroupComplexPoint (dualSemigroup hi σ)) = t • default := (rfl)

@[simp]
theorem zeroConeOrbitEquivTorus_symm_default (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    (zeroConeOrbitEquivTorus hi hσ).symm
      ⟨default, distinguishedPoint_bot hi (σ := σ) ▸
        distinguishedPoint_mem_affineConeOrbit hi (⊥ : σ.Face)⟩ = 1 := by
  rw [Equiv.symm_apply_eq]; ext1; rw [coe_zeroConeOrbitEquivTorus_apply]
  exact (one_smul (ComplexTorus N) _).symm

/-- Torus equivariance of `zeroConeOrbitEquivTorus`. -/
theorem zeroConeOrbitEquivTorus_mul (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (s t : ComplexTorus N) :
    zeroConeOrbitEquivTorus hi hσ (s * t) =
      ⟨s • (zeroConeOrbitEquivTorus hi hσ t).1,
        (smul_mem_affineConeOrbit_iff hi (⊥ : σ.Face) s).2
          (zeroConeOrbitEquivTorus hi hσ t).2⟩ := by
  ext1; dsimp only; rw [coe_zeroConeOrbitEquivTorus_apply, coe_zeroConeOrbitEquivTorus_apply]
  exact AffineSemigroupComplexPoint.ext fun _ ↦ by simp

/-- Inverse torus equivariance of `zeroConeOrbitEquivTorus`. -/
theorem zeroConeOrbitEquivTorus_symm_smul (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (s : ComplexTorus N) (x : affineConeOrbit hi (⊥ : σ.Face)) :
    (zeroConeOrbitEquivTorus hi hσ).symm
      ⟨s • x.1, (smul_mem_affineConeOrbit_iff hi (⊥ : σ.Face) s).2 x.2⟩ =
      s * (zeroConeOrbitEquivTorus hi hσ).symm x := by
  rw [Equiv.symm_apply_eq,
    zeroConeOrbitEquivTorus_mul]; ext1; dsimp only; rw [Equiv.apply_symm_apply]

/-- Equivariant homeomorphism between `ComplexTorus N` and `affineConeOrbit hi (⊥ : σ.Face)`
under `affinePointTopology g`. -/
noncomputable def zeroConeOrbitHomeomorphTorus (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) {s : ℕ}
    (g : AddGeneratingFamily (dualSemigroup hi σ) s) :
    let _ := affinePointTopology g
    ComplexTorus N ≃ₜ affineConeOrbit hi (⊥ : σ.Face) :=
  let _ := affinePointTopology g
  { toEquiv := zeroConeOrbitEquivTorus hi hσ
    continuous_toFun := by
      have _ := AffineSemigroupComplexPoint.continuousSMul_complexTorus_affinePointTopology g
      exact (continuous_id.smul continuous_const).subtype_mk _
    continuous_invFun := by
      obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
      have _ : Finite (ToricRay σ ⊕ Fin l) := by
        have := ToricRay.finite_of_fg hσ.fg; infer_instance
      let e := complexTorusCoordinatesContinuousMulEquiv b.integralCharacterRepr
      change Continuous fun x : affineConeOrbit hi (⊥ : σ.Face) ↦
        (zeroConeOrbitEquivTorus hi hσ).symm x
      rw [← e.toHomeomorph.comp_continuous_iff, continuous_pi_iff]
      intro c; rw [Units.continuous_iff]
      have hcoord : Continuous fun x : affineConeOrbit hi (⊥ : σ.Face) ↦
          ((e.toHomeomorph ((zeroConeOrbitEquivTorus hi hσ).symm x) c : ℂˣ) : ℂ) := by
        have hm : Continuous fun x : affineConeOrbit hi (⊥ : σ.Face) ↦
            x.1 (MonoidAlgebra.single
              (ofAdd (dualSemigroupCoord hi hσ.toIsToricCone hb c)) 1) :=
          (continuous_apply_single g _).comp continuous_subtype_val
        refine hm.congr fun x ↦ ?_
        set t := (zeroConeOrbitEquivTorus hi hσ).symm x
        have hx : (zeroConeOrbitEquivTorus hi hσ t).1 = x.1 :=
          congrArg Subtype.val ((zeroConeOrbitEquivTorus hi hσ).apply_symm_apply x)
        have hrepr : b.integralCharacterRepr.symm (Finsupp.single c 1) =
            (b.coord c).toAddMonoidHom := by
          apply b.integralCharacterRepr.injective
          refine Finsupp.ext fun j ↦ ?_
          rw [b.integralCharacterRepr.apply_symm_apply, Module.Basis.integralCharacterRepr_apply]
          change (Finsupp.single c 1) j = (b.coord c) (b j)
          rw [Module.Basis.coord_apply, Module.Basis.repr_self]
          by_cases hcj : c = j
          · subst hcj; rfl
          · rw [Finsupp.single_eq_of_ne (Ne.symm hcj), Finsupp.single_eq_of_ne hcj]
        rw [← hx, coe_zeroConeOrbitEquivTorus_apply,
          AffineSemigroupComplexPoint.ambient_smul_apply_single, default_apply_single, mul_one,
          coe_dualSemigroupCoord]
        change ((t (b.coord c).toAddMonoidHom : ℂˣ) : ℂ) =
          ((complexTorusCoordinatesContinuousMulEquiv b.integralCharacterRepr t c : ℂˣ) : ℂ)
        rw [coe_complexTorusCoordinatesContinuousMulEquiv, complexTorusCoordinates_apply, hrepr]
      exact ⟨hcoord, (hcoord.inv₀ fun _ ↦ Units.ne_zero _).congr
        fun _ ↦ (Units.val_inv_eq_inv_val _).symm⟩ }

/-- Underlying value of `zeroConeOrbitHomeomorphTorus` in the ambient affine chart. -/
theorem coe_zeroConeOrbitHomeomorphTorus_apply (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) {s : ℕ}
    (g : AddGeneratingFamily (dualSemigroup hi σ) s) (t : ComplexTorus N) :
    let _ := affinePointTopology g
    (zeroConeOrbitHomeomorphTorus hi hσ g t :
      AffineSemigroupComplexPoint (dualSemigroup hi σ)) = t • default :=
  let _ := affinePointTopology g; (rfl)

@[simp]
theorem zeroConeOrbitHomeomorphTorus_apply (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) {s : ℕ}
    (g : AddGeneratingFamily (dualSemigroup hi σ) s) (t : ComplexTorus N) :
    let _ := affinePointTopology g
    zeroConeOrbitHomeomorphTorus hi hσ g t = zeroConeOrbitEquivTorus hi hσ t :=
  let _ := affinePointTopology g; (rfl)

@[simp]
theorem zeroConeOrbitHomeomorphTorus_symm_default (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) {s : ℕ}
    (g : AddGeneratingFamily (dualSemigroup hi σ) s) :
    let _ := affinePointTopology g
    (zeroConeOrbitHomeomorphTorus hi hσ g).symm
      ⟨default, distinguishedPoint_bot hi (σ := σ) ▸
        distinguishedPoint_mem_affineConeOrbit hi (⊥ : σ.Face)⟩ = 1 :=
  zeroConeOrbitEquivTorus_symm_default hi hσ

/-- Torus equivariance of `zeroConeOrbitHomeomorphTorus`. -/
theorem zeroConeOrbitHomeomorphTorus_mul (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) {s : ℕ}
    (g : AddGeneratingFamily (dualSemigroup hi σ) s) (t₁ t₂ : ComplexTorus N) :
    let _ := affinePointTopology g
    zeroConeOrbitHomeomorphTorus hi hσ g (t₁ * t₂) =
      ⟨t₁ • (zeroConeOrbitHomeomorphTorus hi hσ g t₂).1,
        (smul_mem_affineConeOrbit_iff hi (⊥ : σ.Face) t₁).2
          (zeroConeOrbitHomeomorphTorus hi hσ g t₂).2⟩ :=
  zeroConeOrbitEquivTorus_mul hi hσ t₁ t₂

/-- Inverse torus equivariance of `zeroConeOrbitHomeomorphTorus`. -/
theorem zeroConeOrbitHomeomorphTorus_symm_smul (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) {s : ℕ}
    (g : AddGeneratingFamily (dualSemigroup hi σ) s)
    (t : ComplexTorus N) (x : affineConeOrbit hi (⊥ : σ.Face)) :
    let _ := affinePointTopology g
    (zeroConeOrbitHomeomorphTorus hi hσ g).symm
      ⟨t • x.1, (smul_mem_affineConeOrbit_iff hi (⊥ : σ.Face) t).2 x.2⟩ =
      t * (zeroConeOrbitHomeomorphTorus hi hσ g).symm x :=
  zeroConeOrbitEquivTorus_symm_smul hi hσ t x

end ZeroConeOrbit

/-! ### 4. Simplicial cone finite abelian orbifold quotient and stabilizer -/

section SimplicialOrbifold

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- The finite abelian orbifold quotient group `N_σ ⧸ N_{σ, ray}` of a simplicial toric cone. -/
abbrev simplicialConeOrbifoldGroup (hi : IsIntegralLattice i) (hσ : IsSimplicialCone i σ) :=
  coneSublattice i σ ⧸
    (raySublattice hi hσ.toIsToricCone).addSubgroupOf (coneSublattice i σ)

/-- Canonical inclusion of `raySublattice hi hσ` into `coneSublattice i σ`. -/
noncomputable def raySublatticeInclusion (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    raySublattice hi hσ →+ coneSublattice i σ :=
  AddSubgroup.inclusion (raySublattice_le_coneSublattice hi hσ)

@[simp]
theorem coe_raySublatticeInclusion (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (x : raySublattice hi hσ) : (raySublatticeInclusion hi hσ x : N) = x := (rfl)

/-- The finite abelian orbifold stabilizer `G_σ := ker (T_{N_{σ, ray}} → T_{N_σ})` attached to a
simplicial toric cone. -/
noncomputable def simplicialConeOrbifoldStabilizer (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) :
    Subgroup (ComplexTorus (raySublattice hi hσ.toIsToricCone)) :=
  MonoidHom.ker (complexTorusMap (raySublatticeInclusion hi hσ.toIsToricCone))

@[simp, grind =]
theorem mem_simplicialConeOrbifoldStabilizer (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) (t : ComplexTorus (raySublattice hi hσ.toIsToricCone)) :
    t ∈ simplicialConeOrbifoldStabilizer hi hσ ↔
      complexTorusMap (raySublatticeInclusion hi hσ.toIsToricCone) t = 1 := Iff.rfl

private noncomputable def coneMultiplicityScaleHom (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) :
    coneSublattice i σ →+ raySublattice hi hσ.toIsToricCone where
  toFun n := ⟨coneMultiplicity hi hσ.toIsToricCone • (n : N),
    hσ.coneMultiplicity_nsmul_mem_raySublattice hi n n.2⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _ := Subtype.ext (smul_add _ _ _)

private noncomputable def orbifoldCharAux (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) (n : coneSublattice i σ) :
    ComplexTorus (raySublattice hi hσ.toIsToricCone) where
  toFun m := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I *
    ((m (coneMultiplicityScaleHom hi hσ n) : ℤ) / (coneMultiplicity hi hσ.toIsToricCone : ℂ))))
    (Complex.exp_ne_zero _)
  map_zero_eq_one' := Units.ext <| by simp
  map_add_eq_mul' _ _ := Units.ext <| by
    simp only [AddMonoidHom.add_apply, Int.cast_add, add_div, mul_add, Complex.exp_add,
      Units.val_mul, Units.val_mk0]

/-- Canonical exponential character homomorphism from `Multiplicative (coneSublattice i σ)` to
`ComplexTorus (raySublattice hi hσ.toIsToricCone)`. -/
noncomputable def simplicialConeOrbifoldChar (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) :
    Multiplicative (coneSublattice i σ) →*
      ComplexTorus (raySublattice hi hσ.toIsToricCone) where
  toFun n := orbifoldCharAux hi hσ (Multiplicative.toAdd n)
  map_one' := AddChar.ext _ _ fun _ ↦ Units.ext <| by simp [orbifoldCharAux]
  map_mul' _ _ := AddChar.ext _ _ fun _ ↦ Units.ext <| by
    simp [orbifoldCharAux, add_div, mul_add, Complex.exp_add]

@[simp]
theorem simplicialConeOrbifoldChar_apply (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) (n : coneSublattice i σ)
    (m : IntegralCharacter (raySublattice hi hσ.toIsToricCone)) :
    (simplicialConeOrbifoldChar hi hσ (Multiplicative.ofAdd n) m : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((m ⟨coneMultiplicity hi hσ.toIsToricCone • (n : N),
          hσ.coneMultiplicity_nsmul_mem_raySublattice hi n n.2⟩ : ℤ) /
          (coneMultiplicity hi hσ.toIsToricCone : ℂ))) := (rfl)

/-- Every value of `simplicialConeOrbifoldChar` lies in `simplicialConeOrbifoldStabilizer`. -/
theorem simplicialConeOrbifoldChar_mem_stabilizer (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) (n : Multiplicative (coneSublattice i σ)) :
    simplicialConeOrbifoldChar hi hσ n ∈ simplicialConeOrbifoldStabilizer hi hσ := by
  let n₀ : coneSublattice i σ := Multiplicative.toAdd n
  rw [simplicialConeOrbifoldStabilizer, MonoidHom.mem_ker]
  refine AddChar.ext _ _ fun m ↦ Units.ext ?_
  have hd : (coneMultiplicity hi hσ.toIsToricCone : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (hσ.coneMultiplicity_pos hi).ne'
  have hin : raySublatticeInclusion hi hσ.toIsToricCone
      ⟨coneMultiplicity hi hσ.toIsToricCone • (n₀ : N),
        hσ.coneMultiplicity_nsmul_mem_raySublattice hi n₀ n₀.2⟩ =
      coneMultiplicity hi hσ.toIsToricCone • n₀ := Subtype.ext rfl
  have hval : (AddMonoidHom.compHom' (raySublatticeInclusion hi hσ.toIsToricCone) m)
      ⟨coneMultiplicity hi hσ.toIsToricCone • (n₀ : N),
        hσ.coneMultiplicity_nsmul_mem_raySublattice hi n₀ n₀.2⟩ =
      coneMultiplicity hi hσ.toIsToricCone • m n₀ := by
    rw [AddMonoidHom.compHom'_apply_apply, hin, map_nsmul]
  simp only [complexTorusMap_apply, characterEvaluation_apply, one_apply, Units.val_one]
  change (simplicialConeOrbifoldChar hi hσ (Multiplicative.ofAdd n₀) _ : ℂ) = 1
  rw [simplicialConeOrbifoldChar_apply, hval, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    mul_div_cancel_left₀ _ hd, Complex.exp_eq_one_iff]
  exact ⟨m n₀, by ring⟩

private theorem mem_ker_simplicialConeOrbifoldChar_iff (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) (n : Multiplicative (coneSublattice i σ)) :
    n ∈ (simplicialConeOrbifoldChar hi hσ).ker ↔
      Multiplicative.toAdd n ∈
        (raySublattice hi hσ.toIsToricCone).addSubgroupOf (coneSublattice i σ) := by
  let n₀ : coneSublattice i σ := Multiplicative.toAdd n
  let d := coneMultiplicity hi hσ.toIsToricCone
  have hdpos : 0 < d := hσ.coneMultiplicity_pos hi
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hdpos.ne'
  rw [MonoidHom.mem_ker, AddChar.ext_iff]
  constructor
  · intro hn
    have hdvd : ∀ ρ : ToricRay σ, (d : ℤ) ∣ (hσ.rayBasis hi).repr
        ⟨d • (n₀ : N), hσ.coneMultiplicity_nsmul_mem_raySublattice hi n₀ n₀.2⟩ ρ := fun ρ ↦ by
      have h1 := congrArg Units.val (hn ((hσ.rayBasis hi).coord ρ).toAddMonoidHom)
      change (simplicialConeOrbifoldChar hi hσ (Multiplicative.ofAdd n₀)
        ((hσ.rayBasis hi).coord ρ).toAddMonoidHom : ℂ) = 1 at h1
      rw [simplicialConeOrbifoldChar_apply, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hfrac : (((((hσ.rayBasis hi).coord ρ)
          ⟨d • (n₀ : N), hσ.coneMultiplicity_nsmul_mem_raySublattice hi n₀ n₀.2⟩ : ℤ) : ℂ) /
          (d : ℂ)) = (k : ℂ) := mul_left_cancel₀ Complex.two_pi_I_ne_zero
        (hk.trans (mul_comm _ _))
      have hint : ((((hσ.rayBasis hi).coord ρ)
          ⟨d • (n₀ : N), hσ.coneMultiplicity_nsmul_mem_raySublattice hi n₀ n₀.2⟩ : ℤ) : ℂ) =
          ((k * (d : ℤ) : ℤ) : ℂ) := by
        rw [Int.cast_mul, Int.cast_natCast, ← hfrac, div_mul_cancel₀ _ hd0]
      exact ⟨k, by rw [mul_comm]; exact Int.cast_injective hint⟩
    choose c hc using hdvd
    have _ : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
    let _ : Fintype (ToricRay σ) := Fintype.ofFinite _
    let r : raySublattice hi hσ.toIsToricCone := ∑ ρ : ToricRay σ, c ρ • hσ.rayBasis hi ρ
    have hdr : d • r = ⟨d • (n₀ : N),
        hσ.coneMultiplicity_nsmul_mem_raySublattice hi n₀ n₀.2⟩ := by
      apply (hσ.rayBasis hi).ext_elem_iff.2; intro ρ
      change (hσ.rayBasis hi).coord ρ (d • r) = (hσ.rayBasis hi).coord ρ ⟨d • (n₀ : N), _⟩
      rw [← natCast_zsmul _ d, map_zsmul, smul_eq_mul, Module.Basis.coord_apply,
        Module.Basis.coord_apply, hc ρ]
      congr 1
      change (hσ.rayBasis hi).coord ρ (∑ x : ToricRay σ, c x • hσ.rayBasis hi x) = c ρ
      rw [map_sum]
      simp only [map_zsmul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
      exact (Finset.sum_eq_single ρ
        (fun x _ hx ↦ by rw [Finsupp.single_eq_of_ne hx.symm, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by rw [Finsupp.single_eq_same, mul_one])
    have hdrN : (d : ℤ) • (r : N) = (d : ℤ) • (n₀ : N) := by
      simpa using congrArg (fun x : raySublattice hi hσ.toIsToricCone ↦ (x : N)) hdr
    have _ := hi.free
    have hrn : (r : N) = (n₀ : N) :=
      smul_right_injective N (Int.natCast_ne_zero.2 hdpos.ne') hdrN
    exact (hrn ▸ r.2 : (n₀ : N) ∈ raySublattice hi hσ.toIsToricCone)
  · intro hn m
    let r : raySublattice hi hσ.toIsToricCone := ⟨n₀, hn⟩
    have hdr : (⟨d • (n₀ : N), hσ.coneMultiplicity_nsmul_mem_raySublattice hi n₀ n₀.2⟩ :
        raySublattice hi hσ.toIsToricCone) = d • r := Subtype.ext rfl
    refine Units.ext ?_
    change (simplicialConeOrbifoldChar hi hσ (Multiplicative.ofAdd n₀) m : ℂ) = 1
    rw [simplicialConeOrbifoldChar_apply, hdr, map_nsmul, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast, mul_div_cancel_left₀ _ hd0, Complex.exp_eq_one_iff]
    exact ⟨m r, by ring⟩

private def toIntSubmoduleEquiv {M : Type*} [AddCommGroup M] (A : AddSubgroup M) :
    A.toIntSubmodule ≃ₗ[ℤ] A where
  toFun x := ⟨x.1, x.2⟩; invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private theorem smithNormalForm_setup (hi : IsIntegralLattice i) (hσ : IsSimplicialCone i σ) :
    ∃ (m : ℕ) (eTop : Module.Basis (Fin m) ℤ (coneSublattice i σ))
      (eRay : Module.Basis (Fin m) ℤ (raySublattice hi hσ.toIsToricCone)) (a : Fin m → ℤ),
      (∀ j, raySublatticeInclusion hi hσ.toIsToricCone (eRay j) = a j • eTop j) ∧
      (∀ j, a j ≠ 0) := by
  let _ := hi.free; let _ := hi.finite
  have _ : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  obtain ⟨m, ⟨bSub⟩⟩ := Submodule.nonempty_basis_of_pid (Module.finBasis ℤ N)
    (coneSublattice i σ).toIntSubmodule
  let bC : Module.Basis (Fin m) ℤ (coneSublattice i σ) :=
    bSub.map (toIntSubmoduleEquiv (coneSublattice i σ))
  have _ : Module.Free ℤ (coneSublattice i σ) := Module.Free.of_basis bC
  have _ : Module.Finite ℤ (coneSublattice i σ) := Module.Finite.of_basis bC
  let Rsub : Submodule ℤ (coneSublattice i σ) :=
    ((raySublattice hi hσ.toIsToricCone).addSubgroupOf (coneSublattice i σ)).toIntSubmodule
  let hle := raySublattice_le_coneSublattice hi hσ.toIsToricCone
  let eR : Rsub ≃ₗ[ℤ] raySublattice hi hσ.toIsToricCone :=
    (toIntSubmoduleEquiv _).trans (AddSubgroup.addSubgroupOfEquivOfLe hle).toIntLinearEquiv
  have hrank : Module.finrank ℤ Rsub = Module.finrank ℤ (coneSublattice i σ) := by
    rw [Module.finrank_eq_nat_card_basis ((hσ.rayBasis hi).map eR.symm),
      hσ.finrank_coneSublattice hi]
  refine ⟨m, Rsub.smithNormalFormTopBasis bC hrank, (Rsub.smithNormalFormBotBasis bC hrank).map eR,
    Rsub.smithNormalFormCoeffs bC hrank, fun j ↦ ?_,
    fun j ↦ Rsub.smithNormalFormCoeffs_ne_zero bC hrank j⟩
  exact (Subtype.ext rfl : raySublatticeInclusion hi hσ.toIsToricCone
    (eR (Rsub.smithNormalFormBotBasis bC hrank j)) =
    (Rsub.smithNormalFormBotBasis bC hrank j : coneSublattice i σ)).trans
    (Rsub.smithNormalFormBotBasis_def bC hrank j)

private theorem compHom'_raySublatticeInclusion_coord {m : ℕ} (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ)
    (eTop : Module.Basis (Fin m) ℤ (coneSublattice i σ))
    (eRay : Module.Basis (Fin m) ℤ (raySublattice hi hσ.toIsToricCone)) (a : Fin m → ℤ)
    (ha : ∀ j, raySublatticeInclusion hi hσ.toIsToricCone (eRay j) = a j • eTop j) (j : Fin m) :
    AddMonoidHom.compHom' (raySublatticeInclusion hi hσ.toIsToricCone)
        (eTop.coord j).toAddMonoidHom =
      a j • (eRay.coord j).toAddMonoidHom := by
  apply AddMonoidHom.toIntLinearMap_injective; apply eRay.ext; intro k
  change (eTop.coord j) (raySublatticeInclusion hi hσ.toIsToricCone (eRay k)) =
    a j * (eRay.coord j) (eRay k)
  rw [ha k, map_zsmul, Module.Basis.coord_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h <;> simp [h]

private theorem simplicialConeOrbifoldChar_surjective_stabilizer (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) {t : ComplexTorus (raySublattice hi hσ.toIsToricCone)}
    (ht : t ∈ simplicialConeOrbifoldStabilizer hi hσ) :
    ∃ n : coneSublattice i σ,
      simplicialConeOrbifoldChar hi hσ (Multiplicative.ofAdd n) = t := by
  obtain ⟨m, eTop, eRay, a, ha, ha0⟩ := smithNormalForm_setup hi hσ
  let d := coneMultiplicity hi hσ.toIsToricCone
  have hdpos : 0 < d := hσ.coneMultiplicity_pos hi
  let M : Fin m → IntegralCharacter (coneSublattice i σ) := fun j ↦ (eTop.coord j).toAddMonoidHom
  let mRay : Fin m → IntegralCharacter (raySublattice hi hσ.toIsToricCone) :=
    fun j ↦ (eRay.coord j).toAddMonoidHom
  have hcomp := compHom'_raySublatticeInclusion_coord hi hσ eTop eRay a ha
  have hpow : ∀ j : Fin m, ((t (mRay j) : ℂ)) ^ (a j) = 1 := fun j ↦ by
    rw [simplicialConeOrbifoldStabilizer, MonoidHom.mem_ker, AddChar.ext_iff] at ht
    simpa only [complexTorusMap_apply, characterEvaluation_apply, M, hcomp j,
      AddChar.map_zsmul_eq_zpow, Units.val_zpow_eq_zpow_val, one_apply, Units.val_one] using
      congrArg Units.val (ht (M j))
  have hex : ∀ j : Fin m, ∃ r : ℤ,
      (a j : ℂ) * Complex.log (t (mRay j) : ℂ) = (r : ℂ) * (2 * Real.pi * Complex.I) := fun j ↦ by
    rw [← Complex.exp_eq_one_iff, Complex.exp_int_mul, Complex.exp_log (Units.ne_zero _), hpow j]
  choose r hr using hex
  let w : Fin m → raySublattice hi hσ.toIsToricCone := fun j ↦
    ⟨d • (eTop j : N), hσ.coneMultiplicity_nsmul_mem_raySublattice hi (eTop j) (eTop j).2⟩
  let c : Fin m → ℤ := fun j ↦ eRay.repr (w j) j
  have hca : ∀ j : Fin m, (d : ℤ) = c j * a j := fun j ↦ by
    have hw : raySublatticeInclusion hi hσ.toIsToricCone (w j) = (d : ℤ) • eTop j := by
      ext; simp [w]
    have hw' : raySublatticeInclusion hi hσ.toIsToricCone (w j) =
        ∑ k, (eRay.repr (w j) k * a k) • eTop k := by
      conv_lhs => rw [← eRay.sum_repr (w j)]
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_zsmul, ha k, smul_smul]
    simpa [c, Module.Basis.repr_self, Finsupp.single_apply] using
      congrArg (fun z : coneSublattice i σ ↦ eTop.repr z j) (hw.symm.trans hw')
  have hc0 : ∀ j : Fin m, (c j : ℂ) ≠ 0 := fun j hcj ↦ by
    have hcjz : c j = 0 := Int.cast_injective (α := ℂ) (by simpa using hcj)
    exact hdpos.ne' (Int.natCast_eq_zero.1 (by rw [hca j, hcjz, zero_mul]))
  let n : coneSublattice i σ := ∑ k, r k • eTop k
  refine ⟨n, AddChar.ext _ _ fun u ↦ ?_⟩
  have hn_ray : (⟨d • (n : N), hσ.coneMultiplicity_nsmul_mem_raySublattice hi n n.2⟩ :
      raySublattice hi hσ.toIsToricCone) = ∑ k, (c k * r k) • eRay k := by
    apply AddSubgroup.inclusion_injective (raySublattice_le_coneSublattice hi hσ.toIsToricCone)
    have hL : (raySublatticeInclusion hi hσ.toIsToricCone
        ⟨d • (n : N), hσ.coneMultiplicity_nsmul_mem_raySublattice hi n n.2⟩ :
        coneSublattice i σ) = (d : ℤ) • n := by ext; simp
    change raySublatticeInclusion hi hσ.toIsToricCone _ =
      raySublatticeInclusion hi hσ.toIsToricCone _
    rw [hL, map_sum]; simp only [n, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_zsmul, ha k, smul_smul, smul_smul, mul_assoc, mul_comm (r k) (a k), ← mul_assoc,
        ← hca k]
  have hbasis : ∀ j : Fin m,
      simplicialConeOrbifoldChar hi hσ (Multiplicative.ofAdd n) (mRay j) = t (mRay j) := fun j ↦ by
    refine Units.ext ?_; rw [simplicialConeOrbifoldChar_apply, hn_ray, map_sum]
    have hsum : (∑ k, mRay j ((c k * r k) • eRay k)) = c j * r j := by
      simp [mRay, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have hdiv : ((c j * r j : ℤ) : ℂ) / (d : ℂ) = (r j : ℂ) / (a j : ℂ) := by
      have hd_eq : (d : ℂ) = (c j : ℂ) * (a j : ℂ) := by exact_mod_cast hca j
      rw [Int.cast_mul, hd_eq, mul_div_mul_left _ _ (hc0 j)]
    have hlog : 2 * Real.pi * Complex.I * ((r j : ℂ) / (a j : ℂ)) =
        Complex.log (t (mRay j) : ℂ) := by
      calc 2 * Real.pi * Complex.I * ((r j : ℂ) / (a j : ℂ))
          = ((r j : ℂ) * (2 * Real.pi * Complex.I)) / (a j : ℂ) := by ring
        _ = ((a j : ℂ) * Complex.log (t (mRay j) : ℂ)) / (a j : ℂ) := by rw [← hr j]
        _ = Complex.log (t (mRay j) : ℂ) := mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 (ha0 j))
    rw [hsum, hdiv, hlog, Complex.exp_log (Units.ne_zero _)]
  have hu : u = ∑ j, u (eRay j) • mRay j := by
    ext x; conv_lhs => rw [← eRay.sum_repr x]
    rw [map_sum]; simp [mRay, Module.Basis.coord_apply, mul_comm]
  rw [hu]; exact Finset.univ.induction_on (by simp) fun {j S} hj hS ↦ by
    rw [Finset.sum_insert hj, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow, hbasis j, hS]

private noncomputable def orbifoldStabilizerAddHom (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) :
    coneSublattice i σ →+ Additive (simplicialConeOrbifoldStabilizer hi hσ) where
  toFun n := Additive.ofMul ⟨simplicialConeOrbifoldChar hi hσ (Multiplicative.ofAdd n),
    simplicialConeOrbifoldChar_mem_stabilizer hi hσ (Multiplicative.ofAdd n)⟩
  map_zero' := by
    change Additive.ofMul (⟨simplicialConeOrbifoldChar hi hσ 1,
      simplicialConeOrbifoldChar_mem_stabilizer hi hσ 1⟩ :
      simplicialConeOrbifoldStabilizer hi hσ) = 0; simp
  map_add' _ _ := congrArg Additive.ofMul (Subtype.ext (map_mul _ _ _))

/-- Canonical multiplicative isomorphism from `Multiplicative (simplicialConeOrbifoldGroup hi hσ)`
onto `simplicialConeOrbifoldStabilizer hi hσ`. -/
noncomputable def simplicialConeOrbifoldStabilizerEquiv (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) :
    Multiplicative (simplicialConeOrbifoldGroup hi hσ) ≃*
      simplicialConeOrbifoldStabilizer hi hσ :=
  let K := (raySublattice hi hσ.toIsToricCone).addSubgroupOf (coneSublattice i σ)
  let gAdd : simplicialConeOrbifoldGroup hi hσ →+
      Additive (simplicialConeOrbifoldStabilizer hi hσ) :=
    QuotientAddGroup.lift K (orbifoldStabilizerAddHom hi hσ) fun n hn ↦ by
      have hker := (mem_ker_simplicialConeOrbifoldChar_iff hi hσ (Multiplicative.ofAdd n)).2 hn
      rw [MonoidHom.mem_ker] at hker
      exact congrArg Additive.ofMul (Subtype.ext hker : (⟨simplicialConeOrbifoldChar hi hσ
        (Multiplicative.ofAdd n), simplicialConeOrbifoldChar_mem_stabilizer hi hσ
        (Multiplicative.ofAdd n)⟩ : simplicialConeOrbifoldStabilizer hi hσ) = 1)
  let gMul : Multiplicative (simplicialConeOrbifoldGroup hi hσ) →*
      simplicialConeOrbifoldStabilizer hi hσ :=
    { toFun q := Additive.toMul (gAdd (Multiplicative.toAdd q))
      map_one' := by change Additive.toMul (gAdd 0) = 1; rw [map_zero]; rfl
      map_mul' a b := by
        change Additive.toMul (gAdd (Multiplicative.toAdd a + Multiplicative.toAdd b)) = _
        rw [map_add]; rfl }
  MulEquiv.ofBijective gMul
    ⟨fun a b hab ↦ by
      obtain ⟨na, hna⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd a)
      obtain ⟨nb, hnb⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd b)
      have hchar : simplicialConeOrbifoldChar hi hσ (Multiplicative.ofAdd (na - nb)) = 1 := by
        have hab' : simplicialConeOrbifoldChar hi hσ (Multiplicative.ofAdd na) =
            simplicialConeOrbifoldChar hi hσ (Multiplicative.ofAdd nb) := by
          rw [show a = Multiplicative.ofAdd (QuotientAddGroup.mk na) from hna.symm,
            show b = Multiplicative.ofAdd (QuotientAddGroup.mk nb) from hnb.symm] at hab
          exact congrArg Subtype.val hab
        rw [ofAdd_sub, map_div, div_eq_one]; exact hab'
      have hmem := (mem_ker_simplicialConeOrbifoldChar_iff hi hσ (Multiplicative.ofAdd _)).1 hchar
      have hq : (QuotientAddGroup.mk na : simplicialConeOrbifoldGroup hi hσ) =
          QuotientAddGroup.mk nb :=
        QuotientAddGroup.eq.2 (by simpa [sub_eq_neg_add] using K.neg_mem hmem)
      rw [hna, hnb] at hq; exact Multiplicative.toAdd.injective hq,
     fun ⟨_, ht⟩ ↦ by
      obtain ⟨n, hn⟩ := simplicialConeOrbifoldChar_surjective_stabilizer hi hσ ht
      exact ⟨Multiplicative.ofAdd (QuotientAddGroup.mk n), Subtype.ext hn⟩⟩

@[simp]
theorem coe_simplicialConeOrbifoldStabilizerEquiv_mk (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) (n : coneSublattice i σ) :
    ((simplicialConeOrbifoldStabilizerEquiv hi hσ
      (Multiplicative.ofAdd (QuotientAddGroup.mk n)) :
      simplicialConeOrbifoldStabilizer hi hσ) :
      ComplexTorus (raySublattice hi hσ.toIsToricCone)) =
      simplicialConeOrbifoldChar hi hσ (Multiplicative.ofAdd n) := (rfl)

/-- Exactness on the right: `T_{N_{σ, ray}} → T_{N_σ}` induced by `raySublatticeInclusion` is
surjective. -/
theorem complexTorusMap_raySublatticeInclusion_surjective (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) :
    Function.Surjective (complexTorusMap (raySublatticeInclusion hi hσ.toIsToricCone)) := by
  intro y; obtain ⟨m, eTop, eRay, a, ha, ha0⟩ := smithNormalForm_setup hi hσ
  let _ := Module.Finite.of_basis eRay
  let M : Fin m → IntegralCharacter (coneSublattice i σ) := fun j ↦ (eTop.coord j).toAddMonoidHom
  let w : Fin m → ℂˣ := fun j ↦
    Units.mk0 (Complex.exp (Complex.log (y (M j) : ℂ) / (a j : ℂ))) (Complex.exp_ne_zero _)
  let t : ComplexTorus (raySublattice hi hσ.toIsToricCone) := eRay.complexTorusCoordinates.symm w
  refine ⟨t, AddChar.ext _ _ fun u ↦ ?_⟩
  have hcomp := compHom'_raySublatticeInclusion_coord hi hσ eTop eRay a ha
  have hbasis : ∀ j : Fin m,
      complexTorusMap (raySublatticeInclusion hi hσ.toIsToricCone) t (M j) = y (M j) := fun j ↦ by
    refine Units.ext ?_; dsimp only [M]
    rw [complexTorusMap_apply, characterEvaluation_apply, hcomp j, AddChar.map_zsmul_eq_zpow,
      Units.val_zpow_eq_zpow_val, eRay.complexTorusCoordinates_symm_apply w j]
    simp only [w, Units.val_mk0, ← Complex.exp_int_mul]
    rw [mul_div_cancel₀ _ (Int.cast_ne_zero.2 (ha0 j)), Complex.exp_log (Units.ne_zero _)]
  have hu : u = ∑ j, u (eTop j) • M j := by
    ext x; conv_lhs => rw [← eTop.sum_repr x]
    rw [map_sum]; simp [M, Module.Basis.coord_apply, mul_comm]
  rw [hu]; exact Finset.univ.induction_on (by simp) fun {j S} hj hS ↦ by
    rw [Finset.sum_insert hj, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow, hbasis j, hS]

/-- For any simplicial toric cone `σ`, both the orbifold quotient `N_σ ⧸ N_{σ, ray}` and the
orbifold stabilizer `ker (T_{N_{σ, ray}} → T_{N_σ})` are finite abelian groups of cardinality
`coneMultiplicity hi hσ.toIsToricCone`. -/
theorem simplicialCone_finiteAbelianQuotient (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) :
    Finite (simplicialConeOrbifoldGroup hi hσ) ∧
      Nat.card (simplicialConeOrbifoldGroup hi hσ) = coneMultiplicity hi hσ.toIsToricCone ∧
      Finite (simplicialConeOrbifoldStabilizer hi hσ) ∧
      Nat.card (simplicialConeOrbifoldStabilizer hi hσ) = coneMultiplicity hi hσ.toIsToricCone := by
  have hpos : 0 < coneMultiplicity hi hσ.toIsToricCone := hσ.coneMultiplicity_pos hi
  have hcardG : Nat.card (simplicialConeOrbifoldGroup hi hσ) =
      coneMultiplicity hi hσ.toIsToricCone := by
    rw [coneMultiplicity_def, AddSubgroup.relIndex, AddSubgroup.index_eq_card]
  have hfinG : Finite (simplicialConeOrbifoldGroup hi hσ) :=
    Nat.finite_of_card_ne_zero (hcardG.symm ▸ hpos.ne')
  have e : simplicialConeOrbifoldGroup hi hσ ≃ simplicialConeOrbifoldStabilizer hi hσ :=
    Multiplicative.ofAdd.trans (simplicialConeOrbifoldStabilizerEquiv hi hσ).toEquiv
  exact ⟨hfinG, hcardG, Finite.of_equiv _ e, (Nat.card_congr e).symm.trans hcardG⟩

/-- A simplicial toric cone is regular iff its orbifold quotient group is trivial. -/
theorem isRegularCone_iff_subsingleton_simplicialConeOrbifoldGroup (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) :
    IsRegularCone i σ ↔ Subsingleton (simplicialConeOrbifoldGroup hi hσ) := by
  have ⟨_, hcard, _, _⟩ := simplicialCone_finiteAbelianQuotient hi hσ
  rw [hσ.toIsToricCone.isRegularCone_iff_isSimplicial_and_coneMultiplicity_eq_one hi,
    and_iff_right hσ.isSimplicial, ← hcard, Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

/-- A simplicial toric cone is regular iff its orbifold stabilizer is `⊥`. -/
theorem isRegularCone_iff_orbifoldStabilizer_eq_bot (hi : IsIntegralLattice i)
    (hσ : IsSimplicialCone i σ) :
    IsRegularCone i σ ↔ simplicialConeOrbifoldStabilizer hi hσ = ⊥ := by
  rw [isRegularCone_iff_subsingleton_simplicialConeOrbifoldGroup hi hσ]
  have e : simplicialConeOrbifoldGroup hi hσ ≃ simplicialConeOrbifoldStabilizer hi hσ :=
    Multiplicative.ofAdd.trans (simplicialConeOrbifoldStabilizerEquiv hi hσ).toEquiv
  rw [e.subsingleton_congr]
  exact ⟨fun _ ↦ eq_bot_iff.2 fun x hx ↦ Subgroup.mem_bot.2 (congrArg Subtype.val
    (Subsingleton.elim (⟨x, hx⟩ : simplicialConeOrbifoldStabilizer hi hσ) 1)), fun h ↦ by
    rw [h]
    exact ⟨fun x y ↦ Subtype.ext (by rw [Subgroup.mem_bot.1 x.2, Subgroup.mem_bot.1 y.2])⟩⟩

end SimplicialOrbifold

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

/-- For the quadric cone in `ℝ²`, the orbifold quotient group has order `2`. -/
theorem card_simplicialConeOrbifoldGroup_quadricCone :
    Nat.card (simplicialConeOrbifoldGroup (isIntegralLattice_intCast 2)
      isSimplicialCone_quadricCone) = 2 := by
  simpa [coneMultiplicity_quadricCone] using (simplicialCone_finiteAbelianQuotient
    (isIntegralLattice_intCast 2) isSimplicialCone_quadricCone).2.1

/-- For the quadric cone in `ℝ²`, the orbifold stabilizer has order `2`. -/
theorem card_simplicialConeOrbifoldStabilizer_quadricCone :
    Nat.card (simplicialConeOrbifoldStabilizer (isIntegralLattice_intCast 2)
      isSimplicialCone_quadricCone) = 2 := by
  simpa [coneMultiplicity_quadricCone] using (simplicialCone_finiteAbelianQuotient
    (isIntegralLattice_intCast 2) isSimplicialCone_quadricCone).2.2.2

/-- For the quadric cone in `ℝ²`, the orbifold stabilizer is nontrivial. -/
theorem nontrivial_simplicialConeOrbifoldStabilizer_quadricCone :
    Nontrivial (simplicialConeOrbifoldStabilizer (isIntegralLattice_intCast 2)
      isSimplicialCone_quadricCone) := by
  have _ := (simplicialCone_finiteAbelianQuotient (isIntegralLattice_intCast 2)
    isSimplicialCone_quadricCone).2.2.1
  rw [← Finite.one_lt_card_iff_nontrivial, card_simplicialConeOrbifoldStabilizer_quadricCone]
  decide

/-- For the zero cone in `ℝ¹`, the orbifold quotient group is trivial. -/
theorem subsingleton_simplicialConeOrbifoldGroup_bot_finOne :
    Subsingleton (simplicialConeOrbifoldGroup (isIntegralLattice_intCast 1)
      (isSimplicialCone_bot ((Int.castAddHom ℝ).compLeft (Fin 1)))) :=
  (isRegularCone_iff_subsingleton_simplicialConeOrbifoldGroup
    (isIntegralLattice_intCast 1) (isSimplicialCone_bot _)).1
    (isRegularCone_bot (isIntegralLattice_intCast 1))

/-- Explicit two-element generating family of the dual semigroup of the zero cone in `ℝ¹`. -/
noncomputable def finOneBotDualGenFamily :
    AddGeneratingFamily
      (dualSemigroup (isIntegralLattice_intCast 1) (⊥ : PointedCone ℝ (Fin 1 → ℝ))) 2 where
  toFun := ![⟨(LinearMap.proj (R := ℤ) 0).toAddMonoidHom, by simp⟩,
    ⟨-(LinearMap.proj (R := ℤ) 0).toAddMonoidHom, by simp⟩]
  spans := by
    rw [eq_top_iff]; rintro ⟨m, _⟩ _
    let e0 : (Fin 1 → ℤ) →+ ℤ := (LinearMap.proj (R := ℤ) 0).toAddMonoidHom
    let p : dualSemigroup (isIntegralLattice_intCast 1) (⊥ : PointedCone ℝ (Fin 1 → ℝ)) :=
      ⟨e0, by simp⟩
    let q : dualSemigroup (isIntegralLattice_intCast 1) (⊥ : PointedCone ℝ (Fin 1 → ℝ)) :=
      ⟨-e0, by simp⟩
    have hp : p ∈ AddSubmonoid.closure (Set.range (![p, q] : Fin 2 →
        dualSemigroup (isIntegralLattice_intCast 1) (⊥ : PointedCone ℝ (Fin 1 → ℝ)))) :=
      AddSubmonoid.subset_closure ⟨0, rfl⟩
    have hq : q ∈ AddSubmonoid.closure (Set.range (![p, q] : Fin 2 →
        dualSemigroup (isIntegralLattice_intCast 1) (⊥ : PointedCone ℝ (Fin 1 → ℝ)))) :=
      AddSubmonoid.subset_closure ⟨1, rfl⟩
    have hm : m = m (Pi.single 0 1) • e0 := by
      refine AddMonoidHom.ext fun v ↦ ?_
      have hv : v = v 0 • Pi.single 0 1 := by ext j; fin_cases j; simp
      conv_lhs => rw [hv, map_zsmul]
      simp [e0, mul_comm]
    rcases le_or_gt 0 (m (Pi.single 0 1)) with hk | hk
    · lift m (Pi.single 0 1) to ℕ using hk with k hk'
      exact (Subtype.ext (AddMonoidHom.ext fun v ↦ by
        simpa [p, ← hk'] using congrArg (fun f : (Fin 1 → ℤ) →+ ℤ ↦ f v) hm) :
        (⟨m, by simp⟩ : dualSemigroup (isIntegralLattice_intCast 1)
          (⊥ : PointedCone ℝ (Fin 1 → ℝ))) = k • p) ▸ nsmul_mem hp k
    · have hkneg : 0 ≤ -m (Pi.single 0 1) := by omega
      lift -m (Pi.single 0 1) to ℕ using hkneg with k hk'
      exact (Subtype.ext (AddMonoidHom.ext fun v ↦ by
        have : m (Pi.single 0 1) = -(k : ℤ) := by omega
        simpa [q, this] using congrArg (fun f : (Fin 1 → ℤ) →+ ℤ ↦ f v) hm) :
        (⟨m, by simp⟩ : dualSemigroup (isIntegralLattice_intCast 1)
          (⊥ : PointedCone ℝ (Fin 1 → ℝ))) = k • q) ▸ nsmul_mem hq k

/-- Concrete witness for `zeroConeOrbit_dense_in_affineCone` on `⊥ ⊆ ℝ¹`. -/
theorem dense_zeroConeOrbit_bot_finOne :
    let _ := affinePointTopology finOneBotDualGenFamily
    Dense (affineConeOrbit (isIntegralLattice_intCast 1)
      (⊥ : (⊥ : PointedCone ℝ (Fin 1 → ℝ)).Face)) :=
  zeroConeOrbit_dense_in_affineCone (isIntegralLattice_intCast 1)
    (isRegularCone_bot (isIntegralLattice_intCast 1)) finOneBotDualGenFamily

/-- Concrete witness for `isOpen_zeroConeOrbit_in_affineCone` on `⊥ ⊆ ℝ¹`. -/
theorem isOpen_zeroConeOrbit_bot_finOne :
    let _ := affinePointTopology finOneBotDualGenFamily
    IsOpen (affineConeOrbit (isIntegralLattice_intCast 1)
      (⊥ : (⊥ : PointedCone ℝ (Fin 1 → ℝ)).Face)) :=
  isOpen_zeroConeOrbit_in_affineCone (isIntegralLattice_intCast 1)
    (isRegularCone_bot (isIntegralLattice_intCast 1)) finOneBotDualGenFamily

/-- Concrete witness for `zeroConeGagaTorusGroupIso` on `⊥ ⊆ ℝ¹`. -/
noncomputable def zeroConeGagaTorusGroupIsoFinOne :
    let _ := zeroConeAlgebraicCommGroup (isIntegralLattice_intCast 1)
    let _ := zeroConeAnalyticCommGroup (isIntegralLattice_intCast 1)
    (Fan.ofCone (isIntegralLattice_intCast 1)
      (isToricCone_bot ((Int.castAddHom ℝ).compLeft (Fin 1)))).AlgebraicComplexPoint ≃*
      (Fan.ofCone (isIntegralLattice_intCast 1)
        (isToricCone_bot ((Int.castAddHom ℝ).compLeft (Fin 1)))).analyticRealization
        (Fan.isRegular_ofCone (isIntegralLattice_intCast 1)
          (isRegularCone_bot (isIntegralLattice_intCast 1))) :=
  zeroConeGagaTorusGroupIso (isIntegralLattice_intCast 1)

/-- Concrete identity evaluation of `zeroConeGagaTorusGroupIsoFinOne`. -/
theorem zeroConeGagaTorusGroupIsoFinOne_one :
    let _ := zeroConeAlgebraicCommGroup (isIntegralLattice_intCast 1)
    let _ := zeroConeAnalyticCommGroup (isIntegralLattice_intCast 1)
    zeroConeGagaTorusGroupIsoFinOne 1 = 1 :=
  let _ := zeroConeAlgebraicCommGroup (isIntegralLattice_intCast 1)
  let _ := zeroConeAnalyticCommGroup (isIntegralLattice_intCast 1)
  map_one zeroConeGagaTorusGroupIsoFinOne

end Witnesses

end Geometry.ToricNewtonFanInterop
