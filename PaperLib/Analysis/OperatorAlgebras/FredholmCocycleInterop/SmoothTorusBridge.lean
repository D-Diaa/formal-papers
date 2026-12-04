module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.IndexPairing.FredholmIndex
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusRepresentation.GaugeAction
public import TauCeti.NoncommutativeGeometry.SmoothTorus.ContinuousCocycle
public import TauCeti.RingTheory.CyclicCohomology.EvenPairing.Basic
public import TauCeti.RingTheory.CyclicCohomology.OddPairing.Basic

import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusRepresentation.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Lie.Derivation.Basic
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.NoncommutativeGeometry.FredholmModule.Basic
import TauCeti.NoncommutativeGeometry.SmoothTorus.Basic
import TauCeti.NoncommutativeGeometry.SmoothTorus.Derivation
import TauCeti.NoncommutativeGeometry.SmoothTorus.Topology
import TauCeti.RingTheory.CyclicCohomology.Cochain
import TauCeti.RingTheory.CyclicCohomology.Cohomology
import TauCeti.RingTheory.CyclicCohomology.Continuous.Basic
import TauCeti.RingTheory.CyclicCohomology.Continuous.Cohomology
import TauCeti.RingTheory.CyclicCohomology.Derivation

/-!
# Fredholm Module Stability, Canonical Trace, and Connes Pairings on the Noncommutative Torus

This module connects `TauCeti.EvenFredholmModule` stability and chiral `indexPairing`
invariance (`FredholmIndex`) with the gauge-covariant left regular representation of
`TauCeti.SmoothNoncommutativeTorus` (`TorusRepresentation.GaugeAction`) and Connes' cyclic
pairings and cohomology (`SmoothTorus.ContinuousCocycle`, `OddPairing.Basic`, and
`EvenPairing.Basic`).

## Main declarations

* **Fredholm module pullback, stability, and index-pairing invariance**:
  - `RingTheory.CyclicBicomplexInterop.fredholmModuleComap`,
    `RingTheory.CyclicBicomplexInterop.evenFredholmModuleComap`, and
    `evenFredholmModuleComap_indexPairing`.
  - `RingTheory.CyclicBicomplexInterop.fredholmModule_conj_perturb_eq`,
    `RingTheory.CyclicBicomplexInterop.evenFredholmModule_conj_perturb_eq`,
    `RingTheory.CyclicBicomplexInterop.fredholmModule_ofRealPart_conj`,
    `RingTheory.CyclicBicomplexInterop.evenFredholmModule_ofRealPart_conj`.
  - `RingTheory.CyclicBicomplexInterop.fredholmModule_perturbed_indexPairing`: combined unitary
    conjugation and graded relatively compact perturbation invariance of `indexPairing`.
  - `RingTheory.CyclicBicomplexInterop.evenFredholmModule_indexPairing_orthogonal_add`:
    additivity of `indexPairing` on orthogonal projections under perturbation and conjugation.
* **Canonical trace, vacuum state, and cyclic `0`-cocycle bridge**:
  - `RingTheory.CyclicBicomplexInterop.smoothTorusTraceCochain`,
    `RingTheory.CyclicBicomplexInterop.smoothTorusContinuousTraceCocycle`,
    `RingTheory.CyclicBicomplexInterop.smoothTorus_canonicalTrace_hc0_ne_zero`,
    `RingTheory.CyclicBicomplexInterop.smoothTorus_canonicalTrace_evenPairing_one`.
  - `RingTheory.CyclicBicomplexInterop.smoothTorus_canonicalTrace_cyclicZeroCocycle`: full bridge
    identifying `trace θ` as a continuous cyclic `0`-cocycle, tracial, positive, faithful, and
    matching `vacuumState θ ∈ stateSpace (cstarSubalgebra θ)`.
* **Weyl relations, gauge covariance, and cyclic `1`- and `2`-cocycle pairings**:
  - `RingTheory.CyclicBicomplexInterop.smoothTorus_weylTwist_unitaryEquiv`: algebraic and
    Hilbert-space Weyl commutation relations, unitary gauge covariance, and trace/vacuum invariance.
  - `RingTheory.CyclicBicomplexInterop.smoothTorus_oddPairing_oddCocycle₁_weyl`,
    `RingTheory.CyclicBicomplexInterop.smoothTorus_oddPairing_oddCocycle₂_weyl`,
    `RingTheory.CyclicBicomplexInterop.smoothTorus_oddCocycles_linearIndependent`: exact
    Connes odd pairings and linear independence in `HC¹(𝒜_θ)`.
  - `RingTheory.CyclicBicomplexInterop.smoothTorus_fundamentalCocycle_apply_zpow`,
    `RingTheory.CyclicBicomplexInterop.smoothTorus_fundamentalCocycle_hc2_ne_zero`,
    `RingTheory.CyclicBicomplexInterop.smoothTorus_chernConnes_witness`.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press, 1994, Chapters III--IV.
* N. Higson and J. Roe, *Analytic K-Homology*, Oxford University Press, 2000, Chapter 8.
-/

public section
noncomputable section

open Complex ContinuousLinearMap TauCeti TauCeti.SmoothNoncommutativeTorus WeakDual
open scoped ComplexConjugate ComplexOrder ComplexStarModule FourierTransform InnerProductSpace
  lp

namespace RingTheory.CyclicBicomplexInterop

/-! ### 1. Fredholm Module Pullback, Stability, and Index Pairing Bridge -/

section FredholmStability

section Pullback
variable {A B C H H' : Type*}
  [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
  [NonUnitalNonAssocSemiring C] [Module ℂ C] [Star C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Contravariant pullback of an odd Fredholm module along a `ℂ`-linear `⋆`-homomorphism
`f : B →⋆ₙₐ[ℂ] A`. -/
def fredholmModuleComap (f : B →⋆ₙₐ[ℂ] A) (M : FredholmModule A H) : FredholmModule B H where
  rep := M.rep.comp f
  operator := M.operator
  isSelfAdjoint_operator := M.isSelfAdjoint_operator
  isCompactOperator_commutator b := M.isCompactOperator_commutator (f b)
  isCompactOperator_mul_self_sub_one_mul b := M.isCompactOperator_mul_self_sub_one_mul (f b)

/-- Definitional formula for the pulled-back representation `(fredholmModuleComap f M).rep`. -/
theorem fredholmModuleComap_rep (f : B →⋆ₙₐ[ℂ] A) (M : FredholmModule A H) :
    (fredholmModuleComap f M).rep = M.rep.comp f := by
  rw [fredholmModuleComap]

/-- Evaluation of the pulled-back representation at `b : B`. -/
@[simp, grind =] theorem fredholmModuleComap_rep_apply (f : B →⋆ₙₐ[ℂ] A)
    (M : FredholmModule A H) (b : B) :
    (fredholmModuleComap f M).rep b = M.rep (f b) := by
  rw [fredholmModuleComap_rep]; rfl

/-- The operator of a pulled-back odd Fredholm module agrees with `M.operator`. -/
@[simp, grind =] theorem fredholmModuleComap_operator (f : B →⋆ₙₐ[ℂ] A)
    (M : FredholmModule A H) :
    (fredholmModuleComap f M).operator = M.operator := by
  rw [fredholmModuleComap]

/-- Pulling back along the identity homomorphism preserves an odd Fredholm module. -/
@[simp] theorem fredholmModuleComap_id (M : FredholmModule A H) :
    fredholmModuleComap (NonUnitalStarAlgHom.id ℂ A) M = M := by
  ext1
  · ext1 a; simp
  · simp

/-- Contravariant functoriality of `fredholmModuleComap` under composition. -/
theorem fredholmModuleComap_comp (f : B →⋆ₙₐ[ℂ] A) (g : C →⋆ₙₐ[ℂ] B)
    (M : FredholmModule A H) :
    fredholmModuleComap (f.comp g) M = fredholmModuleComap g (fredholmModuleComap f M) := by
  ext1
  · ext1 c; simp
  · simp

/-- Pullback commutes with unitary conjugation of odd Fredholm modules. -/
theorem fredholmModuleComap_conj (f : B →⋆ₙₐ[ℂ] A) (M : FredholmModule A H)
    (U : H ≃ₗᵢ[ℂ] H') :
    fredholmModuleComap f (M.conj U) = (fredholmModuleComap f M).conj U := by
  ext1
  · ext1 b; simp
  · simp

/-- Pullback commutes with relatively compact perturbations of odd Fredholm modules. -/
theorem fredholmModuleComap_perturb (f : B →⋆ₙₐ[ℂ] A) (M : FredholmModule A H)
    (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a)) :
    fredholmModuleComap f (M.perturb K hK hKc) =
      (fredholmModuleComap f M).perturb K hK
        (fun b ↦ by rw [fredholmModuleComap_rep_apply]; exact hKc (f b)) := by
  ext1
  · ext1 b; simp
  · simp

/-- Contravariant pullback of an even Fredholm module along a `ℂ`-linear `⋆`-homomorphism
`f : B →⋆ₙₐ[ℂ] A`. -/
def evenFredholmModuleComap (f : B →⋆ₙₐ[ℂ] A) (M : EvenFredholmModule A H) :
    EvenFredholmModule B H where
  toFredholmModule := fredholmModuleComap f M.toFredholmModule
  grading := M.grading
  isSelfAdjoint_grading := M.isSelfAdjoint_grading
  grading_mul_grading := M.grading_mul_grading
  commute_grading_rep b := M.commute_grading_rep (f b)
  grading_mul_operator := M.grading_mul_operator

/-- Underlying odd module of `evenFredholmModuleComap f M`. -/
@[simp, grind =] theorem evenFredholmModuleComap_toFredholmModule (f : B →⋆ₙₐ[ℂ] A)
    (M : EvenFredholmModule A H) :
    (evenFredholmModuleComap f M).toFredholmModule =
      fredholmModuleComap f M.toFredholmModule := by
  rw [evenFredholmModuleComap]

/-- The grading operator is unchanged by `evenFredholmModuleComap`. -/
@[simp, grind =] theorem evenFredholmModuleComap_grading (f : B →⋆ₙₐ[ℂ] A)
    (M : EvenFredholmModule A H) :
    (evenFredholmModuleComap f M).grading = M.grading := by
  rw [evenFredholmModuleComap]

/-- Pulling back along the identity homomorphism preserves an even Fredholm module. -/
@[simp] theorem evenFredholmModuleComap_id (M : EvenFredholmModule A H) :
    evenFredholmModuleComap (NonUnitalStarAlgHom.id ℂ A) M = M := by
  ext1
  · ext1 a; simp
  · simp
  · simp

/-- Contravariant functoriality of `evenFredholmModuleComap` under composition. -/
theorem evenFredholmModuleComap_comp (f : B →⋆ₙₐ[ℂ] A) (g : C →⋆ₙₐ[ℂ] B)
    (M : EvenFredholmModule A H) :
    evenFredholmModuleComap (f.comp g) M =
      evenFredholmModuleComap g (evenFredholmModuleComap f M) := by
  ext1
  · ext1 c; simp
  · simp
  · simp

/-- Pullback commutes with unitary conjugation of even Fredholm modules. -/
theorem evenFredholmModuleComap_conj (f : B →⋆ₙₐ[ℂ] A) (M : EvenFredholmModule A H)
    (U : H ≃ₗᵢ[ℂ] H') :
    evenFredholmModuleComap f (M.conj U) = (evenFredholmModuleComap f M).conj U := by
  ext1
  · ext1 b; simp
  · simp
  · simp

/-- Pullback commutes with graded relatively compact perturbations of even Fredholm modules. -/
theorem evenFredholmModuleComap_perturb (f : B →⋆ₙₐ[ℂ] A) (M : EvenFredholmModule A H)
    (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a))
    (hγK : M.grading * K = -(K * M.grading)) :
    evenFredholmModuleComap f (M.perturb K hK hKc hγK) =
      (evenFredholmModuleComap f M).perturb K hK
        (fun b ↦ by
          rw [evenFredholmModuleComap_toFredholmModule, fredholmModuleComap_rep_apply]
          exact hKc (f b))
        (by rw [evenFredholmModuleComap_grading]; exact hγK) := by
  ext1
  · ext1 b; simp
  · simp
  · simp

/-- **Functoriality of the chiral index pairing**: pulling back an even Fredholm module along
`f : B →⋆ₙₐ[ℂ] A` satisfies `(evenFredholmModuleComap f M).indexPairing e =
  M.indexPairing (f e)`. -/
@[simp] theorem evenFredholmModuleComap_indexPairing (f : B →⋆ₙₐ[ℂ] A)
    (M : EvenFredholmModule A H) (e : B) :
    (evenFredholmModuleComap f M).indexPairing e = M.indexPairing (f e) := by
  let Mf := evenFredholmModuleComap f M
  have hrep : Mf.rep e = M.rep (f e) := by
    rw [evenFredholmModuleComap_toFredholmModule, fredholmModuleComap_rep_apply]
  have hop : Mf.operator = M.operator := by
    rw [evenFredholmModuleComap_toFredholmModule, fredholmModuleComap_operator]
  have hpos : Mf.posProj = M.posProj := by
    rw [EvenFredholmModule.posProj_def, EvenFredholmModule.posProj_def,
      evenFredholmModuleComap_grading]
  have hneg : Mf.negProj = M.negProj := by
    rw [EvenFredholmModule.negProj_def, EvenFredholmModule.negProj_def,
      evenFredholmModuleComap_grading]
  have hpPos : Mf.projPos e = M.projPos (f e) := by
    rw [EvenFredholmModule.projPos_def, EvenFredholmModule.projPos_def, hrep, hpos]
  have hpNeg : Mf.projNeg e = M.projNeg (f e) := by
    rw [EvenFredholmModule.projNeg_def, EvenFredholmModule.projNeg_def, hrep, hneg]
  have hPos : Mf.chiralSubspacePos e = M.chiralSubspacePos (f e) := by
    rw [EvenFredholmModule.chiralSubspacePos_def, EvenFredholmModule.chiralSubspacePos_def, hpPos]
  have hNeg : Mf.chiralSubspaceNeg e = M.chiralSubspaceNeg (f e) := by
    rw [EvenFredholmModule.chiralSubspaceNeg_def, EvenFredholmModule.chiralSubspaceNeg_def, hpNeg]
  let ePos := (LinearIsometryEquiv.ofEq _ _ hPos).toContinuousLinearEquiv
  let eNeg := (LinearIsometryEquiv.ofEq _ _ hNeg).toContinuousLinearEquiv
  have hconj : (eNeg : _ →L[ℂ] _) ∘L Mf.chiralCompressionPos e ∘L (ePos.symm : _ →L[ℂ] _) =
      M.chiralCompressionPos (f e) := by
    ext ξ
    have hNeg_coe (u : Mf.chiralSubspaceNeg e) : (eNeg u : H) = u := rfl
    have hPos_coe (v : M.chiralSubspacePos (f e)) : (ePos.symm v : H) = v := rfl
    rw [comp_apply, comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      hNeg_coe, EvenFredholmModule.coe_chiralCompressionPos_apply,
      EvenFredholmModule.coe_chiralCompressionPos_apply, hPos_coe, hpNeg, hop]
  have hidx := congr_arg ContinuousLinearMap.index hconj
  rw [index_equiv_comp, index_comp_equiv] at hidx
  simpa only [EvenFredholmModule.indexPairing_def] using hidx

end Pullback

section PerturbConjAndRealPart
variable {A B H H' : Type*}
  [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

private theorem conjStarAlgEquiv_realPart (U : H ≃ₗᵢ[ℂ] H') (F : H →L[ℂ] H) :
    U.conjStarAlgEquiv (ℜ F) = (ℜ (U.conjStarAlgEquiv F) : H' →L[ℂ] H') := by
  rw [realPart_apply_coe, realPart_apply_coe, ← Complex.coe_smul (2⁻¹ : ℝ),
    ← Complex.coe_smul (2⁻¹ : ℝ), map_smul, map_add, map_star]

/-- **Commutation of perturbation and unitary conjugation (odd modules)**:
`(M.perturb K hK hKc).conj U = (M.conj U).perturb (U.conjStarAlgEquiv K) ...`. -/
theorem fredholmModule_conj_perturb_eq (M : FredholmModule A H) (U : H ≃ₗᵢ[ℂ] H')
    (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a)) :
    (M.perturb K hK hKc).conj U =
      (M.conj U).perturb (U.conjStarAlgEquiv K) (hK.map U.conjStarAlgEquiv)
        (fun a ↦ by
          rw [FredholmModule.conj_rep_apply, ← map_mul]
          exact (hKc a).conjStarAlgEquiv U) := by
  ext1
  · ext1 a; simp
  · simp [FredholmModule.conj_operator, FredholmModule.perturb_operator, map_add]

/-- **Commutation of graded perturbation and unitary conjugation (even modules)**:
`(M.perturb K hK hKc hγK).conj U = (M.conj U).perturb (U.conjStarAlgEquiv K) ...`. -/
theorem evenFredholmModule_conj_perturb_eq (M : EvenFredholmModule A H) (U : H ≃ₗᵢ[ℂ] H')
    (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a))
    (hγK : M.grading * K = -(K * M.grading)) :
    (M.perturb K hK hKc hγK).conj U =
      (M.conj U).perturb (U.conjStarAlgEquiv K) (hK.map U.conjStarAlgEquiv)
        (fun a ↦ by
          rw [EvenFredholmModule.conj_toFredholmModule, FredholmModule.conj_rep_apply, ← map_mul]
          exact (hKc a).conjStarAlgEquiv U)
        (by
          rw [EvenFredholmModule.conj_grading, ← map_mul, hγK, map_neg, map_mul]) := by
  ext1
  · ext1 a; simp
  · simp [EvenFredholmModule.conj_toFredholmModule, EvenFredholmModule.perturb_toFredholmModule,
      FredholmModule.conj_operator, FredholmModule.perturb_operator, map_add]
  · simp

/-- Explicit commutator stability for a unitary conjugate of a relatively compact perturbation. -/
theorem fredholmModule_perturb_conj_commutator (M : FredholmModule A H) (U : H ≃ₗᵢ[ℂ] H')
    (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a)) (a : A) :
    IsCompactOperator ⇑(U.conjStarAlgEquiv (M.operator + K) * U.conjStarAlgEquiv (M.rep a) -
      U.conjStarAlgEquiv (M.rep a) * U.conjStarAlgEquiv (M.operator + K)) := by
  simpa only [FredholmModule.conj_rep_apply, FredholmModule.conj_operator,
    FredholmModule.perturb_rep, FredholmModule.perturb_operator] using
    ((M.perturb K hK hKc).conj U).isCompactOperator_commutator a

/-- Explicit defect stability for a unitary conjugate of a relatively compact perturbation. -/
theorem fredholmModule_perturb_conj_defect (M : FredholmModule A H) (U : H ≃ₗᵢ[ℂ] H')
    (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a)) (a : A) :
    IsCompactOperator ⇑((U.conjStarAlgEquiv (M.operator + K) *
      U.conjStarAlgEquiv (M.operator + K) - 1) * U.conjStarAlgEquiv (M.rep a)) := by
  simpa only [FredholmModule.conj_rep_apply, FredholmModule.conj_operator,
    FredholmModule.perturb_rep, FredholmModule.perturb_operator] using
    ((M.perturb K hK hKc).conj U).isCompactOperator_mul_self_sub_one_mul a

/-- Unitary conjugation of `FredholmModule.ofRealPart` coincides with `ofRealPart` applied to the
unitarily conjugated representation and operator. -/
theorem fredholmModule_ofRealPart_conj (ρ : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (F : H →L[ℂ] H)
    (hc : ∀ a, IsCompactOperator ⇑(F * ρ a - ρ a * F))
    (hs : ∀ a, IsCompactOperator ⇑((F * F - 1) * ρ a))
    (hskew : ∀ a, IsCompactOperator ⇑((F - star F) * ρ a))
    (U : H ≃ₗᵢ[ℂ] H') :
    (FredholmModule.ofRealPart ρ F hc hs hskew).conj U =
      FredholmModule.ofRealPart ((NonUnitalStarAlgHom.ofClass U.conjStarAlgEquiv).comp ρ)
        (U.conjStarAlgEquiv F)
        (fun a ↦ by
          simpa only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass, ← map_mul,
            ← map_sub] using (hc a).conjStarAlgEquiv U)
        (fun a ↦ by
          simpa only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass, ← map_mul,
            ← map_sub, ← map_one U.conjStarAlgEquiv] using (hs a).conjStarAlgEquiv U)
        (fun a ↦ by
          simpa only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass, ← map_star,
            ← map_sub, ← map_mul] using (hskew a).conjStarAlgEquiv U) := by
  ext1
  · ext1 a; simp
  · simp [FredholmModule.conj_operator, FredholmModule.ofRealPart_operator,
      conjStarAlgEquiv_realPart]

/-- Unitary conjugation of `EvenFredholmModule.ofRealPart` coincides with `ofRealPart` applied to
the unitarily conjugated representation, operator, and grading. -/
theorem evenFredholmModule_ofRealPart_conj (ρ : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (F : H →L[ℂ] H)
    (hc : ∀ a, IsCompactOperator ⇑(F * ρ a - ρ a * F))
    (hs : ∀ a, IsCompactOperator ⇑((F * F - 1) * ρ a))
    (hskew : ∀ a, IsCompactOperator ⇑((F - star F) * ρ a))
    (γ : H →L[ℂ] H) (hγ : IsSelfAdjoint γ) (hγγ : γ * γ = 1)
    (hγπ : ∀ a, Commute γ (ρ a)) (hγF : γ * F = -(F * γ)) (U : H ≃ₗᵢ[ℂ] H') :
    (EvenFredholmModule.ofRealPart ρ F hc hs hskew γ hγ hγγ hγπ hγF).conj U =
      EvenFredholmModule.ofRealPart ((NonUnitalStarAlgHom.ofClass U.conjStarAlgEquiv).comp ρ)
        (U.conjStarAlgEquiv F)
        (fun a ↦ by
          simpa only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass, ← map_mul,
            ← map_sub] using (hc a).conjStarAlgEquiv U)
        (fun a ↦ by
          simpa only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass, ← map_mul,
            ← map_sub, ← map_one U.conjStarAlgEquiv] using (hs a).conjStarAlgEquiv U)
        (fun a ↦ by
          simpa only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass, ← map_star,
            ← map_sub, ← map_mul] using (hskew a).conjStarAlgEquiv U)
        (U.conjStarAlgEquiv γ) (hγ.map U.conjStarAlgEquiv)
        (by rw [← map_mul, hγγ, map_one])
        (fun a ↦ by
          simpa only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass] using
            (hγπ a).map U.conjStarAlgEquiv)
        (by rw [← map_mul, hγF, map_neg, map_mul]) := by
  ext1
  · ext1 a; simp
  · simp [EvenFredholmModule.conj_toFredholmModule, EvenFredholmModule.ofRealPart_toFredholmModule,
      FredholmModule.conj_operator, FredholmModule.ofRealPart_operator, conjStarAlgEquiv_realPart]
  · simp

/-- Pullback of `FredholmModule.ofRealPart` along `f : B →⋆ₙₐ[ℂ] A`. -/
theorem fredholmModuleComap_ofRealPart (f : B →⋆ₙₐ[ℂ] A) (ρ : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (F : H →L[ℂ] H) (hc : ∀ a, IsCompactOperator ⇑(F * ρ a - ρ a * F))
    (hs : ∀ a, IsCompactOperator ⇑((F * F - 1) * ρ a))
    (hskew : ∀ a, IsCompactOperator ⇑((F - star F) * ρ a)) :
    fredholmModuleComap f (FredholmModule.ofRealPart ρ F hc hs hskew) =
      FredholmModule.ofRealPart (ρ.comp f) F (fun b ↦ hc (f b)) (fun b ↦ hs (f b))
        (fun b ↦ hskew (f b)) := by
  ext1
  · rw [fredholmModuleComap_rep, FredholmModule.ofRealPart_rep]
    exact (FredholmModule.ofRealPart_rep (ρ.comp f) F _ _ _).symm
  · rw [fredholmModuleComap_operator, FredholmModule.ofRealPart_operator]
    exact (FredholmModule.ofRealPart_operator (ρ.comp f) F _ _ _).symm

/-- Combined pullback and unitary-conjugation stability of commutator compactness, defect
compactness, and self-adjointness when replacing `F` by its real part `ℜ F` and adding a
relatively compact self-adjoint perturbation `K`. -/
theorem fredholmModule_ofRealPart_stability (f : B →⋆ₙₐ[ℂ] A) (ρ : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (F : H →L[ℂ] H) (hc : ∀ a, IsCompactOperator ⇑(F * ρ a - ρ a * F))
    (hs : ∀ a, IsCompactOperator ⇑((F * F - 1) * ρ a))
    (hskew : ∀ a, IsCompactOperator ⇑((F - star F) * ρ a))
    (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * ρ a)) (U : H ≃ₗᵢ[ℂ] H') :
    let M := ((fredholmModuleComap f (FredholmModule.ofRealPart ρ F hc hs hskew)).perturb K hK
      (fun b ↦ by
        rw [fredholmModuleComap_rep_apply, FredholmModule.ofRealPart_rep]
        exact hKc (f b))).conj U
    IsSelfAdjoint M.operator ∧
      (∀ b, IsCompactOperator ⇑(M.operator * M.rep b - M.rep b * M.operator)) ∧
      (∀ b, IsCompactOperator ⇑((M.operator * M.operator - 1) * M.rep b)) := by
  intro M
  exact ⟨M.isSelfAdjoint_operator, M.isCompactOperator_commutator,
    M.isCompactOperator_mul_self_sub_one_mul⟩

/-- **Combined unitary conjugation and graded compact perturbation invariance of `indexPairing`**:
for any even Fredholm module `M`, unitary `U : H ≃ₗᵢ[ℂ] H'`, self-adjoint graded relatively
compact perturbation `K`, and self-adjoint projection `e : A`,
`((M.perturb K hK hKc hγK).conj U).indexPairing e = M.indexPairing e`. -/
theorem fredholmModule_perturbed_indexPairing (M : EvenFredholmModule A H) (U : H ≃ₗᵢ[ℂ] H')
    (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a))
    (hγK : M.grading * K = -(K * M.grading)) {e : A} (he : IsStarProjection e) :
    ((M.perturb K hK hKc hγK).conj U).indexPairing e = M.indexPairing e := by
  rw [EvenFredholmModule.indexPairing_conj, M.indexPairing_perturb K hK hKc hγK he]

/-- Bundled stability of commutator compactness, defect compactness, self-adjointness, pullback
compatibility, and chiral index pairing invariance under graded relatively compact perturbation and
unitary conjugation. -/
theorem fredholmModule_perturbed_stability (f : B →⋆ₙₐ[ℂ] A) (M : EvenFredholmModule A H)
    (U : H ≃ₗᵢ[ℂ] H') (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a))
    (hγK : M.grading * K = -(K * M.grading)) :
    let M' := ((evenFredholmModuleComap f M).perturb K hK
      (fun b ↦ by
        rw [evenFredholmModuleComap_toFredholmModule, fredholmModuleComap_rep_apply]
        exact hKc (f b))
      (by rw [evenFredholmModuleComap_grading]; exact hγK)).conj U
    IsSelfAdjoint M'.operator ∧
      (∀ b, IsCompactOperator ⇑(M'.operator * M'.rep b - M'.rep b * M'.operator)) ∧
      (∀ b, IsCompactOperator ⇑((M'.operator * M'.operator - 1) * M'.rep b)) ∧
      (∀ {e : B}, IsStarProjection e → M'.indexPairing e = M.indexPairing (f e)) := by
  intro M'
  refine ⟨M'.isSelfAdjoint_operator, M'.isCompactOperator_commutator,
    M'.isCompactOperator_mul_self_sub_one_mul, fun {e} he ↦ ?_⟩
  rw [fredholmModule_perturbed_indexPairing (evenFredholmModuleComap f M) U K hK
    (fun b ↦ by
      rw [evenFredholmModuleComap_toFredholmModule, fredholmModuleComap_rep_apply]
      exact hKc (f b))
    (by rw [evenFredholmModuleComap_grading]; exact hγK) he,
    evenFredholmModuleComap_indexPairing]

end PerturbConjAndRealPart

section OrthogonalAdditivity
variable {A H H' : Type*}
  [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Additivity of `indexPairing` on orthogonal star projections under graded relatively compact
perturbation. -/
theorem evenFredholmModule_indexPairing_perturb_add (M : EvenFredholmModule A H)
    (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a))
    (hγK : M.grading * K = -(K * M.grading))
    {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0) :
    (M.perturb K hK hKc hγK).indexPairing (e + f) = M.indexPairing e + M.indexPairing f := by
  rw [M.indexPairing_perturb K hK hKc hγK (he.add hf hef), M.indexPairing_add he hf hef]

/-- Combined additivity and invariance of `indexPairing` on orthogonal star projections under graded
relatively compact perturbation and unitary conjugation. -/
theorem evenFredholmModule_indexPairing_orthogonal_add (M : EvenFredholmModule A H)
    (U : H ≃ₗᵢ[ℂ] H') (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a))
    (hγK : M.grading * K = -(K * M.grading))
    {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0) :
    ((M.perturb K hK hKc hγK).conj U).indexPairing (e + f) =
      M.indexPairing e + M.indexPairing f := by
  rw [fredholmModule_perturbed_indexPairing M U K hK hKc hγK (he.add hf hef),
    M.indexPairing_add he hf hef]

end OrthogonalAdditivity

end FredholmStability

/-! ### 2. Smooth Noncommutative Torus Trace, State Space, and Cyclic `0`-Cocycle Bridge -/

section TraceAndStateSpace

/-- The canonical trace `trace θ` viewed as a cyclic `0`-cocycle on
`TauCeti.SmoothNoncommutativeTorus θ`. -/
def smoothTorusTraceCochain (θ : ℝ) :
    cyclicCocycles ℂ (SmoothNoncommutativeTorus θ) ℂ 0 :=
  ⟨⟨MultilinearMap.ofSubsingleton (RingHom.id ℂ) (SmoothNoncommutativeTorus θ) ℂ (0 : Fin 1)
      (trace θ), by
    rw [cyclicCochains_zero]; exact Submodule.mem_top⟩,
    (mem_cyclicCocycles_zero_iff ℂ (SmoothNoncommutativeTorus θ) ℂ).2 fun x y ↦ by
      simp only [MultilinearMap.ofSubsingleton_apply_apply]
      exact trace_mul_comm x y⟩

/-- Definitional formula for the multilinear map underlying `smoothTorusTraceCochain θ`. -/
theorem smoothTorusTraceCochain_def (θ : ℝ) :
    ((smoothTorusTraceCochain θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 0) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ SmoothNoncommutativeTorus θ) ℂ) =
      MultilinearMap.ofSubsingleton (RingHom.id ℂ) (SmoothNoncommutativeTorus θ) ℂ (0 : Fin 1)
        (trace θ) := by
  rw [smoothTorusTraceCochain]

/-- Evaluation of `smoothTorusTraceCochain θ` on a `1`-tuple `a : Fin 1 → 𝒜_θ`. -/
@[simp, grind =] theorem smoothTorusTraceCochain_apply (θ : ℝ)
    (a : Fin 1 → SmoothNoncommutativeTorus θ) :
    ((smoothTorusTraceCochain θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 0) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ SmoothNoncommutativeTorus θ) ℂ) a =
      trace θ (a 0) := by
  rw [smoothTorusTraceCochain_def, MultilinearMap.ofSubsingleton_apply_apply]

/-- `smoothTorusTraceCochain θ` is a Hochschild `0`-cocycle. -/
theorem hochschildCoboundary_smoothTorusTraceCochain (θ : ℝ) :
    hochschildCoboundary ℂ (SmoothNoncommutativeTorus θ) ℂ 0
      (smoothTorusTraceCochain θ).1.1 = 0 :=
  (mem_cyclicCocycles_iff ℂ (SmoothNoncommutativeTorus θ) ℂ).1 (smoothTorusTraceCochain θ).2

/-- Joint continuity of `smoothTorusTraceCochain θ` in the Fréchet topology on `𝒜_θ`. -/
@[fun_prop] theorem continuous_smoothTorusTraceCochain (θ : ℝ) :
    Continuous ((smoothTorusTraceCochain θ).1 :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ SmoothNoncommutativeTorus θ) ℂ) :=
  (continuous_congr fun a ↦ (smoothTorusTraceCochain_apply θ a).symm).1
    (continuous_trace.comp (continuous_apply (0 : Fin 1)))

/-- The canonical trace viewed as a continuous cyclic `0`-cocycle on
`TauCeti.SmoothNoncommutativeTorus θ`. -/
def smoothTorusContinuousTraceCocycle (θ : ℝ) :
    continuousCyclicCocycles ℂ (SmoothNoncommutativeTorus θ) ℂ 0 :=
  cyclicCocycles.toContinuous (smoothTorusTraceCochain θ) (continuous_smoothTorusTraceCochain θ)

/-- Evaluation of `smoothTorusContinuousTraceCocycle θ` on a `1`-tuple `a : Fin 1 → 𝒜_θ`. -/
@[simp, grind =] theorem smoothTorusContinuousTraceCocycle_apply (θ : ℝ)
    (a : Fin 1 → SmoothNoncommutativeTorus θ) :
    (smoothTorusContinuousTraceCocycle θ).1.1 a = trace θ (a 0) := by
  rw [smoothTorusContinuousTraceCocycle, cyclicCocycles.toContinuous_apply,
    smoothTorusTraceCochain_apply]

/-- Positivity of the canonical trace: `0 ≤ trace θ (star a * a)` in the standard complex partial
order (`Complex.le_def`), equivalently `0 ≤ (trace θ (star a * a)).re` and imaginary part `0`. -/
theorem smoothTorus_trace_star_mul_self_nonneg (θ : ℝ) (a : SmoothNoncommutativeTorus θ) :
    (0 : ℂ) ≤ trace θ (star a * a) ∧
      0 ≤ (trace θ (star a * a)).re ∧ (trace θ (star a * a)).im = 0 := by
  have hpos : (0 : ℂ) ≤ trace θ (star a * a) := by
    rw [← vacuumState_toCStarSubalgebra, map_mul, map_star]
    exact map_nonneg_of_mem_stateSpace vacuumState_mem_stateSpace
      (star_mul_self_nonneg (toCStarSubalgebra θ a))
  exact ⟨hpos, (Complex.le_def.1 hpos).1, (Complex.le_def.1 hpos).2.symm⟩

/-- Non-vanishing of the canonical trace class in `HC⁰(𝒜_θ)`. -/
theorem smoothTorus_canonicalTrace_hc0_ne_zero (θ : ℝ) :
    cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 0
      (smoothTorusTraceCochain θ) ≠ 0 := by
  intro h
  rw [cyclicCohomology.mk_eq_zero_iff, cyclicCoboundaries_zero, Submodule.mem_bot] at h
  have hval := congrArg (fun φ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 0 ↦
    (φ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ SmoothNoncommutativeTorus θ) ℂ) fun _ ↦ 1) h
  simp [smoothTorusTraceCochain_apply] at hval

/-- Non-vanishing of the canonical trace class in continuous `HC⁰_cont(𝒜_θ)`. -/
theorem smoothTorus_continuousTrace_hc0_ne_zero (θ : ℝ) :
    continuousCyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 0
      (smoothTorusContinuousTraceCocycle θ) ≠ 0 := by
  intro h
  have h1 := congrArg (continuousCyclicCohomology.toCyclicCohomology ℂ
    (SmoothNoncommutativeTorus θ) ℂ 0) h
  rw [continuousCyclicCohomology.toCyclicCohomology_mk, map_zero] at h1
  have hsub : (⟨continuousCyclicCochains.toCyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 0
      (smoothTorusContinuousTraceCocycle θ).1,
      continuousCyclicCochains.toCyclicCochains_mem_cyclicCocycles
        (smoothTorusContinuousTraceCocycle θ).2⟩ :
      cyclicCocycles ℂ (SmoothNoncommutativeTorus θ) ℂ 0) = smoothTorusTraceCochain θ := by
    ext a
    simp [smoothTorusContinuousTraceCocycle_apply, smoothTorusTraceCochain_apply]
  rw [hsub] at h1
  exact smoothTorus_canonicalTrace_hc0_ne_zero θ h1

/-- Evaluation of `evenPairing` at the identity projection `1 : 𝒜_θ` on the canonical trace
class equals `1`. -/
@[simp] theorem smoothTorus_canonicalTrace_evenPairing_one (θ : ℝ) :
    cyclicCohomology.evenPairing (1 : SmoothNoncommutativeTorus θ) IsIdempotentElem.one 0
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 0 (smoothTorusTraceCochain θ)) =
      1 := by
  rw [cyclicCohomology.evenPairing_mk, smoothTorusTraceCochain_apply, trace_one]
  simp

/-- **Canonical trace, vacuum state, and cyclic `0`-cocycle bridge**:
`smoothTorusTraceCochain θ` evaluates to `trace θ`, is a continuous cyclic and Hochschild
`0`-cocycle representing a nonzero class in `HC⁰(𝒜_θ)` pairing to `1` on `[1]`, and coincides
via `toCStarSubalgebra θ` with the tracial, positive, faithful state
`vacuumState θ ∈ TauCeti.stateSpace (cstarSubalgebra θ)`. -/
theorem smoothTorus_canonicalTrace_cyclicZeroCocycle (θ : ℝ) :
    (∀ a : Fin 1 → SmoothNoncommutativeTorus θ,
      ((smoothTorusTraceCochain θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 0) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ SmoothNoncommutativeTorus θ) ℂ) a =
        trace θ (a 0)) ∧
    hochschildCoboundary ℂ (SmoothNoncommutativeTorus θ) ℂ 0
      (smoothTorusTraceCochain θ).1.1 = 0 ∧
    Continuous ((smoothTorusTraceCochain θ).1 :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ SmoothNoncommutativeTorus θ) ℂ) ∧
    cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 0 (smoothTorusTraceCochain θ) ≠ 0 ∧
    (∀ a : SmoothNoncommutativeTorus θ, vacuumState θ (toCStarSubalgebra θ a) = trace θ a) ∧
    vacuumState θ ∈ TauCeti.stateSpace (cstarSubalgebra θ) ∧
    (∀ a b : SmoothNoncommutativeTorus θ, trace θ (a * b) = trace θ (b * a)) ∧
    (∀ a : SmoothNoncommutativeTorus θ,
      (0 : ℂ) ≤ trace θ (star a * a) ∧ 0 ≤ (trace θ (star a * a)).re) ∧
    (∀ a : SmoothNoncommutativeTorus θ, trace θ (star a * a) = 0 ↔ a = 0) :=
  ⟨smoothTorusTraceCochain_apply θ, hochschildCoboundary_smoothTorusTraceCochain θ,
    continuous_smoothTorusTraceCochain θ, smoothTorus_canonicalTrace_hc0_ne_zero θ,
    vacuumState_toCStarSubalgebra, vacuumState_mem_stateSpace, trace_mul_comm,
    fun a ↦ ⟨(smoothTorus_trace_star_mul_self_nonneg θ a).1,
      (smoothTorus_trace_star_mul_self_nonneg θ a).2.1⟩,
    trace_star_mul_self_eq_zero_iff⟩

end TraceAndStateSpace

/-! ### 3. Weyl Relations, Gauge Covariance, and Cyclic `1`- and `2`-Cocycle Pairings -/

section WeylAndCyclicPairings

/-- General Weyl commutation law for monomials `single (m₁, n₁) c₁` and `single (m₂, n₂) c₂` in
`SmoothNoncommutativeTorus θ`. -/
theorem smoothTorus_single_mul_comm (θ : ℝ) (m₁ n₁ m₂ n₂ : ℤ) (c₁ c₂ : ℂ) :
    (single (m₁, n₁) c₁ * single (m₂, n₂) c₂ : SmoothNoncommutativeTorus θ) =
      (𝐞 (θ * ((n₁ * m₂ - m₁ * n₂ : ℤ) : ℝ)) : ℂ) •
        (single (m₂, n₂) c₂ * single (m₁, n₁) c₁) := by
  rw [single_mul_single, single_mul_single, smul_single, add_comm (m₁, n₁) (m₂, n₂)]
  congr 1
  have hphase : (𝐞 (θ * ((n₁ * m₂ - m₁ * n₂ : ℤ) : ℝ)) : ℂ) *
      (twist θ (m₂, n₂) (m₁, n₁) : ℂ) = (twist θ (m₁, n₁) (m₂, n₂) : ℂ) := by
    rw [twist_apply, twist_apply, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    push_cast
    ring
  rw [← hphase]
  ring

/-- General integer-power Weyl commutation relation
`U₂^n U₁^m = exp(2πiθ m n) U₁^m U₂^n` in `SmoothNoncommutativeTorus θ`. -/
theorem smoothTorus_U₂_zpow_mul_U₁_zpow (θ : ℝ) (m n : ℤ) :
    ((U₂ θ ^ n : unitary _) * (U₁ θ ^ m : unitary _) : SmoothNoncommutativeTorus θ) =
      (𝐞 (θ * ((m * n : ℤ) : ℝ)) : ℂ) •
        ((U₁ θ ^ m : unitary _) * (U₂ θ ^ n : unitary _)) := by
  rw [U₁_zpow_mul_U₂_zpow, coe_U₂_zpow, coe_U₁_zpow, single_mul_single, smul_single]
  simp [twist_apply, mul_comm m n]

/-- Generator Weyl commutation relation in the left regular representation on `ℓ²(ℤ × ℤ, ℂ)`. -/
theorem leftRegularRep_U₂_mul_U₁ (θ : ℝ) :
    leftRegularRep θ (U₂ θ) * leftRegularRep θ (U₁ θ) =
      (𝐞 θ : ℂ) • (leftRegularRep θ (U₁ θ) * leftRegularRep θ (U₂ θ)) := by
  rw [← map_mul, ← map_mul, ← map_smul, U₂_mul_U₁]

/-- General integer-power Weyl commutation relation in `leftRegularRep θ` on `ℓ²(ℤ × ℤ, ℂ)`. -/
theorem leftRegularRep_U₂_zpow_mul_U₁_zpow (θ : ℝ) (m n : ℤ) :
    leftRegularRep θ (U₂ θ ^ n : unitary _) * leftRegularRep θ (U₁ θ ^ m : unitary _) =
      (𝐞 (θ * ((m * n : ℤ) : ℝ)) : ℂ) •
        (leftRegularRep θ (U₁ θ ^ m : unitary _) * leftRegularRep θ (U₂ θ ^ n : unitary _)) := by
  rw [← map_mul, ← map_mul, ← map_smul, smoothTorus_U₂_zpow_mul_U₁_zpow]

/-- Action of a Weyl monomial `U₁^m U₂^n` in `leftRegularRep θ` on a coordinate vector
`lp.single 2 (p, q) d : ℓ²(ℤ × ℤ, ℂ)`. -/
theorem leftRegularRep_weyl_apply_single (θ : ℝ) (m n p q : ℤ) (d : ℂ) :
    leftRegularRep θ ((U₁ θ ^ m : unitary _) * (U₂ θ ^ n : unitary _))
      (lp.single 2 (p, q) d) =
      lp.single 2 (m + p, n + q) (d * (𝐞 (θ * ((n * p : ℤ) : ℝ)) : ℂ)) := by
  rw [U₁_zpow_mul_U₂_zpow, leftRegularRep_single_apply_single, twist_apply]
  simp [Prod.add_def]

/-- The canonical trace `trace θ` is invariant under every smooth gauge translation
`gaugeTranslate θ t`. -/
theorem smoothTorus_trace_gaugeTranslate (θ : ℝ) (t : ℝ × ℝ)
    (a : SmoothNoncommutativeTorus θ) :
    trace θ (gaugeTranslate θ t a) = trace θ a := by
  rw [trace_apply, trace_apply, coeff_gaugeTranslate]
  simp

/-- Each weighted `ℓ¹` seminorm is invariant under `gaugeTranslate θ t`. -/
theorem smoothTorus_seminorm_gaugeTranslate (θ : ℝ) (t : ℝ × ℝ) (k : ℕ)
    (a : SmoothNoncommutativeTorus θ) :
    seminorm θ k (gaugeTranslate θ t a) = seminorm θ k a := by
  rw [seminorm_apply, seminorm_apply]
  refine tsum_congr fun x ↦ ?_
  rw [coeff_gaugeTranslate, norm_mul, Circle.norm_coe, one_mul]

/-- Continuity of `gaugeTranslate θ t` in the Fréchet topology on `SmoothNoncommutativeTorus θ`. -/
theorem continuous_gaugeTranslate (θ : ℝ) (t : ℝ × ℝ) :
    Continuous (gaugeTranslate θ t) := by
  exact (withSeminorms θ).continuous_of_isBounded (withSeminorms θ)
    (gaugeTranslate θ t).toAlgEquiv.toLinearEquiv.toLinearMap
    (Seminorm.IsBounded.of_real fun k ↦ ⟨{k}, 1, fun a ↦ by
      simp [smoothTorus_seminorm_gaugeTranslate]⟩)

private theorem gaugeTranslate_comm_gaugeDerivation (θ : ℝ) (t : ℝ × ℝ) (ℓ : ℤ × ℤ →+ ℂ)
    (a : SmoothNoncommutativeTorus θ) :
    gaugeTranslate θ t ((gaugeDerivation θ ℓ : Module.End ℂ _) a) =
      (gaugeDerivation θ ℓ : Module.End ℂ _) (gaugeTranslate θ t a) := by
  ext x
  rw [coeff_gaugeTranslate, coeff_gaugeDerivation, coeff_gaugeDerivation, coeff_gaugeTranslate]
  ring

/-- `gaugeTranslate θ t` commutes with the first basic derivation `derivation₁ θ`. -/
theorem smoothTorus_gaugeTranslate_comm_derivation₁ (θ : ℝ) (t : ℝ × ℝ)
    (a : SmoothNoncommutativeTorus θ) :
    gaugeTranslate θ t ((derivation₁ θ : Module.End ℂ _) a) =
      (derivation₁ θ : Module.End ℂ _) (gaugeTranslate θ t a) := by
  rw [derivation₁_def]
  exact gaugeTranslate_comm_gaugeDerivation θ t _ a

/-- `gaugeTranslate θ t` commutes with the second basic derivation `derivation₂ θ`. -/
theorem smoothTorus_gaugeTranslate_comm_derivation₂ (θ : ℝ) (t : ℝ × ℝ)
    (a : SmoothNoncommutativeTorus θ) :
    gaugeTranslate θ t ((derivation₂ θ : Module.End ℂ _) a) =
      (derivation₂ θ : Module.End ℂ _) (gaugeTranslate θ t a) := by
  rw [derivation₂_def]
  exact gaugeTranslate_comm_gaugeDerivation θ t _ a

/-- Gauge invariance of `oddCocycle₁ θ` (cochain level and cyclic cohomology pullback). -/
theorem smoothTorus_oddCocycle₁_gaugeTranslate (θ : ℝ) (t : ℝ × ℝ) :
    (∀ a : Fin 2 → SmoothNoncommutativeTorus θ,
      ((oddCocycle₁ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ)
          (fun i ↦ gaugeTranslate θ t (a i)) =
      ((oddCocycle₁ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ) a) ∧
    cyclicCohomology.map ℂ ((gaugeTranslate θ t).toStarAlgHom.toNonUnitalStarAlgHom :
        SmoothNoncommutativeTorus θ →ₙₐ[ℂ] SmoothNoncommutativeTorus θ) 1
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₁ θ)) =
      cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₁ θ) := by
  have hco : ∀ a : Fin 2 → SmoothNoncommutativeTorus θ,
      ((oddCocycle₁ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ)
          (fun i ↦ gaugeTranslate θ t (a i)) =
      ((oddCocycle₁ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ) a := by
    intro a
    rw [coe_oddCocycle₁, traceDerivationCochain_apply, traceDerivationCochain_apply]
    rw [← smoothTorus_gaugeTranslate_comm_derivation₁, ← map_mul,
      smoothTorus_trace_gaugeTranslate]
  refine ⟨hco, ?_⟩
  rw [cyclicCohomology.map_mk]
  congr 1
  ext a
  rw [coe_cyclicCochainsMap_apply, MultilinearMap.compLinearMap_apply]
  exact hco a

/-- Gauge invariance of `oddCocycle₂ θ` (cochain level and cyclic cohomology pullback). -/
theorem smoothTorus_oddCocycle₂_gaugeTranslate (θ : ℝ) (t : ℝ × ℝ) :
    (∀ a : Fin 2 → SmoothNoncommutativeTorus θ,
      ((oddCocycle₂ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ)
          (fun i ↦ gaugeTranslate θ t (a i)) =
      ((oddCocycle₂ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ) a) ∧
    cyclicCohomology.map ℂ ((gaugeTranslate θ t).toStarAlgHom.toNonUnitalStarAlgHom :
        SmoothNoncommutativeTorus θ →ₙₐ[ℂ] SmoothNoncommutativeTorus θ) 1
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₂ θ)) =
      cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₂ θ) := by
  have hco : ∀ a : Fin 2 → SmoothNoncommutativeTorus θ,
      ((oddCocycle₂ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ)
          (fun i ↦ gaugeTranslate θ t (a i)) =
      ((oddCocycle₂ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ) a := by
    intro a
    rw [coe_oddCocycle₂, traceDerivationCochain_apply, traceDerivationCochain_apply]
    rw [← smoothTorus_gaugeTranslate_comm_derivation₂, ← map_mul,
      smoothTorus_trace_gaugeTranslate]
  refine ⟨hco, ?_⟩
  rw [cyclicCohomology.map_mk]
  congr 1
  ext a
  rw [coe_cyclicCochainsMap_apply, MultilinearMap.compLinearMap_apply]
  exact hco a

/-- Gauge invariance of `fundamentalCocycle θ` (cochain level, cyclic cohomology, and continuous
cyclic cohomology pullback). -/
theorem smoothTorus_fundamentalCocycle_gaugeTranslate (θ : ℝ) (t : ℝ × ℝ) :
    (∀ a : Fin 3 → SmoothNoncommutativeTorus θ,
      ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ)
          (fun i ↦ gaugeTranslate θ t (a i)) =
      ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ) a) ∧
    cyclicCohomology.map ℂ ((gaugeTranslate θ t).toStarAlgHom.toNonUnitalStarAlgHom :
        SmoothNoncommutativeTorus θ →ₙₐ[ℂ] SmoothNoncommutativeTorus θ) 2
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 2 (fundamentalCocycle θ)) =
      cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 2 (fundamentalCocycle θ) ∧
    continuousCyclicCohomology.map ℂ
      ((gaugeTranslate θ t).toStarAlgHom.toNonUnitalStarAlgHom :
        SmoothNoncommutativeTorus θ →ₙₐ[ℂ] SmoothNoncommutativeTorus θ)
      (continuous_gaugeTranslate θ t) 2
      (continuousCyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 2
        (continuousFundamentalCocycle θ)) =
      continuousCyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 2
        (continuousFundamentalCocycle θ) := by
  have hco : ∀ a : Fin 3 → SmoothNoncommutativeTorus θ,
      ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ)
          (fun i ↦ gaugeTranslate θ t (a i)) =
      ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ) a := by
    intro a
    rw [fundamentalCocycle_apply, fundamentalCocycle_apply]
    simp only [← smoothTorus_gaugeTranslate_comm_derivation₁,
      ← smoothTorus_gaugeTranslate_comm_derivation₂, ← map_mul, ← map_sub,
      smoothTorus_trace_gaugeTranslate]
  refine ⟨hco, ?_, ?_⟩
  · rw [cyclicCohomology.map_mk]
    congr 1
    ext a
    rw [coe_cyclicCochainsMap_apply, MultilinearMap.compLinearMap_apply]
    exact hco a
  · let f : SmoothNoncommutativeTorus θ →ₙₐ[ℂ] SmoothNoncommutativeTorus θ :=
      (gaugeTranslate θ t).toStarAlgHom.toNonUnitalStarAlgHom
    have hf : Continuous f := continuous_gaugeTranslate θ t
    change continuousCyclicCohomology.map ℂ f hf 2
      (continuousCyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 2
        (continuousFundamentalCocycle θ)) = _
    rw [continuousCyclicCohomology.map_mk]
    congr 1
    ext a
    simp only [coe_continuousCyclicCochainsMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, continuousFundamentalCocycle_apply]
    exact hco a

/-- **Weyl twist and unitary gauge equivalence bridge**: unites the algebraic Weyl relations in
`SmoothNoncommutativeTorus θ` with `leftRegularRep θ` on `ℓ²(ℤ × ℤ, ℂ)`, unitary conjugation by
`gaugeUnitary t`, `cstarGaugeAut θ t`, and gauge invariance of `trace θ` and `vacuumState θ`. -/
theorem smoothTorus_weylTwist_unitaryEquiv (θ : ℝ) :
    (U₂ θ * U₁ θ : SmoothNoncommutativeTorus θ) = (𝐞 θ : ℂ) • (U₁ θ * U₂ θ) ∧
    (∀ m n : ℤ,
      ((U₂ θ ^ n : unitary _) * (U₁ θ ^ m : unitary _) : SmoothNoncommutativeTorus θ) =
        (𝐞 (θ * ((m * n : ℤ) : ℝ)) : ℂ) •
          ((U₁ θ ^ m : unitary _) * (U₂ θ ^ n : unitary _))) ∧
    leftRegularRep θ (U₂ θ) * leftRegularRep θ (U₁ θ) =
      (𝐞 θ : ℂ) • (leftRegularRep θ (U₁ θ) * leftRegularRep θ (U₂ θ)) ∧
    (∀ m n : ℤ,
      leftRegularRep θ (U₂ θ ^ n : unitary _) * leftRegularRep θ (U₁ θ ^ m : unitary _) =
        (𝐞 (θ * ((m * n : ℤ) : ℝ)) : ℂ) •
          (leftRegularRep θ (U₁ θ ^ m : unitary _) * leftRegularRep θ (U₂ θ ^ n : unitary _))) ∧
    (∀ (t : ℝ × ℝ) (a : SmoothNoncommutativeTorus θ),
      (gaugeUnitary t).conjStarAlgEquiv (leftRegularRep θ a) =
        leftRegularRep θ (gaugeTranslate θ t a)) ∧
    (∀ (t : ℝ × ℝ) (a : SmoothNoncommutativeTorus θ),
      cstarGaugeAut θ t (toCStarSubalgebra θ a) = toCStarSubalgebra θ (gaugeTranslate θ t a)) ∧
    (∀ (t : ℝ × ℝ) (a : SmoothNoncommutativeTorus θ),
      trace θ (gaugeTranslate θ t a) = trace θ a) ∧
    (∀ (t : ℝ × ℝ) (T : cstarSubalgebra θ),
      vacuumState θ (cstarGaugeAut θ t T) = vacuumState θ T) :=
  ⟨U₂_mul_U₁, smoothTorus_U₂_zpow_mul_U₁_zpow θ, leftRegularRep_U₂_mul_U₁ θ,
    leftRegularRep_U₂_zpow_mul_U₁_zpow θ, conjStarAlgEquiv_gaugeUnitary_leftRegularRep,
    cstarGaugeAut_toCStarSubalgebra, smoothTorus_trace_gaugeTranslate θ,
    vacuumState_cstarGaugeAut⟩

/-- Evaluation of `oddCocycle₁ θ` on the quasi-inverse pair of a Weyl unitary `u = U₁^m U₂^n`. -/
theorem smoothTorus_oddCocycle₁_apply_zpow (θ : ℝ) (m n : ℤ) :
    ((oddCocycle₁ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ)
        ![star ((U₁ θ ^ m * U₂ θ ^ n : unitary (SmoothNoncommutativeTorus θ)) :
            SmoothNoncommutativeTorus θ) - 1,
          ((U₁ θ ^ m * U₂ θ ^ n : unitary (SmoothNoncommutativeTorus θ)) :
            SmoothNoncommutativeTorus θ) - 1] =
      2 * Real.pi * I * (m : ℂ) := by
  set u := ((U₁ θ ^ m * U₂ θ ^ n : unitary (SmoothNoncommutativeTorus θ)) :
    SmoothNoncommutativeTorus θ)
  have hd1 : (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (u - 1) =
      (2 * Real.pi * I * m) • u := by
    rw [map_sub, derivationLieAlgebra.apply_one_eq_zero, sub_zero]
    exact derivation₁_U₁_zpow_mul_U₂_zpow m n
  rw [coe_oddCocycle₁, traceDerivationCochain_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, hd1, mul_smul_comm, map_smul, sub_mul, one_mul,
    map_sub, Unitary.coe_star_mul_self, trace_one]
  dsimp only [u]
  rw [Submonoid.coe_mul, U₁_zpow_mul_U₂_zpow, trace_single, smul_eq_mul]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, mul_assoc]

/-- Evaluation of `oddCocycle₂ θ` on the quasi-inverse pair of a Weyl unitary `u = U₁^m U₂^n`. -/
theorem smoothTorus_oddCocycle₂_apply_zpow (θ : ℝ) (m n : ℤ) :
    ((oddCocycle₂ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ)
        ![star ((U₁ θ ^ m * U₂ θ ^ n : unitary (SmoothNoncommutativeTorus θ)) :
            SmoothNoncommutativeTorus θ) - 1,
          ((U₁ θ ^ m * U₂ θ ^ n : unitary (SmoothNoncommutativeTorus θ)) :
            SmoothNoncommutativeTorus θ) - 1] =
      2 * Real.pi * I * (n : ℂ) := by
  set u := ((U₁ θ ^ m * U₂ θ ^ n : unitary (SmoothNoncommutativeTorus θ)) :
    SmoothNoncommutativeTorus θ)
  have hd2 : (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (u - 1) =
      (2 * Real.pi * I * n) • u := by
    rw [map_sub, derivationLieAlgebra.apply_one_eq_zero, sub_zero]
    exact derivation₂_U₁_zpow_mul_U₂_zpow m n
  rw [coe_oddCocycle₂, traceDerivationCochain_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, hd2, mul_smul_comm, map_smul, sub_mul, one_mul,
    map_sub, Unitary.coe_star_mul_self, trace_one]
  dsimp only [u]
  rw [Submonoid.coe_mul, U₁_zpow_mul_U₂_zpow, trace_single, smul_eq_mul]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, mul_assoc]

private theorem oddPairing_prefactor_mul_two_pi_I :
    ((1 + Complex.I)⁻¹ * ((2 : ℂ) ^ (2 * 0 + 1))⁻¹ *
        ((Real.Gamma ((2 * 0 + 1 : ℝ) / 2 + 1) : ℂ))⁻¹) * (2 * Real.pi * I) =
      (1 + Complex.I) * Real.sqrt Real.pi := by
  have hgamma : Real.Gamma ((2 * (0 : ℕ) + 1 : ℝ) / 2 + 1) =
      (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (2 * (0 : ℕ) + 1 : ℝ) / 2 + 1 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h1i : (1 + Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2i : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by
    calc (1 + Complex.I) * (1 + Complex.I)
        = 1 + 2 * Complex.I + Complex.I * Complex.I := by ring
      _ = 2 * Complex.I := by rw [Complex.I_mul_I]; ring
  simp only [Nat.cast_zero] at hgamma
  rw [hgamma]
  push_cast
  have hsq : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt Real.pi_pos.le).symm
  rw [hsq]
  field_simp [h1i, hsqrt]
  rw [sq, h2i]
  ring

private theorem oddPairing_weyl_tuple {θ : ℝ} (u : unitary (SmoothNoncommutativeTorus θ)) :
    (fun k : Fin 2 ↦
      if Even (k : ℕ) then
        (((Unitary.toUnits u)⁻¹ : (SmoothNoncommutativeTorus θ)ˣ) :
          SmoothNoncommutativeTorus θ) - 1
      else ((Unitary.toUnits u : (SmoothNoncommutativeTorus θ)ˣ) : SmoothNoncommutativeTorus θ) -
        1) =
      ![star (u : SmoothNoncommutativeTorus θ) - 1, (u : SmoothNoncommutativeTorus θ) - 1] := by
  funext k
  fin_cases k
  · dsimp only [Fin.isValue, Fin.zero_eta, Fin.val_zero]
    simp only [Even.zero, ↓reduceIte]
    have hinv : (((Unitary.toUnits u)⁻¹ : (SmoothNoncommutativeTorus θ)ˣ) :
        SmoothNoncommutativeTorus θ) = star (u : SmoothNoncommutativeTorus θ) := by
      calc (((Unitary.toUnits u)⁻¹ : (SmoothNoncommutativeTorus θ)ˣ) :
            SmoothNoncommutativeTorus θ)
          = (((Unitary.toUnits u)⁻¹ : (SmoothNoncommutativeTorus θ)ˣ) :
              SmoothNoncommutativeTorus θ) *
              ((u : SmoothNoncommutativeTorus θ) * star (u : SmoothNoncommutativeTorus θ)) := by
                rw [← Unitary.coe_star, Unitary.coe_mul_star_self, mul_one]
        _ = ((((Unitary.toUnits u)⁻¹ * Unitary.toUnits u :
                (SmoothNoncommutativeTorus θ)ˣ) : SmoothNoncommutativeTorus θ)) *
              star (u : SmoothNoncommutativeTorus θ) := by
                rw [← mul_assoc, Units.val_mul]; rfl
        _ = star (u : SmoothNoncommutativeTorus θ) := by simp
    rw [hinv]
    rfl
  · simp

/-- Connes' odd pairing of `oddCocycle₁ θ` with the Weyl unitary `U₁^m U₂^n` equals
`(m : ℂ) * (1 + I) * Real.sqrt Real.pi`. -/
theorem smoothTorus_oddPairing_oddCocycle₁_weyl (θ : ℝ) (m n : ℤ) :
    cyclicCohomology.oddPairing
      (Unitary.toUnits ((U₁ θ ^ m : unitary _) * (U₂ θ ^ n : unitary _))) 0
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₁ θ)) =
      (m : ℂ) * ((1 + Complex.I) * Real.sqrt Real.pi) := by
  rw [cyclicCohomology.oddPairing_mk, oddPairing_weyl_tuple,
    smoothTorus_oddCocycle₁_apply_zpow, smul_eq_mul]
  calc ((1 + Complex.I)⁻¹ * ((2 : ℂ) ^ (2 * 0 + 1))⁻¹ *
          ((Real.Gamma ((2 * (0 : ℕ) + 1 : ℝ) / 2 + 1) : ℂ))⁻¹) * (2 * Real.pi * I * (m : ℂ))
      = (m : ℂ) * (((1 + Complex.I)⁻¹ * ((2 : ℂ) ^ (2 * 0 + 1))⁻¹ *
          ((Real.Gamma ((2 * 0 + 1 : ℝ) / 2 + 1) : ℂ))⁻¹) * (2 * Real.pi * I)) := by
          simp only [Nat.cast_zero]; ring
    _ = (m : ℂ) * ((1 + Complex.I) * Real.sqrt Real.pi) := by
        rw [oddPairing_prefactor_mul_two_pi_I]

/-- Connes' odd pairing of `oddCocycle₂ θ` with the Weyl unitary `U₁^m U₂^n` equals
`(n : ℂ) * (1 + I) * Real.sqrt Real.pi`. -/
theorem smoothTorus_oddPairing_oddCocycle₂_weyl (θ : ℝ) (m n : ℤ) :
    cyclicCohomology.oddPairing
      (Unitary.toUnits ((U₁ θ ^ m : unitary _) * (U₂ θ ^ n : unitary _))) 0
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₂ θ)) =
      (n : ℂ) * ((1 + Complex.I) * Real.sqrt Real.pi) := by
  rw [cyclicCohomology.oddPairing_mk, oddPairing_weyl_tuple,
    smoothTorus_oddCocycle₂_apply_zpow, smul_eq_mul]
  calc ((1 + Complex.I)⁻¹ * ((2 : ℂ) ^ (2 * 0 + 1))⁻¹ *
          ((Real.Gamma ((2 * (0 : ℕ) + 1 : ℝ) / 2 + 1) : ℂ))⁻¹) * (2 * Real.pi * I * (n : ℂ))
      = (n : ℂ) * (((1 + Complex.I)⁻¹ * ((2 : ℂ) ^ (2 * 0 + 1))⁻¹ *
          ((Real.Gamma ((2 * 0 + 1 : ℝ) / 2 + 1) : ℂ))⁻¹) * (2 * Real.pi * I)) := by
          simp only [Nat.cast_zero]; ring
    _ = (n : ℂ) * ((1 + Complex.I) * Real.sqrt Real.pi) := by
        rw [oddPairing_prefactor_mul_two_pi_I]

/-- `⟨[U₁], [ψ₁]⟩ = (1 + I) * √π ≠ 0`. -/
theorem smoothTorus_oddPairing_oddCocycle₁_U₁ (θ : ℝ) :
    cyclicCohomology.oddPairing (Unitary.toUnits (U₁ θ)) 0
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₁ θ)) =
      (1 + Complex.I) * Real.sqrt Real.pi := by
  have h := smoothTorus_oddPairing_oddCocycle₁_weyl θ 1 0
  simpa using h

/-- `⟨[U₂], [ψ₁]⟩ = 0`. -/
theorem smoothTorus_oddPairing_oddCocycle₁_U₂ (θ : ℝ) :
    cyclicCohomology.oddPairing (Unitary.toUnits (U₂ θ)) 0
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₁ θ)) = 0 := by
  have h := smoothTorus_oddPairing_oddCocycle₁_weyl θ 0 1
  simp only [zpow_one, zpow_zero, one_mul, Int.cast_zero, zero_mul] at h
  exact h

/-- `⟨[U₁], [ψ₂]⟩ = 0`. -/
theorem smoothTorus_oddPairing_oddCocycle₂_U₁ (θ : ℝ) :
    cyclicCohomology.oddPairing (Unitary.toUnits (U₁ θ)) 0
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₂ θ)) = 0 := by
  have h := smoothTorus_oddPairing_oddCocycle₂_weyl θ 1 0
  simp only [zpow_one, zpow_zero, mul_one, Int.cast_zero, zero_mul] at h
  exact h

/-- `⟨[U₂], [ψ₂]⟩ = (1 + I) * √π ≠ 0`. -/
theorem smoothTorus_oddPairing_oddCocycle₂_U₂ (θ : ℝ) :
    cyclicCohomology.oddPairing (Unitary.toUnits (U₂ θ)) 0
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₂ θ)) =
      (1 + Complex.I) * Real.sqrt Real.pi := by
  have h := smoothTorus_oddPairing_oddCocycle₂_weyl θ 0 1
  simpa using h

/-- Linear independence and non-vanishing of `[oddCocycle₁ θ]` and `[oddCocycle₂ θ]` in
`HC¹(𝒜_θ)` (and hence of `continuousOddCocycle₁ θ` and `continuousOddCocycle₂ θ` in
`continuousCyclicCohomology ℂ 𝒜_θ ℂ 1`). -/
theorem smoothTorus_oddCocycles_linearIndependent (θ : ℝ) :
    (∀ c₁ c₂ : ℂ,
      c₁ • cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₁ θ) +
        c₂ • cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₂ θ) = 0 →
      c₁ = 0 ∧ c₂ = 0) ∧
    cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₁ θ) ≠
      cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₂ θ) ∧
    continuousCyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1
        (continuousOddCocycle₁ θ) ≠
      continuousCyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1
        (continuousOddCocycle₂ θ) := by
  have h1i : (1 + Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hne : ((1 + Complex.I) * Real.sqrt Real.pi) ≠ 0 :=
    mul_ne_zero h1i (by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne')
  have hlin : ∀ c₁ c₂ : ℂ,
      c₁ • cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₁ θ) +
        c₂ • cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₂ θ) = 0 →
      c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h
    have hU₁ := congrArg (cyclicCohomology.oddPairing (Unitary.toUnits (U₁ θ)) 0) h
    simp only [map_add, map_smul, map_zero, smoothTorus_oddPairing_oddCocycle₁_U₁,
      smoothTorus_oddPairing_oddCocycle₂_U₁, smul_eq_mul, mul_zero, add_zero] at hU₁
    have hU₂ := congrArg (cyclicCohomology.oddPairing (Unitary.toUnits (U₂ θ)) 0) h
    simp only [map_add, map_smul, map_zero, smoothTorus_oddPairing_oddCocycle₁_U₂,
      smoothTorus_oddPairing_oddCocycle₂_U₂, smul_eq_mul, mul_zero, zero_add] at hU₂
    exact ⟨(mul_eq_zero.1 hU₁).resolve_right hne, (mul_eq_zero.1 hU₂).resolve_right hne⟩
  have hdiff : cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₁ θ) ≠
      cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₂ θ) := by
    intro heq
    have hcomb : (1 : ℂ) • cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1
        (oddCocycle₁ θ) + (-1 : ℂ) • cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1
        (oddCocycle₂ θ) = 0 := by
      simp [heq]
    exact one_ne_zero (hlin 1 (-1) hcomb).1
  refine ⟨hlin, hdiff, fun heq ↦ hdiff ?_⟩
  have hmap := congrArg (continuousCyclicCohomology.toCyclicCohomology ℂ
    (SmoothNoncommutativeTorus θ) ℂ 1) heq
  rw [continuousCyclicCohomology.toCyclicCohomology_mk,
    continuousCyclicCohomology.toCyclicCohomology_mk] at hmap
  have hs₁ : (⟨continuousCyclicCochains.toCyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1
      (continuousOddCocycle₁ θ).1,
      continuousCyclicCochains.toCyclicCochains_mem_cyclicCocycles
        (continuousOddCocycle₁ θ).2⟩ :
      cyclicCocycles ℂ (SmoothNoncommutativeTorus θ) ℂ 1) = oddCocycle₁ θ := by
    ext a
    simp [coe_oddCocycle₁]
  have hs₂ : (⟨continuousCyclicCochains.toCyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1
      (continuousOddCocycle₂ θ).1,
      continuousCyclicCochains.toCyclicCochains_mem_cyclicCocycles
        (continuousOddCocycle₂ θ).2⟩ :
      cyclicCocycles ℂ (SmoothNoncommutativeTorus θ) ℂ 1) = oddCocycle₂ θ := by
    ext a
    simp [coe_oddCocycle₂]
  rwa [hs₁, hs₂] at hmap

/-- Exact evaluation of `fundamentalCocycle θ` on integer-power Weyl monomials
`![star (U₁^m * U₂^n), U₁^m, U₂^n]`, scaling as `2πi m n`. -/
theorem smoothTorus_fundamentalCocycle_apply_zpow (θ : ℝ) (m n : ℤ) :
    ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ)
        ![star ((U₁ θ ^ m * U₂ θ ^ n : unitary (SmoothNoncommutativeTorus θ)) :
            SmoothNoncommutativeTorus θ),
          ((U₁ θ ^ m : unitary (SmoothNoncommutativeTorus θ)) : SmoothNoncommutativeTorus θ),
          ((U₂ θ ^ n : unitary (SmoothNoncommutativeTorus θ)) : SmoothNoncommutativeTorus θ)] =
      2 * Real.pi * I * (m : ℂ) * (n : ℂ) := by
  have hd1₁ : (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ))
      ((U₁ θ ^ m : unitary _) : SmoothNoncommutativeTorus θ) =
      (2 * Real.pi * I * m) • ((U₁ θ ^ m : unitary _) : SmoothNoncommutativeTorus θ) := by
    rw [coe_U₁_zpow, derivation₁_single, smul_single]
  have hd2₁ : (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ))
      ((U₁ θ ^ m : unitary _) : SmoothNoncommutativeTorus θ) = 0 := by
    rw [coe_U₁_zpow, derivation₂_single]
    simp [single_zero]
  have hd1₂ : (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ))
      ((U₂ θ ^ n : unitary _) : SmoothNoncommutativeTorus θ) = 0 := by
    rw [coe_U₂_zpow, derivation₁_single]
    simp [single_zero]
  have hd2₂ : (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ))
      ((U₂ θ ^ n : unitary _) : SmoothNoncommutativeTorus θ) =
      (2 * Real.pi * I * n) • ((U₂ θ ^ n : unitary _) : SmoothNoncommutativeTorus θ) := by
    rw [coe_U₂_zpow, derivation₂_single, smul_single]
  have hu : star ((U₁ θ ^ m * U₂ θ ^ n : unitary (SmoothNoncommutativeTorus θ)) :
      SmoothNoncommutativeTorus θ) *
      (((U₁ θ ^ m : unitary _) : SmoothNoncommutativeTorus θ) *
        ((U₂ θ ^ n : unitary _) : SmoothNoncommutativeTorus θ)) = 1 := by
    rw [← Submonoid.coe_mul, Unitary.coe_star_mul_self]
  simp only [fundamentalCocycle_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hd1₁, hd2₁, hd1₂, hd2₂,
    mul_zero, sub_zero, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul,
    smul_eq_mul, hu, trace_one]
  field_simp

private theorem fundamentalCocycle_apply_star_U₂_mul_U₁ (θ : ℝ) :
    ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ)
        ![star ((U₂ θ * U₁ θ : unitary (SmoothNoncommutativeTorus θ)) :
            SmoothNoncommutativeTorus θ),
          (U₂ θ : SmoothNoncommutativeTorus θ),
          (U₁ θ : SmoothNoncommutativeTorus θ)] =
      -(2 * Real.pi * I) := by
  have hu : star ((U₂ θ * U₁ θ : unitary (SmoothNoncommutativeTorus θ)) :
      SmoothNoncommutativeTorus θ) *
      ((U₂ θ : SmoothNoncommutativeTorus θ) * (U₁ θ : SmoothNoncommutativeTorus θ)) = 1 := by
    rw [← Submonoid.coe_mul, Unitary.coe_star_mul_self]
  simp only [fundamentalCocycle_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, derivation₁_U₁, derivation₁_U₂,
    derivation₂_U₁, derivation₂_U₂, mul_zero, zero_sub, mul_neg, map_neg,
    smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_eq_mul, hu, trace_one]
  field_simp

private theorem hochschildCoboundary_one_swap_weyl_eq (θ : ℝ)
    (ψ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ) :
    hochschildCoboundary ℂ (SmoothNoncommutativeTorus θ) ℂ 1 ψ
        ![star ((U₁ θ * U₂ θ : unitary (SmoothNoncommutativeTorus θ)) :
            SmoothNoncommutativeTorus θ),
          (U₁ θ : SmoothNoncommutativeTorus θ),
          (U₂ θ : SmoothNoncommutativeTorus θ)] =
      hochschildCoboundary ℂ (SmoothNoncommutativeTorus θ) ℂ 1 ψ
        ![star ((U₂ θ * U₁ θ : unitary (SmoothNoncommutativeTorus θ)) :
            SmoothNoncommutativeTorus θ),
          (U₂ θ : SmoothNoncommutativeTorus θ),
          (U₁ θ : SmoothNoncommutativeTorus θ)] := by
  rw [hochschildCoboundary_one_apply, hochschildCoboundary_one_apply]
  have hl1 : star ((U₁ θ * U₂ θ : unitary (SmoothNoncommutativeTorus θ)) :
      SmoothNoncommutativeTorus θ) * (U₁ θ : SmoothNoncommutativeTorus θ) =
      star (U₂ θ : SmoothNoncommutativeTorus θ) := by
    rw [Submonoid.coe_mul, star_mul, mul_assoc, Unitary.coe_star_mul_self, mul_one]
  have hl2 : (U₂ θ : SmoothNoncommutativeTorus θ) *
      star ((U₁ θ * U₂ θ : unitary (SmoothNoncommutativeTorus θ)) :
        SmoothNoncommutativeTorus θ) =
      star (U₁ θ : SmoothNoncommutativeTorus θ) := by
    rw [Submonoid.coe_mul, star_mul, ← mul_assoc, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, one_mul]
  have hr1 : star ((U₂ θ * U₁ θ : unitary (SmoothNoncommutativeTorus θ)) :
      SmoothNoncommutativeTorus θ) * (U₂ θ : SmoothNoncommutativeTorus θ) =
      star (U₁ θ : SmoothNoncommutativeTorus θ) := by
    rw [Submonoid.coe_mul, star_mul, mul_assoc, Unitary.coe_star_mul_self, mul_one]
  have hr2 : (U₁ θ : SmoothNoncommutativeTorus θ) *
      star ((U₂ θ * U₁ θ : unitary (SmoothNoncommutativeTorus θ)) :
        SmoothNoncommutativeTorus θ) =
      star (U₂ θ : SmoothNoncommutativeTorus θ) := by
    rw [Submonoid.coe_mul, star_mul, ← mul_assoc, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, one_mul]
  have hmid : ψ ![star ((U₂ θ * U₁ θ : unitary (SmoothNoncommutativeTorus θ)) :
        SmoothNoncommutativeTorus θ),
      (U₂ θ : SmoothNoncommutativeTorus θ) * (U₁ θ : SmoothNoncommutativeTorus θ)] =
      ψ ![star ((U₁ θ * U₂ θ : unitary (SmoothNoncommutativeTorus θ)) :
        SmoothNoncommutativeTorus θ),
      (U₁ θ : SmoothNoncommutativeTorus θ) * (U₂ θ : SmoothNoncommutativeTorus θ)] := by
    have h21 : ((U₂ θ : SmoothNoncommutativeTorus θ) * (U₁ θ : SmoothNoncommutativeTorus θ)) =
        (𝐞 θ : ℂ) • ((U₁ θ : SmoothNoncommutativeTorus θ) * (U₂ θ : SmoothNoncommutativeTorus θ)) :=
      U₂_mul_U₁
    have hs21 : star ((U₂ θ * U₁ θ : unitary (SmoothNoncommutativeTorus θ)) :
        SmoothNoncommutativeTorus θ) =
        (𝐞 θ : ℂ)⁻¹ • star ((U₁ θ * U₂ θ : unitary (SmoothNoncommutativeTorus θ)) :
          SmoothNoncommutativeTorus θ) := by
      rw [Submonoid.coe_mul, U₂_mul_U₁, star_smul, Complex.star_def, ← Circle.coe_inv_eq_conj,
        Submonoid.coe_mul]
      rfl
    have hsmul : ∀ (a b : SmoothNoncommutativeTorus θ) (c d : ℂ),
        ψ ![c • a, d • b] = (c * d) • ψ ![a, b] := by
      intro a b c d
      have h0 := ψ.map_update_smul ![a, d • b] 0 c a
      have h1 := ψ.map_update_smul ![a, b] 1 d b
      have h00 : Function.update ![a, d • b] 0 (c • a) = ![c • a, d • b] := by
        ext i; fin_cases i <;> rfl
      have h01 : Function.update ![a, d • b] 0 a = ![a, d • b] := by
        ext i; fin_cases i <;> rfl
      have h10 : Function.update ![a, b] 1 (d • b) = ![a, d • b] := by
        ext i; fin_cases i <;> rfl
      have h11 : Function.update ![a, b] 1 b = ![a, b] := by
        ext i; fin_cases i <;> rfl
      rw [h00, h01] at h0
      rw [h10, h11] at h1
      rw [h0, h1, RingHom.id_apply, RingHom.id_apply, smul_smul]
    rw [hs21, h21, hsmul, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hl1, hl2, hr1, hr2]
  rw [hmid]
  abel

/-- **Non-exactness of `fundamentalCocycle θ`**: its class in `HC²(𝒜_θ)` is nonzero for every
`θ : ℝ`. -/
theorem smoothTorus_fundamentalCocycle_hc2_ne_zero (θ : ℝ) :
    cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 2 (fundamentalCocycle θ) ≠ 0 := by
  intro h
  rw [cyclicCohomology.mk_eq_zero_iff, mem_cyclicCoboundaries_succ_iff] at h
  obtain ⟨ψ, hψ⟩ := h
  have h1 := congrArg (fun φ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2 ↦
    (φ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ)
      ![star ((U₁ θ * U₂ θ : unitary (SmoothNoncommutativeTorus θ)) :
          SmoothNoncommutativeTorus θ),
        (U₁ θ : SmoothNoncommutativeTorus θ), (U₂ θ : SmoothNoncommutativeTorus θ)]) hψ
  have h2 := congrArg (fun φ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2 ↦
    (φ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ)
      ![star ((U₂ θ * U₁ θ : unitary (SmoothNoncommutativeTorus θ)) :
          SmoothNoncommutativeTorus θ),
        (U₂ θ : SmoothNoncommutativeTorus θ), (U₁ θ : SmoothNoncommutativeTorus θ)]) hψ
  rw [coe_cyclicHochschildCoboundary_apply, hochschildCoboundary_one_swap_weyl_eq] at h1
  rw [coe_cyclicHochschildCoboundary_apply] at h2
  rw [Submonoid.coe_mul] at h1
  have hcomb : (2 * Real.pi * I : ℂ) = -(2 * Real.pi * I) := by
    calc (2 * Real.pi * I : ℂ)
        = ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
            MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ)
            ![star ((U₁ θ : SmoothNoncommutativeTorus θ) * U₂ θ), U₁ θ, U₂ θ] :=
          (fundamentalCocycle_apply_star_U₁_mul_U₂).symm
      _ = ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
            MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ)
            ![star ((U₂ θ * U₁ θ : unitary (SmoothNoncommutativeTorus θ)) :
                SmoothNoncommutativeTorus θ),
              (U₂ θ : SmoothNoncommutativeTorus θ), (U₁ θ : SmoothNoncommutativeTorus θ)] :=
          h1.symm.trans h2
      _ = -(2 * Real.pi * I) := fundamentalCocycle_apply_star_U₂_mul_U₁ θ
  have hzero : (4 : ℂ) * Real.pi * I = 0 := by linear_combination hcomb
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp [hpi, Complex.I_ne_zero] at hzero

/-- **Non-exactness of `continuousFundamentalCocycle θ`**: its class in continuous cyclic
cohomology `HC²_cont(𝒜_θ)` is nonzero for every `θ : ℝ`. -/
theorem smoothTorus_continuousFundamentalCocycle_hc2_ne_zero (θ : ℝ) :
    continuousCyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 2
      (continuousFundamentalCocycle θ) ≠ 0 := by
  intro h
  have h1 := congrArg (continuousCyclicCohomology.toCyclicCohomology ℂ
    (SmoothNoncommutativeTorus θ) ℂ 2) h
  rw [continuousCyclicCohomology.toCyclicCohomology_mk, map_zero] at h1
  have hsub : (⟨continuousCyclicCochains.toCyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2
      (continuousFundamentalCocycle θ).1,
      continuousCyclicCochains.toCyclicCochains_mem_cyclicCocycles
        (continuousFundamentalCocycle θ).2⟩ :
      cyclicCocycles ℂ (SmoothNoncommutativeTorus θ) ℂ 2) = fundamentalCocycle θ := by
    ext a
    simp
  rw [hsub] at h1
  exact smoothTorus_fundamentalCocycle_hc2_ne_zero θ h1

/-- **Joint non-vacuity witness** combining nontrivial Fredholm index pairing (`= 1`), nontrivial
`HC⁰` trace pairing (`= 1`), nontrivial odd cyclic `1`-cocycle pairing (`(1 + I) * √π ≠ 0` vs `0`),
and nontrivial `HC²` fundamental cyclic cocycle class on `SmoothNoncommutativeTorus θ`. -/
theorem smoothTorus_chernConnes_witness (θ : ℝ) :
    unilateralShiftEvenFredholmModule.indexPairing 1 = 1 ∧
    cyclicCohomology.evenPairing (1 : SmoothNoncommutativeTorus θ) IsIdempotentElem.one 0
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 0 (smoothTorusTraceCochain θ)) =
      1 ∧
    cyclicCohomology.oddPairing (Unitary.toUnits (U₁ θ)) 0
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₁ θ)) ≠ 0 ∧
    cyclicCohomology.oddPairing (Unitary.toUnits (U₂ θ)) 0
      (cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 1 (oddCocycle₁ θ)) = 0 ∧
    cyclicCohomology.mk ℂ (SmoothNoncommutativeTorus θ) ℂ 2 (fundamentalCocycle θ) ≠ 0 := by
  have h1i : (1 + Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hne : (1 + Complex.I) * Real.sqrt Real.pi ≠ 0 :=
    mul_ne_zero h1i (by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne')
  refine ⟨indexPairing_unilateralShiftEvenFredholmModule_one,
    smoothTorus_canonicalTrace_evenPairing_one θ, ?_,
    smoothTorus_oddPairing_oddCocycle₁_U₂ θ,
    smoothTorus_fundamentalCocycle_hc2_ne_zero θ⟩
  rw [smoothTorus_oddPairing_oddCocycle₁_U₁]
  exact hne

end WeylAndCyclicPairings

end RingTheory.CyclicBicomplexInterop
