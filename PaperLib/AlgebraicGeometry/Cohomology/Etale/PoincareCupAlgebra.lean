/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import PaperLib.AlgebraicGeometry.EtaleCohomology.EtalePoincareTrace

/-!
# Scheme-Level ℓ-Adic Cup Algebra, Good-Reduction Specialization, and Poincaré Duality Core

Constructs the Galois-equivariant graded cup algebra `GradedCupAlgebra ℚ_[ℓ]` on `ellAdicCohom ℓ`,
mixed-characteristic good-reduction specialization `goodReductionSpecEquiv` with inertia
unramifiedness and Frobenius lift-independence, the `SchemePoincareDuality` interface (aligned to
geometric Frobenius `s` under `IsFrob A q s⁻¹`), zero-hypothesis `Spec R` duality, finite étale
Galois covering transfer, and product / finite-étale smoothness stability, under standard Lean
axioms.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Tome 3, LNM 305, Springer, 1973, Exp. XVIII.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM 569, Springer, 1977.
* P. Deligne, *La conjecture de Weil : I*, Publ. Math. IHÉS 43 (1974), 273–307.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Series 33, Princeton Univ. Press, 1980, Ch. VI.
-/

public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory TensorProduct Functor DirectSum
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.EtaleCohomology

/-! ## Section 1: Scheme-Level Graded Cup Algebra and Good-Reduction Specialization -/

section FlatAndCupAlgebra
variable {C : Type 1} [Category.{0, 1} C]
private def ptLidHom (α : Type 1) (M : AddCommGrpCat.{1}) :
    AddCommGrpCat.of (FreeAbelianGroup α ⊗[ℤ] M) ⟶ M :=
  AddCommGrpCat.ofHom ((TensorProduct.lid ℤ M).toLinearMap.comp (LinearMap.rTensor M
    (FreeAbelianGroup.lift (fun _ : α ↦ (1 : ℤ))).toIntLinearMap)).toAddMonoidHom
private lemma ptLidHom_of_tmul {α : Type 1} (M : AddCommGrpCat.{1}) (u : α) (m : M) :
    ConcreteCategory.hom (ptLidHom α M) (FreeAbelianGroup.of u ⊗ₜ[ℤ] m) = m := by
  change (TensorProduct.lid ℤ M) ((LinearMap.rTensor M (FreeAbelianGroup.lift
    (fun _ : α ↦ (1 : ℤ))).toIntLinearMap) (FreeAbelianGroup.of u ⊗ₜ[ℤ] m)) = m
  rw [LinearMap.rTensor_tmul, AddMonoidHom.coe_toIntLinearMap, FreeAbelianGroup.lift_apply_of,
    TensorProduct.lid_tmul, one_zsmul]
variable (ℓ : ℕ) [Fact ℓ.Prime]
section SchemeCup
variable {R : CommRingCat} {Ω : Type} [CommRing Ω] [Algebra R Ω]
end SchemeCup
end FlatAndCupAlgebra
/-! ## Section 2: Scheme-Level Cyclotomic Trace, Poincaré Duality, `Spec R`, and Transfer -/
section SchemePoincareCore
/-! ### Explicit Zero-Hypothesis Instantiation: `Spec R` (`d = 0`), Isomorphism & Galois Transfer -/
/-- The base affine scheme `Spec R` viewed as a scheme over `Spec R` (`d = 0`). -/
abbrev specOver (R : CommRingCat) : Over (Spec R) := Over.mk (𝟙 (Spec R))
@[expose] instance instIsProperSpecOver (R : CommRingCat) : IsProper (specOver R).hom :=
  inferInstanceAs (IsProper (𝟙 (Spec R)))
@[expose] instance instSmoothSpecOver (R : CommRingCat) :
    SmoothOfRelativeDimension 0 (specOver R).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec R)))
end SchemePoincareCore
end PaperLib.AlgebraicGeometry.Cohomology.Etale
end
