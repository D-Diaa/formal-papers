module

public import PaperLib.Algebra.Homology.GradedEulerCharacteristic
public import PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.AutomorphicLocalSystem
public import PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.HeckeCorrespondenceAction
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.RepresentationRing.Basic

import PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.HighestWeightParam
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants

/-!
# Shimura Local Systems, Matsushima Decomposition, and Virtual Galois Representations

This module integrates highest-weight parameterization (`HighestWeightParam`), relative Lie
cohomology and Vogan–Zuckerman middle-degree concentration (`AutomorphicLocalSystem`), and
double-coset Hecke correspondence algebra and Poincaré duality (`HeckeCorrespondenceAction`) into
the global cohomological package of compact unitary Shimura varieties:

1. **`πf`-isotypic Galois modules and finite multiplicity**:
   for a commuting `Gf × ΓF`-representation `M : AdelicGaloisRep E Gf ΓF V` and a `Gf`-module
   `πf`, the isotypic multiplicity space `IsotypicGaloisSpace πf M = Hom_{Gf}(πf, M)` carries a
   natural commuting Galois representation `isotypicGaloisRep πf M`. Evaluating on any nonzero
   `U`-invariant vector yields an injective `ΓF`-intertwining embedding into `M.levelInvariants U`,
   establishing finite multiplicity `dim_E W(πf) ≤ dim_E M^U` without assuming finite-dimensionality
   of `πf`.
2. **Abstract Matsushima semisimple decomposition and Schur recovery**:
   given an arbitrary family of pairwise non-isomorphic finite-dimensional irreducible
   `Gf`-representations `π` over an algebraically closed field `E` and `ΓF`-multiplicity modules
   `ρW`, the external direct sum `matsushimaDirectSumRep π ρW` recovers each `ρW j` up to canonical
   `ΓF`-equivariant isomorphism `matsushimaIsotypicEquiv` via Schur's lemma, and specializes to
   Vogan–Zuckerman middle-degree concentration for the `U(1, n - 1)` discrete-series `L`-packet.
3. **Virtual representations in `TauCeti.repRing`, middle-degree effectiveness, and Poincaré
   duality**:
   defines the alternating cohomology class `[H^*_ξ]` (`virtualCohomologyClass`) and the
   middle-degree shifted isotypic virtual Galois module `R_ξ(π_f)` (`isotypicVirtualGaloisClass`)
   in `TauCeti.repRing E ΓF`, proves virtual trace and Euler–Poincaré identities, establishes the
   Grothendieck-group Matsushima factorization in `TauCeti.repRing E (Gf × ΓF)`, isolates genuine
   effective middle-degree representations under concentration
   (`isotypicVirtualGaloisClass_eq_of_concentrated`), and derives Poincaré duality character
   symmetry from `PoincareDualityPairing`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Private integrated rank-3 and `ZMod 2` sanity checks at the end of the file verify
joint non-vacuity across all four modules.

## Main definitions

* `PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.IsotypicGaloisSpace`,
  `isotypicGaloisRep`, `isotypicGaloisRepCongr`, `isotypicRestrictToLevel`,
  `isotypicEvalAtInvariant`:
  `πf`-isotypic Galois multiplicity modules and level-`U` restriction and evaluation maps.
* `externalTensorAdelicGaloisRep`, `matsushimaDirectSumRep`, `isotypicEvalMap`,
  `matsushimaIsotypicInsert`, `matsushimaIsotypicEquiv`, `ArchPacketCohomSpace`:
  external tensor and Matsushima direct-sum representations, Schur-recovery equivalence, and
  archimedean discrete-series packet cohomology spaces.
* `virtualCohomologyClass`, `isotypicVirtualGaloisClass`, `IsEffectiveVirtualRep`,
  `boundedGradedExtension`:
  alternating virtual cohomology classes and middle-degree shifted isotypic virtual Galois classes
  in `TauCeti.repRing`.

## Main results

* `isotypicEvalAtInvariant_injective`, `isotypicRestrictToLevel_injective`,
  `finiteDimensional_isotypicGaloisSpace`, `finrank_isotypicGaloisSpace_le_levelInvariants`,
  `finiteDimensional_isotypicGaloisSpace_of_isAdmissible`:
  injectivity of level-`U` restriction and sharp finite-multiplicity bounds.
* `finrank_matsushimaIsotypic`, `finrank_archPacketCohomSpace_eq_zero`,
  `finrank_archPacketCohomSpace_middle`, `finrank_archPacketCohomSpace_multOne`,
  `signed_eulerPoincareChar_archPacketCohomSpace`:
  Matsushima multiplicity formula and middle-degree specialization for the `U(1, n - 1)`
  discrete-series packet.
* `repRingCharacter_isotypicVirtualGaloisClass`,
  `repRingCharacter_isotypicVirtualGaloisClass_one_eq_signed_eulerPoincareChar`,
  `virtualCohomologyClass_matsushima_fixedLevel`, `virtualCohomologyClass_matsushima_prod`,
  `repRingCharacter_matsushima_prod`, `isotypicVirtualGaloisClass_eq_of_concentrated`,
  `poincare_sign_symmetry`, `repRingCharacter_isotypicVirtualGaloisClass_poincareDual`,
  `repRingCharacter_isotypicVirtualGaloisClass_of_poincareDualityPairing`:
  virtual trace and Euler–Poincaré identities, Grothendieck-ring Matsushima factorization,
  middle-degree effectiveness, and Poincaré duality character symmetry.

## References

* A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., AMS, 2000. DOI `10.1090/surv/067`.
* A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton Univ. Press, 1986.
  DOI `10.1515/9781400883974`.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer, 1977.
  DOI `10.1007/978-1-4684-9458-7`.
* Y. Matsushima and S. Murakami, *On Vector Bundle Valued Harmonic Forms and Automorphic Forms on
  Symmetric Riemannian Manifolds*, Ann. of Math. **78** (1963), 365–416.
  DOI `10.2307/1970348`.
* R. E. Kottwitz, *Points on Some Shimura Varieties Over Finite Fields*, J. Amer. Math. Soc. **5**
  (1992), 373–444. DOI `10.1090/s0894-0347-1992-1124982-1`.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  **173** (2011), 1645–1741. DOI `10.4007/annals.2011.173.3.9`.
-/

public section

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits
open PaperLib.Algebra

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem

/-! ### Section 1: `πf`-Isotypic Galois Modules and Finite Multiplicity -/

section IsotypicGaloisModules

variable {E Gf ΓF V W : Type*} [CommRing E] [Group Gf] [Group ΓF]
variable [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

/-- The `πf`-isotypic multiplicity space `Hom_{Gf}(πf, M)` of a commuting `Gf × ΓF`-representation
`M : AdelicGaloisRep E Gf ΓF V`. -/
abbrev IsotypicGaloisSpace (πf : Representation E Gf W) (M : AdelicGaloisRep E Gf ΓF V) :
    Type _ :=
  Representation.IntertwiningMap πf M.adelicRep

/-- Post-composition by `M.galoisRep γ` preserves `Gf`-intertwining maps because the adelic and
Galois actions commute on `M`. -/
private def isotypicGaloisAction (πf : Representation E Gf W) (M : AdelicGaloisRep E Gf ΓF V)
    (γ : ΓF) :
    IsotypicGaloisSpace πf M →ₗ[E] IsotypicGaloisSpace πf M where
  toFun f :=
    { toLinearMap := M.galoisRep γ ∘ₗ f.toLinearMap
      isIntertwining' := fun g ↦ by
        ext w
        simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply]
        have hf : f (πf g w) = M.adelicRep g (f w) := DFunLike.congr_fun (f.isIntertwining' g) w
        rw [hf, M.comm_apply g γ (f w)] }
  map_add' f₁ f₂ := by
    ext w
    simp [LinearMap.map_add]
  map_smul' c f := by
    ext w
    simp

/-- The natural commuting Galois representation on the `πf`-isotypic space
`IsotypicGaloisSpace πf M = Hom_{Gf}(πf, M)`, defined by `(γ • f)(w) = M.galoisRep γ (f w)`. -/
def isotypicGaloisRep (πf : Representation E Gf W) (M : AdelicGaloisRep E Gf ΓF V) :
    Representation E ΓF (IsotypicGaloisSpace πf M) where
  toFun := isotypicGaloisAction πf M
  map_one' := by
    ext f w
    change M.galoisRep 1 (f w) = f w
    simp
  map_mul' γ₁ γ₂ := by
    ext f w
    change M.galoisRep (γ₁ * γ₂) (f w) = M.galoisRep γ₁ (M.galoisRep γ₂ (f w))
    simp [map_mul]

/-- Evaluation formula for `isotypicGaloisRep`. -/
@[simp]
theorem isotypicGaloisRep_apply (πf : Representation E Gf W) (M : AdelicGaloisRep E Gf ΓF V)
    (γ : ΓF) (f : IsotypicGaloisSpace πf M) (w : W) :
    isotypicGaloisRep πf M γ f w = M.galoisRep γ (f w) := by
  rfl

/-- An equivalence `e : π₁.Equiv π₂` of `Gf`-representations induces a `ΓF`-representation
equivalence between their isotypic Galois modules. -/
def isotypicGaloisRepCongr {W₁ W₂ : Type*} [AddCommGroup W₁] [Module E W₁]
    [AddCommGroup W₂] [Module E W₂]
    {π₁ : Representation E Gf W₁} {π₂ : Representation E Gf W₂}
    (M : AdelicGaloisRep E Gf ΓF V) (e : π₁.Equiv π₂) :
    (isotypicGaloisRep π₁ M).Equiv (isotypicGaloisRep π₂ M) :=
  Representation.Equiv.mk
    { toFun := fun f ↦ f.comp e.symm.toIntertwiningMap
      invFun := fun g ↦ g.comp e.toIntertwiningMap
      map_add' := fun _ _ ↦ by ext w; simp
      map_smul' := fun _ _ ↦ by ext w; simp
      left_inv := fun _ ↦ by ext w; simp
      right_inv := fun _ ↦ by ext w; simp }
    fun γ ↦ by
      ext f w
      rfl

/-- Any `Gf`-intertwining map `f : πf → M` sends `U`-invariant vectors of `πf` into
`M.levelInvariants U`. -/
theorem map_mem_levelInvariants_of_mem_invariants (πf : Representation E Gf W)
    (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) (f : IsotypicGaloisSpace πf M)
    {w : W} (hw : w ∈ Representation.invariants (πf.comp U.subtype)) :
    f w ∈ M.levelInvariants U := by
  rw [M.mem_levelInvariants_iff U]
  intro u hu
  have hf : f (πf u w) = M.adelicRep u (f w) := DFunLike.congr_fun (f.isIntertwining' u) w
  have hwu : πf u w = w := hw ⟨u, hu⟩
  rw [← hf, hwu]

/-- Restriction of a `Gf`-intertwining map `f : πf → M` to the `U`-invariant subspaces
`(πf|_U)^U → M^U`. -/
noncomputable def isotypicRestrictToLevel (πf : Representation E Gf W)
    (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) :
    IsotypicGaloisSpace πf M →ₗ[E]
      (Representation.invariants (πf.comp U.subtype) →ₗ[E] M.levelInvariants U) where
  toFun f :=
    { toFun := fun w ↦ ⟨f w.1, map_mem_levelInvariants_of_mem_invariants πf M U f w.2⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (map_add f w₁.1 w₂.1)
      map_smul' := fun c w ↦ Subtype.ext (map_smul f c w.1) }
  map_add' f₁ f₂ := by ext w; rfl
  map_smul' c f := by ext w; rfl

/-- Coercion of `isotypicRestrictToLevel` applied to a `U`-invariant vector. -/
@[simp]
theorem coe_isotypicRestrictToLevel_apply (πf : Representation E Gf W)
    (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) (f : IsotypicGaloisSpace πf M)
    (w : Representation.invariants (πf.comp U.subtype)) :
    (isotypicRestrictToLevel πf M U f w : V) = f w.1 := by
  rfl

/-- `isotypicRestrictToLevel` commutes with the Galois representations `isotypicGaloisRep πf M`
and `M.galoisOnLevel U`. -/
theorem isotypicRestrictToLevel_comm_galois (πf : Representation E Gf W)
    (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) (γ : ΓF)
    (f : IsotypicGaloisSpace πf M) :
    isotypicRestrictToLevel πf M U (isotypicGaloisRep πf M γ f) =
      (M.galoisOnLevel U γ).comp (isotypicRestrictToLevel πf M U f) := by
  ext w
  simp only [LinearMap.comp_apply, AdelicGaloisRep.coe_galoisOnLevel_apply,
    coe_isotypicRestrictToLevel_apply, isotypicGaloisRep_apply]

/-- Evaluation of `Gf`-intertwining maps at a fixed `U`-invariant vector `w₀ ∈ πf^U`, forming a
`ΓF`-intertwining map `W(πf) → M^U`. -/
noncomputable def isotypicEvalAtInvariant (πf : Representation E Gf W)
    (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf)
    (w₀ : Representation.invariants (πf.comp U.subtype)) :
    Representation.IntertwiningMap (isotypicGaloisRep πf M) (M.galoisOnLevel U) where
  toLinearMap :=
    { toFun := fun f ↦ ⟨f w₀.1, map_mem_levelInvariants_of_mem_invariants πf M U f w₀.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  isIntertwining' γ := by
    ext f
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      AdelicGaloisRep.coe_galoisOnLevel_apply, isotypicGaloisRep_apply]

/-- Coercion of `isotypicEvalAtInvariant` back to `V`. -/
@[simp]
theorem coe_isotypicEvalAtInvariant_apply (πf : Representation E Gf W)
    (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf)
    (w₀ : Representation.invariants (πf.comp U.subtype)) (f : IsotypicGaloisSpace πf M) :
    (isotypicEvalAtInvariant πf M U w₀ f : V) = f w₀.1 := by
  rfl

end IsotypicGaloisModules

section FiniteMultiplicity

variable {E Gf ΓF V W : Type*} [Field E] [Group Gf] [Group ΓF]
variable [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

/-- If `πf` is irreducible and `w₀ ∈ πf^U` is nonzero, then evaluation at `w₀` is an injective
`ΓF`-intertwining map `IsotypicGaloisSpace πf M → M.levelInvariants U`. -/
theorem isotypicEvalAtInvariant_injective {πf : Representation E Gf W}
    (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf)
    [πf.IsIrreducible] {w₀ : Representation.invariants (πf.comp U.subtype)}
    (hw₀ : (w₀ : W) ≠ 0) :
    Function.Injective (isotypicEvalAtInvariant πf M U w₀) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hf0 : f w₀.1 = 0 := congrArg Subtype.val hf
  rcases Representation.IsIrreducible.injective_or_eq_zero f with hinj | hzero
  · exfalso
    exact hw₀ (hinj (hf0.trans (map_zero f).symm))
  · exact hzero

/-- **Injectivity of level-`U` restriction**: if `πf` is irreducible and has a nonzero
`U`-invariant vector, then `isotypicRestrictToLevel πf M U` is injective. -/
theorem isotypicRestrictToLevel_injective {πf : Representation E Gf W}
    (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf)
    [πf.IsIrreducible] (hinv : ∃ w₀ ∈ Representation.invariants (πf.comp U.subtype), w₀ ≠ 0) :
    Function.Injective (isotypicRestrictToLevel πf M U) := by
  rcases hinv with ⟨w₀, hw₀_mem, hw₀_ne⟩
  intro f₁ f₂ hEq
  have hval : isotypicEvalAtInvariant πf M U ⟨w₀, hw₀_mem⟩ f₁ =
      isotypicEvalAtInvariant πf M U ⟨w₀, hw₀_mem⟩ f₂ :=
    Subtype.ext (congrArg (fun φ ↦ (φ ⟨w₀, hw₀_mem⟩ : V)) hEq)
  exact isotypicEvalAtInvariant_injective M U hw₀_ne hval

/-- **Finite multiplicity at level `U`**: if `πf` is irreducible with a nonzero `U`-invariant
vector and `M.levelInvariants U` is finite-dimensional, then `IsotypicGaloisSpace πf M` is
finite-dimensional (without assuming `πf` itself is finite-dimensional). -/
theorem finiteDimensional_isotypicGaloisSpace {πf : Representation E Gf W}
    (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf)
    [πf.IsIrreducible] [FiniteDimensional E (M.levelInvariants U)]
    (hinv : ∃ w₀ ∈ Representation.invariants (πf.comp U.subtype), w₀ ≠ 0) :
    FiniteDimensional E (IsotypicGaloisSpace πf M) := by
  rcases hinv with ⟨w₀, hw₀_mem, hw₀_ne⟩
  exact Module.Finite.of_injective (isotypicEvalAtInvariant πf M U ⟨w₀, hw₀_mem⟩).toLinearMap
    (isotypicEvalAtInvariant_injective M U hw₀_ne)

/-- **Sharp multiplicity bound at level `U`**:
`dim_E Hom_{Gf}(πf, M) ≤ dim_E M^U` whenever `πf` is irreducible with a nonzero `U`-invariant
vector and `M^U` is finite-dimensional. -/
theorem finrank_isotypicGaloisSpace_le_levelInvariants {πf : Representation E Gf W}
    (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf)
    [πf.IsIrreducible] [FiniteDimensional E (M.levelInvariants U)]
    (hinv : ∃ w₀ ∈ Representation.invariants (πf.comp U.subtype), w₀ ≠ 0) :
    Module.finrank E (IsotypicGaloisSpace πf M) ≤ Module.finrank E (M.levelInvariants U) := by
  rcases hinv with ⟨w₀, hw₀_mem, hw₀_ne⟩
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (isotypicEvalAtInvariant πf M U ⟨w₀, hw₀_mem⟩).toLinearMap)
    (isotypicEvalAtInvariant_injective M U hw₀_ne)

/-- **Admissible finite multiplicity**: for any admissible `Gf × ΓF`-representation `M` with
respect to a level basis `ℒ`, every irreducible `πf` having a nonzero `U`-invariant vector at
some level `U ∈ ℒ` has finite-dimensional isotypic Galois module bounded by `dim_E M^U`. -/
theorem finiteDimensional_isotypicGaloisSpace_of_isAdmissible {ℒ : Set (Subgroup Gf)}
    {πf : Representation E Gf W} {M : AdelicGaloisRep E Gf ΓF V}
    (hadm : IsAdmissibleAdelicRep ℒ M) {U : Subgroup Gf} (hU : U ∈ ℒ)
    [πf.IsIrreducible] (hinv : ∃ w₀ ∈ Representation.invariants (πf.comp U.subtype), w₀ ≠ 0) :
    FiniteDimensional E (IsotypicGaloisSpace πf M) ∧
      Module.finrank E (IsotypicGaloisSpace πf M) ≤ Module.finrank E (M.levelInvariants U) := by
  have _ : FiniteDimensional E (M.levelInvariants U) :=
    ((isAdmissibleAdelicRep_iff ℒ M).mp hadm).2 U hU
  exact ⟨finiteDimensional_isotypicGaloisSpace M U hinv,
    finrank_isotypicGaloisSpace_le_levelInvariants M U hinv⟩

end FiniteMultiplicity

/-! ### Section 2: Abstract Matsushima Semisimple Decomposition and Schur Recovery -/

section MatsushimaDecomposition

open scoped TensorProduct

variable {E Gf ΓF : Type*} [CommRing E] [Group Gf] [Group ΓF]

/-- The external tensor product `π ⊠ ρW` as a commuting `Gf × ΓF`-representation on
`TensorProduct E P W`, with `Gf` acting on `P` and `ΓF` acting on `W`. -/
noncomputable def externalTensorAdelicGaloisRep {P W : Type*}
    [AddCommGroup P] [Module E P] [AddCommGroup W] [Module E W]
    (π : Representation E Gf P) (ρW : Representation E ΓF W) :
    AdelicGaloisRep E Gf ΓF (TensorProduct E P W) where
  adelicRep :=
    { toFun := fun g ↦ TensorProduct.map (π g) LinearMap.id
      map_one' := by
        simp only [map_one]
        exact TensorProduct.map_id
      map_mul' := fun g₁ g₂ ↦ by
        simp only [map_mul]
        change TensorProduct.map (π g₁ ∘ₗ π g₂) (LinearMap.id ∘ₗ LinearMap.id) = _
        exact TensorProduct.map_comp (π g₁) LinearMap.id (π g₂) LinearMap.id }
  galoisRep :=
    { toFun := fun γ ↦ TensorProduct.map LinearMap.id (ρW γ)
      map_one' := by
        simp only [map_one]
        exact TensorProduct.map_id
      map_mul' := fun γ₁ γ₂ ↦ by
        simp only [map_mul]
        change TensorProduct.map (LinearMap.id ∘ₗ LinearMap.id) (ρW γ₁ ∘ₗ ρW γ₂) = _
        exact TensorProduct.map_comp LinearMap.id (ρW γ₁) LinearMap.id (ρW γ₂) }
  comm g γ := by
    apply TensorProduct.ext'
    intro p w
    simp

@[simp]
theorem externalTensorAdelicGaloisRep_adelicRep_tmul {P W : Type*}
    [AddCommGroup P] [Module E P] [AddCommGroup W] [Module E W]
    (π : Representation E Gf P) (ρW : Representation E ΓF W) (g : Gf) (p : P) (w : W) :
    (externalTensorAdelicGaloisRep π ρW).adelicRep g (p ⊗ₜ[E] w) = π g p ⊗ₜ[E] w := by
  rfl

@[simp]
theorem externalTensorAdelicGaloisRep_galoisRep_tmul {P W : Type*}
    [AddCommGroup P] [Module E P] [AddCommGroup W] [Module E W]
    (π : Representation E Gf P) (ρW : Representation E ΓF W) (γ : ΓF) (p : P) (w : W) :
    (externalTensorAdelicGaloisRep π ρW).galoisRep γ (p ⊗ₜ[E] w) = p ⊗ₜ[E] ρW γ w := by
  rfl

/-- The Matsushima direct-sum representation `⨁_i (π i ⊠ ρW i)` as a commuting
`Gf × ΓF`-representation on `⨁ i : ι, TensorProduct E (P i) (W i)`. -/
noncomputable def matsushimaDirectSumRep {ι : Type*} [DecidableEq ι]
    {P W : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module E (P i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module E (W i)]
    (π : ∀ i, Representation E Gf (P i)) (ρW : ∀ i, Representation E ΓF (W i)) :
    AdelicGaloisRep E Gf ΓF (⨁ i : ι, TensorProduct E (P i) (W i)) where
  adelicRep :=
    { toFun := fun g ↦ DirectSum.lmap fun i ↦ TensorProduct.map (π i g) LinearMap.id
      map_one' := by
        apply DirectSum.linearMap_ext
        intro i
        apply TensorProduct.ext'
        intro p w
        simp
      map_mul' := fun g₁ g₂ ↦ by
        apply DirectSum.linearMap_ext
        intro i
        apply TensorProduct.ext'
        intro p w
        simp [map_mul] }
  galoisRep :=
    { toFun := fun γ ↦ DirectSum.lmap fun i ↦ TensorProduct.map LinearMap.id (ρW i γ)
      map_one' := by
        apply DirectSum.linearMap_ext
        intro i
        apply TensorProduct.ext'
        intro p w
        simp
      map_mul' := fun γ₁ γ₂ ↦ by
        apply DirectSum.linearMap_ext
        intro i
        apply TensorProduct.ext'
        intro p w
        simp [map_mul] }
  comm g γ := by
    apply DirectSum.linearMap_ext
    intro i
    apply TensorProduct.ext'
    intro p w
    simp

@[simp]
theorem matsushimaDirectSumRep_adelicRep_of_tmul {ι : Type*} [DecidableEq ι]
    {P W : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module E (P i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module E (W i)]
    (π : ∀ i, Representation E Gf (P i)) (ρW : ∀ i, Representation E ΓF (W i))
    (g : Gf) (i : ι) (p : P i) (w : W i) :
    (matsushimaDirectSumRep π ρW).adelicRep g
        (DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) i (p ⊗ₜ[E] w)) =
      DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) i (π i g p ⊗ₜ[E] w) := by
  change DirectSum.lmap (fun k ↦ TensorProduct.map (π k g) LinearMap.id)
    (DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) i (p ⊗ₜ[E] w)) = _
  simp

@[simp]
theorem matsushimaDirectSumRep_galoisRep_of_tmul {ι : Type*} [DecidableEq ι]
    {P W : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module E (P i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module E (W i)]
    (π : ∀ i, Representation E Gf (P i)) (ρW : ∀ i, Representation E ΓF (W i))
    (γ : ΓF) (i : ι) (p : P i) (w : W i) :
    (matsushimaDirectSumRep π ρW).galoisRep γ
        (DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) i (p ⊗ₜ[E] w)) =
      DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) i (p ⊗ₜ[E] ρW i γ w) := by
  change DirectSum.lmap (fun k ↦ TensorProduct.map LinearMap.id (ρW k γ))
    (DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) i (p ⊗ₜ[E] w)) = _
  simp

/-- The canonical evaluation map `πf ⊗_E Hom_{Gf}(πf, M) → M` sending `w ⊗ f ↦ f w`. -/
noncomputable def isotypicEvalMap {V W : Type*}
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (πf : Representation E Gf W) (M : AdelicGaloisRep E Gf ΓF V) :
    TensorProduct E W (IsotypicGaloisSpace πf M) →ₗ[E] V :=
  TensorProduct.lift
    { toFun := fun w ↦
        { toFun := fun f ↦ f w
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_add' := fun w₁ w₂ ↦ by ext f; exact map_add f w₁ w₂
      map_smul' := fun c w ↦ by ext f; exact map_smul f c w }

@[simp]
theorem isotypicEvalMap_tmul {V W : Type*}
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (πf : Representation E Gf W) (M : AdelicGaloisRep E Gf ΓF V)
    (w : W) (f : IsotypicGaloisSpace πf M) :
    isotypicEvalMap πf M (w ⊗ₜ[E] f) = f w := by
  rfl

/-- `isotypicEvalMap` intertwines the `Gf`-action on `πf ⊗_E W(πf)` with `M.adelicRep`. -/
theorem isotypicEvalMap_comm_adelic {V W : Type*}
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (πf : Representation E Gf W) (M : AdelicGaloisRep E Gf ΓF V) (g : Gf) :
    isotypicEvalMap πf M ∘ₗ
        (externalTensorAdelicGaloisRep πf (isotypicGaloisRep πf M)).adelicRep g =
      M.adelicRep g ∘ₗ isotypicEvalMap πf M := by
  apply TensorProduct.ext'
  intro w f
  simp only [LinearMap.comp_apply, externalTensorAdelicGaloisRep_adelicRep_tmul,
    isotypicEvalMap_tmul]
  exact DFunLike.congr_fun (f.isIntertwining' g) w

/-- `isotypicEvalMap` intertwines the `ΓF`-action on `πf ⊗_E W(πf)` with `M.galoisRep`. -/
theorem isotypicEvalMap_comm_galois {V W : Type*}
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (πf : Representation E Gf W) (M : AdelicGaloisRep E Gf ΓF V) (γ : ΓF) :
    isotypicEvalMap πf M ∘ₗ
        (externalTensorAdelicGaloisRep πf (isotypicGaloisRep πf M)).galoisRep γ =
      M.galoisRep γ ∘ₗ isotypicEvalMap πf M := by
  apply TensorProduct.ext'
  intro w f
  simp

end MatsushimaDecomposition

section MatsushimaSchurRecovery

open scoped TensorProduct

variable {E Gf ΓF : Type*} [Field E] [Group Gf] [Group ΓF]

/-- Coordinate contraction `P ⊗_E W →ₗ[E] P` along a linear functional `φ : W →ₗ[E] E`. -/
private noncomputable def tensorCoordProj {P W : Type*}
    [AddCommGroup P] [Module E P] [AddCommGroup W] [Module E W]
    (φ : Module.Dual E W) :
    TensorProduct E P W →ₗ[E] P :=
  (TensorProduct.rid E P).toLinearMap.comp (TensorProduct.map LinearMap.id φ)

private theorem tensorCoordProj_tmul {P W : Type*}
    [AddCommGroup P] [Module E P] [AddCommGroup W] [Module E W]
    (φ : Module.Dual E W) (p : P) (w : W) :
    tensorCoordProj φ (p ⊗ₜ[E] w) = φ w • p := by
  simp [tensorCoordProj]

private theorem tensor_eq_sum_coordProj_tmul {P W : Type*}
    [AddCommGroup P] [Module E P] [AddCommGroup W] [Module E W]
    {m : ℕ} (b : Module.Basis (Fin m) E W) (z : TensorProduct E P W) :
    z = ∑ k : Fin m, tensorCoordProj (b.coord k) z ⊗ₜ[E] b k := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro p w
    have hsum : ∑ k : Fin m, ((b.repr w) k • p) ⊗ₜ[E] b k =
        p ⊗ₜ[E] (∑ k : Fin m, (b.repr w) k • b k) := by
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [TensorProduct.smul_tmul]
    simp only [tensorCoordProj_tmul, Module.Basis.coord_apply]
    rw [hsum, b.sum_repr w]
  · intro x y hx hy
    conv_lhs => rw [hx, hy]
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]

/-- Canonical `Gf`-intertwining insertion `W j → Hom_{Gf}(π j, ⨁_i π i ⊗ W i)` sending
`x ↦ (p ↦ DirectSum.of _ j (p ⊗ₜ x))`. -/
noncomputable def matsushimaIsotypicInsert {ι : Type*} [DecidableEq ι]
    {P W : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module E (P i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module E (W i)]
    (π : ∀ i, Representation E Gf (P i)) (ρW : ∀ i, Representation E ΓF (W i)) (j : ι) :
    W j →ₗ[E] IsotypicGaloisSpace (π j) (matsushimaDirectSumRep π ρW) where
  toFun x :=
    { toLinearMap :=
        (DirectSum.lof E ι (fun k ↦ TensorProduct E (P k) (W k)) j).comp
          ((TensorProduct.mk E (P j) (W j)).flip x)
      isIntertwining' := fun g ↦ by
        refine LinearMap.ext fun p ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
          DirectSum.lof_eq_of]
        exact (matsushimaDirectSumRep_adelicRep_of_tmul π ρW g j p x).symm }
  map_add' x₁ x₂ := by
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun p ↦ ?_)
    simp [map_add]
  map_smul' c x := by
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun p ↦ ?_)
    simp [map_smul]

@[simp]
theorem matsushimaIsotypicInsert_apply {ι : Type*} [DecidableEq ι]
    {P W : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module E (P i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module E (W i)]
    (π : ∀ i, Representation E Gf (P i)) (ρW : ∀ i, Representation E ΓF (W i))
    (j : ι) (x : W j) (p : P j) :
    matsushimaIsotypicInsert π ρW j x p =
      DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) j (p ⊗ₜ[E] x) := by
  rfl

/-- **Matsushima Schur Recovery Theorem**: over an algebraically closed field `E`, for any
family of pairwise non-isomorphic finite-dimensional irreducible `Gf`-representations `π` and
finite-dimensional `ΓF`-multiplicity modules `ρW`, the canonical insertion induces a
`ΓF`-representation equivalence
`ρW j ≃ isotypicGaloisRep (π j) (matsushimaDirectSumRep π ρW)`. -/
noncomputable def matsushimaIsotypicEquiv [IsAlgClosed E] {ι : Type*} [DecidableEq ι]
    {P W : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module E (P i)] [∀ i, FiniteDimensional E (P i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module E (W i)] [∀ i, FiniteDimensional E (W i)]
    (π : ∀ i, Representation E Gf (P i)) (ρW : ∀ i, Representation E ΓF (W i))
    [∀ i, (π i).IsIrreducible]
    (hdistinct : ∀ i j, i ≠ j → IsEmpty ((π i).Equiv (π j))) (j : ι) :
    (ρW j).Equiv (isotypicGaloisRep (π j) (matsushimaDirectSumRep π ρW)) := by
  have hinj : Function.Injective (matsushimaIsotypicInsert π ρW j) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hnt : Nontrivial (P j) := by
      have _ : Nontrivial (π j).asModule :=
        IsSimpleModule.nontrivial (MonoidAlgebra E Gf) (π j).asModule
      exact (Representation.asModuleEquiv (π j)).injective.nontrivial
    obtain ⟨p₀, hp₀⟩ := exists_ne (0 : P j)
    let bP := Module.finBasis E (P j)
    have hrepr : bP.repr p₀ ≠ 0 :=
      fun h ↦ hp₀ (bP.repr.injective (h.trans (map_zero bP.repr).symm))
    have hex : ∃ k, bP.coord k p₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hrepr
      ext k
      exact hall k
    rcases hex with ⟨k, hk⟩
    have hcomp : (DirectSum.component E ι (fun i ↦ TensorProduct E (P i) (W i)) j)
        (matsushimaIsotypicInsert π ρW j x p₀) = 0 := by
      rw [hx]; simp
    rw [matsushimaIsotypicInsert_apply, ← DirectSum.lof_eq_of E,
      DirectSum.component.lof_self] at hcomp
    have hact := congrArg
      ((TensorProduct.lid E (W j)).toLinearMap.comp (TensorProduct.map (bP.coord k) LinearMap.id))
      hcomp
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_zero] at hact
    exact (smul_eq_zero.mp hact).resolve_left hk
  have hsurj : Function.Surjective (matsushimaIsotypicInsert π ρW j) := by
    intro f
    let compProj : ∀ (i : ι) (φ : Module.Dual E (W i)),
        Representation.IntertwiningMap (π j) (π i) := fun i φ ↦
      { toLinearMap := (tensorCoordProj φ).comp
          ((DirectSum.component E ι (fun k ↦ TensorProduct E (P k) (W k)) i).comp f.toLinearMap)
        isIntertwining' := fun g ↦ by
          refine LinearMap.ext fun p ↦ ?_
          simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply]
          have hf : f (π j g p) = (matsushimaDirectSumRep π ρW).adelicRep g (f p) :=
            DFunLike.congr_fun (f.isIntertwining' g) p
          rw [hf]
          generalize f p = z
          refine DirectSum.induction_on z ?_ ?_ ?_
          · simp
          · intro k t
            refine TensorProduct.inductionOn t ?_ ?_
            · intro q w
              rw [matsushimaDirectSumRep_adelicRep_of_tmul, ← DirectSum.lof_eq_of E,
                ← DirectSum.lof_eq_of E, DirectSum.component.of, DirectSum.component.of]
              by_cases hki : k = i
              · subst hki
                simp [tensorCoordProj_tmul, map_smul]
              · simp [hki]
            · intro t₁ t₂ ht₁ ht₂
              simp only [map_add] at ht₁ ht₂ ⊢
              rw [ht₁, ht₂]
          · intro z₁ z₂ hz₁ hz₂
            simp only [map_add] at hz₁ hz₂ ⊢
            rw [hz₁, hz₂] }
    have hvan : ∀ i ≠ j, ∀ p : P j,
        DirectSum.component E ι (fun k ↦ TensorProduct E (P k) (W k)) i (f p) = 0 := by
      intro i hij p
      have _ : IsEmpty ((π j).Equiv (π i)) := hdistinct j i hij.symm
      let bW := Module.finBasis E (W i)
      rw [tensor_eq_sum_coordProj_tmul bW
        (DirectSum.component E ι (fun k ↦ TensorProduct E (P k) (W k)) i (f p))]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hzero : compProj i (bW.coord k) = 0 := Subsingleton.elim _ _
      have hp0 : tensorCoordProj (bW.coord k)
          (DirectSum.component E ι (fun l ↦ TensorProduct E (P l) (W l)) i (f p)) = 0 :=
        congrArg (fun φ : Representation.IntertwiningMap (π j) (π i) ↦ φ p) hzero
      rw [hp0, TensorProduct.zero_tmul]
    let bWj := Module.finBasis E (W j)
    have hscalar : ∀ k, ∃ c : E,
        algebraMap E (Representation.IntertwiningMap (π j) (π j)) c =
          compProj j (bWj.coord k) := fun k ↦
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := π j)).2 (compProj j (bWj.coord k))
    choose c hc using hscalar
    refine ⟨∑ k, c k • bWj k, ?_⟩
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun p ↦ ?_)
    change DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) j (p ⊗ₜ[E] ∑ k, c k • bWj k) = f p
    apply DirectSum.ext_iff.mpr
    intro i
    by_cases hij : i = j
    · subst hij
      change DirectSum.component E ι (fun k ↦ TensorProduct E (P k) (W k)) i
        (DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) i (p ⊗ₜ[E] ∑ k, c k • bWj k)) =
        DirectSum.component E ι (fun k ↦ TensorProduct E (P k) (W k)) i (f p)
      rw [← DirectSum.lof_eq_of E, DirectSum.component.lof_self]
      conv_rhs =>
        rw [tensor_eq_sum_coordProj_tmul bWj
          (DirectSum.component E ι (fun k ↦ TensorProduct E (P k) (W k)) i (f p))]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hck : tensorCoordProj (bWj.coord k)
          (DirectSum.component E ι (fun l ↦ TensorProduct E (P l) (W l)) i (f p)) = c k • p :=
        (congrArg (fun φ : Representation.IntertwiningMap (π i) (π i) ↦ φ p) (hc k)).symm
      rw [hck, TensorProduct.smul_tmul]
    · change DirectSum.component E ι (fun k ↦ TensorProduct E (P k) (W k)) i
        (DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) j (p ⊗ₜ[E] ∑ k, c k • bWj k)) =
        DirectSum.component E ι (fun k ↦ TensorProduct E (P k) (W k)) i (f p)
      rw [← DirectSum.lof_eq_of E, DirectSum.component.of,
        dite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hij), hvan i hij p]
  refine Representation.Equiv.mk
    (LinearEquiv.ofBijective (matsushimaIsotypicInsert π ρW j) ⟨hinj, hsurj⟩) ?_
  intro γ
  refine LinearMap.ext fun x ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun p ↦ ?_)
  change DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) j (p ⊗ₜ[E] ρW j γ x) =
    (matsushimaDirectSumRep π ρW).galoisRep γ
      (DirectSum.of (fun k ↦ TensorProduct E (P k) (W k)) j (p ⊗ₜ[E] x))
  exact (matsushimaDirectSumRep_galoisRep_of_tmul π ρW γ j p x).symm

/-- **Matsushima Multiplicity Formula**: under the hypotheses of `matsushimaIsotypicEquiv`, the
`π j`-isotypic Galois module has exact dimension `dim_E (W j)`. -/
theorem finrank_matsushimaIsotypic [IsAlgClosed E] {ι : Type*} [DecidableEq ι]
    {P W : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module E (P i)] [∀ i, FiniteDimensional E (P i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module E (W i)] [∀ i, FiniteDimensional E (W i)]
    (π : ∀ i, Representation E Gf (P i)) (ρW : ∀ i, Representation E ΓF (W i))
    [∀ i, (π i).IsIrreducible]
    (hdistinct : ∀ i j, i ≠ j → IsEmpty ((π i).Equiv (π j))) (j : ι) :
    Module.finrank E (IsotypicGaloisSpace (π j) (matsushimaDirectSumRep π ρW)) =
      Module.finrank E (W j) :=
  (matsushimaIsotypicEquiv π ρW hdistinct j).toLinearEquiv.finrank_eq.symm

end MatsushimaSchurRecovery

section MiddleDegreePacketSpecialization

variable (E : Type*) [Field E]

/-- Archimedean packet direct sum in degree `q` modeling the Matsushima contribution of the
`U(1, n - 1)` discrete-series `L`-packet `r : Fin n` with multiplicities `m r` and compact-factor
cohomology `CompactCohom r`. -/
abbrev ArchPacketCohomSpace (n : ℕ) (m : Fin n → ℕ) (CompactCohom : Fin n → ℕ → Type*)
    [∀ r q, AddCommGroup (CompactCohom r q)] [∀ r q, Module E (CompactCohom r q)] (q : ℕ) :
    Type _ :=
  ⨁ r : Fin n, Fin (m r) →
    TauCeti.GradedTensor E (DiscreteSeriesCohomSpace E n r) (CompactCohom r) q

/-- Exact degree-`q` dimension formula for `ArchPacketCohomSpace`. -/
theorem finrank_archPacketCohomSpace (n : ℕ) (m : Fin n → ℕ) (CompactCohom : Fin n → ℕ → Type*)
    [∀ r q, AddCommGroup (CompactCohom r q)] [∀ r q, Module E (CompactCohom r q)]
    [∀ r q, FiniteDimensional E (CompactCohom r q)] (q : ℕ) :
    Module.finrank E (ArchPacketCohomSpace E n m CompactCohom q) =
      ∑ r : Fin n, m r *
        Module.finrank E
          (TauCeti.GradedTensor E (DiscreteSeriesCohomSpace E n r) (CompactCohom r) q) := by
  change Module.finrank E (⨁ r : Fin n, Fin (m r) →
    TauCeti.GradedTensor E (DiscreteSeriesCohomSpace E n r) (CompactCohom r) q) = _
  rw [Module.finrank_directSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Off-middle vanishing for the `U(1, n - 1)` discrete-series packet**: if each compact factor
is concentrated in degree `0`, then `ArchPacketCohomSpace` vanishes in all degrees `q ≠ n - 1`. -/
theorem finrank_archPacketCohomSpace_eq_zero {n : ℕ} (m : Fin n → ℕ)
    (CompactCohom : Fin n → ℕ → Type*)
    [∀ r q, AddCommGroup (CompactCohom r q)] [∀ r q, Module E (CompactCohom r q)]
    [∀ r q, FiniteDimensional E (CompactCohom r q)]
    (hB : ∀ r q, q ≠ 0 → Module.finrank E (CompactCohom r q) = 0) {q : ℕ} (hq : q ≠ n - 1) :
    Module.finrank E (ArchPacketCohomSpace E n m CompactCohom q) = 0 := by
  rw [finrank_archPacketCohomSpace]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [(finrank_kunneth_discreteSeries_compact E r (CompactCohom r) (hB r)).2 q hq, mul_zero]

/-- **Middle-degree dimension formula for the `U(1, n - 1)` discrete-series packet**: in degree
`q = n - 1`, `dim_E W^{n - 1} = ∑_{r : Fin n} m(r) · dim_E (CompactCohom r 0)`. -/
theorem finrank_archPacketCohomSpace_middle {n : ℕ} (m : Fin n → ℕ)
    (CompactCohom : Fin n → ℕ → Type*)
    [∀ r q, AddCommGroup (CompactCohom r q)] [∀ r q, Module E (CompactCohom r q)]
    [∀ r q, FiniteDimensional E (CompactCohom r q)]
    (hB : ∀ r q, q ≠ 0 → Module.finrank E (CompactCohom r q) = 0) :
    Module.finrank E (ArchPacketCohomSpace E n m CompactCohom (n - 1)) =
      ∑ r : Fin n, m r * Module.finrank E (CompactCohom r 0) := by
  rw [finrank_archPacketCohomSpace]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [(finrank_kunneth_discreteSeries_compact E r (CompactCohom r) (hB r)).1]

/-- **Multiplicity-one RACSDC dimension `n`**: when every discrete-series member in the
`U(1, n - 1)` packet of size `n` occurs with multiplicity `1` and has `1`-dimensional compact
invariants, the middle-degree space has exact dimension `n`. -/
theorem finrank_archPacketCohomSpace_multOne {n : ℕ} (m : Fin n → ℕ)
    (CompactCohom : Fin n → ℕ → Type*)
    [∀ r q, AddCommGroup (CompactCohom r q)] [∀ r q, Module E (CompactCohom r q)]
    [∀ r q, FiniteDimensional E (CompactCohom r q)]
    (hm : ∀ r, m r = 1) (hB0 : ∀ r, Module.finrank E (CompactCohom r 0) = 1)
    (hB : ∀ r q, q ≠ 0 → Module.finrank E (CompactCohom r q) = 0) :
    Module.finrank E (ArchPacketCohomSpace E n m CompactCohom (n - 1)) = n := by
  rw [finrank_archPacketCohomSpace_middle E m CompactCohom hB]
  simp [hm, hB0]

/-- Signed Euler–Poincaré identity for `ArchPacketCohomSpace`:
`(-1)^{n - 1} χ_EP = ∑ r, m r * dim_E (CompactCohom r 0)`. -/
theorem signed_eulerPoincareChar_archPacketCohomSpace {n : ℕ} (m : Fin n → ℕ)
    (CompactCohom : Fin n → ℕ → Type*)
    [∀ r q, AddCommGroup (CompactCohom r q)] [∀ r q, Module E (CompactCohom r q)]
    [∀ r q, FiniteDimensional E (CompactCohom r q)]
    (hB : ∀ r q, q ≠ 0 → Module.finrank E (CompactCohom r q) = 0) :
    (-1 : ℤ) ^ (n - 1) *
        eulerPoincareChar E (ArchPacketCohomSpace E n m CompactCohom) (2 * (n - 1)) =
      (∑ r : Fin n, m r * Module.finrank E (CompactCohom r 0) : ℕ) := by
  rw [signed_eulerPoincareChar_concentrated (by omega)
    (fun q _ hq ↦ finrank_archPacketCohomSpace_eq_zero E m CompactCohom hB hq),
    finrank_archPacketCohomSpace_middle E m CompactCohom hB]

end MiddleDegreePacketSpecialization

/-! ### Section 3: Virtual Representations in `TauCeti.repRing`, Effectiveness, and Duality -/

section VirtualGaloisRepresentations

open scoped CategoryTheory.MonoidalCategory

/-- Sign identity `(-1 : ℤ) ^ Int.natAbs ((i : ℤ) - (d : ℤ)) = (-1 : ℤ) ^ (i + d)` in `ℤ`. -/
theorem neg_one_pow_natAbs_sub (i d : ℕ) :
    (-1 : ℤ) ^ Int.natAbs ((i : ℤ) - (d : ℤ)) = (-1 : ℤ) ^ (i + d) := by
  by_cases h : d ≤ i
  · have hnat : Int.natAbs ((i : ℤ) - (d : ℤ)) = i - d := by omega
    rw [hnat]
    calc
      (-1 : ℤ) ^ (i - d) = (-1 : ℤ) ^ (i - d) * ((-1 : ℤ) ^ 2) ^ d := by norm_num
      _ = (-1 : ℤ) ^ (i - d + 2 * d) := by rw [← pow_mul, ← pow_add]
      _ = (-1 : ℤ) ^ (i + d) := by congr 1; omega
  · have hnat : Int.natAbs ((i : ℤ) - (d : ℤ)) = d - i := by omega
    rw [hnat]
    calc
      (-1 : ℤ) ^ (d - i) = (-1 : ℤ) ^ (d - i) * ((-1 : ℤ) ^ 2) ^ i := by norm_num
      _ = (-1 : ℤ) ^ (d - i + 2 * i) := by rw [← pow_mul, ← pow_add]
      _ = (-1 : ℤ) ^ (i + d) := by congr 1; omega

/-- Field-level integer-exponent sign identity
`(-1 : E) ^ ((i : ℤ) - (d : ℤ)) = (-1 : E) ^ (i + d)`. -/
theorem neg_one_zpow_sub_eq_pow_add {E : Type*} [Field E] (i d : ℕ) :
    (-1 : E) ^ ((i : ℤ) - (d : ℤ)) = (-1 : E) ^ (i + d) := by
  have hne : (-1 : E) ≠ 0 := by simp
  have hinv : (-1 : E) ^ (-(d : ℤ)) = (-1 : E) ^ d := by
    rw [zpow_neg, zpow_natCast]
    rcases neg_one_pow_eq_or E d with h | h <;> simp [h]
  rw [sub_eq_add_neg, zpow_add₀ hne, zpow_natCast, hinv, pow_add]

/-- **Poincaré duality sign symmetry**: reversing degree `i ↦ 2d - i` preserves the middle-degree
alternating sign `(-1)^{i + d}` on `Fin (2 * d + 1)`. -/
theorem poincare_sign_symmetry (d : ℕ) (i : Fin (2 * d + 1)) :
    (-1 : ℤ) ^ (i.rev.val + d) = (-1 : ℤ) ^ (i.val + d) := by
  have hi : i.val ≤ 2 * d := Nat.lt_succ_iff.mp i.isLt
  have hrev : i.rev.val = 2 * d - i.val := by
    rw [Fin.val_rev]
    omega
  have hsum : i.rev.val + d + 2 * i.val = 2 * d + (i.val + d) := by omega
  calc
    (-1 : ℤ) ^ (i.rev.val + d)
        = (-1 : ℤ) ^ (i.rev.val + d) * ((-1 : ℤ) ^ 2) ^ i.val := by norm_num
    _ = (-1 : ℤ) ^ (i.rev.val + d + 2 * i.val) := by rw [← pow_mul, ← pow_add]
    _ = (-1 : ℤ) ^ (2 * d + (i.val + d)) := by rw [hsum]
    _ = ((-1 : ℤ) ^ 2) ^ d * (-1 : ℤ) ^ (i.val + d) := by rw [pow_add, pow_mul]
    _ = (-1 : ℤ) ^ (i.val + d) := by norm_num

universe u v

variable {E : Type u} {ΓF : Type v} [Field E] [Group ΓF]

/-- Alternating virtual cohomology class
`[H^*_ξ] = ∑_{i = 0}^{2d} (-1)^i [H^i]` in `TauCeti.repRing E ΓF`. -/
noncomputable def virtualCohomologyClass {d : ℕ} (H : Fin (2 * d + 1) → FDRep E ΓF) :
    TauCeti.repRing E ΓF :=
  ∑ i : Fin (2 * d + 1), ((-1 : ℤ) ^ i.val) • TauCeti.SplitK0.of (H i)

theorem virtualCohomologyClass_def {d : ℕ} (H : Fin (2 * d + 1) → FDRep E ΓF) :
    virtualCohomologyClass H =
      ∑ i : Fin (2 * d + 1), ((-1 : ℤ) ^ i.val) • TauCeti.SplitK0.of (H i) := by
  rfl

/-- Middle-degree shifted isotypic virtual Galois representation
`R_ξ(π_f) = ∑_{i = 0}^{2d} (-1)^{i - d} [W_ξ^i(π_f)]` in `TauCeti.repRing E ΓF`
(with `(-1)^{i - d} = (-1)^{i + d}`). -/
noncomputable def isotypicVirtualGaloisClass {d : ℕ} (W : Fin (2 * d + 1) → FDRep E ΓF) :
    TauCeti.repRing E ΓF :=
  ∑ i : Fin (2 * d + 1), ((-1 : ℤ) ^ (i.val + d)) • TauCeti.SplitK0.of (W i)

theorem isotypicVirtualGaloisClass_def {d : ℕ} (W : Fin (2 * d + 1) → FDRep E ΓF) :
    isotypicVirtualGaloisClass W =
      ∑ i : Fin (2 * d + 1), ((-1 : ℤ) ^ (i.val + d)) • TauCeti.SplitK0.of (W i) := by
  rfl

/-- A virtual representation in `TauCeti.repRing E ΓF` is effective if it equals the class
`[V]` of an actual finite-dimensional `ΓF`-representation `V : FDRep E ΓF`. -/
def IsEffectiveVirtualRep (x : TauCeti.repRing E ΓF) : Prop :=
  ∃ V : FDRep E ΓF, x = TauCeti.SplitK0.of V

theorem isEffectiveVirtualRep_def (x : TauCeti.repRing E ΓF) :
    IsEffectiveVirtualRep x = ∃ V : FDRep E ΓF, x = TauCeti.SplitK0.of V := by
  rfl

theorem isEffectiveVirtualRep_iff {x : TauCeti.repRing E ΓF} :
    IsEffectiveVirtualRep x ↔ ∃ V : FDRep E ΓF, x = TauCeti.SplitK0.of V := by
  rfl

/-- Alternating sign relation `[H^*] = (-1)^d · R_ξ` in `TauCeti.repRing E ΓF`. -/
theorem virtualCohomologyClass_eq_sign_smul_isotypic {d : ℕ}
    (W : Fin (2 * d + 1) → FDRep E ΓF) :
    virtualCohomologyClass W = ((-1 : ℤ) ^ d) • isotypicVirtualGaloisClass W := by
  rw [virtualCohomologyClass_def, isotypicVirtualGaloisClass_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, ← pow_add]
  have hexp : d + (i.val + d) = i.val + 2 * d := by omega
  rw [hexp, pow_add, pow_mul]
  norm_num

/-- Inverse alternating sign relation `R_ξ = (-1)^d · [H^*]` in `TauCeti.repRing E ΓF`. -/
theorem isotypicVirtualGaloisClass_eq_sign_smul_virtual {d : ℕ}
    (W : Fin (2 * d + 1) → FDRep E ΓF) :
    isotypicVirtualGaloisClass W = ((-1 : ℤ) ^ d) • virtualCohomologyClass W := by
  rw [virtualCohomologyClass_eq_sign_smul_isotypic, smul_smul, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Virtual trace formula for `virtualCohomologyClass H` via `TauCeti.repRingCharacter`. -/
theorem repRingCharacter_virtualCohomologyClass {d : ℕ}
    (H : Fin (2 * d + 1) → FDRep E ΓF) (γ : ΓF) :
    TauCeti.repRingCharacter E ΓF (virtualCohomologyClass H) γ =
      ∑ i : Fin (2 * d + 1), (-1 : E) ^ i.val * (H i).character γ := by
  rw [virtualCohomologyClass_def, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, TauCeti.repRingCharacter_of]
  simp

/-- Virtual trace formula for `isotypicVirtualGaloisClass W` via `TauCeti.repRingCharacter`. -/
theorem repRingCharacter_isotypicVirtualGaloisClass {d : ℕ}
    (W : Fin (2 * d + 1) → FDRep E ΓF) (γ : ΓF) :
    TauCeti.repRingCharacter E ΓF (isotypicVirtualGaloisClass W) γ =
      ∑ i : Fin (2 * d + 1), (-1 : E) ^ (i.val + d) * (W i).character γ := by
  rw [isotypicVirtualGaloisClass_def, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, TauCeti.repRingCharacter_of]
  simp

/-- Virtual dimension formula: evaluating the character of `isotypicVirtualGaloisClass W` at
`γ = 1` yields the middle-degree alternating sum of dimensions. -/
theorem repRingCharacter_isotypicVirtualGaloisClass_one {d : ℕ}
    (W : Fin (2 * d + 1) → FDRep E ΓF) :
    TauCeti.repRingCharacter E ΓF (isotypicVirtualGaloisClass W) 1 =
      ∑ i : Fin (2 * d + 1), (-1 : E) ^ (i.val + d) * (Module.finrank E (W i) : E) := by
  rw [repRingCharacter_isotypicVirtualGaloisClass]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FDRep.char_one]

/-- Natural-number graded extension `(h : PLift (q < 2 * d + 1)) → W ⟨q, h.down⟩` of a bounded
family `W : Fin (2 * d + 1) → FDRep E ΓF` for Euler–Poincaré evaluation. -/
abbrev boundedGradedExtension {d : ℕ} (W : Fin (2 * d + 1) → FDRep E ΓF) (q : ℕ) : Type u :=
  (h : PLift (q < 2 * d + 1)) → (W ⟨q, h.down⟩ : Type u)

private theorem eulerPoincareChar_eq_sum_range (E' : Type*) [Field E'] (H : ℕ → Type*)
    [∀ q, AddCommGroup (H q)] [∀ q, Module E' (H q)] :
    ∀ N : ℕ, eulerPoincareChar E' H N =
      ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ q * (Module.finrank E' (H q) : ℤ)
  | 0 => by simp
  | N + 1 => by
    rw [eulerPoincareChar_succ, eulerPoincareChar_eq_sum_range E' H N, ← Finset.sum_range_succ]

/-- Virtual dimension of `virtualCohomologyClass W` equals the Euler–Poincaré characteristic
`eulerPoincareChar` of `boundedGradedExtension W` cast to `E`. -/
theorem repRingCharacter_virtualCohomologyClass_one_eq_eulerPoincareChar {d : ℕ}
    (W : Fin (2 * d + 1) → FDRep E ΓF) :
    TauCeti.repRingCharacter E ΓF (virtualCohomologyClass W) 1 =
      (eulerPoincareChar E (boundedGradedExtension W) (2 * d) : E) := by
  rw [repRingCharacter_virtualCohomologyClass, eulerPoincareChar_eq_sum_range]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (n := 2 * d + 1)
    (fun q ↦ (-1 : E) ^ q * (Module.finrank E (boundedGradedExtension W q) : E))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FDRep.char_one]
  congr 1
  have hfin : Module.finrank E (boundedGradedExtension W i.val) = Module.finrank E (W i) := by
    let e : boundedGradedExtension W i.val ≃ₗ[E] (W i : Type u) :=
      { toFun := fun f ↦ f ⟨i.isLt⟩
        invFun := fun v _ ↦ v
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq
  rw [hfin]

/-- Virtual dimension of `isotypicVirtualGaloisClass W` equals the signed Euler–Poincaré
characteristic `(-1)^d χ_EP(W)` cast to `E`. -/
theorem repRingCharacter_isotypicVirtualGaloisClass_one_eq_signed_eulerPoincareChar {d : ℕ}
    (W : Fin (2 * d + 1) → FDRep E ΓF) :
    TauCeti.repRingCharacter E ΓF (isotypicVirtualGaloisClass W) 1 =
      ((-1 : ℤ) ^ d * eulerPoincareChar E (boundedGradedExtension W) (2 * d) : E) := by
  rw [isotypicVirtualGaloisClass_eq_sign_smul_virtual, map_zsmul, Pi.smul_apply, zsmul_eq_mul,
    repRingCharacter_virtualCohomologyClass_one_eq_eulerPoincareChar]
  push_cast
  rfl

/-- Any `Subsingleton` representation has trivial class `0` in `TauCeti.repRing E ΓF`. -/
theorem splitK0_of_subsingleton (V : FDRep E ΓF) [Subsingleton V] :
    (TauCeti.SplitK0.of V : TauCeti.repRing E ΓF) = 0 := by
  apply TauCeti.SplitK0.of_eq_zero_of_isZero
  refine ⟨fun X ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩, fun X ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩⟩
  · ext v
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    simp
  · ext x
    exact Subsingleton.elim _ _

/-- **Middle-Degree Effectiveness Theorem**: if a graded family `W : Fin (2 * d + 1) → FDRep E ΓF`
vanishes (`Subsingleton`) outside middle degree `d`, then its isotypic virtual Galois module
`R_ξ(π_f)` equals the genuine effective middle-degree representation `[W^d]` in
`TauCeti.repRing E ΓF`. -/
theorem isotypicVirtualGaloisClass_eq_of_concentrated {d : ℕ}
    (W : Fin (2 * d + 1) → FDRep E ΓF)
    (hvan : ∀ i : Fin (2 * d + 1), i.val ≠ d → Subsingleton (W i)) :
    isotypicVirtualGaloisClass W = TauCeti.SplitK0.of (W ⟨d, by omega⟩) := by
  rw [isotypicVirtualGaloisClass_def, Finset.sum_eq_single ⟨d, by omega⟩]
  · rw [← two_mul, pow_mul]
    norm_num
  · intro i _ hi
    have hne : i.val ≠ d := fun h ↦ hi (Fin.ext h)
    have _ : Subsingleton (W i) := hvan i hne
    rw [splitK0_of_subsingleton, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Under middle-degree concentration, `isotypicVirtualGaloisClass W` is an effective virtual
representation. -/
theorem isEffectiveVirtualRep_isotypic_of_concentrated {d : ℕ}
    (W : Fin (2 * d + 1) → FDRep E ΓF)
    (hvan : ∀ i : Fin (2 * d + 1), i.val ≠ d → Subsingleton (W i)) :
    IsEffectiveVirtualRep (isotypicVirtualGaloisClass W) :=
  ⟨W ⟨d, by omega⟩, isotypicVirtualGaloisClass_eq_of_concentrated W hvan⟩

/-- Under middle-degree concentration, the virtual character of `isotypicVirtualGaloisClass W`
coincides with the genuine character of `W^d` at every `γ : ΓF`. -/
theorem repRingCharacter_isotypic_of_concentrated {d : ℕ}
    (W : Fin (2 * d + 1) → FDRep E ΓF)
    (hvan : ∀ i : Fin (2 * d + 1), i.val ≠ d → Subsingleton (W i)) (γ : ΓF) :
    TauCeti.repRingCharacter E ΓF (isotypicVirtualGaloisClass W) γ =
      (W ⟨d, by omega⟩).character γ := by
  rw [isotypicVirtualGaloisClass_eq_of_concentrated W hvan, TauCeti.repRingCharacter_of]

/-- **Middle-Degree Effectiveness from `finrank = 0`**: finite-dimensional vanishing
`finrank E (W i) = 0` outside degree `d` implies middle-degree effectiveness of
`isotypicVirtualGaloisClass W`. -/
theorem isotypicVirtualGaloisClass_eq_of_finrank_eq_zero {d : ℕ}
    (W : Fin (2 * d + 1) → FDRep E ΓF)
    (hvan : ∀ i : Fin (2 * d + 1), i.val ≠ d → Module.finrank E (W i) = 0) :
    isotypicVirtualGaloisClass W = TauCeti.SplitK0.of (W ⟨d, by omega⟩) := by
  refine isotypicVirtualGaloisClass_eq_of_concentrated W fun i hi ↦ ?_
  have h0 : Module.finrank E (W i) = 0 := hvan i hi
  exact Module.finrank_zero_iff.mp h0

/-- **Fixed-level Matsushima decomposition in `TauCeti.repRing E ΓF`**: if each cohomology group
`[H^i]` decomposes as `∑_{α ∈ S} m_α [W_α^i]`, then
`[H^*] = (-1)^d ∑_{α ∈ S} m_α R(W_α)`. -/
theorem virtualCohomologyClass_matsushima_fixedLevel {S : Type*} [Fintype S] {d : ℕ}
    (m : S → ℕ) (H : Fin (2 * d + 1) → FDRep E ΓF) (W : S → Fin (2 * d + 1) → FDRep E ΓF)
    (hdecomp : ∀ i : Fin (2 * d + 1),
      (TauCeti.SplitK0.of (H i) : TauCeti.repRing E ΓF) =
        ∑ α : S, (m α : ℤ) • TauCeti.SplitK0.of (W α i)) :
    virtualCohomologyClass H =
      ((-1 : ℤ) ^ d) • ∑ α : S, (m α : ℤ) • isotypicVirtualGaloisClass (W α) := by
  rw [virtualCohomologyClass_def]
  have h1 : ∑ i : Fin (2 * d + 1), ((-1 : ℤ) ^ i.val) • TauCeti.SplitK0.of (H i) =
      ∑ α : S, (m α : ℤ) • virtualCohomologyClass (W α) := by
    simp_rw [hdecomp, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [virtualCohomologyClass_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, mul_comm]
  rw [h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [virtualCohomologyClass_eq_sign_smul_isotypic, smul_smul, smul_smul, mul_comm]

/-- **Matsushima Grothendieck-ring factorization in `TauCeti.repRing E (Gf × ΓF)`**:
if each finite-level `Gf × ΓF`-cohomology group `H^i` is isomorphic to the finite direct sum
`⨁_α (π_α ⊠ W_α^i)`, then `[H^*]` factors in `TauCeti.repRing E (Gf × ΓF)` as
`(-1)^d ∑_α [π_α ⊠ 1] * [1 ⊠ R(W_α)]`. -/
theorem virtualCohomologyClass_matsushima_prod {Gf : Type v} [Group Gf]
    {S : Type} [Fintype S] {d : ℕ}
    (π : S → FDRep E Gf) (W : S → Fin (2 * d + 1) → FDRep E ΓF)
    (H : Fin (2 * d + 1) → FDRep E (Gf × ΓF))
    [∀ i, HasBiproduct fun α : S ↦
      (Action.res (FGModuleCat E) (MonoidHom.fst Gf ΓF)).obj (π α) ⊗
      (Action.res (FGModuleCat E) (MonoidHom.snd Gf ΓF)).obj (W α i)]
    (hiso : ∀ i : Fin (2 * d + 1),
      Nonempty (H i ≅ ⨁ fun α : S ↦
        (Action.res (FGModuleCat E) (MonoidHom.fst Gf ΓF)).obj (π α) ⊗
        (Action.res (FGModuleCat E) (MonoidHom.snd Gf ΓF)).obj (W α i))) :
    virtualCohomologyClass H =
      ((-1 : ℤ) ^ d) • ∑ α : S,
        (TauCeti.SplitK0.of
            ((Action.res (FGModuleCat E) (MonoidHom.fst Gf ΓF)).obj (π α)) :
          TauCeti.repRing E (Gf × ΓF)) *
        isotypicVirtualGaloisClass
          (fun i ↦ (Action.res (FGModuleCat E) (MonoidHom.snd Gf ΓF)).obj (W α i)) := by
  rw [virtualCohomologyClass_def]
  have hof : ∀ i : Fin (2 * d + 1),
      (TauCeti.SplitK0.of (H i) : TauCeti.repRing E (Gf × ΓF)) =
        ∑ α : S,
          (TauCeti.SplitK0.of
              ((Action.res (FGModuleCat E) (MonoidHom.fst Gf ΓF)).obj (π α)) :
            TauCeti.repRing E (Gf × ΓF)) *
          TauCeti.SplitK0.of
            ((Action.res (FGModuleCat E) (MonoidHom.snd Gf ΓF)).obj (W α i)) := fun i ↦ by
    rcases hiso i with ⟨e⟩
    rw [TauCeti.SplitK0.of_congr e, TauCeti.SplitK0.of_biproduct]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [TauCeti.SplitK0.of_mul_of]
  simp_rw [hof, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [isotypicVirtualGaloisClass_def, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm, smul_smul, ← pow_add]
  have hexp : d + (i.val + d) = i.val + 2 * d := by omega
  rw [hexp, pow_add, pow_mul]
  norm_num

/-- Character evaluation of the `Gf × ΓF` Matsushima Grothendieck-ring factorization at any pair
`(g, γ) : Gf × ΓF`. -/
theorem repRingCharacter_matsushima_prod {Gf : Type v} [Group Gf]
    {S : Type} [Fintype S] {d : ℕ}
    (π : S → FDRep E Gf) (W : S → Fin (2 * d + 1) → FDRep E ΓF)
    (H : Fin (2 * d + 1) → FDRep E (Gf × ΓF))
    [∀ i, HasBiproduct fun α : S ↦
      (Action.res (FGModuleCat E) (MonoidHom.fst Gf ΓF)).obj (π α) ⊗
      (Action.res (FGModuleCat E) (MonoidHom.snd Gf ΓF)).obj (W α i)]
    (hiso : ∀ i : Fin (2 * d + 1),
      Nonempty (H i ≅ ⨁ fun α : S ↦
        (Action.res (FGModuleCat E) (MonoidHom.fst Gf ΓF)).obj (π α) ⊗
        (Action.res (FGModuleCat E) (MonoidHom.snd Gf ΓF)).obj (W α i)))
    (g : Gf) (γ : ΓF) :
    TauCeti.repRingCharacter E (Gf × ΓF) (virtualCohomologyClass H) (g, γ) =
      (-1 : E) ^ d *
        ∑ α : S, (π α).character g *
          TauCeti.repRingCharacter E ΓF (isotypicVirtualGaloisClass (W α)) γ := by
  rw [virtualCohomologyClass_matsushima_prod π W H hiso, map_zsmul, Pi.smul_apply, zsmul_eq_mul,
    map_sum, Finset.sum_apply]
  have hcast : (((-1 : ℤ) ^ d : ℤ) : E) = (-1 : E) ^ d := by simp
  rw [hcast]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, Pi.mul_apply, TauCeti.repRingCharacter_of, FDRep.character_actionRes,
    MonoidHom.coe_fst, repRingCharacter_isotypicVirtualGaloisClass,
    repRingCharacter_isotypicVirtualGaloisClass]
  congr 1

/-- **Poincaré duality character symmetry on virtual Galois modules**: if `Wdual (2d - i)` is
equivalent to the contragredient dual `(W i)^∨` for every `i : Fin (2 * d + 1)`, then
`tr(γ | R(Wdual)) = tr(γ⁻¹ | R(W))` for every `γ : ΓF`. -/
theorem repRingCharacter_isotypicVirtualGaloisClass_poincareDual {d : ℕ}
    (W Wdual : Fin (2 * d + 1) → FDRep E ΓF)
    (hdual : ∀ i : Fin (2 * d + 1),
      Nonempty (Representation.Equiv (Wdual i.rev).ρ (Representation.dual (W i).ρ))) (γ : ΓF) :
    TauCeti.repRingCharacter E ΓF (isotypicVirtualGaloisClass Wdual) γ =
      TauCeti.repRingCharacter E ΓF (isotypicVirtualGaloisClass W) γ⁻¹ := by
  rw [repRingCharacter_isotypicVirtualGaloisClass, repRingCharacter_isotypicVirtualGaloisClass]
  rw [← Equiv.sum_comp (Equiv.ofBijective Fin.rev Fin.rev_involutive.bijective)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (-1 : E) ^ (i.rev.val + d) * (Wdual i.rev).character γ =
    (-1 : E) ^ (i.val + d) * (W i).character γ⁻¹
  have hsign : (-1 : E) ^ (i.rev.val + d) = (-1 : E) ^ (i.val + d) := by
    have hz := congrArg (Int.cast (R := E)) (poincare_sign_symmetry d i)
    simpa using hz
  rw [hsign]
  congr 1
  rcases hdual i with ⟨e⟩
  rw [← FDRep.character_ρ, ← FDRep.character_ρ, Representation.char_iso e,
    Representation.char_dual]

/-- **Poincaré duality character symmetry from `PoincareDualityPairing`**: any equivariant
Poincaré duality pairing from `HeckeCorrespondenceAction` induces exact dual character symmetry
on the associated shrunk virtual Galois representations in `TauCeti.repRing E ΓF`. -/
theorem repRingCharacter_isotypicVirtualGaloisClass_of_poincareDualityPairing
    {Gf : Type*} [Group Gf] {d : ℕ}
    {H Hdual : Fin (2 * d + 1) → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)] [∀ i, FiniteDimensional E (H i)]
    [∀ i, AddCommGroup (Hdual i)] [∀ i, Module E (Hdual i)] [∀ i, FiniteDimensional E (Hdual i)]
    {M : ∀ i, AdelicGaloisRep E Gf ΓF (H i)} {Mdual : ∀ i, AdelicGaloisRep E Gf ΓF (Hdual i)}
    (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual) (γ : ΓF) :
    TauCeti.repRingCharacter E ΓF
        (isotypicVirtualGaloisClass (fun i ↦ FDRep.ofShrink (M i).galoisRep)) γ =
      TauCeti.repRingCharacter E ΓF
        (isotypicVirtualGaloisClass (fun i ↦ FDRep.ofShrink (Mdual i).galoisRep)) γ⁻¹ := by
  refine repRingCharacter_isotypicVirtualGaloisClass_poincareDual
    (fun i ↦ FDRep.ofShrink (Mdual i).galoisRep)
    (fun i ↦ FDRep.ofShrink (M i).galoisRep) (fun i ↦ ?_) γ
  refine ⟨(FDRep.ofShrinkEquiv (M i.rev).galoisRep).trans ?_⟩
  have hrev : i.rev.rev = i := Fin.rev_rev i
  have h1 : (M i.rev).galoisRep.Equiv (Mdual i.rev.rev).galoisRep.dual :=
    P.poincareDualityRepEquiv i.rev
  rw [hrev] at h1
  exact h1.trans (FDRep.ofShrinkEquiv (Mdual i).galoisRep).symm.dual

end VirtualGaloisRepresentations

/-! ### Section 4: End-to-End Kottwitz–Harris–Taylor `n = 3` and Schur-Recovery Witnesses -/

section IntegratedWitnesses

/-- The 3-dimensional nontrivial Galois representation of `Multiplicative (ZMod 2)` on `Fin 3 → ℂ`
sending `1 ↦ id` and `ofAdd 1 ↦ diag(1, -1, -1)` (trace `3` at `1`, trace `-1` at `ofAdd 1`,
self-dual). -/
private def khtFin3MiddleGaloisRep :
    Representation ℂ (Multiplicative (ZMod 2)) (Fin 3 → ℂ) where
  toFun γ :=
    if γ = 1 then LinearMap.id
    else
      { toFun := fun v ↦ ![v 0, -v 1, -v 2]
        map_add' := fun u v ↦ by
          ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun c v ↦ by
          ext i; fin_cases i <;> simp }
  map_one' := by simp; rfl
  map_mul' γ₁ γ₂ := by
    have hcase : ∀ γ : Multiplicative (ZMod 2),
        γ = 1 ∨ γ = Multiplicative.ofAdd (1 : ZMod 2) := by decide
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      decide
    rcases hcase γ₁ with rfl | rfl <;> rcases hcase γ₂ with rfl | rfl
    · refine LinearMap.ext fun v ↦ funext fun i ↦ ?_; simp
    · refine LinearMap.ext fun v ↦ funext fun i ↦ ?_; simp [hne]
    · refine LinearMap.ext fun v ↦ funext fun i ↦ ?_; simp [hne]
    · refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      simp only [hsq, ↓reduceIte, hne]
      change v i = (![![v 0, -v 1, -v 2] 0, -![v 0, -v 1, -v 2] 1, -![v 0, -v 1, -v 2] 2]) i
      fin_cases i <;> simp

/-- Exact trace of `khtFin3MiddleGaloisRep` at `γ = 1` is `3`. -/
private theorem khtFin3MiddleGaloisRep_char_one :
    khtFin3MiddleGaloisRep.character 1 = 3 := by
  rw [Representation.char_one, Module.finrank_fin_fun]
  norm_num

/-- Exact trace of `khtFin3MiddleGaloisRep` at the nontrivial involution `ofAdd 1` is `-1`. -/
private theorem khtFin3MiddleGaloisRep_char_ofAdd_one :
    khtFin3MiddleGaloisRep.character (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 3))]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, LinearMap.toMatrix_apply,
    Pi.basisFun_repr, Pi.basisFun_apply]
  simp only [khtFin3MiddleGaloisRep, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte,
    LinearMap.coe_mk, AddHom.coe_mk]
  norm_num

/-- Graded `FDRep ℂ (Multiplicative (ZMod 2))` family on `Fin 5` (`d = n - 1 = 2`) concentrated in
middle degree `2` with `W^2 = FDRep.of khtFin3MiddleGaloisRep`. -/
private noncomputable def khtFin3GradedGaloisRep :
    Fin 5 → FDRep ℂ (Multiplicative (ZMod 2)) :=
  fun i ↦
    if i = ⟨2, by decide⟩ then FDRep.of khtFin3MiddleGaloisRep
    else FDRep.of (Representation.trivial ℂ (Multiplicative (ZMod 2)) PUnit)

/-- Compact-factor degree-`0` model `Fin (if q = 0 then 1 else 0) → ℂ` (1-dimensional in degree
`0`, `0`-dimensional in all positive degrees). -/
private abbrev khtFin3CompactCohom : Fin 3 → ℕ → Type :=
  fun _ q ↦ Fin (if q = 0 then 1 else 0) → ℂ

/-- **End-to-end Kottwitz–Harris–Taylor `n = 3` witness**: integrates `HighestWeightParam`,
`AutomorphicLocalSystem`, `HeckeCorrespondenceAction`, and `ShimuraLocalSystems` on a concrete
3-dimensional effective RACSDC-type Galois representation in middle degree `d = 2` (`Fin 5`). -/
private theorem khtFin3_endToEnd_witness :
    have := isHeckeTriple_permFin3Stab0
    let γ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    -- 1. Highest-weight data from `HighestWeightParam`
    regularUnitaryWeightFin2Fin3.purityWeight = -10 ∧
      hodgeTateShiftAsc (![3, 1, 0] : Fin 3 → ℤ) = ![0, 2, 5] ∧
      TauCeti.weylDimension ⟨(![3, 1, 0] : Fin 3 → ℤ), antitone_regular_fin3⟩ = 15 ∧
    -- 2. Archimedean `U(1, 2)` discrete-series packet from `AutomorphicLocalSystem`
      unitaryPacketSize 1 2 = 3 ∧
      Module.finrank ℂ (ArchPacketCohomSpace ℂ 3 (fun _ ↦ 1) khtFin3CompactCohom 2) = 3 ∧
      (∀ q ≠ 2,
        Module.finrank ℂ (ArchPacketCohomSpace ℂ 3 (fun _ ↦ 1) khtFin3CompactCohom q) = 0) ∧
    -- 3. Finite-level Hecke correspondence & Galois commutation from `HeckeCorrespondenceAction`
      (permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset).comp
          (permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset) =
        (2 : ℚ) • LinearMap.id + permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset ∧
      (permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset) ∘ₗ
          permFin3WitnessRep.galoisOnLevel permFin3Stab0 γ =
        permFin3WitnessRep.galoisOnLevel permFin3Stab0 γ ∘ₗ
          (permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset) ∧
    -- 4. Middle-degree effectiveness & exact traces in `TauCeti.repRing`
      isotypicVirtualGaloisClass (d := 2) khtFin3GradedGaloisRep =
        TauCeti.SplitK0.of (khtFin3GradedGaloisRep ⟨2, by decide⟩) ∧
      IsEffectiveVirtualRep (isotypicVirtualGaloisClass (d := 2) khtFin3GradedGaloisRep) ∧
      TauCeti.repRingCharacter ℂ (Multiplicative (ZMod 2))
        (isotypicVirtualGaloisClass (d := 2) khtFin3GradedGaloisRep) 1 = 3 ∧
      TauCeti.repRingCharacter ℂ (Multiplicative (ZMod 2))
        (isotypicVirtualGaloisClass (d := 2) khtFin3GradedGaloisRep) γ = -1 ∧
    -- 5. Poincaré duality sign symmetry & Weil-weight cancellation
      (∀ i : Fin 5, (-1 : ℤ) ^ (i.rev.val + 2) = (-1 : ℤ) ^ (i.val + 2)) ∧
      (regularUnitaryWeightFin2Fin3.purityWeight + 2) +
        (regularUnitaryWeightFin2Fin3.dual.purityWeight + ((2 * (3 - 1) - 2 : ℕ) : ℤ) -
          2 * ((3 - 1 : ℕ) : ℤ)) = 0 := by
  have := isHeckeTriple_permFin3Stab0
  intro γ
  have hB0 : ∀ r : Fin 3, Module.finrank ℂ (khtFin3CompactCohom r 0) = 1 := fun _ ↦ by
    rw [Module.finrank_fin_fun]; rfl
  have hBvan : ∀ r : Fin 3, ∀ q ≠ 0, Module.finrank ℂ (khtFin3CompactCohom r q) = 0 :=
    fun _ q hq ↦ by
      rw [Module.finrank_fin_fun]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hq
  have hvan : ∀ i : Fin 5, i.val ≠ 2 → Subsingleton (khtFin3GradedGaloisRep i) := fun i hi ↦ by
    have hne : i ≠ ⟨2, by decide⟩ := fun h ↦ hi (congrArg Fin.val h)
    unfold khtFin3GradedGaloisRep
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    infer_instance
  have heff : isotypicVirtualGaloisClass (d := 2) khtFin3GradedGaloisRep =
      TauCeti.SplitK0.of (khtFin3GradedGaloisRep ⟨2, by decide⟩) :=
    isotypicVirtualGaloisClass_eq_of_concentrated (d := 2) khtFin3GradedGaloisRep hvan
  have hmid : khtFin3GradedGaloisRep ⟨2, by decide⟩ = FDRep.of khtFin3MiddleGaloisRep := by
    unfold khtFin3GradedGaloisRep
    simp
  refine ⟨regularUnitaryWeightFin2Fin3_purityWeight,
    hodgeTateShiftAsc_regular_fin3,
    weylDimension_regular_fin3,
    unitaryPacketSize_one_pred (n := 3) (by decide),
    finrank_archPacketCohomSpace_multOne ℂ (fun _ ↦ 1) khtFin3CompactCohom
      (fun _ ↦ rfl) hB0 hBvan,
    fun q hq ↦ finrank_archPacketCohomSpace_eq_zero ℂ (fun _ ↦ 1) khtFin3CompactCohom hBvan hq,
    permFin3Witness_heckeOp_quadratic,
    permFin3Witness_galois_nontrivial_comm.2,
    heff,
    ⟨khtFin3GradedGaloisRep ⟨2, by decide⟩, heff⟩,
    ?_, ?_,
    fun i ↦ poincare_sign_symmetry 2 i,
    poincareDuality_weight_add_eq_zero regularUnitaryWeightFin2Fin3 (by decide)⟩
  · rw [heff, TauCeti.repRingCharacter_of, hmid, FDRep.character_of]
    exact khtFin3MiddleGaloisRep_char_one
  · rw [heff, TauCeti.repRingCharacter_of, hmid, FDRep.character_of]
    exact khtFin3MiddleGaloisRep_char_ofAdd_one

/-- Two distinct 1-dimensional irreducible complex representations of `Multiplicative (ZMod 2)`:
index `0` is the trivial character and index `1` is the sign character. -/
private def zmod2TwoIrreps : Fin 2 → Representation ℂ (Multiplicative (ZMod 2)) ℂ
  | 0 => Representation.trivial ℂ (Multiplicative (ZMod 2)) ℂ
  | 1 =>
    { toFun := fun γ ↦ if γ = 1 then LinearMap.id else -LinearMap.id
      map_one' := by simp; rfl
      map_mul' := fun γ₁ γ₂ ↦ by
        have hcase : ∀ γ : Multiplicative (ZMod 2),
            γ = 1 ∨ γ = Multiplicative.ofAdd (1 : ZMod 2) := by decide
        have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
        have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
          decide
        rcases hcase γ₁ with rfl | rfl <;> rcases hcase γ₂ with rfl | rfl
        · ext; simp
        · ext; simp [hne]
        · ext; simp [hne]
        · ext; simp [hne, hsq] }

private theorem zmod2TwoIrreps_isIrreducible (i : Fin 2) : (zmod2TwoIrreps i).IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  have _ : Nontrivial (zmod2TwoIrreps i).asModule :=
    (Representation.asModuleEquiv (zmod2TwoIrreps i)).symm.injective.nontrivial
  refine IsSimpleModule.mk (toIsSimpleOrder := ⟨fun N ↦ ?_⟩)
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    intro x _
    have hne : ∃ y ∈ N, y ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (eq_bot_iff.mpr fun y hy ↦ by simp [h y hy])
    rcases hne with ⟨y, hy, hy0⟩
    have hyc : (Representation.asModuleEquiv (zmod2TwoIrreps i)) y ≠ 0 :=
      fun h ↦ hy0 ((Representation.asModuleEquiv (zmod2TwoIrreps i)).injective
        (h.trans (map_zero _).symm))
    let c : ℂ := ((Representation.asModuleEquiv (zmod2TwoIrreps i)) x) *
      ((Representation.asModuleEquiv (zmod2TwoIrreps i)) y)⁻¹
    have hsmul : (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) c) • y = x := by
      apply (Representation.asModuleEquiv (zmod2TwoIrreps i)).injective
      change ((zmod2TwoIrreps i).asAlgebraHom (MonoidAlgebra.single 1 c))
        ((Representation.asModuleEquiv (zmod2TwoIrreps i)) y) = _
      simp [c, mul_assoc, inv_mul_cancel₀ hyc]
    rw [← hsmul]
    exact N.smul_mem _ hy

private theorem zmod2TwoIrreps_one_ofAdd_one (z : ℂ) :
    zmod2TwoIrreps 1 (Multiplicative.ofAdd (1 : ZMod 2)) z = -z := by
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then LinearMap.id else -LinearMap.id) z = -z
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  rfl

private theorem zmod2TwoIrreps_distinct :
    ∀ i j : Fin 2, i ≠ j → IsEmpty ((zmod2TwoIrreps i).Equiv (zmod2TwoIrreps j)) := by
  intro i j hij
  refine ⟨fun e ↦ ?_⟩
  have h0 : e 1 ≠ 0 := fun h ↦ one_ne_zero (e.injective (h.trans (map_zero e).symm))
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have hact : e (zmod2TwoIrreps 0 (Multiplicative.ofAdd (1 : ZMod 2)) 1) =
        zmod2TwoIrreps 1 (Multiplicative.ofAdd (1 : ZMod 2)) (e 1) :=
      DFunLike.congr_fun (e.isIntertwining' (Multiplicative.ofAdd (1 : ZMod 2))) (1 : ℂ)
    rw [zmod2TwoIrreps_one_ofAdd_one] at hact
    change e 1 = -e 1 at hact
    have h2 : (2 : ℂ) * e 1 = 0 := by linear_combination hact
    exact h0 ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  · have hact : e (zmod2TwoIrreps 1 (Multiplicative.ofAdd (1 : ZMod 2)) 1) =
        zmod2TwoIrreps 0 (Multiplicative.ofAdd (1 : ZMod 2)) (e 1) :=
      DFunLike.congr_fun (e.isIntertwining' (Multiplicative.ofAdd (1 : ZMod 2))) (1 : ℂ)
    rw [zmod2TwoIrreps_one_ofAdd_one, map_neg] at hact
    change -e 1 = e 1 at hact
    have h2 : (2 : ℂ) * e 1 = 0 := by linear_combination -hact
    exact h0 ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  · exact hij rfl

/-- **Matsushima Schur-recovery non-vacuity witness**: on the direct sum
`(trivial ⊠ ℂ²) ⊕ (sign ⊠ ℂ³)` for `Gf = ΓF = Multiplicative (ZMod 2)` over `ℂ`,
`matsushimaIsotypicEquiv` recovers multiplicity `2` for the trivial character and multiplicity `3`
for the sign character. -/
private theorem matsushimaSchurRecovery_zmod2_witness :
    let W : Fin 2 → Type := fun i ↦ Fin (if i = 0 then 2 else 3) → ℂ
    let ρW : ∀ i, Representation ℂ (Multiplicative (ZMod 2)) (W i) :=
      fun i ↦ Representation.trivial ℂ (Multiplicative (ZMod 2)) (W i)
    Module.finrank ℂ
        (IsotypicGaloisSpace (zmod2TwoIrreps 0) (matsushimaDirectSumRep zmod2TwoIrreps ρW)) = 2 ∧
      Module.finrank ℂ
        (IsotypicGaloisSpace (zmod2TwoIrreps 1) (matsushimaDirectSumRep zmod2TwoIrreps ρW)) =
          3 := by
  intro W ρW
  have _ : ∀ i, (zmod2TwoIrreps i).IsIrreducible := zmod2TwoIrreps_isIrreducible
  refine ⟨?_, ?_⟩
  · rw [finrank_matsushimaIsotypic zmod2TwoIrreps ρW zmod2TwoIrreps_distinct 0]
    exact Module.finrank_fin_fun ℂ
  · rw [finrank_matsushimaIsotypic zmod2TwoIrreps ρW zmod2TwoIrreps_distinct 1]
    exact Module.finrank_fin_fun ℂ

/-- Concrete Poincaré duality virtual-character witness: applying
`repRingCharacter_isotypicVirtualGaloisClass_of_poincareDualityPairing` to
`permFin3WitnessPoincareDuality` yields exact character symmetry on `Multiplicative (ZMod 2)`. -/
private theorem permFin3WitnessPoincareDuality_virtualChar_symm (γ : Multiplicative (ZMod 2)) :
    TauCeti.repRingCharacter ℚ (Multiplicative (ZMod 2))
        (isotypicVirtualGaloisClass (d := 1)
          (fun _ : Fin 3 ↦ FDRep.ofShrink permFin3WitnessRep.galoisRep)) γ =
      TauCeti.repRingCharacter ℚ (Multiplicative (ZMod 2))
        (isotypicVirtualGaloisClass (d := 1)
          (fun _ : Fin 3 ↦ FDRep.ofShrink permFin3WitnessRep.galoisRep)) γ⁻¹ :=
  repRingCharacter_isotypicVirtualGaloisClass_of_poincareDualityPairing
    permFin3WitnessPoincareDuality γ

end IntegratedWitnesses

end PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem
