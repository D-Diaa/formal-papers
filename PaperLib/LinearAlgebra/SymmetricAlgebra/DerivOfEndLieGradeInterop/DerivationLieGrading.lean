/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Jacobian
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.OfEnd

import Mathlib.Data.Sym.Card
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Eigenspace
import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Exp
import TauCeti.RingTheory.Derivation.Determinant

/-!
# Lie, Grading, Divergence, Trace, and Unipotent-Shear Bridges for `derivationOfEnd`

This module establishes the interoperability bridge between endomorphism-induced derivations
`SymmetricAlgebra.derivationOfEnd`, the homogeneous grading
`TauCeti.SymmetricAlgebra.homogeneousSubmodule`, Euler's grading operator, coordinate Jacobians and
divergences, traces on symmetric powers, and private integral, rational, and characteristic-`2`
unipotent/modular sharpness verifications, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.SymmetricAlgebra.derivationOfEndHomogeneous`: restriction of
  `SymmetricAlgebra.derivationOfEnd R M` to the degree-`k` homogeneous submodule as a Lie algebra
  homomorphism into `Module.End R (homogeneousSubmodule R M k)`.
* `PaperLib.SymmetricAlgebra.eulerDerivation`: Euler's grading derivation induced by `LinearMap.id`.
* `PaperLib.SymmetricAlgebra.coordDivergence`: coordinate divergence of a symmetric-algebra
  derivation with respect to a finite basis.
* `PaperLib.SymmetricAlgebra.unipotentShear`: upper-unitriangular unipotent shear on `Fin 2 → R`.

## Main results

* `PaperLib.SymmetricAlgebra.derivationOfEnd_lieHom_commutator`,
  `PaperLib.SymmetricAlgebra.derivationOfEnd_injective`,
  `PaperLib.SymmetricAlgebra.decompose_derivationOfEnd`,
  `PaperLib.SymmetricAlgebra.derivationOfEnd_bracket_pderiv`: Lie-bracket identity,
  basis-free injectivity, commutation with homogeneous projections, and partial-derivative bracket.
* `PaperLib.SymmetricAlgebra.derivationOfEnd_id_eulerDegree_simp`,
  `PaperLib.SymmetricAlgebra.eulerDerivation_decompose_eq_sum`,
  `PaperLib.SymmetricAlgebra.iSup_eigenspace_eulerDerivation_eq_top`,
  `PaperLib.SymmetricAlgebra.map_smul_apply_of_eulerDerivation_eq_smul`: Euler's grading identity,
  spectral expansion, integral eigenspace span over a field, and characteristic-zero scaling law.
* `PaperLib.SymmetricAlgebra.coordDivergence_changeOfBasis`,
  `PaperLib.SymmetricAlgebra.derivationOfEnd_trace_jacobian_divergence`,
  `PaperLib.SymmetricAlgebra.trace_derivationOfEndHomogeneous`,
  `PaperLib.SymmetricAlgebra.derivationOfEnd_jacobian_leibniz`,
  `PaperLib.SymmetricAlgebra.derivationOfEnd_jacobian_eq_sub_trace`: basis-change invariance of
  coordinate divergence, trace-divergence equality, symmetric-power trace formula, and Jacobi
  determinant differentiation along `derivationOfEnd`.
* `PaperLib.SymmetricAlgebra.eulerDerivation_homogTwo_zmodTwo_eq_zero`: vanishing of the Euler
  operator on degree-`2` homogeneous elements over `ZMod 2`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  Ch. III, §§6, 8, 10, ISBN 3-540-64243-9, Zbl 0904.00001.
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972]
  (1972), Graduate Texts in Mathematics 9, Springer-Verlag, New York-Berlin, §§2.3, 23.1,
  MR323842.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. XIII, Section 4; Ch. XVI, Section 8,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

symmetric algebra, derivation, Lie algebra homomorphism, Euler derivation, divergence, trace
-/

public section

open TauCeti.SymmetricAlgebra
open scoped DirectSum Matrix

namespace PaperLib.SymmetricAlgebra

/-! ### 1. Lie algebra homomorphism and homogeneous restrictions -/

section LieHomAndGrading

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

variable {R M} in
/-- The Lie bracket of derivations induced by linear endomorphisms equals the derivation induced
by their commutator bracket in `Module.End R M`. -/
theorem derivationOfEnd_lieHom_commutator (f g : Module.End R M) :
    ⁅_root_.SymmetricAlgebra.derivationOfEnd R M f,
        _root_.SymmetricAlgebra.derivationOfEnd R M g⁆ =
      _root_.SymmetricAlgebra.derivationOfEnd R M ⁅f, g⁆ :=
  ((_root_.SymmetricAlgebra.derivationOfEnd R M).map_lie f g).symm

variable {R M} in
/-- Expressing the Lie bracket in `Module.End R M` inside `SymmetricAlgebra.derivationOfEnd` as
`f ∘ₗ g - g ∘ₗ f`. -/
theorem derivationOfEnd_lie_apply (f g : Module.End R M) :
    _root_.SymmetricAlgebra.derivationOfEnd R M ⁅f, g⁆ =
      _root_.SymmetricAlgebra.derivationOfEnd R M (f ∘ₗ g - g ∘ₗ f) := by
  rfl

variable {R M} in
/-- Pointwise commutator identity for `SymmetricAlgebra.derivationOfEnd`. -/
theorem derivationOfEnd_bracket_apply (f g : Module.End R M) (p : _root_.SymmetricAlgebra R M) :
    ⁅_root_.SymmetricAlgebra.derivationOfEnd R M f,
        _root_.SymmetricAlgebra.derivationOfEnd R M g⁆ p =
      _root_.SymmetricAlgebra.derivationOfEnd R M (f ∘ₗ g - g ∘ₗ f) p := by
  rw [derivationOfEnd_lieHom_commutator, derivationOfEnd_lie_apply]

/-- Restriction of `SymmetricAlgebra.derivationOfEnd R M` to the degree-`k` homogeneous
submodule as a Lie algebra homomorphism into `Module.End R (homogeneousSubmodule R M k)`. -/
noncomputable def derivationOfEndHomogeneous (k : ℕ) :
    Module.End R M →ₗ⁅R⁆ Module.End R (homogeneousSubmodule R M k) where
  toFun f :=
    (_root_.SymmetricAlgebra.derivationOfEnd R M f).toLinearMap.restrict
      (fun _ hp ↦ _root_.SymmetricAlgebra.derivationOfEnd_mem_homogeneousSubmodule R M f hp)
  map_add' f g := by
    ext p
    simp [map_add]
  map_smul' r f := by
    ext p
    simp [map_smul]
  map_lie' {f g} := by
    ext p
    have hcomm := congrArg (fun D ↦ D (p : _root_.SymmetricAlgebra R M))
      (derivationOfEnd_lieHom_commutator f g)
    simpa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      Derivation.commutator_apply] using hcomm.symm

/-- Definitional characterization of `derivationOfEndHomogeneous`. -/
theorem derivationOfEndHomogeneous_def (k : ℕ) (f : Module.End R M) :
    derivationOfEndHomogeneous R M k f =
      (_root_.SymmetricAlgebra.derivationOfEnd R M f).toLinearMap.restrict
        (fun _ hp ↦ _root_.SymmetricAlgebra.derivationOfEnd_mem_homogeneousSubmodule R M f hp) := by
  rfl

variable {R M} in
/-- Applying `derivationOfEndHomogeneous R M k f` coerces to applying
`SymmetricAlgebra.derivationOfEnd R M f`. -/
@[simp, grind =]
theorem derivationOfEndHomogeneous_apply (k : ℕ) (f : Module.End R M)
    (p : homogeneousSubmodule R M k) :
    (derivationOfEndHomogeneous R M k f p : _root_.SymmetricAlgebra R M) =
      _root_.SymmetricAlgebra.derivationOfEnd R M f (p : _root_.SymmetricAlgebra R M) := by
  rfl

/-- In degree `0`, `derivationOfEndHomogeneous` vanishes identically. -/
@[simp]
theorem derivationOfEndHomogeneous_zero (f : Module.End R M) :
    derivationOfEndHomogeneous R M 0 f = 0 := by
  ext p
  have hp : (p : _root_.SymmetricAlgebra R M) =
      algebraMap R (_root_.SymmetricAlgebra R M) (homogeneousSubmoduleZeroEquiv R M p) :=
    (algebraMap_homogeneousSubmoduleZeroEquiv_apply R M p).symm
  rw [derivationOfEndHomogeneous_apply, hp, Derivation.map_algebraMap]
  simp

/-- Conjugating the degree-`1` action `derivationOfEndHomogeneous R M 1 f` along
`homogeneousSubmoduleOneEquiv R M` recovers `f`. -/
@[simp]
theorem derivationOfEndHomogeneous_one_conj (f : Module.End R M) :
    (homogeneousSubmoduleOneEquiv R M).conj (derivationOfEndHomogeneous R M 1 f) = f := by
  ext x
  apply (_root_.SymmetricAlgebra.ι_injective R M)
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, ι_homogeneousSubmoduleOneEquiv_apply,
    derivationOfEndHomogeneous_apply, coe_homogeneousSubmoduleOneEquiv_symm_apply,
    _root_.SymmetricAlgebra.derivationOfEnd_ι]

variable {R M} in
/-- Pointwise version of `derivationOfEndHomogeneous_one_conj`. -/
@[simp]
theorem homogeneousSubmoduleOneEquiv_derivationOfEndHomogeneous (f : Module.End R M)
    (p : homogeneousSubmodule R M 1) :
    homogeneousSubmoduleOneEquiv R M (derivationOfEndHomogeneous R M 1 f p) =
      f (homogeneousSubmoduleOneEquiv R M p) := by
  have hp := LinearMap.congr_fun (derivationOfEndHomogeneous_one_conj R M f)
    (homogeneousSubmoduleOneEquiv R M p)
  simpa [LinearEquiv.conj_apply] using hp

/-- The Lie algebra homomorphism `derivationOfEndHomogeneous R M 1` is injective over any
commutative ring and arbitrary module. -/
theorem derivationOfEndHomogeneous_one_injective :
    Function.Injective (derivationOfEndHomogeneous R M 1) := by
  intro f g hfg
  have hc := congrArg (homogeneousSubmoduleOneEquiv R M).conj hfg
  simpa [derivationOfEndHomogeneous_one_conj] using hc

/-- `SymmetricAlgebra.derivationOfEnd R M` is injective over any commutative ring `R` and any
`R`-module `M`, without freeness assumptions. -/
theorem derivationOfEnd_injective :
    Function.Injective (_root_.SymmetricAlgebra.derivationOfEnd R M) := by
  intro f g hfg
  apply derivationOfEndHomogeneous_one_injective R M
  ext p
  exact congrArg (fun D ↦ D (p : _root_.SymmetricAlgebra R M)) hfg

variable {R M} in
/-- `SymmetricAlgebra.derivationOfEnd R M f` commutes with the homogeneous component projections
`DirectSum.decompose (homogeneousSubmodule R M)`. -/
theorem decompose_derivationOfEnd (f : Module.End R M) (p : _root_.SymmetricAlgebra R M)
    (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule R M)
      (_root_.SymmetricAlgebra.derivationOfEnd R M f p) n : _root_.SymmetricAlgebra R M) =
      _root_.SymmetricAlgebra.derivationOfEnd R M f
        (DirectSum.decompose (homogeneousSubmodule R M) p n : _root_.SymmetricAlgebra R M) :=
  (DirectSum.map_decompose_shift (homogeneousSubmodule R M) (homogeneousSubmodule R M)
    (_root_.SymmetricAlgebra.derivationOfEnd R M f).toLinearMap.toAddMonoidHom id
    Function.injective_id
    (fun _ _ hp ↦ _root_.SymmetricAlgebra.derivationOfEnd_mem_homogeneousSubmodule R M f hp)
    n p).symm

variable {R M} in
/-- `SymmetricAlgebra.derivationOfEnd R M f` commutes with `GradedAlgebra.proj` on
`homogeneousSubmodule R M`. -/
theorem gradedAlgebraProj_derivationOfEnd (f : Module.End R M) (p : _root_.SymmetricAlgebra R M)
    (n : ℕ) :
    GradedAlgebra.proj (homogeneousSubmodule R M) n
        (_root_.SymmetricAlgebra.derivationOfEnd R M f p) =
      _root_.SymmetricAlgebra.derivationOfEnd R M f
        (GradedAlgebra.proj (homogeneousSubmodule R M) n p) := by
  simp only [GradedAlgebra.proj_apply]
  exact decompose_derivationOfEnd f p n

variable {R M} in
/-- Action of `SymmetricAlgebra.derivationOfEnd R M f` on single-degree direct-sum components via
`DirectSum.coeAlgHom`. -/
theorem derivationOfEnd_coeAlgHom_of (f : Module.End R M) (k : ℕ)
    (p : homogeneousSubmodule R M k) :
    _root_.SymmetricAlgebra.derivationOfEnd R M f
        (DirectSum.coeAlgHom (homogeneousSubmodule R M)
          (DirectSum.of (fun j ↦ homogeneousSubmodule R M j) k p)) =
      DirectSum.coeAlgHom (homogeneousSubmodule R M)
        (DirectSum.of (fun j ↦ homogeneousSubmodule R M j) k
          (derivationOfEndHomogeneous R M k f p)) := by
  simp only [DirectSum.coeAlgHom_of, derivationOfEndHomogeneous_apply]

variable {R M} in
/-- The Lie bracket of `derivationOfEnd R M f` with a partial derivative `pderiv φ` is the
negated partial derivative `-pderiv (φ ∘ₗ f)`. -/
theorem derivationOfEnd_bracket_pderiv (f : Module.End R M) (φ : Module.Dual R M) :
    ⁅_root_.SymmetricAlgebra.derivationOfEnd R M f, _root_.SymmetricAlgebra.pderiv φ⁆ =
      -_root_.SymmetricAlgebra.pderiv (φ ∘ₗ f) := by
  refine _root_.SymmetricAlgebra.derivation_ext fun x ↦ ?_
  simp [Derivation.commutator_apply]

end LieHomAndGrading

/-! ### 2. Euler grading operator `k · id` on `Sym^k(M)` -/

section EulerOperator

section RingEuler

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The Euler derivation on `SymmetricAlgebra R M`, induced by the identity endomorphism of `M`. -/
noncomputable def eulerDerivation :
    Derivation R (_root_.SymmetricAlgebra R M) (_root_.SymmetricAlgebra R M) :=
  _root_.SymmetricAlgebra.derivationOfEnd R M LinearMap.id

/-- Definitional identity for `eulerDerivation`. -/
theorem eulerDerivation_def :
    eulerDerivation R M = _root_.SymmetricAlgebra.derivationOfEnd R M LinearMap.id := by
  rfl

variable {R M} in
/-- Pointwise evaluation of `eulerDerivation`. -/
theorem eulerDerivation_apply (p : _root_.SymmetricAlgebra R M) :
    eulerDerivation R M p = _root_.SymmetricAlgebra.derivationOfEnd R M LinearMap.id p := by
  rfl

variable {R M} in
/-- `eulerDerivation R M` fixes every generator `SymmetricAlgebra.ι R M x`. -/
@[simp, grind =]
theorem eulerDerivation_iota (x : M) :
    eulerDerivation R M (_root_.SymmetricAlgebra.ι R M x) =
      _root_.SymmetricAlgebra.ι R M x := by
  simp [eulerDerivation_def]

variable {R M} in
/-- `eulerDerivation` preserves every homogeneous submodule. -/
theorem eulerDerivation_mem_homogeneousSubmodule {k : ℕ} {p : _root_.SymmetricAlgebra R M}
    (hp : p ∈ homogeneousSubmodule R M k) :
    eulerDerivation R M p ∈ homogeneousSubmodule R M k :=
  _root_.SymmetricAlgebra.derivationOfEnd_mem_homogeneousSubmodule R M LinearMap.id hp

variable {R M} in
/-- `eulerDerivation` commutes with every endomorphism-induced derivation `derivationOfEnd R M f`.
-/
theorem eulerDerivation_comm_derivationOfEnd (f : Module.End R M) :
    ⁅eulerDerivation R M, _root_.SymmetricAlgebra.derivationOfEnd R M f⁆ = 0 := by
  rw [eulerDerivation_def, derivationOfEnd_lieHom_commutator, derivationOfEnd_lie_apply]
  have hid : LinearMap.id ∘ₗ f - f ∘ₗ LinearMap.id = 0 := by
    rw [LinearMap.id_comp, LinearMap.comp_id, sub_self]
  rw [hid, map_zero]

variable {R M} in
/-- The Lie bracket of `eulerDerivation` with `pderiv φ` is `-pderiv φ`. -/
theorem eulerDerivation_bracket_pderiv (φ : Module.Dual R M) :
    ⁅eulerDerivation R M, _root_.SymmetricAlgebra.pderiv φ⁆ =
      -_root_.SymmetricAlgebra.pderiv φ := by
  rw [eulerDerivation_def, derivationOfEnd_bracket_pderiv, LinearMap.comp_id]

variable {R M} in
/-- Euler's identity in membership form: `derivationOfEnd R M LinearMap.id` acts as `k • ·` on
degree-`k` homogeneous elements. -/
theorem derivationOfEnd_id_of_mem_homogeneousSubmodule {k : ℕ} {p : _root_.SymmetricAlgebra R M}
    (hp : p ∈ homogeneousSubmodule R M k) :
    _root_.SymmetricAlgebra.derivationOfEnd R M LinearMap.id p = k • p := by
  have h := AlgHom.apply_derivationOfEnd_eq_mul_of_mem_homogeneousSubmodule
    (AlgHom.id R (_root_.SymmetricAlgebra R M)) (f := LinearMap.id)
    (c := (1 : _root_.SymmetricAlgebra R M)) (fun x ↦ by simp) hp
  simpa [nsmul_eq_mul] using h

variable {R M} in
/-- Euler's identity for subtype elements of `homogeneousSubmodule R M k`. -/
@[scoped simp]
theorem derivationOfEnd_id_eulerDegree_simp {k : ℕ} (p : homogeneousSubmodule R M k) :
    _root_.SymmetricAlgebra.derivationOfEnd R M LinearMap.id
        (p : _root_.SymmetricAlgebra R M) =
      k • (p : _root_.SymmetricAlgebra R M) :=
  derivationOfEnd_id_of_mem_homogeneousSubmodule p.2

variable {R M} in
/-- Membership version of Euler's identity for `eulerDerivation`. -/
theorem eulerDerivation_of_mem_homogeneousSubmodule {k : ℕ} {p : _root_.SymmetricAlgebra R M}
    (hp : p ∈ homogeneousSubmodule R M k) :
    eulerDerivation R M p = k • p :=
  derivationOfEnd_id_of_mem_homogeneousSubmodule hp

/-- On `Sym^k(M)`, `derivationOfEndHomogeneous R M k LinearMap.id` acts as `k • id`. -/
theorem derivationOfEndHomogeneous_id (k : ℕ) :
    derivationOfEndHomogeneous R M k LinearMap.id =
      k • (LinearMap.id : Module.End R (homogeneousSubmodule R M k)) := by
  ext p
  simp

variable {R M} in
/-- Scalar multiple of the identity acts as `(k • r) • p` on degree-`k` homogeneous elements. -/
theorem derivationOfEnd_smul_id_of_mem (r : R) {k : ℕ} {p : _root_.SymmetricAlgebra R M}
    (hp : p ∈ homogeneousSubmodule R M k) :
    _root_.SymmetricAlgebra.derivationOfEnd R M (r • LinearMap.id) p = (k • r) • p := by
  rw [map_smul, smul_apply, derivationOfEnd_id_of_mem_homogeneousSubmodule hp, smul_assoc,
    smul_comm]

variable {R M} in
/-- Decomposition expansion of `eulerDerivation`: `eulerDerivation R M p` equals the sum of
`k • (decompose p k)` over the homogeneous support of `p`. -/
theorem eulerDerivation_decompose_eq_sum (p : _root_.SymmetricAlgebra R M)
    [∀ (k : ℕ) (x : homogeneousSubmodule R M k), Decidable (x ≠ 0)] :
    eulerDerivation R M p =
      ∑ k ∈ (DirectSum.decompose (homogeneousSubmodule R M) p).support,
        k • (DirectSum.decompose (homogeneousSubmodule R M) p k : _root_.SymmetricAlgebra R M) := by
  conv_lhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule R M) p]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    eulerDerivation_of_mem_homogeneousSubmodule (SetLike.coe_mem _)

variable {R M} in
/-- Every homogeneous element of degree `k` lies in the `(k : R)`-eigenspace kernel
`LinearMap.ker ((eulerDerivation R M).toLinearMap - (k : R) • LinearMap.id)`. -/
theorem eulerDerivation_mem_eigenspace_of_mem_homogeneousSubmodule {k : ℕ}
    {p : _root_.SymmetricAlgebra R M} (hp : p ∈ homogeneousSubmodule R M k) :
    p ∈ LinearMap.ker ((eulerDerivation R M).toLinearMap - (k : R) • LinearMap.id) := by
  rw [← Module.End.one_eq_id, ← Module.End.eigenspace_def, Module.End.mem_eigenspace_iff]
  change eulerDerivation R M p = (k : R) • p
  rw [eulerDerivation_of_mem_homogeneousSubmodule hp, Nat.cast_smul_eq_nsmul]

end RingEuler

section FieldEuler

private theorem iSup_eigenspace_id_eq_top (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    ⨆ j : ℤ, Module.End.eigenspace (LinearMap.id : Module.End K M) (j : K) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ Submodule.mem_iSup_of_mem (1 : ℤ) ?_
  simp

/-- Over a field `K`, the integral eigenspace kernels
`LinearMap.ker ((eulerDerivation K M).toLinearMap - (w : K) • LinearMap.id)` span
`SymmetricAlgebra K M`. -/
theorem iSup_eigenspace_eulerDerivation_eq_top (K M : Type*) [Field K] [AddCommGroup M]
    [Module K M] :
    ⨆ w : ℤ,
      LinearMap.ker ((eulerDerivation K M).toLinearMap - (w : K) • LinearMap.id) = ⊤ := by
  simpa only [Module.End.eigenspace_def, Module.End.one_eq_id, eulerDerivation_def] using
    _root_.SymmetricAlgebra.iSup_eigenspace_derivationOfEnd_eq_top (iSup_eigenspace_id_eq_top K M)

/-- Over a field `K` of characteristic zero, every weight-`w` eigenvector of `eulerDerivation` is
scaled by `c ^ w` under `SymmetricAlgebra.map K (c • LinearMap.id)`. -/
theorem map_smul_apply_of_eulerDerivation_eq_smul {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] (c : Kˣ) {w : ℤ} {p : _root_.SymmetricAlgebra K M}
    (hp : eulerDerivation K M p = (w : K) • p) :
    _root_.SymmetricAlgebra.map K ((c : K) • LinearMap.id) p = ((c ^ w : Kˣ) : K) • p := by
  refine _root_.SymmetricAlgebra.map_apply_of_derivationOfEnd_eq_smul
    (iSup_eigenspace_id_eq_top K M) (c := c) (fun j m hm ↦ ?_) hp
  rw [Module.End.mem_eigenspace_iff, LinearMap.id_apply] at hm
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hj1 : (j : K) = ((1 : ℤ) : K) := by
      have : ((1 : K) - (j : K)) • m = 0 := by
        rw [sub_smul, one_smul, ← hm, sub_self]
      rcases smul_eq_zero.mp this with h0 | h0
      · rw [Int.cast_one]
        exact (sub_eq_zero.mp h0).symm
      · exact absurd h0 hm0
    have hj : j = 1 := Int.cast_injective hj1
    subst hj
    simp

end FieldEuler

end EulerOperator

/-! ### 3. Trace, Jacobian matrix, and coordinate divergence -/

section TraceAndDivergence

section CoordinateDivergence

variable {R M n : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype n]

/-- The coordinate divergence of a derivation `D` of `SymmetricAlgebra R M` with respect to a
finite basis `b`: the trace of the Jacobian matrix of `i ↦ D (ι (b i))`. -/
noncomputable def coordDivergence (b : Module.Basis n R M)
    (D : Derivation R (_root_.SymmetricAlgebra R M) (_root_.SymmetricAlgebra R M)) :
    _root_.SymmetricAlgebra R M :=
  (_root_.SymmetricAlgebra.jacobianMatrix b
    fun i ↦ D (_root_.SymmetricAlgebra.ι R M (b i))).trace

/-- Definitional identity for `coordDivergence`. -/
theorem coordDivergence_def (b : Module.Basis n R M)
    (D : Derivation R (_root_.SymmetricAlgebra R M) (_root_.SymmetricAlgebra R M)) :
    coordDivergence b D =
      (_root_.SymmetricAlgebra.jacobianMatrix b
        fun i ↦ D (_root_.SymmetricAlgebra.ι R M (b i))).trace := by
  rfl

/-- Explicit coordinate sum formula for `coordDivergence`. -/
@[simp, grind =]
theorem coordDivergence_eq_sum (b : Module.Basis n R M)
    (D : Derivation R (_root_.SymmetricAlgebra R M) (_root_.SymmetricAlgebra R M)) :
    coordDivergence b D =
      ∑ i : n, _root_.SymmetricAlgebra.pderiv (b.coord i)
        (D (_root_.SymmetricAlgebra.ι R M (b i))) := by
  rw [coordDivergence_def]
  simp [Matrix.trace, _root_.SymmetricAlgebra.jacobianMatrix_apply]

/-- `coordDivergence` is additive in the derivation. -/
theorem coordDivergence_add (b : Module.Basis n R M)
    (D₁ D₂ : Derivation R (_root_.SymmetricAlgebra R M) (_root_.SymmetricAlgebra R M)) :
    coordDivergence b (D₁ + D₂) = coordDivergence b D₁ + coordDivergence b D₂ := by
  simp [Finset.sum_add_distrib]

/-- `coordDivergence` vanishes on the zero derivation. -/
theorem coordDivergence_zero (b : Module.Basis n R M) :
    coordDivergence b
      (0 : Derivation R (_root_.SymmetricAlgebra R M) (_root_.SymmetricAlgebra R M)) = 0 := by
  simp

/-- `coordDivergence` is `R`-linear in the derivation. -/
theorem coordDivergence_smul (b : Module.Basis n R M) (r : R)
    (D : Derivation R (_root_.SymmetricAlgebra R M) (_root_.SymmetricAlgebra R M)) :
    coordDivergence b (r • D) = r • coordDivergence b D := by
  simp [Finset.smul_sum]

/-- Product rule for `coordDivergence` under multiplication by `p : SymmetricAlgebra R M`. -/
theorem coordDivergence_algSmul (b : Module.Basis n R M) (p : _root_.SymmetricAlgebra R M)
    (D : Derivation R (_root_.SymmetricAlgebra R M) (_root_.SymmetricAlgebra R M)) :
    coordDivergence b (p • D) =
      p * coordDivergence b D +
        ∑ i : n, _root_.SymmetricAlgebra.pderiv (b.coord i) p *
          D (_root_.SymmetricAlgebra.ι R M (b i)) := by
  simp only [coordDivergence_eq_sum, smul_apply, smul_eq_mul, Derivation.leibniz, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- `coordDivergence` is invariant under arbitrary change of finite basis. -/
theorem coordDivergence_changeOfBasis {n' : Type*} [Fintype n'] (b : Module.Basis n R M)
    (b' : Module.Basis n' R M)
    (D : Derivation R (_root_.SymmetricAlgebra R M) (_root_.SymmetricAlgebra R M)) :
    coordDivergence b' D = coordDivergence b D := by
  classical
  simp only [coordDivergence_eq_sum]
  -- Step 1: Expand `D (ι (b' j))` in the `b`-basis and apply the chain rule for `pderiv`.
  have hb' : ∀ j : n',
      D (_root_.SymmetricAlgebra.ι R M (b' j)) =
        ∑ k : n, algebraMap R (_root_.SymmetricAlgebra R M) (b.coord k (b' j)) *
          D (_root_.SymmetricAlgebra.ι R M (b k)) := by
    intro j
    conv_lhs => rw [← b.sum_repr (b' j)]
    simp only [map_sum, map_smul, Algebra.smul_def, Module.Basis.coord_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_algebraMap, mul_zero,
      add_zero]
  have h1 : ∀ j : n',
      _root_.SymmetricAlgebra.pderiv (b'.coord j) (D (_root_.SymmetricAlgebra.ι R M (b' j))) =
        ∑ k : n, ∑ i : n,
          algebraMap R (_root_.SymmetricAlgebra R M) (b.coord k (b' j) * b'.coord j (b i)) *
            _root_.SymmetricAlgebra.pderiv (b.coord i)
              (D (_root_.SymmetricAlgebra.ι R M (b k))) := by
    intro j
    rw [hb' j, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_algebraMap, mul_zero,
      add_zero, _root_.SymmetricAlgebra.pderiv_eq_sum b (b'.coord j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
  -- Step 2: Exchange summation order and contract the dual transition matrices.
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ i : n,
      (∑ j : n', b.coord k (b' j) * b'.coord j (b i)) = if i = k then 1 else 0 := by
    intro i
    have hcoord := congrArg (b.coord k) (by simp [Module.Basis.coord_apply] :
      (∑ j : n', b'.coord j (b i) • b' j) = b i)
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply] at hcoord
    simpa [mul_comm, eq_comm] using hcoord.symm
  simp only [← Finset.sum_mul, ← map_sum, hinner]
  simp

/-- The Jacobian matrix of `i ↦ derivationOfEnd R M f (ι (b i))` equals the image in
`SymmetricAlgebra R M` of the transpose of `LinearMap.toMatrix b b f`. -/
theorem jacobianMatrix_derivationOfEnd [DecidableEq n] (b : Module.Basis n R M)
    (f : Module.End R M) :
    _root_.SymmetricAlgebra.jacobianMatrix b
        (fun i ↦ _root_.SymmetricAlgebra.derivationOfEnd R M f
          (_root_.SymmetricAlgebra.ι R M (b i))) =
      (algebraMap R (_root_.SymmetricAlgebra R M)).mapMatrix
        ((LinearMap.toMatrix b b f)ᵀ) := by
  ext i j
  simp [_root_.SymmetricAlgebra.jacobianMatrix_apply, LinearMap.toMatrix_apply]

/-- The Jacobian determinant of `i ↦ derivationOfEnd R M f (ι (b i))` equals `algebraMap R _
(LinearMap.det f)`. -/
theorem jacobian_derivationOfEnd [DecidableEq n] (b : Module.Basis n R M) (f : Module.End R M) :
    _root_.SymmetricAlgebra.jacobian b
        (fun i ↦ _root_.SymmetricAlgebra.derivationOfEnd R M f
          (_root_.SymmetricAlgebra.ι R M (b i))) =
      algebraMap R (_root_.SymmetricAlgebra R M) (LinearMap.det f) := by
  rw [_root_.SymmetricAlgebra.jacobian_def, jacobianMatrix_derivationOfEnd, ← RingHom.map_det,
    Matrix.det_transpose, ← LinearMap.det_toMatrix b f]

/-- The trace of the Jacobian matrix of `i ↦ derivationOfEnd R M f (ι (b i))` equals
`algebraMap R (SymmetricAlgebra R M) (LinearMap.trace R M f)`. -/
theorem derivationOfEnd_trace_jacobian_divergence (b : Module.Basis n R M)
    (f : Module.End R M) :
    (_root_.SymmetricAlgebra.jacobianMatrix b
      (fun i ↦ _root_.SymmetricAlgebra.derivationOfEnd R M f
        (_root_.SymmetricAlgebra.ι R M (b i)))).trace =
      algebraMap R (_root_.SymmetricAlgebra R M) (LinearMap.trace R M f) := by
  classical
  rw [jacobianMatrix_derivationOfEnd]
  simp only [RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, Matrix.trace_transpose,
    ← LinearMap.trace_eq_matrix_trace R b f]

/-- The coordinate divergence of `SymmetricAlgebra.derivationOfEnd R M f` is the image of
`LinearMap.trace R M f`. -/
theorem coordDivergence_derivationOfEnd (b : Module.Basis n R M) (f : Module.End R M) :
    coordDivergence b (_root_.SymmetricAlgebra.derivationOfEnd R M f) =
      algebraMap R (_root_.SymmetricAlgebra R M) (LinearMap.trace R M f) :=
  derivationOfEnd_trace_jacobian_divergence b f

/-- Explicit sum identity equating the coordinate partial divergence of `derivationOfEnd R M f`
to `algebraMap R (SymmetricAlgebra R M) (LinearMap.trace R M f)`. -/
theorem sum_pderiv_derivationOfEnd_eq_trace (b : Module.Basis n R M) (f : Module.End R M) :
    ∑ i : n, _root_.SymmetricAlgebra.pderiv (b.coord i)
      (_root_.SymmetricAlgebra.derivationOfEnd R M f (_root_.SymmetricAlgebra.ι R M (b i))) =
      algebraMap R (_root_.SymmetricAlgebra R M) (LinearMap.trace R M f) := by
  rw [← coordDivergence_eq_sum, coordDivergence_derivationOfEnd]

section DivergenceLie

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every commutator of endomorphism-induced derivations has zero coordinate divergence. -/
theorem coordDivergence_derivationOfEnd_lie (b : Module.Basis n R M) (f g : Module.End R M) :
    coordDivergence b
      ⁅_root_.SymmetricAlgebra.derivationOfEnd R M f,
          _root_.SymmetricAlgebra.derivationOfEnd R M g⁆ = 0 := by
  rw [derivationOfEnd_lieHom_commutator, coordDivergence_derivationOfEnd, LinearMap.trace_lie,
    map_zero]

end DivergenceLie

/-- The coordinate divergence of `eulerDerivation R M` equals the rank of `M`. -/
theorem coordDivergence_eulerDerivation (b : Module.Basis n R M) :
    coordDivergence b (eulerDerivation R M) =
      algebraMap R (_root_.SymmetricAlgebra R M) (Module.finrank R M : R) := by
  have hfree : Module.Free R M := Module.Free.of_basis b
  have hfin : Module.Finite R M := Module.Finite.of_basis b
  rw [eulerDerivation_def, coordDivergence_derivationOfEnd, LinearMap.trace_id]

end CoordinateDivergence

section HomogeneousTrace

/-- Private helper: Leibniz rule for any derivation applied to a multiset product. -/
private theorem derivation_multiset_prod {R A ι : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (D : Derivation R A A) (g : ι → A) [DecidableEq ι] (s : Multiset ι) :
    D (s.map g).prod =
      (s.map fun a ↦ ((s.erase a).map g).prod * D (g a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head,
      add_comm (g a * (t.map fun a ↦ ((t.erase a).map g).prod * D (g a)).sum)]
    congr 1
    change AddMonoidHom.mulLeft (g a) _ = _
    rw [map_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr (Eq.refl t) fun x hx ↦ ?_)
    have hx' : (a ::ₘ t).erase x = a ::ₘ (t.erase x) := by
      by_cases hxa : x = a
      · subst hxa
        rw [Multiset.erase_cons_head, Multiset.cons_erase hx]
      · exact Multiset.erase_cons_tail t (Ne.symm hxa)
    dsimp only [Function.comp_apply, AddMonoidHom.coe_mulLeft]
    rw [hx', Multiset.map_cons, Multiset.prod_cons, mul_assoc]

/-- Private helper: polynomial equivalence of a product of basis generators is a monomial. -/
private theorem equivMvPolynomial_multiset_prod {R M ι : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) [DecidableEq ι] (t : Multiset ι) :
    _root_.SymmetricAlgebra.equivMvPolynomial b
        ((t.map fun j ↦ _root_.SymmetricAlgebra.ι R M (b j)).prod) =
      MvPolynomial.monomial (Multiset.toFinsupp t) (1 : R) := by
  induction t using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, map_one, Multiset.toFinsupp_zero,
      ← MvPolynomial.C_apply, MvPolynomial.C_1]
  | cons a u ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih,
      _root_.SymmetricAlgebra.equivMvPolynomial_ι, Module.Basis.constr_basis, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, ← Multiset.singleton_add, map_add,
      Multiset.toFinsupp_singleton, add_comm]

/-- Private helper: express `(t.map g).sum` over `Fintype ι` weighted by multiplicities. -/
private theorem multiset_map_sum_eq_sum_count {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (t : Multiset ι) (g : ι → R) :
    (t.map g).sum = ∑ i : ι, (t.count i : R) * g i := by
  rw [Finset.sum_multiset_map_count]
  refine (Finset.sum_subset (Finset.subset_univ t.toFinset) fun i _ hi ↦ ?_).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  · rw [Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hi), zero_smul]
  · rw [nsmul_eq_mul]

/-- Private helper: diagonal entry of `derivationOfEndHomogeneous R M k f` in the monomial basis
`b.symmetricAlgebraHomogeneous k`. -/
private theorem toMatrix_derivationOfEndHomogeneous_diag {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M)
    (f : Module.End R M) (k : ℕ) (s : Sym ι k) :
    LinearMap.toMatrix (b.symmetricAlgebraHomogeneous k) (b.symmetricAlgebraHomogeneous k)
        (derivationOfEndHomogeneous R M k f) s s =
      ∑ i : ι, ((s : Multiset ι).count i : R) * LinearMap.toMatrix b b f i i := by
  let B := b.symmetricAlgebraHomogeneous k
  let e := _root_.SymmetricAlgebra.equivMvPolynomial b
  -- Step 1: Extract basis coordinates in `B` via `equivMvPolynomial` coefficients.
  have hcoeff : ∀ y : homogeneousSubmodule R M k,
      B.repr y s =
        (e (y : _root_.SymmetricAlgebra R M)).coeff (Multiset.toFinsupp (s : Multiset ι)) := by
    intro y
    conv_rhs => rw [← B.sum_repr y]
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, smul_eq_mul,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
    rw [Finset.sum_eq_single s]
    · simp only [e]
      rw [equivMvPolynomial_symmetricAlgebraHomogeneous_apply, Sym.coe_equivFinsuppDegree_apply,
        MvPolynomial.coeff_monomial]
      simp
    · intro t _ hts
      have hne : Multiset.toFinsupp (t : Multiset ι) ≠ Multiset.toFinsupp (s : Multiset ι) :=
        fun h ↦ hts (Subtype.ext (Multiset.toFinsupp.injective h))
      simp only [e]
      rw [equivMvPolynomial_symmetricAlgebraHomogeneous_apply, Sym.coe_equivFinsuppDegree_apply,
        MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · exact fun hs ↦ absurd (Finset.mem_univ s) hs
  -- Step 2: Differentiate the monomial product and expand each factor in the basis `b`.
  rw [LinearMap.toMatrix_apply, hcoeff, derivationOfEndHomogeneous_apply,
    b.coe_symmetricAlgebraHomogeneous_apply,
    derivation_multiset_prod (_root_.SymmetricAlgebra.derivationOfEnd R M f)
      (fun i ↦ _root_.SymmetricAlgebra.ι R M (b i)) (s : Multiset ι)]
  have hmap : ∀ a : ι,
      e ((((s : Multiset ι).erase a).map fun j ↦ _root_.SymmetricAlgebra.ι R M (b j)).prod *
          _root_.SymmetricAlgebra.derivationOfEnd R M f (_root_.SymmetricAlgebra.ι R M (b a))) =
        ∑ i : ι, LinearMap.toMatrix b b f i a •
          MvPolynomial.monomial
            (Multiset.toFinsupp ((s : Multiset ι).erase a) + Finsupp.single i 1) 1 := by
    intro a
    have hder : e (_root_.SymmetricAlgebra.derivationOfEnd R M f
        (_root_.SymmetricAlgebra.ι R M (b a))) =
        ∑ i : ι, LinearMap.toMatrix b b f i a • MvPolynomial.X (R := R) i := by
      rw [_root_.SymmetricAlgebra.derivationOfEnd_ι]
      conv_lhs => rw [← b.sum_repr (f (b a))]
      simp only [map_sum, map_smul, e, _root_.SymmetricAlgebra.equivMvPolynomial_ι,
        Module.Basis.constr_basis, LinearMap.toMatrix_apply]
    rw [map_mul, equivMvPolynomial_multiset_prod b ((s : Multiset ι).erase a), hder, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, mul_comm (MvPolynomial.monomial _ 1),
      mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  -- Step 3: Isolate the diagonal coefficient at `s` and collect multiplicities.
  rw [map_multiset_sum, Multiset.map_map,
    ← MvPolynomial.coeffAddMonoidHom_apply, map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, MvPolynomial.coeffAddMonoidHom_apply, hmap]
  have hterm : ∀ a ∈ (s : Multiset ι),
      ((∑ i : ι, LinearMap.toMatrix b b f i a •
        MvPolynomial.monomial
          (Multiset.toFinsupp ((s : Multiset ι).erase a) + Finsupp.single i 1) 1 :
          MvPolynomial ι R).coeff (Multiset.toFinsupp (s : Multiset ι))) =
        LinearMap.toMatrix b b f a a := by
    intro a ha
    have hadd : Multiset.toFinsupp ((s : Multiset ι).erase a) + Finsupp.single a 1 =
        Multiset.toFinsupp (s : Multiset ι) := by
      rw [← Multiset.toFinsupp_singleton, ← map_add, add_comm, Multiset.singleton_add,
        Multiset.cons_erase ha]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single a]
    · simp [hadd]
    · intro i _ hia
      have hne : Multiset.toFinsupp ((s : Multiset ι).erase a) + Finsupp.single i 1 ≠
          Multiset.toFinsupp (s : Multiset ι) := by
        rw [← hadd, ne_eq, add_right_inj, Finsupp.single_left_inj Nat.one_ne_zero]
        exact hia
      simp [hne]
    · exact fun ha' ↦ absurd (Finset.mem_univ a) ha'
  exact (congrArg Multiset.sum (Multiset.map_congr rfl hterm)).trans
    (multiset_map_sum_eq_sum_count _ _)

/-- Private helper: sum identity for a single-point replacement in a `Fintype` sum of naturals. -/
private theorem sum_ite_eq_add_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (v : ℕ)
    (f : ι → ℕ) :
    (∑ j : ι, if j = i then v else f j) + f i = (∑ j : ι, f j) + v := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = i then v else f j)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  have hrest :
      ∑ x ∈ Finset.univ.erase i, (if x = i then v else f x) =
        ∑ x ∈ Finset.univ.erase i, f x :=
    Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
  rw [hrest]
  simp only [ite_true]
  omega

/-- Private helper: combinatorial bijection counting occurrences of `i` in degree-`(m + 1)`
multisets over `ι`. -/
private theorem sum_sym_count_eq_multichoose (ι : Type*) [Fintype ι] [DecidableEq ι]
    (i : ι) (m : ℕ) :
    ∑ s : Sym ι (m + 1), (s : Multiset ι).count i = (Fintype.card ι + 1).multichoose m := by
  let D1 := { d : ι →₀ ℕ // d.degree = m + 1 }
  let D0 := { e : Option ι →₀ ℕ // e.degree = m }
  let heq1 : Sym ι (m + 1) ≃ D1 := Sym.equivFinsuppDegree ι (m + 1)
  let heq0 : Sym (Option ι) m ≃ D0 := Sym.equivFinsuppDegree (Option ι) m
  have : Fintype D1 := Fintype.ofEquiv (Sym ι (m + 1)) heq1
  have : Fintype D0 := Fintype.ofEquiv (Sym (Option ι) m) heq0
  -- Step 1: Reindex the weighted sum as the cardinality of `{ (d, t) | t < d i }`.
  have hsum1 :
      ∑ s : Sym ι (m + 1), (s : Multiset ι).count i = ∑ d : D1, Fintype.card (Fin (d.1 i)) := by
    simp only [Fintype.card_fin]
    refine Fintype.sum_equiv heq1 _ (fun d ↦ d.1 i) fun s ↦ ?_
    exact (Multiset.toFinsupp_apply _ _).symm.trans
      (congrArg (fun (d : ι →₀ ℕ) ↦ d i) (Sym.coe_equivFinsuppDegree_apply (m + 1) s).symm)
  rw [hsum1, ← Fintype.card_sigma]
  -- Step 2: Biject `(d, t)` with degree-`m` exponent vectors on `Option ι` (`none` stores `t`).
  let φ : (Σ d : D1, Fin (d.1 i)) → D0 := fun ⟨⟨d, hd⟩, t⟩ ↦
    ⟨Finsupp.equivFunOnFinite.symm fun x ↦ match x with
      | none => t.1
      | some j => if j = i then d i - (t.1 + 1) else d j, by
      have ht : t.1 + 1 ≤ d i := t.2
      simp only [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, smul_eq_mul, mul_one] at hd ⊢
      rw [Finsupp.sum_fintype d (fun _ c ↦ c) (fun _ ↦ rfl)] at hd
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_option]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      have hsum_sub := sum_ite_eq_add_sub i (d i - (t.1 + 1)) d
      omega⟩
  let ψ : D0 → (Σ d : D1, Fin (d.1 i)) := fun ⟨e, he⟩ ↦
    ⟨⟨Finsupp.equivFunOnFinite.symm fun j ↦
        if j = i then e (some i) + (e none + 1) else e (some j), by
      simp only [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, smul_eq_mul, mul_one] at he ⊢
      rw [Finsupp.sum_fintype e (fun _ c ↦ c) (fun _ ↦ rfl), Fintype.sum_option] at he
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      have hpt := sum_ite_eq_add_sub i (e (some i) + (e none + 1)) (fun j ↦ e (some j))
      omega⟩,
      ⟨e none, by rw [Finsupp.coe_equivFunOnFinite_symm]; simp only [ite_true]; omega⟩⟩
  have hbij : (Σ d : D1, Fin (d.1 i)) ≃ D0 :=
    { toFun := φ, invFun := ψ
      left_inv := fun ⟨⟨d, hd⟩, t⟩ ↦ by
        have hfst : (ψ (φ ⟨⟨d, hd⟩, t⟩)).1 = ⟨d, hd⟩ := by
          apply Subtype.ext; ext j
          dsimp only [φ, ψ]; simp only [Finsupp.coe_equivFunOnFinite_symm]
          split_ifs with hj
          · rw [hj]; have ht : t.1 + 1 ≤ d i := t.2; omega
          · rfl
        apply Sigma.ext hfst
        refine (Fin.heq_ext_iff (congrArg (fun (x : D1) ↦ x.1 i) hfst)).mpr ?_
        simp [φ, ψ]
      right_inv := fun ⟨e, he⟩ ↦ by
        apply Subtype.ext; ext x
        cases x with
        | none => simp [φ, ψ]
        | some j =>
          dsimp only [φ, ψ]; simp only [Finsupp.coe_equivFunOnFinite_symm]
          split_ifs with hj
          · rw [hj]; omega
          · rfl }
  rw [Fintype.card_congr hbij, ← Fintype.card_congr heq0, Sym.card_sym_eq_multichoose,
    Fintype.card_option]

/-- **Symmetric-power trace formula**: the trace of `derivationOfEndHomogeneous R M k f` on
`Sym^k(M)` equals `((Fintype.card ι + 1).multichoose (k - 1) : R) * LinearMap.trace R M f` for
`1 ≤ k`, and `0` for `k = 0`. -/
theorem trace_derivationOfEndHomogeneous {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] (b : Module.Basis ι R M)
    (f : Module.End R M) (k : ℕ) :
    LinearMap.trace R (homogeneousSubmodule R M k) (derivationOfEndHomogeneous R M k f) =
      if 1 ≤ k then
        ((Fintype.card ι + 1).multichoose (k - 1) : R) * LinearMap.trace R M f
      else 0 := by
  classical
  cases k with
  | zero => simp [derivationOfEndHomogeneous_zero]
  | succ m =>
    have hge : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    simp only [hge, ite_true, Nat.add_sub_cancel]
    rw [LinearMap.trace_eq_matrix_trace R (b.symmetricAlgebraHomogeneous (m + 1)), Matrix.trace]
    simp_rw [Matrix.diag_apply, toMatrix_derivationOfEndHomogeneous_diag]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← Nat.cast_sum, sum_sym_count_eq_multichoose, ← Finset.mul_sum]
    rw [LinearMap.trace_eq_matrix_trace R b f, Matrix.trace]
    rfl

/-- Degree-`0` specialization of `trace_derivationOfEndHomogeneous`. -/
theorem trace_derivationOfEndHomogeneous_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : Module.End R M) :
    LinearMap.trace R (homogeneousSubmodule R M 0) (derivationOfEndHomogeneous R M 0 f) = 0 := by
  rw [derivationOfEndHomogeneous_zero, map_zero]

/-- Degree-`(m + 1)` specialization of `trace_derivationOfEndHomogeneous`. -/
theorem trace_derivationOfEndHomogeneous_succ {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] (b : Module.Basis ι R M)
    (f : Module.End R M) (m : ℕ) :
    LinearMap.trace R (homogeneousSubmodule R M (m + 1))
        (derivationOfEndHomogeneous R M (m + 1) f) =
      ((Fintype.card ι + 1).multichoose m : R) * LinearMap.trace R M f := by
  simpa using trace_derivationOfEndHomogeneous b f (m + 1)

/-- Degree-`1` trace of `derivationOfEndHomogeneous` equals `LinearMap.trace R M f`, matching
`Nat.multichoose_zero_right`. -/
theorem trace_derivationOfEndHomogeneous_one {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Finite ι] (b : Module.Basis ι R M) (f : Module.End R M) :
    LinearMap.trace R (homogeneousSubmodule R M 1) (derivationOfEndHomogeneous R M 1 f) =
      LinearMap.trace R M f := by
  have := Fintype.ofFinite ι
  rw [trace_derivationOfEndHomogeneous_succ b f 0, Nat.multichoose_zero_right, Nat.cast_one,
    one_mul]

end HomogeneousTrace

section JacobianLeibniz

variable {R M n : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype n] [DecidableEq n]

/-- Jacobi's formula applied to `SymmetricAlgebra.derivationOfEnd R M f` differentiating the
Jacobian of a family `g : n → SymmetricAlgebra R M`. -/
theorem derivationOfEnd_jacobian_leibniz (b : Module.Basis n R M)
    (f : Module.End R M) (g : n → _root_.SymmetricAlgebra R M) :
    _root_.SymmetricAlgebra.derivationOfEnd R M f (_root_.SymmetricAlgebra.jacobian b g) =
      ((_root_.SymmetricAlgebra.jacobianMatrix b g).adjugate *
        (_root_.SymmetricAlgebra.jacobianMatrix b g).map
          (_root_.SymmetricAlgebra.derivationOfEnd R M f)).trace := by
  rw [_root_.SymmetricAlgebra.jacobian_def]
  exact (_root_.SymmetricAlgebra.derivationOfEnd R M f).leibniz_det _

/-- Infinitesimal Jacobian divergence formula: differentiating `jacobian b g` along
`derivationOfEnd R M f` gives the adjugate pairing with `jacobianMatrix b (D ∘ g)` minus
`LinearMap.trace R M f * jacobian b g`. -/
theorem derivationOfEnd_jacobian_eq_sub_trace (b : Module.Basis n R M)
    (f : Module.End R M) (g : n → _root_.SymmetricAlgebra R M) :
    _root_.SymmetricAlgebra.derivationOfEnd R M f (_root_.SymmetricAlgebra.jacobian b g) =
      ((_root_.SymmetricAlgebra.jacobianMatrix b g).adjugate *
        _root_.SymmetricAlgebra.jacobianMatrix b
          (fun i ↦ _root_.SymmetricAlgebra.derivationOfEnd R M f (g i))).trace -
        algebraMap R (_root_.SymmetricAlgebra R M) (LinearMap.trace R M f) *
          _root_.SymmetricAlgebra.jacobian b g := by
  rw [derivationOfEnd_jacobian_leibniz]
  let D := _root_.SymmetricAlgebra.derivationOfEnd R M f
  let J := _root_.SymmetricAlgebra.jacobianMatrix b g
  let Mf := (algebraMap R (_root_.SymmetricAlgebra R M)).mapMatrix ((LinearMap.toMatrix b b f)ᵀ)
  -- Step 1: Express `D (J i j)` via `[D_f, ∂_{b_j^*}] = -∂_{b_j^* ∘ f}`.
  have hmat :
      J.map D =
        _root_.SymmetricAlgebra.jacobianMatrix b (fun i ↦ D (g i)) - J * Mf := by
    ext i j
    dsimp only [D, J]
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
      _root_.SymmetricAlgebra.jacobianMatrix_apply, Mf, RingHom.mapMatrix_apply,
      Matrix.transpose_apply]
    have hbr := congrArg (fun (δ : Derivation R _ _) ↦ δ (g i))
      (derivationOfEnd_bracket_pderiv f (b.coord j))
    rw [Derivation.commutator_apply, neg_apply] at hbr
    have hsub :
        _root_.SymmetricAlgebra.derivationOfEnd R M f
            (_root_.SymmetricAlgebra.pderiv (b.coord j) (g i)) =
          _root_.SymmetricAlgebra.pderiv (b.coord j)
              (_root_.SymmetricAlgebra.derivationOfEnd R M f (g i)) -
            _root_.SymmetricAlgebra.pderiv (b.coord j ∘ₗ f) (g i) := by
      rw [sub_eq_iff_eq_add.mp hbr]
      ring
    rw [hsub, _root_.SymmetricAlgebra.pderiv_eq_sum b (b.coord j ∘ₗ f) (g i)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [LinearMap.toMatrix_apply, mul_comm]
  -- Step 2: Multiply by `adjugate J`, take traces, and substitute `adjugate_mul`.
  rw [hmat, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, Matrix.adjugate_mul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, one_mul, _root_.SymmetricAlgebra.jacobian_def]
  have htr : Mf.trace = algebraMap R (_root_.SymmetricAlgebra R M) (LinearMap.trace R M f) := by
    dsimp only [Mf]
    rw [← jacobianMatrix_derivationOfEnd b f]
    exact derivationOfEnd_trace_jacobian_divergence b f
  rw [htr, mul_comm J.det]

end JacobianLeibniz

end TraceAndDivergence

/-! ### 4. Triangular unipotent shear and modular sharpness witnesses -/

section ShearAndSharpness

/-- The upper-unitriangular unipotent shear `(x₀, x₁) ↦ (x₀ + x₁, x₁)` on `Fin 2 → R`. -/
def unipotentShear (R : Type*) [CommRing R] : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) where
  toFun x := ![x 0 + x 1, x 1]
  invFun x := ![x 0 - x 1, x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_add_add_comm]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [mul_add]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp

/-- Definitional characterization of `unipotentShear`. -/
theorem unipotentShear_def (R : Type*) [CommRing R] (x : Fin 2 → R) :
    unipotentShear R x = ![x 0 + x 1, x 1] := by
  rfl

/-- Evaluation of `unipotentShear`. -/
@[simp, grind =]
theorem unipotentShear_apply {R : Type*} [CommRing R] (x : Fin 2 → R) :
    unipotentShear R x = ![x 0 + x 1, x 1] := by
  rfl

/-- Evaluation of the inverse of `unipotentShear`. -/
@[simp, grind =]
theorem unipotentShear_symm_apply {R : Type*} [CommRing R] (x : Fin 2 → R) :
    (unipotentShear R).symm x = ![x 0 - x 1, x 1] := by
  rfl

/-- Private helper: coordinate formula for `N = unipotentShear R - LinearMap.id`. -/
private theorem unipotentShear_sub_id_apply {R : Type*} [CommRing R] (x : Fin 2 → R) (i : Fin 2) :
    ((unipotentShear R).toLinearMap - (LinearMap.id : Module.End R (Fin 2 → R))) x i =
      if i = 0 then x 1 else 0 := by
  rw [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply, Pi.sub_apply,
    unipotentShear_apply]
  fin_cases i <;> simp

/-- Private helper: `(unipotentShear R - LinearMap.id) ^ 2 = 0`. -/
private theorem unipotentShear_sub_id_sq (R : Type*) [CommRing R] :
    ((unipotentShear R).toLinearMap - (LinearMap.id : Module.End R (Fin 2 → R))) ^ 2 = 0 := by
  apply LinearMap.ext
  intro x
  ext i
  rw [pow_apply_eq_iterate, Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    LinearMap.zero_apply, Pi.zero_apply, unipotentShear_sub_id_apply, unipotentShear_sub_id_apply]
  fin_cases i <;> simp

/-- Private helper: upper unitriangularity of `unipotentShear ℤ` in the standard basis. -/
private theorem unipotentShear_int_isUpperUnitriangular :
    let b := Pi.basisFun ℤ (Fin 2)
    (LinearMap.toMatrix b b (unipotentShear ℤ).toLinearMap).IsUpperUnitriangular := by
  intro b
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b]
  · intro i
    fin_cases i <;> simp [b]

/-- **Integral unipotent shear witness**: the shear `g(x₀, x₁) = (x₀ + x₁, x₁)` on `Fin 2 → ℤ`
is nontrivial, upper unitriangular with determinant `1`, induces a symmetric-algebra automorphism of
Jacobian `1` (a unit), and has square-zero, trace-zero, divergence-zero nilpotent generator
`N = g - id`. -/
private theorem unipotentShear_jacobianOne_witness :
    let g : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := unipotentShear ℤ
    let b : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := Pi.basisFun ℤ (Fin 2)
    let N : Module.End ℤ (Fin 2 → ℤ) := g.toLinearMap - LinearMap.id
    (∀ x : Fin 2 → ℤ, g x = ![x 0 + x 1, x 1]) ∧
      g ≠ LinearEquiv.refl ℤ (Fin 2 → ℤ) ∧
      (LinearMap.toMatrix b b g.toLinearMap).IsUpperTriangular ∧
      (∀ i : Fin 2, LinearMap.toMatrix b b g.toLinearMap i i = 1) ∧
      LinearMap.det (g : Module.End ℤ (Fin 2 → ℤ)) = 1 ∧
      _root_.SymmetricAlgebra.jacobian b
        (fun i ↦ _root_.SymmetricAlgebra.mapEquiv ℤ g
          (_root_.SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (b i))) = 1 ∧
      IsUnit (_root_.SymmetricAlgebra.jacobian b
        (fun i ↦ _root_.SymmetricAlgebra.mapEquiv ℤ g
          (_root_.SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (b i)))) ∧
      N ^ 2 = 0 ∧
      LinearMap.trace ℤ (Fin 2 → ℤ) N = 0 ∧
      coordDivergence b (_root_.SymmetricAlgebra.derivationOfEnd ℤ (Fin 2 → ℤ) N) = 0 ∧
      ∀ x : Fin 2 → ℤ,
        (_root_.SymmetricAlgebra.derivationOfEnd ℤ (Fin 2 → ℤ) N)^[2]
          (_root_.SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) x) = 0 := by
  intro g b N
  have hne : g ≠ LinearEquiv.refl ℤ (Fin 2 → ℤ) := by
    intro h
    have h1 := congrArg (fun e ↦ e ![0, 1] 0) h
    simp [g] at h1
  have hunitri := unipotentShear_int_isUpperUnitriangular
  have htri : (LinearMap.toMatrix b b g.toLinearMap).IsUpperTriangular := hunitri.isUpperTriangular
  have hdiag : ∀ i : Fin 2, LinearMap.toMatrix b b g.toLinearMap i i = 1 := hunitri.apply_diag
  have hdet_g : LinearMap.det (g : Module.End ℤ (Fin 2 → ℤ)) = 1 := by
    rw [← LinearMap.det_toMatrix b]
    exact hunitri.det_eq_one
  have hjac :
      _root_.SymmetricAlgebra.jacobian b
        (fun i ↦ _root_.SymmetricAlgebra.mapEquiv ℤ g
          (_root_.SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (b i))) = 1 := by
    have hmap_eq :
        (fun i ↦ _root_.SymmetricAlgebra.mapEquiv ℤ g
          (_root_.SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (b i))) =
          fun i ↦ _root_.SymmetricAlgebra.map ℤ g.toLinearMap
            (_root_.SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (b i)) := by
      funext i
      rw [_root_.SymmetricAlgebra.mapEquiv_apply]
    have hjac_id :
        _root_.SymmetricAlgebra.jacobian b
          (fun i ↦ _root_.SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (b i)) = 1 := by
      have hm :
          _root_.SymmetricAlgebra.jacobianMatrix b
            (fun i ↦ _root_.SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (b i)) = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [b]
      rw [_root_.SymmetricAlgebra.jacobian_def, hm, Matrix.det_one]
    rw [hmap_eq, _root_.SymmetricAlgebra.jacobian_map, hjac_id, map_one, mul_one]
    change algebraMap ℤ (_root_.SymmetricAlgebra ℤ (Fin 2 → ℤ))
      (LinearMap.det (g : Module.End ℤ (Fin 2 → ℤ))) = 1
    rw [hdet_g, map_one]
  have hN2 : N ^ 2 = 0 := unipotentShear_sub_id_sq ℤ
  have htr_N : LinearMap.trace ℤ (Fin 2 → ℤ) N = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℤ b N, Matrix.trace_fin_two]
    simp [N, g, b]
  have hdiv_N :
      coordDivergence b (_root_.SymmetricAlgebra.derivationOfEnd ℤ (Fin 2 → ℤ) N) = 0 := by
    rw [coordDivergence_derivationOfEnd, htr_N, map_zero]
  have hiter_N : ∀ x : Fin 2 → ℤ,
      (_root_.SymmetricAlgebra.derivationOfEnd ℤ (Fin 2 → ℤ) N)^[2]
        (_root_.SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) x) = 0 := by
    intro x
    rw [_root_.SymmetricAlgebra.iterate_derivationOfEnd_ι, hN2, LinearMap.zero_apply, map_zero]
  refine ⟨fun x ↦ rfl, hne, htri, hdiag, hdet_g, hjac, ?_, hN2, htr_N, hdiv_N, hiter_N⟩
  rw [hjac]
  exact isUnit_one

/-- Private helper: `taylorExp` of the nilpotent shear derivation equals `mapEquiv ℚ`. -/
private theorem unipotentShear_rat_taylorExp_eq_map_private :
    let g := unipotentShear ℚ
    let N : Module.End ℚ (Fin 2 → ℚ) := g.toLinearMap - LinearMap.id
    have hN : IsNilpotent N := ⟨2, unipotentShear_sub_id_sq ℚ⟩
    IsNilpotent.exp N = g.toLinearMap ∧
      (_root_.SymmetricAlgebra.derivationOfEnd ℚ (Fin 2 → ℚ) N).taylorExp
          (_root_.SymmetricAlgebra.exists_iterate_derivationOfEnd_eq_zero hN) =
        (_root_.SymmetricAlgebra.mapEquiv ℚ g).toAlgHom := by
  intro g N hN
  have hN2 : N ^ 2 = 0 := unipotentShear_sub_id_sq ℚ
  have hexp : IsNilpotent.exp N = g.toLinearMap := by
    rw [IsNilpotent.exp_eq_sum hN2, Finset.sum_range_succ, Finset.sum_range_one]
    apply LinearMap.ext
    intro x
    ext i
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, pow_zero, pow_one,
      one_apply_eq_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Pi.add_apply,
      LinearEquiv.coe_toLinearMap, unipotentShear_sub_id_apply, unipotentShear_apply]
    fin_cases i <;> simp
  have htaylor :
      (_root_.SymmetricAlgebra.derivationOfEnd ℚ (Fin 2 → ℚ) N).taylorExp
          (_root_.SymmetricAlgebra.exists_iterate_derivationOfEnd_eq_zero hN) =
        (_root_.SymmetricAlgebra.mapEquiv ℚ g).toAlgHom := by
    rw [_root_.SymmetricAlgebra.taylorExp_derivationOfEnd hN, hexp,
      _root_.SymmetricAlgebra.mapEquiv_toAlgHom]
  exact ⟨hexp, htaylor⟩

/-- **Rational exponentiated shear witness**: over `ℚ`, the nilpotent generator
`N = unipotentShear ℚ - id` integrates via `taylorExp_derivationOfEnd` to
`SymmetricAlgebra.mapEquiv ℚ (unipotentShear ℚ)`, and fixes `ι ℚ _ (Pi.single 0 1)`. -/
private theorem unipotentShear_rat_taylorExp_witness :
    let g : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) := unipotentShear ℚ
    let N : Module.End ℚ (Fin 2 → ℚ) := g.toLinearMap - LinearMap.id
    N ^ 2 = 0 ∧
      (∀ (p : _root_.SymmetricAlgebra ℚ (Fin 2 → ℚ)) (n : ℕ),
        (_root_.SymmetricAlgebra.derivationOfEnd ℚ (Fin 2 → ℚ) N)^[n] p = 0 →
        ∑ i ∈ Finset.range n,
          (Nat.factorial i : ℚ)⁻¹ •
            (_root_.SymmetricAlgebra.derivationOfEnd ℚ (Fin 2 → ℚ) N)^[i] p =
            _root_.SymmetricAlgebra.mapEquiv ℚ g p) ∧
      (∀ p : _root_.SymmetricAlgebra ℚ (Fin 2 → ℚ),
        ∃ n : ℕ, (_root_.SymmetricAlgebra.derivationOfEnd ℚ (Fin 2 → ℚ) N)^[n] p = 0) ∧
      _root_.SymmetricAlgebra.map ℚ g.toLinearMap
          (_root_.SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 0 1)) =
        _root_.SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 0 1) := by
  intro g N
  have hN2 : N ^ 2 = 0 := unipotentShear_sub_id_sq ℚ
  have hN : IsNilpotent N := ⟨2, hN2⟩
  obtain ⟨hexp, htaylor⟩ := unipotentShear_rat_taylorExp_eq_map_private
  have hsum :
      ∀ (p : _root_.SymmetricAlgebra ℚ (Fin 2 → ℚ)) (n : ℕ),
        (_root_.SymmetricAlgebra.derivationOfEnd ℚ (Fin 2 → ℚ) N)^[n] p = 0 →
        ∑ i ∈ Finset.range n,
          (Nat.factorial i : ℚ)⁻¹ •
            (_root_.SymmetricAlgebra.derivationOfEnd ℚ (Fin 2 → ℚ) N)^[i] p =
            _root_.SymmetricAlgebra.mapEquiv ℚ g p := by
    intro p n hn
    rw [← Derivation.taylorExp_apply_eq_sum _
      (_root_.SymmetricAlgebra.exists_iterate_derivationOfEnd_eq_zero hN) hn]
    exact AlgHom.congr_fun htaylor p
  have hfix :
      _root_.SymmetricAlgebra.map ℚ g.toLinearMap
          (_root_.SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 0 1)) =
        _root_.SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 0 1) := by
    rw [← hexp]
    refine _root_.SymmetricAlgebra.map_exp_apply_of_derivationOfEnd_eq_zero hN ?_
    rw [_root_.SymmetricAlgebra.derivationOfEnd_ι]
    have hN0 : N (Pi.single 0 (1 : ℚ)) = 0 := by
      ext i
      rw [unipotentShear_sub_id_apply]
      fin_cases i <;> simp
    rw [hN0, map_zero]
  exact ⟨hN2, hsum, _root_.SymmetricAlgebra.exists_iterate_derivationOfEnd_eq_zero hN, hfix⟩

/-- Over `ZMod 2`, `eulerDerivation` kills every homogeneous element of degree `2`. -/
theorem eulerDerivation_homogTwo_zmodTwo_eq_zero (M : Type*) [AddCommGroup M] [Module (ZMod 2) M]
    (p : homogeneousSubmodule (ZMod 2) M 2) :
    eulerDerivation (ZMod 2) M (p : _root_.SymmetricAlgebra (ZMod 2) M) = 0 := by
  rw [eulerDerivation_apply, derivationOfEnd_id_eulerDegree_simp,
    ← Nat.cast_smul_eq_nsmul (ZMod 2) 2 (p : _root_.SymmetricAlgebra (ZMod 2) M),
    ZMod.natCast_self, zero_smul]

/-- **Modular vs rational Euler-degree sharpness witness**: over `ZMod 2`, `eulerDerivation` acts as
zero on `Sym^2` (and kills the nonzero square `ι(e₀)²`), whereas over `ℚ` it acts as `2 • ·` and
maps `ι(e₀)²` to the nonzero element `2 • ι(e₀)²`. -/
private theorem eulerDerivation_symTwo_zmodTwo_vs_rat_witness :
    let x₂ : _root_.SymmetricAlgebra (ZMod 2) (Fin 1 → ZMod 2) :=
      (_root_.SymmetricAlgebra.ι (ZMod 2) (Fin 1 → ZMod 2) (Pi.single 0 1)) ^ 2
    let y₂ : _root_.SymmetricAlgebra ℚ (Fin 1 → ℚ) :=
      (_root_.SymmetricAlgebra.ι ℚ (Fin 1 → ℚ) (Pi.single 0 1)) ^ 2
    x₂ ∈ homogeneousSubmodule (ZMod 2) (Fin 1 → ZMod 2) 2 ∧
      x₂ ≠ 0 ∧
      eulerDerivation (ZMod 2) (Fin 1 → ZMod 2) x₂ = 0 ∧
      derivationOfEndHomogeneous (ZMod 2) (Fin 1 → ZMod 2) 2 LinearMap.id = 0 ∧
      y₂ ∈ homogeneousSubmodule ℚ (Fin 1 → ℚ) 2 ∧
      y₂ ≠ 0 ∧
      eulerDerivation ℚ (Fin 1 → ℚ) y₂ = (2 : ℚ) • y₂ ∧
      eulerDerivation ℚ (Fin 1 → ℚ) y₂ ≠ 0 ∧
      derivationOfEndHomogeneous ℚ (Fin 1 → ℚ) 2 LinearMap.id ≠ 0 := by
  intro x₂ y₂
  have hx_mem : x₂ ∈ homogeneousSubmodule (ZMod 2) (Fin 1 → ZMod 2) 2 := by
    dsimp only [x₂]
    rw [pow_two]
    exact SetLike.mul_mem_graded (ι_mem_homogeneousSubmodule _ _ _)
      (ι_mem_homogeneousSubmodule _ _ _)
  have hx_ne : x₂ ≠ 0 := by
    intro h
    let e := _root_.SymmetricAlgebra.equivMvPolynomial (Pi.basisFun (ZMod 2) (Fin 1))
    have he := congrArg (fun p ↦ (e p).coeff (Finsupp.single 0 2)) h
    have hex : e x₂ = MvPolynomial.X 0 ^ 2 := by
      simp [x₂, e]
    rw [hex, map_zero, AddMonoidAlgebra.coeff_zero, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial] at he
    simp at he
  have hx_euler : eulerDerivation (ZMod 2) (Fin 1 → ZMod 2) x₂ = 0 :=
    eulerDerivation_homogTwo_zmodTwo_eq_zero (Fin 1 → ZMod 2) ⟨x₂, hx_mem⟩
  have hhom_z2 :
      derivationOfEndHomogeneous (ZMod 2) (Fin 1 → ZMod 2) 2 LinearMap.id = 0 := by
    ext p
    exact eulerDerivation_homogTwo_zmodTwo_eq_zero (Fin 1 → ZMod 2) p
  have hy_mem : y₂ ∈ homogeneousSubmodule ℚ (Fin 1 → ℚ) 2 := by
    dsimp only [y₂]
    rw [pow_two]
    exact SetLike.mul_mem_graded (ι_mem_homogeneousSubmodule _ _ _)
      (ι_mem_homogeneousSubmodule _ _ _)
  have hy_ne : y₂ ≠ 0 := by
    intro h
    let e := _root_.SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 1))
    have he := congrArg (fun p ↦ (e p).coeff (Finsupp.single 0 2)) h
    have hey : e y₂ = MvPolynomial.X 0 ^ 2 := by
      simp [y₂, e]
    rw [hey, map_zero, AddMonoidAlgebra.coeff_zero, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial] at he
    simp at he
  have hy_euler : eulerDerivation ℚ (Fin 1 → ℚ) y₂ = (2 : ℚ) • y₂ := by
    rw [eulerDerivation_of_mem_homogeneousSubmodule hy_mem, ← Nat.cast_smul_eq_nsmul ℚ 2 y₂]
    norm_num
  have hy_euler_ne : eulerDerivation ℚ (Fin 1 → ℚ) y₂ ≠ 0 := by
    rw [hy_euler]
    intro h
    have h' := congrArg (fun p ↦ (2 : ℚ)⁻¹ • p) h
    simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℚ)), one_smul, smul_zero] at h'
    exact hy_ne h'
  have hhom_rat : derivationOfEndHomogeneous ℚ (Fin 1 → ℚ) 2 LinearMap.id ≠ 0 := by
    intro h
    have h0 := congrArg (fun f ↦ (f ⟨y₂, hy_mem⟩ : _root_.SymmetricAlgebra ℚ (Fin 1 → ℚ))) h
    simp only [derivationOfEndHomogeneous_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero] at h0
    exact hy_euler_ne h0
  exact ⟨hx_mem, hx_ne, hx_euler, hhom_z2, hy_mem, hy_ne, hy_euler, hy_euler_ne, hhom_rat⟩

end ShearAndSharpness

end PaperLib.SymmetricAlgebra
