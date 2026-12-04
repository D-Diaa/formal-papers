/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir
public import TauCeti.Algebra.Lie.UniversalEnveloping.Casimir
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module

import TauCeti.Algebra.Lie.Killing.Basic

/-!
# Algebraic Casimir Elements of Nondegenerate Invariant Bilinear Forms

Let `L` be a finite-dimensional Lie algebra over a field `K` and let `B : LinearMap.BilinForm K L`
be an arbitrary nondegenerate bilinear form (`hB : B.Nondegenerate`). Whereas the classical Killing
Casimir element requires `L` to be Killing (semisimple in characteristic zero), reductive Lie
algebras with nontrivial center such as `gl n K` and compact Lie algebras equipped with scaled
trace inner products carry preferred nondegenerate invariant bilinear forms distinct from the
Killing form.

This module defines the quadratic Casimir element
`LieAlgebra.casimirElementOfBilin B hB = ∑ i, ι K (B.dualBasis hB b i) * ι K (b i)` in
`UniversalEnvelopingAlgebra K L` under standard Lean axioms and establishes:

1. **Basis independence, symmetry, scaling, and functoriality**: expansion in any finite basis `b`
   of `L`, factor reversal when `B.IsSymm`, the sum-of-squares formula along a `B`-orthonormal
   basis, inverse-scalar rescaling under `c • B` (and negation under `-B`), and naturality under
   Lie algebra equivalences `L ≃ₗ⁅K⁆ M`.
2. **Specializations**: agreement with `TauCeti.casimirElement K L` when `B = killingForm K L` and
   with `TauCeti.glCasimir K n` when `B = TauCeti.traceBilinForm K n` on `Matrix n n K`.
3. **Centrality and module representation**: adjoint invariance of the dual-basis contraction
   tensor, commutation `ι K z * casimirElementOfBilin B hB = casimirElementOfBilin B hB * ι K z`
   and membership in `Subalgebra.center K (UniversalEnvelopingAlgebra K L)` whenever
   `B.lieInvariant L` (without assuming symmetry of `B` or characteristic zero), action formulas on
   arbitrary Lie modules `M`, vanishing on trivial modules, Lie equivariance, and naturality under
   `M →ₗ⁅K,L⁆ N`.
4. **Concrete non-abelian witness on `so (Fin 3) ℝ`**: positive-definiteness, nondegeneracy, and
   Lie invariance of the negative matrix trace form `LieAlgebra.soThreeNegTraceForm`, showing that
   its Casimir element is central, acts by `-Z` on the adjoint representation, and is nonzero in
   `UniversalEnvelopingAlgebra ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ)`.

## Main declarations

* `LieAlgebra.casimirElementOfBilin`, `LieAlgebra.casimirElementOfBilin_def`
* `LieAlgebra.casimirElementOfBilin_eq_sum`, `LieAlgebra.casimirElementOfBilin_eq_sum_symm`,
  `LieAlgebra.casimirElementOfBilin_eq_sum_orthonormal`
* `LieAlgebra.casimirElementOfBilin_smul`, `LieAlgebra.casimirElementOfBilin_neg`,
  `LieAlgebra.mapEquiv_casimirElementOfBilin`
* `LieAlgebra.casimirElementOfBilin_killingForm_eq`,
  `LieAlgebra.casimirElementOfBilin_traceBilinForm_eq`
* `LieAlgebra.sum_apply_lie_dualBasis_add_eq_zero`, `LieAlgebra.ι_mul_casimirElementOfBilin`,
  `LieAlgebra.casimirElementOfBilin_mem_center`
* `LieAlgebra.representation_casimirElementOfBilin_apply`,
  `LieAlgebra.representation_casimirElementOfBilin_apply_symm`,
  `LieAlgebra.representation_casimirElementOfBilin_apply_orthonormal`,
  `LieAlgebra.representation_casimirElementOfBilin_apply_eq_zero_of_isTrivial`,
  `LieAlgebra.representation_casimirElementOfBilin_lie`,
  `LieAlgebra.map_representation_casimirElementOfBilin`
* `LieAlgebra.soThreeNegTraceForm`, `LieAlgebra.soThreeNegTraceForm_nondegenerate`,
  `LieAlgebra.soThreeNegTraceForm_lieInvariant`,
  `LieAlgebra.casimirElementOfBilin_soThreeNegTraceForm_witness`
-/

public section

namespace LieAlgebra

open Finset LieModule UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-! ### Adjoint Invariance of Dual-Basis Contractions -/

section GeneralBilin

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

variable (K L) in
private noncomputable def genMulFlip :
    L →ₗ[K] L →ₗ[K] UniversalEnvelopingAlgebra K L :=
  ((LinearMap.mul K (UniversalEnvelopingAlgebra K L)).compl₁₂
    (ι K).toLinearMap (ι K).toLinearMap).flip

private theorem genMulFlip_apply (x y : L) :
    genMulFlip K L x y = ι K y * ι K x := by
  simp only [genMulFlip, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  rfl

/-- Adjoint invariance of the canonical dual-basis tensor for an arbitrary nondegenerate
`lieInvariant` bilinear form `B` on `L`. No symmetry of `B` is required. -/
theorem sum_apply_lie_dualBasis_add_eq_zero {W : Type w} [AddCommGroup W] [Module K W]
    {B : LinearMap.BilinForm K L} (hB : B.Nondegenerate) (hB_inv : B.lieInvariant L)
    (f : L →ₗ[K] L →ₗ[K] W) {ι' : Type*} [DecidableEq ι'] [Fintype ι']
    (b : Module.Basis ι' K L) (z : L) :
    ∑ i, f ⁅z, b i⁆ (B.dualBasis hB b i) + ∑ i, f (b i) ⁅z, B.dualBasis hB b i⁆ = 0 := by
  have hpq : LinearMap.IsAdjointPair B B (ad K L z) ⇑(-ad K L z) := fun x y ↦ by
    rw [LinearMap.neg_apply, ad_apply, ad_apply, map_neg]
    exact hB_inv z x y
  have h := f.sum_apply_dualBasis_of_isAdjointPair hB b hpq
  simp only [LinearMap.neg_apply, ad_apply, map_neg, Finset.sum_neg_distrib] at h
  rw [← h, add_neg_cancel]

end GeneralBilin

/-! ### Algebraic Casimir Element, Basis Formulas, Centrality, and Module Action -/

section WithFiniteDim

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- The quadratic Casimir element `Ω_B = ∑ i, ι K (b^* i) * ι K (b i)` in
`UniversalEnvelopingAlgebra K L` attached to an arbitrary nondegenerate bilinear form `B` on a
finite-dimensional Lie algebra `L` over `K`. -/
noncomputable def casimirElementOfBilin (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) :
    UniversalEnvelopingAlgebra K L :=
  ∑ i, ι K (B.dualBasis hB (Module.finBasis K L) i) * ι K (Module.finBasis K L i)

/-- Defining formula for `LieAlgebra.casimirElementOfBilin` along `Module.finBasis K L`. -/
theorem casimirElementOfBilin_def (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) :
    casimirElementOfBilin B hB =
      ∑ i, ι K (B.dualBasis hB (Module.finBasis K L) i) * ι K (Module.finBasis K L i) := by
  rfl

/-- Basis independence of `casimirElementOfBilin`: for every finite basis `b` of `L`,
`casimirElementOfBilin B hB = ∑ i, ι K (B.dualBasis hB b i) * ι K (b i)`. -/
theorem casimirElementOfBilin_eq_sum (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    {ι' : Type*} [DecidableEq ι'] [Fintype ι'] (b : Module.Basis ι' K L) :
    casimirElementOfBilin B hB = ∑ i, ι K (B.dualBasis hB b i) * ι K (b i) := by
  simp only [casimirElementOfBilin_def, ← genMulFlip_apply]
  exact (genMulFlip K L).sum_apply_dualBasis_eq hB (Module.finBasis K L) b

/-- Symmetric-form sum formula: when `B` is symmetric, the factors `b i` and `B.dualBasis hB b i`
in `casimirElementOfBilin B hB` can be reversed for any finite basis `b`. -/
theorem casimirElementOfBilin_eq_sum_symm (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hB_symm : B.IsSymm) {ι' : Type*} [DecidableEq ι'] [Fintype ι'] (b : Module.Basis ι' K L) :
    casimirElementOfBilin B hB = ∑ i, ι K (b i) * ι K (B.dualBasis hB b i) := by
  rw [casimirElementOfBilin_eq_sum B hB (B.dualBasis hB b)]
  simp only [B.dualBasis_dualBasis hB hB_symm b]

/-- Orthonormal-basis sum-of-squares formula: if `e` is a `B`-orthonormal basis of `L`, then
`casimirElementOfBilin B hB = ∑ i, ι K (e i) * ι K (e i)`. -/
theorem casimirElementOfBilin_eq_sum_orthonormal (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) {ι' : Type*} [DecidableEq ι'] [Fintype ι'] (e : Module.Basis ι' K L)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) :
    casimirElementOfBilin B hB = ∑ i, ι K (e i) * ι K (e i) := by
  have hdual : ⇑(B.dualBasis hB e) = ⇑e :=
    (B.dualBasis_eq_iff hB e e).mpr fun i j ↦ by
      rw [he]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 h1.symm).elim
      · exact (h1 h2.symm).elim
      · rfl
  rw [casimirElementOfBilin_eq_sum B hB e]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hdual i]

/-- Scalar rescaling of `casimirElementOfBilin`: scaling `B` by a nonzero scalar `c : K` scales
the Casimir element by `c⁻¹`. -/
theorem casimirElementOfBilin_smul (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    {c : K} (hc : c ≠ 0) (hcB : (c • B).Nondegenerate) :
    casimirElementOfBilin (c • B) hcB = c⁻¹ • casimirElementOfBilin B hB := by
  set b := Module.finBasis K L
  have hdual : ⇑((c • B).dualBasis hcB b) = fun i ↦ c⁻¹ • B.dualBasis hB b i := by
    refine ((c • B).dualBasis_eq_iff hcB b _).mpr fun i j ↦ ?_
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, B.apply_dualBasis_left hB b i j]
    exact inv_mul_cancel_left₀ hc _
  rw [casimirElementOfBilin_def, casimirElementOfBilin_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [congrFun hdual i, map_smul, smul_mul_assoc]

/-- Negating the nondegenerate bilinear form `B` negates `casimirElementOfBilin`. -/
theorem casimirElementOfBilin_neg (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hnegB : (-B).Nondegenerate) :
    casimirElementOfBilin (-B) hnegB = -casimirElementOfBilin B hB := by
  have hsmul : ((-1 : K) • B).Nondegenerate := by rwa [neg_one_smul]
  have h := casimirElementOfBilin_smul B hB (neg_ne_zero.mpr one_ne_zero) hsmul
  have hrhs : (-1 : K)⁻¹ • casimirElementOfBilin B hB = -casimirElementOfBilin B hB := by
    rw [inv_neg, inv_one, neg_one_smul]
  rw [hrhs] at h
  convert h using 2
  exact (neg_one_smul K B).symm

/-- Functoriality of `casimirElementOfBilin` under Lie algebra equivalences: transporting `B`
along `e : L ≃ₗ⁅K⁆ M` transports `casimirElementOfBilin` via `mapEquiv K e`. -/
theorem mapEquiv_casimirElementOfBilin {M : Type w} [LieRing M] [LieAlgebra K M]
    [FiniteDimensional K M] (e : L ≃ₗ⁅K⁆ M) (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBe : (B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap :
      LinearMap.BilinForm K M).Nondegenerate) :
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv K e (casimirElementOfBilin B hB) =
      casimirElementOfBilin
        (B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap : LinearMap.BilinForm K M) hBe := by
  classical
  set b := Module.finBasis K L
  let B' : LinearMap.BilinForm K M := B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  let bM : Module.Basis (Fin (Module.finrank K L)) K M := b.map e.toLinearEquiv
  have hdual : ⇑(B'.dualBasis hBe bM) = fun i ↦ e (B.dualBasis hB b i) := by
    refine (B'.dualBasis_eq_iff hBe bM _).mpr fun i j ↦ ?_
    simp only [B', bM, Module.Basis.map_apply, LieEquiv.coe_toLinearEquiv,
      LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
      LieEquiv.symm_apply_apply, B.apply_dualBasis_left hB b i j]
  rw [casimirElementOfBilin_eq_sum B hB b, casimirElementOfBilin_eq_sum B' hBe bM, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι, congrFun hdual i]
  rfl

/-- Specialization to the Killing form: when `L` is Killing, `casimirElementOfBilin` of
`killingForm K L` coincides with `TauCeti.casimirElement K L`. -/
theorem casimirElementOfBilin_killingForm_eq [IsKilling K L]
    (hκ : (killingForm K L).Nondegenerate := IsKilling.killingForm_nondegenerate K L) :
    casimirElementOfBilin (killingForm K L) hκ = TauCeti.casimirElement K L := by
  have hsymm : (killingForm K L).IsSymm := ⟨fun x y ↦ LieModule.traceForm_comm K L L x y⟩
  rw [casimirElementOfBilin_eq_sum_symm (killingForm K L) hκ hsymm
    (Module.finBasis K L), TauCeti.casimirElement_eq_sum (Module.finBasis K L)]

/-- Every canonical Lie generator commutes with `casimirElementOfBilin` whenever `B` is
`L`-invariant (`B.lieInvariant L`), without assuming symmetry of `B`. -/
theorem ι_mul_casimirElementOfBilin (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hB_inv : B.lieInvariant L) (z : L) :
    ι K z * casimirElementOfBilin B hB = casimirElementOfBilin B hB * ι K z := by
  classical
  set b := Module.finBasis K L
  rw [← sub_eq_zero, casimirElementOfBilin_eq_sum B hB b, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  have hcomm : ∀ x y : L, ι K x * ι K y - ι K y * ι K x = ι K (⁅x, y⁆ : L) := fun x y ↦ by
    simpa using TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
      (AlgHom.id K (UniversalEnvelopingAlgebra K L)) x y
  have step : ∀ i, ι K z * (ι K (B.dualBasis hB b i) * ι K (b i))
      - ι K (B.dualBasis hB b i) * ι K (b i) * ι K z
      = genMulFlip K L ⁅z, b i⁆ (B.dualBasis hB b i)
        + genMulFlip K L (b i) ⁅z, B.dualBasis hB b i⁆ := fun i ↦ by
    rw [genMulFlip_apply, genMulFlip_apply, ← hcomm z (b i), ← hcomm z (B.dualBasis hB b i)]
    noncomm_ring
  rw [sum_congr rfl fun i _ ↦ step i, Finset.sum_add_distrib]
  exact sum_apply_lie_dualBasis_add_eq_zero hB hB_inv (genMulFlip K L) b z

/-- Centrality of `casimirElementOfBilin`: for every nondegenerate `L`-invariant bilinear form
`B`, `casimirElementOfBilin B hB` lies in the center of `UniversalEnvelopingAlgebra K L`. -/
theorem casimirElementOfBilin_mem_center (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hB_inv : B.lieInvariant L) :
    casimirElementOfBilin B hB ∈ Subalgebra.center K (UniversalEnvelopingAlgebra K L) := by
  refine (TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι K L).mpr fun z ↦ ?_
  rw [LieRing.of_associative_ring_bracket, ← ι_mul_casimirElementOfBilin B hB hB_inv z, sub_self]

/-- Action of `casimirElementOfBilin` on a Lie module along any finite basis `b` of `L`. -/
theorem representation_casimirElementOfBilin_apply (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] {ι' : Type*} [DecidableEq ι'] [Fintype ι'] (b : Module.Basis ι' K L)
    (m : M) :
    TauCeti.UniversalEnvelopingAlgebra.representation K L M (casimirElementOfBilin B hB) m =
      ∑ i, ⁅B.dualBasis hB b i, ⁅b i, m⁆⁆ := by
  rw [casimirElementOfBilin_eq_sum B hB b, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp, TauCeti.UniversalEnvelopingAlgebra.representation_ι,
    TauCeti.UniversalEnvelopingAlgebra.representation_ι]
  rfl

/-- Symmetric-form module action formula: when `B.IsSymm`, the outer and inner Lie brackets in
the action of `casimirElementOfBilin B hB` may be swapped along any finite basis `b`. -/
theorem representation_casimirElementOfBilin_apply_symm (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (hB_symm : B.IsSymm) {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] {ι' : Type*} [DecidableEq ι'] [Fintype ι']
    (b : Module.Basis ι' K L) (m : M) :
    TauCeti.UniversalEnvelopingAlgebra.representation K L M (casimirElementOfBilin B hB) m =
      ∑ i, ⁅b i, ⁅B.dualBasis hB b i, m⁆⁆ := by
  rw [representation_casimirElementOfBilin_apply B hB (B.dualBasis hB b) m]
  simp only [B.dualBasis_dualBasis hB hB_symm b]

/-- Orthonormal-basis module action formula: along a `B`-orthonormal basis `e` of `L`,
`casimirElementOfBilin B hB` acts on `M` by `m ↦ ∑ i, ⁅e i, ⁅e i, m⁆⁆`. -/
theorem representation_casimirElementOfBilin_apply_orthonormal (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] {ι' : Type*} [DecidableEq ι'] [Fintype ι'] (e : Module.Basis ι' K L)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) (m : M) :
    TauCeti.UniversalEnvelopingAlgebra.representation K L M (casimirElementOfBilin B hB) m =
      ∑ i, ⁅e i, ⁅e i, m⁆⁆ := by
  rw [casimirElementOfBilin_eq_sum_orthonormal B hB e he, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp, TauCeti.UniversalEnvelopingAlgebra.representation_ι]
  rfl

/-- `casimirElementOfBilin` acts by zero on any module with trivial Lie action. -/
@[simp]
theorem representation_casimirElementOfBilin_apply_eq_zero_of_isTrivial
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [LieModule.IsTrivial L M] (m : M) :
    TauCeti.UniversalEnvelopingAlgebra.representation K L M (casimirElementOfBilin B hB) m = 0 := by
  rw [representation_casimirElementOfBilin_apply B hB (Module.finBasis K L) m]
  simp [trivial_lie_zero]

/-- Equivariance of the module Casimir operator: when `B.lieInvariant L`, the operator of
`casimirElementOfBilin B hB` on any Lie module `M` commutes with the action of `L`. -/
theorem representation_casimirElementOfBilin_lie (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (hB_inv : B.lieInvariant L) {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] (x : L) (m : M) :
    TauCeti.UniversalEnvelopingAlgebra.representation K L M (casimirElementOfBilin B hB) ⁅x, m⁆ =
      ⁅x, TauCeti.UniversalEnvelopingAlgebra.representation K L M
        (casimirElementOfBilin B hB) m⁆ :=
  TauCeti.UniversalEnvelopingAlgebra.representation_lie_of_mem_center K L M
    (casimirElementOfBilin_mem_center B hB hB_inv) x m

/-- Naturality of the module Casimir operator under Lie module homomorphisms. -/
theorem map_representation_casimirElementOfBilin (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule L N]
    [LieModule K L N] (f : M →ₗ⁅K,L⁆ N) (m : M) :
    f (TauCeti.UniversalEnvelopingAlgebra.representation K L M (casimirElementOfBilin B hB) m) =
      TauCeti.UniversalEnvelopingAlgebra.representation K L N (casimirElementOfBilin B hB) (f m) :=
  TauCeti.UniversalEnvelopingAlgebra.map_representation K L M N f (casimirElementOfBilin B hB) m

end WithFiniteDim

/-! ### Trace Form Specialization on `gl n K` and Concrete Witness on `so (Fin 3) ℝ` -/

section TraceSpecializationsAndWitness

/-- Specialization to the matrix trace form on `Matrix n n K`: `casimirElementOfBilin` of
`TauCeti.traceBilinForm K n` recovers `TauCeti.glCasimir K n`. -/
theorem casimirElementOfBilin_traceBilinForm_eq (K : Type u) [Field K] (n : Type v) [Fintype n]
    [DecidableEq n] (hB : (TauCeti.traceBilinForm K n).Nondegenerate) :
    casimirElementOfBilin (TauCeti.traceBilinForm K n) hB = TauCeti.glCasimir K n := by
  let b : Module.Basis (n × n) K (Matrix n n K) :=
    (Matrix.stdBasis K n n).reindex (Equiv.prodComm n n)
  have hb : ∀ p : n × n, b p = Matrix.single p.2 p.1 (1 : K) := fun p ↦ by
    simp only [b, Module.Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply]
    exact Matrix.stdBasis_eq_single K p.2 p.1
  have hdual : ⇑((TauCeti.traceBilinForm K n).dualBasis hB b) =
      fun p : n × n ↦ Matrix.single p.1 p.2 (1 : K) := by
    refine ((TauCeti.traceBilinForm K n).dualBasis_eq_iff hB b _).mpr fun p q ↦ ?_
    rw [hb q, TauCeti.traceBilinForm_single_single, mul_one]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (Prod.ext h1.2 h1.1.symm)).elim
    · rw [h2] at h1; exact (h1 ⟨rfl, rfl⟩).elim
    · rfl
  rw [casimirElementOfBilin_eq_sum (TauCeti.traceBilinForm K n) hB b, TauCeti.glCasimir_def,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [congrFun hdual (i, j), hb (i, j)]

/-- The negative matrix trace bilinear form `(X, Y) ↦ -trace (X * Y)` on `so (Fin 3) ℝ`. -/
noncomputable def soThreeNegTraceForm :
    LinearMap.BilinForm ℝ (Orthogonal.so (Fin 3) ℝ) :=
  -(TauCeti.traceBilinForm ℝ (Fin 3)).compl₁₂
    (Orthogonal.so (Fin 3) ℝ).incl.toLinearMap
    (Orthogonal.so (Fin 3) ℝ).incl.toLinearMap

/-- Defining formula for `LieAlgebra.soThreeNegTraceForm`. -/
theorem soThreeNegTraceForm_def :
    soThreeNegTraceForm =
      -(TauCeti.traceBilinForm ℝ (Fin 3)).compl₁₂
        (Orthogonal.so (Fin 3) ℝ).incl.toLinearMap
        (Orthogonal.so (Fin 3) ℝ).incl.toLinearMap := by
  rfl

@[simp]
theorem soThreeNegTraceForm_apply (X Y : Orthogonal.so (Fin 3) ℝ) :
    soThreeNegTraceForm X Y = -((X : Matrix (Fin 3) (Fin 3) ℝ) * Y).trace := by
  simp [soThreeNegTraceForm_def, TauCeti.traceBilinForm_apply]

/-- `soThreeNegTraceForm` is symmetric. -/
theorem soThreeNegTraceForm_isSymm : soThreeNegTraceForm.IsSymm :=
  ⟨fun X Y ↦ by rw [soThreeNegTraceForm_apply, soThreeNegTraceForm_apply, Matrix.trace_mul_comm]⟩

/-- `soThreeNegTraceForm` equals `-1` times the Killing form of `so (Fin 3) ℝ`. -/
theorem soThreeNegTraceForm_eq_neg_killingForm :
    soThreeNegTraceForm = (-1 : ℝ) • killingForm ℝ (Orthogonal.so (Fin 3) ℝ) := by
  ext X Y
  have h2 : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr two_ne_zero
  have hk := PaperLib.LieAlgebra.Orthogonal.killingForm_apply_of_isUnit_two (n := Fin 3) h2 X Y
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hk
  norm_num at hk
  simp [soThreeNegTraceForm_apply, hk]

/-- `soThreeNegTraceForm` is positive-definite on `so (Fin 3) ℝ`. -/
theorem soThreeNegTraceForm_pos_of_ne_zero {X : Orthogonal.so (Fin 3) ℝ} (hX : X ≠ 0) :
    0 < soThreeNegTraceForm X X := by
  have hskew : Matrix.transpose X.1 = -X.1 :=
    (Orthogonal.mem_so (Fin 3) ℝ X.1).mp X.2
  have hsum : soThreeNegTraceForm X X = ∑ i : Fin 3, ∑ j : Fin 3, X.1 i j * X.1 i j := by
    rw [soThreeNegTraceForm_apply]
    have htr : (X.1 * X.1).trace = -∑ i : Fin 3, ∑ j : Fin 3, X.1 i j * X.1 i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : X.1 j i = -X.1 i j := by
        simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hskew
      rw [hij, mul_neg]
    rw [htr, neg_neg]
  rw [hsum]
  have hne : ∃ i j : Fin 3, X.1 i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (Subtype.ext (Matrix.ext fun i j ↦ h i j))
  obtain ⟨i₀, j₀, hij₀⟩ := hne
  have hnonneg : ∀ i ∈ Finset.univ, (0 : ℝ) ≤ ∑ j : Fin 3, X.1 i j * X.1 i j := fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hpos_row : 0 < ∑ j : Fin 3, X.1 i₀ j * X.1 i₀ j :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hij₀⟩
  exact lt_of_lt_of_le hpos_row (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))

/-- `soThreeNegTraceForm` is nondegenerate on `so (Fin 3) ℝ`. -/
theorem soThreeNegTraceForm_nondegenerate : soThreeNegTraceForm.Nondegenerate :=
  soThreeNegTraceForm_isSymm.isRefl.nondegenerate_iff_separatingLeft.mpr fun X hX ↦ by
    by_contra hne
    exact (soThreeNegTraceForm_pos_of_ne_zero hne).ne' (hX X)

/-- `soThreeNegTraceForm` is `so (Fin 3) ℝ`-invariant. -/
theorem soThreeNegTraceForm_lieInvariant :
    soThreeNegTraceForm.lieInvariant (Orthogonal.so (Fin 3) ℝ) := by
  intro Z X Y
  simp only [soThreeNegTraceForm_apply, LieSubalgebra.coe_bracket]
  simpa using congrArg Neg.neg
    (TauCeti.traceBilinForm_lieInvariant (R := ℝ) (n := Fin 3) Z.1 X.1 Y.1)

/-- Concrete algebraic witness on `so (Fin 3) ℝ`: `so (Fin 3) ℝ` with `soThreeNegTraceForm`
is a genuine non-abelian positive-definite Lie algebra whose Casimir element is central, acts on
the adjoint module `so (Fin 3) ℝ` by `-Z`, and is nonzero in `U(so (Fin 3) ℝ)`. -/
theorem casimirElementOfBilin_soThreeNegTraceForm_witness :
    let Ω := casimirElementOfBilin soThreeNegTraceForm soThreeNegTraceForm_nondegenerate
    Ω ∈ Subalgebra.center ℝ (UniversalEnvelopingAlgebra ℝ (Orthogonal.so (Fin 3) ℝ)) ∧
      (∀ Z : Orthogonal.so (Fin 3) ℝ,
        TauCeti.UniversalEnvelopingAlgebra.representation ℝ
          (Orthogonal.so (Fin 3) ℝ) (Orthogonal.so (Fin 3) ℝ) Ω Z = -Z) ∧
      Ω ≠ 0 := by
  have : Module.Free ℝ (Orthogonal.so (Fin 3) ℝ) :=
    PaperLib.LieAlgebra.Orthogonal.free_so_of_isUnit_two (isUnit_iff_ne_zero.mpr two_ne_zero)
  have : Module.Finite ℝ (Orthogonal.so (Fin 3) ℝ) :=
    PaperLib.LieAlgebra.Orthogonal.finite_so_of_isUnit_two (isUnit_iff_ne_zero.mpr two_ne_zero)
  have hkill_nondeg : (killingForm ℝ (Orthogonal.so (Fin 3) ℝ)).Nondegenerate := by
    refine ⟨fun X hX ↦ ?_, fun Y hY ↦ ?_⟩
    · refine soThreeNegTraceForm_nondegenerate.1 X fun Y ↦ ?_
      rw [soThreeNegTraceForm_eq_neg_killingForm]; simp [hX Y]
    · refine soThreeNegTraceForm_nondegenerate.2 Y fun X ↦ ?_
      rw [soThreeNegTraceForm_eq_neg_killingForm]; simp [hY X]
  have : IsKilling ℝ (Orthogonal.so (Fin 3) ℝ) :=
    TauCeti.isKilling_of_killingForm_nondegenerate ℝ (Orthogonal.so (Fin 3) ℝ) hkill_nondeg
  have hform_neg : soThreeNegTraceForm = -killingForm ℝ (Orthogonal.so (Fin 3) ℝ) := by
    rw [soThreeNegTraceForm_eq_neg_killingForm, neg_one_smul]
  have hΩ : casimirElementOfBilin soThreeNegTraceForm soThreeNegTraceForm_nondegenerate =
      -TauCeti.casimirElement ℝ (Orthogonal.so (Fin 3) ℝ) := by
    have hneg_nondeg : (-killingForm ℝ (Orthogonal.so (Fin 3) ℝ)).Nondegenerate := by
      rw [← hform_neg]; exact soThreeNegTraceForm_nondegenerate
    have h1 := casimirElementOfBilin_neg (killingForm ℝ (Orthogonal.so (Fin 3) ℝ))
      hkill_nondeg hneg_nondeg
    rw [casimirElementOfBilin_killingForm_eq hkill_nondeg] at h1
    convert h1 using 2
  have hcent := casimirElementOfBilin_mem_center soThreeNegTraceForm
    soThreeNegTraceForm_nondegenerate soThreeNegTraceForm_lieInvariant
  have hact : ∀ Z : Orthogonal.so (Fin 3) ℝ,
      TauCeti.UniversalEnvelopingAlgebra.representation ℝ
        (Orthogonal.so (Fin 3) ℝ) (Orthogonal.so (Fin 3) ℝ)
        (casimirElementOfBilin soThreeNegTraceForm soThreeNegTraceForm_nondegenerate) Z = -Z := by
    intro Z
    rw [hΩ, map_neg, LinearMap.neg_apply, ← casimirElementOfBilin_killingForm_eq hkill_nondeg,
      representation_casimirElementOfBilin_apply _ _ (Module.finBasis ℝ _)]
    have hsub := TauCeti.sum_lie_lie_killingDualBasis
      (Module.finBasis ℝ (Orthogonal.so (Fin 3) ℝ)) Z
    have hadj : ∀ i, ⁅TauCeti.killingDualBasis
          (Module.finBasis ℝ (Orthogonal.so (Fin 3) ℝ)) i,
          ⁅Module.finBasis ℝ (Orthogonal.so (Fin 3) ℝ) i, Z⁆⁆ =
        ⁅⁅Z, Module.finBasis ℝ (Orthogonal.so (Fin 3) ℝ) i⁆,
          TauCeti.killingDualBasis (Module.finBasis ℝ (Orthogonal.so (Fin 3) ℝ)) i⁆ :=
      fun i ↦ by rw [← lie_skew _ Z, lie_neg, ← lie_skew (TauCeti.killingDualBasis _ i), neg_neg]
    have hk : hkill_nondeg = IsKilling.killingForm_nondegenerate ℝ _ :=
      Subsingleton.elim _ _
    have hsum : ∑ i, ⁅(killingForm ℝ (Orthogonal.so (Fin 3) ℝ)).dualBasis
          hkill_nondeg (Module.finBasis ℝ (Orthogonal.so (Fin 3) ℝ)) i,
          ⁅Module.finBasis ℝ (Orthogonal.so (Fin 3) ℝ) i, Z⁆⁆ = Z := by
      rw [hk]
      exact (Finset.sum_congr rfl fun i _ ↦ hadj i).trans hsub
    change -(∑ i, ⁅(killingForm ℝ _).dualBasis hkill_nondeg (Module.finBasis ℝ _) i,
      ⁅Module.finBasis ℝ _ i, Z⁆⁆) = -Z
    rw [hsum]
  refine ⟨hcent, hact, ?_⟩
  intro hzero
  have hw := hact (PaperLib.LieAlgebra.Orthogonal.skewSingle (0 : Fin 3) 1)
  rw [hzero, map_zero, LinearMap.zero_apply] at hw
  have hne : PaperLib.LieAlgebra.Orthogonal.skewSingle (R := ℝ) (0 : Fin 3) 1 ≠ 0 := by
    intro heq
    have h01 := congrArg (fun M : Orthogonal.so (Fin 3) ℝ ↦ M.1 0 1) heq
    simp at h01
  exact hne (neg_eq_zero.mp hw.symm)

end TraceSpecializationsAndWitness

end LieAlgebra
