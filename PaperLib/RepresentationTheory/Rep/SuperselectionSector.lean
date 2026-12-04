/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.PiTensorProduct
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.RepresentationTheory.Compact.UnitaryCommutant.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Tensor.External
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FinCases

/-!
# Superselection Sectors, Unitary Gauge Representations, and Decoherence

This module formalizes functorial closure extensions for unitary representations
(`PaperLib.Representation.IsUnitary` from
`PaperLib.RepresentationTheory.Compact.UnitaryCommutant.Basic`), eigenspace charge sectors (using
Mathlib's `Module.End.eigenspace`) and symmetry character superselection sectors, orthogonality of
distinct sectors, decoherence of cross-sector interference for gauge-invariant observables,
prohibition of coherent cross-sector superpositions, multiplicativity of Abelian gauge characters
on tensor products, and concrete positive and negative separation witnesses on
`EuclideanSpace ℂ (Fin 2)`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Superselection.charSector`: symmetry character sector `x ∈ H` with `ρ g x = χ g • x`.
* `PaperLib.Superselection.diagChargeOp`, `PaperLib.Superselection.bitFlipOp`: diagonal charge
  and bit-flip linear operators on `EuclideanSpace ℂ (Fin 2)`.
* `PaperLib.Superselection.circlePowChar`, `PaperLib.Superselection.circleChargeRep`,
  `PaperLib.Superselection.realScaleFinTwoRep`: integer-power `U(1)` characters, unitary circle
  gauge representations, and non-unitary real scaling representations on
  `EuclideanSpace ℂ (Fin 2)`.

## Main results

* `PaperLib.Representation.IsUnitary.injective`, `PaperLib.Representation.isUnitary_trivial`,
  `PaperLib.Representation.IsUnitary.subrepresentation`,
  `PaperLib.Representation.IsUnitary.tprod`, `PaperLib.Representation.IsUnitary.externalTensor`,
  `PaperLib.Representation.IsUnitary.piTensorProduct`,
  `PaperLib.ContRepresentation.isUnitary_toRepresentation_iff`: functorial closure of unitary
  representations.
* `PaperLib.Superselection.eigenspace_smul`, `PaperLib.Superselection.mem_eigenspace_sum`,
  `PaperLib.Superselection.charSector_eq_iInf_eigenspace`: eigenspace charge-sector scaling,
  additivity, and character-sector intersection.
* `PaperLib.Superselection.orthogonal_eigenspace_of_ne`,
  `PaperLib.Superselection.norm_char_eq_one_of_mem_charSector`,
  `PaperLib.Superselection.orthogonal_charSector_of_ne`,
  `PaperLib.Superselection.mem_eigenspace_of_commute`,
  `PaperLib.Superselection.inner_observable_eq_zero_of_commute`,
  `PaperLib.Superselection.inner_superposition_eq_add`,
  `PaperLib.Superselection.complexExpectation_superposition_eq_add`,
  `PaperLib.Superselection.not_mem_any_eigenspace_add`,
  `PaperLib.Superselection.mem_charSector_of_commute`,
  `PaperLib.Superselection.inner_observable_eq_zero_of_commute_rep`,
  `PaperLib.Superselection.complexExpectation_superposition_eq_add_rep`,
  `PaperLib.Superselection.not_mem_any_charSector_add`: sector orthogonality, decoherence of
  cross-sector interference, and prohibition of coherent cross-sector superpositions.
* `PaperLib.Superselection.tprod_mem_charSector_mul`,
  `PaperLib.Superselection.externalTensor_mem_charSector_coprod`,
  `PaperLib.Superselection.piTensorProduct_mem_charSector_prod`: multiplicativity of gauge
  characters.
* `PaperLib.Superselection.exists_superselection_eigenspace_witness_fin_two`,
  `PaperLib.Superselection.not_commute_bitFlipOp_diagChargeOp_one_neg_one`,
  `PaperLib.Superselection.exists_orthogonal_charSector_circle_fin_two`,
  `PaperLib.Superselection.not_isUnitary_realScaleFinTwoRep`: positive and negative separation
  witnesses.

## References

* S. Doplicher and J. E. Roberts, *A new duality theory for compact groups*, Invent. Math. 98
  (1989), 157--218, `doi:10.1007/bf01388849`.
* S. Doplicher and J. E. Roberts, *Why there is a field algebra with a compact gauge group
  describing the superselection structure in particle physics*, Comm. Math. Phys. 131 (1990),
  51--107, `doi:10.1007/bf02097680`.
* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics, vol. 42,
  Springer-Verlag, New York, 1977, `doi:10.1007/978-1-4684-9458-7`, `ISBN 978-0-387-90190-9`.

## Tags

superselection sector, unitary representation, gauge character, decoherence
-/

public section

open scoped BigOperators InnerProductSpace PiTensorProduct TensorProduct

namespace PaperLib

section UnitaryRepresentations

namespace Representation

namespace IsUnitary

variable {𝕜 G W : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {ρ : Representation 𝕜 G W}

/-- Every action operator of a unitary representation is injective. -/
theorem injective (hρ : IsUnitary ρ) (g : G) : Function.Injective (ρ g) :=
  (hρ.isometry g).injective

/-- Restricting a unitary representation to a subrepresentation preserves unitarity. -/
theorem subrepresentation (hρ : IsUnitary ρ) (S : Subrepresentation ρ) :
    IsUnitary S.toRepresentation := by
  rw [isUnitary_iff_norm_map]
  intro g v
  rw [← Submodule.norm_coe, ← Submodule.norm_coe (s := S.toSubmodule) v]
  exact hρ.norm_map g v.1

private def isometryOfUnitary {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {M : Type*} [Monoid M] {σ : Representation 𝕜 M V} (hσ : IsUnitary σ) (m : M) :
    V →ₗᵢ[𝕜] V where
  toLinearMap := σ m
  norm_map' := hσ.norm_map m

/-- The internal tensor product of two unitary representations is unitary. -/
theorem tprod {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {ρ₁ : Representation 𝕜 G V} {ρ₂ : Representation 𝕜 G W}
    (hρ₁ : IsUnitary ρ₁) (hρ₂ : IsUnitary ρ₂) :
    IsUnitary (ρ₁.tprod ρ₂) := by
  rw [isUnitary_iff]
  intro g x y
  rw [_root_.Representation.tprod_apply]
  exact TensorProduct.inner_map_map (isometryOfUnitary hρ₁ g) (isometryOfUnitary hρ₂ g) x y

/-- The external tensor product of two unitary representations is unitary. -/
theorem externalTensor {H V : Type*} [Monoid H] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {ρ₁ : Representation 𝕜 G V} {ρ₂ : Representation 𝕜 H W}
    (hρ₁ : IsUnitary ρ₁) (hρ₂ : IsUnitary ρ₂) :
    IsUnitary (ρ₁.externalTensor ρ₂) := by
  rw [isUnitary_iff]
  intro p x y
  rw [_root_.Representation.externalTensor_apply]
  exact TensorProduct.inner_map_map (isometryOfUnitary hρ₁ p.1) (isometryOfUnitary hρ₂ p.2) x y

/-- The indexed tensor product of a finite family of unitary representations is unitary. -/
theorem piTensorProduct {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace 𝕜 (M i)]
    {ρs : ∀ i, Representation 𝕜 G (M i)} (hρs : ∀ i, IsUnitary (ρs i)) :
    IsUnitary (_root_.Representation.piTensorProduct ρs) := by
  rw [isUnitary_iff]
  intro g x y
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c u =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod d v =>
      simp only [map_smul, _root_.Representation.piTensorProduct_apply_tprod,
        inner_smul_left, inner_smul_right, PiTensorProduct.inner_tprod]
      congr 2
      exact Finset.prod_congr rfl fun i _ ↦ (hρs i).inner_map_map g (u i) (v i)
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, inner_add_right, inner_add_right, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, inner_add_left, inner_add_left, hx₁, hx₂]

end IsUnitary

/-- The trivial representation is unitary. -/
theorem isUnitary_trivial {𝕜 G W : Type*} [RCLike 𝕜] [Monoid G]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] :
    IsUnitary (_root_.Representation.trivial 𝕜 G W) := by
  intro _ _ _; simp

end Representation

namespace ContRepresentation

/-- A continuous representation `π : ContRepresentation 𝕜 G W` has unitary underlying algebraic
representation `π.toRepresentation` if and only if `π.IsUnitary`. -/
theorem isUnitary_toRepresentation_iff {𝕜 G W : Type*} [RCLike 𝕜] [Monoid G]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] (π : _root_.ContRepresentation 𝕜 G W) :
    Representation.IsUnitary π.toRepresentation ↔ π.IsUnitary := by
  rw [Representation.isUnitary_iff_norm_map, _root_.ContRepresentation.isUnitary_iff_norm_map]; rfl

end ContRepresentation

end UnitaryRepresentations

namespace Superselection

section Sectors

section EigenspaceProps

/-- Rescaling a charge operator `Q` by a nonzero scalar `c` rescales the charge label `q` to
`c * q` while preserving `Module.End.eigenspace (c • Q) (c * q) = Module.End.eigenspace Q q`. -/
theorem eigenspace_smul {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    {c : K} (hc : c ≠ 0) (Q : Module.End K H) (q : K) :
    Module.End.eigenspace (c • Q) (c * q) = Module.End.eigenspace Q q := by
  ext x
  simp only [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, mul_smul]
  exact smul_right_inj hc

/-- A simultaneous eigenstate of a finite family of operators `Q i` with eigenvalues `q i` for
`i ∈ s` lies in `Module.End.eigenspace (∑ i ∈ s, Q i) (∑ i ∈ s, q i)`. -/
theorem mem_eigenspace_sum {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    (s : Finset ι) (Q : ι → Module.End R H) (q : ι → R) {x : H}
    (hx : ∀ i ∈ s, x ∈ Module.End.eigenspace (Q i) (q i)) :
    x ∈ Module.End.eigenspace (∑ i ∈ s, Q i) (∑ i ∈ s, q i) := by
  rw [Module.End.mem_eigenspace_iff, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi ↦ (Module.End.mem_eigenspace_iff.mp (hx i hi))

end EigenspaceProps

section CharSector

variable {𝕜 G H : Type*} [CommSemiring 𝕜] [Monoid G] [AddCommMonoid H] [Module 𝕜 H]

/-- The symmetry character sector `charSector ρ χ` of a representation `ρ : Representation 𝕜 G H`
at a multiplicative character `χ : G →* 𝕜`, consisting of all vectors `x : H` transforming as
`ρ g x = χ g • x` for every `g : G`. -/
def charSector (ρ : Representation 𝕜 G H) (χ : G →* 𝕜) : Submodule 𝕜 H where
  carrier := {x : H | ∀ g, ρ g x = χ g • x}
  zero_mem' _ := by simp
  add_mem' {x y} hx hy g := by simp [map_add, hx g, hy g, smul_add]
  smul_mem' c {x} hx g := by simp [map_smul, hx g, smul_comm c (χ g) x]

lemma charSector_def (ρ : Representation 𝕜 G H) (χ : G →* 𝕜) :
    (charSector ρ χ : Set H) = {x : H | ∀ g, ρ g x = χ g • x} := (rfl)

@[grind =]
lemma mem_charSector_iff (ρ : Representation 𝕜 G H) (χ : G →* 𝕜) (x : H) :
    x ∈ charSector ρ χ ↔ ∀ g, ρ g x = χ g • x := Iff.rfl

/-- A character sector `charSector ρ χ` is the intersection of `Module.End.eigenspace (ρ g) (χ g)`
over all `g : G`. -/
theorem charSector_eq_iInf_eigenspace {R H' : Type*} [CommRing R] [AddCommGroup H'] [Module R H']
    (ρ : Representation R G H') (χ : G →* R) :
    charSector ρ χ = ⨅ g : G, Module.End.eigenspace (ρ g) (χ g) := by
  ext x; simp [mem_charSector_iff]

end CharSector

end Sectors

section SuperselectionTheorems

/-- **Orthogonality of distinct charge sectors**: if `Q : Module.End 𝕜 H` is symmetric and
`q₁ ≠ q₂`, then `Module.End.eigenspace Q q₁ ⟂ Module.End.eigenspace Q q₂`. -/
theorem orthogonal_eigenspace_of_ne {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {Q : Module.End 𝕜 H} (hQ : Q.IsSymmetric)
    {q₁ q₂ : 𝕜} (hq : q₁ ≠ q₂) :
    Module.End.eigenspace Q q₁ ⟂ Module.End.eigenspace Q q₂ :=
  Submodule.isOrtho_iff_inner_eq.mpr fun x hx y hy ↦ hQ.orthogonalFamily_eigenspaces hq ⟨x, hx⟩
    ⟨y, hy⟩

/-- In a unitary representation, any character admitting a nonzero eigenvector in `charSector ρ χ`
takes unit-modulus values `star (χ g) * χ g = 1`. -/
theorem norm_char_eq_one_of_mem_charSector {𝕜 G H : Type*} [RCLike 𝕜] [Monoid G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {ρ : Representation 𝕜 G H} (hρ : Representation.IsUnitary ρ)
    {χ : G →* 𝕜} {x : H} (hx : x ∈ charSector ρ χ) (hx0 : x ≠ 0) (g : G) :
    star (χ g) * χ g = 1 := by
  have hself : (star (χ g) * χ g) * ⟪x, x⟫_𝕜 = 1 * ⟪x, x⟫_𝕜 := by
    calc
      (star (χ g) * χ g) * ⟪x, x⟫_𝕜
          = star (χ g) * (χ g * ⟪x, x⟫_𝕜) := mul_assoc _ _ _
      _ = ⟪χ g • x, χ g • x⟫_𝕜 := by
          rw [inner_smul_left, inner_smul_right, RCLike.star_def]
      _ = ⟪ρ g x, ρ g x⟫_𝕜 := by rw [(mem_charSector_iff ρ χ x).mp hx g]
      _ = ⟪x, x⟫_𝕜 := hρ.inner_map_map g x x
      _ = 1 * ⟪x, x⟫_𝕜 := (one_mul _).symm
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hx0) hself

/-- **Orthogonality of distinct character sectors**: if `ρ` is a unitary group representation
and `χ₁ ≠ χ₂`, then `charSector ρ χ₁ ⟂ charSector ρ χ₂`. -/
theorem orthogonal_charSector_of_ne {𝕜 G H : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {ρ : Representation 𝕜 G H} (hρ : Representation.IsUnitary ρ)
    {χ₁ χ₂ : G →* 𝕜} (hχ : χ₁ ≠ χ₂) :
    charSector ρ χ₁ ⟂ charSector ρ χ₂ := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  by_cases hx0 : x = 0
  · simp [hx0]
  · obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hχ
    have hunit : star (χ₁ g) * χ₁ g = 1 :=
      norm_char_eq_one_of_mem_charSector hρ hx hx0 g
    have hinner : ⟪x, y⟫_𝕜 = (star (χ₁ g) * χ₂ g) * ⟪x, y⟫_𝕜 := by
      calc
        ⟪x, y⟫_𝕜 = ⟪ρ g x, ρ g y⟫_𝕜 := (hρ.inner_map_map g x y).symm
        _ = ⟪χ₁ g • x, χ₂ g • y⟫_𝕜 := by
          rw [(mem_charSector_iff ρ χ₁ x).mp hx g, (mem_charSector_iff ρ χ₂ y).mp hy g]
        _ = (star (χ₁ g) * χ₂ g) * ⟪x, y⟫_𝕜 := by
          rw [inner_smul_left, inner_smul_right, mul_assoc, RCLike.star_def]
    have hmul : χ₁ g * ⟪x, y⟫_𝕜 = χ₂ g * ⟪x, y⟫_𝕜 := by
      calc
        χ₁ g * ⟪x, y⟫_𝕜 = χ₁ g * ((star (χ₁ g) * χ₂ g) * ⟪x, y⟫_𝕜) := by conv_lhs => rw [hinner]
        _ = ((χ₁ g * star (χ₁ g)) * χ₂ g) * ⟪x, y⟫_𝕜 := by ring
        _ = χ₂ g * ⟪x, y⟫_𝕜 := by rw [mul_comm (χ₁ g) (star (χ₁ g)), hunit, one_mul]
    by_contra hxy
    exact hg (mul_right_cancel₀ hxy hmul)

/-- **Sector invariance under commuting observables**: if `Commute A Q`, then `A` maps
`Module.End.eigenspace Q q` into `Module.End.eigenspace Q q`. -/
theorem mem_eigenspace_of_commute {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    {A Q : Module.End R H} (hAQ : Commute A Q) {q : R} {x : H}
    (hx : x ∈ Module.End.eigenspace Q q) :
    A x ∈ Module.End.eigenspace Q q :=
  Module.End.mapsTo_genEigenspace_of_comm hAQ.symm q 1 hx

/-- **Vanishing cross-sector transition amplitudes**: if `Q` is symmetric, `Commute A Q`,
`q₁ ≠ q₂`, `x ∈ Module.End.eigenspace Q q₁`, and `y ∈ Module.End.eigenspace Q q₂`, then
`⟪x, A y⟫_𝕜 = 0`. -/
theorem inner_observable_eq_zero_of_commute {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {Q : Module.End 𝕜 H} (hQ : Q.IsSymmetric)
    {A : Module.End 𝕜 H} (hAQ : Commute A Q) {q₁ q₂ : 𝕜} (hq : q₁ ≠ q₂)
    {x y : H} (hx : x ∈ Module.End.eigenspace Q q₁) (hy : y ∈ Module.End.eigenspace Q q₂) :
    ⟪x, A y⟫_𝕜 = 0 :=
  (orthogonal_eigenspace_of_ne hQ hq).inner_eq hx (mem_eigenspace_of_commute hAQ hy)

private lemma inner_superposition_eq_add_of_orth {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (A : Module.End 𝕜 H)
    {x y : H} (hxy : ⟪x, A y⟫_𝕜 = 0) (hyx : ⟪y, A x⟫_𝕜 = 0) (α β : 𝕜) :
    ⟪α • x + β • y, A (α • x + β • y)⟫_𝕜 =
      (star α * α) * ⟪x, A x⟫_𝕜 + (star β * β) * ⟪y, A y⟫_𝕜 := by
  rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, hxy, hyx, mul_zero, add_zero, zero_add,
    RCLike.star_def]
  ring

/-- **Decoherence of cross-sector interference (inner product form)**: for a symmetric charge
operator `Q` and commuting observable `A`, the expectation inner product of a superposition
`α • x + β • y` across distinct eigenspaces `q₁ ≠ q₂` has zero cross-sector interference
terms. -/
theorem inner_superposition_eq_add {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {Q : Module.End 𝕜 H} (hQ : Q.IsSymmetric) {A : Module.End 𝕜 H}
    (hAQ : Commute A Q) {q₁ q₂ : 𝕜} (hq : q₁ ≠ q₂) {x y : H}
    (hx : x ∈ Module.End.eigenspace Q q₁) (hy : y ∈ Module.End.eigenspace Q q₂) (α β : 𝕜) :
    ⟪α • x + β • y, A (α • x + β • y)⟫_𝕜 =
      (star α * α) * ⟪x, A x⟫_𝕜 + (star β * β) * ⟪y, A y⟫_𝕜 :=
  inner_superposition_eq_add_of_orth A
    (inner_observable_eq_zero_of_commute hQ hAQ hq hx hy)
    (inner_observable_eq_zero_of_commute hQ hAQ hq.symm hy hx) α β

/-- **Decoherence of cross-sector interference (`complexExpectation` form)**: for a symmetric
charge operator `Q` and commuting observable `A`, the complex expectation value of a
superposition `α • x + β • y` across distinct eigenspaces `q₁ ≠ q₂` splits additively without
cross-sector interference terms. -/
theorem complexExpectation_superposition_eq_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : Module.End ℂ H} (hQ : Q.IsSymmetric)
    {A : Module.End ℂ H} (hAQ : Commute A Q) {q₁ q₂ : ℂ} (hq : q₁ ≠ q₂)
    {x y : H} (hx : x ∈ Module.End.eigenspace Q q₁) (hy : y ∈ Module.End.eigenspace Q q₂)
    (α β : ℂ) :
    QuantumInformation.complexExpectation A (α • x + β • y) =
      (star α * α) * QuantumInformation.complexExpectation A x +
        (star β * β) * QuantumInformation.complexExpectation A y := by
  simp only [QuantumInformation.complexExpectation_apply]
  exact inner_superposition_eq_add hQ hAQ hq hx hy α β

/-- **Prohibition of coherent cross-sector superpositions**: a nontrivial superposition
`α • x + β • y` (`α ≠ 0`, `β ≠ 0`) of nonzero vectors from distinct eigenspaces `q₁ ≠ q₂`
cannot lie in `Module.End.eigenspace Q q` for any `q : K`. -/
theorem not_mem_any_eigenspace_add {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    {Q : Module.End K H} {q₁ q₂ : K} (hq : q₁ ≠ q₂)
    {x y : H} (hx : x ∈ Module.End.eigenspace Q q₁) (hx0 : x ≠ 0)
    (hy : y ∈ Module.End.eigenspace Q q₂) (hy0 : y ≠ 0)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∀ q : K, α • x + β • y ∉ Module.End.eigenspace Q q := by
  intro q hmem
  rw [Module.End.mem_eigenspace_iff] at hx hy hmem
  have hcomb : (α * (q₁ - q)) • x + (β * (q₂ - q)) • y = 0 := by
    have hsub : Q (α • x + β • y) - q • (α • x + β • y) = 0 := sub_eq_zero.mpr hmem
    rw [map_add, map_smul, map_smul, hx, hy] at hsub
    calc (α * (q₁ - q)) • x + (β * (q₂ - q)) • y
        = α • (q₁ • x) + β • (q₂ • y) - q • (α • x + β • y) := by module
      _ = 0 := hsub
  have helim : (α * (q₁ - q) * (q₁ - q₂)) • x = 0 := by
    have hzero : Q ((α * (q₁ - q)) • x + (β * (q₂ - q)) • y) -
        q₂ • ((α * (q₁ - q)) • x + (β * (q₂ - q)) • y) = 0 := by
      rw [hcomb, map_zero, smul_zero, sub_zero]
    rw [map_add, map_smul, map_smul, hx, hy] at hzero
    calc (α * (q₁ - q) * (q₁ - q₂)) • x
        = (α * (q₁ - q)) • (q₁ • x) + (β * (q₂ - q)) • (q₂ • y) -
            q₂ • ((α * (q₁ - q)) • x + (β * (q₂ - q)) • y) := by module
      _ = 0 := hzero
  have hq_val : q = q₁ := by
    rcases mul_eq_zero.mp ((smul_eq_zero.mp helim).resolve_right hx0) with h1 | h12
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hα)).symm
    · exact False.elim (hq (sub_eq_zero.mp h12))
  rw [hq_val, sub_self, mul_zero, zero_smul, zero_add] at hcomb
  have hq21 : q₂ - q₁ = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp hcomb).resolve_right hy0)).resolve_left hβ
  exact hq (sub_eq_zero.mp hq21).symm

/-- **Character sector invariance under commuting operators**: if `∀ g, Commute A (ρ g)`,
then `A` maps `charSector ρ χ` into `charSector ρ χ`. -/
theorem mem_charSector_of_commute {𝕜 G H : Type*} [CommSemiring 𝕜] [Monoid G] [AddCommMonoid H]
    [Module 𝕜 H] {ρ : Representation 𝕜 G H} {A : H →ₗ[𝕜] H} (hA : ∀ g, Commute A (ρ g))
    {χ : G →* 𝕜} {x : H} (hx : x ∈ charSector ρ χ) :
    A x ∈ charSector ρ χ := by
  rw [mem_charSector_iff] at hx ⊢
  intro g
  have hcomm : ρ g (A x) = A (ρ g x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
    exact LinearMap.congr_fun (hA g).symm x
  rw [hcomm, hx g, map_smul]

/-- **Vanishing cross-sector transition amplitudes for group representations**: if `ρ` is a
unitary group representation, `∀ g, Commute A (ρ g)`, `χ₁ ≠ χ₂`, `x ∈ charSector ρ χ₁`, and
`y ∈ charSector ρ χ₂`, then `⟪x, A y⟫_𝕜 = 0`. -/
theorem inner_observable_eq_zero_of_commute_rep {𝕜 G H : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {ρ : Representation 𝕜 G H} (hρ : Representation.IsUnitary ρ)
    {A : H →ₗ[𝕜] H} (hA : ∀ g, Commute A (ρ g))
    {χ₁ χ₂ : G →* 𝕜} (hχ : χ₁ ≠ χ₂)
    {x y : H} (hx : x ∈ charSector ρ χ₁) (hy : y ∈ charSector ρ χ₂) :
    ⟪x, A y⟫_𝕜 = 0 :=
  (orthogonal_charSector_of_ne hρ hχ).inner_eq hx (mem_charSector_of_commute hA hy)

/-- **Decoherence of cross-sector interference for unitary group representations**: if `ρ` is a
unitary group representation and `∀ g, Commute A (ρ g)`, then `complexExpectation A` eliminates
cross-sector interference across distinct character sectors `χ₁ ≠ χ₂`. -/
theorem complexExpectation_superposition_eq_add_rep {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Representation ℂ G H} (hρ : Representation.IsUnitary ρ)
    {A : H →ₗ[ℂ] H} (hA : ∀ g, Commute A (ρ g))
    {χ₁ χ₂ : G →* ℂ} (hχ : χ₁ ≠ χ₂)
    {x y : H} (hx : x ∈ charSector ρ χ₁) (hy : y ∈ charSector ρ χ₂) (α β : ℂ) :
    QuantumInformation.complexExpectation A (α • x + β • y) =
      (star α * α) * QuantumInformation.complexExpectation A x +
        (star β * β) * QuantumInformation.complexExpectation A y := by
  simp only [QuantumInformation.complexExpectation_apply]
  exact inner_superposition_eq_add_of_orth A
    (inner_observable_eq_zero_of_commute_rep hρ hA hχ hx hy)
    (inner_observable_eq_zero_of_commute_rep hρ hA hχ.symm hy hx) α β

/-- **Prohibition of coherent cross-sector superpositions for character sectors**: a nontrivial
superposition `α • x + β • y` (`α ≠ 0`, `β ≠ 0`) of nonzero vectors from distinct character
sectors `χ₁ ≠ χ₂` cannot lie in `charSector ρ χ` for any `χ : G →* K`. -/
theorem not_mem_any_charSector_add {K G H : Type*} [Field K] [Monoid G] [AddCommGroup H]
    [Module K H] {ρ : Representation K G H} {χ₁ χ₂ : G →* K} (hχ : χ₁ ≠ χ₂)
    {x y : H} (hx : x ∈ charSector ρ χ₁) (hx0 : x ≠ 0)
    (hy : y ∈ charSector ρ χ₂) (hy0 : y ≠ 0)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∀ χ : G →* K, α • x + β • y ∉ charSector ρ χ := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hχ
  intro χ hmem
  exact not_mem_any_eigenspace_add hg
    (Module.End.mem_eigenspace_iff.mpr ((mem_charSector_iff ρ χ₁ x).mp hx g)) hx0
    (Module.End.mem_eigenspace_iff.mpr ((mem_charSector_iff ρ χ₂ y).mp hy g)) hy0
    hα hβ (χ g)
    (Module.End.mem_eigenspace_iff.mpr ((mem_charSector_iff ρ χ _).mp hmem g))

end SuperselectionTheorems

section TensorCharacters

/-- **Multiplicativity of Abelian gauge characters on binary tensor products**: if
`x ∈ charSector ρ₁ χ₁` and `y ∈ charSector ρ₂ χ₂` for a commutative monoid `G`, then
`x ⊗ₜ[𝕜] y ∈ charSector (ρ₁.tprod ρ₂) (χ₁ * χ₂)`. -/
theorem tprod_mem_charSector_mul {𝕜 G V W : Type*} [CommSemiring 𝕜] [CommMonoid G]
    [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid W] [Module 𝕜 W]
    {ρ₁ : Representation 𝕜 G V} {ρ₂ : Representation 𝕜 G W}
    {χ₁ χ₂ : G →* 𝕜} {x : V} {y : W}
    (hx : x ∈ charSector ρ₁ χ₁) (hy : y ∈ charSector ρ₂ χ₂) :
    x ⊗ₜ[𝕜] y ∈ charSector (ρ₁.tprod ρ₂) (χ₁ * χ₂) := by
  rw [mem_charSector_iff] at hx hy ⊢
  intro g
  rw [_root_.Representation.tprod_apply, TensorProduct.map_tmul, hx g, hy g, MonoidHom.mul_apply,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_smul]

/-- **Multiplicativity of gauge characters on external tensor products**: if
`x ∈ charSector ρ₁ χ₁` and `y ∈ charSector ρ₂ χ₂`, then
`x ⊗ₜ[𝕜] y ∈ charSector (ρ₁.externalTensor ρ₂) (χ₁.coprod χ₂)`. -/
theorem externalTensor_mem_charSector_coprod {𝕜 G₁ G₂ V W : Type*} [CommSemiring 𝕜]
    [Monoid G₁] [Monoid G₂] [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid W] [Module 𝕜 W]
    {ρ₁ : Representation 𝕜 G₁ V} {ρ₂ : Representation 𝕜 G₂ W}
    {χ₁ : G₁ →* 𝕜} {χ₂ : G₂ →* 𝕜} {x : V} {y : W}
    (hx : x ∈ charSector ρ₁ χ₁) (hy : y ∈ charSector ρ₂ χ₂) :
    x ⊗ₜ[𝕜] y ∈ charSector (ρ₁.externalTensor ρ₂) (χ₁.coprod χ₂) := by
  rw [mem_charSector_iff] at hx hy ⊢
  intro p
  rw [_root_.Representation.externalTensor_apply_tmul, hx p.1, hy p.2, MonoidHom.coprod_apply,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_smul]

/-- **Multiplicativity of Abelian gauge characters on indexed tensor products**: for a finite
index type `ι`, a commutative monoid `G`, and a family of representations `ρ i`, if
`x i ∈ charSector (ρ i) (χ i)` for every `i`, then
`PiTensorProduct.tprod 𝕜 x ∈ charSector (_root_.Representation.piTensorProduct ρ) (∏ i, χ i)`. -/
theorem piTensorProduct_mem_charSector_prod {𝕜 ι G : Type*} [CommSemiring 𝕜] [Fintype ι]
    [CommMonoid G] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module 𝕜 (M i)]
    (ρ : ∀ i, Representation 𝕜 G (M i)) (χ : ι → G →* 𝕜)
    {x : ∀ i, M i} (hx : ∀ i, x i ∈ charSector (ρ i) (χ i)) :
    PiTensorProduct.tprod 𝕜 x ∈
      charSector (_root_.Representation.piTensorProduct ρ) (∏ i, χ i) := by
  rw [mem_charSector_iff]
  intro g
  rw [_root_.Representation.piTensorProduct_apply_tprod]
  have hfun : (fun i ↦ ρ i g (x i)) = fun i ↦ χ i g • x i :=
    funext fun i ↦ (mem_charSector_iff (ρ i) (χ i) (x i)).mp (hx i) g
  rw [hfun, (PiTensorProduct.tprod 𝕜).map_smul_univ]; simp

end TensorCharacters

section Witnesses

/-- Diagonal two-level operator `diag(q₀, q₁)` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def diagChargeOp (q₀ q₁ : ℂ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun ψ := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then q₀ * ψ.ofLp 0 else q₁ * ψ.ofLp 1)
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]

lemma diagChargeOp_def (q₀ q₁ : ℂ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    diagChargeOp q₀ q₁ ψ =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then q₀ * ψ.ofLp 0 else q₁ * ψ.ofLp 1) := (rfl)

@[simp, grind =] lemma diagChargeOp_apply_ofLp (q₀ q₁ : ℂ) (ψ : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) :
    (diagChargeOp q₀ q₁ ψ).ofLp i = if i = 0 then q₀ * ψ.ofLp 0 else q₁ * ψ.ofLp 1 := (rfl)

/-- Positive witness: every real diagonal operator `diagChargeOp (q₀ : ℂ) (q₁ : ℂ)` on
`EuclideanSpace ℂ (Fin 2)` is symmetric. -/
theorem isSymmetric_diagChargeOp_ofReal (q₀ q₁ : ℝ) :
    (diagChargeOp (q₀ : ℂ) (q₁ : ℂ)).IsSymmetric := fun _ _ ↦ by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, diagChargeOp_apply_ofLp,
    ↓reduceIte, one_ne_zero, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

/-- Negative witness: `diagChargeOp 0 Complex.I` on `EuclideanSpace ℂ (Fin 2)` is not
symmetric. -/
theorem not_isSymmetric_diagChargeOp_I :
    ¬ (diagChargeOp 0 Complex.I).IsSymmetric := fun hsymm ↦ by
  have heq := hsymm (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
    (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, diagChargeOp_apply_ofLp,
    ↓reduceIte, one_ne_zero, RCLike.inner_apply, PiLp.single_apply, zero_ne_one,
    mul_zero, map_zero, mul_one, zero_add] at heq
  have him := congrArg Complex.im heq
  simp only [Complex.conj_I] at him; norm_num at him

/-- Any two diagonal operators `diagChargeOp a₀ a₁` and `diagChargeOp q₀ q₁` commute. -/
theorem commute_diagChargeOp (a₀ a₁ q₀ q₁ : ℂ) :
    Commute (diagChargeOp a₀ a₁) (diagChargeOp q₀ q₁) := by
  ext ψ i; fin_cases i <;> simp [mul_apply_eq_comp, mul_left_comm]

/-- Concrete two-level charge superselection witness on `EuclideanSpace ℂ (Fin 2)`:
for `Q = diagChargeOp 1 (-1)` and commuting diagonal observable `A = diagChargeOp 2 5`,
the normalized basis states `e₀` (charge `+1`) and `e₁` (charge `-1`) are orthogonal,
satisfy `⟪e₀, A e₁⟫_ℂ = 0`, exhibit zero cross-sector interference in `complexExpectation A`,
and their coherent superposition `e₀ + e₁` lies in no eigenspace of `Q`. -/
theorem exists_superselection_eigenspace_witness_fin_two :
    ∃ (Q A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (e₀ e₁ : EuclideanSpace ℂ (Fin 2)),
      Q.IsSymmetric ∧ Commute A Q ∧
        QuantumInformation.IsNormalizedState e₀ ∧
        QuantumInformation.IsNormalizedState e₁ ∧
        e₀ ∈ Module.End.eigenspace Q 1 ∧ e₁ ∈ Module.End.eigenspace Q (-1) ∧
        ⟪e₀, e₁⟫_ℂ = 0 ∧ ⟪e₀, A e₁⟫_ℂ = 0 ∧
        (∀ α β : ℂ, QuantumInformation.complexExpectation A (α • e₀ + β • e₁) =
          (star α * α) * QuantumInformation.complexExpectation A e₀ +
            (star β * β) * QuantumInformation.complexExpectation A e₁) ∧
        (∀ q : ℂ, e₀ + e₁ ∉ Module.End.eigenspace Q q) := by
  let Q := diagChargeOp 1 (-1)
  let A := diagChargeOp 2 5
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hQ : Q.IsSymmetric := by simpa [Q] using isSymmetric_diagChargeOp_ofReal 1 (-1)
  have hAQ : Commute A Q := commute_diagChargeOp 2 5 1 (-1)
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  have he₀_norm : QuantumInformation.IsNormalizedState e₀ := by simp [e₀]
  have he₁_norm : QuantumInformation.IsNormalizedState e₁ := by simp [e₁]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simp [h] at he₁_norm
  have he₀_mem : e₀ ∈ Module.End.eigenspace Q 1 := by
    rw [Module.End.mem_eigenspace_iff]; ext i; fin_cases i <;> simp [Q, e₀]
  have he₁_mem : e₁ ∈ Module.End.eigenspace Q (-1) := by
    rw [Module.End.mem_eigenspace_iff]; ext i; fin_cases i <;> simp [Q, e₁]
  refine ⟨Q, A, e₀, e₁, hQ, hAQ, he₀_norm, he₁_norm, he₀_mem, he₁_mem,
    (orthogonal_eigenspace_of_ne hQ hne).inner_eq he₀_mem he₁_mem,
    inner_observable_eq_zero_of_commute hQ hAQ hne he₀_mem he₁_mem,
    complexExpectation_superposition_eq_add hQ hAQ hne he₀_mem he₁_mem, ?_⟩
  simpa using not_mem_any_eigenspace_add hne he₀_mem he₀_ne he₁_mem he₁_ne one_ne_zero one_ne_zero

/-- Bit-flip observable swapping coordinates `0` and `1` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def bitFlipOp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun ψ := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then ψ.ofLp 1 else ψ.ofLp 0)
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

lemma bitFlipOp_def (ψ : EuclideanSpace ℂ (Fin 2)) :
    bitFlipOp ψ = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then ψ.ofLp 1 else ψ.ofLp 0) := (rfl)

@[simp, grind =] lemma bitFlipOp_apply_ofLp (ψ : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (bitFlipOp ψ).ofLp i = if i = 0 then ψ.ofLp 1 else ψ.ofLp 0 := (rfl)

/-- Negative witness: `bitFlipOp` does not commute with `diagChargeOp 1 (-1)`. -/
theorem not_commute_bitFlipOp_diagChargeOp_one_neg_one :
    ¬ Commute bitFlipOp (diagChargeOp 1 (-1)) := fun hcomm ↦ by
  have heval := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (T (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))).ofLp 0) hcomm
  simp [mul_apply_eq_comp] at heval; norm_num at heval

/-- Negative witness for cross-sector vanishing when commutativity fails: `bitFlipOp` couples
the `+1` and `-1` charge sectors of `diagChargeOp 1 (-1)` with transition amplitude `1 ≠ 0`. -/
theorem inner_bitFlipOp_basis_ne_zero :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      bitFlipOp (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))⟫_ℂ = 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- Integer power character `z ↦ (z : ℂ) ^ n` on `Circle`. -/
noncomputable def circlePowChar (n : ℤ) : Circle →* ℂ where
  toFun z := (z : ℂ) ^ n
  map_one' := by simp
  map_mul' _ _ := by simp [mul_zpow]

lemma circlePowChar_def (n : ℤ) : ⇑(circlePowChar n) = fun z : Circle ↦ (z : ℂ) ^ n := (rfl)

@[simp, grind =] lemma circlePowChar_apply (n : ℤ) (z : Circle) :
    circlePowChar n z = (z : ℂ) ^ n := (rfl)

/-- Diagonal `U(1)` gauge representation of `Circle` on `EuclideanSpace ℂ (Fin 2)` with integer
weights `(n₀, n₁)`. -/
noncomputable def circleChargeRep (n₀ n₁ : ℤ) :
    Representation ℂ Circle (EuclideanSpace ℂ (Fin 2)) where
  toFun z := diagChargeOp ((z : ℂ) ^ n₀) ((z : ℂ) ^ n₁)
  map_one' := by ext ψ i; fin_cases i <;> simp
  map_mul' _ _ := by ext ψ i; fin_cases i <;> simp [mul_apply_eq_comp, mul_zpow, mul_assoc]

lemma circleChargeRep_def (n₀ n₁ : ℤ) (z : Circle) :
    circleChargeRep n₀ n₁ z = diagChargeOp ((z : ℂ) ^ n₀) ((z : ℂ) ^ n₁) := (rfl)

@[simp, grind =] lemma circleChargeRep_apply_ofLp (n₀ n₁ : ℤ) (z : Circle)
    (ψ : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (circleChargeRep n₀ n₁ z ψ).ofLp i =
      if i = 0 then (z : ℂ) ^ n₀ * ψ.ofLp 0 else (z : ℂ) ^ n₁ * ψ.ofLp 1 := (rfl)

/-- Positive witness: `circleChargeRep n₀ n₁` is a unitary representation of `Circle` on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem isUnitary_circleChargeRep (n₀ n₁ : ℤ) :
    Representation.IsUnitary (circleChargeRep n₀ n₁) := by
  rw [Representation.isUnitary_iff_norm_map]; intro z ψ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, Fin.isValue, circleChargeRep_apply_ofLp, ↓reduceIte,
    one_ne_zero, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]

/-- Concrete `U(1)` character superselection witness on `EuclideanSpace ℂ (Fin 2)`:
`circleChargeRep 1 (-1)` is unitary, `e₀` and `e₁` belong to the distinct character sectors
`circlePowChar 1` and `circlePowChar (-1)`, those sectors are orthogonal, and `e₀ + e₁` lies in
no character sector. -/
theorem exists_orthogonal_charSector_circle_fin_two :
    ∃ (ρ : Representation ℂ Circle (EuclideanSpace ℂ (Fin 2)))
      (χ₀ χ₁ : Circle →* ℂ) (e₀ e₁ : EuclideanSpace ℂ (Fin 2)),
      Representation.IsUnitary ρ ∧ χ₀ ≠ χ₁ ∧
        e₀ ∈ charSector ρ χ₀ ∧ e₁ ∈ charSector ρ χ₁ ∧
        charSector ρ χ₀ ⟂ charSector ρ χ₁ ∧
        (∀ χ : Circle →* ℂ, e₀ + e₁ ∉ charSector ρ χ) := by
  let ρ := circleChargeRep 1 (-1)
  let χ₀ := circlePowChar 1
  let χ₁ := circlePowChar (-1)
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hρ : Representation.IsUnitary ρ := isUnitary_circleChargeRep 1 (-1)
  have hχ : χ₀ ≠ χ₁ := fun heq ↦ by
    have hval := DFunLike.congr_fun heq ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩
    change ((Complex.I : ℂ) ^ (1 : ℤ)) = ((Complex.I : ℂ) ^ (-1 : ℤ)) at hval
    rw [zpow_one, zpow_neg_one, Complex.inv_I] at hval
    have him := congrArg Complex.im hval; norm_num at him
  have he₀_mem : e₀ ∈ charSector ρ χ₀ := by
    rw [mem_charSector_iff]; intro z; ext i; fin_cases i <;> simp [ρ, χ₀, e₀]
  have he₁_mem : e₁ ∈ charSector ρ χ₁ := by
    rw [mem_charSector_iff]; intro z; ext i; fin_cases i <;> simp [ρ, χ₁, e₁]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (fun ψ ↦ ψ.ofLp 0) h
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrArg (fun ψ ↦ ψ.ofLp 1) h
  refine ⟨ρ, χ₀, χ₁, e₀, e₁, hρ, hχ, he₀_mem, he₁_mem,
    orthogonal_charSector_of_ne hρ hχ, ?_⟩
  simpa using not_mem_any_charSector_add hχ he₀_mem he₀_ne he₁_mem he₁_ne one_ne_zero one_ne_zero

/-- Exponential scaling representation `t ↦ exp(t) • id` of `Multiplicative ℝ` on
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def realScaleFinTwoRep :
    Representation ℂ (Multiplicative ℝ) (EuclideanSpace ℂ (Fin 2)) where
  toFun t := (Real.exp (Multiplicative.toAdd t) : ℂ) • LinearMap.id
  map_one' := by ext ψ i; simp
  map_mul' _ _ := by ext ψ i; simp [mul_apply_eq_comp, toAdd_mul, Real.exp_add]; ring

lemma realScaleFinTwoRep_def (t : Multiplicative ℝ) :
    realScaleFinTwoRep t = (Real.exp (Multiplicative.toAdd t) : ℂ) • LinearMap.id := (rfl)

@[simp, grind =] lemma realScaleFinTwoRep_apply (t : Multiplicative ℝ)
    (ψ : EuclideanSpace ℂ (Fin 2)) :
    realScaleFinTwoRep t ψ = (Real.exp (Multiplicative.toAdd t) : ℂ) • ψ := (rfl)

/-- Negative witness: `realScaleFinTwoRep` is not a unitary representation on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem not_isUnitary_realScaleFinTwoRep :
    ¬ Representation.IsUnitary realScaleFinTwoRep := fun hunit ↦ by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have hnorm := hunit.norm_map (Multiplicative.ofAdd 1) e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [realScaleFinTwoRep_apply, toAdd_ofAdd, norm_smul, he₀, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le] at hnorm
  linarith [Real.one_lt_exp_iff.mpr zero_lt_one]

end Witnesses

end Superselection

end PaperLib

end
