/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.RingTheory.Finiteness.Projective

/-!
# Scalar Extension, Pushouts, and Continuous-Function Convolution Algebras

This module develops scalar extension, commutative algebra pushouts, finite projective module
splittings, singleton evaluations, and continuous-function base-change equivalences for
additive monoid algebras `AddMonoidAlgebra R₀ W`.

## Main definitions

* `PaperLib.RepresentationTheory.GeometricSatake.satakeRightTensorAlgEquiv`: the right tensor
  base-change `R₀`-algebra equivalence
  `AddMonoidAlgebra R₀ W ⊗[R₀] S₀ ≃ₐ[R₀] AddMonoidAlgebra S₀ W`.
* `PaperLib.RepresentationTheory.GeometricSatake.satakeOverBaseAlgEquiv`: base change of an
  `R₀`-algebra equivalence `Ψ₀ : AddMonoidAlgebra R₀ W ≃ₐ[R₀] A₀` to
  `AddMonoidAlgebra S₀ W ≃ₐ[S₀] S₀ ⊗[R₀] A₀`.
* `PaperLib.RepresentationTheory.GeometricSatake.satakeIsPushoutAlgEquiv`: pushout specialization
  `AddMonoidAlgebra S₀ W ≃ₐ[S₀] A_S` across `Algebra.IsPushout R₀ S₀ A₀ A_S`.
* `PaperLib.RepresentationTheory.GeometricSatake.continuousMapUniqueAlgEquiv`: singleton
  evaluation `R`-algebra equivalence `C(P, A) ≃ₐ[R] A` over `[Unique P]`.
* `PaperLib.RepresentationTheory.GeometricSatake.satakeGeometricPointAlgEquiv`: geometric-point
  equivalence `AddMonoidAlgebra C(P, Λ) W ≃ₐ[Λ] A_k` over a singleton space `P`.
* `PaperLib.RepresentationTheory.GeometricSatake.repContinuousMapAlgEquiv`: continuous-function
  base-change equivalence `AddMonoidAlgebra C(Y, Λ) W ≃ₐ[Λ] A_Λ ⊗[Λ] C(Y, Λ)`.

## Main results

* `PaperLib.RepresentationTheory.GeometricSatake.satakeRightTensorAlgEquiv_tmul`,
  `PaperLib.RepresentationTheory.GeometricSatake.satakeRightTensorAlgEquiv_single_tmul`,
  `PaperLib.RepresentationTheory.GeometricSatake.satakeRightTensorAlgEquiv_symm_single`:
  evaluation formulas for right tensor scalar extension.
* `PaperLib.RepresentationTheory.GeometricSatake.satakeOverBaseAlgEquiv_single`,
  `PaperLib.RepresentationTheory.GeometricSatake.satakeOverBaseAlgEquiv_symm_tmul`,
  `PaperLib.RepresentationTheory.GeometricSatake.satakeOverBaseAlgEquiv_symm_tmul_single`,
  `PaperLib.RepresentationTheory.GeometricSatake.satakeOverBaseAlgEquiv_trans`:
  evaluation and postcomposition functoriality for base-changed equivalences.
* `PaperLib.RepresentationTheory.GeometricSatake.satakeIsPushoutAlgEquiv_single`,
  `PaperLib.RepresentationTheory.GeometricSatake.satakeIsPushoutAlgEquiv_symm_algebraMap_right`,
  `PaperLib.RepresentationTheory.GeometricSatake.satakeIsPushoutAlgEquiv_symm_algebraMap_left`:
  evaluation formulas across `Algebra.IsPushout R₀ S₀ A₀ A_S`.
* `PaperLib.RepresentationTheory.GeometricSatake.finite_and_projective_iff_exists_fin_split`:
  retract characterization of finitely generated projective modules over a semiring.
* `PaperLib.RepresentationTheory.GeometricSatake.continuousMapUniqueAlgEquiv_apply`,
  `PaperLib.RepresentationTheory.GeometricSatake.continuousMapUniqueAlgEquiv_symm_apply`,
  `PaperLib.RepresentationTheory.GeometricSatake.continuousMapUniqueAlgEquiv_toAlgHom`,
  `PaperLib.RepresentationTheory.GeometricSatake.satakeGeometricPointAlgEquiv_single`,
  `PaperLib.RepresentationTheory.GeometricSatake.satakeGeometricPointAlgEquiv_symm_apply`,
  `PaperLib.RepresentationTheory.GeometricSatake.satakeGeometricPointAlgEquiv_symm_single`:
  singleton evaluation and geometric-point specialization identities.
* `PaperLib.RepresentationTheory.GeometricSatake.repContinuousMapAlgEquiv_single`,
  `PaperLib.RepresentationTheory.GeometricSatake.repContinuousMapAlgEquiv_symm_tmul`,
  `PaperLib.RepresentationTheory.GeometricSatake.evalAlgHom_comp_repContinuousMapAlgEquiv`,
  `PaperLib.RepresentationTheory.GeometricSatake.compRightAlgHom_comp_repContinuousMapAlgEquiv`,
  `PaperLib.RepresentationTheory.GeometricSatake.repContinuousMapAlgEquiv_trans_unique`:
  continuous-function base change, stalk evaluation compatibility, continuous pullback naturality,
  and singleton recovery.

## References

* [H. Cartan and S. Eilenberg, *Homological algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Princeton, NJ, Ch. I, §2, MR77480.
* [R. Engelking, *General topology*][engelking1989] (1989), Sigma Series in Pure Mathematics 6, Ch.
  3, §3.4, ISBN 3-88538-006-4, MR1039321.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Elements of Mathematics, Ch. III,
  §§2–3, ISBN 3-540-64243-9, Zbl 0904.00001.

## Tags

additive monoid algebra, base change, pushout, projective module, continuous functions,
geometric Satake
-/

public section

open TensorProduct

namespace PaperLib.RepresentationTheory.GeometricSatake

/-! ### Monoid Convolution Base Change and Commutative Pushouts -/

section ConvolutionBaseChange

variable {R₀ S₀ W : Type*} [CommSemiring R₀] [CommSemiring S₀] [Algebra R₀ S₀] [AddCommMonoid W]

variable (R₀ S₀ W) in
/-- The right tensor base-change `R₀`-algebra equivalence
`AddMonoidAlgebra R₀ W ⊗[R₀] S₀ ≃ₐ[R₀] AddMonoidAlgebra S₀ W`, obtained by composing tensor
symmetry with `AddMonoidAlgebra.scalarTensorEquiv`. -/
noncomputable def satakeRightTensorAlgEquiv :
    AddMonoidAlgebra R₀ W ⊗[R₀] S₀ ≃ₐ[R₀] AddMonoidAlgebra S₀ W :=
  (Algebra.TensorProduct.comm R₀ (AddMonoidAlgebra R₀ W) S₀).trans
    ((AddMonoidAlgebra.scalarTensorEquiv R₀ (M := W) S₀).restrictScalars R₀)

/-- Evaluation of `satakeRightTensorAlgEquiv` on a pure tensor `p ⊗ₜ s`. -/
@[simp, grind =]
theorem satakeRightTensorAlgEquiv_tmul (p : AddMonoidAlgebra R₀ W) (s : S₀) :
    satakeRightTensorAlgEquiv R₀ S₀ W (p ⊗ₜ[R₀] s) =
      s • AddMonoidAlgebra.mapAlgHom W (Algebra.ofId R₀ S₀) p := by
  simp [satakeRightTensorAlgEquiv]

/-- Evaluation of `satakeRightTensorAlgEquiv` on `single μ r ⊗ₜ s`. -/
theorem satakeRightTensorAlgEquiv_single_tmul (μ : W) (r : R₀) (s : S₀) :
    satakeRightTensorAlgEquiv R₀ S₀ W (AddMonoidAlgebra.single μ r ⊗ₜ[R₀] s) =
      AddMonoidAlgebra.single μ (r • s) := by
  simp [Algebra.smul_def, mul_comm]

/-- Inverse evaluation of `satakeRightTensorAlgEquiv` on `single μ s`. -/
@[simp, grind =]
theorem satakeRightTensorAlgEquiv_symm_single (μ : W) (s : S₀) :
    (satakeRightTensorAlgEquiv R₀ S₀ W).symm (AddMonoidAlgebra.single μ s) =
      AddMonoidAlgebra.single μ (1 : R₀) ⊗ₜ[R₀] s := by
  simp [satakeRightTensorAlgEquiv]

section OverBase

variable {A₀ : Type*} [CommSemiring A₀] [Algebra R₀ A₀]

variable (S₀) in
/-- Given an `R₀`-algebra equivalence `Ψ₀ : AddMonoidAlgebra R₀ W ≃ₐ[R₀] A₀`, the base-changed
Satake `S₀`-algebra equivalence `AddMonoidAlgebra S₀ W ≃ₐ[S₀] S₀ ⊗[R₀] A₀`. -/
noncomputable def satakeOverBaseAlgEquiv (Ψ₀ : AddMonoidAlgebra R₀ W ≃ₐ[R₀] A₀) :
    AddMonoidAlgebra S₀ W ≃ₐ[S₀] S₀ ⊗[R₀] A₀ :=
  (AddMonoidAlgebra.scalarTensorEquiv R₀ (M := W) S₀).symm.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl Ψ₀)

/-- Evaluation of `satakeOverBaseAlgEquiv` on a single-term element `single μ s`. -/
@[simp, grind =]
theorem satakeOverBaseAlgEquiv_single (Ψ₀ : AddMonoidAlgebra R₀ W ≃ₐ[R₀] A₀) (μ : W) (s : S₀) :
    satakeOverBaseAlgEquiv S₀ Ψ₀ (AddMonoidAlgebra.single μ s) =
      s ⊗ₜ[R₀] Ψ₀ (AddMonoidAlgebra.single μ 1) := by
  simp [satakeOverBaseAlgEquiv]

/-- Inverse evaluation of `satakeOverBaseAlgEquiv` on a pure tensor `s ⊗ₜ v`. -/
theorem satakeOverBaseAlgEquiv_symm_tmul (Ψ₀ : AddMonoidAlgebra R₀ W ≃ₐ[R₀] A₀) (s : S₀)
    (v : A₀) :
    (satakeOverBaseAlgEquiv S₀ Ψ₀).symm (s ⊗ₜ[R₀] v) =
      s • AddMonoidAlgebra.mapAlgHom W (Algebra.ofId R₀ S₀) (Ψ₀.symm v) := by
  simp [satakeOverBaseAlgEquiv]

/-- Inverse evaluation of `satakeOverBaseAlgEquiv` on `s ⊗ₜ Ψ₀ (single μ r)`. -/
@[simp, grind =]
theorem satakeOverBaseAlgEquiv_symm_tmul_single (Ψ₀ : AddMonoidAlgebra R₀ W ≃ₐ[R₀] A₀) (s : S₀)
    (μ : W) (r : R₀) :
    (satakeOverBaseAlgEquiv S₀ Ψ₀).symm (s ⊗ₜ[R₀] Ψ₀ (AddMonoidAlgebra.single μ r)) =
      AddMonoidAlgebra.single μ (r • s) := by
  simp [satakeOverBaseAlgEquiv_symm_tmul, Algebra.smul_def, mul_comm]

variable (S₀) in
/-- Functoriality of `satakeOverBaseAlgEquiv` under postcomposition with an `R₀`-algebra
equivalence `Ξ : A₀ ≃ₐ[R₀] A₀'`. -/
theorem satakeOverBaseAlgEquiv_trans {A₀' : Type*} [CommSemiring A₀'] [Algebra R₀ A₀']
    (Ψ₀ : AddMonoidAlgebra R₀ W ≃ₐ[R₀] A₀) (Ξ : A₀ ≃ₐ[R₀] A₀') :
    satakeOverBaseAlgEquiv S₀ (Ψ₀.trans Ξ) =
      (satakeOverBaseAlgEquiv S₀ Ψ₀).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl Ξ) := by
  apply AlgEquiv.coe_toAlgHom_injective
  ext μ
  simp

end OverBase

section Pushout

variable (A_S : Type*) {A₀ : Type*} [CommSemiring A₀] [Algebra R₀ A₀] [CommSemiring A_S]
  [Algebra R₀ A_S] [Algebra S₀ A_S] [Algebra A₀ A_S] [IsScalarTower R₀ S₀ A_S]
  [IsScalarTower R₀ A₀ A_S] [Algebra.IsPushout R₀ S₀ A₀ A_S]

variable (S₀) in
/-- Over a commutative algebra pushout square `Algebra.IsPushout R₀ S₀ A₀ A_S`, the pushout Satake
`S₀`-algebra equivalence `AddMonoidAlgebra S₀ W ≃ₐ[S₀] A_S`. -/
noncomputable def satakeIsPushoutAlgEquiv (Ψ₀ : AddMonoidAlgebra R₀ W ≃ₐ[R₀] A₀) :
    AddMonoidAlgebra S₀ W ≃ₐ[S₀] A_S :=
  (satakeOverBaseAlgEquiv S₀ Ψ₀).trans (Algebra.IsPushout.equiv R₀ S₀ A₀ A_S)

/-- Evaluation of `satakeIsPushoutAlgEquiv` on a single-term element `single μ s`. -/
@[simp, grind =]
theorem satakeIsPushoutAlgEquiv_single (Ψ₀ : AddMonoidAlgebra R₀ W ≃ₐ[R₀] A₀) (μ : W) (s : S₀) :
    satakeIsPushoutAlgEquiv S₀ A_S Ψ₀ (AddMonoidAlgebra.single μ s) =
      algebraMap S₀ A_S s * algebraMap A₀ A_S (Ψ₀ (AddMonoidAlgebra.single μ 1)) := by
  simp [satakeIsPushoutAlgEquiv, Algebra.IsPushout.equiv_tmul]

/-- Inverse evaluation of `satakeIsPushoutAlgEquiv` along `algebraMap A₀ A_S`. -/
@[simp, grind =]
theorem satakeIsPushoutAlgEquiv_symm_algebraMap_right (Ψ₀ : AddMonoidAlgebra R₀ W ≃ₐ[R₀] A₀)
    (v : A₀) :
    (satakeIsPushoutAlgEquiv S₀ A_S Ψ₀).symm (algebraMap A₀ A_S v) =
      AddMonoidAlgebra.mapAlgHom W (Algebra.ofId R₀ S₀) (Ψ₀.symm v) := by
  simp [satakeIsPushoutAlgEquiv, Algebra.IsPushout.equiv_symm_algebraMap_right,
    satakeOverBaseAlgEquiv_symm_tmul]

/-- Inverse evaluation of `satakeIsPushoutAlgEquiv` along `algebraMap S₀ A_S`. -/
theorem satakeIsPushoutAlgEquiv_symm_algebraMap_left (Ψ₀ : AddMonoidAlgebra R₀ W ≃ₐ[R₀] A₀)
    (s : S₀) :
    (satakeIsPushoutAlgEquiv S₀ A_S Ψ₀).symm (algebraMap S₀ A_S s) =
      AddMonoidAlgebra.single 0 s := by
  rw [satakeIsPushoutAlgEquiv, AlgEquiv.symm_trans_apply,
    Algebra.IsPushout.equiv_symm_algebraMap_left, satakeOverBaseAlgEquiv_symm_tmul]
  simp [Algebra.smul_def, AddMonoidAlgebra.one_def]

end Pushout

end ConvolutionBaseChange

/-! ### Finite Projective Module Splitting -/

section FiniteProjective

/-- Over any semiring `R`, a left `R`-module `M` is finitely generated and projective if and only
if it is a linear retract of `Fin n → R` for some `n : ℕ`. -/
theorem finite_and_projective_iff_exists_fin_split (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] :
    (Module.Finite R M ∧ Module.Projective R M) ↔
      ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M) (g : M →ₗ[R] (Fin n → R)), f.comp g = LinearMap.id := by
  constructor
  · rintro ⟨_, _⟩
    obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
    exact ⟨n, f, g, hfg⟩
  · rintro ⟨n, f, g, hfg⟩
    have hf : Function.Surjective f :=
      Function.RightInverse.surjective (DFunLike.congr_fun hfg)
    exact ⟨Module.Finite.of_surjective f hf, Module.Projective.of_split g f hfg⟩

end FiniteProjective

/-! ### Singleton Spaces and Continuous-Function Base Change -/

section ContinuousSatake

/-- Over a singleton topological space `P`, point evaluation at `default : P` defines an
`R`-algebra equivalence `C(P, A) ≃ₐ[R] A` for any topological `R`-algebra `A`, with inverse
`ContinuousMap.const P`. -/
def continuousMapUniqueAlgEquiv (P R A : Type*) [TopologicalSpace P] [Unique P] [CommSemiring R]
    [Semiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A] :
    C(P, A) ≃ₐ[R] A where
  toFun f := f default
  invFun a := ContinuousMap.const P a
  left_inv f := by
    ext x
    simp [Unique.eq_default x]
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := by simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `continuousMapUniqueAlgEquiv` at `f : C(P, A)`. -/
@[simp, grind =]
theorem continuousMapUniqueAlgEquiv_apply (P R A : Type*) [TopologicalSpace P] [Unique P]
    [CommSemiring R] [Semiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A]
    (f : C(P, A)) :
    continuousMapUniqueAlgEquiv P R A f = f default := by
  rfl

/-- Inverse evaluation of `continuousMapUniqueAlgEquiv` at `a : A`. -/
@[simp, grind =]
theorem continuousMapUniqueAlgEquiv_symm_apply (P R A : Type*) [TopologicalSpace P] [Unique P]
    [CommSemiring R] [Semiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A]
    (a : A) :
    (continuousMapUniqueAlgEquiv P R A).symm a = ContinuousMap.const P a := by
  rfl

/-- When `A` is commutative, the underlying `R`-algebra homomorphism of
`continuousMapUniqueAlgEquiv` coincides with `ContinuousMap.evalAlgHom R A default`. -/
@[simp]
theorem continuousMapUniqueAlgEquiv_toAlgHom (P R A : Type*) [TopologicalSpace P] [Unique P]
    [CommSemiring R] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
    [IsTopologicalSemiring A] :
    (continuousMapUniqueAlgEquiv P R A).toAlgHom = ContinuousMap.evalAlgHom R A default := by
  rfl

section GeometricPoint

variable (P Λ : Type*) [TopologicalSpace P] [Unique P] [CommSemiring Λ] [TopologicalSpace Λ]
  [IsTopologicalSemiring Λ] {W : Type*} [AddCommMonoid W] {A_k : Type*} [CommSemiring A_k]
  [Algebra Λ A_k]

/-- Over a singleton topological space `P`, the geometric-point Satake `Λ`-algebra equivalence
`AddMonoidAlgebra C(P, Λ) W ≃ₐ[Λ] A_k` induced by `Ψ_pt : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_k`. -/
noncomputable def satakeGeometricPointAlgEquiv (Ψ_pt : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_k) :
    AddMonoidAlgebra C(P, Λ) W ≃ₐ[Λ] A_k :=
  (AddMonoidAlgebra.mapAlgEquiv Λ W (continuousMapUniqueAlgEquiv P Λ Λ)).trans Ψ_pt

/-- Evaluation of `satakeGeometricPointAlgEquiv` on `single μ f`. -/
@[simp, grind =]
theorem satakeGeometricPointAlgEquiv_single (Ψ_pt : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_k) (μ : W)
    (f : C(P, Λ)) :
    satakeGeometricPointAlgEquiv P Λ Ψ_pt (AddMonoidAlgebra.single μ f) =
      Ψ_pt (AddMonoidAlgebra.single μ (f default)) := by
  simp [satakeGeometricPointAlgEquiv]

/-- Inverse evaluation of `satakeGeometricPointAlgEquiv` at `v : A_k`. -/
theorem satakeGeometricPointAlgEquiv_symm_apply (Ψ_pt : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_k)
    (v : A_k) :
    (satakeGeometricPointAlgEquiv P Λ Ψ_pt).symm v =
      AddMonoidAlgebra.mapAlgHom W (continuousMapUniqueAlgEquiv P Λ Λ).symm.toAlgHom
        (Ψ_pt.symm v) := by
  rfl

/-- Inverse evaluation of `satakeGeometricPointAlgEquiv` on `Ψ_pt (single μ c)`. -/
@[simp, grind =]
theorem satakeGeometricPointAlgEquiv_symm_single (Ψ_pt : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_k) (μ : W)
    (c : Λ) :
    (satakeGeometricPointAlgEquiv P Λ Ψ_pt).symm (Ψ_pt (AddMonoidAlgebra.single μ c)) =
      AddMonoidAlgebra.single μ (ContinuousMap.const P c) := by
  simp [satakeGeometricPointAlgEquiv]

end GeometricPoint

section TopologicalBase

variable (Y Λ : Type*) [TopologicalSpace Y] [CommSemiring Λ] [TopologicalSpace Λ]
  [IsTopologicalSemiring Λ] {W : Type*} [AddCommMonoid W] {A_Λ : Type*} [CommSemiring A_Λ]
  [Algebra Λ A_Λ]

/-- For a topological space `Y`, commutative topological semiring `Λ`, and `Λ`-algebra equivalence
`Ψ_Λ : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_Λ`, the continuous-function base-change `Λ`-algebra equivalence
`AddMonoidAlgebra C(Y, Λ) W ≃ₐ[Λ] A_Λ ⊗[Λ] C(Y, Λ)`. -/
noncomputable def repContinuousMapAlgEquiv (Ψ_Λ : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_Λ) :
    AddMonoidAlgebra C(Y, Λ) W ≃ₐ[Λ] A_Λ ⊗[Λ] C(Y, Λ) :=
  (satakeRightTensorAlgEquiv Λ C(Y, Λ) W).symm.trans
    (Algebra.TensorProduct.congr Ψ_Λ AlgEquiv.refl)

/-- Evaluation of `repContinuousMapAlgEquiv` on `single μ f`. -/
@[simp, grind =]
theorem repContinuousMapAlgEquiv_single (Ψ_Λ : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_Λ) (μ : W)
    (f : C(Y, Λ)) :
    repContinuousMapAlgEquiv Y Λ Ψ_Λ (AddMonoidAlgebra.single μ f) =
      Ψ_Λ (AddMonoidAlgebra.single μ 1) ⊗ₜ[Λ] f := by
  simp [repContinuousMapAlgEquiv]

/-- Inverse evaluation of `repContinuousMapAlgEquiv` on a pure tensor `v ⊗ₜ f`. -/
theorem repContinuousMapAlgEquiv_symm_tmul (Ψ_Λ : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_Λ) (v : A_Λ)
    (f : C(Y, Λ)) :
    (repContinuousMapAlgEquiv Y Λ Ψ_Λ).symm (v ⊗ₜ[Λ] f) =
      satakeRightTensorAlgEquiv Λ C(Y, Λ) W (Ψ_Λ.symm v ⊗ₜ[Λ] f) := by
  simp [repContinuousMapAlgEquiv]

/-- Stalk evaluation compatibility of `repContinuousMapAlgEquiv` at any point `x : Y` with
`ContinuousMap.evalAlgHom Λ Λ x` and the right tensor unit `Algebra.TensorProduct.rid`. -/
theorem evalAlgHom_comp_repContinuousMapAlgEquiv (Ψ_Λ : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_Λ)
    (x : Y) :
    ((Algebra.TensorProduct.rid Λ Λ A_Λ).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id Λ A_Λ) (ContinuousMap.evalAlgHom Λ Λ x))).comp
        (repContinuousMapAlgEquiv Y Λ Ψ_Λ).toAlgHom =
      Ψ_Λ.toAlgHom.comp (AddMonoidAlgebra.mapAlgHom W (ContinuousMap.evalAlgHom Λ Λ x)) := by
  ext x₀
  · simp
  · simp [← map_smul]

end TopologicalBase

section PullbackAndRecovery

/-- Continuous pullback naturality of `repContinuousMapAlgEquiv` along any continuous map
`q : C(Y₁, Y₂)`. -/
theorem compRightAlgHom_comp_repContinuousMapAlgEquiv {Y₁ Y₂ : Type*} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] (Λ : Type*) [CommSemiring Λ] [TopologicalSpace Λ]
    [IsTopologicalSemiring Λ] {W : Type*} [AddCommMonoid W] {A_Λ : Type*} [CommSemiring A_Λ]
    [Algebra Λ A_Λ] (Ψ_Λ : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_Λ) (q : C(Y₁, Y₂)) :
    (Algebra.TensorProduct.map (AlgHom.id Λ A_Λ) (ContinuousMap.compRightAlgHom Λ Λ q)).comp
        (repContinuousMapAlgEquiv Y₂ Λ Ψ_Λ).toAlgHom =
      (repContinuousMapAlgEquiv Y₁ Λ Ψ_Λ).toAlgHom.comp
        (AddMonoidAlgebra.mapAlgHom W (ContinuousMap.compRightAlgHom Λ Λ q)) := by
  ext x <;> simp

/-- Singleton recovery: over a singleton topological space `P`, composing `repContinuousMapAlgEquiv`
with `continuousMapUniqueAlgEquiv` and `Algebra.TensorProduct.rid` recovers
`satakeGeometricPointAlgEquiv`. -/
theorem repContinuousMapAlgEquiv_trans_unique (P Λ : Type*) [TopologicalSpace P] [Unique P]
    [CommSemiring Λ] [TopologicalSpace Λ] [IsTopologicalSemiring Λ] {W : Type*} [AddCommMonoid W]
    {A_k : Type*} [CommSemiring A_k] [Algebra Λ A_k]
    (Ψ_pt : AddMonoidAlgebra Λ W ≃ₐ[Λ] A_k) :
    ((repContinuousMapAlgEquiv P Λ Ψ_pt).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl (continuousMapUniqueAlgEquiv P Λ Λ))).trans
        (Algebra.TensorProduct.rid Λ Λ A_k) =
      satakeGeometricPointAlgEquiv P Λ Ψ_pt := by
  apply AlgEquiv.coe_toAlgHom_injective
  ext x₀
  · simp
  · simp [← map_smul]

end PullbackAndRecovery

end ContinuousSatake

end PaperLib.RepresentationTheory.GeometricSatake
