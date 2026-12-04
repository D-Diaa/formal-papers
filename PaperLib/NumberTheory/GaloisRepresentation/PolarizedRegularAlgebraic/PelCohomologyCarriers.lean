/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.KugaSatakeCarriers

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Automorphic Cohomology Bundles and Matsushima Decomposition Carriers

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
`KugaSatakeCarriers`, this module formalizes discrete automorphic cohomology bundles,
Hecke-equivariant Matsushima decomposition, Euler–Poincaré Hecke traces, and concrete
two-component spectral realizations.
-/

public noncomputable section

open scoped DirectSum InnerProductSpace TensorProduct

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

open KugaSatake

namespace PelCohomology

universe u u' v w

/-! ### 3. Discrete Automorphic Cohomology Bundles and Matsushima Decomposition -/

private lemma tensorMap_zero_left {M : Type u} {M₂ : Type v} {N : Type u'}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup N] [Module ℂ N]
    (g : N →ₗ[ℂ] N) : TensorProduct.map (0 : M →ₗ[ℂ] M₂) g = 0 := by
  ext m n
  simp

private lemma tensorMap_add_left {M : Type u} {M₂ : Type v} {N : Type u'}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup N] [Module ℂ N]
    (f₁ f₂ : M →ₗ[ℂ] M₂) (g : N →ₗ[ℂ] N) :
    TensorProduct.map (f₁ + f₂) g = TensorProduct.map f₁ g + TensorProduct.map f₂ g := by
  ext m n
  simp [TensorProduct.add_tmul]

private lemma finiteDimensional_tensor {M : Type u} {N : Type u'}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N] :
    FiniteDimensional ℂ (M ⊗[ℂ] N) :=
  Module.Finite.equiv ((Module.finBasis ℂ M).tensorProduct (Module.finBasis ℂ N)).equivFun.symm

private lemma trace_comp_comm_apply {M : Type u} {N : Type v}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N] (f : N →ₗ[ℂ] M) (g : M →ₗ[ℂ] N) :
    LinearMap.trace ℂ M (f.comp g) = LinearMap.trace ℂ N (g.comp f) :=
  LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ M N) f) g

private lemma trace_pi_lmap {ι : Type v} [Fintype ι] {V : ι → Type u}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (g : ∀ i, V i →ₗ[ℂ] V i) :
    LinearMap.trace ℂ (∀ i, V i) (LinearMap.pi (fun i ↦ (g i).comp (LinearMap.proj i))) =
      ∑ i : ι, LinearMap.trace ℂ (V i) (g i) := by
  classical
  have hdecomp : LinearMap.pi (fun i : ι ↦ (g i).comp (LinearMap.proj i)) =
      ∑ i : ι, (LinearMap.single ℂ V i).comp ((g i).comp (LinearMap.proj i)) := by
    ext x k
    simp
  rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LinearMap.comp_assoc, trace_comp_comm_apply]
  have hid : (LinearMap.proj i).comp ((LinearMap.single ℂ V i).comp (g i)) = g i :=
    LinearMap.ext fun v ↦ by simp
  rw [hid]

private lemma trace_pi_const {W : Type u} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (m : ℕ) (f : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ (Fin m → W) (LinearMap.pi (fun j ↦ f.comp (LinearMap.proj j))) =
      (m : ℂ) * LinearMap.trace ℂ W f := by
  rw [trace_pi_lmap]
  simp

private lemma toFun_lmap_apply {ι : Type v} [Fintype ι]
    {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    {N : ι → Type u'} [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)]
    (g : ∀ i, M i →ₗ[ℂ] N i) (x : ⨁ i, M i) (i : ι) :
    DirectSum.linearEquivFunOnFintype ℂ ι N (DirectSum.lmap g x) i =
      g i (DirectSum.linearEquivFunOnFintype ℂ ι M x i) := by
  classical
  let eM := DirectSum.linearEquivFunOnFintype ℂ ι M
  have hx : x = ∑ j : ι, DirectSum.lof ℂ ι M j (eM x j) := by
    apply eM.injective
    rw [map_sum]
    ext k
    simp [eM]
  conv_lhs => rw [hx]
  rw [map_sum, map_sum]
  simp [eM]

private lemma trace_directSum_lmap {ι : Type v} [Fintype ι] {V : ι → Type u}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (g : ∀ i, V i →ₗ[ℂ] V i) :
    LinearMap.trace ℂ (⨁ i, V i) (DirectSum.lmap g) = ∑ i : ι, LinearMap.trace ℂ (V i) (g i) := by
  classical
  let e : (⨁ i, V i) ≃ₗ[ℂ] (∀ i, V i) := DirectSum.linearEquivFunOnFintype ℂ ι V
  have hconj : e.conj (DirectSum.lmap g) =
      LinearMap.pi (fun i ↦ (g i).comp (LinearMap.proj i)) := by
    refine LinearMap.ext fun f ↦ ?_
    ext i
    change e (DirectSum.lmap g (e.symm f)) i = g i (f i)
    rw [toFun_lmap_apply, e.apply_symm_apply]
  rw [← LinearMap.trace_conj' (DirectSum.lmap g) e, hconj]
  exact trace_pi_lmap g

/-- Discrete automorphic cohomology bundle over a finite spectrum `Spec`, pairing Kuga-Satake
`(𝔤, K_∞)`-cochain complexes `complex π` of multiplicity `mult π` with finite-dimensional
Hecke modules `Hf π` over an associative `ℂ`-algebra `ℋ`. -/
structure AutomorphicCohomologyBundle {Spec : Type v} [Fintype Spec] [DecidableEq Spec]
    (C : Spec → ℕ → Type u) [∀ π q, NormedAddCommGroup (C π q)]
    [∀ π q, InnerProductSpace ℂ (C π q)] [∀ π q, FiniteDimensional ℂ (C π q)]
    (Hf : Spec → Type u') [∀ π, AddCommGroup (Hf π)] [∀ π, Module ℂ (Hf π)]
    [∀ π, FiniteDimensional ℂ (Hf π)] where
  /-- Archimedean `(𝔤, K_∞)`-cochain complex attached to each `π ∈ Spec`. -/
  complex : ∀ π : Spec, HermitianCochainComplex (C π)
  /-- Discrete automorphic multiplicity `m(π) ∈ ℕ`. -/
  mult : Spec → ℕ
  /-- Archimedean Casimir eigenvalue `λ_π ∈ ℝ`. -/
  casimirRep : Spec → ℝ
  /-- Contragredient coefficient Casimir eigenvalue `λ_{ξ^∨} ∈ ℝ`. -/
  casimirCoeffDual : ℝ
  /-- Kuga-Satake Casimir property for each component `π ∈ Spec`. -/
  isKugaSatake : ∀ π : Spec, IsKugaSatakeComplex (complex π) (casimirRep π) casimirCoeffDual
  /-- Common real dimension `N = dim_ℝ 𝔭` of the symmetric space. -/
  topDegree : ℕ
  /-- Uniform top degree across all `π ∈ Spec`. -/
  topDegree_eq : ∀ π : Spec, (complex π).topDegree = topDegree

section Matsushima

variable {Spec : Type v} [Fintype Spec] [DecidableEq Spec]
variable {ℋ : Type w} [Ring ℋ] [Algebra ℂ ℋ]
variable {C : Spec → ℕ → Type u} [∀ π q, NormedAddCommGroup (C π q)]
  [∀ π q, InnerProductSpace ℂ (C π q)] [∀ π q, FiniteDimensional ℂ (C π q)]
variable {Hf : Spec → Type u'} [∀ π, AddCommGroup (Hf π)] [∀ π, Module ℂ (Hf π)]
  [∀ π, FiniteDimensional ℂ (Hf π)] [∀ π, Module ℋ (Hf π)] [∀ π, IsScalarTower ℂ ℋ (Hf π)]

namespace AutomorphicCohomologyBundle

/-- Finite set of cohomological representations `{π ∈ Spec | casimirRep π = casimirCoeffDual}`. -/
def cohFinset (B : AutomorphicCohomologyBundle C Hf) : Finset Spec := by
  classical
  exact Finset.univ.filter (fun π ↦ B.casimirRep π = B.casimirCoeffDual)

/-- Subtype of cohomological representations `π ∈ cohFinset B`. -/
@[expose, reducible] def cohSpec (B : AutomorphicCohomologyBundle C Hf) : Type v := ↥B.cohFinset

/-- Membership characterization for `cohFinset`: `π ∈ B.cohFinset` iff Casimir eigenvalues match. -/
@[simp] theorem mem_cohFinset_iff (B : AutomorphicCohomologyBundle C Hf) (π : Spec) :
    π ∈ B.cohFinset ↔ B.casimirRep π = B.casimirCoeffDual := by
  unfold cohFinset
  simp

/-- Isotypic `(π, q)`-cochain space `Fin (B.mult π) → (C π q ⊗[ℂ] Hf π)`. -/
@[expose, reducible] def isotypicCochain (B : AutomorphicCohomologyBundle C Hf) (π : Spec)
    (q : ℕ) : Type (max u u') := Fin (B.mult π) → (C π q ⊗[ℂ] Hf π)

/-- Predecessor isotypic space `Fin (B.mult π) → (prevSpace (C π) q ⊗[ℂ] Hf π)`. -/
@[expose, reducible] def isotypicPrevCochain (B : AutomorphicCohomologyBundle C Hf) (π : Spec)
    (q : ℕ) : Type (max u u') := Fin (B.mult π) → (prevSpace (C π) q ⊗[ℂ] Hf π)

/-- Total automorphic cochain space `⨁ π : Spec, (Fin (B.mult π) → (C π q ⊗[ℂ] Hf π))`. -/
@[expose, reducible] def totalCochain (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    Type (max v u u') := ⨁ π : Spec, B.isotypicCochain π q

/-- Total predecessor cochain space in degree `q` (`totalCochain B r` when `q = r + 1`). -/
@[expose, reducible] def totalPrevCochain (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    Type (max v u u') := ⨁ π : Spec, B.isotypicPrevCochain π q

/-- `FiniteDimensional ℂ` structure on `B.isotypicCochain π q`. -/
scoped instance instFiniteDimensionalIsotypicCochain
    (B : AutomorphicCohomologyBundle C Hf) (π : Spec) (q : ℕ) :
    FiniteDimensional ℂ (B.isotypicCochain π q) := by
  have _ : FiniteDimensional ℂ (C π q ⊗[ℂ] Hf π) := finiteDimensional_tensor
  exact inferInstanceAs (FiniteDimensional ℂ (Fin (B.mult π) → (C π q ⊗[ℂ] Hf π)))

/-- `FiniteDimensional ℂ` structure on `B.totalCochain q`. -/
scoped instance instFiniteDimensionalTotalCochain
    (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    FiniteDimensional ℂ (B.totalCochain q) :=
  Module.Finite.equiv
    (DirectSum.linearEquivFunOnFintype ℂ Spec (fun π ↦ B.isotypicCochain π q)).symm

/-- Component differential on `B.isotypicCochain π q` acting via `d_π^q ⊗ id`. -/
@[expose] def isotypicDiff (B : AutomorphicCohomologyBundle C Hf) (π : Spec) (q : ℕ) :
    B.isotypicCochain π q →ₗ[ℂ] B.isotypicCochain π (q + 1) :=
  LinearMap.pi (fun j ↦
    (TensorProduct.map ((B.complex π).d q) LinearMap.id).comp (LinearMap.proj j))

/-- Incoming differential on `B.isotypicPrevCochain π q` via `prevDiff_π^q ⊗ id`. -/
@[expose] def isotypicPrevDiff (B : AutomorphicCohomologyBundle C Hf) (π : Spec) (q : ℕ) :
    B.isotypicPrevCochain π q →ₗ[ℂ] B.isotypicCochain π q :=
  LinearMap.pi (fun j ↦
    (TensorProduct.map ((B.complex π).prevDiff q) LinearMap.id).comp (LinearMap.proj j))

/-- Total differential `d_tot^q : totalCochain B q →ₗ[ℂ] totalCochain B (q + 1)`. -/
@[expose] def totalDiff (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    B.totalCochain q →ₗ[ℂ] B.totalCochain (q + 1) :=
  DirectSum.lmap (fun π ↦ B.isotypicDiff π q)

/-- Incoming total differential `totalPrevCochain B q →ₗ[ℂ] totalCochain B q`. -/
@[expose] def totalPrevDiff (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    B.totalPrevCochain q →ₗ[ℂ] B.totalCochain q :=
  DirectSum.lmap (fun π ↦ B.isotypicPrevDiff π q)

/-- Cochain complex relation `totalDiff (q + 1) ∘ totalDiff q = 0`. -/
@[simp] theorem totalDiff_comp_totalDiff (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    (B.totalDiff (q + 1)).comp (B.totalDiff q) = 0 := by
  apply DirectSum.linearMap_ext ℂ
  intro π
  refine LinearMap.ext fun f ↦ ?_
  simp only [totalDiff, LinearMap.comp_apply, DirectSum.lmap_lof, LinearMap.zero_apply]
  suffices h : B.isotypicDiff π (q + 1) (B.isotypicDiff π q f) = 0 by rw [h, map_zero]
  funext j
  change ((TensorProduct.map ((B.complex π).d (q + 1)) LinearMap.id).comp
    (TensorProduct.map ((B.complex π).d q) LinearMap.id)) (f j) = 0
  rw [← TensorProduct.map_comp, (B.complex π).d_comp_d q, LinearMap.id_comp,
    tensorMap_zero_left, LinearMap.zero_apply]

/-- Incoming composition `totalDiff q ∘ totalPrevDiff q = 0` in every degree `q`. -/
@[simp] theorem totalDiff_comp_totalPrevDiff (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    (B.totalDiff q).comp (B.totalPrevDiff q) = 0 := by
  cases q with
  | zero =>
    apply DirectSum.linearMap_ext ℂ
    intro π
    refine LinearMap.ext fun f ↦ ?_
    simp only [totalDiff, totalPrevDiff, LinearMap.comp_apply, DirectSum.lmap_lof,
      LinearMap.zero_apply]
    suffices h : B.isotypicPrevDiff π 0 f = 0 by rw [h, map_zero, map_zero]
    funext j
    change (TensorProduct.map ((B.complex π).prevDiff 0) LinearMap.id) (f j) = 0
    rw [(B.complex π).prevDiff_zero, tensorMap_zero_left, LinearMap.zero_apply]
  | succ r => exact B.totalDiff_comp_totalDiff r

/-- Total cocycle subspace `Z_tot^q(B) = ker(totalDiff B q)`. -/
@[expose] def totalCocycleSubspace (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    Submodule ℂ (B.totalCochain q) := LinearMap.ker (B.totalDiff q)

/-- Total coboundary subspace `B_tot^q(B) = im(totalPrevDiff B q)`. -/
@[expose] def totalCoboundarySubspace (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    Submodule ℂ (B.totalCochain q) := LinearMap.range (B.totalPrevDiff q)

/-- Every total coboundary is a total cocycle. -/
theorem totalCoboundary_le_totalCocycle (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    B.totalCoboundarySubspace q ≤ B.totalCocycleSubspace q := by
  rintro _ ⟨α, rfl⟩
  exact LinearMap.congr_fun (B.totalDiff_comp_totalPrevDiff q) α

/-- `AddCommGroup` structure on `B.totalCocycleSubspace q`. -/
@[reducible] scoped instance instAddCommGroupTotalCocycle
    (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    AddCommGroup ↥(B.totalCocycleSubspace q) :=
  Submodule.addCommGroup (B.totalCocycleSubspace q)

/-- `Module ℂ` structure on `B.totalCocycleSubspace q`. -/
@[reducible] scoped instance instModuleTotalCocycle
    (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    Module ℂ ↥(B.totalCocycleSubspace q) :=
  Submodule.module (B.totalCocycleSubspace q)

/-- Total `q`-th automorphic cohomology space `H_tot^q(B) = Z_tot^q(B) / B_tot^q(B)`. -/
@[expose, reducible] def totalCohomology (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    Type (max v u u') :=
  ↥(B.totalCocycleSubspace q) ⧸
    (B.totalCoboundarySubspace q).comap (B.totalCocycleSubspace q).subtype

/-- `AddCommGroup` structure on `B.totalCohomology q`. -/
@[reducible] scoped instance instAddCommGroupTotalCohomology
    (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    AddCommGroup (B.totalCohomology q) :=
  Submodule.Quotient.addCommGroup _

/-- `Module ℂ` structure on `B.totalCohomology q`. -/
@[reducible] scoped instance instModuleTotalCohomology
    (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    Module ℂ (B.totalCohomology q) :=
  Submodule.Quotient.module _

variable (ℋ) in
/-- `ℂ`-linear endomorphism `T_π : Hf π →ₗ[ℂ] Hf π` induced by a Hecke operator `T ∈ ℋ`. -/
@[expose] def heckeEnd (B : AutomorphicCohomologyBundle C Hf) (π : Spec) (T : ℋ) :
    Hf π →ₗ[ℂ] Hf π :=
  let _ := B
  Algebra.lsmul ℂ ℂ (Hf π) T

/-- Hecke operator `T ∈ ℋ` acting on `B.totalCochain q` via `id ⊗ T_π` on each summand. -/
@[expose] def totalCochainHeckeMap (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) (T : ℋ) :
    B.totalCochain q →ₗ[ℂ] B.totalCochain q :=
  DirectSum.lmap (fun π ↦ LinearMap.pi (fun j ↦
    (TensorProduct.map LinearMap.id (B.heckeEnd ℋ π T)).comp (LinearMap.proj j)))

/-- Hecke operators on `totalPrevCochain B q` acting via `id ⊗ T_π`. -/
@[expose] def totalPrevCochainHeckeMap (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) (T : ℋ) :
    B.totalPrevCochain q →ₗ[ℂ] B.totalPrevCochain q :=
  DirectSum.lmap (fun π ↦ LinearMap.pi (fun j ↦
    (TensorProduct.map LinearMap.id (B.heckeEnd ℋ π T)).comp (LinearMap.proj j)))

/-- Total differentials commute with every Hecke operator `T ∈ ℋ`. -/
theorem totalDiff_comp_heckeMap (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) (T : ℋ) :
    (B.totalDiff q).comp (B.totalCochainHeckeMap q T) =
      (B.totalCochainHeckeMap (q + 1) T).comp (B.totalDiff q) := by
  apply DirectSum.linearMap_ext ℂ
  intro π
  refine LinearMap.ext fun f ↦ ?_
  simp only [totalDiff, totalCochainHeckeMap, LinearMap.comp_apply, DirectSum.lmap_lof]
  congr 1
  funext j
  change ((TensorProduct.map ((B.complex π).d q) LinearMap.id).comp
      (TensorProduct.map LinearMap.id (B.heckeEnd ℋ π T))) (f j) =
    ((TensorProduct.map LinearMap.id (B.heckeEnd ℋ π T)).comp
      (TensorProduct.map ((B.complex π).d q) LinearMap.id)) (f j)
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
    LinearMap.id_comp, LinearMap.comp_id]

/-- Incoming total differentials commute with every Hecke operator `T ∈ ℋ`. -/
theorem totalPrevDiff_comp_heckeMap (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) (T : ℋ) :
    (B.totalPrevDiff q).comp (B.totalPrevCochainHeckeMap q T) =
      (B.totalCochainHeckeMap q T).comp (B.totalPrevDiff q) := by
  apply DirectSum.linearMap_ext ℂ
  intro π
  refine LinearMap.ext fun f ↦ ?_
  simp only [totalPrevDiff, totalPrevCochainHeckeMap, totalCochainHeckeMap,
    LinearMap.comp_apply, DirectSum.lmap_lof]
  congr 1
  funext j
  change ((TensorProduct.map ((B.complex π).prevDiff q) LinearMap.id).comp
      (TensorProduct.map LinearMap.id (B.heckeEnd ℋ π T))) (f j) =
    ((TensorProduct.map LinearMap.id (B.heckeEnd ℋ π T)).comp
      (TensorProduct.map ((B.complex π).prevDiff q) LinearMap.id)) (f j)
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
    LinearMap.id_comp, LinearMap.comp_id]

/-- Induced `ℂ`-linear Hecke operator `H_tot^q(T)` on `B.totalCohomology q`. -/
def totalCohomologyHeckeMap (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) (T : ℋ) :
    B.totalCohomology q →ₗ[ℂ] B.totalCohomology q :=
  let cocycleMap : ↥(B.totalCocycleSubspace q) →ₗ[ℂ] ↥(B.totalCocycleSubspace q) :=
    (B.totalCochainHeckeMap q T).restrict (fun x hx ↦ by
      change B.totalDiff q (B.totalCochainHeckeMap q T x) = 0
      have hcomm := LinearMap.congr_fun (B.totalDiff_comp_heckeMap q T) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
      rw [hcomm, hx, map_zero])
  Submodule.mapQ
    ((B.totalCoboundarySubspace q).comap (B.totalCocycleSubspace q).subtype)
    ((B.totalCoboundarySubspace q).comap (B.totalCocycleSubspace q).subtype) cocycleMap
    (by
      rintro ⟨x, hx⟩ ⟨α, rfl⟩
      exact ⟨B.totalPrevCochainHeckeMap q T α,
        LinearMap.congr_fun (B.totalPrevDiff_comp_heckeMap q T) α⟩)

/-- Matsushima target summand `Fin (B.mult π) → (H^q(C_π) ⊗[ℂ] Hf π)`. -/
@[expose, reducible] def cohTargetComp (B : AutomorphicCohomologyBundle C Hf) (π : Spec) (q : ℕ) :
    Type (max u u') :=
  Fin (B.mult π) → ((B.complex π).cohomology q ⊗[ℂ] Hf π)

/-- `FiniteDimensional ℂ` structure on `B.cohTargetComp π q`. -/
scoped instance instFiniteDimensionalCohTargetComp
    (B : AutomorphicCohomologyBundle C Hf) (π : Spec) (q : ℕ) :
    FiniteDimensional ℂ (B.cohTargetComp π q) := by
  have _ : FiniteDimensional ℂ ((B.complex π).cohomology q ⊗[ℂ] Hf π) := finiteDimensional_tensor
  exact inferInstanceAs (FiniteDimensional ℂ (Fin (B.mult π) → _))

/-- `AddCommGroup` structure on `B.cohTargetComp π q`. -/
@[reducible] scoped instance instAddCommGroupCohTargetComp
    (B : AutomorphicCohomologyBundle C Hf) (π : Spec) (q : ℕ) :
    AddCommGroup (B.cohTargetComp π q) :=
  Pi.addCommGroup

/-- `Module ℂ` structure on `B.cohTargetComp π q`. -/
@[reducible] scoped instance instModuleCohTargetComp
    (B : AutomorphicCohomologyBundle C Hf) (π : Spec) (q : ℕ) :
    Module ℂ (B.cohTargetComp π q) :=
  Pi.module _ _ _

/-- Matsushima target space `⨁ π : B.cohSpec, (Fin (B.mult π) → (H^q(C_π) ⊗[ℂ] Hf π))`. -/
@[expose, reducible] def cohSpecTarget (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    Type (max v u u') := ⨁ π : B.cohSpec, B.cohTargetComp π.1 q

/-- `AddCommGroup` structure on `B.cohSpecTarget q`. -/
@[reducible] scoped instance instAddCommGroupCohSpecTarget
    (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    AddCommGroup (B.cohSpecTarget q) :=
  DirectSum.instAddCommGroup

/-- `Module ℂ` structure on `B.cohSpecTarget q`. -/
@[reducible] scoped instance instModuleCohSpecTarget
    (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    Module ℂ (B.cohSpecTarget q) :=
  DirectSum.instModule

/-- `FiniteDimensional ℂ` structure on `B.cohSpecTarget q`. -/
scoped instance instFiniteDimensionalCohSpecTarget
    (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    FiniteDimensional ℂ (B.cohSpecTarget q) :=
  Module.Finite.equiv
    (DirectSum.linearEquivFunOnFintype ℂ B.cohSpec (fun π ↦ B.cohTargetComp π.1 q)).symm

/-- Hecke operator `T ∈ ℋ` acting on `B.cohSpecTarget q` via `id ⊗ T_π` on each cohomological
component `π ∈ B.cohSpec`. -/
@[expose] def cohSpecHeckeMap (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) (T : ℋ) :
    B.cohSpecTarget q →ₗ[ℂ] B.cohSpecTarget q :=
  DirectSum.lmap (fun π ↦ LinearMap.pi (fun j ↦
    (TensorProduct.map LinearMap.id (B.heckeEnd ℋ π.1 T)).comp (LinearMap.proj j)))

/-- Component isomorphism `isotypicCochain B π q ≃ₗ[ℂ] cohTargetComp B π q` for `π ∈ cohSpec`. -/
def cohIsoCompEquiv (B : AutomorphicCohomologyBundle C Hf) (π : B.cohSpec) (q : ℕ) :
    B.isotypicCochain π.1 q ≃ₗ[ℂ] B.cohTargetComp π.1 q :=
  have _ := B.isKugaSatake π.1
  LinearEquiv.piCongrRight (fun _ ↦ TensorProduct.congr
    (cochainEquivCohomologyOfCasimirEq (B.complex π.1) ((B.mem_cohFinset_iff π.1).mp π.2) q)
    (LinearEquiv.refl ℂ (Hf π.1)))

/-- Cochain-level projection onto `B.cohSpecTarget q`. -/
def cochainProjCohTarget (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    B.totalCochain q →ₗ[ℂ] B.cohSpecTarget q :=
  let toFunSpec := DirectSum.linearEquivFunOnFintype ℂ Spec (fun π ↦ B.isotypicCochain π q)
  let fromFunCoh := (DirectSum.linearEquivFunOnFintype ℂ B.cohSpec
    (fun π ↦ B.cohTargetComp π.1 q)).symm
  let restrictMap : (∀ π : Spec, B.isotypicCochain π q) →ₗ[ℂ]
      (∀ π : B.cohSpec, B.cohTargetComp π.1 q) :=
    LinearMap.pi (fun π : B.cohSpec ↦
      (B.cohIsoCompEquiv π q).toLinearMap.comp (LinearMap.proj π.1))
  fromFunCoh.toLinearMap.comp (restrictMap.comp toFunSpec.toLinearMap)

/-- Cochain-level section lifting `B.cohSpecTarget q` into `B.totalCochain q` by zero outside
`B.cohFinset`. -/
def cohTargetLiftCochain (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    B.cohSpecTarget q →ₗ[ℂ] B.totalCochain q := by
  classical
  let toFunCoh := DirectSum.linearEquivFunOnFintype ℂ B.cohSpec (fun π ↦ B.cohTargetComp π.1 q)
  let fromFunSpec := (DirectSum.linearEquivFunOnFintype ℂ Spec
    (fun π ↦ B.isotypicCochain π q)).symm
  let extendMap : (∀ π : B.cohSpec, B.cohTargetComp π.1 q) →ₗ[ℂ]
      (∀ π : Spec, B.isotypicCochain π q) :=
    LinearMap.pi (fun π : Spec ↦
      if h : π ∈ B.cohFinset then
        (B.cohIsoCompEquiv ⟨π, h⟩ q).symm.toLinearMap.comp
          (LinearMap.proj (R := ℂ) (φ := fun p : B.cohSpec ↦ B.cohTargetComp p.1 q) ⟨π, h⟩)
      else 0)
  exact fromFunSpec.toLinearMap.comp (extendMap.comp toFunCoh.toLinearMap)

/-- `cochainProjCohTarget` vanishes identically on total coboundaries. -/
theorem cochainProjCohTarget_totalPrevDiff (B : AutomorphicCohomologyBundle C Hf)
    (q : ℕ) (α : B.totalPrevCochain q) :
    B.cochainProjCohTarget q (B.totalPrevDiff q α) = 0 := by
  let eCoh := DirectSum.linearEquivFunOnFintype ℂ B.cohSpec (fun π ↦ B.cohTargetComp π.1 q)
  apply eCoh.injective
  ext π j
  simp only [eCoh, cochainProjCohTarget, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.pi_apply, LinearMap.proj_apply, map_zero,
    Pi.zero_apply]
  unfold totalPrevDiff
  rw [toFun_lmap_apply]
  have _ := B.isKugaSatake π.1
  have heq : B.casimirRep π.1 = B.casimirCoeffDual := (B.mem_cohFinset_iff π.1).mp π.2
  have hiso : B.isotypicPrevDiff π.1 q = 0 := by
    unfold isotypicPrevDiff
    rw [prevDiff_eq_zero_of_casimir_eq (B.complex π.1) heq q, tensorMap_zero_left]
    exact LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  rw [hiso, LinearMap.zero_apply, map_zero, Pi.zero_apply]

/-- Every lifted cohomological target class is closed (`totalDiff = 0`). -/
theorem totalDiff_cohTargetLiftCochain (B : AutomorphicCohomologyBundle C Hf)
    (q : ℕ) (y : B.cohSpecTarget q) : B.totalDiff q (B.cohTargetLiftCochain q y) = 0 := by
  classical
  let eNext := DirectSum.linearEquivFunOnFintype ℂ Spec (fun π ↦ B.isotypicCochain π (q + 1))
  apply eNext.injective
  ext π j
  simp only [eNext, map_zero, Pi.zero_apply]
  unfold totalDiff
  rw [toFun_lmap_apply]
  have hval : DirectSum.linearEquivFunOnFintype ℂ Spec (fun p ↦ B.isotypicCochain p q)
      (B.cohTargetLiftCochain q y) π =
      if h : π ∈ B.cohFinset then
        (B.cohIsoCompEquiv ⟨π, h⟩ q).symm
          (DirectSum.linearEquivFunOnFintype ℂ B.cohSpec (fun p ↦ B.cohTargetComp p.1 q) y ⟨π, h⟩)
      else 0 := by
    unfold cohTargetLiftCochain
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.pi_apply]
    by_cases h : π ∈ B.cohFinset
    · simp only [h, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply]
    · simp only [h, ↓reduceDIte, LinearMap.zero_apply]
  rw [hval]
  by_cases h : π ∈ B.cohFinset
  · simp only [h, ↓reduceDIte]
    have _ := B.isKugaSatake π
    have heq : B.casimirRep π = B.casimirCoeffDual := (B.mem_cohFinset_iff π).mp h
    unfold isotypicDiff
    rw [diff_eq_zero_of_casimir_eq (B.complex π) heq q, tensorMap_zero_left]
    simp
  · simp only [h, ↓reduceDIte, map_zero, Pi.zero_apply]

/-- Right-inverse identity `cochainProjCohTarget ∘ cohTargetLiftCochain = id`. -/
theorem proj_lift_id (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) (y : B.cohSpecTarget q) :
    B.cochainProjCohTarget q (B.cohTargetLiftCochain q y) = y := by
  classical
  let eCoh := DirectSum.linearEquivFunOnFintype ℂ B.cohSpec (fun π ↦ B.cohTargetComp π.1 q)
  apply eCoh.injective
  ext ⟨π, hπ⟩ j
  have hlift : DirectSum.linearEquivFunOnFintype ℂ Spec (fun p ↦ B.isotypicCochain p q)
      (B.cohTargetLiftCochain q y) π = (B.cohIsoCompEquiv ⟨π, hπ⟩ q).symm (eCoh y ⟨π, hπ⟩) := by
    unfold cohTargetLiftCochain
    simp only [eCoh, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.pi_apply, hπ, ↓reduceDIte, LinearMap.proj_apply]
  have hproj : eCoh (B.cochainProjCohTarget q (B.cohTargetLiftCochain q y)) ⟨π, hπ⟩ =
      B.cohIsoCompEquiv ⟨π, hπ⟩ q
        (DirectSum.linearEquivFunOnFintype ℂ Spec (fun p ↦ B.isotypicCochain p q)
          (B.cohTargetLiftCochain q y) π) := by
    unfold cochainProjCohTarget
    simp only [eCoh, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.pi_apply, LinearMap.proj_apply]
  rw [hproj, hlift, LinearEquiv.apply_symm_apply]

/-- Every closed total cochain differs from its cohomological projection-lift by a coboundary. -/
theorem sub_lift_proj_mem_coboundary (B : AutomorphicCohomologyBundle C Hf)
    (q : ℕ) (z : B.totalCochain q) (hz : z ∈ B.totalCocycleSubspace q) :
    z - B.cohTargetLiftCochain q (B.cochainProjCohTarget q z) ∈ B.totalCoboundarySubspace q := by
  classical
  let eSpec := DirectSum.linearEquivFunOnFintype ℂ Spec (fun π ↦ B.isotypicCochain π q)
  let ePrev := DirectSum.linearEquivFunOnFintype ℂ Spec (fun π ↦ B.isotypicPrevCochain π q)
  let αFun : ∀ π : Spec, B.isotypicPrevCochain π q := fun π j ↦
    if _ : π ∈ B.cohFinset then 0
    else TensorProduct.map
      (casimirHomotopy (B.complex π) (B.casimirRep π) B.casimirCoeffDual q)
      LinearMap.id (eSpec z π j)
  refine ⟨ePrev.symm αFun, ?_⟩
  apply eSpec.injective
  ext π j
  have hlhs : eSpec (B.totalPrevDiff q (ePrev.symm αFun)) π = B.isotypicPrevDiff π q (αFun π) := by
    unfold totalPrevDiff
    rw [toFun_lmap_apply]
    change B.isotypicPrevDiff π q (ePrev (ePrev.symm αFun) π) = B.isotypicPrevDiff π q (αFun π)
    rw [ePrev.apply_symm_apply]
  rw [hlhs, map_sub, Pi.sub_apply, Pi.sub_apply]
  have hlift : eSpec (B.cohTargetLiftCochain q (B.cochainProjCohTarget q z)) π =
      if π ∈ B.cohFinset then eSpec z π else 0 := by
    unfold cohTargetLiftCochain cochainProjCohTarget
    by_cases h : π ∈ B.cohFinset
    · simp only [eSpec, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearMap.pi_apply, h, ↓reduceDIte, ↓reduceIte, LinearMap.proj_apply,
        LinearEquiv.symm_apply_apply]
    · simp only [eSpec, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearMap.pi_apply, h, ↓reduceDIte, ↓reduceIte, LinearMap.zero_apply]
  rw [hlift]
  by_cases h : π ∈ B.cohFinset
  · have hα : αFun π = 0 := funext fun k ↦ by simp only [αFun, h, ↓reduceDIte, Pi.zero_apply]
    rw [hα, map_zero]
    simp only [h, ↓reduceIte, Pi.zero_apply, sub_self]
  · simp only [h, ↓reduceIte, Pi.zero_apply, sub_zero]
    have _ := B.isKugaSatake π
    have hne : B.casimirRep π ≠ B.casimirCoeffDual := fun heq ↦
      h ((B.mem_cohFinset_iff π).mpr heq)
    have hdz : B.isotypicDiff π q (eSpec z π) j = 0 := by
      have htot : B.totalDiff q z = 0 := hz
      have hfun := congrArg
        (DirectSum.linearEquivFunOnFintype ℂ Spec (fun p ↦ B.isotypicCochain p (q + 1))) htot
      rw [map_zero] at hfun
      have hπ := congrFun (congrFun hfun π) j
      unfold totalDiff at hπ
      rw [toFun_lmap_apply] at hπ
      exact hπ
    change (TensorProduct.map ((B.complex π).prevDiff q) LinearMap.id) (αFun π j) = eSpec z π j
    simp only [αFun, h, ↓reduceDIte]
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
    have htensor : TensorProduct.map
        ((casimirHomotopy (B.complex π) (B.casimirRep π) B.casimirCoeffDual (q + 1)).comp
          ((B.complex π).d q)) (LinearMap.id : Hf π →ₗ[ℂ] Hf π) +
      TensorProduct.map (((B.complex π).prevDiff q).comp
        (casimirHomotopy (B.complex π) (B.casimirRep π) B.casimirCoeffDual q))
        (LinearMap.id : Hf π →ₗ[ℂ] Hf π) = LinearMap.id := by
      rw [← tensorMap_add_left, casimirHomotopy_spec (B.complex π) hne q, TensorProduct.map_id]
    have happ := LinearMap.congr_fun htensor (eSpec z π j)
    simp only [LinearMap.add_apply, LinearMap.id_apply] at happ
    have hfirst : TensorProduct.map
        ((casimirHomotopy (B.complex π) (B.casimirRep π) B.casimirCoeffDual (q + 1)).comp
          ((B.complex π).d q)) (LinearMap.id : Hf π →ₗ[ℂ] Hf π) (eSpec z π j) = 0 := by
      rw [← LinearMap.id_comp (LinearMap.id : Hf π →ₗ[ℂ] Hf π), TensorProduct.map_comp,
        LinearMap.comp_apply]
      change TensorProduct.map
        (casimirHomotopy (B.complex π) (B.casimirRep π) B.casimirCoeffDual (q + 1))
        LinearMap.id (B.isotypicDiff π q (eSpec z π) j) = 0
      rw [hdz, map_zero]
    rw [hfirst, zero_add] at happ
    exact happ

/-- Matsushima's canonical `ℂ`-linear isomorphism identifying `H_tot^q(B)` with the direct sum
restricted strictly to cohomological representations (`casimirRep π = casimirCoeffDual`):
`H_tot^q(B) ≃ₗ[ℂ] ⨁ π : B.cohSpec, (Fin (B.mult π) → (H^q(C_π) ⊗[ℂ] Hf π))`. -/
def matsushimaCohomologyEquiv (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    B.totalCohomology q ≃ₗ[ℂ] B.cohSpecTarget q :=
  let cobSub := (B.totalCoboundarySubspace q).comap (B.totalCocycleSubspace q).subtype
  let fwd : B.totalCohomology q →ₗ[ℂ] B.cohSpecTarget q :=
    Submodule.liftQ cobSub ((B.cochainProjCohTarget q).comp (B.totalCocycleSubspace q).subtype)
      (by
        rintro ⟨z, hz⟩ ⟨α, rfl⟩
        exact B.cochainProjCohTarget_totalPrevDiff q α)
  let bwd : B.cohSpecTarget q →ₗ[ℂ] B.totalCohomology q :=
    (Submodule.mkQ cobSub).comp
      ((B.cohTargetLiftCochain q).codRestrict (B.totalCocycleSubspace q)
        (B.totalDiff_cohTargetLiftCochain q))
  { toFun := fwd
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    invFun := bwd
    left_inv := fun x ↦ by
      rcases Submodule.Quotient.mk_surjective cobSub x with ⟨⟨z, hz⟩, rfl⟩
      have hmk : bwd (fwd (Submodule.Quotient.mk ⟨z, hz⟩)) =
          Submodule.Quotient.mk ⟨B.cohTargetLiftCochain q (B.cochainProjCohTarget q z),
            B.totalDiff_cohTargetLiftCochain q (B.cochainProjCohTarget q z)⟩ := rfl
      rw [hmk, Submodule.Quotient.eq]
      change (B.cohTargetLiftCochain q (B.cochainProjCohTarget q z) - z) ∈
        B.totalCoboundarySubspace q
      rw [← neg_sub]
      exact Submodule.neg_mem _ (B.sub_lift_proj_mem_coboundary q z hz)
    right_inv := fun y ↦ B.proj_lift_id q y }

/-- Hecke equivariance of Matsushima's isomorphism: for every `T ∈ ℋ`,
`matsushimaCohomologyEquiv q ∘ H_tot^q(T) = cohSpecHeckeMap q T ∘ matsushimaCohomologyEquiv q`. -/
theorem matsushimaCohomologyEquiv_hecke_equivariant
    (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) (T : ℋ) :
    (B.matsushimaCohomologyEquiv q).toLinearMap.comp (B.totalCohomologyHeckeMap q T) =
      (B.cohSpecHeckeMap q T).comp (B.matsushimaCohomologyEquiv q).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨z, hz⟩, rfl⟩
  let eCoh := DirectSum.linearEquivFunOnFintype ℂ B.cohSpec (fun π ↦ B.cohTargetComp π.1 q)
  apply eCoh.injective
  ext π j
  have hrhs : eCoh (B.cohSpecHeckeMap q T (B.matsushimaCohomologyEquiv q
      (Submodule.Quotient.mk ⟨z, hz⟩))) π =
      LinearMap.pi (fun k ↦ (TensorProduct.map LinearMap.id (B.heckeEnd ℋ π.1 T)).comp
        (LinearMap.proj k))
        (eCoh (B.matsushimaCohomologyEquiv q (Submodule.Quotient.mk ⟨z, hz⟩)) π) := by
    unfold cohSpecHeckeMap
    exact toFun_lmap_apply _ _ π
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hrhs]
  have hlhs1 : eCoh (B.matsushimaCohomologyEquiv q
      (B.totalCohomologyHeckeMap q T (Submodule.Quotient.mk ⟨z, hz⟩))) π =
      B.cohIsoCompEquiv π q
        (DirectSum.linearEquivFunOnFintype ℂ Spec _ (B.totalCochainHeckeMap q T z) π.1) := by
    change eCoh (B.cochainProjCohTarget q (B.totalCochainHeckeMap q T z)) π = _
    unfold cochainProjCohTarget
    simp only [eCoh, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.pi_apply, LinearMap.proj_apply]
  have hlhs2 : eCoh (B.matsushimaCohomologyEquiv q (Submodule.Quotient.mk ⟨z, hz⟩)) π =
      B.cohIsoCompEquiv π q (DirectSum.linearEquivFunOnFintype ℂ Spec _ z π.1) := by
    change eCoh (B.cochainProjCohTarget q z) π = _
    unfold cochainProjCohTarget
    simp only [eCoh, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.pi_apply, LinearMap.proj_apply]
  rw [hlhs1, hlhs2]
  change B.cohIsoCompEquiv π q
      (DirectSum.linearEquivFunOnFintype ℂ Spec _ (B.totalCochainHeckeMap q T z) π.1) j =
    (TensorProduct.map LinearMap.id (B.heckeEnd ℋ π.1 T))
      (B.cohIsoCompEquiv π q (DirectSum.linearEquivFunOnFintype ℂ Spec _ z π.1) j)
  unfold totalCochainHeckeMap
  rw [toFun_lmap_apply]
  let eqv := (have _ := B.isKugaSatake π.1
    cochainEquivCohomologyOfCasimirEq (B.complex π.1) ((B.mem_cohFinset_iff π.1).mp π.2) q)
  have hcomm : (TensorProduct.congr eqv (LinearEquiv.refl ℂ (Hf π.1))).toLinearMap.comp
      (TensorProduct.map LinearMap.id (B.heckeEnd ℋ π.1 T)) =
    (TensorProduct.map LinearMap.id (B.heckeEnd ℋ π.1 T)).comp
      (TensorProduct.congr eqv (LinearEquiv.refl ℂ (Hf π.1))).toLinearMap := by
    ext c h
    simp
  exact LinearMap.congr_fun hcomm (DirectSum.linearEquivFunOnFintype ℂ Spec _ z π.1 j)

/-- Conjugation form of Matsushima Hecke equivariance. -/
theorem matsushimaCohomologyEquiv_conj_hecke (B : AutomorphicCohomologyBundle C Hf)
    (q : ℕ) (T : ℋ) :
    (B.matsushimaCohomologyEquiv q).conj (B.totalCohomologyHeckeMap q T) =
      B.cohSpecHeckeMap q T := by
  refine LinearMap.ext fun y ↦ ?_
  rw [LinearEquiv.conj_apply]
  have heq := LinearMap.congr_fun (B.matsushimaCohomologyEquiv_hecke_equivariant q T)
    ((B.matsushimaCohomologyEquiv q).symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at heq
  exact heq

/-- Cochain-level Matsushima isomorphism identifying `H_tot^q(B)` directly with
`⨁ π : B.cohSpec, (Fin (B.mult π) → (C π q ⊗[ℂ] Hf π))`. -/
def matsushimaCochainEquiv (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) :
    B.totalCohomology q ≃ₗ[ℂ]
      ⨁ π : B.cohSpec, (Fin (B.mult π.1) → (C π.1 q ⊗[ℂ] Hf π.1)) :=
  let toFunCoh := DirectSum.linearEquivFunOnFintype ℂ B.cohSpec (fun π ↦ B.cohTargetComp π.1 q)
  let fromFunCochain := (DirectSum.linearEquivFunOnFintype ℂ B.cohSpec
    (fun π ↦ B.isotypicCochain π.1 q)).symm
  (B.matsushimaCohomologyEquiv q).trans (toFunCoh.trans
    ((LinearEquiv.piCongrRight (fun π ↦ (B.cohIsoCompEquiv π q).symm)).trans fromFunCochain))

/-- Matsushima degree-`q` Hecke trace formula:
`tr(H_tot^q(T)) = ∑_{π ∈ cohFinset} m(π) · finrank(H^q(C_π)) · tr(T | Hf π)`. -/
theorem trace_totalCohomologyHeckeMap (B : AutomorphicCohomologyBundle C Hf) (q : ℕ) (T : ℋ) :
    LinearMap.trace ℂ (B.totalCohomology q) (B.totalCohomologyHeckeMap q T) =
      ∑ π ∈ B.cohFinset, (B.mult π : ℂ) * (Module.finrank ℂ ((B.complex π).cohomology q) : ℂ) *
        LinearMap.trace ℂ (Hf π) (B.heckeEnd ℋ π T) := by
  rw [← LinearMap.trace_conj' (B.totalCohomologyHeckeMap q T) (B.matsushimaCohomologyEquiv q),
    B.matsushimaCohomologyEquiv_conj_hecke q T]
  unfold cohSpecHeckeMap
  rw [trace_directSum_lmap]
  have hsum : (∑ π : B.cohSpec, LinearMap.trace ℂ (B.cohTargetComp π.1 q)
        (LinearMap.pi (fun j ↦
          (TensorProduct.map LinearMap.id (B.heckeEnd ℋ π.1 T)).comp (LinearMap.proj j)))) =
      ∑ π : B.cohSpec, (B.mult π.1 : ℂ) * (Module.finrank ℂ ((B.complex π.1).cohomology q) : ℂ) *
        LinearMap.trace ℂ (Hf π.1) (B.heckeEnd ℋ π.1 T) := by
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have _ : FiniteDimensional ℂ ((B.complex π.1).cohomology q ⊗[ℂ] Hf π.1) :=
      finiteDimensional_tensor
    rw [trace_pi_const, LinearMap.trace_tensorProduct', LinearMap.trace_id, mul_assoc]
  rw [hsum]
  exact Finset.sum_coe_sort B.cohFinset (fun π ↦
    (B.mult π : ℂ) * (Module.finrank ℂ ((B.complex π).cohomology q) : ℂ) *
      LinearMap.trace ℂ (Hf π) (B.heckeEnd ℋ π T))

/-- Alternating Euler-Poincaré Hecke trace `∑_{q=0}^N (-1)^q tr(H_tot^q(T))`. -/
@[expose] def eulerPoincareHeckeTrace (B : AutomorphicCohomologyBundle C Hf) (T : ℋ) : ℂ :=
  ∑ q ∈ Finset.range (B.topDegree + 1),
    (-1 : ℂ) ^ q * LinearMap.trace ℂ (B.totalCohomology q) (B.totalCohomologyHeckeMap q T)

/-- Matsushima alternating Euler-Poincaré Hecke trace formula over `cohFinset`:
`∑_q (-1)^q tr(H_tot^q(T)) = ∑_{π ∈ cohFinset} m(π) · epChar(C_π) · tr(T | Hf π)`. -/
theorem eulerPoincareHeckeTrace_eq_cohFinset_sum (B : AutomorphicCohomologyBundle C Hf) (T : ℋ) :
    B.eulerPoincareHeckeTrace T = ∑ π ∈ B.cohFinset,
      (B.mult π : ℂ) * (((B.complex π).cochainEulerChar : ℤ) : ℂ) *
        LinearMap.trace ℂ (Hf π) (B.heckeEnd ℋ π T) := by
  unfold eulerPoincareHeckeTrace
  simp_rw [B.trace_totalCohomologyHeckeMap _ T, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hep : (((B.complex π).cochainEulerChar : ℤ) : ℂ) = ∑ q ∈ Finset.range (B.topDegree + 1),
      (-1 : ℂ) ^ q * (Module.finrank ℂ ((B.complex π).cohomology q) : ℂ) := by
    rw [← (B.complex π).cohomologyEulerChar_eq_cochainEulerChar,
      HermitianCochainComplex.cohomologyEulerChar_def, B.topDegree_eq π]
    push_cast
    rfl
  rw [hep, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Full-spectrum Euler-Poincaré Hecke trace identity: extending the sum from `cohFinset` to all
`π ∈ Spec` preserves the alternating trace since `cochainEulerChar = 0` outside `cohFinset`. -/
theorem eulerPoincareHeckeTrace_eq_univ_sum (B : AutomorphicCohomologyBundle C Hf) (T : ℋ) :
    B.eulerPoincareHeckeTrace T = ∑ π : Spec,
      (B.mult π : ℂ) * (((B.complex π).cochainEulerChar : ℤ) : ℂ) *
        LinearMap.trace ℂ (Hf π) (B.heckeEnd ℋ π T) := by
  classical
  rw [B.eulerPoincareHeckeTrace_eq_cohFinset_sum T]
  refine Finset.sum_subset (Finset.subset_univ B.cohFinset) fun π _ hnot ↦ ?_
  have _ := B.isKugaSatake π
  have hne : B.casimirRep π ≠ B.casimirCoeffDual := fun heq ↦
    hnot ((B.mem_cohFinset_iff π).mpr heq)
  rw [cochainEulerChar_eq_zero_of_casimir_ne (B.complex π) hne]
  simp

end AutomorphicCohomologyBundle

end Matsushima

open scoped AutomorphicCohomologyBundle

/-! ### 4. Concrete Circle-Fourier and Two-Component Spectral Realizations -/

/-- Cochain spaces of the compact circle `U(1)` relative Lie complex (`ℂ` in degrees `0, 1`). -/
@[expose, reducible] def circleCochain : ℕ → Type
  | 0 => ℂ
  | 1 => ℂ
  | _ + 2 => ↥(⊥ : Submodule ℂ ℂ)

/-- `NormedAddCommGroup` instance on `circleCochain q`. -/
instance instNormedAddCommGroupCircleCochain :
    ∀ q, NormedAddCommGroup (circleCochain q)
  | 0 => inferInstanceAs (NormedAddCommGroup ℂ)
  | 1 => inferInstanceAs (NormedAddCommGroup ℂ)
  | _ + 2 => inferInstanceAs (NormedAddCommGroup ↥(⊥ : Submodule ℂ ℂ))

/-- `InnerProductSpace ℂ` instance on `circleCochain q`. -/
instance instInnerProductSpaceCircleCochain :
    ∀ q, InnerProductSpace ℂ (circleCochain q)
  | 0 => inferInstanceAs (InnerProductSpace ℂ ℂ)
  | 1 => inferInstanceAs (InnerProductSpace ℂ ℂ)
  | _ + 2 => inferInstanceAs (InnerProductSpace ℂ ↥(⊥ : Submodule ℂ ℂ))

/-- `FiniteDimensional ℂ` instance on `circleCochain q`. -/
instance instFiniteDimensionalCircleCochain : ∀ q, FiniteDimensional ℂ (circleCochain q)
  | 0 => inferInstanceAs (FiniteDimensional ℂ ℂ)
  | 1 => inferInstanceAs (FiniteDimensional ℂ ℂ)
  | _ + 2 => inferInstanceAs (FiniteDimensional ℂ ↥(⊥ : Submodule ℂ ℂ))

/-- Explicit `U(1)` Fourier-mode `(𝔤, K_∞)`-cochain complex `C^•(𝔲(1), {1}; V_n ⊗ W_k)` with
differential `d^0(z) = i(n + k) z` and top degree `1`. -/
@[expose] def circleFourierComplex (n k : ℤ) : HermitianCochainComplex circleCochain where
  d
    | 0 => (Complex.I * ((n + k : ℤ) : ℂ)) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    | 1 => (0 : ℂ →ₗ[ℂ] ↥(⊥ : Submodule ℂ ℂ))
    | _ + 2 => (0 : ↥(⊥ : Submodule ℂ ℂ) →ₗ[ℂ] ↥(⊥ : Submodule ℂ ℂ))
  d_comp_d
    | 0 => Subsingleton.elim _ _
    | 1 => Subsingleton.elim _ _
    | _ + 2 => Subsingleton.elim _ _
  topDegree := 1
  vanish_above q hq := match q with
    | 0 => by omega
    | 1 => by omega
    | _ + 2 => inferInstanceAs (Subsingleton ↥(⊥ : Submodule ℂ ℂ))

private lemma adjoint_smul_id_complex (c : ℂ) :
    LinearMap.adjoint (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) =
      (starRingEnd ℂ c) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
  rw [map_smulₛₗ, LinearMap.adjoint_id]

/-- `circleFourierComplex n k` satisfies the Kuga-Satake Casimir identity with Laplacian scalar
`(n + k)^2` (`casimirRep = -(n + k)^2`, `casimirCoeffDual = 0`). -/
instance instIsKugaSatakeCircleFourier (n k : ℤ) :
    IsKugaSatakeComplex (circleFourierComplex n k) (-(((n + k : ℤ) : ℝ) ^ 2)) 0 where
  hodgeLaplacian_eq_casimir_smul q := by
    let α : ℂ := Complex.I * ((n + k : ℤ) : ℂ)
    have hscalar : (starRingEnd ℂ α) * α = (((0 : ℝ) - (-(((n + k : ℤ) : ℝ) ^ 2)) : ℝ) : ℂ) := by
      simp only [α, map_mul, Complex.conj_I, map_intCast, sub_neg_eq_add, zero_add]
      push_cast
      have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      linear_combination ((n : ℂ) + (k : ℂ)) ^ 2 * hI
    match q with
    | 0 =>
      refine LinearMap.ext fun z ↦ ?_
      have h0 : (circleFourierComplex n k).hodgeLaplacian 0 =
          (LinearMap.adjoint (α • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))).comp
            (α • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) := by
        unfold HermitianCochainComplex.hodgeLaplacian HermitianCochainComplex.upLaplacian
        rw [HermitianCochainComplex.downLaplacian_zero, add_zero]
        rfl
      rw [h0, adjoint_smul_id_complex]
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hscalar]
    | 1 =>
      refine LinearMap.ext fun z ↦ ?_
      have hup : (circleFourierComplex n k).upLaplacian 1 = 0 :=
        LinearMap.comp_zero (LinearMap.adjoint (0 : ℂ →ₗ[ℂ] ↥(⊥ : Submodule ℂ ℂ)))
      have hdown : (circleFourierComplex n k).downLaplacian 1 =
          (α • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).comp
            (LinearMap.adjoint (α • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))) := rfl
      unfold HermitianCochainComplex.hodgeLaplacian
      rw [hup, zero_add, hdown, adjoint_smul_id_complex]
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
      rw [mul_comm, hscalar]
    | _ + 2 => exact Subsingleton.elim _ _

/-- Cochain spaces concentrated in middle degree `q = 1` (`EuclideanSpace ℂ (Fin 2)`). -/
@[expose, reducible] def middleDegCochain : ℕ → Type
  | 0 => ↥(⊥ : Submodule ℂ ℂ)
  | 1 => EuclideanSpace ℂ (Fin 2)
  | _ + 2 => ↥(⊥ : Submodule ℂ ℂ)

/-- `NormedAddCommGroup` instance on `middleDegCochain q`. -/
instance instNormedAddCommGroupMiddleDeg : ∀ q, NormedAddCommGroup (middleDegCochain q)
  | 0 => inferInstanceAs (NormedAddCommGroup ↥(⊥ : Submodule ℂ ℂ))
  | 1 => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 2)))
  | _ + 2 => inferInstanceAs (NormedAddCommGroup ↥(⊥ : Submodule ℂ ℂ))

/-- `InnerProductSpace ℂ` instance on `middleDegCochain q`. -/
instance instInnerProductSpaceMiddleDeg : ∀ q, InnerProductSpace ℂ (middleDegCochain q)
  | 0 => inferInstanceAs (InnerProductSpace ℂ ↥(⊥ : Submodule ℂ ℂ))
  | 1 => inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 2)))
  | _ + 2 => inferInstanceAs (InnerProductSpace ℂ ↥(⊥ : Submodule ℂ ℂ))

/-- `FiniteDimensional ℂ` instance on `middleDegCochain q`. -/
instance instFiniteDimensionalMiddleDeg : ∀ q, FiniteDimensional ℂ (middleDegCochain q)
  | 0 => inferInstanceAs (FiniteDimensional ℂ ↥(⊥ : Submodule ℂ ℂ))
  | 1 => inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 2)))
  | _ + 2 => inferInstanceAs (FiniteDimensional ℂ ↥(⊥ : Submodule ℂ ℂ))

/-- Cochain family for the 2-component automorphic cohomology realization. -/
@[expose, reducible] def twoCompCochain : Fin 2 → ℕ → Type
  | 0 => middleDegCochain
  | 1 => circleCochain

/-- `NormedAddCommGroup` instance on `twoCompCochain π q`. -/
instance instNormedAddCommGroupTwoComp : ∀ π q, NormedAddCommGroup (twoCompCochain π q)
  | 0 => instNormedAddCommGroupMiddleDeg
  | 1 => instNormedAddCommGroupCircleCochain

/-- `InnerProductSpace ℂ` instance on `twoCompCochain π q`. -/
instance instInnerProductSpaceTwoComp : ∀ π q, InnerProductSpace ℂ (twoCompCochain π q)
  | 0 => instInnerProductSpaceMiddleDeg
  | 1 => instInnerProductSpaceCircleCochain

/-- `FiniteDimensional ℂ` instance on `twoCompCochain π q`. -/
instance instFiniteDimensionalTwoComp : ∀ π q, FiniteDimensional ℂ (twoCompCochain π q)
  | 0 => instFiniteDimensionalMiddleDeg
  | 1 => instFiniteDimensionalCircleCochain

/-- Cohomological middle-degree Hermitian cochain complex (`topDegree = 2`, `d = 0`). -/
@[expose] def middleDegComplex : HermitianCochainComplex middleDegCochain where
  d _ := 0
  d_comp_d _ := LinearMap.comp_zero _
  topDegree := 2
  vanish_above q hq := match q with
    | 0 => by omega
    | 1 => by omega
    | 2 => by omega
    | _ + 3 => inferInstanceAs (Subsingleton ↥(⊥ : Submodule ℂ ℂ))

/-- `middleDegComplex` satisfies `IsKugaSatakeComplex` with matching Casimir `1 = 1`. -/
instance instIsKugaSatakeMiddleDeg : IsKugaSatakeComplex middleDegComplex 1 1 where
  hodgeLaplacian_eq_casimir_smul q := by
    rw [sub_self, Complex.ofReal_zero, zero_smul]
    have hup : middleDegComplex.upLaplacian q = 0 := by
      rw [HermitianCochainComplex.upLaplacian_def]
      exact LinearMap.comp_zero _
    have hdown : middleDegComplex.downLaplacian q = 0 := by
      cases q with
      | zero => exact middleDegComplex.downLaplacian_zero
      | succ r =>
        rw [HermitianCochainComplex.downLaplacian_def]
        change (0 : middleDegCochain r →ₗ[ℂ] middleDegCochain (r + 1)).comp _ = 0
        exact LinearMap.zero_comp _
    rw [HermitianCochainComplex.hodgeLaplacian_def, hup, hdown, add_zero]

/-- Non-cohomological top-degree-`2` complex with `d^0(z) = 2 i z` and `Δ = 4 • id`. -/
@[expose] def nonCohTop2Complex : HermitianCochainComplex circleCochain where
  d := (circleFourierComplex 1 1).d
  d_comp_d := (circleFourierComplex 1 1).d_comp_d
  topDegree := 2
  vanish_above q hq := match q with
    | 0 => by omega
    | 1 => by omega
    | 2 => by omega
    | _ + 3 => inferInstanceAs (Subsingleton ↥(⊥ : Submodule ℂ ℂ))

/-- `nonCohTop2Complex` satisfies `IsKugaSatakeComplex` with `casimirRep = -3` and `casimir = 1`. -/
instance instIsKugaSatakeNonCohTop2 : IsKugaSatakeComplex nonCohTop2Complex (-3) 1 where
  hodgeLaplacian_eq_casimir_smul q := by
    have hbase := (inferInstance : IsKugaSatakeComplex (circleFourierComplex 1 1)
      (-(((1 + 1 : ℤ) : ℝ) ^ 2)) 0).hodgeLaplacian_eq_casimir_smul q
    have hnum : ((1 - (-3) : ℝ) : ℂ) = (((0 : ℝ) - (-(((1 + 1 : ℤ) : ℝ) ^ 2)) : ℝ) : ℂ) := by
      norm_num
    rw [HermitianCochainComplex.hodgeLaplacian_congr (rfl : nonCohTop2Complex.d = _), hnum]
    exact hbase

/-- Explicit 2-component automorphic cohomology bundle (`m(π₀) = 2` cohomological in middle degree
`q = 1`, `m(π₁) = 3` non-cohomological with `λ₁ = -3 ≠ 1`) over Hecke modules `Fin 2 → ℂ`. -/
@[expose] def twoCompBundle :
    AutomorphicCohomologyBundle twoCompCochain (fun _ : Fin 2 ↦ Fin 2 → ℂ) where
  complex
    | 0 => middleDegComplex
    | 1 => nonCohTop2Complex
  mult
    | 0 => 2
    | 1 => 3
  casimirRep
    | 0 => 1
    | 1 => -3
  casimirCoeffDual := 1
  isKugaSatake
    | 0 => instIsKugaSatakeMiddleDeg
    | 1 => instIsKugaSatakeNonCohTop2
  topDegree := 2
  topDegree_eq
    | 0 => rfl
    | 1 => rfl

/-- Explicit non-scalar `2 × 2` Hecke operator `Matrix.of ![![3, 1], ![2, 5]]` of trace `8`. -/
@[expose] def twoCompHeckeMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3, 1], ![2, 5]]

private lemma trace_heckeEnd_matrix (M : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (Algebra.lsmul ℂ ℂ (Fin 2 → ℂ) M) = M.trace := by
  have hlsmul : Algebra.lsmul ℂ ℂ (Fin 2 → ℂ) M = Matrix.mulVecLin M := rfl
  rw [hlsmul, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2))]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct]

private lemma twoCompHeckeMat_trace : twoCompHeckeMat.trace = 8 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, twoCompHeckeMat,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma twoCompBundle_cohFinset_eq : twoCompBundle.cohFinset = {0} := by
  ext i
  rw [twoCompBundle.mem_cohFinset_iff]
  fin_cases i
  · simp [twoCompBundle]
  · change (-3 : ℝ) = 1 ↔ (1 : Fin 2) ∈ ({0} : Finset (Fin 2))
    simp only [Finset.mem_singleton, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, iff_false]
    norm_num

/-- In middle degree `q = 1`, Matsushima's trace formula filters out `π₁` (`m = 3`) completely and
evaluates `tr(H_tot^1(T)) = 2 · 2 · 8 = 32` for `twoCompBundle` and `twoCompHeckeMat`. -/
theorem twoCompBundle_trace_middle_degree :
    LinearMap.trace ℂ (twoCompBundle.totalCohomology 1)
      (twoCompBundle.totalCohomologyHeckeMap (ℋ := Matrix (Fin 2) (Fin 2) ℂ)
        1 twoCompHeckeMat) = 32 := by
  rw [twoCompBundle.trace_totalCohomologyHeckeMap 1 twoCompHeckeMat, twoCompBundle_cohFinset_eq,
    Finset.sum_singleton]
  have hfin : Module.finrank ℂ (middleDegComplex.cohomology 1) = 2 := by
    rw [finrank_cohomology_eq_finrank_cochain_of_casimir_eq middleDegComplex (rfl : (1 : ℝ) = 1) 1]
    change Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2
    simp
  have htr : LinearMap.trace ℂ (Fin 2 → ℂ)
      (twoCompBundle.heckeEnd (Matrix (Fin 2) (Fin 2) ℂ) 0 twoCompHeckeMat) = 8 := by
    unfold AutomorphicCohomologyBundle.heckeEnd
    rw [trace_heckeEnd_matrix, twoCompHeckeMat_trace]
  have hm : twoCompBundle.mult 0 = 2 := rfl
  have hc : twoCompBundle.complex 0 = middleDegComplex := rfl
  rw [hm, hc, hfin, htr]
  norm_num

/-- The alternating Euler-Poincaré Hecke trace of `twoCompHeckeMat` on `twoCompBundle` equals
`-32`. -/
theorem twoCompBundle_eulerPoincareHeckeTrace :
    twoCompBundle.eulerPoincareHeckeTrace (ℋ := Matrix (Fin 2) (Fin 2) ℂ)
      twoCompHeckeMat = -32 := by
  rw [twoCompBundle.eulerPoincareHeckeTrace_eq_cohFinset_sum twoCompHeckeMat,
    twoCompBundle_cohFinset_eq, Finset.sum_singleton]
  have hep : middleDegComplex.cochainEulerChar = -2 := by
    rw [HermitianCochainComplex.cochainEulerChar_def]
    have htop : middleDegComplex.topDegree = 2 := rfl
    rw [htop, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hd0 : Module.finrank ℂ ↥(⊥ : Submodule ℂ ℂ) = 0 := Module.finrank_zero_of_subsingleton
    have hd1 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by simp
    change (-1 : ℤ) ^ 0 * (Module.finrank ℂ ↥(⊥ : Submodule ℂ ℂ) : ℤ) +
      (-1 : ℤ) ^ 1 * (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℤ) +
      (-1 : ℤ) ^ 2 * (Module.finrank ℂ ↥(⊥ : Submodule ℂ ℂ) : ℤ) = -2
    rw [hd0, hd1]
    norm_num
  have htr : LinearMap.trace ℂ (Fin 2 → ℂ)
      (twoCompBundle.heckeEnd (Matrix (Fin 2) (Fin 2) ℂ) 0 twoCompHeckeMat) = 8 := by
    unfold AutomorphicCohomologyBundle.heckeEnd
    rw [trace_heckeEnd_matrix, twoCompHeckeMat_trace]
  have hm : twoCompBundle.mult 0 = 2 := rfl
  have hc : twoCompBundle.complex 0 = middleDegComplex := rfl
  rw [hm, hc, hep, htr]
  norm_num

end PelCohomology

/-! ### 5. Compatibility Namespace Exports -/

namespace RelativeLieCohomology

export PelCohomology (AutomorphicCohomologyBundle middleDegCochain twoCompCochain
  middleDegComplex nonCohTop2Complex twoCompBundle twoCompHeckeMat
  twoCompBundle_trace_middle_degree twoCompBundle_eulerPoincareHeckeTrace)

namespace AutomorphicCohomologyBundle

export PelCohomology.AutomorphicCohomologyBundle (cohFinset cohSpec mem_cohFinset_iff
  isotypicCochain isotypicPrevCochain totalCochain totalPrevCochain isotypicDiff
  isotypicPrevDiff totalDiff totalPrevDiff totalDiff_comp_totalDiff
  totalDiff_comp_totalPrevDiff totalCocycleSubspace totalCoboundarySubspace
  totalCoboundary_le_totalCocycle totalCohomology heckeEnd totalCochainHeckeMap
  totalPrevCochainHeckeMap totalDiff_comp_heckeMap totalPrevDiff_comp_heckeMap
  totalCohomologyHeckeMap cohTargetComp cohSpecTarget cohSpecHeckeMap cohIsoCompEquiv
  cochainProjCohTarget cohTargetLiftCochain cochainProjCohTarget_totalPrevDiff
  totalDiff_cohTargetLiftCochain proj_lift_id sub_lift_proj_mem_coboundary
  matsushimaCohomologyEquiv matsushimaCohomologyEquiv_hecke_equivariant
  matsushimaCohomologyEquiv_conj_hecke matsushimaCochainEquiv
  trace_totalCohomologyHeckeMap eulerPoincareHeckeTrace
  eulerPoincareHeckeTrace_eq_cohFinset_sum eulerPoincareHeckeTrace_eq_univ_sum)

end AutomorphicCohomologyBundle

end RelativeLieCohomology

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
