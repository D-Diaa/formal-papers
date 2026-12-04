/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sen Operator Theory, Invariants, Functorial Operations, and Algebraic Realizations

This module develops the canonical linear-algebraic and functorial theory of Sen operators on
finite-dimensional vector spaces over a field `K` (Sen 1980/1981, Fontaine 1982, Brinon–Conrad),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
`SenModule`, `SenHom`, `SenEquiv`, `Γ`-compatibility, Sen invariants (`senPoly`, `senTrace`,
`senDet`, eigenspaces, semisimplicity, diagonalizability), monoidal and exact operations (`prod`,
`tateTwist`, `dual`, `tensor`, `hom`, `restrict`, `quotient`, short exact sequences), algebraic
cyclotomic-tower realizations (`truncExp`, `nilpotentExpRep`, `IsCyclotomicAction`, uniqueness),
and concrete witnesses (trivial, Tate twist `K(m)`, diagonal, 2D non-semisimple Jordan block).

## References

* S. Sen, *Continuous cohomology and `p`-adic Galois representations*, Invent. Math. **62** (1980).
* J.-M. Fontaine, *Sur certains types de représentations `p`-adiques...*, Ann. of Math. **115**
  (1982), 529–577.
* O. Brinon and B. Conrad, *CMI Summer School Notes on `p`-adic Hodge Theory* (2009), Ch. 2, 14–15.

## Tags

Sen operator, Sen polynomial, p-adic Hodge theory, local field, Galois representation
-/

public noncomputable section

open scoped BigOperators Matrix TensorProduct
open Polynomial

namespace PaperLib.NumberTheory.LocalField.SenHodgeTate

/-! ### 1. Sen Modules, Morphisms, Isomorphisms, and Cyclotomic-Tower Compatibility -/

section Core

/-- A **Sen module** over a field `K`: a `K`-vector space `V` equipped with its `K`-linear Sen
endomorphism `op : Module.End K V` (traditionally denoted `Θ`). -/
@[ext]
structure SenModule (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] where
  /-- The `K`-linear Sen operator `Θ : V →ₗ[K] V`. -/
  op : Module.End K V

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable {U : Type*} [AddCommGroup U] [Module K U]

/-- A **morphism of Sen modules**: a `K`-linear map intertwining the Sen operators. -/
structure SenHom (M : SenModule K V) (N : SenModule K W) where
  /-- Underlying `K`-linear map `V →ₗ[K] W`. -/
  toLinearMap : V →ₗ[K] W
  /-- Intertwining identity `f ∘ Θ_M = Θ_N ∘ f`. -/
  comm_op : toLinearMap.comp M.op = N.op.comp toLinearMap

/-- Function coercion for `SenHom M N`. -/
instance instCoeFunSenHom {M : SenModule K V} {N : SenModule K W} :
    CoeFun (SenHom M N) (fun _ ↦ V → W) where coe f := f.toLinearMap

/-- Extensionality for morphisms of Sen modules. -/
@[ext] theorem SenHom.ext {M : SenModule K V} {N : SenModule K W} {f g : SenHom M N}
    (h : ∀ v, f v = g v) : f = g := by cases f; cases g; congr; exact LinearMap.ext h

/-- Pointwise intertwining law `f (Θ_M v) = Θ_N (f v)`. -/
@[simp] theorem SenHom.map_op {M : SenModule K V} {N : SenModule K W}
    (f : SenHom M N) (v : V) : f (M.op v) = N.op (f v) := LinearMap.congr_fun f.comm_op v

/-- Identity morphism of a Sen module. -/
@[expose] def SenHom.id (M : SenModule K V) : SenHom M M := ⟨LinearMap.id, by simp⟩

/-- Composition of Sen module morphisms. -/
@[expose] def SenHom.comp {M : SenModule K U} {N : SenModule K V} {P : SenModule K W}
    (g : SenHom N P) (f : SenHom M N) : SenHom M P :=
  ⟨g.toLinearMap.comp f.toLinearMap, by
    rw [LinearMap.comp_assoc, f.comm_op, ← LinearMap.comp_assoc, g.comm_op, LinearMap.comp_assoc]⟩

/-- Additive commutative group structure on `SenHom M N` inherited pointwise from `V →ₗ[K] W`. -/
instance instAddCommGroupSenHom {M : SenModule K V} {N : SenModule K W} :
    AddCommGroup (SenHom M N) where
  zero := ⟨0, by simp⟩
  add f g := ⟨f.toLinearMap + g.toLinearMap, by
    rw [LinearMap.add_comp, LinearMap.comp_add, f.comm_op, g.comm_op]⟩
  neg f := ⟨-f.toLinearMap, by rw [LinearMap.neg_comp, LinearMap.comp_neg, f.comm_op]⟩
  sub f g := ⟨f.toLinearMap - g.toLinearMap, by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, f.comm_op, g.comm_op]⟩
  nsmul n f := ⟨n • f.toLinearMap, by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm_op]⟩
  zsmul z f := ⟨z • f.toLinearMap, by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm_op]⟩
  nsmul_zero _ := SenHom.ext fun _ ↦ zero_nsmul _
  nsmul_succ n f := SenHom.ext fun v ↦ succ_nsmul (f v) n
  zsmul_zero' _ := SenHom.ext fun _ ↦ zero_zsmul _
  zsmul_succ' n f := SenHom.ext fun v ↦ SubNegMonoid.zsmul_succ' n (f.toLinearMap v)
  zsmul_neg' n f := SenHom.ext fun v ↦ SubNegMonoid.zsmul_neg' n (f.toLinearMap v)
  add_assoc _ _ _ := SenHom.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := SenHom.ext fun _ ↦ zero_add _
  add_zero _ := SenHom.ext fun _ ↦ add_zero _
  neg_add_cancel _ := SenHom.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := SenHom.ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := SenHom.ext fun _ ↦ sub_eq_add_neg _ _

/-- `K`-vector space structure on `SenHom M N`. -/
instance instModuleSenHom {M : SenModule K V} {N : SenModule K W} : Module K (SenHom M N) where
  smul c f := ⟨c • f.toLinearMap, by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm_op]⟩
  one_smul _ := SenHom.ext fun _ ↦ one_smul K _
  mul_smul _ _ _ := SenHom.ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := SenHom.ext fun _ ↦ smul_zero _
  smul_add _ _ _ := SenHom.ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := SenHom.ext fun _ ↦ add_smul _ _ _
  zero_smul _ := SenHom.ext fun _ ↦ zero_smul K _

/-- An **isomorphism of Sen modules**: a `K`-linear equivalence intertwining the Sen operators. -/
structure SenEquiv (M : SenModule K V) (N : SenModule K W) where
  /-- Underlying `K`-linear equivalence `V ≃ₗ[K] W`. -/
  toLinearEquiv : V ≃ₗ[K] W
  /-- Intertwining identity `e ∘ Θ_M = Θ_N ∘ e`. -/
  comm_op : toLinearEquiv.toLinearMap.comp M.op = N.op.comp toLinearEquiv.toLinearMap

/-- Function coercion for `SenEquiv M N`. -/
instance instCoeFunSenEquiv {M : SenModule K V} {N : SenModule K W} :
    CoeFun (SenEquiv M N) (fun _ ↦ V → W) where coe e := e.toLinearEquiv

/-- Underlying `SenHom` of a `SenEquiv`. -/
@[expose] def SenEquiv.toSenHom {M : SenModule K V} {N : SenModule K W}
    (e : SenEquiv M N) : SenHom M N := ⟨e.toLinearEquiv.toLinearMap, e.comm_op⟩

/-- Pointwise intertwining law for a Sen isomorphism. -/
@[simp] theorem SenEquiv.map_op {M : SenModule K V} {N : SenModule K W}
    (e : SenEquiv M N) (v : V) : e (M.op v) = N.op (e v) := LinearMap.congr_fun e.comm_op v

/-- Conjugation identity `e.toLinearEquiv.conj M.op = N.op`. -/
theorem SenEquiv.conj_op {M : SenModule K V} {N : SenModule K W}
    (e : SenEquiv M N) : e.toLinearEquiv.conj M.op = N.op := by
  ext w
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact (e.map_op (e.toLinearEquiv.symm w)).trans
    (congrArg N.op (e.toLinearEquiv.apply_symm_apply w))

/-- Reflexivity of Sen isomorphism. -/
@[expose] def SenEquiv.refl (M : SenModule K V) : SenEquiv M M := ⟨LinearEquiv.refl K V, by simp⟩

/-- Symmetry (inverse) of a Sen isomorphism. -/
@[expose] def SenEquiv.symm {M : SenModule K V} {N : SenModule K W}
    (e : SenEquiv M N) : SenEquiv N M where
  toLinearEquiv := e.toLinearEquiv.symm
  comm_op := by
    ext w; apply e.toLinearEquiv.injective
    have h := e.map_op (e.toLinearEquiv.symm w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact (congrArg N.op (e.toLinearEquiv.apply_symm_apply w)).symm.trans h.symm

/-- Transitivity (composition) of Sen isomorphisms. -/
@[expose] def SenEquiv.trans {M : SenModule K U} {N : SenModule K V} {P : SenModule K W}
    (e₁ : SenEquiv M N) (e₂ : SenEquiv N P) : SenEquiv M P :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, by
    ext u; change e₂ (e₁ (M.op u)) = P.op (e₂ (e₁ u)); rw [e₁.map_op, e₂.map_op]⟩

/-- **Semilinear `Γ`-action compatibility**: for automorphisms `σ γ : K ≃+* K` and
`σ γ`-semilinear maps `ρ γ`, the Sen operator `Θ` commutes with every `ρ γ`. -/
@[expose] def IsSemilinearCompat {Γ : Type*} (σ : Γ → (K ≃+* K))
    (ρ : ∀ γ : Γ, V →ₛₗ[(σ γ).toRingHom] V) (M : SenModule K V) : Prop :=
  ∀ (γ : Γ) (v : V), ρ γ (M.op v) = M.op (ρ γ v)

/-- **Linear `Γ`-action compatibility**: `ρ : Γ →* Module.End K V` commutes with `M.op`. -/
@[expose] def IsActionCompat {Γ : Type*} [Monoid Γ] (ρ : Γ →* Module.End K V)
    (M : SenModule K V) : Prop := ∀ γ : Γ, Commute (ρ γ) M.op

/-- Linear compatibility is equivalent to pointwise commutation `ρ γ (M.op v) = M.op (ρ γ v)`. -/
theorem isActionCompat_iff {Γ : Type*} [Monoid Γ] {ρ : Γ →* Module.End K V}
    {M : SenModule K V} :
    IsActionCompat ρ M ↔ ∀ (γ : Γ) (v : V), ρ γ (M.op v) = M.op (ρ γ v) :=
  ⟨fun h γ v ↦ LinearMap.congr_fun (h γ) v, fun h γ ↦ LinearMap.ext (h γ)⟩

/-- Semilinear compatibility specializes to linear compatibility when `σ γ = RingEquiv.refl K`. -/
theorem isSemilinearCompat_refl_iff {Γ : Type*} [Monoid Γ] (ρ : Γ →* Module.End K V)
    (M : SenModule K V) :
    IsSemilinearCompat (fun _ : Γ ↦ RingEquiv.refl K) (fun γ ↦ ρ γ) M ↔ IsActionCompat ρ M :=
  isActionCompat_iff.symm

end Core

/-! ### 2. Sen Polynomial, Trace, Determinant, Eigenspaces, and Semisimplicity -/

section Invariants

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- The **Sen polynomial** `P_Θ(X) = charpoly(Θ) ∈ K[X]`. -/
@[expose] def SenModule.senPoly [FiniteDimensional K V] (M : SenModule K V) : K[X] := M.op.charpoly

/-- The **Sen trace** `tr(Θ) ∈ K`. -/
@[expose] def SenModule.senTrace (M : SenModule K V) : K := LinearMap.trace K V M.op

/-- The **Sen determinant** `det(Θ) ∈ K`. -/
@[expose] def SenModule.senDet (M : SenModule K V) : K := LinearMap.det M.op

/-- The **`μ`-eigenspace** `ker(Θ - μ · id)` of a Sen module. -/
@[expose] def SenModule.senEigenspace (M : SenModule K V) (μ : K) : Submodule K V :=
  M.op.eigenspace μ

/-- The **generalized `μ`-eigenspace**: `ker((Θ - μ · id)^n)` for `k = n : ℕ`,
and their union `⨆ n : ℕ, ker((Θ - μ · id)^n)` for `k = ⊤`. -/
@[expose] def SenModule.senGenEigenspace (M : SenModule K V) (μ : K) (k : ℕ∞) : Submodule K V :=
  M.op.genEigenspace μ k

/-- A Sen module is **semisimple** if its Sen operator `Θ` is semisimple. -/
@[expose] def SenModule.IsSenSemisimple (M : SenModule K V) : Prop := M.op.IsSemisimple

/-- A Sen module is **diagonalizable** if its eigenspaces span `V`. -/
@[expose] def SenModule.IsSenDiagonalizable (M : SenModule K V) : Prop :=
  (⨆ μ : K, M.senEigenspace μ) = ⊤

/-- Membership characterization of `M.senEigenspace μ`. -/
@[simp] theorem SenModule.mem_senEigenspace_iff (M : SenModule K V) (μ : K) (v : V) :
    v ∈ M.senEigenspace μ ↔ M.op v = μ • v := Module.End.mem_eigenspace_iff

/-- Characterization of `M.IsSenDiagonalizable` as `⨆ μ, M.senEigenspace μ = ⊤`. -/
theorem SenModule.isSenDiagonalizable_iff (M : SenModule K V) :
    M.IsSenDiagonalizable ↔ (⨆ μ : K, M.senEigenspace μ) = ⊤ := Iff.rfl

/-- `μ` is an eigenvalue of `M.op` iff `M.senEigenspace μ ≠ ⊥`. -/
theorem SenModule.hasEigenvalue_iff_senEigenspace_ne_bot (M : SenModule K V) (μ : K) :
    M.op.HasEigenvalue μ ↔ M.senEigenspace μ ≠ ⊥ := Module.End.hasEigenvalue_iff

/-- A compatible semilinear `Γ`-action maps `M.senEigenspace μ` into `M.senEigenspace (σ γ μ)`. -/
theorem IsSemilinearCompat.mapsTo_senEigenspace {Γ : Type*} {σ : Γ → (K ≃+* K)}
    {ρ : ∀ γ : Γ, V →ₛₗ[(σ γ).toRingHom] V} {M : SenModule K V}
    (h : IsSemilinearCompat σ ρ M) (γ : Γ) (μ : K) {v : V} (hv : v ∈ M.senEigenspace μ) :
    ρ γ v ∈ M.senEigenspace (σ γ μ) := by
  rw [SenModule.mem_senEigenspace_iff] at hv ⊢; rw [← h γ v, hv, map_smulₛₗ]; rfl

/-- Every compatible semilinear `Γ`-action stabilizes every integer eigenspace. -/
theorem IsSemilinearCompat.mapsTo_int_senEigenspace {Γ : Type*} {σ : Γ → (K ≃+* K)}
    {ρ : ∀ γ : Γ, V →ₛₗ[(σ γ).toRingHom] V} {M : SenModule K V}
    (h : IsSemilinearCompat σ ρ M) (γ : Γ) (i : ℤ) {v : V} (hv : v ∈ M.senEigenspace (i : K)) :
    ρ γ v ∈ M.senEigenspace (i : K) := by
  simpa [map_intCast] using h.mapsTo_senEigenspace γ (i : K) hv

/-- A compatible linear `Γ`-action stabilizes every eigenspace of `M`. -/
theorem IsActionCompat.mapsTo_senEigenspace {Γ : Type*} [Monoid Γ] {ρ : Γ →* Module.End K V}
    {M : SenModule K V} (h : IsActionCompat ρ M) (γ : Γ) (μ : K) {v : V}
    (hv : v ∈ M.senEigenspace μ) : ρ γ v ∈ M.senEigenspace μ := by
  rw [SenModule.mem_senEigenspace_iff] at hv ⊢; rw [← isActionCompat_iff.mp h γ v, hv, map_smul]

/-- The Sen polynomial is monic. -/
theorem SenModule.senPoly_monic [FiniteDimensional K V] (M : SenModule K V) : M.senPoly.Monic :=
  LinearMap.charpoly_monic M.op

/-- The degree of the Sen polynomial equals `dim_K V`. -/
theorem SenModule.senPoly_natDegree [FiniteDimensional K V] (M : SenModule K V) :
    M.senPoly.natDegree = Module.finrank K V := LinearMap.charpoly_natDegree M.op

/-- Cayley–Hamilton identity for Sen operators: `P_Θ(Θ) = 0`. -/
theorem SenModule.aeval_senPoly_self [FiniteDimensional K V] (M : SenModule K V) :
    Polynomial.aeval M.op M.senPoly = 0 := LinearMap.aeval_self_charpoly M.op

/-- Eigenvalues of `Θ` are precisely the roots of `P_Θ`. -/
theorem SenModule.hasEigenvalue_iff_isRoot_senPoly [FiniteDimensional K V]
    (M : SenModule K V) (μ : K) : M.op.HasEigenvalue μ ↔ M.senPoly.IsRoot μ :=
  Module.End.hasEigenvalue_iff_isRoot_charpoly M.op μ

/-- When `P_Θ` splits, `senTrace M` equals the sum of its roots with multiplicity. -/
theorem SenModule.senTrace_eq_sum_roots_of_splits [FiniteDimensional K V]
    (M : SenModule K V) (h : M.senPoly.Splits) : M.senTrace = M.senPoly.roots.sum :=
  Module.End.trace_eq_sum_roots_charpoly_of_splits h

/-- When `P_Θ` splits, `senDet M` equals the product of its roots with multiplicity. -/
theorem SenModule.senDet_eq_prod_roots_of_splits [FiniteDimensional K V]
    (M : SenModule K V) (h : M.senPoly.Splits) : M.senDet = M.senPoly.roots.prod :=
  Module.End.det_eq_prod_roots_charpoly_of_splits h

/-- `SenEquiv` preserves the Sen polynomial. -/
theorem SenEquiv.senPoly_eq [FiniteDimensional K V] [FiniteDimensional K W]
    {M : SenModule K V} {N : SenModule K W} (e : SenEquiv M N) : N.senPoly = M.senPoly := by
  rw [SenModule.senPoly, ← e.conj_op, LinearEquiv.charpoly_conj]; rfl

/-- `SenEquiv` preserves the Sen trace. -/
theorem SenEquiv.senTrace_eq {M : SenModule K V} {N : SenModule K W} (e : SenEquiv M N) :
    N.senTrace = M.senTrace := by
  rw [SenModule.senTrace, ← e.conj_op, LinearMap.trace_conj']; rfl

/-- `SenEquiv` preserves the Sen determinant. -/
theorem SenEquiv.senDet_eq {M : SenModule K V} {N : SenModule K W} (e : SenEquiv M N) :
    N.senDet = M.senDet := by
  rw [SenModule.senDet, ← e.conj_op, LinearEquiv.conj_apply, LinearMap.comp_assoc,
    LinearMap.det_conj]; rfl

/-- `SenEquiv` maps `M.senEigenspace μ` onto `N.senEigenspace μ`. -/
theorem SenEquiv.map_senEigenspace {M : SenModule K V} {N : SenModule K W}
    (e : SenEquiv M N) (μ : K) :
    (M.senEigenspace μ).map e.toLinearEquiv.toLinearMap = N.senEigenspace μ := by
  ext w; simp only [Submodule.mem_map, SenModule.mem_senEigenspace_iff, LinearEquiv.coe_coe]
  refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ (by change N.op (e v) = μ • e v; rw [← e.map_op, hv, map_smul]),
    fun hw ↦ ⟨e.toLinearEquiv.symm w, e.toLinearEquiv.injective ?_,
      e.toLinearEquiv.apply_symm_apply w⟩⟩
  have h := e.map_op (e.toLinearEquiv.symm w)
  change e.toLinearEquiv (M.op _) = N.op (e.toLinearEquiv _) at h
  rw [h, LinearEquiv.apply_symm_apply, hw, map_smul, LinearEquiv.apply_symm_apply]

/-- `SenEquiv` preserves eigenspace dimensions. -/
theorem SenEquiv.finrank_senEigenspace_eq {M : SenModule K V} {N : SenModule K W}
    (e : SenEquiv M N) (μ : K) :
    Module.finrank K (N.senEigenspace μ) = Module.finrank K (M.senEigenspace μ) := by
  rw [← e.map_senEigenspace μ]; exact LinearEquiv.finrank_map_eq e.toLinearEquiv _

/-- `SenEquiv` maps generalized eigenspaces of `M` onto those of `N` for all `k : ℕ∞`. -/
theorem SenEquiv.map_senGenEigenspace {M : SenModule K V} {N : SenModule K W}
    (e : SenEquiv M N) (μ : K) (k : ℕ∞) :
    (M.senGenEigenspace μ k).map e.toLinearEquiv.toLinearMap = N.senGenEigenspace μ k := by
  have hnat : ∀ n : ℕ, (M.senGenEigenspace μ n).map e.toLinearEquiv.toLinearMap =
      N.senGenEigenspace μ n := fun n ↦ by
    have hconj : (e.toLinearEquiv.conjAlgEquiv K) ((M.op - μ • 1) ^ n) = (N.op - μ • 1) ^ n := by
      rw [map_pow, map_sub, map_smul, map_one]; exact congrArg (fun f ↦ (f - μ • 1) ^ n) e.conj_op
    ext w; simp only [Submodule.mem_map, SenModule.senGenEigenspace,
      Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, LinearEquiv.coe_coe]
    refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ (by simpa [LinearEquiv.conjAlgEquiv_apply, hv] using
        (LinearMap.congr_fun hconj (e.toLinearEquiv v)).symm),
      fun hw ↦ ⟨e.toLinearEquiv.symm w, e.toLinearEquiv.injective
        (by simpa [LinearEquiv.conjAlgEquiv_apply, hw] using LinearMap.congr_fun hconj w),
        e.toLinearEquiv.apply_symm_apply w⟩⟩
  cases k with | coe n => exact hnat n | top =>
    simp only [SenModule.senGenEigenspace, Module.End.genEigenspace_top, Submodule.map_iSup]
    exact iSup_congr hnat

/-- `SenEquiv` preserves semisimplicity of Sen operators. -/
theorem SenEquiv.isSenSemisimple_iff {M : SenModule K V} {N : SenModule K W}
    (e : SenEquiv M N) : M.IsSenSemisimple ↔ N.IsSenSemisimple :=
  LinearEquiv.isSemisimple_iff M.op N.op e.toLinearEquiv e.comm_op

/-- `SenEquiv` preserves diagonalizability of Sen operators. -/
theorem SenEquiv.isSenDiagonalizable_iff {M : SenModule K V} {N : SenModule K W}
    (e : SenEquiv M N) : M.IsSenDiagonalizable ↔ N.IsSenDiagonalizable := by
  have hsup : (⨆ μ : K, M.senEigenspace μ).map e.toLinearEquiv.toLinearMap =
      ⨆ μ : K, N.senEigenspace μ := by
    rw [Submodule.map_iSup]; exact iSup_congr fun μ ↦ e.map_senEigenspace μ
  have htop : (⊤ : Submodule K V).map e.toLinearEquiv.toLinearMap = ⊤ :=
    (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective)
  rw [SenModule.IsSenDiagonalizable, SenModule.IsSenDiagonalizable]
  exact ⟨fun h ↦ by rw [← hsup, h, htop],
    fun h ↦ Submodule.map_injective_of_injective e.toLinearEquiv.injective (by rw [hsup, h, htop])⟩

private theorem isCoprime_X_sub_C_prod {R : Type*} [Field R] {a : R} {s : Finset R} (ha : a ∉ s) :
    IsCoprime (X - C a) (∏ μ ∈ s, (X - C μ)) :=
  IsCoprime.prod_right fun b hb ↦
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr fun h ↦ ha (by rwa [h])).isUnit

private theorem squarefree_prod_X_sub_C {R : Type*} [Field R] (s : Finset R) :
    Squarefree (∏ μ ∈ s, (X - C μ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, squarefree_mul_iff]
    exact ⟨(isCoprime_X_sub_C_prod ha).isRelPrime,
      (Polynomial.irreducible_X_sub_C a).squarefree, ih⟩

private theorem aeval_restrict_apply {f : Module.End K V} {p : Submodule K V}
    (hp : ∀ x ∈ p, f x ∈ p) (q : K[X]) (x : p) :
    ((Polynomial.aeval (f.restrict hp : Module.End K p) q x : p) : V) =
      Polynomial.aeval f q x := by
  have hpow : ∀ n : ℕ, ∀ y : p,
      (((f.restrict hp : Module.End K p) ^ n) y : V) = (f ^ n) y := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro y; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact congrArg f (ih y)
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      Submodule.coe_smul_of_tower, hpow]

private theorem iSup_eigenspace_eq_top_of_aeval_prod_X_sub_C_eq_zero
    {f : Module.End K V} {s : Finset K}
    (hf : Polynomial.aeval f (∏ μ ∈ s, (X - C μ)) = 0) : (⨆ μ ∈ s, f.eigenspace μ) = ⊤ := by
  classical
  induction s using Finset.induction generalizing V with
  | empty =>
    rw [eq_top_iff]; intro v _
    have hv : v = 0 := by simpa using LinearMap.congr_fun hf v
    simp [hv]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hf
    set q : K[X] := ∏ μ ∈ s, (X - C μ)
    rcases isCoprime_X_sub_C_prod ha with ⟨u, v_poly, huv⟩
    set W' : Submodule K V := LinearMap.ker (Polynomial.aeval f q)
    have hcomm : ∀ p₁ p₂ : K[X], Commute (Polynomial.aeval f p₁) (Polynomial.aeval f p₂) :=
      fun p₁ p₂ ↦ (Commute.all p₁ p₂).map (Polynomial.aeval f)
    have hW'_inv : ∀ x ∈ W', f x ∈ W' := fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢
      have hc := hcomm q X; rw [Polynomial.aeval_X] at hc
      rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, hx, map_zero]
    let fW : Module.End K W' := f.restrict hW'_inv
    have hW'_span : (⨆ μ ∈ s, fW.eigenspace μ) = ⊤ :=
      ih (LinearMap.ext fun x ↦ Subtype.ext ((aeval_restrict_apply hW'_inv q x).trans x.2))
    have hxa : (f - algebraMap K (Module.End K V) a) = Polynomial.aeval f (X - C a) := by simp
    have hf0 : ∀ x, (f - algebraMap K (Module.End K V) a) (Polynomial.aeval f q x) = 0 :=
      fun x ↦ by simpa [mul_apply_eq_comp] using LinearMap.congr_fun hf x
    rw [eq_top_iff]; intro x _
    have hdecomp : Polynomial.aeval f u ((f - algebraMap K (Module.End K V) a) x) +
        Polynomial.aeval f v_poly (Polynomial.aeval f q x) = x := by
      simpa [map_add, map_mul, map_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using
        LinearMap.congr_fun (congrArg (Polynomial.aeval f) huv) x
    rw [← hdecomp]; refine Submodule.add_mem _ ?_ ?_
    · have hmemW : Polynomial.aeval f u ((f - algebraMap K (Module.End K V) a) x) ∈ W' := by
        have hstep : Polynomial.aeval f q
            (Polynomial.aeval f u ((f - algebraMap K (Module.End K V) a) x)) =
            Polynomial.aeval f u
              ((f - algebraMap K (Module.End K V) a) (Polynomial.aeval f q x)) := by
          rw [← mul_apply_eq_comp, (hcomm q u).eq, mul_apply_eq_comp]; congr 1
          rw [hxa, ← mul_apply_eq_comp, (hcomm q (X - C a)).eq, mul_apply_eq_comp]
        rw [LinearMap.mem_ker, hstep, hf0 x, map_zero]
      have hmap : (⨆ μ ∈ s, fW.eigenspace μ).map W'.subtype ≤ ⨆ μ ∈ insert a s, f.eigenspace μ := by
        rw [Submodule.map_iSup]; refine iSup_le fun μ ↦ ?_; rw [Submodule.map_iSup]
        refine iSup_le fun hμ ↦ le_trans ?_
          (le_iSup₂ (f := fun μ _ ↦ f.eigenspace μ) μ (Finset.mem_insert_of_mem hμ))
        rintro _ ⟨y, hyE, rfl⟩
        exact Module.End.mem_eigenspace_iff.mpr
          (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hyE))
      exact hmap ⟨⟨_, hmemW⟩, hW'_span.symm ▸ Submodule.mem_top, rfl⟩
    · refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem (Finset.mem_insert_self a s) ?_)
      rw [Module.End.mem_eigenspace_iff]
      have h0 : (f - algebraMap K (Module.End K V) a)
          (Polynomial.aeval f v_poly (Polynomial.aeval f q x)) = 0 := by
        rw [hxa, ← mul_apply_eq_comp, (hcomm (X - C a) v_poly).eq, mul_apply_eq_comp,
          ← hxa, hf0 x, map_zero]
      exact sub_eq_zero.mp (by simpa [Module.algebraMap_end_apply] using h0)

/-- A finite-dimensional Sen module is diagonalizable iff it is annihilated by a squarefree
product of distinct linear factors `∏ μ ∈ s, (X - C μ)`. -/
theorem SenModule.isSenDiagonalizable_iff_exists_squarefree_split_annihilator
    [FiniteDimensional K V] (M : SenModule K V) :
    M.IsSenDiagonalizable ↔ ∃ s : Finset K, Polynomial.aeval M.op (∏ μ ∈ s, (X - C μ)) = 0 := by
  classical
  refine ⟨fun hdiag ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have hfin : Set.Finite {μ : K | M.op.HasEigenvalue μ} := Module.End.finite_hasEigenvalue M.op
    have hle : ⊤ ≤ LinearMap.ker (Polynomial.aeval M.op (∏ μ ∈ hfin.toFinset, (X - C μ))) := by
      rw [← hdiag]; refine iSup_le fun μ x hx ↦ ?_; rw [LinearMap.mem_ker]
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hμ : μ ∈ hfin.toFinset := hfin.mem_toFinset.mpr <|
          Module.End.hasEigenvalue_iff.mpr fun hbot ↦ hx0 (by
            have : x ∈ M.op.eigenspace μ := hx; rwa [hbot] at this)
        have hc : Commute (Polynomial.aeval M.op (X - C μ))
            (Polynomial.aeval M.op (∏ ν ∈ hfin.toFinset.erase μ, (X - C ν))) :=
          (Commute.all _ _).map (Polynomial.aeval M.op)
        rw [← Finset.mul_prod_erase _ _ hμ, map_mul, hc.eq, mul_apply_eq_comp]
        have hkill : Polynomial.aeval M.op (X - C μ) x = 0 := by
          simpa [Module.algebraMap_end_apply, sub_eq_zero] using
            (M.mem_senEigenspace_iff μ x).mp hx
        rw [hkill, map_zero]
    exact ⟨hfin.toFinset, LinearMap.ext fun v ↦ LinearMap.mem_ker.mp (hle Submodule.mem_top)⟩
  · rw [SenModule.IsSenDiagonalizable, eq_top_iff,
      ← iSup_eigenspace_eq_top_of_aeval_prod_X_sub_C_eq_zero hs]
    exact iSup_le fun μ ↦ iSup_le fun _ ↦ le_iSup (fun ν ↦ M.senEigenspace ν) μ

/-- Every diagonalizable finite-dimensional Sen module admits an eigenvector basis indexed by
`Fin (Module.finrank K V)`. -/
theorem SenModule.IsSenDiagonalizable.exists_eigenvector_basis [FiniteDimensional K V]
    {M : SenModule K V} (h : M.IsSenDiagonalizable) :
    ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V) (lam : Fin (Module.finrank K V) → K),
      ∀ i, M.op (b i) = lam i • b i := by
  classical
  have hint : DirectSum.IsInternal (fun μ : K ↦ M.senEigenspace μ) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨Module.End.eigenspaces_iSupIndep M.op, h⟩
  let cb := hint.collectedBasis (fun μ ↦ Module.finBasis K (M.senEigenspace μ))
  have _ : Finite (Σ μ : K, Fin (Module.finrank K (M.senEigenspace μ))) :=
    Module.Finite.finite_basis cb
  let e := Finite.equivFinOfCardEq (Module.finrank_eq_nat_card_basis cb).symm
  refine ⟨cb.reindex e, fun i ↦ (e.symm i).1, fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply]
  refine (M.mem_senEigenspace_iff (e.symm i).1 _).mp ?_
  rw [DirectSum.IsInternal.collectedBasis_coe]
  exact (Module.finBasis K (M.senEigenspace (e.symm i).1) (e.symm i).2).2

/-- A finite-dimensional Sen module admitting an eigenvector basis has Sen polynomial
`∏ i, (X - C (lam i))`. -/
theorem SenModule.senPoly_of_eigenvector_basis [FiniteDimensional K V] {ι : Type*} [Fintype ι]
    {M : SenModule K V} (b : Module.Basis ι K V) (lam : ι → K)
    (hb : ∀ i, M.op (b i) = lam i • b i) : M.senPoly = ∏ i : ι, (X - C (lam i)) := by
  classical
  rw [SenModule.senPoly, ← LinearMap.charpoly_toMatrix M.op b]
  have hmat : LinearMap.toMatrix b b M.op = Matrix.diagonal lam := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb j, map_smul, b.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  rw [hmat, Matrix.charpoly_diagonal]

/-- A Sen module admitting an eigenvector basis is diagonalizable. -/
theorem SenModule.isSenDiagonalizable_of_eigenvector_basis {ι : Type*}
    {M : SenModule K V} (b : Module.Basis ι K V) (lam : ι → K)
    (hb : ∀ i, M.op (b i) = lam i • b i) : M.IsSenDiagonalizable := by
  rw [SenModule.IsSenDiagonalizable, eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (lam i) ((M.mem_senEigenspace_iff (lam i) (b i)).mpr (hb i))

/-- Every diagonalizable finite-dimensional Sen module is semisimple. -/
theorem SenModule.IsSenDiagonalizable.isSenSemisimple [FiniteDimensional K V]
    {M : SenModule K V} (h : M.IsSenDiagonalizable) : M.IsSenSemisimple := by
  obtain ⟨s, hs⟩ := M.isSenDiagonalizable_iff_exists_squarefree_split_annihilator.mp h
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero (squarefree_prod_X_sub_C s) hs

/-- Every diagonalizable finite-dimensional Sen module has a splitting Sen polynomial. -/
theorem SenModule.IsSenDiagonalizable.splits_senPoly [FiniteDimensional K V]
    {M : SenModule K V} (h : M.IsSenDiagonalizable) : M.senPoly.Splits := by
  obtain ⟨b, lam, hb⟩ := h.exists_eigenvector_basis
  rw [M.senPoly_of_eigenvector_basis b lam hb]
  exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (lam i)

/-- **Characterization of diagonalizable Sen modules**: a finite-dimensional Sen module is
diagonalizable iff it is semisimple and its Sen polynomial splits over `K`. -/
theorem SenModule.isSenDiagonalizable_iff_isSenSemisimple_and_splits [FiniteDimensional K V]
    (M : SenModule K V) : M.IsSenDiagonalizable ↔ M.IsSenSemisimple ∧ M.senPoly.Splits := by
  classical
  refine ⟨fun h ↦ ⟨h.isSenSemisimple, h.splits_senPoly⟩, fun ⟨hss, hsplits⟩ ↦ ?_⟩
  rw [M.isSenDiagonalizable_iff_exists_squarefree_split_annihilator]
  set p := minpoly K M.op
  have hp0 : p ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral M.op)
  have hsq : Squarefree p := Module.End.IsSemisimple.minpoly_squarefree hss
  have hmin_splits : p.Splits :=
    hsplits.of_dvd M.senPoly_monic.ne_zero (LinearMap.minpoly_dvd_charpoly M.op)
  have hnodup : p.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun μ ↦ by
    by_contra hgt
    have hdvd2 : (X - C μ) ^ 2 ∣ p :=
      (Polynomial.le_rootMultiplicity_iff hp0).mp (by rw [← Polynomial.count_roots]; omega)
    exact (Polynomial.irreducible_X_sub_C μ).not_isUnit (hsq (X - C μ) (by rwa [sq] at hdvd2))
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (minpoly.monic (LinearMap.isIntegral M.op)) (Polynomial.splits_iff_card_roots.mp hmin_splits)
  refine ⟨p.roots.toFinset, ?_⟩
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup, hprod]
  exact minpoly.aeval K M.op

/-- For a diagonalizable finite-dimensional Sen module, `P_Θ` factors as
`∏ μ ∈ s, (X - C μ) ^ dim_K(ker(Θ - μ · id))` over any finite set `s` containing all eigenvalues. -/
theorem SenModule.IsSenDiagonalizable.senPoly_eq_prod_pow_finrank [FiniteDimensional K V]
    {M : SenModule K V} (h : M.IsSenDiagonalizable) {s : Finset K}
    (hs : ∀ μ : K, M.op.HasEigenvalue μ → μ ∈ s) :
    M.senPoly = ∏ μ ∈ s, (X - C μ) ^ Module.finrank K (M.senEigenspace μ) := by
  classical
  obtain ⟨b, lam, hb⟩ := h.exists_eigenvector_basis
  have hmem : ∀ i, lam i ∈ s := fun i ↦ hs (lam i) <|
    Module.End.hasEigenvalue_iff.mpr fun hbot ↦ b.ne_zero i <| by
      have hbi : b i ∈ M.senEigenspace (lam i) := (M.mem_senEigenspace_iff (lam i) (b i)).mpr (hb i)
      rwa [SenModule.senEigenspace, hbot] at hbi
  rw [M.senPoly_of_eigenvector_basis b lam hb,
    ← Finset.prod_fiberwise_of_maps_to (g := lam) (fun i _ ↦ hmem i)]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]), Finset.prod_const]
  congr 1
  have hspan : Submodule.span K (Set.range fun i : {i // lam i = μ} ↦ b i.1) =
      M.senEigenspace μ := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸
        (M.mem_senEigenspace_iff μ (b i.1)).mpr (by simpa [i.2] using hb i.1)) fun v hv ↦ ?_
    rw [← b.sum_repr v]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : lam i = μ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · have hzero : b.repr v i = 0 := by
        have h1 : b.repr (M.op v) i = lam i * b.repr v i := by
          conv_lhs => rw [← b.sum_repr v]
          rw [map_sum, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
          have hterm : ∀ j, Finsupp.applyAddHom i (b.repr (M.op (b.repr v j • b j))) =
              if j = i then lam j * b.repr v j else 0 := fun j ↦ by
            rw [Finsupp.applyAddHom_apply, map_smul, hb j, map_smul, map_smul, b.repr_self,
              Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
              smul_eq_mul]; split_ifs <;> ring
          simp_rw [hterm]; simp
        rw [(M.mem_senEigenspace_iff μ v).mp hv, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
        have hsub : (lam i - μ) * b.repr v i = 0 := by linear_combination -h1
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hi)
      simp [hzero]
  have hli : LinearIndependent K (fun i : {i // lam i = μ} ↦ b i.1) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_subtype]

/-- Sum of eigenspace dimensions of a diagonalizable Sen module equals `dim_K V`. -/
theorem SenModule.IsSenDiagonalizable.sum_finrank_senEigenspace [FiniteDimensional K V]
    {M : SenModule K V} (h : M.IsSenDiagonalizable) {s : Finset K}
    (hs : ∀ μ : K, M.op.HasEigenvalue μ → μ ∈ s) :
    ∑ μ ∈ s, Module.finrank K (M.senEigenspace μ) = Module.finrank K V := by
  have hdeg := congrArg Polynomial.natDegree (h.senPoly_eq_prod_pow_finrank hs)
  have hne : ∀ μ ∈ s, (X - C μ) ^ Module.finrank K (M.senEigenspace μ) ≠ 0 :=
    fun μ _ ↦ pow_ne_zero _ (X_sub_C_ne_zero μ)
  rw [M.senPoly_natDegree, Polynomial.natDegree_prod _ _ hne] at hdeg
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
  exact hdeg.symm

end Invariants

/-! ### 3. Monoidal Operations, Invariant Submodules, Quotients, and Short Exact Sequences -/

section Operations

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable {U : Type*} [AddCommGroup U] [Module K U]

/-! #### 3.1 Direct Sum (`V × W`) -/

/-- **Direct sum** of two Sen modules: `Θ_{V ⊕ W} = Θ_V ⊕ Θ_W`. -/
@[expose] def SenModule.prod (M : SenModule K V) (N : SenModule K W) : SenModule K (V × W) where
  op := M.op.prodMap N.op

/-- Action of `Θ_{V ⊕ W}` on `(v, w)`. -/
@[simp] theorem SenModule.prod_op_apply (M : SenModule K V) (N : SenModule K W)
    (v : V) (w : W) : (M.prod N).op (v, w) = (M.op v, N.op w) := rfl

/-- Sen polynomial is multiplicative on direct sums. -/
theorem SenModule.senPoly_prod [FiniteDimensional K V] [FiniteDimensional K W]
    (M : SenModule K V) (N : SenModule K W) : (M.prod N).senPoly = M.senPoly * N.senPoly :=
  LinearMap.charpoly_prodMap M.op N.op

/-- Sen trace is additive on direct sums. -/
theorem SenModule.senTrace_prod [FiniteDimensional K V] [FiniteDimensional K W]
    (M : SenModule K V) (N : SenModule K W) : (M.prod N).senTrace = M.senTrace + N.senTrace :=
  LinearMap.trace_prodMap' M.op N.op

/-- Eigenspace of a direct sum is the product of eigenspaces. -/
theorem SenModule.senEigenspace_prod (M : SenModule K V) (N : SenModule K W) (μ : K) :
    (M.prod N).senEigenspace μ = (M.senEigenspace μ).prod (N.senEigenspace μ) := by
  ext ⟨v, w⟩; simp [SenModule.mem_senEigenspace_iff, Prod.ext_iff]

/-- Eigenspace dimension is additive on direct sums. -/
theorem SenModule.finrank_senEigenspace_prod [FiniteDimensional K V] [FiniteDimensional K W]
    (M : SenModule K V) (N : SenModule K W) (μ : K) :
    Module.finrank K ((M.prod N).senEigenspace μ) =
      Module.finrank K (M.senEigenspace μ) + Module.finrank K (N.senEigenspace μ) := by
  rw [M.senEigenspace_prod N μ]
  let e : ((M.senEigenspace μ).prod (N.senEigenspace μ)) ≃ₗ[K]
      (M.senEigenspace μ × N.senEigenspace μ) :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod]

/-- A direct sum of Sen modules is diagonalizable iff both summands are. -/
theorem SenModule.isSenDiagonalizable_prod_iff (M : SenModule K V) (N : SenModule K W) :
    (M.prod N).IsSenDiagonalizable ↔ M.IsSenDiagonalizable ∧ N.IsSenDiagonalizable := by
  have hsup : (⨆ μ : K, (M.prod N).senEigenspace μ) =
      (⨆ μ : K, M.senEigenspace μ).prod (⨆ μ : K, N.senEigenspace μ) := by
    refine le_antisymm (iSup_le fun μ ↦ by
      rw [M.senEigenspace_prod N μ]; exact Submodule.prod_mono (le_iSup _ μ) (le_iSup _ μ)) ?_
    rintro ⟨v, w⟩ ⟨hv, hw⟩
    have hv' : (v, (0 : W)) ∈ ⨆ μ : K, (M.prod N).senEigenspace μ :=
      (by rw [Submodule.map_iSup]; refine iSup_le fun μ ↦ le_trans ?_ (le_iSup _ μ)
          rintro _ ⟨x, hx, rfl⟩; rw [M.senEigenspace_prod]; exact ⟨hx, Submodule.zero_mem _⟩ :
        (⨆ μ : K, M.senEigenspace μ).map (LinearMap.inl K V W) ≤ _) ⟨v, hv, rfl⟩
    have hw' : ((0 : V), w) ∈ ⨆ μ : K, (M.prod N).senEigenspace μ :=
      (by rw [Submodule.map_iSup]; refine iSup_le fun μ ↦ le_trans ?_ (le_iSup _ μ)
          rintro _ ⟨y, hy, rfl⟩; rw [M.senEigenspace_prod]; exact ⟨Submodule.zero_mem _, hy⟩ :
        (⨆ μ : K, N.senEigenspace μ).map (LinearMap.inr K V W) ≤ _) ⟨w, hw, rfl⟩
    simpa using Submodule.add_mem _ hv' hw'
  rw [SenModule.IsSenDiagonalizable, SenModule.IsSenDiagonalizable, SenModule.IsSenDiagonalizable,
    hsup, Submodule.prod_eq_top_iff]

/-- A direct sum of finite-dimensional Sen modules is semisimple iff both summands are. -/
theorem SenModule.isSenSemisimple_prod_iff [FiniteDimensional K V] [FiniteDimensional K W]
    (M : SenModule K V) (N : SenModule K W) :
    (M.prod N).IsSenSemisimple ↔ M.IsSenSemisimple ∧ N.IsSenSemisimple := by
  classical
  have haeval_prod : ∀ p : K[X], Polynomial.aeval (M.prod N).op p =
      (Polynomial.aeval M.op p).prodMap (Polynomial.aeval N.op p) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      exact LinearMap.ext fun ⟨v, w⟩ ↦ Prod.ext (by simp [map_add, h₁, h₂])
        (by simp [map_add, h₁, h₂])
    | monomial n c =>
      have hpow : ∀ k : ℕ, (M.prod N).op ^ k = (M.op ^ k).prodMap (N.op ^ k) := fun k ↦ by
        induction k with
        | zero => exact LinearMap.ext fun ⟨_, _⟩ ↦ rfl
        | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih]; exact LinearMap.ext fun ⟨_, _⟩ ↦ rfl
      exact LinearMap.ext fun ⟨v, w⟩ ↦ Prod.ext (by simp [Polynomial.aeval_monomial, hpow])
        (by simp [Polynomial.aeval_monomial, hpow])
  refine ⟨fun h ↦ ?_, fun ⟨hM, hN⟩ ↦ ?_⟩
  · have hV : ∀ x ∈ LinearMap.range (LinearMap.inl K V W), (M.prod N).op x ∈
        LinearMap.range (LinearMap.inl K V W) := by rintro _ ⟨v, rfl⟩; exact ⟨M.op v, by simp⟩
    have hW : ∀ x ∈ LinearMap.range (LinearMap.inr K V W), (M.prod N).op x ∈
        LinearMap.range (LinearMap.inr K V W) := by rintro _ ⟨w, rfl⟩; exact ⟨N.op w, by simp⟩
    exact ⟨(LinearEquiv.isSemisimple_iff M.op ((M.prod N).op.restrict hV)
        (LinearEquiv.ofInjective (LinearMap.inl K V W) LinearMap.inl_injective)
        (LinearMap.ext fun v ↦ Subtype.ext (Prod.ext rfl (map_zero N.op).symm))).mpr
        (Module.End.IsSemisimple.restrict hV h),
      (LinearEquiv.isSemisimple_iff N.op ((M.prod N).op.restrict hW)
        (LinearEquiv.ofInjective (LinearMap.inr K V W) LinearMap.inr_injective)
        (LinearMap.ext fun w ↦ Subtype.ext (Prod.ext (map_zero M.op).symm rfl))).mpr
        (Module.End.IsSemisimple.restrict hW h)⟩
  · set p := minpoly K M.op; set q := minpoly K N.op; set g := EuclideanDomain.gcd p q
    have hp : Squarefree p := Module.End.IsSemisimple.minpoly_squarefree hM
    have hq : Squarefree q := Module.End.IsSemisimple.minpoly_squarefree hN
    rcases EuclideanDomain.gcd_dvd_left p q with ⟨p', hp'⟩
    rcases EuclideanDomain.gcd_dvd_right p q with ⟨q', hq'⟩
    have hsq_pq' : Squarefree (p * q') := squarefree_mul_iff.mpr
      ⟨fun d hdp hdq' ↦ hq d (by
        rw [hq']
        exact mul_dvd_mul (EuclideanDomain.dvd_gcd hdp (dvd_trans hdq' ⟨g, mul_comm g q' ▸ hq'⟩))
          hdq'), hp, hq.squarefree_of_dvd ⟨g, mul_comm g q' ▸ hq'⟩⟩
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq_pq' ?_
    have hmul : p * q' = q * p' := calc
      p * q' = g * p' * q' := by rw [hp']
      _ = g * q' * p' := by ring
      _ = q * p' := by rw [← hq']
    rw [haeval_prod, map_mul, minpoly.aeval, zero_mul, hmul, map_mul, minpoly.aeval, zero_mul]
    exact LinearMap.ext fun ⟨_, _⟩ ↦ rfl

/-! #### 3.2 Tate Twist (`V(m)`) -/

/-- **Tate twist** `V(m)` of a Sen module by `m ∈ ℤ`: `Θ_{V(m)} = Θ_V + m · id`. -/
@[expose] def SenModule.tateTwist (M : SenModule K V) (m : ℤ) : SenModule K V where
  op := M.op + (m : K) • LinearMap.id

/-- Action of `(M.tateTwist m).op` on `v`. -/
@[simp] theorem SenModule.tateTwist_op_apply (M : SenModule K V) (m : ℤ) (v : V) :
    (M.tateTwist m).op v = M.op v + (m : K) • v := rfl

/-- Zero Tate twist is the identity. -/
@[simp] theorem SenModule.tateTwist_zero (M : SenModule K V) : M.tateTwist 0 = M := by ext v; simp

/-- Iterated Tate twists add: `(M(m))(n) = M(m + n)`. -/
theorem SenModule.tateTwist_add (M : SenModule K V) (m n : ℤ) :
    (M.tateTwist m).tateTwist n = M.tateTwist (m + n) := by
  ext v; simp only [SenModule.tateTwist_op_apply, Int.cast_add, add_smul, add_assoc]

/-- Sen polynomial under Tate twist: `P_{V(m)}(X) = P_V(X - m)`. -/
theorem SenModule.senPoly_tateTwist [FiniteDimensional K V] (M : SenModule K V) (m : ℤ) :
    (M.tateTwist m).senPoly = M.senPoly.comp (X - C (m : K)) := by
  have h : (M.tateTwist m).op = M.op - (-(m : K)) • (1 : Module.End K V) := by
    ext v; simp [sub_eq_add_neg]
  rw [SenModule.senPoly, h, LinearMap.charpoly_sub_smul, map_neg, ← sub_eq_add_neg]; rfl

/-- Sen trace under Tate twist: `tr(Θ_{V(m)}) = tr(Θ_V) + m · dim_K V`. -/
theorem SenModule.senTrace_tateTwist [FiniteDimensional K V] (M : SenModule K V) (m : ℤ) :
    (M.tateTwist m).senTrace = M.senTrace + (m : K) * (Module.finrank K V : K) := by
  rw [SenModule.senTrace, SenModule.tateTwist, map_add, map_smul, LinearMap.trace_id,
    smul_eq_mul]; rfl

/-- Eigenspace under Tate twist: `ker(Θ_{V(m)} - μ·id) = ker(Θ_V - (μ - m)·id)`. -/
theorem SenModule.senEigenspace_tateTwist (M : SenModule K V) (m : ℤ) (μ : K) :
    (M.tateTwist m).senEigenspace μ = M.senEigenspace (μ - m) := by
  ext v; simp only [SenModule.mem_senEigenspace_iff, SenModule.tateTwist_op_apply, sub_smul]
  exact ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h, sub_add_cancel]⟩

/-- Tate twist preserves semisimplicity. -/
theorem SenModule.isSenSemisimple_tateTwist_iff (M : SenModule K V) (m : ℤ) :
    (M.tateTwist m).IsSenSemisimple ↔ M.IsSenSemisimple := by
  have h : (M.tateTwist m).op = M.op - algebraMap K (Module.End K V) (-(m : K)) := by
    ext v; simp [SenModule.tateTwist, sub_eq_add_neg, Int.cast_smul_eq_zsmul]
  rw [SenModule.IsSenSemisimple, SenModule.IsSenSemisimple, h]
  exact Module.End.isSemisimple_sub_algebraMap_iff

/-- Tate twist preserves diagonalizability. -/
theorem SenModule.isSenDiagonalizable_tateTwist_iff (M : SenModule K V) (m : ℤ) :
    (M.tateTwist m).IsSenDiagonalizable ↔ M.IsSenDiagonalizable := by
  have hsup : (⨆ μ : K, (M.tateTwist m).senEigenspace μ) = ⨆ μ : K, M.senEigenspace μ :=
    le_antisymm (iSup_le fun μ ↦ by rw [M.senEigenspace_tateTwist]; exact le_iSup _ (μ - m))
      (iSup_le fun μ ↦ by
        have h : M.senEigenspace μ = (M.tateTwist m).senEigenspace (μ + m) := by
          rw [M.senEigenspace_tateTwist, add_sub_cancel_right]
        rw [h]; exact le_iSup _ (μ + m))
  rw [SenModule.IsSenDiagonalizable, SenModule.IsSenDiagonalizable, hsup]

/-! #### 3.3 Dual Sen Module (`V*`) -/

/-- **Dual Sen module** `V*` with Sen operator `Θ_{V*} = -Θ_V^*`. -/
@[expose] def SenModule.dual (M : SenModule K V) : SenModule K (Module.Dual K V) where
  op := -(Module.Dual.transpose M.op)

/-- Pointwise formula `(Θ_{V*} φ)(v) = -φ(Θ_V v)`. -/
@[simp] theorem SenModule.dual_op_apply (M : SenModule K V) (φ : Module.Dual K V) (v : V) :
    (M.dual.op φ) v = -φ (M.op v) := rfl

private theorem senModule_dual_toMatrix [FiniteDimensional K V] (M : SenModule K V) :
    LinearMap.toMatrix (Module.finBasis K V).dualBasis (Module.finBasis K V).dualBasis M.dual.op =
      -(LinearMap.toMatrix (Module.finBasis K V) (Module.finBasis K V) M.op)ᵀ := by
  let b := Module.finBasis K V; ext i j
  rw [LinearMap.toMatrix_apply, Matrix.neg_apply, Matrix.transpose_apply,
    LinearMap.toMatrix_apply, b.dualBasis_repr, SenModule.dual_op_apply, b.dualBasis_apply]

private theorem aeval_dual_apply (M : SenModule K V) (p : K[X]) (φ : Module.Dual K V) (v : V) :
    (Polynomial.aeval M.dual.op p φ) v = φ (Polynomial.aeval M.op (p.comp (-X)) v) := by
  have hpow : ∀ k : ℕ, ∀ (ψ : Module.Dual K V) (x : V),
      ((M.dual.op ^ k) ψ) x = (-1 : K) ^ k * ψ ((M.op ^ k) x) := fun k ↦ by
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro ψ x
      rw [pow_succ' M.dual.op, pow_succ M.op, mul_apply_eq_comp, mul_apply_eq_comp,
        SenModule.dual_op_apply, ih, pow_succ']; ring
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [map_add, Polynomial.add_comp, h₁, h₂]
  | monomial n c =>
    have hcomp : (Polynomial.monomial n c).comp (-X) = Polynomial.monomial n (c * (-1) ^ n) := by
      rw [Polynomial.monomial_comp, neg_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
        map_pow, map_neg, map_one]; ring
    rw [hcomp, Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_apply_eq_comp,
      mul_apply_eq_comp, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      LinearMap.smul_apply, hpow, map_smul, smul_eq_mul, smul_eq_mul]; ring

/-- Sen trace negates on duals: `tr(Θ_{V*}) = -tr(Θ_V)`. -/
theorem SenModule.senTrace_dual [FiniteDimensional K V] (M : SenModule K V) :
    M.dual.senTrace = -M.senTrace :=
  ((LinearMap.trace K (Module.Dual K V)).map_neg (Module.Dual.transpose M.op)).trans
    (congrArg Neg.neg (LinearMap.trace_transpose' M.op))

/-- Sen polynomial on duals: `P_{V*}(X) = (-1)^(dim V) · P_V(-X)`. -/
theorem SenModule.senPoly_dual [FiniteDimensional K V] (M : SenModule K V) :
    M.dual.senPoly = (-1 : K[X]) ^ Module.finrank K V * M.senPoly.comp (-X) := by
  let b := Module.finBasis K V
  rw [SenModule.senPoly, SenModule.senPoly, ← LinearMap.charpoly_toMatrix M.dual.op b.dualBasis,
    ← LinearMap.charpoly_toMatrix M.op b, senModule_dual_toMatrix]
  set A := LinearMap.toMatrix b b M.op
  rw [← Matrix.transpose_neg, Matrix.charpoly_transpose, Matrix.charpoly, Matrix.charpoly]
  let f : K[X] →+* K[X] := Polynomial.compRingHom (-X)
  have hf : ∀ p : K[X], f p = p.comp (-X) := fun _ ↦ rfl
  have hcm : (-A).charmatrix = (-1 : K[X]) • (A.charmatrix.map f) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.charmatrix_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply,
      Matrix.diagonal_apply, smul_eq_mul, hf]
    split_ifs with hij
    · subst hij
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg]; ring
    · simp only [Polynomial.sub_comp, Polynomial.zero_comp, Polynomial.C_comp, map_neg]; ring
  rw [hcm, Matrix.det_smul, Fintype.card_fin]
  have hmapdet : (A.charmatrix.map f).det = f A.charmatrix.det :=
    (RingHom.map_det f A.charmatrix).symm
  rw [hmapdet, hf]

/-- Dimension equality for dual eigenspaces: `dim ker(Θ_{V*} + μ·id) = dim ker(Θ_V - μ·id)`. -/
theorem SenModule.finrank_senEigenspace_dual [FiniteDimensional K V]
    (M : SenModule K V) (μ : K) :
    Module.finrank K (M.dual.senEigenspace (-μ)) = Module.finrank K (M.senEigenspace μ) := by
  set f : Module.End K V := M.op - algebraMap K (Module.End K V) μ
  have hker : M.dual.senEigenspace (-μ) = LinearMap.ker (Module.Dual.transpose f) := by
    ext φ; rw [SenModule.mem_senEigenspace_iff, LinearMap.mem_ker]
    constructor <;> intro h <;> ext v
    · have hv := LinearMap.congr_fun h v
      simp only [SenModule.dual_op_apply, LinearMap.smul_apply, smul_eq_mul, neg_mul,
        neg_inj] at hv
      simp only [f, map_sub, LinearMap.sub_apply, Module.Dual.transpose_apply,
        LinearMap.comp_apply, Module.algebraMap_end_apply, map_smul, smul_eq_mul, hv, sub_self,
        LinearMap.zero_apply]
    · have hv := LinearMap.congr_fun h v
      simp only [Module.Dual.transpose_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        Module.algebraMap_end_apply, LinearMap.zero_apply, f, map_sub, map_smul,
        sub_eq_zero] at hv
      simp [hv]
  have hker_ann :
      LinearMap.ker (Module.Dual.transpose f) = (LinearMap.range f).dualAnnihilator := by
    ext φ
    simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.ext_iff,
      Module.Dual.transpose_apply, LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.mem_range]
    exact ⟨fun h _ ⟨v, hv⟩ ↦ hv ▸ h v, fun h v ↦ h (f v) ⟨v, rfl⟩⟩
  rw [hker, hker_ann, SenModule.senEigenspace, Module.End.eigenspace_def]
  exact Nat.add_left_cancel
    ((Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range f)).trans
      (LinearMap.finrank_range_add_finrank_ker f).symm)

/-- A finite-dimensional Sen module is semisimple iff its dual is semisimple. -/
theorem SenModule.isSenSemisimple_dual_iff [FiniteDimensional K V] (M : SenModule K V) :
    M.dual.IsSenSemisimple ↔ M.IsSenSemisimple := by
  have hcomp_neg_sq : ∀ p : K[X], Squarefree p → Squarefree (p.comp (-X)) := fun p hp d ⟨r, hr⟩ ↦ by
    have hinv : ∀ q : K[X], (q.comp (-X)).comp (-X) = q := fun q ↦ by
      rw [Polynomial.comp_assoc]; simp
    have hd' : d.comp (-X) * d.comp (-X) ∣ p := ⟨r.comp (-X), by
      have h := congrArg (fun q : K[X] ↦ q.comp (-X)) hr
      rwa [hinv, Polynomial.mul_comp, Polynomial.mul_comp] at h⟩
    rcases hp (d.comp (-X)) hd' with ⟨u, hu⟩
    have hu' : IsUnit ((u : K[X]).comp (-X)) :=
      isUnit_iff_exists_inv.mpr ⟨(u⁻¹ : K[X]ˣ).val.comp (-X), by
        rw [← Polynomial.mul_comp, Units.mul_inv, Polynomial.one_comp]⟩
    rwa [hu, hinv] at hu'
  refine ⟨fun hdual ↦ Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (hcomp_neg_sq _ (Module.End.IsSemisimple.minpoly_squarefree hdual)) (by
      ext v; by_contra hne
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hne
      have h0 := aeval_dual_apply M (minpoly K M.dual.op) φ v
      rw [minpoly.aeval K M.dual.op, LinearMap.zero_apply, LinearMap.zero_apply] at h0
      exact hφ h0.symm),
    fun hM ↦ Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (hcomp_neg_sq _ (Module.End.IsSemisimple.minpoly_squarefree hM)) (by
        ext φ v; rw [aeval_dual_apply, Polynomial.comp_assoc]; simp [minpoly.aeval])⟩

/-- A finite-dimensional Sen module is diagonalizable iff its dual is diagonalizable. -/
theorem SenModule.isSenDiagonalizable_dual_iff [FiniteDimensional K V] (M : SenModule K V) :
    M.dual.IsSenDiagonalizable ↔ M.IsSenDiagonalizable := by
  rw [M.dual.isSenDiagonalizable_iff_isSenSemisimple_and_splits,
    M.isSenDiagonalizable_iff_isSenSemisimple_and_splits, M.isSenSemisimple_dual_iff,
    M.senPoly_dual]
  have hconst : (-1 : K[X]) ^ Module.finrank K V = C ((-1 : K) ^ Module.finrank K V) := by simp
  have hdeg : (-X : K[X]).natDegree = 1 := by simp
  have hne2 : M.senPoly.comp (-X) ≠ 0 := fun h0 ↦ M.senPoly_monic.ne_zero <| by
    have := congrArg (·.comp (-X)) h0
    simpa [Polynomial.comp_assoc] using this
  rw [hconst,
    Polynomial.splits_mul (Polynomial.C_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
      hne2,
    and_iff_right (Polynomial.Splits.C _),
    ← Polynomial.splits_iff_comp_splits_of_natDegree_eq_one hdeg]

/-! #### 3.4 Tensor Product (`V ⊗_K W`) and Internal Hom (`V →ₗ[K] W`) -/

/-- **Tensor product** of two Sen modules: `Θ_{V ⊗ W} = Θ_V ⊗ id + id ⊗ Θ_W`. -/
@[expose] def SenModule.tensor (M : SenModule K V) (N : SenModule K W) :
    SenModule K (V ⊗[K] W) where
  op := TensorProduct.map M.op LinearMap.id + TensorProduct.map LinearMap.id N.op

/-- Exact Leibniz rule for the Sen operator on a tensor product. -/
@[simp] theorem SenModule.tensor_op_tmul (M : SenModule K V) (N : SenModule K W)
    (v : V) (w : W) : (M.tensor N).op (v ⊗ₜ[K] w) = M.op v ⊗ₜ[K] w + v ⊗ₜ[K] N.op w := rfl

/-- Sen trace on a tensor product: `tr(Θ_{V ⊗ W}) = dim(W) · tr(Θ_V) + dim(V) · tr(Θ_W)`. -/
theorem SenModule.senTrace_tensor [FiniteDimensional K V] [FiniteDimensional K W]
    (M : SenModule K V) (N : SenModule K W) :
    (M.tensor N).senTrace =
      (Module.finrank K W : K) * M.senTrace + (Module.finrank K V : K) * N.senTrace := by
  rw [SenModule.senTrace, SenModule.tensor, map_add, LinearMap.trace_tensorProduct',
    LinearMap.trace_tensorProduct', LinearMap.trace_id, LinearMap.trace_id]
  simp only [SenModule.senTrace, mul_comm]

/-- Tensor product of eigenvectors is an eigenvector with summed eigenvalue. -/
theorem SenModule.tmul_mem_senEigenspace (M : SenModule K V) (N : SenModule K W)
    {a b : K} {v : V} {w : W} (hv : v ∈ M.senEigenspace a) (hw : w ∈ N.senEigenspace b) :
    v ⊗ₜ[K] w ∈ (M.tensor N).senEigenspace (a + b) := by
  rw [SenModule.mem_senEigenspace_iff] at hv hw ⊢
  rw [SenModule.tensor_op_tmul, hv, hw, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    ← add_smul]

/-- Tensor product of diagonalizable finite-dimensional Sen modules is diagonalizable. -/
theorem SenModule.isSenDiagonalizable_tensor [FiniteDimensional K V] [FiniteDimensional K W]
    {M : SenModule K V} {N : SenModule K W}
    (hM : M.IsSenDiagonalizable) (hN : N.IsSenDiagonalizable) :
    (M.tensor N).IsSenDiagonalizable := by
  obtain ⟨bV, lamV, hbV⟩ := hM.exists_eigenvector_basis
  obtain ⟨bW, lamW, hbW⟩ := hN.exists_eigenvector_basis
  refine SenModule.isSenDiagonalizable_of_eigenvector_basis (bV.tensorProduct bW)
    (fun ij ↦ lamV ij.1 + lamW ij.2) fun ⟨i, j⟩ ↦ ?_
  rw [Module.Basis.tensorProduct_apply, SenModule.tensor_op_tmul, hbV i, hbW j,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]

/-- Tensor product of diagonalizable finite-dimensional Sen modules is semisimple. -/
theorem SenModule.isSenSemisimple_tensor_of_diagonalizable [FiniteDimensional K V]
    [FiniteDimensional K W] {M : SenModule K V} {N : SenModule K W}
    (hM : M.IsSenDiagonalizable) (hN : N.IsSenDiagonalizable) : (M.tensor N).IsSenSemisimple :=
  (SenModule.isSenDiagonalizable_tensor hM hN).isSenSemisimple

/-- **Internal Hom** Sen module `Hom_K(V, W)`: `Θ_{Hom}(f) = Θ_W ∘ f - f ∘ Θ_V`. -/
@[expose] def SenModule.hom (M : SenModule K V) (N : SenModule K W) :
    SenModule K (V →ₗ[K] W) where
  op := LinearMap.llcomp K V W W N.op - LinearMap.lcomp K W M.op

/-- Explicit formula `(Θ_{Hom} f) = Θ_W ∘ f - f ∘ Θ_V`. -/
@[simp] theorem SenModule.hom_op_apply (M : SenModule K V) (N : SenModule K W)
    (f : V →ₗ[K] W) : (M.hom N).op f = N.op.comp f - f.comp M.op := rfl

/-- The kernel of `Θ_{Hom(V, W)}` consists precisely of maps intertwining `Θ_V` and `Θ_W`. -/
theorem SenModule.mem_ker_hom_op_iff (M : SenModule K V) (N : SenModule K W) (f : V →ₗ[K] W) :
    f ∈ LinearMap.ker (M.hom N).op ↔ f.comp M.op = N.op.comp f := by
  simp only [LinearMap.mem_ker, SenModule.hom_op_apply, sub_eq_zero, eq_comm]

/-- Canonical `K`-linear isomorphism `SenHom M N ≃ₗ[K] ker Θ_{Hom(M, N)}`. -/
@[expose] def SenModule.senHomEquivKer (M : SenModule K V) (N : SenModule K W) :
    SenHom M N ≃ₗ[K] LinearMap.ker (M.hom N).op where
  toFun f := ⟨f.toLinearMap, (M.mem_ker_hom_op_iff N f.toLinearMap).mpr f.comm_op⟩
  invFun f := ⟨f.1, (M.mem_ker_hom_op_iff N f.1).mp f.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Canonical Sen isomorphism `M.dual.tensor N ≃ M.hom N` for finite-dimensional `V`. -/
@[expose] def SenModule.dualTensorHomSenEquiv [FiniteDimensional K V]
    (M : SenModule K V) (N : SenModule K W) : SenEquiv (M.dual.tensor N) (M.hom N) where
  toLinearEquiv := dualTensorHomEquiv K V W
  comm_op := by
    apply TensorProduct.ext'; intro φ w; ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, SenModule.tensor_op_tmul, map_add,
      LinearMap.add_apply, dualTensorHomEquiv_tmul, SenModule.hom_op_apply, LinearMap.sub_apply,
      SenModule.dual_op_apply, neg_smul, map_smul]
    rw [sub_eq_add_neg, add_comm]

/-- Sen trace of Internal Hom: `tr(Θ_{Hom(V, W)}) = dim(V) · tr(Θ_W) - dim(W) · tr(Θ_V)`. -/
theorem SenModule.senTrace_hom [FiniteDimensional K V] [FiniteDimensional K W]
    (M : SenModule K V) (N : SenModule K W) :
    (M.hom N).senTrace =
      (Module.finrank K V : K) * N.senTrace - (Module.finrank K W : K) * M.senTrace := by
  rw [(M.dualTensorHomSenEquiv N).senTrace_eq, M.dual.senTrace_tensor N, M.senTrace_dual,
    Subspace.dual_finrank_eq]; ring

/-- Internal Hom of diagonalizable finite-dimensional Sen modules is diagonalizable. -/
theorem SenModule.isSenDiagonalizable_hom [FiniteDimensional K V] [FiniteDimensional K W]
    {M : SenModule K V} {N : SenModule K W}
    (hM : M.IsSenDiagonalizable) (hN : N.IsSenDiagonalizable) : (M.hom N).IsSenDiagonalizable :=
  (M.dualTensorHomSenEquiv N).isSenDiagonalizable_iff.mp
    (SenModule.isSenDiagonalizable_tensor (M.isSenDiagonalizable_dual_iff.mpr hM) hN)

/-! #### 3.5 Invariant Submodules, Quotients, and Short Exact Sequences -/

/-- **Restricted Sen module** on a `Θ`-invariant submodule `p ≤ V`. -/
@[expose] def SenModule.restrict (M : SenModule K V) (p : Submodule K V)
    (hp : ∀ x ∈ p, M.op x ∈ p) : SenModule K p where op := M.op.restrict hp

/-- **Quotient Sen module** on `V ⧸ p` for a `Θ`-invariant submodule `p ≤ V`. -/
@[expose] def SenModule.quotient (M : SenModule K V) (p : Submodule K V)
    (hp : ∀ x ∈ p, M.op x ∈ p) : SenModule K (V ⧸ p) where op := p.mapQ p M.op fun x hx ↦ hp x hx

/-- Value of `(M.restrict p hp).op` coerced to `V`. -/
@[simp] theorem SenModule.coe_restrict_op (M : SenModule K V) (p : Submodule K V)
    (hp : ∀ x ∈ p, M.op x ∈ p) (x : p) : ((M.restrict p hp).op x : V) = M.op x := rfl

/-- Value of `(M.quotient p hp).op` on a quotient coset `Submodule.Quotient.mk v`. -/
@[simp] theorem SenModule.quotient_op_mk (M : SenModule K V) (p : Submodule K V)
    (hp : ∀ x ∈ p, M.op x ∈ p) (v : V) :
    (M.quotient p hp).op (Submodule.Quotient.mk v) = Submodule.Quotient.mk (M.op v) := rfl

/-- A **short exact sequence** `0 → M_U → M_V → M_Q → 0` of Sen modules. -/
@[expose] def SenModule.IsShortExact {M_U : SenModule K U} {M_V : SenModule K V}
    {M_Q : SenModule K W} (f : SenHom M_U M_V) (g : SenHom M_V M_Q) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧
    LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap

private theorem senModule_shortExact_block_matrix [FiniteDimensional K U]
    [FiniteDimensional K W] {M_U : SenModule K U} {M_V : SenModule K V} {M_Q : SenModule K W}
    {f : SenHom M_U M_V} {g : SenHom M_V M_Q} (hex : SenModule.IsShortExact f g) :
    ∃ (b : Module.Basis (Fin (Module.finrank K U) ⊕ Fin (Module.finrank K W)) K V)
      (B : Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank K W)) K),
      LinearMap.toMatrix b b M_V.op =
        Matrix.fromBlocks (LinearMap.toMatrix (Module.finBasis K U) (Module.finBasis K U) M_U.op)
          B 0 (LinearMap.toMatrix (Module.finBasis K W) (Module.finBasis K W) M_Q.op) := by
  rcases hex with ⟨hf_inj, hg_surj, hexact⟩
  let bU := Module.finBasis K U; let bW := Module.finBasis K W
  obtain ⟨s, hs⟩ := g.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hg_surj)
  have hgs : ∀ w : W, g (s w) = w := fun w ↦ LinearMap.congr_fun hs w
  have hgf : ∀ u : U, g (f u) = 0 := fun u ↦ LinearMap.mem_ker.mp (hexact ▸ ⟨u, rfl⟩)
  let e : (U × W) ≃ₗ[K] V := LinearEquiv.ofBijective (f.toLinearMap.coprod s) ⟨by
    intro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ h; simp only [LinearMap.coprod_apply] at h
    have hw : w₁ = w₂ := by simpa [map_add, hgf, zero_add, hgs] using congrArg g h
    subst hw; exact Prod.ext (hf_inj (add_right_cancel h)) rfl, by
    intro v
    have hsub : v - s (g v) ∈ LinearMap.ker g.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub]; exact sub_eq_zero.mpr (hgs (g v)).symm
    rcases hexact ▸ hsub with ⟨u, hu⟩; exact ⟨(u, g v), by simp [hu]⟩⟩
  have he_apply : ∀ u w, e (u, w) = f u + s w := fun _ _ ↦ rfl
  let b := (bU.prod bW).map e
  refine ⟨b, fun i j ↦ b.repr (M_V.op (b (Sum.inr j))) (Sum.inl i), Matrix.ext fun r c ↦ ?_⟩
  have hginv : ∀ v : V, (e.symm v).2 = g v := fun v ↦ by
    have h := congrArg g (e.apply_symm_apply v)
    rw [he_apply, map_add, hgf, zero_add, hgs] at h; exact h
  cases r with
  | inl i => cases c with
    | inl j =>
      rw [LinearMap.toMatrix_apply]
      change b.repr (M_V.op (b (Sum.inl j))) (Sum.inl i) = LinearMap.toMatrix bU bU M_U.op i j
      rw [LinearMap.toMatrix_apply, show b (Sum.inl j) = f (bU j) by simp [b, he_apply],
        ← f.map_op, show f (M_U.op (bU j)) = e (M_U.op (bU j), 0) by simp [he_apply]]
      simp [b, Module.Basis.map_repr]
    | inr j => rw [LinearMap.toMatrix_apply]; rfl
  | inr i => cases c with
    | inl j =>
      rw [LinearMap.toMatrix_apply]
      change b.repr (M_V.op (b (Sum.inl j))) (Sum.inr i) = 0
      rw [show b (Sum.inl j) = f (bU j) by simp [b, he_apply], ← f.map_op,
        show f (M_U.op (bU j)) = e (M_U.op (bU j), 0) by simp [he_apply]]
      simp [b, Module.Basis.map_repr]
    | inr j =>
      rw [LinearMap.toMatrix_apply]
      change b.repr (M_V.op (b (Sum.inr j))) (Sum.inr i) = LinearMap.toMatrix bW bW M_Q.op i j
      rw [LinearMap.toMatrix_apply, show b (Sum.inr j) = s (bW j) by simp [b, he_apply]]
      simp only [b, Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.prod_repr_inr,
        hginv, g.map_op, hgs]

/-- **Multiplicativity of Sen polynomials on short exact sequences**. -/
theorem SenModule.senPoly_of_shortExact [FiniteDimensional K U] [FiniteDimensional K V]
    [FiniteDimensional K W] {M_U : SenModule K U} {M_V : SenModule K V} {M_Q : SenModule K W}
    {f : SenHom M_U M_V} {g : SenHom M_V M_Q} (hex : SenModule.IsShortExact f g) :
    M_V.senPoly = M_U.senPoly * M_Q.senPoly := by
  obtain ⟨b, _, hmat⟩ := senModule_shortExact_block_matrix hex
  rw [SenModule.senPoly, SenModule.senPoly, SenModule.senPoly,
    ← LinearMap.charpoly_toMatrix M_V.op b,
    ← LinearMap.charpoly_toMatrix M_U.op (Module.finBasis K U),
    ← LinearMap.charpoly_toMatrix M_Q.op (Module.finBasis K W), hmat,
    Matrix.charpoly_fromBlocks_zero₂₁]

/-- **Additivity of Sen traces on short exact sequences**. -/
theorem SenModule.senTrace_of_shortExact [FiniteDimensional K U]
    [FiniteDimensional K W] {M_U : SenModule K U} {M_V : SenModule K V} {M_Q : SenModule K W}
    {f : SenHom M_U M_V} {g : SenHom M_V M_Q} (hex : SenModule.IsShortExact f g) :
    M_V.senTrace = M_U.senTrace + M_Q.senTrace := by
  obtain ⟨b, _, hmat⟩ := senModule_shortExact_block_matrix hex
  rw [SenModule.senTrace, SenModule.senTrace, SenModule.senTrace,
    LinearMap.trace_eq_matrix_trace K b M_V.op,
    LinearMap.trace_eq_matrix_trace K (Module.finBasis K U) M_U.op,
    LinearMap.trace_eq_matrix_trace K (Module.finBasis K W) M_Q.op, hmat]
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- Canonical short exact sequence `0 → p → V → V ⧸ p → 0` for an invariant submodule `p`. -/
theorem SenModule.isShortExact_restrict_quotient (M : SenModule K V) (p : Submodule K V)
    (hp : ∀ x ∈ p, M.op x ∈ p) :
    SenModule.IsShortExact
      (⟨p.subtype, by ext x; rfl⟩ : SenHom (M.restrict p hp) M)
      (⟨p.mkQ, by ext v; rfl⟩ : SenHom M (M.quotient p hp)) :=
  ⟨Subtype.val_injective, Submodule.mkQ_surjective p, by
    rw [Submodule.range_subtype, Submodule.ker_mkQ]⟩

/-- Sen polynomial factors across any invariant submodule and its quotient. -/
theorem SenModule.senPoly_eq_restrict_mul_quotient [FiniteDimensional K V]
    (M : SenModule K V) (p : Submodule K V) (hp : ∀ x ∈ p, M.op x ∈ p) :
    M.senPoly = (M.restrict p hp).senPoly * (M.quotient p hp).senPoly :=
  SenModule.senPoly_of_shortExact (M.isShortExact_restrict_quotient p hp)

/-- Sen trace splits additively across any invariant submodule and its quotient. -/
theorem SenModule.senTrace_eq_restrict_add_quotient [FiniteDimensional K V]
    (M : SenModule K V) (p : Submodule K V) (hp : ∀ x ∈ p, M.op x ∈ p) :
    M.senTrace = (M.restrict p hp).senTrace + (M.quotient p hp).senTrace :=
  SenModule.senTrace_of_shortExact (M.isShortExact_restrict_quotient p hp)

/-- Diagonalizability passes to every `Θ`-invariant submodule. -/
theorem SenModule.IsSenDiagonalizable.restrict [FiniteDimensional K V] {M : SenModule K V}
    (h : M.IsSenDiagonalizable) (p : Submodule K V) (hp : ∀ x ∈ p, M.op x ∈ p) :
    (M.restrict p hp).IsSenDiagonalizable := by
  obtain ⟨s, hs⟩ := M.isSenDiagonalizable_iff_exists_squarefree_split_annihilator.mp h
  rw [(M.restrict p hp).isSenDiagonalizable_iff_exists_squarefree_split_annihilator]
  refine ⟨s, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  have h1 := aeval_restrict_apply hp (∏ μ ∈ s, (X - C μ)) x
  rw [hs, LinearMap.zero_apply] at h1; exact h1

/-- Diagonalizability passes to every quotient by a `Θ`-invariant submodule. -/
theorem SenModule.IsSenDiagonalizable.quotient [FiniteDimensional K V] {M : SenModule K V}
    (h : M.IsSenDiagonalizable) (p : Submodule K V) (hp : ∀ x ∈ p, M.op x ∈ p) :
    (M.quotient p hp).IsSenDiagonalizable := by
  obtain ⟨s, hs⟩ := M.isSenDiagonalizable_iff_exists_squarefree_split_annihilator.mp h
  rw [(M.quotient p hp).isSenDiagonalizable_iff_exists_squarefree_split_annihilator]
  have hpow : ∀ (k : ℕ) (v : V), ((M.quotient p hp).op ^ k) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((M.op ^ k) v) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro v; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
  have hquot : ∀ (q : K[X]) (v : V),
      Polynomial.aeval (M.quotient p hp).op q (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk (Polynomial.aeval M.op q v) := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => intro v; simp [map_add, h₁, h₂]
    | monomial n c => intro v; simp [Polynomial.aeval_monomial, mul_apply_eq_comp, hpow]
  refine ⟨s, ?_⟩
  ext v; simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply, hquot, hs]; rfl

/-- Semisimplicity passes to every `Θ`-invariant submodule. -/
theorem SenModule.IsSenSemisimple.restrict {M : SenModule K V} (h : M.IsSenSemisimple)
    (p : Submodule K V) (hp : ∀ x ∈ p, M.op x ∈ p) : (M.restrict p hp).IsSenSemisimple :=
  Module.End.IsSemisimple.restrict hp h

end Operations

/-! ### 4. Algebraic Cyclotomic-Tower Realization and Uniqueness of the Sen Operator -/

section CyclotomicRealization

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- **Truncated algebraic exponential** `exp_{< d}(A) = ∑_{k < d} (k!)⁻¹ · A^k`. -/
@[expose] def truncExp (d : ℕ) (A : Module.End K V) : Module.End K V :=
  ∑ k ∈ Finset.range d, ((k.factorial : K)⁻¹) • (A ^ k)

/-- At `A = 0`, `truncExp d 0 = 1` whenever `0 < d`. -/
theorem truncExp_zero {d : ℕ} (hd : 0 < d) : truncExp d (0 : Module.End K V) = 1 := by
  rw [truncExp, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; rw [zero_pow hk0, smul_zero]
  · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hd))

/-- **Exponential addition law for nilpotent Sen operators**: if `N ^ d = 0` over a char-0 field
`K`, then `exp_{< d}((a + b) • N) = exp_{< d}(a • N) * exp_{< d}(b • N)`. -/
theorem truncExp_smul_add [CharZero K] {N : Module.End K V} {d : ℕ} (hN : N ^ d = 0) (a b : K) :
    truncExp d ((a + b) • N) = truncExp d (a • N) * truncExp d (b • N) := by
  have hpow_zero : ∀ m : ℕ, d ≤ m → N ^ m = 0 := fun m hm ↦ by
    rw [← Nat.add_sub_of_le hm, pow_add, hN, zero_mul]
  rw [truncExp, truncExp, truncExp, Finset.sum_mul_sum]
  have hmul : ∀ i j : ℕ,
      (((i.factorial : K)⁻¹ • (a • N) ^ i) * ((j.factorial : K)⁻¹ • (b • N) ^ j)) =
        ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹ * a ^ i * b ^ j) • (N ^ (i + j)) := fun i j ↦ by
    rw [smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, pow_add]
    congr 1; ring
  simp_rw [hmul]
  rw [← Finset.sum_product', ← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ p.1 + p.2 < d)
    (fun p _ hne ↦ by
      by_contra hge; exact hne (by rw [hpow_zero _ (Nat.le_of_not_lt hge), smul_zero])),
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range d) (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < d := Finset.mem_range.mp hm
  have hfib : ∑ p ∈ ((Finset.range d ×ˢ Finset.range d).filter fun p ↦ p.1 + p.2 < d).filter
        (fun p ↦ p.1 + p.2 = m),
      ((p.1.factorial : K)⁻¹ * (p.2.factorial : K)⁻¹ * a ^ p.1 * b ^ p.2) • N ^ (p.1 + p.2) =
      ∑ i ∈ Finset.range (m + 1),
        ((i.factorial : K)⁻¹ * ((m - i).factorial : K)⁻¹ * a ^ i * b ^ (m - i)) • N ^ m :=
    Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega))
      (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq (by
        have := (Finset.mem_filter.mp hp₁).2; have := (Finset.mem_filter.mp hp₂).2; omega))
      (fun i hi ↦ ⟨(i, m - i), by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩)
      (fun p hp ↦ by
        have hsum := (Finset.mem_filter.mp hp).2; have hp2 : p.2 = m - p.1 := by omega
        rw [hsum, hp2])
  rw [hfib, smul_pow, smul_smul, ← Finset.sum_smul]; congr 1; rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac : (m.choose i : K) * (i.factorial : K) * ((m - i).factorial : K) =
      (m.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
  have hne : ∀ k : ℕ, (k.factorial : K) ≠ 0 :=
    fun k ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hne m, hne i, hne (m - i)]; linear_combination (a ^ i * b ^ (m - i)) * hfac

/-- **Algebraic nilpotent cyclotomic-tower realization**: `γ ↦ exp_{< d}(c(γ) • Θ)`. -/
@[expose] def nilpotentExpRep [CharZero K] {Γ : Type*} [AddMonoid Γ] (c : Γ →+ K)
    (M : SenModule K V) (d : ℕ) (hd : 0 < d) (hN : M.op ^ d = 0) :
    Multiplicative Γ →* Module.End K V where
  toFun γ := truncExp d (c (Multiplicative.toAdd γ) • M.op)
  map_one' := by
    change truncExp d (c 0 • M.op) = 1; rw [map_zero, zero_smul, truncExp_zero hd]
  map_mul' γ₁ γ₂ := by
    change truncExp d (c (Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂) • M.op) = _
    rw [map_add, truncExp_smul_add hN]

/-- The nilpotent exponential realization `γ ↦ exp_{< d}(c(γ) • Θ)` is `Γ`-compatible with `M`. -/
theorem nilpotentExpRep_isActionCompat [CharZero K] {Γ : Type*} [AddMonoid Γ] (c : Γ →+ K)
    (M : SenModule K V) (d : ℕ) (hd : 0 < d) (hN : M.op ^ d = 0) :
    IsActionCompat (nilpotentExpRep c M d hd hN) M := fun γ ↦ by
  change Commute (truncExp d (c (Multiplicative.toAdd γ) • M.op)) M.op
  rw [truncExp]; refine Commute.sum_left _ _ _ fun k _ ↦ ?_
  rw [smul_pow, smul_smul]; exact ((Commute.refl M.op).pow_left k).smul_left _

/-- **Uniqueness of nilpotent Sen operators**: over a char-0 field `K`, if `c : Γ →+ K` is
non-trivial (`∃ γ₀, c γ₀ ≠ 0`) and two nilpotent Sen modules (`M₁.op ^ d = 0`, `M₂.op ^ d = 0`)
induce the same truncated exponential `exp_{< d}(c(γ) • M_j.op)` for all `γ`, then `M₁ = M₂`. -/
theorem eq_of_truncExp_eq [CharZero K] {Γ : Type*} [AddMonoid Γ] {c : Γ →+ K}
    (hc : ∃ γ₀ : Γ, c γ₀ ≠ 0) {M₁ M₂ : SenModule K V} {d : ℕ}
    (h1 : M₁.op ^ d = 0) (h2 : M₂.op ^ d = 0)
    (heq : ∀ γ : Γ, truncExp d (c γ • M₁.op) = truncExp d (c γ • M₂.op)) : M₁ = M₂ := by
  classical
  by_cases hd0 : d ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd0 with rfl | rfl
    · ext v; have hv : ∀ x : V, x = 0 := fun x ↦ by simpa using LinearMap.congr_fun h1 x
      rw [hv (M₁.op v), hv (M₂.op v)]
    · exact SenModule.ext (by simpa using h1.trans h2.symm)
  · obtain ⟨γ₀, hγ₀⟩ := hc; ext v; by_contra hne
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.mpr hne)
    let P : K[X] := ∑ k ∈ Finset.range d,
      Polynomial.monomial k (((k.factorial : K)⁻¹) * (φ ((M₁.op ^ k) v) - φ ((M₂.op ^ k) v)))
    have hP_roots : ∀ n : ℕ, P.eval ((n : K) * c γ₀) = 0 := fun n ↦ by
      have hPeval : ∀ t : K, P.eval t =
          φ (truncExp d (t • M₁.op) v) - φ (truncExp d (t • M₂.op) v) := fun t ↦ by
        rw [show P.eval t = Polynomial.evalRingHom t P from rfl, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, truncExp,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_pow, map_sum, map_smul,
          smul_eq_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [show (n : K) * c γ₀ = c (n • γ₀) by rw [map_nsmul, nsmul_eq_mul], hPeval,
        heq (n • γ₀), sub_self]
    have hP_zero : P = 0 := by
      by_contra hP0
      let s : Finset K := (Finset.range (P.natDegree + 1)).image (fun n : ℕ ↦ (n : K) * c γ₀)
      have hs_card : s.card = P.natDegree + 1 := by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦
          Nat.cast_injective (mul_right_cancel₀ hγ₀ h), Finset.card_range]
      have hs_sub : s.val ≤ P.roots := Multiset.le_iff_count.mpr fun a ↦ by
        by_cases ha : a ∈ s
        · rw [Multiset.count_eq_one_of_mem s.nodup ha]
          obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ha
          exact Nat.succ_le_of_lt (Multiset.count_pos.mpr
            ((Polynomial.mem_roots hP0).mpr (hP_roots n)))
        · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
      have hle : s.card ≤ P.roots.card := Multiset.card_le_card hs_sub
      have hdeg := Polynomial.card_roots' P; omega
    have hcoeff1 : P.coeff 1 = φ (M₁.op v - M₂.op v) := by
      rw [show P.coeff 1 = Polynomial.lcoeff K 1 P from rfl, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq']
      simp [Finset.mem_range.mpr (by omega : 1 < d), map_sub]
    exact hφ (hcoeff1.symm.trans (by rw [hP_zero, Polynomial.coeff_zero]))

/-- **Semisimple cyclotomic action**: a `Γ`-representation `ρ` is realized by an integer-eigenvalue
Sen module `M` along `χ : Γ →* Kˣ` if `V = ⨆ i : ℤ, ker(Θ - i·id)` and `ρ γ` acts by
`(χ γ ^ i : K)` on `M.senEigenspace (i : K)`. -/
@[expose] def IsCyclotomicAction {Γ : Type*} [Group Γ] (χ : Γ →* Kˣ)
    (ρ : Γ →* Module.End K V) (M : SenModule K V) : Prop :=
  (⨆ i : ℤ, M.senEigenspace (i : K)) = ⊤ ∧
    ∀ (i : ℤ) (v : V), v ∈ M.senEigenspace (i : K) →
      ∀ γ : Γ, ρ γ v = ((χ γ ^ i : Kˣ) : K) • v

/-- **Uniqueness of integer-weight Sen operators from an infinite-order cyclotomic character**. -/
theorem eq_of_isCyclotomicAction {Γ : Type*} [Group Γ] {χ : Γ →* Kˣ}
    (hχ : ∀ n : ℤ, n ≠ 0 → ∃ γ : Γ, χ γ ^ n ≠ 1) {ρ : Γ →* Module.End K V}
    {M₁ M₂ : SenModule K V} (h₁ : IsCyclotomicAction χ ρ M₁) (h₂ : IsCyclotomicAction χ ρ M₂) :
    M₁ = M₂ := by
  classical
  have hsum_mem : ∀ (i : ℤ) (s : Finset ℤ) (w : ℤ → V) (v : V),
      v = ∑ j ∈ s, w j → (∀ j ∈ s, w j ∈ M₂.senEigenspace (j : K)) →
      (∀ γ : Γ, ρ γ v = ((χ γ ^ i : Kˣ) : K) • v) → v ∈ M₂.senEigenspace (i : K) := by
    intro i s
    induction s using Finset.induction with
    | empty => intro w v hv _ _; rw [Finset.sum_empty] at hv; rw [hv]; exact Submodule.zero_mem _
    | insert a s ha ih =>
      intro w v hv hw hρ; rw [Finset.sum_insert ha] at hv
      by_cases hai : a = i
      · subst hai
        have hva := hw a (Finset.mem_insert_self a s)
        refine hv ▸ Submodule.add_mem _ hva (ih w (∑ j ∈ s, w j) rfl
          (fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)) fun γ ↦ ?_)
        have h1 := hρ γ; rw [hv, map_add, h₂.2 a (w a) hva γ, smul_add] at h1
        exact add_left_cancel h1
      · obtain ⟨γ, hγ⟩ := hχ (a - i) (sub_ne_zero.mpr hai)
        set c : K := ((χ γ ^ i : Kˣ) : K) - ((χ γ ^ a : Kˣ) : K)
        have hc : c ≠ 0 := fun h0 ↦
          hγ (by rw [zpow_sub, Units.ext (sub_eq_zero.mp h0).symm, mul_inv_cancel])
        have hu_eq : c • v =
            ∑ j ∈ s, (((χ γ ^ j : Kˣ) : K) - ((χ γ ^ a : Kˣ) : K)) • w j := by
          rw [show c • v = ρ γ v - ((χ γ ^ a : Kˣ) : K) • v by rw [hρ γ, ← sub_smul], hv,
            map_add, map_sum, h₂.2 a (w a) (hw a (Finset.mem_insert_self a s)) γ, smul_add,
            Finset.smul_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [h₂.2 j (w j) (hw j (Finset.mem_insert_of_mem hj)) γ, ← sub_smul]
        simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹
          (ih (fun j ↦ (((χ γ ^ j : Kˣ) : K) - ((χ γ ^ a : Kˣ) : K)) • w j) (c • v) hu_eq
            (fun j hj ↦ Submodule.smul_mem _ _ (hw j (Finset.mem_insert_of_mem hj)))
            (fun δ ↦ by rw [map_smul, hρ δ, smul_comm]))
  have heigen : ∀ (i : ℤ) (v : V), v ∈ M₁.senEigenspace (i : K) →
      v ∈ M₂.senEigenspace (i : K) := fun i v hv ↦ by
    obtain ⟨w, hvw⟩ :=
      (Submodule.mem_iSup_iff_exists_dfinsupp' _ v).mp (h₂.1.symm ▸ Submodule.mem_top)
    exact hsum_mem i w.support (fun j ↦ (w j : V)) v hvw.symm (fun j _ ↦ (w j).2) (h₁.2 i v hv)
  ext v
  refine sub_eq_zero.mp (LinearMap.mem_ker.mp ((by
    rw [← h₁.1]; refine iSup_le fun i x hx ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
      (M₁.mem_senEigenspace_iff (i : K) x).mp hx,
      (M₂.mem_senEigenspace_iff (i : K) x).mp (heigen i x hx)] :
    ⊤ ≤ LinearMap.ker (M₁.op - M₂.op)) Submodule.mem_top))

end CyclotomicRealization

/-! ### 5. Concrete Textbook Witnesses -/

section Witnesses

variable (K : Type*) [Field K]

/-- The **trivial `1`-dimensional Sen module** `K` with `Θ = 0`. -/
@[expose] def SenModule.trivial : SenModule K K where op := 0

/-- The **Tate twist module `K(m)`**: `1`-dimensional Sen module with `Θ = m · id`. -/
@[expose] def SenModule.tateModule (m : ℤ) : SenModule K K := (SenModule.trivial K).tateTwist m

/-- The **`n`-dimensional diagonal Sen module** with prescribed eigenvalues `d : Fin n → K`. -/
@[expose] def SenModule.diagonal {n : ℕ} (d : Fin n → K) : SenModule K (Fin n → K) where
  op := Matrix.toLin' (Matrix.diagonal d)

/-- The **`2`-dimensional non-semisimple nilpotent Jordan block** `Θ = [[0, 1], [0, 0]]`. -/
@[expose] def SenModule.jordanBlock2 : SenModule K (Fin 2 → K) where
  op := Matrix.toLin' !![(0 : K), 1; 0, 0]

/-- Action of `(SenModule.tateModule K m).op` on `x : K`. -/
@[simp] theorem SenModule.tateModule_op_apply (m : ℤ) (x : K) :
    (SenModule.tateModule K m).op x = (m : K) * x := by
  simp [SenModule.tateModule, SenModule.trivial]

/-- Action of `(SenModule.diagonal K d).op` on coordinate `i`. -/
@[simp] theorem SenModule.diagonal_op_apply {n : ℕ} (d : Fin n → K) (v : Fin n → K) (i : Fin n) :
    (SenModule.diagonal K d).op v i = d i * v i := by
  simp [SenModule.diagonal, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

/-- `SenModule.trivial K` is diagonalizable. -/
theorem SenModule.isSenDiagonalizable_trivial : (SenModule.trivial K).IsSenDiagonalizable := by
  rw [SenModule.IsSenDiagonalizable, eq_top_iff]
  intro x _; exact Submodule.mem_iSup_of_mem 0 (by simp [SenModule.trivial])

/-- Sen polynomial of `K(m)` is `X - C m`. -/
theorem SenModule.senPoly_tateModule (m : ℤ) :
    (SenModule.tateModule K m).senPoly = X - C (m : K) := by
  rw [SenModule.tateModule, SenModule.senPoly_tateTwist]
  simp [SenModule.senPoly, SenModule.trivial]

/-- Sen trace of `K(m)` is `m`. -/
theorem SenModule.senTrace_tateModule (m : ℤ) : (SenModule.tateModule K m).senTrace = (m : K) := by
  rw [SenModule.tateModule, SenModule.senTrace_tateTwist]
  simp [SenModule.senTrace, SenModule.trivial]

/-- `K(m)` is diagonalizable. -/
theorem SenModule.isSenDiagonalizable_tateModule (m : ℤ) :
    (SenModule.tateModule K m).IsSenDiagonalizable :=
  (SenModule.isSenDiagonalizable_tateTwist_iff _ m).mpr (SenModule.isSenDiagonalizable_trivial K)

/-- Sen polynomial of `SenModule.diagonal d` is `∏ i, (X - C (d i))`. -/
theorem SenModule.senPoly_diagonal {n : ℕ} (d : Fin n → K) :
    (SenModule.diagonal K d).senPoly = ∏ i : Fin n, (X - C (d i)) := by
  rw [SenModule.senPoly, SenModule.diagonal, Matrix.charpoly_toLin', Matrix.charpoly_diagonal]

/-- Sen trace of `SenModule.diagonal d` is `∑ i, d i`. -/
theorem SenModule.senTrace_diagonal {n : ℕ} (d : Fin n → K) :
    (SenModule.diagonal K d).senTrace = ∑ i : Fin n, d i := by
  rw [SenModule.senTrace, SenModule.diagonal, Matrix.trace_toLin'_eq, Matrix.trace_diagonal]

/-- Sen determinant of `SenModule.diagonal d` is `∏ i, d i`. -/
theorem SenModule.senDet_diagonal {n : ℕ} (d : Fin n → K) :
    (SenModule.diagonal K d).senDet = ∏ i : Fin n, d i := by
  rw [SenModule.senDet, SenModule.diagonal, LinearMap.det_toLin', Matrix.det_diagonal]

/-- `SenModule.diagonal d` is diagonalizable. -/
theorem SenModule.isSenDiagonalizable_diagonal {n : ℕ} (d : Fin n → K) :
    (SenModule.diagonal K d).IsSenDiagonalizable := by
  refine SenModule.isSenDiagonalizable_of_eigenvector_basis (Pi.basisFun K (Fin n)) d fun i ↦ ?_
  ext j
  simp only [SenModule.diagonal, Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.basisFun_apply,
    Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h <;> [subst h; skip] <;> [ring; simp]

/-- Explicit action of the 2D Jordan block `Θ = [[0, 1], [0, 0]]`. -/
@[simp] theorem SenModule.jordanBlock2_op_apply (v : Fin 2 → K) :
    (SenModule.jordanBlock2 K).op v = ![v 1, 0] := by
  ext i; fin_cases i <;> simp [SenModule.jordanBlock2, Matrix.mulVec, dotProduct]

/-- The 2D Jordan block satisfies `Θ ^ 2 = 0` and `Θ ≠ 0`. -/
theorem SenModule.jordanBlock2_sq_eq_zero : (SenModule.jordanBlock2 K).op ^ 2 = 0 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  rw [sq, mul_apply_eq_comp, SenModule.jordanBlock2_op_apply, SenModule.jordanBlock2_op_apply]
  fin_cases i <;> simp

/-- The 2D Jordan block is non-zero: `Θ ≠ 0`. -/
theorem SenModule.jordanBlock2_ne_zero : (SenModule.jordanBlock2 K).op ≠ 0 := fun h ↦ by
  have hv := congrFun (LinearMap.congr_fun h ![0, 1]) 0; simp at hv

/-- The Sen polynomial of the 2D Jordan block is `X ^ 2`. -/
theorem SenModule.senPoly_jordanBlock2 : (SenModule.jordanBlock2 K).senPoly = X ^ 2 := by
  rw [SenModule.senPoly, SenModule.jordanBlock2, Matrix.charpoly_toLin', Matrix.charpoly,
    Matrix.det_fin_two]; simp [Matrix.charmatrix, sq]

/-- The Sen trace of the 2D Jordan block is `0`. -/
theorem SenModule.senTrace_jordanBlock2 : (SenModule.jordanBlock2 K).senTrace = 0 := by
  rw [SenModule.senTrace, SenModule.jordanBlock2, Matrix.trace_toLin'_eq, Matrix.trace_fin_two]
  simp

/-- The 2D Jordan block is **not** semisimple (nilpotent yet non-zero). -/
theorem SenModule.jordanBlock2_not_isSenSemisimple :
    ¬ (SenModule.jordanBlock2 K).IsSenSemisimple := fun hss ↦
  SenModule.jordanBlock2_ne_zero K <|
    Module.End.eq_zero_of_isNilpotent_isSemisimple ⟨2, SenModule.jordanBlock2_sq_eq_zero K⟩ hss

/-- The 2D Jordan block is **not** diagonalizable (even though `P_Θ = X^2` splits over `K`). -/
theorem SenModule.jordanBlock2_not_isSenDiagonalizable :
    ¬ (SenModule.jordanBlock2 K).IsSenDiagonalizable :=
  fun h ↦ SenModule.jordanBlock2_not_isSenSemisimple K h.isSenSemisimple

end Witnesses

end PaperLib.NumberTheory.LocalField.SenHodgeTate
