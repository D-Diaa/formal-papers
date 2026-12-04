/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.RepresentationType.Basic
public import PaperLib.RepresentationTheory.RepresentationType.ThreeKronecker
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Basic

import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.Functor.RingEquivEnd
import TauCeti.CategoryTheory.Preadditive.Indecomposable
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-!
# Tame/Wild Definitions and Brenner's Universality Theorem

This module defines the tame/wild representation-type predicates and proves Brenner's universality
theorem on canonical `TauCeti` carriers under standard Lean axioms:

1. **One-parameter polynomial families, tameness, representation embeddings, and wildness**:
   - `OneParamRepFamily k Q d`, `OneParamRepFamily.specialize`: Crawley-Boevey / Drozd
     polynomial families of representations.
   - `IsAtMostTameQuiver k Q`, `IsTameQuiver k Q`, `IsRepresentationEmbedding G`,
     `IsWildQuiver k Q`.
2. **Brenner's universality theorem (1974)**:
   - `BrennerMod k n M` and `brennerFunctor k n`: shift-and-column functor
     `ModuleCat (FreeAlgebra k (Fin n)) ⥤ ModuleCat (FreeAlgebra k (Fin 2))`, proved additive,
     full, faithful, exact (`brennerFunctor_shortExact_iff`), and finite-dimensionality preserving.
   - `exists_representationEmbedding_freeAlgebraTwo` and
     `IsWildQuiver.exists_representationEmbedding_of_finiteDimensional`: any wild quiver's
     representation category admits a representation embedding from `ModuleCat A` for every
     finite-dimensional `k`-algebra `A`.
   - `IsWildQuiver.not_isFiniteRepType`: every wild quiver has infinite representation type over
     every field `k`.

Base-case wildness/tameness theorems (`TwoLoop`, `Kronecker (Fin 3)`, `OneLoop`, and finite-field
sharpness) live in `PaperLib.RepresentationTheory.RepresentationType.TameWild`.
-/

@[expose] public section

namespace RepresentationType

open TauCeti CategoryTheory CategoryTheory.Limits
open scoped BigOperators ModuleCat Polynomial

universe u v w

/-! ### 1. One-Parameter Families, Tame Quivers, and Wild Quivers -/

section Definitions

/-- A **one-parameter polynomial representation family** of dimension vector `d : Q → ℕ` over a
field `k`, assigning to each arrow `a : i ⟶ j` a `k[X]`-linear map
`(Fin (d i) → k[X]) →ₗ[k[X]] (Fin (d j) → k[X])` (Crawley-Boevey 1988). -/
structure OneParamRepFamily (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q]
    (d : Q → ℕ) where
  /-- The `k[X]`-linear arrow map attached to each arrow `a : i ⟶ j`. -/
  arrowMap : ∀ {i j : Q}, (i ⟶ j) → (Fin (d i) → k[X]) →ₗ[k[X]] (Fin (d j) → k[X])

namespace OneParamRepFamily

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q] {d : Q → ℕ}

/-- Matrix entry `(r, s)` of `F.arrowMap e` over `k[X]`. -/
noncomputable def entry (F : OneParamRepFamily k Q d) {i j : Q} (e : i ⟶ j)
    (r : Fin (d j)) (s : Fin (d i)) : k[X] :=
  F.arrowMap e (Pi.single s 1) r

theorem entry_def (F : OneParamRepFamily k Q d) {i j : Q} (e : i ⟶ j)
    (r : Fin (d j)) (s : Fin (d i)) :
    F.entry e r s = F.arrowMap e (Pi.single s 1) r :=
  rfl

/-- Scalar evaluation of `F.arrowMap e` at `X = c` (`c : k`) as a `k`-linear map
`(Fin (d i) → k) →ₗ[k] (Fin (d j) → k)` (the specialization `F ⊗_{k[X]} k[X]/(X - c)`). -/
noncomputable def evalArrow (F : OneParamRepFamily k Q d) (c : k) {i j : Q} (e : i ⟶ j) :
    ModuleCat.of k (Fin (d i) → k) ⟶ ModuleCat.of k (Fin (d j) → k) :=
  ModuleCat.ofHom
    { toFun := fun v r ↦ ∑ s : Fin (d i), (F.entry e r s).eval c * v s
      map_add' := fun v w ↦ funext fun r ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ funext fun r ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring }

@[simp]
theorem evalArrow_apply (F : OneParamRepFamily k Q d) (c : k) {i j : Q} (e : i ⟶ j)
    (v : Fin (d i) → k) (r : Fin (d j)) :
    (F.evalArrow c e).hom v r = ∑ s : Fin (d i), (F.arrowMap e (Pi.single s 1) r).eval c * v s :=
  rfl

/-- Specialization `F(c) : QuiverRep.{u, v, w, u} k Q` of a `1`-parameter polynomial family `F`
at `c : k`, having vertex space `Fin (d i) → k` at each vertex `i : Q`. -/
noncomputable def specialize (F : OneParamRepFamily k Q d) (c : k) :
    QuiverRep.{u, v, w, u} k Q :=
  Paths.lift
    { obj := fun i ↦ ModuleCat.of k (Fin (d i) → k)
      map := fun e ↦ F.evalArrow c e }

@[simp]
theorem specialize_obj (F : OneParamRepFamily k Q d) (c : k) (i : Paths Q) :
    (F.specialize c).obj i = ModuleCat.of k (Fin (d i) → k) :=
  rfl

theorem specialize_isFinDim (F : OneParamRepFamily k Q d) (c : k) :
    IsFinDim k Q (F.specialize c) :=
  isFinDim_iff.mpr fun i ↦ by
    rw [specialize_obj]
    exact inferInstanceAs (FiniteDimensional k (Fin (d i) → k))

theorem specialize_dimVector (F : OneParamRepFamily k Q d) (c : k) :
    dimVector (F.specialize c) = d := by
  funext i
  rw [dimVector_apply]
  have hobj : (F.specialize c).obj ((Paths.of Q).obj i) = ModuleCat.of k (Fin (d i) → k) := rfl
  rw [hobj, Module.finrank_pi_fintype, Module.finrank_self]
  simp

end OneParamRepFamily

/-- Crawley-Boevey / Drozd **at-most-tame** condition for a quiver `Q` over a field `k`: for every
dimension vector `d : Q → ℕ`, there exist finitely many `1`-parameter polynomial representation
families `F₁, ..., Fₘ` of rank `d` such that the set of isomorphism classes in the skeleton of
finite-dimensional indecomposables of dimension vector `d` not isomorphic to any specialization
`Fₛ(c)` (`1 ≤ s ≤ m`, `c : k`) is finite. -/
def IsAtMostTameQuiver (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] : Prop :=
  ∀ d : Q → ℕ, ∃ (m : ℕ) (F : Fin m → OneParamRepFamily k Q d),
    {X : Skeleton (ObjectProperty.FullSubcategory
        (fun M : QuiverRep.{u, v, w, u} k Q ↦ IsFinDim k Q M ∧ Indecomposable M)) |
      dimVector ((fromSkeleton _).obj X).obj = d ∧
        ¬ ∃ (s : Fin m) (c : k),
          Nonempty (((fromSkeleton _).obj X).obj ≅ (F s).specialize c)}.Finite

theorem isAtMostTameQuiver_def (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] :
    IsAtMostTameQuiver k Q ↔
      ∀ d : Q → ℕ, ∃ (m : ℕ) (F : Fin m → OneParamRepFamily k Q d),
        {X : Skeleton (ObjectProperty.FullSubcategory
            (fun M : QuiverRep.{u, v, w, u} k Q ↦ IsFinDim k Q M ∧ Indecomposable M)) |
          dimVector ((fromSkeleton _).obj X).obj = d ∧
            ¬ ∃ (s : Fin m) (c : k),
              Nonempty (((fromSkeleton _).obj X).obj ≅ (F s).specialize c)}.Finite :=
  Iff.rfl

/-- A quiver `Q` has **tame representation type** over `k` if it is at most tame and does not have
finite representation type over `k`. -/
def IsTameQuiver (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] : Prop :=
  ¬ IsFiniteRepType.{u, v, w, u} k Q ∧ IsAtMostTameQuiver.{u, v, w} k Q

theorem isTameQuiver_def (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] :
    IsTameQuiver k Q ↔ ¬ IsFiniteRepType.{u, v, w, u} k Q ∧ IsAtMostTameQuiver.{u, v, w} k Q :=
  Iff.rfl

@[simp, grind =]
theorem isTameQuiver_iff (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] :
    IsTameQuiver k Q ↔ ¬ IsFiniteRepType.{u, v, w, u} k Q ∧ IsAtMostTameQuiver.{u, v, w} k Q :=
  Iff.rfl

/-- A `k`-linear additive functor `G : ModuleCat.{u} A ⥤ QuiverRep.{u, v, w, u} k Q` is a
**representation embedding** if it is exact on short exact sequences, sends finite-dimensional
`A`-modules to pointwise finite-dimensional representations of `Q`, preserves indecomposability on
finite-dimensional modules, and reflects isomorphisms between finite-dimensional modules. -/
structure IsRepresentationEmbedding {k : Type u} {Q : Type v} {A : Type*} [Field k]
    [_root_.Quiver.{w} Q] [Ring A] [Algebra k A]
    (G : ModuleCat.{u} A ⥤ QuiverRep.{u, v, w, u} k Q) : Prop where
  additive : G.Additive
  exact : ∀ S : ShortComplex (ModuleCat.{u} A), S.ShortExact → (S.map G).ShortExact
  preserves_finDim : ∀ M : ModuleCat.{u} A, FiniteDimensional k M → IsFinDim k Q (G.obj M)
  preserves_indecomposable : ∀ M : ModuleCat.{u} A,
    FiniteDimensional k M → Indecomposable M → Indecomposable (G.obj M)
  reflects_iso : ∀ M N : ModuleCat.{u} A,
    FiniteDimensional k M → FiniteDimensional k N →
      Nonempty (G.obj M ≅ G.obj N) → Nonempty (M ≅ N)

/-- A quiver `Q` has **wild representation type** over a field `k` if there exists a representation
embedding `ModuleCat.{u} (FreeAlgebra k (Fin 2)) ⥤ QuiverRep.{u, v, w, u} k Q`. -/
def IsWildQuiver (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] : Prop :=
  ∃ F : ModuleCat.{u} (FreeAlgebra k (Fin 2)) ⥤ QuiverRep.{u, v, w, u} k Q,
    IsRepresentationEmbedding F

theorem isWildQuiver_def (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] :
    IsWildQuiver k Q ↔
      ∃ F : ModuleCat.{u} (FreeAlgebra k (Fin 2)) ⥤ QuiverRep.{u, v, w, u} k Q,
        IsRepresentationEmbedding F :=
  Iff.rfl

@[simp, grind =]
theorem isWildQuiver_iff (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] :
    IsWildQuiver k Q ↔
      ∃ F : ModuleCat.{u} (FreeAlgebra k (Fin 2)) ⥤ QuiverRep.{u, v, w, u} k Q,
        IsRepresentationEmbedding F :=
  Iff.rfl

end Definitions

/-! ### 2. Restriction-of-Scalars Wrapper and Brenner's Functor -/

section Brenner

/-- Carrier wrapper for restriction of scalars along `ψ : B →+* A`, preserving the universe
`Type u` of `M`. -/
structure AlgRestrictMod {A B : Type*} [Ring A] [Ring B] (ψ : B →+* A) (M : Type u) : Type u where
  /-- Underlying element of `M`. -/
  val : M

attribute [ext] AlgRestrictMod

instance {A B : Type*} [Ring A] [Ring B] (ψ : B →+* A) (M : Type u) [AddCommGroup M] :
    AddCommGroup (AlgRestrictMod ψ M) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := AlgRestrictMod.ext (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := AlgRestrictMod.ext (zero_add x.val)
  add_zero x := AlgRestrictMod.ext (add_zero x.val)
  nsmul m x := ⟨m • x.val⟩
  nsmul_zero x := AlgRestrictMod.ext (zero_nsmul x.val)
  nsmul_succ m x := AlgRestrictMod.ext (succ_nsmul x.val m)
  neg x := ⟨-x.val⟩
  zsmul m x := ⟨m • x.val⟩
  zsmul_zero' x := AlgRestrictMod.ext (zero_zsmul x.val)
  zsmul_succ' m x := AlgRestrictMod.ext (SubNegMonoid.zsmul_succ' m x.val)
  zsmul_neg' m x := AlgRestrictMod.ext (SubNegMonoid.zsmul_neg' m x.val)
  neg_add_cancel x := AlgRestrictMod.ext (neg_add_cancel x.val)
  add_comm x y := AlgRestrictMod.ext (add_comm x.val y.val)

instance {A B : Type*} [Ring A] [Ring B] (ψ : B →+* A) (M : Type u)
    [AddCommGroup M] [Module A M] :
    Module B (AlgRestrictMod ψ M) where
  smul b x := ⟨ψ b • x.val⟩
  one_smul x := AlgRestrictMod.ext (by
    change ψ 1 • x.val = x.val
    rw [map_one, one_smul])
  mul_smul b₁ b₂ x := AlgRestrictMod.ext (by
    change ψ (b₁ * b₂) • x.val = ψ b₁ • (ψ b₂ • x.val)
    rw [map_mul, mul_smul])
  smul_zero b := AlgRestrictMod.ext (by
    change ψ b • (0 : M) = 0
    exact smul_zero _)
  smul_add b x y := AlgRestrictMod.ext (by
    change ψ b • (x.val + y.val) = ψ b • x.val + ψ b • y.val
    exact smul_add _ _ _)
  add_smul b₁ b₂ x := AlgRestrictMod.ext (by
    change ψ (b₁ + b₂) • x.val = ψ b₁ • x.val + ψ b₂ • x.val
    rw [map_add, add_smul])
  zero_smul x := AlgRestrictMod.ext (by
    change ψ 0 • x.val = 0
    rw [map_zero, zero_smul])

/-- Restriction-of-scalars functor along a `k`-algebra homomorphism `ψ : B →ₐ[k] A`, preserving
the underlying `k`-module structure and exactness. -/
noncomputable def algRestrictFunctor {k : Type u} {A B : Type*} [Field k] [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] (ψ : B →ₐ[k] A) :
    ModuleCat.{u} A ⥤ ModuleCat.{u} B where
  obj M := ModuleCat.of B (AlgRestrictMod ψ.toRingHom M)
  map {M N} f := ModuleCat.ofHom
    { toFun := fun m ↦ ⟨f.hom m.val⟩
      map_add' := fun x y ↦ AlgRestrictMod.ext (map_add f.hom x.val y.val)
      map_smul' := fun b m ↦ AlgRestrictMod.ext (by
        change f.hom (ψ b • m.val) = ψ b • f.hom m.val
        exact f.hom.map_smul (ψ b) m.val) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Carrier type `Fin (n + 2) → M` for Brenner's shift-and-column module over `k⟨X, Y⟩`. -/
abbrev BrennerShiftSpace (k : Type u) (n : ℕ) [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) : Type u :=
  Fin (n + 2) → M

/-- The `X`-shift linear operator on `Fin (n + 2) → M`. -/
def brennerXOp {k : Type u} {n : ℕ} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) :
    BrennerShiftSpace k n M →ₗ[k] BrennerShiftSpace k n M where
  toFun v p := if h : 0 < (p : ℕ) then v ⟨(p : ℕ) - 1, by omega⟩ else 0
  map_add' v w := funext fun p ↦ by
    change (if h : 0 < (p : ℕ) then (v + w) ⟨(p : ℕ) - 1, by omega⟩ else 0) =
      (if h : 0 < (p : ℕ) then v ⟨(p : ℕ) - 1, by omega⟩ else 0) +
        (if h : 0 < (p : ℕ) then w ⟨(p : ℕ) - 1, by omega⟩ else 0)
    by_cases h : 0 < (p : ℕ) <;> simp [h]
  map_smul' c v := funext fun p ↦ by
    change (if h : 0 < (p : ℕ) then (c • v) ⟨(p : ℕ) - 1, by omega⟩ else 0) =
      c • (if h : 0 < (p : ℕ) then v ⟨(p : ℕ) - 1, by omega⟩ else 0)
    by_cases h : 0 < (p : ℕ) <;> simp [h]

/-- The `Y`-column linear operator on `Fin (n + 2) → M`. -/
def brennerYOp {k : Type u} {n : ℕ} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) :
    BrennerShiftSpace k n M →ₗ[k] BrennerShiftSpace k n M where
  toFun v p :=
    if h0 : (p : ℕ) = 0 then v ⟨n + 1, by omega⟩
    else if h : (p : ℕ) ≤ n then
      FreeAlgebra.ι k (⟨(p : ℕ) - 1, by omega⟩ : Fin n) • v 0
    else 0
  map_add' v w := funext fun p ↦ by
    change (if h0 : (p : ℕ) = 0 then (v + w) ⟨n + 1, by omega⟩
        else if h : (p : ℕ) ≤ n then
          FreeAlgebra.ι k (⟨(p : ℕ) - 1, by omega⟩ : Fin n) • (v + w) 0 else 0) =
      (if h0 : (p : ℕ) = 0 then v ⟨n + 1, by omega⟩
        else if h : (p : ℕ) ≤ n then
          FreeAlgebra.ι k (⟨(p : ℕ) - 1, by omega⟩ : Fin n) • v 0 else 0) +
      (if h0 : (p : ℕ) = 0 then w ⟨n + 1, by omega⟩
        else if h : (p : ℕ) ≤ n then
          FreeAlgebra.ι k (⟨(p : ℕ) - 1, by omega⟩ : Fin n) • w 0 else 0)
    by_cases h0 : (p : ℕ) = 0
    · simp [h0]
    · by_cases hpn : (p : ℕ) ≤ n <;> simp [h0, hpn, smul_add]
  map_smul' c v := funext fun p ↦ by
    change (if h0 : (p : ℕ) = 0 then (c • v) ⟨n + 1, by omega⟩
        else if h : (p : ℕ) ≤ n then
          FreeAlgebra.ι k (⟨(p : ℕ) - 1, by omega⟩ : Fin n) • (c • v) 0 else 0) =
      c • (if h0 : (p : ℕ) = 0 then v ⟨n + 1, by omega⟩
        else if h : (p : ℕ) ≤ n then
          FreeAlgebra.ι k (⟨(p : ℕ) - 1, by omega⟩ : Fin n) • v 0 else 0)
    by_cases h0 : (p : ℕ) = 0
    · simp [h0]
    · by_cases hpn : (p : ℕ) ≤ n
      · simp only [h0, hpn, ↓reduceDIte, Pi.smul_apply]
        have hsc : ∀ z : M, c • z = (algebraMap k (FreeAlgebra k (Fin n)) c) • z := fun z ↦
          (algebraMap_smul (FreeAlgebra k (Fin n)) c z).symm
        rw [hsc (v 0), hsc (FreeAlgebra.ι k (⟨(p : ℕ) - 1, by omega⟩ : Fin n) • v 0),
          ← mul_smul, ← mul_smul, ← Algebra.commutes]
      · simp [h0, hpn]

/-- Algebra homomorphism defining the Brenner `k⟨X, Y⟩`-module action on `Fin (n + 2) → M`. -/
noncomputable def brennerAlgHom {k : Type u} {n : ℕ} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) :
    FreeAlgebra k (Fin 2) →ₐ[k] Module.End k (BrennerShiftSpace k n M) :=
  FreeAlgebra.lift k fun i : Fin 2 ↦ if i = 0 then brennerXOp M else brennerYOp M

/-- The `k⟨X, Y⟩`-module `BrennerMod k n M` attached to a `k⟨X₀, ..., X_{n-1}⟩`-module `M`,
carrying the tuple `toFun : Fin (n + 2) → M`. -/
structure BrennerMod (k : Type u) (n : ℕ) [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) : Type u where
  /-- Underlying `Fin (n + 2) → M` tuple. -/
  toFun : Fin (n + 2) → M

attribute [ext] BrennerMod

noncomputable instance (k : Type u) (n : ℕ) [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) :
    AddCommGroup (BrennerMod k n M) where
  add u v := ⟨u.toFun + v.toFun⟩
  add_assoc u v w := BrennerMod.ext (add_assoc u.toFun v.toFun w.toFun)
  zero := ⟨0⟩
  zero_add u := BrennerMod.ext (zero_add u.toFun)
  add_zero u := BrennerMod.ext (add_zero u.toFun)
  nsmul m u := ⟨m • u.toFun⟩
  nsmul_zero u := BrennerMod.ext (zero_nsmul u.toFun)
  nsmul_succ m u := BrennerMod.ext (succ_nsmul u.toFun m)
  neg u := ⟨-u.toFun⟩
  zsmul m u := ⟨m • u.toFun⟩
  zsmul_zero' u := BrennerMod.ext (zero_zsmul u.toFun)
  zsmul_succ' m u := BrennerMod.ext (SubNegMonoid.zsmul_succ' m u.toFun)
  zsmul_neg' m u := BrennerMod.ext (SubNegMonoid.zsmul_neg' m u.toFun)
  neg_add_cancel u := BrennerMod.ext (neg_add_cancel u.toFun)
  add_comm u v := BrennerMod.ext (add_comm u.toFun v.toFun)

noncomputable instance (k : Type u) (n : ℕ) [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) :
    Module (FreeAlgebra k (Fin 2)) (BrennerMod k n M) where
  smul r v := ⟨(brennerAlgHom M r) v.toFun⟩
  one_smul v := BrennerMod.ext (by
    change (brennerAlgHom M 1) v.toFun = v.toFun
    rw [map_one]
    rfl)
  mul_smul r s v := BrennerMod.ext (by
    change (brennerAlgHom M (r * s)) v.toFun =
      (brennerAlgHom M r) ((brennerAlgHom M s) v.toFun)
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply])
  smul_zero r := BrennerMod.ext (by
    change (brennerAlgHom M r) (0 : BrennerShiftSpace k n M) = 0
    exact map_zero _)
  smul_add r u v := BrennerMod.ext (by
    change (brennerAlgHom M r) (u.toFun + v.toFun) =
      (brennerAlgHom M r) u.toFun + (brennerAlgHom M r) v.toFun
    exact map_add _ _ _)
  add_smul r s v := BrennerMod.ext (by
    change (brennerAlgHom M (r + s)) v.toFun =
      (brennerAlgHom M r) v.toFun + (brennerAlgHom M s) v.toFun
    rw [map_add, LinearMap.add_apply])
  zero_smul v := BrennerMod.ext (by
    change (brennerAlgHom M 0) v.toFun = 0
    rw [map_zero, LinearMap.zero_apply])

@[simp]
private theorem brennerMod_add_toFun {k : Type u} {n : ℕ} [Field k]
    {M : ModuleCat.{u} (FreeAlgebra k (Fin n))} (u v : BrennerMod k n M) :
    (u + v).toFun = u.toFun + v.toFun := rfl

@[simp]
private theorem brennerMod_zero_toFun {k : Type u} {n : ℕ} [Field k]
    {M : ModuleCat.{u} (FreeAlgebra k (Fin n))} :
    (0 : BrennerMod k n M).toFun = 0 := rfl

private theorem brenner_smul_X {k : Type u} {n : ℕ} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) (v : BrennerMod k n M) :
    (FreeAlgebra.ι k (0 : Fin 2) • v : BrennerMod k n M) = ⟨brennerXOp M v.toFun⟩ := by
  ext p
  change ((brennerAlgHom M (FreeAlgebra.ι k (0 : Fin 2))) v.toFun) p = (brennerXOp M v.toFun) p
  rw [brennerAlgHom, FreeAlgebra.lift_ι_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

private theorem brenner_smul_Y {k : Type u} {n : ℕ} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) (v : BrennerMod k n M) :
    (FreeAlgebra.ι k (1 : Fin 2) • v : BrennerMod k n M) = ⟨brennerYOp M v.toFun⟩ := by
  ext p
  change ((brennerAlgHom M (FreeAlgebra.ι k (1 : Fin 2))) v.toFun) p = (brennerYOp M v.toFun) p
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [brennerAlgHom, FreeAlgebra.lift_ι_apply, ite_eq_right_iff.mpr (fun h ↦ (h10 h).elim)]

private theorem brenner_smul_algebraMap {k : Type u} {n : ℕ} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) (c : k) (v : BrennerMod k n M) :
    ((algebraMap k (FreeAlgebra k (Fin 2)) c) • v : BrennerMod k n M) =
      ⟨(c • v.toFun : BrennerShiftSpace k n M)⟩ := by
  ext p
  change ((brennerAlgHom M (algebraMap k (FreeAlgebra k (Fin 2)) c)) v.toFun) p =
    (c • v.toFun) p
  rw [AlgHom.commutes]
  rfl

private theorem brennerXOp_single {k : Type u} {n : ℕ} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) (q : ℕ) (hq : q ≤ n) (x : M) :
    brennerXOp M (Pi.single (⟨q, by omega⟩ : Fin (n + 2)) x : BrennerShiftSpace k n M) =
      (Pi.single (⟨q + 1, by omega⟩ : Fin (n + 2)) x : BrennerShiftSpace k n M) := by
  funext p
  change (if h : 0 < (p : ℕ) then
      (Pi.single (⟨q, by omega⟩ : Fin (n + 2)) x : Fin (n + 2) → M)
        ⟨(p : ℕ) - 1, by omega⟩ else 0) =
    (Pi.single (⟨q + 1, by omega⟩ : Fin (n + 2)) x : Fin (n + 2) → M) p
  simp only [Pi.single_apply, Fin.ext_iff]
  split_ifs <;> simp_all; omega

private theorem brennerXOp_pow_single_zero {k : Type u} {n : ℕ} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) (p : ℕ) (hp : p ≤ n + 1) (x : M) :
    (((FreeAlgebra.ι k (0 : Fin 2)) ^ p) •
        (⟨Pi.single (0 : Fin (n + 2)) x⟩ : BrennerMod k n M) : BrennerMod k n M) =
      (⟨Pi.single (⟨p, by omega⟩ : Fin (n + 2)) x⟩ : BrennerMod k n M) := by
  induction p with
  | zero =>
    change (1 : FreeAlgebra k (Fin 2)) • (⟨Pi.single (0 : Fin (n + 2)) x⟩ : BrennerMod k n M) = _
    rw [one_smul]
    rfl
  | succ p ih =>
    rw [pow_succ', mul_smul]
    change FreeAlgebra.ι k (0 : Fin 2) •
        (((FreeAlgebra.ι k (0 : Fin 2)) ^ p) •
          (⟨Pi.single (0 : Fin (n + 2)) x⟩ : BrennerMod k n M)) = _
    rw [ih (by omega), brenner_smul_X]
    exact BrennerMod.ext (brennerXOp_single M p (by omega) x)

private theorem brennerYOp_single_last {k : Type u} {n : ℕ} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) (x : M) :
    brennerYOp M (Pi.single (⟨n + 1, by omega⟩ : Fin (n + 2)) x : BrennerShiftSpace k n M) =
      (Pi.single (0 : Fin (n + 2)) x : BrennerShiftSpace k n M) := by
  funext p
  change (if h0 : (p : ℕ) = 0 then
      (Pi.single (⟨n + 1, by omega⟩ : Fin (n + 2)) x : Fin (n + 2) → M) ⟨n + 1, by omega⟩
    else if h : (p : ℕ) ≤ n then
      FreeAlgebra.ι k (⟨(p : ℕ) - 1, by omega⟩ : Fin n) •
        (Pi.single (⟨n + 1, by omega⟩ : Fin (n + 2)) x : Fin (n + 2) → M) 0
    else 0) = (Pi.single (0 : Fin (n + 2)) x : Fin (n + 2) → M) p
  by_cases hp0 : (p : ℕ) = 0
  · have hp_zero : p = 0 := Fin.ext hp0
    subst hp_zero
    simp
  · have hp_ne0 : p ≠ 0 := fun h ↦ hp0 (congrArg Fin.val h)
    by_cases hpn : (p : ℕ) ≤ n
    · have h0_ne_last : (0 : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by simp [Fin.ext_iff]
      simp only [hp0, ↓reduceDIte, hpn]
      rw [Pi.single_eq_of_ne h0_ne_last, Pi.single_eq_of_ne hp_ne0, smul_zero]
    · simp [hp0, hpn, hp_ne0]

private theorem brenner_smul_single_zero_apply {k : Type u} {n : ℕ} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) (x : M) (r : Fin n) :
    ((FreeAlgebra.ι k (1 : Fin 2) •
        (⟨Pi.single (0 : Fin (n + 2)) x⟩ : BrennerMod k n M) : BrennerMod k n M)).toFun
      ⟨(r : ℕ) + 1, by omega⟩ = FreeAlgebra.ι k r • x := by
  rw [brenner_smul_Y]
  have h1 : ((⟨(r : ℕ) + 1, by omega⟩ : Fin (n + 2)) : ℕ) ≠ 0 := by simp
  have h2 : ((⟨(r : ℕ) + 1, by omega⟩ : Fin (n + 2)) : ℕ) ≤ n := by
    change (r : ℕ) + 1 ≤ n; omega
  have h3 : (⟨((⟨(r : ℕ) + 1, by omega⟩ : Fin (n + 2)) : ℕ) - 1, by omega⟩ : Fin n) = r := by
    ext; simp
  change (if h0 : ((⟨(r : ℕ) + 1, by omega⟩ : Fin (n + 2)) : ℕ) = 0 then
      (Pi.single (0 : Fin (n + 2)) x : Fin (n + 2) → M) ⟨n + 1, by omega⟩
    else if h : ((⟨(r : ℕ) + 1, by omega⟩ : Fin (n + 2)) : ℕ) ≤ n then
      FreeAlgebra.ι k (⟨((⟨(r : ℕ) + 1, by omega⟩ : Fin (n + 2)) : ℕ) - 1, by omega⟩ : Fin n) •
        (Pi.single (0 : Fin (n + 2)) x : Fin (n + 2) → M) 0
    else 0) = FreeAlgebra.ι k r • x
  simp only [h1, ↓reduceDIte, h2, h3, Pi.single_eq_same]

/-- Morphism action of Brenner's functor on `ModuleCat (FreeAlgebra k (Fin n))`. -/
noncomputable def brennerMapHom {k : Type u} {n : ℕ} [Field k]
    {M N : ModuleCat.{u} (FreeAlgebra k (Fin n))} (f : M ⟶ N) :
    ModuleCat.of (FreeAlgebra k (Fin 2)) (BrennerMod k n M) ⟶
      ModuleCat.of (FreeAlgebra k (Fin 2)) (BrennerMod k n N) :=
  let g : BrennerMod k n M →+ BrennerMod k n N :=
    { toFun := fun v ↦ ⟨fun p ↦ f.hom (v.toFun p)⟩
      map_zero' := BrennerMod.ext (funext fun _ ↦ map_zero f.hom)
      map_add' := fun v w ↦ BrennerMod.ext (funext fun _ ↦ map_add f.hom _ _) }
  ModuleCat.ofHom
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r v ↦ by
        induction r using FreeAlgebra.induction generalizing v with
        | grade0 c =>
          change g ((algebraMap k (FreeAlgebra k (Fin 2)) c) • v) =
            (algebraMap k (FreeAlgebra k (Fin 2)) c) • g v
          rw [brenner_smul_algebraMap, brenner_smul_algebraMap]
          apply BrennerMod.ext; funext p
          change f.hom (c • v.toFun p) = c • f.hom (v.toFun p)
          have hsmul : c • v.toFun p = (algebraMap k (FreeAlgebra k (Fin n)) c) • v.toFun p :=
            (algebraMap_smul (FreeAlgebra k (Fin n)) c (v.toFun p)).symm
          have hsmul2 : c • f.hom (v.toFun p) =
              (algebraMap k (FreeAlgebra k (Fin n)) c) • f.hom (v.toFun p) :=
            (algebraMap_smul (FreeAlgebra k (Fin n)) c (f.hom (v.toFun p))).symm
          rw [hsmul, hsmul2, f.hom.map_smul]
        | grade1 i =>
          fin_cases i
          · change g (FreeAlgebra.ι k (0 : Fin 2) • v) = FreeAlgebra.ι k (0 : Fin 2) • g v
            rw [brenner_smul_X, brenner_smul_X]
            apply BrennerMod.ext; funext p
            change f.hom (if h : 0 < (p : ℕ) then v.toFun ⟨(p : ℕ) - 1, by omega⟩ else 0) =
              if h : 0 < (p : ℕ) then f.hom (v.toFun ⟨(p : ℕ) - 1, by omega⟩) else 0
            split_ifs <;> simp
          · change g (FreeAlgebra.ι k (1 : Fin 2) • v) = FreeAlgebra.ι k (1 : Fin 2) • g v
            rw [brenner_smul_Y, brenner_smul_Y]
            apply BrennerMod.ext; funext p
            change f.hom (if h0 : (p : ℕ) = 0 then v.toFun ⟨n + 1, by omega⟩
                else if h : (p : ℕ) ≤ n then
                  FreeAlgebra.ι k (⟨(p : ℕ) - 1, by omega⟩ : Fin n) • v.toFun 0 else 0) =
              if h0 : (p : ℕ) = 0 then f.hom (v.toFun ⟨n + 1, by omega⟩)
                else if h : (p : ℕ) ≤ n then
                  FreeAlgebra.ι k (⟨(p : ℕ) - 1, by omega⟩ : Fin n) • f.hom (v.toFun 0) else 0
            split_ifs
            · rfl
            · exact f.hom.map_smul _ _
            · exact map_zero f.hom
        | mul a b iha ihb =>
          change g ((a * b) • v) = (RingHom.id (FreeAlgebra k (Fin 2))) (a * b) • g v
          rw [RingHom.id_apply, mul_smul, mul_smul, iha (b • v), ihb v]
          rfl
        | add a b iha ihb =>
          change g ((a + b) • v) = (RingHom.id (FreeAlgebra k (Fin 2))) (a + b) • g v
          rw [RingHom.id_apply, add_smul, add_smul, g.map_add, iha v, ihb v]
          rfl }

/-- **Brenner's functor**
`ModuleCat.{u} (FreeAlgebra k (Fin n)) ⥤ ModuleCat.{u} (FreeAlgebra k (Fin 2))`,
mapping a `k⟨X₀, ..., X_{n-1}⟩`-module `M` to `M^{n+2}`. -/
noncomputable def brennerFunctor (k : Type u) (n : ℕ) [Field k] :
    ModuleCat.{u} (FreeAlgebra k (Fin n)) ⥤ ModuleCat.{u} (FreeAlgebra k (Fin 2)) where
  obj M := ModuleCat.of (FreeAlgebra k (Fin 2)) (BrennerMod k n M)
  map f := brennerMapHom f
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

theorem brennerFunctor_additive (k : Type u) (n : ℕ) [Field k] :
    (brennerFunctor k n).Additive where
  map_add {M N f g} := ModuleCat.hom_ext (LinearMap.ext fun (v : BrennerMod k n M) ↦
    BrennerMod.ext (funext fun p ↦ by
      change f.hom (v.toFun p) + g.hom (v.toFun p) = (f + g).hom (v.toFun p)
      rfl))

theorem brennerFunctor_faithful (k : Type u) (n : ℕ) [Field k] :
    (brennerFunctor k n).Faithful where
  map_injective {M N} f g hfg := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    have h0 := congrArg
      (fun φ : (brennerFunctor k n).obj M ⟶ (brennerFunctor k n).obj N ↦
        ((φ.hom (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) :
          BrennerMod k n N).toFun 0)) hfg
    change f.hom ((Pi.single (0 : Fin (n + 2)) m : Fin (n + 2) → M) 0) =
      g.hom ((Pi.single (0 : Fin (n + 2)) m : Fin (n + 2) → M) 0) at h0
    simpa using h0

theorem brennerFunctor_full (k : Type u) (n : ℕ) [Field k] :
    (brennerFunctor k n).Full where
  map_surjective {M N} φ := by
    let gK : (M : Type u) →ₗ[k] (N : Type u) :=
      { toFun := fun m ↦
          ((φ.hom (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) : BrennerMod k n N).toFun 0)
        map_add' := fun x y ↦ by
          have h := congrArg (fun u : BrennerMod k n N ↦ u.toFun 0)
            (map_add φ.hom (⟨Pi.single (0 : Fin (n + 2)) x⟩ : BrennerMod k n M)
              (⟨Pi.single (0 : Fin (n + 2)) y⟩ : BrennerMod k n M))
          have hadd : (⟨Pi.single (0 : Fin (n + 2)) (x + y)⟩ : BrennerMod k n M) =
              (⟨Pi.single (0 : Fin (n + 2)) x⟩ : BrennerMod k n M) +
                (⟨Pi.single (0 : Fin (n + 2)) y⟩ : BrennerMod k n M) := by
            ext q
            change (Pi.single (0 : Fin (n + 2)) (x + y) : Fin (n + 2) → M) q =
              (Pi.single (0 : Fin (n + 2)) x : Fin (n + 2) → M) q +
                (Pi.single (0 : Fin (n + 2)) y : Fin (n + 2) → M) q
            simp only [Pi.single_apply]
            split_ifs
            · rfl
            · exact (add_zero 0).symm
          rw [← hadd] at h
          exact h
        map_smul' := fun c x ↦ by
          have h := congrArg (fun u : BrennerMod k n N ↦ u.toFun 0)
            (φ.hom.map_smul (algebraMap k (FreeAlgebra k (Fin 2)) c)
              (⟨Pi.single (0 : Fin (n + 2)) x⟩ : BrennerMod k n M))
          have h1 : ((algebraMap k (FreeAlgebra k (Fin 2)) c) •
                (⟨Pi.single (0 : Fin (n + 2)) x⟩ : BrennerMod k n M)) =
              (⟨Pi.single (0 : Fin (n + 2)) (c • x)⟩ : BrennerMod k n M) := by
            rw [brenner_smul_algebraMap]
            ext p
            change (c • (Pi.single (0 : Fin (n + 2)) x : Fin (n + 2) → M)) p =
              (Pi.single (0 : Fin (n + 2)) (c • x) : Fin (n + 2) → M) p
            simp only [Pi.smul_apply, Pi.single_apply]
            split_ifs
            · exact (algebraMap_smul (FreeAlgebra k (Fin n)) c x).symm
            · simp
          have h2 : ((algebraMap k (FreeAlgebra k (Fin 2)) c) •
                (φ.hom (⟨Pi.single (0 : Fin (n + 2)) x⟩ : BrennerMod k n M) : BrennerMod k n N)) =
              ⟨(c • (φ.hom (⟨Pi.single (0 : Fin (n + 2)) x⟩ :
                BrennerMod k n M) : BrennerMod k n N).toFun :
                  BrennerShiftSpace k n N)⟩ :=
            brenner_smul_algebraMap N c _
          change ((φ.hom (⟨Pi.single (0 : Fin (n + 2)) (c • x)⟩ :
                BrennerMod k n M) : BrennerMod k n N).toFun 0) =
            c • ((φ.hom (⟨Pi.single (0 : Fin (n + 2)) x⟩ :
                BrennerMod k n M) : BrennerMod k n N).toFun 0)
          have h' : ((φ.hom ((algebraMap k (FreeAlgebra k (Fin 2)) c) •
                (⟨Pi.single (0 : Fin (n + 2)) x⟩ : BrennerMod k n M)) : BrennerMod k n N).toFun 0) =
              ((algebraMap k (FreeAlgebra k (Fin 2)) c) •
                (φ.hom (⟨Pi.single (0 : Fin (n + 2)) x⟩ :
                  BrennerMod k n M) : BrennerMod k n N)).toFun 0 := h
          rw [h1, h2] at h'
          exact h' }
    have hXtop : ∀ (w : BrennerMod k n N) (p : Fin (n + 2)),
        (((FreeAlgebra.ι k (0 : Fin 2)) ^ (n + 1)) • w : BrennerMod k n N).toFun p =
          if p = ⟨n + 1, by omega⟩ then w.toFun 0 else 0 := by
      intro w p
      have hdecomp : w =
          ∑ q : Fin (n + 2), (⟨Pi.single q (w.toFun q)⟩ : BrennerMod k n N) := by
        ext r
        have hsum : ∀ s : Finset (Fin (n + 2)),
            (∑ q ∈ s, (⟨Pi.single q (w.toFun q)⟩ : BrennerMod k n N)).toFun r =
              ∑ q ∈ s, (Pi.single q (w.toFun q) : Fin (n + 2) → N) r := fun s ↦ by
          induction s using Finset.induction with
          | empty => simp
          | @insert q t hqt ih => simp [Finset.sum_insert hqt, ih]
        rw [hsum Finset.univ]
        simp [Pi.single_apply]
      have hterm : ∀ q : Fin (n + 2),
          (((FreeAlgebra.ι k (0 : Fin 2)) ^ (n + 1)) •
              (⟨Pi.single q (w.toFun q)⟩ : BrennerMod k n N)) =
            if q = 0 then (⟨Pi.single ⟨n + 1, by omega⟩ (w.toFun 0)⟩ : BrennerMod k n N)
            else 0 := by
        intro q
        by_cases hq0 : q = 0
        · subst hq0
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
          exact brennerXOp_pow_single_zero N (n + 1) le_rfl (w.toFun 0)
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hq0 h).elim)]
          have hstep : ∀ s : ℕ, ((FreeAlgebra.ι k (0 : Fin 2)) ^ s) •
              (⟨Pi.single q (w.toFun q)⟩ : BrennerMod k n N) =
              if hs : (q : ℕ) + s < n + 2 then
                (⟨Pi.single ⟨(q : ℕ) + s, hs⟩ (w.toFun q)⟩ : BrennerMod k n N) else 0 := by
            intro s
            induction s with
            | zero =>
              have hz : ((FreeAlgebra.ι k (0 : Fin 2)) ^ 0) •
                  (⟨Pi.single q (w.toFun q)⟩ : BrennerMod k n N) =
                  (⟨Pi.single q (w.toFun q)⟩ : BrennerMod k n N) := by
                rw [pow_zero, one_smul]
              have hqlt : (q : ℕ) + 0 < n + 2 := q.isLt
              exact hz.trans (dite_eq_left_iff.mpr (fun h ↦ (h hqlt).elim)).symm
            | succ s ih =>
              rw [pow_succ', mul_smul]
              change FreeAlgebra.ι k (0 : Fin 2) •
                  (((FreeAlgebra.ι k (0 : Fin 2)) ^ s) •
                    (⟨Pi.single q (w.toFun q)⟩ : BrennerMod k n N)) = _
              rw [ih]
              split_ifs with h1 h2
              · rw [brenner_smul_X]
                exact BrennerMod.ext (brennerXOp_single N ((q : ℕ) + s) (by omega) (w.toFun q))
              · rw [brenner_smul_X]
                ext r
                change (if h : 0 < (r : ℕ) then
                  (Pi.single ⟨(q : ℕ) + s, h1⟩ (w.toFun q) : Fin (n + 2) → N)
                    ⟨(r : ℕ) - 1, by omega⟩ else 0) = 0
                split_ifs with hr0
                · rw [Pi.single_eq_of_ne]
                  intro heq
                  have hv := congrArg Fin.val heq
                  simp only at hv
                  omega
                · rfl
              · exfalso; omega
              · simp
          have hs := hstep (n + 1)
          have h0q : 1 ≤ (q : ℕ) := Fin.pos_iff_ne_zero.mpr hq0
          have hnot : ¬ (q : ℕ) + (n + 1) < n + 2 := by omega
          rw [dite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)] at hs
          exact hs
      have hsum_eq : (((FreeAlgebra.ι k (0 : Fin 2)) ^ (n + 1)) • w) =
          ∑ q : Fin (n + 2), (((FreeAlgebra.ι k (0 : Fin 2)) ^ (n + 1)) •
            (⟨Pi.single q (w.toFun q)⟩ : BrennerMod k n N)) := by
        conv_lhs => rw [hdecomp]
        exact Finset.smul_sum
      rw [hsum_eq]
      simp_rw [hterm]
      have hsum2 : ∀ s : Finset (Fin (n + 2)),
          (∑ q ∈ s,
            (if q = 0 then (⟨Pi.single ⟨n + 1, by omega⟩ (w.toFun 0)⟩ : BrennerMod k n N)
             else 0)).toFun p =
          ∑ q ∈ s,
            ((if q = 0 then (⟨Pi.single ⟨n + 1, by omega⟩ (w.toFun 0)⟩ : BrennerMod k n N)
              else 0)).toFun p := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp
        | @insert q t hqt ih =>
          rw [Finset.sum_insert hqt, Finset.sum_insert hqt, brennerMod_add_toFun, Pi.add_apply, ih]
      rw [hsum2 Finset.univ, Finset.sum_eq_single 0]
      · simp [Pi.single_apply]
      · intro q _ hq0
        rw [ite_eq_right_iff.mpr (fun h ↦ (hq0 h).elim)]
        rfl
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hlast : ∀ m : M,
        (φ.hom (⟨Pi.single ⟨n + 1, by omega⟩ m⟩ : BrennerMod k n M) : BrennerMod k n N) =
          (⟨Pi.single ⟨n + 1, by omega⟩ (gK m)⟩ : BrennerMod k n N) := by
      intro m
      have h1 : (φ.hom (⟨Pi.single ⟨n + 1, by omega⟩ m⟩ : BrennerMod k n M) : BrennerMod k n N) =
          (((FreeAlgebra.ι k (0 : Fin 2)) ^ (n + 1)) •
            (φ.hom (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) : BrennerMod k n N)) := by
        have hpow : (⟨Pi.single ⟨n + 1, by omega⟩ m⟩ : BrennerMod k n M) =
            ((FreeAlgebra.ι k (0 : Fin 2)) ^ (n + 1)) •
              (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) :=
          (brennerXOp_pow_single_zero M (n + 1) le_rfl m).symm
        change (φ.hom (⟨Pi.single ⟨n + 1, by omega⟩ m⟩ : BrennerMod k n M) : BrennerMod k n N) =
          ((FreeAlgebra.ι k (0 : Fin 2)) ^ (n + 1)) •
            (φ.hom (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) : BrennerMod k n N)
        conv_lhs => rw [hpow]
        exact φ.hom.map_smul ((FreeAlgebra.ι k (0 : Fin 2)) ^ (n + 1))
          (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M)
      apply BrennerMod.ext; funext p
      have h1p := congrArg (fun u : BrennerMod k n N ↦ u.toFun p) h1
      refine h1p.trans ?_
      have hX := hXtop (φ.hom (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) :
        BrennerMod k n N) p
      refine hX.trans ?_
      change (if p = ⟨n + 1, by omega⟩ then gK m else 0) =
        (Pi.single ⟨n + 1, by omega⟩ (gK m) : Fin (n + 2) → N) p
      simp [Pi.single_apply]
    have hzero : ∀ m : M,
        (φ.hom (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) : BrennerMod k n N) =
          (⟨Pi.single (0 : Fin (n + 2)) (gK m)⟩ : BrennerMod k n N) := by
      intro m
      have hY : (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) =
          FreeAlgebra.ι k (1 : Fin 2) •
            (⟨Pi.single ⟨n + 1, by omega⟩ m⟩ : BrennerMod k n M) := by
        rw [brenner_smul_Y, brennerYOp_single_last M m]
      have hstep1 : (φ.hom (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) :
            BrennerMod k n N) =
          FreeAlgebra.ι k (1 : Fin 2) •
            (φ.hom (⟨Pi.single ⟨n + 1, by omega⟩ m⟩ : BrennerMod k n M) : BrennerMod k n N) := by
        conv_lhs => rw [hY]
        exact φ.hom.map_smul (FreeAlgebra.ι k (1 : Fin 2))
          (⟨Pi.single ⟨n + 1, by omega⟩ m⟩ : BrennerMod k n M)
      rw [hstep1, hlast]
      exact (brenner_smul_Y N _).trans (BrennerMod.ext (brennerYOp_single_last N (gK m)))
    have hdiag : ∀ (p : Fin (n + 2)) (m : M),
        (φ.hom (⟨Pi.single p m⟩ : BrennerMod k n M) : BrennerMod k n N) =
          (⟨Pi.single p (gK m)⟩ : BrennerMod k n N) := by
      intro p m
      have hp : (p : ℕ) ≤ n + 1 := Nat.le_of_lt_succ p.isLt
      have h1 : (⟨Pi.single p m⟩ : BrennerMod k n M) =
          ((FreeAlgebra.ι k (0 : Fin 2)) ^ (p : ℕ)) •
            (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) :=
        (brennerXOp_pow_single_zero M (p : ℕ) hp m).symm
      have hsm : (φ.hom (((FreeAlgebra.ι k (0 : Fin 2)) ^ (p : ℕ)) •
            (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M)) : BrennerMod k n N) =
          ((FreeAlgebra.ι k (0 : Fin 2)) ^ (p : ℕ)) •
            (φ.hom (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) : BrennerMod k n N) :=
        φ.hom.map_smul ((FreeAlgebra.ι k (0 : Fin 2)) ^ (p : ℕ))
          (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M)
      rw [h1, hsm, hzero m]
      exact brennerXOp_pow_single_zero N (p : ℕ) hp (gK m)
    have hgen : ∀ (r : Fin n) (m : M), gK (FreeAlgebra.ι k r • m) = FreeAlgebra.ι k r • gK m := by
      intro r m
      have hl : (φ.hom (FreeAlgebra.ι k (1 : Fin 2) •
          (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) : BrennerMod k n M) :
            BrennerMod k n N).toFun ⟨(r : ℕ) + 1, by omega⟩ = gK (FreeAlgebra.ι k r • m) := by
        let y0 : BrennerMod k n M :=
          ⟨Pi.single (0 : Fin (n + 2)) ((FreeAlgebra.ι k (1 : Fin 2) •
            (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M)).toFun 0)⟩
        have hY : (FreeAlgebra.ι k (1 : Fin 2) •
            (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M)) =
            y0 + ∑ s : Fin n, (⟨Pi.single ⟨(s : ℕ) + 1, by omega⟩
              (FreeAlgebra.ι k s • m)⟩ : BrennerMod k n M) := by
          ext q
          have hsum_q : ∀ t : Finset (Fin n),
              (∑ s ∈ t, (⟨Pi.single ⟨(s : ℕ) + 1, by omega⟩
                (FreeAlgebra.ι k s • m)⟩ : BrennerMod k n M)).toFun q =
                ∑ s ∈ t, (Pi.single ⟨(s : ℕ) + 1, by omega⟩
                  (FreeAlgebra.ι k s • m) : Fin (n + 2) → M) q := fun t ↦ by
            induction t using Finset.induction with
            | empty => simp
            | @insert s t' hst ih => simp [Finset.sum_insert hst, ih]
          rw [brennerMod_add_toFun, Pi.add_apply, hsum_q Finset.univ]
          simp only [y0, Pi.single_apply, Fin.ext_iff]
          by_cases hq0 : (q : ℕ) = 0
          · have h0 : q = 0 := Fin.ext hq0
            subst h0
            simp
          · by_cases hqn : (q : ℕ) ≤ n
            · let r0 : Fin n := ⟨(q : ℕ) - 1, by omega⟩
              have hq_eq : q = ⟨(r0 : ℕ) + 1, by omega⟩ := by ext; simp [r0]; omega
              rw [hq_eq, ite_eq_right_iff.mpr (by simp)]
              simp only [zero_add]
              rw [Finset.sum_eq_single r0]
              · simp only [Fin.isValue, ↓reduceIte]
                exact brenner_smul_single_zero_apply M m r0
              · intro s _ hsne
                rw [ite_eq_right_iff]
                intro heq
                exfalso
                exact hsne (Fin.ext (by omega))
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · have hqn1 : (q : ℕ) = n + 1 := by omega
              rw [ite_eq_right_iff.mpr (by simp [hqn1])]
              rw [Finset.sum_eq_zero]
              · rw [zero_add, brenner_smul_Y]
                change (if h0 : (q : ℕ) = 0 then (Pi.single (0 : Fin (n + 2)) m : Fin (n + 2) → M)
                    ⟨n + 1, by omega⟩
                  else if h : (q : ℕ) ≤ n then
                    FreeAlgebra.ι k (⟨(q : ℕ) - 1, by omega⟩ : Fin n) •
                      (Pi.single (0 : Fin (n + 2)) m : Fin (n + 2) → M) 0
                  else 0) = 0
                rw [dite_eq_right_iff.mpr (fun h ↦ (hq0 h).elim),
                  dite_eq_right_iff.mpr (fun h ↦ (hqn h).elim)]
              · intro s _
                rw [ite_eq_right_iff.mpr (by omega)]
        let evalR : BrennerMod k n N →+ N :=
          { toFun := fun (u : BrennerMod k n N) ↦ u.toFun ⟨(r : ℕ) + 1, by omega⟩
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        have hφ_Y : (φ.hom (FreeAlgebra.ι k (1 : Fin 2) •
            (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M)) : BrennerMod k n N) =
            (φ.hom y0 : BrennerMod k n N) +
              ∑ s : Fin n, (φ.hom (⟨Pi.single ⟨(s : ℕ) + 1, by omega⟩
                (FreeAlgebra.ι k s • m)⟩ : BrennerMod k n M) : BrennerMod k n N) := by
          have haddφ : ∀ a b : BrennerMod k n M,
              (φ.hom (a + b) : BrennerMod k n N) = φ.hom a + φ.hom b :=
            fun a b ↦ φ.hom.map_add a b
          have hsumφ : ∀ (t : Finset (Fin n)) (g' : Fin n → BrennerMod k n M),
              (φ.hom (∑ s ∈ t, g' s) : BrennerMod k n N) =
                ∑ s ∈ t, (φ.hom (g' s) : BrennerMod k n N) := fun t g' ↦ by
            induction t using Finset.induction with
            | empty => exact φ.hom.map_zero
            | @insert s t' hst ih =>
              have hL : (∑ x ∈ insert s t', g' x) = g' s + ∑ x ∈ t', g' x :=
                Finset.sum_insert hst
              have hR : (∑ x ∈ insert s t', (φ.hom (g' x) : BrennerMod k n N)) =
                  (φ.hom (g' s) : BrennerMod k n N) +
                    ∑ x ∈ t', (φ.hom (g' x) : BrennerMod k n N) :=
                Finset.sum_insert hst
              exact (congrArg φ.hom hL).trans
                ((haddφ _ _).trans ((congrArg (_ + ·) ih).trans hR.symm))
          exact (congrArg φ.hom hY).trans
            ((haddφ _ _).trans (congrArg (_ + ·) (hsumφ Finset.univ _)))
        have hlhs_eq : (φ.hom (FreeAlgebra.ι k (1 : Fin 2) •
            (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M)) : BrennerMod k n N).toFun
            ⟨(r : ℕ) + 1, by omega⟩ =
          evalR (φ.hom y0) +
            ∑ s : Fin n, evalR (φ.hom (⟨Pi.single ⟨(s : ℕ) + 1, by omega⟩
              (FreeAlgebra.ι k s • m)⟩ : BrennerMod k n M)) := by
          have hc := congrArg evalR hφ_Y
          have ha : ∀ u v : BrennerMod k n N, evalR (u + v) = evalR u + evalR v := fun _ _ ↦ rfl
          have hs : ∀ (t : Finset (Fin n)) (f' : Fin n → BrennerMod k n N),
              evalR (∑ s ∈ t, f' s) = ∑ s ∈ t, evalR (f' s) := fun t f' ↦ by
            induction t using Finset.induction with
            | empty => rfl
            | @insert s t' hst ih => rw [Finset.sum_insert hst, Finset.sum_insert hst, ha, ih]
          exact hc.trans ((ha _ _).trans (congrArg (_ + ·) (hs Finset.univ _)))
        change (φ.hom (FreeAlgebra.ι k (1 : Fin 2) •
            (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M)) : BrennerMod k n N).toFun
            ⟨(r : ℕ) + 1, by omega⟩ = gK (FreeAlgebra.ι k r • m)
        rw [hlhs_eq]
        simp only [evalR, AddMonoidHom.coe_mk, ZeroHom.coe_mk, y0]
        simp_rw [hdiag]
        have h0val : (Pi.single (0 : Fin (n + 2))
            (gK ((FreeAlgebra.ι k (1 : Fin 2) •
              (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M)).toFun 0)) :
              Fin (n + 2) → N) ⟨(r : ℕ) + 1, by omega⟩ = 0 := by
          rw [Pi.single_eq_of_ne (by simp [Fin.ext_iff])]
        rw [h0val, zero_add, Finset.sum_eq_single r]
        · simp
        · intro s _ hsne
          rw [Pi.single_eq_of_ne]
          intro heq
          exact hsne (Fin.ext (by simpa [Fin.ext_iff] using heq.symm))
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hr : (FreeAlgebra.ι k (1 : Fin 2) •
          (φ.hom (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M) : BrennerMod k n N)).toFun
          ⟨(r : ℕ) + 1, by omega⟩ = FreeAlgebra.ι k r • gK m := by
        rw [hzero m]
        exact brenner_smul_single_zero_apply N (gK m) r
      have hcomm := congrArg (fun u : BrennerMod k n N ↦ u.toFun ⟨(r : ℕ) + 1, by omega⟩)
        (φ.hom.map_smul (FreeAlgebra.ι k (1 : Fin 2))
          (⟨Pi.single (0 : Fin (n + 2)) m⟩ : BrennerMod k n M))
      exact hl.symm.trans (hcomm.trans hr)
    let f : M ⟶ N := ModuleCat.ofHom
      { toFun := gK
        map_add' := gK.map_add
        map_smul' := fun r m ↦ by
          induction r using FreeAlgebra.induction generalizing m with
          | grade0 c =>
            change gK ((algebraMap k (FreeAlgebra k (Fin n)) c) • m) =
              (algebraMap k (FreeAlgebra k (Fin n)) c) • gK m
            have h1 : (algebraMap k (FreeAlgebra k (Fin n)) c) • m = c • m :=
              algebraMap_smul _ c m
            have h2 : (algebraMap k (FreeAlgebra k (Fin n)) c) • gK m = c • gK m :=
              algebraMap_smul _ c (gK m)
            rw [h1, h2, gK.map_smul]
          | grade1 i => exact hgen i m
          | mul a b iha ihb =>
            change gK ((a * b) • m) = (a * b) • gK m
            rw [mul_smul, mul_smul]
            have h1 : gK (a • b • m) = a • gK (b • m) := iha (b • m)
            have h2 : gK (b • m) = b • gK m := ihb m
            rw [h1, h2]
          | add a b iha ihb =>
            change gK ((a + b) • m) = (a + b) • gK m
            rw [add_smul, add_smul, gK.map_add]
            have h1 : gK (a • m) = a • gK m := iha m
            have h2 : gK (b • m) = b • gK m := ihb m
            rw [h1, h2] }
    refine ⟨f, ModuleCat.hom_ext (LinearMap.ext fun (v : BrennerMod k n M) ↦ ?_)⟩
    have hv : v =
        ∑ p : Fin (n + 2), (⟨Pi.single p (v.toFun p)⟩ : BrennerMod k n M) := by
      ext q
      have hsum_q : ∀ s : Finset (Fin (n + 2)),
          (∑ p ∈ s, (⟨Pi.single p (v.toFun p)⟩ : BrennerMod k n M)).toFun q =
            ∑ p ∈ s, (Pi.single p (v.toFun p) : Fin (n + 2) → M) q := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp
        | @insert p t hpt ih => simp [Finset.sum_insert hpt, ih]
      rw [hsum_q Finset.univ]
      simp [Pi.single_apply]
    change (brennerMapHom f).hom v = φ.hom v
    have hlhs : (brennerMapHom f).hom v =
        ∑ p : Fin (n + 2),
          (brennerMapHom f).hom (⟨Pi.single p (v.toFun p)⟩ : BrennerMod k n M) := by
      have hm := map_sum (brennerMapHom f).hom
        (fun p : Fin (n + 2) ↦ (⟨Pi.single p (v.toFun p)⟩ : BrennerMod k n M)) Finset.univ
      change (brennerMapHom f).hom v = _
      conv_lhs => rw [hv]
      exact hm
    have hrhs : (φ.hom v : BrennerMod k n N) =
        ∑ p : Fin (n + 2),
          (φ.hom (⟨Pi.single p (v.toFun p)⟩ : BrennerMod k n M) : BrennerMod k n N) := by
      have hm := map_sum φ.hom
        (fun p : Fin (n + 2) ↦ (⟨Pi.single p (v.toFun p)⟩ : BrennerMod k n M)) Finset.univ
      conv_lhs => rw [hv]
      exact hm
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hdiag p (v.toFun p)]
    ext q
    change f.hom ((Pi.single p (v.toFun p) : Fin (n + 2) → M) q) =
      (Pi.single p (gK (v.toFun p)) : Fin (n + 2) → N) q
    simp only [Pi.single_apply]
    split_ifs with hqp
    · rfl
    · exact map_zero f.hom

theorem brennerFunctor_shortExact_iff {k : Type u} {n : ℕ} [Field k]
    (S : ShortComplex (ModuleCat.{u} (FreeAlgebra k (Fin n)))) :
    let _ := brennerFunctor_additive k n
    (S.map (brennerFunctor k n)).ShortExact ↔ S.ShortExact := by
  let _ : (brennerFunctor k n).Additive := brennerFunctor_additive k n
  have h1 : ∀ {A B : ModuleCat.{u} (FreeAlgebra k (Fin n))} (f : A ⟶ B),
      Function.Injective ((brennerFunctor k n).map f).hom ↔ Function.Injective f.hom := by
    intro A B f
    constructor
    · intro hinj x y hxy
      have hsingle : ((brennerFunctor k n).map f).hom
            (⟨Pi.single (0 : Fin (n + 2)) x⟩ : BrennerMod k n A) =
          ((brennerFunctor k n).map f).hom
            (⟨Pi.single (0 : Fin (n + 2)) y⟩ : BrennerMod k n A) := by
        apply BrennerMod.ext; funext p
        change f.hom ((Pi.single (0 : Fin (n + 2)) x : Fin (n + 2) → A) p) =
          f.hom ((Pi.single (0 : Fin (n + 2)) y : Fin (n + 2) → A) p)
        simp only [Pi.single_apply]
        split_ifs <;> simp [hxy]
      exact congrArg (fun u : BrennerMod k n A ↦ u.toFun 0) (hinj hsingle)
    · intro hinj (v : BrennerMod k n A) (w : BrennerMod k n A) hvw
      apply BrennerMod.ext; funext p
      exact hinj (congrArg (fun u : BrennerMod k n B ↦ u.toFun p) hvw)
  have h2 : ∀ {A B : ModuleCat.{u} (FreeAlgebra k (Fin n))} (g : A ⟶ B),
      Function.Surjective ((brennerFunctor k n).map g).hom ↔ Function.Surjective g.hom := by
    intro A B g
    constructor
    · intro hsurj z
      obtain ⟨(w : BrennerMod k n A), hw⟩ :=
        hsurj (⟨Pi.single (0 : Fin (n + 2)) z⟩ : BrennerMod k n B)
      exact ⟨w.toFun 0, congrArg (fun u : BrennerMod k n B ↦ u.toFun 0) hw⟩
    · intro hsurj (w : BrennerMod k n B)
      choose s hs using fun p ↦ hsurj (w.toFun p)
      exact ⟨(⟨s⟩ : BrennerMod k n A), BrennerMod.ext (funext hs)⟩
  have h3 : Function.Exact ((brennerFunctor k n).map S.f).hom
        ((brennerFunctor k n).map S.g).hom ↔
      Function.Exact S.f.hom S.g.hom := by
    constructor
    · intro hex y
      constructor
      · intro hy
        have hy0 : ((brennerFunctor k n).map S.g).hom
            (⟨Pi.single (0 : Fin (n + 2)) y⟩ : BrennerMod k n S.X₂) = 0 := by
          apply BrennerMod.ext; funext p
          change S.g.hom ((Pi.single (0 : Fin (n + 2)) y : Fin (n + 2) → S.X₂) p) = 0
          simp only [Pi.single_apply]
          split_ifs
          · exact hy
          · exact map_zero S.g.hom
        obtain ⟨(x : BrennerMod k n S.X₁), hx⟩ :=
          (hex (⟨Pi.single (0 : Fin (n + 2)) y⟩ : BrennerMod k n S.X₂)).mp hy0
        exact ⟨x.toFun 0, congrArg (fun u : BrennerMod k n S.X₂ ↦ u.toFun 0) hx⟩
      · rintro ⟨x, rfl⟩
        exact congrArg (fun u : BrennerMod k n S.X₃ ↦ u.toFun 0)
          ((hex (⟨Pi.single (0 : Fin (n + 2)) (S.f.hom x)⟩ : BrennerMod k n S.X₂)).mpr
            ⟨⟨Pi.single (0 : Fin (n + 2)) x⟩, by
              apply BrennerMod.ext; funext p
              change S.f.hom ((Pi.single (0 : Fin (n + 2)) x : Fin (n + 2) → S.X₁) p) =
                (Pi.single (0 : Fin (n + 2)) (S.f.hom x) : Fin (n + 2) → S.X₂) p
              simp only [Pi.single_apply]
              split_ifs <;> simp⟩)
    · intro hex (v : BrennerMod k n S.X₂)
      constructor
      · intro hv
        choose s hs using fun p ↦ (hex (v.toFun p)).mp
          (congrArg (fun u : BrennerMod k n S.X₃ ↦ u.toFun p) hv)
        exact ⟨(⟨s⟩ : BrennerMod k n S.X₁), BrennerMod.ext (funext hs)⟩
      · rintro ⟨(x : BrennerMod k n S.X₁), rfl⟩
        apply BrennerMod.ext; funext p
        exact (hex (S.f.hom (x.toFun p))).mpr ⟨x.toFun p, rfl⟩
  constructor
  · intro hB
    exact
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr
          (h3.mp ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hB.exact))
        mono_f := (ModuleCat.mono_iff_injective S.f).mpr ((h1 S.f).mp hB.moduleCat_injective_f)
        epi_g := (ModuleCat.epi_iff_surjective S.g).mpr ((h2 S.g).mp hB.moduleCat_surjective_g) }
  · intro hS
    exact
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
          (h3.mpr ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact))
        mono_f := (ModuleCat.mono_iff_injective _).mpr ((h1 S.f).mpr hS.moduleCat_injective_f)
        epi_g := (ModuleCat.epi_iff_surjective _).mpr ((h2 S.g).mpr hS.moduleCat_surjective_g) }

theorem brennerFunctor_preserves_finiteDimensional {k : Type u} {n : ℕ} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin n))) (hM : FiniteDimensional k M) :
    let _ : Module k ((brennerFunctor k n).obj M) :=
      Module.compHom ((brennerFunctor k n).obj M) (algebraMap k (FreeAlgebra k (Fin 2)))
    FiniteDimensional k ((brennerFunctor k n).obj M) := by
  let _ : Module k ((brennerFunctor k n).obj M) :=
    Module.compHom ((brennerFunctor k n).obj M) (algebraMap k (FreeAlgebra k (Fin 2)))
  refine Module.Finite.equiv (LinearEquiv.ofBijective
    ({ toFun := fun v ↦ (⟨v⟩ : BrennerMod k n M)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun c v ↦ by
         change (⟨c • v⟩ : BrennerMod k n M) =
           ((algebraMap k (FreeAlgebra k (Fin 2)) c) • (⟨v⟩ : BrennerMod k n M) : BrennerMod k n M)
         rw [brenner_smul_algebraMap] } :
      (Fin (n + 2) → (M : Type u)) →ₗ[k] (brennerFunctor k n).obj M)
    ⟨fun _ _ h ↦ congrArg BrennerMod.toFun h, fun (v : BrennerMod k n M) ↦ ⟨v.toFun, rfl⟩⟩)

/-- **Brenner's universality theorem** at the algebra level: for every finite-dimensional
`k`-algebra `A`, there exists an additive, exact, full, faithful functor
`ModuleCat.{u} A ⥤ ModuleCat.{u} (FreeAlgebra k (Fin 2))` preserving finite-dimensionality over `k`
(and hence preserving indecomposability and reflecting isomorphisms). -/
theorem exists_representationEmbedding_freeAlgebraTwo (k : Type u) (A : Type*)
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] :
    ∃ G : ModuleCat.{u} A ⥤ ModuleCat.{u} (FreeAlgebra k (Fin 2)),
      ∃ hG : G.Additive,
        (∀ S : ShortComplex (ModuleCat.{u} A), S.ShortExact →
          let _ := hG
          (S.map G).ShortExact) ∧
        G.Full ∧ G.Faithful ∧
        (∀ M : ModuleCat.{u} A, FiniteDimensional k M → FiniteDimensional k (G.obj M)) := by
  classical
  let n := Module.finrank k A
  let b := Module.finBasis k A
  let ψ : FreeAlgebra k (Fin n) →ₐ[k] A := FreeAlgebra.lift k b
  have hsurj : Function.Surjective ψ := by
    intro a
    refine ⟨∑ i : Fin n, algebraMap k (FreeAlgebra k (Fin n)) (b.repr a i) *
        FreeAlgebra.ι k i, ?_⟩
    rw [map_sum]
    have hterm : ∀ i : Fin n,
        ψ (algebraMap k (FreeAlgebra k (Fin n)) (b.repr a i) * FreeAlgebra.ι k i) =
          b.repr a i • b i := fun i ↦ by
      rw [map_mul, AlgHom.commutes]
      change algebraMap k A (b.repr a i) * FreeAlgebra.lift k b (FreeAlgebra.ι k i) = _
      rw [FreeAlgebra.lift_ι_apply, Algebra.smul_def]
    simp_rw [hterm]
    exact b.sum_repr a
  let Rψ : ModuleCat.{u} A ⥤ ModuleCat.{u} (FreeAlgebra k (Fin n)) := algRestrictFunctor ψ
  let Rψ_add : Rψ.Additive :=
    { map_add := fun {_ _ f g} ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦ by
        change AlgRestrictMod.mk ((f.hom m.val) + (g.hom m.val)) =
          AlgRestrictMod.mk ((f + g).hom m.val)
        rfl) }
  let Rψ_faith : Rψ.Faithful :=
    { map_injective := fun {_ _ f g} hfg ↦
        ModuleCat.hom_ext (LinearMap.ext fun m ↦
          congrArg (fun φ : Rψ.obj _ ⟶ Rψ.obj _ ↦ (φ.hom (⟨m⟩ : AlgRestrictMod _ _)).val) hfg) }
  let Rψ_full : Rψ.Full := by
    refine ⟨fun {M N} φ ↦ ?_⟩
    refine ⟨ModuleCat.ofHom
      { toFun := fun m ↦ (φ.hom (⟨m⟩ : AlgRestrictMod ψ.toRingHom M)).val
        map_add' := fun x y ↦
          congrArg AlgRestrictMod.val (φ.hom.map_add (⟨x⟩ : AlgRestrictMod _ _) ⟨y⟩)
        map_smul' := fun a m ↦ by
          obtain ⟨r, rfl⟩ := hsurj a
          have h := congrArg AlgRestrictMod.val (φ.hom.map_smul r (⟨m⟩ : AlgRestrictMod _ _))
          exact h },
      ModuleCat.hom_ext (LinearMap.ext fun m ↦ rfl)⟩
  let _ := Rψ_add
  let _ := Rψ_faith
  let _ := Rψ_full
  let _ : (brennerFunctor k n).Additive := brennerFunctor_additive k n
  let _ : (brennerFunctor k n).Faithful := brennerFunctor_faithful k n
  let _ : (brennerFunctor k n).Full := brennerFunctor_full k n
  let G := Rψ ⋙ brennerFunctor k n
  have hG_add : G.Additive :=
    { map_add := fun {M N f g} ↦ by
        change (brennerFunctor k n).map (Rψ.map (f + g)) =
          (brennerFunctor k n).map (Rψ.map f) + (brennerFunctor k n).map (Rψ.map g)
        rw [Rψ.map_add, (brennerFunctor k n).map_add] }
  have hG_full : G.Full := Functor.Full.comp Rψ (brennerFunctor k n)
  have hG_faith : G.Faithful := Functor.Faithful.comp Rψ (brennerFunctor k n)
  refine ⟨G, hG_add, fun S hS ↦ ?_, hG_full, hG_faith, fun M hM ↦ ?_⟩
  · have hexS : Function.Exact (Rψ.map S.f).hom (Rψ.map S.g).hom := by
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
      intro y
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := (hex y.val).mp (congrArg AlgRestrictMod.val hy)
        exact ⟨⟨x⟩, AlgRestrictMod.ext hx⟩
      · rintro ⟨x, rfl⟩
        exact AlgRestrictMod.ext ((hex (S.f.hom x.val)).mpr ⟨x.val, rfl⟩)
    have hinjS : Function.Injective (Rψ.map S.f).hom := fun x y hxy ↦
      AlgRestrictMod.ext (hS.moduleCat_injective_f (congrArg AlgRestrictMod.val hxy))
    have hsurjS : Function.Surjective (Rψ.map S.g).hom := fun z ↦ by
      obtain ⟨w, hw⟩ := hS.moduleCat_surjective_g z.val
      exact ⟨⟨w⟩, AlgRestrictMod.ext hw⟩
    have hSR : (S.map Rψ).ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map Rψ)).mpr hexS
        mono_f := (ModuleCat.mono_iff_injective (S.map Rψ).f).mpr hinjS
        epi_g := (ModuleCat.epi_iff_surjective (S.map Rψ).g).mpr hsurjS }
    change ((S.map Rψ).map (brennerFunctor k n)).ShortExact
    exact (brennerFunctor_shortExact_iff (S.map Rψ)).mpr hSR
  · have hfdR : FiniteDimensional k (Rψ.obj M) := by
      let _ : Module k (Rψ.obj M) :=
        Module.compHom (Rψ.obj M) (algebraMap k (FreeAlgebra k (Fin n)))
      refine Module.Finite.equiv (LinearEquiv.ofBijective
        ({ toFun := fun m ↦ (⟨m⟩ : AlgRestrictMod ψ.toRingHom M)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun c m ↦ by
             change (⟨c • m⟩ : AlgRestrictMod ψ.toRingHom M) =
               ⟨ψ (algebraMap k (FreeAlgebra k (Fin n)) c) • m⟩
             rw [AlgHom.commutes, algebraMap_smul] } :
          (M : Type u) →ₗ[k] Rψ.obj M)
        ⟨fun _ _ h ↦ congrArg AlgRestrictMod.val h,
         fun (m : AlgRestrictMod ψ.toRingHom M) ↦ ⟨m.val, rfl⟩⟩)
    exact brennerFunctor_preserves_finiteDimensional (Rψ.obj M) hfdR

/-- If `Q` is wild over `k`, then for **every** finite-dimensional `k`-algebra `A`, `QuiverRep k Q`
admits a representation embedding from `ModuleCat.{u} A` (matching the textbook definition of
wildness: its representation problem contains that of every finite-dimensional `k`-algebra). -/
theorem IsWildQuiver.exists_representationEmbedding_of_finiteDimensional {k : Type u} {Q : Type v}
    [Field k] [_root_.Quiver.{w} Q] (hwild : IsWildQuiver k Q)
    (A : Type*) [Ring A] [Algebra k A] [FiniteDimensional k A] :
    ∃ H : ModuleCat.{u} A ⥤ QuiverRep.{u, v, w, u} k Q, IsRepresentationEmbedding H := by
  obtain ⟨F, hF⟩ := hwild
  obtain ⟨G, hGadd, hGex, hGfull, hGfaith, hGfd⟩ :=
    exists_representationEmbedding_freeAlgebraTwo k A
  let _ := hF.additive
  let _ := hGadd
  let _ := hGfull
  let _ := hGfaith
  have hGF_add : (G ⋙ F).Additive :=
    { map_add := fun {M N f g} ↦ by
        change F.map (G.map (f + g)) = F.map (G.map f) + F.map (G.map g)
        rw [G.map_add, F.map_add] }
  refine ⟨G ⋙ F, ?_⟩
  refine
    { additive := hGF_add
      exact := fun S hS ↦ by
        change ((S.map G).map F).ShortExact
        exact hF.exact (S.map G) (hGex S hS)
      preserves_finDim := fun M hM ↦ hF.preserves_finDim _ (hGfd M hM)
      preserves_indecomposable := fun M hM hMind ↦ by
        have hindG : Indecomposable (G.obj M) :=
          G.indecomposable_obj_of_map_bijective hMind
            ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective M _)
        exact hF.preserves_indecomposable (G.obj M) (hGfd M hM) hindG
      reflects_iso := fun M N hM hN ⟨e⟩ ↦ by
        obtain ⟨eG⟩ := hF.reflects_iso (G.obj M) (G.obj N) (hGfd M hM) (hGfd N hN) ⟨e⟩
        exact ⟨(Functor.FullyFaithful.ofFullyFaithful G).preimageIso eG⟩ }

end Brenner

/-! ### 3. Unconditional Wildness Implies Infinite Representation Type -/

section WildInfinite

private noncomputable def truncatedFreeAlgHom (k : Type u) [Field k] (n : ℕ) :
    FreeAlgebra k (Fin 2) →ₐ[k] Module.End k (AdjoinRoot ((Polynomial.X : k[X]) ^ (n + 1))) :=
  FreeAlgebra.lift k fun i : Fin 2 ↦
    if i = 0 then LinearMap.mulLeft k (AdjoinRoot.root ((Polynomial.X : k[X]) ^ (n + 1))) else 0

private structure TruncatedFreeAlgMod (k : Type u) [Field k] (n : ℕ) : Type u where
  val : AdjoinRoot ((Polynomial.X : k[X]) ^ (n + 1))

attribute [ext] TruncatedFreeAlgMod

private noncomputable instance (k : Type u) [Field k] (n : ℕ) :
    AddCommGroup (TruncatedFreeAlgMod k n) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := TruncatedFreeAlgMod.ext (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := TruncatedFreeAlgMod.ext (zero_add x.val)
  add_zero x := TruncatedFreeAlgMod.ext (add_zero x.val)
  nsmul m x := ⟨m • x.val⟩
  nsmul_zero x := TruncatedFreeAlgMod.ext (zero_nsmul x.val)
  nsmul_succ m x := TruncatedFreeAlgMod.ext (succ_nsmul x.val m)
  neg x := ⟨-x.val⟩
  zsmul m x := ⟨m • x.val⟩
  zsmul_zero' x := TruncatedFreeAlgMod.ext (zero_zsmul x.val)
  zsmul_succ' m x := TruncatedFreeAlgMod.ext (SubNegMonoid.zsmul_succ' m x.val)
  zsmul_neg' m x := TruncatedFreeAlgMod.ext (SubNegMonoid.zsmul_neg' m x.val)
  neg_add_cancel x := TruncatedFreeAlgMod.ext (neg_add_cancel x.val)
  add_comm x y := TruncatedFreeAlgMod.ext (add_comm x.val y.val)

private noncomputable instance (k : Type u) [Field k] (n : ℕ) :
    Module (FreeAlgebra k (Fin 2)) (TruncatedFreeAlgMod k n) where
  smul r y := ⟨(truncatedFreeAlgHom k n r) y.val⟩
  one_smul y := TruncatedFreeAlgMod.ext (by
    change (truncatedFreeAlgHom k n 1) y.val = y.val
    rw [map_one]
    rfl)
  mul_smul r s y := TruncatedFreeAlgMod.ext (by
    change (truncatedFreeAlgHom k n (r * s)) y.val =
      (truncatedFreeAlgHom k n r) ((truncatedFreeAlgHom k n s) y.val)
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply])
  smul_zero r := TruncatedFreeAlgMod.ext (by
    change (truncatedFreeAlgHom k n r) (0 : AdjoinRoot ((Polynomial.X : k[X]) ^ (n + 1))) = 0
    exact map_zero _)
  smul_add r x y := TruncatedFreeAlgMod.ext (by
    change (truncatedFreeAlgHom k n r) (x.val + y.val) =
      (truncatedFreeAlgHom k n r) x.val + (truncatedFreeAlgHom k n r) y.val
    exact map_add _ _ _)
  add_smul r s y := TruncatedFreeAlgMod.ext (by
    change (truncatedFreeAlgHom k n (r + s)) y.val =
      (truncatedFreeAlgHom k n r) y.val + (truncatedFreeAlgHom k n s) y.val
    rw [map_add, LinearMap.add_apply])
  zero_smul y := TruncatedFreeAlgMod.ext (by
    change (truncatedFreeAlgHom k n 0) y.val = 0
    rw [map_zero, LinearMap.zero_apply])

private theorem truncatedFreeAlgMod_smul_X (k : Type u) [Field k] (n : ℕ)
    (y : TruncatedFreeAlgMod k n) :
    (FreeAlgebra.ι k (0 : Fin 2) • y : TruncatedFreeAlgMod k n) =
      ⟨AdjoinRoot.root ((Polynomial.X : k[X]) ^ (n + 1)) * y.val⟩ := by
  apply TruncatedFreeAlgMod.ext
  change (truncatedFreeAlgHom k n (FreeAlgebra.ι k (0 : Fin 2))) y.val = _
  rw [truncatedFreeAlgHom, FreeAlgebra.lift_ι_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  rfl

private theorem truncatedFreeAlgMod_smul_algebraMap (k : Type u) [Field k] (n : ℕ) (c : k)
    (y : TruncatedFreeAlgMod k n) :
    ((algebraMap k (FreeAlgebra k (Fin 2)) c) • y : TruncatedFreeAlgMod k n) =
      ⟨algebraMap k (AdjoinRoot ((Polynomial.X : k[X]) ^ (n + 1))) c * y.val⟩ := by
  apply TruncatedFreeAlgMod.ext
  change (truncatedFreeAlgHom k n (algebraMap k (FreeAlgebra k (Fin 2)) c)) y.val = _
  rw [AlgHom.commutes]
  change (algebraMap k (Module.End k (AdjoinRoot (Polynomial.X ^ (n + 1)))) c) y.val =
    algebraMap k (AdjoinRoot (Polynomial.X ^ (n + 1))) c * y.val
  rw [Module.algebraMap_end_apply, Algebra.smul_def]

/-- Every wild quiver over `k` has infinite representation type over `k` (in Lean with standard
axioms, over **every** field `k`, witnessed by pushing `k[X]/(X^{n+1})` through the representation
embedding). -/
theorem IsWildQuiver.not_isFiniteRepType {k : Type u} {Q : Type v} [Field k]
    [_root_.Quiver.{w} Q] (hwild : IsWildQuiver k Q) :
    ¬ IsFiniteRepType.{u, v, w, u} k Q := by
  obtain ⟨F, hF⟩ := hwild
  let fam : ℕ → ModuleCat.{u} (FreeAlgebra k (Fin 2)) := fun n ↦
    ModuleCat.of (FreeAlgebra k (Fin 2)) (TruncatedFreeAlgMod k n)
  let _ : ∀ n : ℕ, Module k (fam n) := fun n ↦
    Module.compHom (fam n) (algebraMap k (FreeAlgebra k (Fin 2)))
  have hfd : ∀ n : ℕ, FiniteDimensional k (fam n) := fun n ↦ by
    let p : k[X] := (Polynomial.X : k[X]) ^ (n + 1)
    have hfin : FiniteDimensional k (AdjoinRoot p) :=
      (Polynomial.monic_X_pow (R := k) (n + 1)).finite_adjoinRoot
    refine Module.Finite.equiv (LinearEquiv.ofBijective
      ({ toFun := fun y ↦ (⟨y⟩ : TruncatedFreeAlgMod k n)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun c y ↦ by
           change (⟨c • y⟩ : TruncatedFreeAlgMod k n) =
             (algebraMap k (FreeAlgebra k (Fin 2)) c • (⟨y⟩ : TruncatedFreeAlgMod k n))
           rw [truncatedFreeAlgMod_smul_algebraMap, Algebra.smul_def] } :
        AdjoinRoot p →ₗ[k] fam n)
      ⟨fun _ _ h ↦ congrArg TruncatedFreeAlgMod.val h,
       fun (y : TruncatedFreeAlgMod k n) ↦ ⟨y.val, rfl⟩⟩)
  have hind : ∀ n : ℕ, Indecomposable (fam n) := fun n ↦ by
    let p : k[X] := (Polynomial.X : k[X]) ^ (n + 1)
    let _ : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    let _ : IsLocalRing (AdjoinRoot p) := isLocalRing_adjoinRoot_X_pow (R := k) (n + 1)
    have hmul : ∀ e : fam n ⟶ fam n,
        ∀ y : AdjoinRoot p, (e.hom (⟨y⟩ : TruncatedFreeAlgMod k n)).val =
          y * (e.hom (⟨1⟩ : TruncatedFreeAlgMod k n)).val :=
      fun e y ↦ by
        let eK : AdjoinRoot p →ₗ[k] AdjoinRoot p :=
          { toFun := fun z ↦ (e.hom (⟨z⟩ : TruncatedFreeAlgMod k n)).val
            map_add' := fun z₁ z₂ ↦
              congrArg TruncatedFreeAlgMod.val (e.hom.map_add (⟨z₁⟩ : TruncatedFreeAlgMod k n) ⟨z₂⟩)
            map_smul' := fun c z ↦ by
              have hsm := congrArg TruncatedFreeAlgMod.val
                (e.hom.map_smul (algebraMap k (FreeAlgebra k (Fin 2)) c)
                  (⟨z⟩ : TruncatedFreeAlgMod k n))
              rw [truncatedFreeAlgMod_smul_algebraMap,
                truncatedFreeAlgMod_smul_algebraMap] at hsm
              simpa [Algebra.smul_def] using hsm }
        have hroot : ∀ z : AdjoinRoot p, eK (AdjoinRoot.root p * z) = AdjoinRoot.root p * eK z := by
          intro z
          have hsm := congrArg TruncatedFreeAlgMod.val
            (e.hom.map_smul (FreeAlgebra.ι k (0 : Fin 2)) (⟨z⟩ : TruncatedFreeAlgMod k n))
          rw [truncatedFreeAlgMod_smul_X, truncatedFreeAlgMod_smul_X] at hsm
          exact hsm
        have heq := AdjoinRoot.eq_mulRight_of_root_mul hroot
        exact LinearMap.congr_fun heq y
    refine indecomposable_of_injective_of_isLocalRing (R := AdjoinRoot p)
      (fun e : fam n ⟶ fam n ↦ (e.hom (⟨1⟩ : TruncatedFreeAlgMod k n)).val)
      (fun e₁ e₂ h12 ↦ ModuleCat.hom_ext (LinearMap.ext fun (y : TruncatedFreeAlgMod k n) ↦
        TruncatedFreeAlgMod.ext
          ((hmul e₁ y.val).trans ((congrArg (y.val * ·) h12).trans (hmul e₂ y.val).symm))))
      rfl rfl fun e ↦ ?_
    exact hmul e (e.hom (⟨1⟩ : TruncatedFreeAlgMod k n)).val
  have hne : ∀ m n : ℕ, m ≠ n → ¬ Nonempty ((F.obj (fam m)) ≅ (F.obj (fam n))) := by
    intro m n hmn hiso
    obtain ⟨e⟩ := hF.reflects_iso (fam m) (fam n) (hfd m) (hfd n) hiso
    have hfin_eq : Module.finrank k (fam m) = Module.finrank k (fam n) := by
      let eK : fam m ≃ₗ[k] fam n :=
        { toFun := e.hom.hom
          invFun := e.inv.hom
          left_inv := fun x ↦ by
            have := congrArg (fun φ : fam m ⟶ fam m ↦ φ.hom x) e.hom_inv_id
            exact this
          right_inv := fun y ↦ by
            have := congrArg (fun φ : fam n ⟶ fam n ↦ φ.hom y) e.inv_hom_id
            exact this
          map_add' := e.hom.hom.map_add
          map_smul' := fun c x ↦ by
            change e.hom.hom (algebraMap k (FreeAlgebra k (Fin 2)) c • x) =
              algebraMap k (FreeAlgebra k (Fin 2)) c • e.hom.hom x
            exact e.hom.hom.map_smul (algebraMap k (FreeAlgebra k (Fin 2)) c) x }
      exact eK.finrank_eq
    have hrank : ∀ r : ℕ, Module.finrank k (fam r) = r + 1 := fun r ↦ by
      let p : k[X] := (Polynomial.X : k[X]) ^ (r + 1)
      have heqK : (AdjoinRoot p) ≃ₗ[k] (fam r) :=
        LinearEquiv.ofBijective
          ({ toFun := fun y ↦ (⟨y⟩ : TruncatedFreeAlgMod k r)
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun c y ↦ by
               change (⟨c • y⟩ : TruncatedFreeAlgMod k r) =
                 (algebraMap k (FreeAlgebra k (Fin 2)) c • (⟨y⟩ : TruncatedFreeAlgMod k r))
               rw [truncatedFreeAlgMod_smul_algebraMap, Algebra.smul_def] } :
            AdjoinRoot p →ₗ[k] fam r)
          ⟨fun _ _ h ↦ congrArg TruncatedFreeAlgMod.val h,
           fun (y : TruncatedFreeAlgMod k r) ↦ ⟨y.val, rfl⟩⟩
      rw [← heqK.finrank_eq]
      have hp0 : p ≠ 0 := (Polynomial.monic_X_pow (R := k) (r + 1)).ne_zero
      rw [(AdjoinRoot.powerBasis hp0).finrank, AdjoinRoot.powerBasis_dim]
      simp [p]
    rw [hrank m, hrank n] at hfin_eq
    exact hmn (by omega)
  exact not_isFiniteRepType_of_infinite
    (M := fun n ↦ F.obj (fam n))
    (fun n ↦ hF.preserves_finDim _ (hfd n))
    (fun n ↦ hF.preserves_indecomposable _ (hfd n) (hind n))
    hne

end WildInfinite

end RepresentationType
