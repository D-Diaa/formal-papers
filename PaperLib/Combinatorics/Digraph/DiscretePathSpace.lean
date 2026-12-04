/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Discrete Path Spaces, Orthonormal Inner Products, and Allowed Digraph Paths

This module formalizes the foundational graded real vector spaces $\Lambda_k(V)$ of formal linear
combinations of elementary vertex paths on an arbitrary vertex type $V$, their canonical
orthonormal-basis inner product $\langle \cdot, \cdot \rangle$, and the submodule $\mathcal{A}_n(D)
\le \Lambda_n(V)$ of allowed directed $n$-paths on a directed graph `D : Digraph V`, proved
unconditionally under standard Lean axioms.

## Main definitions

- `Digraph.PathCarrier`, `Digraph.PathSpace`, `Digraph.TotalPathSpace`, `Digraph.pathSpaceCast`:
  $\mathbb{Z}$-graded path carriers, path spaces $\Lambda_k(V)$, and degree-transport linear
  equivalences.
- `Digraph.elemPath`: elementary $n$-paths in $\Lambda_n(V)$.
- `Digraph.pathInner`: canonical Euclidean inner product on $\Lambda_k(V)$.
- `Digraph.IsAllowedPath`, `Digraph.allowedPathSubmodule`: allowed elementary $n$-paths and
  allowed $n$-path submodules $\mathcal{A}_n(D) \le \Lambda_n(V)$.

## Main results

- `Digraph.instSubsingletonPathSpaceNegSucc`, `Digraph.subsingleton_pathSpace_of_neg`,
  `Digraph.eq_zero_of_neg`, `Digraph.instFinitePathCarrier`,
  `Digraph.instFiniteDimensionalPathSpace`: vanishing in negative degrees and finite-dimensionality
  when $V$ is finite.
- `Digraph.linearIndependent_elemPath`, `Digraph.span_elemPath_eq_top`, `Digraph.elemPath_ext`:
  linear independence, spanning, and basis extensionality for elementary $n$-paths.
- `Digraph.pathInner_symm`, `Digraph.pathInner_self_nonneg`,
  `Digraph.pathInner_self_eq_zero_iff`, `Digraph.pathInner_elemPath`,
  `Digraph.eq_of_forall_pathInner_eq`, `Digraph.pathInner_pathSpaceCast`: bilinearity,
  orthonormality, positive definiteness, and nondegeneracy of `Digraph.pathInner`.
- `Digraph.isAllowedPath_zero`, `Digraph.isAllowedPath_top`,
  `Digraph.elemPath_mem_allowedPathSubmodule`, `Digraph.allowedPathSubmodule_mono`,
  `Digraph.allowedPathSubmodule_top`: monotonicity and complete-digraph saturation of
  `Digraph.allowedPathSubmodule`.

## References

* A. Grigor'yan, Y. Lin, Y. Muranov, and S.-T. Yau, *Cohomology of digraphs and (undirected)
  graphs*, Asian J. Math. 19 (2015), 887–932, §2.
* A. Grigor'yan, Y. Lin, Y. Muranov, and S.-T. Yau, *Path complexes and their homologies*,
  J. Math. Sci. 248 (2020), 564–599, §2.
-/

public section

namespace Digraph

open scoped DirectSum

universe u

section PathSpaces

/-- Underlying vertex-tuple carrier of integer degree $k \in \mathbb{Z}$ for discrete paths on $V$:
$(n + 1)$-tuples `Fin (n + 1) → V` for $k = n \ge 0$, and `PEmpty` for $k < 0$. -/
@[expose] def PathCarrier (V : Type u) : ℤ → Type u
  | Int.ofNat n => Fin (n + 1) → V
  | Int.negSucc _ => PEmpty.{u + 1}

/-- Defining value of `Digraph.PathCarrier` on a natural-number degree `n : ℕ`. -/
theorem pathCarrier_natCast (V : Type u) (n : ℕ) :
    PathCarrier V (n : ℤ) = (Fin (n + 1) → V) := rfl

/-- Defining value of `Digraph.PathCarrier` on a negative degree `Int.negSucc m`. -/
theorem pathCarrier_negSucc (V : Type u) (m : ℕ) :
    PathCarrier V (Int.negSucc m) = PEmpty.{u + 1} := rfl

/-- The real vector space $\Lambda_k(V)$ of formal $\mathbb{R}$-linear combinations of paths of
degree $k \in \mathbb{Z}$ on $V$ (trivial for $k < 0$). -/
abbrev PathSpace (V : Type u) (k : ℤ) : Type u := PathCarrier V k →₀ ℝ

/-- The $\mathbb{Z}$-graded total path space $\Lambda_*(V) = \bigoplus_{k \in \mathbb{Z}}
\Lambda_k(V)$. -/
abbrev TotalPathSpace (V : Type u) : Type u := ⨁ k : ℤ, PathSpace V k

/-- Negative-degree path spaces at `Int.negSucc m` are subsingletons. -/
instance instSubsingletonPathSpaceNegSucc (V : Type u) (m : ℕ) :
    Subsingleton (PathSpace V (Int.negSucc m)) :=
  ⟨fun _ _ ↦ Finsupp.ext fun p ↦ PEmpty.elim p⟩

/-- Any negative-degree path space $\Lambda_k(V)$ ($k < 0$) is a subsingleton. -/
theorem subsingleton_pathSpace_of_neg (V : Type u) (k : ℤ) (hk : k < 0) :
    Subsingleton (PathSpace V k) := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hk
    exact False.elim (by omega)
  | negSucc m => exact instSubsingletonPathSpaceNegSucc V m

/-- Every element of $\Lambda_k(V)$ vanishes when $k < 0$. -/
theorem eq_zero_of_neg {V : Type u} {k : ℤ} (hk : k < 0) (ξ : PathSpace V k) : ξ = 0 :=
  (subsingleton_pathSpace_of_neg V k hk).elim ξ 0

/-- When $V$ is finite, each degree-$k$ path carrier is finite. -/
instance instFinitePathCarrier (V : Type u) [Finite V] (k : ℤ) : Finite (PathCarrier V k) := by
  cases k with
  | ofNat n => change Finite (Fin (n + 1) → V); infer_instance
  | negSucc m => change Finite PEmpty.{u + 1}; infer_instance

/-- When $V$ is finite, each degree-$k$ path space $\Lambda_k(V)$ is finite-dimensional over
$\mathbb{R}$. -/
instance instFiniteDimensionalPathSpace (V : Type u) [Finite V] (k : ℤ) :
    FiniteDimensional ℝ (PathSpace V k) :=
  (Finsupp.basisSingleOne :
    Module.Basis (PathCarrier V k) ℝ (PathSpace V k)).finiteDimensional_of_finite

/-- Linear equivalence transporting $\Lambda_{k_1}(V)$ to $\Lambda_{k_2}(V)$ along an equality of
integer degrees $k_1 = k_2$. -/
@[expose] noncomputable def pathSpaceCast {V : Type u} {k₁ k₂ : ℤ} (h : k₁ = k₂) :
    PathSpace V k₁ ≃ₗ[ℝ] PathSpace V k₂ := by
  subst h; exact LinearEquiv.refl ℝ _

/-- Transporting along a reflexive degree equality acts as the identity. -/
@[simp, grind =] theorem pathSpaceCast_refl {V : Type u} {k : ℤ} (h : k = k)
    (x : PathSpace V k) : pathSpaceCast h x = x := rfl

/-- Transporting successively along `h₁ : k₁ = k₂` and `h₂ : k₂ = k₃` agrees with `h₁.trans h₂`. -/
theorem pathSpaceCast_trans {V : Type u} {k₁ k₂ k₃ : ℤ} (h₁ : k₁ = k₂) (h₂ : k₂ = k₃)
    (x : PathSpace V k₁) :
    pathSpaceCast h₂ (pathSpaceCast h₁ x) = pathSpaceCast (h₁.trans h₂) x := by subst h₁ h₂; rfl

/-- The inverse of `Digraph.pathSpaceCast h` is `Digraph.pathSpaceCast h.symm`. -/
@[simp, grind =] theorem pathSpaceCast_symm {V : Type u} {k₁ k₂ : ℤ} (h : k₁ = k₂) :
    (pathSpaceCast (V := V) h).symm = pathSpaceCast h.symm := by subst h; rfl

/-- Direct-sum inclusion commutes with `Digraph.pathSpaceCast`. -/
@[simp, grind =] theorem lof_pathSpaceCast {V : Type u} {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (x : PathSpace V k₁) :
    DirectSum.lof ℝ ℤ (PathSpace V) k₂ (pathSpaceCast h x) =
      DirectSum.lof ℝ ℤ (PathSpace V) k₁ x := by subst h; rfl

end PathSpaces

section ElemPath

variable {V : Type u}

/-- The elementary $n$-path $v_0 v_1 \dots v_n \in \Lambda_n(V)$ associated to a tuple
$p : \mathrm{Fin}\,(n + 1) \to V$. -/
@[expose] noncomputable def elemPath {n : ℕ} (p : Fin (n + 1) → V) : PathSpace V n :=
  Finsupp.single p (1 : ℝ)

/-- Defining formula for `Digraph.elemPath`. -/
theorem elemPath_def {n : ℕ} (p : Fin (n + 1) → V) :
    elemPath p = Finsupp.single p (1 : ℝ) := rfl

/-- Evaluating an elementary path at itself yields $1$. -/
@[simp, grind =] theorem elemPath_apply_self {n : ℕ} (p : Fin (n + 1) → V) :
    elemPath p p = 1 := Finsupp.single_eq_same

/-- Evaluating an elementary path at a distinct tuple yields $0$. -/
theorem elemPath_apply_of_ne {n : ℕ} {p q : Fin (n + 1) → V} (h : p ≠ q) :
    elemPath p q = 0 := Finsupp.single_eq_of_ne h.symm

/-- Evaluating an elementary path `elemPath p` at `q`. -/
theorem elemPath_apply {n : ℕ} (p q : Fin (n + 1) → V) [Decidable (p = q)] :
    elemPath p q = if p = q then 1 else 0 := by
  split_ifs with h; exacts [h ▸ elemPath_apply_self p, elemPath_apply_of_ne h]

/-- Distinct vertex tuples define distinct elementary paths. -/
theorem elemPath_injective {n : ℕ} : Function.Injective (elemPath (V := V) (n := n)) :=
  Finsupp.single_left_injective one_ne_zero

/-- The elementary $n$-paths are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_elemPath (n : ℕ) :
    LinearIndependent ℝ (elemPath (V := V) (n := n)) :=
  Finsupp.linearIndependent_single_one (ι := Fin (n + 1) → V) (R := ℝ)

/-- The elementary $n$-paths span $\Lambda_n(V)$ over $\mathbb{R}$. -/
theorem span_elemPath_eq_top (n : ℕ) :
    Submodule.span ℝ (Set.range (elemPath (V := V) (n := n))) = ⊤ := by
  change Submodule.span ℝ (Set.range (fun p : Fin (n + 1) → V ↦ Finsupp.single p (1 : ℝ))) =
    (⊤ : Submodule ℝ ((Fin (n + 1) → V) →₀ ℝ))
  simpa only [← Finsupp.coe_basisSingleOne] using
    (Finsupp.basisSingleOne : Module.Basis (Fin (n + 1) → V) ℝ ((Fin (n + 1) → V) →₀ ℝ)).span_eq

/-- Two $\mathbb{R}$-linear maps out of $\Lambda_n(V)$ agree iff they agree on all elementary
$n$-paths. -/
theorem elemPath_ext {n : ℕ} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {f g : PathSpace V n →ₗ[ℝ] M} (h : ∀ p, f (elemPath p) = g (elemPath p)) : f = g :=
  (Finsupp.basisSingleOne : Module.Basis (Fin (n + 1) → V) ℝ (PathSpace V n)).ext h

end ElemPath

section PathInner

variable {V : Type u}

/-- Canonical inner product $\langle \xi, \eta \rangle = \sum_{p} \xi(p) \eta(p)$ on
$\Lambda_k(V)$, making elementary paths orthonormal. -/
@[expose] noncomputable def pathInner {k : ℤ} : PathSpace V k →ₗ[ℝ] PathSpace V k →ₗ[ℝ] ℝ where
  toFun ξ :=
    { toFun := fun η ↦ ξ.sum fun p a ↦ a * η p
      map_add' := fun _ _ ↦ by
        simp only [Finsupp.coe_add, Pi.add_apply, mul_add]
        exact Finsupp.sum_add
      map_smul' := fun _ _ ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]
        exact (Finsupp.mul_sum ..).symm }
  map_add' ξ₁ ξ₂ := LinearMap.ext fun η ↦ by
    change Finsupp.sum (ξ₁ + ξ₂) (fun p a ↦ a * η p) =
      Finsupp.sum ξ₁ (fun p a ↦ a * η p) + Finsupp.sum ξ₂ (fun p a ↦ a * η p)
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' c ξ := LinearMap.ext fun η ↦ by
    change Finsupp.sum (c • ξ) (fun p a ↦ a * η p) = c * Finsupp.sum ξ (fun p a ↦ a * η p)
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [smul_eq_mul, mul_assoc]

/-- Defining formula for `Digraph.pathInner`. -/
theorem pathInner_def {k : ℤ} (ξ η : PathSpace V k) :
    pathInner ξ η = ξ.sum fun p a ↦ a * η p := rfl

/-- Evaluating `Digraph.pathInner` against `Finsupp.single p a` on the left. -/
@[simp, grind =] theorem pathInner_single_left {k : ℤ} (p : PathCarrier V k) (a : ℝ)
    (η : PathSpace V k) : pathInner (Finsupp.single p a) η = a * η p := by
  rw [pathInner_def, Finsupp.sum_single_index (zero_mul _)]

/-- Symmetry of the canonical inner product on $\Lambda_k(V)$. -/
theorem pathInner_symm {k : ℤ} (ξ η : PathSpace V k) : pathInner ξ η = pathInner η ξ := by
  classical
  induction ξ using Finsupp.induction_linear with
  | zero => simp
  | add ξ₁ ξ₂ h₁ h₂ => simp [h₁, h₂]
  | single p a =>
    induction η using Finsupp.induction_linear with
    | zero => simp
    | add η₁ η₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, pathInner_single_left] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | single q b =>
      by_cases h : p = q
      · subst h; simp [mul_comm]
      · simp [h, Ne.symm h]

/-- Evaluating `Digraph.pathInner` against `Finsupp.single p b` on the right. -/
@[simp, grind =] theorem pathInner_single_right {k : ℤ} (ξ : PathSpace V k) (p : PathCarrier V k)
    (b : ℝ) : pathInner ξ (Finsupp.single p b) = b * ξ p := by
  rw [pathInner_symm, pathInner_single_left]

/-- Inner product of two supported singletons at the same path. -/
theorem pathInner_single_single_same {k : ℤ} (p : PathCarrier V k) (a b : ℝ) :
    pathInner (Finsupp.single p a) (Finsupp.single p b) = a * b := by simp [mul_comm]

/-- Inner product of two supported singletons at distinct paths vanishes. -/
theorem pathInner_single_single_of_ne {k : ℤ} {p q : PathCarrier V k} (h : p ≠ q) (a b : ℝ) :
    pathInner (Finsupp.single p a) (Finsupp.single q b) = 0 := by
  simp [Finsupp.single_eq_of_ne h.symm]

/-- Inner product of two `Finsupp.single` generators in $\Lambda_k(V)$. -/
theorem pathInner_single_single {k : ℤ} (p q : PathCarrier V k) (a b : ℝ) [Decidable (p = q)] :
    pathInner (Finsupp.single p a) (Finsupp.single q b) = if p = q then a * b else 0 := by
  split_ifs with h
  exacts [h ▸ pathInner_single_single_same p a b, pathInner_single_single_of_ne h a b]

/-- Inner product with an elementary path on the left extracts the corresponding coordinate. -/
@[simp, grind =] theorem pathInner_elemPath_left {n : ℕ} (p : Fin (n + 1) → V)
    (η : PathSpace V n) : pathInner (elemPath p) η = η p :=
  (pathInner_single_left (V := V) (k := (n : ℤ)) p 1 η).trans (one_mul _)

/-- Inner product with an elementary path on the right extracts the corresponding coordinate. -/
@[simp, grind =] theorem pathInner_elemPath_right {n : ℕ} (ξ : PathSpace V n)
    (p : Fin (n + 1) → V) :
    pathInner ξ (elemPath p) = ξ p := by rw [pathInner_symm, pathInner_elemPath_left]

/-- Orthonormality of elementary $n$-paths under `Digraph.pathInner`: self inner product is $1$. -/
theorem pathInner_elemPath_self {n : ℕ} (p : Fin (n + 1) → V) :
    pathInner (elemPath p) (elemPath p) = 1 := by rw [pathInner_elemPath_left, elemPath_apply_self]

/-- Orthonormality of elementary $n$-paths under `Digraph.pathInner`: distinct paths are
orthogonal. -/
theorem pathInner_elemPath_of_ne {n : ℕ} {p q : Fin (n + 1) → V} (h : p ≠ q) :
    pathInner (elemPath p) (elemPath q) = 0 := by
  rw [pathInner_elemPath_left, elemPath_apply_of_ne h.symm]

/-- Orthonormality of elementary $n$-paths under `Digraph.pathInner`. -/
theorem pathInner_elemPath {n : ℕ} (p q : Fin (n + 1) → V) [Decidable (p = q)] :
    pathInner (elemPath p) (elemPath q) = if p = q then 1 else 0 := by
  rw [pathInner_elemPath_right, elemPath_apply]

/-- Positive semi-definiteness of the canonical inner product on $\Lambda_k(V)$. -/
theorem pathInner_self_nonneg {k : ℤ} (ξ : PathSpace V k) : 0 ≤ pathInner ξ ξ := by
  rw [pathInner_def, Finsupp.sum]
  exact Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (ξ p)

/-- Positive definiteness of the canonical inner product on $\Lambda_k(V)$. -/
theorem pathInner_self_eq_zero_iff {k : ℤ} (ξ : PathSpace V k) :
    pathInner ξ ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h
    rw [pathInner_def, Finsupp.sum,
      Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ mul_self_nonneg (ξ p))] at h
    ext p
    by_cases hp : p ∈ ξ.support
    · exact mul_self_eq_zero.mp (h p hp)
    · exact Finsupp.notMem_support_iff.mp hp
  · rintro rfl; simp

/-- Two $k$-paths agree iff their inner products with every $k$-path agree. -/
theorem eq_of_forall_pathInner_eq {k : ℤ} {ξ₁ ξ₂ : PathSpace V k}
    (h : ∀ η : PathSpace V k, pathInner ξ₁ η = pathInner ξ₂ η) : ξ₁ = ξ₂ :=
  Finsupp.ext fun p ↦ by simpa using h (Finsupp.single p 1)

/-- Transporting both arguments along `Digraph.pathSpaceCast` preserves inner products. -/
@[simp, grind =] theorem pathInner_pathSpaceCast {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (ξ η : PathSpace V k₁) :
    pathInner (pathSpaceCast h ξ) (pathSpaceCast h η) = pathInner ξ η := by
  subst h; rfl

end PathInner

section AllowedPaths

variable {V : Type u}

/-- An elementary $n$-path $p : \mathrm{Fin}\,(n + 1) \to V$ is *allowed* in a directed graph
`D : Digraph V` if every consecutive pair $(p_i, p_{i+1})$ is an arc of $D$. -/
@[expose] def IsAllowedPath (D : Digraph V) {n : ℕ} (p : Fin (n + 1) → V) : Prop :=
  ∀ i : Fin n, D.Adj (p i.castSucc) (p i.succ)

/-- Definitional unfolding of `Digraph.IsAllowedPath`. -/
lemma isAllowedPath_def (D : Digraph V) {n : ℕ} (p : Fin (n + 1) → V) :
    D.IsAllowedPath p = ∀ i : Fin n, D.Adj (p i.castSucc) (p i.succ) := rfl

/-- Every elementary $0$-path is vacuously allowed in any digraph `D`. -/
@[simp]
theorem isAllowedPath_zero (D : Digraph V) (p : Fin 1 → V) : D.IsAllowedPath p :=
  fun i ↦ Fin.elim0 i

/-- In the complete digraph `⊤ : Digraph V` (where `Adj u v ↔ True`), every elementary $n$-path is
allowed. -/
@[simp]
theorem isAllowedPath_top {n : ℕ} (p : Fin (n + 1) → V) :
    (⊤ : Digraph V).IsAllowedPath p :=
  fun _ ↦ trivial

/-- Monotonicity of `Digraph.IsAllowedPath` with respect to arc inclusion. -/
theorem IsAllowedPath.mono {D₁ D₂ : Digraph V} (h : ∀ ⦃u v⦄, D₁.Adj u v → D₂.Adj u v)
    {n : ℕ} {p : Fin (n + 1) → V} (hp : D₁.IsAllowedPath p) : D₂.IsAllowedPath p :=
  fun i ↦ h (hp i)

/-- The submodule $\mathcal{A}_n(D) \le \Lambda_n(V)$ spanned over $\mathbb{R}$ by all allowed
elementary $n$-paths in `D : Digraph V`. -/
@[expose] noncomputable def allowedPathSubmodule (D : Digraph V) (n : ℕ) :
    Submodule ℝ (PathSpace V n) :=
  Submodule.span ℝ {x | ∃ p : Fin (n + 1) → V, D.IsAllowedPath p ∧ elemPath p = x}

/-- Definitional unfolding of `Digraph.allowedPathSubmodule`. -/
lemma allowedPathSubmodule_def (D : Digraph V) (n : ℕ) :
    D.allowedPathSubmodule n =
      Submodule.span ℝ {x | ∃ p : Fin (n + 1) → V, D.IsAllowedPath p ∧ elemPath p = x} := rfl

/-- Every allowed elementary $n$-path belongs to `D.allowedPathSubmodule n`. -/
theorem elemPath_mem_allowedPathSubmodule {D : Digraph V} {n : ℕ} {p : Fin (n + 1) → V}
    (hp : D.IsAllowedPath p) : elemPath p ∈ D.allowedPathSubmodule n :=
  Submodule.subset_span ⟨p, hp, rfl⟩

/-- Monotonicity of `Digraph.allowedPathSubmodule` under digraph arc inclusion. -/
theorem allowedPathSubmodule_mono {D₁ D₂ : Digraph V} (h : ∀ ⦃u v⦄, D₁.Adj u v → D₂.Adj u v)
    (n : ℕ) : D₁.allowedPathSubmodule n ≤ D₂.allowedPathSubmodule n := by
  refine Submodule.span_mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.mono h, rfl⟩

/-- On the complete digraph `⊤ : Digraph V`, the allowed $n$-path submodule is the full path space
$\Lambda_n(V)$. -/
@[simp]
theorem allowedPathSubmodule_top (n : ℕ) :
    (⊤ : Digraph V).allowedPathSubmodule n = ⊤ := by
  rw [eq_top_iff, ← span_elemPath_eq_top (V := V) n]
  refine Submodule.span_mono ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨p, isAllowedPath_top p, rfl⟩

end AllowedPaths

end Digraph
