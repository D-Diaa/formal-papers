/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Category.InverseLimit
public import PaperLib.Topology.Category.DirectedInverseLimit
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.ZMod.Defs

import TauCeti.Topology.Compactness.InverseSystem
import Mathlib.Data.ZMod.Basic

/-!
# Finite-Fiber Lifting and Surjectivity of Inverse Limits

This module establishes König-type lifting and Mittag–Leffler finite-fiber surjectivity criteria
for morphisms of inverse systems and inverse limits across three layers, universe-polymorphically
and strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sequential finite-fiber lifting**: coherent lifting of threads and surjectivity of induced
   maps between countable inverse sequences of arbitrary types
   (`exists_coherent_lift_of_finite_fibers`, `surjective_limit_of_finite_fibers`), together with
   induced maps `InverseLimit.liftMap` on `_root_.Topology.InverseLimit` and finite-fiber /
   finite-stage surjectivity theorems.
2. **Directed-preorder finite-fiber lifting**: induced maps `DirectedInverseLimit.liftMap` between
   inverse systems over arbitrary preorders and surjectivity theorems for directed preorders
   (`DirectedInverseLimit.exists_lift_of_finite_fibers`,
   `DirectedInverseLimit.surjective_liftMap_of_finite_fibers`,
   `DirectedInverseLimit.surjective_liftMap_of_finite`).
3. **Sequential `R`-linear projective limits and sharpness**: `SeqProjLim` as an `R`-submodule of
   coherent threads over an arbitrary semiring `R`, coordinate evaluation `SeqProjLim.eval`,
   induced linear maps `SeqProjLim.map`, injectivity, the fiber–kernel equivalence
   `finite_fiber_iff_finite_ker`, finite-kernel and finite-level surjectivity, and an unconditional
   infinite-kernel counterexample `not_surjective_seqProjLim_intDouble_zmodThree`.

## Main definitions

* `PaperLib.Topology.InverseLimit.liftMap`: induced map between sequential inverse limits
  `InverseLimit C → InverseLimit D`.
* `PaperLib.Topology.DirectedInverseLimit.liftMap`: induced map between directed inverse limits
  `DirectedInverseLimit P f → DirectedInverseLimit Q g`.
* `PaperLib.Topology.SeqProjLim`: sequential `R`-linear projective limit submodule of coherent
  threads.
* `PaperLib.Topology.SeqProjLim.eval`: coordinate evaluation `SeqProjLim M f →ₗ[R] M n`.
* `PaperLib.Topology.SeqProjLim.map`: induced `R`-linear map `SeqProjLim M f →ₗ[R] SeqProjLim N g`.

## Main results

* `PaperLib.Topology.exists_coherent_lift_of_finite_fibers` and
  `PaperLib.Topology.surjective_limit_of_finite_fibers`: sequential lifting and surjectivity on
  coherent-thread subtypes.
* `PaperLib.Topology.InverseLimit.exists_lift_of_finite_fibers`,
  `PaperLib.Topology.InverseLimit.surjective_liftMap_of_finite_fibers`, and
  `PaperLib.Topology.InverseLimit.surjective_liftMap_of_finite`: finite-fiber and finite-stage
  surjectivity on `InverseLimit`.
* `PaperLib.Topology.DirectedInverseLimit.exists_lift_of_finite_fibers`,
  `PaperLib.Topology.DirectedInverseLimit.surjective_liftMap_of_finite_fibers`, and
  `PaperLib.Topology.DirectedInverseLimit.surjective_liftMap_of_finite`: finite-fiber and
  finite-stage surjectivity on `DirectedInverseLimit`.
* `PaperLib.Topology.SeqProjLim.map_injective`, `PaperLib.Topology.finite_fiber_iff_finite_ker`,
  `PaperLib.Topology.SeqProjLim.map_surjective_of_finite_ker`, and
  `PaperLib.Topology.SeqProjLim.map_surjective_of_finite`: injectivity, fiber–kernel equivalence,
  and finite-kernel surjectivity for `SeqProjLim`.
* `PaperLib.Topology.not_surjective_seqProjLim_intDouble_zmodThree`: unconditional counterexample
  on `(ℤ, 2 * ·) → (ZMod 3, 2 * ·)` showing that finite-fiber / finite-kernel hypotheses cannot be
  omitted.

## References

* R. Engelking, *General Topology*, revised and completed ed., Sigma Series in Pure Mathematics 6,
  Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4, Section 2.5 and Theorem 3.2.13.
* N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley,
  1966, Chapter I, §9.6.
* S. Mardešić and J. Segal, *Shape Theory: The Inverse System Approach*, North-Holland Mathematical
  Library 26, North-Holland, Amsterdam, 1982, DOI 10.1016/c2009-0-07328-0.

## Tags

inverse limit, finite fibers, König's lemma, Mittag-Leffler, projective limit
-/

public section

namespace PaperLib.Topology

open _root_.Topology (InverseLimit InverseSeq DirectedInverseLimit)

universe u v w

section Sequential

/-- **Sequential finite-fiber lifting**: given two countable inverse sequences `(X, f)` and
`(Y, g)`, compatible level maps `φ n : X n → Y n`, and a coherent target thread `y : ∀ n, Y n`
whose fibers `{x : X n // φ n x = y n}` are all finite and nonempty, there exists a coherent thread
`x : ∀ n, X n` lifting `y`. -/
theorem exists_coherent_lift_of_finite_fibers
    {X : ℕ → Type u} {Y : ℕ → Type v}
    (f : ∀ n : ℕ, X (n + 1) → X n) (g : ∀ n : ℕ, Y (n + 1) → Y n)
    (φ : ∀ n : ℕ, X n → Y n)
    (hφ : ∀ (n : ℕ) (x : X (n + 1)), φ n (f n x) = g n (φ (n + 1) x))
    (y : ∀ n : ℕ, Y n) (hy : ∀ n : ℕ, g n (y (n + 1)) = y n)
    [∀ n : ℕ, Finite {x : X n // φ n x = y n}]
    [∀ n : ℕ, Nonempty {x : X n // φ n x = y n}] :
    ∃ x : ∀ n : ℕ, X n, (∀ n : ℕ, f n (x (n + 1)) = x n) ∧ ∀ n : ℕ, φ n (x n) = y n := by
  let F : ℕ → Type u := fun n ↦ {x : X n // φ n x = y n}
  let β : ∀ n : ℕ, F (n + 1) → F n := fun n x ↦
    ⟨f n x.val, (hφ n x.val).trans ((congrArg (g n) x.property).trans (hy n))⟩
  obtain ⟨z, hz⟩ := TauCeti.exists_forall_map_succ_eq_of_finite β
  exact ⟨fun n ↦ (z n).val, fun n ↦ congrArg Subtype.val (hz n), fun n ↦ (z n).property⟩

/-- **Sequential finite-fiber surjectivity on coherent-thread subtypes**: if `φ n : X n → Y n`
are compatible, surjective at every level, and have finite fibers `{x : X n // φ n x = y}`, then
the induced map on coherent-thread subtypes is surjective. -/
theorem surjective_limit_of_finite_fibers
    {X : ℕ → Type u} {Y : ℕ → Type v}
    (f : ∀ n : ℕ, X (n + 1) → X n) (g : ∀ n : ℕ, Y (n + 1) → Y n)
    (φ : ∀ n : ℕ, X n → Y n)
    (hφ : ∀ (n : ℕ) (x : X (n + 1)), φ n (f n x) = g n (φ (n + 1) x))
    [∀ (n : ℕ) (y : Y n), Finite {x : X n // φ n x = y}]
    (hsurj : ∀ n : ℕ, Function.Surjective (φ n)) :
    Function.Surjective
      (fun x : {x : ∀ n : ℕ, X n // ∀ n : ℕ, f n (x (n + 1)) = x n} ↦
        (⟨fun n ↦ φ n (x.val n), fun n ↦
          (hφ n (x.val (n + 1))).symm.trans (congrArg (φ n) (x.property n))⟩ :
          {y : ∀ n : ℕ, Y n // ∀ n : ℕ, g n (y (n + 1)) = y n})) := by
  intro y
  have hne : ∀ n : ℕ, Nonempty {x : X n // φ n x = y.val n} := fun n ↦
    let ⟨x, hx⟩ := hsurj n (y.val n)
    ⟨⟨x, hx⟩⟩
  obtain ⟨x, hx_coh, hx_lift⟩ :=
    exists_coherent_lift_of_finite_fibers f g φ hφ y.val y.property
  exact ⟨⟨x, hx_coh⟩, Subtype.ext (funext hx_lift)⟩

/-- Induced map `InverseLimit C → InverseLimit D` associated to a compatible family of level maps
`φ n : C.obj n → D.obj n` between countable inverse sequences. -/
@[expose] def InverseLimit.liftMap {C : InverseSeq.{u}} {D : InverseSeq.{v}}
    (φ : ∀ n : ℕ, C.obj n → D.obj n)
    (hφ : ∀ (n : ℕ) (x : C.obj (n + 1)), φ n (C.bond n x) = D.bond n (φ (n + 1) x))
    (x : InverseLimit C) : InverseLimit D :=
  ⟨fun n ↦ φ n (x n), fun n ↦
    (hφ n (x (n + 1))).symm.trans (congrArg (φ n) (InverseLimit.bond_proj x n))⟩

/-- Definitional unfolding of `PaperLib.Topology.InverseLimit.liftMap`. -/
lemma InverseLimit.liftMap_def {C : InverseSeq.{u}} {D : InverseSeq.{v}}
    (φ : ∀ n : ℕ, C.obj n → D.obj n)
    (hφ : ∀ (n : ℕ) (x : C.obj (n + 1)), φ n (C.bond n x) = D.bond n (φ (n + 1) x)) :
    InverseLimit.liftMap φ hφ = fun x : InverseLimit C ↦
      ⟨fun n ↦ φ n (x n), fun n ↦
        (hφ n (x (n + 1))).symm.trans (congrArg (φ n) (InverseLimit.bond_proj x n))⟩ :=
  rfl

/-- Coordinatewise evaluation of `PaperLib.Topology.InverseLimit.liftMap`. -/
@[simp]
lemma InverseLimit.liftMap_apply {C : InverseSeq.{u}} {D : InverseSeq.{v}}
    (φ : ∀ n : ℕ, C.obj n → D.obj n)
    (hφ : ∀ (n : ℕ) (x : C.obj (n + 1)), φ n (C.bond n x) = D.bond n (φ (n + 1) x))
    (x : InverseLimit C) (n : ℕ) :
    InverseLimit.liftMap φ hφ x n = φ n (x n) :=
  rfl

/-- Any target thread `y : InverseLimit D` whose level fibers `{x : C.obj n // φ n x = y n}` are
all finite and nonempty lifts to a coherent thread `x : InverseLimit C`. -/
theorem InverseLimit.exists_lift_of_finite_fibers {C : InverseSeq.{u}} {D : InverseSeq.{v}}
    (φ : ∀ n : ℕ, C.obj n → D.obj n)
    (hφ : ∀ (n : ℕ) (x : C.obj (n + 1)), φ n (C.bond n x) = D.bond n (φ (n + 1) x))
    (y : InverseLimit D)
    [∀ n : ℕ, Finite {x : C.obj n // φ n x = y n}]
    [∀ n : ℕ, Nonempty {x : C.obj n // φ n x = y n}] :
    ∃ x : InverseLimit C, InverseLimit.liftMap φ hφ x = y := by
  obtain ⟨x, hx_coh, hx_lift⟩ :=
    exists_coherent_lift_of_finite_fibers C.bond D.bond φ hφ (fun n ↦ y n)
      (InverseLimit.bond_proj y)
  exact ⟨⟨x, hx_coh⟩, InverseLimit.ext hx_lift⟩

/-- If `φ n : C.obj n → D.obj n` are compatible, surjective at every level, and have finite
fibers, then `InverseLimit.liftMap φ hφ : InverseLimit C → InverseLimit D` is surjective. -/
theorem InverseLimit.surjective_liftMap_of_finite_fibers
    {C : InverseSeq.{u}} {D : InverseSeq.{v}}
    (φ : ∀ n : ℕ, C.obj n → D.obj n)
    (hφ : ∀ (n : ℕ) (x : C.obj (n + 1)), φ n (C.bond n x) = D.bond n (φ (n + 1) x))
    [∀ (n : ℕ) (y : D.obj n), Finite {x : C.obj n // φ n x = y}]
    (hsurj : ∀ n : ℕ, Function.Surjective (φ n)) :
    Function.Surjective (InverseLimit.liftMap φ hφ) := by
  intro y
  have hne : ∀ n : ℕ, Nonempty {x : C.obj n // φ n x = y n} := fun n ↦
    let ⟨x, hx⟩ := hsurj n (y n)
    ⟨⟨x, hx⟩⟩
  exact InverseLimit.exists_lift_of_finite_fibers φ hφ y

/-- If `C` is a countable inverse sequence of finite types and `φ n : C.obj n → D.obj n` are
compatible levelwise surjections, then `InverseLimit.liftMap φ hφ` is surjective. -/
theorem InverseLimit.surjective_liftMap_of_finite
    {C : InverseSeq.{u}} {D : InverseSeq.{v}}
    (φ : ∀ n : ℕ, C.obj n → D.obj n)
    (hφ : ∀ (n : ℕ) (x : C.obj (n + 1)), φ n (C.bond n x) = D.bond n (φ (n + 1) x))
    [∀ n : ℕ, Finite (C.obj n)]
    (hsurj : ∀ n : ℕ, Function.Surjective (φ n)) :
    Function.Surjective (InverseLimit.liftMap φ hφ) :=
  InverseLimit.surjective_liftMap_of_finite_fibers φ hφ hsurj

end Sequential

section Directed

/-- Induced map `DirectedInverseLimit P f → DirectedInverseLimit Q g` associated to a compatible
family of level maps `φ γ : P γ → Q γ` over a preordered index type `Γ`. -/
@[expose] def DirectedInverseLimit.liftMap
    {Γ : Type w} [Preorder Γ] {P : Γ → Type u} {Q : Γ → Type v}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    {g : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁}
    (φ : ∀ γ : Γ, P γ → Q γ)
    (hφ : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂) (x : P γ₂), φ γ₁ (f h x) = g h (φ γ₂ x))
    (x : DirectedInverseLimit P f) : DirectedInverseLimit Q g :=
  ⟨fun γ ↦ φ γ (x.val γ), fun _ _ h ↦
    (hφ h (x.val _)).symm.trans (congrArg (φ _) (x.bond h))⟩

/-- Definitional unfolding of `PaperLib.Topology.DirectedInverseLimit.liftMap`. -/
lemma DirectedInverseLimit.liftMap_def
    {Γ : Type w} [Preorder Γ] {P : Γ → Type u} {Q : Γ → Type v}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    {g : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁}
    (φ : ∀ γ : Γ, P γ → Q γ)
    (hφ : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂) (x : P γ₂), φ γ₁ (f h x) = g h (φ γ₂ x)) :
    DirectedInverseLimit.liftMap φ hφ = fun x : DirectedInverseLimit P f ↦
      ⟨fun γ ↦ φ γ (x.val γ), fun _ _ h ↦
        (hφ h (x.val _)).symm.trans (congrArg (φ _) (x.bond h))⟩ :=
  rfl

/-- Coordinatewise evaluation of `PaperLib.Topology.DirectedInverseLimit.liftMap`. -/
@[simp]
lemma DirectedInverseLimit.liftMap_apply
    {Γ : Type w} [Preorder Γ] {P : Γ → Type u} {Q : Γ → Type v}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    {g : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁}
    (φ : ∀ γ : Γ, P γ → Q γ)
    (hφ : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂) (x : P γ₂), φ γ₁ (f h x) = g h (φ γ₂ x))
    (x : DirectedInverseLimit P f) (γ : Γ) :
    (DirectedInverseLimit.liftMap φ hφ x).val γ = φ γ (x.val γ) :=
  rfl

/-- **Directed finite-fiber lifting**: for a functorial inverse system `(P, f)` over a directed
preorder `Γ`, any coherent target thread `y : DirectedInverseLimit Q g` whose fibers
`{x : P γ // φ γ x = y.val γ}` are all finite and nonempty lifts to `DirectedInverseLimit P f`. -/
theorem DirectedInverseLimit.exists_lift_of_finite_fibers
    {Γ : Type w} [Preorder Γ] [IsDirected Γ (· ≤ ·)]
    {P : Γ → Type u} {Q : Γ → Type v}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    {g : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁}
    [InverseSystem f]
    (φ : ∀ γ : Γ, P γ → Q γ)
    (hφ : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂) (x : P γ₂), φ γ₁ (f h x) = g h (φ γ₂ x))
    (y : DirectedInverseLimit Q g)
    [∀ γ : Γ, Finite {x : P γ // φ γ x = y.val γ}]
    [∀ γ : Γ, Nonempty {x : P γ // φ γ x = y.val γ}] :
    ∃ x : DirectedInverseLimit P f, DirectedInverseLimit.liftMap φ hφ x = y := by
  let F : Γ → Type u := fun γ ↦ {x : P γ // φ γ x = y.val γ}
  let fFib : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → F γ₂ → F γ₁ := fun _ _ h x ↦
    ⟨f h x.val, (hφ h x.val).trans ((congrArg (g h) x.property).trans (y.bond h))⟩
  have hsys : InverseSystem fFib :=
    { map_self := fun _ x ↦ Subtype.ext (InverseSystem.map_self (f := f) x.val)
      map_map := fun _ _ _ h₁₂ h₂₃ x ↦
        Subtype.ext (InverseSystem.map_map (f := f) h₁₂ h₂₃ x.val) }
  have hdir : IsDirectedOrder Γ := ⟨IsDirected.directed⟩
  obtain ⟨z, hz⟩ := TauCeti.exists_forall_map_eq_of_finite fFib
  exact ⟨⟨fun γ ↦ (z γ).val, fun _ _ h ↦ congrArg Subtype.val (hz h)⟩,
    DirectedInverseLimit.ext fun γ ↦ (z γ).property⟩

/-- **Directed finite-fiber surjectivity**: for a functorial inverse system `(P, f)` over a
directed preorder `Γ`, compatible levelwise surjections `φ γ : P γ → Q γ` with finite fibers
induce a surjection `DirectedInverseLimit.liftMap φ hφ`. -/
theorem DirectedInverseLimit.surjective_liftMap_of_finite_fibers
    {Γ : Type w} [Preorder Γ] [IsDirected Γ (· ≤ ·)]
    {P : Γ → Type u} {Q : Γ → Type v}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    {g : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁}
    [InverseSystem f]
    (φ : ∀ γ : Γ, P γ → Q γ)
    (hφ : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂) (x : P γ₂), φ γ₁ (f h x) = g h (φ γ₂ x))
    [∀ (γ : Γ) (y : Q γ), Finite {x : P γ // φ γ x = y}]
    (hsurj : ∀ γ : Γ, Function.Surjective (φ γ)) :
    Function.Surjective (DirectedInverseLimit.liftMap φ hφ) := by
  intro y
  have hne : ∀ γ : Γ, Nonempty {x : P γ // φ γ x = y.val γ} := fun γ ↦
    let ⟨x, hx⟩ := hsurj γ (y.val γ)
    ⟨⟨x, hx⟩⟩
  exact DirectedInverseLimit.exists_lift_of_finite_fibers φ hφ y

/-- Directed surjectivity for a functorial inverse system of finite types `P γ` under compatible
levelwise surjections `φ γ : P γ → Q γ`. -/
theorem DirectedInverseLimit.surjective_liftMap_of_finite
    {Γ : Type w} [Preorder Γ] [IsDirected Γ (· ≤ ·)]
    {P : Γ → Type u} {Q : Γ → Type v}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    {g : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁}
    [InverseSystem f]
    (φ : ∀ γ : Γ, P γ → Q γ)
    (hφ : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂) (x : P γ₂), φ γ₁ (f h x) = g h (φ γ₂ x))
    [∀ γ : Γ, Finite (P γ)]
    (hsurj : ∀ γ : Γ, Function.Surjective (φ γ)) :
    Function.Surjective (DirectedInverseLimit.liftMap φ hφ) :=
  DirectedInverseLimit.surjective_liftMap_of_finite_fibers φ hφ hsurj

end Directed

section LinearProjLim

/-- Sequential `R`-linear projective limit of an inverse sequence `(M, f)` of `R`-modules over a
semiring `R`, realized as the `R`-submodule of coherent threads `x : ∀ n, M n` satisfying
`f n (x (n + 1)) = x n` for all `n : ℕ`. -/
@[expose] def SeqProjLim {R : Type w} [Semiring R] (M : ℕ → Type u)
    [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    (f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n) : Submodule R (∀ n : ℕ, M n) where
  carrier := {x : ∀ n : ℕ, M n | ∀ n : ℕ, f n (x (n + 1)) = x n}
  zero_mem' n := map_zero (f n)
  add_mem' {x y} hx hy n := by
    change f n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  smul_mem' c {x} hx n := by
    change f n (c • x (n + 1)) = c • x n
    rw [map_smul, hx n]

/-- Definitional unfolding of `PaperLib.Topology.SeqProjLim`. -/
lemma seqProjLim_def {R : Type w} [Semiring R] (M : ℕ → Type u)
    [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    (f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n) :
    (SeqProjLim M f : Set (∀ n : ℕ, M n)) =
      {x : ∀ n : ℕ, M n | ∀ n : ℕ, f n (x (n + 1)) = x n} :=
  rfl

/-- Membership characterization for `PaperLib.Topology.SeqProjLim`. -/
lemma mem_seqProjLim_iff {R : Type w} [Semiring R] {M : ℕ → Type u}
    [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    {f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n} {x : ∀ n : ℕ, M n} :
    x ∈ SeqProjLim M f ↔ ∀ n : ℕ, f n (x (n + 1)) = x n :=
  Iff.rfl

/-- Two coherent threads in `PaperLib.Topology.SeqProjLim` are equal iff all coordinates agree. -/
@[ext]
lemma SeqProjLim.ext {R : Type w} [Semiring R] {M : ℕ → Type u}
    [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    {f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n} {x y : SeqProjLim M f}
    (h : ∀ n : ℕ, x.val n = y.val n) : x = y :=
  Subtype.ext (funext h)

/-- The `n`-th coordinate evaluation linear map `SeqProjLim M f →ₗ[R] M n`. -/
@[expose] def SeqProjLim.eval {R : Type w} [Semiring R] {M : ℕ → Type u}
    [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    {f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n} (n : ℕ) :
    SeqProjLim M f →ₗ[R] M n where
  toFun x := x.val n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.Topology.SeqProjLim.eval`. -/
lemma SeqProjLim.eval_def {R : Type w} [Semiring R] {M : ℕ → Type u}
    [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    {f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n} (n : ℕ) :
    SeqProjLim.eval (R := R) (M := M) (f := f) n =
      { toFun := fun x ↦ x.val n
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluation formula for `PaperLib.Topology.SeqProjLim.eval`. -/
@[simp]
lemma SeqProjLim.eval_apply {R : Type w} [Semiring R] {M : ℕ → Type u}
    [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    {f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n} (n : ℕ) (x : SeqProjLim M f) :
    SeqProjLim.eval n x = x.val n :=
  rfl

/-- Induced `R`-linear map `SeqProjLim M f →ₗ[R] SeqProjLim N g` associated to a compatible
family of `R`-linear maps `φ n : M n →ₗ[R] N n`. -/
@[expose] def SeqProjLim.map {R : Type w} [Semiring R]
    {M : ℕ → Type u} [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    {N : ℕ → Type v} [∀ n : ℕ, AddCommMonoid (N n)] [∀ n : ℕ, Module R (N n)]
    {f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n} {g : ∀ n : ℕ, N (n + 1) →ₗ[R] N n}
    (φ : ∀ n : ℕ, M n →ₗ[R] N n)
    (hφ : ∀ (n : ℕ) (x : M (n + 1)), φ n (f n x) = g n (φ (n + 1) x)) :
    SeqProjLim M f →ₗ[R] SeqProjLim N g where
  toFun x :=
    ⟨fun n ↦ φ n (x.val n), fun n ↦
      (hφ n (x.val (n + 1))).symm.trans (congrArg (φ n) (x.property n))⟩
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (φ n) (x.val n) (y.val n))
  map_smul' c x := Subtype.ext (funext fun n ↦ map_smul (φ n) c (x.val n))

/-- Definitional unfolding of `PaperLib.Topology.SeqProjLim.map`. -/
lemma SeqProjLim.map_def {R : Type w} [Semiring R]
    {M : ℕ → Type u} [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    {N : ℕ → Type v} [∀ n : ℕ, AddCommMonoid (N n)] [∀ n : ℕ, Module R (N n)]
    {f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n} {g : ∀ n : ℕ, N (n + 1) →ₗ[R] N n}
    (φ : ∀ n : ℕ, M n →ₗ[R] N n)
    (hφ : ∀ (n : ℕ) (x : M (n + 1)), φ n (f n x) = g n (φ (n + 1) x)) :
    SeqProjLim.map φ hφ =
      { toFun := fun x ↦
          ⟨fun n ↦ φ n (x.val n), fun n ↦
            (hφ n (x.val (n + 1))).symm.trans (congrArg (φ n) (x.property n))⟩
        map_add' := fun x y ↦ Subtype.ext (funext fun n ↦ map_add (φ n) (x.val n) (y.val n))
        map_smul' := fun c x ↦ Subtype.ext (funext fun n ↦ map_smul (φ n) c (x.val n)) } :=
  rfl

/-- Coordinatewise evaluation of `PaperLib.Topology.SeqProjLim.map`. -/
@[simp]
lemma SeqProjLim.map_apply {R : Type w} [Semiring R]
    {M : ℕ → Type u} [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    {N : ℕ → Type v} [∀ n : ℕ, AddCommMonoid (N n)] [∀ n : ℕ, Module R (N n)]
    {f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n} {g : ∀ n : ℕ, N (n + 1) →ₗ[R] N n}
    (φ : ∀ n : ℕ, M n →ₗ[R] N n)
    (hφ : ∀ (n : ℕ) (x : M (n + 1)), φ n (f n x) = g n (φ (n + 1) x))
    (x : SeqProjLim M f) (n : ℕ) :
    (SeqProjLim.map φ hφ x).val n = φ n (x.val n) :=
  rfl

/-- If every level map `φ n : M n →ₗ[R] N n` is injective, then `SeqProjLim.map φ hφ` is
injective. -/
theorem SeqProjLim.map_injective {R : Type w} [Semiring R]
    {M : ℕ → Type u} [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    {N : ℕ → Type v} [∀ n : ℕ, AddCommMonoid (N n)] [∀ n : ℕ, Module R (N n)]
    {f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n} {g : ∀ n : ℕ, N (n + 1) →ₗ[R] N n}
    (φ : ∀ n : ℕ, M n →ₗ[R] N n)
    (hφ : ∀ (n : ℕ) (x : M (n + 1)), φ n (f n x) = g n (φ (n + 1) x))
    (hinj : ∀ n : ℕ, Function.Injective (φ n)) :
    Function.Injective (SeqProjLim.map φ hφ) := by
  intro x y hxy
  ext n
  exact hinj n (congrArg (fun z : SeqProjLim N g ↦ z.val n) hxy)

private def fiberEquivKer {R : Type w} [Semiring R] {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (φ : A →ₗ[R] B) {x₀ : A} {y : B} (hx₀ : φ x₀ = y) :
    {x : A // φ x = y} ≃ LinearMap.ker φ where
  toFun x := ⟨x.val - x₀, by rw [LinearMap.mem_ker, map_sub, x.property, hx₀, sub_self]⟩
  invFun k := ⟨x₀ + k.val, by rw [map_add, hx₀, LinearMap.mem_ker.mp k.property, add_zero]⟩
  left_inv x := Subtype.ext (add_sub_cancel x₀ x.val)
  right_inv k := Subtype.ext (add_sub_cancel_left x₀ k.val)

/-- For an `R`-linear map `φ : A →ₗ[R] B` between `R`-modules on additive commutative groups,
any nonempty fiber `{x : A // φ x = y}` (i.e. with `y ∈ LinearMap.range φ`) is finite if and only
if `LinearMap.ker φ` is finite. -/
theorem finite_fiber_iff_finite_ker {R : Type w} [Semiring R] {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (φ : A →ₗ[R] B) {y : B} (hy : y ∈ LinearMap.range φ) :
    Finite {x : A // φ x = y} ↔ Finite (LinearMap.ker φ) := by
  obtain ⟨x₀, hx₀⟩ := hy
  let e := fiberEquivKer φ hx₀
  exact ⟨fun _ ↦ Finite.of_equiv _ e, fun _ ↦ Finite.of_equiv _ e.symm⟩

/-- **Mittag–Leffler finite-kernel surjectivity**: if `φ n : M n →ₗ[R] N n` are compatible
`R`-linear surjections with finite kernels `[∀ n, Finite (LinearMap.ker (φ n))]`, then
`SeqProjLim.map φ hφ : SeqProjLim M f →ₗ[R] SeqProjLim N g` is surjective. -/
theorem SeqProjLim.map_surjective_of_finite_ker {R : Type w} [Semiring R]
    {M : ℕ → Type u} [∀ n : ℕ, AddCommGroup (M n)] [∀ n : ℕ, Module R (M n)]
    {N : ℕ → Type v} [∀ n : ℕ, AddCommGroup (N n)] [∀ n : ℕ, Module R (N n)]
    {f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n} {g : ∀ n : ℕ, N (n + 1) →ₗ[R] N n}
    (φ : ∀ n : ℕ, M n →ₗ[R] N n)
    (hφ : ∀ (n : ℕ) (x : M (n + 1)), φ n (f n x) = g n (φ (n + 1) x))
    [∀ n : ℕ, Finite (LinearMap.ker (φ n))]
    (hsurj : ∀ n : ℕ, Function.Surjective (φ n)) :
    Function.Surjective (SeqProjLim.map φ hφ) := by
  intro y
  have hfin : ∀ n : ℕ, Finite {x : M n // φ n x = y.val n} := fun n ↦
    (finite_fiber_iff_finite_ker (φ n) (hsurj n (y.val n))).mpr inferInstance
  have hne : ∀ n : ℕ, Nonempty {x : M n // φ n x = y.val n} := fun n ↦
    let ⟨x, hx⟩ := hsurj n (y.val n)
    ⟨⟨x, hx⟩⟩
  obtain ⟨x, hx_coh, hx_lift⟩ :=
    exists_coherent_lift_of_finite_fibers (fun n ↦ f n) (fun n ↦ g n) (fun n ↦ φ n) hφ
      y.val y.property
  exact ⟨⟨x, hx_coh⟩, Subtype.ext (funext hx_lift)⟩

/-- If every module `M n` in the source tower is finite and `φ n : M n →ₗ[R] N n` are
compatible levelwise surjections, then `SeqProjLim.map φ hφ` is surjective. -/
theorem SeqProjLim.map_surjective_of_finite {R : Type w} [Semiring R]
    {M : ℕ → Type u} [∀ n : ℕ, AddCommMonoid (M n)] [∀ n : ℕ, Module R (M n)]
    {N : ℕ → Type v} [∀ n : ℕ, AddCommMonoid (N n)] [∀ n : ℕ, Module R (N n)]
    {f : ∀ n : ℕ, M (n + 1) →ₗ[R] M n} {g : ∀ n : ℕ, N (n + 1) →ₗ[R] N n}
    (φ : ∀ n : ℕ, M n →ₗ[R] N n)
    (hφ : ∀ (n : ℕ) (x : M (n + 1)), φ n (f n x) = g n (φ (n + 1) x))
    [∀ n : ℕ, Finite (M n)]
    (hsurj : ∀ n : ℕ, Function.Surjective (φ n)) :
    Function.Surjective (SeqProjLim.map φ hφ) := by
  intro y
  have hne : ∀ n : ℕ, Nonempty {x : M n // φ n x = y.val n} := fun n ↦
    let ⟨x, hx⟩ := hsurj n (y.val n)
    ⟨⟨x, hx⟩⟩
  obtain ⟨x, hx_coh, hx_lift⟩ :=
    exists_coherent_lift_of_finite_fibers (fun n ↦ f n) (fun n ↦ g n) (fun n ↦ φ n) hφ
      y.val y.property
  exact ⟨⟨x, hx_coh⟩, Subtype.ext (funext hx_lift)⟩

end LinearProjLim

section Counterexample

private lemma int_double_seq_eq_zero (z : ℕ → ℤ)
    (hstep : ∀ n : ℕ, (2 : ℤ) * z (n + 1) = z n) (n : ℕ) : z n = 0 := by
  have hiter : ∀ k : ℕ, 2 ^ k * (z (n + k)).natAbs = (z n).natAbs := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Nat.add_zero, one_mul]
    | succ k ih =>
      have hs : 2 * (z (n + k + 1)).natAbs = (z (n + k)).natAbs := by
        have h1 := congrArg Int.natAbs (hstep (n + k))
        rw [Int.natAbs_mul] at h1
        exact h1
      change 2 ^ (k + 1) * (z (n + k + 1)).natAbs = (z n).natAbs
      rw [pow_succ, mul_assoc, hs, ih]
  by_contra ha
  have hmul : 2 ^ (z n).natAbs * (z (n + (z n).natAbs)).natAbs = (z n).natAbs :=
    hiter (z n).natAbs
  have hm : 1 ≤ (z (n + (z n).natAbs)).natAbs := by
    refine Nat.pos_of_ne_zero fun hm0 ↦ ?_
    rw [hm0, mul_zero] at hmul
    exact ha (Int.natAbs_eq_zero.mp hmul.symm)
  have hle : 2 ^ (z n).natAbs ≤ (z n).natAbs :=
    (Nat.le_mul_of_pos_right (2 ^ (z n).natAbs) hm).trans_eq hmul
  have hlt : (z n).natAbs < 2 ^ (z n).natAbs := Nat.lt_pow_self (by decide)
  omega

/-- **Sharpness counterexample**: the canonical quotient `(Int.castAddHom (ZMod 3)).toIntLinearMap`
is surjective at every level from the `ℤ`-linear doubling tower `(ℤ, x ↦ 2 * x)` to
`(ZMod 3, y ↦ 2 * y)`, yet the induced map on `SeqProjLim` fails to be surjective because
`SeqProjLim` of `(ℤ, x ↦ 2 * x)` is trivial while `n ↦ (-1 : ZMod 3) ^ n` is a nonzero coherent
thread in the target limit. -/
theorem not_surjective_seqProjLim_intDouble_zmodThree :
    Function.Surjective (Int.castAddHom (ZMod 3)).toIntLinearMap ∧
      ¬ Function.Surjective
        (SeqProjLim.map (R := ℤ) (M := fun _ ↦ ℤ) (N := fun _ ↦ ZMod 3)
          (f := fun _ ↦ (2 : ℤ) • LinearMap.id)
          (g := fun _ ↦ (2 : ℤ) • LinearMap.id)
          (fun _ ↦ (Int.castAddHom (ZMod 3)).toIntLinearMap)
          fun _ x ↦ map_zsmul (Int.castAddHom (ZMod 3)).toIntLinearMap 2 x) := by
  refine ⟨ZMod.intCast_surjective, fun hsurj ↦ ?_⟩
  let y : SeqProjLim (R := ℤ) (fun _ ↦ ZMod 3) (fun _ ↦ (2 : ℤ) • LinearMap.id) :=
    ⟨fun n ↦ (-1 : ZMod 3) ^ n, fun n ↦ by
      dsimp only
      rw [LinearMap.smul_apply, LinearMap.id_apply, zsmul_eq_mul, Int.cast_ofNat]
      have h2 : (2 : ZMod 3) = (-1 : ZMod 3) := by decide
      rw [h2, pow_succ', ← mul_assoc,
        show (-1 : ZMod 3) * (-1) = 1 by decide, one_mul]⟩
  obtain ⟨x, hx⟩ := hsurj y
  have hx0 : x = 0 := by
    ext n
    exact int_double_seq_eq_zero x.val (fun k ↦ by
      have hk := x.property k
      dsimp only at hk
      rw [LinearMap.smul_apply, LinearMap.id_apply, zsmul_eq_mul] at hk
      exact hk) n
  have hy0 : y = 0 := by
    rw [← hx, hx0, map_zero]
  have h01 : ((-1 : ZMod 3) ^ 0) = 0 := congrArg (fun z ↦ z.val 0) hy0
  exact absurd h01 (by decide)

end Counterexample

section NonvacuityExamples

-- Positive finite-fiber surjectivity on `InverseLimit` with infinite level types `ℤ × Bool`.
example :
    let C : InverseSeq.{0} := ⟨fun _ ↦ ℤ × Bool, fun _ p ↦ (2 * p.fst, p.snd)⟩
    let D : InverseSeq.{0} := ⟨fun _ ↦ ℤ, fun _ k ↦ 2 * k⟩
    Function.Surjective
      (InverseLimit.liftMap (C := C) (D := D) (fun _ p ↦ p.fst) (fun _ _ ↦ rfl)) := by
  intro C D
  have hfin : ∀ (n : ℕ) (y : D.obj n), Finite {x : C.obj n // x.fst = y} := by
    intro n y
    let e : {x : ℤ × Bool // x.fst = y} ≃ Bool :=
      { toFun := fun x ↦ x.val.snd
        invFun := fun b ↦ ⟨(y, b), rfl⟩
        left_inv := fun x ↦ Subtype.ext (Prod.ext x.property.symm rfl)
        right_inv := fun _ ↦ rfl }
    exact Finite.of_equiv Bool e.symm
  exact InverseLimit.surjective_liftMap_of_finite_fibers
    (C := C) (D := D) (fun _ p ↦ p.fst) (fun _ _ ↦ rfl) fun _ y ↦ ⟨(y, true), rfl⟩

-- Positive finite-level surjectivity on `InverseLimit` for nontrivial finite towers.
example :
    Function.Surjective
      (InverseLimit.liftMap
        (C := InverseSeq.const (ZMod 4)) (D := InverseSeq.const (ZMod 2))
        (fun _ ↦ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (fun _ _ ↦ rfl)) := by
  refine InverseLimit.surjective_liftMap_of_finite
    (C := InverseSeq.const (ZMod 4)) (D := InverseSeq.const (ZMod 2))
    (fun _ ↦ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (fun _ _ ↦ rfl)
    fun _ (y : ZMod 2) ↦ ⟨(y.val : ZMod 4), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

-- Positive finite-fiber surjectivity over the non-linear directed poset `ℕ × ℕ`.
example :
    Function.Surjective
      (DirectedInverseLimit.liftMap (Γ := ℕ × ℕ)
        (P := fun _ ↦ ℤ × Bool) (Q := fun _ ↦ ℤ)
        (f := fun _ _ _ ↦ id) (g := fun _ _ _ ↦ id)
        (fun _ p ↦ p.fst) (fun _ _ _ _ ↦ rfl)) := by
  have hsys : InverseSystem (fun ⦃_ _ : ℕ × ℕ⦄ (_ : _ ≤ _) ↦ (id : ℤ × Bool → ℤ × Bool)) :=
    { map_self := fun _ _ ↦ rfl
      map_map := fun _ _ _ _ _ _ ↦ rfl }
  have hfin : ∀ (_ : ℕ × ℕ) (y : ℤ), Finite {x : ℤ × Bool // x.fst = y} := fun _ y ↦
    Finite.of_equiv Bool
      { toFun := fun b ↦ ⟨(y, b), rfl⟩
        invFun := fun x ↦ x.val.snd
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Subtype.ext (Prod.ext x.property.symm rfl) }
  exact @DirectedInverseLimit.surjective_liftMap_of_finite_fibers (ℕ × ℕ) _ _
    (fun _ ↦ ℤ × Bool) (fun _ ↦ ℤ) (fun _ _ _ ↦ id) (fun _ _ _ ↦ id) hsys
    (fun _ p ↦ p.fst) (fun _ _ _ _ ↦ rfl) hfin fun _ y ↦ ⟨(y, false), rfl⟩

-- Positive finite-kernel surjectivity on `SeqProjLim` with infinite modules `ℤ × ZMod 2`.
example :
    let fst : ℤ × ZMod 2 →ₗ[ℤ] ℤ :=
      { toFun := Prod.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    Function.Surjective
      (SeqProjLim.map (R := ℤ) (M := fun _ ↦ ℤ × ZMod 2) (N := fun _ ↦ ℤ)
        (f := fun _ ↦ LinearMap.id) (g := fun _ ↦ LinearMap.id)
        (fun _ ↦ fst) (fun _ _ ↦ rfl)) := by
  intro fst
  have hker : ∀ _ : ℕ, Finite (LinearMap.ker fst) := fun _ ↦
    Finite.of_equiv (ZMod 2)
      { toFun := fun b ↦ ⟨(0, b), rfl⟩
        invFun := fun x ↦ x.val.snd
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Subtype.ext (Prod.ext (LinearMap.mem_ker.mp x.property).symm rfl) }
  exact @SeqProjLim.map_surjective_of_finite_ker ℤ _ (fun _ ↦ ℤ × ZMod 2) _ _ (fun _ ↦ ℤ) _ _
    (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id) (fun _ ↦ fst) (fun _ _ ↦ rfl) hker
    fun _ y ↦ ⟨(y, 0), rfl⟩

end NonvacuityExamples

end PaperLib.Topology

end
