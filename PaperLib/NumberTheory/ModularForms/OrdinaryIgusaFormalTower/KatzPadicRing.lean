/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.HasseOrdinaryLocus
public import PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.IgusaDiamondAction

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Katz Generalized `p`-Adic Modular Functions over the Ordinary Igusa Tower

This module constructs Katz's ring `V = V(p, \mathcal{O})` of generalized `p`-adic modular
functions from any projective-inductive ordinary Igusa tower `T : PadicIgusaTower p`, proves
its structural properties (`p`-adic completeness, separatedness, `p`-torsion-freeness, continuous
`ℤ_[p]ˣ`-diamond action, Galois descent `V^{ℤ_[p]ˣ} = W`), and develops the algebraic API for
diamond-eigenfunctions and integer weights `IsWeightOf`, `IsIntWeight`.

## Main definitions

* `PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.KatzPadicRing`:
  * `KatzModRingLevel`: the inductive limit `V_m = \varinjlim_n A_{n,m}` at truncation `p^m`.
  * `KatzBaseRing`: the `p`-adic projective limit base `W = \varprojlim_m S_m`.
  * `KatzModularRing`: Katz's ring `V = \varprojlim_m V_m` of generalized `p`-adic modular
    functions.
  * `IsWeightOf`, `IsIntWeight`: predicates for diamond-eigenfunctions of character `χ` or integer
    weight `k : ℤ`.

## Main results

* `KatzModularRing.proj_surjective`, `KatzModularRing.proj_ker`: canonical reduction
  `V →+* V_m` is surjective with kernel `p^m V`.
* `KatzModularRing.p_torsionFree`, `KatzModularRing.padic_complete`,
  `KatzModularRing.padic_separated`: `V` is `p`-torsion-free, `p`-adically separated, and
  `p`-adically complete.
* `KatzModularRing.diamond_invariant_iff`: Galois descent `V^{ℤ_[p]ˣ} = W`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular Functions of
  One Variable III*, Lecture Notes in Math. 350, Springer, 1973, 69–190.
* N. M. Katz, *Higher congruences between modular forms*, Ann. of Math. (2) 101 (1975), 332–367.
* F. Q. Gouvêa, *Arithmetic of p-adic Modular Forms*, Lecture Notes in Math. 1304, Springer, 1988,
  Ch. II.
* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer Monographs in Mathematics,
  2004, Ch. 8.1–8.2.
-/

public section

namespace PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.KatzPadicRing

open HasseOrdinaryLocus IgusaDiamondAction

/-! ### 1. Inductive Limit `V_m = \varinjlim_n A_{n,m}` at Truncation `p^m` -/

section KatzModRingLevel

/-- Equivalence relation identifying elements of `T.ring n m` that agree after a finite
horizontal transition `T.horiz`. -/
@[expose] def towerLevelRel {p : ℕ} (T : PadicIgusaTower p) (m : ℕ)
    (x y : Σ n : ℕ, T.ring n m) : Prop :=
  ∃ (N : ℕ) (hx : x.1 ≤ N) (hy : y.1 ≤ N), T.horiz hx x.2 = T.horiz hy y.2

theorem towerLevelRel_equivalence {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    Equivalence (towerLevelRel T m) where
  refl x := ⟨x.1, le_refl _, le_refl _, rfl⟩
  symm := fun ⟨N, hx, hy, h⟩ ↦ ⟨N, hy, hx, h.symm⟩
  trans := fun {x y z} ⟨N₁, hx₁, hy₁, h₁⟩ ⟨N₂, hy₂, hz₂, h₂⟩ ↦ by
    let N := max N₁ N₂
    have hxN : x.1 ≤ N := hx₁.trans (le_max_left _ _)
    have hyN : y.1 ≤ N := hy₁.trans (le_max_left _ _)
    have hzN : z.1 ≤ N := hz₂.trans (le_max_right _ _)
    have h1' : T.horiz hxN x.2 = T.horiz hyN y.2 := by
      have hc1 : T.horiz hxN x.2 = T.horiz (le_max_left N₁ N₂) (T.horiz hx₁ x.2) := by
        simpa [← T.horiz_comp] using congrArg (· x.2) (T.horiz_comp hx₁ (le_max_left N₁ N₂)).symm
      have hc2 : T.horiz hyN y.2 = T.horiz (le_max_left N₁ N₂) (T.horiz hy₁ y.2) := by
        simpa [← T.horiz_comp] using congrArg (· y.2) (T.horiz_comp hy₁ (le_max_left N₁ N₂)).symm
      rw [hc1, hc2, h₁]
    have h2' : T.horiz hyN y.2 = T.horiz hzN z.2 := by
      have hc1 : T.horiz hyN y.2 = T.horiz (le_max_right N₁ N₂) (T.horiz hy₂ y.2) := by
        simpa [← T.horiz_comp] using congrArg (· y.2) (T.horiz_comp hy₂ (le_max_right N₁ N₂)).symm
      have hc2 : T.horiz hzN z.2 = T.horiz (le_max_right N₁ N₂) (T.horiz hz₂ z.2) := by
        simpa [← T.horiz_comp] using congrArg (· z.2) (T.horiz_comp hz₂ (le_max_right N₁ N₂)).symm
      rw [hc1, hc2, h₂]
    exact ⟨N, hxN, hzN, h1'.trans h2'⟩

/-- Setoid defining the inductive limit `V_m = \varinjlim_n A_{n,m}` over horizontal transitions. -/
@[expose] def towerLevelSetoid {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    Setoid (Σ n : ℕ, T.ring n m) where
  r := towerLevelRel T m
  iseqv := towerLevelRel_equivalence T m

/-- The mod-`p^m` generalized modular ring `V_m = \varinjlim_n A_{n,m}` attached to a
projective-inductive Igusa tower `T`. -/
abbrev KatzModRingLevel {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) : Type _ :=
  Quotient (towerLevelSetoid T m)

namespace KatzModRingLevel

/-- Canonical representative injection into `KatzModRingLevel T m` before algebra bundling. -/
@[expose] def mk {p : ℕ} {T : PadicIgusaTower p} {m : ℕ} (n : ℕ) (x : T.ring n m) :
    KatzModRingLevel T m :=
  Quotient.mk (towerLevelSetoid T m) ⟨n, x⟩

private lemma mk_horiz {p : ℕ} {T : PadicIgusaTower p} {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (x : T.ring n₁ m) : mk n₂ (T.horiz h x) = mk n₁ x :=
  Quotient.sound ⟨n₂, le_refl _, h, by
    simp [T.horiz_self]⟩

private lemma mk_eq_iff {p : ℕ} {T : PadicIgusaTower p} {m n : ℕ} {x y : T.ring n m} :
    mk n x = mk n y ↔ x = y := by
  constructor
  · intro h
    obtain ⟨N, hx, hy, heq⟩ := Quotient.exact h
    exact T.horiz_injective hx heq
  · intro h
    subst h
    rfl

lemma lift₂_add_wd {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    ∀ (a₁ b₁ a₂ b₂ : Σ n : ℕ, T.ring n m),
      towerLevelSetoid T m a₁ a₂ → towerLevelSetoid T m b₁ b₂ →
        mk (max a₁.1 b₁.1)
            (T.horiz (le_max_left a₁.1 b₁.1) a₁.2 + T.horiz (le_max_right a₁.1 b₁.1) b₁.2) =
          mk (max a₂.1 b₂.1)
            (T.horiz (le_max_left a₂.1 b₂.1) a₂.2 + T.horiz (le_max_right a₂.1 b₂.1) b₂.2) :=
  fun a₁ b₁ a₂ b₂ ⟨Na, ha₁, ha₂, ha⟩ ⟨Nb, hb₁, hb₂, hb⟩ ↦ by
    refine Quotient.sound ⟨max Na Nb, max_le_max ha₁ hb₁, max_le_max ha₂ hb₂, ?_⟩
    simp only [map_add]
    have h1a : T.horiz (max_le_max ha₁ hb₁) (T.horiz (le_max_left a₁.1 b₁.1) a₁.2) =
        T.horiz (le_max_left Na Nb) (T.horiz ha₁ a₁.2) := by
      have l := congrArg (· a₁.2) (T.horiz_comp (le_max_left a₁.1 b₁.1) (max_le_max ha₁ hb₁))
      have r := congrArg (· a₁.2) (T.horiz_comp ha₁ (le_max_left Na Nb))
      exact l.trans r.symm
    have h2a : T.horiz (max_le_max ha₂ hb₂) (T.horiz (le_max_left a₂.1 b₂.1) a₂.2) =
        T.horiz (le_max_left Na Nb) (T.horiz ha₂ a₂.2) := by
      have l := congrArg (· a₂.2) (T.horiz_comp (le_max_left a₂.1 b₂.1) (max_le_max ha₂ hb₂))
      have r := congrArg (· a₂.2) (T.horiz_comp ha₂ (le_max_left Na Nb))
      exact l.trans r.symm
    have h1b : T.horiz (max_le_max ha₁ hb₁) (T.horiz (le_max_right a₁.1 b₁.1) b₁.2) =
        T.horiz (le_max_right Na Nb) (T.horiz hb₁ b₁.2) := by
      have l := congrArg (· b₁.2) (T.horiz_comp (le_max_right a₁.1 b₁.1) (max_le_max ha₁ hb₁))
      have r := congrArg (· b₁.2) (T.horiz_comp hb₁ (le_max_right Na Nb))
      exact l.trans r.symm
    have h2b : T.horiz (max_le_max ha₂ hb₂) (T.horiz (le_max_right a₂.1 b₂.1) b₂.2) =
        T.horiz (le_max_right Na Nb) (T.horiz hb₂ b₂.2) := by
      have l := congrArg (· b₂.2) (T.horiz_comp (le_max_right a₂.1 b₂.1) (max_le_max ha₂ hb₂))
      have r := congrArg (· b₂.2) (T.horiz_comp hb₂ (le_max_right Na Nb))
      exact l.trans r.symm
    rw [h1a, h2a, h1b, h2b, ha, hb]

lemma lift₂_mul_wd {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    ∀ (a₁ b₁ a₂ b₂ : Σ n : ℕ, T.ring n m),
      towerLevelSetoid T m a₁ a₂ → towerLevelSetoid T m b₁ b₂ →
        mk (max a₁.1 b₁.1)
            (T.horiz (le_max_left a₁.1 b₁.1) a₁.2 * T.horiz (le_max_right a₁.1 b₁.1) b₁.2) =
          mk (max a₂.1 b₂.1)
            (T.horiz (le_max_left a₂.1 b₂.1) a₂.2 * T.horiz (le_max_right a₂.1 b₂.1) b₂.2) :=
  fun a₁ b₁ a₂ b₂ ⟨Na, ha₁, ha₂, ha⟩ ⟨Nb, hb₁, hb₂, hb⟩ ↦ by
    refine Quotient.sound ⟨max Na Nb, max_le_max ha₁ hb₁, max_le_max ha₂ hb₂, ?_⟩
    simp only [map_mul]
    have h1a : T.horiz (max_le_max ha₁ hb₁) (T.horiz (le_max_left a₁.1 b₁.1) a₁.2) =
        T.horiz (le_max_left Na Nb) (T.horiz ha₁ a₁.2) := by
      have l := congrArg (· a₁.2) (T.horiz_comp (le_max_left a₁.1 b₁.1) (max_le_max ha₁ hb₁))
      have r := congrArg (· a₁.2) (T.horiz_comp ha₁ (le_max_left Na Nb))
      exact l.trans r.symm
    have h2a : T.horiz (max_le_max ha₂ hb₂) (T.horiz (le_max_left a₂.1 b₂.1) a₂.2) =
        T.horiz (le_max_left Na Nb) (T.horiz ha₂ a₂.2) := by
      have l := congrArg (· a₂.2) (T.horiz_comp (le_max_left a₂.1 b₂.1) (max_le_max ha₂ hb₂))
      have r := congrArg (· a₂.2) (T.horiz_comp ha₂ (le_max_left Na Nb))
      exact l.trans r.symm
    have h1b : T.horiz (max_le_max ha₁ hb₁) (T.horiz (le_max_right a₁.1 b₁.1) b₁.2) =
        T.horiz (le_max_right Na Nb) (T.horiz hb₁ b₁.2) := by
      have l := congrArg (· b₁.2) (T.horiz_comp (le_max_right a₁.1 b₁.1) (max_le_max ha₁ hb₁))
      have r := congrArg (· b₁.2) (T.horiz_comp hb₁ (le_max_right Na Nb))
      exact l.trans r.symm
    have h2b : T.horiz (max_le_max ha₂ hb₂) (T.horiz (le_max_right a₂.1 b₂.1) b₂.2) =
        T.horiz (le_max_right Na Nb) (T.horiz hb₂ b₂.2) := by
      have l := congrArg (· b₂.2) (T.horiz_comp (le_max_right a₂.1 b₂.1) (max_le_max ha₂ hb₂))
      have r := congrArg (· b₂.2) (T.horiz_comp hb₂ (le_max_right Na Nb))
      exact l.trans r.symm
    rw [h1a, h2a, h1b, h2b, ha, hb]

lemma lift_neg_wd {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    ∀ a b : Σ n : ℕ, T.ring n m,
      towerLevelSetoid T m a b → mk a.1 (-a.2) = mk b.1 (-b.2) :=
  fun _ _ ⟨N, ha, hb, h⟩ ↦ Quotient.sound ⟨N, ha, hb, by simp only [map_neg, h]⟩

lemma lift_nsmul_wd {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) (k : ℕ) :
    ∀ a b : Σ n : ℕ, T.ring n m,
      towerLevelSetoid T m a b → mk a.1 (k • a.2) = mk b.1 (k • b.2) :=
  fun _ _ ⟨N, ha, hb, h⟩ ↦ Quotient.sound ⟨N, ha, hb, by simp only [map_nsmul, h]⟩

lemma lift_zsmul_wd {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) (k : ℤ) :
    ∀ a b : Σ n : ℕ, T.ring n m,
      towerLevelSetoid T m a b → mk a.1 (k • a.2) = mk b.1 (k • b.2) :=
  fun _ _ ⟨N, ha, hb, h⟩ ↦ Quotient.sound ⟨N, ha, hb, by simp only [map_zsmul, h]⟩

private lemma mk_add_mk_aux {p : ℕ} (T : PadicIgusaTower p) (m n : ℕ) (x y : T.ring n m) :
    Quotient.lift₂
      (fun a b ↦ mk (max a.1 b.1)
        (T.horiz (le_max_left a.1 b.1) a.2 + T.horiz (le_max_right a.1 b.1) b.2))
      (lift₂_add_wd T m) (mk n x) (mk n y) = mk n (x + y) := by
  change mk (max n n) (T.horiz (le_max_left n n) x + T.horiz (le_max_right n n) y) = mk n (x + y)
  refine Quotient.sound ⟨n, max_le (le_refl n) (le_refl n), le_refl n, ?_⟩
  simp only [T.horiz_self, AlgHom.id_apply, map_add]
  have hx : T.horiz (max_le (le_refl n) (le_refl n)) (T.horiz (le_max_left n n) x) = x := by
    have hc := congrArg (· x) (T.horiz_comp (le_max_left n n) (max_le (le_refl n) (le_refl n)))
    simpa [T.horiz_self] using hc
  have hy : T.horiz (max_le (le_refl n) (le_refl n)) (T.horiz (le_max_right n n) y) = y := by
    have hc := congrArg (· y) (T.horiz_comp (le_max_right n n) (max_le (le_refl n) (le_refl n)))
    simpa [T.horiz_self] using hc
  rw [hx, hy]

private lemma mk_mul_mk_aux {p : ℕ} (T : PadicIgusaTower p) (m n : ℕ) (x y : T.ring n m) :
    Quotient.lift₂
      (fun a b ↦ mk (max a.1 b.1)
        (T.horiz (le_max_left a.1 b.1) a.2 * T.horiz (le_max_right a.1 b.1) b.2))
      (lift₂_mul_wd T m) (mk n x) (mk n y) = mk n (x * y) := by
  change mk (max n n) (T.horiz (le_max_left n n) x * T.horiz (le_max_right n n) y) = mk n (x * y)
  refine Quotient.sound ⟨n, max_le (le_refl n) (le_refl n), le_refl n, ?_⟩
  simp only [T.horiz_self, AlgHom.id_apply, map_mul]
  have hx : T.horiz (max_le (le_refl n) (le_refl n)) (T.horiz (le_max_left n n) x) = x := by
    have hc := congrArg (· x) (T.horiz_comp (le_max_left n n) (max_le (le_refl n) (le_refl n)))
    simpa [T.horiz_self] using hc
  have hy : T.horiz (max_le (le_refl n) (le_refl n)) (T.horiz (le_max_right n n) y) = y := by
    have hc := congrArg (· y) (T.horiz_comp (le_max_right n n) (max_le (le_refl n) (le_refl n)))
    simpa [T.horiz_self] using hc
  rw [hx, hy]

private lemma lift₃_mk {p : ℕ} {T : PadicIgusaTower p} {m : ℕ}
    (a b c : KatzModRingLevel T m) :
    ∃ N : ℕ, ∃ x y z : T.ring N m, a = mk N x ∧ b = mk N y ∧ c = mk N z := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      induction c using Quotient.inductionOn with
      | h c =>
        let N := max a.1 (max b.1 c.1)
        refine ⟨N, T.horiz (le_max_left _ _) a.2,
          T.horiz ((le_max_left _ _).trans (le_max_right _ _)) b.2,
          T.horiz ((le_max_right _ _).trans (le_max_right _ _)) c.2, ?_, ?_, ?_⟩
        · exact (mk_horiz _ _).symm
        · exact (mk_horiz _ _).symm
        · exact (mk_horiz _ _).symm

private lemma lift₂_mk {p : ℕ} {T : PadicIgusaTower p} {m : ℕ}
    (a b : KatzModRingLevel T m) :
    ∃ N : ℕ, ∃ x y : T.ring N m, a = mk N x ∧ b = mk N y := by
  obtain ⟨N, x, y, _, ha, hb, _⟩ := lift₃_mk a b a
  exact ⟨N, x, y, ha, hb⟩

noncomputable instance instCommRing {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    CommRing (KatzModRingLevel T m) where
  add := Quotient.lift₂
    (fun a b ↦ mk (max a.1 b.1)
      (T.horiz (le_max_left a.1 b.1) a.2 + T.horiz (le_max_right a.1 b.1) b.2))
    (lift₂_add_wd T m)
  zero := mk 0 0
  neg := Quotient.lift (fun a ↦ mk a.1 (-a.2)) (lift_neg_wd T m)
  mul := Quotient.lift₂
    (fun a b ↦ mk (max a.1 b.1)
      (T.horiz (le_max_left a.1 b.1) a.2 * T.horiz (le_max_right a.1 b.1) b.2))
    (lift₂_mul_wd T m)
  one := mk 0 1
  nsmul k := Quotient.lift (fun a ↦ mk a.1 (k • a.2)) (lift_nsmul_wd T m k)
  zsmul k := Quotient.lift (fun a ↦ mk a.1 (k • a.2)) (lift_zsmul_wd T m k)
  nsmul_zero a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    have h0 : mk 0 (0 : T.ring 0 m) = mk N (0 : T.ring N m) := by
      simpa using (mk_horiz (T := T) (Nat.zero_le N) (0 : T.ring 0 m)).symm
    change mk N (0 • x) = mk 0 0
    rw [zero_nsmul, h0]
  nsmul_succ k a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    change mk N ((k + 1) • x) = Quotient.lift₂ _ (lift₂_add_wd T m) (mk N (k • x)) (mk N x)
    rw [mk_add_mk_aux, succ_nsmul]
  zsmul_zero' a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    have h0 : mk 0 (0 : T.ring 0 m) = mk N (0 : T.ring N m) := by
      simpa using (mk_horiz (T := T) (Nat.zero_le N) (0 : T.ring 0 m)).symm
    change mk N ((0 : ℤ) • x) = mk 0 0
    rw [zero_zsmul, h0]
  zsmul_succ' k a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    change mk N (((k.succ : ℕ) : ℤ) • x) =
      Quotient.lift₂ _ (lift₂_add_wd T m) (mk N ((k : ℤ) • x)) (mk N x)
    rw [mk_add_mk_aux, Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' k a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    change mk N (Int.negSucc k • x) =
      Quotient.lift (fun a ↦ mk a.1 (-a.2)) (lift_neg_wd T m) (mk N (((k.succ : ℕ) : ℤ) • x))
    change mk N (Int.negSucc k • x) = mk N (-(((k.succ : ℕ) : ℤ) • x))
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  add_assoc a b c := by
    obtain ⟨N, x, y, z, rfl, rfl, rfl⟩ := lift₃_mk a b c
    change Quotient.lift₂ _ (lift₂_add_wd T m)
        (Quotient.lift₂ _ (lift₂_add_wd T m) (mk N x) (mk N y)) (mk N z) =
      Quotient.lift₂ _ (lift₂_add_wd T m) (mk N x)
        (Quotient.lift₂ _ (lift₂_add_wd T m) (mk N y) (mk N z))
    simp only [mk_add_mk_aux, add_assoc]
  zero_add a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    have h0 : mk 0 (0 : T.ring 0 m) = mk N (0 : T.ring N m) := by
      simpa using (mk_horiz (T := T) (Nat.zero_le N) (0 : T.ring 0 m)).symm
    change Quotient.lift₂ _ (lift₂_add_wd T m) (mk 0 0) (mk N x) = mk N x
    rw [h0, mk_add_mk_aux, zero_add]
  add_zero a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    have h0 : mk 0 (0 : T.ring 0 m) = mk N (0 : T.ring N m) := by
      simpa using (mk_horiz (T := T) (Nat.zero_le N) (0 : T.ring 0 m)).symm
    change Quotient.lift₂ _ (lift₂_add_wd T m) (mk N x) (mk 0 0) = mk N x
    rw [h0, mk_add_mk_aux, add_zero]
  neg_add_cancel a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    have h0 : mk 0 (0 : T.ring 0 m) = mk N (0 : T.ring N m) := by
      simpa using (mk_horiz (T := T) (Nat.zero_le N) (0 : T.ring 0 m)).symm
    change Quotient.lift₂ _ (lift₂_add_wd T m)
      (Quotient.lift (fun a ↦ mk a.1 (-a.2)) (lift_neg_wd T m) (mk N x)) (mk N x) = mk 0 0
    change Quotient.lift₂ _ (lift₂_add_wd T m) (mk N (-x)) (mk N x) = mk 0 0
    rw [mk_add_mk_aux, neg_add_cancel, h0]
  add_comm a b := by
    obtain ⟨N, x, y, rfl, rfl⟩ := lift₂_mk a b
    change Quotient.lift₂ _ (lift₂_add_wd T m) (mk N x) (mk N y) =
      Quotient.lift₂ _ (lift₂_add_wd T m) (mk N y) (mk N x)
    simp only [mk_add_mk_aux, add_comm]
  mul_assoc a b c := by
    obtain ⟨N, x, y, z, rfl, rfl, rfl⟩ := lift₃_mk a b c
    change Quotient.lift₂ _ (lift₂_mul_wd T m)
        (Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N x) (mk N y)) (mk N z) =
      Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N x)
        (Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N y) (mk N z))
    simp only [mk_mul_mk_aux, mul_assoc]
  one_mul a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    have h1 : mk 0 (1 : T.ring 0 m) = mk N (1 : T.ring N m) := by
      simpa using (mk_horiz (T := T) (Nat.zero_le N) (1 : T.ring 0 m)).symm
    change Quotient.lift₂ _ (lift₂_mul_wd T m) (mk 0 1) (mk N x) = mk N x
    rw [h1, mk_mul_mk_aux, one_mul]
  mul_one a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    have h1 : mk 0 (1 : T.ring 0 m) = mk N (1 : T.ring N m) := by
      simpa using (mk_horiz (T := T) (Nat.zero_le N) (1 : T.ring 0 m)).symm
    change Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N x) (mk 0 1) = mk N x
    rw [h1, mk_mul_mk_aux, mul_one]
  zero_mul a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    have h0 : mk 0 (0 : T.ring 0 m) = mk N (0 : T.ring N m) := by
      simpa using (mk_horiz (T := T) (Nat.zero_le N) (0 : T.ring 0 m)).symm
    change Quotient.lift₂ _ (lift₂_mul_wd T m) (mk 0 0) (mk N x) = mk 0 0
    rw [h0, mk_mul_mk_aux, zero_mul]
  mul_zero a := by
    obtain ⟨N, x, _, rfl, _⟩ := lift₂_mk a a
    have h0 : mk 0 (0 : T.ring 0 m) = mk N (0 : T.ring N m) := by
      simpa using (mk_horiz (T := T) (Nat.zero_le N) (0 : T.ring 0 m)).symm
    change Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N x) (mk 0 0) = mk 0 0
    rw [h0, mk_mul_mk_aux, mul_zero]
  left_distrib a b c := by
    obtain ⟨N, x, y, z, rfl, rfl, rfl⟩ := lift₃_mk a b c
    change Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N x)
        (Quotient.lift₂ _ (lift₂_add_wd T m) (mk N y) (mk N z)) =
      Quotient.lift₂ _ (lift₂_add_wd T m)
        (Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N x) (mk N y))
        (Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N x) (mk N z))
    simp only [mk_add_mk_aux, mk_mul_mk_aux, left_distrib]
  right_distrib a b c := by
    obtain ⟨N, x, y, z, rfl, rfl, rfl⟩ := lift₃_mk a b c
    change Quotient.lift₂ _ (lift₂_mul_wd T m)
        (Quotient.lift₂ _ (lift₂_add_wd T m) (mk N x) (mk N y)) (mk N z) =
      Quotient.lift₂ _ (lift₂_add_wd T m)
        (Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N x) (mk N z))
        (Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N y) (mk N z))
    simp only [mk_add_mk_aux, mk_mul_mk_aux, right_distrib]
  mul_comm a b := by
    obtain ⟨N, x, y, rfl, rfl⟩ := lift₂_mk a b
    change Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N x) (mk N y) =
      Quotient.lift₂ _ (lift₂_mul_wd T m) (mk N y) (mk N x)
    simp only [mk_mul_mk_aux, mul_comm]

private lemma mk_add_mk {p : ℕ} (T : PadicIgusaTower p) (m n : ℕ) (x y : T.ring n m) :
    mk n x + mk n y = mk n (x + y) :=
  mk_add_mk_aux T m n x y

private lemma mk_mul_mk {p : ℕ} (T : PadicIgusaTower p) (m n : ℕ) (x y : T.ring n m) :
    mk n x * mk n y = mk n (x * y) :=
  mk_mul_mk_aux T m n x y

private lemma mk_zero_eq {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    (0 : KatzModRingLevel T m) = mk 0 0 :=
  rfl

private lemma mk_one_eq {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    (1 : KatzModRingLevel T m) = mk 0 1 :=
  rfl

noncomputable instance instAlgebraBase {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    Algebra (T.base m) (KatzModRingLevel T m) :=
  RingHom.toAlgebra
    { toFun := fun b ↦ mk 0 (algebraMap (T.base m) (T.ring 0 m) b)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun b₁ b₂ ↦ by rw [map_mul, ← mk_mul_mk]
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun b₁ b₂ ↦ by rw [map_add, ← mk_add_mk] }

/-- Canonical `T.base m`-algebra homomorphism `A_{n,m} →ₐ[T.base m] V_m`. -/
noncomputable def ofLevel {p : ℕ} {T : PadicIgusaTower p} {m : ℕ} (n : ℕ) :
    T.ring n m →ₐ[T.base m] KatzModRingLevel T m where
  toFun := mk n
  map_one' := by
    change mk n (1 : T.ring n m) = mk 0 (1 : T.ring 0 m)
    rw [← map_one (T.horiz (Nat.zero_le n)), mk_horiz]
  map_mul' x y := (mk_mul_mk T m n x y).symm
  map_zero' := by
    change mk n (0 : T.ring n m) = mk 0 (0 : T.ring 0 m)
    rw [← map_zero (T.horiz (Nat.zero_le n)), mk_horiz]
  map_add' x y := (mk_add_mk T m n x y).symm
  commutes' b := by
    change mk n (algebraMap (T.base m) (T.ring n m) b) =
      mk 0 (algebraMap (T.base m) (T.ring 0 m) b)
    rw [← (T.horiz (Nat.zero_le n)).commutes b, mk_horiz]

@[scoped simp]
theorem ofLevel_horiz {p : ℕ} {T : PadicIgusaTower p} {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (x : T.ring n₁ m) :
    ofLevel n₂ (T.horiz h x) = ofLevel n₁ x :=
  mk_horiz h x

theorem ofLevel_injective {p : ℕ} {T : PadicIgusaTower p} {m : ℕ} (n : ℕ) :
    Function.Injective (ofLevel (T := T) (m := m) n) := fun _ _ h ↦
  mk_eq_iff.mp h

theorem exists_ofLevel {p : ℕ} {T : PadicIgusaTower p} {m : ℕ} (x : KatzModRingLevel T m) :
    ∃ n : ℕ, ∃ y : T.ring n m, ofLevel n y = x := by
  induction x using Quotient.inductionOn with
  | h a => exact ⟨a.1, a.2, rfl⟩

theorem algebraMap_eq_ofLevel {p : ℕ} (T : PadicIgusaTower p) (m n : ℕ) (b : T.base m) :
    algebraMap (T.base m) (KatzModRingLevel T m) b =
      ofLevel n (algebraMap (T.base m) (T.ring n m) b) :=
  (ofLevel n).commutes b |>.symm

theorem algebraMap_injective {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    Function.Injective (algebraMap (T.base m) (KatzModRingLevel T m)) := fun b₁ b₂ h ↦ by
  rw [algebraMap_eq_ofLevel T m 0 b₁, algebraMap_eq_ofLevel T m 0 b₂] at h
  exact T.algebraMap_injective 0 m (ofLevel_injective 0 h)

theorem natCast_pow_eq_zero {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    (p : KatzModRingLevel T m) ^ m = 0 := by
  have h1 : (p : KatzModRingLevel T m) ^ m =
      algebraMap (T.base m) (KatzModRingLevel T m) ((p : T.base m) ^ m) := by
    simp
  rw [h1, T.base_natCast_pow_eq_zero m, map_zero]

/-- Vertical reduction homomorphism `V_{m₂} →+* V_{m₁}` for `m₁ ≤ m₂`. -/
noncomputable def vert {p : ℕ} {T : PadicIgusaTower p} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    KatzModRingLevel T m₂ →+* KatzModRingLevel T m₁ where
  toFun := Quotient.lift (fun a ↦ ofLevel a.1 (T.vert h a.2)) fun a b ⟨N, ha, hb, heq⟩ ↦ by
    refine Quotient.sound ⟨N, ha, hb, ?_⟩
    change T.horiz ha (T.vert h a.2) = T.horiz hb (T.vert h b.2)
    rw [← T.vert_horiz ha h, ← T.vert_horiz hb h, heq]
  map_one' := by
    change ofLevel 0 (T.vert h (1 : T.ring 0 m₂)) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    obtain ⟨N, x', y', rfl, rfl⟩ := lift₂_mk x y
    rw [mk_mul_mk]
    change ofLevel N (T.vert h (x' * y')) =
      ofLevel N (T.vert h x') * ofLevel N (T.vert h y')
    rw [map_mul, map_mul]
  map_zero' := by
    change ofLevel 0 (T.vert h (0 : T.ring 0 m₂)) = 0
    rw [map_zero, map_zero]
  map_add' x y := by
    obtain ⟨N, x', y', rfl, rfl⟩ := lift₂_mk x y
    rw [mk_add_mk]
    change ofLevel N (T.vert h (x' + y')) =
      ofLevel N (T.vert h x') + ofLevel N (T.vert h y')
    rw [map_add, map_add]

@[scoped simp]
theorem vert_ofLevel {p : ℕ} {T : PadicIgusaTower p} {m₁ m₂ n : ℕ} (h : m₁ ≤ m₂)
    (x : T.ring n m₂) :
    vert h (ofLevel n x) = ofLevel n (T.vert h x) := by
  simp [vert, ofLevel]
  rfl

theorem vert_self {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) :
    vert (T := T) (le_refl m) = RingHom.id _ := by
  ext x
  obtain ⟨n, y, rfl⟩ := exists_ofLevel x
  simp [T.vert_self]

theorem vert_comp {p : ℕ} (T : PadicIgusaTower p) {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    (vert (T := T) h₁₂).comp (vert h₂₃) = vert (h₁₂.trans h₂₃) := by
  ext x
  obtain ⟨n, y, rfl⟩ := exists_ofLevel x
  simp only [RingHom.coe_comp, Function.comp_apply, vert_ofLevel, ← RingHom.comp_apply,
    T.vert_comp h₁₂ h₂₃]

theorem vert_algebraMap {p : ℕ} (T : PadicIgusaTower p) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (b : T.base m₂) :
    vert h (algebraMap (T.base m₂) (KatzModRingLevel T m₂) b) =
      algebraMap (T.base m₁) (KatzModRingLevel T m₁) (T.baseTrans h b) := by
  rw [algebraMap_eq_ofLevel T m₂ 0 b, vert_ofLevel, T.vert_algebraMap h b,
    ← algebraMap_eq_ofLevel T m₁ 0]

theorem vert_surjective {p : ℕ} {T : PadicIgusaTower p} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Function.Surjective (vert (T := T) h) := fun y ↦ by
  obtain ⟨n, y', rfl⟩ := exists_ofLevel y
  obtain ⟨x', hx'⟩ := T.vert_surjective h y'
  exact ⟨ofLevel n x', by simp [hx']⟩

theorem vert_ker {p : ℕ} {T : PadicIgusaTower p} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (x : KatzModRingLevel T m₂) :
    vert h x = 0 ↔ x ∈ Ideal.span {(p : KatzModRingLevel T m₂) ^ m₁} := by
  constructor
  · intro hx
    obtain ⟨n, x', rfl⟩ := exists_ofLevel x
    rw [vert_ofLevel, ← map_zero (ofLevel (T := T) (m := m₁) n)] at hx
    have hrx : T.vert h x' = 0 := ofLevel_injective n hx
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ((T.vert_ker h x').mp hrx)
    refine Ideal.mem_span_singleton.mpr ⟨ofLevel n q, ?_⟩
    calc
      ofLevel n x' = ofLevel n ((p : T.ring n m₂) ^ m₁ * q) := by rw [hq]
      _ = (p : KatzModRingLevel T m₂) ^ m₁ * ofLevel n q := by simp [map_mul, map_pow]
  · intro hx
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_pow, map_natCast, natCast_pow_eq_zero, zero_mul]

theorem p_flat {p : ℕ} {T : PadicIgusaTower p} {m k : ℕ} (hk : k ≤ m)
    (x : KatzModRingLevel T m) (hx : (p : KatzModRingLevel T m) ^ k * x = 0) :
    x ∈ Ideal.span {(p : KatzModRingLevel T m) ^ (m - k)} := by
  obtain ⟨n, x', rfl⟩ := exists_ofLevel x
  have hx' : ofLevel n ((p : T.ring n m) ^ k * x') = ofLevel n (0 : T.ring n m) := by
    simpa [map_mul, map_pow] using hx
  have hrx : (p : T.ring n m) ^ k * x' = 0 := ofLevel_injective n hx'
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (T.ring_p_flat hk x' hrx)
  refine Ideal.mem_span_singleton.mpr ⟨ofLevel n q, ?_⟩
  calc
    ofLevel n x' = ofLevel n ((p : T.ring n m) ^ (m - k) * q) := by rw [hq]
    _ = (p : KatzModRingLevel T m) ^ (m - k) * ofLevel n q := by simp [map_mul, map_pow]

/-- Continuous `ℤ_[p]ˣ`-diamond action on `V_m`. -/
noncomputable def padicDiamond {p : ℕ} (T : PadicIgusaTower p) [Fact p.Prime] (m : ℕ) :
    ℤ_[p]ˣ →* (KatzModRingLevel T m ≃ₐ[T.base m] KatzModRingLevel T m) where
  toFun a :=
    let toFun : KatzModRingLevel T m → KatzModRingLevel T m :=
      Quotient.lift (fun x ↦ ofLevel x.1 (T.diamond x.1 m (padicUnitsToZModPow p x.1 a) x.2))
        fun x y ⟨N, hx, hy, heq⟩ ↦ by
          refine Quotient.sound ⟨N, hx, hy, ?_⟩
          change T.horiz hx (T.diamond x.1 m (padicUnitsToZModPow p x.1 a) x.2) =
            T.horiz hy (T.diamond y.1 m (padicUnitsToZModPow p y.1 a) y.2)
          rw [← zmodPowUnitsMap_comp_padicUnitsToZModPow p hx a,
            ← zmodPowUnitsMap_comp_padicUnitsToZModPow p hy a,
            ← T.diamond_horiz hx, ← T.diamond_horiz hy, heq]
    have hmul : ∀ x y : KatzModRingLevel T m, toFun (x * y) = toFun x * toFun y := fun x y ↦ by
      obtain ⟨N, x', y', rfl, rfl⟩ := lift₂_mk x y
      rw [mk_mul_mk]
      change ofLevel N (T.diamond N m _ (x' * y')) =
        ofLevel N (T.diamond N m _ x') * ofLevel N (T.diamond N m _ y')
      rw [map_mul, map_mul]
    have hadd : ∀ x y : KatzModRingLevel T m, toFun (x + y) = toFun x + toFun y := fun x y ↦ by
      obtain ⟨N, x', y', rfl, rfl⟩ := lift₂_mk x y
      rw [mk_add_mk]
      change ofLevel N (T.diamond N m _ (x' + y')) =
        ofLevel N (T.diamond N m _ x') + ofLevel N (T.diamond N m _ y')
      rw [map_add, map_add]
    have hcomm : ∀ b : T.base m, toFun (algebraMap (T.base m) (KatzModRingLevel T m) b) =
        algebraMap (T.base m) (KatzModRingLevel T m) b := fun b ↦ by
      rw [algebraMap_eq_ofLevel T m 0 b]
      change ofLevel 0 (T.diamond 0 m _ (algebraMap (T.base m) (T.ring 0 m) b)) =
        ofLevel 0 (algebraMap (T.base m) (T.ring 0 m) b)
      rw [AlgEquiv.commutes]
    let invFun : KatzModRingLevel T m → KatzModRingLevel T m :=
      Quotient.lift (fun x ↦ ofLevel x.1 (T.diamond x.1 m (padicUnitsToZModPow p x.1 a⁻¹) x.2))
        fun x y ⟨N, hx, hy, heq⟩ ↦ by
          refine Quotient.sound ⟨N, hx, hy, ?_⟩
          change T.horiz hx (T.diamond x.1 m (padicUnitsToZModPow p x.1 a⁻¹) x.2) =
            T.horiz hy (T.diamond y.1 m (padicUnitsToZModPow p y.1 a⁻¹) y.2)
          rw [← zmodPowUnitsMap_comp_padicUnitsToZModPow p hx a⁻¹,
            ← zmodPowUnitsMap_comp_padicUnitsToZModPow p hy a⁻¹,
            ← T.diamond_horiz hx, ← T.diamond_horiz hy, heq]
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        obtain ⟨n, x', rfl⟩ := exists_ofLevel x
        change ofLevel n (T.diamond n m (padicUnitsToZModPow p n a⁻¹)
          (T.diamond n m (padicUnitsToZModPow p n a) x')) = ofLevel n x'
        simp only [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, MonoidHom.map_one,
          AlgEquiv.one_apply]
      right_inv := fun x ↦ by
        obtain ⟨n, x', rfl⟩ := exists_ofLevel x
        change ofLevel n (T.diamond n m (padicUnitsToZModPow p n a)
          (T.diamond n m (padicUnitsToZModPow p n a⁻¹) x')) = ofLevel n x'
        simp only [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, MonoidHom.map_one,
          AlgEquiv.one_apply]
      map_mul' := hmul
      map_add' := hadd
      commutes' := hcomm }
  map_one' := by
    ext x
    obtain ⟨n, x', rfl⟩ := exists_ofLevel x
    change ofLevel n (T.diamond n m (padicUnitsToZModPow p n 1) x') = ofLevel n x'
    simp only [MonoidHom.map_one, AlgEquiv.one_apply]
  map_mul' a b := by
    ext x
    obtain ⟨n, x', rfl⟩ := exists_ofLevel x
    change ofLevel n (T.diamond n m (padicUnitsToZModPow p n (a * b)) x') =
      ofLevel n (T.diamond n m (padicUnitsToZModPow p n a)
        (T.diamond n m (padicUnitsToZModPow p n b) x'))
    rw [map_mul, map_mul, AlgEquiv.mul_apply]

@[scoped simp]
theorem padicDiamond_ofLevel {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime] {m n : ℕ}
    (a : ℤ_[p]ˣ) (x : T.ring n m) :
    padicDiamond T m a (ofLevel n x) = ofLevel n (T.diamond n m (padicUnitsToZModPow p n a) x) := by
  simp [padicDiamond, ofLevel]
  rfl

theorem padicDiamond_vert {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime] {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) (a : ℤ_[p]ˣ) (x : KatzModRingLevel T m₂) :
    vert h (padicDiamond T m₂ a x) = padicDiamond T m₁ a (vert h x) := by
  obtain ⟨n, x', rfl⟩ := exists_ofLevel x
  simp [T.diamond_vert h]

theorem padicDiamond_open_stabilizer {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime] {m : ℕ}
    (x : KatzModRingLevel T m) :
    ∃ n : ℕ, ∀ a : ℤ_[p]ˣ, padicUnitsToZModPow p n a = 1 → padicDiamond T m a x = x := by
  obtain ⟨n, x', rfl⟩ := exists_ofLevel x
  refine ⟨n, fun a ha ↦ ?_⟩
  rw [padicDiamond_ofLevel, ha, map_one, AlgEquiv.one_apply]

theorem padicDiamond_invariant_iff {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime] {m : ℕ}
    (x : KatzModRingLevel T m) :
    (∀ a : ℤ_[p]ˣ, padicDiamond T m a x = x) ↔
      ∃ b : T.base m, algebraMap (T.base m) (KatzModRingLevel T m) b = x := by
  constructor
  · intro hinv
    obtain ⟨n, x', rfl⟩ := exists_ofLevel x
    have hx' : ∀ u : (ZMod (p ^ n))ˣ, T.diamond n m u x' = x' := fun u ↦ by
      obtain ⟨a, ha⟩ := padicUnitsToZModPow_surjective p n u
      have h1 := hinv a
      rw [padicDiamond_ofLevel, ha] at h1
      exact ofLevel_injective n h1
    obtain ⟨b, hb⟩ := (T.diamond_invariant_iff x').mp hx'
    exact ⟨b, by rw [algebraMap_eq_ofLevel T m n b, hb]⟩
  · rintro ⟨b, rfl⟩ a
    exact AlgEquiv.commutes _ b

end KatzModRingLevel

end KatzModRingLevel

/-! ### 2. `p`-Adic Base Ring `W = \varprojlim_m S_m` and `ℤ_[p]`-Structure -/

section KatzBaseRing

/-- Ring homomorphism `ZMod n →+* A` for any ring `A` annihilated by `n`. -/
def zmodPowToRingHom {A : Type*} [Ring A] (n : ℕ) (hn : (n : A) = 0) :
    ZMod n →+* A where
  toFun := ZMod.lift n ⟨(Int.castRingHom A).toAddMonoidHom, by simpa using hn⟩
  map_one' := by
    rw [← Int.cast_one]
    change ZMod.lift n ⟨(Int.castRingHom A).toAddMonoidHom, _⟩ (1 : ℤ) = 1
    rw [ZMod.lift_coe]
    simp
  map_mul' x y := by
    obtain ⟨a, rfl⟩ : ∃ a : ℤ, (a : ZMod n) = x := by
      cases n with
      | zero => exact ⟨x, rfl⟩
      | succ k => exact ⟨(x.val : ℤ), by simp⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℤ, (b : ZMod n) = y := by
      cases n with
      | zero => exact ⟨y, rfl⟩
      | succ k => exact ⟨(y.val : ℤ), by simp⟩
    rw [← Int.cast_mul]
    change ZMod.lift n _ ((a * b : ℤ) : ZMod n) =
      ZMod.lift n _ (a : ZMod n) * ZMod.lift n _ (b : ZMod n)
    rw [ZMod.lift_coe, ZMod.lift_coe, ZMod.lift_coe]
    simp
  map_zero' := map_zero _
  map_add' := map_add _

@[scoped simp]
theorem zmodPowToRingHom_intCast {A : Type*} [Ring A] (n : ℕ) (hn : (n : A) = 0)
    (k : ℤ) : zmodPowToRingHom n hn (k : ZMod n) = (k : A) := by
  simp [zmodPowToRingHom]

/-- Projective limit base ring `W = \varprojlim_m T.base m` of a `PadicIgusaTower p`. -/
@[ext]
structure KatzBaseRing {p : ℕ} (T : PadicIgusaTower p) where
  /-- Component in `T.base m` at truncation `p^m`. -/
  val : ∀ m : ℕ, T.base m
  /-- Compatibility under `T.baseTrans` for `m₁ ≤ m₂`. -/
  compat : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂), T.baseTrans h (val m₂) = val m₁

namespace KatzBaseRing

instance instCommRing {p : ℕ} (T : PadicIgusaTower p) : CommRing (KatzBaseRing T) where
  add a b := ⟨fun m ↦ a.val m + b.val m, fun h ↦ by rw [map_add, a.compat h, b.compat h]⟩
  zero := ⟨fun _ ↦ 0, fun _ ↦ by rw [map_zero]⟩
  neg a := ⟨fun m ↦ -a.val m, fun h ↦ by rw [map_neg, a.compat h]⟩
  sub a b := ⟨fun m ↦ a.val m - b.val m, fun h ↦ by rw [map_sub, a.compat h, b.compat h]⟩
  mul a b := ⟨fun m ↦ a.val m * b.val m, fun h ↦ by rw [map_mul, a.compat h, b.compat h]⟩
  one := ⟨fun _ ↦ 1, fun _ ↦ by rw [map_one]⟩
  nsmul k a := ⟨fun m ↦ k • a.val m, fun h ↦ by rw [map_nsmul, a.compat h]⟩
  zsmul k a := ⟨fun m ↦ k • a.val m, fun h ↦ by rw [map_zsmul, a.compat h]⟩
  add_assoc _ _ _ := by ext m; exact add_assoc _ _ _
  zero_add _ := by ext m; exact zero_add _
  add_zero _ := by ext m; exact add_zero _
  nsmul_zero _ := by ext m; exact zero_nsmul _
  nsmul_succ _ _ := by ext m; exact succ_nsmul _ _
  zsmul_zero' _ := by ext m; exact zero_zsmul _
  zsmul_succ' n a := by
    ext m
    change ((n.succ : ℕ) : ℤ) • a.val m = (n : ℤ) • a.val m + a.val m
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    ext m
    change Int.negSucc n • a.val m = -(((n.succ : ℕ) : ℤ) • a.val m)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  sub_eq_add_neg _ _ := by ext m; exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext m; exact neg_add_cancel _
  add_comm _ _ := by ext m; exact add_comm _ _
  mul_assoc _ _ _ := by ext m; exact mul_assoc _ _ _
  one_mul _ := by ext m; exact one_mul _
  mul_one _ := by ext m; exact mul_one _
  zero_mul _ := by ext m; exact zero_mul _
  mul_zero _ := by ext m; exact mul_zero _
  left_distrib _ _ _ := by ext m; exact left_distrib _ _ _
  right_distrib _ _ _ := by ext m; exact right_distrib _ _ _
  mul_comm _ _ := by ext m; exact mul_comm _ _

@[scoped simp]
theorem val_zero {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) : (0 : KatzBaseRing T).val m = 0 :=
  rfl

@[scoped simp]
theorem val_one {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) : (1 : KatzBaseRing T).val m = 1 :=
  rfl

@[scoped simp]
theorem val_add {p : ℕ} {T : PadicIgusaTower p} (a b : KatzBaseRing T) (m : ℕ) :
    (a + b).val m = a.val m + b.val m :=
  rfl

@[scoped simp]
theorem val_neg {p : ℕ} {T : PadicIgusaTower p} (a : KatzBaseRing T) (m : ℕ) :
    (-a).val m = -a.val m :=
  rfl

@[scoped simp]
theorem val_sub {p : ℕ} {T : PadicIgusaTower p} (a b : KatzBaseRing T) (m : ℕ) :
    (a - b).val m = a.val m - b.val m :=
  rfl

@[scoped simp]
theorem val_mul {p : ℕ} {T : PadicIgusaTower p} (a b : KatzBaseRing T) (m : ℕ) :
    (a * b).val m = a.val m * b.val m :=
  rfl

/-- Canonical projection `W →+* T.base m`. -/
def proj {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) : KatzBaseRing T →+* T.base m where
  toFun a := a.val m
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[scoped simp]
theorem proj_apply {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) (a : KatzBaseRing T) :
    proj m a = a.val m := by
  simp [proj]

@[scoped simp]
theorem baseTrans_proj {p : ℕ} {T : PadicIgusaTower p} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (a : KatzBaseRing T) :
    T.baseTrans h (proj m₂ a) = proj m₁ a := by
  simp [a.compat h]

private noncomputable def liftSeq {p : ℕ} (T : PadicIgusaTower p) (m₀ : ℕ) (x₀ : T.base m₀) :
    ∀ d : ℕ, T.base (m₀ + d)
  | 0 => x₀
  | d + 1 => Classical.choose (T.baseTrans_surjective (Nat.le_succ (m₀ + d)) (liftSeq T m₀ x₀ d))

private lemma liftSeq_compat {p : ℕ} (T : PadicIgusaTower p) (m₀ : ℕ) (x₀ : T.base m₀) :
    ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂),
      T.baseTrans (Nat.add_le_add_left h m₀) (liftSeq T m₀ x₀ d₂) = liftSeq T m₀ x₀ d₁ := by
  intro d₁ d₂ h
  induction d₂ with
  | zero =>
    have hd : d₁ = 0 := Nat.eq_zero_of_le_zero h
    subst hd
    simp [T.baseTrans_self]
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp [T.baseTrans_self]
    · have hle : d₁ ≤ d := Nat.lt_succ_iff.mp hlt
      have hstep : T.baseTrans (Nat.le_succ (m₀ + d)) (liftSeq T m₀ x₀ (d + 1)) =
          liftSeq T m₀ x₀ d :=
        Classical.choose_spec
          (T.baseTrans_surjective (Nat.le_succ (m₀ + d)) (liftSeq T m₀ x₀ d))
      have hcomp := congrArg (· (liftSeq T m₀ x₀ (d + 1)))
        (T.baseTrans_comp (Nat.add_le_add_left hle m₀) (Nat.le_succ (m₀ + d)))
      rw [RingHom.comp_apply, hstep, ih hle] at hcomp
      exact hcomp.symm

theorem proj_surjective {p : ℕ} (T : PadicIgusaTower p) (m₀ : ℕ) :
    Function.Surjective (proj (T := T) m₀) := fun x₀ ↦ by
  classical
  let f : ∀ m : ℕ, T.base m := fun m ↦
    if h : m ≤ m₀ then T.baseTrans h x₀
    else T.baseTrans (by omega : m ≤ m₀ + (m - m₀)) (liftSeq T m₀ x₀ (m - m₀))
  refine ⟨⟨f, fun {m₁ m₂} h ↦ ?_⟩, ?_⟩
  · dsimp only [f]
    by_cases hm₂ : m₂ ≤ m₀
    · have hm₁ : m₁ ≤ m₀ := h.trans hm₂
      simp only [hm₂, hm₁, ↓reduceDIte]
      have hc := congrArg (· x₀) (T.baseTrans_comp h hm₂)
      simpa using hc
    · simp only [hm₂, ↓reduceDIte]
      by_cases hm₁ : m₁ ≤ m₀
      · simp only [hm₁, ↓reduceDIte]
        have hcomp1 := congrArg (· (liftSeq T m₀ x₀ (m₂ - m₀)))
          (T.baseTrans_comp h (by omega : m₂ ≤ m₀ + (m₂ - m₀)))
        have hcomp2 := congrArg (· (liftSeq T m₀ x₀ (m₂ - m₀)))
          (T.baseTrans_comp hm₁ (by omega : m₀ ≤ m₀ + (m₂ - m₀)))
        have hlift0 : T.baseTrans (Nat.add_le_add_left (Nat.zero_le (m₂ - m₀)) m₀)
            (liftSeq T m₀ x₀ (m₂ - m₀)) = x₀ :=
          liftSeq_compat T m₀ x₀ (Nat.zero_le (m₂ - m₀))
        rw [RingHom.comp_apply] at hcomp2
        have hres : T.baseTrans (hm₁.trans (by omega : m₀ ≤ m₀ + (m₂ - m₀)))
            (liftSeq T m₀ x₀ (m₂ - m₀)) = T.baseTrans hm₁ x₀ := by
          rw [← hcomp2]
          exact congrArg (T.baseTrans hm₁) hlift0
        exact hcomp1.trans hres
      · simp only [hm₁, ↓reduceDIte]
        have hd : m₁ - m₀ ≤ m₂ - m₀ := Nat.sub_le_sub_right h m₀
        have hcomp1 := congrArg (· (liftSeq T m₀ x₀ (m₂ - m₀)))
          (T.baseTrans_comp h (by omega : m₂ ≤ m₀ + (m₂ - m₀)))
        have hcomp2 := congrArg (· (liftSeq T m₀ x₀ (m₂ - m₀)))
          (T.baseTrans_comp (by omega : m₁ ≤ m₀ + (m₁ - m₀))
            (Nat.add_le_add_left hd m₀))
        rw [RingHom.comp_apply, liftSeq_compat T m₀ x₀ hd] at hcomp2
        exact hcomp1.trans hcomp2.symm
  · dsimp [proj, f]
    simp [T.baseTrans_self]

theorem proj_ker {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) (a : KatzBaseRing T) :
    proj m a = 0 ↔ a ∈ Ideal.span {(p : KatzBaseRing T) ^ m} := by
  constructor
  · intro ha
    have hdiv : ∀ k : ℕ, ∃ h : T.base (k + m),
        a.val (k + m) = (p : T.base (k + m)) ^ m * h := fun k ↦ by
      have h0 : T.baseTrans (Nat.le_add_left m k) (a.val (k + m)) = 0 := by
        rw [a.compat (Nat.le_add_left m k), ← proj_apply, ha]
      exact Ideal.mem_span_singleton.mp ((T.baseTrans_ker (Nat.le_add_left m k) _).mp h0)
    choose h hh using hdiv
    let gVal : ∀ k : ℕ, T.base k := fun k ↦ T.baseTrans (Nat.le_add_right k m) (h k)
    have hg_compat : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂), T.baseTrans hk (gVal k₂) = gVal k₁ := by
      intro k₁ k₂ hk
      have hk_add : k₁ + m ≤ k₂ + m := Nat.add_le_add_right hk m
      have h_mul : (p : T.base (k₁ + m)) ^ m * (h k₁ - T.baseTrans hk_add (h k₂)) = 0 := by
        rw [mul_sub, ← hh k₁]
        have hcomp := a.compat hk_add
        rw [hh k₂, map_mul, map_pow, map_natCast] at hcomp
        rw [← hcomp, sub_self]
      have hmem := T.base_p_flat (Nat.le_add_left m k₁) _ h_mul
      rw [Nat.add_sub_cancel] at hmem
      have hzero : T.baseTrans (Nat.le_add_right k₁ m) (h k₁ - T.baseTrans hk_add (h k₂)) = 0 :=
        (T.baseTrans_ker (Nat.le_add_right k₁ m) _).mpr hmem
      rw [map_sub] at hzero
      have hcomp1 := congrArg (· (h k₂)) (T.baseTrans_comp (Nat.le_add_right k₁ m) hk_add)
      have hcomp2 := congrArg (· (h k₂)) (T.baseTrans_comp hk (Nat.le_add_right k₂ m))
      have htrans : T.baseTrans (Nat.le_add_right k₁ m) (T.baseTrans hk_add (h k₂)) =
          T.baseTrans hk (gVal k₂) :=
        hcomp1.trans hcomp2.symm
      rw [htrans] at hzero
      exact (sub_eq_zero.mp hzero).symm
    refine Ideal.mem_span_singleton.mpr ⟨⟨gVal, hg_compat⟩, ?_⟩
    ext k
    change a.val k = ((p : KatzBaseRing T) ^ m * ⟨gVal, hg_compat⟩).val k
    rw [val_mul]
    have hp_val : ((p : KatzBaseRing T) ^ m).val k = (p : T.base k) ^ m := by
      rw [← proj_apply, map_pow, map_natCast]
    rw [hp_val]
    have hcomp := a.compat (Nat.le_add_right k m)
    rw [hh k, map_mul, map_pow, map_natCast] at hcomp
    exact hcomp.symm
  · intro ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_pow, map_natCast, T.base_natCast_pow_eq_zero m, zero_mul]

theorem p_torsionFree {p : ℕ} {T : PadicIgusaTower p} (a : KatzBaseRing T)
    (ha : (p : KatzBaseRing T) * a = 0) : a = 0 := by
  ext m
  have h1 : (p : T.base (m + 1)) ^ 1 * a.val (m + 1) = 0 := by
    have := congrArg (proj (m + 1)) ha
    rw [map_mul, map_natCast, map_zero, proj_apply] at this
    simpa [pow_one] using this
  have hmem := T.base_p_flat (Nat.le_add_left 1 m) (a.val (m + 1)) h1
  rw [Nat.add_sub_cancel] at hmem
  have hz := (T.baseTrans_ker (Nat.le_succ m) (a.val (m + 1))).mpr hmem
  rw [a.compat (Nat.le_succ m)] at hz
  rw [hz, val_zero]

/-- Canonical `ℤ_[p] →+* KatzBaseRing T` ring homomorphism. -/
noncomputable def padicHom {p : ℕ} (T : PadicIgusaTower p) [Fact p.Prime] :
    ℤ_[p] →+* KatzBaseRing T where
  toFun c :=
    { val := fun m ↦ zmodPowToRingHom (p ^ m) (by simpa using T.base_natCast_pow_eq_zero m)
        (PadicInt.toZModPow m c)
      compat := fun {m₁ m₂} h ↦ by
        rw [← PadicInt.zmod_cast_comp_toZModPow m₁ m₂ h, RingHom.comp_apply]
        have : NeZero (p ^ m₂) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
        let k : ℤ := ((PadicInt.toZModPow m₂ c).val : ℤ)
        have hk : (k : ZMod (p ^ m₂)) = PadicInt.toZModPow m₂ c := by simp [k]
        rw [← hk]
        change T.baseTrans h (zmodPowToRingHom (p ^ m₂) _ (k : ZMod (p ^ m₂))) =
          zmodPowToRingHom (p ^ m₁) _ (ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m₁))
            (k : ZMod (p ^ m₂)))
        rw [zmodPowToRingHom_intCast, map_intCast, map_intCast, zmodPowToRingHom_intCast] }
  map_one' := by ext m; simp
  map_mul' _ _ := by ext m; simp
  map_zero' := by ext m; simp
  map_add' _ _ := by ext m; simp

noncomputable instance instAlgebraPadic {p : ℕ} (T : PadicIgusaTower p) [Fact p.Prime] :
    Algebra ℤ_[p] (KatzBaseRing T) :=
  (padicHom T).toAlgebra

@[scoped simp]
theorem proj_padicHom {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime] (m : ℕ) (c : ℤ_[p]) :
    proj m (padicHom T c) =
      zmodPowToRingHom (p ^ m) (by simpa using T.base_natCast_pow_eq_zero m)
        (PadicInt.toZModPow m c) := by
  simp [padicHom, proj]

end KatzBaseRing

end KatzBaseRing

/-! ### 3. Generalized `p`-Adic Modular Ring `V = \varprojlim_m V_m`, Completeness, and Descent -/

section KatzModularRing

/-- Katz's ring `V = \varprojlim_m V_m` of generalized `p`-adic modular functions over an
ordinary Igusa tower `T`. -/
@[ext]
structure KatzModularRing {p : ℕ} (T : PadicIgusaTower p) where
  /-- Component in `V_m` at truncation `p^m`. -/
  val : ∀ m : ℕ, KatzModRingLevel T m
  /-- Compatibility under `KatzModRingLevel.vert` for `m₁ ≤ m₂`. -/
  compat : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂), KatzModRingLevel.vert h (val m₂) = val m₁

namespace KatzModularRing

noncomputable instance instCommRing {p : ℕ} (T : PadicIgusaTower p) :
    CommRing (KatzModularRing T) where
  add a b := ⟨fun m ↦ a.val m + b.val m, fun h ↦ by rw [map_add, a.compat h, b.compat h]⟩
  zero := ⟨fun _ ↦ 0, fun _ ↦ by rw [map_zero]⟩
  neg a := ⟨fun m ↦ -a.val m, fun h ↦ by rw [map_neg, a.compat h]⟩
  sub a b := ⟨fun m ↦ a.val m - b.val m, fun h ↦ by rw [map_sub, a.compat h, b.compat h]⟩
  mul a b := ⟨fun m ↦ a.val m * b.val m, fun h ↦ by rw [map_mul, a.compat h, b.compat h]⟩
  one := ⟨fun _ ↦ 1, fun _ ↦ by rw [map_one]⟩
  nsmul k a := ⟨fun m ↦ k • a.val m, fun h ↦ by rw [map_nsmul, a.compat h]⟩
  zsmul k a := ⟨fun m ↦ k • a.val m, fun h ↦ by rw [map_zsmul, a.compat h]⟩
  add_assoc _ _ _ := by ext m; exact add_assoc _ _ _
  zero_add _ := by ext m; exact zero_add _
  add_zero _ := by ext m; exact add_zero _
  nsmul_zero _ := by ext m; exact zero_nsmul _
  nsmul_succ _ _ := by ext m; exact succ_nsmul _ _
  zsmul_zero' _ := by ext m; exact zero_zsmul _
  zsmul_succ' n a := by
    ext m
    change ((n.succ : ℕ) : ℤ) • a.val m = (n : ℤ) • a.val m + a.val m
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    ext m
    change Int.negSucc n • a.val m = -(((n.succ : ℕ) : ℤ) • a.val m)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  sub_eq_add_neg _ _ := by ext m; exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext m; exact neg_add_cancel _
  add_comm _ _ := by ext m; exact add_comm _ _
  mul_assoc _ _ _ := by ext m; exact mul_assoc _ _ _
  one_mul _ := by ext m; exact one_mul _
  mul_one _ := by ext m; exact mul_one _
  zero_mul _ := by ext m; exact zero_mul _
  mul_zero _ := by ext m; exact mul_zero _
  left_distrib _ _ _ := by ext m; exact left_distrib _ _ _
  right_distrib _ _ _ := by ext m; exact right_distrib _ _ _
  mul_comm _ _ := by ext m; exact mul_comm _ _

@[scoped simp]
theorem val_zero {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) : (0 : KatzModularRing T).val m = 0 :=
  rfl

@[scoped simp]
theorem val_one {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) : (1 : KatzModularRing T).val m = 1 :=
  rfl

@[scoped simp]
theorem val_add {p : ℕ} {T : PadicIgusaTower p} (a b : KatzModularRing T) (m : ℕ) :
    (a + b).val m = a.val m + b.val m :=
  rfl

@[scoped simp]
theorem val_neg {p : ℕ} {T : PadicIgusaTower p} (a : KatzModularRing T) (m : ℕ) :
    (-a).val m = -a.val m :=
  rfl

@[scoped simp]
theorem val_sub {p : ℕ} {T : PadicIgusaTower p} (a b : KatzModularRing T) (m : ℕ) :
    (a - b).val m = a.val m - b.val m :=
  rfl

@[scoped simp]
theorem val_mul {p : ℕ} {T : PadicIgusaTower p} (a b : KatzModularRing T) (m : ℕ) :
    (a * b).val m = a.val m * b.val m :=
  rfl

/-- Canonical structure homomorphism `W →+* V`. -/
noncomputable def baseHom {p : ℕ} (T : PadicIgusaTower p) :
    KatzBaseRing T →+* KatzModularRing T where
  toFun b :=
    { val := fun m ↦ algebraMap (T.base m) (KatzModRingLevel T m) (b.val m)
      compat := fun h ↦ by
        rw [KatzModRingLevel.vert_algebraMap, b.compat h] }
  map_one' := by ext m; simp [KatzBaseRing.val_one]
  map_mul' _ _ := by ext m; simp [KatzBaseRing.val_mul]
  map_zero' := by ext m; simp [KatzBaseRing.val_zero]
  map_add' _ _ := by ext m; simp [KatzBaseRing.val_add]

noncomputable instance instAlgebraBase {p : ℕ} (T : PadicIgusaTower p) :
    Algebra (KatzBaseRing T) (KatzModularRing T) :=
  (baseHom T).toAlgebra

noncomputable instance instAlgebraPadic {p : ℕ} (T : PadicIgusaTower p) [Fact p.Prime] :
    Algebra ℤ_[p] (KatzModularRing T) :=
  ((baseHom T).comp (KatzBaseRing.padicHom T)).toAlgebra

instance instIsScalarTowerPadicBase {p : ℕ} (T : PadicIgusaTower p) [Fact p.Prime] :
    IsScalarTower ℤ_[p] (KatzBaseRing T) (KatzModularRing T) :=
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

/-- Canonical projection `V →+* V_m`. -/
noncomputable def proj {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) :
    KatzModularRing T →+* KatzModRingLevel T m where
  toFun f := f.val m
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[scoped simp]
theorem proj_apply {p : ℕ} {T : PadicIgusaTower p} (m : ℕ) (f : KatzModularRing T) :
    proj m f = f.val m := by
  simp [proj]

@[scoped simp]
theorem vert_proj {p : ℕ} {T : PadicIgusaTower p} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (f : KatzModularRing T) :
    KatzModRingLevel.vert h (proj m₂ f) = proj m₁ f := by
  simp [f.compat h]

theorem proj_algebraMap {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) (b : KatzBaseRing T) :
    proj m (algebraMap (KatzBaseRing T) (KatzModularRing T) b) =
      algebraMap (T.base m) (KatzModRingLevel T m) (KatzBaseRing.proj m b) := by
  change (baseHom T b).val m =
    algebraMap (T.base m) (KatzModRingLevel T m) (KatzBaseRing.proj m b)
  simp [baseHom, KatzBaseRing.proj]

private noncomputable def liftSeq {p : ℕ} (T : PadicIgusaTower p) (m₀ : ℕ)
    (x₀ : KatzModRingLevel T m₀) : ∀ d : ℕ, KatzModRingLevel T (m₀ + d)
  | 0 => x₀
  | d + 1 =>
    Classical.choose
      (KatzModRingLevel.vert_surjective (Nat.le_succ (m₀ + d)) (liftSeq T m₀ x₀ d))

private lemma liftSeq_compat {p : ℕ} (T : PadicIgusaTower p) (m₀ : ℕ)
    (x₀ : KatzModRingLevel T m₀) :
    ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂),
      KatzModRingLevel.vert (Nat.add_le_add_left h m₀) (liftSeq T m₀ x₀ d₂) =
        liftSeq T m₀ x₀ d₁ := by
  intro d₁ d₂ h
  induction d₂ with
  | zero =>
    have hd : d₁ = 0 := Nat.eq_zero_of_le_zero h
    subst hd
    simp [KatzModRingLevel.vert_self]
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp [KatzModRingLevel.vert_self]
    · have hle : d₁ ≤ d := Nat.lt_succ_iff.mp hlt
      have hstep :
          KatzModRingLevel.vert (Nat.le_succ (m₀ + d)) (liftSeq T m₀ x₀ (d + 1)) =
            liftSeq T m₀ x₀ d :=
        Classical.choose_spec
          (KatzModRingLevel.vert_surjective (Nat.le_succ (m₀ + d)) (liftSeq T m₀ x₀ d))
      have hcomp := congrArg (· (liftSeq T m₀ x₀ (d + 1)))
        (KatzModRingLevel.vert_comp T (Nat.add_le_add_left hle m₀) (Nat.le_succ (m₀ + d)))
      rw [RingHom.comp_apply, hstep, ih hle] at hcomp
      exact hcomp.symm

theorem proj_surjective {p : ℕ} (T : PadicIgusaTower p) (m₀ : ℕ) :
    Function.Surjective (proj (T := T) m₀) := fun x₀ ↦ by
  classical
  let f : ∀ m : ℕ, KatzModRingLevel T m := fun m ↦
    if h : m ≤ m₀ then KatzModRingLevel.vert h x₀
    else KatzModRingLevel.vert (by omega : m ≤ m₀ + (m - m₀)) (liftSeq T m₀ x₀ (m - m₀))
  refine ⟨⟨f, fun {m₁ m₂} h ↦ ?_⟩, ?_⟩
  · dsimp only [f]
    by_cases hm₂ : m₂ ≤ m₀
    · have hm₁ : m₁ ≤ m₀ := h.trans hm₂
      simp only [hm₂, hm₁, ↓reduceDIte]
      have hc := congrArg (· x₀) (KatzModRingLevel.vert_comp T h hm₂)
      simpa using hc
    · simp only [hm₂, ↓reduceDIte]
      by_cases hm₁ : m₁ ≤ m₀
      · simp only [hm₁, ↓reduceDIte]
        have hcomp1 := congrArg (· (liftSeq T m₀ x₀ (m₂ - m₀)))
          (KatzModRingLevel.vert_comp T h (by omega : m₂ ≤ m₀ + (m₂ - m₀)))
        have hcomp2 := congrArg (· (liftSeq T m₀ x₀ (m₂ - m₀)))
          (KatzModRingLevel.vert_comp T hm₁ (by omega : m₀ ≤ m₀ + (m₂ - m₀)))
        have hlift0 : KatzModRingLevel.vert (Nat.add_le_add_left (Nat.zero_le (m₂ - m₀)) m₀)
            (liftSeq T m₀ x₀ (m₂ - m₀)) = x₀ :=
          liftSeq_compat T m₀ x₀ (Nat.zero_le (m₂ - m₀))
        rw [RingHom.comp_apply] at hcomp2
        have hres : KatzModRingLevel.vert (hm₁.trans (by omega : m₀ ≤ m₀ + (m₂ - m₀)))
            (liftSeq T m₀ x₀ (m₂ - m₀)) = KatzModRingLevel.vert hm₁ x₀ := by
          rw [← hcomp2]
          exact congrArg (KatzModRingLevel.vert hm₁) hlift0
        exact hcomp1.trans hres
      · simp only [hm₁, ↓reduceDIte]
        have hd : m₁ - m₀ ≤ m₂ - m₀ := Nat.sub_le_sub_right h m₀
        have hcomp1 := congrArg (· (liftSeq T m₀ x₀ (m₂ - m₀)))
          (KatzModRingLevel.vert_comp T h (by omega : m₂ ≤ m₀ + (m₂ - m₀)))
        have hcomp2 := congrArg (· (liftSeq T m₀ x₀ (m₂ - m₀)))
          (KatzModRingLevel.vert_comp T (by omega : m₁ ≤ m₀ + (m₁ - m₀))
            (Nat.add_le_add_left hd m₀))
        rw [RingHom.comp_apply, liftSeq_compat T m₀ x₀ hd] at hcomp2
        exact hcomp1.trans hcomp2.symm
  · dsimp [proj, f]
    simp [KatzModRingLevel.vert_self]

/-- Kernel of the canonical projection `V →+* V_m` equals `p^m V`. -/
theorem proj_ker {p : ℕ} (T : PadicIgusaTower p) (m : ℕ) (f : KatzModularRing T) :
    proj m f = 0 ↔ f ∈ Ideal.span {(p : KatzModularRing T) ^ m} := by
  constructor
  · intro hf
    have hdiv : ∀ k : ℕ, ∃ h : KatzModRingLevel T (k + m),
        f.val (k + m) = (p : KatzModRingLevel T (k + m)) ^ m * h := fun k ↦ by
      have h0 : KatzModRingLevel.vert (Nat.le_add_left m k) (f.val (k + m)) = 0 := by
        rw [f.compat (Nat.le_add_left m k), ← proj_apply, hf]
      exact Ideal.mem_span_singleton.mp
        ((KatzModRingLevel.vert_ker (Nat.le_add_left m k) _).mp h0)
    choose h hh using hdiv
    let gVal : ∀ k : ℕ, KatzModRingLevel T k :=
      fun k ↦ KatzModRingLevel.vert (Nat.le_add_right k m) (h k)
    have hg_compat : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂),
        KatzModRingLevel.vert hk (gVal k₂) = gVal k₁ := by
      intro k₁ k₂ hk
      have hk_add : k₁ + m ≤ k₂ + m := Nat.add_le_add_right hk m
      have h_mul : (p : KatzModRingLevel T (k₁ + m)) ^ m *
          (h k₁ - KatzModRingLevel.vert hk_add (h k₂)) = 0 := by
        rw [mul_sub, ← hh k₁]
        have hcomp := f.compat hk_add
        rw [hh k₂, map_mul, map_pow, map_natCast] at hcomp
        rw [← hcomp, sub_self]
      have hmem := KatzModRingLevel.p_flat (Nat.le_add_left m k₁) _ h_mul
      rw [Nat.add_sub_cancel] at hmem
      have hzero : KatzModRingLevel.vert (Nat.le_add_right k₁ m)
          (h k₁ - KatzModRingLevel.vert hk_add (h k₂)) = 0 :=
        (KatzModRingLevel.vert_ker (Nat.le_add_right k₁ m) _).mpr hmem
      rw [map_sub] at hzero
      have hcomp1 := congrArg (· (h k₂))
        (KatzModRingLevel.vert_comp T (Nat.le_add_right k₁ m) hk_add)
      have hcomp2 := congrArg (· (h k₂))
        (KatzModRingLevel.vert_comp T hk (Nat.le_add_right k₂ m))
      have htrans : KatzModRingLevel.vert (Nat.le_add_right k₁ m)
          (KatzModRingLevel.vert hk_add (h k₂)) = KatzModRingLevel.vert hk (gVal k₂) :=
        hcomp1.trans hcomp2.symm
      rw [htrans] at hzero
      exact (sub_eq_zero.mp hzero).symm
    refine Ideal.mem_span_singleton.mpr ⟨⟨gVal, hg_compat⟩, ?_⟩
    ext k
    change f.val k = ((p : KatzModularRing T) ^ m * ⟨gVal, hg_compat⟩).val k
    rw [val_mul]
    have hp_val : ((p : KatzModularRing T) ^ m).val k = (p : KatzModRingLevel T k) ^ m := by
      rw [← proj_apply, map_pow, map_natCast]
    rw [hp_val]
    have hcomp := f.compat (Nat.le_add_right k m)
    rw [hh k, map_mul, map_pow, map_natCast] at hcomp
    exact hcomp.symm
  · intro hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, map_pow, map_natCast, KatzModRingLevel.natCast_pow_eq_zero T m, zero_mul]

/-- `V` is `p`-torsion-free. -/
theorem p_torsionFree {p : ℕ} {T : PadicIgusaTower p} (f : KatzModularRing T)
    (hf : (p : KatzModularRing T) * f = 0) : f = 0 := by
  ext m
  have h1 : (p : KatzModRingLevel T (m + 1)) ^ 1 * f.val (m + 1) = 0 := by
    have := congrArg (proj (m + 1)) hf
    rw [map_mul, map_natCast, map_zero, proj_apply] at this
    simpa [pow_one] using this
  have hmem := KatzModRingLevel.p_flat (Nat.le_add_left 1 m) (f.val (m + 1)) h1
  rw [Nat.add_sub_cancel] at hmem
  have hz := (KatzModRingLevel.vert_ker (Nat.le_succ m) (f.val (m + 1))).mpr hmem
  rw [f.compat (Nat.le_succ m)] at hz
  rw [hz, val_zero]

theorem pPow_torsionFree {p : ℕ} {T : PadicIgusaTower p} (k : ℕ) (f : KatzModularRing T)
    (hf : (p : KatzModularRing T) ^ k * f = 0) : f = 0 := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    apply ih
    apply p_torsionFree
    simpa [pow_succ', mul_assoc] using hf

theorem padic_separated {p : ℕ} {T : PadicIgusaTower p} (f : KatzModularRing T)
    (hf : ∀ m : ℕ, f ∈ Ideal.span {(p : KatzModularRing T) ^ m}) : f = 0 := by
  ext m
  rw [← proj_apply, (proj_ker T m f).mpr (hf m)]
  rfl

/-- `p`-adic completeness of `V`: every Cauchy sequence `(x_m)` satisfying
`x_{m+1} - x_m ∈ p^m V` converges to a unique limit `x ∈ V` with `x - x_m ∈ p^m V` for all `m`. -/
theorem padic_complete {p : ℕ} (T : PadicIgusaTower p) (x : ℕ → KatzModularRing T)
    (hcauchy : ∀ m : ℕ, x (m + 1) - x m ∈ Ideal.span {(p : KatzModularRing T) ^ m}) :
    ∃! L : KatzModularRing T, ∀ m : ℕ, L - x m ∈ Ideal.span {(p : KatzModularRing T) ^ m} := by
  have hstep : ∀ m : ℕ, proj m (x (m + 1)) = proj m (x m) := fun m ↦
    sub_eq_zero.mp (by rw [← map_sub]; exact (proj_ker T m _).mpr (hcauchy m))
  have hcompat_all : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → proj m₁ (x m₂) = proj m₁ (x m₁) := by
    intro m₁ m₂ h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => rfl
    | succ d ih =>
      have h3 : proj m₁ (x (m₁ + d + 1)) =
          KatzModRingLevel.vert (Nat.le_add_right m₁ d) (proj (m₁ + d) (x (m₁ + d + 1))) :=
        (vert_proj (Nat.le_add_right m₁ d) (x (m₁ + d + 1))).symm
      rw [← Nat.add_assoc, h3, hstep (m₁ + d), vert_proj]
      exact ih (Nat.le_add_right m₁ d)
  let L : KatzModularRing T :=
    { val := fun m ↦ proj m (x m)
      compat := fun {m₁ m₂} h ↦ by
        rw [vert_proj, hcompat_all h] }
  refine ⟨L, fun m ↦ ?_, fun L' hL' ↦ ?_⟩
  · rw [← proj_ker T m]
    simp [L]
  · refine sub_eq_zero.mp (padic_separated (L' - L) fun m ↦ ?_)
    have hm₁ := hL' m
    have hm₂ : L - x m ∈ Ideal.span {(p : KatzModularRing T) ^ m} := by
      rw [← proj_ker T m]
      simp [L]
    simpa [sub_sub_sub_cancel_right] using Ideal.sub_mem _ hm₁ hm₂

/-- Continuous diamond action `ℤ_[p]ˣ →* Aut_W(V)`. -/
noncomputable def diamond {p : ℕ} (T : PadicIgusaTower p) [Fact p.Prime] :
    ℤ_[p]ˣ →* (KatzModularRing T ≃ₐ[KatzBaseRing T] KatzModularRing T) where
  toFun a :=
    { toFun := fun f ↦
        { val := fun m ↦ KatzModRingLevel.padicDiamond T m a (f.val m)
          compat := fun h ↦ by rw [KatzModRingLevel.padicDiamond_vert h, f.compat h] }
      invFun := fun f ↦
        { val := fun m ↦ KatzModRingLevel.padicDiamond T m a⁻¹ (f.val m)
          compat := fun h ↦ by rw [KatzModRingLevel.padicDiamond_vert h, f.compat h] }
      left_inv := fun f ↦ by
        ext m
        change KatzModRingLevel.padicDiamond T m a⁻¹
          (KatzModRingLevel.padicDiamond T m a (f.val m)) = f.val m
        rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
      right_inv := fun f ↦ by
        ext m
        change KatzModRingLevel.padicDiamond T m a
          (KatzModRingLevel.padicDiamond T m a⁻¹ (f.val m)) = f.val m
        rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
      map_mul' := fun f g ↦ by ext m; exact map_mul _ _ _
      map_add' := fun f g ↦ by ext m; exact map_add _ _ _
      commutes' := fun b ↦ by
        ext m
        exact AlgEquiv.commutes (KatzModRingLevel.padicDiamond T m a) (b.val m) }
  map_one' := by
    ext f m
    change KatzModRingLevel.padicDiamond T m 1 (f.val m) = f.val m
    simp
  map_mul' a b := by
    ext f m
    change KatzModRingLevel.padicDiamond T m (a * b) (f.val m) =
      KatzModRingLevel.padicDiamond T m a (KatzModRingLevel.padicDiamond T m b (f.val m))
    simp [AlgEquiv.mul_apply]

@[scoped simp]
theorem proj_diamond {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime] (m : ℕ) (a : ℤ_[p]ˣ)
    (f : KatzModularRing T) :
    proj m (diamond T a f) = KatzModRingLevel.padicDiamond T m a (proj m f) := by
  simp [proj, diamond]

theorem diamond_continuous_mod {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    (f : KatzModularRing T) (m : ℕ) :
    ∃ n : ℕ, ∀ a : ℤ_[p]ˣ, padicUnitsToZModPow p n a = 1 →
      diamond T a f - f ∈ Ideal.span {(p : KatzModularRing T) ^ m} := by
  obtain ⟨n, hn⟩ := KatzModRingLevel.padicDiamond_open_stabilizer (proj m f)
  refine ⟨n, fun a ha ↦ ?_⟩
  rw [← proj_ker T m, map_sub, proj_diamond, hn a ha, sub_self]

/-- Galois descent for `V`: `V^{ℤ_[p]ˣ} = W`. -/
theorem diamond_invariant_iff {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    (f : KatzModularRing T) :
    (∀ a : ℤ_[p]ˣ, diamond T a f = f) ↔
      ∃ b : KatzBaseRing T, algebraMap (KatzBaseRing T) (KatzModularRing T) b = f := by
  constructor
  · intro hinv
    have hcomp : ∀ m : ℕ, ∃ b : T.base m,
        algebraMap (T.base m) (KatzModRingLevel T m) b = f.val m := fun m ↦
      (KatzModRingLevel.padicDiamond_invariant_iff (f.val m)).mp
        (fun a ↦ congrArg (proj m) (hinv a))
    choose b hb using hcomp
    have hb_compat : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂), T.baseTrans h (b m₂) = b m₁ := by
      intro m₁ m₂ h
      refine KatzModRingLevel.algebraMap_injective T m₁ ?_
      rw [← KatzModRingLevel.vert_algebraMap T h (b m₂), hb m₂, f.compat h, hb m₁]
    refine ⟨⟨b, hb_compat⟩, ?_⟩
    ext m
    exact hb m
  · rintro ⟨b, rfl⟩ a
    exact AlgEquiv.commutes _ b

end KatzModularRing

end KatzModularRing

/-! ### 4. Weights of Generalized `p`-Adic Modular Functions -/

section Weights

/-- Predicate that `f : KatzModularRing T` has nebentypus/weight character
`χ : ℤ_[p]ˣ →* ℤ_[p]ˣ`. -/
@[expose] def IsWeightOf {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    (f : KatzModularRing T) (χ : ℤ_[p]ˣ →* ℤ_[p]ˣ) : Prop :=
  ∀ a : ℤ_[p]ˣ, KatzModularRing.diamond T a f = (χ a : ℤ_[p]) • f

/-- Predicate that `f : KatzModularRing T` has integer weight `k : ℤ`, i.e.
`⟨a⟩ f = a^k f` for all `a ∈ ℤ_[p]ˣ`. -/
@[expose] def IsIntWeight {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    (f : KatzModularRing T) (k : ℤ) : Prop :=
  ∀ a : ℤ_[p]ˣ, KatzModularRing.diamond T a f = ((a ^ k : ℤ_[p]ˣ) : ℤ_[p]) • f

theorem isWeightOf_zpow {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    (f : KatzModularRing T) (k : ℤ) :
    IsIntWeight f k ↔
      IsWeightOf f (MonoidHom.mk ⟨fun a ↦ a ^ k, one_zpow k⟩ (fun a b ↦ mul_zpow a b k)) :=
  Iff.rfl

theorem isWeightOf_zero {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime] (χ : ℤ_[p]ˣ →* ℤ_[p]ˣ) :
    IsWeightOf (0 : KatzModularRing T) χ := fun a ↦ by
  simp

theorem isWeightOf_add {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    {f g : KatzModularRing T} {χ : ℤ_[p]ˣ →* ℤ_[p]ˣ}
    (hf : IsWeightOf f χ) (hg : IsWeightOf g χ) :
    IsWeightOf (f + g) χ := fun a ↦ by
  rw [map_add, hf a, hg a, smul_add]

theorem isWeightOf_sub {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    {f g : KatzModularRing T} {χ : ℤ_[p]ˣ →* ℤ_[p]ˣ}
    (hf : IsWeightOf f χ) (hg : IsWeightOf g χ) :
    IsWeightOf (f - g) χ := fun a ↦ by
  rw [map_sub, hf a, hg a, smul_sub]

theorem isWeightOf_mul {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    {f g : KatzModularRing T} {χ₁ χ₂ : ℤ_[p]ˣ →* ℤ_[p]ˣ}
    (hf : IsWeightOf f χ₁) (hg : IsWeightOf g χ₂) :
    IsWeightOf (f * g) (χ₁ * χ₂) := fun a ↦ by
  rw [map_mul, hf a, hg a, smul_mul_smul_comm]
  rfl

theorem isIntWeight_mul {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    {f g : KatzModularRing T} {k₁ k₂ : ℤ}
    (hf : IsIntWeight f k₁) (hg : IsIntWeight g k₂) :
    IsIntWeight (f * g) (k₁ + k₂) := fun a ↦ by
  rw [map_mul, hf a, hg a, smul_mul_smul_comm]
  simp [zpow_add]

theorem isIntWeight_algebraMap {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    (b : KatzBaseRing T) :
    IsIntWeight (algebraMap (KatzBaseRing T) (KatzModularRing T) b) 0 := fun a ↦ by
  simp [AlgEquiv.commutes]

end Weights

end PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.KatzPadicRing
