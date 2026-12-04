/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.SetFamily.LineCrossIntersecting
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.Projectivization.FlagKneser
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperplane-Span Bounds for Intersecting Planes in PG(5, q)

This module proves the hyperplane-span cardinality bound of Blokhuis, Brouwer, and Szőnyi for
intersecting families of $3$-dimensional subspaces (projective planes) in a $6$-dimensional left
vector space $W$ over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$,
established unconditionally under standard Lean axioms:

1. **Three-line incidence bound in a hyperplane**: Inside a $5$-dimensional subspace $H \le W$,
   given two intersecting lines $M_1, M_2 \le H$ meeting in a point $P_1 = M_1 \sqcap M_2$ and a
   third line $N_1 \le H$ avoiding $P_1$ and not contained in $M_1 \sqcup M_2$, the number of
   $3$-dimensional subspaces $X \le H$ meeting $M_1$, $M_2$, and $N_1$ non-trivially is at most
   $3q^3 + 2q^2 + q + 1$
   (`PaperLib.Combinatorics.SetFamily.natCard_planes_in_hyperplane_meeting_three_lines_le`).
2. **Line--hyperplane span bound**: Let $\mathcal{C}$ be an intersecting family of $3$-dimensional
   subspaces of $W$ satisfying the local line, point, and hyperplane degree bounds
   $|\{A \in \mathcal{C} : L \le A\}| \le q^2 + q + 1$,
   $|\{A \in \mathcal{C} : P \le A\}| \le (q^2 + q + 1)^2$, and
   $|\{A \in \mathcal{C} : A \le H\}| \le (q^2 + q + 1)^2$. If there exist a line $L$ and a
   hyperplane $H$ with $L \le H$ such that every $A \in \mathcal{C}$ containing $L$ or disjoint
   from $L$ lies inside $H$, then
   $|\mathcal{C}| \le q^5 + 2q^4 + 3q^3 + 2q^2 + q + 1$
   (`PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_line_hyperplane_span`).

## Main results

- `PaperLib.Combinatorics.SetFamily.natCard_planes_in_hyperplane_meeting_three_lines_le`
- `PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_line_hyperplane_span`

## References

- A. Blokhuis, A. E. Brouwer, and T. Szőnyi, *On the chromatic number of $q$-Kneser graphs*,
  Des. Codes Cryptogr. 65 (2012), no. 3, 187–197, Theorem 6.1, doi:10.1007/s10623-011-9513-1.
-/

public section

namespace PaperLib.Combinatorics.SetFamily

variable {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
  [FiniteDimensional F W]

/-! ### Private Gaussian binomial, cardinality, and subspace helpers -/

private theorem qBinom_two_one (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private theorem qBinom_three_one (q : ℕ) : qBinom q 3 1 = q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private theorem qBinom_three_two (q : ℕ) : qBinom q 3 2 = q ^ 2 + q + 1 := by
  have h := qBinom_symm q (n := 3) (k := 1) (by omega)
  simpa [qBinom_three_one] using h

private theorem qBinom_four_one (q : ℕ) : qBinom q 4 1 = q ^ 3 + q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

private theorem two_le_natCard_divisionRing : 2 ≤ Nat.card F := by
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  omega

private theorem finite_submodule_of_finite {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] : Finite (Submodule F V) := by
  have : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective

private theorem natCard_eq_sum_fibers {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv f),
    Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm

private theorem natCard_le_mul_of_fibers {α β : Type*} [Finite α] [Finite β] (f : α → β)
    (C : ℕ) (hC : ∀ b : β, Nat.card {a : α // f a = b} ≤ C) :
    Nat.card α ≤ Nat.card β * C := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [natCard_eq_sum_fibers f, Nat.card_eq_fintype_card]
  calc
    ∑ b : β, Nat.card {a : α // f a = b} ≤ ∑ _b : β, C := Finset.sum_le_sum fun b _ ↦ hC b
    _ = Fintype.card β * C := by simp

private theorem natCard_subtype_split {α : Type*} [Finite α] (p q : α → Prop) :
    Nat.card {a : α // p a} =
      Nat.card {a : α // p a ∧ q a} + Nat.card {a : α // p a ∧ ¬ q a} := by
  classical
  let e : {a : α // p a} ≃ {a : α // p a ∧ q a} ⊕ {a : α // p a ∧ ¬ q a} :=
    { toFun := fun x ↦ if h : q x.1 then Sum.inl ⟨x.1, x.2, h⟩ else Sum.inr ⟨x.1, x.2, h⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
      left_inv := fun x ↦ by by_cases h : q x.1 <;> simp [h]
      right_inv := fun s ↦ by
        rcases s with ⟨a, hp, hq⟩ | ⟨a, hp, hnq⟩
        · simp [hq]
        · simp [hnq] }
  rw [Nat.card_congr e, Nat.card_sum]

private theorem natCard_subtype_ne {α : Type*} [Finite α] (p : α → Prop) {x₀ : α}
    (hx₀ : p x₀) :
    Nat.card {a : α // p a ∧ a ≠ x₀} + 1 = Nat.card {a : α // p a} := by
  rw [natCard_subtype_split p (fun a ↦ a ≠ x₀)]
  congr 1
  let _ : Unique {a : α // p a ∧ ¬ a ≠ x₀} :=
    { default := ⟨x₀, hx₀, not_not.mpr rfl⟩
      uniq := fun ⟨_, _, ha⟩ ↦ Subtype.ext (not_not.mp ha) }
  exact (Nat.card_unique (α := {a : α // p a ∧ ¬ a ≠ x₀})).symm

private theorem natCard_subtype_le_of_imp {α : Type*} [Finite α] {p q : α → Prop}
    (h : ∀ a, p a → q a) : Nat.card {a : α // p a} ≤ Nat.card {a : α // q a} :=
  Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, h x.1 x.2⟩) fun _ _ hxy ↦
    Subtype.ext (Subtype.mk.inj hxy)

private theorem natCard_subtype_le_one {α : Type*} {p : α → Prop}
    (h : ∀ a b, p a → p b → a = b) : Nat.card {a : α // p a} ≤ 1 := by
  by_cases hne : Nonempty {a : α // p a}
  · obtain ⟨x₀⟩ := hne
    let _ : Unique {a : α // p a} :=
      { default := x₀
        uniq := fun x ↦ Subtype.ext (h x.1 x₀.1 x.2 x₀.2) }
    rw [Nat.card_unique]
  · have : IsEmpty {a : α // p a} := not_nonempty_iff.mp hne
    simp

omit [Finite F] in
private theorem finrank_pos_of_not_disjoint {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {A B : Submodule F V} (h : ¬ Disjoint A B) :
    0 < Module.finrank F ↥(A ⊓ B) := by
  by_contra h0
  exact h (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)))

omit [Finite F] in
private theorem finrank_comap_subtype_eq_of_le {V : Type*} [AddCommGroup V] [Module F V]
    {A B : Submodule F V} (hAB : A ≤ B) :
    Module.finrank F ↥(A.comap B.subtype) = Module.finrank F A :=
  (Submodule.comapSubtypeEquivOfLe hAB).finrank_eq

omit [Finite F] in
private theorem eq_of_comap_subtype_eq {V : Type*} [AddCommGroup V] [Module F V]
    {A₁ A₂ B : Submodule F V} (h₁ : A₁ ≤ B) (h₂ : A₂ ≤ B)
    (heq : A₁.comap B.subtype = A₂.comap B.subtype) : A₁ = A₂ := by
  ext x
  constructor
  · intro hx
    have : (⟨x, h₁ hx⟩ : B) ∈ A₁.comap B.subtype := hx
    rw [heq] at this
    exact this
  · intro hx
    have : (⟨x, h₂ hx⟩ : B) ∈ A₂.comap B.subtype := hx
    rw [← heq] at this
    exact this

omit [Finite F] [FiniteDimensional F W] in
private theorem le_of_map_mkQ_le {L A B : Submodule F W} (hLA : L ≤ A) (hLB : L ≤ B)
    (h : A.map L.mkQ ≤ B.map L.mkQ) : A ≤ B :=
  ((Submodule.quotPointEquiv L).le_iff_le (x := ⟨A, hLA⟩) (y := ⟨B, hLB⟩)).mp h

omit [Finite F] in
private theorem finrank_inf_eq_one_and_sup_eq {X K N : Submodule F W}
    (hX : Module.finrank F X = 3) (hK : Module.finrank F K = 2) (hKX : K ≤ X)
    (hdisj : Disjoint K N) (hnd : ¬ Disjoint X N) :
    Module.finrank F ↥(X ⊓ N) = 1 ∧ K ⊔ (X ⊓ N) = X := by
  have hpos : 0 < Module.finrank F ↥(X ⊓ N) := finrank_pos_of_not_disjoint hnd
  have hdisj' : Disjoint K (X ⊓ N) := hdisj.mono_right inf_le_right
  have hsup_le : K ⊔ (X ⊓ N) ≤ X := sup_le hKX inf_le_left
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq K (X ⊓ N)
  rw [hdisj'.eq_bot, finrank_bot, add_zero, hK] at hgrass
  have hle : Module.finrank F ↥(K ⊔ (X ⊓ N)) ≤ 3 := hX ▸ Submodule.finrank_mono hsup_le
  have h1 : Module.finrank F ↥(X ⊓ N) = 1 := by omega
  have hsup_eq : K ⊔ (X ⊓ N) = X := Submodule.eq_of_le_of_finrank_eq hsup_le (by omega)
  exact ⟨h1, hsup_eq⟩

private theorem natCard_lines_in_plane_through_point {π₀ P : Submodule F W}
    (hπ₀ : Module.finrank F π₀ = 3) (hP : Module.finrank F P = 1) (hPπ : P ≤ π₀) :
    Nat.card {K : Submodule F W // (K ≤ π₀ ∧ Module.finrank F K = 2) ∧ P ≤ K} =
      Nat.card F + 1 := by
  let e : {K : Submodule F W // (K ≤ π₀ ∧ Module.finrank F K = 2) ∧ P ≤ K} ≃
      {K : Submodule F W // P ≤ K ∧ K ≤ π₀ ∧ Module.finrank F K = Module.finrank F P + 1} :=
    { toFun := fun x ↦ ⟨x.1, x.2.2, x.2.1.1, by omega⟩
      invFun := fun x ↦ ⟨x.1, ⟨x.2.2.1, by omega⟩, x.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq hPπ 1, hπ₀, hP,
    show 3 - 1 = 2 from rfl, qBinom_two_one]

private theorem natCard_lines_in_plane_avoiding_point {π₀ P : Submodule F W}
    (hπ₀ : Module.finrank F π₀ = 3) (hP : Module.finrank F P = 1) (hPπ : P ≤ π₀) :
    Nat.card {K : Submodule F W // (K ≤ π₀ ∧ Module.finrank F K = 2) ∧ ¬ P ≤ K} =
      Nat.card F ^ 2 := by
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have hsplit := natCard_subtype_split (fun K : Submodule F W ↦ K ≤ π₀ ∧ Module.finrank F K = 2)
    (fun K ↦ P ≤ K)
  rw [Submodule.natCard_le_and_finrank_eq π₀ 2, hπ₀, qBinom_three_two,
    natCard_lines_in_plane_through_point hπ₀ hP hPπ] at hsplit
  omega

private theorem natCard_lines_in_plane_through_avoiding_point {π₀ P Q : Submodule F W}
    (hπ₀ : Module.finrank F π₀ = 3) (hP : Module.finrank F P = 1) (hQ : Module.finrank F Q = 1)
    (hPπ : P ≤ π₀) (hQπ : Q ≤ π₀) (hne : P ≠ Q) :
    Nat.card {K : Submodule F W // ((K ≤ π₀ ∧ Module.finrank F K = 2) ∧ ¬ P ≤ K) ∧ Q ≤ K} =
      Nat.card F := by
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have hnotPQ : ¬ P ≤ Q := fun hle ↦ hne (Submodule.eq_of_le_of_finrank_eq hle (by omega))
  have hPQdim : Module.finrank F ↥(P ⊔ Q) = 2 := by
    rw [sup_comm, Submodule.finrank_sup_of_finrank_eq_one hP hnotPQ, hQ]
  have hPQπ : P ⊔ Q ≤ π₀ := sup_le hPπ hQπ
  let e : {K : Submodule F W // ((K ≤ π₀ ∧ Module.finrank F K = 2) ∧ ¬ P ≤ K) ∧ Q ≤ K} ≃
      {K : Submodule F W // ((K ≤ π₀ ∧ Module.finrank F K = 2) ∧ Q ≤ K) ∧ K ≠ P ⊔ Q} :=
    { toFun := fun x ↦ ⟨x.1, ⟨x.2.1.1, x.2.2⟩, fun heq ↦ x.2.1.2 (heq ▸ le_sup_left)⟩
      invFun := fun x ↦ ⟨x.1, ⟨x.2.1.1, fun hPK ↦ x.2.2
        (Submodule.eq_of_le_of_finrank_eq (sup_le hPK x.2.1.2) (by rw [hPQdim, x.2.1.1.2])).symm⟩,
        x.2.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hneCard := natCard_subtype_ne
    (fun K : Submodule F W ↦ (K ≤ π₀ ∧ Module.finrank F K = 2) ∧ Q ≤ K) (x₀ := P ⊔ Q)
    ⟨⟨hPQπ, hPQdim⟩, le_sup_right⟩
  rw [natCard_lines_in_plane_through_point hπ₀ hQ hQπ] at hneCard
  rw [Nat.card_congr e]
  omega

private theorem natCard_lines_in_plane_avoiding_two_points_add {π₀ P Q : Submodule F W}
    (hπ₀ : Module.finrank F π₀ = 3) (hP : Module.finrank F P = 1) (hQ : Module.finrank F Q = 1)
    (hPπ : P ≤ π₀) (hQπ : Q ≤ π₀) (hne : P ≠ Q) :
    Nat.card {K : Submodule F W // ((K ≤ π₀ ∧ Module.finrank F K = 2) ∧ ¬ P ≤ K) ∧ ¬ Q ≤ K} +
        Nat.card F = Nat.card F ^ 2 := by
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have hsplit := natCard_subtype_split
    (fun K : Submodule F W ↦ (K ≤ π₀ ∧ Module.finrank F K = 2) ∧ ¬ P ≤ K) (fun K ↦ Q ≤ K)
  rw [natCard_lines_in_plane_avoiding_point hπ₀ hP hPπ,
    natCard_lines_in_plane_through_avoiding_point hπ₀ hP hQ hPπ hQπ hne] at hsplit
  omega

private theorem natCard_planes_in_hyperplane_through_line_ne {H K π₀ : Submodule F W}
    (hH : Module.finrank F H = 5) (hK : Module.finrank F K = 2) (hπ₀ : Module.finrank F π₀ = 3)
    (hKπ : K ≤ π₀) (hπH : π₀ ≤ H) :
    Nat.card {X : Submodule F W //
        (K ≤ X ∧ X ≤ H ∧ Module.finrank F X = 3) ∧ X ≠ π₀} =
      Nat.card F ^ 2 + Nat.card F := by
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have hKH : K ≤ H := hKπ.trans hπH
  have hneCard := natCard_subtype_ne
    (fun X : Submodule F W ↦ K ≤ X ∧ X ≤ H ∧ Module.finrank F X = 3) (x₀ := π₀)
    ⟨hKπ, hπH, hπ₀⟩
  have htot : Nat.card {X : Submodule F W // K ≤ X ∧ X ≤ H ∧ Module.finrank F X = 3} =
      Nat.card F ^ 2 + Nat.card F + 1 := by
    let e : {X : Submodule F W // K ≤ X ∧ X ≤ H ∧ Module.finrank F X = 3} ≃
        {X : Submodule F W // K ≤ X ∧ X ≤ H ∧ Module.finrank F X = Module.finrank F K + 1} :=
      { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, by omega⟩
        invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, by omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq hKH 1, hH, hK,
      show 5 - 2 = 3 from rfl, qBinom_three_one]
  omega

private theorem natCard_planes_through_line_ne (hW : Module.finrank F W = 6)
    {M S₀ : Submodule F W} (hM : Module.finrank F M = 2) (hS₀ : Module.finrank F S₀ = 3)
    (hMS₀ : M ≤ S₀) :
    Nat.card {X : Submodule F W // (M ≤ X ∧ Module.finrank F X = 3) ∧ X ≠ S₀} =
      Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F := by
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have hneCard := natCard_subtype_ne
    (fun X : Submodule F W ↦ M ≤ X ∧ Module.finrank F X = 3) (x₀ := S₀) ⟨hMS₀, hS₀⟩
  have htot : Nat.card {X : Submodule F W // M ≤ X ∧ Module.finrank F X = 3} =
      Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1 := by
    let e : {X : Submodule F W // M ≤ X ∧ Module.finrank F X = 3} ≃
        {X : Submodule F W //
          M ≤ X ∧ X ≤ (⊤ : Submodule F W) ∧ Module.finrank F X = Module.finrank F M + 1} :=
      { toFun := fun x ↦ ⟨x.1, x.2.1, le_top, by omega⟩
        invFun := fun x ↦ ⟨x.1, x.2.1, by omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq (le_top : M ≤ ⊤) 1,
      finrank_top, hW, hM, show 6 - 2 = 4 from rfl, qBinom_four_one]
  omega

/-! ### Part 1: Three-line incidence bound inside a hyperplane -/

private theorem natCard_planes_in_hyperplane_meeting_three_lines_through_point_le
    {H : Submodule F W} (hH : Module.finrank F H = 5)
    {M₁ M₂ N₁ P₁ : Submodule F W}
    (hN₁H : N₁ ≤ H) (hP₁H : P₁ ≤ H) (hN₁ : Module.finrank F N₁ = 2)
    (hP₁ : Module.finrank F P₁ = 1) (hnotP₁N : ¬ P₁ ≤ N₁) :
    Nat.card {X : Submodule F W //
        (Module.finrank F X = 3 ∧ X ≤ H ∧
          ¬ Disjoint X M₁ ∧ ¬ Disjoint X M₂ ∧ ¬ Disjoint X N₁) ∧ P₁ ≤ X} ≤
      Nat.card F ^ 3 + 2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  have : Finite (Submodule F (H ⧸ P₁.comap H.subtype)) := finite_submodule_of_finite
  set P₁' : Submodule F H := P₁.comap H.subtype
  have hP₁' : Module.finrank F P₁' = 1 := (finrank_comap_subtype_eq_of_le hP₁H).trans hP₁
  have hdimQ : Module.finrank F (H ⧸ P₁') = 4 := by
    rw [Submodule.finrank_quot_eq_of_finrank_one hP₁', hH]
  set B' : Submodule F (H ⧸ P₁') := ((P₁ ⊔ N₁).comap H.subtype).map P₁'.mkQ
  have hPN_dim : Module.finrank F ↥(P₁ ⊔ N₁) = 3 := by
    rw [sup_comm, Submodule.finrank_sup_of_finrank_eq_one hP₁ hnotP₁N, hN₁]
  have hPN_H : P₁ ⊔ N₁ ≤ H := sup_le hP₁H hN₁H
  have hB' : Module.finrank F B' = 2 := by
    rw [Submodule.finrank_map_mkQ_eq (Submodule.comap_mono le_sup_left),
      finrank_comap_subtype_eq_of_le hPN_H, hPN_dim, hP₁']
  let f : {X : Submodule F W //
        (Module.finrank F X = 3 ∧ X ≤ H ∧
          ¬ Disjoint X M₁ ∧ ¬ Disjoint X M₂ ∧ ¬ Disjoint X N₁) ∧ P₁ ≤ X} →
      {A : Submodule F (H ⧸ P₁') // Module.finrank F A = 2 ∧ ¬ Disjoint A B'} := fun x ↦
    ⟨(x.1.comap H.subtype).map P₁'.mkQ, by
      have hP₁'X : P₁' ≤ x.1.comap H.subtype := Submodule.comap_mono x.2.2
      refine ⟨?_, ?_⟩
      · rw [Submodule.finrank_map_mkQ_eq hP₁'X, finrank_comap_subtype_eq_of_le x.2.1.2.1,
          x.2.1.1, hP₁']
      · intro hdisj
        rw [Submodule.disjoint_map_mkQ_iff hP₁'X (Submodule.comap_mono le_sup_left)] at hdisj
        have hne : x.1 ⊓ N₁ ≠ ⊥ := fun hb ↦ x.2.1.2.2.2.2 (disjoint_iff.mpr hb)
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hv_mem : (⟨v, hN₁H hv.2⟩ : H) ∈
            x.1.comap H.subtype ⊓ (P₁ ⊔ N₁).comap H.subtype :=
          ⟨hv.1, Submodule.mem_sup_right hv.2⟩
        rw [hdisj] at hv_mem
        have hdisjNP : Disjoint N₁ P₁ := Submodule.disjoint_of_finrank_eq_one_of_not_le hP₁ hnotP₁N
        exact hv0 (hdisjNP.le_bot ⟨hv.2, hv_mem⟩)⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hmap : (x.1.comap H.subtype).map P₁'.mkQ = (y.1.comap H.subtype).map P₁'.mkQ :=
      congr_arg Subtype.val hxy
    have hcomap : x.1.comap H.subtype = y.1.comap H.subtype :=
      congr_arg Subtype.val
        ((Submodule.quotPointEquiv P₁').injective
          (a₁ := ⟨x.1.comap H.subtype, Submodule.comap_mono x.2.2⟩)
          (a₂ := ⟨y.1.comap H.subtype, Submodule.comap_mono y.2.2⟩) hmap)
    exact Subtype.ext (eq_of_comap_subtype_eq x.2.1.2.1 y.2.1.2.1 hcomap)
  exact (Nat.card_le_card_of_injective f hfinj).trans
    (le_of_eq (natCard_lines_not_disjoint_eq hdimQ hB'))

omit [Finite F] in
private theorem finrank_inf_plane_eq_two_of_avoiding_point
    {M₁ M₂ P₁ X : Submodule F W}
    (hP₁ : Module.finrank F P₁ = 1) (hinf : M₁ ⊓ M₂ = P₁)
    (hπ₀ : Module.finrank F ↥(M₁ ⊔ M₂) = 3)
    (hXM₁ : ¬ Disjoint X M₁) (hXM₂ : ¬ Disjoint X M₂) (hnotP₁X : ¬ P₁ ≤ X) :
    Module.finrank F ↥(X ⊓ (M₁ ⊔ M₂)) = 2 := by
  have hP₁π₀ : P₁ ≤ M₁ ⊔ M₂ := (hinf ▸ inf_le_left).trans le_sup_left
  have hlt : X ⊓ (M₁ ⊔ M₂) < M₁ ⊔ M₂ :=
    lt_of_le_of_ne inf_le_right fun heq ↦ hnotP₁X ((hP₁π₀.trans heq.symm.le).trans inf_le_left)
  have hupper : Module.finrank F ↥(X ⊓ (M₁ ⊔ M₂)) < 3 :=
    hπ₀ ▸ Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨A₁, hA₁le, hA₁dim⟩ := Submodule.exists_le_and_finrank_eq (X ⊓ M₁)
    (finrank_pos_of_not_disjoint hXM₁)
  obtain ⟨A₂, hA₂le, hA₂dim⟩ := Submodule.exists_le_and_finrank_eq (X ⊓ M₂)
    (finrank_pos_of_not_disjoint hXM₂)
  have hnotA₂A₁ : ¬ A₂ ≤ A₁ := by
    intro hle
    have hA₂M₁ : A₂ ≤ M₁ := hle.trans (hA₁le.trans inf_le_right)
    have hA₂P₁ : A₂ ≤ P₁ := hinf ▸ le_inf hA₂M₁ (hA₂le.trans inf_le_right)
    have hA₂eq : A₂ = P₁ := Submodule.eq_of_le_of_finrank_eq hA₂P₁ (by omega)
    exact hnotP₁X (hA₂eq ▸ hA₂le.trans inf_le_left)
  have hsup_dim : Module.finrank F ↥(A₁ ⊔ A₂) = 2 := by
    rw [Submodule.finrank_sup_of_finrank_eq_one hA₂dim hnotA₂A₁, hA₁dim]
  have hsup_le : A₁ ⊔ A₂ ≤ X ⊓ (M₁ ⊔ M₂) := sup_le
    (le_inf (hA₁le.trans inf_le_left) ((hA₁le.trans inf_le_right).trans le_sup_left))
    (le_inf (hA₂le.trans inf_le_left) ((hA₂le.trans inf_le_right).trans le_sup_right))
  have hlower : 2 ≤ Module.finrank F ↥(X ⊓ (M₁ ⊔ M₂)) :=
    hsup_dim ▸ Submodule.finrank_mono hsup_le
  omega

private theorem natCard_planes_in_hyperplane_meeting_three_lines_avoiding_point_le
    {H : Submodule F W} (hH : Module.finrank F H = 5)
    {M₁ M₂ N₁ P₁ : Submodule F W}
    (hM₁H : M₁ ≤ H) (hM₂H : M₂ ≤ H) (hM₁ : Module.finrank F M₁ = 2)
    (hM₂ : Module.finrank F M₂ = 2) (hN₁ : Module.finrank F N₁ = 2)
    (hP₁ : Module.finrank F P₁ = 1) (hinf : M₁ ⊓ M₂ = P₁)
    (hnotP₁N : ¬ P₁ ≤ N₁) (hnotNπ : ¬ N₁ ≤ M₁ ⊔ M₂) :
    Nat.card {X : Submodule F W //
        (Module.finrank F X = 3 ∧ X ≤ H ∧
          ¬ Disjoint X M₁ ∧ ¬ Disjoint X M₂ ∧ ¬ Disjoint X N₁) ∧ ¬ P₁ ≤ X} ≤
      2 * Nat.card F ^ 3 := by
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have hq : 2 ≤ Nat.card F := two_le_natCard_divisionRing
  set π₀ : Submodule F W := M₁ ⊔ M₂
  have hπ₀H : π₀ ≤ H := sup_le hM₁H hM₂H
  have hP₁π₀ : P₁ ≤ π₀ := (hinf ▸ inf_le_left).trans le_sup_left
  have hπ₀ : Module.finrank F π₀ = 3 := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq M₁ M₂
    change Module.finrank F ↥(M₁ ⊔ M₂) = 3
    rw [hinf, hM₁, hM₂, hP₁] at hg
    omega
  have hKdim : ∀ X : Submodule F W,
      (Module.finrank F X = 3 ∧ X ≤ H ∧
        ¬ Disjoint X M₁ ∧ ¬ Disjoint X M₂ ∧ ¬ Disjoint X N₁) ∧ ¬ P₁ ≤ X →
      Module.finrank F ↥(X ⊓ π₀) = 2 := fun X hX ↦
    finrank_inf_plane_eq_two_of_avoiding_point hP₁ hinf hπ₀ hX.1.2.2.1 hX.1.2.2.2.1 hX.2
  have hNπ_lt : Module.finrank F ↥(N₁ ⊓ π₀) < 2 :=
    hN₁ ▸ Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inf_le_left fun heq ↦ hnotNπ (heq ▸ inf_le_right))
  by_cases hdisjN : Module.finrank F ↥(N₁ ⊓ π₀) = 0
  · have hdisjNπ : Disjoint π₀ N₁ :=
      (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hdisjN)).symm
    let f : {X : Submodule F W //
          (Module.finrank F X = 3 ∧ X ≤ H ∧
            ¬ Disjoint X M₁ ∧ ¬ Disjoint X M₂ ∧ ¬ Disjoint X N₁) ∧ ¬ P₁ ≤ X} →
        {K : Submodule F W // (K ≤ π₀ ∧ Module.finrank F K = 2) ∧ ¬ P₁ ≤ K} := fun x ↦
      ⟨x.1 ⊓ π₀, ⟨inf_le_right, hKdim x.1 x.2⟩, fun hle ↦ x.2.2 (hle.trans inf_le_left)⟩
    have hfib : ∀ K : {K : Submodule F W // (K ≤ π₀ ∧ Module.finrank F K = 2) ∧ ¬ P₁ ≤ K},
        Nat.card {x // f x = K} ≤ Nat.card F + 1 := by
      intro K
      have hdisjKN : Disjoint K.1 N₁ := hdisjNπ.mono_left K.2.1.1
      have hK_le : ∀ x : {x // f x = K}, K.1 ≤ x.1.1 := fun x ↦ by
        have hx : x.1.1 ⊓ π₀ = K.1 := congr_arg Subtype.val x.2
        rw [← hx]; exact inf_le_left
      let g : {x // f x = K} → {Q : Submodule F W // Q ≤ N₁ ∧ Module.finrank F Q = 1} := fun x ↦
        ⟨x.1.1 ⊓ N₁, inf_le_right,
          (finrank_inf_eq_one_and_sup_eq x.1.2.1.1 K.2.1.2 (hK_le x) hdisjKN
            x.1.2.1.2.2.2.2).1⟩
      have hginj : Function.Injective g := by
        intro x y hxy
        have hQ : x.1.1 ⊓ N₁ = y.1.1 ⊓ N₁ := congr_arg Subtype.val hxy
        have hx := (finrank_inf_eq_one_and_sup_eq x.1.2.1.1 K.2.1.2 (hK_le x) hdisjKN
          x.1.2.1.2.2.2.2).2
        have hy := (finrank_inf_eq_one_and_sup_eq y.1.2.1.1 K.2.1.2 (hK_le y) hdisjKN
          y.1.2.1.2.2.2.2).2
        exact Subtype.ext (Subtype.ext (hx.symm.trans (hQ ▸ hy)))
      calc
        Nat.card {x // f x = K}
            ≤ Nat.card {Q : Submodule F W // Q ≤ N₁ ∧ Module.finrank F Q = 1} :=
              Nat.card_le_card_of_injective g hginj
        _ = Nat.card F + 1 := by
              rw [Submodule.natCard_le_and_finrank_eq N₁ 1, hN₁, qBinom_two_one]
    have hle := natCard_le_mul_of_fibers f (Nat.card F + 1) hfib
    rw [natCard_lines_in_plane_avoiding_point hπ₀ hP₁ hP₁π₀] at hle
    nlinarith
  · set Q₀ : Submodule F W := N₁ ⊓ π₀
    have hQ₀ : Module.finrank F Q₀ = 1 := by omega
    have hQ₀N : Q₀ ≤ N₁ := inf_le_left
    have hQ₀π : Q₀ ≤ π₀ := inf_le_right
    have hPQne : P₁ ≠ Q₀ := fun heq ↦ hnotP₁N (heq ▸ hQ₀N)
    rw [natCard_subtype_split _ (fun X ↦ Q₀ ≤ X)]
    have hpartA : Nat.card {X : Submodule F W //
          ((Module.finrank F X = 3 ∧ X ≤ H ∧
            ¬ Disjoint X M₁ ∧ ¬ Disjoint X M₂ ∧ ¬ Disjoint X N₁) ∧ ¬ P₁ ≤ X) ∧ Q₀ ≤ X} ≤
        Nat.card F ^ 3 + Nat.card F ^ 2 := by
      let f : {X : Submodule F W //
            ((Module.finrank F X = 3 ∧ X ≤ H ∧
              ¬ Disjoint X M₁ ∧ ¬ Disjoint X M₂ ∧ ¬ Disjoint X N₁) ∧ ¬ P₁ ≤ X) ∧ Q₀ ≤ X} →
          {K : Submodule F W // ((K ≤ π₀ ∧ Module.finrank F K = 2) ∧ ¬ P₁ ≤ K) ∧ Q₀ ≤ K} :=
        fun x ↦ ⟨x.1 ⊓ π₀,
          ⟨⟨inf_le_right, hKdim x.1 x.2.1⟩, fun hle ↦ x.2.1.2 (hle.trans inf_le_left)⟩,
          le_inf x.2.2 hQ₀π⟩
      have hfib : ∀ K : {K : Submodule F W //
            ((K ≤ π₀ ∧ Module.finrank F K = 2) ∧ ¬ P₁ ≤ K) ∧ Q₀ ≤ K},
          Nat.card {x // f x = K} ≤ Nat.card F ^ 2 + Nat.card F := by
        intro K
        let g : {x // f x = K} →
            {X : Submodule F W // (K.1 ≤ X ∧ X ≤ H ∧ Module.finrank F X = 3) ∧ X ≠ π₀} :=
          fun x ↦ ⟨x.1.1, ⟨by rw [← congr_arg Subtype.val x.2]; exact inf_le_left,
            x.1.2.1.1.2.1, x.1.2.1.1.1⟩, fun heq ↦ x.1.2.1.2 (hP₁π₀.trans heq.symm.le)⟩
        have hginj : Function.Injective g := fun _ _ hxy ↦
          Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
        calc
          Nat.card {x // f x = K}
              ≤ Nat.card {X : Submodule F W //
                  (K.1 ≤ X ∧ X ≤ H ∧ Module.finrank F X = 3) ∧ X ≠ π₀} :=
                Nat.card_le_card_of_injective g hginj
          _ = Nat.card F ^ 2 + Nat.card F :=
                natCard_planes_in_hyperplane_through_line_ne hH K.2.1.1.2 hπ₀ K.2.1.1.1 hπ₀H
      have hle := natCard_le_mul_of_fibers f (Nat.card F ^ 2 + Nat.card F) hfib
      rw [natCard_lines_in_plane_through_avoiding_point hπ₀ hP₁ hQ₀ hP₁π₀ hQ₀π hPQne] at hle
      nlinarith
    have hpartB : Nat.card {X : Submodule F W //
          ((Module.finrank F X = 3 ∧ X ≤ H ∧
            ¬ Disjoint X M₁ ∧ ¬ Disjoint X M₂ ∧ ¬ Disjoint X N₁) ∧ ¬ P₁ ≤ X) ∧ ¬ Q₀ ≤ X} ≤
        Nat.card {K : Submodule F W //
          ((K ≤ π₀ ∧ Module.finrank F K = 2) ∧ ¬ P₁ ≤ K) ∧ ¬ Q₀ ≤ K} * Nat.card F := by
      let f : {X : Submodule F W //
            ((Module.finrank F X = 3 ∧ X ≤ H ∧
              ¬ Disjoint X M₁ ∧ ¬ Disjoint X M₂ ∧ ¬ Disjoint X N₁) ∧ ¬ P₁ ≤ X) ∧ ¬ Q₀ ≤ X} →
          {K : Submodule F W // ((K ≤ π₀ ∧ Module.finrank F K = 2) ∧ ¬ P₁ ≤ K) ∧ ¬ Q₀ ≤ K} :=
        fun x ↦ ⟨x.1 ⊓ π₀,
          ⟨⟨inf_le_right, hKdim x.1 x.2.1⟩, fun hle ↦ x.2.1.2 (hle.trans inf_le_left)⟩,
          fun hle ↦ x.2.2 (hle.trans inf_le_left)⟩
      refine natCard_le_mul_of_fibers f (Nat.card F) fun K ↦ ?_
      have hdisjKN : Disjoint K.1 N₁ := by
        have hKQ₀ : Disjoint K.1 Q₀ := Submodule.disjoint_of_finrank_eq_one_of_not_le hQ₀ K.2.2
        rw [disjoint_iff] at hKQ₀ ⊢
        calc
          K.1 ⊓ N₁ = (K.1 ⊓ π₀) ⊓ N₁ := by rw [inf_eq_left.mpr K.2.1.1.1]
          _ = K.1 ⊓ (N₁ ⊓ π₀) := by rw [inf_assoc, inf_comm π₀ N₁]
          _ = ⊥ := hKQ₀
      have hK_le : ∀ x : {x // f x = K}, K.1 ≤ x.1.1 := fun x ↦ by
        have hx : x.1.1 ⊓ π₀ = K.1 := congr_arg Subtype.val x.2
        rw [← hx]; exact inf_le_left
      let g : {x // f x = K} →
          {Q : Submodule F W // (Q ≤ N₁ ∧ Module.finrank F Q = 1) ∧ Q ≠ Q₀} := fun x ↦
        ⟨x.1.1 ⊓ N₁,
          ⟨inf_le_right,
            (finrank_inf_eq_one_and_sup_eq x.1.2.1.1.1 K.2.1.1.2 (hK_le x) hdisjKN
              x.1.2.1.1.2.2.2.2).1⟩,
          fun heq ↦ x.1.2.2 (heq.symm.le.trans inf_le_left)⟩
      have hginj : Function.Injective g := by
        intro x y hxy
        have hQ : x.1.1 ⊓ N₁ = y.1.1 ⊓ N₁ := congr_arg Subtype.val hxy
        have hx := (finrank_inf_eq_one_and_sup_eq x.1.2.1.1.1 K.2.1.1.2 (hK_le x) hdisjKN
          x.1.2.1.1.2.2.2.2).2
        have hy := (finrank_inf_eq_one_and_sup_eq y.1.2.1.1.1 K.2.1.1.2 (hK_le y) hdisjKN
          y.1.2.1.1.2.2.2.2).2
        exact Subtype.ext (Subtype.ext (hx.symm.trans (hQ ▸ hy)))
      have hQcard := natCard_subtype_ne (fun Q : Submodule F W ↦ Q ≤ N₁ ∧ Module.finrank F Q = 1)
        (x₀ := Q₀) ⟨hQ₀N, hQ₀⟩
      rw [Submodule.natCard_le_and_finrank_eq N₁ 1, hN₁, qBinom_two_one] at hQcard
      exact (Nat.card_le_card_of_injective g hginj).trans (by omega)
    have hK2 := natCard_lines_in_plane_avoiding_two_points_add hπ₀ hP₁ hQ₀ hP₁π₀ hQ₀π hPQne
    nlinarith

/-- Inside a $5$-dimensional subspace $H$ of a finite-dimensional vector space $W$ over a finite
division ring $F$ of cardinality $q$, if $M_1, M_2, N_1 \le H$ are $2$-dimensional subspaces such
that $P_1 = M_1 \sqcap M_2$ is $1$-dimensional, $P_1 \not\le N_1$, and $N_1 \not\le M_1 \sqcup M_2$,
then at most $3q^3 + 2q^2 + q + 1$ three-dimensional subspaces $X \le H$ meet all three of
$M_1, M_2, N_1$ non-trivially. -/
theorem natCard_planes_in_hyperplane_meeting_three_lines_le
    {H : Submodule F W} (hH : Module.finrank F H = 5)
    {M₁ M₂ N₁ P₁ : Submodule F W}
    (hM₁H : M₁ ≤ H) (hM₂H : M₂ ≤ H) (hN₁H : N₁ ≤ H)
    (hM₁ : Module.finrank F M₁ = 2) (hM₂ : Module.finrank F M₂ = 2)
    (hN₁ : Module.finrank F N₁ = 2)
    (hP₁ : Module.finrank F P₁ = 1) (hinf : M₁ ⊓ M₂ = P₁)
    (hnotP₁N : ¬ P₁ ≤ N₁) (hnotNπ : ¬ N₁ ≤ M₁ ⊔ M₂) :
    Nat.card {X : Submodule F W //
        Module.finrank F X = 3 ∧ X ≤ H ∧
          ¬ Disjoint X M₁ ∧ ¬ Disjoint X M₂ ∧ ¬ Disjoint X N₁} ≤
      3 * Nat.card F ^ 3 + 2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have hP₁H : P₁ ≤ H := (hinf ▸ inf_le_left).trans hM₁H
  rw [natCard_subtype_split _ (fun X ↦ P₁ ≤ X)]
  have h1 := natCard_planes_in_hyperplane_meeting_three_lines_through_point_le (M₁ := M₁) (M₂ := M₂)
    hH hN₁H hP₁H hN₁ hP₁ hnotP₁N
  have h2 := natCard_planes_in_hyperplane_meeting_three_lines_avoiding_point_le
    hH hM₁H hM₂H hM₁ hM₂ hN₁ hP₁ hinf hnotP₁N hnotNπ
  omega

/-! ### Part 2: Line--hyperplane span bound in PG(5, q) -/

private theorem two_mul_plane_sq_le_bbsBound {q : ℕ} (hq : 2 ≤ q) :
    2 * (q ^ 2 + q + 1) ^ 2 ≤ q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have h : (t + 2) ^ 5 + 2 * (t + 2) ^ 4 + 3 * (t + 2) ^ 3 + 2 * (t + 2) ^ 2 + (t + 2) + 1 =
      2 * ((t + 2) ^ 2 + (t + 2) + 1) ^ 2 +
        (t ^ 5 + 10 * t ^ 4 + 39 * t ^ 3 + 70 * t ^ 2 + 49 * t + 1) := by ring
  omega

private theorem branch1_arith {q : ℕ} (hq : 2 ≤ q) :
    (q ^ 2 + q + 1) ^ 2 + (q ^ 2 + q) * (q ^ 2 + q + 1) + q ^ 3 ≤
      q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have h : (t + 2) ^ 5 + 2 * (t + 2) ^ 4 + 3 * (t + 2) ^ 3 + 2 * (t + 2) ^ 2 + (t + 2) + 1 =
      ((t + 2) ^ 2 + (t + 2) + 1) ^ 2 + ((t + 2) ^ 2 + (t + 2)) * ((t + 2) ^ 2 + (t + 2) + 1) +
        (t + 2) ^ 3 + (t ^ 5 + 10 * t ^ 4 + 38 * t ^ 3 + 65 * t ^ 2 + 42 * t) := by ring
  omega

private theorem branch2_arith {q : ℕ} (hq : 2 ≤ q) :
    (3 * q ^ 3 + 2 * q ^ 2 + q + 1) + (2 * q ^ 4 + q ^ 3) + (q ^ 4 + q ^ 3) ≤
      q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have h : (t + 2) ^ 5 + 2 * (t + 2) ^ 4 + 3 * (t + 2) ^ 3 + 2 * (t + 2) ^ 2 + (t + 2) + 1 =
      (3 * (t + 2) ^ 3 + 2 * (t + 2) ^ 2 + (t + 2) + 1) + (2 * (t + 2) ^ 4 + (t + 2) ^ 3) +
        ((t + 2) ^ 4 + (t + 2) ^ 3) + (t + 2) ^ 3 * t * (t + 3) := by ring
  omega

private theorem branch3_arith_left {q : ℕ} (hq : 2 ≤ q) :
    (q ^ 2 + q + 1) ^ 2 + q ^ 2 * ((q + 1) ^ 2 + 2) ≤
      q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have h : (t + 2) ^ 5 + 2 * (t + 2) ^ 4 + 3 * (t + 2) ^ 3 + 2 * (t + 2) ^ 2 + (t + 2) + 1 =
      ((t + 2) ^ 2 + (t + 2) + 1) ^ 2 + (t + 2) ^ 2 * ((t + 2 + 1) ^ 2 + 2) +
        (t ^ 5 + 10 * t ^ 4 + 39 * t ^ 3 + 70 * t ^ 2 + 51 * t + 6) := by ring
  omega

private theorem branch3_arith_right {q : ℕ} (hq : 2 ≤ q) :
    (q ^ 2 + q + 1) ^ 2 + q ^ 2 * (6 * q) ≤
      q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have h : (t + 2) ^ 5 + 2 * (t + 2) ^ 4 + 3 * (t + 2) ^ 3 + 2 * (t + 2) ^ 2 + (t + 2) + 1 =
      ((t + 2) ^ 2 + (t + 2) + 1) ^ 2 + (t + 2) ^ 2 * (6 * (t + 2)) +
        (t ^ 5 + 11 * t ^ 4 + 43 * t ^ 3 + 73 * t ^ 2 + 47 * t + 2) := by ring
  omega

private theorem natCard_out_fiber_le {L : Submodule F W} (hL : Module.finrank F L = 2)
    {P : Submodule F W} (hPL : P ≤ L) (hP : Module.finrank F P = 1)
    (S : Set (Submodule F W))
    (hSdim : ∀ A ∈ S, Module.finrank F A = 3)
    (hSinf : ∀ A ∈ S, A ⊓ L = P) :
    Nat.card S ≤
      Nat.card F ^ 2 * Nat.card {U : Submodule F (W ⧸ L) | ∃ A ∈ S, U = (A ⊔ L).map L.mkQ} := by
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have : Finite (Submodule F (W ⧸ L)) := finite_submodule_of_finite
  let f : S → {U : Submodule F (W ⧸ L) // ∃ A ∈ S, U = (A ⊔ L).map L.mkQ} := fun x ↦
    ⟨(x.1 ⊔ L).map L.mkQ, x.1, x.2, rfl⟩
  have hfib : ∀ U : {U : Submodule F (W ⧸ L) // ∃ A ∈ S, U = (A ⊔ L).map L.mkQ},
      Nat.card {x : S // f x = U} ≤ Nat.card F ^ 2 := by
    intro U
    obtain ⟨A₀, hA₀S, hA₀U⟩ := U.2
    set V : Submodule F W := A₀ ⊔ L
    have : Finite (Submodule F V) := finite_submodule_of_finite
    have hVdim : Module.finrank F V = 4 := by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq A₀ L
      change Module.finrank F ↥(A₀ ⊔ L) = 4
      rw [hSdim A₀ hA₀S, hL, hSinf A₀ hA₀S, hP] at hg
      omega
    have hLV : L ≤ V := le_sup_right
    have hPV : P ≤ V := hPL.trans hLV
    have hL' : Module.finrank F ↥(L.comap V.subtype) = 2 :=
      (finrank_comap_subtype_eq_of_le hLV).trans hL
    have hP' : Module.finrank F ↥(P.comap V.subtype) = 1 :=
      (finrank_comap_subtype_eq_of_le hPV).trans hP
    have hAV : ∀ x : {x : S // f x = U}, x.1.1 ≤ V := by
      intro x
      have hmap : (x.1.1 ⊔ L).map L.mkQ = (A₀ ⊔ L).map L.mkQ :=
        (congr_arg Subtype.val x.2).trans hA₀U
      have hsup : x.1.1 ⊔ L = V :=
        congr_arg Subtype.val ((Submodule.quotPointEquiv L).injective
          (a₁ := ⟨x.1.1 ⊔ L, le_sup_right⟩) (a₂ := ⟨V, le_sup_right⟩) hmap)
      exact hsup ▸ le_sup_left
    let g : {x : S // f x = U} →
        {b : Submodule F V //
          Module.finrank F b = Module.finrank F ↥(P.comap V.subtype) + 2 ∧
            b ⊓ L.comap V.subtype = P.comap V.subtype} := fun x ↦
      ⟨x.1.1.comap V.subtype, by
        refine ⟨?_, ?_⟩
        · rw [finrank_comap_subtype_eq_of_le (hAV x), hSdim x.1.1 x.1.2, hP']
        · rw [← Submodule.comap_inf, hSinf x.1.1 x.1.2]⟩
    have hginj : Function.Injective g := fun x y hxy ↦
      Subtype.ext (Subtype.ext (eq_of_comap_subtype_eq (hAV x) (hAV y)
        (Subtype.mk.inj hxy)))
    calc
      Nat.card {x : S // f x = U}
          ≤ Nat.card {b : Submodule F V //
              Module.finrank F b = Module.finrank F ↥(P.comap V.subtype) + 2 ∧
                b ⊓ L.comap V.subtype = P.comap V.subtype} :=
            Nat.card_le_card_of_injective g hginj
      _ = qBinom (Nat.card F) (Module.finrank F V - Module.finrank F ↥(L.comap V.subtype)) 2 *
            Nat.card F ^ ((Module.finrank F ↥(L.comap V.subtype) -
              Module.finrank F ↥(P.comap V.subtype)) * 2) :=
            Submodule.natCard_finrank_eq_add_and_inf_eq (L.comap V.subtype) (P.comap V.subtype)
              (Submodule.comap_mono hPL) 2
      _ = Nat.card F ^ 2 := by
            rw [hVdim, hL', hP']
            norm_num [qBinom_self]
  calc
    Nat.card S
        ≤ Nat.card {U : Submodule F (W ⧸ L) // ∃ A ∈ S, U = (A ⊔ L).map L.mkQ} * Nat.card F ^ 2 :=
          natCard_le_mul_of_fibers f (Nat.card F ^ 2) hfib
    _ = Nat.card F ^ 2 * Nat.card {U : Submodule F (W ⧸ L) | ∃ A ∈ S, U = (A ⊔ L).map L.mkQ} := by
          rw [mul_comm]; rfl

private theorem branch1_single_point_out_le
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hline : ∀ M : Submodule F W, Module.finrank F M = 2 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ M ≤ A} ≤ Nat.card F ^ 2 + Nat.card F + 1)
    {L P₀ P₁ A₁ : Submodule F W}
    (hP₀L : P₀ ≤ L) (hP₀ : Module.finrank F P₀ = 1)
    (hP₁L : P₁ ≤ L) (hP₁ : Module.finrank F P₁ = 1) (hne : P₀ ≠ P₁)
    (hA₁ : A₁ ∈ 𝒞) (hA₁inf : A₁ ⊓ L = P₁) :
    Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ A ⊓ L = P₀} ≤
      (Nat.card F ^ 2 + Nat.card F) * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have hP₁A₁ : P₁ ≤ A₁ := hA₁inf ▸ inf_le_left
  have hexQ : ∀ A : {A : Submodule F W // A ∈ 𝒞 ∧ A ⊓ L = P₀},
      ∃ Q : Submodule F W, (Q ≤ A₁ ∧ Module.finrank F Q = 1) ∧ Q ≠ P₁ ∧ Q ≤ A.1 := by
    intro A
    obtain ⟨Q, hQle, hQdim⟩ := Submodule.exists_le_and_finrank_eq (A.1 ⊓ A₁)
      (finrank_pos_of_not_disjoint (hinter A.1 A.2.1 A₁ hA₁))
    refine ⟨Q, ⟨hQle.trans inf_le_right, hQdim⟩, fun heq ↦ hne ?_, hQle.trans inf_le_left⟩
    have hP₁le : P₁ ≤ A.1 ⊓ L := le_inf (heq ▸ hQle.trans inf_le_left) hP₁L
    rw [A.2.2] at hP₁le
    exact (Submodule.eq_of_le_of_finrank_eq hP₁le (by omega)).symm
  let f : {A : Submodule F W // A ∈ 𝒞 ∧ A ⊓ L = P₀} →
      {Q : Submodule F W // (Q ≤ A₁ ∧ Module.finrank F Q = 1) ∧ Q ≠ P₁} := fun A ↦
    ⟨Classical.choose (hexQ A), (Classical.choose_spec (hexQ A)).1,
      (Classical.choose_spec (hexQ A)).2.1⟩
  have hfib : ∀ Q : {Q : Submodule F W // (Q ≤ A₁ ∧ Module.finrank F Q = 1) ∧ Q ≠ P₁},
      Nat.card {A // f A = Q} ≤ Nat.card F ^ 2 + Nat.card F + 1 := by
    intro Q
    have hnotQP₀ : ¬ Q.1 ≤ P₀ := by
      intro hle
      have hQeq : Q.1 = P₀ := Submodule.eq_of_le_of_finrank_eq hle (by omega)
      have hP₀le : P₀ ≤ A₁ ⊓ L := le_inf (hQeq ▸ Q.2.1.1) hP₀L
      rw [hA₁inf] at hP₀le
      exact hne (Submodule.eq_of_le_of_finrank_eq hP₀le (by omega))
    have hMdim : Module.finrank F ↥(P₀ ⊔ Q.1) = 2 := by
      rw [Submodule.finrank_sup_of_finrank_eq_one Q.2.1.2 hnotQP₀, hP₀]
    let g : {A // f A = Q} → {A : Submodule F W // A ∈ 𝒞 ∧ P₀ ⊔ Q.1 ≤ A} := fun x ↦
      ⟨x.1.1, x.1.2.1, sup_le (x.1.2.2.symm.le.trans inf_le_left)
        (by rw [← congr_arg Subtype.val x.2]; exact (Classical.choose_spec (hexQ x.1)).2.2)⟩
    have hginj : Function.Injective g := fun _ _ hxy ↦
      Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
    exact (Nat.card_le_card_of_injective g hginj).trans (hline (P₀ ⊔ Q.1) hMdim)
  have hle := natCard_le_mul_of_fibers f (Nat.card F ^ 2 + Nat.card F + 1) hfib
  have hQcard := natCard_subtype_ne (fun Q : Submodule F W ↦ Q ≤ A₁ ∧ Module.finrank F Q = 1)
    (x₀ := P₁) ⟨hP₁A₁, hP₁⟩
  rw [Submodule.natCard_le_and_finrank_eq A₁ 1, hdim A₁ hA₁, qBinom_three_one] at hQcard
  have hQeq : Nat.card {Q : Submodule F W // (Q ≤ A₁ ∧ Module.finrank F Q = 1) ∧ Q ≠ P₁} =
      Nat.card F ^ 2 + Nat.card F := by omega
  rwa [hQeq] at hle

private theorem branch2_hyp_planes_le
    (hW : Module.finrank F W = 6)
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    {L H P₁ P₂ Y₁ Y₂ Y₃ : Submodule F W}
    (hH : Module.finrank F H = 5) (hLH : L ≤ H)
    (hP₁ : Module.finrank F P₁ = 1) (hP₂ : Module.finrank F P₂ = 1)
    (hP₁L : P₁ ≤ L) (hP₂L : P₂ ≤ L) (hneP : P₁ ≠ P₂)
    (hY₁ : Y₁ ∈ 𝒞) (hY₂ : Y₂ ∈ 𝒞) (hY₃ : Y₃ ∈ 𝒞)
    (hY₁H : ¬ Y₁ ≤ H) (hY₂H : ¬ Y₂ ≤ H) (hY₃H : ¬ Y₃ ≤ H)
    (hY₁L : Y₁ ⊓ L = P₁) (hY₂L : Y₂ ⊓ L = P₁) (hY₃L : Y₃ ⊓ L = P₂)
    (hdisjB : Disjoint ((Y₁ ⊔ L).map L.mkQ) ((Y₂ ⊔ L).map L.mkQ)) :
    Nat.card {X : Submodule F W // X ∈ 𝒞 ∧ X ≤ H} ≤
      3 * Nat.card F ^ 3 + 2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  have : Finite (Submodule F W) := finite_submodule_of_finite
  set M₁ : Submodule F W := Y₁ ⊓ H
  set M₂ : Submodule F W := Y₂ ⊓ H
  set N₁ : Submodule F W := Y₃ ⊓ H
  have hdim_inf : ∀ Y : Submodule F W, Module.finrank F Y = 3 → ¬ Y ≤ H →
      Module.finrank F ↥(Y ⊓ H) = 2 := by
    intro Y hY hYH
    have hlt : H < Y ⊔ H := lt_of_le_of_ne le_sup_right fun heq ↦ hYH (heq ▸ le_sup_left)
    have hsup_gt : 5 < Module.finrank F ↥(Y ⊔ H) := hH ▸ Submodule.finrank_lt_finrank_of_lt hlt
    have hsup_le : Module.finrank F ↥(Y ⊔ H) ≤ 6 := hW ▸ Submodule.finrank_le (Y ⊔ H)
    have hg := Submodule.finrank_sup_add_finrank_inf_eq Y H
    omega
  have hM₁ : Module.finrank F M₁ = 2 := hdim_inf Y₁ (hdim Y₁ hY₁) hY₁H
  have hM₂ : Module.finrank F M₂ = 2 := hdim_inf Y₂ (hdim Y₂ hY₂) hY₂H
  have hN₁ : Module.finrank F N₁ = 2 := hdim_inf Y₃ (hdim Y₃ hY₃) hY₃H
  have hsup_inf : (Y₁ ⊔ L) ⊓ (Y₂ ⊔ L) = L :=
    (Submodule.disjoint_map_mkQ_iff le_sup_right le_sup_right).mp hdisjB
  have hinfM : M₁ ⊓ M₂ = P₁ := by
    refine le_antisymm ?_ (le_inf (le_inf (hY₁L ▸ inf_le_left) (hP₁L.trans hLH))
      (le_inf (hY₂L ▸ inf_le_left) (hP₁L.trans hLH)))
    have hleL : M₁ ⊓ M₂ ≤ L :=
      (inf_le_inf (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_left)).trans hsup_inf.le
    exact hY₁L ▸ le_inf (inf_le_left.trans inf_le_left) hleL
  have hnotP₁N : ¬ P₁ ≤ N₁ := by
    intro hle
    have hP₁P₂ : P₁ ≤ P₂ := hY₃L ▸ le_inf (hle.trans inf_le_left) hP₁L
    exact hneP (Submodule.eq_of_le_of_finrank_eq hP₁P₂ (by omega))
  have hnotNπ : ¬ N₁ ≤ M₁ ⊔ M₂ := by
    intro hle
    have hP₂N : P₂ ≤ N₁ := le_inf (hY₃L ▸ inf_le_left) (hP₂L.trans hLH)
    have hP₂ne : P₂ ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hP₂; omega
    obtain ⟨v, hvP₂, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP₂ne
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Submodule.mem_sup.mp (hle (hP₂N hvP₂))
    have hq0 : L.mkQ (m₁ + m₂) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (hP₂L hvP₂)
    have hqm : L.mkQ m₁ = L.mkQ (-m₂) := by
      rw [map_neg, eq_neg_iff_add_eq_zero, ← map_add, hq0]
    have hmemB : L.mkQ m₁ ∈ (Y₁ ⊔ L).map L.mkQ ⊓ (Y₂ ⊔ L).map L.mkQ :=
      ⟨Submodule.mem_map_of_mem (Submodule.mem_sup_left hm₁.1),
        hqm ▸ Submodule.mem_map_of_mem (Submodule.mem_sup_left (neg_mem hm₂.1))⟩
    have hm₁L : m₁ ∈ L := by
      have : L.mkQ m₁ = 0 := hdisjB.le_bot hmemB
      rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at this
    have hm₂L : m₂ ∈ L := by
      have h1 : L.mkQ m₁ = 0 := hdisjB.le_bot hmemB
      have h2 : L.mkQ m₂ = 0 := by rw [map_add, h1, zero_add] at hq0; exact hq0
      rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at h2
    have hm₁P₁ : m₁ ∈ P₁ := hY₁L ▸ ⟨hm₁.1, hm₁L⟩
    have hm₂P₁ : m₂ ∈ P₁ := hY₂L ▸ ⟨hm₂.1, hm₂L⟩
    have hvP₁ : m₁ + m₂ ∈ P₁ := add_mem hm₁P₁ hm₂P₁
    have hdisjP : Disjoint P₁ P₂ := Submodule.disjoint_of_finrank_eq_one_of_not_le hP₂
      fun hle' ↦ hneP (Submodule.eq_of_le_of_finrank_eq hle' (by omega)).symm
    exact hv0 (hdisjP.le_bot ⟨hvP₁, hvP₂⟩)
  have hsub : ∀ X : Submodule F W, X ∈ 𝒞 ∧ X ≤ H →
      Module.finrank F X = 3 ∧ X ≤ H ∧
        ¬ Disjoint X M₁ ∧ ¬ Disjoint X M₂ ∧ ¬ Disjoint X N₁ := by
    intro X ⟨hX𝒞, hXH⟩
    have hnd : ∀ Y : Submodule F W, Y ∈ 𝒞 → ¬ Disjoint X (Y ⊓ H) := by
      intro Y hY hd
      apply hinter X hX𝒞 Y hY
      rw [disjoint_iff] at hd ⊢
      rwa [← inf_assoc, inf_comm X Y, inf_assoc, inf_eq_left.mpr hXH, inf_comm] at hd
    exact ⟨hdim X hX𝒞, hXH, hnd Y₁ hY₁, hnd Y₂ hY₂, hnd Y₃ hY₃⟩
  exact (natCard_subtype_le_of_imp hsub).trans
    (natCard_planes_in_hyperplane_meeting_three_lines_le hH inf_le_right inf_le_right inf_le_right
      hM₁ hM₂ hN₁ hP₁ hinfM hnotP₁N hnotNπ)

private theorem branch4_bound
    (hW : Module.finrank F W = 6)
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hline : ∀ M : Submodule F W, Module.finrank F M = 2 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ M ≤ A} ≤ Nat.card F ^ 2 + Nat.card F + 1)
    (hhyp : ∀ H : Submodule F W, Module.finrank F H = 5 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ H} ≤ (Nat.card F ^ 2 + Nat.card F + 1) ^ 2)
    {H S₀ : Submodule F W} (hH : Module.finrank F H = 5) (hS₀ : Module.finrank F S₀ = 3)
    (hout : ∀ A ∈ 𝒞, ¬ A ≤ H → Module.finrank F ↥(A ⊓ S₀) = 2) :
    Nat.card 𝒞 ≤
      Nat.card F ^ 5 + 2 * Nat.card F ^ 4 + 3 * Nat.card F ^ 3 +
        2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  classical
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have hq : 2 ≤ Nat.card F := two_le_natCard_divisionRing
  by_cases h4a : ∀ X ∈ 𝒞, X ≤ H → 2 ≤ Module.finrank F ↥(X ⊓ S₀)
  · have hge2 : ∀ X ∈ 𝒞, 2 ≤ Module.finrank F ↥(X ⊓ S₀) := fun X hX ↦
      if hXH : X ≤ H then h4a X hX hXH else (hout X hX hXH).ge
    change Nat.card {X : Submodule F W // X ∈ 𝒞} ≤ _
    rw [natCard_subtype_split (fun X ↦ X ∈ 𝒞) (fun X ↦ X = S₀)]
    have h1 : Nat.card {X : Submodule F W // X ∈ 𝒞 ∧ X = S₀} ≤ 1 :=
      natCard_subtype_le_one fun _ _ h₁ h₂ ↦ h₁.2.trans h₂.2.symm
    let f : {X : Submodule F W // X ∈ 𝒞 ∧ ¬ X = S₀} →
        {M : Submodule F W // M ≤ S₀ ∧ Module.finrank F M = 2} := fun x ↦
      ⟨x.1 ⊓ S₀, inf_le_right, by
        have hlt : x.1 ⊓ S₀ < S₀ := lt_of_le_of_ne inf_le_right fun heq ↦
          x.2.2 (Submodule.eq_of_le_of_finrank_eq (heq.symm.le.trans inf_le_left)
            (by rw [hS₀, hdim x.1 x.2.1])).symm
        have hlt3 : Module.finrank F ↥(x.1 ⊓ S₀) < 3 := hS₀ ▸ Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := hge2 x.1 x.2.1
        omega⟩
    have hfib : ∀ M : {M : Submodule F W // M ≤ S₀ ∧ Module.finrank F M = 2},
        Nat.card {x // f x = M} ≤ Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F := by
      intro M
      let g : {x // f x = M} →
          {X : Submodule F W // (M.1 ≤ X ∧ Module.finrank F X = 3) ∧ X ≠ S₀} := fun x ↦
        ⟨x.1.1, ⟨by rw [← congr_arg Subtype.val x.2]; exact inf_le_left,
          hdim x.1.1 x.1.2.1⟩, x.1.2.2⟩
      have hginj : Function.Injective g := fun _ _ hxy ↦
        Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
      exact (Nat.card_le_card_of_injective g hginj).trans
        (le_of_eq (natCard_planes_through_line_ne hW M.2.2 hS₀ M.2.1))
    have h2 := natCard_le_mul_of_fibers f (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F) hfib
    rw [Submodule.natCard_le_and_finrank_eq S₀ 2, hS₀, qBinom_three_two] at h2
    have hring : 1 + (Nat.card F ^ 2 + Nat.card F + 1) *
        (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F) =
      Nat.card F ^ 5 + 2 * Nat.card F ^ 4 + 3 * Nat.card F ^ 3 +
        2 * Nat.card F ^ 2 + Nat.card F + 1 := by ring
    omega
  · push Not at h4a
    obtain ⟨X₀, hX₀, hX₀H, hX₀lt⟩ := h4a
    change Nat.card {X : Submodule F W // X ∈ 𝒞} ≤ _
    rw [natCard_subtype_split (fun X ↦ X ∈ 𝒞) (fun X ↦ X ≤ H)]
    have hHcard := hhyp H hH
    have hout_le : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H} ≤
        (Nat.card F ^ 2 + Nat.card F + 1) ^ 2 := by
      by_cases h0 : Module.finrank F ↥(X₀ ⊓ S₀) = 0
      · have hdisjX₀ : Disjoint S₀ X₀ :=
          (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h0)).symm
        let g : {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H} →
            {M : Submodule F W // M ≤ S₀ ∧ Module.finrank F M = 2} ×
              {Q : Submodule F W // Q ≤ X₀ ∧ Module.finrank F Q = 1} := fun x ↦
          (⟨x.1 ⊓ S₀, inf_le_right, hout x.1 x.2.1 x.2.2⟩,
            ⟨x.1 ⊓ X₀, inf_le_right,
              (finrank_inf_eq_one_and_sup_eq (hdim x.1 x.2.1) (hout x.1 x.2.1 x.2.2)
                inf_le_left (hdisjX₀.mono_left inf_le_right) (hinter x.1 x.2.1 X₀ hX₀)).1⟩)
        have hginj : Function.Injective g := by
          intro x y hxy
          have hM : x.1 ⊓ S₀ = y.1 ⊓ S₀ := congr_arg (fun p ↦ p.1.1) hxy
          have hQ : x.1 ⊓ X₀ = y.1 ⊓ X₀ := congr_arg (fun p ↦ p.2.1) hxy
          have hx := (finrank_inf_eq_one_and_sup_eq (hdim x.1 x.2.1) (hout x.1 x.2.1 x.2.2)
            inf_le_left (hdisjX₀.mono_left inf_le_right) (hinter x.1 x.2.1 X₀ hX₀)).2
          have hy := (finrank_inf_eq_one_and_sup_eq (hdim y.1 y.2.1) (hout y.1 y.2.1 y.2.2)
            inf_le_left (hdisjX₀.mono_left inf_le_right) (hinter y.1 y.2.1 X₀ hX₀)).2
          exact Subtype.ext (hx.symm.trans (by rw [hM, hQ, hy]))
        calc
          Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H}
              ≤ Nat.card ({M : Submodule F W // M ≤ S₀ ∧ Module.finrank F M = 2} ×
                  {Q : Submodule F W // Q ≤ X₀ ∧ Module.finrank F Q = 1}) :=
                Nat.card_le_card_of_injective g hginj
          _ = (Nat.card F ^ 2 + Nat.card F + 1) ^ 2 := by
                rw [Nat.card_prod, Submodule.natCard_le_and_finrank_eq S₀ 2,
                  Submodule.natCard_le_and_finrank_eq X₀ 1, hS₀, hdim X₀ hX₀,
                  qBinom_three_two, qBinom_three_one]; ring
      · set Q₀ : Submodule F W := X₀ ⊓ S₀
        have hQ₀ : Module.finrank F Q₀ = 1 := by omega
        have hQ₀X₀ : Q₀ ≤ X₀ := inf_le_left
        have hQ₀S₀ : Q₀ ≤ S₀ := inf_le_right
        rw [natCard_subtype_split _ (fun A ↦ Q₀ ≤ A)]
        have hpart1 : Nat.card {A : Submodule F W // (A ∈ 𝒞 ∧ ¬ A ≤ H) ∧ Q₀ ≤ A} ≤
            (Nat.card F + 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
          let f : {A : Submodule F W // (A ∈ 𝒞 ∧ ¬ A ≤ H) ∧ Q₀ ≤ A} →
              {M : Submodule F W // (M ≤ S₀ ∧ Module.finrank F M = 2) ∧ Q₀ ≤ M} := fun x ↦
            ⟨x.1 ⊓ S₀, ⟨inf_le_right, hout x.1 x.2.1.1 x.2.1.2⟩, le_inf x.2.2 hQ₀S₀⟩
          have hfib : ∀ M : {M : Submodule F W // (M ≤ S₀ ∧ Module.finrank F M = 2) ∧ Q₀ ≤ M},
              Nat.card {x // f x = M} ≤ Nat.card F ^ 2 + Nat.card F + 1 := by
            intro M
            let g : {x // f x = M} → {A : Submodule F W // A ∈ 𝒞 ∧ M.1 ≤ A} := fun x ↦
              ⟨x.1.1, x.1.2.1.1, by rw [← congr_arg Subtype.val x.2]; exact inf_le_left⟩
            have hginj : Function.Injective g := fun _ _ hxy ↦
              Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
            exact (Nat.card_le_card_of_injective g hginj).trans (hline M.1 M.2.1.2)
          have hle := natCard_le_mul_of_fibers f (Nat.card F ^ 2 + Nat.card F + 1) hfib
          rwa [natCard_lines_in_plane_through_point hS₀ hQ₀ hQ₀S₀] at hle
        have hpart2 : Nat.card {A : Submodule F W // (A ∈ 𝒞 ∧ ¬ A ≤ H) ∧ ¬ Q₀ ≤ A} ≤
            Nat.card F ^ 2 * (Nat.card F ^ 2 + Nat.card F) := by
          have hdisjMX₀ : ∀ A : {A : Submodule F W // (A ∈ 𝒞 ∧ ¬ A ≤ H) ∧ ¬ Q₀ ≤ A},
              Disjoint (A.1 ⊓ S₀) X₀ := by
            intro A
            have hnotQ : ¬ Q₀ ≤ A.1 ⊓ S₀ := fun hle ↦ A.2.2 (hle.trans inf_le_left)
            have hd := Submodule.disjoint_of_finrank_eq_one_of_not_le hQ₀ hnotQ
            rw [disjoint_iff] at hd ⊢
            calc
              (A.1 ⊓ S₀) ⊓ X₀ = (A.1 ⊓ S₀) ⊓ (X₀ ⊓ S₀) :=
                le_antisymm
                  (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
                  (inf_le_inf_left _ inf_le_left)
              _ = ⊥ := hd
          let g : {A : Submodule F W // (A ∈ 𝒞 ∧ ¬ A ≤ H) ∧ ¬ Q₀ ≤ A} →
              {M : Submodule F W // (M ≤ S₀ ∧ Module.finrank F M = 2) ∧ ¬ Q₀ ≤ M} ×
                {Q : Submodule F W // (Q ≤ X₀ ∧ Module.finrank F Q = 1) ∧ Q ≠ Q₀} := fun x ↦
            (⟨x.1 ⊓ S₀, ⟨inf_le_right, hout x.1 x.2.1.1 x.2.1.2⟩,
                fun hle ↦ x.2.2 (hle.trans inf_le_left)⟩,
              ⟨x.1 ⊓ X₀,
                ⟨inf_le_right,
                  (finrank_inf_eq_one_and_sup_eq (hdim x.1 x.2.1.1) (hout x.1 x.2.1.1 x.2.1.2)
                    inf_le_left (hdisjMX₀ x) (hinter x.1 x.2.1.1 X₀ hX₀)).1⟩,
                fun heq ↦ x.2.2 (heq.symm.le.trans inf_le_left)⟩)
          have hginj : Function.Injective g := by
            intro x y hxy
            have hM : x.1 ⊓ S₀ = y.1 ⊓ S₀ := congr_arg (fun p ↦ p.1.1) hxy
            have hQ : x.1 ⊓ X₀ = y.1 ⊓ X₀ := congr_arg (fun p ↦ p.2.1) hxy
            have hx := (finrank_inf_eq_one_and_sup_eq (hdim x.1 x.2.1.1) (hout x.1 x.2.1.1 x.2.1.2)
              inf_le_left (hdisjMX₀ x) (hinter x.1 x.2.1.1 X₀ hX₀)).2
            have hy := (finrank_inf_eq_one_and_sup_eq (hdim y.1 y.2.1.1) (hout y.1 y.2.1.1 y.2.1.2)
              inf_le_left (hdisjMX₀ y) (hinter y.1 y.2.1.1 X₀ hX₀)).2
            exact Subtype.ext (hx.symm.trans (by rw [hM, hQ, hy]))
          have hQcard := natCard_subtype_ne
            (fun Q : Submodule F W ↦ Q ≤ X₀ ∧ Module.finrank F Q = 1) (x₀ := Q₀) ⟨hQ₀X₀, hQ₀⟩
          rw [Submodule.natCard_le_and_finrank_eq X₀ 1, hdim X₀ hX₀, qBinom_three_one] at hQcard
          have hQeq : Nat.card {Q : Submodule F W // (Q ≤ X₀ ∧ Module.finrank F Q = 1) ∧ Q ≠ Q₀} =
              Nat.card F ^ 2 + Nat.card F := by omega
          calc
            Nat.card {A : Submodule F W // (A ∈ 𝒞 ∧ ¬ A ≤ H) ∧ ¬ Q₀ ≤ A}
                ≤ Nat.card ({M : Submodule F W // (M ≤ S₀ ∧ Module.finrank F M = 2) ∧ ¬ Q₀ ≤ M} ×
                    {Q : Submodule F W // (Q ≤ X₀ ∧ Module.finrank F Q = 1) ∧ Q ≠ Q₀}) :=
                  Nat.card_le_card_of_injective g hginj
            _ = Nat.card F ^ 2 * (Nat.card F ^ 2 + Nat.card F) := by
                  rw [Nat.card_prod, natCard_lines_in_plane_avoiding_point hS₀ hQ₀ hQ₀S₀, hQeq]
        have hring : (Nat.card F ^ 2 + Nat.card F + 1) ^ 2 =
            (Nat.card F + 1) * (Nat.card F ^ 2 + Nat.card F + 1) +
              Nat.card F ^ 2 * (Nat.card F ^ 2 + Nat.card F) + Nat.card F ^ 2 := by ring
        omega
    have hbbs := two_mul_plane_sq_le_bbsBound hq
    omega

/-- **Line--hyperplane span bound in $\mathrm{PG}(5, q)$**: Let $\mathcal{C}$ be a pairwise
intersecting family of $3$-dimensional subspaces in a $6$-dimensional vector space $W$ over a
finite division ring $F$ of cardinality $q$, satisfying the local line, point, and hyperplane
degree bounds. If there exist a $2$-dimensional subspace $L$ and a $5$-dimensional subspace $H$
with $L \le H$ such that every $A \in \mathcal{C}$ containing $L$ or disjoint from $L$ lies inside
$H$, then $|\mathcal{C}| \le q^5 + 2q^4 + 3q^3 + 2q^2 + q + 1$. -/
theorem natCard_planes_le_of_line_hyperplane_span
    (hW : Module.finrank F W = 6)
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hline : ∀ L : Submodule F W, Module.finrank F L = 2 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} ≤ Nat.card F ^ 2 + Nat.card F + 1)
    (hpoint : ∀ P : Submodule F W, Module.finrank F P = 1 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤ (Nat.card F ^ 2 + Nat.card F + 1) ^ 2)
    (hhyp : ∀ H : Submodule F W, Module.finrank F H = 5 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ H} ≤ (Nat.card F ^ 2 + Nat.card F + 1) ^ 2)
    {L H : Submodule F W} (hL : Module.finrank F L = 2) (hH : Module.finrank F H = 5)
    (hLH : L ≤ H)
    (hL_in_H : ∀ A ∈ 𝒞, L ≤ A → A ≤ H)
    (hdisj_in_H : ∀ B ∈ 𝒞, Disjoint B L → B ≤ H) :
    Nat.card 𝒞 ≤
      Nat.card F ^ 5 + 2 * Nat.card F ^ 4 + 3 * Nat.card F ^ 3 +
        2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  classical
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have : Finite (Submodule F (W ⧸ L)) := finite_submodule_of_finite
  have hq : 2 ≤ Nat.card F := two_le_natCard_divisionRing
  have hbbs := two_mul_plane_sq_le_bbsBound hq
  have hHcard := hhyp H hH
  have hsplit_𝒞 : Nat.card 𝒞 =
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ H} +
        Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H} :=
    natCard_subtype_split (fun A ↦ A ∈ 𝒞) (fun A ↦ A ≤ H)
  have hout_inf1 : ∀ A ∈ 𝒞, ¬ A ≤ H → Module.finrank F ↥(A ⊓ L) = 1 := by
    intro A hA hAH
    have hnd : ¬ Disjoint A L := fun hd ↦ hAH (hdisj_in_H A hA hd)
    have hpos := finrank_pos_of_not_disjoint hnd
    have hlt : A ⊓ L < L := lt_of_le_of_ne inf_le_right fun heq ↦
      hAH (hL_in_H A hA (heq ▸ inf_le_left))
    have hlt2 : Module.finrank F ↥(A ⊓ L) < 2 := hL ▸ Submodule.finrank_lt_finrank_of_lt hlt
    omega
  let ι := {P : Submodule F W // P ≤ L ∧ Module.finrank F P = 1}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hι : Fintype.card ι = Nat.card F + 1 := by
    rw [← Nat.card_eq_fintype_card, Submodule.natCard_le_and_finrank_eq L 1, hL, qBinom_two_one]
  set 𝒞_out : ι → Set (Submodule F W) := fun P ↦ {A | (A ∈ 𝒞 ∧ ¬ A ≤ H) ∧ A ⊓ L = P.1}
  set 𝒢 : ι → Set (Submodule F (W ⧸ L)) := fun P ↦
    {U | ∃ A ∈ 𝒞_out P, U = (A ⊔ L).map L.mkQ}
  have hout_sum : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H} =
      ∑ P : ι, Nat.card (𝒞_out P) := by
    let proj : {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H} → ι := fun A ↦
      ⟨A.1 ⊓ L, inf_le_right, hout_inf1 A.1 A.2.1 A.2.2⟩
    rw [natCard_eq_sum_fibers proj]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    let e : {A : {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H} // proj A = P} ≃ 𝒞_out P :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, congr_arg Subtype.val x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Nat.card_congr e
  have hfib_le : ∀ P : ι, Nat.card (𝒞_out P) ≤ Nat.card F ^ 2 * Nat.card (𝒢 P) := fun P ↦
    natCard_out_fiber_le hL P.2.1 P.2.2 (𝒞_out P) (fun A hA ↦ hdim A hA.1.1) (fun _ hA ↦ hA.2)
  have hWquot4 : Module.finrank F (W ⧸ L) = 4 := by
    have h := L.finrank_quotient_add_finrank
    rw [hW, hL] at h
    omega
  set H' : Submodule F (W ⧸ L) := H.map L.mkQ
  have hH' : Module.finrank F H' = 3 := by
    rw [Submodule.finrank_map_mkQ_eq hLH, hH, hL]
  have h𝒢dim : ∀ P, ∀ U ∈ 𝒢 P, Module.finrank F U = 2 := by
    rintro P U ⟨A, hA, rfl⟩
    have hsup4 : Module.finrank F ↥(A ⊔ L) = 4 := by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq A L
      rw [hdim A hA.1.1, hL, hA.2, P.2.2] at hg
      omega
    rw [Submodule.finrank_map_mkQ_eq le_sup_right, hsup4, hL]
  have h𝒢avoid : ∀ P, ∀ U ∈ 𝒢 P, ¬ U ≤ H' := by
    rintro P U ⟨A, hA, rfl⟩ hle
    exact hA.1.2 (le_sup_left.trans (le_of_map_mkQ_le le_sup_right hLH hle))
  have h𝒢cross : ∀ P₁ P₂, P₁ ≠ P₂ → ∀ U₁ ∈ 𝒢 P₁, ∀ U₂ ∈ 𝒢 P₂, ¬ Disjoint U₁ U₂ := by
    rintro P₁ P₂ hne U₁ ⟨A₁, hA₁, rfl⟩ U₂ ⟨A₂, hA₂, rfl⟩ hdisj
    have hne_inf : A₁ ⊓ A₂ ≠ ⊥ := fun hb ↦ hinter A₁ hA₁.1.1 A₂ hA₂.1.1 (disjoint_iff.mpr hb)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_inf
    have hqv : L.mkQ v ∈ (A₁ ⊔ L).map L.mkQ ⊓ (A₂ ⊔ L).map L.mkQ :=
      ⟨Submodule.mem_map_of_mem (Submodule.mem_sup_left hv.1),
        Submodule.mem_map_of_mem (Submodule.mem_sup_left hv.2)⟩
    have hvL : v ∈ L := by
      have h0 : L.mkQ v = 0 := hdisj.le_bot hqv
      rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at h0
    have hvP₁ : v ∈ P₁.1 := hA₁.2 ▸ ⟨hv.1, hvL⟩
    have hvP₂ : v ∈ P₂.1 := hA₂.2 ▸ ⟨hv.2, hvL⟩
    have hnotle : ¬ P₂.1 ≤ P₁.1 := fun hle ↦
      hne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (by rw [P₁.2.2, P₂.2.2])).symm)
    exact hv0 ((Submodule.disjoint_of_finrank_eq_one_of_not_le P₂.2.2 hnotle).le_bot ⟨hvP₁, hvP₂⟩)
  by_cases hne2 : ∃ P₁ P₂ : ι, P₁ ≠ P₂ ∧ (𝒢 P₁).Nonempty ∧ (𝒢 P₂).Nonempty
  · rcases crossIntersecting_lines_avoiding_plane_cases hWquot4 hι hH' h𝒢dim h𝒢avoid h𝒢cross hne2
      with ⟨P₀, M', hbr1⟩ | ⟨P₁, B₁, B₂, hB₁, hB₂, hdisjB, hG1, hGrest⟩ | hbr3 |
        ⟨R, hR, hbr4⟩ | ⟨K', hK', hbr5⟩
    · -- Branch 1: all `𝒢 P` for `P ≠ P₀` lie inside `{M'}`
      have hrest : ∑ P ∈ Finset.univ.erase P₀, Nat.card (𝒞_out P) ≤ Nat.card F ^ 3 := by
        calc
          ∑ P ∈ Finset.univ.erase P₀, Nat.card (𝒞_out P)
              ≤ ∑ P ∈ Finset.univ.erase P₀, Nat.card F ^ 2 := by
                refine Finset.sum_le_sum fun P hP ↦ ?_
                have hPne : P ≠ P₀ := (Finset.mem_erase.mp hP).1
                have hcard1 : Nat.card (𝒢 P) ≤ 1 :=
                  natCard_subtype_le_one fun a b ha hb ↦
                    (hbr1 P hPne ha).trans (hbr1 P hPne hb).symm
                exact (hfib_le P).trans ((Nat.mul_le_mul_left _ hcard1).trans (by simp))
          _ = (Finset.univ.erase P₀).card * Nat.card F ^ 2 := by simp
          _ = Nat.card F ^ 3 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ P₀), Finset.card_univ, hι]
                simp [pow_succ, mul_comm]
      have hex_other : ∃ P₁ : ι, P₁ ≠ P₀ ∧ (𝒞_out P₁).Nonempty := by
        obtain ⟨j₁, j₂, hjne, ⟨U₁, A₁, hA₁, -⟩, ⟨U₂, A₂, hA₂, -⟩⟩ := hne2
        by_cases h1 : j₁ = P₀
        · exact ⟨j₂, fun h ↦ hjne (h1.trans h.symm), A₂, hA₂⟩
        · exact ⟨j₁, h1, A₁, hA₁⟩
      obtain ⟨P₁, hP₁ne, A₁, hA₁⟩ := hex_other
      have hP₀_le : Nat.card (𝒞_out P₀) ≤
          (Nat.card F ^ 2 + Nat.card F) * (Nat.card F ^ 2 + Nat.card F + 1) := by
        have hsub : Nat.card (𝒞_out P₀) ≤
            Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ A ⊓ L = P₀.1} :=
          natCard_subtype_le_of_imp fun _ hA ↦ ⟨hA.1.1, hA.2⟩
        exact hsub.trans (branch1_single_point_out_le hdim hinter hline P₀.2.1 P₀.2.2
          P₁.2.1 P₁.2.2 (fun h ↦ hP₁ne (Subtype.ext h.symm)) hA₁.1.1 hA₁.2)
      rw [hsplit_𝒞, hout_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ P₀)]
      have harith := branch1_arith hq
      omega
    · -- Branch 2: disjoint pair `B₁, B₂ ∈ 𝒢 P₁` with `|𝒢 P₁| ≤ 2q² + q`, `|𝒢 P| ≤ q + 1`
      obtain ⟨Y₁, hY₁, rfl⟩ := hB₁
      obtain ⟨Y₂, hY₂, rfl⟩ := hB₂
      have hex_other : ∃ P₂ : ι, P₂ ≠ P₁ ∧ (𝒞_out P₂).Nonempty := by
        obtain ⟨j₁, j₂, hjne, ⟨U₁, A₁, hA₁, -⟩, ⟨U₂, A₂, hA₂, -⟩⟩ := hne2
        by_cases h1 : j₁ = P₁
        · exact ⟨j₂, fun h ↦ hjne (h1.trans h.symm), A₂, hA₂⟩
        · exact ⟨j₁, h1, A₁, hA₁⟩
      obtain ⟨P₂, hP₂ne, Y₃, hY₃⟩ := hex_other
      have hH_three := branch2_hyp_planes_le hW hdim hinter hH hLH P₁.2.2 P₂.2.2 P₁.2.1 P₂.2.1
        (fun h ↦ hP₂ne (Subtype.ext h.symm)) hY₁.1.1 hY₂.1.1 hY₃.1.1
        hY₁.1.2 hY₂.1.2 hY₃.1.2 hY₁.2 hY₂.2 hY₃.2 hdisjB
      have hP₁_out : Nat.card (𝒞_out P₁) ≤ 2 * Nat.card F ^ 4 + Nat.card F ^ 3 := by
        have h1 := (hfib_le P₁).trans (Nat.mul_le_mul_left (Nat.card F ^ 2) hG1)
        have h2 : Nat.card F ^ 2 * (2 * Nat.card F ^ 2 + Nat.card F) =
            2 * Nat.card F ^ 4 + Nat.card F ^ 3 := by ring
        omega
      have hrest : ∑ P ∈ Finset.univ.erase P₁, Nat.card (𝒞_out P) ≤
          Nat.card F ^ 4 + Nat.card F ^ 3 := by
        calc
          ∑ P ∈ Finset.univ.erase P₁, Nat.card (𝒞_out P)
              ≤ ∑ _P ∈ Finset.univ.erase P₁, (Nat.card F ^ 2 * (Nat.card F + 1)) :=
                Finset.sum_le_sum fun P hP ↦
                  (hfib_le P).trans (Nat.mul_le_mul_left _ (hGrest P (Finset.mem_erase.mp hP).1))
          _ = (Finset.univ.erase P₁).card * (Nat.card F ^ 2 * (Nat.card F + 1)) := by simp
          _ = Nat.card F ^ 4 + Nat.card F ^ 3 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ P₁), Finset.card_univ, hι]
                simp only [add_tsub_cancel_right]
                ring
      rw [hsplit_𝒞, hout_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ P₁)]
      have harith := branch2_arith hq
      omega
    · -- Branch 3: `∑ P, |𝒢 P| ≤ max ((q + 1)² + 2) (6q)`
      have hout_le : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H} ≤
          Nat.card F ^ 2 * max ((Nat.card F + 1) ^ 2 + 2) (6 * Nat.card F) := by
        calc
          Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H}
              = ∑ P : ι, Nat.card (𝒞_out P) := hout_sum
          _ ≤ ∑ P : ι, Nat.card F ^ 2 * Nat.card (𝒢 P) := Finset.sum_le_sum fun P _ ↦ hfib_le P
          _ = Nat.card F ^ 2 * ∑ P : ι, Nat.card (𝒢 P) := (Finset.mul_sum ..).symm
          _ ≤ Nat.card F ^ 2 * max ((Nat.card F + 1) ^ 2 + 2) (6 * Nat.card F) :=
                Nat.mul_le_mul_left _ hbr3
      rw [hsplit_𝒞]
      rcases le_total ((Nat.card F + 1) ^ 2 + 2) (6 * Nat.card F) with hle | hle
      · rw [max_eq_right hle] at hout_le
        have harith := branch3_arith_right hq
        omega
      · rw [max_eq_left hle] at hout_le
        have harith := branch3_arith_left hq
        omega
    · -- Branch 4: common point `R ≤ U` for all `U ∈ 𝒢 P`
      set S₀ : Submodule F W := R.comap L.mkQ
      have hLS₀ : L ≤ S₀ := Submodule.ker_mkQ L ▸ Submodule.comap_mono bot_le
      have hS₀map : S₀.map L.mkQ = R := (Submodule.quotPointEquiv L).apply_symm_apply R
      have hS₀dim : Module.finrank F S₀ = 3 := by
        have h := Submodule.finrank_map_mkQ_eq hLS₀
        rw [hS₀map, hR, hL] at h
        have hle2 : 2 ≤ Module.finrank F S₀ := hL ▸ Submodule.finrank_mono hLS₀
        omega
      have hout_S₀ : ∀ A ∈ 𝒞, ¬ A ≤ H → Module.finrank F ↥(A ⊓ S₀) = 2 := by
        intro A hA hAH
        let P : ι := ⟨A ⊓ L, inf_le_right, hout_inf1 A hA hAH⟩
        have hRA : R ≤ (A ⊔ L).map L.mkQ := hbr4 P ((A ⊔ L).map L.mkQ) ⟨A, ⟨⟨hA, hAH⟩, rfl⟩, rfl⟩
        have hS₀le : S₀ ≤ A ⊔ L := le_of_map_mkQ_le hLS₀ le_sup_right (hS₀map.symm ▸ hRA)
        have hsup4 : Module.finrank F ↥(A ⊔ L) = 4 := by
          have hg := Submodule.finrank_sup_add_finrank_inf_eq A L
          rw [hdim A hA, hL, hout_inf1 A hA hAH] at hg
          omega
        have hsup_le : Module.finrank F ↥(A ⊔ S₀) ≤ 4 :=
          hsup4 ▸ Submodule.finrank_mono (sup_le le_sup_left hS₀le)
        have hg := Submodule.finrank_sup_add_finrank_inf_eq A S₀
        rw [hdim A hA, hS₀dim] at hg
        have hlt : A ⊓ S₀ < S₀ := lt_of_le_of_ne inf_le_right fun heq ↦
          hAH (hL_in_H A hA (hLS₀.trans (by rw [← heq]; exact inf_le_left)))
        have hlt3 : Module.finrank F ↥(A ⊓ S₀) < 3 :=
          hS₀dim ▸ Submodule.finrank_lt_finrank_of_lt hlt
        omega
      exact branch4_bound hW hdim hinter hline hhyp hH hS₀dim hout_S₀
    · -- Branch 5: common plane `U ≤ K'` for all `U ∈ 𝒢 P`
      set K : Submodule F W := K'.comap L.mkQ
      have hLK : L ≤ K := Submodule.ker_mkQ L ▸ Submodule.comap_mono bot_le
      have hKmap : K.map L.mkQ = K' := (Submodule.quotPointEquiv L).apply_symm_apply K'
      have hKdim : Module.finrank F K = 5 := by
        have h := Submodule.finrank_map_mkQ_eq hLK
        rw [hKmap, hK', hL] at h
        have hle2 : 2 ≤ Module.finrank F K := hL ▸ Submodule.finrank_mono hLK
        omega
      have hout_K : ∀ A : Submodule F W, A ∈ 𝒞 ∧ ¬ A ≤ H → A ∈ 𝒞 ∧ A ≤ K := by
        intro A ⟨hA, hAH⟩
        let P : ι := ⟨A ⊓ L, inf_le_right, hout_inf1 A hA hAH⟩
        have hAK' : (A ⊔ L).map L.mkQ ≤ K' := hbr5 P ((A ⊔ L).map L.mkQ) ⟨A, ⟨⟨hA, hAH⟩, rfl⟩, rfl⟩
        have hsupK : A ⊔ L ≤ K := le_of_map_mkQ_le le_sup_right hLK (hKmap.symm ▸ hAK')
        exact ⟨hA, le_sup_left.trans hsupK⟩
      have hout_le : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H} ≤
          (Nat.card F ^ 2 + Nat.card F + 1) ^ 2 :=
        (natCard_subtype_le_of_imp hout_K).trans (hhyp K hKdim)
      omega
  · -- Case 0: at most one `P₀` has `(𝒢 P₀).Nonempty`
    have hout_le : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H} ≤
        (Nat.card F ^ 2 + Nat.card F + 1) ^ 2 := by
      by_cases hex : ∃ P₀ : ι, (𝒞_out P₀).Nonempty
      · obtain ⟨P₀, A₀, hA₀⟩ := hex
        have hall : ∀ A : Submodule F W, A ∈ 𝒞 ∧ ¬ A ≤ H → A ∈ 𝒞 ∧ P₀.1 ≤ A := by
          intro A ⟨hA, hAH⟩
          let P : ι := ⟨A ⊓ L, inf_le_right, hout_inf1 A hA hAH⟩
          have hPeq : P = P₀ := by
            by_contra hneP
            exact hne2 ⟨P, P₀, hneP, ⟨(A ⊔ L).map L.mkQ, A, ⟨⟨hA, hAH⟩, rfl⟩, rfl⟩,
              ⟨(A₀ ⊔ L).map L.mkQ, A₀, hA₀, rfl⟩⟩
          exact ⟨hA, by rw [← congr_arg Subtype.val hPeq]; exact inf_le_left⟩
        exact (natCard_subtype_le_of_imp hall).trans (hpoint P₀.1 P₀.2.2)
      · push Not at hex
        have : IsEmpty {A : Submodule F W // A ∈ 𝒞 ∧ ¬ A ≤ H} := ⟨fun A ↦ by
          let P : ι := ⟨A.1 ⊓ L, inf_le_right, hout_inf1 A.1 A.2.1 A.2.2⟩
          have hmem : A.1 ∈ 𝒞_out P := ⟨A.2, rfl⟩
          rw [hex P] at hmem
          exact hmem⟩
        simp
    omega

end PaperLib.Combinatorics.SetFamily
