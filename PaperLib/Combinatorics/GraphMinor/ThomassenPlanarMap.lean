module

public import PaperLib.Combinatorics.RibbonGraph.Contraction
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Combinatorial Planar Maps via Pure-Permutation Sphere Embeddings

This module develops finite combinatorial sphere maps (`SimpleGraph.Q4CMap`) on top of
`TauCeti.dartEulerChar` and the edge deletion--contraction calculus in
`PaperLib.Combinatorics.RibbonGraph.Contraction`.

A `Q4CMap W` encodes a connected finite rotation system `(ρ, α)` on `Fin n` with an involutive
edge permutation `α` (allowing fixed-point spare darts), a surjective vertex assignment
`vtx : Fin n → W` whose fibers are exactly the `ρ`-cycles, and sphere Euler characteristic
`TauCeti.dartEulerChar ρ α = 2`.

## Main declarations

* `SimpleGraph.Q4CMap`, `SimpleGraph.Q4CMap.ofPerm`, `SimpleGraph.Q4CMap.relabel`,
  `SimpleGraph.Q4CMap.toSimpleGraph`, `SimpleGraph.Q4CMap.connected_toSimpleGraph`,
  `SimpleGraph.Q4CMap.FaceCycle`, `SimpleGraph.Q4CMap.faceVerts`.
* Canonical constructors: `SimpleGraph.Q4CMap.singleVertexMap`,
  `SimpleGraph.Q4CMap.exists_cycleMap`.
* Basic local primitives: `SimpleGraph.Q4CMap.exists_insertDart`,
  `SimpleGraph.Q4CMap.exists_deleteFixedDart`, `SimpleGraph.Q4CMap.addChord`,
  `SimpleGraph.Q4CMap.deleteEdge`, `SimpleGraph.Q4CMap.exists_contractEdge`.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 1. Raw Permutation & Euler Characteristic Helpers -/

section PermHelpers

variable {X Y : Type*}

/-- Disjoint union of two permutation pairs adds their `dartEulerChar`. -/
theorem dartEuler_sumCongr [Fintype X] [Fintype Y]
    (ρ₁ α₁ : Perm X) (ρ₂ α₂ : Perm Y) :
    dartEulerChar (Perm.sumCongr ρ₁ ρ₂) (Perm.sumCongr α₁ α₂) =
      dartEulerChar ρ₁ α₁ + dartEulerChar ρ₂ α₂ := by
  rw [dartEulerChar_eq_sum_sub_card, dartEulerChar_eq_sum_sub_card, dartEulerChar_eq_sum_sub_card,
    Perm.sumCongr_mul, Perm.orbitCount_sumCongr, Perm.orbitCount_sumCongr,
    Perm.orbitCount_sumCongr, Fintype.card_sum]
  omega

/-- Embedding `Perm X` into `Perm (Option X)` fixing `none`. -/
def optionLiftPerm (σ : Perm X) : Perm (Option X) :=
  Equiv.optionCongr σ

@[simp] theorem optionLiftPerm_none (σ : Perm X) : optionLiftPerm σ none = none := rfl

@[simp] theorem optionLiftPerm_some (σ : Perm X) (x : X) :
    optionLiftPerm σ (some x) = some (σ x) := rfl

@[simp] theorem optionLiftPerm_mul (σ τ : Perm X) :
    optionLiftPerm (σ * τ) = optionLiftPerm σ * optionLiftPerm τ := by
  ext (_ | x) <;> rfl

@[simp] theorem optionLiftPerm_one : optionLiftPerm (1 : Perm X) = 1 := by
  ext (_ | x) <;> rfl

@[simp] theorem optionLiftPerm_inv (σ : Perm X) :
    (optionLiftPerm σ)⁻¹ = optionLiftPerm σ⁻¹ := by
  ext (_ | x) <;> rfl

theorem optionLiftPerm_involutive {α : Perm X} (hα : Function.Involutive α) :
    Function.Involutive (optionLiftPerm α) := by
  rintro (_ | x)
  · rfl
  · exact congrArg some (hα x)

theorem optionLiftPerm_zpow_some (σ : Perm X) (k : ℤ) (x : X) :
    (optionLiftPerm σ ^ k) (some x) = some ((σ ^ k) x) := by
  induction k using Int.induction_on generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, optionLiftPerm_some, ih]
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, optionLiftPerm_inv,
      optionLiftPerm_some, ih]

theorem optionLiftPerm_zpow_none (σ : Perm X) (k : ℤ) :
    (optionLiftPerm σ ^ k) none = none := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add_one, Perm.mul_apply, optionLiftPerm_none, ih]
  | pred k ih =>
    rw [zpow_sub_one, Perm.mul_apply, optionLiftPerm_inv, optionLiftPerm_none, ih]

theorem optionLiftPerm_sameCycle_some_iff (σ : Perm X) (x y : X) :
    (optionLiftPerm σ).SameCycle (some x) (some y) ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    rw [optionLiftPerm_zpow_some] at hk
    exact ⟨k, Option.some.inj hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, optionLiftPerm_zpow_some σ k x⟩

theorem optionLiftPerm_not_sameCycle_none_some (σ : Perm X) (x : X) :
    ¬ (optionLiftPerm σ).SameCycle none (some x) := by
  rintro ⟨k, hk⟩
  rw [optionLiftPerm_zpow_none] at hk
  exact nomatch hk

/-- `orbitCount` of `optionLiftPerm σ` is `orbitCount σ + 1`. -/
theorem orbitCount_optionLiftPerm [Finite X] (σ : Perm X) :
    orbitCount (optionLiftPerm σ) = orbitCount σ + 1 := by
  let e : Option X ≃ X ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit X
  have hconj : e.permCongr (optionLiftPerm σ) = Perm.sumCongr σ (1 : Perm PUnit.{1}) := by
    ext (x | ⟨⟩) <;> rfl
  rw [← Equiv.orbitCount_permCongr e (optionLiftPerm σ), hconj, Perm.orbitCount_sumCongr,
    orbitCount_one, Nat.card_unique]

/-- `involutionEdgeCount` of `optionLiftPerm α` equals `involutionEdgeCount α`. -/
theorem involutionEdgeCount_optionLiftPerm [Fintype X] (α : Perm X) :
    involutionEdgeCount (optionLiftPerm α) = involutionEdgeCount α := by
  have h1 := involutionEdgeCount_add_orbitCount (optionLiftPerm α)
  have h2 := involutionEdgeCount_add_orbitCount α
  have h3 := orbitCount_optionLiftPerm α
  rw [Fintype.card_option] at h1
  omega

/-- Splicing `none` right after `some x` in `σ` preserves `orbitCount`. -/
theorem orbitCount_insAfter [Finite X] [DecidableEq X] (σ : Perm X) (x : X) :
    orbitCount (optionLiftPerm σ * Equiv.swap (some x) none) = orbitCount σ := by
  have hnot : ¬ (optionLiftPerm σ).SameCycle (some x) none :=
    fun h ↦ optionLiftPerm_not_sameCycle_none_some σ x h.symm
  have hstep := orbitCount_mul_swap_add_one_of_not_sameCycle hnot
  rw [orbitCount_optionLiftPerm] at hstep
  omega

/-- Inserting a fixed-point dart `none` right after `some x` in `ρ` preserves `dartEulerChar`. -/
theorem dartEulerChar_insertAfter [Fintype X] [DecidableEq X] (ρ α : Perm X) (x : X) :
    dartEulerChar (optionLiftPerm ρ * Equiv.swap (some x) none) (optionLiftPerm α) =
      dartEulerChar ρ α := by
  rw [dartEulerChar_def, dartEulerChar_def, orbitCount_insAfter,
    involutionEdgeCount_optionLiftPerm, ← mul_assoc, ← optionLiftPerm_mul, orbitCount_insAfter]

/-- `SameCycle` characterization after splicing `none` right after `some x`. -/
theorem sameCycle_insertAfter_iff [DecidableEq X] (σ : Perm X) (x : X) (d₁ d₂ : Option X) :
    (optionLiftPerm σ * Equiv.swap (some x) none).SameCycle d₁ d₂ ↔
      σ.SameCycle (d₁.getD x) (d₂.getD x) := by
  set τ := optionLiftPerm σ * Equiv.swap (some x) none
  have hnone : τ.SameCycle (some x) none := ⟨1, by simp [τ]⟩
  have hcomm : ∀ u v : Option X,
      τ.SameCycle u v ↔
        (Equiv.swap (some x) none * optionLiftPerm σ).SameCycle
          (Equiv.swap (some x) none u) (Equiv.swap (some x) none v) := by
    intro u v
    exact sameCycle_mul_comm_iff (Equiv.swap (some x) none) (optionLiftPerm σ)
  have hab_left : (Equiv.swap (some x) none * optionLiftPerm σ).SameCycle (some x) none := by
    have h1 := (hcomm (some x) none).mp hnone
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using h1.symm
  have hsame_base : ∀ u v : Option X,
      (Equiv.swap (some x) none * optionLiftPerm σ).SameCycle u v ↔
        (optionLiftPerm σ).SameCycle u v ∨
          (((optionLiftPerm σ).SameCycle u (some x) ∨ (optionLiftPerm σ).SameCycle u none) ∧
            ((optionLiftPerm σ).SameCycle v (some x) ∨ (optionLiftPerm σ).SameCycle v none)) := by
    intro u v
    constructor
    · exact fun h ↦ h.sameCycle_or_of_swap_mul
    · rintro (h | ⟨hu, hv⟩)
      · exact hab_left.swap_mul_of_sameCycle h
      · have hu' : (Equiv.swap (some x) none * optionLiftPerm σ).SameCycle u (some x) := by
          rcases hu with h1 | h1
          · exact hab_left.swap_mul_of_sameCycle h1
          · exact (hab_left.swap_mul_of_sameCycle h1).trans hab_left.symm
        have hv' : (Equiv.swap (some x) none * optionLiftPerm σ).SameCycle v (some x) := by
          rcases hv with h1 | h1
          · exact hab_left.swap_mul_of_sameCycle h1
          · exact (hab_left.swap_mul_of_sameCycle h1).trans hab_left.symm
        exact hu'.trans hv'.symm
  have hsome : ∀ a b : X, τ.SameCycle (some a) (some b) ↔ σ.SameCycle a b := by
    intro a b
    rw [hcomm, hsame_base]
    have hne_none : ∀ z : X, ¬ (optionLiftPerm σ).SameCycle (some z) none :=
      fun z h ↦ optionLiftPerm_not_sameCycle_none_some σ z h.symm
    by_cases ha : a = x <;> by_cases hb : b = x
    · rw [ha, hb, Equiv.swap_apply_left]
      exact ⟨fun _ ↦ Perm.SameCycle.rfl, fun _ ↦ Or.inl Perm.SameCycle.rfl⟩
    · have hnb : (some b : Option X) ≠ some x := fun h ↦ hb (Option.some.inj h)
      rw [ha, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hnb (Option.some_ne_none b)]
      simp only [optionLiftPerm_not_sameCycle_none_some, Perm.SameCycle.rfl, false_or, or_true,
        true_and, hne_none b, or_false, optionLiftPerm_sameCycle_some_iff]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    · have hna : (some a : Option X) ≠ some x := fun h ↦ ha (Option.some.inj h)
      rw [hb, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hna (Option.some_ne_none a)]
      simp only [hne_none a, Perm.SameCycle.rfl, or_false, or_true, and_true, false_or,
        optionLiftPerm_sameCycle_some_iff]
    · have hna : (some a : Option X) ≠ some x := fun h ↦ ha (Option.some.inj h)
      have hnb : (some b : Option X) ≠ some x := fun h ↦ hb (Option.some.inj h)
      rw [Equiv.swap_apply_of_ne_of_ne hna (Option.some_ne_none a),
        Equiv.swap_apply_of_ne_of_ne hnb (Option.some_ne_none b)]
      simp only [hne_none, or_false, optionLiftPerm_sameCycle_some_iff]
      exact ⟨fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ h1.trans h2.symm, Or.inl⟩
  rcases d₁ with _ | a <;> rcases d₂ with _ | b
  · simp [Perm.SameCycle.rfl]
  · simp only [Option.getD_none, Option.getD_some]
    exact ⟨fun h ↦ (hsome x b).mp (hnone.trans h), fun h ↦ hnone.symm.trans ((hsome x b).mpr h)⟩
  · simp only [Option.getD_none, Option.getD_some]
    exact ⟨fun h ↦ (hsome a x).mp (h.trans hnone.symm), fun h ↦ ((hsome a x).mpr h).trans hnone⟩
  · simpa only [Option.getD_some] using hsome a b

/-- Pretransitivity is preserved by inserting a fixed-point dart right after `some x`. -/
theorem isPretransitive_insertAfter [DecidableEq X] {ρ α : Perm X}
    (hconn : IsPretransitive (Subgroup.closure {ρ, α}) X) (x : X) :
    IsPretransitive (Subgroup.closure
      {optionLiftPerm ρ * Equiv.swap (some x) none, optionLiftPerm α}) (Option X) := by
  set ρ' := optionLiftPerm ρ * Equiv.swap (some x) none
  set α' := optionLiftPerm α
  set H := Subgroup.closure ({ρ', α'} : Set (Perm (Option X)))
  have hρ' : ρ' ∈ H := Subgroup.subset_closure (by simp)
  have hα' : α' ∈ H := Subgroup.subset_closure (by simp)
  have hstep_none : ∃ g : H, g • (some x : Option X) = none :=
    ⟨⟨ρ', hρ'⟩, by change ρ' (some x) = none; simp [ρ']⟩
  have hstep_ρ : ∀ a : X, ∃ g : H, g • (some a : Option X) = some (ρ a) := by
    intro a
    by_cases ha : a = x
    · subst ha
      refine ⟨⟨ρ' * ρ', mul_mem hρ' hρ'⟩, ?_⟩
      change ρ' (ρ' (some a)) = some (ρ a)
      simp [ρ']
    · refine ⟨⟨ρ', hρ'⟩, ?_⟩
      change ρ' (some a) = some (ρ a)
      have hne : (some a : Option X) ≠ some x := fun h ↦ ha (Option.some.inj h)
      simp [ρ', Equiv.swap_apply_of_ne_of_ne hne (Option.some_ne_none a)]
  have hstep_α : ∀ a : X, ∃ g : H, g • (some a : Option X) = some (α a) :=
    fun a ↦ ⟨⟨α', hα'⟩, rfl⟩
  have hreach_some : ∀ a b : X, ∃ g : H, g • (some a : Option X) = some b := by
    intro a b
    obtain ⟨⟨g, hg⟩, hgab⟩ := hconn.exists_smul_eq a b
    change g a = b at hgab
    subst hgab
    induction hg using Subgroup.closure_induction generalizing a with
    | mem s hs =>
      rcases hs with rfl | rfl
      · exact hstep_ρ a
      · exact hstep_α a
    | one => exact ⟨1, rfl⟩
    | mul s₁ s₂ _ _ ih₁ ih₂ =>
      obtain ⟨g₂, hg₂⟩ := ih₂ a
      obtain ⟨g₁, hg₁⟩ := ih₁ (s₂ a)
      exact ⟨g₁ * g₂, by rw [mul_smul, hg₂, hg₁]; rfl⟩
    | inv s _ ih =>
      obtain ⟨g, hg⟩ := ih (s⁻¹ a)
      refine ⟨g⁻¹, ?_⟩
      have h1 : g • (some (s⁻¹ a) : Option X) = some a := by
        have hs : s (s⁻¹ a) = a := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        rwa [hs] at hg
      rw [← h1, inv_smul_smul]
  refine ⟨fun u v ↦ ?_⟩
  have hto : ∀ u : Option X, ∃ g : H, g • (some x : Option X) = u := by
    rintro (_ | a)
    · exact hstep_none
    · exact hreach_some x a
  obtain ⟨g₁, hg₁⟩ := hto u
  obtain ⟨g₂, hg₂⟩ := hto v
  exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]⟩

private lemma permCongr_one_eq (e : X ≃ Y) : e.permCongr (1 : Perm X) = 1 := by
  ext y; simp [Equiv.permCongr_apply]

private lemma permCongr_inv_eq (e : X ≃ Y) (σ : Perm X) :
    e.permCongr σ⁻¹ = (e.permCongr σ)⁻¹ := by
  apply mul_right_cancel (b := e.permCongr σ)
  rw [← Equiv.permCongr_mul, inv_mul_cancel, inv_mul_cancel, permCongr_one_eq]

/-- Transporting `IsPretransitive` of `Subgroup.closure {ρ, α}` across an equivalence
`e : X ≃ Y`. -/
theorem isPretransitive_permCongr (e : X ≃ Y) {ρ α : Perm X}
    (hconn : IsPretransitive (Subgroup.closure {ρ, α}) X) :
    IsPretransitive (Subgroup.closure {e.permCongr ρ, e.permCongr α}) Y := by
  set H := Subgroup.closure ({e.permCongr ρ, e.permCongr α} : Set (Perm Y))
  have hmap : ∀ g ∈ Subgroup.closure ({ρ, α} : Set (Perm X)), e.permCongr g ∈ H := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      rcases hs with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    | one => rw [permCongr_one_eq]; exact one_mem H
    | mul s₁ s₂ _ _ ih₁ ih₂ => rw [Equiv.permCongr_mul]; exact mul_mem ih₁ ih₂
    | inv s _ ih => rw [permCongr_inv_eq]; exact inv_mem ih
  refine ⟨fun y₁ y₂ ↦ ?_⟩
  obtain ⟨⟨g, hg⟩, hge⟩ := hconn.exists_smul_eq (e.symm y₁) (e.symm y₂)
  refine ⟨⟨e.permCongr g, hmap g hg⟩, ?_⟩
  change e (g (e.symm y₁)) = y₂
  change g (e.symm y₁) = e.symm y₂ at hge
  rw [hge, e.apply_symm_apply]

/-- Transporting `SameCycle` across `e.permCongr`. -/
theorem permCongr_sameCycle_iff (e : X ≃ Y) (σ : Perm X) (y₁ y₂ : Y) :
    (e.permCongr σ).SameCycle y₁ y₂ ↔ σ.SameCycle (e.symm y₁) (e.symm y₂) := by
  have hpow : ∀ (m : ℤ) (y : Y), (e.permCongr σ ^ m) y = e ((σ ^ m) (e.symm y)) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, Equiv.permCongr_apply,
        ih, e.symm_apply_apply]
    | pred m ih =>
      intro y
      rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ← permCongr_inv_eq,
        Equiv.permCongr_apply, ih, e.symm_apply_apply]
  constructor
  · rintro ⟨k, hk⟩
    rw [hpow k] at hk
    exact ⟨k, e.injective (by simpa using hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hpow k, hk, e.apply_symm_apply]⟩

/-- Additivity of `dartEulerChar` over an invariant predicate `P` and its complement. -/
theorem dartEulerChar_subtype_add [Fintype X] {ρ α : Perm X}
    (P : X → Prop) [DecidablePred P]
    (hρ : ∀ x, P (ρ x) ↔ P x) (hα : ∀ x, P (α x) ↔ P x) :
    dartEulerChar (ρ.subtypePerm hρ) (α.subtypePerm hα) +
      dartEulerChar (ρ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hρ x))
        (α.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hα x)) =
      dartEulerChar ρ α := by
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ X := Equiv.sumCompl P
  have hρe : e.permCongr (Perm.sumCongr (ρ.subtypePerm hρ)
      (ρ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hρ x))) = ρ := by
    ext x
    by_cases hx : P x <;> simp [e, Equiv.permCongr_apply, hx]
  have hαe : e.permCongr (Perm.sumCongr (α.subtypePerm hα)
      (α.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hα x))) = α := by
    ext x
    by_cases hx : P x <;> simp [e, Equiv.permCongr_apply, hx]
  rw [← dartEuler_sumCongr, ← dartEulerChar_permCongr e, hρe, hαe]

/-- Deleting a common fixed point `p` of `ρ` and `α` subtracts `2` from `dartEulerChar`. -/
theorem dartEulerChar_subtype_ne_of_fixed [Fintype X] [DecidableEq X] {ρ α : Perm X}
    {p : X} (hρp : ρ p = p) (hαp : α p = p)
    (hρ : ∀ x, ρ x ≠ p ↔ x ≠ p) (hα : ∀ x, α x ≠ p ↔ x ≠ p) :
    dartEulerChar (ρ.subtypePerm (p := fun x ↦ x ≠ p) hρ)
      (α.subtypePerm (p := fun x ↦ x ≠ p) hα) + 2 = dartEulerChar ρ α := by
  have hρ_eq : ∀ x, ρ x = p ↔ x = p := fun x ↦ not_iff_not.mp (hρ x)
  have hα_eq : ∀ x, α x = p ↔ x = p := fun x ↦ not_iff_not.mp (hα x)
  have hsum := dartEulerChar_subtype_add (ρ := ρ) (α := α) (fun x ↦ x = p) hρ_eq hα_eq
  have hρ1 : ρ.subtypePerm (p := fun x ↦ x = p) hρ_eq = 1 := by
    ext ⟨x, hx⟩; change ρ x = x; rw [hx, hρp]
  have hα1 : α.subtypePerm (p := fun x ↦ x = p) hα_eq = 1 := by
    ext ⟨x, hx⟩; change α x = x; rw [hx, hαp]
  rw [hρ1, hα1] at hsum
  have h11 : @dartEulerChar _ (Subtype.fintype fun x ↦ x = p) 1 1 = 2 := by
    convert @dartEulerChar_one_right {x // x = p} (Fintype.subtypeEq p) 1
    rw [orbitCount_one, Nat.card_unique]; norm_num
  have hdef : @dartEulerChar _ (Subtype.fintype fun x ↦ ¬ x = p)
      (ρ.subtypePerm (p := fun x ↦ ¬ x = p) fun x ↦ not_congr (hρ_eq x))
      (α.subtypePerm (p := fun x ↦ ¬ x = p) fun x ↦ not_congr (hα_eq x)) =
      dartEulerChar (ρ.subtypePerm (p := fun x ↦ x ≠ p) hρ)
        (α.subtypePerm (p := fun x ↦ x ≠ p) hα) := by
    convert rfl
  rw [h11, hdef] at hsum
  omega

/-- Lower bound on `Fintype.card X` in terms of `orbitCount σ` when every cycle of `σ` has
length at least `k`. -/
theorem mul_orbitCount_le_card_of_forall_pow_ne [Fintype X] (σ : Perm X) (k : ℕ)
    (hmin : ∀ x : X, ∀ j : ℕ, 0 < j → j < k → (σ ^ j) x ≠ x) :
    k * orbitCount σ ≤ Fintype.card X := by
  classical
  let _ : Fintype (Quotient (Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  let rep : Quotient (Perm.SameCycle.setoid σ) → X := fun q ↦ Quotient.out q
  let f : Quotient (Perm.SameCycle.setoid σ) × Fin k → X := fun ⟨q, j⟩ ↦ (σ ^ j.1) (rep q)
  have hinj : Function.Injective f := by
    rintro ⟨q₁, j₁⟩ ⟨q₂, j₂⟩ h
    dsimp only [f] at h
    have hsc : σ.SameCycle (rep q₁) (rep q₂) := by
      refine ⟨(j₁.1 : ℤ) - (j₂.1 : ℤ), ?_⟩
      rw [sub_eq_add_neg, add_comm, zpow_add, Perm.mul_apply, zpow_natCast, h, zpow_neg,
        zpow_natCast]
      exact (σ ^ j₂.1).symm_apply_apply (rep q₂)
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound hsc
    subst hq
    suffices hj : j₁ = j₂ by exact Prod.ext rfl hj
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hpow : (σ ^ (j₂.1 - j₁.1)) (rep q₁) = rep q₁ := by
        apply (σ ^ j₁.1).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, h]
      exact hmin (rep q₁) (j₂.1 - j₁.1) (by omega) (by omega) hpow
    · have hpow : (σ ^ (j₁.1 - j₂.1)) (rep q₁) = rep q₁ := by
        apply (σ ^ j₂.1).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, h.symm]
      exact hmin (rep q₁) (j₁.1 - j₂.1) (by omega) (by omega) hpow
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← orbitCount_def,
    Nat.mul_comm] at hcard
  exact hcard

/-- If `H` is a connected simple graph covered by `(ρ, α, vtx)` on `X`, then `<ρ, α>` acts
pretransitively on `X`. -/
theorem isPretransitive_of_connected_covered {W : Type*} {ρ α : Perm X} {vtx : X → W}
    (hvtx_same : ∀ d₁ d₂ : X, ρ.SameCycle d₁ d₂ ↔ vtx d₁ = vtx d₂)
    {H : SimpleGraph W} (hH : H.Connected)
    (hcov : ∀ u v : W, H.Adj u v → ∃ d : X, vtx d = u ∧ vtx (α d) = v) :
    IsPretransitive (Subgroup.closure {ρ, α}) X := by
  set G := Subgroup.closure ({ρ, α} : Set (Perm X))
  have hρG : ρ ∈ G := Subgroup.subset_closure (by simp)
  have hαG : α ∈ G := Subgroup.subset_closure (by simp)
  have hsame : ∀ d₁ d₂ : X, vtx d₁ = vtx d₂ → ∃ g : G, g • d₁ = d₂ := by
    intro d₁ d₂ h
    obtain ⟨k, hk⟩ := (hvtx_same d₁ d₂).mpr h
    exact ⟨⟨ρ ^ k, zpow_mem hρG k⟩, hk⟩
  have hwalk : ∀ {u v : W}, H.Walk u v → ∀ d₁ d₂ : X, vtx d₁ = u → vtx d₂ = v →
      ∃ g : G, g • d₁ = d₂ := by
    intro u v p
    induction p with
    | nil => intro d₁ d₂ h1 h2; exact hsame d₁ d₂ (h1.trans h2.symm)
    | @cons a b c hab p' ih =>
      intro d₁ d₂ h1 h2
      obtain ⟨e, hea, heb⟩ := hcov a b hab
      obtain ⟨g₁, hg₁⟩ := hsame d₁ e (h1.trans hea.symm)
      obtain ⟨g₂, hg₂⟩ := ih (α e) d₂ heb h2
      refine ⟨g₂ * ⟨α, hαG⟩ * g₁, ?_⟩
      rw [mul_smul, mul_smul, hg₁]
      exact hg₂
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  obtain ⟨p⟩ := hH (vtx d₁) (vtx d₂)
  exact hwalk p d₁ d₂ rfl rfl

end PermHelpers

/-! ### 2. `Q4CMap` Structure and Canonical Constructors -/

/-- A **combinatorial planar (sphere) map** on a vertex type `W`: a connected finite rotation
system `(ρ, α)` on `Fin n` (`n > 0`) with involutive edge matching `α` (allowing fixed-point
spare darts), a surjective vertex projection `vtx : Fin n → W` whose fibers are precisely the
vertex cycles of `ρ`, and sphere Euler characteristic `dartEulerChar ρ α = 2`. -/
structure Q4CMap (W : Type*) where
  /-- Number of darts. -/
  n : ℕ
  /-- Vertex rotation permutation (each cycle is one vertex of `W`). -/
  ρ : Perm (Fin n)
  /-- Edge involution (2-cycles are active edges; fixed points are spare darts). -/
  α : Perm (Fin n)
  /-- Vertex assignment mapping each dart to its incident vertex. -/
  vtx : Fin n → W
  /-- `α` is an involution. -/
  hα : Function.Involutive α
  /-- Connectivity: `<ρ, α>` acts pretransitively on `Fin n`. -/
  hconn : IsPretransitive (Subgroup.closure {ρ, α}) (Fin n)
  /-- Nonempty dart set. -/
  hn : 0 < n
  /-- Every vertex in `W` carries at least one dart. -/
  hvtx_surj : Function.Surjective vtx
  /-- Two darts share a `ρ`-cycle if and only if they share a vertex. -/
  hvtx_sameCycle : ∀ d₁ d₂ : Fin n, ρ.SameCycle d₁ d₂ ↔ vtx d₁ = vtx d₂
  /-- Sphere Euler characteristic `V - E + F = 2`. -/
  heuler : dartEulerChar ρ α = 2

namespace Q4CMap

variable {W W' : Type*}

/-- The boundary face permutation `φ = α * ρ` of a planar map. -/
def facePerm (M : Q4CMap W) : Perm (Fin M.n) := M.α * M.ρ

theorem facePerm_def (M : Q4CMap W) : M.facePerm = M.α * M.ρ := rfl

/-- Nonemptiness of the dart set `Fin M.n`. -/
theorem nonempty_darts (M : Q4CMap W) : Nonempty (Fin M.n) := ⟨⟨0, M.hn⟩⟩

/-- Nonemptiness of the vertex type `W`. -/
theorem nonempty_vertex (M : Q4CMap W) : Nonempty W := ⟨M.vtx ⟨0, M.hn⟩⟩

/-- Every `Q4CMap W` forces `Finite W`. -/
theorem finite_vertex (M : Q4CMap W) : Finite W := Finite.of_surjective M.vtx M.hvtx_surj

/-- Applying `M.ρ` does not change `M.vtx`. -/
@[simp] theorem vtx_rot (M : Q4CMap W) (d : Fin M.n) : M.vtx (M.ρ d) = M.vtx d :=
  ((M.hvtx_sameCycle d (M.ρ d)).mp ⟨1, rfl⟩).symm

/-- Applying `M.ρ⁻¹` does not change `M.vtx`. -/
theorem vtx_rot_inv (M : Q4CMap W) (d : Fin M.n) : M.vtx (M.ρ⁻¹ d) = M.vtx d :=
  ((M.hvtx_sameCycle d (M.ρ⁻¹ d)).mp ⟨-1, rfl⟩).symm

/-- Applying `M.ρ.symm` does not change `M.vtx` (simp-normal form of `vtx_rot_inv`). -/
@[simp] theorem vtx_rot_symm (M : Q4CMap W) (d : Fin M.n) : M.vtx (M.ρ.symm d) = M.vtx d :=
  M.vtx_rot_inv d

/-- The number of `ρ`-orbits equals `Fintype.card W`. -/
theorem orbitCount_rot_eq_card [Fintype W] (M : Q4CMap W) :
    orbitCount M.ρ = Fintype.card W := by
  let f : Quotient (Perm.SameCycle.setoid M.ρ) → W :=
    Quotient.lift M.vtx fun d₁ d₂ h ↦ (M.hvtx_sameCycle d₁ d₂).mp h
  have hinj : Function.Injective f := by
    intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | _ d₁ =>
    induction q₂ using Quotient.inductionOn with | _ d₂ =>
    exact Quotient.sound ((M.hvtx_sameCycle d₁ d₂).mpr h)
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨d, rfl⟩ := M.hvtx_surj w
    exact ⟨Quotient.mk _ d, rfl⟩
  rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card]

/-- Underlying simple graph of a planar map. -/
def toSimpleGraph (M : Q4CMap W) : SimpleGraph W where
  Adj u v := u ≠ v ∧ ∃ d : Fin M.n, M.vtx d = u ∧ M.vtx (M.α d) = v
  symm := ⟨fun _ _ ⟨hne, d, h1, h2⟩ ↦ ⟨hne.symm, M.α d, h2, by rw [M.hα d]; exact h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp] theorem toSimpleGraph_adj (M : Q4CMap W) {u v : W} :
    M.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ∃ d : Fin M.n, M.vtx d = u ∧ M.vtx (M.α d) = v := Iff.rfl

/-- `M.toSimpleGraph` is always connected. -/
theorem connected_toSimpleGraph (M : Q4CMap W) : M.toSimpleGraph.Connected := by
  let _ : Nonempty W := M.nonempty_vertex
  refine Connected.mk fun u v ↦ ?_
  obtain ⟨du, rfl⟩ := M.hvtx_surj u
  obtain ⟨dv, rfl⟩ := M.hvtx_surj v
  obtain ⟨⟨g, hg⟩, hgv⟩ := M.hconn.exists_smul_eq du dv
  change g du = dv at hgv
  rw [← hgv]
  have hreach : ∀ s ∈ Subgroup.closure ({M.ρ, M.α} : Set (Perm (Fin M.n))),
      ∀ d : Fin M.n, M.toSimpleGraph.Reachable (M.vtx d) (M.vtx (s d)) := by
    intro s hs
    induction hs using Subgroup.closure_induction with
    | mem t ht =>
      intro d
      rcases ht with rfl | rfl
      · rw [M.vtx_rot d]
      · by_cases heq : M.vtx d = M.vtx (M.α d)
        · rw [heq]
        · exact SimpleGraph.Adj.reachable ⟨heq, d, rfl, rfl⟩
    | one => intro d; exact Reachable.refl _
    | mul s₁ s₂ _ _ ih₁ ih₂ => intro d; exact (ih₂ d).trans (ih₁ (s₂ d))
    | inv s _ ih =>
      intro d
      have h := ih (s⁻¹ d)
      have hs : s (s⁻¹ d) = d := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      rw [hs] at h
      exact h.symm
  exact hreach g hg du

/-- Build a `Q4CMap W` from any nonempty finite dart type `X`. -/
noncomputable def ofPerm {X : Type*} [Fintype X] [Nonempty X]
    (ρ α : Perm X) (vtx : X → W)
    (hα : Function.Involutive α)
    (hconn : IsPretransitive (Subgroup.closure {ρ, α}) X)
    (hvtx_surj : Function.Surjective vtx)
    (hvtx_sameCycle : ∀ d₁ d₂ : X, ρ.SameCycle d₁ d₂ ↔ vtx d₁ = vtx d₂)
    (heuler : dartEulerChar ρ α = 2) : Q4CMap W :=
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  { n := Fintype.card X
    ρ := e.permCongr ρ
    α := e.permCongr α
    vtx := vtx ∘ e.symm
    hα := fun d ↦ by
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rw [hα, e.apply_symm_apply]
    hconn := isPretransitive_permCongr e hconn
    hn := Fintype.card_pos
    hvtx_surj := hvtx_surj.comp e.symm.surjective
    hvtx_sameCycle := fun d₁ d₂ ↦ by
      rw [permCongr_sameCycle_iff, hvtx_sameCycle]; rfl
    heuler := by rw [dartEulerChar_permCongr]; exact heuler }

/-- Relabel the vertices of a `Q4CMap W` along a bijection `e : W ≃ W'`. -/
def relabel (M : Q4CMap W) (e : W ≃ W') : Q4CMap W' where
  n := M.n
  ρ := M.ρ
  α := M.α
  vtx := e ∘ M.vtx
  hα := M.hα
  hconn := M.hconn
  hn := M.hn
  hvtx_surj := e.surjective.comp M.hvtx_surj
  hvtx_sameCycle := fun d₁ d₂ ↦ by
    rw [M.hvtx_sameCycle]; exact ⟨fun h ↦ congrArg e h, fun h ↦ e.injective h⟩
  heuler := M.heuler

theorem relabel_toSimpleGraph_adj (M : Q4CMap W) (e : W ≃ W') {u v : W'} :
    (M.relabel e).toSimpleGraph.Adj u v ↔ M.toSimpleGraph.Adj (e.symm u) (e.symm v) := by
  simp only [relabel, toSimpleGraph_adj, Function.comp_apply]
  constructor
  · rintro ⟨hne, d, h1, h2⟩
    exact ⟨fun h ↦ hne (e.symm.injective h), d, e.injective (by simpa using h1),
      e.injective (by simpa using h2)⟩
  · rintro ⟨hne, d, h1, h2⟩
    exact ⟨fun h ↦ hne (congrArg e.symm h), d, by rw [h1, e.apply_symm_apply],
      by rw [h2, e.apply_symm_apply]⟩

/-- The trivial 1-vertex sphere map on a unique vertex type. -/
def singleVertexMap [Unique W] : Q4CMap W where
  n := 1
  ρ := 1
  α := 1
  vtx := fun _ ↦ default
  hα := fun _ ↦ rfl
  hconn := ⟨fun _ _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  hn := Nat.zero_lt_one
  hvtx_surj := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  hvtx_sameCycle := fun d₁ d₂ ↦ by simp [Subsingleton.elim d₁ d₂]
  heuler := by rw [dartEulerChar_one_right, orbitCount_one, Nat.card_fin]; norm_num

/-- A simple directed face cycle of length `m` in `M` tracing `C : Fin m → W`. -/
structure FaceCycle (M : Q4CMap W) {m : ℕ} (C : Fin m → W) where
  /-- The sequence of `m` darts forming one cycle of `M.facePerm = M.α * M.ρ`. -/
  dart : Fin m → Fin M.n
  /-- `M.facePerm` advances `dart i` to `dart (finRotate m i)`. -/
  hstep : ∀ i : Fin m, M.facePerm (dart i) = dart (finRotate m i)
  /-- Vertex of `dart i` is `C i`. -/
  hvtx : ∀ i : Fin m, M.vtx (dart i) = C i
  /-- Darts are pairwise distinct. -/
  hinj : Function.Injective dart

/-- The set of vertices incident to the face cycle of dart `d₀`. -/
def faceVerts (M : Q4CMap W) (d₀ : Fin M.n) : Set W :=
  {w : W | ∃ d : Fin M.n, M.facePerm.SameCycle d₀ d ∧ M.vtx d = w}

lemma mem_faceVerts_iff (M : Q4CMap W) (d₀ : Fin M.n) (w : W) :
    w ∈ M.faceVerts d₀ ↔ ∃ d : Fin M.n, M.facePerm.SameCycle d₀ d ∧ M.vtx d = w := Iff.rfl

theorem finRotate_val_eq {m : ℕ} (i : Fin m) :
    (finRotate m i).1 = (i.1 + 1) % m := by
  rcases m with _ | k
  · exact i.elim0
  · rw [coe_finRotate]
    by_cases h : i = Fin.last k
    · subst h
      simp [Fin.last]
    · simp only [h, ↓reduceIte]
      have hlt : i.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (fun heq ↦ h (Fin.ext heq))
      exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma finRotate_pow_zero {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : k < m) :
    ((finRotate m ^ k) ⟨0, hm⟩).1 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, finRotate_val_eq, ih (Nat.lt_of_succ_lt hk),
      Nat.mod_eq_of_lt hk]

theorem FaceCycle.sameCycle_iff {M : Q4CMap W} {m : ℕ} {C : Fin m → W}
    (fc : M.FaceCycle C) (hm : 0 < m) (d : Fin M.n) :
    M.facePerm.SameCycle (fc.dart ⟨0, hm⟩) d ↔ d ∈ Set.range fc.dart := by
  have hpow : ∀ k : ℕ, (M.facePerm ^ k) (fc.dart ⟨0, hm⟩) =
      fc.dart ((finRotate m ^ k) ⟨0, hm⟩) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, fc.hstep]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨(finRotate m ^ k) ⟨0, hm⟩, (hpow k).symm.trans hk⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(i.1 : ℤ), ?_⟩
    rw [zpow_natCast, hpow i.1]
    exact congrArg fc.dart (Fin.ext (finRotate_pow_zero hm i.1 i.2))

theorem FaceCycle.sameCycle_dart {M : Q4CMap W} {m : ℕ} {C : Fin m → W}
    (fc : M.FaceCycle C) (i j : Fin m) :
    M.facePerm.SameCycle (fc.dart i) (fc.dart j) := by
  have hm : 0 < m := Fin.pos i
  have hi := (fc.sameCycle_iff hm (fc.dart i)).mpr ⟨i, rfl⟩
  have hj := (fc.sameCycle_iff hm (fc.dart j)).mpr ⟨j, rfl⟩
  exact hi.symm.trans hj

theorem FaceCycle.vtx_alpha_dart {M : Q4CMap W} {m : ℕ} {C : Fin m → W}
    (fc : M.FaceCycle C) (i : Fin m) :
    M.vtx (M.α (fc.dart i)) = C ((finRotate m)⁻¹ i) := by
  have hstep := fc.hstep ((finRotate m)⁻¹ i)
  have hrot : finRotate m ((finRotate m)⁻¹ i) = i := (finRotate m).apply_symm_apply i
  rw [hrot, facePerm_def, Perm.mul_apply] at hstep
  have hα : M.α (fc.dart i) = M.ρ (fc.dart ((finRotate m)⁻¹ i)) := by
    rw [← hstep, M.hα]
  rw [hα, M.vtx_rot, fc.hvtx]

/-- Canonical sphere map of a single `m`-cycle on `Fin m` (`m ≥ 1`), equipped with an outer
face cycle `fc` tracing `id` and a complementary inner face `d_in` touching every vertex. -/
theorem exists_cycleMap (m : ℕ) (hm : 0 < m) :
    ∃ (M : Q4CMap (Fin m)) (fc : M.FaceCycle id) (d_in : Fin M.n),
      (¬ M.facePerm.SameCycle (fc.dart ⟨0, hm⟩) d_in) ∧
      M.faceVerts d_in = Set.univ ∧
      (∀ d : Fin M.n,
        M.facePerm.SameCycle (fc.dart ⟨0, hm⟩) d ∨ M.facePerm.SameCycle d_in d) ∧
      (∀ i : Fin m, 2 ≤ m → M.toSimpleGraph.Adj i (finRotate m i)) := by
  classical
  let _ : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, hm⟩⟩
  let ρ : Perm (Fin m ⊕ Fin m) := Equiv.sumComm (Fin m) (Fin m)
  let α : Perm (Fin m ⊕ Fin m) :=
    { toFun := Sum.elim (fun i ↦ Sum.inr ((finRotate m)⁻¹ i)) (fun i ↦ Sum.inl (finRotate m i))
      invFun := Sum.elim (fun i ↦ Sum.inr ((finRotate m)⁻¹ i)) (fun i ↦ Sum.inl (finRotate m i))
      left_inv := by
        rintro (i | i)
        · exact congrArg Sum.inl ((finRotate m).apply_symm_apply i)
        · exact congrArg Sum.inr ((finRotate m).symm_apply_apply i)
      right_inv := by
        rintro (i | i)
        · exact congrArg Sum.inl ((finRotate m).apply_symm_apply i)
        · exact congrArg Sum.inr ((finRotate m).symm_apply_apply i) }
  let vtx : Fin m ⊕ Fin m → Fin m := Sum.elim id id
  have hα : Function.Involutive α := by
    rintro (i | i)
    · exact congrArg Sum.inl ((finRotate m).apply_symm_apply i)
    · exact congrArg Sum.inr ((finRotate m).symm_apply_apply i)
  have hφ : α * ρ = Perm.sumCongr (finRotate m) (finRotate m)⁻¹ := by
    ext (i | i) <;> rfl
  have hρ_same : ∀ d₁ d₂ : Fin m ⊕ Fin m, ρ.SameCycle d₁ d₂ ↔ vtx d₁ = vtx d₂ := by
    intro d₁ d₂
    have hinv : Function.Involutive ρ := by rintro (i | i) <;> rfl
    rw [hinv.sameCycle_iff]
    rcases d₁ with i | i <;> rcases d₂ with j | j <;> simp [ρ, vtx]
  have horb_ρ : orbitCount ρ = m := by
    let f : Quotient (Perm.SameCycle.setoid ρ) → Fin m :=
      Quotient.lift vtx fun d₁ d₂ h ↦ (hρ_same d₁ d₂).mp h
    have hbij : Function.Bijective f :=
      ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂
          (fun d₁ d₂ h' ↦ Quotient.sound ((hρ_same d₁ d₂).mpr h')) h,
        fun i ↦ ⟨Quotient.mk _ (Sum.inl i), rfl⟩⟩
    rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
  have hα_pm : IsPerfectMatching α := by
    rw [isPerfectMatching_iff]
    exact ⟨hα, by rintro (i | i) h <;> simp [α] at h⟩
  have hE : involutionEdgeCount α = m := by
    have htwo := two_mul_involutionEdgeCount_of_isPerfectMatching hα_pm
    rw [Fintype.card_sum, Fintype.card_fin] at htwo
    omega
  have hF : orbitCount (α * ρ) = 2 := by
    rw [hφ, Perm.orbitCount_sumCongr, orbitCount_inv, orbitCount_finRotate]
    simp [Nat.ne_of_gt hm]
  have heuler : dartEulerChar ρ α = 2 := by
    rw [dartEulerChar_def, horb_ρ, hE, hF]; omega
  have hφ_pow_inl : ∀ k : ℕ, ((α * ρ) ^ k) (Sum.inl ⟨0, hm⟩) =
      Sum.inl ((finRotate m ^ k) ⟨0, hm⟩) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, hφ, pow_succ', Perm.mul_apply]
      rfl
  have hφ_pow_inr : ∀ k : ℕ, ((α * ρ) ^ (- (k : ℤ))) (Sum.inr ⟨0, hm⟩) =
      Sum.inr ((finRotate m ^ k) ⟨0, hm⟩) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ, neg_add, add_comm, zpow_add, Perm.mul_apply, ih, zpow_neg_one, hφ]
      change ((Perm.sumCongr (finRotate m) (finRotate m)⁻¹)⁻¹)
          (Sum.inr ((finRotate m ^ k) ⟨0, hm⟩)) = _
      rw [pow_succ', Perm.mul_apply]
      rfl
  have hconn : IsPretransitive (Subgroup.closure {ρ, α}) (Fin m ⊕ Fin m) := by
    set H := Subgroup.closure ({ρ, α} : Set (Perm (Fin m ⊕ Fin m)))
    have hφH : α * ρ ∈ H := mul_mem (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))
    have hρH : ρ ∈ H := Subgroup.subset_closure (by simp)
    have hreach : ∀ d : Fin m ⊕ Fin m, ∃ g : H, g • (Sum.inl ⟨0, hm⟩ : Fin m ⊕ Fin m) = d := by
      rintro (i | i)
      · refine ⟨⟨(α * ρ) ^ i.1, pow_mem hφH i.1⟩, ?_⟩
        change ((α * ρ) ^ i.1) (Sum.inl ⟨0, hm⟩) = Sum.inl i
        rw [hφ_pow_inl i.1]
        exact congrArg Sum.inl (Fin.ext (finRotate_pow_zero hm i.1 i.2))
      · refine ⟨⟨ρ * (α * ρ) ^ i.1, mul_mem hρH (pow_mem hφH i.1)⟩, ?_⟩
        change ρ (((α * ρ) ^ i.1) (Sum.inl ⟨0, hm⟩)) = Sum.inr i
        rw [hφ_pow_inl i.1]
        exact congrArg Sum.inr (Fin.ext (finRotate_pow_zero hm i.1 i.2))
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨g₁, hg₁⟩ := hreach u
    obtain ⟨g₂, hg₂⟩ := hreach v
    exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]⟩
  let e : Fin m ⊕ Fin m ≃ Fin (Fintype.card (Fin m ⊕ Fin m)) := Fintype.equivFin (Fin m ⊕ Fin m)
  let M : Q4CMap (Fin m) := ofPerm ρ α vtx hα hconn (fun i ↦ ⟨Sum.inl i, rfl⟩) hρ_same heuler
  have hM_face_eq : e.permCongr α * e.permCongr ρ = e.permCongr (α * ρ) :=
    (Equiv.permCongr_mul e α ρ).symm
  let fc : M.FaceCycle id :=
    { dart := fun i ↦ e (Sum.inl i)
      hstep := fun i ↦ by
        change (e.permCongr α * e.permCongr ρ) (e (Sum.inl i)) = e (Sum.inl (finRotate m i))
        rw [hM_face_eq, Equiv.permCongr_apply, e.symm_apply_apply, hφ]; rfl
      hvtx := fun i ↦ by
        change vtx (e.symm (e (Sum.inl i))) = i
        rw [e.symm_apply_apply]; rfl
      hinj := fun i j h ↦ Sum.inl.inj (e.injective h) }
  let d_in : Fin M.n := e (Sum.inr ⟨0, hm⟩)
  have hnot_same : ¬ M.facePerm.SameCycle (fc.dart ⟨0, hm⟩) d_in := by
    change ¬ (e.permCongr α * e.permCongr ρ).SameCycle (e (Sum.inl ⟨0, hm⟩)) (e (Sum.inr ⟨0, hm⟩))
    rw [hM_face_eq, permCongr_sameCycle_iff, e.symm_apply_apply, e.symm_apply_apply, hφ]
    rintro ⟨k, hk⟩
    have hpow_inl : ∀ (n : ℤ) (j : Fin m),
        (Perm.sumCongr (finRotate m) (finRotate m)⁻¹ ^ n) (Sum.inl j) =
          Sum.inl ((finRotate m ^ n) j) := by
      intro n
      induction n using Int.induction_on with
      | zero => intro j; rfl
      | succ n ih =>
        intro j
        rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply]
        exact ih (finRotate m j)
      | pred n ih =>
        intro j
        rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply]
        exact ih ((finRotate m)⁻¹ j)
    rw [hpow_inl k ⟨0, hm⟩] at hk
    exact nomatch hk
  have hin_sc : ∀ i : Fin m, M.facePerm.SameCycle d_in (e (Sum.inr i)) := by
    intro i
    change (e.permCongr α * e.permCongr ρ).SameCycle (e (Sum.inr ⟨0, hm⟩)) (e (Sum.inr i))
    rw [hM_face_eq, permCongr_sameCycle_iff, e.symm_apply_apply, e.symm_apply_apply]
    refine ⟨- (i.1 : ℤ), ?_⟩
    rw [hφ_pow_inr i.1]
    exact congrArg Sum.inr (Fin.ext (finRotate_pow_zero hm i.1 i.2))
  refine ⟨M, fc, d_in, hnot_same, ?_, ?_, ?_⟩
  · ext i
    simp only [faceVerts, Set.mem_univ, iff_true]
    exact ⟨e (Sum.inr i), hin_sc i, by
      change vtx (e.symm (e (Sum.inr i))) = i; rw [e.symm_apply_apply]; rfl⟩
  · intro d
    obtain ⟨x, rfl⟩ := e.surjective d
    rcases x with i | i
    · left; exact (fc.sameCycle_iff hm (e (Sum.inl i))).mpr ⟨i, rfl⟩
    · right; exact hin_sc i
  · intro i hm2
    refine ⟨?_, e (Sum.inr i), ?_, ?_⟩
    · intro heq
      have h1 : (finRotate m i).1 = i.1 := congrArg Fin.val heq.symm
      rw [finRotate_val_eq] at h1
      by_cases hi : i.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hi] at h1; omega
      · have hlast : i.1 + 1 = m := by omega
        rw [hlast, Nat.mod_self] at h1
        omega
    · change vtx (e.symm (e (Sum.inr i))) = i; rw [e.symm_apply_apply]; rfl
    · change vtx (e.symm ((e.permCongr α) (e (Sum.inr i)))) = finRotate m i
      rw [Equiv.permCongr_apply, e.symm_apply_apply, e.symm_apply_apply]
      rfl

/-! ### 3. Basic Local Primitives -/

/-- Insert a fresh fixed-point dart `p` right after `x` in both `M.ρ` and `M.facePerm`. -/
theorem exists_insertDart (M : Q4CMap W) (x : Fin M.n) :
    ∃ (M' : Q4CMap W) (ι : Fin M.n ↪ Fin M'.n) (p : Fin M'.n),
      p ∉ Set.range ι ∧
      (∀ d', d' = p ∨ d' ∈ Set.range ι) ∧
      (∀ d, M'.vtx (ι d) = M.vtx d) ∧ M'.vtx p = M.vtx x ∧
      M'.α p = p ∧ (∀ d, M'.α (ι d) = ι (M.α d)) ∧
      M'.ρ (ι x) = p ∧ M'.ρ p = ι (M.ρ x) ∧
      (∀ d, d ≠ x → M'.ρ (ι d) = ι (M.ρ d)) ∧
      M'.facePerm (ι x) = p ∧ M'.facePerm p = ι (M.facePerm x) ∧
      (∀ d, d ≠ x → M'.facePerm (ι d) = ι (M.facePerm d)) := by
  classical
  let ρ' : Perm (Option (Fin M.n)) := optionLiftPerm M.ρ * Equiv.swap (some x) none
  let α' : Perm (Option (Fin M.n)) := optionLiftPerm M.α
  let vtx' : Option (Fin M.n) → W := fun d ↦ M.vtx (d.getD x)
  let _ : Nonempty (Option (Fin M.n)) := ⟨none⟩
  have hα' : Function.Involutive α' := optionLiftPerm_involutive M.hα
  have hconn' : IsPretransitive (Subgroup.closure {ρ', α'}) (Option (Fin M.n)) :=
    isPretransitive_insertAfter M.hconn x
  have hsurj' : Function.Surjective vtx' := fun w ↦ by
    obtain ⟨d, rfl⟩ := M.hvtx_surj w
    exact ⟨some d, rfl⟩
  have hsame' : ∀ d₁ d₂ : Option (Fin M.n), ρ'.SameCycle d₁ d₂ ↔ vtx' d₁ = vtx' d₂ := by
    intro d₁ d₂
    rw [sameCycle_insertAfter_iff, M.hvtx_sameCycle]
  have heuler' : dartEulerChar ρ' α' = 2 := by
    rw [dartEulerChar_insertAfter, M.heuler]
  let e : Option (Fin M.n) ≃ Fin (Fintype.card (Option (Fin M.n))) :=
    Fintype.equivFin (Option (Fin M.n))
  let M' : Q4CMap W := ofPerm ρ' α' vtx' hα' hconn' hsurj' hsame' heuler'
  let ι : Fin M.n ↪ Fin M'.n := ⟨fun d ↦ e (some d), fun a b h ↦ Option.some.inj (e.injective h)⟩
  let p : Fin M'.n := e none
  refine ⟨M', ι, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨d, hd⟩; exact Option.some_ne_none d (e.injective hd)
  · intro d'
    obtain ⟨(_ | d), rfl⟩ := e.surjective d'
    · exact Or.inl rfl
    · exact Or.inr ⟨d, rfl⟩
  · intro d; change vtx' (e.symm (e (some d))) = M.vtx d; rw [e.symm_apply_apply]; rfl
  · change vtx' (e.symm (e none)) = M.vtx x; rw [e.symm_apply_apply]; rfl
  · change e (α' (e.symm (e none))) = e none; rw [e.symm_apply_apply]; rfl
  · intro d; change e (α' (e.symm (e (some d)))) = e (some (M.α d)); rw [e.symm_apply_apply]; rfl
  · change e (ρ' (e.symm (e (some x)))) = e none; rw [e.symm_apply_apply]; simp [ρ']
  · change e (ρ' (e.symm (e none))) = e (some (M.ρ x)); rw [e.symm_apply_apply]; simp [ρ']
  · intro d hdx
    change e (ρ' (e.symm (e (some d)))) = e (some (M.ρ d))
    rw [e.symm_apply_apply]
    have hne : (some d : Option (Fin M.n)) ≠ some x := fun h ↦ hdx (Option.some.inj h)
    simp [ρ', Equiv.swap_apply_of_ne_of_ne hne (Option.some_ne_none d)]
  · change e (α' (e.symm (e (ρ' (e.symm (e (some x))))))) = e none
    rw [e.symm_apply_apply, e.symm_apply_apply]; simp [ρ', α']
  · change e (α' (e.symm (e (ρ' (e.symm (e none)))))) = e (some (M.facePerm x))
    rw [e.symm_apply_apply, e.symm_apply_apply]; simp [ρ', α', facePerm]
  · intro d hdx
    change e (α' (e.symm (e (ρ' (e.symm (e (some d))))))) = e (some (M.facePerm d))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    have hne : (some d : Option (Fin M.n)) ≠ some x := fun h ↦ hdx (Option.some.inj h)
    simp [ρ', α', facePerm, Equiv.swap_apply_of_ne_of_ne hne (Option.some_ne_none d)]

/-- Delete a fixed-point dart `p` (`M.α p = p`) at a vertex of degree at least `2` (`M.ρ p ≠ p`). -/
theorem exists_deleteFixedDart (M : Q4CMap W) (p : Fin M.n)
    (hαp : M.α p = p) (hρp : M.ρ p ≠ p) :
    ∃ (M' : Q4CMap W) (ι : Fin M'.n ↪ Fin M.n),
      M'.n + 1 = M.n ∧
      (∀ d', ι d' ≠ p) ∧
      (∀ d, d ≠ p → d ∈ Set.range ι) ∧
      (∀ d', M'.vtx d' = M.vtx (ι d')) ∧
      (∀ d', ι (M'.α d') = M.α (ι d')) ∧
      (∀ d', ι (M'.ρ d') = if ι d' = M.ρ⁻¹ p then M.ρ p else M.ρ (ι d')) ∧
      (∀ d', ι (M'.facePerm d') =
        if ι d' = M.ρ⁻¹ p then M.facePerm p else M.facePerm (ι d')) ∧
      M'.toSimpleGraph = M.toSimpleGraph ∧
      involutionEdgeCount M'.α = involutionEdgeCount M.α := by
  classical
  let x : Fin M.n := M.ρ⁻¹ p
  have hρx : M.ρ x = p := M.ρ.apply_symm_apply p
  have hxp : x ≠ p := fun h ↦ hρp (h ▸ hρx)
  let ρ₁ : Perm (Fin M.n) := M.ρ * Equiv.swap x p
  have hρ₁_p : ρ₁ p = p := by simp [ρ₁, hρx]
  have hρ₁_x : ρ₁ x = M.ρ p := by simp [ρ₁]
  have hρ₁_other : ∀ d, d ≠ x → d ≠ p → ρ₁ d = M.ρ d := fun d hdx hdp ↦ by
    simp [ρ₁, Equiv.swap_apply_of_ne_of_ne hdx hdp]
  have hρ₁_inv : ∀ d, ρ₁ d ≠ p ↔ d ≠ p := fun d ↦
    ⟨fun h hd ↦ h (by rw [hd, hρ₁_p]), fun hd h ↦ hd (ρ₁.injective (h.trans hρ₁_p.symm))⟩
  have hα_inv : ∀ d, M.α d ≠ p ↔ d ≠ p := fun d ↦
    ⟨fun h hd ↦ h (by rw [hd, hαp]), fun hd h ↦ hd (M.α.injective (h.trans hαp.symm))⟩
  have hsc_ρ : M.ρ.SameCycle x p := ⟨1, by simpa using hρx⟩
  have hsc_φ : M.facePerm.SameCycle x p := ⟨1, by simp [facePerm, hρx, hαp]⟩
  have horb_ρ₁ : orbitCount ρ₁ = orbitCount M.ρ + 1 :=
    orbitCount_mul_swap_of_sameCycle hxp hsc_ρ
  have horb_φ₁ : orbitCount (M.α * ρ₁) = orbitCount (M.α * M.ρ) + 1 := by
    rw [show M.α * ρ₁ = M.facePerm * Equiv.swap x p by simp [ρ₁, facePerm, mul_assoc]]
    exact orbitCount_mul_swap_of_sameCycle hxp hsc_φ
  have heuler₁ : dartEulerChar ρ₁ M.α = 4 := by
    have hm := M.heuler
    rw [dartEulerChar_def] at hm ⊢
    rw [horb_ρ₁, horb_φ₁]
    omega
  let S := {d : Fin M.n // d ≠ p}
  let _ : Nonempty S := ⟨⟨x, hxp⟩⟩
  let ρS : Perm S := ρ₁.subtypePerm (p := fun d ↦ d ≠ p) hρ₁_inv
  let αS : Perm S := M.α.subtypePerm (p := fun d ↦ d ≠ p) hα_inv
  have hαS : Function.Involutive αS := fun ⟨d, _⟩ ↦ Subtype.ext (M.hα d)
  have heulerS : dartEulerChar ρS αS = 2 := by
    have hsub := dartEulerChar_subtype_ne_of_fixed hρ₁_p hαp hρ₁_inv hα_inv
    change dartEulerChar ρS αS + 2 = dartEulerChar ρ₁ M.α at hsub
    omega
  have hρS_same : ∀ a b : S, ρS.SameCycle a b ↔ M.vtx a.1 = M.vtx b.1 := by
    let f : Option S ≃ Fin M.n :=
      { toFun := fun o ↦ o.elim p Subtype.val
        invFun := fun d ↦ if h : d = p then none else some ⟨d, h⟩
        left_inv := by
          rintro (_ | ⟨d, hd⟩)
          · simp
          · simp [hd]
        right_inv := fun d ↦ by by_cases h : d = p <;> simp [h] }
    have hconj : f.permCongr (optionLiftPerm ρS * Equiv.swap (some ⟨x, hxp⟩) none) = M.ρ := by
      refine Equiv.ext fun d ↦ ?_
      rw [Equiv.permCongr_apply]
      by_cases hdp : d = p
      · have hsym : f.symm d = none := by simp [f, hdp]
        rw [hsym, hdp]
        simp only [Perm.mul_apply, Equiv.swap_apply_right, optionLiftPerm_some, f,
          Equiv.coe_fn_mk, Option.elim_some]
        exact hρ₁_x
      · by_cases hdx : d = x
        · have hsym : f.symm d = some ⟨x, hxp⟩ := by simp [f, hdx, hxp]
          rw [hsym, hdx]
          simp only [Perm.mul_apply, Equiv.swap_apply_left, optionLiftPerm_none, f,
            Equiv.coe_fn_mk, Option.elim_none]
          exact hρx.symm
        · have hsym : f.symm d = some ⟨d, hdp⟩ := by simp [f, hdp]
          rw [hsym]
          have hne_opt : (some ⟨d, hdp⟩ : Option S) ≠ some ⟨x, hxp⟩ :=
            fun h ↦ hdx (congrArg Subtype.val (Option.some.inj h))
          simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_opt (Option.some_ne_none _),
            optionLiftPerm_some, f, Equiv.coe_fn_mk, Option.elim_some]
          exact hρ₁_other d hdx hdp
    intro a b
    rw [← M.hvtx_sameCycle a.1 b.1, ← hconj, permCongr_sameCycle_iff]
    have ha : f.symm a.1 = some a := by simp [f, a.2]
    have hb : f.symm b.1 = some b := by simp [f, b.2]
    rw [ha, hb, sameCycle_insertAfter_iff]
    rfl
  have hsurjS : Function.Surjective (fun s : S ↦ M.vtx s.1) := by
    intro w
    obtain ⟨d, rfl⟩ := M.hvtx_surj w
    by_cases hdp : d = p
    · subst hdp; exact ⟨⟨x, hxp⟩, M.vtx_rot_inv d⟩
    · exact ⟨⟨d, hdp⟩, rfl⟩
  have hcovS : ∀ u v : W, M.toSimpleGraph.Adj u v →
      ∃ s : S, M.vtx s.1 = u ∧ M.vtx (αS s).1 = v := by
    intro u v ⟨hne, d, h1, h2⟩
    have hdp : d ≠ p := fun h ↦ hne (by rw [← h1, ← h2, h, hαp])
    exact ⟨⟨d, hdp⟩, h1, h2⟩
  have hconnS : IsPretransitive (Subgroup.closure {ρS, αS}) S :=
    isPretransitive_of_connected_covered hρS_same M.connected_toSimpleGraph hcovS
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let M' : Q4CMap W := ofPerm ρS αS (fun s ↦ M.vtx s.1) hαS hconnS hsurjS hρS_same heulerS
  let ι : Fin M'.n ↪ Fin M.n :=
    ⟨fun d' ↦ (e.symm d').1, fun a b h ↦ e.symm.injective (Subtype.ext h)⟩
  have hcardS : Fintype.card S + 1 = M.n := by
    have h := Fintype.card_subtype_compl (fun d : Fin M.n ↦ d = p)
    have h1 : Fintype.card {d : Fin M.n // d = p} = 1 := Fintype.card_unique
    rw [Fintype.card_fin, h1] at h
    have heq : Fintype.card S = Fintype.card {d : Fin M.n // ¬ d = p} := rfl
    have hpos : 0 < M.n := M.hn
    omega
  have hE_eq : involutionEdgeCount M'.α = involutionEdgeCount M.α := by
    change involutionEdgeCount (e.permCongr αS) = involutionEdgeCount M.α
    rw [involutionEdgeCount_permCongr]
    have h1 := two_mul_involutionEdgeCount hαS
    have h2 := two_mul_involutionEdgeCount M.hα
    let g : {s : S // αS s ≠ s} ≃ {d : Fin M.n // M.α d ≠ d} :=
      { toFun := fun ⟨⟨d, _⟩, hne⟩ ↦ ⟨d, fun h ↦ hne (Subtype.ext h)⟩
        invFun := fun ⟨d, hne⟩ ↦ ⟨⟨d, fun h ↦ hne (h ▸ hαp)⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hc := Fintype.card_congr g
    omega
  refine ⟨M', ι, hcardS, fun d' ↦ (e.symm d').2, ?_, fun _ ↦ rfl, ?_, ?_, ?_, ?_, hE_eq⟩
  · intro d hd
    refine ⟨e ⟨d, hd⟩, ?_⟩
    change (e.symm (e ⟨d, hd⟩)).1 = d
    rw [e.symm_apply_apply]
  · intro d'
    change (e.symm (e (αS (e.symm d')))).1 = M.α (e.symm d').1
    rw [e.symm_apply_apply]; rfl
  · intro d'
    change (e.symm (e (ρS (e.symm d')))).1 = if (e.symm d').1 = x then M.ρ p else M.ρ (e.symm d').1
    rw [e.symm_apply_apply]
    change ρ₁ (e.symm d').1 = _
    split_ifs with h
    · rw [h]; exact hρ₁_x
    · exact hρ₁_other _ h (e.symm d').2
  · intro d'
    change (e.symm (e (αS (e.symm (e (ρS (e.symm d'))))))).1 =
      if (e.symm d').1 = x then M.facePerm p else M.facePerm (e.symm d').1
    rw [e.symm_apply_apply, e.symm_apply_apply]
    change M.α (ρ₁ (e.symm d').1) = _
    split_ifs with h
    · rw [h, hρ₁_x]; rfl
    · rw [hρ₁_other _ h (e.symm d').2]; rfl
  · ext u v
    simp only [toSimpleGraph_adj]
    constructor
    · rintro ⟨hne, d', h1, h2⟩
      refine ⟨hne, ι d', h1, ?_⟩
      change M.vtx (e.symm (e (αS (e.symm d')))).1 = v at h2
      rw [e.symm_apply_apply] at h2
      exact h2
    · rintro ⟨hne, d, h1, h2⟩
      have hdp : d ≠ p := fun h ↦ hne (by rw [← h1, ← h2, h, hαp])
      refine ⟨hne, e ⟨d, hdp⟩, ?_, ?_⟩
      · change M.vtx (e.symm (e ⟨d, hdp⟩)).1 = u; rw [e.symm_apply_apply]; exact h1
      · change M.vtx (e.symm (e (αS (e.symm (e ⟨d, hdp⟩))))).1 = v
        rw [e.symm_apply_apply, e.symm_apply_apply]; exact h2

/-- Add a chord pairing two distinct fixed-point darts `p, q` in the same face cycle of `M`. -/
def addChord (M : Q4CMap W) (p q : Fin M.n) (hpq : p ≠ q)
    (hp : M.α p = p) (hq : M.α q = q) (hface : M.facePerm.SameCycle p q) : Q4CMap W where
  n := M.n
  ρ := M.ρ
  α := Equiv.swap p q * M.α
  vtx := M.vtx
  hα := fun d ↦ by
    by_cases hdp : d = p
    · subst hdp; simp [hp, hq]
    · by_cases hdq : d = q
      · subst hdq; simp [hp, hq]
      · have hαp : M.α d ≠ p := fun h ↦ hdp (by rw [← M.hα d, h, hp])
        have hαq : M.α d ≠ q := fun h ↦ hdq (by rw [← M.hα d, h, hq])
        simp [Equiv.swap_apply_of_ne_of_ne hαp hαq, M.hα d,
          Equiv.swap_apply_of_ne_of_ne hdp hdq]
  hconn := by
    set α' := Equiv.swap p q * M.α
    set H := Subgroup.closure ({M.ρ, α'} : Set (Perm (Fin M.n)))
    have hρH : M.ρ ∈ H := Subgroup.subset_closure (by simp)
    have hα'H : α' ∈ H := Subgroup.subset_closure (by simp)
    have hstep_α : ∀ d : Fin M.n, ∃ g : H, g • d = M.α d := by
      intro d
      by_cases hdp : d = p
      · subst hdp; exact ⟨1, by simp [hp]⟩
      · by_cases hdq : d = q
        · subst hdq; exact ⟨1, by simp [hq]⟩
        · have hαp : M.α d ≠ p := fun h ↦ hdp (by rw [← M.hα d, h, hp])
          have hαq : M.α d ≠ q := fun h ↦ hdq (by rw [← M.hα d, h, hq])
          refine ⟨⟨α', hα'H⟩, ?_⟩
          change (Equiv.swap p q) (M.α d) = M.α d
          exact Equiv.swap_apply_of_ne_of_ne hαp hαq
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨⟨g, hg⟩, hgab⟩ := M.hconn.exists_smul_eq a b
    change g a = b at hgab
    subst hgab
    have hwalk : ∀ s ∈ Subgroup.closure ({M.ρ, M.α} : Set (Perm (Fin M.n))),
        ∀ d : Fin M.n, ∃ g' : H, g' • d = s d := by
      intro s hs
      induction hs using Subgroup.closure_induction with
      | mem t ht =>
        intro d
        rcases ht with rfl | rfl
        · exact ⟨⟨M.ρ, hρH⟩, rfl⟩
        · exact hstep_α d
      | one => intro d; exact ⟨1, rfl⟩
      | mul s₁ s₂ _ _ ih₁ ih₂ =>
        intro d
        obtain ⟨g₂, hg₂⟩ := ih₂ d
        obtain ⟨g₁, hg₁⟩ := ih₁ (s₂ d)
        exact ⟨g₁ * g₂, by rw [mul_smul, hg₂, hg₁]; rfl⟩
      | inv s _ ih =>
        intro d
        obtain ⟨g', hg'⟩ := ih (s⁻¹ d)
        refine ⟨g'⁻¹, ?_⟩
        have hs : s (s⁻¹ d) = d := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        rw [hs] at hg'
        exact (congrArg (g'⁻¹ • ·) hg'.symm).trans (inv_smul_smul g' (s⁻¹ d))
    exact hwalk g hg a
  hn := M.hn
  hvtx_surj := M.hvtx_surj
  hvtx_sameCycle := M.hvtx_sameCycle
  heuler := by
    set α' := Equiv.swap p q * M.α
    have hα'_p : α' p = q := by simp [α', hp]
    have hdel : deleteInvolution α' p = M.α := by
      rw [deleteInvolution_def, hα'_p, Equiv.swap_mul_self_mul]
    have hne : α' p ≠ p := by rw [hα'_p]; exact hpq.symm
    have hE := involutionEdgeCount_deleteInvolution hne
    rw [hdel] at hE
    have hF : orbitCount (α' * M.ρ) = orbitCount (M.α * M.ρ) + 1 := by
      rw [show α' * M.ρ = Equiv.swap p q * M.facePerm by simp [α', facePerm, mul_assoc]]
      exact orbitCount_swap_mul_of_sameCycle hpq hface
    have hm := M.heuler
    rw [dartEulerChar_def] at hm ⊢
    omega

/-- Delete an active edge `{d, M.α d}` when deletion preserves connectivity. -/
def deleteEdge (M : Q4CMap W) (d : Fin M.n) (hd : M.α d ≠ d)
    (hconn' : IsPretransitive (Subgroup.closure {M.ρ, deleteInvolution M.α d}) (Fin M.n)) :
    Q4CMap W where
  n := M.n
  ρ := M.ρ
  α := deleteInvolution M.α d
  vtx := M.vtx
  hα := involutive_deleteInvolution M.hα d
  hconn := hconn'
  hn := M.hn
  hvtx_surj := M.hvtx_surj
  hvtx_sameCycle := M.hvtx_sameCycle
  heuler := by
    let _ : Nonempty (Fin M.n) := M.nonempty_darts
    by_cases hsc : (M.α * M.ρ).SameCycle d (M.α d)
    · exfalso
      have h4 := dartEulerChar_delete_of_sameCycle_face hd hsc
      have hle := dartEulerChar_le_two_of_isPretransitive hconn'
      rw [M.heuler] at h4
      omega
    · rw [dartEulerChar_delete_of_not_sameCycle_face hsc, M.heuler]

/-- Contract a non-loop edge `{d, M.α d}` (`M.vtx d ≠ M.vtx (M.α d)`), identifying
`v := M.vtx (M.α d)` with `u := M.vtx d` on `{w : W // w ≠ v}`. -/
theorem exists_contractEdge (M : Q4CMap W) (d : Fin M.n)
    (hne : M.vtx d ≠ M.vtx (M.α d)) :
    ∃ (M' : Q4CMap {w : W // w ≠ M.vtx (M.α d)})
      (q : W → {w : W // w ≠ M.vtx (M.α d)}),
      q (M.vtx (M.α d)) = ⟨M.vtx d, hne⟩ ∧
      (∀ w (hw : w ≠ M.vtx (M.α d)), q w = ⟨w, hw⟩) ∧
      (∀ a b : W, M.toSimpleGraph.Adj a b → q a ≠ q b → M'.toSimpleGraph.Adj (q a) (q b)) := by
  classical
  set u := M.vtx d
  set v := M.vtx (M.α d)
  let q : W → {w : W // w ≠ v} := fun w ↦ if h : w = v then ⟨u, hne⟩ else ⟨w, h⟩
  have hnot_sc : ¬ M.ρ.SameCycle d (M.α d) := fun h ↦ hne ((M.hvtx_sameCycle d (M.α d)).mp h)
  let ρ' := contractRot M.ρ M.α d
  have hρ'_def : ρ' = Equiv.swap d (M.α d) * M.ρ := contractRot_def M.ρ M.α d
  let α' := deleteInvolution M.α d
  have hconn' : IsPretransitive (Subgroup.closure {ρ', α'}) (Fin M.n) :=
    isPretransitive_closure_contractRot_deleteInvolution hnot_sc M.hconn
  have heuler' : dartEulerChar ρ' α' = 2 := by
    rw [dartEulerChar_contract_of_not_sameCycle M.hα hnot_sc, M.heuler]
  have hab' : (Equiv.swap d (M.α d) * M.ρ).SameCycle d (M.α d) :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (M.ρ.injective.mem_periodicPts (M.α d)) hnot_sc
  have hsame' : ∀ x y : Fin M.n, ρ'.SameCycle x y ↔ q (M.vtx x) = q (M.vtx y) := by
    intro x y
    rw [hρ'_def]
    constructor
    · intro hxy
      rcases hxy.sameCycle_or_of_swap_mul with h1 | ⟨hx, hy⟩
      · exact congrArg q ((M.hvtx_sameCycle x y).mp h1)
      · have hqx : q (M.vtx x) = ⟨u, hne⟩ := by
          rcases hx with h1 | h1
          · have hxu : M.vtx x = u := (M.hvtx_sameCycle x d).mp h1
            simp [q, hxu, hne]
          · have hxv : M.vtx x = v := (M.hvtx_sameCycle x (M.α d)).mp h1
            simp [q, hxv]
        have hqy : q (M.vtx y) = ⟨u, hne⟩ := by
          rcases hy with h1 | h1
          · have hyu : M.vtx y = u := (M.hvtx_sameCycle y d).mp h1
            simp [q, hyu, hne]
          · have hyv : M.vtx y = v := (M.hvtx_sameCycle y (M.α d)).mp h1
            simp [q, hyv]
        exact hqx.trans hqy.symm
    · intro hqxy
      by_cases hxy : M.vtx x = M.vtx y
      · exact hab'.swap_mul_of_sameCycle ((M.hvtx_sameCycle x y).mpr hxy)
      · have hcases : (M.vtx x = u ∧ M.vtx y = v) ∨ (M.vtx x = v ∧ M.vtx y = u) := by
          dsimp only [q] at hqxy
          split_ifs at hqxy with hx hy hy
          · exact (hxy (hx.trans hy.symm)).elim
          · right; exact ⟨hx, (congrArg Subtype.val hqxy).symm⟩
          · left; exact ⟨congrArg Subtype.val hqxy, hy⟩
          · exact (hxy (congrArg Subtype.val hqxy)).elim
        rcases hcases with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
        · have hx := hab'.swap_mul_of_sameCycle ((M.hvtx_sameCycle x d).mpr hxu)
          have hy := hab'.swap_mul_of_sameCycle ((M.hvtx_sameCycle y (M.α d)).mpr hyv)
          exact (hx.trans hab').trans hy.symm
        · have hx := hab'.swap_mul_of_sameCycle ((M.hvtx_sameCycle x (M.α d)).mpr hxv)
          have hy := hab'.swap_mul_of_sameCycle ((M.hvtx_sameCycle y d).mpr hyu)
          exact (hx.trans hab'.symm).trans hy.symm
  have hsurj' : Function.Surjective (q ∘ M.vtx) := by
    rintro ⟨w, hw⟩
    obtain ⟨x, hx⟩ := M.hvtx_surj w
    exact ⟨x, by simp [q, hx, hw]⟩
  let M' : Q4CMap {w : W // w ≠ v} :=
    { n := M.n, ρ := ρ', α := α', vtx := q ∘ M.vtx,
      hα := involutive_deleteInvolution M.hα d, hconn := hconn', hn := M.hn,
      hvtx_surj := hsurj', hvtx_sameCycle := hsame', heuler := heuler' }
  refine ⟨M', q, by simp [q, u, v], fun w hw ↦ by simp [q, v, hw],
    fun a b ⟨_, e, hea, heb⟩ hqne ↦ ⟨hqne, e, by simp [M', hea], ?_⟩⟩
  have hed : e ≠ d := fun h ↦ hqne (by rw [← hea, ← heb, h]; simp [q, u, v, hne])
  have heαd : e ≠ M.α d := fun h ↦ hqne (by rw [← hea, ← heb, h, M.hα d]; simp [q, u, v, hne])
  change q (M.vtx (deleteInvolution M.α d e)) = q b
  rw [deleteInvolution_apply_of_ne M.hα hed heαd, heb]

end Q4CMap

end SimpleGraph
