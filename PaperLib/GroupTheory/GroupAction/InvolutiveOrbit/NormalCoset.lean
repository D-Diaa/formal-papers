/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupAction.InvolutiveOrbit.Basic
public import Mathlib.GroupTheory.IndexNormal

import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Setoid-Compatible Involutions and Index-Two Normal Coset Orbit Splitting

This module develops compatible quotient involutions on setoids and chiral orbit splitting upon
restriction from a group `G` to an involutive-coset or index-two normal subgroup `H`:

1. **Compatible quotient involutions and extended equivalence relations**:
   Given `s : Setoid X` and `m : X → X` preserving `s` up to `s (m (m x)) x`, `m` descends to an
   involution `PaperLib.Setoid.quotientMapInvolution` on `Quotient s`, while the extended relation
   `s x y ∨ s (m x) y` defines `PaperLib.Setoid.involutiveExtension` whose quotient is canonically
   equivalent (`PaperLib.Setoid.quotientInvolutiveExtensionEquiv`) to the involutive orbit quotient
   of `Quotient s`.
2. **Index-two coset characterizations and normal-coset orbit splitting**:
   Subgroups of index `2` are characterized via covering coset elements `g₀ ∉ H` with
   `g₀ ^ 2 ∈ H` and `G = H ∪ g₀ H`. For `[Group G] [MulAction G X]`, `H : Subgroup G` normal in
   `G`, and `g₀ : G`, left action by `g₀` descends to a quotient map
   `PaperLib.MulAction.cosetOrbitInvolution` on `X / H` (which is an involution whenever
   `g₀ ^ 2 ∈ H`) whose achiral classes are characterized by fixed points in `g₀ • (H : Set G)`.
   When `G = H ∪ g₀ H` and `g₀ ^ 2 ∈ H`, the involutive extension of `MulAction.orbitRel H X`
   equals `MulAction.orbitRel G X`, identifying `X / G` with the involutive orbit quotient of
   `X / H`, while for `g₀ ∉ H` achirality and chirality reduce to `MulAction.stabilizer G x ≤ H`
   and relative index `H.relIndex (MulAction.stabilizer G x) = 2`.
3. **Representative-independent index-two splitting**:
   Specializing to arbitrary `H.index = 2` yields representative-independent Burnside-type orbit
   splitting, illustrated privately on `Fin 3 × Fin 3` under `Equiv.Perm (Fin 3)` and
   `alternatingGroup (Fin 3)`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Setoid.quotientMapInvolution`, `PaperLib.Setoid.involutiveExtension`,
  `PaperLib.Setoid.quotientInvolutiveExtensionEquiv`: compatible quotient involution, extended
  equivalence relation, and canonical bijection onto the involutive orbit quotient.
- `PaperLib.MulAction.cosetOrbitInvolution`,
  `PaperLib.MulAction.orbitQuotientEquivInvolutiveOrbitQuotient`: normal-coset involution on `X / H`
  and identification of `X / G` when `G = H ∪ g₀ H`.

## Main results

- `PaperLib.Setoid.involutive_quotientMapInvolution`,
  `PaperLib.Setoid.isAchiral_quotientMapInvolution_mk_iff`,
  `PaperLib.Setoid.isChiral_quotientMapInvolution_mk_iff`,
  `PaperLib.Setoid.le_involutiveExtension`,
  `PaperLib.Setoid.involutiveExtension_iff_orbitSetoid`,
  `PaperLib.Setoid.card_quotient_involutiveExtension`,
  `PaperLib.Setoid.card_quotient_eq_achiralCount_add_two_mul_chiralOrbitCount`,
  `PaperLib.Setoid.two_mul_card_quotient_involutiveExtension`: quotient involution laws and
  census identities.
- `PaperLib.Subgroup.index_eq_two_of_notMem_sq_mem_and_cover`,
  `PaperLib.Subgroup.exists_notMem_sq_mem_and_cover_of_index_eq_two`: index-two coset-cover
  characterizations.
- `PaperLib.MulAction.orbitRel_smul_of_normal`,
  `PaperLib.MulAction.orbitRel_smul_smul_of_sq_mem`,
  `PaperLib.MulAction.involutive_cosetOrbitInvolution`,
  `PaperLib.MulAction.isAchiral_cosetOrbitInvolution_mk_iff`,
  `PaperLib.MulAction.involutiveExtension_orbitRel_eq`,
  `PaperLib.MulAction.isAchiral_cosetOrbitInvolution_mk_iff_not_stabilizer_le`,
  `PaperLib.MulAction.not_stabilizer_le_iff_relIndex_eq_two`,
  `PaperLib.MulAction.isChiral_cosetOrbitInvolution_mk_iff_stabilizer_le`,
  `PaperLib.MulAction.two_mul_card_orbitQuotient_of_cover`,
  `PaperLib.MulAction.two_mul_card_orbitQuotient_of_index_eq_two`,
  `PaperLib.MulAction.two_mul_card_orbitQuotient_eq_card_add_card_not_stabilizer_le`: stabilizer
  criteria and cover / index-two orbit splitting formulas.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2–5,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer,
  Ch. 3, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

setoid, quotient involution, involutive orbit, normal subgroup, index two, chiral orbit
-/

public section

open scoped Pointwise

open MulAction (orbitRel stabilizer)

namespace PaperLib

namespace Setoid

section CompatibleInvolution

variable {X : Type*}

/-- Given a setoid `s : Setoid X` and a self-map `m : X → X` preserving `s`, the descended map on
`Quotient s` sending `⟦x⟧ ↦ ⟦m x⟧`. -/
def quotientMapInvolution (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y)) : Quotient s → Quotient s :=
  Quotient.map m hm_resp

/-- `PaperLib.Setoid.quotientMapInvolution` maps `Quotient.mk s x` to `Quotient.mk s (m x)`. -/
@[simp, grind =]
theorem quotientMapInvolution_mk (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y)) (x : X) :
    quotientMapInvolution s m hm_resp (Quotient.mk s x) = Quotient.mk s (m x) := by
  rfl

/-- When `m (m x)` is `s`-equivalent to `x` for every `x : X`, the descended map
`PaperLib.Setoid.quotientMapInvolution s m hm_resp` is an involution on `Quotient s`. -/
theorem involutive_quotientMapInvolution (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y))
    (hm_inv : ∀ x : X, s (m (m x)) x) :
    Function.Involutive (quotientMapInvolution s m hm_resp) :=
  Quotient.ind fun x ↦ Quotient.sound (hm_inv x)

/-- A class `Quotient.mk s x` is achiral under `PaperLib.Setoid.quotientMapInvolution` if and only
if `s (m x) x`. -/
@[grind =]
theorem isAchiral_quotientMapInvolution_mk_iff (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y)) {x : X} :
    Function.IsAchiral (quotientMapInvolution s m hm_resp) (Quotient.mk s x) ↔ s (m x) x := by
  rw [Function.isAchiral_iff, quotientMapInvolution_mk, Quotient.eq]

/-- A class `Quotient.mk s x` is chiral under `PaperLib.Setoid.quotientMapInvolution` if and only
if `¬ s (m x) x`. -/
@[grind =]
theorem isChiral_quotientMapInvolution_mk_iff (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y)) {x : X} :
    Function.IsChiral (quotientMapInvolution s m hm_resp) (Quotient.mk s x) ↔ ¬ s (m x) x := by
  rw [Function.isChiral_iff, quotientMapInvolution_mk, ne_eq, Quotient.eq]

/-- The involutive extension `≈_m` of `s : Setoid X` along a `Setoid`-compatible map `m : X → X`
satisfying `s (m (m x)) x`, relating `x` and `y` when `s x y ∨ s (m x) y`. -/
@[instance_reducible]
def involutiveExtension (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y))
    (hm_inv : ∀ x : X, s (m (m x)) x) : Setoid X where
  r x y := s x y ∨ s (m x) y
  iseqv := by
    refine ⟨fun x ↦ Or.inl (s.refl x), ?_, ?_⟩
    · rintro x y (hxy | hxy)
      · exact Or.inl (s.symm hxy)
      · exact Or.inr (s.trans (s.symm (hm_resp hxy)) (hm_inv x))
    · rintro x y z (hxy | hxy) (hyz | hyz)
      · exact Or.inl (s.trans hxy hyz)
      · exact Or.inr (s.trans (hm_resp hxy) hyz)
      · exact Or.inr (s.trans hxy hyz)
      · exact Or.inl (s.trans (s.symm (hm_inv x)) (s.trans (hm_resp hxy) hyz))

/-- Logical characterization of `PaperLib.Setoid.involutiveExtension`: `x` and `y` are related if
and only if `s x y ∨ s (m x) y`. -/
theorem involutiveExtension_iff (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y))
    (hm_inv : ∀ x : X, s (m (m x)) x) {x y : X} :
    involutiveExtension s m hm_resp hm_inv x y ↔ s x y ∨ s (m x) y :=
  Iff.rfl

/-- Every `s`-related pair is related under `PaperLib.Setoid.involutiveExtension`. -/
theorem le_involutiveExtension (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y))
    (hm_inv : ∀ x : X, s (m (m x)) x) :
    s ≤ involutiveExtension s m hm_resp hm_inv :=
  fun _ _ hxy ↦ Or.inl hxy

/-- Two elements `x, y : X` are related under `PaperLib.Setoid.involutiveExtension` if and only
if their `s`-classes are related under the involutive orbit setoid of
`PaperLib.Setoid.quotientMapInvolution`. -/
theorem involutiveExtension_iff_orbitSetoid (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y))
    (hm_inv : ∀ x : X, s (m (m x)) x) {x y : X} :
    involutiveExtension s m hm_resp hm_inv x y ↔
      (involutive_quotientMapInvolution s m hm_resp hm_inv).orbitSetoid
        (Quotient.mk s x) (Quotient.mk s y) := by
  rw [involutiveExtension_iff, Function.Involutive.orbitRel_iff, Quotient.eq,
    quotientMapInvolution_mk, eq_comm (a := Quotient.mk s y), Quotient.eq]

/-- Constructive equivalence identifying `Quotient (involutiveExtension s m hm_resp hm_inv)` with
the involutive orbit quotient `(involutive_quotientMapInvolution s m hm_resp hm_inv).OrbitQuotient`
via `⟦x⟧ ↦ orbitMk ⟦x⟧`. -/
def quotientInvolutiveExtensionEquiv (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y))
    (hm_inv : ∀ x : X, s (m (m x)) x) :
    Quotient (involutiveExtension s m hm_resp hm_inv) ≃
      (involutive_quotientMapInvolution s m hm_resp hm_inv).OrbitQuotient where
  toFun := Quotient.lift
    (fun x ↦ (involutive_quotientMapInvolution s m hm_resp hm_inv).orbitMk (Quotient.mk s x))
    fun _ _ hxy ↦ by
      rw [Function.Involutive.orbitMk_def, Function.Involutive.orbitMk_def]
      exact Quotient.sound ((involutiveExtension_iff_orbitSetoid s m hm_resp hm_inv).mp hxy)
  invFun := Quotient.lift
    (Quotient.lift (fun x ↦ Quotient.mk (involutiveExtension s m hm_resp hm_inv) x)
      fun _ _ hxy ↦ Quotient.sound (le_involutiveExtension s m hm_resp hm_inv hxy))
    (Quotient.ind₂ fun _ _ hxy ↦ Quotient.sound
      ((involutiveExtension_iff_orbitSetoid s m hm_resp hm_inv).mpr hxy))
  left_inv := Quotient.ind fun x ↦ by
    change Quotient.lift _ _
      ((involutive_quotientMapInvolution s m hm_resp hm_inv).orbitMk (Quotient.mk s x)) = _
    rw [Function.Involutive.orbitMk_def]
    rfl
  right_inv c := by
    let hinv := involutive_quotientMapInvolution s m hm_resp hm_inv
    induction c using hinv.orbitQuotient_inductionOn with | h q =>
    induction q using Quotient.inductionOn with | h x =>
    change Quotient.lift _ _ (Quotient.lift _ _ (hinv.orbitMk (Quotient.mk s x))) = _
    rw [Function.Involutive.orbitMk_def, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk,
      Function.Involutive.orbitMk_def]

/-- Forward evaluation of `PaperLib.Setoid.quotientInvolutiveExtensionEquiv` on
`Quotient.mk _ x`. -/
@[simp]
theorem quotientInvolutiveExtensionEquiv_mk (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y))
    (hm_inv : ∀ x : X, s (m (m x)) x) (x : X) :
    quotientInvolutiveExtensionEquiv s m hm_resp hm_inv
        (Quotient.mk (involutiveExtension s m hm_resp hm_inv) x) =
      (involutive_quotientMapInvolution s m hm_resp hm_inv).orbitMk (Quotient.mk s x) := by
  rfl

/-- Inverse evaluation of `PaperLib.Setoid.quotientInvolutiveExtensionEquiv` on
`orbitMk (Quotient.mk s x)`. -/
@[simp]
theorem quotientInvolutiveExtensionEquiv_symm_orbitMk (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y))
    (hm_inv : ∀ x : X, s (m (m x)) x) (x : X) :
    (quotientInvolutiveExtensionEquiv s m hm_resp hm_inv).symm
        ((involutive_quotientMapInvolution s m hm_resp hm_inv).orbitMk (Quotient.mk s x)) =
      Quotient.mk (involutiveExtension s m hm_resp hm_inv) x := by
  change Quotient.lift _ _
    ((involutive_quotientMapInvolution s m hm_resp hm_inv).orbitMk (Quotient.mk s x)) = _
  rw [Function.Involutive.orbitMk_def]
  rfl

/-- The cardinality `Nat.card (Quotient (involutiveExtension ...))` equals the total orbit count of
the descended quotient involution (in particular when `Quotient s` is finite). -/
theorem card_quotient_involutiveExtension (s : Setoid X) (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y))
    (hm_inv : ∀ x : X, s (m (m x)) x) :
    Nat.card (Quotient (involutiveExtension s m hm_resp hm_inv)) =
      (involutive_quotientMapInvolution s m hm_resp hm_inv).totalOrbitCount := by
  rw [Function.Involutive.totalOrbitCount_def]
  exact Nat.card_congr (quotientInvolutiveExtensionEquiv s m hm_resp hm_inv)

/-- When `Quotient s` is finite, its cardinality decomposes into achiral classes and chiral pairs
of `PaperLib.Setoid.quotientMapInvolution`. -/
theorem card_quotient_eq_achiralCount_add_two_mul_chiralOrbitCount (s : Setoid X)
    [Finite (Quotient s)] (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y))
    (hm_inv : ∀ x : X, s (m (m x)) x) :
    Nat.card (Quotient s) =
      (involutive_quotientMapInvolution s m hm_resp hm_inv).achiralCount +
        2 * (involutive_quotientMapInvolution s m hm_resp hm_inv).chiralOrbitCount := by
  let hinv := involutive_quotientMapInvolution s m hm_resp hm_inv
  exact hinv.card_eq_achiralCount_add_two_mul_chiralOrbitCount

/-- When `Quotient s` is finite, twice the cardinality of the extended quotient equals
`Nat.card (Quotient s)` plus the achiral count of `PaperLib.Setoid.quotientMapInvolution`. -/
theorem two_mul_card_quotient_involutiveExtension (s : Setoid X) [Finite (Quotient s)] (m : X → X)
    (hm_resp : ∀ ⦃x y : X⦄, s x y → s (m x) (m y))
    (hm_inv : ∀ x : X, s (m (m x)) x) :
    2 * Nat.card (Quotient (involutiveExtension s m hm_resp hm_inv)) =
      Nat.card (Quotient s) +
        (involutive_quotientMapInvolution s m hm_resp hm_inv).achiralCount := by
  rw [card_quotient_involutiveExtension]
  let hinv := involutive_quotientMapInvolution s m hm_resp hm_inv
  exact hinv.two_mul_totalOrbitCount_eq_card_add_achiralCount

end CompatibleInvolution

end Setoid

namespace Subgroup

section IndexTwoCoset

variable {G : Type*} [Group G]

/-- If `g₀ ∉ H`, `g₀ ^ 2 ∈ H`, and `G = H ∪ g₀ H`, then `H` has index `2` in `G`. -/
theorem index_eq_two_of_notMem_sq_mem_and_cover (H : Subgroup G) {g₀ : G}
    (hg₀H : g₀ ∉ H) (hg₀ : g₀ ^ 2 ∈ H)
    (hcov : ∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G)) :
    H.index = 2 := by
  rw [_root_.Subgroup.index_eq_two_iff_exists_notMem_and']
  refine ⟨g₀, hg₀H, fun b ↦ ?_⟩
  rcases hcov b with hb | hb
  · exact Or.inr hb
  · rw [mem_leftCoset_iff] at hb
    refine Or.inl ?_
    have heq : g₀ * b = g₀ ^ 2 * (g₀⁻¹ * b) := by group
    rw [heq]
    exact H.mul_mem hg₀ hb

/-- Every subgroup `H : Subgroup G` of index `2` admits an element `g₀ ∉ H` satisfying
`g₀ ^ 2 ∈ H` and `∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G)`. -/
theorem exists_notMem_sq_mem_and_cover_of_index_eq_two {H : Subgroup G} (hH : H.index = 2) :
    ∃ g₀ ∉ H, g₀ ^ 2 ∈ H ∧ ∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G) := by
  obtain ⟨g₀, hg₀H, _⟩ := _root_.Subgroup.index_eq_two_iff_exists_notMem_and'.mp hH
  refine ⟨g₀, hg₀H, _root_.Subgroup.sq_mem_of_index_two hH g₀, fun g ↦ ?_⟩
  by_cases hg : g ∈ H
  · exact Or.inl hg
  · refine Or.inr ?_
    rw [mem_leftCoset_iff]
    have hg₀inv : g₀⁻¹ ∉ H := mt H.inv_mem_iff.mp hg₀H
    exact (_root_.Subgroup.mul_mem_iff_of_index_two hH).mpr (iff_of_false hg₀inv hg)

end IndexTwoCoset

end Subgroup

namespace MulAction

section NormalCosetSplitting

variable {G X : Type*} [Group G] [MulAction G X]

/-- Left action `x ↦ g₀ • x` by any `g₀ : G` preserves the `H`-orbit relation
`MulAction.orbitRel H X` whenever `H` is normal in `G`. -/
theorem orbitRel_smul_of_normal (H : Subgroup G) [hN : H.Normal] (g₀ : G)
    ⦃x y : X⦄ (hxy : orbitRel H X x y) :
    orbitRel H X (g₀ • x) (g₀ • y) := by
  obtain ⟨h, rfl⟩ := hxy
  refine ⟨⟨g₀ * h * g₀⁻¹, hN.conj_mem h h.2 g₀⟩, ?_⟩
  change (g₀ * (h : G) * g₀⁻¹) • g₀ • y = g₀ • (h : G) • y
  rw [mul_smul, mul_smul, inv_smul_smul]

/-- Whenever `g₀ ^ 2 ∈ H`, iterating `x ↦ g₀ • x` twice lands in the same `H`-orbit as `x`. -/
theorem orbitRel_smul_smul_of_sq_mem (H : Subgroup G) {g₀ : G} (hg₀ : g₀ ^ 2 ∈ H) (x : X) :
    orbitRel H X (g₀ • g₀ • x) x :=
  ⟨⟨g₀ ^ 2, hg₀⟩, by change (g₀ ^ 2) • x = g₀ • g₀ • x; rw [sq, mul_smul]⟩

/-- For a normal subgroup `H : Subgroup G` and `g₀ : G`, the descended quotient map `τ_{H, g₀}` on
`MulAction.orbitRel.Quotient H X` sending `⟦x⟧_H ↦ ⟦g₀ • x⟧_H` (an involution whenever
`g₀ ^ 2 ∈ H`). -/
def cosetOrbitInvolution (H : Subgroup G) [H.Normal] (g₀ : G) :
    orbitRel.Quotient H X → orbitRel.Quotient H X :=
  Setoid.quotientMapInvolution (orbitRel H X) (g₀ • ·) (orbitRel_smul_of_normal H g₀)

/-- `PaperLib.MulAction.cosetOrbitInvolution` maps the `H`-orbit class of `x` to that of
`g₀ • x`. -/
@[simp, grind =]
theorem cosetOrbitInvolution_mk (H : Subgroup G) [H.Normal] (g₀ : G) (x : X) :
    cosetOrbitInvolution (X := X) H g₀ (Quotient.mk (orbitRel H X) x) =
      Quotient.mk (orbitRel H X) (g₀ • x) := by
  rfl

/-- `PaperLib.MulAction.cosetOrbitInvolution` is an involution on
`MulAction.orbitRel.Quotient H X` whenever `g₀ ^ 2 ∈ H`. -/
theorem involutive_cosetOrbitInvolution (H : Subgroup G) [H.Normal] (g₀ : G) (hg₀ : g₀ ^ 2 ∈ H) :
    Function.Involutive (cosetOrbitInvolution (X := X) H g₀) :=
  Setoid.involutive_quotientMapInvolution (orbitRel H X) (g₀ • ·)
    (orbitRel_smul_of_normal H g₀) (orbitRel_smul_smul_of_sq_mem H hg₀)

/-- An `H`-orbit class `⟦x⟧_H` is achiral under `PaperLib.MulAction.cosetOrbitInvolution` if and
only if some element `g` in the left coset `g₀ • (H : Set G)` fixes `x`. -/
theorem isAchiral_cosetOrbitInvolution_mk_iff (H : Subgroup G) [hN : H.Normal] (g₀ : G) {x : X} :
    Function.IsAchiral (cosetOrbitInvolution (X := X) H g₀) (Quotient.mk (orbitRel H X) x) ↔
      ∃ g ∈ g₀ • (H : Set G), g • x = x := by
  rw [Function.isAchiral_iff, cosetOrbitInvolution_mk, Quotient.eq]
  constructor
  · rintro ⟨h, hh⟩
    change (h : G) • x = g₀ • x at hh
    have hconj : g₀⁻¹ * (h : G)⁻¹ * g₀ ∈ H := hN.conj_mem' (h : G)⁻¹ (H.inv_mem h.2) g₀
    refine ⟨(h : G)⁻¹ * g₀, ?_, ?_⟩
    · rw [mem_leftCoset_iff]
      simpa [mul_assoc] using hconj
    · rw [mul_smul, ← hh, inv_smul_smul]
  · rintro ⟨g, hg, hgx⟩
    rw [mem_leftCoset_iff] at hg
    have hconj : g₀ * (g₀⁻¹ * g)⁻¹ * g₀⁻¹ ∈ H := hN.conj_mem _ (H.inv_mem hg) g₀
    refine ⟨⟨g₀ * (g₀⁻¹ * g)⁻¹ * g₀⁻¹, hconj⟩, ?_⟩
    change (g₀ * (g₀⁻¹ * g)⁻¹ * g₀⁻¹) • x = g₀ • x
    have hg_eq : g₀ * (g₀⁻¹ * g)⁻¹ * g₀⁻¹ = g₀ * g⁻¹ := by group
    rw [hg_eq, mul_smul]
    congr 1
    exact inv_smul_eq_iff.mpr hgx.symm

/-- When `G = H ∪ g₀ H`, the involutive extension of `MulAction.orbitRel H X` along `g₀ • ·`
coincides with the full `G`-orbit relation `MulAction.orbitRel G X`. -/
theorem involutiveExtension_orbitRel_eq (H : Subgroup G) [H.Normal] (g₀ : G) (hg₀ : g₀ ^ 2 ∈ H)
    (hcov : ∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G)) :
    Setoid.involutiveExtension (orbitRel H X) (g₀ • ·)
      (orbitRel_smul_of_normal H g₀) (orbitRel_smul_smul_of_sq_mem H hg₀) = orbitRel G X := by
  ext x y
  rw [Setoid.involutiveExtension_iff]
  constructor
  · rintro (⟨h, rfl⟩ | ⟨h, hh⟩)
    · exact ⟨h, rfl⟩
    · change (h : G) • y = g₀ • x at hh
      exact ⟨g₀⁻¹ * (h : G), by change (g₀⁻¹ * (h : G)) • y = x; rw [mul_smul, hh, inv_smul_smul]⟩
  · rintro ⟨g, rfl⟩
    rcases hcov g with hg | hg
    · exact Or.inl ⟨⟨g, hg⟩, rfl⟩
    · rw [mem_leftCoset_iff] at hg
      have hmem : g₀ ^ 2 * (g₀⁻¹ * g) ∈ H := H.mul_mem hg₀ hg
      refine Or.inr ⟨⟨g₀ ^ 2 * (g₀⁻¹ * g), hmem⟩, ?_⟩
      change (g₀ ^ 2 * (g₀⁻¹ * g)) • y = g₀ • g • y
      have heq : g₀ ^ 2 * (g₀⁻¹ * g) = g₀ * g := by group
      rw [heq, mul_smul]

/-- When `G = H ∪ g₀ H`, canonical equivalence identifying `MulAction.orbitRel.Quotient G X` with
the involutive orbit quotient of `MulAction.orbitRel.Quotient H X` under
`PaperLib.MulAction.cosetOrbitInvolution`. -/
def orbitQuotientEquivInvolutiveOrbitQuotient (H : Subgroup G) [H.Normal] (g₀ : G)
    (hg₀ : g₀ ^ 2 ∈ H) (hcov : ∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G)) :
    orbitRel.Quotient G X ≃ (involutive_cosetOrbitInvolution (X := X) H g₀ hg₀).OrbitQuotient :=
  (Quotient.congrRight fun x y ↦ by
    have hext := involutiveExtension_orbitRel_eq (X := X) H g₀ hg₀ hcov
    exact Iff.of_eq (congrArg (fun r : Setoid X ↦ r x y) hext.symm)).trans
    (Setoid.quotientInvolutiveExtensionEquiv (orbitRel H X) (g₀ • ·)
      (orbitRel_smul_of_normal H g₀) (orbitRel_smul_smul_of_sq_mem H hg₀))

/-- Forward evaluation of `PaperLib.MulAction.orbitQuotientEquivInvolutiveOrbitQuotient` on
`Quotient.mk (orbitRel G X) x`. -/
@[simp]
theorem orbitQuotientEquivInvolutiveOrbitQuotient_mk (H : Subgroup G) [H.Normal] (g₀ : G)
    (hg₀ : g₀ ^ 2 ∈ H) (hcov : ∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G)) (x : X) :
    orbitQuotientEquivInvolutiveOrbitQuotient (X := X) H g₀ hg₀ hcov
        (Quotient.mk (orbitRel G X) x) =
      (involutive_cosetOrbitInvolution (X := X) H g₀ hg₀).orbitMk
        (Quotient.mk (orbitRel H X) x) := by
  exact Setoid.quotientInvolutiveExtensionEquiv_mk (orbitRel H X) (g₀ • ·)
    (orbitRel_smul_of_normal H g₀) (orbitRel_smul_smul_of_sq_mem H hg₀) x

/-- Inverse evaluation of `PaperLib.MulAction.orbitQuotientEquivInvolutiveOrbitQuotient` on
`orbitMk (Quotient.mk (orbitRel H X) x)`. -/
@[simp]
theorem orbitQuotientEquivInvolutiveOrbitQuotient_symm_orbitMk (H : Subgroup G) [H.Normal]
    (g₀ : G) (hg₀ : g₀ ^ 2 ∈ H) (hcov : ∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G)) (x : X) :
    (orbitQuotientEquivInvolutiveOrbitQuotient (X := X) H g₀ hg₀ hcov).symm
        ((involutive_cosetOrbitInvolution (X := X) H g₀ hg₀).orbitMk
          (Quotient.mk (orbitRel H X) x)) =
      Quotient.mk (orbitRel G X) x :=
  (Equiv.symm_apply_eq _).mpr
    (orbitQuotientEquivInvolutiveOrbitQuotient_mk (X := X) H g₀ hg₀ hcov x).symm

/-- When `G = H ∪ g₀ H` and `g₀ ∉ H`, the `H`-orbit class `⟦x⟧_H` is achiral under
`PaperLib.MulAction.cosetOrbitInvolution` if and only if `¬ MulAction.stabilizer G x ≤ H`. -/
theorem isAchiral_cosetOrbitInvolution_mk_iff_not_stabilizer_le
    (H : Subgroup G) [H.Normal] {g₀ : G}
    (hcov : ∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G)) (hg₀H : g₀ ∉ H) {x : X} :
    Function.IsAchiral (cosetOrbitInvolution (X := X) H g₀) (Quotient.mk (orbitRel H X) x) ↔
      ¬ stabilizer G x ≤ H := by
  rw [isAchiral_cosetOrbitInvolution_mk_iff]
  constructor
  · rintro ⟨g, hg, hgx⟩ hle
    rw [mem_leftCoset_iff] at hg
    have hgH : g ∈ H := hle hgx
    exact hg₀H (by simpa using H.mul_mem hgH (H.inv_mem hg))
  · intro hnotle
    obtain ⟨g, hgx, hgH⟩ : ∃ g ∈ stabilizer G x, g ∉ H := by
      by_contra! h
      exact hnotle h
    exact ⟨g, (hcov g).resolve_left hgH, hgx⟩

/-- When `G = H ∪ g₀ H`, `g₀ ^ 2 ∈ H`, and `g₀ ∉ H`, `¬ MulAction.stabilizer G x ≤ H` holds if and
only if `[Stab_G(x) : Stab_G(x) ∩ H] = 2`, expressed as `H.relIndex (stabilizer G x) = 2`. -/
theorem not_stabilizer_le_iff_relIndex_eq_two
    (H : Subgroup G) {g₀ : G} (hg₀ : g₀ ^ 2 ∈ H)
    (hcov : ∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G)) (hg₀H : g₀ ∉ H) {x : X} :
    ¬ stabilizer G x ≤ H ↔ H.relIndex (stabilizer G x) = 2 := by
  have hH2 : H.index = 2 := Subgroup.index_eq_two_of_notMem_sq_mem_and_cover H hg₀H hg₀ hcov
  have hN : H.Normal := _root_.Subgroup.normal_of_index_eq_two hH2
  have hdvd : H.relIndex (stabilizer G x) ∣ 2 :=
    hH2 ▸ _root_.Subgroup.relIndex_dvd_index_of_normal H (stabilizer G x)
  constructor
  · intro hnotle
    have hne1 : H.relIndex (stabilizer G x) ≠ 1 :=
      mt _root_.Subgroup.relIndex_eq_one.mp hnotle
    have hle2 : H.relIndex (stabilizer G x) ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hne0 : H.relIndex (stabilizer G x) ≠ 0 := fun h0 ↦ by simp [h0] at hdvd
    omega
  · intro hrel hle
    have h1 : H.relIndex (stabilizer G x) = 1 := _root_.Subgroup.relIndex_eq_one.mpr hle
    omega

/-- When `G = H ∪ g₀ H` and `g₀ ∉ H`, the `H`-orbit class `⟦x⟧_H` is chiral under
`PaperLib.MulAction.cosetOrbitInvolution` if and only if `MulAction.stabilizer G x ≤ H`. -/
theorem isChiral_cosetOrbitInvolution_mk_iff_stabilizer_le
    (H : Subgroup G) [H.Normal] {g₀ : G}
    (hcov : ∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G)) (hg₀H : g₀ ∉ H) {x : X} :
    Function.IsChiral (cosetOrbitInvolution (X := X) H g₀) (Quotient.mk (orbitRel H X) x) ↔
      stabilizer G x ≤ H := by
  rw [Function.isChiral_iff_not_isAchiral,
    isAchiral_cosetOrbitInvolution_mk_iff_not_stabilizer_le H hcov hg₀H, not_not]

/-- Whenever `X / H` is finite and `G = H ∪ g₀ H` with `H` normal and `g₀ ^ 2 ∈ H`, twice the
number of `G`-orbits equals the number of `H`-orbits plus the achiral count of
`PaperLib.MulAction.cosetOrbitInvolution`. -/
theorem two_mul_card_orbitQuotient_of_cover
    (H : Subgroup G) [H.Normal] [Finite (orbitRel.Quotient H X)] {g₀ : G} (hg₀ : g₀ ^ 2 ∈ H)
    (hcov : ∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G)) :
    2 * Nat.card (orbitRel.Quotient G X) =
      Nat.card (orbitRel.Quotient H X) +
        (involutive_cosetOrbitInvolution (X := X) H g₀ hg₀).achiralCount := by
  rw [Nat.card_congr (orbitQuotientEquivInvolutiveOrbitQuotient (X := X) H g₀ hg₀ hcov),
    ← Function.Involutive.totalOrbitCount_def]
  let hinv := involutive_cosetOrbitInvolution (X := X) H g₀ hg₀
  exact hinv.two_mul_totalOrbitCount_eq_card_add_achiralCount

/-- Index-two Burnside orbit splitting: for any `H : Subgroup G` of index `2`, any `g₀ : G` with
`g₀ ^ 2 ∈ H` and `G = H ∪ g₀ H`, and finite `X / H`,
`2 * Nat.card (X / G) = Nat.card (X / H) + achiralCount`. -/
theorem two_mul_card_orbitQuotient_of_index_eq_two
    {H : Subgroup G} (hH : H.index = 2) [Finite (orbitRel.Quotient H X)] {g₀ : G}
    (hg₀ : g₀ ^ 2 ∈ H) (hcov : ∀ g : G, g ∈ H ∨ g ∈ g₀ • (H : Set G)) :
    2 * Nat.card (orbitRel.Quotient G X) =
      Nat.card (orbitRel.Quotient H X) +
        (@involutive_cosetOrbitInvolution G X _ _ H
          (_root_.Subgroup.normal_of_index_eq_two hH) g₀ hg₀).achiralCount := by
  have hN : H.Normal := _root_.Subgroup.normal_of_index_eq_two hH
  exact two_mul_card_orbitQuotient_of_cover H hg₀ hcov

/-- Representative-independent index-two orbit splitting: for any subgroup `H : Subgroup G` with
`H.index = 2` and `[Finite (MulAction.orbitRel.Quotient H X)]`, twice the number of `G`-orbits
equals the number of `H`-orbits plus the number of `H`-orbit classes whose representatives have
`G`-stabilizers not contained in `H`. -/
theorem two_mul_card_orbitQuotient_eq_card_add_card_not_stabilizer_le
    {H : Subgroup G} (hH : H.index = 2) [Finite (orbitRel.Quotient H X)] :
    2 * Nat.card (orbitRel.Quotient G X) =
      Nat.card (orbitRel.Quotient H X) +
        Nat.card {q : orbitRel.Quotient H X //
          ∃ x : X, q = Quotient.mk (orbitRel H X) x ∧ ¬ stabilizer G x ≤ H} := by
  have hN : H.Normal := _root_.Subgroup.normal_of_index_eq_two hH
  obtain ⟨g₀, hg₀H, hg₀, hcov⟩ := Subgroup.exists_notMem_sq_mem_and_cover_of_index_eq_two hH
  rw [two_mul_card_orbitQuotient_of_cover H hg₀ hcov, Function.Involutive.achiralCount_def]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ ?_)
  induction q using Quotient.inductionOn with | h x =>
  rw [isAchiral_cosetOrbitInvolution_mk_iff_not_stabilizer_le H hcov hg₀H]
  refine ⟨fun hx ↦ ⟨x, rfl, hx⟩, ?_⟩
  rintro ⟨y, hxy, hy⟩
  have hyAch :
      Function.IsAchiral (cosetOrbitInvolution (X := X) H g₀) (Quotient.mk (orbitRel H X) y) :=
    (isAchiral_cosetOrbitInvolution_mk_iff_not_stabilizer_le H hcov hg₀H).mpr hy
  exact (isAchiral_cosetOrbitInvolution_mk_iff_not_stabilizer_le H hcov hg₀H).mp
    (hxy.symm ▸ hyAch)

end NormalCosetSplitting

section AlternatingFinThreeWitness

private lemma swap_zero_one_notMem_alternatingGroup_fin_three :
    Equiv.swap (0 : Fin 3) 1 ∉ alternatingGroup (Fin 3) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide

private lemma perm_fin_three_mem_or_mem_leftCoset_alternatingGroup (g : Equiv.Perm (Fin 3)) :
    g ∈ alternatingGroup (Fin 3) ∨
      g ∈ Equiv.swap (0 : Fin 3) 1 • (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) := by
  by_cases hg : g ∈ alternatingGroup (Fin 3)
  · exact Or.inl hg
  · refine Or.inr ?_
    rw [mem_leftCoset_iff]
    have hswap : (Equiv.swap (0 : Fin 3) 1)⁻¹ ∉ alternatingGroup (Fin 3) :=
      mt (alternatingGroup (Fin 3)).inv_mem_iff.mp swap_zero_one_notMem_alternatingGroup_fin_three
    exact (_root_.Subgroup.mul_mem_iff_of_index_two alternatingGroup.index_eq_two).mpr
      (iff_of_false hswap hg)

private lemma not_stabilizer_perm_fin_three_diag_le_alternatingGroup :
    ¬ stabilizer (Equiv.Perm (Fin 3)) ((0 : Fin 3), (0 : Fin 3)) ≤ alternatingGroup (Fin 3) := by
  intro hle
  have hstab :
      Equiv.swap (1 : Fin 3) 2 ∈ stabilizer (Equiv.Perm (Fin 3)) ((0 : Fin 3), (0 : Fin 3)) := by
    rw [_root_.MulAction.mem_stabilizer_iff]
    decide
  have halt : Equiv.swap (1 : Fin 3) 2 ∈ alternatingGroup (Fin 3) := hle hstab
  rw [Equiv.Perm.mem_alternatingGroup] at halt
  revert halt
  decide

private lemma stabilizer_perm_fin_three_offDiag_le_alternatingGroup :
    stabilizer (Equiv.Perm (Fin 3)) ((0 : Fin 3), (1 : Fin 3)) ≤ alternatingGroup (Fin 3) := by
  intro g hg
  rw [_root_.MulAction.mem_stabilizer_iff] at hg
  have hg1 : g = 1 := by
    revert hg g
    decide
  rw [hg1]
  exact (alternatingGroup (Fin 3)).one_mem

private lemma isAchiral_alternatingGroup_fin_three_diag :
    Function.IsAchiral
      (cosetOrbitInvolution (X := Fin 3 × Fin 3) (alternatingGroup (Fin 3)) (Equiv.swap 0 1))
      (Quotient.mk (orbitRel (alternatingGroup (Fin 3)) (Fin 3 × Fin 3)) (0, 0)) :=
  (isAchiral_cosetOrbitInvolution_mk_iff_not_stabilizer_le (alternatingGroup (Fin 3))
    perm_fin_three_mem_or_mem_leftCoset_alternatingGroup
    swap_zero_one_notMem_alternatingGroup_fin_three).mpr
    not_stabilizer_perm_fin_three_diag_le_alternatingGroup

private lemma isChiral_alternatingGroup_fin_three_offDiag :
    Function.IsChiral
      (cosetOrbitInvolution (X := Fin 3 × Fin 3) (alternatingGroup (Fin 3)) (Equiv.swap 0 1))
      (Quotient.mk (orbitRel (alternatingGroup (Fin 3)) (Fin 3 × Fin 3)) (0, 1)) :=
  (isChiral_cosetOrbitInvolution_mk_iff_stabilizer_le (alternatingGroup (Fin 3))
    perm_fin_three_mem_or_mem_leftCoset_alternatingGroup
    swap_zero_one_notMem_alternatingGroup_fin_three).mpr
    stabilizer_perm_fin_three_offDiag_le_alternatingGroup

private def s3ProdOrbitClassifier (p : Fin 3 × Fin 3) : Bool :=
  decide (p.1 = p.2)

private lemma s3ProdOrbitClassifier_smul (g : Equiv.Perm (Fin 3)) (p : Fin 3 × Fin 3) :
    s3ProdOrbitClassifier (g • p) = s3ProdOrbitClassifier p := by
  simp [s3ProdOrbitClassifier, g.injective.eq_iff]

private lemma s3ProdOrbitRel_rep (p : Fin 3 × Fin 3) :
    orbitRel (Equiv.Perm (Fin 3)) (Fin 3 × Fin 3)
      (if s3ProdOrbitClassifier p then (0, 0) else (0, 1)) p := by
  change ∃ g : Equiv.Perm (Fin 3), g • p = if s3ProdOrbitClassifier p then (0, 0) else (0, 1)
  revert p
  decide

private def s3ProdOrbitEquivBool :
    orbitRel.Quotient (Equiv.Perm (Fin 3)) (Fin 3 × Fin 3) ≃ Bool where
  toFun := Quotient.lift s3ProdOrbitClassifier fun a b ⟨g, hg⟩ ↦ by
    change g • b = a at hg
    rw [← hg, s3ProdOrbitClassifier_smul]
  invFun b := Quotient.mk _ (if b then (0, 0) else (0, 1))
  left_inv := Quotient.ind fun p ↦ Quotient.sound (s3ProdOrbitRel_rep p)
  right_inv b := by cases b <;> rfl

private lemma card_orbitQuotient_perm_fin_three_prod :
    Nat.card (orbitRel.Quotient (Equiv.Perm (Fin 3)) (Fin 3 × Fin 3)) = 2 := by
  rw [Nat.card_congr s3ProdOrbitEquivBool]
  simp

private def a3ProdOrbitClassifier (p : Fin 3 × Fin 3) : Fin 3 :=
  if p.1 = p.2 then 0
  else if p.2 = p.1 + 1 then 1
  else 2

private lemma a3ProdOrbitClassifier_smul (g : Equiv.Perm (Fin 3))
    (hg : g ∈ alternatingGroup (Fin 3)) (p : Fin 3 × Fin 3) :
    a3ProdOrbitClassifier (g • p) = a3ProdOrbitClassifier p := by
  rw [Equiv.Perm.mem_alternatingGroup] at hg
  revert p hg g
  decide

private def a3ProdOrbitRep : Fin 3 → Fin 3 × Fin 3
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)

private lemma a3ProdOrbitRel_rep (p : Fin 3 × Fin 3) :
    orbitRel (alternatingGroup (Fin 3)) (Fin 3 × Fin 3)
      (a3ProdOrbitRep (a3ProdOrbitClassifier p)) p := by
  suffices ∃ g : Equiv.Perm (Fin 3), Equiv.Perm.sign g = 1 ∧
      g • p = a3ProdOrbitRep (a3ProdOrbitClassifier p) by
    obtain ⟨g, hg, hgp⟩ := this
    exact ⟨⟨g, Equiv.Perm.mem_alternatingGroup.mpr hg⟩, hgp⟩
  revert p
  decide

private def a3ProdOrbitEquivFinThree :
    orbitRel.Quotient (alternatingGroup (Fin 3)) (Fin 3 × Fin 3) ≃ Fin 3 where
  toFun := Quotient.lift a3ProdOrbitClassifier fun a b ⟨⟨g, hgA⟩, hg⟩ ↦ by
    change g • b = a at hg
    rw [← hg, a3ProdOrbitClassifier_smul g hgA b]
  invFun i := Quotient.mk _ (a3ProdOrbitRep i)
  left_inv := Quotient.ind fun p ↦ Quotient.sound (a3ProdOrbitRel_rep p)
  right_inv i := by fin_cases i <;> rfl

private lemma card_orbitQuotient_alternatingGroup_fin_three_prod :
    Nat.card (orbitRel.Quotient (alternatingGroup (Fin 3)) (Fin 3 × Fin 3)) = 3 := by
  rw [Nat.card_congr a3ProdOrbitEquivFinThree]
  simp

private lemma achiralCount_alternatingGroup_fin_three_prod :
    (involutive_cosetOrbitInvolution (X := Fin 3 × Fin 3) (alternatingGroup (Fin 3))
      (Equiv.swap 0 1)
      (_root_.Subgroup.sq_mem_of_index_two alternatingGroup.index_eq_two
        (Equiv.swap 0 1))).achiralCount = 1 := by
  have hsplit := two_mul_card_orbitQuotient_of_cover (X := Fin 3 × Fin 3)
    (alternatingGroup (Fin 3))
    (_root_.Subgroup.sq_mem_of_index_two alternatingGroup.index_eq_two (Equiv.swap 0 1))
    perm_fin_three_mem_or_mem_leftCoset_alternatingGroup
  rw [card_orbitQuotient_perm_fin_three_prod,
    card_orbitQuotient_alternatingGroup_fin_three_prod] at hsplit
  omega

private lemma chiralOrbitCount_alternatingGroup_fin_three_prod :
    (involutive_cosetOrbitInvolution (X := Fin 3 × Fin 3) (alternatingGroup (Fin 3))
      (Equiv.swap 0 1)
      (_root_.Subgroup.sq_mem_of_index_two alternatingGroup.index_eq_two
        (Equiv.swap 0 1))).chiralOrbitCount = 1 := by
  let hinv := involutive_cosetOrbitInvolution (X := Fin 3 × Fin 3) (alternatingGroup (Fin 3))
    (Equiv.swap 0 1)
    (_root_.Subgroup.sq_mem_of_index_two alternatingGroup.index_eq_two (Equiv.swap 0 1))
  have hsum := hinv.card_eq_achiralCount_add_two_mul_chiralOrbitCount
  rw [card_orbitQuotient_alternatingGroup_fin_three_prod,
    achiralCount_alternatingGroup_fin_three_prod] at hsum
  omega

-- Non-vacuity and non-tautology sanity check on `𝔄₃ ≤ 𝔖₃` acting diagonally on `Fin 3 × Fin 3`.
example :
    Function.IsAchiral
        (cosetOrbitInvolution (X := Fin 3 × Fin 3) (alternatingGroup (Fin 3)) (Equiv.swap 0 1))
        (Quotient.mk (orbitRel (alternatingGroup (Fin 3)) (Fin 3 × Fin 3)) (0, 0)) ∧
      Function.IsChiral
        (cosetOrbitInvolution (X := Fin 3 × Fin 3) (alternatingGroup (Fin 3)) (Equiv.swap 0 1))
        (Quotient.mk (orbitRel (alternatingGroup (Fin 3)) (Fin 3 × Fin 3)) (0, 1)) ∧
      Nat.card (orbitRel.Quotient (Equiv.Perm (Fin 3)) (Fin 3 × Fin 3)) = 2 ∧
      Nat.card (orbitRel.Quotient (alternatingGroup (Fin 3)) (Fin 3 × Fin 3)) = 3 ∧
      (involutive_cosetOrbitInvolution (X := Fin 3 × Fin 3) (alternatingGroup (Fin 3))
        (Equiv.swap 0 1)
        (_root_.Subgroup.sq_mem_of_index_two alternatingGroup.index_eq_two
          (Equiv.swap 0 1))).achiralCount = 1 ∧
      (involutive_cosetOrbitInvolution (X := Fin 3 × Fin 3) (alternatingGroup (Fin 3))
        (Equiv.swap 0 1)
        (_root_.Subgroup.sq_mem_of_index_two alternatingGroup.index_eq_two
          (Equiv.swap 0 1))).chiralOrbitCount = 1 :=
  ⟨isAchiral_alternatingGroup_fin_three_diag,
   isChiral_alternatingGroup_fin_three_offDiag,
   card_orbitQuotient_perm_fin_three_prod,
   card_orbitQuotient_alternatingGroup_fin_three_prod,
   achiralCount_alternatingGroup_fin_three_prod,
   chiralOrbitCount_alternatingGroup_fin_three_prod⟩

end AlternatingFinThreeWitness

end MulAction

end PaperLib
