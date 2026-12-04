/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
# Free Group Actions, Stabilizer Unions, and Diagonal Product Freeness

This module develops free (semiregular) left group actions, the stabilizer union
$\Sigma(G, X) = \bigcup_{x \in X} \mathrm{Stab}_G(x)$, and freeness criteria for diagonal group
actions on Cartesian products `X × Y`:

1. **Stabilizer union**: `PaperLib.MulAction.actionStabilizerSet G X` collects all elements of `G`
   fixing at least one point of `X`, with membership characterization
   `PaperLib.MulAction.mem_actionStabilizerSet_iff`, union representation
   `PaperLib.MulAction.actionStabilizerSet_eq_iUnion_stabilizer`, and identity containment
   `PaperLib.MulAction.one_mem_actionStabilizerSet` when `[Nonempty X]`.
2. **Free actions**: `PaperLib.MulAction.IsFreeAction G X` states that no non-identity element of
   `G` fixes any point of `X`. We prove equivalence with Mathlib's `IsCancelSMul G X`
   (`PaperLib.MulAction.isFreeAction_iff_isCancelSMul`), triviality of all point stabilizers
   (`PaperLib.MulAction.isFreeAction_iff_forall_stabilizer_eq_bot`), and stabilizer-union
   containment/equality (`PaperLib.MulAction.isFreeAction_iff_stabilizerSet_subset_one`,
   `PaperLib.MulAction.isFreeAction_iff_stabilizerSet_eq_one`).
3. **Diagonal product freeness**: for `G` acting diagonally on `X × Y`, the stabilizer union
   satisfies `PaperLib.MulAction.actionStabilizerSet_prod`
   ($\Sigma(G, X \times Y) = \Sigma(G, X) \cap \Sigma(G, Y)$), giving pointwise and
   stabilizer-intersection freeness characterizations
   (`PaperLib.MulAction.isFreeAction_prod_iff`,
   `PaperLib.MulAction.isFreeAction_prod_iff_stabilizerSet_inter_subset_one`,
   `PaperLib.MulAction.isFreeAction_prod_iff_stabilizerSet_inter_eq_one`).
4. **Canonical examples and coset absorption divisibility**: left regular multiplication of any
   group `G` on itself is free (`PaperLib.MulAction.isFreeAction_leftMul`), conjugation of any
   nontrivial group is not free (`PaperLib.MulAction.not_isFreeAction_conjAct`), and any subgroup
   `P ≤ G` of a finite group stabilizing `S ⊆ G` by right multiplication satisfies
   `Nat.card P ∣ Set.ncard S` (`PaperLib.MulAction.card_subgroup_dvd_ncard_of_mul_mem`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.MulAction.actionStabilizerSet`: the stabilizer union
  `{g : G | ∃ x : X, g • x = x}` of a left group action.
- `PaperLib.MulAction.IsFreeAction`: predicate asserting that every non-identity element of `G`
  acts on `X` without fixed points.

## Main results

- `PaperLib.MulAction.actionStabilizerSet_eq_iUnion_stabilizer`,
  `PaperLib.MulAction.one_mem_actionStabilizerSet`: union representation and identity membership
  for the stabilizer union.
- `PaperLib.MulAction.isFreeAction_iff_isCancelSMul`,
  `PaperLib.MulAction.isFreeAction_iff_forall_stabilizer_eq_bot`,
  `PaperLib.MulAction.isFreeAction_iff_stabilizerSet_subset_one`,
  `PaperLib.MulAction.isFreeAction_iff_stabilizerSet_eq_one`: equivalent characterizations of free
  group actions.
- `PaperLib.MulAction.actionStabilizerSet_prod`,
  `PaperLib.MulAction.isFreeAction_prod_iff`,
  `PaperLib.MulAction.isFreeAction_prod_iff_stabilizerSet_inter_subset_one`,
  `PaperLib.MulAction.isFreeAction_prod_iff_stabilizerSet_inter_eq_one`: stabilizer-union
  intersection identity and freeness criteria for diagonal product actions.
- `PaperLib.MulAction.isFreeAction_leftMul`,
  `PaperLib.MulAction.not_isFreeAction_conjAct`,
  `PaperLib.MulAction.card_subgroup_dvd_ncard_of_mul_mem`: freeness of left multiplication,
  non-freeness of conjugation for nontrivial groups, and coset-absorption divisibility.

## References

- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer-Verlag, New York (1996), Chapter 1, DOI `10.1007/978-1-4612-0731-3`.
- H. Wielandt, *Finite Permutation Groups*, Academic Press, New York (1964), Chapter I.

## Tags

free group action, semiregular action, stabilizer union, diagonal action, product action
-/

public section

namespace PaperLib.MulAction

/-! ### Stabilizer union of a group action -/

section StabilizerSet

variable (G : Type*) [Group G] (X : Type*) [MulAction G X]

/-- The stabilizer union `{g : G | ∃ x : X, g • x = x}` of a left group action of `G` on `X`,
consisting of all elements of `G` that fix at least one point of `X`. -/
@[expose]
def actionStabilizerSet : Set G :=
  {g : G | ∃ x : X, g • x = x}

/-- Definitional unfolding of `PaperLib.MulAction.actionStabilizerSet`. -/
theorem actionStabilizerSet_def :
    actionStabilizerSet G X = {g : G | ∃ x : X, g • x = x} :=
  rfl

/-- An element `g : G` belongs to `PaperLib.MulAction.actionStabilizerSet G X` if and only if it
fixes some point `x : X`. -/
@[grind =]
theorem mem_actionStabilizerSet_iff {g : G} :
    g ∈ actionStabilizerSet G X ↔ ∃ x : X, g • x = x :=
  Iff.rfl

/-- `PaperLib.MulAction.actionStabilizerSet G X` equals the union of all point stabilizers
`MulAction.stabilizer G x`. -/
theorem actionStabilizerSet_eq_iUnion_stabilizer :
    actionStabilizerSet G X = ⋃ x : X, (_root_.MulAction.stabilizer G x : Set G) := by
  ext g
  simp only [mem_actionStabilizerSet_iff, Set.mem_iUnion, SetLike.mem_coe,
    _root_.MulAction.mem_stabilizer_iff]

/-- Whenever `X` is nonempty, the identity `1 : G` lies in
`PaperLib.MulAction.actionStabilizerSet G X`. -/
theorem one_mem_actionStabilizerSet [Nonempty X] :
    (1 : G) ∈ actionStabilizerSet G X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (mem_actionStabilizerSet_iff G X).2 ⟨x, one_smul G x⟩

end StabilizerSet

/-! ### Free group actions and equivalent characterizations -/

section FreeAction

variable (G : Type*) [Group G] (X : Type*) [MulAction G X]

/-- A left action of a group `G` on a type `X` is free (or semiregular) if every non-identity
element `g ≠ 1` acts on `X` without fixed points. -/
@[expose]
def IsFreeAction : Prop :=
  ∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x

/-- Definitional unfolding of `PaperLib.MulAction.IsFreeAction`. -/
theorem isFreeAction_def :
    IsFreeAction G X = (∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x) :=
  rfl

/-- Characterization of `PaperLib.MulAction.IsFreeAction G X` via fixed-point-freeness of
non-identity elements. -/
@[grind =]
theorem isFreeAction_iff :
    IsFreeAction G X ↔ ∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x :=
  Iff.rfl

/-- A group action of `G` on `X` is free if and only if it satisfies Mathlib's `IsCancelSMul G X`
(left scalar multiplication is cancellative in the acting variable). -/
theorem isFreeAction_iff_isCancelSMul :
    IsFreeAction G X ↔ IsCancelSMul G X := by
  constructor
  · intro hfree
    refine ⟨fun {g₁ g₂} {x} hgx ↦ ?_⟩
    by_contra hne
    have hinv : g₂⁻¹ * g₁ ≠ 1 := by
      intro h1
      exact hne (inv_mul_eq_one.mp h1).symm
    have hfix : (g₂⁻¹ * g₁) • x = x := by
      rw [mul_smul, hgx, inv_smul_smul]
    exact hfree (g₂⁻¹ * g₁) hinv x hfix
  · intro hcancel g hg x hgx
    have h1 : g • x = (1 : G) • x := by
      rwa [one_smul]
    exact hg (hcancel.right_cancel' g 1 x h1)

/-- A group action of `G` on `X` is free if and only if every point stabilizer
`MulAction.stabilizer G x` is trivial (`⊥`). -/
theorem isFreeAction_iff_forall_stabilizer_eq_bot :
    IsFreeAction G X ↔ ∀ x : X, _root_.MulAction.stabilizer G x = ⊥ := by
  constructor
  · intro hfree x
    ext g
    simp only [_root_.MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
    constructor
    · intro hgx
      by_contra hg
      exact hfree g hg x hgx
    · rintro rfl
      exact one_smul G x
  · intro hbot g hg x hgx
    have hmem : g ∈ _root_.MulAction.stabilizer G x :=
      (_root_.MulAction.mem_stabilizer_iff).2 hgx
    rw [hbot x, Subgroup.mem_bot] at hmem
    exact hg hmem

/-- A group action of `G` on `X` is free if and only if its stabilizer union is contained in
`{1}`. -/
theorem isFreeAction_iff_stabilizerSet_subset_one :
    IsFreeAction G X ↔ actionStabilizerSet G X ⊆ {1} := by
  constructor
  · intro hfree g hg
    obtain ⟨x, hgx⟩ := (mem_actionStabilizerSet_iff G X).1 hg
    rw [Set.mem_singleton_iff]
    by_contra hne
    exact hfree g hne x hgx
  · intro hsub g hg x hgx
    have hmem : g ∈ actionStabilizerSet G X := (mem_actionStabilizerSet_iff G X).2 ⟨x, hgx⟩
    exact hg (Set.mem_singleton_iff.1 (hsub hmem))

/-- For a nonempty `G`-set `X`, the action of `G` on `X` is free if and only if its stabilizer
union equals `{1}`. -/
theorem isFreeAction_iff_stabilizerSet_eq_one [Nonempty X] :
    IsFreeAction G X ↔ actionStabilizerSet G X = {1} := by
  rw [isFreeAction_iff_stabilizerSet_subset_one, Set.Subset.antisymm_iff]
  exact ⟨fun h ↦ ⟨h, Set.singleton_subset_iff.2 (one_mem_actionStabilizerSet G X)⟩, fun h ↦ h.left⟩

end FreeAction

/-! ### Diagonal product actions and freeness criteria -/

section ProdAction

variable (G : Type*) [Group G] (X : Type*) [MulAction G X] (Y : Type*) [MulAction G Y]

/-- The stabilizer union of the diagonal action of `G` on `X × Y` is the intersection of the
stabilizer unions on `X` and `Y`. -/
theorem actionStabilizerSet_prod :
    actionStabilizerSet G (X × Y) = actionStabilizerSet G X ∩ actionStabilizerSet G Y := by
  ext g
  simp only [mem_actionStabilizerSet_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨x, y⟩, hxy⟩
    have hpair : g • x = x ∧ g • y = y := Prod.mk.inj hxy
    exact ⟨⟨x, hpair.left⟩, ⟨y, hpair.right⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x, y), Prod.ext hx hy⟩

/-- The diagonal action of `G` on `X × Y` is free if and only if every non-identity element of `G`
acts without fixed points on at least one factor. -/
theorem isFreeAction_prod_iff :
    IsFreeAction G (X × Y) ↔
      ∀ g : G, g ≠ 1 → (∀ x : X, g • x ≠ x) ∨ (∀ y : Y, g • y ≠ y) := by
  constructor
  · intro hfree g hg
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hnot
    exact hfree g hg (x, y) (Prod.ext hx hy)
  · intro hdisj g hg p hp
    rcases p with ⟨x, y⟩
    have hpair : g • x = x ∧ g • y = y := Prod.mk.inj hp
    rcases hdisj g hg with hx | hy
    · exact hx x hpair.left
    · exact hy y hpair.right

/-- The diagonal action of `G` on `X × Y` is free if and only if the intersection of the factor
stabilizer unions is contained in `{1}`. -/
theorem isFreeAction_prod_iff_stabilizerSet_inter_subset_one :
    IsFreeAction G (X × Y) ↔ actionStabilizerSet G X ∩ actionStabilizerSet G Y ⊆ {1} := by
  rw [isFreeAction_iff_stabilizerSet_subset_one, actionStabilizerSet_prod]

/-- When both `X` and `Y` are nonempty, the diagonal action of `G` on `X × Y` is free if and only
if the intersection of the factor stabilizer unions equals `{1}`. -/
theorem isFreeAction_prod_iff_stabilizerSet_inter_eq_one [Nonempty X] [Nonempty Y] :
    IsFreeAction G (X × Y) ↔ actionStabilizerSet G X ∩ actionStabilizerSet G Y = {1} := by
  rw [isFreeAction_iff_stabilizerSet_eq_one, actionStabilizerSet_prod]

end ProdAction

/-! ### Canonical examples: left regular action and conjugation action -/

section Examples

/-- The left regular action of any group `G` on itself by left multiplication is free. -/
theorem isFreeAction_leftMul (G : Type*) [Group G] :
    IsFreeAction G G := by
  intro g hg x hgx
  exact hg (mul_right_cancel (hgx.trans (one_mul x).symm))

/-- The conjugation action of any nontrivial group `G` on itself is not free, because every
non-identity element fixes `1 : G`. -/
theorem not_isFreeAction_conjAct (G : Type*) [Group G] [Nontrivial G] :
    ¬ IsFreeAction (ConjAct G) G := by
  intro hfree
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hc : ConjAct.toConjAct g ≠ 1 := by
    intro h1
    exact hg ((map_eq_one_iff ConjAct.toConjAct (ConjAct.toConjAct.injective)).mp h1)
  have hfix : ConjAct.toConjAct g • (1 : G) = 1 := by
    rw [ConjAct.toConjAct_smul, mul_one, mul_inv_cancel]
  exact hfree (ConjAct.toConjAct g) hc (1 : G) hfix

-- Boundary check: on the empty type, any action is vacuously free while the stabilizer union is
-- empty (not `{1}`), showing `[Nonempty X]` is sharp in `isFreeAction_iff_stabilizerSet_eq_one`.
example (G : Type*) [Group G] [MulAction G Empty] :
    IsFreeAction G Empty ∧ actionStabilizerSet G Empty = ∅ := by
  refine ⟨fun _ _ x ↦ x.elim, ?_⟩
  ext g
  simp only [mem_actionStabilizerSet_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro x
  exact x.elim

-- Non-free factors with a free diagonal product: `C₂ × C₃` acting on `C₂` via the first
-- projection and on `C₃` via the second projection has non-free factors whose stabilizer unions
-- intersect trivially, yielding a free diagonal action on `C₂ × C₃`.
example :
    let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 3)
    let instFst : MulAction G (Multiplicative (ZMod 2)) :=
      _root_.MulAction.compHom (Multiplicative (ZMod 2)) (MonoidHom.fst _ _)
    let instSnd : MulAction G (Multiplicative (ZMod 3)) :=
      _root_.MulAction.compHom (Multiplicative (ZMod 3)) (MonoidHom.snd _ _)
    let instProd : MulAction G (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) :=
      @Prod.mulAction G (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) _ instFst instSnd
    ¬ @IsFreeAction G _ (Multiplicative (ZMod 2)) instFst ∧
      ¬ @IsFreeAction G _ (Multiplicative (ZMod 3)) instSnd ∧
      @IsFreeAction G _ (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) instProd := by
  intro G instFst instSnd instProd
  refine ⟨?_, ?_, ?_⟩
  · intro hfree
    let g : G := (1, Multiplicative.ofAdd (1 : ZMod 3))
    have hg : g ≠ 1 := by
      intro h1
      have h2 : Multiplicative.ofAdd (1 : ZMod 3) = 1 := congrArg Prod.snd h1
      have h3 : (1 : ZMod 3) = 0 := Multiplicative.ofAdd.injective h2
      exact absurd h3 (by decide)
    exact hfree g hg 1 (one_mul 1)
  · intro hfree
    let g : G := (Multiplicative.ofAdd (1 : ZMod 2), 1)
    have hg : g ≠ 1 := by
      intro h1
      have h2 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg Prod.fst h1
      have h3 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h2
      exact absurd h3 (by decide)
    exact hfree g hg 1 (one_mul 1)
  · rw [@isFreeAction_prod_iff_stabilizerSet_inter_eq_one G _
      (Multiplicative (ZMod 2)) instFst (Multiplicative (ZMod 3)) instSnd _ _]
    ext ⟨a, b⟩
    simp only [Set.mem_inter_iff, mem_actionStabilizerSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      exact Prod.ext
        (mul_right_cancel (hx.trans (one_mul x).symm))
        (mul_right_cancel (hy.trans (one_mul y).symm))
    · rintro h
      cases h
      exact ⟨⟨1, one_mul 1⟩, ⟨1, one_mul 1⟩⟩

end Examples

section CosetDivisibility

/-- If a subgroup `P ≤ G` of a finite group stabilizes a subset `S ⊆ G` under right
multiplication, then `Nat.card P ∣ Set.ncard S`. -/
theorem card_subgroup_dvd_ncard_of_mul_mem {G : Type*} [Group G] [Finite G]
    (P : Subgroup G) {S : Set G} (hinv : ∀ w ∈ S, ∀ h ∈ P, w * h ∈ S) :
    Nat.card P ∣ Set.ncard S := by
  suffices hrec : ∀ k : ℕ, ∀ T : Set G, Set.ncard T = k →
      (∀ w ∈ T, ∀ h ∈ P, w * h ∈ T) → Nat.card P ∣ k from
    hrec (Set.ncard S) S rfl hinv
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hTk hT_inv
    by_cases hT_ne : T.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hT_ne
      let C := (fun h ↦ w₀ * h) '' (P : Set G)
      have hC_sub : C ⊆ T := by rintro _ ⟨h, hhP, rfl⟩; exact hT_inv w₀ hw₀ h hhP
      have hC_card : Set.ncard C = Nat.card P := by
        dsimp only [C]
        rw [Set.ncard_image_of_injective _ (mul_right_injective w₀), ← Nat.card_coe_set_eq]
        rfl
      have hP_pos : 0 < Nat.card P := Nat.card_pos
      have hP_le_k : Nat.card P ≤ k := hTk ▸ hC_card ▸ Set.ncard_le_ncard hC_sub
      have hdiff_card : Set.ncard (T \ C) = k - Nat.card P := by
        rw [Set.ncard_sdiff hC_sub, hTk, hC_card]
      have hdiff_inv : ∀ w ∈ T \ C, ∀ h ∈ P, w * h ∈ T \ C := by
        rintro w ⟨hwT, hwC⟩ h hhP
        refine ⟨hT_inv w hwT h hhP, fun ⟨h', hh'P, heq⟩ ↦ hwC ⟨h' * h⁻¹,
          P.mul_mem hh'P (P.inv_mem hhP), ?_⟩⟩
        dsimp only at heq ⊢
        calc w₀ * (h' * h⁻¹) = (w₀ * h') * h⁻¹ := by group
          _ = (w * h) * h⁻¹ := by rw [heq]
          _ = w := by group
      have hdvd_sub := ih (k - Nat.card P) (by omega) (T \ C) hdiff_card hdiff_inv
      have hk_eq : k = (k - Nat.card P) + Nat.card P := (Nat.sub_add_cancel hP_le_k).symm
      rw [hk_eq]
      exact Nat.dvd_add hdvd_sub (dvd_refl _)
    · rw [Set.not_nonempty_iff_eq_empty.mp hT_ne, Set.ncard_empty] at hTk
      rw [← hTk]
      exact dvd_zero _

end CosetDivisibility

end PaperLib.MulAction
