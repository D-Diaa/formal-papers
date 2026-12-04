/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Point-Adjunction Generation, Index Bounds, and Infinite-Product Alternating Subdirect Quotients

This module develops four reusable tools around finite alternating groups and infinite products of
symmetric groups, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Point-adjunction generation (`Equiv.Perm.optionCongrHom`,
   `Equiv.Perm.closure_map_sup_swap_some_none_eq_top`)**: Given a pretransitive subgroup
   `H ≤ Equiv.Perm Y` on a finite type `Y` and any point `y : Y`, the image of `H` under
   `Equiv.Perm.optionCongrHom : Equiv.Perm Y →* Equiv.Perm (Option Y)` (acting by `σ` on `some` and
   fixing `none`) together with the transposition `Equiv.swap (some y) none` generates the full
   symmetric group `Equiv.Perm (Option Y)`. We also give the transported form along an arbitrary
   equivalence `e : Option Y ≃ Z` and the sum-type specialization `Y ⊕ PUnit`.
2. **Minimal proper-subgroup index bound in `alternatingGroup`
   (`alternatingGroup.card_le_index_of_ne_top`)**: Whenever `5 ≤ Nat.card α`, every proper
   subgroup `L < alternatingGroup α` satisfies `Nat.card α ≤ L.index`, proved from simplicity of
   `alternatingGroup α` via the normal core action on `alternatingGroup α ⧸ L`.
3. **Finite-index alternating core in products of symmetric groups
   (`Equiv.Perm.finiteIndex_inf_pi_alternatingGroup`)**: For any finitely generated subgroup
   `H ≤ ∀ i, Equiv.Perm (Ω i)` of a product of finite symmetric groups, the intersection
   `K = H ⊓ Subgroup.pi _root_.Set.univ (fun i ↦ alternatingGroup (Ω i))` has finite index in `H`,
   since `H ⧸ K.subgroupOf H` embeds into a finitely generated subgroup of an abelian group of
   exponent dividing `2`.
4. **Asymptotic surjectivity and subdirect embeddings onto tails of alternating groups
   (`Equiv.Perm.eventually_surjective_eval_alternatingGroup`)**: If `Ω : ℕ → Type*` has finite
   fibers with `Nat.card (Ω i) → ∞` (in particular, if `i ↦ Nat.card (Ω i)` is injective), and
   `H ≤ ∀ i, Equiv.Perm (Ω i)` is finitely generated with surjective coordinate projections, then
   for all sufficiently large `i` we have `5 ≤ Nat.card (Ω i)` and the alternating intersection
   `K` projects surjectively onto `alternatingGroup (Ω i)`, yielding a subdirect embedding of the
   tail quotient of `K` into `∀ i : {i // m ≤ i}, alternatingGroup (Ω i)`.

## Main definitions

- `Equiv.Perm.optionCongrHom`: canonical point-fixing extension
  `Equiv.Perm Y →* Equiv.Perm (Option Y)`.
- `Equiv.Perm.piSignHom`: coordinatewise sign homomorphism `(∀ i, Equiv.Perm (Ω i)) →* (ι → ℤˣ)`.
- `Equiv.Perm.altPiEvalHom`: induced projection from `H ⊓ Subgroup.pi Set.univ alternatingGroup` to
  `alternatingGroup (Ω i)`.
- `Equiv.Perm.tailAlternatingEvalHom`, `Equiv.Perm.tailAlternatingSubdirectHom`: tail-product
  projection and its descended quotient homomorphism.

## Main results

- `Equiv.Perm.map_optionCongrHom_sup_zpowers_swap_eq_top`,
  `Equiv.Perm.closure_map_sup_swap_some_none_eq_top`,
  `Equiv.Perm.closure_equiv_option_sup_swap_eq_top`,
  `Equiv.Perm.closure_sumPUnit_sup_swap_eq_top`.
- `alternatingGroup.card_le_index_of_ne_top`, `alternatingGroup.card_le_index_of_lt_top`.
- `Equiv.Perm.ker_piSignHom`, `Equiv.Perm.finiteIndex_inf_pi_alternatingGroup`,
  `Equiv.Perm.isFiniteRelIndex_pi_alternatingGroup`.
- `Equiv.Perm.eventually_surjective_eval_alternatingGroup`,
  `Equiv.Perm.eventually_surjective_eval_alternatingGroup_of_injective`,
  `Equiv.Perm.isSubdirectEmbedding_tailAlternatingSubdirectHom`.
- Concrete sharpness and base witnesses:
  `Equiv.Perm.alternatingGroup_fin_four_sup_swap_eq_top`,
  `Equiv.Perm.not_zpowers_swap_option_fin_three_eq_top`,
  `Equiv.Perm.card_le_index_alternatingGroup_fin_five`,
  `Equiv.Perm.not_card_le_index_alternatingGroup_fin_four`.

## References

- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer, 1996, doi:10.1007/978-1-4612-0731-3.
- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, ISBN 978-0-12-749650-4.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in
  Mathematics 80, Springer, 1996, doi:10.1007/978-1-4419-8594-1.
-/

public section

section PointAdjunctionGeneration

namespace Equiv.Perm

/-- The canonical group homomorphism `Equiv.Perm Y →* Equiv.Perm (Option Y)` extending a
permutation of `Y` by fixing `none`. -/
@[expose]
def optionCongrHom (Y : Type*) : Equiv.Perm Y →* Equiv.Perm (Option Y) where
  toFun σ := σ.optionCongr
  map_one' := Equiv.optionCongr_one
  map_mul' σ τ := by
    ext x
    simp [Equiv.Perm.mul_def, Equiv.optionCongr_apply]

/-- Definitional unfolding of `Equiv.Perm.optionCongrHom`. -/
theorem optionCongrHom_def (Y : Type*) :
    ⇑(optionCongrHom Y) = (Equiv.optionCongr : Equiv.Perm Y → Equiv.Perm (Option Y)) :=
  rfl

/-- Applying `Equiv.Perm.optionCongrHom Y σ` coincides with `σ.optionCongr`. -/
@[simp, grind =]
theorem optionCongrHom_apply {Y : Type*} (σ : Equiv.Perm Y) :
    optionCongrHom Y σ = σ.optionCongr :=
  rfl

/-- `Equiv.Perm.optionCongrHom` is injective. -/
theorem optionCongrHom_injective (Y : Type*) : Function.Injective (optionCongrHom Y) :=
  Equiv.optionCongr_injective

private theorem mul_swap_some_none_mem_of_pretransitive {Y : Type*} [DecidableEq Y]
    {H : Subgroup (Equiv.Perm Y)} [MulAction.IsPretransitive H Y] {y : Y} (z : Y) :
    Equiv.swap (some z) none ∈
      H.map (optionCongrHom Y) ⊔ Subgroup.zpowers (Equiv.swap (some y) none) := by
  let G : Subgroup (Equiv.Perm (Option Y)) :=
    H.map (optionCongrHom Y) ⊔ Subgroup.zpowers (Equiv.swap (some y) none)
  obtain ⟨⟨h, hhH⟩, hhy⟩ := MulAction.exists_smul_eq H y z
  change h y = z at hhy
  have hmem_h : optionCongrHom Y h ∈ G :=
    Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _ hhH)
  have hmem_swap : Equiv.swap (some y) none ∈ G :=
    Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hconj :
      optionCongrHom Y h * Equiv.swap (some y) none * (optionCongrHom Y h)⁻¹ =
        Equiv.swap (some z) none := by
    ext x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← map_inv, optionCongrHom_apply,
      optionCongrHom_apply]
    rcases x with _ | a
    · simp [hhy]
    · by_cases haz : a = z
      · subst haz
        have hinv : h⁻¹ (h y) = y := h.symm_apply_apply y
        simp only [Equiv.optionCongr_apply, Option.map_some]
        rw [← hhy, hinv, Equiv.swap_apply_left, Equiv.swap_apply_left]
        simp
      · have hne : h⁻¹ a ≠ y := fun hEq ↦ haz (by simpa [hhy] using congrArg h hEq)
        have hs1 : (some (h⁻¹ a) : Option Y) ≠ some y := by simpa using hne
        have hs2 : (some a : Option Y) ≠ some z := by simpa using haz
        simp only [Equiv.optionCongr_apply, Option.map_some]
        rw [Equiv.swap_apply_of_ne_of_ne hs1 (Option.some_ne_none _),
          Equiv.swap_apply_of_ne_of_ne hs2 (Option.some_ne_none _)]
        simp [Option.map_some, Equiv.Perm.inv_def, h.apply_symm_apply]
  rw [← hconj]
  exact G.mul_mem (G.mul_mem hmem_h hmem_swap) (G.inv_mem hmem_h)

/-- If `H ≤ Equiv.Perm Y` acts pretransitively on a finite type `Y` and `y : Y`, then the image of
`H` under `optionCongrHom Y` together with `Equiv.swap (some y) none` generates all of
`Equiv.Perm (Option Y)`. -/
theorem map_optionCongrHom_sup_zpowers_swap_eq_top {Y : Type*} [Finite Y] [DecidableEq Y]
    (H : Subgroup (Equiv.Perm Y)) [MulAction.IsPretransitive H Y] (y : Y) :
    H.map (optionCongrHom Y) ⊔ Subgroup.zpowers (Equiv.swap (some y) none) = ⊤ := by
  let G : Subgroup (Equiv.Perm (Option Y)) :=
    H.map (optionCongrHom Y) ⊔ Subgroup.zpowers (Equiv.swap (some y) none)
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨a, b, hab, rfl⟩
  have h_some_none : ∀ z : Y, Equiv.swap (some z) none ∈ G :=
    fun z ↦ mul_swap_some_none_mem_of_pretransitive z
  rcases a with _ | u <;> rcases b with _ | v
  · exact absurd rfl hab
  · have hswap : Equiv.swap (none : Option Y) (some v) = Equiv.swap (some v) none :=
      Equiv.swap_comm _ _
    rw [hswap]
    exact h_some_none v
  · exact h_some_none u
  · have hprod :
        Equiv.swap (some u) (some v) =
          Equiv.swap (some u) none * Equiv.swap (some v) none * Equiv.swap (some u) none := by
      ext x
      rcases x with _ | w <;>
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;>
        split_ifs <;> grind
    rw [hprod]
    exact G.mul_mem (G.mul_mem (h_some_none u) (h_some_none v)) (h_some_none u)

/-- Closure formulation of `Equiv.Perm.map_optionCongrHom_sup_zpowers_swap_eq_top`: the union of
the image of `H` in `Equiv.Perm (Option Y)` and `{Equiv.swap (some y) none}` generates
`Equiv.Perm (Option Y)`. -/
theorem closure_map_sup_swap_some_none_eq_top {Y : Type*} [Finite Y] [DecidableEq Y]
    (H : Subgroup (Equiv.Perm Y)) [MulAction.IsPretransitive H Y] (y : Y) :
    Subgroup.closure ((optionCongrHom Y '' (H : Set (Equiv.Perm Y))) ∪
      {Equiv.swap (some y) none}) = ⊤ := by
  rw [Subgroup.closure_union, ← MonoidHom.map_closure, Subgroup.closure_eq,
    ← Subgroup.zpowers_eq_closure]
  exact map_optionCongrHom_sup_zpowers_swap_eq_top H y

/-- Transported point-adjunction generation along an equivalence `e : Option Y ≃ Z`: for a
pretransitive subgroup `H ≤ Equiv.Perm Y` on a finite type `Y` and `y : Y`, conjugating `H` and
`Equiv.swap (some y) none` along `e` generates `Equiv.Perm Z`. -/
theorem closure_equiv_option_sup_swap_eq_top {Y Z : Type*} [Finite Y]
    [DecidableEq Z] (e : Option Y ≃ Z) (H : Subgroup (Equiv.Perm Y))
    [MulAction.IsPretransitive H Y] (y : Y) :
    (H.map (e.permCongrHom.toMonoidHom.comp (optionCongrHom Y))) ⊔
      Subgroup.zpowers (Equiv.swap (e (some y)) (e none)) = ⊤ := by
  classical
  have hswap :
      e.permCongrHom.toMonoidHom (Equiv.swap (some y) none) =
        Equiv.swap (e (some y)) (e none) := by
    ext z
    simp only [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
      Equiv.swap_apply_def]
    by_cases hz1 : z = e (some y)
    · subst hz1
      simp
    · by_cases hz2 : z = e none
      · subst hz2
        simp [hz1]
      · have h1 : e.symm z ≠ some y := fun h ↦ hz1 (e.symm_apply_eq.mp h)
        have h2 : e.symm z ≠ none := fun h ↦ hz2 (e.symm_apply_eq.mp h)
        simp [hz1, hz2, h1, h2]
  have hmap :
      (H.map (optionCongrHom Y) ⊔ Subgroup.zpowers (Equiv.swap (some y) none)).map
        e.permCongrHom.toMonoidHom = ⊤ := by
    rw [map_optionCongrHom_sup_zpowers_swap_eq_top H y, Subgroup.map_top_of_surjective _
      e.permCongrHom.surjective]
  rw [Subgroup.map_sup, Subgroup.map_map, MonoidHom.map_zpowers, hswap] at hmap
  exact hmap

/-- Sum-type specialization of `Equiv.Perm.closure_equiv_option_sup_swap_eq_top` for
`Y ⊕ PUnit`: extending a pretransitive subgroup `H ≤ Equiv.Perm Y` (fixing `Sum.inr PUnit.unit`)
together with `Equiv.swap (Sum.inl y) (Sum.inr PUnit.unit)` generates `Equiv.Perm (Y ⊕ PUnit)`. -/
theorem closure_sumPUnit_sup_swap_eq_top {Y : Type*} [Finite Y] [DecidableEq Y]
    (H : Subgroup (Equiv.Perm Y)) [MulAction.IsPretransitive H Y] (y : Y) :
    H.map ((Equiv.optionEquivSumPUnit Y).permCongrHom.toMonoidHom.comp (optionCongrHom Y)) ⊔
      Subgroup.zpowers (Equiv.swap (Sum.inl y) (Sum.inr PUnit.unit)) = ⊤ := by
  simpa [Equiv.optionEquivSumPUnit_some, Equiv.optionEquivSumPUnit_none] using
    closure_equiv_option_sup_swap_eq_top (Equiv.optionEquivSumPUnit Y) H y

end Equiv.Perm

end PointAdjunctionGeneration

section AlternatingMinimalIndex

namespace alternatingGroup

private theorem factorial_lt_factorial_div_two {n : ℕ} (hn : 5 ≤ n) :
    (n - 1).factorial < n.factorial / 2 := by
  have hpos : 0 < (n - 1).factorial := Nat.factorial_pos (n - 1)
  have hfact : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [hfact]
  have hdvd : 2 ∣ n * (n - 1).factorial := by
    have h2 : 2 ∣ (n - 1).factorial :=
      Nat.dvd_factorial (by decide) (by omega)
    exact dvd_mul_of_dvd_right h2 n
  have hlt : 2 * (n - 1).factorial < n * (n - 1).factorial := by nlinarith
  exact (Nat.lt_div_iff_mul_lt' hdvd (n - 1).factorial).mpr hlt

/-- If `5 ≤ Nat.card α`, then every proper subgroup `L ≠ ⊤` of `alternatingGroup α` has index at
least `Nat.card α`. -/
theorem card_le_index_of_ne_top {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) {L : Subgroup (alternatingGroup α)} (hL : L ≠ ⊤) :
    Nat.card α ≤ L.index := by
  have _ : IsSimpleGroup (alternatingGroup α) := alternatingGroup.isSimpleGroup h5
  have hcore : L.normalCore = ⊥ := by
    rcases (L.normalCore_normal).eq_bot_or_eq_top with hbot | htop
    · exact hbot
    · exfalso
      exact hL (top_le_iff.mp (htop ▸ L.normalCore_le))
  have hdvd : Nat.card (alternatingGroup α) ∣ L.index.factorial := by
    have h := L.index_normalCore_dvd_factorial_index
    rw [hcore, Subgroup.index_bot] at h
    exact h
  have hlt : (Nat.card α - 1).factorial < L.index.factorial := by
    have _ : Nontrivial α := by
      rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
      omega
    have hle := Nat.le_of_dvd (Nat.factorial_pos L.index) hdvd
    rw [nat_card_alternatingGroup] at hle
    exact lt_of_lt_of_le (factorial_lt_factorial_div_two h5) hle
  by_contra! hcontra
  have hk_le : L.index ≤ Nat.card α - 1 := Nat.le_sub_one_of_lt hcontra
  exact absurd (Nat.factorial_le hk_le) (not_le_of_gt hlt)

/-- Strict-order variant of `alternatingGroup.card_le_index_of_ne_top`: if `5 ≤ Nat.card α` and
`L < ⊤`, then `Nat.card α ≤ L.index`. -/
theorem card_le_index_of_lt_top {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) {L : Subgroup (alternatingGroup α)} (hL : L < ⊤) :
    Nat.card α ≤ L.index :=
  card_le_index_of_ne_top h5 hL.ne

end alternatingGroup

end AlternatingMinimalIndex

section FiniteIndexAlternatingCore

namespace Equiv.Perm

/-- The coordinatewise sign homomorphism `(∀ i, Equiv.Perm (Ω i)) →* (ι → ℤˣ)`. -/
@[expose]
def piSignHom {ι : Type*} (Ω : ι → Type*) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] :
    (∀ i, Equiv.Perm (Ω i)) →* (ι → ℤˣ) where
  toFun f i := Equiv.Perm.sign (f i)
  map_one' := funext fun _ ↦ map_one _
  map_mul' f g := funext fun i ↦ map_mul Equiv.Perm.sign (f i) (g i)

/-- Applying `Equiv.Perm.piSignHom` at coordinate `i` gives `Equiv.Perm.sign (f i)`. -/
@[simp, grind =]
theorem piSignHom_apply {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (f : ∀ i, Equiv.Perm (Ω i)) (i : ι) :
    piSignHom Ω f i = Equiv.Perm.sign (f i) :=
  rfl

/-- The kernel of `Equiv.Perm.piSignHom` is the product of the alternating groups
`Subgroup.pi _root_.Set.univ (fun i ↦ alternatingGroup (Ω i))`. -/
@[simp]
theorem ker_piSignHom {ι : Type*} (Ω : ι → Type*) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] :
    (piSignHom Ω).ker = Subgroup.pi _root_.Set.univ fun i ↦ alternatingGroup (Ω i) := by
  ext f
  simp [MonoidHom.mem_ker, Subgroup.mem_pi, funext_iff, Equiv.Perm.mem_alternatingGroup]

/-- Given a finitely generated subgroup `H ≤ ∀ i, Equiv.Perm (Ω i)` of a product of finite
symmetric groups, the intersection
`K = H ⊓ Subgroup.pi _root_.Set.univ (fun i ↦ alternatingGroup (Ω i))` has finite index in `H`. -/
theorem finiteIndex_inf_pi_alternatingGroup {ι : Type*} {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (H : Subgroup (∀ i, Equiv.Perm (Ω i))) [Group.FG H] :
    ((H ⊓ Subgroup.pi _root_.Set.univ fun i ↦
      alternatingGroup (Ω i)).subgroupOf H).FiniteIndex := by
  let φ : H →* (ι → ℤˣ) := (piSignHom Ω).comp H.subtype
  have hker :
      φ.ker =
        (H ⊓ Subgroup.pi _root_.Set.univ fun i ↦ alternatingGroup (Ω i)).subgroupOf H := by
    ext ⟨h, hh⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf, hh, true_and,
      ← ker_piSignHom]
    rfl
  have htor : IsMulTorsion φ.range := by
    rintro ⟨_, h, rfl⟩
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ?_⟩
    ext i
    simp [φ, Int.units_sq]
  have _ : Finite φ.range := CommGroup.finite_of_fg_isMulTorsion _ htor
  rw [← hker]
  infer_instance

/-- Relative-index phrasing of `Equiv.Perm.finiteIndex_inf_pi_alternatingGroup`. -/
theorem isFiniteRelIndex_pi_alternatingGroup {ι : Type*} {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (H : Subgroup (∀ i, Equiv.Perm (Ω i))) [Group.FG H] :
    (Subgroup.pi _root_.Set.univ fun i ↦ alternatingGroup (Ω i)).IsFiniteRelIndex H := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, ← Subgroup.inf_subgroupOf_right, inf_comm]
  exact finiteIndex_inf_pi_alternatingGroup H

end Equiv.Perm

end FiniteIndexAlternatingCore

section AsymptoticSubdirect

namespace Equiv.Perm

/-- The induced coordinate projection homomorphism from
`K = H ⊓ Subgroup.pi _root_.Set.univ (fun i ↦ alternatingGroup (Ω i))` to
`alternatingGroup (Ω i)`. -/
@[expose]
def altPiEvalHom {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (H : Subgroup (∀ i, Equiv.Perm (Ω i))) (i : ι) :
    ↥(H ⊓ Subgroup.pi _root_.Set.univ fun j ↦ alternatingGroup (Ω j)) →*
      alternatingGroup (Ω i) where
  toFun k :=
    ⟨k.1 i, (Subgroup.mem_pi _root_.Set.univ).mp k.2.2 i (_root_.Set.mem_univ i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Applying `Equiv.Perm.altPiEvalHom` returns the `i`-th coordinate in `alternatingGroup (Ω i)`. -/
@[simp, grind =]
theorem coe_altPiEvalHom_apply {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (H : Subgroup (∀ i, Equiv.Perm (Ω i))) (i : ι)
    (k : ↥(H ⊓ Subgroup.pi _root_.Set.univ fun j ↦ alternatingGroup (Ω j))) :
    ((altPiEvalHom H i k : alternatingGroup (Ω i)) : Equiv.Perm (Ω i)) = k.1 i :=
  rfl

/-- If `H ≤ ∀ i, Equiv.Perm (Ω i)` is finitely generated, projects surjectively onto each
`Equiv.Perm (Ω i)`, and `Nat.card (Ω i) → ∞` as `i → ∞`, then for all sufficiently large `i`
we have `5 ≤ Nat.card (Ω i)` and the alternating intersection
`K = H ⊓ Subgroup.pi _root_.Set.univ (fun j ↦ alternatingGroup (Ω j))` projects surjectively onto
`alternatingGroup (Ω i)`. -/
theorem eventually_surjective_eval_alternatingGroup {Ω : ℕ → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (hcard : Filter.Tendsto (fun i ↦ Nat.card (Ω i)) Filter.atTop Filter.atTop)
    (H : Subgroup (∀ i, Equiv.Perm (Ω i))) [Group.FG H]
    (hsurj : ∀ i, Function.Surjective ((Pi.evalMonoidHom (fun j ↦ Equiv.Perm (Ω j)) i).comp
      H.subtype)) :
    ∃ m : ℕ, ∀ i ≥ m, 5 ≤ Nat.card (Ω i) ∧ Function.Surjective (altPiEvalHom H i) := by
  -- Step 1: Bound `[H : K]` and choose `m` above which `max 5 (2 * r + 1) ≤ Nat.card (Ω i)`.
  let K : Subgroup (∀ i, Equiv.Perm (Ω i)) :=
    H ⊓ Subgroup.pi _root_.Set.univ fun j ↦ alternatingGroup (Ω j)
  have _ : (K.subgroupOf H).FiniteIndex := finiteIndex_inf_pi_alternatingGroup H
  let r : ℕ := (K.subgroupOf H).index
  obtain ⟨m, hm⟩ := (hcard.eventually_ge_atTop (max 5 (2 * r + 1))).exists_forall_of_atTop
  refine ⟨m, fun i hi ↦ ?_⟩
  have h5 : 5 ≤ Nat.card (Ω i) := le_trans (le_max_left 5 (2 * r + 1)) (hm i hi)
  have hr_lt : 2 * r < Nat.card (Ω i) := by
    have := le_trans (le_max_right 5 (2 * r + 1)) (hm i hi)
    omega
  refine ⟨h5, ?_⟩
  -- Step 2: Compare `[alternatingGroup (Ω i) : M]` with `Nat.card (Ω i)` via coordinate image `M`.
  let φ : H →* Equiv.Perm (Ω i) := (Pi.evalMonoidHom (fun j ↦ Equiv.Perm (Ω j)) i).comp H.subtype
  have hφ_surj : Function.Surjective φ := hsurj i
  let M : Subgroup (Equiv.Perm (Ω i)) := K.map (Pi.evalMonoidHom (fun j ↦ Equiv.Perm (Ω j)) i)
  have hM_le : M ≤ alternatingGroup (Ω i) := by
    rintro _ ⟨k, hk, rfl⟩
    exact (Subgroup.mem_pi _root_.Set.univ).mp hk.2 i (_root_.Set.mem_univ i)
  have hM_eq_map : M = (K.subgroupOf H).map φ := by
    ext σ
    simp only [M, Subgroup.mem_map, Pi.evalMonoidHom_apply, φ, MonoidHom.comp_apply,
      Subgroup.coe_subtype, Subgroup.mem_subgroupOf, Subtype.exists]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk.1, hk, rfl⟩
    · rintro ⟨h, _, hk, rfl⟩
      exact ⟨h, hk, rfl⟩
  have hM_index_dvd : M.index ∣ r := by
    rw [hM_eq_map]
    exact (K.subgroupOf H).index_map_dvd hφ_surj
  have hr_pos : 0 < r := Subgroup.index_pos
  have hM_index_le : M.index ≤ r := Nat.le_of_dvd hr_pos hM_index_dvd
  have _ : Nontrivial (Ω i) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
    omega
  let L : Subgroup (alternatingGroup (Ω i)) := M.subgroupOf (alternatingGroup (Ω i))
  have hL_index : 2 * L.index = M.index := by
    have hmul := Subgroup.relIndex_mul_index hM_le
    rw [alternatingGroup.index_eq_two] at hmul
    change L.index * 2 = M.index at hmul
    omega
  -- Step 3: Minimal index bound forces `M = alternatingGroup (Ω i)`, hence surjectivity.
  have hL_lt : L.index < Nat.card (Ω i) := by omega
  have hL_top : L = ⊤ := by
    by_contra hne
    exact absurd (alternatingGroup.card_le_index_of_ne_top h5 hne) (not_le_of_gt hL_lt)
  have halt_le_M : alternatingGroup (Ω i) ≤ M := Subgroup.subgroupOf_eq_top.mp hL_top
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  rintro ⟨σ, hσ⟩ _
  have hσM : σ ∈ M := halt_le_M hσ
  rcases hσM with ⟨k, hk, hki⟩
  exact ⟨⟨k, hk⟩, Subtype.ext hki⟩

/-- Variant of `Equiv.Perm.eventually_surjective_eval_alternatingGroup` assuming injectivity of
`i ↦ Nat.card (Ω i)`, using `Function.Injective.nat_tendsto_atTop`. -/
theorem eventually_surjective_eval_alternatingGroup_of_injective {Ω : ℕ → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (hinj : Function.Injective (fun i ↦ Nat.card (Ω i)))
    (H : Subgroup (∀ i, Equiv.Perm (Ω i))) [Group.FG H]
    (hsurj : ∀ i, Function.Surjective ((Pi.evalMonoidHom (fun j ↦ Equiv.Perm (Ω j)) i).comp
      H.subtype)) :
    ∃ m : ℕ, ∀ i ≥ m, 5 ≤ Nat.card (Ω i) ∧ Function.Surjective (altPiEvalHom H i) :=
  eventually_surjective_eval_alternatingGroup hinj.nat_tendsto_atTop H hsurj

/-- Product homomorphism from `K = H ⊓ Subgroup.pi _root_.Set.univ (fun i ↦ alternatingGroup (Ω i))`
into the tail product `∀ i : {i // m ≤ i}, alternatingGroup (Ω i)`. -/
@[expose]
def tailAlternatingEvalHom {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (H : Subgroup (∀ i, Equiv.Perm (Ω i))) (m : ℕ) :
    ↥(H ⊓ Subgroup.pi _root_.Set.univ fun j ↦ alternatingGroup (Ω j)) →*
      (∀ i : {i : ℕ // m ≤ i}, alternatingGroup (Ω i)) :=
  MonoidHom.pi fun i ↦ altPiEvalHom H i.1

/-- Applying `Equiv.Perm.tailAlternatingEvalHom` at coordinate `i` recovers `altPiEvalHom`. -/
@[simp, grind =]
theorem tailAlternatingEvalHom_apply {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (H : Subgroup (∀ i, Equiv.Perm (Ω i))) (m : ℕ)
    (k : ↥(H ⊓ Subgroup.pi _root_.Set.univ fun j ↦ alternatingGroup (Ω j)))
    (i : {i : ℕ // m ≤ i}) :
    tailAlternatingEvalHom H m k i = altPiEvalHom H i.1 k :=
  rfl

/-- Canonical quotient homomorphism from `K ⧸ (tailAlternatingEvalHom H m).ker` into the tail
product `∀ i : {i : ℕ // m ≤ i}, alternatingGroup (Ω i)`. -/
@[expose]
def tailAlternatingSubdirectHom {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (H : Subgroup (∀ i, Equiv.Perm (Ω i))) (m : ℕ) :
    ↥(H ⊓ Subgroup.pi _root_.Set.univ fun j ↦ alternatingGroup (Ω j)) ⧸
        (tailAlternatingEvalHom H m).ker →*
      (∀ i : {i : ℕ // m ≤ i}, alternatingGroup (Ω i)) :=
  QuotientGroup.kerLift (tailAlternatingEvalHom H m)

/-- Applying `Equiv.Perm.tailAlternatingSubdirectHom` to a coset representative `k`. -/
@[simp, grind =]
theorem tailAlternatingSubdirectHom_mk {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (H : Subgroup (∀ i, Equiv.Perm (Ω i))) (m : ℕ)
    (k : ↥(H ⊓ Subgroup.pi _root_.Set.univ fun j ↦ alternatingGroup (Ω j))) :
    tailAlternatingSubdirectHom H m (k : _ ⧸ (tailAlternatingEvalHom H m).ker) =
      tailAlternatingEvalHom H m k :=
  rfl

/-- Whenever `altPiEvalHom H i` is surjective for all `i ≥ m`, the quotient homomorphism
`Equiv.Perm.tailAlternatingSubdirectHom H m` is a subdirect embedding into
`∀ i : {i // m ≤ i}, alternatingGroup (Ω i)`. -/
theorem isSubdirectEmbedding_tailAlternatingSubdirectHom {Ω : ℕ → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (H : Subgroup (∀ i, Equiv.Perm (Ω i))) {m : ℕ}
    (hm : ∀ i ≥ m, Function.Surjective (altPiEvalHom H i)) :
    (tailAlternatingSubdirectHom H m).IsSubdirectEmbedding := by
  refine ⟨QuotientGroup.kerLift_injective _, fun i y ↦ ?_⟩
  obtain ⟨k, hk⟩ := hm i.1 i.2 y
  exact ⟨(k : _ ⧸ (tailAlternatingEvalHom H m).ker), hk⟩

end Equiv.Perm

end AsymptoticSubdirect

section ConcreteWitnesses

namespace Equiv.Perm

/-- Positive witness: `alternatingGroup (Fin 4)` together with `Equiv.swap (some 0) none`
generates `Equiv.Perm (Option (Fin 4))`. -/
theorem alternatingGroup_fin_four_sup_swap_eq_top :
    (alternatingGroup (Fin 4)).map (optionCongrHom (Fin 4)) ⊔
      Subgroup.zpowers (Equiv.swap (some (0 : Fin 4)) none) = ⊤ := by
  have _ : MulAction.IsPretransitive (alternatingGroup (Fin 4)) (Fin 4) :=
    alternatingGroup.isPretransitive_of_three_le_card (Fin 4) (by simp)
  exact map_optionCongrHom_sup_zpowers_swap_eq_top (alternatingGroup (Fin 4)) (0 : Fin 4)

/-- Negative witness: dropping pretransitivity on `Fin 3` (`Subgroup.zpowers (Equiv.swap 0 1)`
fixes `2`), adjoining `Equiv.swap (some 0) none` fails to generate `Equiv.Perm (Option (Fin 3))`
because every generator fixes `some 2`. -/
theorem not_zpowers_swap_option_fin_three_eq_top :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).map (optionCongrHom (Fin 3)) ⊔
      Subgroup.zpowers (Equiv.swap (some (0 : Fin 3)) none) ≠ ⊤ := by
  let G : Subgroup (Equiv.Perm (Option (Fin 3))) :=
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).map (optionCongrHom (Fin 3)) ⊔
      Subgroup.zpowers (Equiv.swap (some (0 : Fin 3)) none)
  have hle : G ≤ MulAction.stabilizer (Equiv.Perm (Option (Fin 3))) (some (2 : Fin 3)) := by
    refine sup_le ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
      change optionCongrHom (Fin 3) (Equiv.swap (0 : Fin 3) 1) (some (2 : Fin 3)) = some 2
      simp [Equiv.optionCongr_swap, Equiv.swap_apply_of_ne_of_ne]
    · rw [Subgroup.zpowers_le]
      change Equiv.swap (some (0 : Fin 3)) none (some (2 : Fin 3)) = some 2
      simp [Equiv.swap_apply_of_ne_of_ne]
  intro htop
  have hmem : Equiv.swap (some (2 : Fin 3)) none ∈ G := by
    change Equiv.swap (some (2 : Fin 3)) none ∈
      (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).map (optionCongrHom (Fin 3)) ⊔
        Subgroup.zpowers (Equiv.swap (some (0 : Fin 3)) none)
    rw [htop]
    exact Subgroup.mem_top _
  have hstab := hle hmem
  change Equiv.swap (some (2 : Fin 3)) none (some (2 : Fin 3)) = some (2 : Fin 3) at hstab
  simp at hstab

/-- Positive witness for `alternatingGroup.card_le_index_of_ne_top`: every proper subgroup of
`alternatingGroup (Fin 5)` has index at least `5`. -/
theorem card_le_index_alternatingGroup_fin_five {L : Subgroup (alternatingGroup (Fin 5))}
    (hL : L ≠ ⊤) : 5 ≤ L.index := by
  simpa using alternatingGroup.card_le_index_of_ne_top (α := Fin 5) (by simp) hL

/-- Sharpness witness for `alternatingGroup.card_le_index_of_ne_top`: at degree `4 < 5`,
`alternatingGroup (Fin 4)` has a proper normal subgroup `kleinFour` of index `3 < 4`. -/
theorem not_card_le_index_alternatingGroup_fin_four :
    ∃ L : Subgroup (alternatingGroup (Fin 4)), L ≠ ⊤ ∧ L.index < Nat.card (Fin 4) := by
  refine ⟨alternatingGroup.kleinFour (Fin 4), ?_, ?_⟩
  · intro htop
    have hcard : Nat.card (alternatingGroup.kleinFour (Fin 4)) =
        Nat.card (⊤ : Subgroup (alternatingGroup (Fin 4))) := by
      rw [htop]
    rw [alternatingGroup.kleinFour_card_of_card_eq_four (α := Fin 4) (by simp),
      Subgroup.card_top, nat_card_alternatingGroup, Nat.card_fin] at hcard
    have h12 : Nat.factorial 4 / 2 = 12 := by decide
    rw [h12] at hcard
    omega
  · have hmul := (alternatingGroup.kleinFour (Fin 4)).index_mul_card
    rw [alternatingGroup.kleinFour_card_of_card_eq_four (α := Fin 4) (by simp),
      nat_card_alternatingGroup, Nat.card_fin] at hmul
    have hidx : (alternatingGroup.kleinFour (Fin 4)).index = 3 := by
      have h12 : Nat.factorial 4 / 2 = 12 := by decide
      rw [h12] at hmul
      omega
    rw [hidx, Nat.card_fin]
    decide

end Equiv.Perm

end ConcreteWitnesses
