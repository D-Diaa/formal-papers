module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.Order.RelClasses

import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Perm.FinFour.Alternating

/-!
# Normal Subgroup Lattice of Finite Symmetric Groups

This module classifies all normal subgroups of finite symmetric groups `Equiv.Perm X`:

1. **Opposite permutation anti-isomorphism and normal-subgroup order transfer**:
   Constructs `Equiv.Perm.mulOppositeMulEquiv : (Equiv.Perm α)ᵐᵒᵖ ≃* Equiv.Perm α` via
   `op σ ↦ σ⁻¹` and `Equiv.Perm.normalSubgroupOrderIsoOfMulEquiv` transporting the lattice of
   normal subgroups along any group isomorphism.
2. **Klein four-subgroup in `Equiv.Perm X`**:
   Defines `Equiv.Perm.kleinFourPerm X` as the image of `alternatingGroup.kleinFour X` inside
   `Equiv.Perm X`, characterizes its elements when `Fintype.card X = 4` as `1` and cycle type
   `{2, 2}`, and proves it is characteristic and normal of order `4`.
3. **Complete classification and chain structure**:
   Proves that for finite `X` of cardinality $n$, the normal subgroups of `Equiv.Perm X` are:
   - `{⊥}` if $n \le 1$,
   - `{⊥, ⊤}` if $n = 2$,
   - `{⊥, alternatingGroup X, ⊤}` if $n = 3$ or $n \ge 5$,
   - `{⊥, kleinFourPerm X, alternatingGroup X, ⊤}` if $n = 4$.
   Deduces that `{N : Subgroup (Equiv.Perm X) // N.Normal}` is a finite chain
   (`Equiv.Perm.isTotal_normalSubgroup`) of cardinality $1, 2, 3, 4, 3$ respectively.

## Main declarations

- `Equiv.Perm.normalSubgroupOrderIsoOfMulEquiv`, `Equiv.Perm.mulOppositeMulEquiv`,
  `Equiv.Perm.mulOppositeMulEquiv_apply`, `Equiv.Perm.mulOppositeMulEquiv_symm_apply`.
- `Equiv.Perm.kleinFourPerm`, `Equiv.Perm.kleinFourPerm_def`, `Equiv.Perm.mem_kleinFourPerm_iff`,
  `Equiv.Perm.kleinFourPerm_le_alternatingGroup`,
  `Equiv.Perm.mem_kleinFourPerm_iff_of_card_eq_four`, `Equiv.Perm.natCard_kleinFourPerm`,
  `Equiv.Perm.characteristic_kleinFourPerm`, `Equiv.Perm.normal_kleinFourPerm`,
  `Equiv.Perm.bot_lt_alternatingGroup_of_three_le_card`,
  `Equiv.Perm.alternatingGroup_lt_top_of_two_le_card`,
  `Equiv.Perm.kleinFourPerm_bot_lt_of_card_eq_four`,
  `Equiv.Perm.kleinFourPerm_lt_alternatingGroup_of_card_eq_four`.
- `Equiv.Perm.normal_eq_bot_of_card_le_one`, `Equiv.Perm.normal_eq_bot_or_top_of_card_eq_two`,
  `Equiv.Perm.normal_eq_bot_or_alternatingGroup_or_top_of_card_eq_three`,
  `Equiv.Perm.normal_eq_bot_or_kleinFourPerm_or_alternatingGroup_or_top_of_card_eq_four`,
  `Equiv.Perm.normal_eq_bot_or_alternatingGroup_or_top_of_five_le_card`,
  `Equiv.Perm.isTotal_normalSubgroup`, `Equiv.Perm.natCard_normalSubgroup_of_card_le_one`,
  `Equiv.Perm.natCard_normalSubgroup_of_card_eq_two`,
  `Equiv.Perm.natCard_normalSubgroup_of_card_eq_three_or_five_le`,
  `Equiv.Perm.natCard_normalSubgroup_of_card_eq_four`.

## Source correspondence

- J. J. Rotman (1995), *An Introduction to the Theory of Groups*, 4th ed., Springer GTM 148,
  Theorem 3.24 and Exercise 3.31.
-/

public section

namespace Equiv.Perm

section NormalSubgroupOrderTransfer

/-- Order isomorphism between lattices of normal subgroups induced by a group isomorphism. -/
def normalSubgroupOrderIsoOfMulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    {N : Subgroup G // N.Normal} ≃o {M : Subgroup H // M.Normal} where
  toFun N := ⟨N.1.map e.toMonoidHom, Subgroup.Normal.map N.2 e.toMonoidHom e.surjective⟩
  invFun M :=
    ⟨M.1.map e.symm.toMonoidHom, Subgroup.Normal.map M.2 e.symm.toMonoidHom e.symm.surjective⟩
  left_inv N := Subtype.ext <| by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, exists_exists_and_eq_and,
      MulEquiv.symm_apply_apply, exists_eq_right]
  right_inv M := Subtype.ext <| by
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, exists_exists_and_eq_and,
      MulEquiv.apply_symm_apply, exists_eq_right]
  map_rel_iff' {N₁ N₂} := by
    change N₁.1.map e.toMonoidHom ≤ N₂.1.map e.toMonoidHom ↔ N₁.1 ≤ N₂.1
    refine ⟨fun h x hx ↦ ?_, fun h ↦ Subgroup.map_mono h⟩
    obtain ⟨y, hy, hyx⟩ := h (Subgroup.mem_map_of_mem e.toMonoidHom hx)
    exact e.injective hyx ▸ hy

@[simp, grind =]
theorem normalSubgroupOrderIsoOfMulEquiv_apply {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (N : {N : Subgroup G // N.Normal}) :
    (normalSubgroupOrderIsoOfMulEquiv e N).1 = N.1.map e.toMonoidHom := by rfl

@[simp, grind =]
theorem normalSubgroupOrderIsoOfMulEquiv_symm_apply {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (M : {M : Subgroup H // M.Normal}) :
    ((normalSubgroupOrderIsoOfMulEquiv e).symm M).1 = M.1.map e.symm.toMonoidHom := by rfl

/-- Anti-isomorphic identification `(Equiv.Perm α)ᵐᵒᵖ ≃* Equiv.Perm α` via `op σ ↦ σ⁻¹`. -/
def mulOppositeMulEquiv (α : Type*) : (Equiv.Perm α)ᵐᵒᵖ ≃* Equiv.Perm α where
  toFun σ := σ.unop⁻¹
  invFun σ := MulOpposite.op σ⁻¹
  left_inv σ := MulOpposite.unop_injective (inv_inv σ.unop)
  right_inv σ := inv_inv σ
  map_mul' σ τ := by
    change (τ.unop * σ.unop)⁻¹ = σ.unop⁻¹ * τ.unop⁻¹
    exact mul_inv_rev τ.unop σ.unop

@[simp, grind =]
theorem mulOppositeMulEquiv_apply {α : Type*} (σ : (Equiv.Perm α)ᵐᵒᵖ) :
    mulOppositeMulEquiv α σ = σ.unop⁻¹ := by rfl

@[simp, grind =]
theorem mulOppositeMulEquiv_symm_apply {α : Type*} (σ : Equiv.Perm α) :
    (mulOppositeMulEquiv α).symm σ = MulOpposite.op σ⁻¹ := by rfl

end NormalSubgroupOrderTransfer

section KleinFourPerm

/-- The Klein four subgroup $V_4 \le \mathrm{Sym}(X)$ embedded from
`alternatingGroup.kleinFour X`. -/
def kleinFourPerm (X : Type*) [Fintype X] [DecidableEq X] : Subgroup (Equiv.Perm X) :=
  (alternatingGroup.kleinFour X).map (alternatingGroup X).subtype

/-- Definitional unfolding of `Equiv.Perm.kleinFourPerm`. -/
lemma kleinFourPerm_def (X : Type*) [Fintype X] [DecidableEq X] :
    kleinFourPerm X = (alternatingGroup.kleinFour X).map (alternatingGroup X).subtype := by rfl

/-- Inclusion `Equiv.Perm.kleinFourPerm X ≤ alternatingGroup X`. -/
theorem kleinFourPerm_le_alternatingGroup (X : Type*) [Fintype X] [DecidableEq X] :
    kleinFourPerm X ≤ alternatingGroup X := by
  rintro g hg
  obtain ⟨h, -, rfl⟩ := Subgroup.mem_map.mp hg
  exact h.2

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Membership characterization for `Equiv.Perm.kleinFourPerm`. -/
@[simp, grind =]
theorem mem_kleinFourPerm_iff {g : Equiv.Perm X} :
    g ∈ kleinFourPerm X ↔
      ∃ h ∈ alternatingGroup.kleinFour X, (h : Equiv.Perm X) = g :=
  Subgroup.mem_map

/-- When `Fintype.card X = 4`, `kleinFourPerm X` consists of `1` and all permutations of cycle
type `{2, 2}`. -/
theorem mem_kleinFourPerm_iff_of_card_eq_four (hX : Fintype.card X = 4) {g : Equiv.Perm X} :
    g ∈ kleinFourPerm X ↔ g = 1 ∨ g.cycleType = {2, 2} := by
  have hcard : Nat.card X = 4 := (Nat.card_eq_fintype_card (α := X)).trans hX
  rw [mem_kleinFourPerm_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [← SetLike.mem_coe, alternatingGroup.coe_kleinFour_of_card_eq_four hcard] at hh
    rcases hh with hh | hh
    · exact Or.inl (congrArg Subtype.val (Set.mem_singleton_iff.mp hh))
    · exact Or.inr hh
  · rintro (rfl | hct)
    · exact ⟨1, (alternatingGroup.kleinFour X).one_mem, rfl⟩
    · have hsign : g ∈ alternatingGroup X := by
        rw [mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hct]
        decide
      refine ⟨⟨g, hsign⟩, ?_, rfl⟩
      rw [← SetLike.mem_coe, alternatingGroup.coe_kleinFour_of_card_eq_four hcard]
      exact Or.inr hct

/-- Cardinality of `Equiv.Perm.kleinFourPerm X` when `Fintype.card X = 4`. -/
theorem natCard_kleinFourPerm (hX : Fintype.card X = 4) :
    Nat.card (kleinFourPerm X) = 4 := by
  have hcard : Nat.card X = 4 := (Nat.card_eq_fintype_card (α := X)).trans hX
  rw [kleinFourPerm_def, Subgroup.card_map_of_injective (alternatingGroup X).subtype_injective,
    alternatingGroup.kleinFour_card_of_card_eq_four hcard]

/-- When `Fintype.card X = 4`, `Equiv.Perm.kleinFourPerm X` is characteristic in
`Equiv.Perm X`. -/
theorem characteristic_kleinFourPerm (hX : Fintype.card X = 4) :
    (kleinFourPerm X).Characteristic := by
  have hcard : Nat.card X = 4 := (Nat.card_eq_fintype_card (α := X)).trans hX
  have hch : (alternatingGroup.kleinFour X).Characteristic :=
    alternatingGroup.characteristic_kleinFour hcard
  exact Subgroup.characteristic_of_characteristic_of_characteristic

/-- When `Fintype.card X = 4`, `Equiv.Perm.kleinFourPerm X` is a normal subgroup of
`Equiv.Perm X`. -/
theorem normal_kleinFourPerm (hX : Fintype.card X = 4) :
    (kleinFourPerm X).Normal := by
  have hch : (kleinFourPerm X).Characteristic := characteristic_kleinFourPerm hX
  infer_instance

private lemma bot_lt_of_one_lt_natCard {G : Type*} [Group G] {H : Subgroup G}
    (hH : 1 < Nat.card H) : (⊥ : Subgroup G) < H := by
  rw [lt_iff_le_and_ne]
  refine ⟨bot_le, fun h ↦ ?_⟩
  rw [← h, Subgroup.card_bot] at hH
  omega

/-- Strict inclusion `⊥ < alternatingGroup X` whenever `3 ≤ Fintype.card X`. -/
theorem bot_lt_alternatingGroup_of_three_le_card (hX : 3 ≤ Fintype.card X) :
    (⊥ : Subgroup (Equiv.Perm X)) < alternatingGroup X := by
  have hne : Nontrivial (alternatingGroup X) :=
    alternatingGroup.nontrivial_of_three_le_card (by simpa [Nat.card_eq_fintype_card] using hX)
  obtain ⟨a, b, hab⟩ := hne
  refine bot_lt_iff_ne_bot.mpr fun hbot ↦ hab (Subtype.ext ?_)
  have ha : (a : Equiv.Perm X) = 1 := Subgroup.mem_bot.mp (by rw [← hbot]; exact a.2)
  have hb : (b : Equiv.Perm X) = 1 := Subgroup.mem_bot.mp (by rw [← hbot]; exact b.2)
  exact ha.trans hb.symm

/-- Strict inclusion `alternatingGroup X < ⊤` whenever `2 ≤ Fintype.card X`. -/
theorem alternatingGroup_lt_top_of_two_le_card (hX : 2 ≤ Fintype.card X) :
    alternatingGroup X < ⊤ := by
  have hnt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [lt_iff_le_and_ne]
  refine ⟨le_top, fun h ↦ ?_⟩
  have hidx := alternatingGroup.index_eq_two (α := X)
  rw [h, Subgroup.index_top] at hidx
  omega

/-- Strict inclusion `⊥ < kleinFourPerm X` when `Fintype.card X = 4`. -/
theorem kleinFourPerm_bot_lt_of_card_eq_four (hX : Fintype.card X = 4) :
    (⊥ : Subgroup (Equiv.Perm X)) < kleinFourPerm X :=
  bot_lt_of_one_lt_natCard (by rw [natCard_kleinFourPerm hX]; omega)

/-- Strict inclusion `kleinFourPerm X < alternatingGroup X` when `Fintype.card X = 4`. -/
theorem kleinFourPerm_lt_alternatingGroup_of_card_eq_four (hX : Fintype.card X = 4) :
    kleinFourPerm X < alternatingGroup X := by
  rw [lt_iff_le_and_ne]
  refine ⟨kleinFourPerm_le_alternatingGroup X, fun h ↦ ?_⟩
  have h4 := natCard_kleinFourPerm hX
  have h12 := alternatingGroup.card_of_card_eq_four
    ((Nat.card_eq_fintype_card (α := X)).trans hX)
  rw [h, h12] at h4
  omega

end KleinFourPerm

section NormalClassification

private lemma map_permCongr_alternatingGroup {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) :
    (alternatingGroup X).map e.permCongrHom.toMonoidHom = alternatingGroup Y := by
  ext σ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
    mem_alternatingGroup]
  refine ⟨?_, fun hσ ↦ ⟨e.symm.permCongr σ, ?_, ?_⟩⟩
  · rintro ⟨τ, hτ, rfl⟩
    rwa [Equiv.Perm.sign_permCongr]
  · rwa [Equiv.Perm.sign_permCongr]
  · ext y
    simp

private lemma map_permCongr_kleinFourPerm {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (hX : Fintype.card X = 4) :
    (kleinFourPerm X).map e.permCongrHom.toMonoidHom = kleinFourPerm Y := by
  have hY : Fintype.card Y = 4 := (Fintype.card_congr e).symm.trans hX
  have hcX : Nat.card X = 4 := (Nat.card_eq_fintype_card (α := X)).trans hX
  have hcY : Nat.card Y = 4 := (Nat.card_eq_fintype_card (α := Y)).trans hY
  have hcomm :
      (alternatingGroup Y).subtype.comp (Equiv.altCongrHom e).toMonoidHom =
        e.permCongrHom.toMonoidHom.comp (alternatingGroup X).subtype := by
    ext ⟨σ, _⟩ y
    rfl
  rw [kleinFourPerm_def, kleinFourPerm_def,
    alternatingGroup.kleinFour_eq_commutator hcX, alternatingGroup.kleinFour_eq_commutator hcY,
    Subgroup.map_map, ← hcomm, ← Subgroup.map_map]
  have hmap :
      (commutator (alternatingGroup X)).map (Equiv.altCongrHom e).toMonoidHom =
        commutator (alternatingGroup Y) := by
    have htop : (⊤ : Subgroup (alternatingGroup X)).map (Equiv.altCongrHom e).toMonoidHom = ⊤ :=
      Subgroup.map_top_of_surjective _ (Equiv.altCongrHom e).surjective
    have hcomm_map := Subgroup.map_commutator (G := alternatingGroup X) (G' := alternatingGroup Y)
      (H₁ := ⊤) (H₂ := ⊤) (Equiv.altCongrHom e).toMonoidHom
    change Subgroup.map (Equiv.altCongrHom e).toMonoidHom
        (⁅(⊤ : Subgroup (alternatingGroup X)), ⊤⁆) =
      ⁅(⊤ : Subgroup (alternatingGroup Y)), ⊤⁆
    rw [hcomm_map, htop]
  rw [hmap]

private lemma fin3_conj_odd_mem_alt_aux :
    ∀ g : Equiv.Perm (Fin 3), Equiv.Perm.sign g ≠ 1 →
      ∃ h : Equiv.Perm (Fin 3),
        g * (h * g * h⁻¹) ≠ 1 ∧ Equiv.Perm.sign (g * (h * g * h⁻¹)) = 1 := by
  decide

private lemma fin3_conj_odd_mem_alt (g : Equiv.Perm (Fin 3))
    (hg : g ∉ alternatingGroup (Fin 3)) :
    ∃ h : Equiv.Perm (Fin 3),
      g * (h * g * h⁻¹) ≠ 1 ∧ g * (h * g * h⁻¹) ∈ alternatingGroup (Fin 3) := by
  have hsign : Equiv.Perm.sign g ≠ 1 := fun hs ↦ hg (mem_alternatingGroup.mpr hs)
  obtain ⟨h, hne, hs⟩ := fin3_conj_odd_mem_alt_aux g hsign
  exact ⟨h, hne, mem_alternatingGroup.mpr hs⟩

private lemma fin3_alt_le_of_mem_aux :
    ∀ (g x : Equiv.Perm (Fin 3)), g ≠ 1 → Equiv.Perm.sign g = 1 →
      Equiv.Perm.sign x = 1 → x = 1 ∨ x = g ∨ x = g * g := by
  decide

private lemma fin3_alt_le_of_mem {N : Subgroup (Equiv.Perm (Fin 3))}
    {g : Equiv.Perm (Fin 3)} (hgN : g ∈ N) (hg1 : g ≠ 1) (hgA : g ∈ alternatingGroup (Fin 3)) :
    alternatingGroup (Fin 3) ≤ N := by
  intro x hx
  rcases fin3_alt_le_of_mem_aux g x hg1 (mem_alternatingGroup.mp hgA)
      (mem_alternatingGroup.mp hx) with rfl | rfl | rfl
  · exact N.one_mem
  · exact hgN
  · exact N.mul_mem hgN hgN

private lemma exists_ne_one_of_ne_bot {G : Type*} [Group G] {N : Subgroup G} (hN : N ≠ ⊥) :
    ∃ g ∈ N, g ≠ 1 := by
  by_contra! hall
  apply hN
  ext x
  exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ N.one_mem⟩

private lemma normal_fin3 (N : Subgroup (Equiv.Perm (Fin 3))) [hN : N.Normal] :
    N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤ := by
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  obtain ⟨g, hgN, hg1⟩ := exists_ne_one_of_ne_bot hbot
  by_cases hgA : g ∈ alternatingGroup (Fin 3)
  · have hle : alternatingGroup (Fin 3) ≤ N := fin3_alt_le_of_mem hgN hg1 hgA
    have hdvd : N.index ∣ (alternatingGroup (Fin 3)).index := Subgroup.index_dvd_of_le hle
    rw [alternatingGroup.index_eq_two] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact Or.inr (Or.inr (Subgroup.index_eq_one.mp h1))
    · exact Or.inr (Or.inl (eq_alternatingGroup_of_index_eq_two h2))
  · obtain ⟨h, hne, hA⟩ := fin3_conj_odd_mem_alt g hgA
    have hmem : g * (h * g * h⁻¹) ∈ N := N.mul_mem hgN (hN.conj_mem g hgN h)
    have hle : alternatingGroup (Fin 3) ≤ N := fin3_alt_le_of_mem hmem hne hA
    have hlt : alternatingGroup (Fin 3) < N :=
      lt_of_le_of_ne hle fun heq ↦ hgA (heq ▸ hgN)
    have hindex_lt : N.index < (alternatingGroup (Fin 3)).index := by
      have hcardA := Subgroup.index_mul_card (alternatingGroup (Fin 3))
      have hcardN := Subgroup.index_mul_card N
      have hcard_lt : Nat.card (alternatingGroup (Fin 3)) < Nat.card N := by
        have hsub : (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) ⊂ N :=
          SetLike.coe_ssubset_coe.mpr hlt
        change Nat.card ↑(alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) <
            Nat.card ↑(N : Set (Equiv.Perm (Fin 3)))
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_lt_ncard hsub (Set.toFinite _)
      by_contra hle_idx
      push Not at hle_idx
      have hposA : 0 < (alternatingGroup (Fin 3)).index := Subgroup.index_pos
      have hmul : (alternatingGroup (Fin 3)).index * Nat.card (alternatingGroup (Fin 3)) <
          N.index * Nat.card N :=
        Nat.mul_lt_mul_of_le_of_lt' hle_idx hcard_lt hposA
      omega
    rw [alternatingGroup.index_eq_two] at hindex_lt
    have hpos : 0 < N.index := Subgroup.index_pos
    exact Or.inr (Or.inr (Subgroup.index_eq_one.mp (by omega)))

private lemma fin4_conj_mem_kleinFour_aux :
    ∀ g : Equiv.Perm (Fin 4), g ≠ 1 →
      ∃ h : Equiv.Perm (Fin 4),
        g * (h * g * h⁻¹) ≠ 1 ∧
          (g * (h * g * h⁻¹) = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
            g * (h * g * h⁻¹) = Equiv.swap 0 3 * Equiv.swap 1 2 ∨
            g * (h * g * h⁻¹) = Equiv.swap 0 2 * Equiv.swap 1 3) := by
  decide

private lemma fin4_conj_mem_kleinFour (g : Equiv.Perm (Fin 4)) (hg1 : g ≠ 1) :
    ∃ h : Equiv.Perm (Fin 4),
      g * (h * g * h⁻¹) ≠ 1 ∧ TauCeti.symmetricGroupFourMatchingHom (g * (h * g * h⁻¹)) = 1 := by
  obtain ⟨h, hne, hv⟩ := fin4_conj_mem_kleinFour_aux g hg1
  refine ⟨h, hne, ?_⟩
  rw [← MonoidHom.mem_ker, TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff]
  rcases hv with h0 | h1 | h2
  · exact Or.inr ⟨0, h0.trans TauCeti.symmetricGroupFourMatching_zero.symm⟩
  · exact Or.inr ⟨1, h1.trans TauCeti.symmetricGroupFourMatching_one.symm⟩
  · exact Or.inr ⟨2, h2.trans TauCeti.symmetricGroupFourMatching_two.symm⟩

private lemma fin4_kleinFour_gen_aux :
    ∀ v w : Equiv.Perm (Fin 4), v ≠ 1 →
      (v = 1 ∨ v = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        v = Equiv.swap 0 3 * Equiv.swap 1 2 ∨ v = Equiv.swap 0 2 * Equiv.swap 1 3) →
      (w = 1 ∨ w = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        w = Equiv.swap 0 3 * Equiv.swap 1 2 ∨ w = Equiv.swap 0 2 * Equiv.swap 1 3) →
      w = 1 ∨ ∃ h : Equiv.Perm (Fin 4), h * v * h⁻¹ = w := by
  decide

private lemma mem_kleinFour_disj_iff (σ : Equiv.Perm (Fin 4)) :
    TauCeti.symmetricGroupFourMatchingHom σ = 1 ↔
      (σ = 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        σ = Equiv.swap 0 3 * Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 3) := by
  rw [← MonoidHom.mem_ker, TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨m, rfl⟩)
    · exact Or.inl rfl
    · fin_cases m
      · exact Or.inr (Or.inl TauCeti.symmetricGroupFourMatching_zero)
      · exact Or.inr (Or.inr (Or.inl TauCeti.symmetricGroupFourMatching_one))
      · exact Or.inr (Or.inr (Or.inr TauCeti.symmetricGroupFourMatching_two))
  · rintro (rfl | h0 | h1 | h2)
    · exact Or.inl rfl
    · exact Or.inr ⟨0, h0.trans TauCeti.symmetricGroupFourMatching_zero.symm⟩
    · exact Or.inr ⟨1, h1.trans TauCeti.symmetricGroupFourMatching_one.symm⟩
    · exact Or.inr ⟨2, h2.trans TauCeti.symmetricGroupFourMatching_two.symm⟩

private lemma fin4_kleinFour_le_of_ker_ne_bot (v : Equiv.Perm (Fin 4))
    (hv1 : v ≠ 1) (hvker : TauCeti.symmetricGroupFourMatchingHom v = 1)
    {N : Subgroup (Equiv.Perm (Fin 4))} [hN : N.Normal] (hvN : v ∈ N) :
    TauCeti.symmetricGroupFourMatchingHom.ker ≤ N := by
  intro w hw
  rcases fin4_kleinFour_gen_aux v w hv1 ((mem_kleinFour_disj_iff v).mp hvker)
      ((mem_kleinFour_disj_iff w).mp (MonoidHom.mem_ker.mp hw)) with rfl | ⟨h, rfl⟩
  · exact N.one_mem
  · exact hN.conj_mem v hvN h

private lemma normal_fin4 (N : Subgroup (Equiv.Perm (Fin 4))) [hN : N.Normal] :
    N = ⊥ ∨ N = kleinFourPerm (Fin 4) ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤ := by
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  obtain ⟨g, hgN, hg1⟩ := exists_ne_one_of_ne_bot hbot
  obtain ⟨h, hv1, hvker⟩ := fin4_conj_mem_kleinFour g hg1
  have hvN : g * (h * g * h⁻¹) ∈ N := N.mul_mem hgN (hN.conj_mem g hgN h)
  have hker : TauCeti.symmetricGroupFourMatchingHom.ker ≤ N :=
    fin4_kleinFour_le_of_ker_ne_bot _ hv1 hvker hvN
  let q := TauCeti.symmetricGroupFourMatchingHom
  let M : Subgroup (Equiv.Perm (Fin 3)) := N.map q
  have hM : M.Normal := Subgroup.Normal.map hN q TauCeti.symmetricGroupFourMatchingHom_surjective
  have hN_eq : M.comap q = N := Subgroup.comap_map_eq_self hker
  rcases normal_fin3 M with hMbot | hMalt | hMtop
  · refine Or.inr (Or.inl ?_)
    rw [← hN_eq, hMbot]
    ext σ
    rw [Subgroup.mem_comap, Subgroup.mem_bot, ← MonoidHom.mem_ker,
      TauCeti.ker_symmetricGroupFourMatchingHom, kleinFourPerm_def]
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [← hN_eq, hMalt]
    ext σ
    simp only [Subgroup.mem_comap, mem_alternatingGroup]
    rw [TauCeti.sign_symmetricGroupFourMatchingHom]
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [← hN_eq, hMtop, Subgroup.comap_top]

/-- Classification of normal subgroups of `Equiv.Perm X` when `Fintype.card X ≤ 1`. -/
theorem normal_eq_bot_of_card_le_one {X : Type*} [Fintype X]
    (hX : Fintype.card X ≤ 1) (N : Subgroup (Equiv.Perm X)) : N = ⊥ := by
  have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hX
  exact Subsingleton.elim N ⊥

/-- Classification of normal subgroups of `Equiv.Perm X` when `Fintype.card X = 2`. -/
theorem normal_eq_bot_or_top_of_card_eq_two {X : Type*} [Fintype X]
    (hX : Fintype.card X = 2) (N : Subgroup (Equiv.Perm X)) : N = ⊥ ∨ N = ⊤ := by
  classical
  have hcard : Nat.card (Equiv.Perm X) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, hX]
    decide
  have hdvd : Nat.card N ∣ 2 := by
    rw [← hcard]
    exact Subgroup.card_subgroup_dvd_card N
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · refine Or.inl ?_
    have : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp (by omega)
    ext x
    exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1),
      fun hx ↦ hx ▸ N.one_mem⟩
  · exact Or.inr (Subgroup.eq_top_of_card_eq N (h2.trans hcard.symm))

/-- Classification of normal subgroups of `Equiv.Perm X` when `Fintype.card X = 3`. -/
theorem normal_eq_bot_or_alternatingGroup_or_top_of_card_eq_three {X : Type*}
    [Fintype X] [DecidableEq X] (hX : Fintype.card X = 3)
    (N : Subgroup (Equiv.Perm X)) [hN : N.Normal] :
    N = ⊥ ∨ N = alternatingGroup X ∨ N = ⊤ := by
  let e : X ≃ Fin 3 := Fintype.equivFinOfCardEq hX
  let φ := e.permCongrHom
  let M : Subgroup (Equiv.Perm (Fin 3)) := N.map φ.toMonoidHom
  have hM : M.Normal := Subgroup.Normal.map hN φ.toMonoidHom φ.surjective
  have hinj : Function.Injective (Subgroup.map φ.toMonoidHom) :=
    Subgroup.map_injective φ.injective
  rcases normal_fin3 M with hMbot | hMalt | hMtop
  · exact Or.inl (hinj (hMbot.trans (Subgroup.map_bot φ.toMonoidHom).symm))
  · exact Or.inr (Or.inl (hinj (hMalt.trans (map_permCongr_alternatingGroup e).symm)))
  · exact Or.inr (Or.inr (hinj (hMtop.trans (Subgroup.map_top_of_surjective _ φ.surjective).symm)))

/-- Classification of normal subgroups of `Equiv.Perm X` when `Fintype.card X = 4`. -/
theorem normal_eq_bot_or_kleinFourPerm_or_alternatingGroup_or_top_of_card_eq_four {X : Type*}
    [Fintype X] [DecidableEq X] (hX : Fintype.card X = 4)
    (N : Subgroup (Equiv.Perm X)) [hN : N.Normal] :
    N = ⊥ ∨ N = kleinFourPerm X ∨ N = alternatingGroup X ∨ N = ⊤ := by
  let e : X ≃ Fin 4 := Fintype.equivFinOfCardEq hX
  let φ := e.permCongrHom
  let M : Subgroup (Equiv.Perm (Fin 4)) := N.map φ.toMonoidHom
  have hM : M.Normal := Subgroup.Normal.map hN φ.toMonoidHom φ.surjective
  have hinj : Function.Injective (Subgroup.map φ.toMonoidHom) :=
    Subgroup.map_injective φ.injective
  rcases normal_fin4 M with hMbot | hMk4 | hMalt | hMtop
  · exact Or.inl (hinj (hMbot.trans (Subgroup.map_bot φ.toMonoidHom).symm))
  · exact Or.inr (Or.inl (hinj (hMk4.trans (map_permCongr_kleinFourPerm e hX).symm)))
  · exact Or.inr (Or.inr (Or.inl (hinj (hMalt.trans (map_permCongr_alternatingGroup e).symm))))
  · exact Or.inr (Or.inr (Or.inr (hinj
      (hMtop.trans (Subgroup.map_top_of_surjective _ φ.surjective).symm))))

/-- Classification of normal subgroups of `Equiv.Perm X` when `5 ≤ Fintype.card X`. -/
theorem normal_eq_bot_or_alternatingGroup_or_top_of_five_le_card {X : Type*}
    [Fintype X] [DecidableEq X] (hX : 5 ≤ Fintype.card X)
    (N : Subgroup (Equiv.Perm X)) [N.Normal] :
    N = ⊥ ∨ N = alternatingGroup X ∨ N = ⊤ := by
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  obtain ⟨g, hgN, hg1⟩ := exists_ne_one_of_ne_bot hbot
  have hnt : Nontrivial N := ⟨⟨⟨g, hgN⟩, 1, fun h ↦ hg1 (congrArg Subtype.val h)⟩⟩
  have hle : alternatingGroup X ≤ N :=
    alternatingGroup_le_of_normal (by simpa [Nat.card_eq_fintype_card] using hX) hnt
  have hntX : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdvd : N.index ∣ (alternatingGroup X).index := Subgroup.index_dvd_of_le hle
  rw [alternatingGroup.index_eq_two] at hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact Or.inr (Or.inr (Subgroup.index_eq_one.mp h1))
  · exact Or.inr (Or.inl (eq_alternatingGroup_of_index_eq_two h2))

/-- The normal subgroups of a finite symmetric group `Equiv.Perm X` form a chain. -/
theorem isTotal_normalSubgroup (X : Type*) [Finite X] :
    Std.Total (α := {N : Subgroup (Equiv.Perm X) // N.Normal}) (· ≤ ·) := by
  cases nonempty_fintype X
  classical
  refine ⟨fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ?_⟩
  change N₁ ≤ N₂ ∨ N₂ ≤ N₁
  by_cases h01 : Fintype.card X ≤ 1
  · rw [normal_eq_bot_of_card_le_one h01 N₁, normal_eq_bot_of_card_le_one h01 N₂]
    exact Or.inl le_rfl
  by_cases h2 : Fintype.card X = 2
  · rcases normal_eq_bot_or_top_of_card_eq_two h2 N₁ with rfl | rfl <;>
      rcases normal_eq_bot_or_top_of_card_eq_two h2 N₂ with rfl | rfl <;>
      simp
  by_cases h3 : Fintype.card X = 3
  · rcases @normal_eq_bot_or_alternatingGroup_or_top_of_card_eq_three _ _ _ h3 N₁ h₁ with
        rfl | rfl | rfl <;>
      rcases @normal_eq_bot_or_alternatingGroup_or_top_of_card_eq_three _ _ _ h3 N₂ h₂ with
        rfl | rfl | rfl <;>
      simp
  by_cases h4 : Fintype.card X = 4
  · have hk : kleinFourPerm X ≤ alternatingGroup X := kleinFourPerm_le_alternatingGroup X
    rcases @normal_eq_bot_or_kleinFourPerm_or_alternatingGroup_or_top_of_card_eq_four
        _ _ _ h4 N₁ h₁ with rfl | rfl | rfl | rfl <;>
      rcases @normal_eq_bot_or_kleinFourPerm_or_alternatingGroup_or_top_of_card_eq_four
        _ _ _ h4 N₂ h₂ with rfl | rfl | rfl | rfl <;>
      simp [hk]
  · have h5 : 5 ≤ Fintype.card X := by omega
    rcases @normal_eq_bot_or_alternatingGroup_or_top_of_five_le_card _ _ _ h5 N₁ h₁ with
        rfl | rfl | rfl <;>
      rcases @normal_eq_bot_or_alternatingGroup_or_top_of_five_le_card _ _ _ h5 N₂ h₂ with
        rfl | rfl | rfl <;>
      simp

/-- Exact count of normal subgroups of `Equiv.Perm X` for `Nat.card X ≤ 1`: equal to `1`. -/
theorem natCard_normalSubgroup_of_card_le_one {X : Type*} [Finite X] (hX : Nat.card X ≤ 1) :
    Nat.card {N : Subgroup (Equiv.Perm X) // N.Normal} = 1 := by
  cases nonempty_fintype X
  have hX' : Fintype.card X ≤ 1 := by simpa [Nat.card_eq_fintype_card] using hX
  have : Unique {N : Subgroup (Equiv.Perm X) // N.Normal} :=
    ⟨⟨⟨⊥, inferInstance⟩⟩, fun N ↦ Subtype.ext (normal_eq_bot_of_card_le_one hX' N.1)⟩
  exact Nat.card_unique

/-- Exact count of normal subgroups of `Equiv.Perm X` for `Nat.card X = 2`: equal to `2`. -/
theorem natCard_normalSubgroup_of_card_eq_two {X : Type*} [Finite X] (hX : Nat.card X = 2) :
    Nat.card {N : Subgroup (Equiv.Perm X) // N.Normal} = 2 := by
  cases nonempty_fintype X
  classical
  have hX' : Fintype.card X = 2 := by simpa [Nat.card_eq_fintype_card] using hX
  have hne : (⊥ : Subgroup (Equiv.Perm X)) ≠ ⊤ := by
    intro h
    have h1 : Nat.card (⊥ : Subgroup (Equiv.Perm X)) = Nat.card (⊤ : Subgroup (Equiv.Perm X)) := by
      rw [h]
    rw [Subgroup.card_bot, Subgroup.card_top, Nat.card_perm, hX] at h1
    have h2 : (2 : ℕ).factorial = 2 := by decide
    omega
  let e : {N : Subgroup (Equiv.Perm X) // N.Normal} ≃ Fin 2 :=
    { toFun := fun N ↦ if N.1 = ⊥ then 0 else 1
      invFun := ![⟨⊥, inferInstance⟩, ⟨⊤, inferInstance⟩]
      left_inv := fun N ↦ Subtype.ext <| by
        rcases normal_eq_bot_or_top_of_card_eq_two hX' N.1 with h | h <;>
          simp [h, hne.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hne.symm] }
  rw [Nat.card_congr e, Nat.card_fin]

/-- Exact count of normal subgroups of `Equiv.Perm X` for `Nat.card X = 3` or `5 ≤ Nat.card X`:
equal to `3`. -/
theorem natCard_normalSubgroup_of_card_eq_three_or_five_le {X : Type*} [Finite X]
    (hX : Nat.card X = 3 ∨ 5 ≤ Nat.card X) :
    Nat.card {N : Subgroup (Equiv.Perm X) // N.Normal} = 3 := by
  cases nonempty_fintype X
  classical
  have hX' : Fintype.card X = 3 ∨ 5 ≤ Fintype.card X := by
    simpa [Nat.card_eq_fintype_card] using hX
  have h3 : 3 ≤ Fintype.card X := by omega
  have hba : (⊥ : Subgroup (Equiv.Perm X)) < alternatingGroup X :=
    bot_lt_alternatingGroup_of_three_le_card h3
  have hat : alternatingGroup X < ⊤ :=
    alternatingGroup_lt_top_of_two_le_card (by omega)
  let e : {N : Subgroup (Equiv.Perm X) // N.Normal} ≃ Fin 3 :=
    { toFun := fun N ↦ if N.1 = ⊥ then 0 else if N.1 = alternatingGroup X then 1 else 2
      invFun := ![⟨⊥, inferInstance⟩, ⟨alternatingGroup X, inferInstance⟩, ⟨⊤, inferInstance⟩]
      left_inv := fun N ↦ Subtype.ext <| by
        have hcls : N.1 = ⊥ ∨ N.1 = alternatingGroup X ∨ N.1 = ⊤ := by
          rcases hX' with h | h
          · exact @normal_eq_bot_or_alternatingGroup_or_top_of_card_eq_three _ _ _ h N.1 N.2
          · exact @normal_eq_bot_or_alternatingGroup_or_top_of_five_le_card _ _ _ h N.1 N.2
        rcases hcls with h | h | h <;>
          simp [h, hba.ne', hat.ne', (hba.trans hat).ne']
      right_inv := fun i ↦ by
        fin_cases i <;> simp [hba.ne', hat.ne', (hba.trans hat).ne'] }
  rw [Nat.card_congr e, Nat.card_fin]

/-- Exact count of normal subgroups of `Equiv.Perm X` for `Nat.card X = 4`: equal to `4`. -/
theorem natCard_normalSubgroup_of_card_eq_four {X : Type*} [Finite X] (hX : Nat.card X = 4) :
    Nat.card {N : Subgroup (Equiv.Perm X) // N.Normal} = 4 := by
  cases nonempty_fintype X
  classical
  have hX' : Fintype.card X = 4 := by simpa [Nat.card_eq_fintype_card] using hX
  have hbv : (⊥ : Subgroup (Equiv.Perm X)) < kleinFourPerm X :=
    kleinFourPerm_bot_lt_of_card_eq_four hX'
  have hva : kleinFourPerm X < alternatingGroup X :=
    kleinFourPerm_lt_alternatingGroup_of_card_eq_four hX'
  have hat : alternatingGroup X < ⊤ :=
    alternatingGroup_lt_top_of_two_le_card (by omega)
  have hkN : (kleinFourPerm X).Normal := normal_kleinFourPerm hX'
  let e : {N : Subgroup (Equiv.Perm X) // N.Normal} ≃ Fin 4 :=
    { toFun := fun N ↦
        if N.1 = ⊥ then 0
        else if N.1 = kleinFourPerm X then 1
        else if N.1 = alternatingGroup X then 2
        else 3
      invFun :=
        ![⟨⊥, inferInstance⟩, ⟨kleinFourPerm X, hkN⟩,
          ⟨alternatingGroup X, inferInstance⟩, ⟨⊤, inferInstance⟩]
      left_inv := fun N ↦ Subtype.ext <| by
        rcases @normal_eq_bot_or_kleinFourPerm_or_alternatingGroup_or_top_of_card_eq_four
            _ _ _ hX' N.1 N.2 with h | h | h | h <;>
          simp [h, hbv.ne', hva.ne', hat.ne', (hbv.trans hva).ne',
            (hva.trans hat).ne', (hbv.trans (hva.trans hat)).ne']
      right_inv := fun i ↦ by
        fin_cases i <;>
          simp [hbv.ne', hva.ne', hat.ne', (hbv.trans hva).ne',
            (hva.trans hat).ne', (hbv.trans (hva.trans hat)).ne'] }
  rw [Nat.card_congr e, Nat.card_fin]

end NormalClassification

end Equiv.Perm
