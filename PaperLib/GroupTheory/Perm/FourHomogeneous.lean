module

public import PaperLib.GroupTheory.Perm.HomogeneousTransitivity

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith

/-!
# Livingstone–Wagner $4$-Homogeneity Upgrade

This module proves the Livingstone–Wagner transitivity upgrade for $4$-homogeneous group actions
on finite sets, building on `PaperLib.GroupTheory.Perm.HomogeneousTransitivity`:

1. **Lower-degree consequences**: every $4$-homogeneous action on a finite set of cardinality at
   least $7$ is $3$-homogeneous (`Set.powersetCard.isPretransitive_three_of_four_homogeneous`) and
   $2$-pretransitive (`Set.powersetCard.isMultiplyPretransitive_two_of_four_homogeneous`).
2. **Livingstone–Wagner $4$-homogeneity upgrade**: every $4$-homogeneous group action on a finite
   set of cardinality at least $8$ is $3$-pretransitive
   (`Set.powersetCard.isMultiplyPretransitive_three_of_four_homogeneous`), proved in Lean with
   standard axioms via
   orbit-count monotonicity on point stabilizers, regular-tournament triple counts, and
   cherry-graph rigidity.
3. **Witnesses**: positive witnesses for `alternatingGroup (Fin 8)` and sharpness witnesses on
   `Fin 4` for $\bot \le \mathrm{Perm}(\mathrm{Fin}\,4)$.

## Main declarations

- `Set.powersetCard.isPretransitive_three_of_four_homogeneous`
- `Set.powersetCard.isMultiplyPretransitive_two_of_four_homogeneous`
- `Set.powersetCard.isMultiplyPretransitive_three_of_four_homogeneous`
- `Set.powersetCard.isPretransitive_alternating_fin_eight_four`
- `MulAction.isMultiplyPretransitive_alternating_fin_eight_three`
- `Set.powersetCard.isPretransitive_bot_fin_four_four`
- `Set.powersetCard.not_isPretransitive_bot_fin_four_three`
- `MulAction.not_isMultiplyPretransitive_bot_fin_four_three`
-/

@[expose] public section

open scoped Pointwise

section FourHomogeneousUpgrade

namespace Set.powersetCard

/-- Every $4$-homogeneous group action on a finite set of cardinality at least $7$ is
$3$-homogeneous. -/
theorem isPretransitive_three_of_four_homogeneous
    {G α : Type*} [Group G] [MulAction G α] [Fintype α] [DecidableEq α]
    (hcard : 7 ≤ Fintype.card α)
    (h4h : MulAction.IsPretransitive G (Set.powersetCard α 4)) :
    MulAction.IsPretransitive G (Set.powersetCard α 3) :=
  isPretransitive_of_add_le G α (k := 3) (m := 4) (by decide) (by omega)

/-- Every $4$-homogeneous group action on a finite set of cardinality at least $7$ is
$2$-pretransitive. -/
theorem isMultiplyPretransitive_two_of_four_homogeneous
    {G α : Type*} [Group G] [MulAction G α] [Fintype α] [DecidableEq α]
    (hcard : 7 ≤ Fintype.card α)
    (h4h : MulAction.IsPretransitive G (Set.powersetCard α 4)) :
    MulAction.IsMultiplyPretransitive G α 2 :=
  isMultiplyPretransitive_two_of_three_homogeneous (by omega)
    (isPretransitive_three_of_four_homogeneous hcard h4h)

private lemma card_quad {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  finset_card

private lemma univ_eq_pair {α : Type*} [Fintype α] [DecidableEq α] {a b : α}
    (hc : Fintype.card α = 2) (hab : a ≠ b) : (Finset.univ : Finset α) = {a, b} := by
  finset_card

private lemma univ_eq_triple {α : Type*} [Fintype α] [DecidableEq α] {a b c : α}
    (hc : Fintype.card α = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ : Finset α) = {a, b, c} := by
  finset_card

private lemma exists_notMem_pair {α : Type*} [Fintype α]
    (hc : 3 ≤ Fintype.card α) (a b : α) : ∃ c : α, c ≠ a ∧ c ≠ b := by
  classical
  have ⟨c, hc'⟩ : ∃ c, c ∉ ({a, b} : Finset α) := by finset_card
  exact ⟨c, by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hc'⟩

private lemma card_filter_eq_of_smul {H β : Type*} [Group H] [MulAction H β] [Fintype β]
    (P Q : β → Prop) [DecidablePred P] [DecidablePred Q] (g : H) (h : ∀ y : β, Q (g • y) ↔ P y) :
    (Finset.univ.filter Q).card = (Finset.univ.filter P).card :=
  Finset.card_bij (fun y _ ↦ g⁻¹ • y)
    (fun y hy ↦ by simpa [← h, smul_inv_smul] using hy)
    (fun _ _ _ _ heq ↦ MulAction.injective g⁻¹ heq)
    (fun y hy ↦ ⟨g • y, by simpa [h] using hy, inv_smul_smul g y⟩)

private def mkPair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) : Set.powersetCard α 2 :=
  ⟨{a, b}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hab)⟩

private def mkTriple {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Set.powersetCard α 3 :=
  ⟨{a, b, c}, by rw [Set.powersetCard.mem_iff]; finset_card⟩

private lemma finset_pair_eq_pair_iff {α : Type*} [DecidableEq α] {x y c d : α} (hxy : x ≠ y) :
    ({x, y} : Finset α) = {c, d} ↔ (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by
  constructor
  · intro h
    have hx := Finset.ext_iff.mp h x; have hy := Finset.ext_iff.mp h y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm x y

private lemma smul_finset_eq_self_of_involution {G α : Type*} [Group G] [MulAction G α]
    [DecidableEq α] {τ : G} (hτ2 : τ * τ = 1) {s : Finset α}
    (hclosed : ∀ w ∈ s, τ • w ∈ s) : τ • s = s := by
  ext w; simp only [Finset.mem_smul_finset]
  exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hclosed v hv,
    fun hw ↦ ⟨τ • w, hclosed w hw, by rw [← mul_smul, hτ2, one_smul]⟩⟩

private lemma smul_mem_of_eq {G α : Type*} [Group G] [MulAction G α] [DecidableEq α] {k : ℕ}
    {g : G} {A B : Set.powersetCard α k} (hg : g • A = B) {y : α} (hy : y ∈ A.1) : g • y ∈ B.1 := by
  rw [← (by simpa [Set.powersetCard.coe_smul] using congrArg Subtype.val hg : g • A.1 = B.1)]
  exact Finset.smul_mem_smul_finset hy

private lemma conj_mem_stabilizer {G X : Type*} [Group G] [MulAction G X] {g u : G} {x y : X}
    (hg : g • x = x) (hu : u • x = y) : u * g * u⁻¹ ∈ MulAction.stabilizer G y := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff.mpr hu.symm, hg, hu]

private def setwiseActionHom {G α : Type*} [Group G] [MulAction G α] [DecidableEq α] {k : ℕ}
    (S : Set.powersetCard α k) : MulAction.stabilizer G S →* Equiv.Perm S.1 where
  toFun g :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨(g : G) • x, smul_mem_of_eq g.2 hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨(g : G)⁻¹ • x, smul_mem_of_eq (inv_smul_eq_iff.mpr g.2.symm) hx⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (inv_smul_smul (g : G) x)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (smul_inv_smul (g : G) x) }
  map_one' := by ext ⟨x, _⟩; simp
  map_mul' _ _ := by ext ⟨x, _⟩; simp [mul_smul]

@[instance_reducible]
private def instSetwiseMulAction {G α : Type*} [Group G] [MulAction G α] [DecidableEq α] {k : ℕ}
    (S : Set.powersetCard α k) : MulAction (MulAction.stabilizer G S) S.1 :=
  MulAction.compHom S.1 (setwiseActionHom S)

private lemma setwiseActionHom_apply {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    {k : ℕ} (S : Set.powersetCard α k) (g : MulAction.stabilizer G S) (x : S.1) :
    ((setwiseActionHom S g x : S.1) : α) = (g : G) • (x : α) := rfl

private def insertBase {G α : Type*} [Group G] [MulAction G α] [DecidableEq α] {k : ℕ} (x : α)
    (B : Set.powersetCard (SubMulAction.ofStabilizer G x) k) : Set.powersetCard α (k + 1) :=
  ⟨insert x (B.1.map ⟨Subtype.val, Subtype.val_injective⟩), by
    have hxnm : x ∉ B.1.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      exact fun y _ hy ↦ y.2 hy
    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hxnm, Finset.card_map, B.2]⟩

private lemma insertBase_smul {G α : Type*} [Group G] [MulAction G α] [DecidableEq α] {k : ℕ}
    (x : α) (h : MulAction.stabilizer G x)
    (B : Set.powersetCard (SubMulAction.ofStabilizer G x) k) :
    insertBase x (h • B) = (h : G) • insertBase x B := by
  apply Subtype.ext; rw [Set.powersetCard.coe_smul]; ext a
  simp only [insertBase, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_smul_finset]
  refine ⟨fun ha ↦ ?_, fun ⟨b, hb, hab⟩ ↦ ?_⟩
  · rcases ha with rfl | ⟨y, hy, rfl⟩
    · exact ⟨a, Or.inl rfl, h.2⟩
    · rw [Set.powersetCard.coe_smul, Finset.mem_smul_finset] at hy
      rcases hy with ⟨z, hz, rfl⟩; exact ⟨z.1, Or.inr ⟨z, hz, rfl⟩, rfl⟩
  · subst hab; rcases hb with rfl | ⟨z, hz, rfl⟩
    · exact Or.inl h.2
    · exact Or.inr ⟨h • z,
        by rw [Set.powersetCard.coe_smul]; exact Finset.smul_mem_smul_finset hz, rfl⟩

private lemma insertBase_injective {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    {k : ℕ} (x : α) : Function.Injective (insertBase (G := G) (k := k) x) := by
  intro B₁ B₂ h; apply Subtype.ext; ext ⟨y, hy⟩
  have hmem := Finset.ext_iff.mp (congrArg Subtype.val h) y
  simp only [insertBase, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hmem
  have hne : y ≠ x := hy; simpa [hne, hy] using hmem

private lemma exists_insertBase_eq {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    {k : ℕ} (x : α) (S : Finset α) (hScard : S.card = k + 1) (hx : x ∈ S) :
    ∃ B : Set.powersetCard (SubMulAction.ofStabilizer G x) k, (insertBase x B).val = S := by
  classical
  let p : α → Prop := (· ∈ SubMulAction.ofStabilizer G x)
  let B : Set.powersetCard (SubMulAction.ofStabilizer G x) k := ⟨S.subtype p, by
    have hf : S.filter p = S.erase x := by
      ext z; simp [p, SubMulAction.mem_ofStabilizer_iff, Finset.mem_erase, and_comm]
    rw [Set.powersetCard.mem_iff, ← Finset.card_map (Function.Embedding.subtype p),
      Finset.subtype_map, hf, Finset.card_erase_of_mem hx, hScard]; omega⟩
  refine ⟨B, ?_⟩
  ext a
  simp only [insertBase, B, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_subtype, Subtype.exists]
  refine ⟨fun h ↦ h.elim (· ▸ hx) fun ⟨_, _, ha, rfl⟩ ↦ ha, fun ha ↦ ?_⟩
  by_cases hax : a = x
  exacts [.inl hax, .inr ⟨a, (SubMulAction.mem_ofStabilizer_iff G x).mpr hax, ha, rfl⟩]

private lemma stabilizer_orbit_equiv_setwise_orbit
    {G α : Type*} [Group G] [MulAction G α] [DecidableEq α] {k : ℕ}
    [hkh : MulAction.IsPretransitive G (Set.powersetCard α (k + 1))]
    [h1 : MulAction.IsPretransitive G α] (x : α) (S : Set.powersetCard α (k + 1)) :
    let _ := instSetwiseMulAction (G := G) S
    Nonempty (MulAction.orbitRel.Quotient (MulAction.stabilizer G x)
        (Set.powersetCard (SubMulAction.ofStabilizer G x) k) ≃
      MulAction.orbitRel.Quotient (MulAction.stabilizer G S) S.1) := by
  classical
  let _ := instSetwiseMulAction (G := G) S
  let mkS : S.1 → MulAction.orbitRel.Quotient (MulAction.stabilizer G S) S.1 :=
    Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G S) S.1)
  let f : Set.powersetCard (SubMulAction.ofStabilizer G x) k →
      MulAction.orbitRel.Quotient (MulAction.stabilizer G S) S.1 := fun B ↦
    let g := (hkh.exists_smul_eq (insertBase x B) S).choose
    mkS ⟨g • x, smul_mem_of_eq (hkh.exists_smul_eq (insertBase x B) S).choose_spec
      (Finset.mem_insert_self x _)⟩
  have hf_eq : ∀ (B : Set.powersetCard (SubMulAction.ofStabilizer G x) k) (g : G)
      (hg : g • insertBase x B = S),
      f B = mkS ⟨g • x, smul_mem_of_eq hg (Finset.mem_insert_self x _)⟩ := fun B g hg ↦ by
    dsimp only [f]; set g₀ := (hkh.exists_smul_eq (insertBase x B) S).choose
    exact Quotient.sound ⟨⟨g₀ * g⁻¹, by rw [MulAction.mem_stabilizer_iff, mul_smul,
      inv_smul_eq_iff.mpr hg.symm, (hkh.exists_smul_eq (insertBase x B) S).choose_spec]⟩,
      Subtype.ext (by change (g₀ * g⁻¹) • (g • x) = g₀ • x; rw [mul_smul, inv_smul_smul])⟩
  have hf_wd : ∀ B₁ B₂,
      MulAction.orbitRel (MulAction.stabilizer G x) _ B₁ B₂ → f B₁ = f B₂ := by
    rintro B₁ B₂ ⟨h, rfl⟩; obtain ⟨g, hg⟩ := hkh.exists_smul_eq (insertBase x (h • B₂)) S
    rw [hf_eq (h • B₂) g hg, hf_eq B₂ (g * (h : G)) (by rw [mul_smul, ← insertBase_smul, hg])]
    exact congrArg mkS (Subtype.ext (by change g • x = (g * (h : G)) • x; rw [mul_smul, h.2]))
  refine ⟨Equiv.ofBijective (Quotient.lift f hf_wd) ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩⟩
  · obtain ⟨B₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨B₂, rfl⟩ := Quotient.exists_rep q₂
    obtain ⟨g₁, hg₁⟩ := hkh.exists_smul_eq (insertBase x B₁) S
    obtain ⟨g₂, hg₂⟩ := hkh.exists_smul_eq (insertBase x B₂) S
    change f B₁ = f B₂ at hq; rw [hf_eq B₁ g₁ hg₁, hf_eq B₂ g₂ hg₂] at hq
    obtain ⟨s, hs⟩ := Quotient.exact hq
    have hsx : (s : G) • (g₂ • x) = g₁ • x := congrArg Subtype.val hs
    have hmem : g₁⁻¹ * (s : G) * g₂ ∈ MulAction.stabilizer G x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hsx, inv_smul_smul]
    exact Quotient.sound ⟨⟨g₁⁻¹ * (s : G) * g₂, hmem⟩, insertBase_injective x (by
      rw [insertBase_smul, mul_smul, mul_smul, hg₂, s.2, inv_smul_eq_iff.mpr hg₁.symm])⟩
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Quotient.exists_rep q; obtain ⟨g, hg⟩ := h1.exists_smul_eq x y
    let S' : Finset α := g⁻¹ • S.val
    have hxS' : x ∈ S' := Finset.mem_smul_finset.mpr ⟨y, hy, by rw [← hg, inv_smul_smul]⟩
    obtain ⟨B, hB⟩ := exists_insertBase_eq (G := G) x S'
      (by rw [Finset.card_smul_finset, S.property]) hxS'
    have htoB : g • insertBase x B = S := Subtype.ext (by
      rw [Set.powersetCard.coe_smul, hB, smul_inv_smul])
    exact ⟨⟦B⟧, by change f B = _; rw [hf_eq B g htoB]; exact congrArg mkS (Subtype.ext hg)⟩

private lemma card_orbit_mul_stabilizer {H X : Type*} [Group H] [MulAction H X] (a : X) :
    Nat.card (MulAction.orbit H a) * Nat.card (MulAction.stabilizer H a) = Nat.card H := by
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H a),
    ← Subgroup.index_eq_card, Subgroup.index_mul_card]

private lemma stabilizer_orbit_size_eq_of_setwise_eq
    {G α : Type*} [Group G] [Finite G] [MulAction G α] [DecidableEq α] {k : ℕ}
    (x : α) (S : Set.powersetCard α (k + 1))
    (B₁ B₂ : Set.powersetCard (SubMulAction.ofStabilizer G x) k) (g₁ g₂ : G)
    (hg₁ : g₁ • insertBase x B₁ = S) (hg₂ : g₂ • insertBase x B₂ = S)
    (horb : let _ := instSetwiseMulAction (G := G) S
      ∀ (hx₁ : g₁ • x ∈ S.1) (hx₂ : g₂ • x ∈ S.1),
        Nat.card (MulAction.orbit (MulAction.stabilizer G S) (⟨g₁ • x, hx₁⟩ : S.1)) =
          Nat.card (MulAction.orbit (MulAction.stabilizer G S) (⟨g₂ • x, hx₂⟩ : S.1))) :
    Nat.card (MulAction.orbit (MulAction.stabilizer G x) B₁) =
      Nat.card (MulAction.orbit (MulAction.stabilizer G x) B₂) := by
  let _ := instSetwiseMulAction (G := G) S
  have hstab : ∀ (B : Set.powersetCard (SubMulAction.ofStabilizer G x) k) (g : G)
      (hg : g • insertBase x B = S),
      Nat.card (MulAction.stabilizer (MulAction.stabilizer G x) B) =
        Nat.card (MulAction.stabilizer (MulAction.stabilizer G S)
          (⟨g • x, smul_mem_of_eq hg (Finset.mem_insert_self x _)⟩ : S.1)) := fun B g hg ↦
    Nat.card_congr
      { toFun := fun h ↦ ⟨⟨g * (h.1 : G) * g⁻¹,
          conj_mem_stabilizer (by rw [← insertBase_smul, h.2]) hg⟩,
          Subtype.ext (by
            change (g * (h.1 : G) * g⁻¹) • (g • x) = g • x
            rw [mul_smul, mul_smul, inv_smul_smul, h.1.2])⟩
        invFun := fun s ↦ ⟨⟨g⁻¹ * (s.1 : G) * g, by
          have hsx : (s.1 : G) • (g • x) = g • x := congrArg Subtype.val s.2
          rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hsx, inv_smul_smul]⟩,
          insertBase_injective x (by
            rw [insertBase_smul, mul_smul, mul_smul, hg, s.1.2, inv_smul_eq_iff.mpr hg.symm])⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by group))
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by group)) }
  have hs1 := card_orbit_mul_stabilizer (H := ↥(MulAction.stabilizer G x)) B₁
  have hs2 := card_orbit_mul_stabilizer (H := ↥(MulAction.stabilizer G x)) B₂
  have ht1 := card_orbit_mul_stabilizer (H := ↥(MulAction.stabilizer G S))
    (⟨g₁ • x, smul_mem_of_eq hg₁ (Finset.mem_insert_self x _)⟩ : S.1)
  have ht2 := card_orbit_mul_stabilizer (H := ↥(MulAction.stabilizer G S))
    (⟨g₂ • x, smul_mem_of_eq hg₂ (Finset.mem_insert_self x _)⟩ : S.1)
  rw [← hstab B₁ g₁ hg₁] at ht1
  rw [← hstab B₂ g₂ hg₂, ← horb (smul_mem_of_eq hg₁ (Finset.mem_insert_self x _))
    (smul_mem_of_eq hg₂ (Finset.mem_insert_self x _))] at ht2
  have : Nonempty (MulAction.orbit (MulAction.stabilizer G S)
      (⟨g₁ • x, smul_mem_of_eq hg₁ (Finset.mem_insert_self x _)⟩ : S.1)) :=
    ⟨⟨_, MulAction.mem_orbit_self _⟩⟩
  rw [Nat.eq_of_mul_eq_mul_left Nat.card_pos (ht1.trans ht2.symm)] at hs1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hs1.trans hs2.symm)

private lemma exists_involution_of_two_transitive {G α : Type*} [Group G] [Finite G]
    [MulAction G α] [Fintype α] (hcard : 2 ≤ Fintype.card α)
    (h2t : MulAction.IsMultiplyPretransitive G α 2) : ∃ τ : G, orderOf τ = 2 := by
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hcard : Fintype.card (Fin 2) ≤ Fintype.card α)
  have hidx := MulAction.index_stabilizer_finEmb_fintype G u
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm] at hidx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact exists_prime_orderOf_dvd_card' 2
    ((hidx ▸ (Nat.even_mul_pred_self (Fintype.card α)).two_dvd).trans (Subgroup.index_dvd_card _))

private lemma exists_smul_ne_of_orderOf_two {G α : Type*} [Group G] [MulAction G α]
    [FaithfulSMul G α] {τ : G} (hτ : orderOf τ = 2) : τ * τ = 1 ∧ ∃ a : α, τ • a ≠ a := by
  refine ⟨by have h := pow_orderOf_eq_one τ; rwa [hτ, sq] at h, ?_⟩
  by_contra hall; push Not at hall
  have h1' : τ = 1 := eq_of_smul_eq_smul (α := α) fun x ↦ by simpa using hall x
  simp [h1'] at hτ

private lemma mkQuad_mem_stabilizer {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    {τ : G} (hτ2 : τ * τ = 1) {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hτa : τ • a = b) (hτcd : (τ • c = c ∧ τ • d = d) ∨ (τ • c = d ∧ τ • d = c)) :
    ∃ S : Set.powersetCard α 4, S.val = {a, b, c, d} ∧ τ ∈ MulAction.stabilizer G S := by
  have hτb : τ • b = a := by rw [← hτa, ← mul_smul, hτ2, one_smul]
  refine ⟨⟨{a, b, c, d}, Set.powersetCard.mem_iff.mpr (card_quad hab hac had hbc hbd hcd)⟩,
    rfl, ?_⟩
  rw [MulAction.mem_stabilizer_iff]; apply Subtype.ext; rw [Set.powersetCard.coe_smul]
  refine smul_finset_eq_self_of_involution hτ2 fun w hw ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
  rcases hτcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw with rfl | rfl | rfl | rfl <;>
    simp [hτa, hτb, h1, h2]

private lemma exists_four_set_of_involution {G α : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] (hcard : 4 ≤ Fintype.card α) {τ : G} (hτ2 : τ * τ = 1)
    {a : α} (ha : τ • a ≠ a) :
    ∃ S : Set.powersetCard α 4, a ∈ S.val ∧ τ ∈ MulAction.stabilizer G S := by
  set b := τ • a; have hab : a ≠ b := ha.symm
  have hτb : τ • b = a := by rw [← mul_smul, hτ2, one_smul]
  have hex : ∃ c d : α, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
      ((τ • c = c ∧ τ • d = d) ∨ (τ • c = d ∧ τ • d = c)) := by
    by_cases h2 : ∃ c : α, c ≠ a ∧ c ≠ b ∧ τ • c ≠ c
    · rcases h2 with ⟨c, hca, hcb, hcm⟩
      exact ⟨c, τ • c, hca, hcb, fun h ↦ hcb (MulAction.injective τ (h.trans hτb.symm)),
        fun h ↦ hca (MulAction.injective τ h), hcm.symm,
        Or.inr ⟨rfl, by rw [← mul_smul, hτ2, one_smul]⟩⟩
    · push Not at h2
      obtain ⟨c, hca, hcb⟩ := exists_notMem_pair (by omega) a b
      have ⟨d, hd⟩ : ∃ d, d ∉ ({a, b, c} : Finset α) := by clear h2 ha hab hτb hca hcb; finset_card
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      exact ⟨c, d, hca, hcb, hd.left, hd.right.left, Ne.symm hd.right.right,
        Or.inl ⟨h2 c hca hcb, h2 d hd.left hd.right.left⟩⟩
  rcases hex with ⟨c, d, hca, hcb, hda, hdb, hcd, hτcd⟩
  obtain ⟨S, hSv, hτS⟩ := mkQuad_mem_stabilizer hτ2 hab hca.symm hda.symm hcb.symm hdb.symm hcd
    rfl hτcd
  exact ⟨S, by rw [hSv]; exact Finset.mem_insert_self a _, hτS⟩

private lemma exists_pair_disjoint_moved_of_fpf_involution
    {G α : Type*} [Group G] [MulAction G α] [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) {τ : G} (hτ2 : τ * τ = 1) (hfpf : ∀ x : α, τ • x ≠ x) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ≠ d ∧ τ • a = b ∧ τ • c = d ∧
      ∃ S : Set.powersetCard α 4, S.val = {a, b, c, d} ∧ τ ∈ MulAction.stabilizer G S := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  set b := τ • a; have hab : a ≠ b := (hfpf a).symm
  have hτb : τ • b = a := by rw [← mul_smul, hτ2, one_smul]
  obtain ⟨c, hca, hcb⟩ := exists_notMem_pair (by omega) a b
  set d := τ • c; have hcd : c ≠ d := (hfpf c).symm
  have hτd : τ • d = c := by rw [← mul_smul, hτ2, one_smul]
  have hda : d ≠ a := fun h ↦ hcb (MulAction.injective τ (h.trans hτb.symm))
  have hdb : d ≠ b := fun h ↦ hca (MulAction.injective τ h)
  exact ⟨a, b, c, d, hab, hca.symm, hcb.symm, hcd, rfl, rfl,
    mkQuad_mem_stabilizer hτ2 hab hca.symm hda.symm hcb.symm hdb.symm hcd rfl (.inr ⟨rfl, hτd⟩)⟩

private lemma four_hom_not_card_image_one
    {G α : Type*} [Group G] [Finite G] [MulAction G α] [FaithfulSMul G α]
    [Fintype α] [DecidableEq α] (hcard : 8 ≤ Fintype.card α)
    (h4h : MulAction.IsPretransitive G (Set.powersetCard α 4))
    (T : Set.powersetCard α 3)
    (hH1 : Nat.card (setwiseActionHom (G := G) T).range = 1) : False := by
  classical
  have h3h := isPretransitive_three_of_four_homogeneous (by omega) h4h
  have h2t := isMultiplyPretransitive_two_of_four_homogeneous (by omega) h4h
  have h1 : MulAction.IsPretransitive G α := MulAction.isPretransitive_of_is_two_pretransitive
  have htriv : ∀ (A : Set.powersetCard α 3) (g : MulAction.stabilizer G A) (y : α),
      y ∈ A.1 → (g : G) • y = y := fun A g y hy ↦ by
    obtain ⟨u, hu⟩ := h3h.exists_smul_eq A T
    have hconj := conj_mem_stabilizer g.2 hu
    have hsub : Subsingleton (setwiseActionHom (G := G) T).range :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    have h1eq : setwiseActionHom (G := G) T ⟨u * (g : G) * u⁻¹, hconj⟩ = 1 :=
      congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨_, ⟨_, rfl⟩⟩ 1)
    have hfix := congrArg Subtype.val (DFunLike.congr_fun h1eq ⟨u • y, smul_mem_of_eq hu hy⟩)
    change (u * (g : G) * u⁻¹) • (u • y) = u • y at hfix
    rw [mul_smul, mul_smul, inv_smul_smul] at hfix; exact MulAction.injective u hfix
  obtain ⟨τ, hτ⟩ := exists_involution_of_two_transitive (G := G) (α := α) (by omega) h2t
  obtain ⟨hτ2, a₀, ha₀⟩ := exists_smul_ne_of_orderOf_two (α := α) hτ
  have hfpf : ∀ z : α, τ • z ≠ z := fun z hz ↦ by
    set b := τ • a₀; have hτb : τ • b = a₀ := by rw [← mul_smul, hτ2, one_smul]
    let A := mkTriple ha₀.symm (fun h ↦ ha₀ (by dsimp only [b]; rw [h, hz]))
      (fun h ↦ ha₀ (by rw [← hτb, h, hz]))
    have hτA : τ ∈ MulAction.stabilizer G A := by
      rw [MulAction.mem_stabilizer_iff]; apply Subtype.ext; rw [Set.powersetCard.coe_smul]
      refine smul_finset_eq_self_of_involution hτ2 fun w hw ↦ ?_
      simp only [A, mkTriple, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl <;> simp [b, hτb, hz]
    exact ha₀ (htriv A ⟨τ, hτA⟩ a₀ (Finset.mem_insert_self a₀ _))
  obtain ⟨a, b, c, d, hab, hac, hbc, _, hτa, hτc, S, hSval, hτS⟩ :=
    exists_pair_disjoint_moved_of_fpf_involution (G := G) (by omega) hτ2 hfpf
  have hτb : τ • b = a := by rw [← hτa, ← mul_smul, hτ2, one_smul]
  have hτd : τ • d = c := by rw [← hτc, ← mul_smul, hτ2, one_smul]
  let A₀ := mkTriple hab hac hbc
  have hm_card : Fintype.card (SubMulAction.ofStabilizer G a) = Fintype.card α - 1 := by
    rw [← Nat.card_eq_fintype_card, SubMulAction.nat_card_ofStabilizer_eq,
      Nat.card_eq_fintype_card]
  have hlw := natCard_orbitRel_quotient_le (MulAction.stabilizer G a)
    (SubMulAction.ofStabilizer G a) (k := 2) (m := 3) (by decide) (by omega)
  let _ := instSetwiseMulAction (G := G) A₀; let _ := instSetwiseMulAction (G := G) S
  obtain ⟨e₂⟩ := stabilizer_orbit_equiv_setwise_orbit (G := G) (α := α) (k := 2) a A₀
  obtain ⟨e₃⟩ := stabilizer_orbit_equiv_setwise_orbit (G := G) (α := α) (k := 3) a S
  rw [Nat.card_congr e₂, Nat.card_congr e₃] at hlw
  have hcard2 :
      Nat.card (MulAction.orbitRel.Quotient (MulAction.stabilizer G A₀) A₀.1) = 3 := by
    have hinj : Function.Injective
        (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G A₀) A₀.1)) := by
      intro u v huv; obtain ⟨g, hg⟩ := Quotient.exact huv
      exact Subtype.ext ((congrArg Subtype.val hg).symm.trans (htriv A₀ g v.1 v.2))
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, Quotient.exists_rep⟩),
      Nat.card_eq_fintype_card, Fintype.card_coe, A₀.2]
  have hcard3 :
      Nat.card (MulAction.orbitRel.Quotient (MulAction.stabilizer G S) S.1) ≤ 2 := by
    let p : Bool → MulAction.orbitRel.Quotient (MulAction.stabilizer G S) S.1 := fun b' ↦
      if b' then ⟦⟨a, by rw [hSval]; simp⟩⟧ else ⟦⟨c, by rw [hSval]; simp⟩⟧
    refine (Nat.card_le_card_of_surjective p fun q ↦ ?_).trans (by simp)
    obtain ⟨⟨w, hw⟩, rfl⟩ := Quotient.exists_rep q
    rw [hSval] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [⟨true, rfl⟩, ⟨true, Quotient.sound ⟨⟨τ, hτS⟩, Subtype.ext hτb⟩⟩,
      ⟨false, rfl⟩, ⟨false, Quotient.sound ⟨⟨τ, hτS⟩, Subtype.ext hτd⟩⟩]
  omega

private lemma perm_three_cycle_trans {β : Type*} [Fintype β] (hcard : Fintype.card β = 3)
    {π : Equiv.Perm β} (hord : orderOf π = 3) (u v : β) :
    v = u ∨ v = π u ∨ v = π (π u) := by
  classical
  have hfpf : ∀ w : β, π w ≠ w := fun w hw ↦ by
    have h2 : π * π = 1 := by
      ext z; by_cases hzw : z = w
      · simp [hzw, hw]
      · have hzn : π z ≠ w := fun h ↦ hzw (π.injective (h.trans hw.symm))
        by_cases hzz : π z = z
        · simp [hzz]
        · have h3 : (Finset.univ : Finset β) = {w, z, π z} :=
            univ_eq_triple hcard (Ne.symm hzw) (Ne.symm hzn) (Ne.symm hzz)
          have hm : π (π z) ∈ ({w, z, π z} : Finset β) := h3 ▸ Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3
          exacts [(hzn (π.injective (h1.trans hw.symm))).elim, by simpa using h2,
            (hzz (π.injective h3)).elim]
    have hdvd : orderOf π ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using h2)
    rw [hord] at hdvd; omega
  have hne2 : π (π u) ≠ u := fun h ↦ by
    have hpow := pow_orderOf_eq_one π; rw [hord] at hpow
    have h3u : π (π (π u)) = u := by
      simpa [pow_succ, Equiv.Perm.mul_apply] using DFunLike.congr_fun hpow u
    rw [h] at h3u; exact hfpf u h3u
  have huniv : (Finset.univ : Finset β) = {u, π u, π (π u)} :=
    univ_eq_triple hcard (Ne.symm (hfpf u)) (Ne.symm hne2) fun h ↦ hfpf u (π.injective h.symm)
  simpa only [Finset.mem_insert, Finset.mem_singleton] using
    (huniv ▸ Finset.mem_univ v : v ∈ ({u, π u, π (π u)} : Finset β))

private lemma exists_regular_tournament_triple_split {H β : Type*} [Group H] [MulAction H β]
    [Fintype β] [DecidableEq β] (hcard : 7 ≤ Fintype.card β)
    (h2h : MulAction.IsPretransitive H (Set.powersetCard β 2))
    (hn2t : ¬ MulAction.IsMultiplyPretransitive H β 2) :
    ∃ P : Set.powersetCard β 3 → Prop,
      (∀ (g : H) A, P (g • A) ↔ P A) ∧ (∃ A, P A) ∧ (∃ B, ¬ P B) ∧
      ∀ [DecidablePred P],
        2 * (Finset.univ.filter fun A : Set.powersetCard β 3 ↦ P A).card ≠
          Fintype.card (Set.powersetCard β 3) := by
  classical
  have h1 : MulAction.IsPretransitive H β := isPretransitive_one_iff.mp
    (isPretransitive_of_add_le H β (k := 1) (m := 2) (by decide) (by omega))
  rw [MulAction.isMultiplyPretransitive_two_iff] at hn2t; push Not at hn2t
  obtain ⟨a₀, b₀, c₀, d₀, hab₀, hcd₀, hno⟩ := hn2t
  rw [isPretransitive_two_iff] at h2h
  obtain ⟨g₀, hg₀⟩ := h2h a₀ b₀ c₀ d₀ hab₀ hcd₀
  have hg₀_swap := hg₀.resolve_left fun h ↦ hno g₀ h.1 h.2
  have hno_swap : ∀ g : H, ¬ (g • a₀ = b₀ ∧ g • b₀ = a₀) := fun g ⟨h1', h2'⟩ ↦
    hno (g₀ * g) (by rw [mul_smul, h1', hg₀_swap.2]) (by rw [mul_smul, h2', hg₀_swap.1])
  let rel (x y : β) : Prop := ∃ g : H, g • a₀ = x ∧ g • b₀ = y
  have hirr : ∀ x, ¬ rel x x := fun x ⟨g, h1', h2'⟩ ↦
    hab₀ (MulAction.injective g (h1'.trans h2'.symm))
  have hasym : ∀ {x y}, rel x y → ¬ rel y x := fun ⟨g₁, h1a, h1b⟩ ⟨g₂, h2a, h2b⟩ ↦
    hno_swap (g₁⁻¹ * g₂) ⟨by rw [mul_smul, h2a, inv_smul_eq_iff, h1b],
      by rw [mul_smul, h2b, inv_smul_eq_iff, h1a]⟩
  have htot : ∀ {x y}, x ≠ y → rel x y ∨ rel y x := fun hxy ↦
    (h2h a₀ b₀ _ _ hab₀ hxy).elim fun g h ↦ h.elim (fun h ↦ .inl ⟨g, h⟩) (fun h ↦ .inr ⟨g, h⟩)
  have hsmul : ∀ (g : H) x y, rel (g • x) (g • y) ↔ rel x y := fun g x y ↦
    ⟨fun ⟨h, h1', h2'⟩ ↦ ⟨g⁻¹ * h, by rw [mul_smul, h1', inv_smul_smul],
        by rw [mul_smul, h2', inv_smul_smul]⟩,
      fun ⟨h, h1', h2'⟩ ↦ ⟨g * h, by rw [mul_smul, h1'], by rw [mul_smul, h2']⟩⟩
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card β)
  set d := (Finset.univ.filter fun y : β ↦ rel x₀ y).card
  have hdeg : ∀ x : β, (Finset.univ.filter fun y : β ↦ rel x y).card = d := fun x ↦ by
    obtain ⟨g, rfl⟩ := h1.exists_smul_eq x₀ x
    exact card_filter_eq_of_smul _ _ g fun y ↦ hsmul g x₀ y
  have h2d : 2 * d + 1 = Fintype.card β := by
    have hpair : ∀ x : β, (Finset.univ.filter fun y ↦ rel x y).card +
        (Finset.univ.filter fun y ↦ rel y x).card = Fintype.card β - 1 := fun x ↦ by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun y h1' h2' ↦
        hasym (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2)]
      have hu : (Finset.univ.filter fun y ↦ rel x y) ∪
          (Finset.univ.filter fun y ↦ rel y x) = Finset.univ.erase x := by
        ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        exact ⟨fun h ↦ h.elim (fun h e ↦ hirr _ (e ▸ h)) (fun h e ↦ hirr _ (e ▸ h)),
          fun hne ↦ htot hne.symm⟩
      rw [hu, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have hs1 : ∑ x : β, (Finset.univ.filter fun y ↦ rel x y).card =
        ∑ x : β, (Finset.univ.filter fun y ↦ rel y x).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hs2 : ∑ x : β, ((Finset.univ.filter fun y ↦ rel x y).card +
        (Finset.univ.filter fun y ↦ rel y x).card) = Fintype.card β * (Fintype.card β - 1) := by
      simp_rw [hpair, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← hs1] at hs2
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs2
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card β)
      (by linarith : Fintype.card β * (2 * d) = Fintype.card β * (Fintype.card β - 1))
    omega
  let P (A : Set.powersetCard β 3) : Prop := ∃ x ∈ A.1, ∀ y ∈ A.1, y ≠ x → rel x y
  have hP_smul : ∀ (g : H) A, P (g • A) ↔ P A := fun g A ↦ by
    have hdir : ∀ (g : H) A, P A → P (g • A) := fun g A ⟨a, ha, hrel⟩ ↦
      ⟨g • a, smul_mem_of_eq rfl ha, fun y hy hne ↦ by
        rw [Set.powersetCard.coe_smul, Finset.mem_smul_finset] at hy
        rcases hy with ⟨b, hb, rfl⟩
        exact (hsmul g a b).mpr (hrel b hb fun h ↦ hne (congrArg (g • ·) h))⟩
    exact ⟨fun h ↦ by simpa [inv_smul_smul] using hdir g⁻¹ (g • A) h, hdir g A⟩
  have hP_card : (Finset.univ.filter fun A : Set.powersetCard β 3 ↦ P A).card =
      Fintype.card β * d.choose 2 := by
    let dom := Finset.univ.sigma fun x : β ↦ (Finset.univ.filter fun y ↦ rel x y).powersetCard 2
    have hdc : dom.card = Fintype.card β * d.choose 2 := by
      rw [Finset.card_sigma]
      simp_rw [Finset.card_powersetCard, hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← hdc]; symm
    refine Finset.card_bij (fun p hp ↦ (⟨insert p.1 p.2, by
        rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem
          fun h ↦ hirr p.1 (Finset.mem_filter.mp (hp.2.1 h)).2, hp.2.2]⟩ : Set.powersetCard β 3))
      (fun p hp ↦ by
        rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
        simpa using ⟨p.1, Finset.mem_insert_self _ _, fun y hy hne ↦
          (Finset.mem_filter.mp (hp.2.1 ((Finset.mem_insert.mp hy).resolve_left hne))).2⟩)
      (fun ⟨x₁, s₁⟩ hp₁ ⟨x₂, s₂⟩ hp₂ heq ↦ by
        rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
        have hval : insert x₁ s₁ = insert x₂ s₂ := congrArg Subtype.val heq
        have h12 : x₁ = x₂ := by
          by_contra hne
          exact hasym (Finset.mem_filter.mp (hp₁.2.1 ((Finset.mem_insert.mp
              (hval.symm ▸ Finset.mem_insert_self _ _)).resolve_left (Ne.symm hne)))).2
            (Finset.mem_filter.mp (hp₂.2.1 ((Finset.mem_insert.mp
              (hval ▸ Finset.mem_insert_self _ _)).resolve_left hne))).2
        subst h12
        have hs : s₁ = s₂ := by
          simpa [Finset.erase_insert (fun h ↦ hirr x₁ (Finset.mem_filter.mp (hp₁.2.1 h)).2),
            Finset.erase_insert (fun h ↦ hirr x₁ (Finset.mem_filter.mp (hp₂.2.1 h)).2)] using
            congrArg (·.erase x₁) hval
        subst hs; rfl)
      (fun A hA ↦ by
        rcases (Finset.mem_filter.mp hA).2 with ⟨x, hx, hrel⟩
        refine ⟨⟨x, A.1.erase x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ x,
          Finset.mem_powersetCard.mpr ⟨fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y,
            hrel y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1⟩,
            by rw [Finset.card_erase_of_mem hx, A.2]⟩⟩, Subtype.ext (Finset.insert_erase hx)⟩)
  have hc3 : Fintype.card (Set.powersetCard β 3) = (Fintype.card β).choose 3 := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card]
  obtain ⟨d0, hd0⟩ : ∃ d0, d = d0 + 3 := ⟨d - 3, by omega⟩
  have hch2 : 2 * (d0 + 3).choose 2 = (d0 + 3) * (d0 + 2) := by
    have hs : d0 + 3 - 1 = d0 + 2 := by omega
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, hs]
  have hch3 : 6 * (2 * d0 + 7).choose 3 = (2 * d0 + 7) * (2 * d0 + 6) * (2 * d0 + 5) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (2 * d0 + 7) 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      show Nat.factorial 3 = 6 by decide, show 2 * d0 + 7 - 1 = 2 * d0 + 6 by omega,
      show 2 * d0 + 7 - 2 = 2 * d0 + 5 by omega] at h; nlinarith
  have hm_eq : Fintype.card β = 2 * d0 + 7 := by omega
  obtain ⟨A, hA⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter P).card by
    rw [hP_card, hd0]; exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))
  have hlt : (Finset.univ.filter P).card < Fintype.card (Set.powersetCard β 3) := by
    rw [hP_card, hc3, hd0, hm_eq]
    have : 6 * ((2 * d0 + 7) * (d0 + 3).choose 2) < 6 * (2 * d0 + 7).choose 3 := by
      rw [hch3]; nlinarith
    omega
  have ⟨B, hB⟩ : ∃ B : Set.powersetCard β 3, ¬ P B := by
    by_contra hall; push Not at hall
    rw [Finset.filter_eq_self.mpr fun B _ ↦ hall B, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
  have hne : 2 * (Finset.univ.filter P).card ≠ Fintype.card (Set.powersetCard β 3) := by
    rw [hP_card, hc3, hd0, hm_eq]; intro heq
    have h6eq := congrArg (6 * ·) heq; rw [hch3] at h6eq; nlinarith
  exact ⟨P, hP_smul, ⟨A, (Finset.mem_filter.mp hA).2⟩, ⟨B, hB⟩, by intro _; convert hne⟩

private lemma four_hom_not_card_image_three
    {G α : Type*} [Group G] [Finite G] [MulAction G α] [FaithfulSMul G α]
    [Fintype α] [DecidableEq α] (hcard : 8 ≤ Fintype.card α)
    (h4h : MulAction.IsPretransitive G (Set.powersetCard α 4))
    (T : Set.powersetCard α 3)
    (hH3 : Nat.card (setwiseActionHom (G := G) T).range = 3) : False := by
  classical
  have h3h := isPretransitive_three_of_four_homogeneous (by omega) h4h
  have h2t := isMultiplyPretransitive_two_of_four_homogeneous (by omega) h4h
  have h1 : MulAction.IsPretransitive G α := MulAction.isPretransitive_of_is_two_pretransitive
  obtain ⟨x, _⟩ := Finset.card_pos.mp (by rw [T.2]; omega : 0 < T.1.card)
  let _ := instSetwiseMulAction (G := G) T
  have hT_trans : MulAction.IsPretransitive (MulAction.stabilizer G T) T.1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨⟨π, ⟨g, hg⟩⟩, hσ⟩ :=
      exists_prime_orderOf_dvd_card' (G := (setwiseActionHom (G := G) T).range) 3 (by rw [hH3])
    have hπ_ord : orderOf π = 3 :=
      (Subgroup.orderOf_coe (⟨π, ⟨g, hg⟩⟩ : (setwiseActionHom (G := G) T).range)).trans hσ
    refine ⟨fun u v ↦ ?_⟩
    rcases perm_three_cycle_trans (by rw [Fintype.card_coe, T.2]) hπ_ord u v with rfl | rfl | rfl
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨g, Subtype.ext (by change (g : G) • (u : α) = (π u : α); rw [← setwiseActionHom_apply,
        hg])⟩
    · exact ⟨g * g, Subtype.ext (by
        change ((g * g : MulAction.stabilizer G T) : G) • (u : α) = (π (π u) : α)
        rw [← setwiseActionHom_apply, map_mul, hg]; rfl)⟩
  obtain ⟨e₂⟩ := stabilizer_orbit_equiv_setwise_orbit (G := G) (α := α) (k := 2) x T
  have hGx_2h : MulAction.IsPretransitive (MulAction.stabilizer G x)
      (Set.powersetCard (SubMulAction.ofStabilizer G x) 2) := by
    rw [MulAction.pretransitive_iff_subsingleton_quotient]
    have := (MulAction.pretransitive_iff_subsingleton_quotient
      (MulAction.stabilizer G T) T.1).mp hT_trans
    exact e₂.subsingleton
  have hGx_n2t : ¬ MulAction.IsMultiplyPretransitive (MulAction.stabilizer G x)
      (SubMulAction.ofStabilizer G x) 2 := fun h2t_x ↦ by
    have h3t := SubMulAction.ofStabilizer.isMultiplyPretransitive.mpr h2t_x
    obtain ⟨a, b, c, hab, hac, hbc, hTval⟩ := Finset.card_eq_three.mp T.2
    obtain ⟨g, hga, hgb, hgc⟩ := MulAction.isMultiplyPretransitive_three_iff.mp h3t
      a b c b a c hab hac hbc hab.symm hbc hac
    have hgT : g ∈ MulAction.stabilizer G T := by
      rw [MulAction.mem_stabilizer_iff]; apply Subtype.ext; rw [Set.powersetCard.coe_smul, hTval]
      ext w; simp only [Finset.mem_smul_finset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨v, rfl | rfl | rfl, rfl⟩
                exacts [.inr (.inl hga), .inl hgb, .inr (.inr hgc)],
        by rintro (rfl | rfl | rfl)
           exacts [⟨b, .inr (.inl rfl), hgb⟩, ⟨a, .inl rfl, hga⟩, ⟨w, .inr (.inr rfl), hgc⟩]⟩
    let a' : T.1 := ⟨a, by rw [hTval]; simp⟩; let b' : T.1 := ⟨b, by rw [hTval]; simp⟩
    have hsw : setwiseActionHom (G := G) T ⟨g, hgT⟩ = Equiv.swap a' b' := by
      ext ⟨w, hw⟩; change g • w = (Equiv.swap a' b' ⟨w, hw⟩ : α)
      rcases (by simpa [hTval] using hw : w = a ∨ w = b ∨ w = c) with rfl | rfl | rfl
      · simp [a', b', hga]
      · simp [a', b', hgb]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hac (congrArg Subtype.val h).symm)
          (fun h ↦ hbc (congrArg Subtype.val h).symm)]; exact hgc
    let π : (setwiseActionHom (G := G) T).range := ⟨setwiseActionHom (G := G) T ⟨g, hgT⟩, ⟨_, rfl⟩⟩
    have hord2 : orderOf π = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [← Subgroup.orderOf_coe, show (π : Equiv.Perm T.1) = Equiv.swap a' b' from hsw]
      exact orderOf_eq_prime (by rw [sq, Equiv.swap_mul_self]) fun h ↦ hab (congrArg Subtype.val
        ((DFunLike.congr_fun h a').symm.trans (Equiv.swap_apply_left a' b')))
    have : 2 ∣ 3 := hH3 ▸ hord2 ▸ orderOf_dvd_natCard π
    omega
  have : FaithfulSMul (MulAction.stabilizer G x) (SubMulAction.ofStabilizer G x) :=
    ⟨fun {g₁ g₂} h ↦ Subtype.ext (eq_of_smul_eq_smul (α := α) fun y ↦
      if hyx : y = x then hyx ▸ g₁.2.trans g₂.2.symm else congrArg Subtype.val (h ⟨y, hyx⟩))⟩
  have hGx_odd := odd_natCard_of_two_homogeneous_not_two_transitive hGx_2h hGx_n2t
  have hm_card : Fintype.card (SubMulAction.ofStabilizer G x) = Fintype.card α - 1 := by
    rw [← Nat.card_eq_fintype_card, SubMulAction.nat_card_ofStabilizer_eq,
      Nat.card_eq_fintype_card]
  obtain ⟨P, hP_smul, ⟨A, hA⟩, ⟨B, hB⟩, hP_ne⟩ :=
    exists_regular_tournament_triple_split (by omega) hGx_2h hGx_n2t
  obtain ⟨τ, hτ⟩ := exists_involution_of_two_transitive (G := G) (α := α) (by omega) h2t
  have hτ2 : τ * τ = 1 := by have h := pow_orderOf_eq_one τ; rwa [hτ, sq] at h
  have hfpf_τ : ∀ z : α, τ • z ≠ z := fun z hz ↦ by
    obtain ⟨u, hu⟩ := h1.exists_smul_eq z x
    have hord : orderOf (⟨u * τ * u⁻¹, conj_mem_stabilizer hz hu⟩ : MulAction.stabilizer G x) =
        2 := by
      rw [← Subgroup.orderOf_coe]
      change orderOf (u * τ * u⁻¹) = 2
      rw [← MulAut.conj_apply u τ, MulEquiv.orderOf_eq, hτ]
    have h2dvd : 2 ∣ Nat.card (MulAction.stabilizer G x) := hord ▸ orderOf_dvd_natCard _
    rcases hGx_odd with ⟨k, hk⟩; omega
  obtain ⟨a, b, c, d', hab, _, _, hcd, hτa, hτc, S, hSval, hτS⟩ :=
    exists_pair_disjoint_moved_of_fpf_involution (G := G) (by omega) hτ2 hfpf_τ
  let _ := instSetwiseMulAction (G := G) S
  let a' : S.1 := ⟨a, by rw [hSval]; simp⟩; let b' : S.1 := ⟨b, by rw [hSval]; simp⟩
  let c' : S.1 := ⟨c, by rw [hSval]; simp⟩; let d'' : S.1 := ⟨d', by rw [hSval]; simp⟩
  have hτa' : (⟨τ, hτS⟩ : MulAction.stabilizer G S) • a' = b' := Subtype.ext hτa
  have hτc' : (⟨τ, hτS⟩ : MulAction.stabilizer G S) • c' = d'' := Subtype.ext hτc
  have hSuniv : ∀ w : S.1, w = a' ∨ w = b' ∨ w = c' ∨ w = d'' := by
    rintro ⟨w, hw⟩; rw [hSval] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]
  obtain ⟨e₃⟩ := stabilizer_orbit_equiv_setwise_orbit (G := G) (α := α) (k := 3) x S
  let mkS : S.1 → MulAction.orbitRel.Quotient (MulAction.stabilizer G S) S.1 :=
    Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G S) S.1)
  have hq_ab : mkS b' = mkS a' := Quotient.sound ⟨⟨τ, hτS⟩, hτa'⟩
  have hq_cd : mkS d'' = mkS c' := Quotient.sound ⟨⟨τ, hτS⟩, hτc'⟩
  by_cases hsame : MulAction.orbitRel (MulAction.stabilizer G S) S.1 a' c'
  · have hS_trans : MulAction.IsPretransitive (MulAction.stabilizer G S) S.1 := by
      rw [MulAction.pretransitive_iff_subsingleton_quotient]; refine ⟨fun q₁ q₂ ↦ ?_⟩
      obtain ⟨w₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨w₂, rfl⟩ := Quotient.exists_rep q₂
      have hto : ∀ w : S.1, mkS w = mkS a' := fun w ↦ by
        rcases hSuniv w with rfl | rfl | rfl | rfl
        exacts [rfl, hq_ab, (Quotient.sound hsame).symm, hq_cd.trans (Quotient.sound hsame).symm]
      exact (hto w₁).trans (hto w₂).symm
    have hGx_3h : MulAction.IsPretransitive (MulAction.stabilizer G x)
        (Set.powersetCard (SubMulAction.ofStabilizer G x) 3) := by
      rw [MulAction.pretransitive_iff_subsingleton_quotient]
      have := (MulAction.pretransitive_iff_subsingleton_quotient
        (MulAction.stabilizer G S) S.1).mp hS_trans
      exact e₃.subsingleton
    exact hGx_n2t (isMultiplyPretransitive_two_of_three_homogeneous (by omega) hGx_3h)
  · have horb_pair : ∀ (u v r1 r2 : S.1), u ≠ v →
        (⟨τ, hτS⟩ : MulAction.stabilizer G S) • u = v →
        (⟨τ, hτS⟩ : MulAction.stabilizer G S) • r1 = r2 →
        (∀ w : S.1, w = u ∨ w = v ∨ w = r1 ∨ w = r2) →
        ¬ MulAction.orbitRel (MulAction.stabilizer G S) S.1 r1 u →
        Nat.card (MulAction.orbit (MulAction.stabilizer G S) u) = 2 := by
      intro u v r1 r2 huv hτu hτr1 hall hno
      have horb : MulAction.orbit (MulAction.stabilizer G S) u = {u, v} := by
        ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hw ↦ ?_, fun h ↦ h.elim
          (fun e ↦ e ▸ MulAction.mem_orbit_self (M := ↥(MulAction.stabilizer G S)) u)
          (fun e ↦ e ▸ ⟨⟨τ, hτS⟩, hτu⟩)⟩
        rcases hall w with rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
        · exact (hno hw).elim
        · rcases hw with ⟨g, hg⟩; have hg' : g • u = w := hg
          exact (hno ⟨⟨τ, hτS⟩⁻¹ * g, by
            change (⟨τ, hτS⟩⁻¹ * g) • u = r1; rw [mul_smul, hg', inv_smul_eq_iff, hτr1]⟩).elim
      rw [horb, Nat.card_coe_set_eq, Set.ncard_pair huv]
    have hall2 : ∀ w : S.1, Nat.card (MulAction.orbit (MulAction.stabilizer G S) w) = 2 := by
      have hoa := horb_pair a' b' c' d'' (fun h ↦ hab (congrArg Subtype.val h)) hτa' hτc' hSuniv
        (fun h ↦ hsame ((MulAction.orbitRel _ _).symm h))
      have hoc := horb_pair c' d'' a' b' (fun h ↦ hcd (congrArg Subtype.val h)) hτc' hτa'
        (fun w ↦ by rcases hSuniv w with rfl | rfl | rfl | rfl <;> tauto) hsame
      intro w; rcases hSuniv w with rfl | rfl | rfl | rfl
      exacts [hoa, by rwa [← hτa', MulAction.orbit_smul], hoc,
        by rwa [← hτc', MulAction.orbit_smul]]
    let P3 := Set.powersetCard (SubMulAction.ofStabilizer G x) 3
    let Gx := MulAction.stabilizer G x
    have heq_orb : Nat.card (MulAction.orbit Gx A) = Nat.card (MulAction.orbit Gx B) := by
      obtain ⟨g₁, hg₁⟩ := h4h.exists_smul_eq (insertBase x A) S
      obtain ⟨g₂, hg₂⟩ := h4h.exists_smul_eq (insertBase x B) S
      exact stabilizer_orbit_size_eq_of_setwise_eq x S A B g₁ g₂ hg₁ hg₂
        fun _ _ ↦ (hall2 _).trans (hall2 _).symm
    have hq_card : Fintype.card (MulAction.orbitRel.Quotient Gx P3) = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr e₃]
      let p : Bool → MulAction.orbitRel.Quotient (MulAction.stabilizer G S) S.1 :=
        fun b0 ↦ if b0 then mkS a' else mkS c'
      have hbij : Function.Bijective p := ⟨fun b1 b2 h ↦ by
        cases b1 <;> cases b2 <;> simp only [p, ↓reduceIte, Bool.false_eq_true] at h
        exacts [rfl, (hsame (Quotient.exact h.symm)).elim, (hsame (Quotient.exact h)).elim, rfl],
        fun q ↦ by
          obtain ⟨w, rfl⟩ := Quotient.exists_rep q; rcases hSuniv w with rfl | rfl | rfl | rfl
          exacts [⟨true, rfl⟩, ⟨true, hq_ab.symm⟩, ⟨false, rfl⟩, ⟨false, hq_cd.symm⟩]⟩
      rw [← Nat.card_congr (Equiv.ofBijective p hbij)]; simp
    have hAB_ne : (⟦A⟧ : MulAction.orbitRel.Quotient Gx P3) ≠ ⟦B⟧ := fun hq ↦ by
      obtain ⟨g, hg⟩ := Quotient.exact hq; have hg' : g • B = A := hg
      exact hB ((hP_smul g B).mp (hg'.symm ▸ hA))
    have hpart : ∀ C : P3, C ∈ MulAction.orbit Gx A ∨ C ∈ MulAction.orbit Gx B := fun C ↦ by
      have huniv : (Finset.univ : Finset (MulAction.orbitRel.Quotient Gx P3)) = {⟦A⟧, ⟦B⟧} :=
        univ_eq_pair hq_card hAB_ne
      have hCq : (⟦C⟧ : MulAction.orbitRel.Quotient Gx P3) ∈ ({⟦A⟧, ⟦B⟧} : Finset _) :=
        huniv ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hCq
      exact hCq.elim (fun h ↦ .inl (Quotient.exact h)) (fun h ↦ .inr (Quotient.exact h))
    have hflt (Q : P3 → Prop) (X Y : P3) (hX : Q X) (hY : ¬ Q Y)
        (hQ : ∀ (g : Gx) (C : P3), Q (g • C) ↔ Q C)
        (hXY : ∀ C, C ∈ MulAction.orbit Gx X ∨ C ∈ MulAction.orbit Gx Y) :
        (Finset.univ.filter Q).card = Nat.card (MulAction.orbit Gx X) := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
      refine ⟨fun hC ↦ (hXY C).resolve_right fun ⟨g, hg⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
      · have hg' : g • Y = C := hg; exact hY ((hQ g Y).mp (hg'.symm ▸ hC))
      · have hg' : g • X = C := hg; exact hg' ▸ (hQ g X).mpr hX
    have hfP := hflt P A B hA hB hP_smul hpart
    have hfnP := hflt (fun C ↦ ¬ P C) B A hB (not_not.mpr hA) (fun g C ↦ not_congr (hP_smul g C))
      (fun C ↦ (hpart C).symm)
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P3)) P
    have hfnP' :
        (Finset.univ.filter fun a : P3 ↦ ¬ P a).card = Nat.card (MulAction.orbit Gx B) := by
      convert hfnP
    rw [Finset.card_univ, hfP, hfnP', ← heq_orb, ← two_mul] at hsum
    exact hP_ne (by rw [hfP]; convert hsum)

private lemma exists_unique_fixed_of_card_two {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) {H : Subgroup (Equiv.Perm α)} (hH : Nat.card H = 2) :
    ∃! x : α, ∀ π : H, (π : Equiv.Perm α) x = x := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨σ, hσH⟩, hσ⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [hH])
  have hσ_ord : orderOf σ = 2 := (Subgroup.orderOf_coe ⟨σ, hσH⟩).trans hσ
  have hσ_ne : σ ≠ 1 := fun h1 ↦ by simp [h1] at hσ_ord
  have hσ2 : σ * σ = 1 := by have h := pow_orderOf_eq_one σ; rwa [hσ_ord, sq] at h
  have ⟨a, ha⟩ : ∃ a : α, σ a ≠ a := by
    by_contra hall; push Not at hall; exact hσ_ne (Equiv.ext hall)
  set b := σ a
  have hσb : σ b = a := by simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun hσ2 a
  obtain ⟨c, hca, hcb⟩ := exists_notMem_pair (by omega) a b
  have huniv : (Finset.univ : Finset α) = {a, b, c} :=
    univ_eq_triple hcard ha.symm hca.symm hcb.symm
  have hσc : σ c = c := by
    rcases (by simpa [huniv] using Finset.mem_univ (σ c) : σ c = a ∨ σ c = b ∨ σ c = c) with
      h1 | h2 | h3
    exacts [(hcb (σ.injective (h1.trans hσb.symm))).elim, (hca (σ.injective h2)).elim, h3]
  have hH_elems : ∀ π : H, π = 1 ∨ π = ⟨σ, hσH⟩ := fun π ↦ by
    have hHu : (Finset.univ : Finset H) = {1, ⟨σ, hσH⟩} :=
      univ_eq_pair (by rw [← Nat.card_eq_fintype_card, hH])
        (fun h ↦ hσ_ne (congrArg Subtype.val h).symm)
    have hm : π ∈ ({1, ⟨σ, hσH⟩} : Finset H) := hHu ▸ Finset.mem_univ π
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  refine ⟨c, fun π ↦ (hH_elems π).elim (by rintro rfl; rfl) (by rintro rfl; exact hσc),
    fun y hy ↦ ?_⟩
  rcases (by simpa [huniv] using Finset.mem_univ y : y = a ∨ y = b ∨ y = c) with rfl | rfl | rfl
  exacts [(ha (hy ⟨σ, hσH⟩)).elim, (ha (hσb.symm.trans (hy ⟨σ, hσH⟩)).symm).elim, rfl]

private lemma regular_graph_has_cherry {V : Type*} [Fintype V] (R : V → V → Prop)
    [DecidableRel R] (hirr : ∀ u, ¬ R u u) (hsym : ∀ {u v}, R u v → R v u) {d : ℕ}
    (hdeg : ∀ u, (Finset.univ.filter fun v ↦ R u v).card = d)
    (hndvd : ¬ (d + 1) ∣ Fintype.card V) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ R a b ∧ R b c ∧ ¬ R a c := by
  classical
  by_contra hno; push Not at hno
  have htr : ∀ u v w, R u v → R v w → u = w ∨ R u w := fun u v w huv hvw ↦
    if huw : u = w then .inl huw
    else .inr (hno u v w (fun h ↦ hirr u (h ▸ huv)) huw (fun h ↦ hirr v (h ▸ hvw)) huv hvw)
  let cl (u : V) : Finset V := insert u (Finset.univ.filter fun v ↦ R u v)
  have hcl_eq : ∀ u v, v ∈ cl u → cl v = cl u := fun u v hv ↦ by
    simp only [cl, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with rfl | huv
    · rfl
    · ext w; simp only [cl, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hw ↦ hw.elim (fun e ↦ .inr (e ▸ huv))
          (fun hvw ↦ (htr u v w huv hvw).elim (fun e ↦ .inl e.symm) .inr),
        fun hw ↦ hw.elim (fun e ↦ .inr (e ▸ hsym huv))
          (fun huw ↦ (htr v u w (hsym huv) huw).elim (fun e ↦ .inl e.symm) .inr)⟩
  let parts : Finset (Finset V) := Finset.univ.image cl
  have hc := Finset.card_biUnion (s := parts) (t := id) fun p₁ hp₁ p₂ hp₂ hne ↦ by
    rcases Finset.mem_image.mp hp₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨u₂, _, rfl⟩
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hne ((hcl_eq u₁ w hw₁).symm.trans (hcl_eq u₂ w hw₂))
  have hbiu : parts.biUnion id = Finset.univ := by
    ext w; simp only [parts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      id_eq, iff_true]
    exact ⟨cl w, ⟨w, rfl⟩, Finset.mem_insert_self w _⟩
  have hconst : ∀ p ∈ parts, (id p).card = d + 1 := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨u, _, rfl⟩
    rw [id_eq, Finset.card_insert_of_notMem (by simp [hirr u]), hdeg u]
  rw [hbiu, Finset.card_univ, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    mul_comm] at hc
  exact hndvd ⟨parts.card, hc⟩

private def selectorAdj {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    (f : Set.powersetCard α 3 → α) (x : α) (u v : SubMulAction.ofStabilizer G x) : Prop :=
  ∃ huv : u ≠ v, f (insertBase x (mkPair huv)) = x

private lemma selectorAdj_symm {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    {f : Set.powersetCard α 3 → α} {x : α} {u v : SubMulAction.ofStabilizer G x} :
    selectorAdj f x u v → selectorAdj f x v u := fun ⟨huv, hf⟩ ↦
  ⟨huv.symm, by
    convert hf using 2; apply Subtype.ext; simp [insertBase, mkPair, Finset.pair_comm]⟩

private lemma selectorAdj_smul {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    (f : Set.powersetCard α 3 → α) (hf_smul : ∀ (g : G) A, f (g • A) = g • f A)
    (x : α) (g : MulAction.stabilizer G x) (u v : SubMulAction.ofStabilizer G x) :
    selectorAdj f x (g • u) (g • v) ↔ selectorAdj f x u v := by
  have hdir : ∀ (g : MulAction.stabilizer G x) (u v : SubMulAction.ofStabilizer G x),
      selectorAdj f x u v → selectorAdj f x (g • u) (g • v) := fun g u v ⟨hne, hf⟩ ↦ by
    refine ⟨(MulAction.injective g).ne hne, ?_⟩
    have hpair : mkPair ((MulAction.injective g).ne hne) = g • mkPair hne := by
      apply Subtype.ext; rw [Set.powersetCard.coe_smul]
      simp [mkPair, Finset.smul_finset_insert, Finset.smul_finset_singleton]
    rw [hpair, insertBase_smul, hf_smul, hf, g.2]
  exact ⟨fun h ↦ by simpa [inv_smul_smul] using hdir g⁻¹ _ _ h, hdir g u v⟩

private lemma selector_graph_degree {G α : Type*} [Group G] [MulAction G α] [Fintype α]
    [DecidableEq α] (hcard : 8 ≤ Fintype.card α)
    (h2t : MulAction.IsMultiplyPretransitive G α 2) (f : Set.powersetCard α 3 → α)
    (hf_mem : ∀ A, f A ∈ A.1) (hf_smul : ∀ (g : G) A, f (g • A) = g • f A) (x : α) :
    ∃ r : ℕ, 3 * r + 1 = Nat.card (SubMulAction.ofStabilizer G x) ∧ 2 ≤ r ∧
      ∀ u : SubMulAction.ofStabilizer G x,
        Nat.card {v : SubMulAction.ofStabilizer G x // selectorAdj f x u v} = r := by
  classical
  let Ω := SubMulAction.ofStabilizer G x
  have hm_card : Fintype.card Ω = Fintype.card α - 1 := by
    rw [← Nat.card_eq_fintype_card, SubMulAction.nat_card_ofStabilizer_eq,
      Nat.card_eq_fintype_card]
  have h1 : MulAction.IsPretransitive G α := MulAction.isPretransitive_of_is_two_pretransitive
  have hGx_trans : MulAction.IsPretransitive (MulAction.stabilizer G x) Ω :=
    MulAction.is_one_pretransitive_iff.mp (SubMulAction.ofStabilizer.isMultiplyPretransitive.mp h2t)
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Ω)
  set r := (Finset.univ.filter fun v : Ω ↦ selectorAdj f x u₀ v).card
  have hdeg : ∀ u : Ω, (Finset.univ.filter fun v : Ω ↦ selectorAdj f x u v).card = r := fun u ↦ by
    obtain ⟨g, rfl⟩ := hGx_trans.exists_smul_eq u₀ u
    exact card_filter_eq_of_smul _ _ g fun v ↦ selectorAdj_smul f hf_smul x g u₀ v
  let E : Finset (Set.powersetCard Ω 2) := Finset.univ.filter fun B ↦ f (insertBase x B) = x
  have hE_eq : E.card = (Finset.univ.filter fun A : Set.powersetCard α 3 ↦ f A = x).card := by
    refine Finset.card_bij (fun B _ ↦ insertBase x B)
      (fun B hB ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).right⟩)
      (fun _ _ _ _ h ↦ insertBase_injective x h) fun A hA ↦ ?_
    have hfx : f A = x := (Finset.mem_filter.mp hA).right
    obtain ⟨B, hB⟩ := exists_insertBase_eq (G := G) x A.val A.property (hfx ▸ hf_mem A)
    have hBA : insertBase x B = A := Subtype.ext hB
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBA.symm ▸ hfx⟩, hBA⟩
  have hfib (y : α) : (Finset.univ.filter fun A : Set.powersetCard α 3 ↦ f A = y).card =
      E.card := by
    rw [hE_eq]; obtain ⟨g, rfl⟩ := h1.exists_smul_eq x y
    exact card_filter_eq_of_smul _ _ g fun A ↦ by rw [hf_smul, (MulAction.injective g).eq_iff]
  have hnE : Fintype.card α * E.card = (Fintype.card α).choose 3 := by
    have hpart := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Set.powersetCard α 3)) (Finset.univ : Finset α) f
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, hfib, Finset.sum_const,
      smul_eq_mul, ← Nat.card_eq_fintype_card, Set.powersetCard.card] at hpart
    simpa [Nat.card_eq_fintype_card] using hpart
  have h2E : 2 * E.card = Fintype.card Ω * r := by
    let P : Finset (Ω × Set.powersetCard Ω 2) := (Finset.univ ×ˢ E).filter fun p ↦ p.fst ∈ p.snd.val
    have hL : P.card = 2 * E.card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      have hB (B : Set.powersetCard Ω 2) : (∑ u : Ω, if u ∈ B.val then 1 else 0) = 2 := by
        rw [← Finset.card_filter]; convert Set.powersetCard.mem_iff.mp B.property; ext u; simp
      simp_rw [hB, Finset.sum_const, smul_eq_mul, mul_comm]
    have hR : P.card = Fintype.card Ω * r := by
      rw [Finset.card_filter, Finset.sum_product]
      have hu (u : Ω) : (∑ B ∈ E, if u ∈ B.val then 1 else 0) = r := by
        rw [← Finset.card_filter, ← hdeg u]; symm
        refine Finset.card_bij (fun v hv ↦ mkPair (Finset.mem_filter.mp hv).right.choose)
          (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).right.choose_spec⟩,
            Finset.mem_insert_self u _⟩)
          (fun v₁ hv₁ v₂ _ heq ↦ by
            have h1 := (Finset.mem_filter.mp hv₁).right.choose
            rcases (finset_pair_eq_pair_iff h1).mp (congrArg Subtype.val heq) with
              ⟨_, rfl⟩ | ⟨_, h'⟩
            · rfl
            · exact (h1 h'.symm).elim)
          fun B hB ↦ ?_
        obtain ⟨hBE, huB⟩ := Finset.mem_filter.mp hB
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem huB, B.property])
        have hv_er : v ∈ B.val.erase u := hv ▸ Finset.mem_singleton_self v
        have huv : u ≠ v := (Finset.mem_erase.mp hv_er).left.symm
        have hBeq : mkPair huv = B := Subtype.ext (by rw [← Finset.insert_erase huB, hv]; rfl)
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv,
          hBeq.symm ▸ (Finset.mem_filter.mp hBE).right⟩, hBeq⟩
      simp_rw [hu, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact hL.symm.trans hR
  have hch3 : 6 * (Fintype.card α).choose 3 =
      Fintype.card α * Fintype.card Ω * (Fintype.card Ω - 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card α) 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      show Nat.factorial 3 = 6 by decide, show Fintype.card α - 1 = Fintype.card Ω by omega,
      show Fintype.card α - 2 = Fintype.card Ω - 1 by omega] at h; nlinarith
  have hmul : Fintype.card α * Fintype.card Ω * (3 * r) =
      Fintype.card α * Fintype.card Ω * (Fintype.card Ω - 1) := by
    calc Fintype.card α * Fintype.card Ω * (3 * r)
        = 3 * Fintype.card α * (Fintype.card Ω * r) := by ring
      _ = 3 * Fintype.card α * (2 * E.card) := by rw [← h2E]
      _ = 6 * (Fintype.card α * E.card) := by ring
      _ = 6 * (Fintype.card α).choose 3 := by rw [hnE]
      _ = Fintype.card α * Fintype.card Ω * (Fintype.card Ω - 1) := hch3
  have h3r : 3 * r = Fintype.card Ω - 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) hmul
  have hcard_eq : Nat.card (SubMulAction.ofStabilizer G x) = Fintype.card Ω :=
    Nat.card_eq_fintype_card
  refine ⟨r, by omega, by omega, fun u ↦ ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact hdeg u

private noncomputable def selectorDeg4 {α : Type*} [DecidableEq α]
    (f : Set.powersetCard α 3 → α) (S : Set.powersetCard α 4) (s : α) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : S.1 ↦
    f ⟨S.1.erase t.1, by rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem t.2, S.2]⟩ = s).card

private lemma selectorDeg4_sum {α : Type*} [DecidableEq α] (f : Set.powersetCard α 3 → α)
    (hf_mem : ∀ A, f A ∈ A.val) (S : Set.powersetCard α 4) :
    ∑ s ∈ S.val, selectorDeg4 f S s = 4 := by
  classical
  let phi (t : S.val) : α :=
    f ⟨S.val.erase t.val, by rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem t.property,
      S.property]⟩
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset S.val) S.val phi
  have hfilt : (Finset.univ.filter fun t : S.val ↦ phi t ∈ S.val) = Finset.univ :=
    Finset.filter_eq_self.mpr fun t _ ↦ (Finset.mem_erase.mp (hf_mem _)).right
  simpa [selectorDeg4, phi, hfilt, S.property] using h

private lemma selectorDeg4_smul {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    (f : Set.powersetCard α 3 → α) (hf_smul : ∀ (g : G) A, f (g • A) = g • f A)
    (g : G) (S : Set.powersetCard α 4) (s : α) :
    selectorDeg4 f (g • S) (g • s) = selectorDeg4 f S s := by
  classical
  unfold selectorDeg4
  have hm1 (t : (g • S).1) : g⁻¹ • t.1 ∈ S.1 := smul_mem_of_eq (inv_smul_smul g S) t.2
  have hm2 (t : S.1) : g • t.1 ∈ (g • S).1 := smul_mem_of_eq rfl t.2
  have her (t : S.1) : (⟨(g • S).1.erase (g • t.1), by
      rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem (hm2 t), (g • S).2]⟩ :
        Set.powersetCard α 3) =
      g • ⟨S.1.erase t.1, by rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem t.2, S.2]⟩ :=
    Subtype.ext (by
      let A : Set.powersetCard α 3 :=
        ⟨S.1.erase t.1, by rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem t.2, S.2]⟩
      change (g • S).1.erase (g • t.1) = (g • A).1
      rw [Set.powersetCard.coe_smul, Set.powersetCard.coe_smul]
      ext z; simp only [A, Finset.mem_erase, Finset.mem_smul_finset]
      exact ⟨fun ⟨hne, a, ha, haz⟩ ↦ ⟨a, ⟨fun e ↦ hne (haz ▸ e ▸ rfl), ha⟩, haz⟩,
        fun ⟨a, ⟨hne, ha⟩, haz⟩ ↦ ⟨fun e ↦ hne (MulAction.injective g (haz.trans e)), a, ha, haz⟩⟩)
  refine Finset.card_bij (fun t _ ↦ ⟨g⁻¹ • t.1, hm1 t⟩) (fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hhe := her ⟨g⁻¹ • t.1, hm1 t⟩; simp only [smul_inv_smul] at hhe
      rw [hhe, hf_smul] at ht; exact MulAction.injective g ht)
    (fun _ _ _ _ h ↦ Subtype.ext (MulAction.injective g⁻¹ (congrArg Subtype.val h)))
    fun t ht ↦ ⟨⟨g • t.1, hm2 t⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; rw [her t, hf_smul, ht],
      Subtype.ext (inv_smul_smul g t.1)⟩

private lemma selectorDeg4_insertBase {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    (f : Set.powersetCard α 3 → α) (hf_mem : ∀ A, f A ∈ A.1) (x : α)
    (a b c : SubMulAction.ofStabilizer G x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    [Decidable (selectorAdj f x b c)] [Decidable (selectorAdj f x a c)]
    [Decidable (selectorAdj f x a b)] :
    selectorDeg4 f (insertBase x (mkTriple hab hac hbc)) x =
      (if selectorAdj f x b c then 1 else 0) + (if selectorAdj f x a c then 1 else 0) +
      (if selectorAdj f x a b then 1 else 0) := by
  classical
  unfold selectorDeg4
  let B := mkTriple hab hac hbc; let S : Set.powersetCard α 4 := insertBase x B
  let sx : S.1 := ⟨x, Finset.mem_insert_self x _⟩
  let sa : S.1 := ⟨a.1, by simp [S, insertBase, B, mkTriple]⟩
  let sb : S.1 := ⟨b.1, by simp [S, insertBase, B, mkTriple]⟩
  let sc : S.1 := ⟨c.1, by simp [S, insertBase, B, mkTriple]⟩
  have hne : sx ≠ sa ∧ sx ≠ sb ∧ sx ≠ sc ∧ sa ≠ sb ∧ sa ≠ sc ∧ sb ≠ sc :=
    ⟨fun h ↦ a.2 (congrArg (Subtype.val : S.1 → α) h).symm,
     fun h ↦ b.2 (congrArg (Subtype.val : S.1 → α) h).symm,
     fun h ↦ c.2 (congrArg (Subtype.val : S.1 → α) h).symm,
     fun h ↦ hab (Subtype.ext (congrArg (Subtype.val : S.1 → α) h)),
     fun h ↦ hac (Subtype.ext (congrArg (Subtype.val : S.1 → α) h)),
     fun h ↦ hbc (Subtype.ext (congrArg (Subtype.val : S.1 → α) h))⟩
  have huniv : (Finset.univ : Finset S.val) = {sx, sa, sb, sc} :=
    (Finset.eq_univ_of_card _ (by rw [card_quad hne.left hne.right.left hne.right.right.left
      hne.right.right.right.left hne.right.right.right.right.left hne.right.right.right.right.right,
      Fintype.card_coe, S.property])).symm
  have hfx_ne : f ⟨S.1.erase sx.1, by
      rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem sx.2, S.2]⟩ ≠ x := fun h ↦
    (Finset.mem_erase.mp (h ▸ hf_mem _)).1 rfl
  have her (u v w : SubMulAction.ofStabilizer G x) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hw : w.1 ∈ S.1) (hB3 : B.1 = {u, v, w}) :
      (⟨S.1.erase w.1, by rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hw, S.2]⟩ :
        Set.powersetCard α 3) = insertBase x (mkPair huv) := by
    apply Subtype.ext; ext z; simp only [S, insertBase, mkPair, hB3, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_map, Finset.mem_singleton, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hzw, h⟩ ↦ h.elim .inl fun ⟨q, hq, hqz⟩ ↦ ?_,
      fun h ↦ h.elim (fun e ↦ ⟨fun hzw ↦ (SubMulAction.mem_ofStabilizer_iff G x).mp w.2
        (hzw.symm.trans e), .inl e⟩) fun ⟨q, hq, hqz⟩ ↦ ?_⟩
    · rcases hq with rfl | rfl | rfl
      exacts [.inr ⟨q, .inl rfl, hqz⟩, .inr ⟨q, .inr rfl, hqz⟩, (hzw hqz.symm).elim]
    · rcases hq with rfl | rfl
      exacts [⟨fun e ↦ huw (Subtype.ext (hqz.trans e)), .inr ⟨q, .inl rfl, hqz⟩⟩,
        ⟨fun e ↦ hvw (Subtype.ext (hqz.trans e)), .inr ⟨q, .inr (.inl rfl), hqz⟩⟩]
  have ha_eq := her b c a hbc hab.symm hac.symm sa.2 (by ext z; simp [B, mkTriple]; tauto)
  have hb_eq := her a c b hac hab hbc.symm sb.2 (by ext z; simp [B, mkTriple]; tauto)
  have hc_eq := her a b c hab hac hbc sc.2 rfl
  have hadj {u v : SubMulAction.ofStabilizer G x} (huv : u ≠ v) :
      (f (insertBase x (mkPair huv)) = x) ↔ selectorAdj f x u v :=
    ⟨fun h ↦ ⟨huv, h⟩, fun ⟨_, h⟩ ↦ h⟩
  change (Finset.univ.filter fun t : S.1 ↦ _ = x).card = _
  rw [huniv, Finset.card_filter, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]), Finset.sum_pair hne.2.2.2.2.2,
    ite_eq_right_iff.mpr fun h ↦ (hfx_ne h).elim, zero_add, ha_eq, hb_eq, hc_eq]
  by_cases h1 : selectorAdj f x b c <;> by_cases h2 : selectorAdj f x a c <;>
    by_cases h3 : selectorAdj f x a b <;> simp [hadj, h1, h2, h3]

private lemma cherry_stabilizer_fixes {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    (f : Set.powersetCard α 3 → α) (hf_mem : ∀ A, f A ∈ A.1)
    (hf_fix : ∀ A (g : MulAction.stabilizer G A), (g : G) • f A = f A)
    (hf_smul : ∀ (g : G) A, f (g • A) = g • f A)
    (hdeg4_uniq2 : ∀ S : Set.powersetCard α 4, ∃! s : α, s ∈ S.1 ∧ selectorDeg4 f S s = 2)
    (x : α) (a₀ b₀ c₀ : SubMulAction.ofStabilizer G x)
    (hab₀ : a₀ ≠ b₀) (hac₀ : a₀ ≠ c₀) (hbc₀ : b₀ ≠ c₀)
    (had1 : selectorAdj f x a₀ b₀) (had2 : selectorAdj f x b₀ c₀)
    (hnad : ¬ selectorAdj f x a₀ c₀) :
    let S₀ : Set.powersetCard α 4 := insertBase x (mkTriple hab₀ hac₀ hbc₀)
    ∀ (g : MulAction.stabilizer G S₀) (w : α), w ∈ S₀.1 → (g : G) • w = w := by
  classical
  intro S₀ g w hw; let B₀ := mkTriple hab₀ hac₀ hbc₀
  have hgx : (g : G) • x = x := by
    have hx2 : selectorDeg4 f S₀ x = 2 := by
      rw [selectorDeg4_insertBase f hf_mem x a₀ b₀ c₀ hab₀ hac₀ hbc₀]; simp [had1, had2, hnad]
    have hgx2 : selectorDeg4 f S₀ ((g : G) • x) = 2 := by
      have := selectorDeg4_smul f hf_smul (g : G) S₀ x; rwa [g.2, hx2] at this
    obtain ⟨u, _, hu⟩ := hdeg4_uniq2 S₀
    exact (hu ((g : G) • x) ⟨smul_mem_of_eq g.2 (Finset.mem_insert_self x _), hgx2⟩).trans
      (hu x ⟨Finset.mem_insert_self x _, hx2⟩).symm
  let gx : MulAction.stabilizer G x := ⟨g.1, hgx⟩
  have hgxB : gx • B₀ = B₀ := insertBase_injective x (by rw [insertBase_smul]; exact g.2)
  have hgx_mem : ∀ u, u ∈ B₀.1 → gx • u ∈ B₀.1 := fun u hu ↦ smul_mem_of_eq hgxB hu
  have hgb : gx • b₀ = b₀ := by
    by_contra hne
    have hmem : ∀ u ∈ B₀.1, selectorAdj f x (gx • b₀) u → u = b₀ := fun u hu had ↦ by
      have hgb_m := hgx_mem b₀ (by simp [B₀, mkTriple])
      simp only [B₀, mkTriple, Finset.mem_insert, Finset.mem_singleton] at hu hgb_m
      rcases hgb_m with e | e | e
      · rcases hu with rfl | rfl | rfl
        exacts [((e ▸ had).1 rfl).elim, rfl, (hnad (e ▸ had)).elim]
      · exact (hne e).elim
      · rcases hu with rfl | rfl | rfl
        exacts [(hnad (selectorAdj_symm (e ▸ had))).elim, rfl, ((e ▸ had).choose rfl).elim]
    exact hac₀ (MulAction.injective gx ((hmem (gx • a₀) (hgx_mem a₀ (by simp [B₀, mkTriple]))
      ((selectorAdj_smul f hf_smul x gx b₀ a₀).mpr (selectorAdj_symm had1))).trans
      (hmem (gx • c₀) (hgx_mem c₀ (by simp [B₀, mkTriple]))
        ((selectorAdj_smul f hf_smul x gx b₀ c₀).mpr had2)).symm))
  have ha_m := hgx_mem a₀ (by simp [B₀, mkTriple]); have hc_m := hgx_mem c₀ (by simp [B₀, mkTriple])
  simp only [B₀, mkTriple, Finset.mem_insert, Finset.mem_singleton] at ha_m hc_m
  have ha_ac : gx • a₀ = a₀ ∨ gx • a₀ = c₀ := ha_m.elim .inl fun h ↦
    .inr (h.resolve_left fun e ↦ hab₀ (MulAction.injective gx (e.trans hgb.symm)))
  have hc_ac : gx • c₀ = a₀ ∨ gx • c₀ = c₀ := hc_m.elim .inl fun h ↦
    .inr (h.resolve_left fun e ↦ hbc₀.symm (MulAction.injective gx (e.trans hgb.symm)))
  have hg_pair : gx • mkPair hac₀ = mkPair hac₀ := by
    apply Subtype.ext; rw [Set.powersetCard.coe_smul]
    simp only [mkPair, Finset.smul_finset_insert, Finset.smul_finset_singleton]
    refine (finset_pair_eq_pair_iff ((MulAction.injective gx).ne hac₀)).mpr ?_
    rcases ha_ac with h1 | h1 <;> rcases hc_ac with h2 | h2
    exacts [(hac₀ (MulAction.injective gx (h1.trans h2.symm))).elim, .inl ⟨h1, h2⟩,
      .inr ⟨h1, h2⟩, (hac₀ (MulAction.injective gx (h1.trans h2.symm))).elim]
  let A_ac : Set.powersetCard α 3 := insertBase x (mkPair hac₀)
  have hfix_f : (g : G) • f A_ac = f A_ac := hf_fix A_ac ⟨g.1, by
    rw [MulAction.mem_stabilizer_iff]; change (gx : G) • A_ac = A_ac
    rw [← insertBase_smul, hg_pair]⟩
  have hf_in : f A_ac = a₀.1 ∨ f A_ac = c₀.1 := by
    have hm := hf_mem A_ac
    simp only [A_ac, insertBase, mkPair, Finset.mem_insert, Finset.mem_map, Finset.mem_singleton,
      Function.Embedding.coeFn_mk] at hm
    rcases hm with h | ⟨q, rfl | rfl, hq⟩
    exacts [(hnad ⟨hac₀, h⟩).elim, .inl hq.symm, .inr hq.symm]
  have hga : gx • a₀ = a₀ := hf_in.elim
    (fun hfa ↦ Subtype.ext (by change (g : G) • a₀.1 = a₀.1; rw [← hfa]; exact hfix_f))
    fun hfc ↦ ha_ac.resolve_right fun h ↦ hac₀ (MulAction.injective gx (h.trans
      (Subtype.ext (by
        change (g : G) • c₀.1 = c₀.1; rw [← hfc]; exact hfix_f) : gx • c₀ = c₀).symm))
  have hgc : gx • c₀ = c₀ :=
    hc_ac.resolve_left fun h ↦ hac₀.symm (MulAction.injective gx (h.trans hga.symm))
  simp only [S₀, insertBase, mkTriple, Finset.mem_insert, Finset.mem_map, Finset.mem_singleton,
    Function.Embedding.coeFn_mk] at hw
  rcases hw with rfl | ⟨q, rfl | rfl | rfl, rfl⟩
  exacts [hgx, congrArg Subtype.val hga, congrArg Subtype.val hgb, congrArg Subtype.val hgc]

private lemma four_hom_not_card_image_two
    {G α : Type*} [Group G] [Finite G] [MulAction G α] [FaithfulSMul G α]
    [Fintype α] [DecidableEq α] (hcard : 8 ≤ Fintype.card α)
    (h4h : MulAction.IsPretransitive G (Set.powersetCard α 4))
    (T : Set.powersetCard α 3)
    (hH2 : Nat.card (setwiseActionHom (G := G) T).range = 2) : False := by
  classical
  have h3h := isPretransitive_three_of_four_homogeneous (by omega) h4h
  have h2t := isMultiplyPretransitive_two_of_four_homogeneous (by omega) h4h
  have hex_uniq : ∀ A : Set.powersetCard α 3,
      ∃! y : α, y ∈ A.1 ∧ ∀ g : MulAction.stabilizer G A, (g : G) • y = y := fun A ↦ by
    obtain ⟨u, hu⟩ := h3h.exists_smul_eq T A
    obtain ⟨⟨c, hcT⟩, hc_fix, hc_uniq⟩ :=
      exists_unique_fixed_of_card_two (by rw [Fintype.card_coe, T.2]) hH2
    refine ⟨u • c, ⟨smul_mem_of_eq hu hcT, fun g ↦ ?_⟩, ?_⟩
    · have hgT : u⁻¹ * (g : G) * u ∈ MulAction.stabilizer G T := by
        simpa [inv_inv] using conj_mem_stabilizer g.2 (inv_smul_eq_iff.mpr hu.symm)
      have hfix := congrArg Subtype.val (hc_fix ⟨_, ⟨⟨u⁻¹ * (g : G) * u, hgT⟩, rfl⟩⟩)
      change (u⁻¹ * (g : G) * u) • c = c at hfix
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hfix
    · rintro y ⟨hyA, hy_fix⟩
      have huy : u⁻¹ • y ∈ T.1 := smul_mem_of_eq (inv_smul_eq_iff.mpr hu.symm) hyA
      have hct : (⟨u⁻¹ • y, huy⟩ : T.1) = ⟨c, hcT⟩ :=
        hc_uniq ⟨u⁻¹ • y, huy⟩ fun ⟨σ, ⟨g, hg⟩⟩ ↦ Subtype.ext (by
          rw [show (⟨σ, ⟨g, hg⟩⟩ : (setwiseActionHom (G := G) T).range).1 =
            setwiseActionHom (G := G) T g from hg.symm, setwiseActionHom_apply]
          have hf := hy_fix ⟨u * (g : G) * u⁻¹, conj_mem_stabilizer g.2 hu⟩
          rw [mul_smul, mul_smul] at hf
          exact MulAction.injective u (by simpa [smul_inv_smul] using hf))
      exact inv_smul_eq_iff.mp (congrArg Subtype.val hct)
  let f : Set.powersetCard α 3 → α := fun A ↦ (hex_uniq A).choose
  have hf_mem : ∀ A, f A ∈ A.1 := fun A ↦ (hex_uniq A).choose_spec.1.1
  have hf_fix : ∀ A (g : MulAction.stabilizer G A), (g : G) • f A = f A :=
    fun A ↦ (hex_uniq A).choose_spec.1.2
  have hf_smul : ∀ (g : G) (A : Set.powersetCard α 3), f (g • A) = g • f A := fun g A ↦
    ((hex_uniq (g • A)).choose_spec.2 (g • f A) ⟨smul_mem_of_eq rfl (hf_mem A), fun s ↦ by
      have hsA : g⁻¹ * (s : G) * g ∈ MulAction.stabilizer G A := by
        simpa [inv_inv] using conj_mem_stabilizer s.2 (inv_smul_smul g A)
      have hf := hf_fix A ⟨g⁻¹ * (s : G) * g, hsA⟩
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hf⟩).symm
  obtain ⟨x, _⟩ := Finset.card_pos.mp (by rw [T.2]; omega : 0 < T.1.card)
  let Ω := SubMulAction.ofStabilizer G x
  have hadj_irrefl : ∀ u : Ω, ¬ selectorAdj f x u u := fun u ⟨h, _⟩ ↦ h rfl
  obtain ⟨r, h3r_nat, hr2, hdeg_nat⟩ := selector_graph_degree hcard h2t f hf_mem hf_smul x
  have h3r : 3 * r + 1 = Fintype.card Ω := by rwa [Nat.card_eq_fintype_card] at h3r_nat
  have hdeg : ∀ u : Ω, (Finset.univ.filter fun v : Ω ↦ selectorAdj f x u v).card = r := fun u ↦ by
    have h := hdeg_nat u; rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hex_cherry := regular_graph_has_cherry (selectorAdj f x) hadj_irrefl selectorAdj_symm hdeg
    fun ⟨q, hq⟩ ↦ by
      rw [← h3r] at hq
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q) with rfl | rfl | rfl | hq3
      · omega
      · omega
      · omega
      · have := Nat.mul_le_mul_left (r + 1) hq3; omega
  let nadj (u v : Ω) : Prop := u ≠ v ∧ ¬ selectorAdj f x u v
  have hn_deg : ∀ u : Ω, (Finset.univ.filter fun v : Ω ↦ nadj u v).card = 2 * r := fun u ↦ by
    have heq : (Finset.univ.filter fun v : Ω ↦ nadj u v) =
        Finset.univ.erase u \ Finset.univ.filter fun v : Ω ↦ selectorAdj f x u v := by
      ext v; simp [nadj, ne_comm]
    have hsub : (Finset.univ.filter fun v : Ω ↦ selectorAdj f x u v) ⊆ Finset.univ.erase u :=
      fun v hv ↦ Finset.mem_erase.mpr ⟨fun e ↦ hadj_irrefl u (e ▸ (Finset.mem_filter.mp hv).right),
        Finset.mem_univ v⟩
    rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, hdeg u]; omega
  have hex_cocherry : ∃ a b c : Ω, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ selectorAdj f x a b ∧ ¬ selectorAdj f x b c ∧ selectorAdj f x a c := by
    obtain ⟨a, b, c, hab, hac, hbc, h1', h2', h3'⟩ := regular_graph_has_cherry nadj
      (fun u ⟨h, _⟩ ↦ h rfl) (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h ↦ h2 (selectorAdj_symm h)⟩) hn_deg
      fun ⟨q, hq⟩ ↦ by
        rw [← h3r] at hq
        rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | hq2
        · omega
        · omega
        · have := Nat.mul_le_mul_left (2 * r + 1) hq2; omega
    exact ⟨a, b, c, hab, hac, hbc, h1'.right, h2'.right, by by_contra hn; exact h3' ⟨hac, hn⟩⟩
  have hdeg4_uniq2 : ∀ S : Set.powersetCard α 4,
      ∃! s : α, s ∈ S.1 ∧ selectorDeg4 f S s = 2 := fun S ↦ by
    have hval (k : ℕ) (S₀ : Set.powersetCard α 4) (hs₀ : x ∈ S₀.1) (hk : selectorDeg4 f S₀ x = k) :
        ∃ s ∈ S.1, selectorDeg4 f S s = k := by
      obtain ⟨g, hg⟩ := h4h.exists_smul_eq S₀ S
      exact ⟨g • x, smul_mem_of_eq hg hs₀, by rw [← hg, selectorDeg4_smul f hf_smul, hk]⟩
    obtain ⟨s2, hs2, hd2⟩ : ∃ s ∈ S.1, selectorDeg4 f S s = 2 := by
      rcases hex_cherry with ⟨a, b, c, hab, hac, hbc, h1', h2', h3'⟩
      refine hval 2 (insertBase x (mkTriple hab hac hbc)) (Finset.mem_insert_self x _) ?_
      rw [selectorDeg4_insertBase f hf_mem x a b c hab hac hbc]; simp [h1', h2', h3']
    obtain ⟨s1, hs1, hd1⟩ : ∃ s ∈ S.1, selectorDeg4 f S s = 1 := by
      rcases hex_cocherry with ⟨a, b, c, hab, hac, hbc, h1', h2', h3'⟩
      refine hval 1 (insertBase x (mkTriple hab hac hbc)) (Finset.mem_insert_self x _) ?_
      rw [selectorDeg4_insertBase f hf_mem x a b c hab hac hbc]; simp [h1', h2', h3']
    have hs12 : s1 ≠ s2 := fun h ↦ by rw [h, hd2] at hd1; omega
    refine ⟨s2, ⟨hs2, hd2⟩, fun t ⟨htS, hdt⟩ ↦ ?_⟩; by_contra hne
    have ht1 : t ≠ s1 := fun h ↦ by rw [h, hd1] at hdt; omega
    have hle := Finset.sum_le_sum_of_subset (f := selectorDeg4 f S)
      (by intro w hw; rcases (by simpa using hw : w = s2 ∨ w = s1 ∨ w = t) with rfl | rfl | rfl
          exacts [hs2, hs1, htS] : ({s2, s1, t} : Finset α) ⊆ S.1)
    rw [selectorDeg4_sum f hf_mem S, Finset.sum_insert (by simp [hs12.symm, Ne.symm hne]),
      Finset.sum_pair ht1.symm, hd2, hd1, hdt] at hle; omega
  rcases hex_cherry with ⟨a₀, b₀, c₀, hab₀, hac₀, hbc₀, had1, had2, hnad⟩
  let S₀ : Set.powersetCard α 4 := insertBase x (mkTriple hab₀ hac₀ hbc₀)
  have hS₀_fix := cherry_stabilizer_fixes f hf_mem hf_fix hf_smul hdeg4_uniq2 x a₀ b₀ c₀
    hab₀ hac₀ hbc₀ had1 had2 hnad
  obtain ⟨τ, hτ⟩ := exists_involution_of_two_transitive (G := G) (α := α) (by omega) h2t
  obtain ⟨hτ2, u, hu⟩ := exists_smul_ne_of_orderOf_two (α := α) hτ
  obtain ⟨S_fin, huS, hτ_stab⟩ := exists_four_set_of_involution (by omega) hτ2 hu
  obtain ⟨v, hv⟩ := h4h.exists_smul_eq S_fin S₀
  have hfix := hS₀_fix ⟨v * τ * v⁻¹, conj_mem_stabilizer hτ_stab hv⟩ (v • u) (smul_mem_of_eq hv huS)
  rw [mul_smul, mul_smul, inv_smul_smul] at hfix; exact hu (MulAction.injective v hfix)

/-- **Livingstone–Wagner $4$-Homogeneity Upgrade**: every $4$-homogeneous group action on a finite
set of cardinality at least $8$ is $3$-pretransitive. -/
theorem isMultiplyPretransitive_three_of_four_homogeneous
    {G α : Type*} [Group G] [MulAction G α] [Fintype α] [DecidableEq α]
    (hcard : 8 ≤ Fintype.card α)
    (h4h : MulAction.IsPretransitive G (Set.powersetCard α 4)) :
    MulAction.IsMultiplyPretransitive G α 3 := by
  let φ := MulAction.toPermHom G α; let G' : Subgroup (Equiv.Perm α) := φ.range
  have h4h' : MulAction.IsPretransitive G' (Set.powersetCard α 4) := ⟨fun A B ↦ by
    obtain ⟨g, hg⟩ := h4h.exists_smul_eq A B; let g' : G' := ⟨φ g, ⟨g, rfl⟩⟩
    refine ⟨g', Subtype.ext (Finset.ext fun a ↦ ?_)⟩
    exact ((Set.powersetCard.mem_smul_iff g' A a).trans
      (Set.powersetCard.mem_smul_iff g A a).symm).trans (by rw [hg]; rfl)⟩
  have h3h' := isPretransitive_three_of_four_homogeneous (by omega) h4h'
  obtain ⟨u₀⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using (by omega : 3 ≤ Fintype.card α) : Fintype.card (Fin 3) ≤ Fintype.card α)
  let T : Set.powersetCard α 3 := u₀.underlyingPowersetCard
  have hcard_perm : Nat.card (Equiv.Perm T.1) = 6 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe, T.2]; decide
  have hH_dvd : Nat.card (setwiseActionHom (G := G') T).range ∣ 6 :=
    hcard_perm ▸ Subgroup.card_subgroup_dvd_card _
  have hH_pos : 0 < Nat.card (setwiseActionHom (G := G') T).range := Nat.card_pos
  have hH6 : Nat.card (setwiseActionHom (G := G') T).range = 6 := by
    rcases hH_dvd with ⟨q, hq⟩; have hq_le : q ≤ 6 := by nlinarith
    have hcases : Nat.card (setwiseActionHom (G := G') T).range = 1 ∨
        Nat.card (setwiseActionHom (G := G') T).range = 2 ∨
        Nat.card (setwiseActionHom (G := G') T).range = 3 ∨
        Nat.card (setwiseActionHom (G := G') T).range = 6 := by interval_cases q <;> omega
    rcases hcases with h1 | h2 | h3 | h6
    exacts [(four_hom_not_card_image_one hcard h4h' T h1).elim,
      (four_hom_not_card_image_two hcard h4h' T h2).elim,
      (four_hom_not_card_image_three hcard h4h' T h3).elim, h6]
  have hsurj : Function.Surjective (setwiseActionHom (G := G') T) := by
    rw [← MonoidHom.range_eq_top]; exact Subgroup.eq_top_of_card_eq _ (hH6.trans hcard_perm.symm)
  rw [MulAction.isMultiplyPretransitive_iff]; intro u v
  obtain ⟨g₁, hg₁⟩ := h3h'.exists_smul_eq u.underlyingPowersetCard T
  obtain ⟨g₂, hg₂⟩ := h3h'.exists_smul_eq v.underlyingPowersetCard T
  let mkE (w : Fin 3 ↪ α) (g : G') (hg : g • w.underlyingPowersetCard = T) : Fin 3 ≃ T.1 :=
    Equiv.ofBijective (fun i ↦ ⟨g • w i, smul_mem_of_eq hg (w.apply_mem_underlyingPowersetCard i)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ w.injective (MulAction.injective g (congrArg Subtype.val h)),
          by rw [Fintype.card_fin, Fintype.card_coe, T.2]⟩)
  obtain ⟨h, hh⟩ := hsurj ((mkE u g₁ hg₁).symm.trans (mkE v g₂ hg₂))
  obtain ⟨g, hg⟩ := (g₂⁻¹ * (h : G') * g₁).2
  refine ⟨g, Function.Embedding.ext fun i ↦ ?_⟩
  have hhi := congrArg Subtype.val (DFunLike.congr_fun hh (mkE u g₁ hg₁ i))
  simp only [setwiseActionHom_apply, Equiv.trans_apply, Equiv.symm_apply_apply] at hhi
  change (φ g : Equiv.Perm α) (u i) = v i; rw [hg]; change (g₂⁻¹ * (h : G') * g₁) • u i = v i
  rw [mul_smul, mul_smul, show (h : G') • (g₁ • u i) = g₂ • v i from hhi, inv_smul_smul]

end Set.powersetCard

end FourHomogeneousUpgrade

section Witnesses

namespace Set.powersetCard

/-- Positive witness: `alternatingGroup (Fin 8)` is $4$-homogeneous. -/
theorem isPretransitive_alternating_fin_eight_four :
    MulAction.IsPretransitive (alternatingGroup (Fin 8)) (Set.powersetCard (Fin 8) 4) :=
  (Equiv.Perm.isMultiplyPretransitive_alternatingGroup (α := Fin 8) (t := 4)
    (by simp)).isPretransitive_powersetCard

/-- Sharpness witness: on `Fin 4`, the trivial subgroup $\bot \le \mathrm{Perm}(\mathrm{Fin}\,4)$
is $4$-homogeneous. -/
theorem isPretransitive_bot_fin_four_four :
    MulAction.IsPretransitive (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Set.powersetCard (Fin 4) 4) :=
  isPretransitive_bot_fin_card 4

/-- Sharpness witness for `isPretransitive_three_of_four_homogeneous`: on `Fin 4`, the trivial
subgroup $\bot \le \mathrm{Perm}(\mathrm{Fin}\,4)$ is not $3$-homogeneous. -/
theorem not_isPretransitive_bot_fin_four_three :
    ¬ MulAction.IsPretransitive (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Set.powersetCard (Fin 4) 3) :=
  not_isPretransitive_bot_fin (by decide) (by decide)

end Set.powersetCard

namespace MulAction

/-- Positive witness applying `Set.powersetCard.isMultiplyPretransitive_three_of_four_homogeneous`:
`alternatingGroup (Fin 8)` is $3$-pretransitive. -/
theorem isMultiplyPretransitive_alternating_fin_eight_three :
    IsMultiplyPretransitive (alternatingGroup (Fin 8)) (Fin 8) 3 :=
  Set.powersetCard.isMultiplyPretransitive_three_of_four_homogeneous (by simp)
    Set.powersetCard.isPretransitive_alternating_fin_eight_four

/-- Sharpness witness for `Set.powersetCard.isMultiplyPretransitive_three_of_four_homogeneous`: on
`Fin 4`, the trivial subgroup $\bot \le \mathrm{Perm}(\mathrm{Fin}\,4)$ is not $3$-pretransitive. -/
theorem not_isMultiplyPretransitive_bot_fin_four_three :
    ¬ IsMultiplyPretransitive (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) 3 := fun h3t ↦
  Set.powersetCard.not_isPretransitive_bot_fin_four_three h3t.isPretransitive_powersetCard

end MulAction

end Witnesses
