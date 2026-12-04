module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Linarith

/-!
# Bochert's Index Bound for Primitive Permutation Groups

This module proves Bochert's commutator lemma and Bochert's classical index lower bound
`[S_n : G] ≥ ⌊(n + 1) / 2⌋!` for primitive permutation groups `G ≤ Perm α` not containing
`alternatingGroup α` (Bochert 1889; Dixon and Mortimer, Theorem 3.3B), unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.GroupTheory.isThreeCycle_commutator_of_inter_support_eq_singleton`: if
  `g.support ∩ h.support = {x}`, then `g * h * g⁻¹ * h⁻¹` is a 3-cycle.
- `PaperLib.GroupTheory.bochert_exists_trivial_sym_inter`: any subgroup `G ≤ Perm α` containing no
  3-cycle admits a subset `A` of any cardinality `k` with `2 k ≤ |α| + 1` such that no nontrivial
  element of `G` is supported in `A`.
- `PaperLib.GroupTheory.bochert_index_ge_factorial`: for any preprimitive `G ≤ Perm α` with
  `¬ alternatingGroup α ≤ G`, `((Fintype.card α + 1) / 2).factorial ≤ G.index`.

## References

- A. Bochert, "Ueber die Zahl der verschiedenen Werthe, die eine Function gegebener Buchstaben
  durch Vertauschung derselben erlangen kann", *Mathematische Annalen* 33(4):584–590, 1889.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Theorem 3.3B.
-/

public section

namespace PaperLib.GroupTheory

open Equiv

/-- **Bochert's Commutator Lemma**: if `g, h : Perm α` have `g.support ∩ h.support = {x}`, then
their commutator `g * h * g⁻¹ * h⁻¹` is the 3-cycle `(x, g x, h x)`. -/
theorem isThreeCycle_commutator_of_inter_support_eq_singleton
    {α : Type*} [Fintype α] [DecidableEq α] {g h : Perm α} {x : α}
    (hinter : g.support ∩ h.support = {x}) :
    (g * h * g⁻¹ * h⁻¹).IsThreeCycle := by
  have hx_mem : x ∈ g.support ∩ h.support := by rw [hinter]; exact Finset.mem_singleton_self x
  have hxg : x ∈ g.support := (Finset.mem_inter.mp hx_mem).1
  have hxh : x ∈ h.support := (Finset.mem_inter.mp hx_mem).2
  have hgx_ne : g x ≠ x := Perm.mem_support.mp hxg
  have hhx_ne : h x ≠ x := Perm.mem_support.mp hxh
  have hnot_h_of_g : ∀ z ∈ g.support, z ≠ x → z ∉ h.support := by
    intro z hz hzx hzh
    have : z ∈ g.support ∩ h.support := Finset.mem_inter.mpr ⟨hz, hzh⟩
    rw [hinter, Finset.mem_singleton] at this
    exact hzx this
  have hnot_g_of_h : ∀ z ∈ h.support, z ≠ x → z ∉ g.support := by
    intro z hz hzx hzg
    have : z ∈ g.support ∩ h.support := Finset.mem_inter.mpr ⟨hzg, hz⟩
    rw [hinter, Finset.mem_singleton] at this
    exact hzx this
  have hgx_mem : g x ∈ g.support := Perm.apply_mem_support.mpr hxg
  have hginvx_mem : g⁻¹ x ∈ g.support := by
    rw [Perm.mem_support]; intro e; exact hgx_ne (by simpa using congrArg g e)
  have hginvx_ne : g⁻¹ x ≠ x := fun e => hgx_ne (by simpa using congrArg g e.symm)
  have hhx_mem : h x ∈ h.support := Perm.apply_mem_support.mpr hxh
  have hhinvx_mem : h⁻¹ x ∈ h.support := by
    rw [Perm.mem_support]; intro e; exact hhx_ne (by simpa using congrArg h e)
  have hhinvx_ne : h⁻¹ x ≠ x := fun e => hhx_ne (by simpa using congrArg h e.symm)
  have hgx_not_h : g x ∉ h.support := hnot_h_of_g (g x) hgx_mem hgx_ne
  have hginvx_not_h : g⁻¹ x ∉ h.support := hnot_h_of_g (g⁻¹ x) hginvx_mem hginvx_ne
  have hhx_not_g : h x ∉ g.support := hnot_g_of_h (h x) hhx_mem hhx_ne
  have hhinvx_not_g : h⁻¹ x ∉ g.support := hnot_g_of_h (h⁻¹ x) hhinvx_mem hhinvx_ne
  have hgx_ne_hx : g x ≠ h x := fun e => hgx_not_h (e ▸ hhx_mem)
  have hfix_h_gx : h (g x) = g x := Perm.notMem_support.mp hgx_not_h
  have hfix_hinv_gx : h⁻¹ (g x) = g x := by
    simpa using congrArg (⇑h⁻¹) hfix_h_gx.symm
  have hfix_h_ginvx : h (g⁻¹ x) = g⁻¹ x := Perm.notMem_support.mp hginvx_not_h
  have hfix_g_hx : g (h x) = h x := Perm.notMem_support.mp hhx_not_g
  have hfix_ginv_hinvx : g⁻¹ (h⁻¹ x) = h⁻¹ x := by
    have h0 := Perm.notMem_support.mp hhinvx_not_g
    simpa using congrArg (⇑g⁻¹) h0.symm
  have heq : g * h * g⁻¹ * h⁻¹ = swap x (h x) * swap x (g x) := by
    ext z
    simp only [Perm.mul_apply]
    by_cases hzx : z = x
    · subst hzx
      rw [hfix_ginv_hinvx]
      simp [swap_apply_left, swap_apply_of_ne_of_ne hgx_ne hgx_ne_hx]
    · by_cases hzgx : z = g x
      · subst hzgx
        rw [hfix_hinv_gx]
        simp [hfix_g_hx, swap_apply_right, swap_apply_left]
      · by_cases hzhx : z = h x
        · subst hzhx
          have h1 : h⁻¹ (h x) = x := by simp
          rw [h1, hfix_h_ginvx]
          simp [swap_apply_of_ne_of_ne hhx_ne hgx_ne_hx.symm, swap_apply_right]
        · rw [swap_apply_of_ne_of_ne hzx hzgx, swap_apply_of_ne_of_ne hzx hzhx]
          by_cases hzh : z ∈ h.support
          · have hhinvz_mem : h⁻¹ z ∈ h.support := by
              rw [Perm.mem_support]; intro e
              exact (Perm.mem_support.mp hzh) (by simpa using congrArg h e)
            have hhinvz_ne : h⁻¹ z ≠ x := fun e => hzhx (by simpa using congrArg h e)
            have hhinvz_not_g : h⁻¹ z ∉ g.support := hnot_g_of_h (h⁻¹ z) hhinvz_mem hhinvz_ne
            have hginv_fix : g⁻¹ (h⁻¹ z) = h⁻¹ z := by
              simpa using congrArg (⇑g⁻¹) (Perm.notMem_support.mp hhinvz_not_g).symm
            have hg_fix : g z = z := Perm.notMem_support.mp (hnot_g_of_h z hzh hzx)
            rw [hginv_fix]
            simp [hg_fix]
          · have hhinvz_fix : h⁻¹ z = z := by
              simpa using congrArg (⇑h⁻¹) (Perm.notMem_support.mp hzh).symm
            rw [hhinvz_fix]
            by_cases hzg : z ∈ g.support
            · have hginvz_mem : g⁻¹ z ∈ g.support := by
                rw [Perm.mem_support]; intro e
                exact (Perm.mem_support.mp hzg) (by simpa using congrArg g e)
              have hginvz_ne : g⁻¹ z ≠ x := fun e => hzgx (by simpa using congrArg g e)
              have hh_fix : h (g⁻¹ z) = g⁻¹ z :=
                Perm.notMem_support.mp (hnot_h_of_g (g⁻¹ z) hginvz_mem hginvz_ne)
              rw [hh_fix]
              simp
            · have hginvz_fix : g⁻¹ z = z := by
                simpa using congrArg (⇑g⁻¹) (Perm.notMem_support.mp hzg).symm
              rw [hginvz_fix, Perm.notMem_support.mp hzh, Perm.notMem_support.mp hzg]
  rw [heq]
  exact Perm.isThreeCycle_swap_mul_swap_same hhx_ne.symm hgx_ne.symm hgx_ne_hx.symm

/-- Subgroup of `Perm α` consisting of permutations supported inside a finite set `A`. -/
private def symOnFinset {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    Subgroup (Perm α) where
  carrier := {g | g.support ⊆ A}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => (Perm.support_mul_le a b).trans (Finset.union_subset ha hb)
  inv_mem' := fun {a} ha => by change a⁻¹.support ⊆ A; rwa [Perm.support_inv]

private lemma card_symOnFinset {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    Nat.card (symOnFinset A) = A.card.factorial := by
  let e : Perm A ≃ symOnFinset A :=
    { toFun := fun σ => ⟨Perm.ofSubtype σ, fun x hx => by
        by_contra hxA
        exact Perm.mem_support.mp hx (Perm.ofSubtype_apply_of_not_mem σ hxA)⟩
      invFun := fun g => Perm.subtypePerm g.1 fun x => by
        constructor
        · intro hgx; by_contra hxA
          have hfix : g.1 x = x := Perm.notMem_support.mp fun hm => hxA (g.2 hm)
          exact hxA (hfix ▸ hgx)
        · intro hxA; by_contra hgx
          have hne : g.1 x ≠ x := fun e => hgx (e.symm ▸ hxA)
          have hne' : g.1 (g.1 x) ≠ g.1 x := fun e => hne (g.1.injective e)
          exact hgx (g.2 (Perm.mem_support.mpr hne'))
      left_inv := fun σ => by ext ⟨x, hx⟩; simp
      right_inv := fun g => by
        apply Subtype.ext; ext x
        by_cases hx : x ∈ A
        · simp [Perm.ofSubtype_apply_of_mem _ hx, Perm.subtypePerm_apply]
        · rw [Perm.ofSubtype_apply_of_not_mem _ hx]
          exact (Perm.notMem_support.mp fun hm => hx (g.2 hm)).symm }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]

/-- **Bochert's Subset Theorem**: if `G ≤ Perm α` contains no 3-cycle and `2 * k ≤ |α| + 1`, then
there exists `A : Finset α` with `A.card = k` such that no nontrivial element of `G` is supported
in `A`. -/
theorem bochert_exists_trivial_sym_inter {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Perm α)} (hno3 : ∀ g ∈ G, ¬ g.IsThreeCycle) {k : ℕ}
    (hk : 2 * k ≤ Fintype.card α + 1) :
    ∃ A : Finset α, A.card = k ∧ ∀ g ∈ G, g.support ⊆ A → g = 1 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · refine ⟨∅, Finset.card_empty, fun g _ hsub => ?_⟩
    exact Perm.support_eq_empty_iff.mp (Finset.subset_empty.mp hsub)
  · have hkle : k ≤ Fintype.card α := by omega
    let S : Finset (Finset α) := (Finset.univ : Finset α).powersetCard k
    have hSne : S.Nonempty := by
      obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (by simpa using hkle :
        k ≤ (Finset.univ : Finset α).card)
      exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩⟩
    obtain ⟨A, hAS, hAmin⟩ := S.exists_min_image
      (fun T => Nat.card ((G ⊓ symOnFinset T : Subgroup (Perm α)))) hSne
    have hAcard : A.card = k := (Finset.mem_powersetCard.mp hAS).2
    refine ⟨A, hAcard, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨g, hgG, hgA, hg1⟩ := hnot
    obtain ⟨x, hxg⟩ : g.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun h => hg1 (Perm.support_eq_empty_iff.mp h)
    have hxA : x ∈ A := hgA hxg
    have hcompl : k - 1 ≤ (Aᶜ : Finset α).card := by
      have := Finset.card_add_card_compl A; omega
    obtain ⟨C, hCAc, hCcard⟩ := Finset.exists_subset_card_eq hcompl
    have hxC : x ∉ C := fun hx => (Finset.mem_compl.mp (hCAc hx)) hxA
    let B : Finset α := insert x C
    have hBcard : B.card = k := by rw [Finset.card_insert_of_notMem hxC, hCcard]; omega
    have hBS : B ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩
    have hAB : A ∩ B = {x} := by
      ext z; simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzA, rfl | hzC⟩
        · rfl
        · exact ((Finset.mem_compl.mp (hCAc hzC)) hzA).elim
      · rintro rfl; exact ⟨hxA, Or.inl rfl⟩
    have hGB_le_GC : G ⊓ symOnFinset B ≤ G ⊓ symOnFinset C := by
      intro h ⟨hhG, hhB⟩
      refine ⟨hhG, fun z hz => ?_⟩
      have hzx : z ≠ x := by
        rintro rfl
        have hinter : g.support ∩ h.support = {z} := by
          refine Finset.Subset.antisymm ?_ ?_
          · exact (Finset.inter_subset_inter hgA hhB).trans hAB.subset
          · intro w hw; rw [Finset.mem_singleton.mp hw]; exact Finset.mem_inter.mpr ⟨hxg, hz⟩
        have h3 := isThreeCycle_commutator_of_inter_support_eq_singleton hinter
        have hmem : g * h * g⁻¹ * h⁻¹ ∈ G :=
          G.mul_mem (G.mul_mem (G.mul_mem hgG hhG) (G.inv_mem hgG)) (G.inv_mem hhG)
        exact hno3 _ hmem h3
      rcases Finset.mem_insert.mp (hhB hz) with rfl | hzC
      · exact (hzx rfl).elim
      · exact hzC
    have hcard_ge2 : 2 ≤ Nat.card ((G ⊓ symOnFinset C : Subgroup (Perm α))) := by
      have h1 : 2 ≤ Nat.card ((G ⊓ symOnFinset A : Subgroup (Perm α))) := by
        let H_A : Subgroup (Perm α) := G ⊓ symOnFinset A
        have hne : (1 : H_A) ≠ ⟨g, hgG, hgA⟩ := fun e => hg1 (congrArg Subtype.val e).symm
        have : Nontrivial H_A := ⟨⟨1, ⟨g, hgG, hgA⟩, hne⟩⟩
        exact Nat.succ_le_of_lt (Finite.one_lt_card_iff_nontrivial.mpr this)
      have h2 := hAmin B hBS
      have h3 : Nat.card ((G ⊓ symOnFinset B : Subgroup (Perm α))) ≤
          Nat.card ((G ⊓ symOnFinset C : Subgroup (Perm α))) :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hGB_le_GC)
          (Subgroup.inclusion_injective hGB_le_GC)
      omega
    set H_C : Subgroup (Perm α) := G ⊓ symOnFinset C
    have hGC_nt : Nontrivial H_C := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨h, hhG, hhC⟩, hh1⟩ := exists_ne (1 : H_C)
    have hh_ne1 : h ≠ 1 := fun e => hh1 (Subtype.ext e)
    obtain ⟨y, hyh⟩ : h.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun e => hh_ne1 (Perm.support_eq_empty_iff.mp e)
    have hyC : y ∈ C := hhC hyh
    have hyA : y ∉ A := Finset.mem_compl.mp (hCAc hyC)
    let A₁ : Finset α := insert y (A.erase x)
    have hyAe : y ∉ A.erase x := fun hy => hyA (Finset.mem_of_mem_erase hy)
    have hA₁card : A₁.card = k := by
      rw [Finset.card_insert_of_notMem hyAe, Finset.card_erase_of_mem hxA, hAcard]; omega
    have hA₁S : A₁ ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₁card⟩
    have hA₁C : A₁ ∩ C = {y} := by
      ext z; simp only [A₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hzAe, hzC⟩
        · rfl
        · exact ((Finset.mem_compl.mp (hCAc hzC)) (Finset.mem_of_mem_erase hzAe)).elim
      · rintro rfl; exact ⟨Or.inl rfl, hyC⟩
    have hGA₁_le : G ⊓ symOnFinset A₁ ≤ G ⊓ symOnFinset (A.erase x) := by
      intro u ⟨huG, huA₁⟩
      refine ⟨huG, fun z hz => ?_⟩
      have hzy : z ≠ y := by
        rintro rfl
        have hinter : u.support ∩ h.support = {z} := by
          refine Finset.Subset.antisymm ?_ ?_
          · exact (Finset.inter_subset_inter huA₁ hhC).trans hA₁C.subset
          · intro w hw; rw [Finset.mem_singleton.mp hw]; exact Finset.mem_inter.mpr ⟨hz, hyh⟩
        have h3 := isThreeCycle_commutator_of_inter_support_eq_singleton hinter
        have hmem : u * h * u⁻¹ * h⁻¹ ∈ G :=
          G.mul_mem (G.mul_mem (G.mul_mem huG hhG) (G.inv_mem huG)) (G.inv_mem hhG)
        exact hno3 _ hmem h3
      rcases Finset.mem_insert.mp (huA₁ hz) with rfl | hzAe
      · exact (hzy rfl).elim
      · exact hzAe
    have hstrict : G ⊓ symOnFinset (A.erase x) < G ⊓ symOnFinset A := by
      refine lt_of_le_of_ne ?_ ?_
      · intro u ⟨huG, huAe⟩; exact ⟨huG, huAe.trans (Finset.erase_subset x A)⟩
      · intro hEq
        have hmem : g ∈ G ⊓ symOnFinset (A.erase x) := hEq.symm ▸ ⟨hgG, hgA⟩
        exact (Finset.notMem_erase x A) (hmem.2 hxg)
    have hlt_card : Nat.card ((G ⊓ symOnFinset (A.erase x) : Subgroup (Perm α))) <
        Nat.card ((G ⊓ symOnFinset A : Subgroup (Perm α))) := by
      have hsub : ((G ⊓ symOnFinset (A.erase x) : Subgroup (Perm α)) : Set (Perm α)) ⊂
          ((G ⊓ symOnFinset A : Subgroup (Perm α)) : Set (Perm α)) := hstrict
      have := Set.ncard_lt_ncard hsub (Set.toFinite _)
      rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at this
    have hle1 : Nat.card ((G ⊓ symOnFinset A₁ : Subgroup (Perm α))) ≤
        Nat.card ((G ⊓ symOnFinset (A.erase x) : Subgroup (Perm α))) :=
      Nat.card_le_card_of_injective (Subgroup.inclusion hGA₁_le)
        (Subgroup.inclusion_injective hGA₁_le)
    have hmin1 := hAmin A₁ hA₁S
    omega

/-- **Bochert's Index Theorem** (Bochert 1889; Dixon and Mortimer, Theorem 3.3B):
for any preprimitive `G ≤ Perm α` with `¬ alternatingGroup α ≤ G`,
`((Fintype.card α + 1) / 2).factorial ≤ G.index`. -/
theorem bochert_index_ge_factorial {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Perm α)} (hprim : MulAction.IsPreprimitive G α)
    (hnoA : ¬ alternatingGroup α ≤ G) :
    ((Fintype.card α + 1) / 2).factorial ≤ G.index := by
  have hno3 : ∀ g ∈ G, ¬ g.IsThreeCycle := fun g hg h3 =>
    hnoA (Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim h3 hg)
  obtain ⟨A, hAcard, hAtriv⟩ := bochert_exists_trivial_sym_inter hno3
    (k := (Fintype.card α + 1) / 2) (by omega)
  let f : symOnFinset A → Perm α ⧸ G := fun σ => (σ.1 : Perm α ⧸ G)
  have hfinj : Function.Injective f := by
    intro σ₁ σ₂ hEq
    have hmem : σ₁.1⁻¹ * σ₂.1 ∈ G := QuotientGroup.eq.mp hEq
    have hsupp : (σ₁.1⁻¹ * σ₂.1).support ⊆ A :=
      ((symOnFinset A).mul_mem ((symOnFinset A).inv_mem σ₁.2) σ₂.2)
    have h1 := hAtriv _ hmem hsupp
    exact Subtype.ext (inv_mul_eq_one.mp h1)
  have hle := Nat.card_le_card_of_injective f hfinj
  rw [card_symOnFinset, hAcard] at hle
  exact hle

end PaperLib.GroupTheory
