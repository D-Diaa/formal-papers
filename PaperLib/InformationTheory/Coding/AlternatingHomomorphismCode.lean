module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import PaperLib.GroupTheory.Perm.AlternatingStabilizer
public import PaperLib.GroupTheory.Perm.LargeAlternatingSubgroup
public import PaperLib.InformationTheory.Coding.HomomorphismCode

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Agreement of Alternating-Domain Homomorphism Codes

This module computes the exact maximum pairwise agreement `Λ_{A_n, H}` and codomain-independent
minimum nonzero maximum agreement `Λ_{A_n}^*` for homomorphism codes with alternating domain
`A_n` (`n ≥ 10`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) via the Jordan–Liebeck large-subgroup theorem.

## Main results

- `PaperLib.GroupTheory.homMaxAgreement_alternating_eq_of_ne_zero`: for `n ≥ 10` and any group `H`,
  if `Λ_{A_n, H} ≠ 0` then `Λ_{A_n, H} = 1 / n` or `Λ_{A_n, H} = 1 / choose n 2`.
- `PaperLib.GroupTheory.homMaxAgreement_alternating_self_eq`: for `n ≥ 10`,
  `Λ_{A_n, A_n} = 1 / choose n 2`.
- `PaperLib.GroupTheory.minMaxAgreement_alternating_eq`: for `n ≥ 10`,
  `Λ_{A_n}^* = 1 / choose n 2`.

## References

- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Theorem 5.2A.
- L. Babai, T. J. F. Black, and A. Wuu, "List-decoding homomorphism codes with arbitrary
  codomains", arXiv:1806.02969, 2018.
-/

public section

namespace PaperLib.GroupTheory

open Equiv PaperLib.Coding

private lemma swap_mul_swap_mem_alt {α : Type*} [Fintype α] [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) : swap a b * swap c d ∈ alternatingGroup α := by
  rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hab, Perm.sign_swap hcd]; decide

/-- No nontrivial automorphism of `A_n` (`n ≥ 7`) fixes a point stabilizer `(A_n)_x` pointwise. -/
private theorem aut_eq_one_of_fixes_pointwiseStab_singleton {α : Type*} [Fintype α] [DecidableEq α]
    (h7 : 7 ≤ Fintype.card α) {x : α} {σ : MulAut (alternatingGroup α)}
    (hfix : ∀ g ∈ pointwiseStabAlt ({x} : Finset α), σ g = g) :
    σ = 1 := by
  have hcomm_fixes : ∀ (s : Finset α), 4 ≤ s.card → ∀ (q : Perm α),
      (∀ c : alternatingGroup α, (c : Perm α).support ⊆ s →
        q * (c : Perm α) = (c : Perm α) * q) →
      ∀ u ∈ s, q u = u := by
    intro s hs4 q hq u hu
    by_contra hne
    have hex_vw : ∃ v ∈ s, ∃ w ∈ s, v ≠ u ∧ w ≠ u ∧ v ≠ w ∧ v ≠ q u ∧ w ≠ q u := by
      have hcard : 2 ≤ ((s.erase u).erase (q u)).card := by
        have h1 : (s.erase u).card = s.card - 1 := Finset.card_erase_of_mem hu
        by_cases hqu : q u ∈ s.erase u
        · rw [Finset.card_erase_of_mem hqu, h1]; omega
        · rw [Finset.erase_eq_of_notMem hqu, h1]; omega
      obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp (by omega : 1 <
        ((s.erase u).erase (q u)).card)
      exact ⟨v, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2,
        w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1, hvw,
        (Finset.mem_erase.mp hv).1, (Finset.mem_erase.mp hw).1⟩
    obtain ⟨v, hv, w, hw, hvu, hwu, hvw, hvqu, hwqu⟩ := hex_vw
    let c : alternatingGroup α :=
      ⟨swap u w * swap u v, swap_mul_swap_mem_alt hwu.symm hvu.symm⟩
    have hcsupp : (c : Perm α).support ⊆ s := by
      intro z hz; by_contra hzs
      have hzu : z ≠ u := fun h => hzs (h ▸ hu)
      have hzv : z ≠ v := fun h => hzs (h ▸ hv)
      have hzw : z ≠ w := fun h => hzs (h ▸ hw)
      exact Perm.mem_support.mp hz (by
        simp [c, Perm.mul_apply, swap_apply_of_ne_of_ne hzu hzv,
          swap_apply_of_ne_of_ne hzu hzw])
    have hcomm := congrArg (fun p : Perm α => p u) (hq c hcsupp)
    have hL : (q * (c : Perm α)) u = q v := by
      simp [c, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hvu hvw]
    have hR : ((c : Perm α) * q) u = q u := by
      simp [c, Perm.mul_apply, swap_apply_of_ne_of_ne hne hvqu.symm,
        swap_apply_of_ne_of_ne hne hwqu.symm]
    rw [hL, hR] at hcomm
    exact hvu (q.injective hcomm)
  have hfix3 : ∀ (y z : α) (hy : y ≠ x) (hz : z ≠ x), y ≠ z →
      σ ⟨swap x z * swap x y, swap_mul_swap_mem_alt hz.symm hy.symm⟩ =
      ⟨swap x z * swap x y, swap_mul_swap_mem_alt hz.symm hy.symm⟩ := by
    intro y z hyx hzx hyz
    let h : alternatingGroup α :=
      ⟨swap x z * swap x y, swap_mul_swap_mem_alt hzx.symm hyx.symm⟩
    let s : Finset α := ({x, y, z} : Finset α)ᶜ
    have hs4 : 4 ≤ s.card := by
      have hcard3 : ({x, y, z} : Finset α).card ≤ 3 :=
        (Finset.card_insert_le x {y, z}).trans
          (Nat.succ_le_succ ((Finset.card_insert_le y {z}).trans (by simp)))
      have hsum : ({x, y, z} : Finset α).card + s.card = Fintype.card α :=
        Finset.card_add_card_compl ({x, y, z} : Finset α)
      omega
    have hσh_fixes_s : ∀ u ∈ s, ((σ h : alternatingGroup α) : Perm α) u = u := by
      refine hcomm_fixes s hs4 ((σ h : alternatingGroup α) : Perm α) fun c hcsupp => ?_
      have hc_in : c ∈ pointwiseStabAlt ({x} : Finset α) := by
        rw [mem_pointwiseStabAlt_iff]
        intro w hw; rw [Finset.mem_singleton.mp hw]
        by_contra hne
        exact (Finset.mem_compl.mp (hcsupp (Perm.mem_support.mpr hne))) (Finset.mem_insert_self x _)
      have hcomm_hc : h * c = c * h := by
        apply Subtype.ext; ext w
        simp only [Subgroup.coe_mul, Perm.mul_apply]
        by_cases hws : w ∈ s
        · have hw1 : (h : Perm α) w = w := by
            have hwx : w ≠ x := fun e =>
              (Finset.mem_compl.mp hws) (by rw [e]; exact Finset.mem_insert_self x _)
            have hwy : w ≠ y := fun e => (Finset.mem_compl.mp hws)
              (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
            have hwz : w ≠ z := fun e => (Finset.mem_compl.mp hws) <| by
              rw [e]; exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
            simp [h, Perm.mul_apply, swap_apply_of_ne_of_ne hwx hwy,
              swap_apply_of_ne_of_ne hwx hwz]
          have hcw : (c : Perm α) w ∈ s := by
            by_cases hcfix : (c : Perm α) w = w
            · rwa [hcfix]
            · exact hcsupp (Perm.mem_support.mpr (fun e => hcfix ((c : Perm α).injective e)))
          have hw2 : (h : Perm α) ((c : Perm α) w) = (c : Perm α) w := by
            have hwx : (c : Perm α) w ≠ x := fun e => (Finset.mem_compl.mp hcw)
              (by rw [e]; exact Finset.mem_insert_self x _)
            have hwy : (c : Perm α) w ≠ y := fun e => (Finset.mem_compl.mp hcw)
              (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
            have hwz : (c : Perm α) w ≠ z := fun e => (Finset.mem_compl.mp hcw) <| by
              rw [e]; exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
            simp [h, Perm.mul_apply, swap_apply_of_ne_of_ne hwx hwy,
              swap_apply_of_ne_of_ne hwx hwz]
          rw [hw1, hw2]
        · have hcfix : (c : Perm α) w = w :=
            Perm.notMem_support.mp (fun hm => hws (hcsupp hm))
          have hhw_not : (h : Perm α) w ∉ s := by
            intro hmem
            have hmem' : w ∈ ({x, y, z} : Finset α) := by
              by_contra hnot; exact hws (Finset.mem_compl.mpr hnot)
            have hhw' : (h : Perm α) w ∈ ({x, y, z} : Finset α) := by
              rcases Finset.mem_insert.mp hmem' with rfl | h1
              · simp [h, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hyx hyz]
              · rcases Finset.mem_insert.mp h1 with rfl | h2
                · simp [h, Perm.mul_apply, swap_apply_right, swap_apply_left]
                · rw [Finset.mem_singleton.mp h2]
                  simp [h, Perm.mul_apply, swap_apply_of_ne_of_ne hzx hyz.symm, swap_apply_right]
            exact (Finset.mem_compl.mp hmem) hhw'
          have hcfix2 : (c : Perm α) ((h : Perm α) w) = (h : Perm α) w :=
            Perm.notMem_support.mp (fun hm => hhw_not (hcsupp hm))
          rw [hcfix, hcfix2]
      have hmap := congrArg σ hcomm_hc
      rw [map_mul, map_mul, hfix c hc_in] at hmap
      exact congrArg Subtype.val hmap
    have hσh_in3 : (σ h : alternatingGroup α) = h ∨ (σ h : alternatingGroup α) = h⁻¹ := by
      have hne1 : σ h ≠ 1 := fun e => by
        have h1 : h = 1 := σ.injective (e.trans (map_one σ).symm)
        have : (h : Perm α) x = x := by rw [h1]; rfl
        have : y = x := by
          simpa [h, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hyx hyz] using this
        exact hyx this
      have hmem3 : ∀ u : α, ((σ h : alternatingGroup α) : Perm α) u ∈ ({x, y, z} : Finset α) ↔
          u ∈ ({x, y, z} : Finset α) := by
        intro u
        by_cases hu : u ∈ ({x, y, z} : Finset α)
        · refine ⟨fun _ => hu, fun _ => ?_⟩
          by_contra hnot
          have h1 := hσh_fixes_s (((σ h : alternatingGroup α) : Perm α) u)
            (Finset.mem_compl.mpr hnot)
          have h2 : (((σ h : alternatingGroup α) : Perm α) u) = u :=
            ((σ h : alternatingGroup α) : Perm α).injective h1
          exact hnot (by rw [h2]; exact hu)
        · have h1 := hσh_fixes_s u (Finset.mem_compl.mpr hu)
          simp [h1, hu]
      set q : Perm α := (σ h : alternatingGroup α).1
      have hqx_ne' : q x ≠ x := by
        intro hqx
        have hq_yz : (q y = y ∧ q z = z) ∨ (q y = z ∧ q z = y) := by
          have hy_mem : q y ∈ ({x, y, z} : Finset α) := (hmem3 y).mpr (by simp)
          have hz_mem : q z ∈ ({x, y, z} : Finset α) := (hmem3 z).mpr (by simp)
          have hqy_x : q y ≠ x := fun e => hyx (q.injective (e.trans hqx.symm))
          have hqz_x : q z ≠ x := fun e => hzx (q.injective (e.trans hqx.symm))
          rcases Finset.mem_insert.mp hy_mem with h1 | h1
          · exact absurd h1 hqy_x
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · left; refine ⟨h2, ?_⟩
              rcases Finset.mem_insert.mp hz_mem with h3 | h3
              · exact absurd h3 hqz_x
              · rcases Finset.mem_insert.mp h3 with h4 | h4
                · exact absurd (q.injective (h4.trans h2.symm)) hyz.symm
                · exact Finset.mem_singleton.mp h4
            · right; refine ⟨Finset.mem_singleton.mp h2, ?_⟩
              rcases Finset.mem_insert.mp hz_mem with h3 | h3
              · exact absurd h3 hqz_x
              · rcases Finset.mem_insert.mp h3 with h4 | h4
                · exact h4
                · exact absurd (q.injective ((Finset.mem_singleton.mp h4).trans
                    (Finset.mem_singleton.mp h2).symm)) hyz.symm
        rcases hq_yz with ⟨hqy, hqz⟩ | ⟨hqy, hqz⟩
        · apply hne1; apply Subtype.ext; ext u
          by_cases hu : u ∈ ({x, y, z} : Finset α)
          · rcases Finset.mem_insert.mp hu with rfl | h1
            · exact hqx
            · rcases Finset.mem_insert.mp h1 with rfl | h2
              · exact hqy
              · rw [Finset.mem_singleton.mp h2]; exact hqz
          · exact hσh_fixes_s u (Finset.mem_compl.mpr hu)
        · have hq_swap : q = swap y z := by
            ext u
            by_cases hu : u ∈ ({x, y, z} : Finset α)
            · rcases Finset.mem_insert.mp hu with rfl | h1
              · rw [hqx, swap_apply_of_ne_of_ne hyx.symm hzx.symm]
              · rcases Finset.mem_insert.mp h1 with rfl | h2
                · rw [hqy, swap_apply_left]
                · rw [Finset.mem_singleton.mp h2, hqz, swap_apply_right]
            · rw [hσh_fixes_s u (Finset.mem_compl.mpr hu),
                swap_apply_of_ne_of_ne (fun e => hu (by simp [e])) (fun e => hu (by simp [e]))]
          have hsign := Perm.mem_alternatingGroup.mp (σ h).2
          rw [show (σ h : alternatingGroup α).1 = q from rfl, hq_swap, Perm.sign_swap hyz] at hsign
          exact absurd hsign (by decide)
      have hx_mem : q x ∈ ({x, y, z} : Finset α) := (hmem3 x).mpr (by simp)
      rcases Finset.mem_insert.mp hx_mem with h1 | h1
      · exact absurd h1 hqx_ne'
      · rcases Finset.mem_insert.mp h1 with hqx | hqx
        · left; apply Subtype.ext; ext u
          have hqy_ne_y : q y ≠ y := fun hqy => hyx (q.injective (hqx.trans hqy.symm)).symm
          have hqy : q y = z := by
            rcases Finset.mem_insert.mp ((hmem3 y).mpr (by simp)) with e | h2
            · have hqz : q z = z := by
                rcases Finset.mem_insert.mp ((hmem3 z).mpr (by simp)) with e' | h3
                · exact absurd (q.injective (e'.trans e.symm)) hyz.symm
                · rcases Finset.mem_insert.mp h3 with e' | e'
                  · exact absurd (q.injective (e'.trans hqx.symm)) hzx
                  · exact Finset.mem_singleton.mp e'
              have hswap : q = swap x y := by
                ext w
                by_cases hw : w ∈ ({x, y, z} : Finset α)
                · rcases Finset.mem_insert.mp hw with rfl | h3
                  · rw [hqx, swap_apply_left]
                  · rcases Finset.mem_insert.mp h3 with rfl | h4
                    · rw [e, swap_apply_right]
                    · rw [Finset.mem_singleton.mp h4, hqz, swap_apply_of_ne_of_ne hzx hyz.symm]
                · rw [hσh_fixes_s w (Finset.mem_compl.mpr hw),
                    swap_apply_of_ne_of_ne (fun e' => hw (by simp [e']))
                      (fun e' => hw (by simp [e']))]
              have hs := Perm.mem_alternatingGroup.mp (σ h).2
              rw [show (σ h : alternatingGroup α).1 = q from rfl, hswap,
                Perm.sign_swap hyx.symm] at hs
              exact absurd hs (by decide)
            · rcases Finset.mem_insert.mp h2 with e | e
              · exact absurd e hqy_ne_y
              · exact Finset.mem_singleton.mp e
          have hqz : q z = x := by
            rcases Finset.mem_insert.mp ((hmem3 z).mpr (by simp)) with e | h2
            · exact e
            · rcases Finset.mem_insert.mp h2 with e | e
              · exact absurd (q.injective (e.trans hqx.symm)) hzx
              · exact absurd (q.injective ((Finset.mem_singleton.mp e).trans hqy.symm)) hyz.symm
          change q u = (h : Perm α) u
          by_cases hu : u ∈ ({x, y, z} : Finset α)
          · rcases Finset.mem_insert.mp hu with rfl | h2
            · rw [hqx]; simp [h, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hyx hyz]
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · rw [hqy]; simp [h, Perm.mul_apply, swap_apply_right, swap_apply_left]
              · rw [Finset.mem_singleton.mp h3, hqz]
                simp [h, Perm.mul_apply, swap_apply_of_ne_of_ne hzx hyz.symm, swap_apply_right]
          · have hux : u ≠ x := fun e => hu (by rw [e]; exact Finset.mem_insert_self x _)
            have huy : u ≠ y := fun e => hu (by rw [e]; simp)
            have huz : u ≠ z := fun e => hu (by rw [e]; simp)
            rw [hσh_fixes_s u (Finset.mem_compl.mpr hu)]
            simp [h, Perm.mul_apply, swap_apply_of_ne_of_ne hux huy,
              swap_apply_of_ne_of_ne hux huz]
        · right; have hqx' := Finset.mem_singleton.mp hqx
          apply Subtype.ext; ext u
          have hqz : q z = y := by
            rcases Finset.mem_insert.mp ((hmem3 z).mpr (by simp)) with e | h2
            · have hqy : q y = y := by
                rcases Finset.mem_insert.mp ((hmem3 y).mpr (by simp)) with e' | h3
                · exact absurd (q.injective (e'.trans e.symm)) hyz
                · rcases Finset.mem_insert.mp h3 with e' | e'
                  · exact e'
                  · exact absurd (q.injective ((Finset.mem_singleton.mp e').trans hqx'.symm)) hyx
              have hswap : q = swap x z := by
                ext w
                by_cases hw : w ∈ ({x, y, z} : Finset α)
                · rcases Finset.mem_insert.mp hw with rfl | h3
                  · rw [hqx', swap_apply_left]
                  · rcases Finset.mem_insert.mp h3 with rfl | h4
                    · rw [hqy, swap_apply_of_ne_of_ne hyx hyz]
                    · rw [Finset.mem_singleton.mp h4, e, swap_apply_right]
                · rw [hσh_fixes_s w (Finset.mem_compl.mpr hw),
                    swap_apply_of_ne_of_ne (fun e' => hw (by simp [e']))
                      (fun e' => hw (by simp [e']))]
              have hs := Perm.mem_alternatingGroup.mp (σ h).2
              rw [show (σ h : alternatingGroup α).1 = q from rfl, hswap,
                Perm.sign_swap hzx.symm] at hs
              exact absurd hs (by decide)
            · rcases Finset.mem_insert.mp h2 with e | e
              · exact e
              · exact absurd (q.injective ((Finset.mem_singleton.mp e).trans hqx'.symm)) hzx
          have hqy : q y = x := by
            rcases Finset.mem_insert.mp ((hmem3 y).mpr (by simp)) with e | h2
            · exact e
            · rcases Finset.mem_insert.mp h2 with e | e
              · exact absurd (q.injective (e.trans hqz.symm)) hyz
              · exact absurd (q.injective ((Finset.mem_singleton.mp e).trans hqx'.symm)) hyx
          have hinv : (h⁻¹ : alternatingGroup α).1 = swap x y * swap x z := by
            change (swap x z * swap x y)⁻¹ = _
            simp [mul_inv_rev, swap_inv]
          change q u = (h⁻¹ : alternatingGroup α).1 u
          rw [hinv]
          by_cases hu : u ∈ ({x, y, z} : Finset α)
          · rcases Finset.mem_insert.mp hu with rfl | h2
            · rw [hqx']; simp [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hzx hyz.symm]
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · rw [hqy]; simp [Perm.mul_apply, swap_apply_of_ne_of_ne hyx hyz, swap_apply_right]
              · rw [Finset.mem_singleton.mp h3, hqz]
                simp [Perm.mul_apply, swap_apply_right, swap_apply_left]
          · have hux : u ≠ x := fun e => hu (by rw [e]; exact Finset.mem_insert_self x _)
            have huy : u ≠ y := fun e => hu (by rw [e]; simp)
            have huz : u ≠ z := fun e => hu (by rw [e]; simp)
            rw [hσh_fixes_s u (Finset.mem_compl.mpr hu)]
            simp [Perm.mul_apply, swap_apply_of_ne_of_ne hux huz,
              swap_apply_of_ne_of_ne hux huy]
    rcases hσh_in3 with heq | hne_inv
    · exact heq
    · exfalso
      obtain ⟨w, hw⟩ := Finset.nonempty_of_ne_empty (show s ≠ ∅ by
        intro he; rw [he, Finset.card_empty] at hs4; omega)
      have hwx : w ≠ x := fun e =>
        (Finset.mem_compl.mp hw) (by rw [e]; exact Finset.mem_insert_self x _)
      have hwy : w ≠ y := fun e => (Finset.mem_compl.mp hw)
        (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
      have hwz : w ≠ z := fun e => (Finset.mem_compl.mp hw) <| by
        rw [e]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
      let p : alternatingGroup α :=
        ⟨swap y w * swap y z, swap_mul_swap_mem_alt hwy.symm hyz⟩
      have hp_in : p ∈ pointwiseStabAlt ({x} : Finset α) := by
        rw [mem_pointwiseStabAlt_iff]
        intro u hu; rw [Finset.mem_singleton.mp hu]
        simp [p, Perm.mul_apply, swap_apply_of_ne_of_ne hyx.symm hzx.symm,
          swap_apply_of_ne_of_ne hyx.symm hwx.symm]
      have hsq1 : (h * p) * (h * p) = 1 := by
        apply Subtype.ext; ext u
        have hhp_x : ((h * p : alternatingGroup α) : Perm α) x = y := by
          simp [h, p, Perm.mul_apply, swap_apply_of_ne_of_ne hyx.symm hzx.symm,
            swap_apply_of_ne_of_ne hyx.symm hwx.symm, swap_apply_left,
            swap_apply_of_ne_of_ne hyx hyz]
        have hhp_y : ((h * p : alternatingGroup α) : Perm α) y = x := by
          change (swap x z * swap x y) ((swap y w * swap y z) y) = x
          rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left,
            swap_apply_of_ne_of_ne hyz.symm hwz.symm,
            swap_apply_of_ne_of_ne hzx hyz.symm, swap_apply_right]
        have hhp_z : ((h * p : alternatingGroup α) : Perm α) z = w := by
          change (swap x z * swap x y) ((swap y w * swap y z) z) = w
          rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right, swap_apply_left,
            swap_apply_of_ne_of_ne hwx hwy, swap_apply_of_ne_of_ne hwx hwz]
        have hhp_w : ((h * p : alternatingGroup α) : Perm α) w = z := by
          change (swap x z * swap x y) ((swap y w * swap y z) w) = z
          rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hwy hwz, swap_apply_right,
            swap_apply_right, swap_apply_left]
        simp only [Subgroup.coe_mul, Subgroup.coe_one, Perm.mul_apply, Perm.one_apply]
        by_cases h1 : u = x
        · rw [h1]; simp [show (h : Perm α) ((p : Perm α) x) = y from hhp_x,
            show (h : Perm α) ((p : Perm α) y) = x from hhp_y]
        · by_cases h2 : u = y
          · rw [h2]; simp [show (h : Perm α) ((p : Perm α) y) = x from hhp_y,
              show (h : Perm α) ((p : Perm α) x) = y from hhp_x]
          · by_cases h3 : u = z
            · rw [h3]; simp [show (h : Perm α) ((p : Perm α) z) = w from hhp_z,
                show (h : Perm α) ((p : Perm α) w) = z from hhp_w]
            · by_cases h4 : u = w
              · rw [h4]; simp [show (h : Perm α) ((p : Perm α) w) = z from hhp_w,
                  show (h : Perm α) ((p : Perm α) z) = w from hhp_z]
              · have hpu : (p : Perm α) u = u := by
                  simp [p, Perm.mul_apply, swap_apply_of_ne_of_ne h2 h3,
                    swap_apply_of_ne_of_ne h2 h4]
                have hhu : (h : Perm α) u = u := by
                  simp [h, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2,
                    swap_apply_of_ne_of_ne h1 h3]
                simp [hpu, hhu]
      have hsq_img := congrArg σ hsq1
      rw [map_mul, map_mul, hne_inv, hfix p hp_in, map_one] at hsq_img
      have hval := congrArg (fun g : alternatingGroup α => (g : Perm α) x) hsq_img
      have hinv_p_x : ((h⁻¹ * p : alternatingGroup α) : Perm α) x = z := by
        change (swap x z * swap x y)⁻¹ ((p : Perm α) x) = z
        simp [p, mul_inv_rev, swap_inv, Perm.mul_apply, swap_apply_of_ne_of_ne hyx.symm hzx.symm,
          swap_apply_of_ne_of_ne hyx.symm hwx.symm, swap_apply_left,
          swap_apply_of_ne_of_ne hzx hyz.symm]
      have hinv_p_z : ((h⁻¹ * p : alternatingGroup α) : Perm α) z = w := by
        change (swap x z * swap x y)⁻¹ ((p : Perm α) z) = w
        simp [p, mul_inv_rev, swap_inv, Perm.mul_apply, swap_apply_right, swap_apply_left,
          swap_apply_of_ne_of_ne hwx hwz, swap_apply_of_ne_of_ne hwx hwy]
      have hsq_val : (((h⁻¹ * p) * (h⁻¹ * p) : alternatingGroup α) : Perm α) x = w := by
        simp only [Subgroup.coe_mul, Perm.mul_apply]
        change ((h⁻¹ * p : alternatingGroup α) : Perm α)
          (((h⁻¹ * p : alternatingGroup α) : Perm α) x) = w
        rw [hinv_p_x, hinv_p_z]
      rw [hsq_val] at hval
      exact hwx hval
  have hfix_all : Subgroup.closure {g : alternatingGroup α | Perm.IsThreeCycle (g : Perm α)} ≤
      { carrier := {g : alternatingGroup α | σ g = g}
        one_mem' := map_one σ
        mul_mem' := fun {a b} (ha : σ a = a) (hb : σ b = b) => by
          change σ (a * b) = a * b; rw [map_mul, ha, hb]
        inv_mem' := fun {a} (ha : σ a = a) => by
          change σ a⁻¹ = a⁻¹; rw [map_inv, ha] } := by
    rw [Subgroup.closure_le]
    intro g hg
    change σ g = g
    by_cases hgx : (g : Perm α) x = x
    · exact hfix g (mem_pointwiseStabAlt_iff.mpr fun u hu => by
        rw [Finset.mem_singleton.mp hu]; exact hgx)
    · let y := (g : Perm α) x
      let z := (g : Perm α) y
      have hyx : y ≠ x := hgx
      have hzy : z ≠ y := fun e => hyx ((g : Perm α).injective e)
      have hzx : z ≠ x := by
        intro e
        have h3 : ((g : Perm α) ^ 3) x = x := by rw [← hg.orderOf, pow_orderOf_eq_one]; rfl
        have h1 : (g : Perm α) x = x := by
          have : ((g : Perm α) ^ 3) x = (g : Perm α) ((g : Perm α) ((g : Perm α) x)) := by
            simp [pow_succ, Perm.mul_apply]
          rw [this] at h3
          change (g : Perm α) z = x at h3
          rw [e] at h3; exact h3
        exact hyx h1
      have hg_eq : g = ⟨swap x z * swap x y, swap_mul_swap_mem_alt hzx.symm hyx.symm⟩ := by
        apply Subtype.ext
        have h3 : ((g : Perm α) ^ 3) x = x := by rw [← hg.orderOf, pow_orderOf_eq_one]; rfl
        have hgz : (g : Perm α) z = x := by simpa [pow_succ, sq, Perm.mul_apply, y, z] using h3
        have hsupp : (g : Perm α).support = {x, y, z} := by
          have hsub : ({x, y, z} : Finset α) ⊆ (g : Perm α).support := by
            intro u hu; rw [Perm.mem_support]
            rcases Finset.mem_insert.mp hu with rfl | h1
            · exact hyx
            · rcases Finset.mem_insert.mp h1 with rfl | h2
              · exact hzy
              · rw [Finset.mem_singleton.mp h2, hgz]; exact hzx.symm
          have hcard3 : ({x, y, z} : Finset α).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hzy.symm]
            · simp [hyx.symm, hzx.symm]
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hg.card_support]; omega)).symm
        ext u
        by_cases h1 : u = x
        · subst h1; simp [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hyx hzy.symm, y]
        · by_cases h2 : u = y
          · subst h2; simp [Perm.mul_apply, swap_apply_right, swap_apply_left, z]
          · by_cases h3 : u = z
            · subst h3; rw [hgz, Perm.mul_apply, swap_apply_of_ne_of_ne hzx hzy, swap_apply_right]
            · have hunot : u ∉ (g : Perm α).support := by rw [hsupp]; simp [h1, h2, h3]
              rw [Perm.notMem_support.mp hunot, Perm.mul_apply,
                swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h1 h3]
      rw [hg_eq]
      exact hfix3 y z hyx hzx hzy.symm
  rw [alternatingGroup.closure_isThreeCycles_eq_top] at hfix_all
  apply MulEquiv.ext
  intro g
  exact hfix_all (Subgroup.mem_top g)

/-- For `n ≥ 10` and any group `H`, if `Λ_{A_n, H} ≠ 0`, then
`Λ_{A_n, H} = 1 / n` or `Λ_{A_n, H} = 1 / choose n 2`. -/
theorem homMaxAgreement_alternating_eq_of_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    (h10 : 10 ≤ Fintype.card α) (H : Type*) [Group H]
    (hne : homMaxAgreement (alternatingGroup α) H ≠ 0) :
    homMaxAgreement (alternatingGroup α) H = 1 / (Fintype.card α : ℝ) ∨
      homMaxAgreement (alternatingGroup α) H = 1 / ((Fintype.card α).choose 2 : ℝ) := by
  have : IsSimpleGroup (alternatingGroup α) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card]; omega)
  have hge : 1 / ((Fintype.card α).choose 2 : ℝ) ≤ homMaxAgreement (alternatingGroup α) H := by
    have h1 := inv_choose_two_le_homMaxAgreement_alternating (α := α) (by omega)
    have h2 : minMaxAgreement (alternatingGroup α) ≤ homMaxAgreement (alternatingGroup α) H :=
      minMaxAgreement_le_homMaxAgreement H hne
    rw [isSimpleGroup_minMaxAgreement_eq] at h2
    exact h1.trans h2
  have hle : homMaxAgreement (alternatingGroup α) H ≤ 1 / (Fintype.card α : ℝ) :=
    homMaxAgreement_alternating_le_inv_card (by omega) H
  by_cases hEq2 : homMaxAgreement (alternatingGroup α) H = 1 / ((Fintype.card α).choose 2 : ℝ)
  · exact Or.inr hEq2
  · left
    have hgt : 1 / ((Fintype.card α).choose 2 : ℝ) < homMaxAgreement (alternatingGroup α) H :=
      lt_of_le_of_ne hge (Ne.symm hEq2)
    rw [← codeMaxAgreement_homCode_eq] at hgt ⊢
    have hnt : (homCode (alternatingGroup α) H).Nontrivial := by
      by_contra hsub
      rw [Set.not_nontrivial_iff] at hsub
      have h0 := codeMaxAgreement_eq_zero_of_subsingleton hsub
      rw [codeMaxAgreement_homCode_eq] at h0
      exact hne h0
    obtain ⟨_, ⟨φ, rfl⟩, _, ⟨ψ, rfl⟩, hne', hmax⟩ := exists_agreement_eq_codeMaxAgreement hnt
    have hne'' : φ ≠ ψ := fun h => hne' (by rw [h])
    obtain ⟨K, hK, hagr⟩ := homMaxAgreement_le_max_proper_subgroup_density φ ψ hne''
    rw [← hmax, hagr, density_subgroup] at hgt ⊢
    have hidx_lt : K.index < (Fintype.card α).choose 2 := by
      have hKpos : (0 : ℝ) < K.index := by
        have hmul := Subgroup.index_mul_card K
        by_contra hle0
        have h0' : K.index = 0 := Nat.eq_zero_of_le_zero (not_lt.mp (by exact_mod_cast hle0))
        rw [h0', zero_mul] at hmul
        exact Fintype.card_ne_zero (Nat.card_eq_fintype_card.symm.trans hmul.symm)
      have hch_pos : (0 : ℝ) < (Fintype.card α).choose 2 := by
        have : 10 ≤ (Fintype.card α).choose 2 :=
          (show 10 = Nat.choose 5 2 by decide) ▸ Nat.choose_le_choose 2 (by omega)
        exact_mod_cast (by omega : 0 < (Fintype.card α).choose 2)
      exact_mod_cast (one_div_lt_one_div hch_pos hKpos).mp hgt
    obtain ⟨Δ, hΔlt, hle1, hle2⟩ :=
      jordanLiebeck_alternating_large_subgroup h10 (r := 2) (by omega) (by omega) hidx_lt
    have hΔ1 : Δ.card = 1 := by
      by_contra hne1
      have hΔ0 : Δ = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hΔ0
      exact hK (eq_top_iff.mpr fun g _ => hle1 (by simp))
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hΔ1
    have hKeq : K = pointwiseStabAlt ({x} : Finset α) := by
      refine le_antisymm ?_ hle1
      intro g hg
      exact mem_pointwiseStabAlt_iff.mpr fun u hu =>
        (Finset.mem_singleton.mp (mem_setwiseStabAlt_iff.mp (hle2 hg) u hu)).trans
          (Finset.mem_singleton.mp hu).symm
    rw [hKeq, index_pointwiseStabAlt ({x} : Finset α) (by
      have := Finset.card_add_card_compl ({x} : Finset α); simp at this; omega)]
    simp

/-- Exact self-agreement of `A_n`: `Λ_{A_n, A_n} = 1 / choose n 2` for `n ≥ 10`. -/
theorem homMaxAgreement_alternating_self_eq {α : Type*} [Fintype α] [DecidableEq α]
    (h10 : 10 ≤ Fintype.card α) :
    homMaxAgreement (alternatingGroup α) (alternatingGroup α) =
      1 / ((Fintype.card α).choose 2 : ℝ) := by
  have : IsSimpleGroup (alternatingGroup α) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card]; omega)
  have hcard : 2 < Fintype.card (alternatingGroup α) := by
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rw [card_alternatingGroup]
    have h10f : (10 : ℕ).factorial / 2 ≤ (Fintype.card α).factorial / 2 :=
      Nat.div_le_div_right (Nat.factorial_le h10)
    have : 2 < (10 : ℕ).factorial / 2 := by decide
    omega
  have hpos : homMaxAgreement (alternatingGroup α) (alternatingGroup α) ≠ 0 :=
    (homMaxAgreement_self_pos (by omega)).ne'
  rcases homMaxAgreement_alternating_eq_of_ne_zero h10 (alternatingGroup α) hpos with h1n | hch
  · exfalso
    rw [isSimpleGroup_homMaxAgreement_self_eq_max_aut_fixed _ hcard] at h1n
    set S : Set ℝ := {r : ℝ | ∃ σ : MulAut (alternatingGroup α), σ ≠ 1 ∧
      density {x : alternatingGroup α | σ x = x} = r}
    have hSfin : S.Finite := by
      have hsub : S ⊆ (fun k : ℕ => (k : ℝ) / (Fintype.card (alternatingGroup α) : ℝ)) ''
          Set.Iic (Fintype.card (alternatingGroup α)) := by
        rintro r ⟨σ, -, rfl⟩
        exact ⟨{x | σ x = x}.ncard,
          (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp [Set.ncard_univ]), rfl⟩
      exact ((Set.finite_Iic _).image _).subset hsub
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at h1n
      have : (0 : ℝ) < 1 / (Fintype.card α : ℝ) := by positivity
      linarith
    obtain ⟨r, hr_mem, hmax⟩ := hSfin.toFinset.exists_max_image id (by simpa using hSne)
    have hr : r ∈ S := hSfin.mem_toFinset.mp hr_mem
    have hsup : sSup S = r := le_antisymm
      (csSup_le hSne fun x hx => hmax x (hSfin.mem_toFinset.mpr hx))
      (le_csSup hSfin.bddAbove hr)
    rw [hsup] at h1n
    obtain ⟨σ, hσ, hdens⟩ := hr
    let K : Subgroup (alternatingGroup α) :=
      { carrier := {x | σ x = x}
        one_mem' := map_one σ
        mul_mem' := fun {a b} (ha : σ a = a) (hb : σ b = b) => by
          change σ (a * b) = a * b; rw [map_mul, ha, hb]
        inv_mem' := fun {a} (ha : σ a = a) => by
          change σ a⁻¹ = a⁻¹; rw [map_inv, ha] }
    have hKidx : K.index = Fintype.card α := by
      have hdens' : 1 / (K.index : ℝ) = 1 / (Fintype.card α : ℝ) := by
        rw [← density_subgroup K, ← h1n]; exact hdens
      have hKpos : (0 : ℝ) < K.index := by
        have hmul := Subgroup.index_mul_card K
        by_contra hle0
        have h0' : K.index = 0 := Nat.eq_zero_of_le_zero (not_lt.mp (by exact_mod_cast hle0))
        rw [h0', zero_mul] at hmul
        exact Fintype.card_ne_zero (Nat.card_eq_fintype_card.symm.trans hmul.symm)
      have hαpos : (0 : ℝ) < Fintype.card α := by positivity
      have h1 : (K.index : ℝ) = (Fintype.card α : ℝ) := by
        field_simp [hKpos.ne', hαpos.ne'] at hdens'
        linarith
      exact_mod_cast h1
    have hidx_lt : K.index < (Fintype.card α).choose 2 := by
      rw [hKidx]
      have h4 : 4 * Fintype.card α < Fintype.card α * (Fintype.card α - 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h10
        rw [hm, show 10 + m - 1 = 9 + m by omega]
        nlinarith
      rw [Nat.choose_two_right]
      omega
    obtain ⟨Δ, hΔlt, hle1, _⟩ :=
      jordanLiebeck_alternating_large_subgroup h10 (r := 2) (by omega) (by omega) hidx_lt
    have hΔ1 : Δ.card = 1 := by
      by_contra hne1
      have hΔ0 : Δ = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hΔ0
      have hKtop : K = ⊤ := eq_top_iff.mpr fun g _ => hle1 (by simp)
      rw [hKtop, Subgroup.index_top] at hKidx
      omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hΔ1
    exact hσ (aut_eq_one_of_fixes_pointwiseStab_singleton (by omega) fun g hg => hle1 hg)
  · exact hch

/-- Exact codomain-independent minimum agreement `Λ_{A_n}^* = 1 / choose n 2` for `n ≥ 10`. -/
theorem minMaxAgreement_alternating_eq {α : Type*} [Fintype α] [DecidableEq α]
    (h10 : 10 ≤ Fintype.card α) :
    minMaxAgreement (alternatingGroup α) = 1 / ((Fintype.card α).choose 2 : ℝ) := by
  have : IsSimpleGroup (alternatingGroup α) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card]; omega)
  rw [isSimpleGroup_minMaxAgreement_eq, homMaxAgreement_alternating_self_eq h10]

end PaperLib.GroupTheory
