module

public import PaperLib.Combinatorics.SetFamily.ErdosMatching

import PaperLib.Combinatorics.SetFamily.ErdosKoRado
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.KatonaCircle
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Frankl's Matching Bound for Uniform Set Families

This module proves Frankl's upper bound on the cardinality of a `k`-uniform set family avoiding
`s` pairwise disjoint sets (equivalently `setMatchingNum ℱ < s`) whenever
`k * s ≤ Fintype.card X`, together with its `setMatchingNum ≤ s` and extremal
`erdosMatchingExtremal n k s` corollaries and sharpness witnesses:

1. **Frankl's matching bound**: whenever `1 ≤ k`, `1 ≤ s`, `k * s ≤ Fintype.card X`,
   `(ℱ : Set (Finset X)).Sized k`, and `setMatchingNum ℱ < s`, we have
   `#ℱ ≤ (s - 1) * (Fintype.card X - 1).choose (k - 1)`
   (`Finset.card_le_mul_choose_pred_of_setMatchingNum_lt`).
2. **Closed-matching and extremal forms**: replacing `< s` by `≤ s` under
   `k * (s + 1) ≤ Fintype.card X` yields
   `#ℱ ≤ s * (Fintype.card X - 1).choose (k - 1)`
   (`Finset.card_le_mul_choose_pred_of_setMatchingNum_le`) and
   `erdosMatchingExtremal n k s ≤ s * (n - 1).choose (k - 1)`
   (`Finset.erdosMatchingExtremal_le_mul_choose_pred`).
3. **Nontrivial sharpness and boundary witnesses**: equality at `(k, n, s) = (1, 4, 3)`, a
   strictly sub-extremal nontrivial `2`-uniform witness at `(k, n, s) = (2, 6, 3)`, and boundary
   violation of the bound when `n = 5 < 2 * 3`
   (`Finset.exists_nontrivial_franklMatching_sharpness_witnesses`).

## Main declarations

- `Finset.card_le_mul_choose_pred_of_setMatchingNum_lt`
- `Finset.card_le_mul_choose_pred_of_setMatchingNum_le`
- `Finset.erdosMatchingExtremal_le_mul_choose_pred`
- `Finset.exists_nontrivial_franklMatching_sharpness_witnesses`
-/

public section

open scoped Nat

namespace Finset

open PaperLib.Finset

section KatonaCycleBase

private lemma add_mod_eq_ite_of_lt_self {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hlt : a + b - n < n := by omega
    conv_lhs => rw [show a + b = a + b - n + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private lemma eq_of_add_mod_eq_of_lt {n j u₁ u₂ : ℕ} (hj : j < n) (hu₁ : u₁ < n) (hu₂ : u₂ < n)
    (heq : (j + u₁) % n = (j + u₂) % n) : u₁ = u₂ := by
  rw [add_mod_eq_ite_of_lt_self hj hu₁, add_mod_eq_ite_of_lt_self hj hu₂] at heq
  split_ifs at heq <;> omega

private lemma card_filter_finCyclicArc_le_of_setMatchingNum_lt {n k s : ℕ}
    (hk : 1 ≤ k) (hs : 1 ≤ s) (hn : n = k * s)
    {𝒞 : Finset (Finset (Fin n))} (hm : setMatchingNum 𝒞 < s) :
    #(Finset.univ.filter (fun a : Fin n ↦ finCyclicArc n k a ∈ 𝒞)) ≤ k * (s - 1) := by
  subst hn
  let e : Fin k × Fin s ≃ Fin (k * s) :=
    { toFun := fun p ↦ ⟨p.1.val + p.2.val * k, by
        calc p.1.val + p.2.val * k < k + p.2.val * k := Nat.add_lt_add_right p.1.isLt _
          _ = (p.2.val + 1) * k := by ring
          _ ≤ s * k := Nat.mul_le_mul_right k p.2.isLt
          _ = k * s := Nat.mul_comm s k⟩
      invFun := fun a ↦ (⟨a.val % k, Nat.mod_lt _ hk⟩, ⟨a.val / k, Nat.div_lt_of_lt_mul a.isLt⟩)
      left_inv := fun p ↦ by
        ext
        · change (p.1.val + p.2.val * k) % k = p.1.val
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
        · change (p.1.val + p.2.val * k) / k = p.2.val
          rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt p.1.isLt, Nat.zero_add]
      right_inv := fun a ↦ by
        ext
        change a.val % k + a.val / k * k = a.val
        rw [Nat.mul_comm (a.val / k) k, Nat.mod_add_div] }
  have hcard_bij :
      #(Finset.univ.filter (fun a : Fin (k * s) ↦ finCyclicArc (k * s) k a ∈ 𝒞)) =
        #(Finset.univ.filter (fun p : Fin k × Fin s ↦ finCyclicArc (k * s) k (e p) ∈ 𝒞)) := by
    refine Finset.card_nbij' (fun a ↦ e.symm a) (fun p ↦ e p) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simpa using ha
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro a _; exact e.apply_symm_apply a
    · intro p _; exact e.symm_apply_apply p
  have hsum_eq :
      #(Finset.univ.filter (fun p : Fin k × Fin s ↦ finCyclicArc (k * s) k (e p) ∈ 𝒞)) =
        ∑ j : Fin k, #(Finset.univ.filter (fun i : Fin s ↦
          finCyclicArc (k * s) k (e (j, i)) ∈ 𝒞)) := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_filter]
  rw [hcard_bij, hsum_eq]
  have hks_pos : k ≤ k * s := Nat.le_mul_of_pos_right k hs
  calc ∑ j : Fin k,
          #(Finset.univ.filter (fun i : Fin s ↦ finCyclicArc (k * s) k (e (j, i)) ∈ 𝒞))
      ≤ ∑ _j : Fin k, (s - 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hdisj : ∀ {i₁ i₂ : Fin s}, i₁ ≠ i₂ →
            Disjoint (finCyclicArc (k * s) k (e (j, i₁)))
              (finCyclicArc (k * s) k (e (j, i₂))) := by
          intro i₁ i₂ hne
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨t₁, ht₁⟩ := mem_finCyclicArc.mp hx₁
          obtain ⟨t₂, ht₂⟩ := mem_finCyclicArc.mp hx₂
          have hu₁ : i₁.val * k + t₁.val < k * s := by
            calc i₁.val * k + t₁.val < i₁.val * k + k := Nat.add_lt_add_left t₁.isLt _
              _ = (i₁.val + 1) * k := by ring
              _ ≤ s * k := Nat.mul_le_mul_right k i₁.isLt
              _ = k * s := Nat.mul_comm s k
          have hu₂ : i₂.val * k + t₂.val < k * s := by
            calc i₂.val * k + t₂.val < i₂.val * k + k := Nat.add_lt_add_left t₂.isLt _
              _ = (i₂.val + 1) * k := by ring
              _ ≤ s * k := Nat.mul_le_mul_right k i₂.isLt
              _ = k * s := Nat.mul_comm s k
          have hj : j.val < k * s := j.isLt.trans_le hks_pos
          have hmod : (j.val + (i₁.val * k + t₁.val)) % (k * s) =
              (j.val + (i₂.val * k + t₂.val)) % (k * s) := by
            have h1 : (e (j, i₁)).val + t₁.val = j.val + (i₁.val * k + t₁.val) := by
              change j.val + i₁.val * k + t₁.val = _
              ring
            have h2 : (e (j, i₂)).val + t₂.val = j.val + (i₂.val * k + t₂.val) := by
              change j.val + i₂.val * k + t₂.val = _
              ring
            rw [← h1, ← h2, ht₁, ht₂]
          have hueq := eq_of_add_mod_eq_of_lt hj hu₁ hu₂ hmod
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have hmul : (i₁.val + 1) * k ≤ i₂.val * k := Nat.mul_le_mul_right k hlt
            have hstep : i₁.val * k + k ≤ i₁.val * k + t₁.val := by
              calc i₁.val * k + k = (i₁.val + 1) * k := by ring
                _ ≤ i₂.val * k := hmul
                _ ≤ i₂.val * k + t₂.val := Nat.le_add_right _ _
                _ = i₁.val * k + t₁.val := hueq.symm
            omega
          · have hmul : (i₂.val + 1) * k ≤ i₁.val * k := Nat.mul_le_mul_right k hlt
            have hstep : i₂.val * k + k ≤ i₂.val * k + t₂.val := by
              calc i₂.val * k + k = (i₂.val + 1) * k := by ring
                _ ≤ i₁.val * k := hmul
                _ ≤ i₁.val * k + t₁.val := Nat.le_add_right _ _
                _ = i₂.val * k + t₂.val := hueq
            omega
        have hinj : Function.Injective (fun i : Fin s ↦ finCyclicArc (k * s) k (e (j, i))) := by
          intro i₁ i₂ heq
          by_contra hne
          have hcard := card_finCyclicArc hks_pos (e (j, i₁))
          have h0 : finCyclicArc (k * s) k (e (j, i₁)) = ∅ := by
            have hd := hdisj hne
            dsimp only at heq
            rw [heq] at hd
            rw [heq]
            exact _root_.disjoint_self.mp hd
          rw [h0, Finset.card_empty] at hcard
          omega
        let S := Finset.univ.filter (fun i : Fin s ↦ finCyclicArc (k * s) k (e (j, i)) ∈ 𝒞)
        let M := S.image (fun i : Fin s ↦ finCyclicArc (k * s) k (e (j, i)))
        have hM : IsSetMatching M 𝒞 := by
          rw [isSetMatching_iff]
          refine ⟨?_, ?_⟩
          · intro A hA
            rw [Finset.mem_image] at hA
            obtain ⟨i, hiS, rfl⟩ := hA
            exact (Finset.mem_filter.mp hiS).2
          · intro A hA B hB hAB
            rw [Finset.mem_image] at hA hB
            obtain ⟨i₁, _, rfl⟩ := hA
            obtain ⟨i₂, _, rfl⟩ := hB
            exact hdisj (fun h ↦ hAB (by rw [h]))
        have hlt : #S < s := by
          calc #S = #M := (Finset.card_image_of_injective S hinj).symm
            _ ≤ setMatchingNum 𝒞 := le_setMatchingNum_of_isSetMatching hM
            _ < s := hm
        change #S ≤ s - 1
        omega
    _ = k * (s - 1) := by simp

private lemma mem_map_equiv_toEmb {α β : Type*} {s : Finset α} (e : α ≃ β) {y : β} :
    y ∈ s.map e.toEmbedding ↔ e.symm y ∈ s := by
  rw [Finset.mem_map]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma card_filter_map_finCyclicArc_eq_local {X : Type*} [Fintype X] [DecidableEq X]
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ Fintype.card X) {A : Finset X} (hA : #A = r)
    (a : Fin (Fintype.card X)) :
    #(Finset.univ.filter (fun σ : Numbering X ↦
        (finCyclicArc (Fintype.card X) r a).map σ.symm.toEmbedding = A)) =
      r ! * (Fintype.card X - r)! := by
  have hn : 0 < Fintype.card X := by omega
  let shiftPerm : Numbering X ≃ Numbering X :=
    { toFun := fun π ↦ π.trans (finCyclicShift a)
      invFun := fun σ ↦ σ.trans (finCyclicShift a).symm
      left_inv := fun π ↦ by ext x; simp
      right_inv := fun σ ↦ by ext x; simp }
  have ha_arc : finCyclicArc (Fintype.card X) r a =
      (finCyclicArc (Fintype.card X) r ⟨0, hn⟩).map (finCyclicShift a).toEmbedding := by
    rw [map_finCyclicShift_finCyclicArc, finCyclicShift_apply_zero hn a]
  have hmem_arc : ∀ (σ : Numbering X) (x : X),
      x ∈ (finCyclicArc (Fintype.card X) r a).map σ.symm.toEmbedding ↔
        ((shiftPerm.symm σ) x).val < r := by
    intro σ x
    rw [ha_arc, mem_map_equiv_toEmb, mem_map_equiv_toEmb,
      finCyclicArc_zero_left hn hrn, Finset.mem_filter]
    simp [shiftPerm]
  have hmap_eq : (Numbering.prefixed A).map shiftPerm.toEmbedding =
      Finset.univ.filter (fun σ : Numbering X ↦
        (finCyclicArc (Fintype.card X) r a).map σ.symm.toEmbedding = A) := by
    ext σ
    rw [mem_map_equiv_toEmb, Numbering.mem_prefixed, Finset.mem_filter]
    simp only [Numbering.IsPrefix, Finset.mem_univ, true_and, Finset.ext_iff, hmem_arc, hA]
    exact forall_congr' fun _ ↦ iff_comm
  rw [← hmap_eq, Finset.card_map, Numbering.card_prefixed, hA]

private lemma card_le_mul_choose_pred_of_eq_mul {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    {ℱ : Finset (Finset (Fin (k * s)))}
    (hsz : (ℱ : Set (Finset (Fin (k * s)))).Sized k)
    (hm : setMatchingNum ℱ < s) :
    #ℱ ≤ (s - 1) * (k * s - 1).choose (k - 1) := by
  let n := Fintype.card (Fin (k * s))
  have hn : n = k * s := Fintype.card_fin (k * s)
  have hkn : k ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right k hs
  have hnpos : 0 < n := by omega
  have hupper : (∑ σ : Numbering (Fin (k * s)),
      #(Finset.univ.filter (fun a : Fin n ↦
        (finCyclicArc n k a).map σ.symm.toEmbedding ∈ ℱ))) ≤ n ! * (k * (s - 1)) := by
    calc (∑ σ : Numbering (Fin (k * s)),
          #(Finset.univ.filter (fun a : Fin n ↦
            (finCyclicArc n k a).map σ.symm.toEmbedding ∈ ℱ)))
        ≤ ∑ _σ : Numbering (Fin (k * s)), (k * (s - 1)) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          let 𝒞σ : Finset (Finset (Fin n)) := ℱ.image (Finset.map σ.toEmbedding)
          have hmσ : setMatchingNum 𝒞σ < s := by
            rwa [setMatchingNum_image_equiv]
          have hfilter :
              Finset.univ.filter (fun a : Fin n ↦
                (finCyclicArc n k a).map σ.symm.toEmbedding ∈ ℱ) =
              Finset.univ.filter (fun a : Fin n ↦ finCyclicArc n k a ∈ 𝒞σ) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, 𝒞σ, Finset.mem_image]
            constructor
            · intro hmem
              refine ⟨(finCyclicArc n k a).map σ.symm.toEmbedding, hmem, ?_⟩
              rw [Finset.map_map]
              simp
            · rintro ⟨A, hA, hmap⟩
              have hEq : (finCyclicArc n k a).map σ.symm.toEmbedding = A := by
                rw [← hmap, Finset.map_map]
                simp
              exact hEq ▸ hA
          rw [hfilter]
          exact card_filter_finCyclicArc_le_of_setMatchingNum_lt hk hs hn hmσ
      _ = n ! * (k * (s - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_numbering, Nat.nsmul_eq_mul]
  have hexact : (∑ σ : Numbering (Fin (k * s)),
      #(Finset.univ.filter (fun a : Fin n ↦
        (finCyclicArc n k a).map σ.symm.toEmbedding ∈ ℱ))) =
      #ℱ * n * (k ! * (n - k)!) := by
    have hrewrite : ∀ σ : Numbering (Fin (k * s)),
        #(Finset.univ.filter (fun a : Fin n ↦
          (finCyclicArc n k a).map σ.symm.toEmbedding ∈ ℱ)) =
        ∑ a : Fin n, ∑ A ∈ ℱ,
          if (finCyclicArc n k a).map σ.symm.toEmbedding = A then 1 else 0 := by
      intro σ
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact (Finset.sum_ite_eq ℱ ((finCyclicArc n k a).map σ.symm.toEmbedding)
        (fun _ ↦ 1)).symm
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    calc (∑ a : Fin n, ∑ σ : Numbering (Fin (k * s)), ∑ A ∈ ℱ,
            if (finCyclicArc n k a).map σ.symm.toEmbedding = A then 1 else 0)
        = ∑ a : Fin n, ∑ A ∈ ℱ,
            #(Finset.univ.filter (fun σ : Numbering (Fin (k * s)) ↦
              (finCyclicArc n k a).map σ.symm.toEmbedding = A)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ _a : Fin n, ∑ _A ∈ ℱ, (k ! * (n - k)!) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun A hA ↦ ?_
          exact card_filter_map_finCyclicArc_eq_local hk hkn (hsz hA) a
      _ = #ℱ * n * (k ! * (n - k)!) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
          ac_rfl
  rw [hexact, ← Nat.choose_mul_factorial_mul_factorial hkn] at hupper
  have hfac : 0 < k ! * (n - k)! := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
  have hmul_choose : #ℱ * n ≤ n.choose k * (k * (s - 1)) := by
    refine Nat.le_of_mul_le_mul_right ?_ hfac
    calc #ℱ * n * (k ! * (n - k)!) ≤ n.choose k * k ! * (n - k)! * (k * (s - 1)) := hupper
      _ = n.choose k * (k * (s - 1)) * (k ! * (n - k)!) := by ac_rfl
  have habs := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel hnpos, Nat.sub_add_cancel hk] at habs
  have hfin : #ℱ * n ≤ (s - 1) * (n - 1).choose (k - 1) * n := by
    calc #ℱ * n ≤ n.choose k * (k * (s - 1)) := hmul_choose
      _ = (n.choose k * k) * (s - 1) := by ring
      _ = (n * (n - 1).choose (k - 1)) * (s - 1) := by rw [habs]
      _ = (s - 1) * (n - 1).choose (k - 1) * n := by ring
  have hle := Nat.le_of_mul_le_mul_right hfin hnpos
  simpa [hn] using hle

end KatonaCycleBase

section ShiftingReduction

private def shiftSet {α : Type*} [DecidableEq α] (i j : α) (F : Finset α) : Finset α :=
  if i ∉ F ∧ j ∈ F then insert i (F.erase j) else F

private lemma shiftSet_of_mem {α : Type*} [DecidableEq α] {i j : α} {F : Finset α}
    (hi : i ∉ F) (hj : j ∈ F) : shiftSet i j F = insert i (F.erase j) := by
  simp [shiftSet, hi, hj]

private def shiftFamily {α : Type*} [DecidableEq α] (i j : α) (ℱ : Finset (Finset α)) :
    Finset (Finset α) :=
  ℱ.image (fun F ↦ if shiftSet i j F ∈ ℱ then F else shiftSet i j F)

private lemma shiftSet_ne_self_iff {α : Type*} [DecidableEq α] {i j : α} {F : Finset α} :
    shiftSet i j F ≠ F ↔ i ∉ F ∧ j ∈ F := by
  rw [shiftSet]
  split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ heq ↦ h.1 ?_⟩
    rw [← heq]
    exact Finset.mem_insert_self i _
  · exact ⟨fun hne ↦ (hne rfl).elim, fun hh ↦ (h hh).elim⟩

private lemma card_shiftSet {α : Type*} [DecidableEq α] (i j : α) (F : Finset α) :
    #(shiftSet i j F) = #F := by
  rw [shiftSet]
  split_ifs with h
  · have hi_not : i ∉ F.erase j := mt Finset.mem_of_mem_erase h.1
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem h.2]
    have hpos : 1 ≤ #F := Finset.card_pos.mpr ⟨j, h.2⟩
    omega
  · rfl

private lemma shiftFamily_map_injOn {α : Type*} [DecidableEq α] (i j : α)
    (ℱ : Finset (Finset α)) :
    Set.InjOn (fun F ↦ if shiftSet i j F ∈ ℱ then F else shiftSet i j F) ℱ := by
  intro A hA B hB hEq
  dsimp only at hEq
  by_cases hSA : shiftSet i j A ∈ ℱ <;> by_cases hSB : shiftSet i j B ∈ ℱ
  · simpa [hSA, hSB] using hEq
  · simp only [hSA, ↓reduceIte, hSB] at hEq
    exact (hSB (hEq ▸ hA)).elim
  · simp only [hSA, ↓reduceIte, hSB] at hEq
    exact (hSA (hEq.symm ▸ hB)).elim
  · simp only [hSA, ↓reduceIte, hSB] at hEq
    have hAne : shiftSet i j A ≠ A := fun heq ↦ hSA (by rw [heq]; exact hA)
    have hBne : shiftSet i j B ≠ B := fun heq ↦ hSB (by rw [heq]; exact hB)
    have hAcond : i ∉ A ∧ j ∈ A := shiftSet_ne_self_iff.mp hAne
    have hBcond : i ∉ B ∧ j ∈ B := shiftSet_ne_self_iff.mp hBne
    rw [shiftSet_of_mem hAcond.1 hAcond.2, shiftSet_of_mem hBcond.1 hBcond.2] at hEq
    have hErase : A.erase j = B.erase j := by
      have h1 := congrArg (fun S : Finset α ↦ S.erase i) hEq
      rwa [Finset.erase_insert (mt Finset.mem_of_mem_erase hAcond.1),
        Finset.erase_insert (mt Finset.mem_of_mem_erase hBcond.1)] at h1
    have hIns := congrArg (insert j) hErase
    rwa [Finset.insert_erase hAcond.2, Finset.insert_erase hBcond.2] at hIns

private lemma card_shiftFamily {α : Type*} [DecidableEq α] (i j : α) (ℱ : Finset (Finset α)) :
    #(shiftFamily i j ℱ) = #ℱ :=
  Finset.card_image_of_injOn (shiftFamily_map_injOn i j ℱ)

private lemma sized_shiftFamily {α : Type*} [DecidableEq α] {k : ℕ} (i j : α)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) :
    (shiftFamily i j ℱ : Set (Finset α)).Sized k := by
  intro B hB
  rw [Finset.mem_coe, shiftFamily, Finset.mem_image] at hB
  obtain ⟨A, hA, rfl⟩ := hB
  split_ifs
  · exact hsz hA
  · rw [card_shiftSet]
    exact hsz hA

private lemma mem_shiftFamily_shiftSet {α : Type*} [DecidableEq α] {i j : α}
    {ℱ : Finset (Finset α)} (hfix : shiftFamily i j ℱ = ℱ) {A : Finset α} (hA : A ∈ ℱ) :
    shiftSet i j A ∈ ℱ := by
  by_contra hnot
  have him : (if shiftSet i j A ∈ ℱ then A else shiftSet i j A) ∈ shiftFamily i j ℱ :=
    Finset.mem_image.mpr ⟨A, hA, rfl⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), hfix] at him
  exact hnot him

private lemma setMatchingNum_shiftFamily_le {α : Type*} [DecidableEq α] (i j : α)
    (ℱ : Finset (Finset α)) : setMatchingNum (shiftFamily i j ℱ) ≤ setMatchingNum ℱ := by
  rw [setMatchingNum_le_iff]
  intro M hM
  let M_new := M.filter (fun B ↦ B ∉ ℱ)
  have hBnew_prop : ∀ B ∈ M_new, i ∈ B ∧ j ∉ B ∧ insert j (B.erase i) ∈ ℱ := by
    intro B hB
    have hBM : B ∈ M := (Finset.mem_filter.mp hB).1
    have hBnot : B ∉ ℱ := (Finset.mem_filter.mp hB).2
    have hBsh := hM.1 hBM
    rw [shiftFamily, Finset.mem_image] at hBsh
    obtain ⟨A, hA, hFA⟩ := hBsh
    split_ifs at hFA with hSA
    · exact (hBnot (hFA ▸ hA)).elim
    · have hcond : i ∉ A ∧ j ∈ A :=
        shiftSet_ne_self_iff.mp (fun heq ↦ hSA (by rw [heq]; exact hA))
      have hij : i ≠ j := fun h ↦ hcond.1 (h ▸ hcond.2)
      rw [shiftSet_of_mem hcond.1 hcond.2] at hFA
      subst hFA
      refine ⟨Finset.mem_insert_self i _, ?_, ?_⟩
      · simp [hij.symm]
      · rwa [Finset.erase_insert (mt Finset.mem_of_mem_erase hcond.1),
          Finset.insert_erase hcond.2]
  by_cases hnew : M_new.Nonempty
  · obtain ⟨B₀, hB₀⟩ := hnew
    have hB₀M : B₀ ∈ M := (Finset.mem_filter.mp hB₀).1
    have hB₀_mem : i ∈ B₀ ∧ j ∉ B₀ ∧ insert j (B₀.erase i) ∈ ℱ := hBnew_prop B₀ hB₀
    have hB_in_ℱ : ∀ B ∈ M, B ≠ B₀ → B ∈ ℱ := by
      intro B hBM hne
      by_contra hnot
      have hBnew : B ∈ M_new := Finset.mem_filter.mpr ⟨hBM, hnot⟩
      have hiB : i ∈ B := (hBnew_prop B hBnew).1
      exact Finset.disjoint_left.mp (hM.2 hBM hB₀M hne) hiB hB₀_mem.1
    let A₀ := insert j (B₀.erase i)
    have hA₀_ℱ : A₀ ∈ ℱ := hB₀_mem.2.2
    have hA₀_ne : A₀.Nonempty := ⟨j, Finset.mem_insert_self j _⟩
    by_cases hj_hit : ∃ B₁ ∈ M.erase B₀, j ∈ B₁
    · obtain ⟨B₁, hB₁M', hjB₁⟩ := hj_hit
      have hB₁ne : B₁ ≠ B₀ := Finset.ne_of_mem_erase hB₁M'
      have hB₁M : B₁ ∈ M := Finset.mem_of_mem_erase hB₁M'
      have hB₁_ℱ : B₁ ∈ ℱ := hB_in_ℱ B₁ hB₁M hB₁ne
      have hiB₁ : i ∉ B₁ := fun hi ↦
        Finset.disjoint_left.mp (hM.2 hB₀M hB₁M hB₁ne.symm) hB₀_mem.1 hi
      have hSB₁_ℱ : shiftSet i j B₁ ∈ ℱ := by
        have hB₁sh := hM.1 hB₁M
        rw [shiftFamily, Finset.mem_image] at hB₁sh
        obtain ⟨F, _, hF⟩ := hB₁sh
        split_ifs at hF with hSF
        · rwa [hF] at hSF
        · exact (hSF (hF ▸ hB₁_ℱ)).elim
      let A₁ := insert i (B₁.erase j)
      have hA₁_eq : A₁ = shiftSet i j B₁ := by
        simp only [shiftSet, hiB₁, hjB₁, not_false_eq_true, and_self, ↓reduceIte, A₁]
      have hA₁_ℱ : A₁ ∈ ℱ := hA₁_eq ▸ hSB₁_ℱ
      have hA₁_ne : A₁.Nonempty := ⟨i, Finset.mem_insert_self i _⟩
      let R := (M.erase B₀).erase B₁
      have hR_disj_A₀ : ∀ B ∈ R, Disjoint A₀ B := by
        intro B hBR
        have hBM' : B ∈ M.erase B₀ := Finset.mem_of_mem_erase hBR
        have hBne₁ : B ≠ B₁ := Finset.ne_of_mem_erase hBR
        have hBne₀ : B ≠ B₀ := Finset.ne_of_mem_erase hBM'
        have hBM : B ∈ M := Finset.mem_of_mem_erase hBM'
        have hjB : j ∉ B := fun hj ↦
          Finset.disjoint_left.mp (hM.2 hB₁M hBM hBne₁.symm) hjB₁ hj
        rw [Finset.disjoint_left]
        intro x hxA₀ hxB
        rcases Finset.mem_insert.mp hxA₀ with rfl | hx_er
        · exact hjB hxB
        · exact Finset.disjoint_left.mp (hM.2 hB₀M hBM hBne₀.symm)
            (Finset.mem_of_mem_erase hx_er) hxB
      have hR_disj_A₁ : ∀ B ∈ R, Disjoint A₁ B := by
        intro B hBR
        have hBM' : B ∈ M.erase B₀ := Finset.mem_of_mem_erase hBR
        have hBne₁ : B ≠ B₁ := Finset.ne_of_mem_erase hBR
        have hBne₀ : B ≠ B₀ := Finset.ne_of_mem_erase hBM'
        have hBM : B ∈ M := Finset.mem_of_mem_erase hBM'
        have hiB : i ∉ B := fun hi ↦
          Finset.disjoint_left.mp (hM.2 hB₀M hBM hBne₀.symm) hB₀_mem.1 hi
        rw [Finset.disjoint_left]
        intro x hxA₁ hxB
        rcases Finset.mem_insert.mp hxA₁ with rfl | hx_er
        · exact hiB hxB
        · exact Finset.disjoint_left.mp (hM.2 hB₁M hBM hBne₁.symm)
            (Finset.mem_of_mem_erase hx_er) hxB
      have hdisj_A₀_A₁ : Disjoint A₀ A₁ := by
        rw [Finset.disjoint_left]
        intro x hxA₀ hxA₁
        rcases Finset.mem_insert.mp hxA₀ with hxj | hx₀
        · rcases Finset.mem_insert.mp hxA₁ with hxi | hx₁
          · exact hB₀_mem.2.1 (hxj ▸ hxi ▸ hB₀_mem.1)
          · exact Finset.notMem_erase j B₁ (hxj ▸ hx₁)
        · have hxi : x ≠ i := Finset.ne_of_mem_erase hx₀
          have hxB₀ : x ∈ B₀ := Finset.mem_of_mem_erase hx₀
          have hxB₁ : x ∈ B₁ :=
            Finset.mem_of_mem_erase ((Finset.mem_insert.mp hxA₁).resolve_left hxi)
          exact Finset.disjoint_left.mp (hM.2 hB₀M hB₁M hB₁ne.symm) hxB₀ hxB₁
      have hA₁_notMem_R : A₁ ∉ R := fun h ↦
        hA₁_ne.ne_empty (_root_.disjoint_self.mp (hR_disj_A₁ A₁ h))
      have hA₀_notMem : A₀ ∉ insert A₁ R := by
        intro h
        rcases Finset.mem_insert.mp h with hEq | hR
        · exact hA₀_ne.ne_empty (_root_.disjoint_self.mp (hEq ▸ hdisj_A₀_A₁))
        · exact hA₀_ne.ne_empty (_root_.disjoint_self.mp (hR_disj_A₀ A₀ hR))
      let M' := insert A₀ (insert A₁ R)
      have hM' : IsSetMatching M' ℱ := by
        rw [isSetMatching_def]
        refine ⟨?_, ?_⟩
        · refine Finset.insert_subset hA₀_ℱ (Finset.insert_subset hA₁_ℱ fun B hB ↦ ?_)
          have hBM' := Finset.mem_of_mem_erase hB
          exact hB_in_ℱ B (Finset.mem_of_mem_erase hBM') (Finset.ne_of_mem_erase hBM')
        · rw [Finset.coe_insert, Finset.coe_insert]
          refine Set.PairwiseDisjoint.insert ?_ fun B hB _ ↦ ?_
          · refine Set.PairwiseDisjoint.insert ?_ fun B hB _ ↦ ?_
            · exact hM.2.subset (fun B hB ↦
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB))
            · exact hR_disj_A₁ B hB
          · rcases Set.mem_insert_iff.mp hB with rfl | hB
            · exact hdisj_A₀_A₁
            · exact hR_disj_A₀ B hB
      have hcardR : #R + 2 = #M := by
        have h1 : #R + 1 = #(M.erase B₀) := Finset.card_erase_add_one hB₁M'
        have h2 : #(M.erase B₀) + 1 = #M := Finset.card_erase_add_one hB₀M
        omega
      have hcardM' : #M' = #M := by
        rw [Finset.card_insert_of_notMem hA₀_notMem, Finset.card_insert_of_notMem hA₁_notMem_R]
        omega
      calc #M = #M' := hcardM'.symm
        _ ≤ setMatchingNum ℱ := le_setMatchingNum_of_isSetMatching hM'
    · push Not at hj_hit
      have hdisj_A₀ : ∀ B ∈ M.erase B₀, Disjoint A₀ B := by
        intro B hB
        have hBne : B ≠ B₀ := Finset.ne_of_mem_erase hB
        have hBM : B ∈ M := Finset.mem_of_mem_erase hB
        rw [Finset.disjoint_left]
        intro x hxA₀ hxB
        rcases Finset.mem_insert.mp hxA₀ with rfl | hx_er
        · exact hj_hit B hB hxB
        · exact Finset.disjoint_left.mp (hM.2 hB₀M hBM hBne.symm)
            (Finset.mem_of_mem_erase hx_er) hxB
      have hA₀_notMem : A₀ ∉ M.erase B₀ := fun h ↦
        hA₀_ne.ne_empty (_root_.disjoint_self.mp (hdisj_A₀ A₀ h))
      let M' := insert A₀ (M.erase B₀)
      have hM' : IsSetMatching M' ℱ := by
        rw [isSetMatching_def]
        refine ⟨Finset.insert_subset hA₀_ℱ fun B hB ↦
            hB_in_ℱ B (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB), ?_⟩
        rw [Finset.coe_insert]
        exact (hM.2.subset (Finset.erase_subset B₀ M)).insert fun B hB _ ↦ hdisj_A₀ B hB
      have hcardM' : #M' = #M := by
        rw [Finset.card_insert_of_notMem hA₀_notMem, Finset.card_erase_add_one hB₀M]
      calc #M = #M' := hcardM'.symm
        _ ≤ setMatchingNum ℱ := le_setMatchingNum_of_isSetMatching hM'
  · rw [Finset.not_nonempty_iff_eq_empty] at hnew
    have hMsub : M ⊆ ℱ := by
      intro B hBM
      by_contra hnot
      have hmem : B ∈ M_new := Finset.mem_filter.mpr ⟨hBM, hnot⟩
      rw [hnew] at hmem
      exact Finset.notMem_empty B hmem
    exact le_setMatchingNum_of_isSetMatching ⟨hMsub, hM.2⟩

private def coordPotential {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ :=
  ∑ F ∈ ℱ, ∑ x ∈ F, x.val

private lemma potential_shiftFamily_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {ℱ : Finset (Finset (Fin n))} (hne : shiftFamily i j ℱ ≠ ℱ) :
    coordPotential (shiftFamily i j ℱ) < coordPotential ℱ := by
  let f : Finset (Fin n) → Finset (Fin n) := fun F ↦
    if shiftSet i j F ∈ ℱ then F else shiftSet i j F
  have hsum_eq : coordPotential (shiftFamily i j ℱ) = ∑ F ∈ ℱ, ∑ x ∈ f F, x.val := by
    rw [coordPotential, shiftFamily]
    exact Finset.sum_image (shiftFamily_map_injOn i j ℱ)
  rw [hsum_eq, coordPotential]
  have hle : ∀ F ∈ ℱ, (∑ x ∈ f F, x.val) ≤ ∑ x ∈ F, x.val := by
    intro F hF
    dsimp only [f]
    split_ifs with hSF
    · exact le_rfl
    · have hcond : i ∉ F ∧ j ∈ F :=
        shiftSet_ne_self_iff.mp (fun heq ↦ hSF (by rw [heq]; exact hF))
      rw [shiftSet_of_mem hcond.1 hcond.2,
        Finset.sum_insert (mt Finset.mem_of_mem_erase hcond.1),
        ← Finset.add_sum_erase F (fun x : Fin n ↦ x.val) hcond.2]
      exact (Nat.add_lt_add_right hij _).le
  have hex_mov : ∃ F ∈ ℱ, (∑ x ∈ f F, x.val) < ∑ x ∈ F, x.val := by
    have hnot_sub : ¬ (shiftFamily i j ℱ ⊆ ℱ) := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (card_shiftFamily i j ℱ).ge)
    obtain ⟨G, hGsh, hGnot⟩ := Finset.not_subset.mp hnot_sub
    rw [shiftFamily, Finset.mem_image] at hGsh
    obtain ⟨F, hF, rfl⟩ := hGsh
    have hSF : shiftSet i j F ∉ ℱ := by
      intro hmem
      have hif : (if shiftSet i j F ∈ ℱ then F else shiftSet i j F) = F := by
        simp only [hmem, ↓reduceIte]
      exact hGnot (by rwa [hif])
    have hcond : i ∉ F ∧ j ∈ F :=
      shiftSet_ne_self_iff.mp (fun heq ↦ hSF (by rw [heq]; exact hF))
    refine ⟨F, hF, ?_⟩
    dsimp only [f]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hSF h).elim), shiftSet_of_mem hcond.1 hcond.2,
      Finset.sum_insert (mt Finset.mem_of_mem_erase hcond.1),
      ← Finset.add_sum_erase F (fun x : Fin n ↦ x.val) hcond.2]
    exact Nat.add_lt_add_right hij _
  obtain ⟨F₀, hF₀, hlt⟩ := hex_mov
  exact Finset.sum_lt_sum hle ⟨F₀, hF₀, hlt⟩

private lemma card_le_mul_choose_pred_fin (s : ℕ) (hs : 1 ≤ s) :
    ∀ n k : ℕ, 1 ≤ k → k * s ≤ n → ∀ {ℱ : Finset (Finset (Fin n))},
      (ℱ : Set (Finset (Fin n))).Sized k → setMatchingNum ℱ < s →
      #ℱ ≤ (s - 1) * (n - 1).choose (k - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk hksn ℱ hsz hm
    rcases eq_or_lt_of_le hs with rfl | hs2
    · have h0 : setMatchingNum ℱ = 0 := Nat.lt_one_iff.mp hm
      have hℱ0 : ℱ = ∅ := setMatchingNum_eq_zero_iff.mp h0
      simp [hℱ0]
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · have hM : IsSetMatching ℱ ℱ := by
          rw [isSetMatching_iff]
          refine ⟨Subset.rfl, fun A hA B hB hne ↦ ?_⟩
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hsz hA)
          obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hsz hB)
          rw [Finset.disjoint_singleton]
          intro hab
          exact hne (by rw [hab])
        have hle := (le_setMatchingNum_of_isSetMatching hM).trans_lt hm
        have hch : (n - 1).choose (1 - 1) = 1 := Nat.choose_zero_right (n - 1)
        rw [hch, Nat.mul_one]
        omega
      · rcases eq_or_lt_of_le hksn with hkeq | hkslt
        · subst hkeq
          exact card_le_mul_choose_pred_of_eq_mul hk hs hsz hm
        · have hn_ge : k * s + 1 ≤ n := hkslt
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hks_m : k * s ≤ m := by omega
          have hm_lt : m < m + 1 := Nat.lt_succ_self m
          let P := coordPotential ℱ
          have hP : coordPotential ℱ = P := rfl
          clear_value P
          induction P using Nat.strong_induction_on generalizing ℱ with
          | ind P ihP =>
            by_cases hfix : ∀ i j : Fin (m + 1), i < j → shiftFamily i j ℱ = ℱ
            · let ι : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
              let lift : Finset (Fin m) ↪ Finset (Fin (m + 1)) :=
                ⟨Finset.map ι, Finset.map_injective ι⟩
              have hnot_last : ∀ A : Finset (Fin m), Fin.last m ∉ lift A := by
                intro A hmem
                rw [Function.Embedding.coeFn_mk, Finset.mem_map] at hmem
                obtain ⟨y, _, hy⟩ := hmem
                exact Fin.castSucc_ne_last y hy
              have hmem_range : ∀ G : Finset (Fin (m + 1)), Fin.last m ∉ G →
                  ∃ A : Finset (Fin m), lift A = G := by
                intro G hG
                refine ⟨G.preimage Fin.castSucc
                  (fun _ _ _ _ h ↦ Fin.castSucc_injective m h), ?_⟩
                ext x
                simp only [lift, Function.Embedding.coeFn_mk, Finset.mem_map]
                constructor
                · rintro ⟨y, hy, rfl⟩
                  exact Finset.mem_preimage.mp hy
                · intro hx
                  have hxne : x ≠ Fin.last m := fun heq ↦ hG (heq ▸ hx)
                  have hxlt : x.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt)
                    (fun h ↦ hxne (Fin.ext (h.trans (Fin.val_last m).symm)))
                  refine ⟨⟨x.val, hxlt⟩, Finset.mem_preimage.mpr ?_, Fin.ext rfl⟩
                  rwa [show Fin.castSucc ⟨x.val, hxlt⟩ = x from Fin.ext rfl]
              let ℱ_without := ℱ.filter (fun F ↦ Fin.last m ∉ F)
              let ℱ_with := ℱ.filter (fun F ↦ Fin.last m ∈ F)
              have hpart : #ℱ = #ℱ_without + #ℱ_with := by
                have hdisj : Disjoint ℱ_without ℱ_with := by
                  rw [Finset.disjoint_left]
                  intro F h1 h2
                  exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
                have hunion : ℱ_without ∪ ℱ_with = ℱ := by
                  ext F
                  simp only [Finset.mem_union, ℱ_without, ℱ_with, Finset.mem_filter]
                  tauto
                rw [← hunion, Finset.card_union_of_disjoint hdisj]
              let ℱ₀ : Finset (Finset (Fin m)) :=
                ℱ_without.preimage lift (fun _ _ _ _ h ↦ lift.injective h)
              have hmem_ℱ₀ : ∀ A : Finset (Fin m), A ∈ ℱ₀ ↔ lift A ∈ ℱ_without :=
                fun _ ↦ Finset.mem_preimage
              have hℱ₀_image : ℱ₀.image lift = ℱ_without := by
                ext G
                rw [Finset.mem_image]
                constructor
                · rintro ⟨A, hA, rfl⟩
                  exact (hmem_ℱ₀ A).mp hA
                · intro hG
                  obtain ⟨A, rfl⟩ := hmem_range G (Finset.mem_filter.mp hG).2
                  exact ⟨A, (hmem_ℱ₀ A).mpr hG, rfl⟩
              have hcard_ℱ₀ : #ℱ₀ = #ℱ_without := by
                rw [← hℱ₀_image, Finset.card_image_of_injective _ lift.injective]
              have hsz_ℱ₀ : (ℱ₀ : Set (Finset (Fin m))).Sized k := by
                intro A hA
                have hF := hsz (Finset.mem_filter.mp ((hmem_ℱ₀ A).mp hA)).1
                simpa [lift] using hF
              have hm_ℱ₀ : setMatchingNum ℱ₀ < s := by
                rw [← Nat.le_sub_one_iff_lt hs, setMatchingNum_le_iff]
                intro M hM
                let N := M.image lift
                have hN : IsSetMatching N ℱ := by
                  rw [isSetMatching_iff]
                  refine ⟨?_, ?_⟩
                  · intro B hB
                    rw [Finset.mem_image] at hB
                    obtain ⟨A, hAM, rfl⟩ := hB
                    exact (Finset.mem_filter.mp ((hmem_ℱ₀ A).mp (hM.1 hAM))).1
                  · intro B₁ hB₁ B₂ hB₂ hne
                    rw [Finset.mem_image] at hB₁ hB₂
                    obtain ⟨A₁, hA₁M, rfl⟩ := hB₁
                    obtain ⟨A₂, hA₂M, rfl⟩ := hB₂
                    have hAne : A₁ ≠ A₂ := fun h ↦ hne (congrArg lift h)
                    exact (Finset.disjoint_map ι).mpr (hM.2 hA₁M hA₂M hAne)
                have hlt := (le_setMatchingNum_of_isSetMatching hN).trans_lt hm
                rw [Finset.card_image_of_injective _ lift.injective] at hlt
                omega
              let ℱ_erased := ℱ_with.image (fun F ↦ F.erase (Fin.last m))
              have herase_inj : Set.InjOn (fun F : Finset (Fin (m + 1)) ↦ F.erase (Fin.last m))
                  ℱ_with := by
                intro F₁ hF₁ F₂ hF₂ hEq
                dsimp only at hEq
                have h1 : Fin.last m ∈ F₁ := (Finset.mem_filter.mp hF₁).2
                have h2 : Fin.last m ∈ F₂ := (Finset.mem_filter.mp hF₂).2
                rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
              have hcard_erased : #ℱ_erased = #ℱ_with := Finset.card_image_of_injOn herase_inj
              let ℱ₁ : Finset (Finset (Fin m)) :=
                ℱ_erased.preimage lift (fun _ _ _ _ h ↦ lift.injective h)
              have hmem_ℱ₁_pre : ∀ A : Finset (Fin m), A ∈ ℱ₁ ↔ lift A ∈ ℱ_erased :=
                fun _ ↦ Finset.mem_preimage
              have hℱ₁_image : ℱ₁.image lift = ℱ_erased := by
                ext G
                rw [Finset.mem_image]
                constructor
                · rintro ⟨A, hA, rfl⟩
                  exact (hmem_ℱ₁_pre A).mp hA
                · intro hG
                  have hGnot : Fin.last m ∉ G := by
                    rw [Finset.mem_image] at hG
                    obtain ⟨F, _, rfl⟩ := hG
                    exact Finset.notMem_erase _ _
                  obtain ⟨A, rfl⟩ := hmem_range G hGnot
                  exact ⟨A, (hmem_ℱ₁_pre A).mpr hG, rfl⟩
              have hcard_ℱ₁ : #ℱ₁ = #ℱ_with := by
                rw [← hcard_erased, ← hℱ₁_image, Finset.card_image_of_injective _ lift.injective]
              have hmem_ℱ₁ : ∀ {A : Finset (Fin m)},
                  A ∈ ℱ₁ → insert (Fin.last m) (lift A) ∈ ℱ := by
                intro A hA
                have hAe := (hmem_ℱ₁_pre A).mp hA
                rw [Finset.mem_image] at hAe
                obtain ⟨F, hF, hFeq⟩ := hAe
                have hFlast : Fin.last m ∈ F := (Finset.mem_filter.mp hF).2
                rw [← hFeq, Finset.insert_erase hFlast]
                exact (Finset.mem_filter.mp hF).1
              have hsz_ℱ₁ : (ℱ₁ : Set (Finset (Fin m))).Sized (k - 1) := by
                intro A hA
                have hF := hsz (hmem_ℱ₁ hA)
                rw [Finset.card_insert_of_notMem (hnot_last A)] at hF
                have hcardA : #(lift A) = #A := Finset.card_map _
                omega
              have hm_ℱ₁ : setMatchingNum ℱ₁ < s := by
                by_contra hge
                have hsle : s ≤ setMatchingNum ℱ₁ := by omega
                obtain ⟨M₀, hM₀, hM₀card⟩ := exists_isSetMatching_card_eq_setMatchingNum ℱ₁
                obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq (hM₀card ▸ hsle)
                have hM : IsSetMatching M ℱ₁ := hM₀.subset hMsub
                obtain ⟨A₁, hA₁M⟩ := Finset.card_pos.mp (by omega : 0 < #M)
                let M' := M.erase A₁
                have hM'card : #M' = s - 1 := by
                  rw [Finset.card_erase_of_mem hA₁M, hMcard]
                let U : Finset (Fin (m + 1)) := M.biUnion (fun A ↦ lift A)
                have hU_sub : U ⊆ Finset.univ.erase (Fin.last m) := by
                  intro x hx
                  rw [Finset.mem_biUnion] at hx
                  obtain ⟨A, _, hxA⟩ := hx
                  exact Finset.mem_erase.mpr
                    ⟨fun heq ↦ hnot_last A (heq ▸ hxA), Finset.mem_univ x⟩
                have hU_card : #U = s * (k - 1) := by
                  have hpw : (M : Set (Finset (Fin m))).PairwiseDisjoint (fun A ↦ lift A) :=
                    fun A hA B hB hne ↦ (Finset.disjoint_map ι).mpr (hM.2 hA hB hne)
                  rw [Finset.card_biUnion hpw]
                  calc ∑ A ∈ M, #(lift A) = ∑ A ∈ M, #A := by
                        refine Finset.sum_congr rfl fun A _ ↦ Finset.card_map _
                    _ = ∑ _A ∈ M, (k - 1) := Finset.sum_congr rfl fun A hA ↦ hsz_ℱ₁ (hM.1 hA)
                    _ = #M * (k - 1) := by simp
                    _ = s * (k - 1) := by rw [hMcard]
                let W : Finset (Fin (m + 1)) := Finset.univ.erase (Fin.last m) \ U
                have hW_card : #W = m - s * (k - 1) := by
                  rw [Finset.card_sdiff_of_subset hU_sub,
                    Finset.card_erase_of_mem (Finset.mem_univ (Fin.last m)),
                    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, hU_card]
                have hW_ge : #M' ≤ #W := by
                  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                  have hsub1 : k' + 1 - 1 = k' := by omega
                  rw [hsub1] at hW_card
                  have hmul : (k' + 1) * s = s * k' + s := by ring
                  omega
                obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hW_ge
                let e : {A : Finset (Fin m) // A ∈ M'} ≃ {w : Fin (m + 1) // w ∈ W'} :=
                  Fintype.equivOfCardEq (by
                    rw [Fintype.card_coe, Fintype.card_coe, hW'card])
                let B₁ : Finset (Fin (m + 1)) := insert (Fin.last m) (lift A₁)
                have hB₁_ℱ : B₁ ∈ ℱ := hmem_ℱ₁ (hM.1 hA₁M)
                have hw_prop : ∀ p : {A : Finset (Fin m) // A ∈ M'},
                    (e p).1 ≠ Fin.last m ∧ (e p).1 ∉ U ∧
                    insert (e p).1 (lift p.1) ∈ ℱ := by
                  intro p
                  have hwW : (e p).1 ∈ W := hW'sub (e p).2
                  have hw_er := (Finset.mem_sdiff.mp hwW).1
                  have hw_ne : (e p).1 ≠ Fin.last m := (Finset.mem_erase.mp hw_er).1
                  have hw_notU : (e p).1 ∉ U := (Finset.mem_sdiff.mp hwW).2
                  have hw_lt : (e p).1 < Fin.last m := Fin.lt_last_iff_ne_last.mpr hw_ne
                  have hp_ℱ₁ : p.1 ∈ ℱ₁ := hM.1 (Finset.mem_of_mem_erase p.2)
                  have hp_ℱ : insert (Fin.last m) (lift p.1) ∈ ℱ := hmem_ℱ₁ hp_ℱ₁
                  have hnot_in : (e p).1 ∉ insert (Fin.last m) (lift p.1) := by
                    intro hmem
                    rcases Finset.mem_insert.mp hmem with heq | hlift
                    · exact hw_ne heq
                    · exact hw_notU (Finset.mem_biUnion.mpr
                        ⟨p.1, Finset.mem_of_mem_erase p.2, hlift⟩)
                  have hshifted := mem_shiftFamily_shiftSet (hfix (e p).1 (Fin.last m) hw_lt) hp_ℱ
                  simp only [shiftSet, hnot_in, Finset.mem_insert_self, not_false_eq_true,
                    and_self, ↓reduceIte, Finset.erase_insert (hnot_last p.1)] at hshifted
                  exact ⟨hw_ne, hw_notU, hshifted⟩
                let fB : {A : Finset (Fin m) // A ∈ M'} → Finset (Fin (m + 1)) :=
                  fun p ↦ insert (e p).1 (lift p.1)
                have hdisj_B₁ : ∀ p : {A : Finset (Fin m) // A ∈ M'}, Disjoint B₁ (fB p) := by
                  intro p
                  have hp := hw_prop p
                  have hpne : p.1 ≠ A₁ := Finset.ne_of_mem_erase p.2
                  have hpM : p.1 ∈ M := Finset.mem_of_mem_erase p.2
                  rw [Finset.disjoint_left]
                  intro x hx₁ hxp
                  rcases Finset.mem_insert.mp hx₁ with rfl | hxA₁
                  · rcases Finset.mem_insert.mp hxp with hlast | hxp'
                    · exact hp.1 hlast.symm
                    · exact hnot_last p.1 hxp'
                  · rcases Finset.mem_insert.mp hxp with rfl | hxp'
                    · exact hp.2.1 (Finset.mem_biUnion.mpr ⟨A₁, hA₁M, hxA₁⟩)
                    · exact Finset.disjoint_left.mp
                        ((Finset.disjoint_map ι).mpr (hM.2 hA₁M hpM hpne.symm)) hxA₁ hxp'
                have hdisj_pp : ∀ p q : {A : Finset (Fin m) // A ∈ M'},
                    p ≠ q → Disjoint (fB p) (fB q) := by
                  intro p q hpq
                  have hp := hw_prop p
                  have hq := hw_prop q
                  have hpM : p.1 ∈ M := Finset.mem_of_mem_erase p.2
                  have hqM : q.1 ∈ M := Finset.mem_of_mem_erase q.2
                  have hne_val : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
                  have he_ne : (e p).1 ≠ (e q).1 := fun h ↦
                    hpq (e.injective (Subtype.ext h))
                  rw [Finset.disjoint_left]
                  intro x hxp hxq
                  rcases Finset.mem_insert.mp hxp with rfl | hxp'
                  · rcases Finset.mem_insert.mp hxq with heq | hxq'
                    · exact he_ne heq
                    · exact hp.2.1 (Finset.mem_biUnion.mpr ⟨q.1, hqM, hxq'⟩)
                  · rcases Finset.mem_insert.mp hxq with rfl | hxq'
                    · exact hq.2.1 (Finset.mem_biUnion.mpr ⟨p.1, hpM, hxp'⟩)
                    · exact Finset.disjoint_left.mp
                        ((Finset.disjoint_map ι).mpr (hM.2 hpM hqM hne_val)) hxp' hxq'
                have hfB_inj : Function.Injective fB := by
                  intro p q hEq
                  by_contra hne
                  have hd := hdisj_pp p q hne
                  rw [hEq] at hd
                  have h0 := _root_.disjoint_self.mp hd
                  have hmem : (e q).1 ∈ fB q := Finset.mem_insert_self _ _
                  rw [h0] at hmem
                  exact Finset.notMem_empty _ hmem
                let rest := (Finset.univ : Finset {A : Finset (Fin m) // A ∈ M'}).image fB
                have hB₁_notMem : B₁ ∉ rest := by
                  intro hmem
                  rw [Finset.mem_image] at hmem
                  obtain ⟨p, _, hpEq⟩ := hmem
                  have hd := hdisj_B₁ p
                  rw [hpEq] at hd
                  have h0 := _root_.disjoint_self.mp hd
                  have hmem' : Fin.last m ∈ B₁ := Finset.mem_insert_self _ _
                  rw [h0] at hmem'
                  exact Finset.notMem_empty _ hmem'
                let N := insert B₁ rest
                have hN : IsSetMatching N ℱ := by
                  rw [isSetMatching_def]
                  refine ⟨?_, ?_⟩
                  · refine Finset.insert_subset hB₁_ℱ fun B hB ↦ ?_
                    rw [Finset.mem_image] at hB
                    obtain ⟨p, _, rfl⟩ := hB
                    exact (hw_prop p).2.2
                  · rw [Finset.coe_insert]
                    refine Set.PairwiseDisjoint.insert ?_ fun B hB _ ↦ ?_
                    · intro B₁' hB₁' B₂' hB₂' hne
                      rw [Finset.mem_coe, Finset.mem_image] at hB₁' hB₂'
                      obtain ⟨p, _, rfl⟩ := hB₁'
                      obtain ⟨q, _, rfl⟩ := hB₂'
                      exact hdisj_pp p q (fun h ↦ hne (congrArg fB h))
                    · rw [Finset.mem_coe, Finset.mem_image] at hB
                      obtain ⟨p, _, rfl⟩ := hB
                      exact hdisj_B₁ p
                have hN_card : #N = s := by
                  rw [Finset.card_insert_of_notMem hB₁_notMem,
                    Finset.card_image_of_injective _ hfB_inj, Finset.card_univ, Fintype.card_coe,
                    hM'card]
                  omega
                have hcontra := (le_setMatchingNum_of_isSetMatching hN).trans_lt hm
                omega
              have hℱ₀_le : #ℱ₀ ≤ (s - 1) * (m - 1).choose (k - 1) :=
                ih m hm_lt k hk hks_m hsz_ℱ₀ hm_ℱ₀
              have hk1 : 1 ≤ k - 1 := by omega
              have hks1 : (k - 1) * s ≤ m :=
                (Nat.mul_le_mul_right s (Nat.sub_le k 1)).trans hks_m
              have hℱ₁_le : #ℱ₁ ≤ (s - 1) * (m - 1).choose (k - 1 - 1) :=
                ih m hm_lt (k - 1) hk1 hks1 hsz_ℱ₁ hm_ℱ₁
              have hpascal : (m - 1).choose (k - 1) + (m - 1).choose (k - 1 - 1) =
                  m.choose (k - 1) := by
                have hm1 : 1 ≤ m := by
                  have h1 : 1 ≤ k * s := Nat.mul_pos hk hs
                  omega
                obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
                obtain ⟨k', hk'⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
                rw [hm', hk']
                have h1 : m' + 1 - 1 = m' := by omega
                have h2 : k' + 2 - 1 = k' + 1 := by omega
                have h3 : k' + 1 - 1 = k' := by omega
                rw [h1, h2, h3, Nat.add_comm, Nat.choose_succ_succ']
              calc #ℱ = #ℱ_without + #ℱ_with := hpart
                _ = #ℱ₀ + #ℱ₁ := by rw [hcard_ℱ₀, hcard_ℱ₁]
                _ ≤ (s - 1) * (m - 1).choose (k - 1) +
                      (s - 1) * (m - 1).choose (k - 1 - 1) := Nat.add_le_add hℱ₀_le hℱ₁_le
                _ = (s - 1) * ((m - 1).choose (k - 1) + (m - 1).choose (k - 1 - 1)) := by ring
                _ = (s - 1) * (m + 1 - 1).choose (k - 1) := by
                      rw [hpascal, Nat.add_sub_cancel]
            · push Not at hfix
              obtain ⟨i, j, hij, hne⟩ := hfix
              have hlt : coordPotential (shiftFamily i j ℱ) < P :=
                hP ▸ potential_shiftFamily_lt hij hne
              have hle := ihP _ hlt (sized_shiftFamily i j hsz)
                ((setMatchingNum_shiftFamily_le i j ℱ).trans_lt hm) rfl
              rwa [card_shiftFamily] at hle

end ShiftingReduction

section PublicTheorems

/-- **Frankl's Matching Bound (`< s` form)**: for any finite type `X`, integers `1 ≤ k` and
`1 ≤ s` with `k * s ≤ Fintype.card X`, and any `k`-uniform family `ℱ : Finset (Finset X)` having
`setMatchingNum ℱ < s`, we have `#ℱ ≤ (s - 1) * (Fintype.card X - 1).choose (k - 1)`. -/
theorem card_le_mul_choose_pred_of_setMatchingNum_lt
    {X : Type*} [Fintype X] {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hn : k * s ≤ Fintype.card X) {ℱ : Finset (Finset X)}
    (hsz : (ℱ : Set (Finset X)).Sized k) (hm : setMatchingNum ℱ < s) :
    #ℱ ≤ (s - 1) * (Fintype.card X - 1).choose (k - 1) := by
  classical
  let n := Fintype.card X
  let e : X ≃ Fin n := Fintype.equivFin X
  let 𝒢 : Finset (Finset (Fin n)) := ℱ.image (Finset.map e.toEmbedding)
  have hsz𝒢 : (𝒢 : Set (Finset (Fin n))).Sized k := by
    intro B hB
    rw [Finset.mem_coe, Finset.mem_image] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    rw [Finset.card_map]
    exact hsz hA
  have hm𝒢 : setMatchingNum 𝒢 < s := by
    rwa [setMatchingNum_image_equiv]
  calc #ℱ = #𝒢 := (Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)).symm
    _ ≤ (s - 1) * (n - 1).choose (k - 1) :=
        card_le_mul_choose_pred_fin s hs n k hk hn hsz𝒢 hm𝒢

/-- **Frankl's Matching Bound (`≤ s` form)**: for any finite type `X`, integers `1 ≤ k` and
`s : ℕ` with `k * (s + 1) ≤ Fintype.card X`, and any `k`-uniform family `ℱ : Finset (Finset X)`
having `setMatchingNum ℱ ≤ s`, we have `#ℱ ≤ s * (Fintype.card X - 1).choose (k - 1)`. -/
theorem card_le_mul_choose_pred_of_setMatchingNum_le
    {X : Type*} [Fintype X] {k s : ℕ} (hk : 1 ≤ k) (hn : k * (s + 1) ≤ Fintype.card X)
    {ℱ : Finset (Finset X)} (hsz : (ℱ : Set (Finset X)).Sized k)
    (hm : setMatchingNum ℱ ≤ s) :
    #ℱ ≤ s * (Fintype.card X - 1).choose (k - 1) := by
  simpa using card_le_mul_choose_pred_of_setMatchingNum_lt hk (Nat.succ_pos s) hn hsz
    (Nat.lt_succ_of_le hm)

/-- **Extremal Function Frankl Bound**: whenever `1 ≤ k` and `k * (s + 1) ≤ n`, the Erdős
matching extremal number satisfies `erdosMatchingExtremal n k s ≤ s * (n - 1).choose (k - 1)`. -/
theorem erdosMatchingExtremal_le_mul_choose_pred
    {n k s : ℕ} (hk : 1 ≤ k) (hn : k * (s + 1) ≤ n) :
    erdosMatchingExtremal n k s ≤ s * (n - 1).choose (k - 1) := by
  obtain ⟨ℱ, hsz, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n k s
  rw [← hcard]
  simpa [Fintype.card_fin] using
    card_le_mul_choose_pred_of_setMatchingNum_le hk (by simpa [Fintype.card_fin] using hn) hsz hm

/-- Joint non-vacuity and sharpness witnesses for Frankl's matching bound:
- `(k = 1, n = 4, s = 3)`: equality `#ℱ = (3 - 1) * (4 - 1).choose (1 - 1) = 2` with
  `setMatchingNum ℱ = 2 < 3`;
- `(k = 2, n = 6, s = 3)`: a nonempty `2`-uniform family on `Fin 6` with `setMatchingNum < 3`
  and cardinality strictly below `(3 - 1) * (6 - 1).choose (2 - 1) = 10`;
- boundary sharpness `(n = 5, k = 2, s = 3)`: `5 < 2 * 3` where the full `2`-uniform slice on
  `Fin 5` has `setMatchingNum < 3` and size `10 > (3 - 1) * (5 - 1).choose (2 - 1) = 8`. -/
theorem exists_nontrivial_franklMatching_sharpness_witnesses :
    (∃ ℱ : Finset (Finset (Fin 4)),
      Nontrivial (Fin 4) ∧ ℱ.Nonempty ∧ (ℱ : Set (Finset (Fin 4))).Sized 1 ∧
      setMatchingNum ℱ = 2 ∧ setMatchingNum ℱ < 3 ∧
      #ℱ = (3 - 1) * (Fintype.card (Fin 4) - 1).choose (1 - 1) ∧ #ℱ = 2) ∧
    (∃ ℱ : Finset (Finset (Fin 6)),
      Nontrivial (Fin 6) ∧ ℱ.Nonempty ∧ (ℱ : Set (Finset (Fin 6))).Sized 2 ∧
      setMatchingNum ℱ < 3 ∧
      #ℱ < (3 - 1) * (Fintype.card (Fin 6) - 1).choose (2 - 1) ∧
      (3 - 1) * (Fintype.card (Fin 6) - 1).choose (2 - 1) = 10) ∧
    (Nontrivial (Fin 5) ∧ Fintype.card (Fin 5) < 2 * 3 ∧
      ((Finset.univ.powersetCard 2 : Finset (Finset (Fin 5))) :
        Set (Finset (Fin 5))).Sized 2 ∧
      setMatchingNum (Finset.univ.powersetCard 2 : Finset (Finset (Fin 5))) < 3 ∧
      #(Finset.univ.powersetCard 2 : Finset (Finset (Fin 5))) = 10 ∧
      (3 - 1) * (Fintype.card (Fin 5) - 1).choose (2 - 1) = 8 ∧
      (3 - 1) * (Fintype.card (Fin 5) - 1).choose (2 - 1) <
        #(Finset.univ.powersetCard 2 : Finset (Finset (Fin 5)))) := by
  have hsm4 : setMatchingNum ({({0} : Finset (Fin 4)), ({1} : Finset (Fin 4))}) = 2 := by
    refine le_antisymm ?_ ?_
    · rw [setMatchingNum_le_iff]
      intro M hM
      calc #M ≤ #({({0} : Finset (Fin 4)), ({1} : Finset (Fin 4))}) := Finset.card_le_card hM.1
        _ = 2 := by decide
    · have hM : IsSetMatching {({0} : Finset (Fin 4)), ({1} : Finset (Fin 4))}
          {({0} : Finset (Fin 4)), ({1} : Finset (Fin 4))} := by
        rw [isSetMatching_iff]
        refine ⟨Subset.rfl, fun A hA B hB hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hA with rfl | hA'
        · rcases Finset.mem_insert.mp hB with rfl | hB'
          · exact (hne rfl).elim
          · rw [Finset.mem_singleton.mp hB']
            decide
        · have hA1 : A = {1} := Finset.mem_singleton.mp hA'
          rcases Finset.mem_insert.mp hB with rfl | hB'
          · rw [hA1]
            decide
          · exact (hne (hA1.trans (Finset.mem_singleton.mp hB').symm)).elim
      calc 2 = #({({0} : Finset (Fin 4)), ({1} : Finset (Fin 4))}) := by decide
        _ ≤ setMatchingNum {({0} : Finset (Fin 4)), ({1} : Finset (Fin 4))} :=
            le_setMatchingNum_of_isSetMatching hM
  refine ⟨⟨{({0} : Finset (Fin 4)), ({1} : Finset (Fin 4))}, inferInstance,
      ⟨{0}, by simp⟩, ?_, hsm4, by omega, by decide, by decide⟩,
      ⟨finMatchingStar 6 2 2, inferInstance, ⟨{0, 1}, by rw [mem_finMatchingStar]; decide⟩,
        sized_finMatchingStar 6 2 2,
        (setMatchingNum_finMatchingStar_le 6 2 2).trans_lt (by decide), ?_, by decide⟩,
      ⟨inferInstance, by decide, Set.sized_powersetCard Finset.univ 2, ?_, ?_, by decide, ?_⟩⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · rfl
    · rw [Finset.mem_singleton.mp hA']
      rfl
  · rw [card_finMatchingStar]
    decide
  · have hm : setMatchingNum (Finset.univ.powersetCard 2 : Finset (Finset (Fin 5))) ≤ 2 := by
      rw [setMatchingNum_le_iff]
      intro M hM
      have hcard_union : #(M.biUnion id) = #M * 2 := by
        rw [Finset.card_biUnion (fun A hA B hB hne ↦ hM.2 hA hB hne)]
        calc ∑ A ∈ M, #A = ∑ _A ∈ M, 2 :=
              Finset.sum_congr rfl fun A hA ↦ (Finset.mem_powersetCard.mp (hM.1 hA)).2
          _ = #M * 2 := by simp
      have hle : #M * 2 ≤ 5 := by
        calc #M * 2 = #(M.biUnion id) := hcard_union.symm
          _ ≤ #(Finset.univ : Finset (Fin 5)) := Finset.card_le_univ _
          _ = 5 := Fintype.card_fin 5
      omega
    omega
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide

end PublicTheorems

end Finset

end
