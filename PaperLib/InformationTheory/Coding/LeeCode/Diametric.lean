module

public import PaperLib.InformationTheory.Coding.LeeCode.Defs

import PaperLib.InformationTheory.Coding.Anticode
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Ahlswede–Blinovsky Lee Diametric Theorem

This module proves the Ahlswede–Blinovsky (2008) exact diametric theorem for Lee anticodes in
`Fin n → ℤ` under standard Lean axioms:

1. **Coordinatewise reflection compressions**: defines `PaperLib.InformationTheory.leePosCompress`
   and `PaperLib.InformationTheory.leeNegCompress`, proves cardinality and anticode-diameter
   preservation under both compressions, and passes to simultaneous fixed points (down-sets in the
   Lee rank order `0 < 1 < -1 < 2 < -2 < …`).
2. **Fiber-pairing reduction to Kleitman's binary diametric theorem**: identifies
   `ℤ ≃ ℕ × Bool` via `|x_i| = k_i + b_i` (`b_i ∈ {0, 1}`), bounds each fiber over `k` by
   `fiberBound n m s` (using Kleitman's theorem `TauCeti.maxAnticodeCard_binary_even` /
   `TauCeti.maxAnticodeCard_binary_odd` and complement pairing of low/high weight slices), and
   proves exact extremality of single Lee spheres (even diameter) and double Lee spheres (odd
   diameter):
   * `PaperLib.InformationTheory.maxLeeAnticodeCard_even_eq_leeSphereVolume` (`m = 2 * r`, `1 ≤ n`),
   * `PaperLib.InformationTheory.maxLeeAnticodeCard_odd_eq_doubleLeeSphereVolume`
     (`m = 2 * r + 1`, `1 ≤ n`),
   * `PaperLib.InformationTheory.IsLeeAnticode.card_le_leeSphereVolume_of_even`,
   * `PaperLib.InformationTheory.IsLeeAnticode.card_le_doubleLeeSphereVolume_of_odd`.

## Main definitions

* `PaperLib.InformationTheory.leePosCompress`, `PaperLib.InformationTheory.leeNegCompress`.

## Main results

* `PaperLib.InformationTheory.maxLeeAnticodeCard_even_eq_leeSphereVolume`,
  `PaperLib.InformationTheory.maxLeeAnticodeCard_odd_eq_doubleLeeSphereVolume`,
  `PaperLib.InformationTheory.IsLeeAnticode.card_le_leeSphereVolume_of_even`,
  `PaperLib.InformationTheory.IsLeeAnticode.card_le_doubleLeeSphereVolume_of_odd`.

## References

* R. Ahlswede and V. Blinovsky, *Lectures on Advances in Combinatorics*, Springer, 2008,
  doi:10.1007/978-3-540-78602-3.
* R. Ahlswede and L. H. Khachatrian,
  "The diametric theorem in Hamming spaces—optimal anticodes",
  *Adv. in Appl. Math.* 20 (1998), 429–449, doi:10.1006/aama.1998.0588.
-/

public section

open Finset Function Set

namespace PaperLib.InformationTheory

open TauCeti

/-! ### 1. Lee rank order and coordinatewise reflection compressions -/

section AhlswedeBlinovsky

private def leeRank (z : ℤ) : ℕ :=
  if z ≤ 0 then 2 * z.natAbs else 2 * z.natAbs - 1

private def leeToPair (z : ℤ) : ℕ × Bool :=
  (if z ≤ 0 then z.natAbs else z.natAbs - 1, decide (0 < z))

private def pairToLee (p : ℕ × Bool) : ℤ :=
  if p.2 then (p.1 : ℤ) + 1 else -(p.1 : ℤ)

private lemma pairToLee_leeToPair (z : ℤ) : pairToLee (leeToPair z) = z := by
  dsimp [pairToLee, leeToPair]
  rcases le_or_gt z 0 with hz | hz
  · have hnot : ¬ (0 < z) := by omega
    simp only [hz, ↓reduceIte, hnot, decide_false, Bool.false_eq_true]
    omega
  · have hnot : ¬ (z ≤ 0) := by omega
    simp only [hnot, ↓reduceIte, hz, decide_true]
    omega

private lemma leeToPair_pairToLee (p : ℕ × Bool) : leeToPair (pairToLee p) = p := by
  rcases p with ⟨k, b⟩
  dsimp [leeToPair, pairToLee]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ext
    · split_ifs <;> omega
    · simp only [decide_eq_false_iff_not, not_lt]; omega
  · simp only [↓reduceIte]
    ext
    · split_ifs <;> omega
    · simp only [decide_eq_true_eq]; omega

private lemma leeRank_pairToLee (k : ℕ) (b : Bool) :
    leeRank (pairToLee (k, b)) = 2 * k + if b then 1 else 0 := by
  cases b <;> dsimp [leeRank, pairToLee] <;> split_ifs <;> omega

private lemma leeRank_one_sub_lt {z : ℤ} (hz : 0 < z) : leeRank (1 - z) < leeRank z := by
  dsimp [leeRank]; split_ifs <;> omega

private lemma leeRank_neg_lt {z : ℤ} (hz : z < 0) : leeRank (-z) < leeRank z := by
  dsimp [leeRank]; split_ifs <;> omega

private lemma natAbs_pairToLee_eq (k : ℕ) (b : Bool) :
    (pairToLee (k, b)).natAbs = k + if b then 1 else 0 := by
  cases b <;> dsimp [pairToLee] <;> omega

private lemma natAbs_pairToLee_sub_one_eq (k : ℕ) (b : Bool) :
    (pairToLee (k, b) - 1).natAbs = k + if b then 0 else 1 := by
  cases b <;> dsimp [pairToLee] <;> omega

/-- Positive-coordinate reflection compression along coordinate `i`: maps each `x ∈ A` with
`0 < x i` to `Function.update x i (1 - x i)` whenever the reflected point is not already in `A`. -/
@[expose] def leePosCompress {n : ℕ} (i : Fin n) (A : Finset (Fin n → ℤ)) :
    Finset (Fin n → ℤ) :=
  A.image fun x ↦
    let y := Function.update x i (1 - x i)
    if 0 < x i ∧ y ∉ A then y else x

/-- Negative-coordinate reflection compression along coordinate `i`: maps each `x ∈ A` with
`x i < 0` to `Function.update x i (-x i)` whenever the reflected point is not already in `A`. -/
@[expose] def leeNegCompress {n : ℕ} (i : Fin n) (A : Finset (Fin n → ℤ)) :
    Finset (Fin n → ℤ) :=
  A.image fun x ↦
    let y := Function.update x i (-x i)
    if x i < 0 ∧ y ∉ A then y else x

private lemma card_leePosCompress {n : ℕ} (i : Fin n) (A : Finset (Fin n → ℤ)) :
    #(leePosCompress i A) = #A := by
  refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
  dsimp only at heq
  split_ifs at heq with h₁ h₂ h₂
  · have hi : 1 - x₁ i = 1 - x₂ i := by
      have h := congrFun heq i; simpa using h
    ext j; by_cases hj : j = i
    · subst hj; omega
    · have h := congrFun heq j; simpa [hj] using h
  · exact False.elim (h₁.2 (heq ▸ mem_coe.mp hx₂))
  · exact False.elim (h₂.2 (heq.symm ▸ mem_coe.mp hx₁))
  · exact heq

private lemma card_leeNegCompress {n : ℕ} (i : Fin n) (A : Finset (Fin n → ℤ)) :
    #(leeNegCompress i A) = #A := by
  refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
  dsimp only at heq
  split_ifs at heq with h₁ h₂ h₂
  · have hi : -x₁ i = -x₂ i := by
      have h := congrFun heq i; simpa using h
    ext j; by_cases hj : j = i
    · subst hj; omega
    · have h := congrFun heq j; simpa [hj] using h
  · exact False.elim (h₁.2 (heq ▸ mem_coe.mp hx₂))
  · exact False.elim (h₂.2 (heq.symm ▸ mem_coe.mp hx₁))
  · exact heq

private lemma leeDist_update_update {n : ℕ} (u v : Fin n → ℤ) (i : Fin n) (a b : ℤ) :
    leeDist (Function.update u i a) (Function.update v i b) + (u i - v i).natAbs =
      leeDist u v + (a - b).natAbs := by
  rw [leeDist_def, leeNorm_def, leeDist_def, leeNorm_def,
    ← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  have hrest : ∑ j ∈ univ.erase i, ((Function.update u i a - Function.update v i b) j).natAbs =
      ∑ j ∈ univ.erase i, ((u - v) j).natAbs :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]
  have hi₁ : ((Function.update u i a - Function.update v i b) i).natAbs = (a - b).natAbs := by
    simp
  have hi₂ : ((u - v) i).natAbs = (u i - v i).natAbs := rfl
  rw [hi₁, hi₂, hrest]; omega

private lemma isLeeAnticode_leePosCompress {n : ℕ} (i : Fin n) {A : Finset (Fin n → ℤ)} {m : ℕ}
    (hA : IsLeeAnticode A m) : IsLeeAnticode (leePosCompress i A) m := by
  rw [isLeeAnticode_iff] at hA ⊢
  intro u' hu' v' hv'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
  dsimp only
  split_ifs with h₁ h₂ h₂
  · have hdist := leeDist_update_update u v i (1 - u i) (1 - v i)
    have hcoord : (1 - u i - (1 - v i)).natAbs = (u i - v i).natAbs := by omega
    rw [hcoord] at hdist
    have huv := hA u hu v hv
    omega
  · by_cases hvpos : 0 < v i
    · have hv'A : Function.update v i (1 - v i) ∈ A := by
        by_contra hnot; exact h₂ ⟨hvpos, hnot⟩
      have hdist := leeDist_update_update u v i (1 - u i) (v i)
      have heq_coord : (1 - u i - v i).natAbs = (u i - (1 - v i)).natAbs := by omega
      have hdist2 := leeDist_update_update u v i (u i) (1 - v i)
      have hsame1 : Function.update v i (v i) = v := Function.update_eq_self i v
      have hsame2 : Function.update u i (u i) = u := Function.update_eq_self i u
      rw [hsame1] at hdist
      rw [hsame2] at hdist2
      have hA_uv' := hA u hu (Function.update v i (1 - v i)) hv'A
      omega
    · have hdist := leeDist_update_update u v i (1 - u i) (v i)
      have hsame : Function.update v i (v i) = v := Function.update_eq_self i v
      rw [hsame] at hdist
      have hle_coord : (1 - u i - v i).natAbs ≤ (u i - v i).natAbs := by omega
      have huv := hA u hu v hv
      omega
  · by_cases hupos : 0 < u i
    · have hu'A : Function.update u i (1 - u i) ∈ A := by
        by_contra hnot; exact h₁ ⟨hupos, hnot⟩
      have hdist := leeDist_update_update u v i (u i) (1 - v i)
      have heq_coord : (u i - (1 - v i)).natAbs = (1 - u i - v i).natAbs := by omega
      have hdist2 := leeDist_update_update u v i (1 - u i) (v i)
      have hsame1 : Function.update u i (u i) = u := Function.update_eq_self i u
      have hsame2 : Function.update v i (v i) = v := Function.update_eq_self i v
      rw [hsame1] at hdist
      rw [hsame2] at hdist2
      have hA_u'v := hA (Function.update u i (1 - u i)) hu'A v hv
      omega
    · have hdist := leeDist_update_update u v i (u i) (1 - v i)
      have hsame : Function.update u i (u i) = u := Function.update_eq_self i u
      rw [hsame] at hdist
      have hle_coord : (u i - (1 - v i)).natAbs ≤ (u i - v i).natAbs := by omega
      have huv := hA u hu v hv
      omega
  · exact hA u hu v hv

private lemma isLeeAnticode_leeNegCompress {n : ℕ} (i : Fin n) {A : Finset (Fin n → ℤ)} {m : ℕ}
    (hA : IsLeeAnticode A m) : IsLeeAnticode (leeNegCompress i A) m := by
  rw [isLeeAnticode_iff] at hA ⊢
  intro u' hu' v' hv'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
  dsimp only
  split_ifs with h₁ h₂ h₂
  · have hdist := leeDist_update_update u v i (-u i) (-v i)
    have hcoord : (-u i - -v i).natAbs = (u i - v i).natAbs := by omega
    rw [hcoord] at hdist
    have huv := hA u hu v hv
    omega
  · by_cases hvneg : v i < 0
    · have hv'A : Function.update v i (-v i) ∈ A := by
        by_contra hnot; exact h₂ ⟨hvneg, hnot⟩
      have hdist := leeDist_update_update u v i (-u i) (v i)
      have heq_coord : (-u i - v i).natAbs = (u i - -v i).natAbs := by omega
      have hdist2 := leeDist_update_update u v i (u i) (-v i)
      have hsame1 : Function.update v i (v i) = v := Function.update_eq_self i v
      have hsame2 : Function.update u i (u i) = u := Function.update_eq_self i u
      rw [hsame1] at hdist
      rw [hsame2] at hdist2
      have hA_uv' := hA u hu (Function.update v i (-v i)) hv'A
      omega
    · have hdist := leeDist_update_update u v i (-u i) (v i)
      have hsame : Function.update v i (v i) = v := Function.update_eq_self i v
      rw [hsame] at hdist
      have hle_coord : (-u i - v i).natAbs ≤ (u i - v i).natAbs := by omega
      have huv := hA u hu v hv
      omega
  · by_cases huneg : u i < 0
    · have hu'A : Function.update u i (-u i) ∈ A := by
        by_contra hnot; exact h₁ ⟨huneg, hnot⟩
      have hdist := leeDist_update_update u v i (u i) (-v i)
      have heq_coord : (u i - -v i).natAbs = (-u i - v i).natAbs := by omega
      have hdist2 := leeDist_update_update u v i (-u i) (v i)
      have hsame1 : Function.update u i (u i) = u := Function.update_eq_self i u
      have hsame2 : Function.update v i (v i) = v := Function.update_eq_self i v
      rw [hsame1] at hdist
      rw [hsame2] at hdist2
      have hA_u'v := hA (Function.update u i (-u i)) hu'A v hv
      omega
    · have hdist := leeDist_update_update u v i (u i) (-v i)
      have hsame : Function.update u i (u i) = u := Function.update_eq_self i u
      rw [hsame] at hdist
      have hle_coord : (u i - -v i).natAbs ≤ (u i - v i).natAbs := by omega
      have huv := hA u hu v hv
      omega
  · exact hA u hu v hv

private def leeRankSum {n : ℕ} (A : Finset (Fin n → ℤ)) : ℕ :=
  ∑ x ∈ A, ∑ i : Fin n, leeRank (x i)

private lemma leeRankSum_leePosCompress_lt {n : ℕ} {i : Fin n} {A : Finset (Fin n → ℤ)}
    (hne : leePosCompress i A ≠ A) : leeRankSum (leePosCompress i A) < leeRankSum A := by
  let f : (Fin n → ℤ) → (Fin n → ℤ) := fun x ↦
    let y := Function.update x i (1 - x i)
    if 0 < x i ∧ y ∉ A then y else x
  have hinj : Set.InjOn f A := by
    intro x₁ hx₁ x₂ hx₂ h
    dsimp [f] at h
    split_ifs at h with h₁ h₂ h₂
    · have hi : 1 - x₁ i = 1 - x₂ i := by
        have h0 := congrFun h i; simpa using h0
      ext j; by_cases hj : j = i
      · subst hj; omega
      · have hj' := congrFun h j; simpa [hj] using hj'
    · exact False.elim (h₁.2 (h ▸ mem_coe.mp hx₂))
    · exact False.elim (h₂.2 (h.symm ▸ mem_coe.mp hx₁))
    · exact h
  have hsum_eq : leeRankSum (leePosCompress i A) = ∑ x ∈ A, ∑ j : Fin n, leeRank (f x j) := by
    change ∑ y ∈ A.image f, ∑ j : Fin n, leeRank (y j) = _
    rw [Finset.sum_image hinj]
  have hle : ∀ x ∈ A, ∑ j : Fin n, leeRank (f x j) ≤ ∑ j : Fin n, leeRank (x j) := fun x _ ↦ by
    dsimp [f]; split_ifs with hx
    · rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
      have hrest : ∑ j ∈ univ.erase i, leeRank (Function.update x i (1 - x i) j) =
          ∑ j ∈ univ.erase i, leeRank (x j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]
      rw [hrest, Function.update_self]
      exact Nat.add_le_add_right (leeRank_one_sub_lt hx.1).le _
    · exact le_rfl
  have hex : ∃ x ∈ A, ∑ j : Fin n, leeRank (f x j) < ∑ j : Fin n, leeRank (x j) := by
    by_contra hall; push Not at hall
    have hfx_mem : ∀ x ∈ A, f x = x := fun x hx ↦ by
      by_contra hne_x
      dsimp [f] at hne_x
      split_ifs at hne_x with hcond
      · have hlt : ∑ j : Fin n, leeRank (f x j) < ∑ j : Fin n, leeRank (x j) := by
          dsimp [f]; rw [ite_eq_left hcond]
          rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
          have hrest : ∑ j ∈ univ.erase i, leeRank (Function.update x i (1 - x i) j) =
              ∑ j ∈ univ.erase i, leeRank (x j) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]
          rw [hrest, Function.update_self]
          exact Nat.add_lt_add_right (leeRank_one_sub_lt hcond.1) _
        exact (hall x hx).not_gt hlt
      · exact hne_x rfl
    apply hne
    ext y; rw [leePosCompress, Finset.mem_image]
    refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun hy ↦ ⟨y, hy, hfx_mem y hy⟩⟩
    have hfx : f x = x := hfx_mem x hx
    change f x = y at heq
    rw [hfx] at heq
    exact heq ▸ hx
  rw [hsum_eq, leeRankSum]
  obtain ⟨x₀, hx₀, hlt⟩ := hex
  exact Finset.sum_lt_sum hle ⟨x₀, hx₀, hlt⟩

private lemma leeRankSum_leeNegCompress_lt {n : ℕ} {i : Fin n} {A : Finset (Fin n → ℤ)}
    (hne : leeNegCompress i A ≠ A) : leeRankSum (leeNegCompress i A) < leeRankSum A := by
  let f : (Fin n → ℤ) → (Fin n → ℤ) := fun x ↦
    let y := Function.update x i (-x i)
    if x i < 0 ∧ y ∉ A then y else x
  have hinj : Set.InjOn f A := by
    intro x₁ hx₁ x₂ hx₂ h
    dsimp [f] at h
    split_ifs at h with h₁ h₂ h₂
    · have hi : -x₁ i = -x₂ i := by
        have h0 := congrFun h i; simpa using h0
      ext j; by_cases hj : j = i
      · subst hj; omega
      · have hj' := congrFun h j; simpa [hj] using hj'
    · exact False.elim (h₁.2 (h ▸ mem_coe.mp hx₂))
    · exact False.elim (h₂.2 (h.symm ▸ mem_coe.mp hx₁))
    · exact h
  have hsum_eq : leeRankSum (leeNegCompress i A) = ∑ x ∈ A, ∑ j : Fin n, leeRank (f x j) := by
    change ∑ y ∈ A.image f, ∑ j : Fin n, leeRank (y j) = _
    rw [Finset.sum_image hinj]
  have hle : ∀ x ∈ A, ∑ j : Fin n, leeRank (f x j) ≤ ∑ j : Fin n, leeRank (x j) := fun x _ ↦ by
    dsimp [f]; split_ifs with hx
    · rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
      have hrest : ∑ j ∈ univ.erase i, leeRank (Function.update x i (-x i) j) =
          ∑ j ∈ univ.erase i, leeRank (x j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]
      rw [hrest, Function.update_self]
      exact Nat.add_le_add_right (leeRank_neg_lt hx.1).le _
    · exact le_rfl
  have hex : ∃ x ∈ A, ∑ j : Fin n, leeRank (f x j) < ∑ j : Fin n, leeRank (x j) := by
    by_contra hall; push Not at hall
    have hfx_mem : ∀ x ∈ A, f x = x := fun x hx ↦ by
      by_contra hne_x
      dsimp [f] at hne_x
      split_ifs at hne_x with hcond
      · have hlt : ∑ j : Fin n, leeRank (f x j) < ∑ j : Fin n, leeRank (x j) := by
          dsimp [f]; rw [ite_eq_left hcond]
          rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
          have hrest : ∑ j ∈ univ.erase i, leeRank (Function.update x i (-x i) j) =
              ∑ j ∈ univ.erase i, leeRank (x j) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]
          rw [hrest, Function.update_self]
          exact Nat.add_lt_add_right (leeRank_neg_lt hcond.1) _
        exact (hall x hx).not_gt hlt
      · exact hne_x rfl
    apply hne
    ext y; rw [leeNegCompress, Finset.mem_image]
    refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun hy ↦ ⟨y, hy, hfx_mem y hy⟩⟩
    have hfx : f x = x := hfx_mem x hx
    change f x = y at heq
    rw [hfx] at heq
    exact heq ▸ hx
  rw [hsum_eq, leeRankSum]
  obtain ⟨x₀, hx₀, hlt⟩ := hex
  exact Finset.sum_lt_sum hle ⟨x₀, hx₀, hlt⟩

private def IsLeeRankDownClosed {n : ℕ} (A : Finset (Fin n → ℤ)) : Prop :=
  ∀ x ∈ A, ∀ i : Fin n, ∀ c : ℤ, leeRank c ≤ leeRank (x i) → Function.update x i c ∈ A

private lemma mem_of_leePosCompress_eq_self {n : ℕ} {i : Fin n} {A : Finset (Fin n → ℤ)}
    (hfix : leePosCompress i A = A) {x : Fin n → ℤ} (hx : x ∈ A) (hpos : 0 < x i) :
    Function.update x i (1 - x i) ∈ A := by
  by_contra hnot
  have himg : Function.update x i (1 - x i) ∈ leePosCompress i A := by
    rw [leePosCompress, Finset.mem_image]
    exact ⟨x, hx, by simp [hpos, hnot]⟩
  exact hnot (hfix ▸ himg)

private lemma mem_of_leeNegCompress_eq_self {n : ℕ} {i : Fin n} {A : Finset (Fin n → ℤ)}
    (hfix : leeNegCompress i A = A) {x : Fin n → ℤ} (hx : x ∈ A) (hneg : x i < 0) :
    Function.update x i (-x i) ∈ A := by
  by_contra hnot
  have himg : Function.update x i (-x i) ∈ leeNegCompress i A := by
    rw [leeNegCompress, Finset.mem_image]
    exact ⟨x, hx, by simp [hneg, hnot]⟩
  exact hnot (hfix ▸ himg)

private lemma isLeeRankDownClosed_of_compressed {n : ℕ} {A : Finset (Fin n → ℤ)}
    (hpos : ∀ i : Fin n, leePosCompress i A = A) (hneg : ∀ i : Fin n, leeNegCompress i A = A) :
    IsLeeRankDownClosed A := by
  intro x hx i c hc
  have hstep : ∀ d : ℕ, ∀ x ∈ A, leeRank (x i) = d →
      ∀ c : ℤ, leeRank c ≤ d → Function.update x i c ∈ A := by
    intro d
    induction d with
    | zero =>
      intro x hx hrank c hc
      have hc0 : leeRank c = 0 := Nat.eq_zero_of_le_zero hc
      have hx0 : x i = 0 := by dsimp [leeRank] at hrank; split_ifs at hrank <;> omega
      have hce : c = 0 := by dsimp [leeRank] at hc0; split_ifs at hc0 <;> omega
      rwa [hce, ← hx0, Function.update_eq_self]
    | succ d ih =>
      intro x hx hrank c hc
      rcases eq_or_lt_of_le hc with heq | hlt
      · have hxc : c = x i := by
          dsimp [leeRank] at heq hrank
          split_ifs at heq hrank <;> omega
        rwa [hxc, Function.update_eq_self]
      · have hstep_mem : ∃ z : ℤ, leeRank z = d ∧ Function.update x i z ∈ A := by
          rcases lt_trichotomy (x i) 0 with hxi | hxi | hxi
          · refine ⟨-x i, ?_, mem_of_leeNegCompress_eq_self (hneg i) hx hxi⟩
            dsimp [leeRank] at hrank ⊢
            rw [ite_eq_left (le_of_lt hxi)] at hrank
            rw [ite_eq_right (by omega)]
            omega
          · dsimp [leeRank] at hrank; simp [hxi] at hrank
          · refine ⟨1 - x i, ?_, mem_of_leePosCompress_eq_self (hpos i) hx hxi⟩
            dsimp [leeRank] at hrank ⊢
            rw [ite_eq_right (by omega)] at hrank
            rw [ite_eq_left (by omega)]
            omega
        obtain ⟨z, hzrank, hzmem⟩ := hstep_mem
        have := ih (Function.update x i z) hzmem (by simpa using hzrank) c (by omega)
        simpa [Function.update_idem] using this
  exact hstep (leeRank (x i)) x hx rfl c hc

private lemma exists_isLeeRankDownClosed_card_eq {n m : ℕ} (A : Finset (Fin n → ℤ))
    (hA : IsLeeAnticode A m) :
    ∃ A' : Finset (Fin n → ℤ), IsLeeRankDownClosed A' ∧ IsLeeAnticode A' m ∧ #A' = #A := by
  let w := leeRankSum A
  have hw : leeRankSum A = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing A with
  | ind w ih =>
    by_cases hpos : ∀ i : Fin n, leePosCompress i A = A
    · by_cases hneg : ∀ i : Fin n, leeNegCompress i A = A
      · exact ⟨A, isLeeRankDownClosed_of_compressed hpos hneg, hA, rfl⟩
      · push Not at hneg; obtain ⟨i, hi⟩ := hneg
        have hlt : leeRankSum (leeNegCompress i A) < w := hw ▸ leeRankSum_leeNegCompress_lt hi
        obtain ⟨A', hA'dc, hA'anti, hA'card⟩ :=
          ih _ hlt (leeNegCompress i A) (isLeeAnticode_leeNegCompress i hA) rfl
        exact ⟨A', hA'dc, hA'anti, hA'card.trans (card_leeNegCompress i A)⟩
    · push Not at hpos; obtain ⟨i, hi⟩ := hpos
      have hlt : leeRankSum (leePosCompress i A) < w := hw ▸ leeRankSum_leePosCompress_lt hi
      obtain ⟨A', hA'dc, hA'anti, hA'card⟩ :=
        ih _ hlt (leePosCompress i A) (isLeeAnticode_leePosCompress i hA) rfl
      exact ⟨A', hA'dc, hA'anti, hA'card.trans (card_leePosCompress i A)⟩

private lemma pair_dist_witness {n : ℕ} {A : Finset (Fin n → ℤ)} (hA : IsLeeRankDownClosed A)
    (u : Fin n → ℤ) {v : Fin n → ℤ} (hv : v ∈ A) :
    ∃ v' ∈ A, ∀ i : Fin n,
      (u i - v' i).natAbs =
        (leeToPair (u i)).1 + (leeToPair (v i)).1 +
          if ((leeToPair (u i)).2 || (leeToPair (v i)).2) then 1 else 0 := by
  let w : Fin n → ℤ := fun i ↦
    let p := leeToPair (u i)
    let q := leeToPair (v i)
    if p.2 = true ∧ q.2 = true then pairToLee (q.1, false)
    else if p.2 = false ∧ q.2 = false ∧ 0 < q.1 then pairToLee (q.1 - 1, true)
    else v i
  have hw_rank (i : Fin n) : leeRank (w i) ≤ leeRank (v i) := by
    dsimp [w]
    split_ifs with h1 h2
    · rw [leeRank_pairToLee]
      have hq : v i = pairToLee (leeToPair (v i)) := (pairToLee_leeToPair (v i)).symm
      conv_rhs => rw [hq, show leeToPair (v i) = ((leeToPair (v i)).1, true) from
        Prod.ext rfl h1.2, leeRank_pairToLee]
      simp
    · rw [leeRank_pairToLee]
      have hq : v i = pairToLee (leeToPair (v i)) := (pairToLee_leeToPair (v i)).symm
      conv_rhs => rw [hq, show leeToPair (v i) = ((leeToPair (v i)).1, false) from
        Prod.ext rfl h2.2.1, leeRank_pairToLee]
      have _hq1 : 0 < (leeToPair (v i)).1 := h2.2.2
      simp only [↓reduceIte]
      omega
    · exact le_rfl
  have hw_mem_pref : ∀ k : ℕ, (hk : k ≤ n) →
      (fun i : Fin n ↦ if i.val < k then w i else v i) ∈ A := by
    intro k hk
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      have ih' := ih (by omega)
      let prev : Fin n → ℤ := fun i ↦ if i.val < k then w i else v i
      let idx : Fin n := ⟨k, hk⟩
      have heq : (fun i : Fin n ↦ if i.val < k + 1 then w i else v i) =
          Function.update prev idx (w idx) := by
        ext i; dsimp only [prev]; by_cases hi : i = idx
        · subst hi; simp [idx]
        · have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          split_ifs <;> omega
      rw [heq]
      refine hA prev ih' idx (w idx) ?_
      have hprev : prev idx = v idx := by simp [prev, idx]
      rw [hprev]; exact hw_rank idx
  refine ⟨w, ?_, fun i ↦ ?_⟩
  · simpa using hw_mem_pref n le_rfl
  · dsimp only [w]
    set k := (leeToPair (u i)).1
    set l := (leeToPair (v i)).1
    have hu_eq : u i = pairToLee (k, (leeToPair (u i)).2) :=
      (pairToLee_leeToPair (u i)).symm
    have hv_eq : v i = pairToLee (l, (leeToPair (v i)).2) :=
      (pairToLee_leeToPair (v i)).symm
    cases hpu : (leeToPair (u i)).2 <;> cases hpv : (leeToPair (v i)).2 <;>
      simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, false_and,
        true_and, and_self, ↓reduceIte]
    · by_cases hq0 : 0 < l
      · rw [ite_eq_left hq0, hu_eq, hpu]
        dsimp [pairToLee]
        omega
      · rw [ite_eq_right hq0, hu_eq, hv_eq, hpu, hpv]
        have h0 : l = 0 := by omega
        simp [h0, pairToLee]
    · rw [hu_eq, hv_eq, hpu, hpv]
      dsimp [pairToLee]; omega
    · rw [hu_eq, hv_eq, hpu, hpv]
      dsimp [pairToLee]; omega
    · rw [hu_eq, hpu]
      dsimp [pairToLee]; omega

end AhlswedeBlinovsky

/-! ### 2. Fiber-pairing reduction to Kleitman's theorem -/

section FiberPairing

private def fiberBound (n m s : ℕ) : ℕ :=
  if m % 2 = 0 then
    ∑ j ∈ Finset.range (min n (m / 2 - s) + 1), n.choose j
  else
    2 * ∑ j ∈ Finset.range (min (n - 1) (m / 2 - s) + 1), (n - 1).choose j

private lemma fiberBound_even (n r s : ℕ) :
    fiberBound n (2 * r) s = ∑ j ∈ Finset.range (min n (r - s) + 1), n.choose j := by
  simp [fiberBound]

private lemma fiberBound_odd (n r s : ℕ) :
    fiberBound n (2 * r + 1) s =
      2 * ∑ j ∈ Finset.range (min (n - 1) (r - s) + 1), (n - 1).choose j := by
  simp [fiberBound, show (2 * r + 1) / 2 = r by omega]

private lemma fiberBound_eq_two_pow {n m s : ℕ} (hn : 1 ≤ n) (hs : s + n + m / 2 < m + 1) :
    fiberBound n m s = 2 ^ n := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show r + r = 2 * r by omega, fiberBound_even]
    have hmin : min n (r - s) = n := by omega
    rw [hmin, Nat.sum_range_choose]
  · rw [fiberBound_odd]
    have hmin : min (n - 1) (r - s) = n - 1 := by omega
    rw [hmin, Nat.sum_range_choose, ← pow_succ', show n - 1 + 1 = n by omega]

private lemma fiberBound_add_partner {n m s : ℕ} (hn : 1 ≤ n)
    (h1 : m + 1 ≤ s + n + m / 2) (h2 : 2 * s + n ≤ m) :
    fiberBound n m s + fiberBound n m (m + 1 - n - s) = 2 ^ n := by
  set sp := m + 1 - n - s
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show r + r = 2 * r by omega] at h1 h2 ⊢
    rw [fiberBound_even, fiberBound_even]
    set a := r - s
    have ha_lt : a < n := by omega
    have hsp : r - sp = n - 1 - a := by omega
    rw [min_eq_right ha_lt.le, hsp, min_eq_right (by omega : n - 1 - a ≤ n)]
    have hbij : ∑ j ∈ Finset.range (n - 1 - a + 1), n.choose j =
        ∑ k ∈ Finset.Ico (a + 1) (n + 1), n.choose k := by
      refine Finset.sum_nbij' (fun j ↦ n - j) (fun k ↦ n - k) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro j hj; rw [Finset.mem_range] at hj; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact (Nat.choose_symm (by omega)).symm
    have hunion : Finset.range (a + 1) ∪ Finset.Ico (a + 1) (n + 1) = Finset.range (n + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (a + 1)) (Finset.Ico (a + 1) (n + 1)) := by
      rw [Finset.disjoint_left]; intro j h1' h2'
      rw [Finset.mem_range] at h1'; rw [Finset.mem_Ico] at h2'; omega
    rw [hbij, ← Finset.sum_union hdisj, hunion, Nat.sum_range_choose]
  · rw [fiberBound_odd, fiberBound_odd]
    set a := r - s
    have hhalf : (2 * r + 1) / 2 = r := by omega
    rw [hhalf] at h1
    have ha_lt : a < n - 1 := by omega
    have hsp : r - sp = (n - 1) - 1 - a := by omega
    rw [min_eq_right ha_lt.le, hsp, min_eq_right (by omega : (n - 1) - 1 - a ≤ n - 1)]
    have hbij : ∑ j ∈ Finset.range ((n - 1) - 1 - a + 1), (n - 1).choose j =
        ∑ k ∈ Finset.Ico (a + 1) n, (n - 1).choose k := by
      refine Finset.sum_nbij' (fun j ↦ (n - 1) - j) (fun k ↦ (n - 1) - k) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro j hj; rw [Finset.mem_range] at hj; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact (Nat.choose_symm (by omega)).symm
    have hunion : Finset.range (a + 1) ∪ Finset.Ico (a + 1) n = Finset.range n := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (a + 1)) (Finset.Ico (a + 1) n) := by
      rw [Finset.disjoint_left]; intro j h1' h2'
      rw [Finset.mem_range] at h1'; rw [Finset.mem_Ico] at h2'; omega
    rw [← Nat.mul_add, hbij, ← Finset.sum_union hdisj, hunion]
    have hr : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
    rw [hr, Nat.sum_range_choose, ← pow_succ', show (n - 1) + 1 = n by omega]

private lemma card_le_fiberBound_of_diam {n d : ℕ} (hd : d < n)
    {G : Finset (Finset (Fin n))} (hG : ∀ S ∈ G, ∀ T ∈ G, #(symmDiff S T) ≤ d) :
    #G ≤ fiberBound n d 0 := by
  let toBool : Finset (Fin n) → (Fin n → Bool) := fun S i ↦ decide (i ∈ S)
  have htb_inj : Function.Injective toBool := fun S T h ↦ by
    ext i; have hi := congrFun h i; simpa [toBool] using hi
  have hdist (S T : Finset (Fin n)) :
      hammingDist (toBool S) (toBool T) = #(symmDiff S T) := by
    rw [hammingDist]; congr 1; ext i
    simp only [toBool, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
  let B : Finset (Fin n → Bool) := G.image toBool
  have hB_anti : IsAnticode B d := by
    rw [isAnticode_iff]
    intro x hx y hy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hy
    rw [hdist]; exact hG S hS T hT
  have hle := card_le_maxAnticodeCard hB_anti
  rw [Finset.card_image_of_injective G htb_inj] at hle
  rcases Nat.even_or_odd d with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t = 2 * t by omega] at hd hle ⊢
    have hkl := maxAnticodeCard_binary_even (ι := Fin n) (α := Bool)
      Fintype.card_bool (by simpa using hd)
    rw [Fintype.card_fin] at hkl
    rw [fiberBound_even, Nat.sub_zero, min_eq_right (by omega)]
    exact hle.trans_eq hkl
  · have hkl := maxAnticodeCard_binary_odd (ι := Fin n) (α := Bool)
      Fintype.card_bool (by simpa using hd)
    rw [Fintype.card_fin] at hkl
    rw [fiberBound_odd, Nat.sub_zero, min_eq_right (by omega)]
    exact hle.trans_eq hkl

private lemma card_le_fiberBound_of_union {n m s : ℕ} (hs : m < 2 * s + n) (hs2 : 2 * s ≤ m)
    {G : Finset (Finset (Fin n))} (hG : ∀ S ∈ G, ∀ T ∈ G, #(S ∪ T) ≤ m - 2 * s) :
    #G ≤ fiberBound n m s := by
  have hd : m - 2 * s < n := by omega
  have hsd : ∀ S ∈ G, ∀ T ∈ G, #(symmDiff S T) ≤ m - 2 * s := fun S hS T hT ↦
    (Finset.card_le_card (Finset.symmDiff_subset_union)).trans (hG S hS T hT)
  have hfb := card_le_fiberBound_of_diam hd hsd
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show r + r = 2 * r by omega] at hfb ⊢
    rw [show 2 * r - 2 * s = 2 * (r - s) by omega, fiberBound_even, Nat.sub_zero] at hfb
    simpa [fiberBound_even] using hfb
  · rw [show 2 * r + 1 - 2 * s = 2 * (r - s) + 1 by omega, fiberBound_odd, Nat.sub_zero] at hfb
    simpa [fiberBound_odd] using hfb

private lemma card_weightSlice_le_of_le {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ M : ℕ}
    (hs : s₁ ≤ s₂) (hM : s₂ ≤ M) :
    #(Finset.univ.filter fun k : Fin n → Fin (M + 1) ↦ ∑ i, (k i).val = s₁) ≤
      #(Finset.univ.filter fun k : Fin n → Fin (M + 1) ↦ ∑ i, (k i).val = s₂) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let g (k : Fin n → Fin (M + 1)) (i : Fin n) : Fin (M + 1) :=
    if i = i₀ then ⟨min ((k i).val + (s₂ - s₁)) M, by omega⟩ else k i
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro k hk
    rw [mem_coe, Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsum := hk.2
    have hki₀ : (k i₀).val ≤ s₁ := by
      have h1 : (k i₀).val ≤ ∑ i : Fin n, (k i).val :=
        Finset.single_le_sum (f := fun i ↦ (k i).val) (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀)
      omega
    have hmin : min ((k i₀).val + (s₂ - s₁)) M = (k i₀).val + (s₂ - s₁) := by omega
    rw [← Finset.add_sum_erase _ _ (mem_univ i₀)] at hsum ⊢
    have hrest : ∑ x ∈ univ.erase i₀, (g k x).val = ∑ x ∈ univ.erase i₀, (k x).val :=
      Finset.sum_congr rfl fun x hx ↦ by simp [g, (mem_erase.mp hx).1]
    have hg0 : (g k i₀).val = (k i₀).val + (s₂ - s₁) := by simp [g, hmin]
    rw [hrest, hg0]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [mem_coe, Finset.mem_filter] at hk₁ hk₂
    have hk1 : (k₁ i₀).val ≤ s₁ := by
      have h1 : (k₁ i₀).val ≤ ∑ i : Fin n, (k₁ i).val :=
        Finset.single_le_sum (f := fun i ↦ (k₁ i).val) (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀)
      omega
    have hk2 : (k₂ i₀).val ≤ s₁ := by
      have h1 : (k₂ i₀).val ≤ ∑ i : Fin n, (k₂ i).val :=
        Finset.single_le_sum (f := fun i ↦ (k₂ i).val) (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀)
      omega
    ext i; by_cases hi : i = i₀
    · subst hi
      have h := congrArg (fun f : Fin n → Fin (M + 1) ↦ (f i₀).val) heq
      simp only [g, ↓reduceIte] at h
      omega
    · have h := congrArg (fun f : Fin n → Fin (M + 1) ↦ (f i).val) heq
      simp only [g, hi, ↓reduceIte] at h
      exact h

private lemma leeSphere_eq_sum_fiberBound {n : ℕ} (r : ℕ) :
    #(leeSphere (0 : Fin n → ℤ) r) =
      ∑ s ∈ Finset.range (r + 1),
        #(Finset.univ.filter fun k : Fin n → Fin (r + 1) ↦ ∑ i, (k i).val = s) *
          fiberBound n (2 * r) s := by
  let K (s : ℕ) : Finset (Fin n → Fin (r + 1)) :=
    Finset.univ.filter fun k ↦ ∑ i, (k i).val = s
  let G (s : ℕ) : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S ↦ #S ≤ r - s
  have hG_card (s : ℕ) : #(G s) = fiberBound n (2 * r) s := by
    rw [fiberBound_even]
    have hbi : G s = (Finset.range (min n (r - s) + 1)).biUnion fun j ↦
        (Finset.univ : Finset (Fin n)).powersetCard j := by
      ext S
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hS
        exact ⟨#S, ⟨by have := S.card_le_univ; rw [Fintype.card_fin] at this; omega, rfl⟩⟩
      · rintro ⟨j, hlt, hj⟩; omega
    rw [hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro S hSa hSb
      rw [Finset.mem_powersetCard] at hSa hSb
      exact hab (hSa.2.symm.trans hSb.2)
  let Φ (x : Fin n → ℤ) (hx : x ∈ leeSphere (0 : Fin n → ℤ) r) :
      Σ s : Fin (r + 1), (Fin n → Fin (r + 1)) × Finset (Fin n) :=
    have hx_le : ∑ i : Fin n, (leeToPair (x i)).1 +
        #(Finset.univ.filter fun i : Fin n ↦ (leeToPair (x i)).2 = true) ≤ r := by
      rw [mem_leeSphere, leeDist_zero_left, leeNorm_def] at hx
      have hcoord : ∀ i : Fin n,
          (x i).natAbs = (leeToPair (x i)).1 + if (leeToPair (x i)).2 then 1 else 0 := fun i ↦ by
        conv_lhs => rw [← pairToLee_leeToPair (x i), natAbs_pairToLee_eq]
      simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, smul_eq_mul, mul_one] at hx
      exact hx
    ⟨⟨∑ i : Fin n, (leeToPair (x i)).1, by omega⟩,
      (fun i ↦ ⟨(leeToPair (x i)).1, by
        have h1 : (leeToPair (x i)).1 ≤ ∑ j : Fin n, (leeToPair (x j)).1 :=
          Finset.single_le_sum (f := fun j ↦ (leeToPair (x j)).1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega⟩,
      Finset.univ.filter fun i : Fin n ↦ (leeToPair (x i)).2 = true)⟩
  let f : (Fin n → ℤ) → Σ s : Fin (r + 1), (Fin n → Fin (r + 1)) × Finset (Fin n) :=
    fun x ↦ if hx : x ∈ leeSphere (0 : Fin n → ℤ) r then Φ x hx else ⟨0, (fun _ ↦ 0, ∅)⟩
  let Ψ (p : Σ s : Fin (r + 1), (Fin n → Fin (r + 1)) × Finset (Fin n)) : Fin n → ℤ :=
    fun i ↦ pairToLee ((p.2.1 i).val, decide (i ∈ p.2.2))
  let T := (Finset.univ : Finset (Fin (r + 1))).sigma fun s ↦ K s.val ×ˢ G s.val
  have hbij : #(leeSphere (0 : Fin n → ℤ) r) = #T := by
    refine Finset.card_nbij' f Ψ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_coe] at hx
      dsimp only [f]; rw [dite_eq_left hx, mem_coe, Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · simp [K, Φ]
      · rw [mem_leeSphere, leeDist_zero_left, leeNorm_def] at hx
        have hcoord : ∀ i : Fin n,
            (x i).natAbs = (leeToPair (x i)).1 + if (leeToPair (x i)).2 then 1 else 0 := fun i ↦ by
          conv_lhs => rw [← pairToLee_leeToPair (x i), natAbs_pairToLee_eq]
        simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, smul_eq_mul, mul_one] at hx
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Φ]
        omega
    · intro p hp
      rw [mem_coe, Finset.mem_sigma, Finset.mem_product] at hp
      rcases p with ⟨s, k, S⟩
      have hkS : ∑ i, (k i).val = s.val ∧ #S ≤ r - s.val := by
        simpa [K, G] using hp.2
      rw [mem_coe, mem_leeSphere, leeDist_zero_left, leeNorm_def]
      simp_rw [Ψ, natAbs_pairToLee_eq]
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ decide (i ∈ S) = true) = S := by
        ext i; simp
      rw [hfilt, hkS.1]; omega
    · intro x hx
      rw [mem_coe] at hx
      dsimp only [f]; rw [dite_eq_left hx]
      ext i; dsimp [Ψ, Φ]
      have hdec : decide (i ∈ Finset.univ.filter fun j : Fin n ↦ (leeToPair (x j)).2 = true) =
          (leeToPair (x i)).2 := by
        by_cases h : (leeToPair (x i)).2 = true <;> simp [h]
      rw [hdec, pairToLee_leeToPair]
    · intro p hp
      rw [mem_coe, Finset.mem_sigma, Finset.mem_product] at hp
      rcases p with ⟨s, k, S⟩
      have hkS : ∑ i, (k i).val = s.val ∧ #S ≤ r - s.val := by
        simpa [K, G] using hp.2
      have hmem : Ψ ⟨s, k, S⟩ ∈ leeSphere (0 : Fin n → ℤ) r := by
        rw [mem_leeSphere, leeDist_zero_left, leeNorm_def]
        simp_rw [Ψ, natAbs_pairToLee_eq]
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul, mul_one]
        have hfilt : Finset.univ.filter (fun i : Fin n ↦ decide (i ∈ S) = true) = S := by
          ext i; simp
        rw [hfilt, hkS.1]; omega
      dsimp only [f]; rw [dite_eq_left hmem]
      ext
      · simp [Φ, Ψ, leeToPair_pairToLee, hkS.1]
      · refine heq_of_eq (Prod.ext ?_ ?_)
        · ext i; simp [Φ, Ψ, leeToPair_pairToLee]
        · ext i; simp [Φ, Ψ, leeToPair_pairToLee]
  rw [hbij, Finset.card_sigma, Fin.sum_univ_eq_sum_range (fun s ↦ #(K s ×ˢ G s))]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.card_product, hG_card]

private lemma doubleLeeSphere_eq_sum_fiberBound {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    #(doubleLeeSphere (0 : Fin n → ℤ) (Pi.single ⟨0, hn⟩ 1) r) =
      ∑ s ∈ Finset.range (r + 1),
        #(Finset.univ.filter fun k : Fin n → Fin (r + 1) ↦ ∑ i, (k i).val = s) *
          fiberBound n (2 * r + 1) s := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℤ := Pi.single i₀ 1
  let K (s : ℕ) : Finset (Fin n → Fin (r + 1)) :=
    Finset.univ.filter fun k ↦ ∑ i, (k i).val = s
  let G (s : ℕ) : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S ↦ #(S.erase i₀) ≤ r - s
  have hG_card (s : ℕ) : #(G s) = fiberBound n (2 * r + 1) s := by
    rw [fiberBound_odd]
    let B : Finset (Finset {k : Fin n // k ≠ i₀}) :=
      Finset.univ.filter fun T ↦ #T ≤ r - s
    have hbij : #(G s) = 2 * #B := by
      have hcard_prod : #(G s) = #((Finset.univ : Finset Bool) ×ˢ B) := by
        refine Finset.card_nbij'
          (fun S ↦ (decide (i₀ ∈ S), Finset.univ.filter fun k : {k : Fin n // k ≠ i₀} ↦ k.1 ∈ S))
          (fun p ↦ (if p.1 then {i₀} else ∅) ∪ p.2.map ⟨Subtype.val, Subtype.val_injective⟩)
          ?_ ?_ ?_ ?_
        · intro S hS
          rw [mem_coe] at hS
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hS
          rw [mem_coe, Finset.mem_product]
          refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hcard_eq : #(Finset.univ.filter fun k : {k : Fin n // k ≠ i₀} ↦ k.1 ∈ S) =
              #(S.erase i₀) := by
            refine Finset.card_nbij (fun k ↦ k.1)
              (fun k hk ↦ mem_coe.mpr (Finset.mem_erase.mpr
                ⟨k.2, (Finset.mem_filter.mp (mem_coe.mp hk)).2⟩))
              (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_)
            rw [mem_coe, Finset.mem_erase] at hj
            exact ⟨⟨j, hj.1⟩, mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩), rfl⟩
          rwa [hcard_eq]
        · intro p hp
          rw [mem_coe, Finset.mem_product] at hp
          have hp2 : #p.2 ≤ r - s := by simpa [B] using hp.2
          rw [mem_coe]
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
          have herase : ((if p.1 then {i₀} else ∅) ∪
              p.2.map ⟨Subtype.val, Subtype.val_injective⟩).erase i₀ =
              p.2.map ⟨Subtype.val, Subtype.val_injective⟩ := by
            ext j; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨hne, hj | ⟨k, hk, rfl⟩⟩
              · cases hb : p.1
                · simp [hb] at hj
                · simp only [hb, ↓reduceIte, Finset.mem_singleton] at hj
                  exact False.elim (hne hj)
              · exact ⟨k, hk, rfl⟩
            · rintro ⟨k, hk, rfl⟩
              exact ⟨k.2, Or.inr ⟨k, hk, rfl⟩⟩
          rw [herase, Finset.card_map]; exact hp2
        · intro S _
          ext j; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
            Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
          by_cases hj : j = i₀
          · subst hj; by_cases hmem : i₀ ∈ S <;> simp [hmem]
          · by_cases hmem : j ∈ S
            · refine ⟨fun _ ↦ hmem, fun _ ↦ Or.inr ⟨j, hj, hmem, rfl⟩⟩
            · refine ⟨?_, fun h ↦ False.elim (hmem h)⟩
              rintro (h0 | ⟨k, _, hk, rfl⟩)
              · cases hdec : decide (i₀ ∈ S)
                · simp only [hdec, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty] at h0
                · simp only [hdec, ↓reduceIte, Finset.mem_singleton] at h0
                  exact False.elim (hj h0)
              · exact hk
        · intro p _
          rcases p with ⟨b, T⟩
          ext1
          · simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
              Subtype.exists]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
                decide_eq_false_iff_not]
              rintro (h | ⟨k, hk, _, hki⟩)
              · exact False.elim h
              · exact hk hki
            · simp
          · ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
            cases b <;> simp [k.2]
      rw [hcard_prod, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    have hB_card : #B = ∑ j ∈ Finset.range (min (n - 1) (r - s) + 1), (n - 1).choose j := by
      have hcard_sub : Fintype.card {k : Fin n // k ≠ i₀} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      have hbi : B = (Finset.range (min (n - 1) (r - s) + 1)).biUnion fun j ↦
          (Finset.univ : Finset {k : Fin n // k ≠ i₀}).powersetCard j := by
        ext T
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro hT
          have hle := T.card_le_univ
          rw [hcard_sub] at hle
          exact ⟨#T, ⟨by omega, rfl⟩⟩
        · rintro ⟨j, hlt, hj⟩; omega
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.card_powersetCard, Finset.card_univ, hcard_sub]
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro T hTa hTb
        rw [Finset.mem_powersetCard] at hTa hTb
        exact hab (hTa.2.symm.trans hTb.2)
    rw [hbij, hB_card]
  have hmem_double (x : Fin n → ℤ) :
      x ∈ doubleLeeSphere (0 : Fin n → ℤ) e₀ r ↔
        ∑ i : Fin n, (leeToPair (x i)).1 +
          #((Finset.univ.filter fun i : Fin n ↦ (leeToPair (x i)).2 = true).erase i₀) ≤ r := by
    rw [mem_doubleLeeSphere, leeDist_zero_left, leeDist_def, leeNorm_def, leeNorm_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, ((e₀ - x) j).natAbs =
        ∑ j ∈ Finset.univ.erase i₀, (x j).natAbs := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [e₀, (Finset.mem_erase.mp hj).1]
    have hcoord0 : (x i₀).natAbs =
        (leeToPair (x i₀)).1 + if (leeToPair (x i₀)).2 then 1 else 0 := by
      conv_lhs => rw [← pairToLee_leeToPair (x i₀), natAbs_pairToLee_eq]
    have hcoord1 : ((e₀ - x) i₀).natAbs =
        (leeToPair (x i₀)).1 + if (leeToPair (x i₀)).2 then 0 else 1 := by
      rw [Pi.sub_apply, show e₀ i₀ - x i₀ = -(x i₀ - 1) by simp [e₀], Int.natAbs_neg]
      conv_lhs => rw [← pairToLee_leeToPair (x i₀), natAbs_pairToLee_sub_one_eq]
    have hrest_pair : ∑ j ∈ Finset.univ.erase i₀, (x j).natAbs =
        ∑ j ∈ Finset.univ.erase i₀, (leeToPair (x j)).1 +
          #((Finset.univ.filter fun i : Fin n ↦ (leeToPair (x i)).2 = true).erase i₀) := by
      have hc : ∀ j : Fin n,
          (x j).natAbs = (leeToPair (x j)).1 + if (leeToPair (x j)).2 then 1 else 0 := fun j ↦ by
        conv_lhs => rw [← pairToLee_leeToPair (x j), natAbs_pairToLee_eq]
      simp_rw [hc, Finset.sum_add_distrib]
      congr 1
      have hf : (Finset.univ.filter fun i : Fin n ↦ (leeToPair (x i)).2 = true).erase i₀ =
          (Finset.univ.erase i₀).filter fun i : Fin n ↦ (leeToPair (x i)).2 = true := by
        ext i; simp [and_comm]
      rw [hf, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        mul_one]
    have hsum_k : ∑ i : Fin n, (leeToPair (x i)).1 =
        (leeToPair (x i₀)).1 + ∑ j ∈ Finset.univ.erase i₀, (leeToPair (x j)).1 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    rw [hrest, hcoord0, hcoord1, hrest_pair, hsum_k]
    cases (leeToPair (x i₀)).2 <;> simp <;> omega
  let Φ (x : Fin n → ℤ) (hx : x ∈ doubleLeeSphere (0 : Fin n → ℤ) e₀ r) :
      Σ s : Fin (r + 1), (Fin n → Fin (r + 1)) × Finset (Fin n) :=
    have hx' := (hmem_double x).mp hx
    ⟨⟨∑ i : Fin n, (leeToPair (x i)).1, by omega⟩,
      (fun i ↦ ⟨(leeToPair (x i)).1, by
        have h1 : (leeToPair (x i)).1 ≤ ∑ j : Fin n, (leeToPair (x j)).1 :=
          Finset.single_le_sum (f := fun j ↦ (leeToPair (x j)).1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega⟩,
      Finset.univ.filter fun i : Fin n ↦ (leeToPair (x i)).2 = true)⟩
  let f : (Fin n → ℤ) → Σ s : Fin (r + 1), (Fin n → Fin (r + 1)) × Finset (Fin n) :=
    fun x ↦ if hx : x ∈ doubleLeeSphere (0 : Fin n → ℤ) e₀ r then Φ x hx else ⟨0, (fun _ ↦ 0, ∅)⟩
  let Ψ (p : Σ s : Fin (r + 1), (Fin n → Fin (r + 1)) × Finset (Fin n)) : Fin n → ℤ :=
    fun i ↦ pairToLee ((p.2.1 i).val, decide (i ∈ p.2.2))
  let T := (Finset.univ : Finset (Fin (r + 1))).sigma fun s ↦ K s.val ×ˢ G s.val
  have hbij : #(doubleLeeSphere (0 : Fin n → ℤ) e₀ r) = #T := by
    refine Finset.card_nbij' f Ψ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_coe] at hx
      dsimp only [f]; rw [dite_eq_left hx, mem_coe, Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · simp [K, Φ]
      · have hx' := (hmem_double x).mp hx
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Φ]
        omega
    · intro p hp
      rw [mem_coe, Finset.mem_sigma, Finset.mem_product] at hp
      rcases p with ⟨s, k, S⟩
      have hkS : ∑ i, (k i).val = s.val ∧ #(S.erase i₀) ≤ r - s.val := by
        simpa [K, G] using hp.2
      rw [mem_coe, hmem_double]
      have hpair : ∀ i : Fin n, (leeToPair (Ψ ⟨s, k, S⟩ i)) = ((k i).val, decide (i ∈ S)) :=
        fun i ↦ leeToPair_pairToLee _
      have hk_sum : ∑ i : Fin n, (leeToPair (Ψ ⟨s, k, S⟩ i)).1 = s.val := by
        simp_rw [hpair]; exact hkS.1
      have hS_eq :
          (Finset.univ.filter fun i : Fin n ↦ (leeToPair (Ψ ⟨s, k, S⟩ i)).2 = true) = S := by
        ext i; simp [hpair]
      rw [hk_sum, hS_eq]; omega
    · intro x hx
      rw [mem_coe] at hx
      dsimp only [f]; rw [dite_eq_left hx]
      ext i; dsimp [Ψ, Φ]
      have hdec : decide (i ∈ Finset.univ.filter fun j : Fin n ↦ (leeToPair (x j)).2 = true) =
          (leeToPair (x i)).2 := by
        by_cases h : (leeToPair (x i)).2 = true <;> simp [h]
      rw [hdec, pairToLee_leeToPair]
    · intro p hp
      rw [mem_coe, Finset.mem_sigma, Finset.mem_product] at hp
      rcases p with ⟨s, k, S⟩
      have hkS : ∑ i, (k i).val = s.val ∧ #(S.erase i₀) ≤ r - s.val := by
        simpa [K, G] using hp.2
      have hmem : Ψ ⟨s, k, S⟩ ∈ doubleLeeSphere (0 : Fin n → ℤ) e₀ r := by
        rw [hmem_double]
        have hpair : ∀ i : Fin n, (leeToPair (Ψ ⟨s, k, S⟩ i)) = ((k i).val, decide (i ∈ S)) :=
          fun i ↦ leeToPair_pairToLee _
        have hk_sum : ∑ i : Fin n, (leeToPair (Ψ ⟨s, k, S⟩ i)).1 = s.val := by
          simp_rw [hpair]; exact hkS.1
        have hS_eq :
            (Finset.univ.filter fun i : Fin n ↦ (leeToPair (Ψ ⟨s, k, S⟩ i)).2 = true) = S := by
          ext i; simp [hpair]
        rw [hk_sum, hS_eq]; omega
      dsimp only [f]; rw [dite_eq_left hmem]
      ext
      · simp [Φ, Ψ, leeToPair_pairToLee, hkS.1]
      · refine heq_of_eq (Prod.ext ?_ ?_)
        · ext i; simp [Φ, Ψ, leeToPair_pairToLee]
        · ext i; simp [Φ, Ψ, leeToPair_pairToLee]
  rw [hbij, Finset.card_sigma, Fin.sum_univ_eq_sum_range (fun s ↦ #(K s ×ˢ G s))]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.card_product, hG_card]

private lemma card_le_extremal_of_isLeeAnticode {n m : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ℤ)} (hA : IsLeeAnticode A m) :
    #A ≤ ∑ s ∈ Finset.range (m / 2 + 1),
      #(Finset.univ.filter fun k : Fin n → Fin (m / 2 + 1) ↦ ∑ i, (k i).val = s) *
        fiberBound n m s := by
  classical
  obtain ⟨A', hA'dc, hA'anti, hA'card⟩ := exists_isLeeRankDownClosed_card_eq A hA
  rw [← hA'card]
  have hcross (u v : Fin n → ℤ) (hu : u ∈ A') (hv : v ∈ A') :
      ∑ i : Fin n, (leeToPair (u i)).1 + ∑ i : Fin n, (leeToPair (v i)).1 +
        #((Finset.univ.filter fun i : Fin n ↦ (leeToPair (u i)).2 = true) ∪
          (Finset.univ.filter fun i : Fin n ↦ (leeToPair (v i)).2 = true)) ≤ m := by
    obtain ⟨v', hv', hv'coord⟩ := pair_dist_witness hA'dc u hv
    have hdist : leeDist u v' ≤ m := isLeeAnticode_iff.mp hA'anti u hu v' hv'
    rw [leeDist_def, leeNorm_def] at hdist
    simp_rw [Pi.sub_apply, hv'coord, Finset.sum_add_distrib] at hdist
    have h12 : (∑ x : Fin n, if (leeToPair (u x)).2 || (leeToPair (v x)).2 then 1 else 0) =
        #((Finset.univ.filter fun i : Fin n ↦ (leeToPair (u i)).2 = true) ∪
          (Finset.univ.filter fun i : Fin n ↦ (leeToPair (v i)).2 = true)) := by
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ (leeToPair (u i)).2 = true) ∪
          (Finset.univ.filter fun i : Fin n ↦ (leeToPair (v i)).2 = true) =
          Finset.univ.filter
            (fun i : Fin n ↦ ((leeToPair (u i)).2 || (leeToPair (v i)).2) = true) := by
        ext i; simp [Bool.or_eq_true]
      rw [hfilt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        mul_one]
    rw [h12] at hdist; exact hdist
  have hweight_le (u : Fin n → ℤ) (hu : u ∈ A') :
      ∑ i : Fin n, (leeToPair (u i)).1 ≤ m / 2 := by
    have hc := hcross u u hu hu
    omega
  let K (s : ℕ) : Finset (Fin n → Fin (m / 2 + 1)) :=
    Finset.univ.filter fun k ↦ ∑ i, (k i).val = s
  let toK (u : Fin n → ℤ) (hu : u ∈ A') : Fin n → Fin (m / 2 + 1) := fun i ↦
    ⟨(leeToPair (u i)).1, by
      have h1 : (leeToPair (u i)).1 ≤ ∑ j : Fin n, (leeToPair (u j)).1 :=
        Finset.single_le_sum (f := fun j ↦ (leeToPair (u j)).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h2 := hweight_le u hu
      omega⟩
  let toS (u : Fin n → ℤ) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ (leeToPair (u i)).2 = true
  let F (k : Fin n → Fin (m / 2 + 1)) : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter fun S ↦
      (fun i ↦ pairToLee ((k i).val, decide (i ∈ S))) ∈ A'
  let f : (Fin n → ℤ) →
      Σ _s : Fin (m / 2 + 1), Σ _k : Fin n → Fin (m / 2 + 1), Finset (Fin n) :=
    fun u ↦ if hu : u ∈ A' then ⟨⟨∑ i, (leeToPair (u i)).1, by
      have := hweight_le u hu; omega⟩, ⟨toK u hu, toS u⟩⟩ else ⟨0, ⟨0, ∅⟩⟩
  let g (p : Σ s : Fin (m / 2 + 1), Σ _k : Fin n → Fin (m / 2 + 1), Finset (Fin n)) :
      Fin n → ℤ :=
    fun i ↦ pairToLee ((p.2.1 i).val, decide (i ∈ p.2.2))
  have hcard_eq : #A' = ∑ s ∈ Finset.range (m / 2 + 1), ∑ k ∈ K s, #(F k) := by
    have hbij : #A' = #((Finset.univ : Finset (Fin (m / 2 + 1))).sigma fun s ↦
        (K s.val).sigma F) := by
      refine Finset.card_nbij' f g ?_ ?_ ?_ ?_
      · intro u hu
        rw [mem_coe] at hu
        dsimp only [f]; rw [dite_eq_left hu, mem_coe, Finset.mem_sigma, Finset.mem_sigma]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp [K, toK]
        · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          convert hu using 1
          ext i; dsimp [toK, toS]
          have hdec : decide (i ∈ Finset.univ.filter fun j : Fin n ↦ (leeToPair (u j)).2 = true) =
              (leeToPair (u i)).2 := by
            by_cases h : (leeToPair (u i)).2 = true <;> simp [h]
          rw [hdec, pairToLee_leeToPair]
      · intro p hp
        rw [mem_coe, Finset.mem_sigma, Finset.mem_sigma] at hp
        rcases p with ⟨s, k, S⟩
        have hmem : (fun i : Fin n ↦ pairToLee ((k i).val, decide (i ∈ S))) ∈ A' := by
          simpa [F] using hp.2.2
        exact hmem
      · intro u hu
        rw [mem_coe] at hu
        dsimp only [f, g]; rw [dite_eq_left hu]
        ext i; dsimp [toK, toS]
        have hdec : decide (i ∈ Finset.univ.filter fun j : Fin n ↦ (leeToPair (u j)).2 = true) =
            (leeToPair (u i)).2 := by
          by_cases h : (leeToPair (u i)).2 = true <;> simp [h]
        rw [hdec, pairToLee_leeToPair]
      · intro p hp
        rw [mem_coe, Finset.mem_sigma, Finset.mem_sigma] at hp
        rcases p with ⟨s, k, S⟩
        have hk : ∑ i, (k i).val = s.val := by simpa [K] using hp.2.1
        have hmem : g ⟨s, ⟨k, S⟩⟩ ∈ A' := by simpa [F, g] using hp.2.2
        dsimp only [f]; rw [dite_eq_left hmem]
        have hpair : ∀ i : Fin n,
            leeToPair (g ⟨s, ⟨k, S⟩⟩ i) = ((k i).val, decide (i ∈ S)) :=
          fun i ↦ leeToPair_pairToLee _
        ext
        · simp [hpair, hk]
        · refine heq_of_eq (Sigma.ext ?_ ?_)
          · ext i; simp [toK, hpair]
          · refine heq_of_eq ?_; ext i; simp [toS, hpair]
    rw [hbij, Finset.card_sigma, Fin.sum_univ_eq_sum_range (fun s ↦ #((K s).sigma F))]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.card_sigma (K s) F
  have hF_cross : ∀ s₁ s₂ (k₁ : Fin n → Fin (m / 2 + 1)) (k₂ : Fin n → Fin (m / 2 + 1)),
      k₁ ∈ K s₁ → k₂ ∈ K s₂ → ∀ S ∈ F k₁, ∀ T ∈ F k₂, #(S ∪ T) ≤ m - s₁ - s₂ := by
    intro s₁ s₂ k₁ k₂ hk₁ hk₂ S hS T hT
    simp only [K, F, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂ hS hT
    have hc := hcross _ _ hS hT
    have hpair1 : ∀ i : Fin n,
        leeToPair (pairToLee ((k₁ i).val, decide (i ∈ S))) = ((k₁ i).val, decide (i ∈ S)) :=
      fun i ↦ leeToPair_pairToLee _
    have hpair2 : ∀ i : Fin n,
        leeToPair (pairToLee ((k₂ i).val, decide (i ∈ T))) = ((k₂ i).val, decide (i ∈ T)) :=
      fun i ↦ leeToPair_pairToLee _
    have hs1 : ∑ i : Fin n, (leeToPair (pairToLee ((k₁ i).val, decide (i ∈ S)))).1 = s₁ := by
      simp_rw [hpair1]; exact hk₁
    have hs2 : ∑ i : Fin n, (leeToPair (pairToLee ((k₂ i).val, decide (i ∈ T)))).1 = s₂ := by
      simp_rw [hpair2]; exact hk₂
    have hS_eq : (Finset.univ.filter fun i : Fin n ↦
        (leeToPair (pairToLee ((k₁ i).val, decide (i ∈ S)))).2 = true) = S := by
      ext i; simp [hpair1]
    have hT_eq : (Finset.univ.filter fun i : Fin n ↦
        (leeToPair (pairToLee ((k₂ i).val, decide (i ∈ T)))).2 = true) = T := by
      ext i; simp [hpair2]
    rw [hs1, hs2, hS_eq, hT_eq] at hc
    omega
  have hK_ne (s : ℕ) (hs : s ≤ m / 2) : (K s).Nonempty := by
    let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨Pi.single i₀ ⟨s, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  let G (s : ℕ) : Finset (Finset (Fin n)) :=
    if hs : s ≤ m / 2 then F (Finset.exists_max_image (K s) (fun k ↦ #(F k)) (hK_ne s hs)).choose
    else ∅
  have hG_max (s : ℕ) (hs : s ≤ m / 2) (k : Fin n → Fin (m / 2 + 1)) (hk : k ∈ K s) :
      #(F k) ≤ #(G s) := by
    dsimp [G]; rw [dite_eq_left hs]
    exact (Finset.exists_max_image (K s) (fun k ↦ #(F k)) (hK_ne s hs)).choose_spec.2 k hk
  have hG_cross (s₁ s₂ : ℕ) (hs₁ : s₁ ≤ m / 2) (hs₂ : s₂ ≤ m / 2) :
      ∀ S ∈ G s₁, ∀ T ∈ G s₂, #(S ∪ T) ≤ m - s₁ - s₂ := by
    dsimp [G]; rw [dite_eq_left hs₁, dite_eq_left hs₂]
    have hspec₁ := (Finset.exists_max_image (K s₁) (fun k ↦ #(F k)) (hK_ne s₁ hs₁)).choose_spec.1
    have hspec₂ := (Finset.exists_max_image (K s₂) (fun k ↦ #(F k)) (hK_ne s₂ hs₂)).choose_spec.1
    exact hF_cross s₁ s₂ _ _ hspec₁ hspec₂
  have hstep1 : #A' ≤ ∑ s ∈ Finset.range (m / 2 + 1), #(K s) * #(G s) := by
    rw [hcard_eq]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs_le : s ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    calc ∑ k ∈ K s, #(F k)
        ≤ ∑ _k ∈ K s, #(G s) := Finset.sum_le_sum fun k hk ↦ hG_max s hs_le k hk
      _ = #(K s) * #(G s) := by rw [Finset.sum_const, smul_eq_mul]
  refine hstep1.trans ?_
  let U := Finset.range (m / 2 + 1)
  let S_top := U.filter fun s ↦ s + n + m / 2 < m + 1
  let S_low := U.filter fun s ↦ m + 1 ≤ s + n + m / 2 ∧ 2 * s + n ≤ m
  let S_high := U.filter fun s ↦ s + n ≤ m + 1 ∧ m + 2 ≤ 2 * s + n
  let S_free := U.filter fun s ↦ m + 1 < s + n ∨ 2 * s + n = m + 1
  have hunion : U = S_top ∪ (S_low ∪ (S_high ∪ S_free)) := by
    ext s; simp only [S_top, S_low, S_high, S_free, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      by_cases h1 : s + n + m / 2 < m + 1
      · exact Or.inl ⟨hs, h1⟩
      · by_cases h2 : 2 * s + n ≤ m
        · exact Or.inr (Or.inl ⟨hs, by omega, h2⟩)
        · by_cases h3 : s + n ≤ m + 1 ∧ m + 2 ≤ 2 * s + n
          · exact Or.inr (Or.inr (Or.inl ⟨hs, h3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hs, by omega⟩))
    · rintro (h | h | h | h) <;> exact h.1
  have hdisj1 : Disjoint S_top (S_low ∪ (S_high ∪ S_free)) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [S_top, S_low, S_high, S_free, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with h | h | h <;> omega
  have hdisj2 : Disjoint S_low (S_high ∪ S_free) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [S_low, S_high, S_free, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with h | h <;> omega
  have hdisj3 : Disjoint S_high S_free := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [S_high, S_free, Finset.mem_filter] at h1 h2; omega
  have hsplit (g : ℕ → ℕ) :
      ∑ s ∈ U, g s =
        (∑ s ∈ S_top, g s) + (∑ s ∈ S_low, g s) + (∑ s ∈ S_high, g s) + (∑ s ∈ S_free, g s) := by
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_union hdisj3]; ring
  rw [hsplit (fun s ↦ #(K s) * #(G s)), hsplit (fun s ↦ #(K s) * fiberBound n m s)]
  have htop : ∑ s ∈ S_top, #(K s) * #(G s) ≤ ∑ s ∈ S_top, #(K s) * fiberBound n m s := by
    refine Finset.sum_le_sum fun s hs ↦ Nat.mul_le_mul_left _ ?_
    rw [Finset.mem_filter] at hs
    rw [fiberBound_eq_two_pow hn hs.2]
    simpa [Fintype.card_fin] using (G s).card_le_univ
  have hfree : ∑ s ∈ S_free, #(K s) * #(G s) ≤ ∑ s ∈ S_free, #(K s) * fiberBound n m s := by
    refine Finset.sum_le_sum fun s hs ↦ Nat.mul_le_mul_left _ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hs
    have hs2 : 2 * s ≤ m := by omega
    have hlt : m < 2 * s + n := by omega
    have hcross_s : ∀ S ∈ G s, ∀ T ∈ G s, #(S ∪ T) ≤ m - 2 * s := by
      have := hG_cross s s (by omega) (by omega)
      simpa [show m - s - s = m - 2 * s by omega] using this
    exact card_le_fiberBound_of_union hlt hs2 hcross_s
  have hpair : (∑ s ∈ S_low, #(K s) * #(G s)) + (∑ s ∈ S_high, #(K s) * #(G s)) ≤
      (∑ s ∈ S_low, #(K s) * fiberBound n m s) +
        (∑ s ∈ S_high, #(K s) * fiberBound n m s) := by
    have hbij_lh (g : ℕ → ℕ) : ∑ sp ∈ S_high, g sp = ∑ s ∈ S_low, g (m + 1 - n - s) := by
      refine Finset.sum_nbij' (fun sp ↦ m + 1 - n - sp) (fun s ↦ m + 1 - n - s)
        ?_ ?_ ?_ ?_ ?_
      · intro sp hsp
        simp only [S_high, S_low, U, Finset.mem_filter, Finset.mem_range] at hsp ⊢
        omega
      · intro s hs
        simp only [S_high, S_low, U, Finset.mem_filter, Finset.mem_range] at hs ⊢
        omega
      · intro sp hsp
        simp only [S_high, Finset.mem_filter] at hsp; omega
      · intro s hs
        simp only [S_low, Finset.mem_filter] at hs; omega
      · intro sp hsp
        simp only [S_high, Finset.mem_filter] at hsp
        congr 1; omega
    rw [hbij_lh (fun s ↦ #(K s) * #(G s)), hbij_lh (fun s ↦ #(K s) * fiberBound n m s),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hs
    set sp := m + 1 - n - s
    have hsp_le : sp ≤ m / 2 := by omega
    have hs_le : s ≤ m / 2 := by omega
    have hcross_sum : #(G s) + #(G sp) ≤ 2 ^ n := by
      have hdisj : Disjoint (G s) ((G sp).image (·ᶜ)) := by
        rw [Finset.disjoint_left]; intro S hS hSc
        obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.mp hSc
        have hu := hG_cross s sp hs_le hsp_le S hS T hT
        have huniv : S ∪ T = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_contra hnot; push Not at hnot
          have hi : i ∈ Tᶜ := Finset.mem_compl.mpr hnot.2
          rw [hTeq] at hi; exact hnot.1 hi
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hu
        omega
      calc #(G s) + #(G sp)
          = #(G s) + #((G sp).image (·ᶜ)) := by
            rw [Finset.card_image_of_injective _ compl_injective]
        _ = #(G s ∪ (G sp).image (·ᶜ)) := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ #(Finset.univ : Finset (Finset (Fin n))) := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    have hsp_bound : #(G sp) ≤ fiberBound n m sp := by
      have hcross_sp : ∀ S ∈ G sp, ∀ T ∈ G sp, #(S ∪ T) ≤ m - 2 * sp := by
        have := hG_cross sp sp hsp_le hsp_le
        simpa [show m - sp - sp = m - 2 * sp by omega] using this
      exact card_le_fiberBound_of_union (by omega) (by omega) hcross_sp
    have hW_le : #(K s) ≤ #(K sp) := card_weightSlice_le_of_le hn (by omega) hsp_le
    have hfb_sum : fiberBound n m s + fiberBound n m sp = 2 ^ n :=
      fiberBound_add_partner hn hs.2.1 hs.2.2
    nlinarith
  omega

/-- **Ahlswede–Blinovsky (2008) Lee Diametric Theorem (even diameter)**: for `1 ≤ n` and `r : ℕ`,
the maximum cardinality of a Lee `(2 * r)`-anticode in `Fin n → ℤ` equals `leeSphereVolume n r`. -/
theorem maxLeeAnticodeCard_even_eq_leeSphereVolume {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    maxLeeAnticodeCard n (2 * r) = leeSphereVolume n r := by
  refine le_antisymm ?_ (leeSphereVolume_le_maxLeeAnticodeCard_even n r)
  rw [maxLeeAnticodeCard_le_iff]
  intro A hA
  have hle := card_le_extremal_of_isLeeAnticode hn hA
  rw [show (2 * r) / 2 = r by omega, ← leeSphere_eq_sum_fiberBound r, card_leeSphere] at hle
  exact hle

/-- **Ahlswede–Blinovsky (2008) Lee Diametric Theorem (odd diameter)**: for `1 ≤ n` and `r : ℕ`,
the maximum cardinality of a Lee `(2 * r + 1)`-anticode in `Fin n → ℤ` equals
`doubleLeeSphereVolume n r`. -/
theorem maxLeeAnticodeCard_odd_eq_doubleLeeSphereVolume {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    maxLeeAnticodeCard n (2 * r + 1) = doubleLeeSphereVolume n r := by
  refine le_antisymm ?_ (doubleLeeSphereVolume_le_maxLeeAnticodeCard_odd hn r)
  rw [maxLeeAnticodeCard_le_iff]
  intro A hA
  have hle := card_le_extremal_of_isLeeAnticode hn hA
  rw [show (2 * r + 1) / 2 = r by omega, ← doubleLeeSphere_eq_sum_fiberBound hn r] at hle
  exact hle.trans_eq (card_doubleLeeSphere hn (by simp) r)

/-- Any Lee `(2 * r)`-anticode `A` in `Fin n → ℤ` (`1 ≤ n`) has cardinality at most
`leeSphereVolume n r`. -/
theorem IsLeeAnticode.card_le_leeSphereVolume_of_even {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ℤ)} {r : ℕ} (hA : IsLeeAnticode A (2 * r)) :
    #A ≤ leeSphereVolume n r :=
  (card_le_maxLeeAnticodeCard hA).trans_eq (maxLeeAnticodeCard_even_eq_leeSphereVolume hn r)

/-- Any Lee `(2 * r + 1)`-anticode `A` in `Fin n → ℤ` (`1 ≤ n`) has cardinality at most
`doubleLeeSphereVolume n r`. -/
theorem IsLeeAnticode.card_le_doubleLeeSphereVolume_of_odd {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ℤ)} {r : ℕ} (hA : IsLeeAnticode A (2 * r + 1)) :
    #A ≤ doubleLeeSphereVolume n r :=
  (card_le_maxLeeAnticodeCard hA).trans_eq (maxLeeAnticodeCard_odd_eq_doubleLeeSphereVolume hn r)

end FiberPairing

end PaperLib.InformationTheory
