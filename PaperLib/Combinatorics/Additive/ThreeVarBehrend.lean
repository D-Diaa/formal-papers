module

public import PaperLib.Combinatorics.Additive.RuzsaGenus

import PaperLib.Combinatorics.Additive.ProgressionFree

/-!
# Behrend Lower Bound for General Three-Variable Genus-One Equations

This module extends the Behrend sphere construction (`Finset.exists_behrend_sphere_subset`) from
arithmetic progressions to every three-variable translation-invariant integer linear equation
`u * x + v * y + w * z = 0` with nonzero integer coefficients `u, v, w` summing to `0`, yielding
subsets `A ⊆ Finset.Icc (1 : ℤ) N` avoiding nontrivial solutions of cardinality at least
`N * Real.exp (-C * Real.sqrt (Real.log N))`.

## Main declarations

* `Additive.exists_threeVar_genusOne_avoiding`: Behrend lower bound for any nonzero three-variable
  integer equation with `u + v + w = 0`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive

/-- Core Behrend bound when `u > 0`, `v > 0`, and `w = -(u + v)`. -/
private lemma exists_threeVar_avoiding_pos_pos {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc (1 : ℤ) N,
        AvoidsLinearEq A ![(u : ℤ), (v : ℤ), -((u + v : ℕ) : ℤ)] ∧
        (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ (#A : ℝ) := by
  let m : ℕ := max 2 (u + v + 1)
  have hm : 2 ≤ m := le_max_left 2 _
  obtain ⟨C, hC_pos, hbeh⟩ := Finset.exists_behrend_sphere_subset m hm
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  obtain ⟨d, n, R, S, hd_pos, _, hS, hIcc, hinj, hcard⟩ := hbeh N hN
  let Φ : (Fin n → ℕ) → ℤ := fun x ↦ ((1 + ∑ j : Fin n, x j * (m * d) ^ j.val : ℕ) : ℤ)
  let A : Finset ℤ := S.image Φ
  have hA_sub : A ⊆ Finset.Icc (1 : ℤ) N := fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hxIcc := Finset.mem_Icc.mp (hIcc x hx)
    dsimp only [Φ]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hxIcc.1, by exact_mod_cast hxIcc.2⟩
  have hA_card : #A = #S := Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦
    hinj hx₁ hx₂ (by dsimp only [Φ] at heq; exact_mod_cast heq)
  have hA_av : AvoidsLinearEq A ![(u : ℤ), (v : ℤ), -((u + v : ℕ) : ℤ)] := by
    intro y hy hsol
    choose x hx hΦx using fun i : Fin 3 ↦ Finset.mem_image.mp (hy i)
    have heq0 : (u : ℤ) * y 0 + (v : ℤ) * y 1 = ((u + v : ℕ) : ℤ) * y 2 := by
      have hs := hsol.1
      rw [satisfiesLinearEq_iff, Fin.sum_univ_three] at hs
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs
      linarith
    have hsumZ :
        ∑ j : Fin n, ((u : ℤ) * (x 0 j : ℤ) + (v : ℤ) * (x 1 j : ℤ) -
            ((u + v : ℕ) : ℤ) * (x 2 j : ℤ)) * ((m * d : ℕ) : ℤ) ^ j.val = 0 := by
      have hsub : (u : ℤ) * Φ (x 0) + (v : ℤ) * Φ (x 1) - ((u + v : ℕ) : ℤ) * Φ (x 2) = 0 := by
        rw [hΦx 0, hΦx 1, hΦx 2]; linarith
      dsimp only [Φ] at hsub; push_cast at hsub
      have h1 :
          ∑ j : Fin n, ((u : ℤ) * (x 0 j : ℤ) + (v : ℤ) * (x 1 j : ℤ) -
              ((u + v : ℕ) : ℤ) * (x 2 j : ℤ)) * ((m * d : ℕ) : ℤ) ^ j.val =
            ((u : ℤ) * ∑ j : Fin n, (x 0 j : ℤ) * (m * d : ℤ) ^ j.val +
              (v : ℤ) * ∑ j : Fin n, (x 1 j : ℤ) * (m * d : ℤ) ^ j.val) -
              ((u : ℤ) + (v : ℤ)) * ∑ j : Fin n, (x 2 j : ℤ) * (m * d : ℤ) ^ j.val := by
        push_cast; simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1]; linarith
    have hbound : ∀ j : Fin n,
        |(u : ℤ) * (x 0 j : ℤ) + (v : ℤ) * (x 1 j : ℤ) - ((u + v : ℕ) : ℤ) * (x 2 j : ℤ)| <
          ((m * d : ℕ) : ℤ) := fun j ↦ by
      have hx0 := (hS (x 0) (hx 0)).1 j
      have hx1 := (hS (x 1) (hx 1)).1 j
      have hx2 := (hS (x 2) (hx 2)).1 j
      have hm_ge : (u : ℤ) + (v : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast le_max_right 2 (u + v + 1)
      have hmd : ((u + v : ℤ) * (d : ℤ)) < ((m * d : ℕ) : ℤ) := by
        push_cast
        have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
        nlinarith
      rw [abs_lt]
      constructor
      · have : 0 ≤ (u : ℤ) * (x 0 j : ℤ) + (v : ℤ) * (x 1 j : ℤ) := by positivity
        have : ((u + v : ℕ) : ℤ) * (x 2 j : ℤ) ≤ ((u + v : ℤ) * ((d : ℤ) - 1)) := by
          push_cast; nlinarith [show (x 2 j : ℤ) ≤ (d : ℤ) - 1 by omega]
        linarith
      · have : (u : ℤ) * (x 0 j : ℤ) + (v : ℤ) * (x 1 j : ℤ) ≤
            ((u + v : ℤ) * ((d : ℤ) - 1)) := by
          nlinarith [show (x 0 j : ℤ) ≤ (d : ℤ) - 1 by omega,
            show (x 1 j : ℤ) ≤ (d : ℤ) - 1 by omega]
        have : 0 ≤ ((u + v : ℕ) : ℤ) * (x 2 j : ℤ) := by positivity
        linarith
    have hcoord : ∀ j : Fin n,
        (u : ℤ) * (x 0 j : ℤ) + (v : ℤ) * (x 1 j : ℤ) = ((u + v : ℕ) : ℤ) * (x 2 j : ℤ) :=
      fun j ↦ sub_eq_zero.mp (Finset.eq_zero_of_sum_mul_pow_eq_zero hbound hsumZ j)
    have hsq_sum : ∑ j : Fin n, (u : ℤ) * (v : ℤ) * ((x 0 j : ℤ) - (x 1 j : ℤ)) ^ 2 = 0 := by
      have hr : ∀ i : Fin 3, ∑ j : Fin n, (x i j : ℤ) ^ 2 = (R : ℤ) :=
        fun i ↦ by exact_mod_cast (hS (x i) (hx i)).2
      calc ∑ j : Fin n, (u : ℤ) * (v : ℤ) * ((x 0 j : ℤ) - (x 1 j : ℤ)) ^ 2
          = ∑ j : Fin n, ((u : ℤ) + (v : ℤ)) *
              ((u : ℤ) * (x 0 j : ℤ) ^ 2 + (v : ℤ) * (x 1 j : ℤ) ^ 2 -
                ((u : ℤ) + (v : ℤ)) * (x 2 j : ℤ) ^ 2) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcj := hcoord j; push_cast at hcj
            linear_combination -((u : ℤ) * (x 0 j : ℤ) + (v : ℤ) * (x 1 j : ℤ) +
              ((u : ℤ) + (v : ℤ)) * (x 2 j : ℤ)) * hcj
        _ = ((u : ℤ) + (v : ℤ)) * ((u : ℤ) * ∑ j : Fin n, (x 0 j : ℤ) ^ 2 +
              (v : ℤ) * ∑ j : Fin n, (x 1 j : ℤ) ^ 2 -
              ((u : ℤ) + (v : ℤ)) * ∑ j : Fin n, (x 2 j : ℤ) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 0 := by rw [hr 0, hr 1, hr 2]; ring
    have heach : ∀ j : Fin n, x 0 j = x 1 j ∧ x 2 j = x 0 j := fun j ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by positivity)).mp hsq_sum
      have hterm := h0 j (Finset.mem_univ j)
      have huv_pos : (0 : ℤ) < (u : ℤ) * (v : ℤ) := by exact_mod_cast Nat.mul_pos hu hv
      have hsq0 : ((x 0 j : ℤ) - (x 1 j : ℤ)) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm).resolve_left huv_pos.ne'
      have h01 : (x 0 j : ℤ) = (x 1 j : ℤ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hcj := hcoord j; push_cast at hcj
      have huv_sum_pos : (0 : ℤ) < (u : ℤ) + (v : ℤ) := by omega
      have h02 : (x 2 j : ℤ) = (x 0 j : ℤ) := by nlinarith
      exact ⟨by exact_mod_cast h01, by exact_mod_cast h02⟩
    have hy01 : y 0 = y 1 := by rw [← hΦx 0, ← hΦx 1, funext fun j ↦ (heach j).1]
    have hy20 : y 2 = y 0 := by rw [← hΦx 2, ← hΦx 0, funext fun j ↦ (heach j).2]
    have hall : ∀ k : Fin 3, y k = y 0 := fun k ↦ by
      fin_cases k
      · rfl
      · exact hy01.symm
      · exact hy20
    obtain ⟨i, j, hij⟩ := hsol.2
    exact hij ((hall i).trans (hall j).symm)
  refine ⟨A, hA_sub, hA_av, ?_⟩
  rw [hA_card]
  exact hcard

/-- Transport `AvoidsLinearEq` under a permutation of `Fin 3` and negation of coefficients. -/
private lemma avoidsLinearEq_three_equiv {A : Finset ℤ} {c₁ c₂ : Fin 3 → ℤ}
    (σ : Equiv.Perm (Fin 3)) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hcoeff : ∀ i : Fin 3, c₂ (σ i) = s * c₁ i) (hav : AvoidsLinearEq A c₁) :
    AvoidsLinearEq A c₂ := by
  intro y hy hsol
  refine hav (fun i ↦ y (σ i)) (fun i ↦ hy (σ i)) ⟨?_, ?_⟩
  · rw [satisfiesLinearEq_iff]
    have hsum : ∑ i : Fin 3, c₁ i * y (σ i) = s * ∑ j : Fin 3, c₂ j * y j := by
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp σ (fun j ↦ s * (c₂ j * y j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoeff i]
      rcases hs with rfl | rfl <;> ring
    rw [hsum, show ∑ j : Fin 3, c₂ j * y j = 0 from hsol.1, mul_zero]
  · obtain ⟨i, j, hij⟩ := hsol.2
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

/-- **Behrend lower bound for general three-variable genus-one equations**: for any nonzero integers
`u, v, w` with `u + v + w = 0`, there exists `C > 0` such that for all `N ≥ 1`, some subset
`A ⊆ Finset.Icc (1 : ℤ) N` avoids nontrivial solutions to `u * x + v * y + w * z = 0` and has
cardinality at least `N * Real.exp (-C * Real.sqrt (Real.log N))`. -/
theorem exists_threeVar_genusOne_avoiding (u v w : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hsum : u + v + w = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc (1 : ℤ) N,
        AvoidsLinearEq A ![u, v, w] ∧
        (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ (#A : ℝ) := by
  have hcase : ∀ (a b c : ℤ) (σ : Equiv.Perm (Fin 3)) (s : ℤ),
      (s = 1 ∨ s = -1) → 0 < a → 0 < b → c = -(a + b) →
      (∀ i : Fin 3, (![u, v, w] : Fin 3 → ℤ) (σ i) = s * (![a, b, c] : Fin 3 → ℤ) i) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        ∃ A ⊆ Finset.Icc (1 : ℤ) N, AvoidsLinearEq A ![u, v, w] ∧
          (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ (#A : ℝ) := by
    intro a b c σ s hs ha hb hc hcoeff
    lift a to ℕ using ha.le
    lift b to ℕ using hb.le
    obtain ⟨C, hC, hsub⟩ := exists_threeVar_avoiding_pos_pos (by exact_mod_cast ha)
      (by exact_mod_cast hb)
    refine ⟨C, hC, fun N hN ↦ ?_⟩
    obtain ⟨A, hAsub, hAav, hAcard⟩ := hsub N hN
    refine ⟨A, hAsub, avoidsLinearEq_three_equiv σ s hs (fun i ↦ ?_) hAav, hAcard⟩
    have hi := hcoeff i
    fin_cases i
    · exact hi
    · exact hi
    · subst hc; push_cast; exact hi
  rcases lt_or_gt_of_ne hu with hu_neg | hu_pos <;>
    rcases lt_or_gt_of_ne hv with hv_neg | hv_pos <;>
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
  · omega
  · exact hcase (-u) (-v) (u + v) (Equiv.refl _) (-1) (Or.inr rfl) (by omega) (by omega)
      (by omega) (fun i ↦ by fin_cases i <;> simp; omega)
  · exact hcase (-u) (-w) (u + w) (Equiv.swap 1 2) (-1) (Or.inr rfl) (by omega) (by omega)
      (by omega) (fun i ↦ by fin_cases i <;> simp [Equiv.swap_apply_def]; omega)
  · exact hcase v w (-(v + w)) ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩ 1 (Or.inl rfl)
      (by omega) (by omega) rfl (fun i ↦ by fin_cases i <;> simp; omega)
  · exact hcase (-v) (-w) (v + w) ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩ (-1)
      (Or.inr rfl) (by omega) (by omega) (by omega) (fun i ↦ by fin_cases i <;> simp; omega)
  · exact hcase u w (-(u + w)) (Equiv.swap 1 2) 1 (Or.inl rfl) (by omega) (by omega) rfl
      (fun i ↦ by fin_cases i <;> simp [Equiv.swap_apply_def]; omega)
  · exact hcase u v (-(u + v)) (Equiv.refl _) 1 (Or.inl rfl) (by omega) (by omega) rfl
      (fun i ↦ by fin_cases i <;> simp; omega)
  · omega

end Additive
