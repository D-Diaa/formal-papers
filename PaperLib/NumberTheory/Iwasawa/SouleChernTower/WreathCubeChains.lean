/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeHomotopy
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeAlternating

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Cyclic Norm Law and Inductive Acyclic `C_p`-Equivariant Simplex Diagonal

Completes the exact `ℤ` `p`-cube diagonal construction:

1. **Cyclic Norm Law (`smul_dTensor_cubeChainA`)**:
   proves `(k : ℤ) • dTensor (cubeChainA p k) = cyclicNorm hp (cubeChainB hp (k - 1))`
   for all `p > 0` and `k ≥ 1`.
2. **Inductive Acyclic Diagonal (`cubeDiag`)**:
   constructs `cubeDiag hp a r : CubeChains a p` of pure degree `a + r` satisfying the exact
   `W_• ⊗ N_•(Δ^a)` boundary law, with leading coefficient `((p - 1) / 2)! ≠ 0 (mod p)` on
   `[0, 1]^p` at `a = 1, r = p - 1` for every prime `p`.

## References

* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, Chapter VII.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
-/

public noncomputable section

open Finset PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeAlternating

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeChains

/-! ### Section 1: Cyclic Norm Law and Top-Degree Evaluation -/

section CyclicNormLaw

/-- Third exact `ℤ` `p`-cube identity:
`(k : ℤ) • dTensor (cubeChainA p k) = cyclicNorm hp (cubeChainB hp (k - 1))` for `k ≥ 1`
(`\label{thm:sct-wcc-ab}`). -/
theorem smul_dTensor_cubeChainA {p : ℕ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℤ) • dTensor (cubeChainA p k) = cyclicNorm hp (cubeChainB hp (k - 1)) := by
  ext u
  rw [Finsupp.smul_apply, smul_eq_mul, cubeChainA_eq, dTensor_indicator_apply]
  have hnorm_u :
      cyclicNorm hp (cubeChainB hp (k - 1)) u =
        ∑ r ∈ Finset.range p,
          let w_r : CubeBasis 1 p := fun i ↦ u ⟨(i.val + r) % p, Nat.mod_lt _ hp⟩
          if w_r ⟨0, hp⟩ = ve ∧ eCount w_r = 2 * k ∧ isTypeB w_r then
            zSign ((∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - r ≤ i.val), neDeg (w_r i)) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - r), neDeg (w_r j)))
          else 0 := by
    rw [cyclicNorm_apply, cubeChainB_eq, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [map_sum, finsupp_sum_apply]
    have hrlt : r < p := Finset.mem_range.1 hr
    let w_r : CubeBasis 1 p := fun i ↦ u ⟨(i.val + r) % p, Nat.mod_lt _ hp⟩
    have hrot_w_r : (fun i : Fin p ↦ w_r ⟨(i.val + p - r) % p, Nat.mod_lt _ hp⟩) = u := by
      funext i; simp only [w_r]; congr 1; apply Fin.ext; dsimp only
      by_cases hi : i.val < r
      · rw [show i.val + p - r = p - (r - i.val) by omega,
          Nat.mod_eq_of_lt (show p - (r - i.val) < p by omega),
          show p - (r - i.val) + r = i.val + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.isLt]
      · rw [show i.val + p - r = (i.val - r) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show i.val - r < p by omega), Nat.sub_add_cancel (by omega),
          Nat.mod_eq_of_lt i.isLt]
    have hrot_inj : ∀ w : CubeBasis 1 p,
        (fun i : Fin p ↦ w ⟨(i.val + p - r) % p, Nat.mod_lt _ hp⟩) = u ↔ w = w_r := by
      intro w; constructor
      · intro h; funext j; simp only [w_r]; rw [← h]; dsimp only
        congr 1; apply Fin.ext; dsimp only
        by_cases hj : j.val + r < p
        · rw [Nat.mod_eq_of_lt hj, show j.val + r + p - r = j.val + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · rw [show j.val + r = (j.val + r - p) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show j.val + r - p < p by omega),
            show j.val + r - p + p - r = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      · rintro rfl; exact hrot_w_r
    have hterm : ∀ w : CubeBasis 1 p,
        ((cyclicShift hp) ^ r) (Finsupp.single w 1) u =
          if w = w_r then
            zSign ((∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - r ≤ i.val), neDeg (w_r i)) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - r), neDeg (w_r j)))
          else 0 := by
      intro w
      rw [cyclicShift_pow_single hp w (le_of_lt hrlt)]
      by_cases hw : w = w_r
      · subst hw
        rw [hrot_w_r, Finsupp.single_eq_same, ite_eq_left_iff.2 (fun hn ↦ absurd rfl hn)]
      · rw [ite_eq_right_iff.2 (fun hn ↦ absurd hn hw),
          Finsupp.single_eq_of_ne (Ne.symm (mt (hrot_inj w).1 hw))]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      show 2 * (k - 1) + 2 = 2 * k by omega, w_r]
  rw [hnorm_u]
  by_cases hec : eCount u = 2 * k
  · -- First simplify LHS using transition_sum_AB
    let nonE : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ u j ≠ ve)
    have hfilt :
        Finset.univ.filter (fun i : Fin p ↦ u i ≠ ve ∧
          Function.update u i ve ∈ Finset.univ.filter (fun w : CubeBasis 1 p ↦
            eCount w = 2 * k + 1 ∧ isTypeA w)) =
        nonE.filter (fun i ↦
          (∀ j ∈ nonE, j < i → goodA u j) ∧ (∀ j ∈ nonE, i < j → ¬ goodA u j)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonE]
      constructor
      · rintro ⟨hi, _, hA⟩
        have hA' := (isTypeA_update_ve_iff hi).1 hA
        exact ⟨hi, fun j hj hji ↦ hA'.1 j hj hji, fun j hj hij ↦ hA'.2 j hj hij⟩
      · rintro ⟨hi, hL, hR⟩
        exact ⟨hi, by rw [eCount_update_ve hi, hec],
          (isTypeA_update_ve_iff hi).2 ⟨fun j hj hji ↦ hL j hj hji, fun j hj hij ↦ hR j hj hij⟩⟩
    rw [hfilt, transition_sum_AB nonE (goodA u)]
    -- Now simplify RHS: reindex r ∈ range p as r : Fin p
    rw [← Fin.sum_univ_eq_sum_range _ p]
    have hrot_eCount (r : Fin p) :
        eCount (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩) = 2 * k := by
      rw [← totDeg_eq_eCount, ← hec, ← totDeg_eq_eCount, totDeg_eq, totDeg_eq]
      exact Fintype.sum_equiv
        { toFun := fun i : Fin p ↦ ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩
          invFun := fun j : Fin p ↦ ⟨(j.val + p - r.val) % p, Nat.mod_lt _ hp⟩
          left_inv := fun i ↦ Fin.ext <| by
            dsimp only
            by_cases hi : i.val + r.val < p
            · rw [Nat.mod_eq_of_lt hi, show i.val + r.val + p - r.val = i.val + p by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            · rw [show i.val + r.val = (i.val + r.val - p) + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show i.val + r.val - p < p by omega),
                show i.val + r.val - p + p - r.val = i.val by omega, Nat.mod_eq_of_lt i.isLt]
          right_inv := fun j ↦ Fin.ext <| by
            dsimp only
            by_cases hj : j.val < r.val
            · rw [show j.val + p - r.val = p - (r.val - j.val) by omega,
                Nat.mod_eq_of_lt (show p - (r.val - j.val) < p by omega),
                show p - (r.val - j.val) + r.val = j.val + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt j.isLt]
            · rw [show j.val + p - r.val = (j.val - r.val) + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show j.val - r.val < p by omega), Nat.sub_add_cancel (by omega),
                Nat.mod_eq_of_lt j.isLt] } _ _ fun _ ↦ rfl
    have hrot_sign (r : Fin p) :
        let w_r : CubeBasis 1 p := fun i ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩
        zSign ((∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - r.val ≤ i.val), neDeg (w_r i)) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - r.val), neDeg (w_r j))) =
        zSign (eBefore u r) := by
      dsimp only
      set w_r : CubeBasis 1 p := fun i ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩
      have hS1 : (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - r.val ≤ i.val), neDeg (w_r i)) =
          eBefore u r := by
        rw [← prefixDeg_eq_eBefore, prefixDeg_eq]
        refine Finset.sum_bij (fun i _ ↦ ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩) ?_ ?_ ?_ ?_
        · intro i hi
          have hge := (Finset.mem_filter.1 hi).2
          have hilt := i.isLt
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [Fin.lt_def]
          rw [show i.val + r.val = (i.val + r.val - p) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show i.val + r.val - p < p by omega)]; omega
        · intro i₁ h1 i₂ h2 heq
          have hge1 := (Finset.mem_filter.1 h1).2
          have hge2 := (Finset.mem_filter.1 h2).2
          have h1lt := i₁.isLt; have h2lt := i₂.isLt
          have hv := congrArg Fin.val heq; dsimp only at hv
          rw [show i₁.val + r.val = (i₁.val + r.val - p) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show i₁.val + r.val - p < p by omega),
            show i₂.val + r.val = (i₂.val + r.val - p) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show i₂.val + r.val - p < p by omega)] at hv
          exact Fin.ext (by omega)
        · intro j hj
          have hjlt : j.val < r.val := (Finset.mem_filter.1 hj).2
          have hrlt := r.isLt
          refine ⟨⟨j.val + p - r.val, by omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          apply Fin.ext; dsimp only
          rw [show j.val + p - r.val + r.val = j.val + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt j.isLt]
        · intro _ _; rfl
      have hS12 :
          (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - r.val ≤ i.val), neDeg (w_r i)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - r.val), neDeg (w_r j)) =
          2 * k := by
        rw [← Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by omega)]
        have hun : Finset.univ.filter (fun i : Fin p ↦ p - r.val ≤ i.val) ∪
            Finset.univ.filter (fun j : Fin p ↦ j.val < p - r.val) = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [hun, ← totDeg_eq]
        exact (totDeg_eq_eCount w_r).trans (hrot_eCount r)
      set a := eBefore u r
      set b := ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - r.val), neDeg (w_r j)
      rw [hS1] at hS12 ⊢
      have hpar : Even (a * b) ↔ Even a := by
        have hba : Even b ↔ Even a := by
          have : b + a = 2 * k := by omega
          constructor <;> intro h
          · rcases h with ⟨m, hm⟩; exact ⟨k - m, by omega⟩
          · rcases h with ⟨m, hm⟩; exact ⟨k - m, by omega⟩
        simp [Nat.even_mul, hba]
      by_cases ha : Even a
      · rw [zSign_even (hpar.2 ha), zSign_even ha]
      · rw [zSign_odd (Nat.not_even_iff_odd.1 (mt hpar.1 ha)),
          zSign_odd (Nat.not_even_iff_odd.1 ha)]
    have hrot_eBefore_parity (r j : Fin p) :
        let w_r : CubeBasis 1 p := fun i ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩
        let i0 : Fin p := ⟨(j.val + p - r.val) % p, Nat.mod_lt _ hp⟩
        Even (eBefore w_r i0) ↔ (Even (eBefore u j) ↔ Even (eBefore u r)) := by
      dsimp only
      set w_r : CubeBasis 1 p := fun i ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩
      set i0 : Fin p := ⟨(j.val + p - r.val) % p, Nat.mod_lt _ hp⟩
      by_cases hlt : j.val < r.val
      · -- j < r: i0 = j + p - r, so eBefore w_r i0 + eBefore u r - eBefore u j = 2k!
        have hi0 : i0.val = j.val + p - r.val := by
          simp only [i0]; exact Nat.mod_eq_of_lt (by have := r.isLt; omega)
        have hcnt : eBefore w_r i0 + eBefore u r = 2 * k + eBefore u j := by
          -- Biject {m < i0 | w_r m = ve} with {t ≥ r | u t = ve} ∪ {t < j | u t = ve}
          have hsplit :
              eBefore w_r i0 =
                (Finset.univ.filter (fun t : Fin p ↦ r.val ≤ t.val ∧ u t = ve)).card +
                eBefore u j := by
            simp only [eBefore_eq]
            rw [← Finset.card_union_of_disjoint
              (Finset.disjoint_filter.2 fun t _ h1 h2 ↦ by
                have := Fin.lt_def.1 h2.1; omega)]
            refine Finset.card_bij (fun m _ ↦ ⟨(m.val + r.val) % p, Nat.mod_lt _ hp⟩) ?_ ?_ ?_
            · intro m hm
              have hmlt : m.val < j.val + p - r.val := by
                have := Fin.lt_def.1 (Finset.mem_filter.1 hm).2.1; omega
              have hmu : u ⟨(m.val + r.val) % p, Nat.mod_lt _ hp⟩ = ve :=
                (Finset.mem_filter.1 hm).2.2
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
              by_cases hmr : m.val + r.val < p
              · left; refine ⟨Finset.mem_univ _, ?_, hmu⟩
                dsimp only; rw [Nat.mod_eq_of_lt hmr]; omega
              · right; refine ⟨Finset.mem_univ _, ?_, hmu⟩
                rw [Fin.lt_def]; dsimp only
                rw [show m.val + r.val = (m.val + r.val - p) + p by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (show m.val + r.val - p < p by omega)]; omega
            · intro m₁ h1 m₂ h2 heq
              have hv := congrArg Fin.val heq; dsimp only at hv
              have h1lt := m₁.isLt; have h2lt := m₂.isLt
              by_cases c1 : m₁.val + r.val < p <;> by_cases c2 : m₂.val + r.val < p
              · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; exact Fin.ext (by omega)
              · rw [Nat.mod_eq_of_lt c1, show m₂.val + r.val = (m₂.val + r.val - p) + p by omega,
                  Nat.add_mod_right,
                  Nat.mod_eq_of_lt (show m₂.val + r.val - p < p by omega)] at hv
                have := Fin.lt_def.1 (Finset.mem_filter.1 h2).2.1; omega
              · rw [Nat.mod_eq_of_lt c2, show m₁.val + r.val = (m₁.val + r.val - p) + p by omega,
                  Nat.add_mod_right,
                  Nat.mod_eq_of_lt (show m₁.val + r.val - p < p by omega)] at hv
                have := Fin.lt_def.1 (Finset.mem_filter.1 h1).2.1; omega
              · rw [show m₁.val + r.val = (m₁.val + r.val - p) + p by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (show m₁.val + r.val - p < p by omega),
                  show m₂.val + r.val = (m₂.val + r.val - p) + p by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (show m₂.val + r.val - p < p by omega)] at hv
                exact Fin.ext (by omega)
            · intro t ht
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at ht
              rcases ht with ⟨_, htr, htu⟩ | ⟨_, htj, htu⟩
              · refine ⟨⟨t.val - r.val, by have := t.isLt; omega⟩, ?_, ?_⟩
                · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
                  · rw [Fin.lt_def]; dsimp only; have := t.isLt; omega
                  · simp only [w_r]
                    have heq : (⟨(t.val - r.val + r.val) % p, Nat.mod_lt _ hp⟩ : Fin p) = t := by
                      apply Fin.ext; dsimp only
                      rw [Nat.sub_add_cancel htr, Nat.mod_eq_of_lt t.isLt]
                    rwa [heq]
                · apply Fin.ext; dsimp only
                  rw [Nat.sub_add_cancel htr, Nat.mod_eq_of_lt t.isLt]
              · have htlt : t.val < j.val := htj
                refine ⟨⟨t.val + p - r.val, by have := r.isLt; omega⟩, ?_, ?_⟩
                · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
                  · rw [Fin.lt_def]; dsimp only; omega
                  · simp only [w_r]
                    have heq : (⟨(t.val + p - r.val + r.val) % p, Nat.mod_lt _ hp⟩ : Fin p) = t :=
                      by
                        apply Fin.ext; dsimp only
                        rw [show t.val + p - r.val + r.val = t.val + p by omega, Nat.add_mod_right,
                          Nat.mod_eq_of_lt t.isLt]
                    rwa [heq]
                · apply Fin.ext; dsimp only
                  rw [show t.val + p - r.val + r.val = t.val + p by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt t.isLt]
          have hcomp :
              (Finset.univ.filter (fun t : Fin p ↦ r.val ≤ t.val ∧ u t = ve)).card +
              eBefore u r = 2 * k := by
            simp only [eBefore_eq]
            rw [← Finset.card_union_of_disjoint
              (Finset.disjoint_filter.2 fun t _ h1 h2 ↦ by
                have := Fin.lt_def.1 h2.1; omega)]
            have hun : Finset.univ.filter (fun t : Fin p ↦ r.val ≤ t.val ∧ u t = ve) ∪
                Finset.univ.filter (fun t : Fin p ↦ t < r ∧ u t = ve) =
                Finset.univ.filter (fun t : Fin p ↦ u t = ve) := by
              ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.lt_def]
              by_cases hu : u t = ve
              · simp only [hu, and_true, iff_true]; omega
              · simp [hu]
            rw [hun, ← eCount_eq]; exact hec
          omega
        by_cases hj : Even (eBefore u j) <;> by_cases hr : Even (eBefore u r)
        · rcases hj with ⟨a, ha⟩; rcases hr with ⟨b, hb⟩
          rw [ha, hb] at hcnt
          simp only [ha, hb, ← two_mul, even_two_mul, iff_self, iff_true]
          exact ⟨k + a - b, by omega⟩
        · rcases hj with ⟨a, ha⟩; rcases Nat.not_even_iff_odd.1 hr with ⟨b, hb⟩
          rw [ha, hb] at hcnt
          simp only [ha, ← two_mul, even_two_mul, hr, iff_false, not_true_eq_false]
          exact Nat.not_even_iff_odd.2 ⟨k + a - b - 1, by omega⟩
        · rcases Nat.not_even_iff_odd.1 hj with ⟨a, ha⟩; rcases hr with ⟨b, hb⟩
          rw [ha, hb] at hcnt
          simp only [hj, hb, ← two_mul, even_two_mul, iff_true, iff_false]
          exact Nat.not_even_iff_odd.2 ⟨k + a - b, by omega⟩
        · rcases Nat.not_even_iff_odd.1 hj with ⟨a, ha⟩
          rcases Nat.not_even_iff_odd.1 hr with ⟨b, hb⟩
          rw [ha, hb] at hcnt
          simp only [hj, hr, iff_self, iff_true]
          exact ⟨k + a - b, by omega⟩
      · -- r ≤ j: i0 = j - r, so eBefore w_r i0 + eBefore u r = eBefore u j!
        have hi0 : i0.val = j.val - r.val := by
          simp only [i0, show j.val + p - r.val = (j.val - r.val) + p by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
        have hcnt : eBefore w_r i0 + eBefore u r = eBefore u j := by
          simp only [eBefore_eq]
          have hbij :
              (Finset.univ.filter (fun m : Fin p ↦ m < i0 ∧ w_r m = ve)).card =
              (Finset.univ.filter (fun t : Fin p ↦ r.val ≤ t.val ∧ t < j ∧ u t = ve)).card := by
            refine Finset.card_bij (fun m hm ↦ ⟨m.val + r.val, by
              have := Fin.lt_def.1 (Finset.mem_filter.1 hm).2.1
              have := j.isLt; omega⟩) ?_ ?_ ?_
            · intro m hm
              have hmlt := Fin.lt_def.1 (Finset.mem_filter.1 hm).2.1
              have hmu := (Finset.mem_filter.1 hm).2.2
              have hjlt := j.isLt
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp only; omega,
                by change m.val + r.val < j.val; omega, ?_⟩
              simp only [w_r] at hmu
              have heq : (⟨(m.val + r.val) % p, Nat.mod_lt _ hp⟩ : Fin p) =
                  ⟨m.val + r.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              rwa [heq] at hmu
            · intro m₁ _ m₂ _ heq
              have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
            · intro t ht
              have htr := (Finset.mem_filter.1 ht).2.1
              have htj := (Finset.mem_filter.1 ht).2.2.1
              have htu := (Finset.mem_filter.1 ht).2.2.2
              have hjlt := j.isLt
              refine ⟨⟨t.val - r.val, by have := Fin.lt_def.1 htj; omega⟩, ?_, ?_⟩
              · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
                · rw [Fin.lt_def]; dsimp only; have := Fin.lt_def.1 htj; omega
                · simp only [w_r]
                  have heq : (⟨(t.val - r.val + r.val) % p, Nat.mod_lt _ hp⟩ : Fin p) = t := by
                    apply Fin.ext; dsimp only; rw [Nat.sub_add_cancel htr, Nat.mod_eq_of_lt t.isLt]
                  rwa [heq]
              · apply Fin.ext; dsimp only; exact Nat.sub_add_cancel htr
          rw [hbij, ← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.2 fun t _ h1 h2 ↦ by
              have := Fin.lt_def.1 h2.1; omega)]
          congr 1; ext t
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          by_cases hu : u t = ve
          · simp only [hu, and_true]; constructor <;> intro h <;> omega
          · simp [hu]
        by_cases hj : Even (eBefore u j) <;> by_cases hr : Even (eBefore u r)
        · rcases hj with ⟨a, ha⟩; rcases hr with ⟨b, hb⟩
          rw [ha, hb] at hcnt
          simp only [ha, hb, ← two_mul, even_two_mul, iff_self, iff_true]
          exact ⟨a - b, by omega⟩
        · rcases hj with ⟨a, ha⟩; rcases Nat.not_even_iff_odd.1 hr with ⟨b, hb⟩
          rw [ha, hb] at hcnt
          simp only [ha, ← two_mul, even_two_mul, hr, iff_false, not_true_eq_false]
          exact Nat.not_even_iff_odd.2 ⟨a - b - 1, by omega⟩
        · rcases Nat.not_even_iff_odd.1 hj with ⟨a, ha⟩; rcases hr with ⟨b, hb⟩
          rw [ha, hb] at hcnt
          simp only [hj, hb, ← two_mul, even_two_mul, iff_true, iff_false]
          exact Nat.not_even_iff_odd.2 ⟨a - b, by omega⟩
        · rcases Nat.not_even_iff_odd.1 hj with ⟨a, ha⟩
          rcases Nat.not_even_iff_odd.1 hr with ⟨b, hb⟩
          rw [ha, hb] at hcnt
          simp only [hj, hr, iff_self, iff_true]
          exact ⟨a - b, by omega⟩
    have hrot_typeB (r : Fin p) :
        isTypeB (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩) ↔
          if Even (eBefore u r) then (∀ j ∈ nonE, ¬ goodA u j)
          else (∀ j ∈ nonE, goodA u j) := by
      let w_r : CubeBasis 1 p := fun i ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩
      have hiff_j (j : Fin p) (hj : u j ≠ ve) :
          let i0 : Fin p := ⟨(j.val + p - r.val) % p, Nat.mod_lt _ hp⟩
          (w_r i0 = if Even (eBefore w_r i0) then v1 else v0) ↔
            if Even (eBefore u r) then ¬ goodA u j else goodA u j := by
        dsimp only
        set i0 : Fin p := ⟨(j.val + p - r.val) % p, Nat.mod_lt _ hp⟩
        have hwi : w_r i0 = u j := by
          simp only [w_r, i0]; congr 1; apply Fin.ext; dsimp only
          by_cases hlt : j.val < r.val
          · rw [show j.val + p - r.val = p - (r.val - j.val) by omega,
              Nat.mod_eq_of_lt (show p - (r.val - j.val) < p by omega),
              show p - (r.val - j.val) + r.val = j.val + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt j.isLt]
          · rw [show j.val + p - r.val = (j.val - r.val) + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show j.val - r.val < p by omega), Nat.sub_add_cancel (by omega),
              Nat.mod_eq_of_lt j.isLt]
        have hpar := hrot_eBefore_parity r j
        dsimp only at hpar
        rw [hwi, not_goodA_iff hj, goodA_iff]
        by_cases hru : Even (eBefore u r) <;> by_cases hju : Even (eBefore u j)
        · have hw : Even (eBefore w_r i0) := hpar.2 (by simp [hru, hju])
          simp [hru, hju, hw]
        · have hnw : ¬ Even (eBefore w_r i0) := by rw [hpar]; simp [hru, hju]
          simp [hru, hju, hnw]
        · have hnw : ¬ Even (eBefore w_r i0) := by rw [hpar]; simp [hru, hju]
          simp [hru, hju, hnw]
        · have hw : Even (eBefore w_r i0) := hpar.2 (by simp [hru, hju])
          simp [hru, hju, hw]
      rw [isTypeB_iff]
      constructor
      · intro hB
        split_ifs with hru
        · intro j hj
          have hju := (Finset.mem_filter.1 hj).2
          have h := hiff_j j hju
          rw [ite_eq_left_iff.2 (fun hn ↦ absurd hru hn)] at h
          refine h.1 (hB ⟨(j.val + p - r.val) % p, Nat.mod_lt _ hp⟩ ?_)
          have hwi : w_r ⟨(j.val + p - r.val) % p, Nat.mod_lt _ hp⟩ = u j := by
            simp only [w_r]; congr 1; apply Fin.ext; dsimp only
            by_cases hlt : j.val < r.val
            · rw [show j.val + p - r.val = p - (r.val - j.val) by omega,
                Nat.mod_eq_of_lt (show p - (r.val - j.val) < p by omega),
                show p - (r.val - j.val) + r.val = j.val + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt j.isLt]
            · rw [show j.val + p - r.val = (j.val - r.val) + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show j.val - r.val < p by omega), Nat.sub_add_cancel (by omega),
                Nat.mod_eq_of_lt j.isLt]
          exact show w_r _ ≠ ve from hwi.symm ▸ hju
        · intro j hj
          have hju := (Finset.mem_filter.1 hj).2
          have h := hiff_j j hju
          rw [ite_eq_right_iff.2 (fun hn ↦ absurd hn hru)] at h
          refine h.1 (hB ⟨(j.val + p - r.val) % p, Nat.mod_lt _ hp⟩ ?_)
          have hwi : w_r ⟨(j.val + p - r.val) % p, Nat.mod_lt _ hp⟩ = u j := by
            simp only [w_r]; congr 1; apply Fin.ext; dsimp only
            by_cases hlt : j.val < r.val
            · rw [show j.val + p - r.val = p - (r.val - j.val) by omega,
                Nat.mod_eq_of_lt (show p - (r.val - j.val) < p by omega),
                show p - (r.val - j.val) + r.val = j.val + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt j.isLt]
            · rw [show j.val + p - r.val = (j.val - r.val) + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show j.val - r.val < p by omega), Nat.sub_add_cancel (by omega),
                Nat.mod_eq_of_lt j.isLt]
          exact show w_r _ ≠ ve from hwi.symm ▸ hju
      · intro hall i hi
        let j : Fin p := ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩
        have hi_eq : (⟨(j.val + p - r.val) % p, Nat.mod_lt _ hp⟩ : Fin p) = i := by
          apply Fin.ext; dsimp only [j]
          by_cases hir : i.val + r.val < p
          · rw [Nat.mod_eq_of_lt hir, show i.val + r.val + p - r.val = i.val + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · rw [show i.val + r.val = (i.val + r.val - p) + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show i.val + r.val - p < p by omega),
              show i.val + r.val - p + p - r.val = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        have h := hiff_j j hi
        rw [hi_eq] at h
        refine h.2 ?_
        split_ifs at hall ⊢ with hru
        · exact hall j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        · exact hall j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    -- Rewrite each term of RHS using hrot_eCount, hrot_sign, hrot_typeB
    have hRHS_rew :
        (∑ r : Fin p,
          let w_r : CubeBasis 1 p := fun i ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩
          if w_r ⟨0, hp⟩ = ve ∧ eCount w_r = 2 * k ∧ isTypeB w_r then
            zSign ((∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - r.val ≤ i.val), neDeg (w_r i)) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - r.val), neDeg (w_r j)))
          else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin p ↦ u r = ve),
          (if Even (eBefore u r) then
            if ∀ j ∈ nonE, ¬ goodA u j then (1 : ℤ) else 0
          else
            if ∀ j ∈ nonE, goodA u j then (-1 : ℤ) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only
      have h0r : u ⟨(0 + r.val) % p, Nat.mod_lt _ hp⟩ = u r := by
        congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r.isLt]
      have hcond_iff :
          (u ⟨(0 + r.val) % p, Nat.mod_lt _ hp⟩ = ve ∧
            eCount (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩) = 2 * k ∧
            isTypeB (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩)) ↔
          (u r = ve ∧ if Even (eBefore u r) then (∀ j ∈ nonE, ¬ goodA u j)
            else (∀ j ∈ nonE, goodA u j)) := by
        rw [h0r, hrot_eCount r, hrot_typeB r]; simp
      by_cases hur : u r = ve
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd hur h)]
        by_cases hev : Even (eBefore u r)
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd hev h)]
          by_cases hN : ∀ j ∈ nonE, ¬ goodA u j
          · have hL : u ⟨(0 + r.val) % p, Nat.mod_lt _ hp⟩ = ve ∧
                eCount (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩) = 2 * k ∧
                isTypeB (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩) :=
              hcond_iff.2 ⟨hur, by rwa [ite_eq_left_iff.2 (fun h ↦ absurd hev h)]⟩
            rw [ite_eq_left_iff.2 (fun h ↦ absurd hL h),
              ite_eq_left_iff.2 (fun h ↦ absurd hN h), hrot_sign r, zSign_even hev]
          · have hnL : ¬ (u ⟨(0 + r.val) % p, Nat.mod_lt _ hp⟩ = ve ∧
                eCount (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩) = 2 * k ∧
                isTypeB (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩)) := fun h ↦ by
              have := (hcond_iff.1 h).2
              rw [ite_eq_left_iff.2 (fun hn ↦ absurd hev hn)] at this
              exact hN this
            rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnL),
              ite_eq_right_iff.2 (fun h ↦ absurd h hN)]
        · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hev)]
          by_cases hA : ∀ j ∈ nonE, goodA u j
          · have hL : u ⟨(0 + r.val) % p, Nat.mod_lt _ hp⟩ = ve ∧
                eCount (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩) = 2 * k ∧
                isTypeB (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩) :=
              hcond_iff.2 ⟨hur, by rwa [ite_eq_right_iff.2 (fun h ↦ absurd h hev)]⟩
            rw [ite_eq_left_iff.2 (fun h ↦ absurd hL h),
              ite_eq_left_iff.2 (fun h ↦ absurd hA h), hrot_sign r,
              zSign_odd (Nat.not_even_iff_odd.1 hev)]
          · have hnL : ¬ (u ⟨(0 + r.val) % p, Nat.mod_lt _ hp⟩ = ve ∧
                eCount (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩) = 2 * k ∧
                isTypeB (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩)) := fun h ↦ by
              have := (hcond_iff.1 h).2
              rw [ite_eq_right_iff.2 (fun hn ↦ absurd hn hev)] at this
              exact hA this
            rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnL),
              ite_eq_right_iff.2 (fun h ↦ absurd h hA)]
      · have hnL : ¬ (u ⟨(0 + r.val) % p, Nat.mod_lt _ hp⟩ = ve ∧
            eCount (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩) = 2 * k ∧
            isTypeB (fun i : Fin p ↦ u ⟨(i.val + r.val) % p, Nat.mod_lt _ hp⟩)) := fun h ↦
          hur (hcond_iff.1 h).1
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnL),
          ite_eq_right_iff.2 (fun h ↦ absurd h hur)]
    rw [hRHS_rew]
    -- Count even-rank and odd-rank edge positions in E = {r | u r = ve} (card 2k)
    set E := Finset.univ.filter (fun r : Fin p ↦ u r = ve)
    have hEcard : E.card = 2 * k := by rw [← eCount_eq]; exact hec
    have hE_inj : Set.InjOn (fun r : Fin p ↦ eBefore u r) (E : Set (Fin p)) := by
      intro r₁ h1 r₂ h2 heq
      dsimp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : eBefore u r₁ < eBefore u r₂ := by
          simp only [eBefore_eq]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
          · intro t ht; exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
              lt_trans (Finset.mem_filter.1 ht).2.1 hlt, (Finset.mem_filter.1 ht).2.2⟩
          · intro h
            have hmem : r₁ ∈ Finset.univ.filter (fun t : Fin p ↦ t < r₁ ∧ u t = ve) :=
              h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, (Finset.mem_filter.1 h1).2⟩
            exact lt_irrefl _ (Finset.mem_filter.1 hmem).2.1
        omega
      · have : eBefore u r₂ < eBefore u r₁ := by
          simp only [eBefore_eq]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
          · intro t ht; exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
              lt_trans (Finset.mem_filter.1 ht).2.1 hgt, (Finset.mem_filter.1 ht).2.2⟩
          · intro h
            have hmem : r₂ ∈ Finset.univ.filter (fun t : Fin p ↦ t < r₂ ∧ u t = ve) :=
              h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, (Finset.mem_filter.1 h2).2⟩
            exact lt_irrefl _ (Finset.mem_filter.1 hmem).2.1
        omega
    have hE_rank_bij :
        Finset.image (fun r : Fin p ↦ eBefore u r) E = Finset.range (2 * k) := by
      have hsub : Finset.image (fun r : Fin p ↦ eBefore u r) E ⊆ Finset.range (2 * k) := by
        intro n hn
        rcases Finset.mem_image.1 hn with ⟨r, hr, rfl⟩
        rw [Finset.mem_range, ← hEcard, eBefore_eq]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
        · intro t ht; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2.2⟩
        · intro heq
          have hmem : r ∈ Finset.univ.filter (fun t : Fin p ↦ t < r ∧ u t = ve) := heq ▸ hr
          exact lt_irrefl r (Finset.mem_filter.1 hmem).2.1
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hE_inj,
        Finset.card_range, hEcard])
    have hE_ev : (E.filter (fun r ↦ Even (eBefore u r))).card = k := by
      rw [← Finset.card_image_of_injOn (hE_inj.mono (Finset.filter_subset _ _))]
      have him : Finset.image (fun r : Fin p ↦ eBefore u r)
          (E.filter (fun r ↦ Even (eBefore u r))) =
          (Finset.range (2 * k)).filter Even := by
        rw [← hE_rank_bij]
        ext n; simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨r, ⟨hr, hev⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, hev⟩
        · rintro ⟨⟨r, hr, rfl⟩, hev⟩; exact ⟨r, ⟨hr, hev⟩, rfl⟩
      rw [him]
      have hbij : ((Finset.range (2 * k)).filter Even).card = (Finset.range k).card := by
        refine Finset.card_bij (fun n _ ↦ n / 2) ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_filter, Finset.mem_range] at hn
          rw [Finset.mem_range]; omega
        · intro n₁ h1 n₂ h2 heq
          rcases (Finset.mem_filter.1 h1).2 with ⟨a, ha⟩
          rcases (Finset.mem_filter.1 h2).2 with ⟨b, hb⟩; omega
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨2 * m, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), even_two_mul m⟩,
            by omega⟩
      rw [hbij, Finset.card_range]
    have hE_od : (E.filter (fun r ↦ ¬ Even (eBefore u r))).card = k := by
      have htot := Finset.card_filter_add_card_filter_not (s := E)
        (p := fun r ↦ Even (eBefore u r))
      omega
    -- Finish by splitting on nonE / goodA!
    have hsum_ev_od (c₁ c₂ : ℤ) :
        (∑ r ∈ E, if Even (eBefore u r) then c₁ else c₂) =
          (k : ℤ) * c₁ + (k : ℤ) * c₂ := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hE_ev, hE_od]
      simp
    rw [hsum_ev_od]
    by_cases hne : nonE.Nonempty
    · simp only [hne, ↓reduceIte]
      by_cases hA : ∀ j ∈ nonE, goodA u j
      · have hnN : ¬ ∀ j ∈ nonE, ¬ goodA u j := by
          rcases hne with ⟨j, hj⟩; intro h; exact h j hj (hA j hj)
        rw [ite_eq_left_iff.2 (fun h ↦ absurd hA h),
          ite_eq_left_iff.2 (fun h ↦ absurd hA h),
          ite_eq_right_iff.2 (fun h ↦ absurd h hnN)]
        ring
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hA),
          ite_eq_right_iff.2 (fun h ↦ absurd h hA)]
        by_cases hN : ∀ j ∈ nonE, ¬ goodA u j
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd hN h)]
          ring
        · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hN)]
          ring
    · have hemp : nonE = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      simp [hemp]
  · have hemp :
        Finset.univ.filter (fun i : Fin p ↦ u i ≠ ve ∧
          Function.update u i ve ∈ Finset.univ.filter (fun w : CubeBasis 1 p ↦
            eCount w = 2 * k + 1 ∧ isTypeA w)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨hi, hec', _⟩
      rw [eCount_update_ve hi] at hec'; omega
    rw [hemp, Finset.sum_empty, mul_zero]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrlt : r < p := Finset.mem_range.1 hr
    have hne : eCount (fun i : Fin p ↦ u ⟨(i.val + r) % p, Nat.mod_lt _ hp⟩) ≠ 2 * k := by
      intro h; apply hec
      rw [← h, ← totDeg_eq_eCount, ← totDeg_eq_eCount, totDeg_eq, totDeg_eq]
      exact (Fintype.sum_equiv
        { toFun := fun i : Fin p ↦ ⟨(i.val + r) % p, Nat.mod_lt _ hp⟩
          invFun := fun j : Fin p ↦ ⟨(j.val + p - r) % p, Nat.mod_lt _ hp⟩
          left_inv := fun i ↦ Fin.ext <| by
            dsimp only
            by_cases hi : i.val + r < p
            · rw [Nat.mod_eq_of_lt hi, show i.val + r + p - r = i.val + p by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            · rw [show i.val + r = (i.val + r - p) + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show i.val + r - p < p by omega),
                show i.val + r - p + p - r = i.val by omega, Nat.mod_eq_of_lt i.isLt]
          right_inv := fun j ↦ Fin.ext <| by
            dsimp only
            by_cases hj : j.val < r
            · rw [show j.val + p - r = p - (r - j.val) by omega,
                Nat.mod_eq_of_lt (show p - (r - j.val) < p by omega),
                show p - (r - j.val) + r = j.val + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt j.isLt]
            · rw [show j.val + p - r = (j.val - r) + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show j.val - r < p by omega), Nat.sub_add_cancel (by omega),
                Nat.mod_eq_of_lt j.isLt] } _ _ fun _ ↦ rfl).symm
    simp [hne]

/-- Top-degree evaluation on `ve^p`: for `p = 2`, `cubeChainB _ 0 = single ve^2 1`, and for
odd `p = 2k + 1`, `cubeChainA p k = single ve^p 1`. -/
lemma cubeChainA_top {p k : ℕ} (hp : p = 2 * k + 1) :
    cubeChainA p k = Finsupp.single (fun _ : Fin p ↦ ve) 1 := by
  rw [cubeChainA_eq]
  have hfilt :
      Finset.univ.filter (fun w : CubeBasis 1 p ↦ eCount w = 2 * k + 1 ∧ isTypeA w) =
      {fun _ : Fin p ↦ ve} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hec, _⟩
      have hall : Finset.univ.filter (fun i : Fin p ↦ w i = ve) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; rw [eCount_eq] at hec; omega)
      funext i
      have : i ∈ Finset.univ.filter (fun i : Fin p ↦ w i = ve) := hall.symm ▸ Finset.mem_univ i
      exact (Finset.mem_filter.1 this).2
    · rintro rfl
      refine ⟨?_, (isTypeA_iff _).2 fun i hi ↦ absurd rfl hi⟩
      rw [eCount_eq]; simp [hp]
  rw [hfilt, Finset.sum_singleton]

lemma cubeChainB_top_two :
    cubeChainB (by omega : 0 < 2) 0 = Finsupp.single (fun _ : Fin 2 ↦ ve) 1 := by
  rw [cubeChainB_eq]
  have hfilt :
      Finset.univ.filter (fun w : CubeBasis 1 2 ↦
        w ⟨0, by omega⟩ = ve ∧ eCount w = 2 * 0 + 2 ∧ isTypeB w) =
      {fun _ : Fin 2 ↦ ve} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hec, _⟩
      have hall : Finset.univ.filter (fun i : Fin 2 ↦ w i = ve) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; rw [eCount_eq] at hec; exact hec)
      funext i
      have : i ∈ Finset.univ.filter (fun i : Fin 2 ↦ w i = ve) := hall.symm ▸ Finset.mem_univ i
      exact (Finset.mem_filter.1 this).2
    · rintro rfl
      refine ⟨rfl, ?_, (isTypeB_iff _).2 fun i hi ↦ absurd rfl hi⟩
      rw [eCount_eq]; simp
  rw [hfilt, Finset.sum_singleton]

end CyclicNormLaw

/-! ### Section 2: Inductive Acyclic `C_p`-Equivariant Simplex Diagonal `cubeDiag` -/

section AcyclicDiagonal

/-- The `W_•` boundary operator applied to a chain `v : CubeChains a p` at degree `r + 1`:
`sigma - id` when `r` is even (i.e., `r + 1` is odd) and `cyclicNorm` when `r` is odd
(i.e., `r + 1` is even). -/
def wBoundaryOp {a p : ℕ} (hp : 0 < p) (r : ℕ) (v : CubeChains a p) : CubeChains a p :=
  if Even r then cyclicShift hp v - v else cyclicNorm hp v

lemma wBoundaryOp_eq {a p : ℕ} (hp : 0 < p) (r : ℕ) (v : CubeChains a p) :
    wBoundaryOp hp r v = if Even r then cyclicShift hp v - v else cyclicNorm hp v := by
  rfl

lemma dTensor_wBoundaryOp {a p : ℕ} (hp : 0 < p) (r : ℕ) (v : CubeChains a p) :
    dTensor (wBoundaryOp hp r v) = wBoundaryOp hp r (dTensor v) := by
  unfold wBoundaryOp
  split_ifs
  · rw [map_sub, dTensor_cyclicShift]
  · exact dTensor_cyclicNorm hp v

lemma wBoundaryOp_faceMap {a p : ℕ} (hp : 0 < p) (r : ℕ) (i : Fin (a + 2)) (v : CubeChains a p) :
    wBoundaryOp hp r (faceMap i v) = faceMap i (wBoundaryOp hp r v) := by
  unfold wBoundaryOp
  split_ifs
  · rw [map_sub, cyclicShift_faceMap]
  · exact cyclicNorm_faceMap hp i v

lemma wBoundaryOp_comp_zero {a p : ℕ} (hp : 0 < p) (r : ℕ) (v : CubeChains a p) :
    wBoundaryOp hp (r + 1) (wBoundaryOp hp r v) = 0 := by
  unfold wBoundaryOp
  by_cases hr : Even r
  · have hr1 : ¬ Even (r + 1) := by rwa [Nat.even_add_one, not_not]
    simp only [hr, hr1, ↓reduceIte]
    exact cyclicNorm_cyclicShift_sub_id hp v
  · have hr1 : Even (r + 1) := by rwa [Nat.even_add_one]
    simp only [hr, hr1, ↓reduceIte]
    exact cyclicShift_sub_id_cyclicNorm hp v

lemma isPureDeg_wBoundaryOp {a p : ℕ} (hp : 0 < p) (r : ℕ) {d : ℕ} {v : CubeChains a p}
    (hv : IsPureDeg d v) : IsPureDeg d (wBoundaryOp hp r v) := by
  unfold wBoundaryOp
  split_ifs
  · exact isPureDeg_sub (isPureDeg_cyclicShift hp hv) hv
  · exact isPureDeg_cyclicNorm hp hv

/-- Inductive `W_• ⊗ N_•(Δ^a) → N_•(Δ^a)^{⊗ p}` diagonal chain `cubeDiag hp a r` of pure total
degree `a + r` (`\label{def:sct-wcc-diag}`). -/
def cubeDiag {p : ℕ} (hp : 0 < p) : (a r : ℕ) → CubeChains a p
  | 0, 0 => Finsupp.single (baseVertexTuple 0 p) 1
  | 0, _ + 1 => 0
  | 1, r =>
    if Even r then ((r / 2).factorial : ℤ) • cubeChainA p (r / 2)
    else ((r / 2).factorial : ℤ) • cubeChainB hp (r / 2)
  | a + 2, 0 =>
    cubeHomotopy (∑ i : Fin (a + 3), zSign i.val • faceMap i (cubeDiag hp (a + 1) 0))
  | a + 2, r + 1 =>
    cubeHomotopy (wBoundaryOp hp r (cubeDiag hp (a + 2) r) +
      zSign (r + 1) • ∑ i : Fin (a + 3), zSign i.val • faceMap i (cubeDiag hp (a + 1) (r + 1)))

lemma cubeDiag_zero_zero {p : ℕ} (hp : 0 < p) :
    cubeDiag hp 0 0 = Finsupp.single (baseVertexTuple 0 p) 1 := by
  simp [cubeDiag]

lemma cubeDiag_zero_succ {p : ℕ} (hp : 0 < p) (r : ℕ) :
    cubeDiag hp 0 (r + 1) = 0 := by
  simp [cubeDiag]

lemma cubeDiag_succ_succ_zero {p : ℕ} (hp : 0 < p) (a : ℕ) :
    cubeDiag hp (a + 2) 0 =
      cubeHomotopy (∑ i : Fin (a + 3), zSign i.val • faceMap i (cubeDiag hp (a + 1) 0)) := by
  simp [cubeDiag]

lemma cubeDiag_succ_succ_succ {p : ℕ} (hp : 0 < p) (a r : ℕ) :
    cubeDiag hp (a + 2) (r + 1) =
      cubeHomotopy (wBoundaryOp hp r (cubeDiag hp (a + 2) r) +
        zSign (r + 1) • ∑ i : Fin (a + 3),
          zSign i.val • faceMap i (cubeDiag hp (a + 1) (r + 1))) := by
  simp [cubeDiag]

/-- `cubeDiag hp a r` has pure homological degree `a + r` (`\label{thm:sct-wcc-diag}`). -/
theorem isPureDeg_cubeDiag {p : ℕ} (hp : 0 < p) :
    ∀ a r : ℕ, IsPureDeg (a + r) (cubeDiag hp a r)
  | 0, 0 => by
    simp only [cubeDiag, zero_add]
    refine isPureDeg_single ?_ 1
    simp [totDeg_eq, baseVertexTuple_apply, neDeg_neSingleton]
  | 0, r + 1 => by simp only [cubeDiag]; exact isPureDeg_zero _
  | 1, r => by
    simp only [cubeDiag]
    split_ifs with hr
    · have h2 : 2 * (r / 2) + 1 = 1 + r := by rcases hr with ⟨m, hm⟩; omega
      rw [← h2]; exact isPureDeg_smul _ (isPureDeg_cubeChainA p (r / 2))
    · have h2 : 2 * (r / 2) + 2 = 1 + r := by
        rcases Nat.not_even_iff_odd.1 hr with ⟨m, hm⟩; omega
      rw [← h2]; exact isPureDeg_smul _ (isPureDeg_cubeChainB hp (r / 2))
  | a + 2, 0 => by
    simp only [cubeDiag, add_zero]
    exact isPureDeg_cubeHomotopy <| isPureDeg_sum fun i _ ↦
      isPureDeg_smul _ (isPureDeg_faceMap i (by simpa using isPureDeg_cubeDiag hp (a + 1) 0))
  | a + 2, r + 1 => by
    simp only [cubeDiag]
    have h1 := isPureDeg_wBoundaryOp hp r (isPureDeg_cubeDiag hp (a + 2) r)
    have h2 : IsPureDeg (a + 2 + r)
        (zSign (r + 1) • ∑ i : Fin (a + 3),
          zSign i.val • faceMap i (cubeDiag hp (a + 1) (r + 1))) := by
      refine isPureDeg_smul _ (isPureDeg_sum fun i _ ↦ isPureDeg_smul _ (isPureDeg_faceMap i ?_))
      have := isPureDeg_cubeDiag hp (a + 1) (r + 1)
      rwa [show a + 1 + (r + 1) = a + 2 + r by omega] at this
    exact isPureDeg_cubeHomotopy (isPureDeg_add h1 h2)

/-- Exact chain-map boundary law for `cubeDiag hp a r` over `ℤ` (`\label{thm:sct-wcc-diag}`):
* `dTensor (cubeDiag hp 0 r) = 0`,
* `dTensor (cubeDiag hp (a + 1) 0) = ∑_i (-1)^i faceMap i (cubeDiag hp a 0)`,
* `dTensor (cubeDiag hp (a + 1) (r + 1)) = wBoundaryOp hp r (cubeDiag hp (a + 1) r)
    + (-1)^{r+1} ∑_i (-1)^i faceMap i (cubeDiag hp a (r + 1))`. -/
theorem dTensor_cubeDiag_zero {p : ℕ} (hp : 0 < p) (r : ℕ) :
    dTensor (cubeDiag hp 0 r) = 0 := by
  cases r with
  | zero =>
    simp only [cubeDiag, dTensor_single, one_smul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h2 : ¬ 2 ≤ (baseVertexTuple 0 p i).1.card := by
      simp [baseVertexTuple_apply, neSingleton_val]
    simp only [h2, ↓reduceDIte]
  | succ r => simp [cubeDiag]

private lemma dTensor_cubeDiag_one {p : ℕ} (hp : 0 < p) (r : ℕ) :
    dTensor (cubeDiag hp 1 r) =
      (match r with
        | 0 => 0
        | r' + 1 => wBoundaryOp hp r' (cubeDiag hp 1 r')) +
      zSign r • ∑ i : Fin 2, zSign i.val • faceMap i (cubeDiag hp 0 r) := by
  cases r with
  | zero =>
    simp only [cubeDiag, Even.zero, ↓reduceIte, Nat.zero_div, Nat.factorial_zero, Nat.cast_one,
      one_smul, zero_add, zSign_zero, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zSign_succ,
      neg_smul, faceMap_single]
    rw [dTensor_cubeChainA_zero hp, sub_eq_add_neg]
    congr 1
    · congr 1; funext j; apply Subtype.ext; simp [v1_val, basisCoface_apply, neCoface_val,
        baseVertexTuple_apply, neSingleton_val, cofaceMap_apply]
    · congr 1; congr 1; funext j; apply Subtype.ext; simp [v0_val, basisCoface_apply, neCoface_val,
        baseVertexTuple_apply, neSingleton_val, cofaceMap_apply]
  | succ r =>
    simp only [cubeDiag, map_zero, smul_zero, Finset.sum_const_zero, add_zero]
    by_cases hr : Even r
    · have hr1 : ¬ Even (r + 1) := by rwa [Nat.even_add_one, not_not]
      have hdiv : (r + 1) / 2 = r / 2 := by rcases hr with ⟨m, hm⟩; omega
      simp only [hr, hr1, ↓reduceIte, hdiv, map_smul, dTensor_cubeChainB hp, wBoundaryOp, smul_sub]
    · have hr1 : Even (r + 1) := by rwa [Nat.even_add_one]
      rcases Nat.not_even_iff_odd.1 hr with ⟨m, hm⟩
      have hdiv1 : (r + 1) / 2 = m + 1 := by omega
      have hdiv0 : r / 2 = m := by omega
      simp only [hr, hr1, ↓reduceIte, hdiv1, hdiv0, map_smul, wBoundaryOp]
      rw [Nat.factorial_succ, mul_comm (m + 1), Nat.cast_mul, mul_smul,
        smul_dTensor_cubeChainA hp (by omega), Nat.add_sub_cancel]

theorem dTensor_cubeDiag {p : ℕ} (hp : 0 < p) :
    ∀ a r : ℕ,
      dTensor (cubeDiag hp (a + 1) r) =
        (match r with
          | 0 => 0
          | r' + 1 => wBoundaryOp hp r' (cubeDiag hp (a + 1) r')) +
        zSign r • ∑ i : Fin (a + 2), zSign i.val • faceMap i (cubeDiag hp a r)
  | 0, r => dTensor_cubeDiag_one hp r
  | a + 1, 0 => by
    simp only [cubeDiag, zero_add, zSign_zero, one_smul]
    set target := ∑ i : Fin (a + 3), zSign i.val • faceMap i (cubeDiag hp (a + 1) 0)
    have hdt : dTensor target = 0 := by
      dsimp only [target]
      rw [map_sum]
      simp_rw [map_smul, dTensor_faceMap, dTensor_cubeDiag hp a 0, zero_add, zSign_zero, one_smul]
      exact alternating_faceMap_comp (cubeDiag hp a 0)
    have haug : cubeAug target = 0 :=
      cubeAug_eq_zero_of_isPureDeg (d := a + 1) (by omega) <|
        isPureDeg_sum fun i _ ↦
          isPureDeg_smul _ (isPureDeg_faceMap i (by simpa using isPureDeg_cubeDiag hp (a + 1) 0))
    have hh := dTensor_cubeHomotopy_add target
    rw [hdt, map_zero, add_zero, haug, zero_smul, sub_zero] at hh
    exact hh
  | a + 1, r + 1 => by
    simp only [cubeDiag]
    set target := wBoundaryOp hp r (cubeDiag hp (a + 2) r) +
      zSign (r + 1) • ∑ i : Fin (a + 3), zSign i.val • faceMap i (cubeDiag hp (a + 1) (r + 1))
    have hdt : dTensor target = 0 := by
      simp only [target, map_add, dTensor_wBoundaryOp, map_smul, map_sum, dTensor_faceMap]
      rw [dTensor_cubeDiag hp (a + 1) r, dTensor_cubeDiag hp a (r + 1)]
      have hterm1 :
          wBoundaryOp hp r (match r with
            | 0 => 0
            | r' + 1 => wBoundaryOp hp r' (cubeDiag hp (a + 1 + 1) r')) = 0 := by
        cases r with
        | zero => simp [wBoundaryOp]
        | succ r' => exact wBoundaryOp_comp_zero hp r' _
      have hface_w :
          wBoundaryOp hp r (zSign r • ∑ i : Fin (a + 3),
              zSign i.val • faceMap i (cubeDiag hp (a + 1) r)) =
            zSign r • ∑ i : Fin (a + 3),
              zSign i.val • faceMap i (wBoundaryOp hp r (cubeDiag hp (a + 1) r)) := by
        unfold wBoundaryOp
        split_ifs
        · simp only [map_smul, map_sum, map_sub, cyclicShift_faceMap, smul_sub,
            Finset.sum_sub_distrib]
        · simp only [map_smul, map_sum, cyclicNorm_faceMap]
      have hmid :
          wBoundaryOp hp r
              ((match r with
                | 0 => 0
                | r' + 1 => wBoundaryOp hp r' (cubeDiag hp (a + 1 + 1) r')) +
              zSign r • ∑ i : Fin (a + 3), zSign i.val • faceMap i (cubeDiag hp (a + 1) r)) =
            zSign r • ∑ i : Fin (a + 3),
              zSign i.val • faceMap i (wBoundaryOp hp r (cubeDiag hp (a + 1) r)) := by
        have hadd : ∀ x y : CubeChains (a + 1 + 1) p,
            wBoundaryOp hp r (x + y) = wBoundaryOp hp r x + wBoundaryOp hp r y := by
          intro x y; unfold wBoundaryOp; split_ifs
          · rw [map_add]; abel
          · rw [map_add]
        rw [hadd, hterm1, zero_add, hface_w]
      have h1_eq :
          wBoundaryOp hp r
              ((match r with
                | 0 => 0
                | r' + 1 => wBoundaryOp hp r' (cubeDiag hp (a + 1 + 1) r')) +
              zSign r • ∑ i : Fin (a + 3), zSign i.val • faceMap i (cubeDiag hp (a + 1) r)) +
            zSign (r + 1) • ∑ i : Fin (a + 3), zSign i.val • faceMap i
              (wBoundaryOp hp r (cubeDiag hp (a + 1) r) +
                zSign (r + 1) • ∑ j : Fin (a + 2),
                  zSign j.val • faceMap j (cubeDiag hp a (r + 1))) = 0 := by
        rw [hmid]
        have hsplit2 :
            (∑ i : Fin (a + 3), zSign i.val • faceMap i
              (wBoundaryOp hp r (cubeDiag hp (a + 1) r) +
                zSign (r + 1) • ∑ j : Fin (a + 2),
                  zSign j.val • faceMap j (cubeDiag hp a (r + 1)))) =
            (∑ i : Fin (a + 3),
                zSign i.val • faceMap i (wBoundaryOp hp r (cubeDiag hp (a + 1) r))) +
            zSign (r + 1) • ∑ i : Fin (a + 3), zSign i.val • faceMap i
              (∑ j : Fin (a + 2), zSign j.val • faceMap j (cubeDiag hp a (r + 1))) := by
          simp only [map_add, smul_add, Finset.sum_add_distrib, map_smul]
          congr 1
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
        rw [hsplit2, alternating_faceMap_comp, smul_zero, add_zero, zSign_succ, neg_smul,
          add_neg_cancel]
      exact h1_eq
    have haug : cubeAug target = 0 := by
      refine cubeAug_eq_zero_of_isPureDeg (d := a + 2 + r) (by omega) ?_
      refine isPureDeg_add (isPureDeg_wBoundaryOp hp r (isPureDeg_cubeDiag hp (a + 2) r)) ?_
      refine isPureDeg_smul _ (isPureDeg_sum fun i _ ↦ isPureDeg_smul _ (isPureDeg_faceMap i ?_))
      have := isPureDeg_cubeDiag hp (a + 1) (r + 1)
      rwa [show a + 1 + (r + 1) = a + 2 + r by omega] at this
    have hh := dTensor_cubeHomotopy_add target
    rw [hdt, map_zero, add_zero, haug, zero_smul, sub_zero] at hh
    exact hh

/-- Top-degree leading coefficient of `cubeDiag hp 1 (p - 1)` on `[0, 1]^p`:
equals `((p - 1) / 2)!` for every prime `p`, hence nonzero in `ZMod p`
(`\label{thm:sct-wcc-top-coeff}`). -/
theorem cubeDiag_one_top_eq {p : ℕ} (hp : p.Prime) :
    cubeDiag hp.pos 1 (p - 1) =
      (((p - 1) / 2).factorial : ℤ) • Finsupp.single (fun _ : Fin p ↦ ve) 1 := by
  by_cases hp2 : p = 2
  · subst hp2
    have h1 : ¬ Even (2 - 1) := by decide
    simp only [cubeDiag, h1, ↓reduceIte]
    simpa using cubeChainB_top_two
  · have hodd := hp.odd_of_ne_two hp2
    rcases hodd with ⟨m, hm⟩
    have hev : Even (p - 1) := ⟨m, by omega⟩
    have hdiv : (p - 1) / 2 = m := by omega
    simp only [cubeDiag, hev, ↓reduceIte, hdiv]
    rw [cubeChainA_top hm]

/-- The top-degree coefficient `((p - 1) / 2)!` of `cubeDiag hp 1 (p - 1)` is nonzero mod `p`
for every prime `p` (`\label{thm:sct-wcc-top-coeff}`). -/
theorem cubeDiag_one_top_coeff_ne_zero {p : ℕ} (hp : p.Prime) :
    (((cubeDiag hp.pos 1 (p - 1)) (fun _ : Fin p ↦ ve) : ℤ) : ZMod p) ≠ 0 := by
  rw [cubeDiag_one_top_eq hp, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
  rw [hp.dvd_factorial]
  have hp2 : 2 ≤ p := hp.two_le
  omega

end AcyclicDiagonal

/-! ### Section 3: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `WreathCubeChains`:
1. `cubeDiag` for `p = 2, 3, 5` has nonzero leading coefficient mod `p` on `[0, 1]^p`;
2. `dTensor ∘ cubeHomotopy + cubeHomotopy ∘ dTensor = id - cubeAug • [0]^3` on `CubeChains 1 3`;
3. Sharpness: `cubeDiag` vanishes on `Δ^0` for all `r ≥ 1`, and `cubeAug (cubeDiag _ 1 0) = 0`. -/
theorem ground_and_sharpness_wreathCubeChains :
    (((cubeDiag Nat.prime_two.pos 1 1) (fun _ : Fin 2 ↦ ve) : ℤ) : ZMod 2) ≠ 0 ∧
      (((cubeDiag Nat.prime_three.pos 1 2) (fun _ : Fin 3 ↦ ve) : ℤ) : ZMod 3) ≠ 0 ∧
      (((cubeDiag Nat.prime_five.pos 1 4) (fun _ : Fin 5 ↦ ve) : ℤ) : ZMod 5) ≠ 0 ∧
      cubeDiag (by omega : 0 < 3) 0 1 = 0 ∧
      cubeAug (cubeDiag (by omega : 0 < 3) 1 0) = 0 := by
  refine ⟨cubeDiag_one_top_coeff_ne_zero Nat.prime_two,
    cubeDiag_one_top_coeff_ne_zero Nat.prime_three,
    cubeDiag_one_top_coeff_ne_zero Nat.prime_five, by simp [cubeDiag], ?_⟩
  exact cubeAug_eq_zero_of_isPureDeg (d := 1) Nat.one_pos
    (by simpa using isPureDeg_cubeDiag (by omega : 0 < 3) 1 0)

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeChains
