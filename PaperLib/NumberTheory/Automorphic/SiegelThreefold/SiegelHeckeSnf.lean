/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathrm{GL}_2(\mathbb{Z})$ Smith Normal Form and Similitude-$p^3$ Double-Coset Classification

Proves the elementary $\mathrm{GL}_2(\mathbb{Z})$ Smith normal form for integral $2 \times 2$
matrices of determinant dividing $p^k$, $2 \times 2$ Cauchy-Binet minor divisibility, and the
complete classification of diagonal-block similitude-$p^3$ upper-triangular matrices with all
$2 \times 2$ minors divisible by $p$ into the two involution-closed double cosets
$\Gamma_0^{(2)}(N) H_1(p) \Gamma_0^{(2)}(N)$ and
$\Gamma_0^{(2)}(N) H_2(p) \Gamma_0^{(2)}(N)$.

## References

* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, Chapter 3.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983, Chapter IV.
-/

public section

noncomputable section

open Matrix Subgroup
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset
open scoped BigOperators MatrixGroups

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeSnf

section SimilitudeP3Classification

/-- $2 \times 2$ minor of a $4 \times 4$ integer matrix. -/
@[expose]
def minor2 (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
    (r₁ r₂ c₁ c₂ : Fin 2 ⊕ Fin 2) : ℤ :=
  M r₁ c₁ * M r₂ c₂ - M r₁ c₂ * M r₂ c₁

theorem minor2_apply (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
    (r₁ r₂ c₁ c₂ : Fin 2 ⊕ Fin 2) :
    minor2 M r₁ r₂ c₁ c₂ = M r₁ c₁ * M r₂ c₂ - M r₁ c₂ * M r₂ c₁ := rfl

theorem minor2_mul_dvd_of_left {p : ℤ} {X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ}
    (hX : ∀ r₁ r₂ c₁ c₂, p ∣ minor2 X r₁ r₂ c₁ c₂) (r₁ r₂ c₁ c₂ : Fin 2 ⊕ Fin 2) :
    p ∣ minor2 (X * Y) r₁ r₂ c₁ c₂ := by
  have hcb : minor2 (X * Y) r₁ r₂ c₁ c₂ =
      ∑ k₁, ∑ k₂, minor2 X r₁ r₂ k₁ k₂ * (Y k₁ c₁ * Y k₂ c₂) := by
    simp only [minor2, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
  rw [hcb]
  exact Finset.dvd_sum fun k₁ _ ↦ Finset.dvd_sum fun k₂ _ ↦ dvd_mul_of_dvd_left (hX r₁ r₂ k₁ k₂) _

theorem minor2_mul_dvd_of_right {p : ℤ} {X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ}
    (hY : ∀ r₁ r₂ c₁ c₂, p ∣ minor2 Y r₁ r₂ c₁ c₂) (r₁ r₂ c₁ c₂ : Fin 2 ⊕ Fin 2) :
    p ∣ minor2 (X * Y) r₁ r₂ c₁ c₂ := by
  have hcb : minor2 (X * Y) r₁ r₂ c₁ c₂ =
      ∑ k₁, ∑ k₂, (X r₁ k₁ * X r₂ k₂) * minor2 Y k₁ k₂ c₁ c₂ := by
    simp only [minor2, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1 <;> (
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by ring)
  rw [hcb]
  exact Finset.dvd_sum fun k₁ _ ↦ Finset.dvd_sum fun k₂ _ ↦ dvd_mul_of_dvd_right (hY k₁ k₂ c₁ c₂) _

private lemma snf_2x2_diag_div (D : Matrix (Fin 2) (Fin 2) ℤ) (hdet : D.det ≠ 0) :
    ∃ U U' V V' : Matrix (Fin 2) (Fin 2) ℤ, ∃ d e : ℕ,
      U * U' = 1 ∧ V * V' = 1 ∧ 0 < d ∧ 0 < e ∧ d ∣ e ∧
      U * D * V = Matrix.diagonal ![(d : ℤ), (e : ℤ)] := by
  have hrec : ∀ m : ℕ, ∀ M : Matrix (Fin 2) (Fin 2) ℤ, M.det ≠ 0 →
      (∃ i j : Fin 2, 0 < (M i j).natAbs ∧ (M i j).natAbs ≤ m) →
      ∃ U U' V V' : Matrix (Fin 2) (Fin 2) ℤ, ∃ d e : ℕ,
        U * U' = 1 ∧ V * V' = 1 ∧ 0 < d ∧ 0 < e ∧ d ∣ e ∧
        U * M * V = Matrix.diagonal ![(d : ℤ), (e : ℤ)] := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro M hMdet ⟨i₀, j₀, hpos, hle⟩
      let Srow : Matrix (Fin 2) (Fin 2) ℤ := if i₀ = 0 then 1 else !![0, 1; 1, 0]
      let Scol : Matrix (Fin 2) (Fin 2) ℤ := if j₀ = 0 then 1 else !![0, 1; 1, 0]
      have hSr : Srow * Srow = 1 := by
        fin_cases i₀ <;> (ext r s; fin_cases r <;> fin_cases s <;>
          simp [Srow, Matrix.mul_apply, Fin.sum_univ_two])
      have hSc : Scol * Scol = 1 := by
        fin_cases j₀ <;> (ext r s; fin_cases r <;> fin_cases s <;>
          simp [Scol, Matrix.mul_apply, Fin.sum_univ_two])
      let M₁ := Srow * M * Scol
      have hM100 : M₁ 0 0 = M i₀ j₀ := by
        have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by
          rcases k with ⟨_ | _ | _, hk⟩
          · left; rfl
          · right; rfl
          · omega
        rcases hfin i₀ with rfl | rfl <;> rcases hfin j₀ with rfl | rfl <;>
          simp [M₁, Srow, Scol, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      let Sgn : Matrix (Fin 2) (Fin 2) ℤ := if 0 ≤ M₁ 0 0 then 1 else !![-1, 0; 0, 1]
      have hSgn : Sgn * Sgn = 1 := by
        by_cases h0 : 0 ≤ M₁ 0 0 <;>
          (ext r s; fin_cases r <;> fin_cases s <;>
            simp [Sgn, h0, Matrix.mul_apply, Fin.sum_univ_two])
      let M₂ := Sgn * M₁
      have hM2_eq : M₂ = (Sgn * Srow) * M * Scol := by simp [M₂, M₁, Matrix.mul_assoc]
      have hM200_pos : 0 < M₂ 0 0 := by
        have hne : M₁ 0 0 ≠ 0 := by rw [hM100]; exact Int.natAbs_ne_zero.mp hpos.ne'
        by_cases h0 : 0 ≤ M₁ 0 0
        · have : M₂ 0 0 = M₁ 0 0 := by simp [M₂, Sgn, h0]
          omega
        · have : M₂ 0 0 = -M₁ 0 0 := by
            simp [M₂, Sgn, h0, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          omega
      have hM200_abs : (M₂ 0 0).natAbs = (M i₀ j₀).natAbs := by
        by_cases h0 : 0 ≤ M₁ 0 0
        · have : M₂ 0 0 = M₁ 0 0 := by simp [M₂, Sgn, h0]
          rw [this, hM100]
        · have : M₂ 0 0 = -M₁ 0 0 := by
            simp [M₂, Sgn, h0, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          rw [this, Int.natAbs_neg, hM100]
      have hM2det : M₂.det ≠ 0 := by
        have h1 : (Sgn * Srow).det ≠ 0 := fun h ↦ by
          have := congrArg Matrix.det (show (Sgn * Srow) * (Srow * Sgn) = 1 by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc Srow, hSr, Matrix.one_mul, hSgn])
          rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at this
          exact zero_ne_one this
        have h2 : Scol.det ≠ 0 := fun h ↦ by
          have := congrArg Matrix.det hSc
          rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at this
          exact zero_ne_one this
        rw [hM2_eq, Matrix.det_mul, Matrix.det_mul]
        exact mul_ne_zero (mul_ne_zero h1 hMdet) h2
      have hdesc : ∀ (U₀ U₀' V₀ V₀' : Matrix (Fin 2) (Fin 2) ℤ),
          U₀ * U₀' = 1 → V₀ * V₀' = 1 →
          (∃ i j, 0 < ((U₀ * M₂ * V₀) i j).natAbs ∧ ((U₀ * M₂ * V₀) i j).natAbs < m) →
          ∃ U U' V V' : Matrix (Fin 2) (Fin 2) ℤ, ∃ d e : ℕ,
            U * U' = 1 ∧ V * V' = 1 ∧ 0 < d ∧ 0 < e ∧ d ∣ e ∧
            U * M * V = Matrix.diagonal ![(d : ℤ), (e : ℤ)] := by
        rintro U₀ U₀' V₀ V₀' hU₀ hV₀ ⟨i, j, hpij, hlt⟩
        have hUdet : U₀.det ≠ 0 := fun h ↦ by
          have := congrArg Matrix.det hU₀
          rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at this; exact zero_ne_one this
        have hVdet : V₀.det ≠ 0 := fun h ↦ by
          have := congrArg Matrix.det hV₀
          rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at this; exact zero_ne_one this
        have hdet' : (U₀ * M₂ * V₀).det ≠ 0 := by
          rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hUdet hM2det) hVdet
        obtain ⟨U₁, U₁', V₁, V₁', d, e, hU₁, hV₁, hd, he, hde, hdiag⟩ :=
          ih ((U₀ * M₂ * V₀) i j).natAbs hlt (U₀ * M₂ * V₀) hdet' ⟨i, j, hpij, le_refl _⟩
        refine ⟨U₁ * U₀ * (Sgn * Srow), (Srow * Sgn) * U₀' * U₁', Scol * V₀ * V₁, V₁' * V₀' * Scol,
          d, e, ?_, ?_, hd, he, hde, ?_⟩
        · calc
            U₁ * U₀ * (Sgn * Srow) * ((Srow * Sgn) * U₀' * U₁')
                = U₁ * (U₀ * ((Sgn * (Srow * Srow)) * Sgn) * U₀') * U₁' := by
                  simp only [Matrix.mul_assoc]
            _ = U₁ * (U₀ * U₀') * U₁' := by rw [hSr, Matrix.mul_one, hSgn, Matrix.mul_one]
            _ = 1 := by rw [hU₀, Matrix.mul_one, hU₁]
        · calc
            Scol * V₀ * V₁ * (V₁' * V₀' * Scol)
                = Scol * (V₀ * (V₁ * V₁') * V₀') * Scol := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hV₁, Matrix.mul_one, hV₀, Matrix.mul_one, hSc]
        · rw [← hdiag, hM2_eq]; simp only [Matrix.mul_assoc]
      let d₀ : ℤ := M₂ 0 0
      by_cases hd01 : d₀ ∣ M₂ 0 1
      · by_cases hd10 : d₀ ∣ M₂ 1 0
        · obtain ⟨q01, hq01⟩ := hd01
          obtain ⟨q10, hq10⟩ := hd10
          let E_L : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -q10, 1]
          let E_L' : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; q10, 1]
          let E_R : Matrix (Fin 2) (Fin 2) ℤ := !![1, -q01; 0, 1]
          let E_R' : Matrix (Fin 2) (Fin 2) ℤ := !![1, q01; 0, 1]
          have hEL : E_L * E_L' = 1 := by
            ext r s; fin_cases r <;> fin_cases s <;>
              simp [E_L, E_L', Matrix.mul_apply, Fin.sum_univ_two]
          have hER : E_R * E_R' = 1 := by
            ext r s; fin_cases r <;> fin_cases s <;>
              simp [E_R, E_R', Matrix.mul_apply, Fin.sum_univ_two]
          let M₃ := E_L * M₂ * E_R
          have hM3_00 : M₃ 0 0 = d₀ := by
            dsimp only [M₃, E_L, E_R, d₀]
            simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
          have hM3_01 : M₃ 0 1 = 0 := by
            dsimp only [M₃, E_L, E_R, d₀]
            simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hq01]; ring
          have hM3_10 : M₃ 1 0 = 0 := by
            dsimp only [M₃, E_L, E_R, d₀]
            simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hq10]; ring
          let e₀ : ℤ := M₃ 1 1
          have he₀ne : e₀ ≠ 0 := by
            have hM3det : M₃.det ≠ 0 := by
              have h1 : E_L.det ≠ 0 := fun h ↦ by
                have := congrArg Matrix.det hEL
                rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at this; exact zero_ne_one this
              have h2 : E_R.det ≠ 0 := fun h ↦ by
                have := congrArg Matrix.det hER
                rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at this; exact zero_ne_one this
              rw [show M₃ = E_L * M₂ * E_R from rfl, Matrix.det_mul, Matrix.det_mul]
              exact mul_ne_zero (mul_ne_zero h1 hM2det) h2
            rw [Matrix.det_fin_two, hM3_00, hM3_01, hM3_10] at hM3det
            intro h0; exact hM3det (by simp [e₀, h0])
          by_cases hde : d₀ ∣ e₀
          · let Sgn2 : Matrix (Fin 2) (Fin 2) ℤ := if 0 ≤ e₀ then 1 else !![1, 0; 0, -1]
            have hSgn2 : Sgn2 * Sgn2 = 1 := by
              by_cases h0 : 0 ≤ e₀ <;>
                (ext r s; fin_cases r <;> fin_cases s <;>
                  simp [Sgn2, h0, Matrix.mul_apply, Fin.sum_univ_two])
            refine ⟨Sgn2 * E_L * (Sgn * Srow), (Srow * Sgn) * E_L' * Sgn2,
              Scol * E_R, E_R' * Scol, d₀.natAbs, e₀.natAbs, ?_, ?_,
              Int.natAbs_pos.mpr hM200_pos.ne', Int.natAbs_pos.mpr he₀ne,
              Int.natAbs_dvd_natAbs.mpr hde, ?_⟩
            · calc
                Sgn2 * E_L * (Sgn * Srow) * ((Srow * Sgn) * E_L' * Sgn2)
                    = Sgn2 * (E_L * ((Sgn * (Srow * Srow)) * Sgn) * E_L') * Sgn2 := by
                      simp only [Matrix.mul_assoc]
                _ = 1 := by
                  rw [hSr, Matrix.mul_one, hSgn, Matrix.mul_one, hEL, Matrix.mul_one, hSgn2]
            · calc
                Scol * E_R * (E_R' * Scol) = Scol * (E_R * E_R') * Scol := by
                  simp only [Matrix.mul_assoc]
                _ = 1 := by rw [hER, Matrix.mul_one, hSc]
            · have hM4 : Sgn2 * E_L * (Sgn * Srow) * M * (Scol * E_R) = Sgn2 * M₃ := by
                simp only [M₃, hM2_eq, Matrix.mul_assoc]
              rw [hM4]
              ext r s
              have hd0 : |d₀| = d₀ := abs_of_nonneg hM200_pos.le
              by_cases h0 : 0 ≤ e₀
              · fin_cases r <;> fin_cases s <;>
                  simp [Sgn2, h0, Matrix.mul_apply, Fin.sum_univ_two, hM3_00, hM3_01, hM3_10, e₀,
                    hd0, abs_of_nonneg h0]
              · fin_cases r <;> fin_cases s <;>
                  simp [Sgn2, h0, Matrix.mul_apply, Fin.sum_univ_two, hM3_00, hM3_01, hM3_10, e₀,
                    hd0, abs_of_nonpos (le_of_not_ge h0)]
          · let q := e₀ / d₀
            let F_L : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1] * E_L
            let F_L' : Matrix (Fin 2) (Fin 2) ℤ := E_L' * !![1, -1; 0, 1]
            let F_R : Matrix (Fin 2) (Fin 2) ℤ := E_R * !![1, -q; 0, 1]
            let F_R' : Matrix (Fin 2) (Fin 2) ℤ := !![1, q; 0, 1] * E_R'
            have hFL : F_L * F_L' = 1 := by
              calc
                F_L * F_L' = !![1, 1; 0, 1] * (E_L * E_L') * !![1, -1; 0, 1] := by
                  simp only [F_L, F_L', Matrix.mul_assoc]
                _ = 1 := by
                  rw [hEL, Matrix.mul_one]; ext r s; fin_cases r <;> fin_cases s <;>
                    simp [Matrix.mul_apply, Fin.sum_univ_two]
            have hFR : F_R * F_R' = 1 := by
              calc
                F_R * F_R' = E_R * (!![1, -q; 0, 1] * !![1, q; 0, 1]) * E_R' := by
                  simp only [F_R, F_R', Matrix.mul_assoc]
                _ = 1 := by
                  have hq1 : !![1, -q; 0, 1] * !![1, q; 0, 1] = 1 := by
                    ext r s; fin_cases r <;> fin_cases s <;>
                      simp [Matrix.mul_apply, Fin.sum_univ_two]
                  rw [hq1, Matrix.mul_one, hER]
            refine hdesc F_L F_L' F_R F_R' hFL hFR ⟨0, 1, ?_, ?_⟩
            · have h01 : (F_L * M₂ * F_R) 0 1 = e₀ % d₀ := by
                have heq : F_L * M₂ * F_R = !![1, 1; 0, 1] * M₃ * !![1, -q; 0, 1] := by
                  simp only [F_L, F_R, M₃, Matrix.mul_assoc]
                rw [heq]
                simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, hM3_00, hM3_01, hM3_10]
                change (1 * d₀ + 1 * 0) * -q + (1 * 0 + 1 * e₀) * 1 = e₀ % d₀
                have := Int.mul_ediv_add_emod e₀ d₀; dsimp only [q] at *; linarith
              rw [h01]
              have hne : e₀ % d₀ ≠ 0 := fun h0 ↦ hde (Int.dvd_of_emod_eq_zero h0)
              exact Int.natAbs_pos.mpr hne
            · have h01 : (F_L * M₂ * F_R) 0 1 = e₀ % d₀ := by
                have heq : F_L * M₂ * F_R = !![1, 1; 0, 1] * M₃ * !![1, -q; 0, 1] := by
                  simp only [F_L, F_R, M₃, Matrix.mul_assoc]
                rw [heq]
                simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, hM3_00, hM3_01, hM3_10]
                change (1 * d₀ + 1 * 0) * -q + (1 * 0 + 1 * e₀) * 1 = e₀ % d₀
                have := Int.mul_ediv_add_emod e₀ d₀; dsimp only [q] at *; linarith
              rw [h01]
              have hlt : e₀ % d₀ < d₀ := Int.emod_lt_of_pos e₀ hM200_pos
              have hnn : 0 ≤ e₀ % d₀ := Int.emod_nonneg e₀ hM200_pos.ne'
              have hltNat : (e₀ % d₀).natAbs < d₀.natAbs := by omega
              rw [show d₀.natAbs = (M i₀ j₀).natAbs from hM200_abs] at hltNat
              omega
        · let q := M₂ 1 0 / d₀
          refine hdesc !![1, 0; -q, 1] !![1, 0; q, 1] 1 1
            (by ext r s; fin_cases r <;> fin_cases s <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two])
            (Matrix.mul_one 1) ⟨1, 0, ?_, ?_⟩
          · have h10 : (!![1, 0; -q, 1] * M₂ * (1 : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 =
                M₂ 1 0 % d₀ := by
              rw [Matrix.mul_one]
              simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              have := Int.mul_ediv_add_emod (M₂ 1 0) d₀; dsimp only [q, d₀] at *; linarith
            rw [h10]
            exact Int.natAbs_pos.mpr fun h0 ↦ hd10 (Int.dvd_of_emod_eq_zero h0)
          · have h10 : (!![1, 0; -q, 1] * M₂ * (1 : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 =
                M₂ 1 0 % d₀ := by
              rw [Matrix.mul_one]
              simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              have := Int.mul_ediv_add_emod (M₂ 1 0) d₀; dsimp only [q, d₀] at *; linarith
            rw [h10]
            have hlt : M₂ 1 0 % d₀ < d₀ := Int.emod_lt_of_pos _ hM200_pos
            have hnn : 0 ≤ M₂ 1 0 % d₀ := Int.emod_nonneg _ hM200_pos.ne'
            have hltNat : (M₂ 1 0 % d₀).natAbs < d₀.natAbs := by omega
            rw [show d₀.natAbs = (M i₀ j₀).natAbs from hM200_abs] at hltNat
            omega
      · let q := M₂ 0 1 / d₀
        refine hdesc 1 1 !![1, -q; 0, 1] !![1, q; 0, 1]
          (Matrix.mul_one 1)
          (by ext r s; fin_cases r <;> fin_cases s <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two]) ⟨0, 1, ?_, ?_⟩
        · have h01 : ((1 : Matrix (Fin 2) (Fin 2) ℤ) * M₂ * !![1, -q; 0, 1]) 0 1 =
              M₂ 0 1 % d₀ := by
            rw [Matrix.one_mul]
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            have := Int.mul_ediv_add_emod (M₂ 0 1) d₀; dsimp only [q, d₀] at *; linarith
          rw [h01]
          exact Int.natAbs_pos.mpr fun h0 ↦ hd01 (Int.dvd_of_emod_eq_zero h0)
        · have h01 : ((1 : Matrix (Fin 2) (Fin 2) ℤ) * M₂ * !![1, -q; 0, 1]) 0 1 =
              M₂ 0 1 % d₀ := by
            rw [Matrix.one_mul]
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            have := Int.mul_ediv_add_emod (M₂ 0 1) d₀; dsimp only [q, d₀] at *; linarith
          rw [h01]
          have hlt : M₂ 0 1 % d₀ < d₀ := Int.emod_lt_of_pos _ hM200_pos
          have hnn : 0 ≤ M₂ 0 1 % d₀ := Int.emod_nonneg _ hM200_pos.ne'
          have hltNat : (M₂ 0 1 % d₀).natAbs < d₀.natAbs := by omega
          rw [show d₀.natAbs = (M i₀ j₀).natAbs from hM200_abs] at hltNat
          omega
  have hne : ∃ i j : Fin 2, D i j ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : D = 0 := by ext i j; exact hall i j
    rw [h0, Matrix.det_zero] at hdet; exact hdet rfl
  obtain ⟨i, j, hij⟩ := hne
  exact hrec (D i j).natAbs D hdet ⟨i, j, Int.natAbs_pos.mpr hij, le_refl _⟩

/-- Elementary $\mathrm{GL}_2(\mathbb{Z})$ Smith normal form for integral $2 \times 2$ matrices
whose determinant divides a prime power $p^k$. -/
theorem snf_2x2_pow_prime {p k : ℕ} (hp : Nat.Prime p) (D : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : D.det.natAbs ∣ p ^ k) :
    ∃ U U' V V' : Matrix (Fin 2) (Fin 2) ℤ, ∃ a b : ℕ,
      U * U' = 1 ∧ V * V' = 1 ∧ a ≤ b ∧ a + b ≤ k ∧
      U * D * V = Matrix.diagonal ![(p : ℤ) ^ a, (p : ℤ) ^ b] := by
  have hdet0 : D.det ≠ 0 := by
    intro h0; rw [h0, Int.natAbs_zero, zero_dvd_iff] at hdet
    exact (pow_pos hp.pos k).ne' hdet
  obtain ⟨U, U', V, V', d, e, hU, hV, _, _, hde, hdiag⟩ := snf_2x2_diag_div D hdet0
  have hUabs : U.det.natAbs = 1 := by
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M.det.natAbs) hU
    rw [Matrix.det_mul, Int.natAbs_mul, Matrix.det_one, Int.natAbs_one] at h1
    exact Nat.eq_one_of_mul_eq_one_right h1
  have hVabs : V.det.natAbs = 1 := by
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M.det.natAbs) hV
    rw [Matrix.det_mul, Int.natAbs_mul, Matrix.det_one, Int.natAbs_one] at h1
    exact Nat.eq_one_of_mul_eq_one_right h1
  have hmul : d * e = D.det.natAbs := by
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M.det.natAbs) hdiag
    rw [Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul, hUabs, hVabs,
      one_mul, mul_one, Matrix.det_diagonal, Fin.prod_univ_two] at h1
    simpa [Int.natAbs_mul] using h1.symm
  have hdvd : d * e ∣ p ^ k := by rwa [hmul]
  obtain ⟨a, ha_le, ha⟩ := (Nat.dvd_prime_pow hp).mp (dvd_trans (dvd_mul_right d e) hdvd)
  obtain ⟨b, hb_le, hb⟩ := (Nat.dvd_prime_pow hp).mp (dvd_trans (dvd_mul_left e d) hdvd)
  have hab : a ≤ b := by
    rw [ha, hb] at hde
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hde
  have hsum : a + b ≤ k := by
    rw [ha, hb, ← pow_add] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  refine ⟨U, U', V, V', a, b, hU, hV, hab, hsum, ?_⟩
  rw [hdiag, ha, hb]
  ext r s; fin_cases r <;> fin_cases s <;> simp

private lemma gamma0_doubleCoset_equiv_diag_swap0 {N p : ℕ} (hp : Nat.Prime p) (hN : ¬ p ∣ N)
    (d₁ d₂ e₁ e₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hde : d₁ * e₁ = d₂ * e₂) (q₁ : ℕ) (hq₁ : e₁ = d₁ * q₁) (hq₁p : q₁ ∣ p ^ 3) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ hde *
        sp4IntToGSp4Pos ℚ γ₂.1 =
      heckeDiag e₁ d₂ d₁ e₂ he₁ hd₂ hd₁ he₂ (by linarith) := by
  have hcop : Nat.Coprime q₁ N :=
    Nat.Coprime.coprime_dvd_left hq₁p ((hp.coprime_iff_not_dvd.mpr hN).pow_left 3)
  let x : ℤ := Nat.gcdA q₁ N
  let y : ℤ := -Nat.gcdB q₁ N
  have hb : (q₁ : ℤ) * x - (N : ℤ) * y = 1 := by
    have h := Nat.gcd_eq_gcd_ab q₁ N
    rw [hcop.gcd_eq_one, Nat.cast_one] at h; dsimp only [x, y]; linarith
  have hbQ : (q₁ : ℚ) * (x : ℚ) - (N : ℚ) * (y : ℚ) = 1 := by exact_mod_cast hb
  have he₁Q : (e₁ : ℚ) = (d₁ : ℚ) * (q₁ : ℚ) := by exact_mod_cast hq₁
  refine ⟨gamma0Embed0 N (q₁ : ℤ) y 1 x (by linarith),
    gamma0Embed0 N ((q₁ : ℤ) * x) (-y) (-1) 1 (by linarith), ?_⟩
  apply Subtype.ext
  change (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) * Matrix.fromBlocks _ 0 0 _ *
      (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) = Matrix.fromBlocks _ 0 0 _
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  congr 1
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, he₁Q]
    linear_combination (d₁ : ℚ) * (q₁ : ℚ) * hbQ
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, he₁Q]; ring
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, he₁Q]; ring
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, he₁Q]
    linear_combination (d₁ : ℚ) * hbQ

private lemma gamma0_doubleCoset_equiv_swap_diag (N : ℕ) (d₁ d₂ e₁ e₂ : ℕ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hde : d₁ * e₁ = d₂ * e₂) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ hde *
        sp4IntToGSp4Pos ℚ γ₂.1 =
      heckeDiag d₂ d₁ e₂ e₁ hd₂ hd₁ he₂ he₁ hde.symm := by
  have hsiSwap : ((sp4IntToGSp4Pos ℚ (gamma0Swap N).1)⁻¹).1 =
      sympInvMat (sp4IntToGSp4Pos ℚ (gamma0Swap N).1).1 := by
    rw [gsp4Pos_inv_val, gspSimilitude_sp4Int_rat, inv_one, one_smul]
  refine ⟨gamma0Swap N, (gamma0Swap N)⁻¹, ?_⟩
  apply Subtype.ext
  rw [Subgroup.coe_inv, map_inv, gsp4Pos_mul_val, gsp4Pos_mul_val, hsiSwap]
  change ((gamma0Swap N).1.1.map (Int.castRingHom ℚ) * Matrix.fromBlocks _ 0 0 _) *
      sympInvMat ((gamma0Swap N).1.1.map (Int.castRingHom ℚ)) = Matrix.fromBlocks _ 0 0 _
  simp only [gamma0Swap_val, Matrix.fromBlocks_map,
    sympInvMat_fromBlocks, Matrix.fromBlocks_multiply]
  congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two])

theorem doubleCoset_trans {N : ℕ} {x y z : GSp4Pos ℚ}
    (hxy : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * x * sp4IntToGSp4Pos ℚ γ₂.1 = y)
    (hyz : ∃ δ₁ δ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ δ₁.1 * y * sp4IntToGSp4Pos ℚ δ₂.1 = z) :
    ∃ η₁ η₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ η₁.1 * x * sp4IntToGSp4Pos ℚ η₂.1 = z := by
  obtain ⟨γ₁, γ₂, h1⟩ := hxy
  obtain ⟨δ₁, δ₂, h2⟩ := hyz
  refine ⟨δ₁ * γ₁, γ₂ * δ₂, ?_⟩
  simp only [Subgroup.coe_mul, map_mul]
  rw [← h2, ← h1]; group

theorem doubleCoset_symm {N : ℕ} {x y : GSp4Pos ℚ}
    (hxy : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * x * sp4IntToGSp4Pos ℚ γ₂.1 = y) :
    ∃ δ₁ δ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ δ₁.1 * y * sp4IntToGSp4Pos ℚ δ₂.1 = x := by
  obtain ⟨γ₁, γ₂, h1⟩ := hxy
  refine ⟨γ₁⁻¹, γ₂⁻¹, ?_⟩
  simp only [Subgroup.coe_inv, map_inv]
  rw [← h1]; group

private lemma red_p2_c_p_to_1_p3 (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) (c : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) (d₂ e₂ : ℕ) (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hde : p ^ 3 = d₂ * e₂) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 *
        upperTriGSp4 !![(p : ℚ) ^ 2, 0; 0, (d₂ : ℚ)] !![(c : ℚ), 0; 0, 0]
          !![(p : ℚ), 0; 0, (e₂ : ℚ)] ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp.pos) 3)
          (by
            have hdeQ : (d₂ : ℚ) * (e₂ : ℚ) = (p : ℚ) ^ 3 := by exact_mod_cast hde.symm
            ext r s; fin_cases r <;> fin_cases s <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, hdeQ]; ring)
          (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, mul_comm]) *
        sp4IntToGSp4Pos ℚ γ₂.1 =
      heckeDiag 1 d₂ (p ^ 3) e₂ one_pos hd₂ (pow_pos hp.pos 3) he₂ (by omega) := by
  have hcopN : Nat.Coprime (p ^ 2) N := (hp.coprime_iff_not_dvd.mpr hN).pow_left 2
  have hcopc : Nat.Coprime (p ^ 2) c.natAbs :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ hc (Int.natCast_dvd.mpr hd)).pow_left 2
  have hcopNc : Nat.Coprime (p ^ 2) (N * c.natAbs) := hcopN.mul_right hcopc
  let x : ℤ := Nat.gcdA (p ^ 2) (N * c.natAbs)
  let y₀ : ℤ := -Nat.gcdB (p ^ 2) (N * c.natAbs)
  let y : ℤ := if 0 ≤ c then y₀ else -y₀
  have hb : ((p : ℤ) ^ 2) * x - (N : ℤ) * c * y = 1 := by
    have h := Nat.gcd_eq_gcd_ab (p ^ 2) (N * c.natAbs)
    rw [hcopNc.gcd_eq_one, Nat.cast_one] at h
    have hcy : c * y = (c.natAbs : ℤ) * y₀ := by
      by_cases h0 : 0 ≤ c
      · simp only [y, h0, ↓reduceIte, Int.natAbs_of_nonneg h0]
      · simp only [y, h0, ↓reduceIte, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]; ring
    push_cast at h hcy
    dsimp only [x, y₀] at *
    linear_combination -h + (N : ℤ) * hcy.symm
  have hbQ : (p : ℚ) ^ 2 * (x : ℚ) - (N : ℚ) * (c : ℚ) * (y : ℚ) = 1 := by exact_mod_cast hb
  refine ⟨gamma0Embed0 N 1 0 ((p : ℤ) * y) 1 (by ring),
    gamma0Embed0 N x (-c) (-y) ((p : ℤ) ^ 2) (by linarith), ?_⟩
  apply Subtype.ext
  change (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) * Matrix.fromBlocks _ _ 0 _ *
      (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) = Matrix.fromBlocks _ 0 0 _
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  congr 1
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hbQ
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (N : ℚ) * (p : ℚ) * (y : ℚ) * hbQ
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma red_p_c_p2_to_p3_1 (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) (c : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) (d₂ e₂ : ℕ) (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hde : p ^ 3 = d₂ * e₂) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 *
        upperTriGSp4 !![(p : ℚ), 0; 0, (d₂ : ℚ)] !![(c : ℚ), 0; 0, 0]
          !![(p : ℚ) ^ 2, 0; 0, (e₂ : ℚ)] ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp.pos) 3)
          (by
            have hdeQ : (d₂ : ℚ) * (e₂ : ℚ) = (p : ℚ) ^ 3 := by exact_mod_cast hde.symm
            ext r s; fin_cases r <;> fin_cases s <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, hdeQ]; ring)
          (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, mul_comm]) *
        sp4IntToGSp4Pos ℚ γ₂.1 =
      heckeDiag (p ^ 3) d₂ 1 e₂ (pow_pos hp.pos 3) hd₂ one_pos he₂ (by omega) := by
  have hcopN : Nat.Coprime (p ^ 2) N := (hp.coprime_iff_not_dvd.mpr hN).pow_left 2
  have hcopc : Nat.Coprime (p ^ 2) c.natAbs :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ hc (Int.natCast_dvd.mpr hd)).pow_left 2
  have hcopNc : Nat.Coprime (p ^ 2) (N * c.natAbs) := hcopN.mul_right hcopc
  let x : ℤ := Nat.gcdA (p ^ 2) (N * c.natAbs)
  let y₀ : ℤ := -Nat.gcdB (p ^ 2) (N * c.natAbs)
  let y : ℤ := if 0 ≤ c then y₀ else -y₀
  have hb : ((p : ℤ) ^ 2) * x - (N : ℤ) * c * y = 1 := by
    have h := Nat.gcd_eq_gcd_ab (p ^ 2) (N * c.natAbs)
    rw [hcopNc.gcd_eq_one, Nat.cast_one] at h
    have hcy : c * y = (c.natAbs : ℤ) * y₀ := by
      by_cases h0 : 0 ≤ c
      · simp only [y, h0, ↓reduceIte, Int.natAbs_of_nonneg h0]
      · simp only [y, h0, ↓reduceIte, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]; ring
    push_cast at h hcy
    dsimp only [x, y₀] at *
    linear_combination -h + (N : ℤ) * hcy.symm
  have hbQ : (p : ℚ) ^ 2 * (x : ℚ) - (N : ℚ) * (c : ℚ) * (y : ℚ) = 1 := by exact_mod_cast hb
  refine ⟨gamma0Embed0 N ((p : ℤ) ^ 2) (-c) (-y) x (by linarith),
    gamma0Embed0 N 1 0 ((p : ℤ) * y) 1 (by ring), ?_⟩
  apply Subtype.ext
  change (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) * Matrix.fromBlocks _ _ 0 _ *
      (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) = Matrix.fromBlocks _ 0 0 _
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  congr 1
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (N : ℚ) * (p : ℚ) * (y : ℚ) * hbQ
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hbQ

private lemma intMap_one_mat2 : (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) = 1 := by
  ext r s; fin_cases r <;> fin_cases s <;> simp

private lemma intMap_zero_mat2 : (0 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) = 0 := by
  ext r s; fin_cases r <;> fin_cases s <;> simp

private lemma similitude_p3_killB (N p a b : ℕ) (hp0 : 0 < p) (_hab : a ≤ b) (_hb3 : b ≤ 3)
    (B SL SR : Matrix (Fin 2) (Fin 2) ℤ) (hSL : SLᵀ = SL) (hSR : SRᵀ = SR)
    (hzero : B + SL * Matrix.diagonal ![(p : ℤ) ^ a, (p : ℤ) ^ b] +
      Matrix.diagonal ![(p : ℤ) ^ (3 - a), (p : ℤ) ^ (3 - b)] * SR = 0)
    (d₁ d₂ e₁ e₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hde : d₁ * e₁ = d₂ * e₂)
    (h1 : d₁ = p ^ (3 - a)) (h2 : d₂ = p ^ (3 - b)) (h3 : e₁ = p ^ a) (h4 : e₂ = p ^ b)
    (hADQ : (Matrix.diagonal ![(p : ℚ) ^ (3 - a), (p : ℚ) ^ (3 - b)])ᵀ *
      Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b] = ((p : ℚ) ^ 3) • 1)
    (hBDQ : (B.map (Int.castRingHom ℚ))ᵀ * Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b] =
      (Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b])ᵀ * B.map (Int.castRingHom ℚ)) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ hde *
        sp4IntToGSp4Pos ℚ γ₂.1 =
      upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - a), (p : ℚ) ^ (3 - b)])
        (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b])
        ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp0) 3) hADQ hBDQ := by
  refine ⟨gamma0Upper N (-SL) (by rw [Matrix.transpose_neg, hSL]),
    gamma0Upper N (-SR) (by rw [Matrix.transpose_neg, hSR]), ?_⟩
  apply Subtype.ext
  change (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) * Matrix.fromBlocks _ 0 0 _ *
      (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) = Matrix.fromBlocks _ _ 0 _
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  have hmap1 := intMap_one_mat2
  have hmap0 := intMap_zero_mat2
  have hmapNeg : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      (-M).map (Int.castRingHom ℚ) = -(M.map (Int.castRingHom ℚ)) := fun M ↦ by
    ext r s; simp
  have hmapAdd : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      (X + Y).map (Int.castRingHom ℚ) =
        X.map (Int.castRingHom ℚ) + Y.map (Int.castRingHom ℚ) := fun _ _ ↦ by ext r s; simp
  have hmapMul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      (X * Y).map (Int.castRingHom ℚ) =
        X.map (Int.castRingHom ℚ) * Y.map (Int.castRingHom ℚ) := fun _ _ ↦ by
    ext r s; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hA : (Matrix.diagonal ![(p : ℤ) ^ (3 - a), (p : ℤ) ^ (3 - b)]).map (Int.castRingHom ℚ) =
      Matrix.diagonal ![(p : ℚ) ^ (3 - a), (p : ℚ) ^ (3 - b)] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp
  have hD : (Matrix.diagonal ![(p : ℤ) ^ a, (p : ℤ) ^ b]).map (Int.castRingHom ℚ) =
      Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp
  have hzeroQ : B.map (Int.castRingHom ℚ) +
      SL.map (Int.castRingHom ℚ) * Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b] +
      Matrix.diagonal ![(p : ℚ) ^ (3 - a), (p : ℚ) ^ (3 - b)] * SR.map (Int.castRingHom ℚ) =
      0 := by
    have h := congrArg (fun M : Matrix _ _ ℤ ↦ M.map (Int.castRingHom ℚ)) hzero
    simpa only [hmapAdd, hmapMul, hmap0, hA, hD] using h
  have hpowA : Matrix.diagonal ![(d₁ : ℚ), (d₂ : ℚ)] =
      Matrix.diagonal ![(p : ℚ) ^ (3 - a), (p : ℚ) ^ (3 - b)] := by
    subst h1; subst h2; ext r s; fin_cases r <;> fin_cases s <;> simp
  have hpowD : Matrix.diagonal ![(e₁ : ℚ), (e₂ : ℚ)] =
      Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b] := by
    subst h3; subst h4; ext r s; fin_cases r <;> fin_cases s <;> simp
  congr 1
  · simp [hpowA]
  · simp only [hmap1, hmapNeg, hpowA, hpowD, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    rw [← neg_add, eq_comm, eq_neg_iff_add_eq_zero,
      add_comm (Matrix.diagonal ![(p : ℚ) ^ (3 - a), (p : ℚ) ^ (3 - b)] * _), ← add_assoc]
    exact hzeroQ
  · simp
  · simp [hpowD]

private lemma rank1_symm_congr_mod_p (p : ℕ) [Fact p.Prime] (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hB01 : B 0 1 = B 1 0) (hdetB : (p : ℤ) ∣ B 0 0 * B 1 1 - B 0 1 * B 1 0)
    (hBall : ¬ ((p : ℤ) ∣ B 0 0 ∧ (p : ℤ) ∣ B 1 0 ∧ (p : ℤ) ∣ B 1 1)) :
    ∃ (V V' : Matrix (Fin 2) (Fin 2) ℤ) (c k01 k11 : ℤ),
      V * V' = 1 ∧ V' * V = 1 ∧ ¬ (p : ℤ) ∣ c ∧
      Vᵀ * B * V = !![c, (p : ℤ) * k01; (p : ℤ) * k01, (p : ℤ) * k11] := by
  have hdet' : (p : ℤ) ∣ B 0 0 * B 1 1 - B 1 0 * B 1 0 := by rwa [hB01] at hdetB
  by_cases h00 : ¬ (p : ℤ) ∣ B 0 0
  · have hb00 : (B 0 0 : ZMod p) ≠ 0 := fun h ↦
      h00 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
    let tv : ZMod p := -(B 1 0 : ZMod p) * (B 0 0 : ZMod p)⁻¹
    let t : ℤ := (tv.val : ℤ)
    have ht01 : (p : ℤ) ∣ B 0 0 * t + B 1 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [t, ZMod.natCast_zmod_val]; dsimp only [tv]; field_simp [hb00]; ring
    have ht11 : (p : ℤ) ∣ B 0 0 * t ^ 2 + 2 * B 1 0 * t + B 1 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hdetZ : (B 0 0 : ZMod p) * (B 1 1 : ZMod p) -
          (B 1 0 : ZMod p) * (B 1 0 : ZMod p) = 0 := by
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdet'
      push_cast [t, ZMod.natCast_zmod_val]
      dsimp only [tv]; field_simp [hb00]; linear_combination hdetZ
    obtain ⟨k01, hk01⟩ := ht01
    obtain ⟨k11, hk11⟩ := ht11
    refine ⟨!![1, t; 0, 1], !![1, -t; 0, 1], B 0 0, k01, k11,
      by ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two], h00, ?_⟩
    ext r s; fin_cases r <;> fin_cases s
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, hB01]; linear_combination hk01
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, hB01]; linear_combination hk01
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.mk_one,
        Fin.isValue, hB01]; linear_combination hk11
  · push Not at h00
    have h10 : (p : ℤ) ∣ B 1 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h00Z : (B 0 0 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h00
      have hdetZ : (B 0 0 : ZMod p) * (B 1 1 : ZMod p) -
          (B 1 0 : ZMod p) * (B 1 0 : ZMod p) = 0 := by
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdet'
      rw [h00Z, zero_mul, zero_sub, neg_eq_zero] at hdetZ
      exact mul_self_eq_zero.mp hdetZ
    have h11 : ¬ (p : ℤ) ∣ B 1 1 := fun h11 ↦ hBall ⟨h00, h10, h11⟩
    obtain ⟨k00, hk00⟩ := h00
    obtain ⟨k10, hk10⟩ := h10
    refine ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], B 1 1, k10, k00,
      by ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two], h11, ?_⟩
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hB01, hk00, hk10]

private def InH1OrH2 (N p : ℕ) (hp0 : 0 < p) (P : GSp4Pos ℚ) : Prop :=
  (∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH1 p hp0 * sp4IntToGSp4Pos ℚ γ₂.1 = P) ∨
  (∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hp0 * sp4IntToGSp4Pos ℚ γ₂.1 = P)

private lemma similitude_p3_case_1_1 (N p : ℕ) [hpFact : Fact p.Prime] (hN : ¬ p ∣ N)
    (B : Matrix (Fin 2) (Fin 2) ℤ) (hB01 : B 0 1 = B 1 0)
    (hdetB : (p : ℤ) ∣ B 0 0 * B 1 1 - B 0 1 * B 1 0)
    (hH1_star : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH1 p hpFact.out.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag (p ^ 2) (p ^ 2) p p (pow_pos hpFact.out.pos 2) (pow_pos hpFact.out.pos 2)
          hpFact.out.pos hpFact.out.pos (by ring))
    (hH2_1_p2 : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hpFact.out.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag 1 (p ^ 2) (p ^ 3) p one_pos (pow_pos hpFact.out.pos 2)
          (pow_pos hpFact.out.pos 3) hpFact.out.pos (by ring))
    (hADQ : (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 1)])ᵀ *
      Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 1] = ((p : ℚ) ^ 3) • 1)
    (hBDQ : (B.map (Int.castRingHom ℚ))ᵀ * Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 1] =
      (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 1])ᵀ * B.map (Int.castRingHom ℚ)) :
    InH1OrH2 N p hpFact.out.pos
      (upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 1)])
        (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 1])
        ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hpFact.out.pos) 3) hADQ hBDQ) := by
  have hp : Nat.Prime p := hpFact.out
  have hp0 : 0 < p := hp.pos
  by_cases hBall : (p : ℤ) ∣ B 0 0 ∧ (p : ℤ) ∣ B 1 0 ∧ (p : ℤ) ∣ B 1 1
  · obtain ⟨⟨k00, hk00⟩, ⟨k10, hk10⟩, ⟨k11, hk11⟩⟩ := hBall
    left
    refine doubleCoset_trans hH1_star (similitude_p3_killB N p 1 1 hp0 (by omega) (by omega) B
      !![-k00, -k10; -k10, -k11] 0 (by ext r s; fin_cases r <;> fin_cases s <;> rfl) (by simp)
      ?_ (p ^ 2) (p ^ 2) p p (pow_pos hp0 2) (pow_pos hp0 2) hp0 hp0 (by ring)
      (by ring) (by ring) (by ring) (by ring) hADQ hBDQ)
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hB01, hk00, hk10, hk11] <;> ring
  · obtain ⟨V, V', c, k01, k11, hVV', hV'V, hc, hVBV⟩ :=
      rank1_symm_congr_mod_p p B hB01 hdetB hBall
    let lL := gamma0Levi N Vᵀ V' (by rw [Matrix.transpose_transpose, hVV'])
    let lR := gamma0Levi N V'ᵀ V (by rw [Matrix.transpose_transpose, hV'V])
    let uL := gamma0Upper N !![0, -k01; -k01, -k11]
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
    have hstep : ∃ γ₁ γ₂ : Gamma0Siegel N,
        sp4IntToGSp4Pos ℚ γ₁.1 *
          upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 1)])
            (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 1])
            ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp0) 3) hADQ hBDQ *
          sp4IntToGSp4Pos ℚ γ₂.1 =
        upperTriGSp4 !![(p : ℚ) ^ 2, 0; 0, ((p ^ 2 : ℕ) : ℚ)] !![(c : ℚ), 0; 0, 0]
          !![(p : ℚ), 0; 0, (p : ℚ)] ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp0) 3)
          (by ext r s; fin_cases r <;> fin_cases s <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
          (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, mul_comm]) := by
      refine ⟨uL * lL, lR, ?_⟩
      apply Subtype.ext
      simp only [Subgroup.coe_mul, map_mul, gsp4Pos_mul_val]
      change ((uL.1.1.map (Int.castRingHom ℚ) * lL.1.1.map (Int.castRingHom ℚ)) *
          Matrix.fromBlocks _ _ 0 _) * lR.1.1.map (Int.castRingHom ℚ) = Matrix.fromBlocks _ _ 0 _
      simp only [uL, lL, lR, gamma0Upper_val, gamma0Levi_val, Matrix.fromBlocks_map,
        Matrix.fromBlocks_multiply]
      have hmap1 := intMap_one_mat2
      have hmap0 := intMap_zero_mat2
      have hVBVQ : (Vᵀ * B * V).map (Int.castRingHom ℚ) =
          (!![c, (p : ℤ) * k01; (p : ℤ) * k01, (p : ℤ) * k11]).map (Int.castRingHom ℚ) := by
        rw [hVBV]
      have hV'VQ : V'.map (Int.castRingHom ℚ) * V.map (Int.castRingHom ℚ) = 1 := by
        rw [← Matrix.map_mul, hV'V, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
      have hVtV't : Vᵀ.map (Int.castRingHom ℚ) * V'ᵀ.map (Int.castRingHom ℚ) = 1 := by
        rw [← Matrix.map_mul, ← Matrix.transpose_mul, hV'V, Matrix.transpose_one,
          Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
      have hdiag2 : ∀ M : Matrix (Fin 2) (Fin 2) ℚ,
          Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 1)] * M = ((p : ℚ) ^ 2) • M :=
        fun M ↦ by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.diagonal_mul]
      have hdiag1 : ∀ M : Matrix (Fin 2) (Fin 2) ℚ,
          Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 1] * M = (p : ℚ) • M := fun M ↦ by
        ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.diagonal_mul]
      congr 1
      · simp only [hmap1, hmap0, Matrix.mul_zero, add_zero, zero_add,
          Matrix.one_mul, Matrix.mul_assoc, hdiag2, Matrix.mul_smul, hVtV't]
        ext r s; fin_cases r <;> fin_cases s <;> simp
      · simp only [hmap1, hmap0, Matrix.mul_zero, add_zero, zero_add,
          Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc]
        have hterm1 : Vᵀ.map (Int.castRingHom ℚ) *
            (B.map (Int.castRingHom ℚ) * V.map (Int.castRingHom ℚ)) =
            (!![c, (p : ℤ) * k01; (p : ℤ) * k01, (p : ℤ) * k11]).map (Int.castRingHom ℚ) := by
          rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, hVBVQ]
        have hterm2 : V'.map (Int.castRingHom ℚ) *
            (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 1] * V.map (Int.castRingHom ℚ)) =
            (p : ℚ) • 1 := by
          rw [hdiag1, Matrix.mul_smul, hV'VQ]
        rw [hterm1, hterm2]
        ext r s; fin_cases r <;> fin_cases s <;> simp
      · simp
      · simp only [hmap1, hmap0, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          Matrix.one_mul, Matrix.mul_assoc, hdiag1, Matrix.mul_smul, hV'VQ]
        ext r s; fin_cases r <;> fin_cases s <;> simp
    right
    exact doubleCoset_trans hH2_1_p2
      (doubleCoset_symm (doubleCoset_trans hstep
        (red_p2_c_p_to_1_p3 N p hp hN c hc (p ^ 2) p (pow_pos hp0 2) hp0 (by ring))))

private lemma similitude_p3_case_1_2_7c (N p : ℕ) [hpFact : Fact p.Prime] (hN : ¬ p ∣ N)
    (B : Matrix (Fin 2) (Fin 2) ℤ) (hB01 : B 0 1 = (p : ℤ) * B 1 0)
    (h00 : (p : ℤ) ∣ B 0 0) (h11 : ¬ (p : ℤ) ∣ B 1 1)
    (hH2_star : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hpFact.out.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag (p ^ 3) (p ^ 2) 1 p (pow_pos hpFact.out.pos 3) (pow_pos hpFact.out.pos 2)
          one_pos hpFact.out.pos (by ring))
    (hADQ : (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 2)])ᵀ *
      Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2] = ((p : ℚ) ^ 3) • 1)
    (hBDQ : (B.map (Int.castRingHom ℚ))ᵀ * Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2] =
      (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2])ᵀ * B.map (Int.castRingHom ℚ)) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hpFact.out.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 2)])
          (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2])
          ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hpFact.out.pos) 3) hADQ hBDQ := by
  have hp : Nat.Prime p := hpFact.out
  have hp0 : 0 < p := hp.pos
  have hb11 : (B 1 1 : ZMod p) ≠ 0 := fun h ↦
    h11 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  let rv : ZMod p := (B 1 0 : ZMod p) * (B 1 1 : ZMod p)⁻¹
  let r : ℤ := (rv.val : ℤ)
  have hb10' : (p : ℤ) ∣ B 1 0 - r * B 1 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [r, ZMod.natCast_zmod_val]; dsimp only [rv]; field_simp [hb11]; ring
  have hb00' : (p : ℤ) ∣ B 0 0 - (p : ℤ) * r * (2 * B 1 0 - r * B 1 1) :=
    dvd_sub h00 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨k10, hk10⟩ := hb10'
  obtain ⟨k00, hk00⟩ := hb00'
  let lL := gamma0Levi N !![1, -(p : ℤ) * r; 0, 1] !![1, 0; (p : ℤ) * r, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
  let lR := gamma0Levi N !![1, r; 0, 1] !![1, 0; -r, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
  let uL := gamma0Upper N !![-k00, -k10; -k10, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have hstep : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 *
        upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 2)])
          (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2])
          ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp0) 3) hADQ hBDQ *
        sp4IntToGSp4Pos ℚ γ₂.1 =
      upperTriGSp4 !![(p : ℚ), 0; 0, ((p ^ 2 : ℕ) : ℚ)] !![(B 1 1 : ℚ), 0; 0, 0]
        !![(p : ℚ) ^ 2, 0; 0, (p : ℚ)] ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp0) 3)
        (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm]) := by
    let wR := gamma0Levi N !![0, 1; -1, 0] !![0, 1; -1, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    refine ⟨gamma0Swap N * (uL * lL), lR * wR, ?_⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, map_mul, gsp4Pos_mul_val]
    change (((gamma0Swap N).1.1.map (Int.castRingHom ℚ) *
        (uL.1.1.map (Int.castRingHom ℚ) * lL.1.1.map (Int.castRingHom ℚ))) *
        Matrix.fromBlocks _ _ 0 _) *
        (lR.1.1.map (Int.castRingHom ℚ) * wR.1.1.map (Int.castRingHom ℚ)) =
      Matrix.fromBlocks _ _ 0 _
    simp only [uL, lL, lR, wR, gamma0Swap_val, gamma0Upper_val, gamma0Levi_val,
      Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    have hk10Q : (B 1 0 : ℚ) - (r : ℚ) * (B 1 1 : ℚ) = (p : ℚ) * (k10 : ℚ) := by
      exact_mod_cast hk10
    have hk00Q :
        (B 0 0 : ℚ) - (p : ℚ) * (r : ℚ) * (2 * (B 1 0 : ℚ) - (r : ℚ) * (B 1 1 : ℚ)) =
        (p : ℚ) * (k00 : ℚ) := by exact_mod_cast hk00
    have hB01Q : (B 0 1 : ℚ) = (p : ℚ) * (B 1 0 : ℚ) := by exact_mod_cast hB01
    congr 1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · ext i j; fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -hk10Q
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hB01Q]; linear_combination -(p : ℚ) * hk10Q
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hB01Q]; linear_combination hk00Q
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  exact doubleCoset_trans hH2_star
    (doubleCoset_symm (doubleCoset_trans hstep
      (red_p_c_p2_to_p3_1 N p hp hN (B 1 1) h11 (p ^ 2) p (pow_pos hp0 2) hp0 (by ring))))

private lemma similitude_p3_case_1_2_7d (N p : ℕ) [hpFact : Fact p.Prime] (hN : ¬ p ∣ N)
    (B : Matrix (Fin 2) (Fin 2) ℤ) (hB01 : B 0 1 = (p : ℤ) * B 1 0)
    (h00 : (p : ℤ) ∣ B 0 0) (h11 : (p : ℤ) ∣ B 1 1) (h10 : ¬ (p : ℤ) ∣ B 1 0)
    (hH2_star : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hpFact.out.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag (p ^ 3) (p ^ 2) 1 p (pow_pos hpFact.out.pos 3) (pow_pos hpFact.out.pos 2)
          one_pos hpFact.out.pos (by ring))
    (hADQ : (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 2)])ᵀ *
      Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2] = ((p : ℚ) ^ 3) • 1)
    (hBDQ : (B.map (Int.castRingHom ℚ))ᵀ * Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2] =
      (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2])ᵀ * B.map (Int.castRingHom ℚ)) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hpFact.out.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 2)])
          (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2])
          ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hpFact.out.pos) 3) hADQ hBDQ := by
  have hp : Nat.Prime p := hpFact.out
  have hp0 : 0 < p := hp.pos
  obtain ⟨k00, hk00⟩ := h00
  obtain ⟨k11, hk11⟩ := h11
  let c : ℤ := B 1 0
  have hcopN : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hN
  have hcopc : Nat.Coprime p c.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun hd ↦ h10 (Int.natCast_dvd.mpr hd)
  have hcopNc : Nat.Coprime p (N * c.natAbs) := hcopN.mul_right hcopc
  let d : ℤ := Nat.gcdA p (N * c.natAbs)
  let y₀ : ℤ := Nat.gcdB p (N * c.natAbs)
  let y₂ : ℤ := if 0 ≤ c then y₀ else -y₀
  have hbez : (p : ℤ) * d + (N : ℤ) * c * y₂ = 1 := by
    have h := Nat.gcd_eq_gcd_ab p (N * c.natAbs)
    rw [hcopNc.gcd_eq_one, Nat.cast_one] at h
    have hcy : c * y₂ = (c.natAbs : ℤ) * y₀ := by
      by_cases h0 : 0 ≤ c
      · simp only [y₂, h0, ↓reduceIte, Int.natAbs_of_nonneg h0]
      · simp only [y₂, h0, ↓reduceIte, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]; ring
    push_cast at h hcy; dsimp only [d, y₀] at *; linear_combination -h + (N : ℤ) * hcy
  have hbezQ : (p : ℚ) * (d : ℚ) + (N : ℚ) * (c : ℚ) * (y₂ : ℚ) = 1 := by
    exact_mod_cast hbez
  let uL := gamma0Upper N !![-k00, 0; 0, 0]
    (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
  let uR := gamma0Upper N !![0, 0; 0, -k11]
    (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
  let γL := gamma0FromBlocks N
    !![(p : ℤ), 0; 0, (p : ℤ)] !![0, -c; -c, 0]
    !![0, (N : ℤ) * y₂; (N : ℤ) * y₂, 0] !![d, 0; 0, d]
    (by ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
    (by ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
    (by ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination hbez)
    (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
  let γR := gamma0Lower N !![0, -(p : ℤ) * y₂; -(p : ℤ) * y₂, 0]
    (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
  have hstep : ∃ η₁ η₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ η₁.1 *
        upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 2)])
          (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2])
          ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp0) 3) hADQ hBDQ *
        sp4IntToGSp4Pos ℚ η₂.1 =
      heckeDiag (p ^ 3) (p ^ 2) 1 p (pow_pos hp0 3) (pow_pos hp0 2) one_pos hp0
        (by ring) := by
    refine ⟨γL * uL, uR * γR, ?_⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, map_mul, gsp4Pos_mul_val]
    change ((γL.1.1.map (Int.castRingHom ℚ) * uL.1.1.map (Int.castRingHom ℚ)) *
        Matrix.fromBlocks _ _ 0 _) *
        (uR.1.1.map (Int.castRingHom ℚ) * γR.1.1.map (Int.castRingHom ℚ)) =
      Matrix.fromBlocks _ 0 0 _
    simp only [γL, γR, uL, uR, gamma0Upper_val, gamma0Lower_val, gamma0FromBlocks_val,
      Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    have hB01Q : (B 0 1 : ℚ) = (p : ℚ) * (c : ℚ) := by exact_mod_cast hB01
    have hk00Q : (B 0 0 : ℚ) = (p : ℚ) * (k00 : ℚ) := by exact_mod_cast hk00
    have hk11Q : (B 1 1 : ℚ) = (p : ℚ) * (k11 : ℚ) := by exact_mod_cast hk11
    congr 1
    · ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hB01Q, hk00Q, hk11Q, c, -mul_eq_zero] <;> ring
    · ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hB01Q, hk00Q, hk11Q, c, -mul_eq_zero] <;> ring
    · ext r s; fin_cases r <;> fin_cases s
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hk11Q]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination -(N : ℚ) * (y₂ : ℚ) * (p : ℚ) * hbezQ
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hB01Q]
        linear_combination -(N : ℚ) * (y₂ : ℚ) * (p : ℚ) ^ 2 * hbezQ
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hk00Q, -mul_eq_zero]; ring
    · ext r s; fin_cases r <;> fin_cases s
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hk00Q, -mul_eq_zero]
        linear_combination hbezQ
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hB01Q, hk11Q, c, -mul_eq_zero]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hk00Q, -mul_eq_zero]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hB01Q, hk11Q, c, -mul_eq_zero]
        linear_combination (p : ℚ) * hbezQ
  exact doubleCoset_trans hH2_star (doubleCoset_symm hstep)

private lemma similitude_p3_case_1_2 (N p : ℕ) [hpFact : Fact p.Prime] (hN : ¬ p ∣ N)
    (B : Matrix (Fin 2) (Fin 2) ℤ) (hB01 : B 0 1 = (p : ℤ) * B 1 0)
    (hdetB : (p : ℤ) ∣ B 0 0 * B 1 1 - B 0 1 * B 1 0)
    (hH2_star : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hpFact.out.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag (p ^ 3) (p ^ 2) 1 p (pow_pos hpFact.out.pos 3) (pow_pos hpFact.out.pos 2)
          one_pos hpFact.out.pos (by ring))
    (hH1_p2_p : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH1 p hpFact.out.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag (p ^ 2) p p (p ^ 2) (pow_pos hpFact.out.pos 2) hpFact.out.pos hpFact.out.pos
          (pow_pos hpFact.out.pos 2) (by ring))
    (hADQ : (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 2)])ᵀ *
      Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2] = ((p : ℚ) ^ 3) • 1)
    (hBDQ : (B.map (Int.castRingHom ℚ))ᵀ * Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2] =
      (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2])ᵀ * B.map (Int.castRingHom ℚ)) :
    InH1OrH2 N p hpFact.out.pos
      (upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 2)])
        (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2])
        ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hpFact.out.pos) 3) hADQ hBDQ) := by
  have hp : Nat.Prime p := hpFact.out
  have hp0 : 0 < p := hp.pos
  have h00_or_11 : (p : ℤ) ∣ B 0 0 ∨ (p : ℤ) ∣ B 1 1 := by
    have hprod : (p : ℤ) ∣ B 0 0 * B 1 1 := by
      rw [hB01] at hdetB
      have hsub : B 0 0 * B 1 1 = (B 0 0 * B 1 1 - (p : ℤ) * B 1 0 * B 1 0) +
          (p : ℤ) * (B 1 0 * B 1 0) := by ring
      rw [hsub]; exact dvd_add hdetB (dvd_mul_right _ _)
    have hdN : p ∣ (B 0 0).natAbs * (B 1 1).natAbs := by
      have h := Int.natAbs_dvd_natAbs.mpr hprod
      rwa [Int.natAbs_natCast, Int.natAbs_mul] at h
    exact (hp.dvd_mul.mp hdN).imp Int.natCast_dvd.mpr Int.natCast_dvd.mpr
  by_cases h00 : ¬ (p : ℤ) ∣ B 0 0
  · have h11 : (p : ℤ) ∣ B 1 1 := h00_or_11.resolve_left h00
    have hb00 : (B 0 0 : ZMod p) ≠ 0 := fun h ↦
      h00 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
    let rv : ZMod p := (B 1 0 : ZMod p) * (B 0 0 : ZMod p)⁻¹
    let r : ℤ := (rv.val : ℤ)
    have hb10' : (p : ℤ) ∣ B 1 0 - r * B 0 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [r, ZMod.natCast_zmod_val]; dsimp only [rv]; field_simp [hb00]; ring
    have hb11' : (p : ℤ) ∣ B 1 1 - (p : ℤ) * r * (2 * B 1 0 - r * B 0 0) :=
      dvd_sub h11 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨k10, hk10⟩ := hb10'
    obtain ⟨k11, hk11⟩ := hb11'
    let lL := gamma0Levi N !![1, 0; -r, 1] !![1, r; 0, 1]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    let lR := gamma0Levi N !![1, 0; (p : ℤ) * r, 1] !![1, -(p : ℤ) * r; 0, 1]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    let uL := gamma0Upper N !![0, -k10; -k10, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let uR := gamma0Upper N !![0, 0; 0, -k11]
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    have hstep : ∃ γ₁ γ₂ : Gamma0Siegel N,
        sp4IntToGSp4Pos ℚ γ₁.1 *
          upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - 1), (p : ℚ) ^ (3 - 2)])
            (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ 1, (p : ℚ) ^ 2])
            ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp0) 3) hADQ hBDQ *
          sp4IntToGSp4Pos ℚ γ₂.1 =
        upperTriGSp4 !![(p : ℚ) ^ 2, 0; 0, (p : ℚ)] !![(B 0 0 : ℚ), 0; 0, 0]
          !![(p : ℚ), 0; 0, ((p ^ 2 : ℕ) : ℚ)] ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp0) 3)
          (by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
          (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm]) := by
      refine ⟨uL * lL, lR * uR, ?_⟩
      apply Subtype.ext
      simp only [Subgroup.coe_mul, map_mul, gsp4Pos_mul_val]
      change ((uL.1.1.map (Int.castRingHom ℚ) * lL.1.1.map (Int.castRingHom ℚ)) *
          Matrix.fromBlocks _ _ 0 _) *
          (lR.1.1.map (Int.castRingHom ℚ) * uR.1.1.map (Int.castRingHom ℚ)) =
        Matrix.fromBlocks _ _ 0 _
      simp only [uL, lL, lR, uR, gamma0Upper_val, gamma0Levi_val,
        Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
      have hk10Q : (B 1 0 : ℚ) - (r : ℚ) * (B 0 0 : ℚ) = (p : ℚ) * (k10 : ℚ) := by
        exact_mod_cast hk10
      have hk11Q : (B 1 1 : ℚ) - (p : ℚ) * (r : ℚ) * (2 * (B 1 0 : ℚ) - (r : ℚ) * (B 0 0 : ℚ)) =
          (p : ℚ) * (k11 : ℚ) := by exact_mod_cast hk11
      have hB01Q : (B 0 1 : ℚ) = (p : ℚ) * (B 1 0 : ℚ) := by exact_mod_cast hB01
      congr 1
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · ext i j; fin_cases i <;> fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hB01Q]; linear_combination (p : ℚ) * hk10Q
        · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hk10Q
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hB01Q]; linear_combination hk11Q
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    right
    exact doubleCoset_symm (doubleCoset_trans hstep
      (red_p2_c_p_to_1_p3 N p hp hN (B 0 0) h00 p (p ^ 2) hp0 (pow_pos hp0 2) (by ring)))
  · push Not at h00
    by_cases h11 : ¬ (p : ℤ) ∣ B 1 1
    · exact Or.inr (similitude_p3_case_1_2_7c N p hN B hB01 h00 h11 hH2_star hADQ hBDQ)
    · push Not at h11
      by_cases h10 : (p : ℤ) ∣ B 1 0
      · obtain ⟨k00, hk00⟩ := h00
        obtain ⟨k10, hk10⟩ := h10
        obtain ⟨k11, hk11⟩ := h11
        left
        refine doubleCoset_trans hH1_p2_p (similitude_p3_killB N p 1 2 hp0 (by omega) (by omega) B
          !![-k00, -k10; -k10, 0] !![0, 0; 0, -k11]
          (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
          (by ext r s; fin_cases r <;> fin_cases s <;> rfl) ?_
          (p ^ 2) p p (p ^ 2) (pow_pos hp0 2) hp0 hp0 (pow_pos hp0 2) (by ring)
          (by ring) (by ring) (by ring) (by ring) hADQ hBDQ)
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hB01, hk00, hk10,
            hk11] <;> ring
      · exact Or.inr (similitude_p3_case_1_2_7d N p hN B hB01 h00 h11 h10 hH2_star hADQ hBDQ)

private lemma similitude_p3_case_2_2 (N p : ℕ) [hpFact : Fact p.Prime] (hN : ¬ p ∣ N)
    (B : Matrix (Fin 2) (Fin 2) ℤ) (hB01 : B 0 1 = B 1 0)
    (hdetB : (p : ℤ) ∣ B 0 0 * B 1 1 - B 0 1 * B 1 0)
    (hH2_p3_p : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hpFact.out.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag (p ^ 3) p 1 (p ^ 2) (pow_pos hpFact.out.pos 3) hpFact.out.pos one_pos
          (pow_pos hpFact.out.pos 2) (by ring))
    (hADQ : (Matrix.diagonal ![(p : ℚ) ^ (3 - 2), (p : ℚ) ^ (3 - 2)])ᵀ *
      Matrix.diagonal ![(p : ℚ) ^ 2, (p : ℚ) ^ 2] = ((p : ℚ) ^ 3) • 1)
    (hBDQ : (B.map (Int.castRingHom ℚ))ᵀ * Matrix.diagonal ![(p : ℚ) ^ 2, (p : ℚ) ^ 2] =
      (Matrix.diagonal ![(p : ℚ) ^ 2, (p : ℚ) ^ 2])ᵀ * B.map (Int.castRingHom ℚ)) :
    InH1OrH2 N p hpFact.out.pos
      (upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - 2), (p : ℚ) ^ (3 - 2)])
        (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ 2, (p : ℚ) ^ 2])
        ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hpFact.out.pos) 3) hADQ hBDQ) := by
  have hp : Nat.Prime p := hpFact.out
  have hp0 : 0 < p := hp.pos
  by_cases hBall : (p : ℤ) ∣ B 0 0 ∧ (p : ℤ) ∣ B 1 0 ∧ (p : ℤ) ∣ B 1 1
  · obtain ⟨⟨k00, hk00⟩, ⟨k10, hk10⟩, ⟨k11, hk11⟩⟩ := hBall
    left
    refine similitude_p3_killB N p 2 2 hp0 (by omega) (by omega) B
      0 !![-k00, -k10; -k10, -k11] (by simp)
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl) ?_
      p p (p ^ 2) (p ^ 2) hp0 hp0 (pow_pos hp0 2) (pow_pos hp0 2) (by ring)
      (by ring) (by ring) (by ring) (by ring) hADQ hBDQ
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hB01, hk00, hk10, hk11]
  · obtain ⟨V, V', c, k01, k11, hVV', hV'V, hc, hVBV⟩ :=
      rank1_symm_congr_mod_p p B hB01 hdetB hBall
    let lL := gamma0Levi N Vᵀ V' (by rw [Matrix.transpose_transpose, hVV'])
    let lR := gamma0Levi N V'ᵀ V (by rw [Matrix.transpose_transpose, hV'V])
    let uR := gamma0Upper N !![0, -k01; -k01, -k11]
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
    have hstep : ∃ γ₁ γ₂ : Gamma0Siegel N,
        sp4IntToGSp4Pos ℚ γ₁.1 *
          upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - 2), (p : ℚ) ^ (3 - 2)])
            (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ 2, (p : ℚ) ^ 2])
            ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp0) 3) hADQ hBDQ *
          sp4IntToGSp4Pos ℚ γ₂.1 =
        upperTriGSp4 !![(p : ℚ), 0; 0, (p : ℚ)] !![(c : ℚ), 0; 0, 0]
          !![(p : ℚ) ^ 2, 0; 0, ((p ^ 2 : ℕ) : ℚ)] ((p : ℚ) ^ 3)
          (pow_pos (Nat.cast_pos.mpr hp0) 3)
          (by ext r s; fin_cases r <;> fin_cases s <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
          (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, mul_comm]) := by
      refine ⟨lL, lR * uR, ?_⟩
      apply Subtype.ext
      simp only [Subgroup.coe_mul, map_mul, gsp4Pos_mul_val]
      change (lL.1.1.map (Int.castRingHom ℚ) * Matrix.fromBlocks _ _ 0 _) *
          (lR.1.1.map (Int.castRingHom ℚ) * uR.1.1.map (Int.castRingHom ℚ)) =
        Matrix.fromBlocks _ _ 0 _
      simp only [lL, lR, uR, gamma0Upper_val, gamma0Levi_val, Matrix.fromBlocks_map,
        Matrix.fromBlocks_multiply]
      have hmap1 := intMap_one_mat2
      have hmap0 := intMap_zero_mat2
      have hVBVQ : (Vᵀ * B * V).map (Int.castRingHom ℚ) =
          (!![c, (p : ℤ) * k01; (p : ℤ) * k01, (p : ℤ) * k11]).map (Int.castRingHom ℚ) := by
        rw [hVBV]
      have hV'VQ : V'.map (Int.castRingHom ℚ) * V.map (Int.castRingHom ℚ) = 1 := by
        rw [← Matrix.map_mul, hV'V, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
      have hVtV't : Vᵀ.map (Int.castRingHom ℚ) * V'ᵀ.map (Int.castRingHom ℚ) = 1 := by
        rw [← Matrix.map_mul, ← Matrix.transpose_mul, hV'V, Matrix.transpose_one,
          Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
      have hdiag2 : ∀ M : Matrix (Fin 2) (Fin 2) ℚ,
          Matrix.diagonal ![(p : ℚ) ^ 2, (p : ℚ) ^ 2] * M = ((p : ℚ) ^ 2) • M := fun M ↦ by
        ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.diagonal_mul]
      have hdiag1 : ∀ M : Matrix (Fin 2) (Fin 2) ℚ,
          Matrix.diagonal ![(p : ℚ) ^ (3 - 2), (p : ℚ) ^ (3 - 2)] * M = (p : ℚ) • M := fun M ↦ by
        ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.diagonal_mul]
      congr 1
      · simp only [hmap1, hmap0, Matrix.zero_mul, Matrix.mul_zero, add_zero,
          Matrix.mul_one, Matrix.mul_assoc, hdiag1, Matrix.mul_smul, hVtV't]
        ext r s; fin_cases r <;> fin_cases s <;> simp
      · simp only [hmap1, hmap0, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          Matrix.mul_one, Matrix.mul_assoc]
        let S := (!![0, -k01; -k01, -k11] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)
        have hterm1 : Vᵀ.map (Int.castRingHom ℚ) *
            (Matrix.diagonal ![(p : ℚ) ^ (3 - 2), (p : ℚ) ^ (3 - 2)] *
              V'ᵀ.map (Int.castRingHom ℚ)) = (p : ℚ) • 1 := by
          rw [hdiag1, Matrix.mul_smul, hVtV't]
        have hterm2 : Vᵀ.map (Int.castRingHom ℚ) *
            (B.map (Int.castRingHom ℚ) * V.map (Int.castRingHom ℚ)) =
            (!![c, (p : ℤ) * k01; (p : ℤ) * k01, (p : ℤ) * k11]).map (Int.castRingHom ℚ) := by
          rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, hVBVQ]
        have hassoc : Vᵀ.map (Int.castRingHom ℚ) *
            (Matrix.diagonal ![(p : ℚ) ^ (3 - 2), (p : ℚ) ^ (3 - 2)] *
              (V'ᵀ.map (Int.castRingHom ℚ) * S)) =
            (Vᵀ.map (Int.castRingHom ℚ) *
              (Matrix.diagonal ![(p : ℚ) ^ (3 - 2), (p : ℚ) ^ (3 - 2)] *
                V'ᵀ.map (Int.castRingHom ℚ))) * S := by
          simp only [Matrix.mul_assoc]
        rw [hterm2, hassoc, hterm1]
        ext r s; fin_cases r <;> fin_cases s <;> simp [S]
      · simp
      · simp only [hmap1, hmap0, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          Matrix.mul_one, Matrix.mul_assoc, hdiag2, Matrix.mul_smul, hV'VQ]
        ext r s; fin_cases r <;> fin_cases s <;> simp
    right
    exact doubleCoset_trans hH2_p3_p
      (doubleCoset_symm (doubleCoset_trans hstep
        (red_p_c_p2_to_p3_1 N p hp hN c hc p (p ^ 2) hp0 (pow_pos hp0 2) (by ring))))

private lemma similitude_p3_diag_mem_H1_or_H2_aux (N p : ℕ) [hpFact : Fact p.Prime] (hN : ¬ p ∣ N)
    (a b : ℕ) (hab : a ≤ b) (hb3 : b ≤ 3) (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hBD : Bᵀ * Matrix.diagonal ![(p : ℤ) ^ a, (p : ℤ) ^ b] =
      Matrix.diagonal ![(p : ℤ) ^ a, (p : ℤ) ^ b] * B)
    (hmin : ∀ r₁ r₂ c₁ c₂, (p : ℤ) ∣
      minor2 (Matrix.fromBlocks (Matrix.diagonal ![(p : ℤ) ^ (3 - a), (p : ℤ) ^ (3 - b)]) B 0
        (Matrix.diagonal ![(p : ℤ) ^ a, (p : ℤ) ^ b])) r₁ r₂ c₁ c₂) :
    InH1OrH2 N p hpFact.out.pos
      (upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - a), (p : ℚ) ^ (3 - b)])
        (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b])
        ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hpFact.out.pos) 3)
        (by
          ext r s; fin_cases r <;> fin_cases s <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ← pow_add,
              Nat.sub_add_cancel (le_trans hab hb3), Nat.sub_add_cancel hb3])
        (by
          have h := congrArg (fun M : Matrix _ _ ℤ ↦ M.map (Int.castRingHom ℚ)) hBD
          rw [Matrix.map_mul, Matrix.map_mul] at h
          ext r s; have hrs := congrArg (fun M : Matrix _ _ ℚ ↦ M r s) h
          fin_cases r <;> fin_cases s <;>
            simpa [Matrix.mul_apply, Fin.sum_univ_two] using hrs)) := by
  have hp : Nat.Prime p := hpFact.out
  have hp0 : 0 < p := hp.pos
  have hndvd1 : ¬ (p : ℤ) ∣ (1 : ℤ) := fun hd ↦ by
    have := Int.le_of_dvd zero_lt_one hd; have := hp.one_lt; omega
  have hH2_star : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hp0 * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag (p ^ 3) (p ^ 2) 1 p (pow_pos hp0 3) (pow_pos hp0 2) one_pos hp0 (by ring) := by
    obtain ⟨γ₁, γ₂, h⟩ := sympInv_mem_doubleCoset_H2 N p hp hN
    exact ⟨γ₁, γ₂, h.trans (sympInv_heckeDiagH2 p hp0)⟩
  have hH2_p3_p : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hp0 * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag (p ^ 3) p 1 (p ^ 2) (pow_pos hp0 3) hp0 one_pos (pow_pos hp0 2) (by ring) :=
    gamma0_doubleCoset_equiv_diag_swap0 hp hN 1 p (p ^ 3) (p ^ 2) one_pos hp0 (pow_pos hp0 3)
      (pow_pos hp0 2) (by ring) (p ^ 3) (by ring) (dvd_refl _)
  have hH2_1_p2 : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hp0 * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag 1 (p ^ 2) (p ^ 3) p one_pos (pow_pos hp0 2) (pow_pos hp0 3) hp0 (by ring) :=
    doubleCoset_trans
      (doubleCoset_trans (gamma0_doubleCoset_equiv_swap_diag N 1 p (p ^ 3) (p ^ 2)
          one_pos hp0 (pow_pos hp0 3) (pow_pos hp0 2) (by ring))
        (gamma0_doubleCoset_equiv_diag_swap0 hp hN p 1 (p ^ 2) (p ^ 3) hp0 one_pos
          (pow_pos hp0 2) (pow_pos hp0 3) (by ring) p (by ring) ⟨p ^ 2, by ring⟩))
      (gamma0_doubleCoset_equiv_swap_diag N (p ^ 2) 1 p (p ^ 3)
        (pow_pos hp0 2) one_pos hp0 (pow_pos hp0 3) (by ring))
  have hH1_star : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH1 p hp0 * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag (p ^ 2) (p ^ 2) p p (pow_pos hp0 2) (pow_pos hp0 2) hp0 hp0 (by ring) := by
    obtain ⟨γ₁, γ₂, h⟩ := sympInv_mem_doubleCoset_H1 N p hp hN
    exact ⟨γ₁, γ₂, h.trans (sympInv_heckeDiagH1 p hp0)⟩
  have hH1_p2_p : ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH1 p hp0 * sp4IntToGSp4Pos ℚ γ₂.1 =
        heckeDiag (p ^ 2) p p (p ^ 2) (pow_pos hp0 2) hp0 hp0 (pow_pos hp0 2) (by ring) :=
    gamma0_doubleCoset_equiv_diag_swap0 hp hN p p (p ^ 2) (p ^ 2) hp0 hp0 (pow_pos hp0 2)
      (pow_pos hp0 2) (by ring) p (by ring) ⟨p ^ 2, by ring⟩
  have hBsym : (p : ℤ) ^ a * B 0 1 = (p : ℤ) ^ b * B 1 0 := by
    have h := congrArg (fun M : Matrix _ _ ℤ ↦ M 0 1) hBD
    exact Eq.symm (by simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using h)
  have hADQ : (Matrix.diagonal ![(p : ℚ) ^ (3 - a), (p : ℚ) ^ (3 - b)])ᵀ *
      Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b] = ((p : ℚ) ^ 3) • 1 := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← pow_add,
        Nat.sub_add_cancel (le_trans hab hb3), Nat.sub_add_cancel hb3]
  have hBDQ : (B.map (Int.castRingHom ℚ))ᵀ * Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b] =
      (Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b])ᵀ * B.map (Int.castRingHom ℚ) := by
    have h := congrArg (fun M : Matrix _ _ ℤ ↦ M.map (Int.castRingHom ℚ)) hBD
    rw [Matrix.map_mul, Matrix.map_mul] at h
    ext r s; have hrs := congrArg (fun M : Matrix _ _ ℚ ↦ M r s) h
    fin_cases r <;> fin_cases s <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using hrs
  have ha3 : a ≤ 3 := le_trans hab hb3
  interval_cases a <;> interval_cases b
  · exfalso; have := hmin (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)
    exact hndvd1 (by simpa [minor2] using this)
  · have hB01 : B 0 1 = (p : ℤ) * B 1 0 := by simpa using hBsym
    have hB11 : (p : ℤ) ∣ B 1 1 := by
      have := hmin (Sum.inl 1) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0)
      simpa [minor2] using this
    obtain ⟨k11, hk11⟩ := hB11
    right
    refine doubleCoset_trans hH2_star (similitude_p3_killB N p 0 1 hp0 (by omega) (by omega) B
      !![-B 0 0, -B 1 0; -B 1 0, -k11] 0 (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
      (by simp) ?_ (p ^ 3) (p ^ 2) 1 p (pow_pos hp0 3) (pow_pos hp0 2) one_pos hp0 (by ring)
      (by ring) (by ring) (by ring) (by ring) hADQ hBDQ)
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hB01, hk11] <;> ring
  · have hB01 : B 0 1 = (p : ℤ) ^ 2 * B 1 0 := by simpa using hBsym
    have hB11 : (p : ℤ) ∣ B 1 1 := by
      have := hmin (Sum.inl 1) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0)
      simpa [minor2] using this
    obtain ⟨k11, hk11⟩ := hB11
    right
    refine doubleCoset_trans hH2_p3_p (similitude_p3_killB N p 0 2 hp0 (by omega) (by omega) B
      !![-B 0 0, -B 1 0; -B 1 0, 0] !![0, 0; 0, -k11]
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl) ?_
      (p ^ 3) p 1 (p ^ 2) (pow_pos hp0 3) hp0 one_pos (pow_pos hp0 2) (by ring)
      (by ring) (by ring) (by ring) (by ring) hADQ hBDQ)
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hB01, hk11]; ring
  · exfalso; have := hmin (Sum.inl 1) (Sum.inr 0) (Sum.inl 1) (Sum.inr 0)
    exact hndvd1 (by simpa [minor2] using this)
  · have hB01 : B 0 1 = B 1 0 := by
      have hpz : (p : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hpz (by simpa using hBsym)
    have hdetB : (p : ℤ) ∣ B 0 0 * B 1 1 - B 0 1 * B 1 0 :=
      hmin (Sum.inl 0) (Sum.inl 1) (Sum.inr 0) (Sum.inr 1)
    exact similitude_p3_case_1_1 N p hN B hB01 hdetB hH1_star hH2_1_p2 hADQ hBDQ
  · have hB01 : B 0 1 = (p : ℤ) * B 1 0 := by
      have hpz : (p : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hpz (by simpa [pow_two, mul_assoc] using hBsym)
    have hdetB : (p : ℤ) ∣ B 0 0 * B 1 1 - B 0 1 * B 1 0 :=
      hmin (Sum.inl 0) (Sum.inl 1) (Sum.inr 0) (Sum.inr 1)
    exact similitude_p3_case_1_2 N p hN B hB01 hdetB hH2_star hH1_p2_p hADQ hBDQ
  · have hB01 : B 0 1 = (p : ℤ) ^ 2 * B 1 0 := by
      have hpz : (p : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hpz (by simpa [pow_succ, mul_assoc] using hBsym)
    have hB00 : (p : ℤ) ∣ B 0 0 := by
      have := hmin (Sum.inl 0) (Sum.inl 1) (Sum.inr 0) (Sum.inl 1)
      simpa [minor2] using this
    obtain ⟨k00, hk00⟩ := hB00
    right
    refine doubleCoset_trans
      (doubleCoset_trans hH2_1_p2
        (gamma0_doubleCoset_equiv_swap_diag N 1 (p ^ 2) (p ^ 3) p
          one_pos (pow_pos hp0 2) (pow_pos hp0 3) hp0 (by ring)))
      (similitude_p3_killB N p 1 3 hp0 (by omega) (by omega) B
        !![-k00, 0; 0, 0] !![0, -B 1 0; -B 1 0, -B 1 1]
        (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
        (by ext r s; fin_cases r <;> fin_cases s <;> rfl) ?_
        (p ^ 2) 1 p (p ^ 3) (pow_pos hp0 2) one_pos hp0 (pow_pos hp0 3) (by ring)
        (by ring) (by ring) (by ring) (by ring) hADQ hBDQ)
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hB01, hk00]; ring
  · have hB01 : B 0 1 = B 1 0 := by
      have hp2z : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
      exact mul_left_cancel₀ hp2z (by simpa using hBsym)
    have hdetB : (p : ℤ) ∣ B 0 0 * B 1 1 - B 0 1 * B 1 0 :=
      hmin (Sum.inl 0) (Sum.inl 1) (Sum.inr 0) (Sum.inr 1)
    exact similitude_p3_case_2_2 N p hN B hB01 hdetB hH2_p3_p hADQ hBDQ
  · have hB01 : B 0 1 = (p : ℤ) * B 1 0 := by
      have hp2z : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
      exact mul_left_cancel₀ hp2z (by simpa [pow_succ, mul_assoc] using hBsym)
    have hB00 : (p : ℤ) ∣ B 0 0 := by
      have := hmin (Sum.inl 0) (Sum.inl 1) (Sum.inr 0) (Sum.inl 1)
      simpa [minor2] using this
    obtain ⟨k00, hk00⟩ := hB00
    right
    refine doubleCoset_trans
      (gamma0_doubleCoset_equiv_swap_diag N 1 p (p ^ 3) (p ^ 2)
        one_pos hp0 (pow_pos hp0 3) (pow_pos hp0 2) (by ring))
      (similitude_p3_killB N p 2 3 hp0 (by omega) (by omega) B
        0 !![-k00, -B 1 0; -B 1 0, -B 1 1] (by simp)
        (by ext r s; fin_cases r <;> fin_cases s <;> rfl) ?_
        p 1 (p ^ 2) (p ^ 3) hp0 one_pos (pow_pos hp0 2) (pow_pos hp0 3) (by ring)
        (by ring) (by ring) (by ring) (by ring) hADQ hBDQ)
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hB01, hk00]
  · exfalso; have := hmin (Sum.inl 0) (Sum.inl 1) (Sum.inl 0) (Sum.inl 1)
    exact hndvd1 (by simpa [minor2] using this)


/-- Complete classification of reduced upper-triangular similitude-$p^3$ matrices with all
$2 \times 2$ minors divisible by $p$ into the two involution-closed double cosets
$\Gamma_0^{(2)}(N) H_1(p) \Gamma_0^{(2)}(N)$ and
$\Gamma_0^{(2)}(N) H_2(p) \Gamma_0^{(2)}(N)$. -/
theorem similitude_p3_diag_mem_H1_or_H2 (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N)
    (a b : ℕ) (hab : a ≤ b) (hb3 : b ≤ 3) (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hBD : Bᵀ * Matrix.diagonal ![(p : ℤ) ^ a, (p : ℤ) ^ b] =
      Matrix.diagonal ![(p : ℤ) ^ a, (p : ℤ) ^ b] * B)
    (hmin : ∀ r₁ r₂ c₁ c₂, (p : ℤ) ∣
      minor2 (Matrix.fromBlocks (Matrix.diagonal ![(p : ℤ) ^ (3 - a), (p : ℤ) ^ (3 - b)]) B 0
        (Matrix.diagonal ![(p : ℤ) ^ a, (p : ℤ) ^ b])) r₁ r₂ c₁ c₂) :
    let P : GSp4Pos ℚ :=
      upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - a), (p : ℚ) ^ (3 - b)])
        (B.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b])
        ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp.pos) 3)
        (by
          ext r s; fin_cases r <;> fin_cases s <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ← pow_add,
              Nat.sub_add_cancel (le_trans hab hb3), Nat.sub_add_cancel hb3])
        (by
          have h := congrArg (fun M : Matrix _ _ ℤ ↦ M.map (Int.castRingHom ℚ)) hBD
          rw [Matrix.map_mul, Matrix.map_mul] at h
          ext r s; have hrs := congrArg (fun M : Matrix _ _ ℚ ↦ M r s) h
          fin_cases r <;> fin_cases s <;>
            simpa [Matrix.mul_apply, Fin.sum_univ_two] using hrs)
    (∃ γ₁ γ₂ : Gamma0Siegel N,
        sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH1 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 = P) ∨
    (∃ γ₁ γ₂ : Gamma0Siegel N,
        sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 = P) :=
  @similitude_p3_diag_mem_H1_or_H2_aux N p ⟨hp⟩ hN a b hab hb3 B hBD hmin

end SimilitudeP3Classification

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeSnf
