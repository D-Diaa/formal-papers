/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnipCohomVanish
import PaperLib.RepresentationTheory.Homological.Mackey
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction

/-!
# Borel Subgroup Tower and Mod-`p` Cohomology Vanishing for `GL_n(K)`

Proves Quillen's (1972) finite-rank mod-`p` cohomology vanishing theorem for general linear groups
over finite fields unconditionally under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):

1. **Borel Subgroup, Order, and Coprime Index (`\label{lem:sct-bgv-borel}`)**:
   the upper-triangular Borel subgroup `borelSubgroup K n ≤ GL (Fin n) K` (characterized via
   `mem_borelSubgroup_iff`) has order `(q - 1) ^ n * q ^ (n * (n - 1) / 2)` (`card_borelSubgroup`)
   and index coprime to `p = char K` (`coprime_char_index_borelSubgroup`).
2. **Borel Tower Induction and `GL_n(K)` Mod-`p` Vanishing (`\label{thm:sct-bgv-gln}`)**:
   for a finite field `K` of order `p ^ d`, `borelKer K n = ker(B_{n+1}(K) → B_n(K))` splits as
   `K^n ⋊ Kˣ`. Combining `UnipCohomVanish.eq_zero_of_units_invariant_elemAbelian`,
   `Mackey.stableSubmodule_eq_conjInvariants_of_normal`,
   `TauCeti.groupCohomology.isIso_HInfRes_f`, and
   `TauCeti.groupCohomology.map_subtype_injective_of_coprime` proves `H^j(GL_n(K), 𝔽_p) = 0` and
   `H_j(B(GL_n(K)); 𝔽_p) = 0` for all `n : ℕ` and `1 ≤ j < d * (p - 1)`.
3. **Concrete Examples and Sharpness (`\label{prop:sct-bgv-ground}`)**:
   vanishing on `GL_2(𝔽_5)` and `B(GL_2(𝔽_5))` in degree `3` (`ground_borelGlVanish`), sharpness
   of the threshold `j < d * (p - 1)` via `H^1(GL_2(𝔽_2), 𝔽_2) ≠ 0`
   (`nontrivial_groupCohomology_GL2_ZMod2`), and necessity of matching characteristic via
   `H^1(GL_1(𝔽_3), 𝔽_2) ≠ 0` (`sharpness_borelGlVanish`).

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Section 11, Lemma 11 & Theorem 10,
  doi:10.2307/1970825.
* C. A. Weibel, *The $K$-Book*, Graduate Studies in Math. **145**, AMS, 2013,
  ISBN 978-0-8218-9132-2, Chapter IV, Section 1.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Limits Matrix Rep groupCohomology TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower
open UnipCohomVanish
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.BorelGlVanish

/-! ### 1. Upper-Triangular Borel Subgroup and Index Coprime to `p` -/

section BorelSubgroup

/-- Upper-triangular Borel subgroup `B_n(K) ≤ GL_n(K)` (`\label{lem:sct-bgv-borel}`). -/
@[expose] def borelSubgroup (K : Type) [Field K] (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {g | ∀ i j : Fin n, j < i → (g.1 : Matrix (Fin n) (Fin n) K) i j = 0}
  one_mem' i j hji := by simp [ne_of_gt hji]
  mul_mem' {a b} ha hb i j hji := by
    simp only [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · rw [ha i k hki, zero_mul]
    · rw [hb k j (lt_of_lt_of_le hji (not_lt.mp hki)), mul_zero]
  inv_mem' {a} ha := by
    have hdown : ∀ t : ℕ, ∀ i : Fin n, n - 1 - i.val = t →
        (a.1 : Matrix (Fin n) (Fin n) K) i i ≠ 0 ∧
        ∀ j : Fin n, j < i → (a⁻¹.1 : Matrix (Fin n) (Fin n) K) i j = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro i hit
        have hdiag : (a.1 : Matrix (Fin n) (Fin n) K) i i ≠ 0 := by
          have h1 : (a.1 * a⁻¹.1 : Matrix (Fin n) (Fin n) K) i i = 1 := by simp
          rw [Matrix.mul_apply] at h1
          have hsum : ∑ l : Fin n, a.1 i l * a⁻¹.1 l i = a.1 i i * a⁻¹.1 i i := by
            refine Finset.sum_eq_single i (fun l _ hli ↦ ?_)
              (fun hn ↦ absurd (Finset.mem_univ _) hn)
            rcases lt_or_gt_of_ne hli with hlt | hgt
            · rw [ha i l hlt, zero_mul]
            · have hlt_t : n - 1 - l.val < t := by omega
              rw [(ih _ hlt_t l rfl).2 i hgt, mul_zero]
          rw [hsum] at h1
          exact left_ne_zero_of_mul_eq_one h1
        refine ⟨hdiag, fun j hji ↦ ?_⟩
        have h0 : (a.1 * a⁻¹.1 : Matrix (Fin n) (Fin n) K) i j = 0 := by
          simp [ne_of_gt hji]
        rw [Matrix.mul_apply] at h0
        have hsum : ∑ l : Fin n, a.1 i l * a⁻¹.1 l j = a.1 i i * a⁻¹.1 i j := by
          refine Finset.sum_eq_single i (fun l _ hli ↦ ?_)
            (fun hn ↦ absurd (Finset.mem_univ _) hn)
          rcases lt_or_gt_of_ne hli with hlt | hgt
          · rw [ha i l hlt, zero_mul]
          · have hlt_t : n - 1 - l.val < t := by omega
            rw [(ih _ hlt_t l rfl).2 j (lt_trans hji hgt), mul_zero]
        rw [hsum] at h0
        exact (mul_eq_zero.mp h0).resolve_left hdiag
    intro i j hji
    exact (hdown (n - 1 - i.val) i rfl).2 j hji

/-- An element of `GL_n(K)` belongs to `borelSubgroup K n` iff its underlying matrix is
upper-triangular (`\label{lem:sct-bgv-borel}`). -/
theorem mem_borelSubgroup_iff {K : Type} [Field K] {n : ℕ} {g : GL (Fin n) K} :
    g ∈ borelSubgroup K n ↔ (g.1 : Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
  ⟨fun h _ _ hji ↦ h _ _ hji, fun h _ _ hji ↦ h hji⟩

private lemma borel_isUpperTriangular {K : Type} [Field K] {n : ℕ} (g : borelSubgroup K n) :
    (g.1.1 : Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
  mem_borelSubgroup_iff.mp g.2

private lemma borel_diag_ne_zero {K : Type} [Field K] {n : ℕ}
    (g : borelSubgroup K n) (i : Fin n) :
    (g.1.1 : Matrix (Fin n) (Fin n) K) i i ≠ 0 := by
  have hdet : (g.1.1 : Matrix (Fin n) (Fin n) K).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det g.1.1).mp g.1.isUnit |>.ne_zero
  rw [Matrix.det_of_isUpperTriangular (borel_isUpperTriangular g)] at hdet
  exact (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)

private lemma sum_fin_val (n : ℕ) : ∑ j : Fin n, j.val = n * (n - 1) / 2 := by
  suffices h2 : 2 * ∑ j : Fin n, j.val = n * (n - 1) by omega
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, mul_add]
    change 2 * (∑ j : Fin m, j.val) + 2 * m = (m + 1) * (m + 1 - 1)
    rw [ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Order of the Borel subgroup `B_n(K) ≤ GL_n(K)` over a finite field `K`:
`|B_n(K)| = (|K| - 1) ^ n * |K| ^ (n * (n - 1) / 2)` (`\label{lem:sct-bgv-borel}`). -/
theorem card_borelSubgroup (K : Type) [Field K] [Finite K] (n : ℕ) :
    Nat.card (borelSubgroup K n) =
      (Nat.card K - 1) ^ n * Nat.card K ^ (n * (n - 1) / 2) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let StrictPair := {ij : Fin n × Fin n // ij.1 < ij.2}
  let eB : borelSubgroup K n ≃ (Fin n → Kˣ) × (StrictPair → K) :=
    { toFun := fun g ↦ (fun i ↦ Units.mk0 (g.1.1 i i) (borel_diag_ne_zero g i),
        fun ij ↦ g.1.1 ij.1.1 ij.1.2)
      invFun := fun q ↦
        let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦
          if hlt : i < j then q.2 ⟨(i, j), hlt⟩
          else if i = j then (q.1 i : K)
          else 0
        have hUT : M.IsUpperTriangular := fun i j hji ↦ by
          have h1 : ¬ i < j := not_lt.mpr (le_of_lt hji)
          have h2 : i ≠ j := ne_of_gt hji
          simp [M, h1, h2]
        have hdet : IsUnit M.det := by
          rw [Matrix.det_of_isUpperTriangular hUT]
          refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
          simp [M, Units.ne_zero]
        ⟨Matrix.GeneralLinearGroup.mk'' M hdet, fun i j hji ↦ hUT hji⟩
      left_inv := fun g ↦ Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
        change (if hlt : i < j then g.1.1 i j else if i = j then (g.1.1 i i) else 0) = g.1.1 i j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt]
        · simp
        · simp [not_lt.mpr (le_of_lt hgt), ne_of_gt hgt, g.2 i j hgt]))
      right_inv := fun ⟨dg, up⟩ ↦ Prod.ext (funext fun i ↦ Units.ext (by simp))
        (funext fun ⟨⟨i, j⟩, hij⟩ ↦ by simp [hij]) }
  let ePairs : StrictPair ≃ Σ j : Fin n, Fin j.val :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨j, ⟨i.val, hij⟩⟩
      invFun := fun ⟨j, i⟩ ↦ ⟨(⟨i.val, lt_trans i.isLt j.isLt⟩, j), i.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hS : Fintype.card StrictPair = n * (n - 1) / 2 := by
    rw [Fintype.card_congr ePairs, Fintype.card_sigma, ← sum_fin_val]
    exact Finset.sum_congr rfl fun j _ ↦ Fintype.card_fin j.val
  rw [Nat.card_congr eB, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_fun, hS, Nat.card_eq_fintype_card]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_units]

/-- The Borel subgroup `B_n(K) ≤ GL_n(K)` has index coprime to `p = char K`
(`\label{lem:sct-bgv-borel}`). -/
theorem coprime_char_index_borelSubgroup {p : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [Finite K] [CharP K p] (n : ℕ) :
    Nat.Coprime p (borelSubgroup K n).index := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hp : p.Prime := Fact.out
  obtain ⟨d, _, hcard⟩ := FiniteField.card K p
  set q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hpq : p ∣ q := hcard.symm ▸ dvd_pow_self p d.pos.ne'
  have hcardB : Nat.card (borelSubgroup K n) = (q - 1) ^ n * q ^ (∑ j : Fin n, j.val) := by
    rw [card_borelSubgroup K n, Nat.card_eq_fintype_card, sum_fin_val]
  have hcardGL : Nat.card (GL (Fin n) K) =
      q ^ (∑ j : Fin n, j.val) * ∏ j : Fin n, (q ^ (n - j.val) - 1) := by
    rw [Matrix.card_GL_field, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt j.isLt)]
  have hmul := Subgroup.card_mul_index (borelSubgroup K n)
  rw [hcardB, hcardGL] at hmul
  have hcancel : (q - 1) ^ n * (borelSubgroup K n).index =
      ∏ j : Fin n, (q ^ (n - j.val) - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq_pos (∑ j : Fin n, j.val))
    linarith
  have hcopProd : Nat.Coprime p (∏ j : Fin n, (q ^ (n - j.val) - 1)) := by
    refine Nat.Coprime.prod_right fun j _ ↦ (hp.coprime_iff_not_dvd).mpr fun hdiv ↦ ?_
    have hpos : 1 ≤ n - j.val := Nat.sub_pos_of_lt j.isLt
    have hpdvd : p ∣ q ^ (n - j.val) := dvd_pow hpq (by omega)
    have h1 : 1 ≤ q ^ (n - j.val) := Nat.one_le_pow _ _ hq_pos
    have hsub := Nat.dvd_sub hpdvd hdiv
    rw [Nat.sub_sub_self h1] at hsub
    exact hp.not_dvd_one hsub
  rw [← hcancel] at hcopProd
  exact hcopProd.coprime_mul_left_right

end BorelSubgroup

/-! ### 2. Borel Tower Induction and `GL_n(K)` Mod-`p` Cohomology/Homology Vanishing -/

section GlModPVanishing

private def borelProj (K : Type) [Field K] (n : ℕ) :
    borelSubgroup K (n + 1) →* borelSubgroup K n where
  toFun g :=
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ g.1.1 i.castSucc j.castSucc
    have hUT : A.IsUpperTriangular := fun i j hji ↦ g.2 i.castSucc j.castSucc (by simpa using hji)
    have hdet : IsUnit A.det := by
      rw [Matrix.det_of_isUpperTriangular hUT]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        borel_diag_ne_zero g i.castSucc)
    ⟨Matrix.GeneralLinearGroup.mk'' A hdet, fun i j hji ↦ hUT hji⟩
  map_one' := Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
    change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i.castSucc j.castSucc =
      (1 : Matrix (Fin n) (Fin n) K) i j
    simp [Matrix.one_apply]))
  map_mul' a b := Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
    change (a.1.1 * b.1.1) i.castSucc j.castSucc =
      ∑ k : Fin n, a.1.1 i.castSucc k.castSucc * b.1.1 k.castSucc j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast : b.1.1 (Fin.last n) j.castSucc = 0 :=
      b.2 (Fin.last n) j.castSucc (Fin.castSucc_lt_last j)
    rw [hlast, mul_zero, add_zero]))

private def borelEmbed (K : Type) [Field K] (n : ℕ) :
    borelSubgroup K n →* borelSubgroup K (n + 1) where
  toFun g := ⟨TauCeti.stabilizeGL K (Nat.le_succ n) g.1, fun i j hji ↦ by
    rw [TauCeti.coe_stabilizeGL_apply]
    by_cases hi : i.val < n
    · have hj : j.val < n := lt_trans hji hi
      simp only [hi, hj]
      exact g.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hji
    · have hne : i ≠ j := ne_of_gt hji
      simp [hi, hne]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)

private lemma borelProj_surjective (K : Type) [Field K] (n : ℕ) :
    Function.Surjective (borelProj K n) := fun g ↦
  ⟨borelEmbed K n g, Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
    change (TauCeti.stabilizeGL K (Nat.le_succ n) g.1).1 i.castSucc j.castSucc = g.1.1 i j
    rw [TauCeti.coe_stabilizeGL_apply]; simp [i.isLt, j.isLt]))⟩

private abbrev borelKer (K : Type) [Field K] (n : ℕ) : Subgroup (borelSubgroup K (n + 1)) :=
  (borelProj K n).ker

private def lastDiagHom (K : Type) [Field K] (n : ℕ) : borelKer K n →* Kˣ where
  toFun g := Units.mk0 (g.1.1.1 (Fin.last n) (Fin.last n)) (borel_diag_ne_zero g.1 (Fin.last n))
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by
    change (a.1.1.1 * b.1.1.1) (Fin.last n) (Fin.last n) =
      a.1.1.1 (Fin.last n) (Fin.last n) * b.1.1.1 (Fin.last n) (Fin.last n)
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have h0 : ∑ k : Fin n,
        a.1.1.1 (Fin.last n) k.castSucc * b.1.1.1 k.castSucc (Fin.last n) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [a.1.2 (Fin.last n) k.castSucc (Fin.castSucc_lt_last k), zero_mul]
    rw [h0, zero_add])

private def lastDiagGL (K : Type) [Field K] (n : ℕ) (u : Kˣ) : GL (Fin (n + 1)) K :=
  let d : Fin (n + 1) → K := fun i ↦ if i = Fin.last n then (u : K) else 1
  let di : Fin (n + 1) → K := fun i ↦ if i = Fin.last n then (u⁻¹ : K) else 1
  ⟨Matrix.diagonal d, Matrix.diagonal di,
    by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
       · subst hij; by_cases hi : i = Fin.last n <;> simp [d, di, hi]
       · simp [hij],
    by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
       · subst hij; by_cases hi : i = Fin.last n <;> simp [d, di, hi]
       · simp [hij]⟩

private def lastDiagSection (K : Type) [Field K] (n : ℕ) (u : Kˣ) : borelKer K n :=
  ⟨⟨lastDiagGL K n u, fun i j hji ↦ by
      change Matrix.diagonal (fun k : Fin (n + 1) ↦ if k = Fin.last n then (u : K) else 1) i j = 0
      simp [Matrix.diagonal_apply_ne _ (ne_of_gt hji)]⟩,
    Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
      change Matrix.diagonal (fun k : Fin (n + 1) ↦ if k = Fin.last n then (u : K) else 1)
        i.castSucc j.castSucc = (1 : Matrix (Fin n) (Fin n) K) i j
      by_cases hij : i = j
      · subst hij; simp [Fin.castSucc_ne_last]
      · simp [Matrix.diagonal_apply_ne _ (fun h ↦ hij (Fin.castSucc_inj.mp h)),
          Matrix.one_apply_ne hij]))⟩

private lemma lastDiagHom_section (K : Type) [Field K] (n : ℕ) (u : Kˣ) :
    lastDiagHom K n (lastDiagSection K n u) = u := Units.ext (by
  change Matrix.diagonal (fun k : Fin (n + 1) ↦ if k = Fin.last n then (u : K) else 1)
    (Fin.last n) (Fin.last n) = (u : K)
  simp)

private abbrev borelUnip (K : Type) [Field K] (n : ℕ) : Subgroup (borelKer K n) :=
  (lastDiagHom K n).ker

private def borelUnipEquiv (K : Type) [Field K] (n : ℕ) :
    borelUnip K n ≃* Multiplicative (Fin n → K) where
  toFun g := Multiplicative.ofAdd fun i ↦ g.1.1.1.1 i.castSucc (Fin.last n)
  invFun v :=
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (v.toAdd i')
          (fun j' ↦ (1 : Matrix (Fin n) (Fin n) K) i' j') j) i
    have hUT : M.IsUpperTriangular := fun i j ↦ by
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
        intro hji
      · exact absurd hji (lt_irrefl _)
      · simp [M]
      · exact absurd hji (not_lt.mpr (Fin.le_last _))
      · have hji' : j' < i' := by simpa using hji
        simp [M, Matrix.one_apply, ne_of_gt hji']
    have hdet : IsUnit M.det := by
      rw [Matrix.det_of_isUpperTriangular hUT]
      refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      refine Fin.lastCases (by simp [M]) (fun i' ↦ by simp [M]) i
    ⟨⟨⟨Matrix.GeneralLinearGroup.mk'' M hdet, fun i j hji ↦ hUT hji⟩,
      Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
        change M i.castSucc j.castSucc = (1 : Matrix (Fin n) (Fin n) K) i j
        simp [M]))⟩,
      Units.ext (by change M (Fin.last n) (Fin.last n) = 1; simp [M])⟩
  left_inv g := Subtype.ext (Subtype.ext (Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
    have htop : ∀ a b : Fin n, g.1.1.1.1 a.castSucc b.castSucc =
        (1 : Matrix (Fin n) (Fin n) K) a b := fun a b ↦
      congrFun (congrFun (congrArg (fun x : borelSubgroup K n ↦ x.1.1) g.1.2) a) b
    have hbot : g.1.1.1.1 (Fin.last n) (Fin.last n) = 1 :=
      congrArg Units.val g.2
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simpa using hbot.symm
    · simpa using (g.1.1.2 (Fin.last n) j'.castSucc (Fin.castSucc_lt_last j')).symm
    · simp
    · simpa using (htop i' j').symm))))
  right_inv v := by
    apply Multiplicative.toAdd.injective; ext i; simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective; ext i
    change (a.1.1.1.1 * b.1.1.1.1) i.castSucc (Fin.last n) =
      a.1.1.1.1 i.castSucc (Fin.last n) + b.1.1.1.1 i.castSucc (Fin.last n)
    have ha_top : ∀ j : Fin n, a.1.1.1.1 i.castSucc j.castSucc =
        (1 : Matrix (Fin n) (Fin n) K) i j := fun j ↦
      congrFun (congrFun (congrArg (fun x : borelSubgroup K n ↦ x.1.1) a.1.2) i) j
    have hb_bot : b.1.1.1.1 (Fin.last n) (Fin.last n) = 1 := congrArg Units.val b.2
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hb_bot, mul_one]
    have hsum : ∑ k : Fin n, a.1.1.1.1 i.castSucc k.castSucc * b.1.1.1.1 k.castSucc (Fin.last n) =
        b.1.1.1.1 i.castSucc (Fin.last n) := by
      simp only [ha_top, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [hsum, add_comm]

private lemma borelUnipEquiv_conj (K : Type) [Field K] (n : ℕ) (u : Kˣ) (x : borelUnip K n) :
    borelUnipEquiv K n (normalConjHom (borelUnip K n) (lastDiagSection K n u) x) =
      unitsScaleMulAut K u (borelUnipEquiv K n x) := by
  apply Multiplicative.toAdd.injective; ext i
  let s := lastDiagSection K n u
  have hs_inv : s⁻¹ = lastDiagSection K n u⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext; apply Subtype.ext; apply Units.ext; ext a b
    dsimp only [s, lastDiagSection, lastDiagGL]
    simp only [Subgroup.coe_mul, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hab : a = b
    · subst hab; by_cases ha : a = Fin.last n <;> simp [ha]
    · simp [hab]
  have hcoe : (normalConjHom (borelUnip K n) s x).1 = s⁻¹ * x.1 * s :=
    coe_normalConjHom_apply (borelUnip K n) s x
  rw [unitsScaleMulAut_apply]
  change (normalConjHom (borelUnip K n) s x).1.1.1.1 i.castSucc (Fin.last n) =
    (u : K) * x.1.1.1.1 i.castSucc (Fin.last n)
  rw [hcoe]
  change (s⁻¹.1.1.1 * x.1.1.1.1 * s.1.1.1) i.castSucc (Fin.last n) =
    (u : K) * x.1.1.1.1 i.castSucc (Fin.last n)
  rw [hs_inv, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hs_col : ∀ k : Fin n, s.1.1.1 k.castSucc (Fin.last n) = 0 := fun k ↦ by
    change Matrix.diagonal _ k.castSucc (Fin.last n) = 0
    simp
  have hs_last : s.1.1.1 (Fin.last n) (Fin.last n) = (u : K) :=
    congrArg Units.val (lastDiagHom_section K n u)
  simp only [hs_col, mul_zero, Finset.sum_const_zero, zero_add, hs_last, Matrix.mul_apply,
    Fin.sum_univ_castSucc]
  have hsi_row : ∀ k : Fin n, (lastDiagSection K n u⁻¹).1.1.1 i.castSucc k.castSucc =
      (1 : Matrix (Fin n) (Fin n) K) i k := fun k ↦ by
    change Matrix.diagonal (fun t : Fin (n + 1) ↦ if t = Fin.last n then ((u⁻¹ : Kˣ) : K) else 1)
      i.castSucc k.castSucc = (1 : Matrix (Fin n) (Fin n) K) i k
    by_cases hik : i = k
    · subst hik; simp [Fin.castSucc_ne_last]
    · simp [Matrix.diagonal_apply_ne _ (fun h ↦ hik (Fin.castSucc_inj.mp h)),
        Matrix.one_apply_ne hik]
  have hsi_last : (lastDiagSection K n u⁻¹).1.1.1 i.castSucc (Fin.last n) = 0 := by
    change Matrix.diagonal _ i.castSucc (Fin.last n) = 0
    simp
  simp only [hsi_row, hsi_last, zero_mul, add_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma subsingleton_groupCohomology_borelKer {p d n j : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ d) (hj1 : 1 ≤ j) (hj2 : j < d * (p - 1)) :
    Subsingleton (groupCohomology (Rep.trivial (ZMod p) (borelKer K n) (ZMod p)) j) := by
  classical
  have hp : p.Prime := Fact.out
  let N := borelUnip K n
  have hsurj : Function.Surjective (lastDiagHom K n) :=
    fun u ↦ ⟨lastDiagSection K n u, lastDiagHom_section K n u⟩
  let eQ : (borelKer K n ⧸ N) ≃* Kˣ := QuotientGroup.quotientKerEquivOfSurjective _ hsurj
  have _ : Finite (borelKer K n ⧸ N) := Finite.of_equiv Kˣ eQ.symm.toEquiv
  have _ : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hidx : N.index = p ^ d - 1 := by
    rw [Subgroup.index, Nat.card_congr eQ.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  have hu : IsUnit (N.index : ZMod p) := by
    rw [isUnit_iff_ne_zero, hidx]
    have hd_pos : 0 < d := by
      by_contra h0; have hd0 : d = 0 := by omega
      rw [hd0, zero_mul] at hj2; omega
    intro h0
    have hdvd : p ∣ p ^ d - 1 := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hsub := Nat.dvd_sub (dvd_pow_self p hd_pos.ne') hdvd
    rw [Nat.sub_sub_self (Nat.one_le_pow d p hp.pos)] at hsub
    exact hp.not_dvd_one hsub
  let A := Rep.trivial (ZMod p) (borelKer K n) (ZMod p)
  refine subsingleton_iff.mpr fun a b ↦ ?_
  suffices h0 : ∀ x : groupCohomology A j, x = 0 from (h0 a).trans (h0 b).symm
  intro x
  have hmem : groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) j x ∈
      conjInvariants A N j := by
    rw [← stableSubmodule_eq_conjInvariants_of_normal N A j]
    exact res_mem_stableSubmodule N A j x
  let V := Multiplicative (Fin n → K)
  let φU : Rep.res (borelUnipEquiv K n).symm.toMonoidHom (Rep.res N.subtype A) ⟶
      Rep.trivial (ZMod p) V (ZMod p) := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let ψU : Rep.res (borelUnipEquiv K n).toMonoidHom (Rep.trivial (ZMod p) V (ZMod p)) ⟶
      Rep.res N.subtype A := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let fU := groupCohomology.map (borelUnipEquiv K n).symm.toMonoidHom φU j
  let gU := groupCohomology.map (borelUnipEquiv K n).toMonoidHom ψU j
  have hfg : fU ≫ gU = 𝟙 (groupCohomology (Rep.res N.subtype A) j) := by
    dsimp only [fU, gU]
    rw [← groupCohomology.map_comp]
    have hidN : (borelUnipEquiv K n).symm.toMonoidHom.comp (borelUnipEquiv K n).toMonoidHom =
        MonoidHom.id N := MonoidHom.ext fun y ↦ (borelUnipEquiv K n).symm_apply_apply y
    exact (groupCohomology.map_congr hidN (LinearMap.ext fun _ ↦ rfl) j).trans
      (groupCohomology.map_id j)
  have hinvV : ∀ u : Kˣ, groupCohomology.map (unitsScaleMulAut K u)
      (𝟙 (Rep.trivial (ZMod p) V (ZMod p))) j
      (fU (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) j x)) =
      fU (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) j x) := fun u ↦ by
    have hconj := (mem_conjInvariants_iff A N j _).mp hmem (lastDiagSection K n u)
    have hcomm : (borelUnipEquiv K n).symm.toMonoidHom.comp (unitsScaleMulAut K u) =
        (normalConjHom N (lastDiagSection K n u)).comp (borelUnipEquiv K n).symm.toMonoidHom :=
      MonoidHom.ext fun v ↦ (borelUnipEquiv K n).injective (by
        dsimp only [N]
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, borelUnipEquiv_conj,
          MulEquiv.apply_symm_apply])
    let idScale : Rep.res (unitsScaleMulAut K u) (Rep.trivial (ZMod p) V (ZMod p)) ⟶
        Rep.trivial (ZMod p) V (ZMod p) := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
    have hidScale : idScale = (𝟙 (Rep.trivial (ZMod p) V (ZMod p)) :
        Rep.res (unitsScaleMulAut K u) (Rep.trivial (ZMod p) V (ZMod p)) ⟶
          Rep.trivial (ZMod p) V (ZMod p)) :=
      Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
    have hmapL : fU ≫ groupCohomology.map (unitsScaleMulAut K u) idScale j =
        conjActMap A N (lastDiagSection K n u) j ≫ fU := by
      dsimp only [fU]
      rw [conjActMap_def, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
      exact groupCohomology.map_congr hcomm
        (LinearMap.ext fun a ↦ by simp [A, φU, idScale]) j
    rw [hidScale] at hmapL
    have hev := ConcreteCategory.congr_hom hmapL
      (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) j x)
    exact hev.trans (congrArg (fun z ↦ fU z) hconj)
  have hzeroV := eq_zero_of_units_invariant_elemAbelian K hcard hj1 hj2 _ hinvV
  have hres0 : groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) j x = 0 := by
    have h1 := ConcreteCategory.congr_hom hfg
      (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) j x)
    have h2 : gU (fU (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) j x)) =
        groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) j x :=
      (ConcreteCategory.comp_apply fU gU _).symm.trans (h1.trans (ConcreteCategory.id_apply _))
    exact h2.symm.trans ((congrArg (fun z ↦ gU z) hzeroV).trans gU.hom.map_zero)
  have hcor := TauCeti.groupCohomology.map_subtype_id_comp_corestriction_apply N A j x
  rw [hres0, map_zero, ← Nat.cast_smul_eq_nsmul (ZMod p)] at hcor
  have hmul := congrArg (((hu.unit⁻¹ : (ZMod p)ˣ) : ZMod p) • ·) hcor.symm
  have hinv_one : ((hu.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (N.index : ZMod p) = 1 :=
    (congrArg (((hu.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * ·) hu.unit_spec.symm).trans
      (Units.inv_mul hu.unit)
  rw [smul_smul, hinv_one, one_smul, smul_zero] at hmul
  exact hmul

private lemma subsingleton_groupCohomology_borel {p d : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ d) (n : ℕ) :
    ∀ j : ℕ, 1 ≤ j → j < d * (p - 1) →
      Subsingleton (groupCohomology (Rep.trivial (ZMod p) (borelSubgroup K n) (ZMod p)) j) := by
  induction n with
  | zero =>
    intro j hj1 _
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    let e0 : borelSubgroup K 0 ≃* PUnit :=
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ 1
        left_inv := fun g ↦ Subtype.ext (Units.ext (Matrix.ext fun i ↦ Fin.elim0 i))
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let iso0 := groupCohomology.mapIso (A := Rep.trivial (ZMod p) PUnit (ZMod p))
      (B := Rep.trivial (ZMod p) (borelSubgroup K 0) (ZMod p)) e0 (LinearEquiv.refl _ _)
      (fun _ ↦ rfl) (r + 1)
    have _ := TorusKunnethBase.subsingleton_groupCohomology_punit (ZMod p) r
    exact (ConcreteCategory.bijective_of_isIso iso0.hom).1.subsingleton
  | succ n ih =>
    intro j hj1 hj2
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    let A := Rep.trivial (ZMod p) (borelSubgroup K (n + 1)) (ZMod p)
    let S := borelKer K n
    have hvan : ∀ i ≤ r, Limits.IsZero (groupCohomology (Rep.res S.subtype A) (i + 1)) :=
      fun i hi ↦ by
        have _ : Subsingleton (groupCohomology (Rep.trivial (ZMod p) S (ZMod p)) (i + 1)) :=
          subsingleton_groupCohomology_borelKer K hcard (by omega) (by omega)
        let isoS := groupCohomology.mapIso (A := Rep.res S.subtype A)
          (B := Rep.trivial (ZMod p) S (ZMod p)) (MulEquiv.refl S) (LinearEquiv.refl _ _)
          (fun _ ↦ rfl) (i + 1)
        have _ : Subsingleton (groupCohomology (Rep.res S.subtype A) (i + 1)) :=
          (ConcreteCategory.bijective_of_isIso isoS.inv).1.subsingleton
        exact ModuleCat.isZero_of_subsingleton _
    have _ : IsIso (HInfRes A S (r + 1)).f :=
      TauCeti.groupCohomology.isIso_HInfRes_f A r hvan
    let eQ : (borelSubgroup K (n + 1) ⧸ S) ≃* borelSubgroup K n :=
      QuotientGroup.quotientKerEquivOfSurjective (borelProj K n) (borelProj_surjective K n)
    have hinv_eq : (A.quotientToInvariants S).V ≃ₗ[ZMod p] ZMod p :=
      { toFun := fun x ↦ x.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨c, fun _ ↦ rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let isoQ := groupCohomology.mapIso (A := Rep.trivial (ZMod p) (borelSubgroup K n) (ZMod p))
      (B := A.quotientToInvariants S) eQ hinv_eq
      (fun g ↦ LinearMap.ext fun x ↦ Quotient.inductionOn' g fun _ ↦ rfl) (r + 1)
    have _ := ih (r + 1) (by omega) hj2
    have _ : Subsingleton (HInfRes A S (r + 1)).X₁ :=
      (ConcreteCategory.bijective_of_isIso isoQ.hom).1.subsingleton
    exact (ConcreteCategory.bijective_of_isIso (asIso (HInfRes A S (r + 1)).f).inv).1.subsingleton

/-- **Mod-`p` Cohomology Vanishing for `GL_n(K)`**: for a finite field `K` of order `p ^ d` and
every `n : ℕ`, `H^j(GL_n(K), 𝔽_p) = 0` for all `1 ≤ j < d * (p - 1)`
(`\label{thm:sct-bgv-gln}`). -/
theorem subsingleton_groupCohomology_GL_modP {p d n j : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ d) (hj1 : 1 ≤ j) (hj2 : j < d * (p - 1)) :
    Subsingleton (groupCohomology (Rep.trivial (ZMod p) (GL (Fin n) K) (ZMod p)) j) := by
  have hcop := coprime_char_index_borelSubgroup (p := p) K n
  have _ := subsingleton_groupCohomology_borel K hcard n j hj1 hj2
  have hinj := TauCeti.groupCohomology.map_subtype_injective_of_coprime (borelSubgroup K n)
    (A := Rep.trivial (ZMod p) (GL (Fin n) K) (ZMod p)) (m := p)
    (fun x ↦ by rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul])
    hcop.symm j
  let isoB := groupCohomology.mapIso
    (A := Rep.res (borelSubgroup K n).subtype (Rep.trivial (ZMod p) (GL (Fin n) K) (ZMod p)))
    (B := Rep.trivial (ZMod p) (borelSubgroup K n) (ZMod p))
    (MulEquiv.refl _) (LinearEquiv.refl _ _) (fun _ ↦ rfl) j
  have _ : Subsingleton (groupCohomology
      (Rep.res (borelSubgroup K n).subtype (Rep.trivial (ZMod p) (GL (Fin n) K) (ZMod p))) j) :=
    (ConcreteCategory.bijective_of_isIso isoB.inv).1.subsingleton
  exact hinj.subsingleton

/-- **Mod-`p` Singular Homology Vanishing for `B(GL_n(K))`**: for a finite field `K` of order
`p ^ d` and every `n : ℕ`, `H_j(B(GL_n(K)); 𝔽_p) = 0` for all `1 ≤ j < d * (p - 1)`
(`\label{thm:sct-bgv-gln}`). -/
theorem subsingleton_singularHomology_bglFin_modP {p d n j : ℕ} [Fact p.Prime]
    (K : Type) [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ d) (hj1 : 1 ≤ j) (hj2 : j < d * (p - 1)) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} (ZMod p)) j).obj
      (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of (classifyingSpace (GL (Fin n) K)))) := by
  have _ := subsingleton_groupCohomology_GL_modP (n := n) K hcard hj1 hj2
  let eC := classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod p) (GL (Fin n) K)
    (ZMod p) j
  let eD := TopCat.singularCohomologyDualEquiv (k := ZMod p)
    (TopCat.of (classifyingSpace (GL (Fin n) K))) j
  have hDual : Subsingleton (Module.Dual (ZMod p) (((singularHomologyFunctor
      (ModuleCat.{0} (ZMod p)) j).obj (ModuleCat.of (ZMod p) (ZMod p))).obj
      (TopCat.of (classifyingSpace (GL (Fin n) K))))) :=
    ((ConcreteCategory.bijective_of_isIso eC.hom).1.comp eD.symm.injective).subsingleton
  refine subsingleton_iff.mpr fun a b ↦ ?_
  by_contra hne
  let M := ((singularHomologyFunctor (ModuleCat.{0} (ZMod p)) j).obj
    (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of (classifyingSpace (GL (Fin n) K)))
  let bM := Module.Basis.ofVectorSpace (ZMod p) M
  have hrepr : bM.repr (a - b) ≠ 0 :=
    fun h0 ↦ hne (sub_eq_zero.mp (bM.repr.injective (h0.trans (map_zero _).symm)))
  obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrepr
  have hη : bM.coord idx (a - b) ≠ 0 := hidx
  exact hη (by rw [hDual.elim (bM.coord idx) 0]; rfl)

end GlModPVanishing

/-! ### 3. Concrete Examples and Sharpness -/

section GroundAndSharpness

/-- Concrete vanishing instance for `coprime_char_index_borelSubgroup`,
`subsingleton_groupCohomology_GL_modP`, and `subsingleton_singularHomology_bglFin_modP` on
`GL_2(𝔽_5)` in degree `3` (`\label{prop:sct-bgv-ground}`). -/
theorem ground_borelGlVanish :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    Nat.Coprime 5 (borelSubgroup (ZMod 5) 2).index ∧
      Subsingleton (groupCohomology (Rep.trivial (ZMod 5) (GL (Fin 2) (ZMod 5)) (ZMod 5)) 3) ∧
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} (ZMod 5)) 3).obj
        (ModuleCat.of (ZMod 5) (ZMod 5))).obj
        (TopCat.of (classifyingSpace (GL (Fin 2) (ZMod 5))))) := by
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨coprime_char_index_borelSubgroup (p := 5) (ZMod 5) 2,
    subsingleton_groupCohomology_GL_modP (p := 5) (d := 1) (ZMod 5) (by simp) (by omega) (by omega),
    subsingleton_singularHomology_bglFin_modP (p := 5) (d := 1) (ZMod 5) (by simp) (by omega)
      (by omega)⟩

private def gl2ZMod2Sign (a b c d : ZMod 2) : ZMod 2 :=
  (a + d + 1) * (b + c + b * c)

/-- Sharpness of the degree bound `j < d * (p - 1)` at `p = 2`, `d = 1`, `j = 1`:
`H^1(GL_2(𝔽_2), 𝔽_2)` is nontrivial (`\label{prop:sct-bgv-ground}`). -/
theorem nontrivial_groupCohomology_GL2_ZMod2 :
    Nontrivial (groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 2)) (ZMod 2)) 1) := by
  have hmul_aux : ∀ a00 a01 a10 a11 : ZMod 2, a00 * a11 - a01 * a10 ≠ 0 →
      ∀ b00 b01 b10 b11 : ZMod 2, b00 * b11 - b01 * b10 ≠ 0 →
      gl2ZMod2Sign (a00 * b00 + a01 * b10) (a00 * b01 + a01 * b11)
        (a10 * b00 + a11 * b10) (a10 * b01 + a11 * b11) =
      gl2ZMod2Sign a00 a01 a10 a11 + gl2ZMod2Sign b00 b01 b10 b11 := by
    decide
  let φ : GL (Fin 2) (ZMod 2) → ZMod 2 :=
    fun g ↦ gl2ZMod2Sign (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1)
  let z : cocycles₁ (Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 2)) (ZMod 2)) :=
    ⟨φ, (mem_cocycles₁_iff _).mpr fun a b ↦ by
      simp only [Representation.trivial_apply]
      have ha : a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0 ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det a.1).mp a.isUnit |>.ne_zero
        simpa [Matrix.det_fin_two] using this
      have hb : b.1 0 0 * b.1 1 1 - b.1 0 1 * b.1 1 0 ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det b.1).mp b.isUnit |>.ne_zero
        simpa [Matrix.det_fin_two] using this
      have h00 : (a * b).1 0 0 = a.1 0 0 * b.1 0 0 + a.1 0 1 * b.1 1 0 := by
        change (a.1 * b.1) 0 0 = _; rw [Matrix.mul_apply, Fin.sum_univ_two]
      have h01 : (a * b).1 0 1 = a.1 0 0 * b.1 0 1 + a.1 0 1 * b.1 1 1 := by
        change (a.1 * b.1) 0 1 = _; rw [Matrix.mul_apply, Fin.sum_univ_two]
      have h10 : (a * b).1 1 0 = a.1 1 0 * b.1 0 0 + a.1 1 1 * b.1 1 0 := by
        change (a.1 * b.1) 1 0 = _; rw [Matrix.mul_apply, Fin.sum_univ_two]
      have h11 : (a * b).1 1 1 = a.1 1 0 * b.1 0 1 + a.1 1 1 * b.1 1 1 := by
        change (a.1 * b.1) 1 1 = _; rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hadd : φ (a * b) = φ a + φ b := by
        dsimp only [φ]
        rw [h00, h01, h10, h11]
        exact hmul_aux _ _ _ _ ha _ _ _ _ hb
      rw [hadd]
      ring⟩
  let S : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hSS : S * S = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    dsimp only [S, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> decide
  let s : GL (Fin 2) (ZMod 2) := ⟨S, S, hSS, hSS⟩
  have hs : φ s = 1 := by
    change gl2ZMod2Sign (S 0 0) (S 0 1) (S 1 0) (S 1 1) = 1
    dsimp only [S, Matrix.of_apply]
    decide
  refine ⟨⟨H1π _ z, 0, fun h0 ↦ ?_⟩⟩
  rw [H1π_eq_zero_iff] at h0
  obtain ⟨c, hc⟩ := h0
  have hval := congrFun hc s
  have hd0 : (d₀₁ (Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 2)) (ZMod 2))).hom c s = 0 := by
    change c - c = 0; exact sub_self c
  rw [hd0] at hval
  change 0 = φ s at hval
  rw [hs] at hval
  exact one_ne_zero hval.symm

/-- Necessity of matching characteristic (`ℓ ≠ p`): for `K = ZMod 3` (`p = 3`) and `ℓ = 2 ≠ 3`,
`H^1(GL_1(𝔽_3), 𝔽_2)` is nontrivial (`\label{prop:sct-bgv-ground}`). -/
theorem sharpness_borelGlVanish :
    Nontrivial (groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 1) (ZMod 3)) (ZMod 2)) 1) := by
  let φ : GL (Fin 1) (ZMod 3) → ZMod 2 := fun g ↦ if g.1 0 0 = 1 then 0 else 1
  let z : cocycles₁ (Rep.trivial (ZMod 2) (GL (Fin 1) (ZMod 3)) (ZMod 2)) :=
    ⟨φ, (mem_cocycles₁_iff _).mpr fun a b ↦ by
      simp only [Representation.trivial_apply, φ]
      have ha : a.1 0 0 ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det a.1).mp a.isUnit |>.ne_zero
        simpa [Matrix.det_fin_one] using this
      have hb : b.1 0 0 ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det b.1).mp b.isUnit |>.ne_zero
        simpa [Matrix.det_fin_one] using this
      have hmul : (a * b).1 0 0 = a.1 0 0 * b.1 0 0 := by
        change (a.1 * b.1) 0 0 = a.1 0 0 * b.1 0 0
        simp [Matrix.mul_apply]
      rw [hmul]
      generalize a.1 0 0 = x at ha ⊢
      generalize b.1 0 0 = y at hb ⊢
      fin_cases x <;> fin_cases y <;> first | exact absurd rfl ha | exact absurd rfl hb | decide⟩
  refine ⟨⟨H1π _ z, 0, fun h0 ↦ ?_⟩⟩
  rw [H1π_eq_zero_iff] at h0
  obtain ⟨c, hc⟩ := h0
  have hval := congrFun hc (GeneralLinearGroup.scalar (Fin 1) (-1 : (ZMod 3)ˣ))
  have hneg : φ (GeneralLinearGroup.scalar (Fin 1) (-1 : (ZMod 3)ˣ)) = 1 := by
    change (if (-1 : ZMod 3) = 1 then (0 : ZMod 2) else 1) = 1; decide
  have hd0 : (d₀₁ (Rep.trivial (ZMod 2) (GL (Fin 1) (ZMod 3)) (ZMod 2))).hom c
      (GeneralLinearGroup.scalar (Fin 1) (-1 : (ZMod 3)ˣ)) = 0 := by
    change c - c = 0; exact sub_self c
  rw [hd0] at hval
  change 0 = φ (GeneralLinearGroup.scalar (Fin 1) (-1 : (ZMod 3)ˣ)) at hval
  rw [hneg] at hval
  exact one_ne_zero hval.symm

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.BorelGlVanish
