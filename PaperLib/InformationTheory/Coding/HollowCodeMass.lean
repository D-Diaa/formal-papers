/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.EuclideanHull
public import PaperLib.InformationTheory.Coding.LCDCodeMass

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Li–Shi–Ling Mass Formulas for Hollow Linear Codes

Over a finite field $K$ of odd order $q = |K|$ with quadratic character $\eta$ and
$\varepsilon = \eta(-1)$, this module formalizes the one-step hull-extension double-counting
recurrence (`Submodule.natCard_typedHollow_succ_mul_eq`) and the exact Li–Shi–Ling (2025)
closed-form mass formulas for $k$-dimensional $h$-hollow linear codes in $K^\iota$ of length
$n = |\iota|$, both refined by Euclidean square class $\chi \in \{1, -1\}$
(`Submodule.hollowTypedMass`) and summed over both square classes (`Submodule.hollowMass`), together
with an exact ternary self-dual count witness, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Submodule.hullMassFactor`: product factor $C_\ell(q, n, t, h)$.
* `Submodule.hollowTypedMass`: closed-form count of $k$-dimensional $h$-hollow codes of Euclidean
  square class $\chi \in \{1, -1\}$.
* `Submodule.hollowMass`: closed-form total count of $k$-dimensional $h$-hollow codes.

## Main results

* `Submodule.natCard_typedHollow_succ_mul_eq`: Li–Shi–Ling one-step hull-extension recurrence.
* `Submodule.hullMassFactor_def`, `Submodule.hullMassFactor_zero`: definitional expansion and
  empty-product simplification of `Submodule.hullMassFactor`.
* `Submodule.hollowTypedMass_def`, `Submodule.hollowTypedMass_zero_hull`: definitional expansion
  and $h = 0$ reduction of `Submodule.hollowTypedMass` to `Submodule.lcdTypedMass`.
* `Submodule.hollowMass_def`, `Submodule.hollowMass_zero_zero_zero`: definitional expansion and
  zero-parameter normalization of `Submodule.hollowMass`.
* `Submodule.hollowTypedMass_pos_add_neg`: algebraic sum identity
  `hollowTypedMass q ε n k h 1 + hollowTypedMass q ε n k h (-1) = hollowMass q ε n k h`.
* `Submodule.natCard_finrank_hull_and_squareClass_eq`: Li–Shi–Ling typed hollow mass formula.
* `Submodule.natCard_finrank_hull_eq`: Li–Shi–Ling total hollow mass formula.
* `Submodule.natCard_isSelfDual_zmod_three_fin_four`: concrete ternary self-dual enumeration
  witness.

## References

* S. Li, M. Shi, and S. Ling, *A mass formula for linear codes with prescribed hull dimension and
  related classification*, IEEE Trans. Inform. Theory **71** (2025), no. 1, 273–286,
  doi:10.1109/tit.2024.3425058.
* S. Li and M. Shi, *Characterization and classification of binary linear codes with various hull
  dimensions from an improved mass formula*, IEEE Trans. Inform. Theory **70** (2023), no. 5,
  3357–3372, doi:10.1109/tit.2023.3298379.
* C. Carlet, S. Mesnager, C. Tang, and Y. Qi, *New characterization and parametrization of LCD
  codes*, IEEE Trans. Inform. Theory **65** (2019), no. 1, 39–49, doi:10.1109/tit.2018.2829873.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, 1977, doi:10.1016/s0924-6509(08)x7030-8,
  ISBN 0-444-85193-3.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, ISBN 978-0-521-78280-7.

## Tags

coding theory, linear codes, Euclidean hull, mass formula, LCD codes, self-dual codes
-/

public section

noncomputable section

open scoped Matrix

namespace Submodule

section HollowMassFormula

private lemma pow_three_le_q_pow {q : ℕ} (hq : 3 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℚ) ≤ (q : ℚ) ^ m := by
  have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  calc (3 : ℚ) = (3 : ℚ) ^ 1 := (pow_one 3).symm
    _ ≤ (q : ℚ) ^ 1 := pow_le_pow_left₀ (by norm_num) hq3 1
    _ ≤ (q : ℚ) ^ m := pow_le_pow_right₀ (by linarith) hm

private lemma sign_pow_sq_one {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (j : ℕ) :
    ((ε : ℚ) ^ j) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; rcases hε with rfl | rfl <;> norm_num

private lemma sign_pow_pm_one {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (j : ℕ) :
    (ε : ℚ) ^ j = 1 ∨ (ε : ℚ) ^ j = -1 := sq_eq_one_iff.mp (sign_pow_sq_one hε j)

private lemma q_pow_add_sign_ne_zero {q m : ℕ} {s : ℚ} (hq : 3 ≤ q) (hm : 1 ≤ m)
    (hs : s = 1 ∨ s = -1) : (q : ℚ) ^ m + s ≠ 0 := by
  have hqm := pow_three_le_q_pow hq hm
  rcases hs with rfl | rfl <;> linarith

private lemma pow_add_div_two_eq {α : Type*} [CommMonoid α] {q : α} {a b c : ℕ}
    (h : a + b = c) : q ^ a * q ^ b = q ^ c := by rw [← pow_add, h]

/-- **Li–Shi–Ling Hull-Extension Step Identity** ([LSL25, Prop. 2 & Thm. 5]): double-counting pairs
$(C, y)$ with $y \in C^\perp \setminus \mathrm{Hull}(C)$ isotropic yields the exact one-step
recurrence linking codes of parameters $(k, h, \chi)$ to $(k + 1, h + 1, \chi)$. -/
theorem natCard_typedHollow_succ_mul_eq {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] {k h : ℕ} (hhk : h ≤ k) {χ : ℤ} :
    (Nat.card {C : Submodule K (ι → K) //
        Module.finrank K C = k + 1 ∧ Module.finrank K C.euclideanHull = h + 1 ∧
          C.euclideanSquareClass = χ} : ℤ) *
        (((Nat.card K : ℤ) ^ (h + 1) - 1) * (Nat.card K : ℤ) ^ k) =
      (Nat.card {C : Submodule K (ι → K) //
          Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h ∧
            C.euclideanSquareClass = χ} : ℤ) *
        ((Nat.card K : ℤ) ^ h *
          lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
            (χ * quadraticChar K (-1) ^ h) (Fintype.card ι - k - h)) := by
  classical
  let S₀ := {C : Submodule K (ι → K) //
    Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h ∧ C.euclideanSquareClass = χ}
  let S₁ := {C : Submodule K (ι → K) //
    Module.finrank K C = k + 1 ∧ Module.finrank K C.euclideanHull = h + 1 ∧
      C.euclideanSquareClass = χ}
  let L := Σ C : S₀,
    {y : ι → K // y ∈ C.1.euclideanDual ∧ y ⬝ᵥ y = 0 ∧ y ∉ C.1.euclideanHull}
  let R := Σ C' : S₁, Σ C : {C : Submodule K (ι → K) //
      C ≤ C'.1 ∧ Module.finrank K C = k ∧ Module.finrank K ↥(C ⊓ C'.1.euclideanHull) = h},
    {y : ι → K // y ∈ C'.1.euclideanHull ∧ y ∉ C.1}
  -- Step 1: Construct the double-counting bijection between `L` and `R`.
  have hLR : L ≃ R :=
    { toFun := fun ⟨⟨C, hCk, hCh, hCχ⟩, ⟨y, hyCd, hyy, hyH⟩⟩ ↦
        have hyC : y ∉ C := fun h ↦ hyH (mem_euclideanHull.mpr ⟨h, hyCd⟩)
        have hC'hull : (C ⊔ K ∙ y).euclideanHull = C.euclideanHull ⊔ K ∙ y :=
          euclideanHull_sup_span_singleton hyCd hyy
        have hinf : C ⊓ (C ⊔ K ∙ y).euclideanHull = C.euclideanHull := by
          rw [hC'hull]; refine le_antisymm ?_ (le_inf C.euclideanHull_le_self le_sup_left)
          rintro x ⟨hxC, hx_sup⟩
          obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup.mp hx_sup
          obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
          have ha0 : a = 0 := by
            by_contra ha
            have hay : a • y ∈ C := by simpa using sub_mem hxC (C.euclideanHull_le_self hu)
            exact hyC (by simpa [smul_smul, inv_mul_cancel₀ ha] using smul_mem C a⁻¹ hay)
          simpa [ha0] using hu
        ⟨⟨C ⊔ K ∙ y, by rw [Submodule.finrank_sup_span_singleton hyC, hCk],
            by rw [hC'hull, Submodule.finrank_sup_span_singleton hyH, hCh],
            (euclideanSquareClass_sup_span_singleton hyCd hyy hyH).trans hCχ⟩,
          ⟨C, le_sup_left, hCk, by rw [hinf, hCh]⟩,
          ⟨y, hC'hull.symm ▸ mem_sup_right (mem_span_singleton_self y), hyC⟩⟩
      invFun := fun ⟨⟨C', hC'k, hC'h, hC'χ⟩, ⟨C, hCC', hCk, hinfdim⟩, ⟨y, hyH', hyC⟩⟩ ↦
        have hyCd : y ∈ C.euclideanDual :=
          euclideanDual_antitone hCC' (mem_euclideanHull.mp hyH').2
        have hyy : y ⬝ᵥ y = 0 :=
          mem_euclideanDual.mp (mem_euclideanHull.mp hyH').2 y (mem_euclideanHull.mp hyH').1
        have hsup : C ⊔ K ∙ y = C' := Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hCC'
          (C'.euclideanHull_le_self hyH') hyC (by omega)
        have hChull_eq : C.euclideanHull = C ⊓ C'.euclideanHull := by
          have h1 := euclideanHull_sup_span_singleton hyCd hyy; rw [hsup] at h1
          refine le_antisymm (by rw [h1]; exact le_inf C.euclideanHull_le_self le_sup_left) ?_
          intro x ⟨hxC, hxH'⟩
          exact mem_euclideanHull.mpr
            ⟨hxC, euclideanDual_antitone hCC' (mem_euclideanHull.mp hxH').2⟩
        have hyH : y ∉ C.euclideanHull := fun h ↦ hyC (C.euclideanHull_le_self h)
        ⟨⟨C, hCk, by rw [hChull_eq, hinfdim],
            by rw [← euclideanSquareClass_sup_span_singleton hyCd hyy hyH, hsup, hC'χ]⟩,
          ⟨y, hyCd, hyy, hyH⟩⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨C', hC'k, hC'h, hC'χ⟩, ⟨C, hCC', hCk, hinfdim⟩, ⟨y, hyH', hyC⟩⟩ ↦ by
        have hsup : C ⊔ K ∙ y = C' := Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hCC'
          (C'.euclideanHull_le_self hyH') hyC (by omega)
        refine Sigma.ext (Subtype.ext hsup) ?_; subst hsup; rfl }
  have : Fintype S₀ := Fintype.ofFinite S₀
  have : Fintype S₁ := Fintype.ofFinite S₁
  -- Step 2: Count `L` by summing isotropic non-hull vectors in `C.euclideanDual` over `C : S₀`.
  have hcardL : (Nat.card L : ℤ) = (Nat.card S₀ : ℤ) *
      ((Nat.card K : ℤ) ^ h *
        lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
          (χ * quadraticChar K (-1) ^ h) (Fintype.card ι - k - h)) := by
    rw [Nat.card_sigma, Nat.cast_sum]
    have hfib : ∀ C : S₀,
        (Nat.card {y : ι → K // y ∈ C.1.euclideanDual ∧ y ⬝ᵥ y = 0 ∧ y ∉ C.1.euclideanHull} : ℤ) =
          (Nat.card K : ℤ) ^ h *
            lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
              (χ * quadraticChar K (-1) ^ h) (Fintype.card ι - k - h) := fun C ↦ by
      have h := natCard_selfOrthogonal_diff_euclideanHull C.1.euclideanDual
      have hdim_d : Module.finrank K C.1.euclideanDual = Fintype.card ι - k := by
        have := C.1.finrank_add_finrank_euclideanDual; rw [C.2.1] at this; omega
      rwa [euclideanHull_euclideanDual, euclideanSquareClass_euclideanDual, C.2.2.1, C.2.2.2,
        hdim_d] at h
    rw [Finset.sum_congr rfl fun C _ ↦ hfib C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]
  -- Step 3: Count `R` by summing `Tsub` subcodes and hull complements over `C' : S₁`.
  have hcardR : (Nat.card R : ℤ) = (Nat.card S₁ : ℤ) *
      (((Nat.card K : ℤ) ^ (h + 1) - 1) * (Nat.card K : ℤ) ^ k) := by
    rw [Nat.card_sigma, Nat.cast_sum]
    have hfib1 : ∀ C' : S₁,
        (Nat.card (Σ C : {C : Submodule K (ι → K) //
            C ≤ C'.1 ∧ Module.finrank K C = k ∧ Module.finrank K ↥(C ⊓ C'.1.euclideanHull) = h},
          {y : ι → K // y ∈ C'.1.euclideanHull ∧ y ∉ C.1}) : ℤ) =
          ((Nat.card K : ℤ) ^ (h + 1) - 1) * (Nat.card K : ℤ) ^ k := fun C' ↦ by
      let Tsub := {C : Submodule K (ι → K) //
        C ≤ C'.1 ∧ Module.finrank K C = k ∧ Module.finrank K ↥(C ⊓ C'.1.euclideanHull) = h}
      have : Fintype Tsub := Fintype.ofFinite Tsub
      rw [Nat.card_sigma, Nat.cast_sum]
      have hinner : ∀ C : Tsub,
          (Nat.card {y : ι → K // y ∈ C'.1.euclideanHull ∧ y ∉ C.1} : ℤ) =
            (Nat.card K ^ h * (Nat.card K - 1) : ℕ) := fun C ↦ congrArg ((↑) : ℕ → ℤ) <| by
        have hsplit : Nat.card {y : C'.1.euclideanHull // y.1 ∈ C.1} +
            Nat.card {y : C'.1.euclideanHull // y.1 ∉ C.1} = Nat.card C'.1.euclideanHull := by
          rw [← Nat.card_sum]
          exact Nat.card_congr (Equiv.sumCompl (fun y : C'.1.euclideanHull ↦ y.1 ∈ C.1))
        have heq1 : {y : C'.1.euclideanHull // y.1 ∈ C.1} ≃ ↥(C.1 ⊓ C'.1.euclideanHull) :=
          { toFun := fun y ↦ ⟨y.1.1, y.2, y.1.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        have heq2 : {y : C'.1.euclideanHull // y.1 ∉ C.1} ≃
            {y : ι → K // y ∈ C'.1.euclideanHull ∧ y ∉ C.1} :=
          { toFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr heq1, Nat.card_congr heq2,
          Module.natCard_eq_pow_finrank (K := K) (V := ↥(C.1 ⊓ C'.1.euclideanHull)),
          Module.natCard_eq_pow_finrank (K := K) (V := ↥C'.1.euclideanHull),
          C.2.2.2, C'.2.2.1] at hsplit
        have hq1 : 1 ≤ Nat.card K := Nat.card_pos
        rw [pow_succ, Nat.mul_sub_left_distrib, mul_one] at *
        omega
      let H₀ : Submodule K C'.1 := C'.1.euclideanHull.comap C'.1.subtype
      have hTsub : Nat.card Tsub =
          qBinom (Nat.card K) (h + 1) h * Nat.card K ^ (k - h) := by
        have hHle : C'.1.euclideanHull ≤ C'.1 := C'.1.euclideanHull_le_self
        have heqT : Tsub ≃ {b : Submodule K C'.1 //
            Module.finrank K b = k ∧ Module.finrank K ↥(b ⊓ H₀) = h} :=
          { toFun := fun C ↦ ⟨C.1.comap C'.1.subtype,
              (Submodule.comapSubtypeEquivOfLe C.2.1).finrank_eq.trans C.2.2.1,
              by
                have hmap : ((C.1.comap C'.1.subtype) ⊓ H₀).map C'.1.subtype =
                    C.1 ⊓ C'.1.euclideanHull := by
                  rw [Submodule.map_inf _ C'.1.injective_subtype,
                    Submodule.map_comap_eq_self (C'.1.range_subtype.symm ▸ C.2.1),
                    Submodule.map_comap_eq_self (C'.1.range_subtype.symm ▸ hHle)]
                rw [← Submodule.finrank_map_subtype_eq C'.1, hmap, C.2.2.2]⟩
            invFun := fun b ↦ ⟨b.1.map C'.1.subtype,
              Submodule.map_subtype_le C'.1 b.1,
              (Submodule.finrank_map_subtype_eq C'.1 b.1).trans b.2.1,
              by
                have hmap : (b.1 ⊓ H₀).map C'.1.subtype =
                    b.1.map C'.1.subtype ⊓ C'.1.euclideanHull := by
                  rw [Submodule.map_inf _ C'.1.injective_subtype,
                    Submodule.map_comap_eq_self (C'.1.range_subtype.symm ▸ hHle)]
                rw [← hmap, Submodule.finrank_map_subtype_eq, b.2.2]⟩
            left_inv := fun C ↦ Subtype.ext
              (Submodule.map_comap_eq_self (C'.1.range_subtype.symm ▸ C.2.1))
            right_inv := fun b ↦ Subtype.ext
              (Submodule.comap_map_eq_self (by simp)) }
        rw [Nat.card_congr heqT, Submodule.natCard_finrank_eq_and_finrank_inf_eq H₀ hhk,
          (Submodule.comapSubtypeEquivOfLe hHle).finrank_eq, C'.2.1, C'.2.2.1,
          show k + 1 - (h + 1) = k - h by omega, qBinom_self, mul_one,
          show h + 1 - h = 1 by omega, one_mul]
      have hmul_nat : qBinom (Nat.card K) (h + 1) h * Nat.card K ^ (k - h) *
          (Nat.card K ^ h * (Nat.card K - 1)) =
          (Nat.card K ^ (h + 1) - 1) * Nat.card K ^ k := by
        calc qBinom (Nat.card K) (h + 1) h * Nat.card K ^ (k - h) *
              (Nat.card K ^ h * (Nat.card K - 1))
            = (qBinom (Nat.card K) (h + 1) h * (Nat.card K - 1)) *
                (Nat.card K ^ (k - h) * Nat.card K ^ h) := by ring
          _ = (Nat.card K ^ (h + 1) - 1) * Nat.card K ^ k := by
              rw [qBinom_succ_self_mul_sub_one, ← pow_add, Nat.sub_add_cancel hhk]
      rw [Finset.sum_congr rfl fun C _ ↦ hinner C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, ← Nat.cast_mul, hTsub, hmul_nat, Nat.cast_mul,
        Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
    rw [Finset.sum_congr rfl fun C' _ ↦ hfib1 C', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]
  -- Step 4: Equate the two counts via `hLR`.
  rw [← hcardR, ← hcardL, Nat.card_congr hLR]

/-- Product factor $C_\ell(q, n, t, h) = \prod_{i=1}^h \frac{q^{n - t - 2 i + \ell} - 1}{q^t
(q^i - 1)}$ appearing in the Li–Shi–Ling mass formulas. -/
def hullMassFactor (q : ℕ) (n t h ℓ : ℕ) : ℚ :=
  ∏ i ∈ Finset.range h,
    ((q : ℚ) ^ (n - t - 2 * (i + 1) + ℓ) - 1) / ((q : ℚ) ^ t * ((q : ℚ) ^ (i + 1) - 1))

/-- Definitional expansion of `Submodule.hullMassFactor`. -/
theorem hullMassFactor_def (q : ℕ) (n t h ℓ : ℕ) :
    hullMassFactor q n t h ℓ =
      ∏ i ∈ Finset.range h,
        ((q : ℚ) ^ (n - t - 2 * (i + 1) + ℓ) - 1) / ((q : ℚ) ^ t * ((q : ℚ) ^ (i + 1) - 1)) :=
  hullMassFactor.eq_def q n t h ℓ

/-- Empty-hull normalization of `Submodule.hullMassFactor`. -/
@[simp]
theorem hullMassFactor_zero (q n t ℓ : ℕ) : hullMassFactor q n t 0 ℓ = 1 := by
  rw [hullMassFactor_def, Finset.range_zero, Finset.prod_empty]

/-- Exact rational closed form for the number of $k$-dimensional $h$-hollow codes in $K^n$ with
Euclidean square class $\chi \in \{1, -1\}$ (Li–Shi–Ling, 2025, Thm. 5). -/
def hollowTypedMass (q : ℕ) (ε : ℤ) (n k h : ℕ) (χ : ℤ) : ℚ :=
  let t := k - h
  if h = 0 then lcdTypedMass q ε n k χ
  else if (n - t) % 2 = 1 then
    hullMassFactor q n t h 1 * lcdTypedMass q ε n t χ
  else
    hullMassFactor q n t h 2 *
      (((q : ℚ) ^ ((n - t) / 2 - h) + (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2)) /
        ((q : ℚ) ^ ((n - t) / 2) + (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2))) *
      lcdTypedMass q ε n t χ

/-- Definitional expansion of `Submodule.hollowTypedMass`. -/
theorem hollowTypedMass_def (q : ℕ) (ε : ℤ) (n k h : ℕ) (χ : ℤ) :
    hollowTypedMass q ε n k h χ =
      let t := k - h
      if h = 0 then lcdTypedMass q ε n k χ
      else if (n - t) % 2 = 1 then
        hullMassFactor q n t h 1 * lcdTypedMass q ε n t χ
      else
        hullMassFactor q n t h 2 *
          (((q : ℚ) ^ ((n - t) / 2 - h) + (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2)) /
            ((q : ℚ) ^ ((n - t) / 2) + (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2))) *
          lcdTypedMass q ε n t χ :=
  hollowTypedMass.eq_def q ε n k h χ

/-- When $h = 0$, `Submodule.hollowTypedMass` reduces to `Submodule.lcdTypedMass`. -/
@[simp]
theorem hollowTypedMass_zero_hull (q : ℕ) (ε : ℤ) (n k : ℕ) (χ : ℤ) :
    hollowTypedMass q ε n k 0 χ = lcdTypedMass q ε n k χ := by
  rw [hollowTypedMass_def]; simp

/-- Exact rational closed form for the total number of $k$-dimensional $h$-hollow codes in $K^n$
(Li–Shi–Ling, 2025, Thm. 6). -/
def hollowMass (q : ℕ) (ε : ℤ) (n k h : ℕ) : ℚ :=
  let t := k - h
  if t % 2 = 1 ∧ n % 2 = 0 then
    hullMassFactor q n t h 1 * (q : ℚ) ^ ((t * (n - t) - 1) / 2) *
      ((q : ℚ) ^ (n / 2) - (ε : ℚ) ^ (n / 2)) * qBinom ((q : ℚ) ^ 2) (n / 2 - 1) ((t - 1) / 2)
  else if t % 2 = 1 ∧ n % 2 = 1 then
    hullMassFactor q n t h 2 * (q : ℚ) ^ ((t + 1) * (n - t) / 2 - h) *
      qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) ((t - 1) / 2)
  else if t % 2 = 0 ∧ n % 2 = 1 then
    hullMassFactor q n t h 1 * (q : ℚ) ^ (t * (n - t + 1) / 2) *
      qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) (t / 2)
  else
    hullMassFactor q n t h 2 * (q : ℚ) ^ (t * (n - t) / 2) *
      (((q : ℚ) ^ (n / 2 - h) + (ε : ℚ) ^ (n / 2)) / ((q : ℚ) ^ (n / 2) + (ε : ℚ) ^ (n / 2))) *
      qBinom ((q : ℚ) ^ 2) (n / 2) (t / 2)

/-- Definitional expansion of `Submodule.hollowMass`. -/
theorem hollowMass_def (q : ℕ) (ε : ℤ) (n k h : ℕ) :
    hollowMass q ε n k h =
      let t := k - h
      if t % 2 = 1 ∧ n % 2 = 0 then
        hullMassFactor q n t h 1 * (q : ℚ) ^ ((t * (n - t) - 1) / 2) *
          ((q : ℚ) ^ (n / 2) - (ε : ℚ) ^ (n / 2)) * qBinom ((q : ℚ) ^ 2) (n / 2 - 1) ((t - 1) / 2)
      else if t % 2 = 1 ∧ n % 2 = 1 then
        hullMassFactor q n t h 2 * (q : ℚ) ^ ((t + 1) * (n - t) / 2 - h) *
          qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) ((t - 1) / 2)
      else if t % 2 = 0 ∧ n % 2 = 1 then
        hullMassFactor q n t h 1 * (q : ℚ) ^ (t * (n - t + 1) / 2) *
          qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) (t / 2)
      else
        hullMassFactor q n t h 2 * (q : ℚ) ^ (t * (n - t) / 2) *
          (((q : ℚ) ^ (n / 2 - h) + (ε : ℚ) ^ (n / 2)) / ((q : ℚ) ^ (n / 2) + (ε : ℚ) ^ (n / 2))) *
          qBinom ((q : ℚ) ^ 2) (n / 2) (t / 2) :=
  hollowMass.eq_def q ε n k h

/-- Zero-length, zero-dimension, zero-hull normalization of `Submodule.hollowMass`. -/
@[simp]
theorem hollowMass_zero_zero_zero (q : ℕ) (ε : ℤ) : hollowMass q ε 0 0 0 = 1 := by
  rw [hollowMass_def]; simp

private lemma hollowTypedMass_step_eq {q n t h : ℕ} {ε χ : ℤ} (hq : 3 ≤ q)
    (h2 : t + 2 * (h + 1) ≤ n) (hε : ε = 1 ∨ ε = -1) (hχ : χ = 1 ∨ χ = -1) :
    hollowTypedMass q ε n (t + h + 1) (h + 1) χ *
        (((q : ℚ) ^ (h + 1) - 1) * (q : ℚ) ^ (t + h)) =
      hollowTypedMass q ε n (t + h) h χ *
        ((q : ℚ) ^ h *
          (lcdNonzeroIsotropicCount q ε (χ * ε ^ h) (n - (t + h) - h) : ℚ)) := by
  have hε2 := sign_pow_sq_one hε
  have hχ2 : (χ : ℚ) ^ 2 = 1 := by rcases hχ with rfl | rfl <;> norm_num
  have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hq0 : (q : ℚ) ≠ 0 := by linarith
  have hqh1 : (q : ℚ) ^ (h + 1) - 1 ≠ 0 := by
    have := pow_three_le_q_pow hq (by omega : 1 ≤ h + 1); linarith
  have hfac_succ : ∀ ℓ, hullMassFactor q n t (h + 1) ℓ =
      hullMassFactor q n t h ℓ *
        (((q : ℚ) ^ (n - t - 2 * (h + 1) + ℓ) - 1) / ((q : ℚ) ^ t * ((q : ℚ) ^ (h + 1) - 1))) :=
    fun ℓ ↦ Finset.prod_range_succ _ h
  have hbase_h0 : ∀ ℓ, hullMassFactor q n t 0 ℓ = 1 := fun ℓ ↦ Finset.prod_range_zero _
  dsimp only [hollowTypedMass]
  simp only [Nat.succ_ne_zero, ↓reduceIte, show t + h + 1 - (h + 1) = t by omega,
    show t + h - h = t by omega]
  by_cases hodd : (n - t) % 2 = 1
  · have hodd_rem : Odd (n - (t + h) - h) := ⟨(n - t) / 2 - h, by omega⟩
    rw [lcdNonzeroIsotropicCount_of_odd q ε _ hodd_rem]
    have hrem : n - (t + h) - h - 1 = n - t - 2 * (h + 1) + 1 := by omega
    rw [hrem, hfac_succ 1]; push_cast
    by_cases hh0 : h = 0
    · subst hh0
      simp only [↓reduceIte, hbase_h0, one_mul, Nat.add_zero, pow_zero, hodd]
      field_simp [hq0, hqh1]
    · simp only [hh0, hodd, ↓reduceIte]
      rw [pow_add (q : ℚ) t h]; field_simp [hq0, hqh1]
  · have heven_rem : Even (n - (t + h) - h) := ⟨(n - t) / 2 - h, by omega⟩
    have hrem_ne : n - (t + h) - h ≠ 0 := by omega
    rw [lcdNonzeroIsotropicCount_of_even q ε _ heven_rem hrem_ne]
    have hhalf : (n - (t + h) - h) / 2 = (n - t) / 2 - h := by omega
    have hhalf1 : (n - t) / 2 - h - 1 = (n - t) / 2 - (h + 1) := by omega
    have hexp_s : n - t - 2 * (h + 1) + 2 = 2 * ((n - t) / 2 - h) := by omega
    have hε_comb : ((χ : ℚ) * (ε : ℚ) ^ h) * (ε : ℚ) ^ ((n - t) / 2 - h) =
        (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2) := by
      rw [mul_assoc, ← pow_add, show h + ((n - t) / 2 - h) = (n - t) / 2 by omega]
    have hsq : ((q : ℚ) ^ ((n - t) / 2 - h) - (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2)) *
        ((q : ℚ) ^ ((n - t) / 2 - h) + (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2)) =
        (q : ℚ) ^ (n - t - 2 * (h + 1) + 2) - 1 := by
      rw [hexp_s, show (q : ℚ) ^ (2 * ((n - t) / 2 - h)) =
        ((q : ℚ) ^ ((n - t) / 2 - h)) ^ 2 by rw [← pow_mul, mul_comm]]
      linear_combination -((ε : ℚ) ^ ((n - t) / 2)) ^ 2 * hχ2 - hε2 ((n - t) / 2)
    have hdm : (q : ℚ) ^ ((n - t) / 2) + (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2) ≠ 0 := by
      have hs : (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2) = 1 ∨
          (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2) = -1 := by
        rcases hχ with rfl | rfl <;> rcases sign_pow_pm_one hε ((n - t) / 2) with h | h <;>
          simp [h]
      exact q_pow_add_sign_ne_zero hq (by omega) hs
    have hq_exp : (q : ℚ) * (q : ℚ) ^ ((n - t) / 2 - (h + 1)) =
        (q : ℚ) ^ ((n - t) / 2 - h) := by
      rw [← pow_succ', show (n - t) / 2 - (h + 1) + 1 = (n - t) / 2 - h by omega]
    rw [hhalf, hhalf1, hfac_succ 2]; push_cast; rw [hε_comb]
    have hsq' : ((q : ℚ) * (q : ℚ) ^ ((n - t) / 2 - (h + 1)) - (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2)) *
        ((q : ℚ) * (q : ℚ) ^ ((n - t) / 2 - (h + 1)) + (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2)) =
        (q : ℚ) ^ (n - t - 2 * (h + 1) + 2) - 1 := by
      rw [hq_exp]; exact hsq
    by_cases hh0 : h = 0
    · subst hh0
      simp only [↓reduceIte, hbase_h0, one_mul, Nat.add_zero, Nat.sub_zero, pow_zero, hodd]
      have hq_exp0 : (q : ℚ) ^ ((n - t) / 2) = (q : ℚ) * (q : ℚ) ^ ((n - t) / 2 - (0 + 1)) := by
        rw [Nat.sub_zero] at hq_exp; exact hq_exp.symm
      field_simp [hq0, hqh1, hdm]
      simp only [hq_exp0]
      linear_combination -lcdTypedMass q ε n t χ *
        ((q : ℚ) ^ ((n - t) / 2 - (0 + 1)) + (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2)) * hsq'
    · simp only [hh0, hodd, ↓reduceIte]
      rw [pow_add (q : ℚ) t h, ← hq_exp]; field_simp [hq0, hqh1, hdm]
      linear_combination -hullMassFactor q n t h 2 * lcdTypedMass q ε n t χ *
        ((q : ℚ) ^ ((n - t) / 2 - (h + 1)) + (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2)) * hsq'

/-- **Li–Shi–Ling Typed Hollow Mass Formula** ([LSL25, Thm. 5]): over a finite field $K$ with
$2 \in K^\times$, for $h \le k \le |\iota| - h$ and $\chi \in \{1, -1\}$, the number of
$k$-dimensional $h$-hollow codes in $K^\iota$ with Euclidean square class $\chi$ equals
`hollowTypedMass (Nat.card K) (quadraticChar K (-1)) (Fintype.card ι) k h χ`. -/
theorem natCard_finrank_hull_and_squareClass_eq {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] [Fintype ι] {k h : ℕ} (hhk : h ≤ k)
    (hkn : k ≤ Fintype.card ι - h) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) :
    (Nat.card {C : Submodule K (ι → K) //
        Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h ∧
          C.euclideanSquareClass = χ} : ℚ) =
      hollowTypedMass (Nat.card K) (quadraticChar K (-1)) (Fintype.card ι) k h χ := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + h := ⟨k - h, (Nat.sub_add_cancel hhk).symm⟩
  induction h with
  | zero =>
    rw [hollowTypedMass_def]; simp only [↓reduceIte, Nat.add_zero]
    have heqv : {C : Submodule K (ι → K) //
        Module.finrank K C = t ∧ Module.finrank K C.euclideanHull = 0 ∧
          C.euclideanSquareClass = χ} ≃
        {C : Submodule K (ι → K) //
          Module.finrank K C = t ∧ C.IsLCD ∧ C.euclideanSquareClass = χ} :=
      Equiv.subtypeEquivRight fun C ↦ by
        rw [Submodule.finrank_eq_zero, euclideanHull_eq_bot_iff_isLCD]
    rw [Nat.card_congr heqv]
    exact natCard_isLCD_and_euclideanSquareClass_eq (by omega) hχ
  | succ h ih =>
    have hq3 := FiniteField.three_le_natCard (K := K)
    have hε := quadraticChar_dichotomy (F := K) (neg_ne_zero.mpr one_ne_zero)
    have hstep_card : (Nat.card {C : Submodule K (ι → K) //
        Module.finrank K C = t + h + 1 ∧ Module.finrank K C.euclideanHull = h + 1 ∧
          C.euclideanSquareClass = χ} : ℚ) *
        (((Nat.card K : ℚ) ^ (h + 1) - 1) * (Nat.card K : ℚ) ^ (t + h)) =
      (Nat.card {C : Submodule K (ι → K) //
          Module.finrank K C = t + h ∧ Module.finrank K C.euclideanHull = h ∧
            C.euclideanSquareClass = χ} : ℚ) *
        ((Nat.card K : ℚ) ^ h *
          (lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
            (χ * quadraticChar K (-1) ^ h) (Fintype.card ι - (t + h) - h) : ℚ)) := by
      exact_mod_cast natCard_typedHollow_succ_mul_eq (K := K) (ι := ι) (k := t + h) (h := h)
        (by omega) (χ := χ)
    have hstep_fml := hollowTypedMass_step_eq (q := Nat.card K) (n := Fintype.card ι) (t := t)
      (h := h) (ε := quadraticChar K (-1)) (χ := χ) hq3 (by omega) hε hχ
    have hden_ne : (((Nat.card K : ℚ) ^ (h + 1) - 1) * (Nat.card K : ℚ) ^ (t + h)) ≠ 0 := by
      have hq : (3 : ℚ) ≤ (Nat.card K : ℚ) := by exact_mod_cast hq3
      have h1 := pow_three_le_q_pow hq3 (by omega : 1 ≤ h + 1)
      exact mul_ne_zero (by linarith) (pow_ne_zero _ (by linarith))
    apply mul_right_cancel₀ hden_ne
    rw [show t + (h + 1) = t + h + 1 by omega, hstep_card, ih (by omega) (by omega), hstep_fml]

/-- Summing `Submodule.hollowTypedMass` over $\chi \in \{1, -1\}$ equals `Submodule.hollowMass`. -/
theorem hollowTypedMass_pos_add_neg {q n k h : ℕ} {ε : ℤ} (hq : 3 ≤ q) (hhk : h ≤ k)
    (hkn : k ≤ n - h) (hε : ε = 1 ∨ ε = -1) :
    hollowTypedMass q ε n k h 1 + hollowTypedMass q ε n k h (-1) = hollowMass q ε n k h := by
  by_cases hh0 : h = 0
  · subst hh0
    rw [hollowTypedMass_def, hollowTypedMass_def]
    simp only [↓reduceIte]
    rw [lcdTypedMass_pos_add_neg hq (by omega : k ≤ n) hε, lcdMass_def, hollowMass_def]
    dsimp only; simp only [Nat.sub_zero, hullMassFactor_def, Finset.prod_range_zero, one_mul,
      show ¬ (n < k) by omega, ↓reduceIte]
    split_ifs
    · rfl
    · rfl
    · rfl
    · by_cases hn0 : n / 2 = 0
      · have hn1 : n = 0 := by omega
        subst hn1; simp
      · rw [div_self (q_pow_add_sign_ne_zero hq (by omega) (sign_pow_pm_one hε (n / 2))), mul_one]
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + h := ⟨k - h, (Nat.sub_add_cancel hhk).symm⟩
    rw [hollowTypedMass_def, hollowTypedMass_def, hollowMass_def]
    dsimp only; simp only [hh0, ↓reduceIte, Nat.add_sub_cancel]
    have hnt : 2 * h ≤ n - t := by omega
    by_cases hodd_nt : (n - t) % 2 = 1
    · simp only [hodd_nt, ↓reduceIte]
      rw [← mul_add, lcdTypedMass_pos_add_neg hq (by omega) hε, lcdMass_def]
      simp only [show ¬ (n < t) by omega, ↓reduceIte]
      have hpar : (t % 2 = 1 ∧ n % 2 = 0) ∨ (t % 2 = 0 ∧ n % 2 = 1) := by
        have htn : t ≤ n := Nat.le_of_lt (Nat.lt_of_sub_pos (by omega))
        omega
      rcases hpar with ⟨ht1, hn0⟩ | ⟨ht0, hn1⟩
      · simp only [ht1, hn0, and_self, ↓reduceIte]; ring
      · simp only [ht0, hn1, zero_ne_one, and_self, false_and, ↓reduceIte]; ring
    · simp only [hodd_nt, ↓reduceIte]
      by_cases ht0 : t = 0
      · simp only [ht0, Nat.sub_zero, lcdTypedMass_def, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte,
          mul_one, mul_zero, add_zero, Nat.zero_mod, zero_ne_one, false_and, zero_mul,
          Nat.zero_div, pow_zero, qBinom_zero_right]
        split_ifs <;> first | omega | ring
      · have hd1 : (q : ℚ) ^ ((n - t) / 2) + (ε : ℚ) ^ ((n - t) / 2) ≠ 0 :=
          q_pow_add_sign_ne_zero hq (by omega) (sign_pow_pm_one hε ((n - t) / 2))
        have hd2 : (q : ℚ) ^ ((n - t) / 2) - (ε : ℚ) ^ ((n - t) / 2) ≠ 0 := by
          have hs : -((ε : ℚ) ^ ((n - t) / 2)) = 1 ∨ -((ε : ℚ) ^ ((n - t) / 2)) = -1 := by
            rcases sign_pow_pm_one hε ((n - t) / 2) with h | h <;> simp [h]
          simpa [sub_eq_add_neg] using q_pow_add_sign_ne_zero hq (by omega) hs
        rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hn_ev : n % 2 = 0 := by omega
          have ht_ev : t % 2 = 0 := by omega
          have hdn : (q : ℚ) ^ (n / 2) + (ε : ℚ) ^ (n / 2) ≠ 0 :=
            q_pow_add_sign_ne_zero hq (by omega) (sign_pow_pm_one hε (n / 2))
          simp only [ht_ev, hn_ev, zero_ne_one, and_false, and_true, ↓reduceIte, lcdTypedMass_def,
            ht0, show ¬ (n < t) by omega, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
            ← sub_eq_add_neg]
          have hq1 := pow_add_div_two_eq (q := (q : ℚ))
            (show t / 2 + ((n - t) / 2 - h) = n / 2 - h by omega)
          have hε1 := pow_add_div_two_eq (q := (ε : ℚ))
            (show t / 2 + (n - t) / 2 = n / 2 by omega)
          field_simp [hd1, hd2, hdn]
          linear_combination 2 * hullMassFactor q n t h 2 *
            qBinom ((q : ℚ) ^ 2) (n / 2) (t / 2) * (hq1 + hε1)
        · have hn_odd : n % 2 = 1 := by omega
          have ht_odd : t % 2 = 1 := by omega
          simp only [ht_odd, hn_odd, one_ne_zero, and_false, and_true, ↓reduceIte,
            lcdTypedMass_def, ht0, show ¬ (n < t) by omega, Int.cast_one, Int.cast_neg, one_mul,
            neg_mul, ← sub_eq_add_neg]
          have hexp : t * (n - t) / 2 + ((n - t) / 2 - h) = (t + 1) * (n - t) / 2 - h := by
            obtain ⟨a, ha⟩ : ∃ a, n - t = 2 * a := ⟨(n - t) / 2, by omega⟩
            have h1' : t * (2 * a) = 2 * (t * a) := by ring
            have h2' : (t + 1) * (2 * a) = 2 * ((t + 1) * a) := by ring
            rw [ha, h1', h2', Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega),
              Nat.mul_div_right _ (by omega), Nat.add_mul, one_mul]
            omega
          have hpow := pow_add_div_two_eq (q := (q : ℚ)) hexp
          field_simp [hd1, hd2]
          linear_combination 2 * hullMassFactor q n t h 2 *
            qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) ((t - 1) / 2) * hpow

/-- **Li–Shi–Ling Total Hollow Mass Formula** ([LSL25, Thm. 6]): over a finite field $K$ with
$2 \in K^\times$, for $h \le k \le |\iota| - h$, the total number of $k$-dimensional $h$-hollow
codes in $K^\iota$ equals `hollowMass (Nat.card K) (quadraticChar K (-1)) (Fintype.card ι) k h`. -/
theorem natCard_finrank_hull_eq {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] {k h : ℕ} (hhk : h ≤ k) (hkn : k ≤ Fintype.card ι - h) :
    (Nat.card {C : Submodule K (ι → K) //
        Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h} : ℚ) =
      hollowMass (Nat.card K) (quadraticChar K (-1)) (Fintype.card ι) k h := by
  classical
  let S := {C : Submodule K (ι → K) //
    Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h}
  have hsplit : Nat.card S =
      Nat.card {C : S // C.1.euclideanSquareClass = 1} +
        Nat.card {C : S // ¬ C.1.euclideanSquareClass = 1} := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (fun C : S ↦ C.1.euclideanSquareClass = 1))).symm
  have heq₁ : {C : S // C.1.euclideanSquareClass = 1} ≃
      {C : Submodule K (ι → K) //
        Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h ∧
          C.euclideanSquareClass = 1} :=
    { toFun := fun C ↦ ⟨C.1.1, C.1.2.1, C.1.2.2, C.2⟩
      invFun := fun C ↦ ⟨⟨C.1, C.2.1, C.2.2.1⟩, C.2.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have heq₂ : {C : S // ¬ C.1.euclideanSquareClass = 1} ≃
      {C : Submodule K (ι → K) //
        Module.finrank K C = k ∧ Module.finrank K C.euclideanHull = h ∧
          C.euclideanSquareClass = -1} :=
    { toFun := fun C ↦ ⟨C.1.1, C.1.2.1, C.1.2.2,
        (euclideanSquareClass_eq_one_or_neg_one C.1.1).resolve_left C.2⟩
      invFun := fun C ↦ ⟨⟨C.1, C.2.1, C.2.2.1⟩, by rw [C.2.2.2]; decide⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  change (Nat.card S : ℚ) = _
  rw [hsplit, Nat.cast_add, Nat.card_congr heq₁, Nat.card_congr heq₂,
    natCard_finrank_hull_and_squareClass_eq hhk hkn (Or.inl rfl),
    natCard_finrank_hull_and_squareClass_eq hhk hkn (Or.inr rfl),
    hollowTypedMass_pos_add_neg (FiniteField.three_le_natCard (K := K)) hhk hkn
      (quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero))]

end HollowMassFormula

section ConcreteWitnesses

/-- Over $\mathbb{F}_3$, there are exactly $8$ Euclidean self-dual codes of length $4$. -/
theorem natCard_isSelfDual_zmod_three_fin_four :
    Nat.card {C : Submodule (ZMod 3) (Fin 4 → ZMod 3) // C.IsSelfDual} = 8 := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  have heqv : {C : Submodule (ZMod 3) (Fin 4 → ZMod 3) // C.IsSelfDual} ≃
      {C : Submodule (ZMod 3) (Fin 4 → ZMod 3) //
        Module.finrank (ZMod 3) C = 2 ∧ Module.finrank (ZMod 3) C.euclideanHull = 2} :=
    Equiv.subtypeEquivRight fun C ↦ by
      rw [isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq, Fintype.card_fin]
      refine ⟨fun ⟨hso, _⟩ ↦ ⟨by omega, by
          rw [euclideanHull_eq_self_iff_isSelfOrthogonal.mpr hso]; omega⟩,
        fun ⟨_, _⟩ ↦ ⟨euclideanHull_eq_self_iff_isSelfOrthogonal.mp
          (Submodule.eq_of_le_of_finrank_eq C.euclideanHull_le_self (by omega)), by omega⟩⟩
  have h := natCard_finrank_hull_eq (K := ZMod 3) (ι := Fin 4) (k := 2) (h := 2)
    le_rfl (by decide)
  rw [← Nat.card_congr heqv, Nat.card_zmod, Fintype.card_fin,
    show quadraticChar (ZMod 3) (-1) = -1 by decide] at h
  have hval : hollowMass 3 (-1) 4 2 2 = 8 := by
    rw [hollowMass_def]; dsimp only
    rw [show hullMassFactor 3 4 0 2 2 = 40 by
      rw [hullMassFactor_def, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_zero]; norm_num, qBinom_zero_right]
    norm_num
  rw [hval] at h; exact_mod_cast h

end ConcreteWitnesses

end Submodule

end
