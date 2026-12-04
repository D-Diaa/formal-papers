module

public import PaperLib.Combinatorics.PermutationTriple.SingleCycle.Rigidity
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Iterated Commutators of Genus-Zero Single-Cycle Permutation Triples

This module defines the iterated commutator `t.iteratedCommutator := ⁅t.σ0, ⁅t.σ1, t.σinf⁆⁆` on
`TauCeti.PermutationTriple`, establishes exact convention bridges to the opposite multiplication
convention `(σ0⁻¹, σ1⁻¹, σinf⁻¹)` and to the reversed order `⁅t.σinf, ⁅t.σ1, t.σ0⁆⁆`, computes
closed forms of `⁅σ1, σinf⁆` on the canonical Liu–Osserman triple `singleCycleTriple`, and proves
the sharp nontriviality criterion `t.iteratedCommutator ≠ 1 ↔ ¬ (d = 3 ∧ e₁ = 3)`.

## Main declarations

* `TauCeti.PermutationTriple.iteratedCommutator`,
  `TauCeti.PermutationTriple.iteratedCommutator_def`,
  `TauCeti.PermutationTriple.iteratedCommutator_smul`,
  `TauCeti.PermutationTriple.iteratedCommutator_mem_monodromyGroup`,
  `TauCeti.PermutationTriple.iteratedCommutator_mem_alternatingGroup`: definition and basic API.
* `TauCeti.PermutationTriple.iteratedCommutator_equivOppositeConvention`,
  `TauCeti.PermutationTriple.commutator_σinf_σ1_σ0_eq`: convention and reversal bridges.
* `TauCeti.PermutationTriple.singleCycleTriple_comm_σ1_σinf_of_e2_eq_deg`,
  `TauCeti.PermutationTriple.singleCycleTriple_comm_σ1_σinf_of_e3_eq_deg`,
  `TauCeti.PermutationTriple.singleCycleTriple_comm_σ1_σinf_of_e1_eq_deg`,
  `TauCeti.PermutationTriple.singleCycleTriple_comm_σ1_σinf_of_lt`: exact closed forms of
  `⁅σ1, σinf⁆` on `singleCycleTriple`.
* `TauCeti.PermutationTriple.iteratedCommutator_ne_one_iff`,
  `TauCeti.PermutationTriple.commutator_σinf_σ1_σ0_ne_one_iff`: sharp nontriviality criteria.
-/

public section

namespace TauCeti

namespace PermutationTriple

open Equiv Equiv.Perm Finset Subgroup
open scoped commutatorElement

/-! ### Iterated commutator and convention bridges -/

section IteratedCommutator

variable {n : ℕ}

/-- The iterated commutator `⁅t.σ0, ⁅t.σ1, t.σinf⁆⁆` of a permutation triple `t`. -/
def iteratedCommutator (t : PermutationTriple n) : Perm (Fin n) :=
  ⁅t.σ0, ⁅t.σ1, t.σinf⁆⁆

/-- Definitional unfolding of `iteratedCommutator`. -/
theorem iteratedCommutator_def (t : PermutationTriple n) :
    t.iteratedCommutator = ⁅t.σ0, ⁅t.σ1, t.σinf⁆⁆ := by
  rfl

/-- Sheet relabeling conjugates the iterated commutator. -/
@[simp] theorem iteratedCommutator_smul (τ : Perm (Fin n)) (t : PermutationTriple n) :
    (τ • t).iteratedCommutator = τ * t.iteratedCommutator * τ⁻¹ := by
  simp only [iteratedCommutator, smul_σ0, smul_σ1, smul_σinf, commutatorElement_def]
  group

/-- The iterated commutator belongs to the monodromy group of `t`. -/
theorem iteratedCommutator_mem_monodromyGroup (t : PermutationTriple n) :
    t.iteratedCommutator ∈ t.monodromyGroup := by
  rw [iteratedCommutator, commutatorElement_def, commutatorElement_def]
  have h0 := t.σ0_mem_monodromyGroup
  have h1 := t.σ1_mem_monodromyGroup
  have hi := t.σinf_mem_monodromyGroup
  exact mul_mem (mul_mem (mul_mem h0 (mul_mem (mul_mem (mul_mem h1 hi) (inv_mem h1)) (inv_mem hi)))
    (inv_mem h0)) (inv_mem (mul_mem (mul_mem (mul_mem h1 hi) (inv_mem h1)) (inv_mem hi)))

/-- Every commutator in `Perm (Fin n)` is even, so `t.iteratedCommutator` lies in
`alternatingGroup (Fin n)`. -/
theorem iteratedCommutator_mem_alternatingGroup (t : PermutationTriple n) :
    t.iteratedCommutator ∈ alternatingGroup (Fin n) := by
  rw [mem_alternatingGroup, iteratedCommutator, commutatorElement_def, map_mul, map_mul, map_mul,
    map_inv, map_inv]
  simp only [mul_comm (Perm.sign t.σ0)]
  group

/-- Passing to the opposite multiplication convention `(σ0⁻¹, σ1⁻¹, σinf⁻¹)` inverts the iterated
commutator (using the product relation `σinf * σ1 * σ0 = 1`). -/
theorem iteratedCommutator_equivOppositeConvention (t : PermutationTriple n) :
    ⁅t.σ0⁻¹, ⁅t.σ1⁻¹, t.σinf⁻¹⁆⁆ = t.iteratedCommutator⁻¹ := by
  have hσ0 : t.σ0 = t.σ1⁻¹ * t.σinf⁻¹ := by
    have h := t.product_eq_one
    have h' : (t.σinf * t.σ1) * t.σ0 = 1 := by simpa [mul_assoc] using h
    calc
      t.σ0 = (t.σinf * t.σ1)⁻¹ := eq_inv_of_mul_eq_one_right h'
      _ = t.σ1⁻¹ * t.σinf⁻¹ := mul_inv_rev _ _
  rw [iteratedCommutator, hσ0]
  simp only [commutatorElement_def]
  group

/-- The reversed-order iterated commutator `⁅t.σinf, ⁅t.σ1, t.σ0⁆⁆` equals the inverse of the
iterated commutator of `t.reverse`. -/
theorem commutator_σinf_σ1_σ0_eq (t : PermutationTriple n) :
    ⁅t.σinf, ⁅t.σ1, t.σ0⁆⁆ = t.reverse.iteratedCommutator⁻¹ := by
  simpa only [reverse_σ0, reverse_σ1, reverse_σinf, inv_inv] using
    iteratedCommutator_equivOppositeConvention t.reverse

end IteratedCommutator

/-! ### Closed forms of `⁅σ1, σinf⁆` on `singleCycleTriple` and commutator nontriviality -/

section CommutatorClosedForm

variable {d e₁ e₂ e₃ : ℕ} (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)

/-- Pointwise `Fin.val` formula for `⁅s.σ1, s.σinf⁆ x`, proved sequentially on the four steps. -/
private theorem singleCycleTriple_comm_σ1_σinf_val (x : Fin d) :
    let a := d - e₂
    let b := e₃ - 1
    (⁅(singleCycleTriple d e₁ e₂ e₃ h).σ1, (singleCycleTriple d e₁ e₂ e₃ h).σinf⁆ x).val =
      if a = 0 then
        if x.val = 0 then b + 1 else if x.val = b then 0 else if x.val = b + 1 then b else x.val
      else if b + 1 = d then
        if x.val + 1 = a then d - 1 else if x.val = a then a - 1 else if x.val + 1 = d then a
        else x.val
      else if a = b then
        if x.val + 1 = a then a else if x.val = a then a + 1 else if x.val = a + 1 then a - 1
        else x.val
      else
        if x.val + 1 = a then a else if x.val = a then a - 1
        else if x.val = b then b + 1 else if x.val = b + 1 then b else x.val := by
  have hd := h.three_le_deg
  have h1 := h.two_le_e1; have h2 := h.two_le_e2; have h3 := h.two_le_e3
  have hd1 := h.e1_le_deg; have hd2 := h.e2_le_deg; have hd3 := h.e3_le_deg
  have hsum := h.sum_eq
  set s := singleCycleTriple d e₁ e₂ e₃ h
  set y := s.σinf⁻¹ x
  set z := s.σ1⁻¹ y
  set w := s.σinf z
  have hy : y.val = if x.val < e₃ - 1 then x.val + 1 else if x.val = e₃ - 1 then 0 else x.val := by
    change (s.σinf⁻¹ x).val = _
    rw [singleCycleTriple_σinf_inv_apply]
    simp only [apply_ite Fin.val, apply_dite Fin.val, dite_eq_ite]
  have hz : z.val =
      if y.val < d - e₂ then y.val else if y.val = d - e₂ then d - 1 else y.val - 1 := by
    change (s.σ1⁻¹ y).val = _
    rw [singleCycleTriple_σ1_inv_apply]
    simp only [apply_ite Fin.val]
  have hw : w.val = if z.val = 0 then e₃ - 1 else if z.val ≤ e₃ - 1 then z.val - 1 else z.val := by
    change (s.σinf z).val = _
    rw [singleCycleTriple_σinf_apply]
    simp only [apply_ite Fin.val]
  have hu : (s.σ1 w).val =
      if w.val < d - e₂ then w.val else if w.val + 1 < d then w.val + 1 else d - e₂ := by
    rw [singleCycleTriple_σ1_apply]
    simp only [apply_ite Fin.val, apply_dite Fin.val, dite_eq_ite]
  rw [commutatorElement_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
  change (s.σ1 w).val = _
  rw [hu]
  -- Evaluate sequentially in the 6 possible positions of `x.val` relative to `d - e₂` and `e₃ - 1`.
  have eval_lt_b : ∀ (hlt : x.val < e₃ - 1), y.val = x.val + 1 := fun hlt => by
    simp only [hy, hlt, ↓reduceIte]
  by_cases hx1 : x.val + 1 < d - e₂
  · have hy' : y.val = x.val + 1 := eval_lt_b (by omega)
    have hz' : z.val = x.val + 1 := by simp only [hz, hy', hx1, ↓reduceIte]
    have hw' : w.val = x.val := by
      simp only [hw, hz', show x.val + 1 ≠ 0 by omega, show x.val + 1 ≤ e₃ - 1 by omega, ↓reduceIte]
      omega
    simp only [hw', show x.val < d - e₂ by omega, ↓reduceIte]
    split_ifs <;> omega
  · by_cases hx2 : x.val + 1 = d - e₂
    · have hy' : y.val = d - e₂ := by rw [eval_lt_b (by omega), hx2]
      have hz' : z.val = d - 1 := by
        simp only [hz, hy', show ¬ (d - e₂ < d - e₂) by omega, ↓reduceIte]
      by_cases hb : e₃ - 1 + 1 = d
      · have hw' : w.val = d - 2 := by
          simp only [hw, hz', show d - 1 ≠ 0 by omega, show d - 1 ≤ e₃ - 1 by omega, ↓reduceIte]
          omega
        simp only [hw', show ¬ (d - 2 < d - e₂) by omega, show d - 2 + 1 < d by omega, ↓reduceIte]
        split_ifs <;> omega
      · have hw' : w.val = d - 1 := by
          simp only [hw, hz', show d - 1 ≠ 0 by omega, show ¬ (d - 1 ≤ e₃ - 1) by omega, ↓reduceIte]
        simp only [hw', show ¬ (d - 1 < d - e₂) by omega, show ¬ (d - 1 + 1 < d) by omega,
          ↓reduceIte]
        split_ifs <;> omega
    · by_cases hx3 : x.val < e₃ - 1
      · have hy' : y.val = x.val + 1 := eval_lt_b hx3
        have hz' : z.val = x.val := by
          simp only [hz, hy', show ¬ (x.val + 1 < d - e₂) by omega,
            show x.val + 1 ≠ d - e₂ by omega, ↓reduceIte]; omega
        by_cases hx0 : x.val = 0
        · have hw' : w.val = e₃ - 1 := by simp only [hw, hz', hx0, ↓reduceIte]
          simp only [hw', show ¬ (e₃ - 1 < d - e₂) by omega, show e₃ - 1 + 1 < d by omega,
            ↓reduceIte]
          split_ifs <;> omega
        · have hw' : w.val = x.val - 1 := by
            simp only [hw, hz', hx0, show x.val ≤ e₃ - 1 by omega, ↓reduceIte]
          by_cases hxa : x.val = d - e₂
          · simp only [hw', show x.val - 1 < d - e₂ by omega, ↓reduceIte]
            split_ifs <;> omega
          · simp only [hw', show ¬ (x.val - 1 < d - e₂) by omega,
              show x.val - 1 + 1 < d by omega, ↓reduceIte]
            split_ifs <;> omega
      · by_cases hx4 : x.val = e₃ - 1
        · have hy' : y.val = 0 := by simp only [hy, hx3, ↓reduceIte]; simp only [hx4, ↓reduceIte]
          by_cases ha0 : d - e₂ = 0
          · have hz' : z.val = d - 1 := by
              simp only [hz, hy', ha0, show ¬ (0 < 0) by omega, ↓reduceIte]
            have hw' : w.val = d - 1 := by
              simp only [hw, hz', show d - 1 ≠ 0 by omega, show ¬ (d - 1 ≤ e₃ - 1) by omega,
                ↓reduceIte]
            simp only [hw', ha0, show ¬ (d - 1 < 0) by omega, show ¬ (d - 1 + 1 < d) by omega,
              ↓reduceIte]
            split_ifs <;> omega
          · have hz' : z.val = 0 := by simp only [hz, hy', show 0 < d - e₂ by omega, ↓reduceIte]
            have hw' : w.val = e₃ - 1 := by simp only [hw, hz', ↓reduceIte]
            by_cases hb : e₃ - 1 + 1 = d
            · simp only [hw', show ¬ (e₃ - 1 < d - e₂) by omega, show ¬ (e₃ - 1 + 1 < d) by omega,
                ↓reduceIte]
              split_ifs <;> omega
            · simp only [hw', show ¬ (e₃ - 1 < d - e₂) by omega, show e₃ - 1 + 1 < d by omega,
                ↓reduceIte]
              split_ifs <;> omega
        · have hy' : y.val = x.val := by simp only [hy, hx3, hx4, ↓reduceIte]
          have hz' : z.val = x.val - 1 := by
            simp only [hz, hy', show ¬ (x.val < d - e₂) by omega, show x.val ≠ d - e₂ by omega,
              ↓reduceIte]
          by_cases hx5 : x.val = e₃ - 1 + 1
          · have hw' : w.val = x.val - 2 := by
              simp only [hw, hz', show x.val - 1 ≠ 0 by omega, show x.val - 1 ≤ e₃ - 1 by omega,
                ↓reduceIte]; omega
            by_cases hab : d - e₂ = e₃ - 1
            · simp only [hw', show x.val - 2 < d - e₂ by omega, ↓reduceIte]
              split_ifs <;> omega
            · simp only [hw', show ¬ (x.val - 2 < d - e₂) by omega,
                show x.val - 2 + 1 < d by omega, ↓reduceIte]
              split_ifs <;> omega
          · have hw' : w.val = x.val - 1 := by
              simp only [hw, hz', show x.val - 1 ≠ 0 by omega,
                show ¬ (x.val - 1 ≤ e₃ - 1) by omega, ↓reduceIte]
            simp only [hw', show ¬ (x.val - 1 < d - e₂) by omega,
              show x.val - 1 + 1 < d by omega, ↓reduceIte]
            split_ifs <;> omega

/-- Helper for evaluating `Fin.val` of a product of two swaps on `Fin d`. -/
private theorem val_swap_mul_swap_apply {i j k l x : Fin d} :
    ((swap i j * swap k l) x).val =
      (if (if x.val = k.val then l.val else if x.val = l.val then k.val else x.val) = i.val
        then j.val
      else if (if x.val = k.val then l.val else if x.val = l.val then k.val else x.val) = j.val
        then i.val
      else (if x.val = k.val then l.val else if x.val = l.val then k.val else x.val)) := by
  rw [Perm.mul_apply, swap_apply_def, swap_apply_def]
  simp only [apply_ite Fin.val, Fin.ext_iff]

/-- Closed form of `⁅s.σ1, s.σinf⁆` when `e₂ = d`: the 3-cycle `(0, e₃, e₃ - 1)`. -/
theorem singleCycleTriple_comm_σ1_σinf_of_e2_eq_deg (he2 : e₂ = d) :
    ⁅(singleCycleTriple d e₁ e₂ e₃ h).σ1, (singleCycleTriple d e₁ e₂ e₃ h).σinf⁆ =
      swap ⟨0, by have := h.three_le_deg; omega⟩
        ⟨e₃ - 1, by have := h.e3_le_deg; have := h.two_le_e3; omega⟩ *
      swap ⟨0, by have := h.three_le_deg; omega⟩
        ⟨e₃, by have := h.ne_deg_of_e2_eq_deg he2; have := h.e3_le_deg; omega⟩ := by
  have hd := h.three_le_deg; have h1 := h.two_le_e1; have h3 := h.two_le_e3
  have hd3 := h.e3_le_deg; have hsum := h.sum_eq
  ext x
  rw [singleCycleTriple_comm_σ1_σinf_val h x, val_swap_mul_swap_apply]
  simp only [show d - e₂ = 0 by omega, ↓reduceIte]
  split_ifs <;> omega

/-- Closed form of `⁅s.σ1, s.σinf⁆` when `e₃ = d`: the 3-cycle `(d - e₂ - 1, d - 1, d - e₂)`. -/
theorem singleCycleTriple_comm_σ1_σinf_of_e3_eq_deg (he3 : e₃ = d) :
    ⁅(singleCycleTriple d e₁ e₂ e₃ h).σ1, (singleCycleTriple d e₁ e₂ e₃ h).σinf⁆ =
      swap ⟨d - e₂ - 1, by have := h.three_le_deg; omega⟩
        ⟨d - e₂, by have := h.two_le_e2; have := h.e2_le_deg; omega⟩ *
      swap ⟨d - e₂ - 1, by have := h.three_le_deg; omega⟩
        ⟨d - 1, by have := h.three_le_deg; omega⟩ := by
  have hd := h.three_le_deg; have h1 := h.two_le_e1; have h2 := h.two_le_e2
  have hd2 := h.e2_le_deg; have hsum := h.sum_eq
  ext x
  rw [singleCycleTriple_comm_σ1_σinf_val h x, val_swap_mul_swap_apply]
  simp only [show d - e₂ ≠ 0 by omega, show e₃ - 1 + 1 = d by omega, ↓reduceIte]
  split_ifs <;> omega

/-- Closed form of `⁅s.σ1, s.σinf⁆` when `e₁ = d`: the 3-cycle `(d - e₂ - 1, d - e₂, e₃)`. -/
theorem singleCycleTriple_comm_σ1_σinf_of_e1_eq_deg (he1 : e₁ = d) :
    ⁅(singleCycleTriple d e₁ e₂ e₃ h).σ1, (singleCycleTriple d e₁ e₂ e₃ h).σinf⁆ =
      swap ⟨d - e₂ - 1, by have := h.three_le_deg; omega⟩
        ⟨e₃, by have := h.two_le_e2; have := h.sum_eq; omega⟩ *
      swap ⟨d - e₂ - 1, by have := h.three_le_deg; omega⟩
        ⟨d - e₂, by have := h.two_le_e2; have := h.e2_le_deg; omega⟩ := by
  have hd := h.three_le_deg; have h2 := h.two_le_e2; have h3 := h.two_le_e3
  have hd2 := h.e2_le_deg; have hd3 := h.e3_le_deg; have hsum := h.sum_eq
  ext x
  rw [singleCycleTriple_comm_σ1_σinf_val h x, val_swap_mul_swap_apply]
  simp only [show e₃ - 1 + 1 ≠ d by omega, show d - e₂ = e₃ - 1 by omega, ↓reduceIte]
  split_ifs <;> omega

/-- Closed form of `⁅s.σ1, s.σinf⁆` when `e₁, e₂, e₃ < d`: the double transposition
`(d - e₂ - 1, d - e₂)(e₃ - 1, e₃)`. -/
theorem singleCycleTriple_comm_σ1_σinf_of_lt (he1 : e₁ < d) (he2 : e₂ < d) (he3 : e₃ < d) :
    ⁅(singleCycleTriple d e₁ e₂ e₃ h).σ1, (singleCycleTriple d e₁ e₂ e₃ h).σinf⁆ =
      swap ⟨d - e₂ - 1, by have := h.three_le_deg; omega⟩
        ⟨d - e₂, by have := h.two_le_e2; omega⟩ *
      swap ⟨e₃ - 1, by have := h.two_le_e3; omega⟩ ⟨e₃, he3⟩ := by
  have hd := h.three_le_deg; have h1 := h.two_le_e1; have h2 := h.two_le_e2
  have h3 := h.two_le_e3; have hsum := h.sum_eq
  ext x
  rw [singleCycleTriple_comm_σ1_σinf_val h x, val_swap_mul_swap_apply]
  simp only [show d - e₂ ≠ 0 by omega, show e₃ - 1 + 1 ≠ d by omega,
    show d - e₂ ≠ e₃ - 1 by omega, ↓reduceIte]
  split_ifs <;> omega

/-- Sharp nontriviality criterion for `t.iteratedCommutator` on a connected genus-zero single-cycle
permutation triple: `⁅t.σ0, ⁅t.σ1, t.σinf⁆⁆ ≠ 1` if and only if `(d, e₁) ≠ (3, 3)` (equivalently,
the type is not `(3; 3, 2, 2)`). -/
theorem iteratedCommutator_ne_one_iff {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    t.iteratedCommutator ≠ 1 ↔ ¬ (d = 3 ∧ e₁ = 3) := by
  obtain ⟨τ, hτ⟩ := equivalent_iff_exists_smul_eq.mp (equivalent_singleCycleTriple h hconn ht)
  set s := singleCycleTriple d e₁ e₂ e₃ h
  have hconj : s.iteratedCommutator = τ * t.iteratedCommutator * τ⁻¹ := by
    rw [← hτ, iteratedCommutator_smul]
  have hiff : t.iteratedCommutator ≠ 1 ↔ s.iteratedCommutator ≠ 1 := by
    rw [hconj]
    constructor
    · intro hne heq
      apply hne
      have := congrArg (fun g => τ⁻¹ * g * τ) heq
      simpa [mul_assoc] using this
    · intro hne heq
      exact hne (by simp [heq])
  rw [hiff]
  have hd := h.three_le_deg
  have h1 := h.two_le_e1; have h2 := h.two_le_e2; have h3 := h.two_le_e3
  have hd1 := h.e1_le_deg; have hd2 := h.e2_le_deg; have hd3 := h.e3_le_deg
  have hsum := h.sum_eq
  constructor
  · intro hne ⟨hd3', he1'⟩
    subst hd3'; subst he1'
    have he2' : e₂ = 2 := by omega
    have he3' : e₃ = 2 := by omega
    subst he2'; subst he3'
    apply hne
    have hc := singleCycleTriple_comm_σ1_σinf_of_e1_eq_deg h rfl
    have h0_tab : ∀ x : Fin 3, s.σ0 x = (![2, 0, 1] : Fin 3 → Fin 3) x := by
      intro x; fin_cases x <;> simp [s, singleCycleTriple_σ0_apply]
    have hcomm : s.σ0 * ⁅s.σ1, s.σinf⁆ = ⁅s.σ1, s.σinf⁆ * s.σ0 := by
      rw [hc]
      ext x; simp only [Perm.mul_apply, h0_tab]; fin_cases x <;>
        simp [swap_apply_def, Fin.ext_iff]
    rw [iteratedCommutator, commutatorElement_def, hcomm]
    group
  · intro hne heq
    have hcomm : s.σ0 * ⁅s.σ1, s.σinf⁆ = ⁅s.σ1, s.σinf⁆ * s.σ0 := by
      rw [iteratedCommutator, commutatorElement_def] at heq
      calc
        s.σ0 * ⁅s.σ1, s.σinf⁆ =
            (s.σ0 * ⁅s.σ1, s.σinf⁆ * s.σ0⁻¹ * ⁅s.σ1, s.σinf⁆⁻¹) * ⁅s.σ1, s.σinf⁆ * s.σ0 := by
          group
        _ = 1 * ⁅s.σ1, s.σinf⁆ * s.σ0 := by rw [heq]
        _ = ⁅s.σ1, s.σinf⁆ * s.σ0 := by group
    have hσ0_val : ∀ x : Fin d, (s.σ0 x).val =
        if x.val + 1 < d - e₂ then x.val + 1
        else if x.val < d - e₂ then d - 1
        else if x.val < e₃ - 1 then x.val
        else if x.val = e₃ - 1 then if 0 < d - e₂ then 0 else d - 1
        else x.val - 1 := by
      intro x
      rw [singleCycleTriple_σ0_apply]
      simp only [apply_ite Fin.val, apply_dite Fin.val, dite_eq_ite]
    have hpt_ne : ∀ (x : Fin d), (s.σ0 (⁅s.σ1, s.σinf⁆ x)).val = (⁅s.σ1, s.σinf⁆ (s.σ0 x)).val :=
      fun x => by simpa [Perm.mul_apply] using congrArg (fun g : Perm (Fin d) => (g x).val) hcomm
    by_cases he2 : e₂ = d
    · have h0 := hpt_ne ⟨0, by omega⟩
      have hL1 : (⁅s.σ1, s.σinf⁆ ⟨0, by omega⟩).val = e₃ := by
        rw [singleCycleTriple_comm_σ1_σinf_val h]
        simp only [show d - e₂ = 0 by omega, ↓reduceIte]; omega
      have hL : (s.σ0 (⁅s.σ1, s.σinf⁆ ⟨0, by omega⟩)).val = e₃ - 1 := by
        rw [hσ0_val, hL1]; split_ifs <;> omega
      have hR1 : (s.σ0 ⟨0, by omega⟩).val = 0 := by
        rw [hσ0_val]; dsimp only; split_ifs <;> omega
      have hR : (⁅s.σ1, s.σinf⁆ (s.σ0 ⟨0, by omega⟩)).val = e₃ := by
        rw [singleCycleTriple_comm_σ1_σinf_val h, hR1]
        simp only [show d - e₂ = 0 by omega, ↓reduceIte]; omega
      omega
    · by_cases he3 : e₃ = d
      · have ha := hpt_ne ⟨d - e₂, by omega⟩
        have hL1 : (⁅s.σ1, s.σinf⁆ ⟨d - e₂, by omega⟩).val = d - e₂ - 1 := by
          rw [singleCycleTriple_comm_σ1_σinf_val h]
          simp only [show d - e₂ ≠ 0 by omega, show e₃ - 1 + 1 = d by omega, ↓reduceIte]
          split_ifs <;> omega
        have hL : (s.σ0 (⁅s.σ1, s.σinf⁆ ⟨d - e₂, by omega⟩)).val = d - 1 := by
          rw [hσ0_val, hL1]; split_ifs <;> omega
        have hR1 : (s.σ0 ⟨d - e₂, by omega⟩).val = d - e₂ := by
          rw [hσ0_val]; dsimp only; split_ifs <;> omega
        have hR : (⁅s.σ1, s.σinf⁆ (s.σ0 ⟨d - e₂, by omega⟩)).val = d - e₂ - 1 := by
          rw [singleCycleTriple_comm_σ1_σinf_val h, hR1]
          simp only [show d - e₂ ≠ 0 by omega, show e₃ - 1 + 1 = d by omega, ↓reduceIte]
          split_ifs <;> omega
        omega
      · by_cases he1 : e₁ = d
        · by_cases had2 : d - e₂ + 2 < d
          · have hpt := hpt_ne ⟨e₃, by omega⟩
            have hL1 : (⁅s.σ1, s.σinf⁆ ⟨e₃, by omega⟩).val = d - e₂ - 1 := by
              rw [singleCycleTriple_comm_σ1_σinf_val h]
              simp only [show e₃ - 1 + 1 ≠ d by omega, show d - e₂ = e₃ - 1 by omega, ↓reduceIte]
              split_ifs <;> omega
            have hL : (s.σ0 (⁅s.σ1, s.σinf⁆ ⟨e₃, by omega⟩)).val = d - 1 := by
              rw [hσ0_val, hL1]; split_ifs <;> omega
            have hR1 : (s.σ0 ⟨e₃, by omega⟩).val = d - e₂ := by
              rw [hσ0_val]; dsimp only; split_ifs <;> omega
            have hR : (⁅s.σ1, s.σinf⁆ (s.σ0 ⟨e₃, by omega⟩)).val = e₃ := by
              rw [singleCycleTriple_comm_σ1_σinf_val h, hR1]
              simp only [show e₃ - 1 + 1 ≠ d by omega, show d - e₂ = e₃ - 1 by omega, ↓reduceIte]
              split_ifs <;> omega
            omega
          · have hpt := hpt_ne ⟨d - e₂ - 2, by omega⟩
            have hL1 : (⁅s.σ1, s.σinf⁆ ⟨d - e₂ - 2, by omega⟩).val = d - e₂ - 2 := by
              rw [singleCycleTriple_comm_σ1_σinf_val h]
              simp only [show e₃ - 1 + 1 ≠ d by omega, show d - e₂ = e₃ - 1 by omega, ↓reduceIte]
              split_ifs <;> omega
            have hL : (s.σ0 (⁅s.σ1, s.σinf⁆ ⟨d - e₂ - 2, by omega⟩)).val = d - e₂ - 1 := by
              rw [hσ0_val, hL1]; split_ifs <;> omega
            have hR1 : (s.σ0 ⟨d - e₂ - 2, by omega⟩).val = d - e₂ - 1 := by
              rw [hσ0_val]; dsimp only; split_ifs <;> omega
            have hR : (⁅s.σ1, s.σinf⁆ (s.σ0 ⟨d - e₂ - 2, by omega⟩)).val = d - e₂ := by
              rw [singleCycleTriple_comm_σ1_σinf_val h, hR1]
              simp only [show e₃ - 1 + 1 ≠ d by omega, show d - e₂ = e₃ - 1 by omega, ↓reduceIte]
              split_ifs <;> omega
            omega
        · have ha := hpt_ne ⟨d - e₂, by omega⟩
          have hL1 : (⁅s.σ1, s.σinf⁆ ⟨d - e₂, by omega⟩).val = d - e₂ - 1 := by
            rw [singleCycleTriple_comm_σ1_σinf_val h]
            simp only [show d - e₂ ≠ 0 by omega, show e₃ - 1 + 1 ≠ d by omega,
              show d - e₂ ≠ e₃ - 1 by omega, ↓reduceIte]
            split_ifs <;> omega
          have hL : (s.σ0 (⁅s.σ1, s.σinf⁆ ⟨d - e₂, by omega⟩)).val = d - 1 := by
            rw [hσ0_val, hL1]; split_ifs <;> omega
          have hR1 : (s.σ0 ⟨d - e₂, by omega⟩).val = d - e₂ := by
            rw [hσ0_val]; dsimp only; split_ifs <;> omega
          have hR : (⁅s.σ1, s.σinf⁆ (s.σ0 ⟨d - e₂, by omega⟩)).val = d - e₂ - 1 := by
            rw [singleCycleTriple_comm_σ1_σinf_val h, hR1]
            simp only [show d - e₂ ≠ 0 by omega, show e₃ - 1 + 1 ≠ d by omega,
              show d - e₂ ≠ e₃ - 1 by omega, ↓reduceIte]
            split_ifs <;> omega
          omega

/-- Sharp nontriviality criterion for the reversed-order iterated commutator
`⁅t.σinf, ⁅t.σ1, t.σ0⁆⁆`: it is nontrivial if and only if `(d, e₃) ≠ (3, 3)`. -/
theorem commutator_σinf_σ1_σ0_ne_one_iff {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    ⁅t.σinf, ⁅t.σ1, t.σ0⁆⁆ ≠ 1 ↔ ¬ (d = 3 ∧ e₃ = 3) := by
  rw [commutator_σinf_σ1_σ0_eq, ne_eq, inv_eq_one, ← ne_eq]
  exact iteratedCommutator_ne_one_iff h.swap0Inf
    ((isConnected_reverse_iff t).mpr hconn)
    ((isSingleCycleOfLengths_reverse_iff t e₁ e₂ e₃).mpr ht)

end CommutatorClosedForm

end PermutationTriple

end TauCeti
