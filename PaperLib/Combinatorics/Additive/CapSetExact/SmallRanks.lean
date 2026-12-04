module

public import PaperLib.Combinatorics.Additive.CapSetExact.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Cap-Set Sizes and Classifications for Dimensions `r ≤ 3`

This module computes the exact cap-set maxima `Finset.capSetMaxCard r` (`a_3(r)`) for `r ≤ 3`,
and classifies extremal `4`-caps in `Fin 2 → ZMod 3` and `9`-caps in `Fin 3 → ZMod 3` up to
affine equivalence:

1. **Dimensions `r ≤ 2`**: `Finset.capSetMaxCard_zero` (`1`), `Finset.capSetMaxCard_one` (`2`),
   `Finset.unitSquareCap2` (`Q`), `Finset.capSetMaxCard_two` (`4`),
   `Finset.isCapSet_two_affine_equiv_unitSquareCap2`, and `Finset.card_unitSquareCap2_add_ge_eight`.
2. **Dimension `r = 3`**: `Finset.paraboloidCap3`, `Finset.capSetMaxCard_three` (`9`),
   `Finset.paraboloidCap3_slice_counts_slanted`, `Finset.not_capSlice_perm_432`, and
   `Finset.isCapSet_three_affine_equiv_paraboloidCap3`.

## Main declarations

* `Finset.capSetMaxCard_zero`, `Finset.capSetMaxCard_one`, `Finset.unitSquareCap2`,
  `Finset.unitSquareCap2_def`, `Finset.isCapSet_unitSquareCap2`, `Finset.card_unitSquareCap2`,
  `Finset.capSetMaxCard_two`, `Finset.isCapSet_two_affine_equiv_unitSquareCap2`,
  `Finset.card_unitSquareCap2_add_ge_eight`.
* `Finset.paraboloidCap3`, `Finset.paraboloidCap3_def`, `Finset.mem_paraboloidCap3`,
  `Finset.card_paraboloidCap3`, `Finset.isCapSet_paraboloidCap3`, `Finset.capSetMaxCard_three`,
  `Finset.paraboloidCap3_slice_counts_slanted`, `Finset.not_capSlice_perm_432`,
  `Finset.isCapSet_three_affine_equiv_paraboloidCap3`.
-/

@[expose] public section

open scoped BigOperators Pointwise

section Helpers

private lemma three_smul_zmod3 {G : Type*} [AddCommGroup G] [Module (ZMod 3) G] (x : G) :
    x + x + x = 0 := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  calc x + x + x = (1 + 1 + 1 : ZMod 3) • x := by simp [add_smul]
    _ = (3 : ZMod 3) • x := by norm_num
    _ = 0 := by rw [h3, zero_smul]

private lemma zmod3_sq_add_sq_eq_zero {a b : ZMod 3} (h : a ^ 2 + b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  revert a b h; decide

private lemma exists_gl_last_eq_dotProduct {r : ℕ} (α : Fin (r + 1) → ZMod 3) (hα : α ≠ 0) :
    ∃ M : Matrix.GeneralLinearGroup (Fin (r + 1)) (ZMod 3),
      ∀ x : Fin (r + 1) → ZMod 3, (M.1.mulVec x) (Fin.last r) = α ⬝ᵥ x := by
  classical
  have hex : ∃ i₀ : Fin (r + 1), α i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  let U : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 3) := Matrix.of fun i k ↦
    Fin.lastCases (α k) (fun i' ↦ if k = i₀.succAbove i' then 1 else 0) i
  let V : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 3) := Matrix.of fun k j ↦
    Fin.lastCases
      (if k = i₀ then (α i₀)⁻¹ else 0)
      (fun j' ↦ (if k = i₀.succAbove j' then 1 else 0) -
        (if k = i₀ then α (i₀.succAbove j') * (α i₀)⁻¹ else 0))
      j
  have hUV : U * V = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, U, V, Matrix.of_apply]
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, mul_inv_cancel₀ hi₀]
      | cast j' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_sub, mul_ite, mul_zero,
          Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hne : (Fin.last r : Fin (r + 1)) ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
        simp only [hne, ↓reduceIte]
        ring_nf
        rw [mul_assoc, mul_inv_cancel₀ hi₀, mul_one, sub_self]
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        have hne : i'.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last i').ne
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = i₀
        · simp [hk, (Fin.succAbove_ne i₀ i').symm]
        · simp [hk]
      | cast j' =>
        simp only [Fin.lastCases_castSucc, Fin.castSucc_inj]
        rw [Finset.sum_eq_single (i₀.succAbove i')
          (fun k _ hk ↦ by simp [hk]) (fun hc ↦ absurd (Finset.mem_univ _) hc)]
        have hne : i₀.succAbove i' ≠ i₀ := Fin.succAbove_ne i₀ i'
        simp [hne, Fin.succAbove_right_injective.eq_iff]
  have hVU : V * U = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_castSucc, U, V, Matrix.of_apply,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    cases k using Fin.succAboveCases i₀ with
    | x =>
      have hne' : ∀ j' : Fin r, i₀ ≠ i₀.succAbove j' := fun j' ↦ (Fin.succAbove_ne i₀ j').symm
      simp only [hne', ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
      by_cases hi : i = i₀
      · subst hi; simp [inv_mul_cancel₀ hi₀]
      · simp [hi]
    | p k' =>
      have hne : i₀.succAbove k' ≠ i₀ := Fin.succAbove_ne i₀ k'
      simp only [Fin.succAbove_right_injective.eq_iff, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ]
      by_cases hi : i = i₀
      · subst hi; simp; ring
      · simp [hi, sub_zero, add_zero]
  refine ⟨⟨U, V, hUV, hVU⟩, fun x ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply, Fin.lastCases_last]

private def blockLastMat {r : ℕ} (A : Matrix (Fin r) (Fin r) (ZMod 3))
    (u : Fin r → ZMod 3) (c : ZMod 3) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 3) :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases c (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ A i' j') j)
      i

private lemma blockLastMat_one {r : ℕ} :
    blockLastMat (1 : Matrix (Fin r) (Fin r) (ZMod 3)) 0 1 = 1 := by
  ext i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => simp [blockLastMat, Matrix.one_apply]
    | cast k => simp [blockLastMat, Matrix.one_apply, (Fin.castSucc_lt_last k).ne']
  | cast i' =>
    cases j using Fin.lastCases with
    | last => simp [blockLastMat, Matrix.one_apply, (Fin.castSucc_lt_last i').ne]
    | cast k => simp [blockLastMat, Matrix.one_apply, Fin.castSucc_inj]

private lemma blockLastMat_mul {r : ℕ} (A B : Matrix (Fin r) (Fin r) (ZMod 3))
    (u v : Fin r → ZMod 3) (c d : ZMod 3) :
    blockLastMat A u c * blockLastMat B v d =
      blockLastMat (A * B) (A.mulVec v + d • u) (c * d) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, blockLastMat, Matrix.of_apply]
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases <;> simp
  | cast i' =>
    cases j using Fin.lastCases with
    | last => simp [Matrix.mulVec, dotProduct, mul_comm, add_comm]
    | cast j' => simp

private def blockLastGL {r : ℕ} (M : Matrix.GeneralLinearGroup (Fin r) (ZMod 3))
    (u : Fin r → ZMod 3) (c : ZMod 3) (hc : c ≠ 0) :
    Matrix.GeneralLinearGroup (Fin (r + 1)) (ZMod 3) :=
  ⟨blockLastMat M.1 u c, blockLastMat M⁻¹.1 (-c⁻¹ • M⁻¹.1.mulVec u) c⁻¹,
    by
      rw [blockLastMat_mul, M.mul_inv, mul_inv_cancel₀ hc, blockLastMat_one.symm]
      congr 1
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, M.mul_inv, Matrix.one_mulVec,
        neg_smul, neg_add_cancel],
    by
      rw [blockLastMat_mul, M.inv_mul, inv_mul_cancel₀ hc, blockLastMat_one.symm]
      congr 1
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hc, neg_smul, one_smul, add_neg_cancel]⟩

private lemma blockLastGL_mulVec_snoc {r : ℕ} (M : Matrix.GeneralLinearGroup (Fin r) (ZMod 3))
    (u : Fin r → ZMod 3) (c : ZMod 3) (hc : c ≠ 0) (v : Fin r → ZMod 3) (z : ZMod 3) :
    (blockLastGL M u c hc).1.mulVec (Fin.snoc v z) = Fin.snoc (M.1.mulVec v + z • u) (c * z) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, blockLastGL, blockLastMat,
    Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]
  cases i using Fin.lastCases with
  | last => simp
  | cast i' => simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma affine_image_comp {r : ℕ}
    (M₁ M₂ : Matrix.GeneralLinearGroup (Fin r) (ZMod 3)) (b₁ b₂ : Fin r → ZMod 3)
    (A : Finset (Fin r → ZMod 3)) :
    ((A.image fun x ↦ M₁.1.mulVec x + b₁).image fun y ↦ M₂.1.mulVec y + b₂) =
      A.image fun x ↦ (M₂ * M₁).1.mulVec x + (M₂.1.mulVec b₁ + b₂) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun x _ ↦ ?_
  simp only [Function.comp_apply, Units.val_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

end Helpers

namespace Finset

/-! ### 1. Dimensions `r ≤ 2`, `4`-Cap Uniqueness, and Sumset Bound -/

section SmallDimensions

/-- `Finset.capSetMaxCard 0 = 1`. -/
@[simp]
theorem capSetMaxCard_zero : capSetMaxCard 0 = 1 :=
  le_antisymm (by simpa using capSetMaxCard_le_three_pow 0) (one_le_capSetMaxCard 0)

/-- `Finset.capSetMaxCard 1 = 2`. -/
@[simp]
theorem capSetMaxCard_one : capSetMaxCard 1 = 2 := by
  refine capSetMaxCard_eq_iff.mpr ⟨⟨{![0], ![1]}, ?_, ?_⟩, ?_⟩
  · intro x hx y hy z hz hxyz
    simp only [mem_insert, mem_singleton] at hx hy hz
    have h01 : ∀ a b c : ZMod 3, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
        a + b + c = 0 → a = b ∧ b = c := by decide
    have h := h01 (x 0) (y 0) (z 0) (by rcases hx with rfl | rfl <;> simp)
      (by rcases hy with rfl | rfl <;> simp) (by rcases hz with rfl | rfl <;> simp)
      (congrFun hxyz 0)
    exact ⟨funext fun i ↦ by fin_cases i; exact h.1, funext fun i ↦ by fin_cases i; exact h.2⟩
  · have hne : (![0] : Fin 1 → ZMod 3) ≠ ![1] := fun h ↦ absurd (congrFun h 0) (by decide)
    simp [hne]
  · intro A hA
    by_contra hlt
    push Not at hlt
    have hcard : A.card = 3 := le_antisymm
      ((card_le_univ A).trans_eq (by simp [Fintype.card_pi, ZMod.card])) hlt
    have huniv : A = univ := eq_univ_of_card A (by simp [hcard, Fintype.card_pi, ZMod.card])
    have hsum : (![0] : Fin 1 → ZMod 3) + ![1] + ![2] = 0 := by ext i; fin_cases i; decide
    have h01 := (hA ![0] (huniv ▸ mem_univ _) ![1] (huniv ▸ mem_univ _)
      ![2] (huniv ▸ mem_univ _) hsum).1
    exact absurd (congrFun h01 0) (by decide)

/-- The canonical `4`-cap `{(0, 0), (0, 1), (1, 0), (1, 1)}` in `Fin 2 → ZMod 3`. -/
def unitSquareCap2 : Finset (Fin 2 → ZMod 3) :=
  {![0, 0], ![0, 1], ![1, 0], ![1, 1]}

theorem unitSquareCap2_def :
    unitSquareCap2 = ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)) :=
  rfl

/-- `Finset.unitSquareCap2` is a cap set in `Fin 2 → ZMod 3`. -/
theorem isCapSet_unitSquareCap2 : unitSquareCap2.IsCapSet :=
  isCapSet_finTwo_unitSquare.1

/-- `Finset.unitSquareCap2` has cardinality `4`. -/
@[simp]
theorem card_unitSquareCap2 : unitSquareCap2.card = 4 :=
  isCapSet_finTwo_unitSquare.2

private lemma exists_gl_two_normalize_basis {v₁ v₂ : Fin 2 → ZMod 3}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) (hadd : v₁ + v₂ ≠ 0) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
      M.1.mulVec v₁ = ![1, 0] ∧ M.1.mulVec v₂ = ![0, 1] := by
  let V : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of fun i j ↦ if j = 0 then v₁ i else v₂ i
  have hdet : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0 := by
    intro h0
    have hcomb : v₁ 0 • v₂ = v₂ 0 • v₁ := by
      ext i; fin_cases i
      · simp [Pi.smul_apply, smul_eq_mul]; ring
      · change v₁ 0 * v₂ 1 = v₂ 0 * v₁ 1
        exact eq_of_sub_eq_zero h0
    have h012 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    by_cases h10 : v₁ 0 = 0
    · have h20 : v₂ 0 = 0 := by
        have h11 : v₁ 1 ≠ 0 := fun h ↦ hv₁ (funext fun i ↦ by fin_cases i <;> assumption)
        have hm : v₂ 0 * v₁ 1 = 0 := by simpa [h10] using h0.symm
        exact (mul_eq_zero.mp hm).resolve_right h11
      have h11 : v₁ 1 ≠ 0 := fun h ↦ hv₁ (funext fun i ↦ by fin_cases i <;> assumption)
      have h21 : v₂ 1 ≠ 0 := fun h ↦ hv₂ (funext fun i ↦ by fin_cases i <;> assumption)
      rcases h012 (v₁ 1) with hv1 | hv1 | hv1 <;> rcases h012 (v₂ 1) with hv2 | hv2 | hv2
      all_goals try exact absurd hv1 h11
      all_goals try exact absurd hv2 h21
      · exact hne (funext fun i ↦ by fin_cases i <;> simp [h10, h20, hv1, hv2])
      · exact hadd (funext fun i ↦ by
          fin_cases i
          · simp [h10, h20]
          · change v₁ 1 + v₂ 1 = 0; rw [hv1, hv2]; decide)
      · exact hadd (funext fun i ↦ by
          fin_cases i
          · simp [h10, h20]
          · change v₁ 1 + v₂ 1 = 0; rw [hv1, hv2]; decide)
      · exact hne (funext fun i ↦ by fin_cases i <;> simp [h10, h20, hv1, hv2])
    · have hv2_eq : v₂ = (v₂ 0 * (v₁ 0)⁻¹) • v₁ := by
        calc v₂ = ((v₁ 0)⁻¹ * v₁ 0) • v₂ := by rw [inv_mul_cancel₀ h10, one_smul]
          _ = (v₁ 0)⁻¹ • (v₁ 0 • v₂) := by rw [smul_smul]
          _ = (v₁ 0)⁻¹ • (v₂ 0 • v₁) := by rw [hcomb]
          _ = (v₂ 0 * (v₁ 0)⁻¹) • v₁ := by rw [smul_smul, mul_comm]
      rcases h012 (v₂ 0 * (v₁ 0)⁻¹) with hc | hc | hc
      · apply hv₂; rw [hv2_eq, hc, zero_smul]
      · apply hne; rw [hv2_eq, hc, one_smul]
      · apply hadd; rw [hv2_eq, hc]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h3z : (1 + 2 : ZMod 3) = 0 := rfl
        change v₁ i + 2 * v₁ i = 0
        linear_combination (v₁ i) * h3z
  let d := (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1)⁻¹
  have hd : d * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) = 1 := inv_mul_cancel₀ hdet
  let U : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    Matrix.of ![![d * v₂ 1, -d * v₂ 0], ![-d * v₁ 1, d * v₁ 0]]
  have hUV : U * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  have hVU : V * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  have hV1 : V.mulVec ![1, 0] = v₁ := by
    ext i; fin_cases i <;> simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hV2 : V.mulVec ![0, 1] = v₂ := by
    ext i; fin_cases i <;> simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨U, V, hUV, hVU⟩, ?_, ?_⟩
  · change U.mulVec v₁ = ![1, 0]
    rw [← hV1, Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]
  · change U.mulVec v₂ = ![0, 1]
    rw [← hV2, Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]

private lemma capSet_two_normalized_mem_tri {C : Finset (Fin 2 → ZMod 3)} (hC : C.IsCapSet)
    (h00 : ![0, 0] ∈ C) (h10 : ![1, 0] ∈ C) (h01 : ![0, 1] ∈ C)
    {w : Fin 2 → ZMod 3} (hw : w ∈ C) (hne00 : w ≠ ![0, 0]) (hne10 : w ≠ ![1, 0])
    (hne01 : w ≠ ![0, 1]) :
    w = ![1, 1] ∨ w = ![1, 2] ∨ w = ![2, 1] := by
  have h1 : w + ![0, 0] + ![1, 0] ≠ 0 := fun h ↦ hne00 (hC w hw _ h00 _ h10 h).1
  have h2 : w + ![0, 0] + ![0, 1] ≠ 0 := fun h ↦ hne00 (hC w hw _ h00 _ h01 h).1
  have h3 : w + ![1, 0] + ![0, 1] ≠ 0 := fun h ↦
    hne10 (hC w hw _ h10 _ h01 (by linear_combination h)).1
  have hw_eq : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  have h012 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases h012 (w 0) with h0 | h0 | h0 <;> rcases h012 (w 1) with h1' | h1' | h1'
  · have hw00 : w = ![0, 0] := by rw [hw_eq, h0, h1']
    exact absurd hw00 hne00
  · have hw01 : w = ![0, 1] := by rw [hw_eq, h0, h1']
    exact absurd hw01 hne01
  · exfalso; apply h2; rw [hw_eq, h0, h1']; decide
  · have hw10 : w = ![1, 0] := by rw [hw_eq, h0, h1']
    exact absurd hw10 hne10
  · exact Or.inl (by rw [hw_eq, h0, h1'])
  · exact Or.inr (Or.inl (by rw [hw_eq, h0, h1']))
  · exfalso; apply h1; rw [hw_eq, h0, h1']; decide
  · exact Or.inr (Or.inr (by rw [hw_eq, h0, h1']))
  · exfalso; apply h3; rw [hw_eq, h0, h1']; decide

private lemma capSet_two_tri_disjoint {C : Finset (Fin 2 → ZMod 3)} (hC : C.IsCapSet)
    (h00 : ![0, 0] ∈ C) (h10 : ![1, 0] ∈ C) (h01 : ![0, 1] ∈ C) :
    ¬ ((![1, 1] ∈ C ∧ ![1, 2] ∈ C) ∨ (![1, 1] ∈ C ∧ ![2, 1] ∈ C) ∨
        (![1, 2] ∈ C ∧ ![2, 1] ∈ C)) := by
  rintro (⟨h11, h12⟩ | ⟨h11, h21⟩ | ⟨h12, h21⟩)
  · have hsum : (![1, 0] : Fin 2 → ZMod 3) + ![1, 1] + ![1, 2] = 0 := by
      ext i; fin_cases i <;> decide
    exact absurd (congrFun (hC _ h10 _ h11 _ h12 hsum).1 1) (by decide)
  · have hsum : (![0, 1] : Fin 2 → ZMod 3) + ![1, 1] + ![2, 1] = 0 := by
      ext i; fin_cases i <;> decide
    exact absurd (congrFun (hC _ h01 _ h11 _ h21 hsum).1 0) (by decide)
  · have hsum : (![0, 0] : Fin 2 → ZMod 3) + ![1, 2] + ![2, 1] = 0 := by
      ext i; fin_cases i <;> decide
    exact absurd (congrFun (hC _ h00 _ h12 _ h21 hsum).1 0) (by decide)

private lemma exists_affine_two_three_pts {A : Finset (Fin 2 → ZMod 3)} (hA : A.IsCapSet)
    (h3 : 3 ≤ A.card) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3), ∃ b : Fin 2 → ZMod 3,
      ![0, 0] ∈ A.image (fun x ↦ M.1.mulVec x + b) ∧
      ![1, 0] ∈ A.image (fun x ↦ M.1.mulVec x + b) ∧
      ![0, 1] ∈ A.image (fun x ↦ M.1.mulVec x + b) := by
  obtain ⟨p₀, hp₀⟩ := card_pos.mp (by omega : 0 < A.card)
  let B := A.image fun x ↦ x - p₀
  have hBcap : B.IsCapSet := by
    simpa [B, sub_eq_add_neg] using
      (isCapSet_image_affine_iff (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (-p₀) A).mpr hA
  have hBcard : B.card = A.card := by
    simpa [B, sub_eq_add_neg] using
      card_image_affine (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (-p₀) A
  have h0B : 0 ∈ B := mem_image.mpr ⟨p₀, hp₀, sub_self p₀⟩
  have hBe_card : 2 ≤ (B.erase 0).card := by rw [card_erase_of_mem h0B]; omega
  obtain ⟨v₁, hv₁⟩ := card_pos.mp (by omega : 0 < (B.erase 0).card)
  have hBee_card : 1 ≤ ((B.erase 0).erase v₁).card := by rw [card_erase_of_mem hv₁]; omega
  obtain ⟨v₂, hv₂⟩ := card_pos.mp (by omega : 0 < ((B.erase 0).erase v₁).card)
  rcases mem_erase.mp hv₁ with ⟨hv₁_ne0, hv₁B⟩
  rcases mem_erase.mp hv₂ with ⟨hv₂_ne1, hv₂e⟩
  rcases mem_erase.mp hv₂e with ⟨hv₂_ne0, hv₂B⟩
  have hadd : v₁ + v₂ ≠ 0 := fun h ↦ hv₁_ne0 <| by
    have h01 := (hBcap 0 h0B v₁ hv₁B v₂ hv₂B (by rw [zero_add, h])).1
    exact h01.symm
  obtain ⟨M, hM1, hM2⟩ := exists_gl_two_normalize_basis hv₁_ne0 hv₂_ne0 hv₂_ne1.symm hadd
  refine ⟨M, -(M.1.mulVec p₀), ?_, ?_, ?_⟩
  · refine mem_image.mpr ⟨p₀, hp₀, ?_⟩
    rw [add_neg_cancel]
    ext i; fin_cases i <;> rfl
  · refine mem_image.mpr ?_
    rcases mem_image.mp hv₁B with ⟨x₁, hx₁, rfl⟩
    refine ⟨x₁, hx₁, ?_⟩
    rw [← sub_eq_add_neg, ← Matrix.mulVec_sub]
    exact hM1
  · refine mem_image.mpr ?_
    rcases mem_image.mp hv₂B with ⟨x₂, hx₂, rfl⟩
    refine ⟨x₂, hx₂, ?_⟩
    rw [← sub_eq_add_neg, ← Matrix.mulVec_sub]
    exact hM2

/-- `Finset.capSetMaxCard 2 = 4`. -/
@[simp]
theorem capSetMaxCard_two : capSetMaxCard 2 = 4 := by
  refine capSetMaxCard_eq_iff.mpr ⟨⟨unitSquareCap2, isCapSet_unitSquareCap2, card_unitSquareCap2⟩,
    fun A hA ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨M, b, h00, h10, h01⟩ := exists_affine_two_three_pts hA (by omega)
  let C := A.image fun x ↦ M.1.mulVec x + b
  have hCcap : C.IsCapSet := (isCapSet_image_affine_iff M b A).mpr hA
  have hCcard : 5 ≤ C.card := by rw [card_image_affine]; omega
  let T : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![0, 1]}
  have hTsub : T ⊆ C := by
    intro x hx; simp only [T, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hTcard : T.card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  have hdiff_card : 2 ≤ (C \ T).card := by rw [card_sdiff_of_subset hTsub]; omega
  obtain ⟨w₁, hw₁⟩ := card_pos.mp (by omega : 0 < (C \ T).card)
  obtain ⟨w₂, hw₂⟩ := card_pos.mp
    (by rw [card_erase_of_mem hw₁]; omega : 0 < ((C \ T).erase w₁).card)
  rcases mem_sdiff.mp hw₁ with ⟨hw₁C, hw₁T⟩
  rcases mem_erase.mp hw₂ with ⟨hw₂_ne, hw₂s⟩
  rcases mem_sdiff.mp hw₂s with ⟨hw₂C, hw₂T⟩
  have hmem : ∀ w ∈ C \ T, w = ![1, 1] ∨ w = ![1, 2] ∨ w = ![2, 1] := fun w hw ↦ by
    rcases mem_sdiff.mp hw with ⟨hwC, hwT⟩
    exact capSet_two_normalized_mem_tri hCcap h00 h10 h01 hwC
      (fun h ↦ hwT (by simp [T, h])) (fun h ↦ hwT (by simp [T, h])) (fun h ↦ hwT (by simp [T, h]))
  have htri1 := hmem w₁ hw₁
  have htri2 := hmem w₂ hw₂s
  have hdisj := capSet_two_tri_disjoint hCcap h00 h10 h01
  rcases htri1 with rfl | rfl | rfl <;> rcases htri2 with rfl | rfl | rfl
  all_goals first | exact hw₂_ne rfl | exact hdisj (by tauto)

/-- Every `4`-cap in `Fin 2 → ZMod 3` is affinely equivalent to `Finset.unitSquareCap2`. -/
theorem isCapSet_two_affine_equiv_unitSquareCap2 {A : Finset (Fin 2 → ZMod 3)}
    (hA : A.IsCapSet) (hcard : A.card = 4) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3), ∃ b : Fin 2 → ZMod 3,
      A.image (fun x ↦ M.1.mulVec x + b) = unitSquareCap2 := by
  obtain ⟨M, b, h00, h10, h01⟩ := exists_affine_two_three_pts hA (by omega)
  let C := A.image fun x ↦ M.1.mulVec x + b
  have hCcap : C.IsCapSet := (isCapSet_image_affine_iff M b A).mpr hA
  have hCcard : C.card = 4 := (card_image_affine M b A).trans hcard
  let T : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![0, 1]}
  have hTsub : T ⊆ C := by
    intro x hx; simp only [T, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hne01 : (![0, 0] : Fin 2 → ZMod 3) ≠ ![1, 0] := fun h ↦ absurd (congrFun h 0) (by decide)
  have hne02 : (![0, 0] : Fin 2 → ZMod 3) ≠ ![0, 1] := fun h ↦ absurd (congrFun h 1) (by decide)
  have hne12 : (![1, 0] : Fin 2 → ZMod 3) ≠ ![0, 1] := fun h ↦ absurd (congrFun h 0) (by decide)
  have hTcard : T.card = 3 := by simp [T, hne01, hne02, hne12]
  have hdiff_card : (C \ T).card = 1 := by rw [card_sdiff_of_subset hTsub, hCcard, hTcard]
  obtain ⟨w, hw_eq⟩ := card_eq_one.mp hdiff_card
  have hw_mem : w ∈ C \ T := hw_eq ▸ mem_singleton_self w
  rcases mem_sdiff.mp hw_mem with ⟨hwC, hwT⟩
  have hC_eq : C = insert w T := by
    rw [← sdiff_union_of_subset hTsub, hw_eq, singleton_union]
  have htri := capSet_two_normalized_mem_tri hCcap h00 h10 h01 hwC
    (fun h ↦ hwT (by simp [T, h])) (fun h ↦ hwT (by simp [T, h])) (fun h ↦ hwT (by simp [T, h]))
  rcases htri with rfl | rfl | rfl
  · refine ⟨M, b, ?_⟩
    change C = unitSquareCap2
    rw [hC_eq]; ext x; simp only [T, unitSquareCap2_def, mem_insert, mem_singleton]; tauto
  · let S₁ : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![1, 0], ![1, 1]]
    let S₁' : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![1, 0], ![2, 1]]
    have h12 : S₁ * S₁' = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    have h21 : S₁' * S₁ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    let G₁ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) := ⟨S₁, S₁', h12, h21⟩
    refine ⟨G₁ * M, G₁.1.mulVec b, ?_⟩
    rw [← add_zero (G₁.1.mulVec b), ← affine_image_comp M G₁ b 0]
    change C.image (fun y ↦ G₁.1.mulVec y + 0) = unitSquareCap2
    rw [hC_eq]
    ext x
    simp only [T, unitSquareCap2_def, add_zero, mem_image, mem_insert, mem_singleton]
    have hm00 : G₁.1.mulVec ![0, 0] = ![0, 0] := by
      change S₁.mulVec ![0, 0] = ![0, 0]; ext i; fin_cases i <;> decide
    have hm10 : G₁.1.mulVec ![1, 0] = ![1, 1] := by
      change S₁.mulVec ![1, 0] = ![1, 1]; ext i; fin_cases i <;> decide
    have hm01 : G₁.1.mulVec ![0, 1] = ![0, 1] := by
      change S₁.mulVec ![0, 1] = ![0, 1]; ext i; fin_cases i <;> decide
    have hm12 : G₁.1.mulVec ![1, 2] = ![1, 0] := by
      change S₁.mulVec ![1, 2] = ![1, 0]; ext i; fin_cases i <;> decide
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      · simp [hm12]
      · simp [hm00]
      · simp [hm10]
      · simp [hm01]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨![0, 0], Or.inr (Or.inl rfl), hm00⟩
      · exact ⟨![0, 1], Or.inr (Or.inr (Or.inr rfl)), hm01⟩
      · exact ⟨![1, 2], Or.inl rfl, hm12⟩
      · exact ⟨![1, 0], Or.inr (Or.inr (Or.inl rfl)), hm10⟩
  · let S₂ : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![1, 1], ![0, 1]]
    let S₂' : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![1, 2], ![0, 1]]
    have h12 : S₂ * S₂' = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    have h21 : S₂' * S₂ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    let G₂ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) := ⟨S₂, S₂', h12, h21⟩
    refine ⟨G₂ * M, G₂.1.mulVec b, ?_⟩
    rw [← add_zero (G₂.1.mulVec b), ← affine_image_comp M G₂ b 0]
    change C.image (fun y ↦ G₂.1.mulVec y + 0) = unitSquareCap2
    rw [hC_eq]
    ext x
    simp only [T, unitSquareCap2_def, add_zero, mem_image, mem_insert, mem_singleton]
    have hm00 : G₂.1.mulVec ![0, 0] = ![0, 0] := by
      change S₂.mulVec ![0, 0] = ![0, 0]; ext i; fin_cases i <;> decide
    have hm10 : G₂.1.mulVec ![1, 0] = ![1, 0] := by
      change S₂.mulVec ![1, 0] = ![1, 0]; ext i; fin_cases i <;> decide
    have hm01 : G₂.1.mulVec ![0, 1] = ![1, 1] := by
      change S₂.mulVec ![0, 1] = ![1, 1]; ext i; fin_cases i <;> decide
    have hm21 : G₂.1.mulVec ![2, 1] = ![0, 1] := by
      change S₂.mulVec ![2, 1] = ![0, 1]; ext i; fin_cases i <;> decide
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      · simp [hm21]
      · simp [hm00]
      · simp [hm10]
      · simp [hm01]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨![0, 0], Or.inr (Or.inl rfl), hm00⟩
      · exact ⟨![2, 1], Or.inl rfl, hm21⟩
      · exact ⟨![1, 0], Or.inr (Or.inr (Or.inl rfl)), hm10⟩
      · exact ⟨![0, 1], Or.inr (Or.inr (Or.inr rfl)), hm01⟩

private lemma unitSquareCap2_compl_shift_dec :
    ∀ d₀ : Fin 2 → ZMod 3, d₀ ≠ 0 →
      (univ.filter fun t : Fin 2 → ZMod 3 ↦
        t ∉ unitSquareCap2 ∧ t + d₀ ∉ unitSquareCap2).card ≤ 2 ∨
      ((univ.filter fun t : Fin 2 → ZMod 3 ↦
          t ∉ unitSquareCap2 ∧ t + d₀ ∉ unitSquareCap2).card = 3 ∧
        ¬ (∀ a ∈ univ.filter (fun t : Fin 2 → ZMod 3 ↦
              t ∉ unitSquareCap2 ∧ t + d₀ ∉ unitSquareCap2),
            ∀ b ∈ univ.filter (fun t : Fin 2 → ZMod 3 ↦
              t ∉ unitSquareCap2 ∧ t + d₀ ∉ unitSquareCap2),
            ∀ c ∈ univ.filter (fun t : Fin 2 → ZMod 3 ↦
              t ∉ unitSquareCap2 ∧ t + d₀ ∉ unitSquareCap2),
            a + b + c = 0 → a = b ∧ b = c)) := by
  decide

/-- For every `3`-cap `S ⊆ Fin 2 → ZMod 3`, the sumset `Finset.unitSquareCap2 + S` has
cardinality at least `8`. -/
theorem card_unitSquareCap2_add_ge_eight {S : Finset (Fin 2 → ZMod 3)}
    (hS : S.IsCapSet) (hcard : S.card = 3) :
    8 ≤ (unitSquareCap2 + S).card := by
  classical
  by_contra hlt
  push Not at hlt
  have hcompl_card : 2 ≤ (univ \ (unitSquareCap2 + S)).card := by
    have hsub : unitSquareCap2 + S ⊆ univ := subset_univ _
    rw [card_sdiff_of_subset hsub, card_univ, Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (univ \ (unitSquareCap2 + S)).card)
  obtain ⟨v, hv⟩ := card_pos.mp
    (by rw [card_erase_of_mem hu]; omega : 0 < ((univ \ (unitSquareCap2 + S)).erase u).card)
  rcases mem_sdiff.mp hu with ⟨_, hu_not⟩
  rcases mem_erase.mp hv with ⟨hvu, hvs⟩
  rcases mem_sdiff.mp hvs with ⟨_, hv_not⟩
  let T : Finset (Fin 2 → ZMod 3) := S.image fun s ↦ u - s
  have hTcap : T.IsCapSet := by
    have hT_eq : T = S.image fun s ↦
        (-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)).1.mulVec s + u := by
      refine image_congr fun s _ ↦ ?_
      change u - s = (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).mulVec s + u
      rw [Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg, add_comm]
    rw [hT_eq]
    exact (isCapSet_image_affine_iff (-1) u S).mpr hS
  have hTcard : T.card = 3 := by
    simpa [T] using (card_image_of_injective S (fun x y h ↦ sub_right_inj.mp h)).trans hcard
  let d : Fin 2 → ZMod 3 := v - u
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hvu
  have hT_sub : T ⊆ univ.filter fun t ↦ t ∉ unitSquareCap2 ∧ t + d ∉ unitSquareCap2 := by
    intro t ht
    rcases mem_image.mp ht with ⟨s, hs, rfl⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro hq
      apply hu_not
      rw [mem_add]
      exact ⟨u - s, hq, s, hs, sub_add_cancel u s⟩
    · intro hq
      apply hv_not
      rw [mem_add]
      exact ⟨u - s + d, hq, s, hs, by simp [d, sub_eq_add_neg]; abel⟩
  let F := univ.filter fun t : Fin 2 → ZMod 3 ↦ t ∉ unitSquareCap2 ∧ t + d ∉ unitSquareCap2
  rcases unitSquareCap2_compl_shift_dec d hd_ne with hle2 | ⟨hF3, hFnot⟩
  · have hle : T.card ≤ 2 := (card_le_card hT_sub).trans hle2
    omega
  · have hF3' : F.card = 3 := hF3
    have hTF : T = F := eq_of_subset_of_card_le hT_sub (by omega)
    exact hFnot fun a ha b hb c hc hsum ↦
      hTcap a (hTF ▸ ha) b (hTF ▸ hb) c (hTF ▸ hc) hsum

end SmallDimensions

/-! ### 2. `a_3(3) = 9` and Affine Uniqueness of `9`-Caps -/

section DimThree

/-- The paraboloid `9`-cap `{(x, y, x^2 + y^2) : x, y ∈ ZMod 3}` in `Fin 3 → ZMod 3`. -/
def paraboloidCap3 : Finset (Fin 3 → ZMod 3) :=
  univ.filter fun v ↦ v 2 = (v 0) ^ 2 + (v 1) ^ 2

theorem paraboloidCap3_def :
    paraboloidCap3 = univ.filter (fun v : Fin 3 → ZMod 3 ↦ v 2 = (v 0) ^ 2 + (v 1) ^ 2) :=
  rfl

@[simp, grind =]
theorem mem_paraboloidCap3 {v : Fin 3 → ZMod 3} :
    v ∈ paraboloidCap3 ↔ v 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp [paraboloidCap3_def]

/-- `Finset.paraboloidCap3` has cardinality `9`. -/
@[simp]
theorem card_paraboloidCap3 : paraboloidCap3.card = 9 := by
  have hbij : paraboloidCap3.card = (univ : Finset (Fin 2 → ZMod 3)).card := by
    refine card_bij (fun v _ ↦ ![v 0, v 1]) (fun _ _ ↦ mem_univ _)
      (fun u hu v hv heq ↦ ?_)
      (fun w _ ↦ ⟨![w 0, w 1, (w 0) ^ 2 + (w 1) ^ 2],
        mem_paraboloidCap3.mpr rfl, by ext i; fin_cases i <;> rfl⟩)
    have h0 : u 0 = v 0 := congrFun heq 0
    have h1 : u 1 = v 1 := congrFun heq 1
    ext i; fin_cases i
    · exact h0
    · exact h1
    · change u 2 = v 2
      rw [mem_paraboloidCap3.mp hu, mem_paraboloidCap3.mp hv, h0, h1]
  rw [hbij, card_univ, Fintype.card_pi]
  simp [ZMod.card]

/-- `Finset.paraboloidCap3` is a cap set in `Fin 3 → ZMod 3`. -/
theorem isCapSet_paraboloidCap3 : paraboloidCap3.IsCapSet := by
  intro x hx y hy z hz hxyz
  rw [mem_paraboloidCap3] at hx hy hz
  have h0 : z 0 = -(x 0 + y 0) := eq_neg_of_add_eq_zero_right (congrFun hxyz 0)
  have h1 : z 1 = -(x 1 + y 1) := eq_neg_of_add_eq_zero_right (congrFun hxyz 1)
  have h2 : x 2 + y 2 + z 2 = 0 := congrFun hxyz 2
  rw [hx, hy, hz, h0, h1] at h2
  have h3 : (3 : ZMod 3) = 0 := rfl
  have hid : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 0 := by
    have hring : (x 0 ^ 2 + x 1 ^ 2) + (y 0 ^ 2 + y 1 ^ 2) +
        ((-(x 0 + y 0)) ^ 2 + (-(x 1 + y 1)) ^ 2) =
        -(x 0 - y 0) ^ 2 - (x 1 - y 1) ^ 2 +
          3 * (x 0 ^ 2 + y 0 ^ 2 + x 1 ^ 2 + y 1 ^ 2) := by ring
    rw [h3, zero_mul, add_zero] at hring
    rw [hring] at h2
    linear_combination -h2
  obtain ⟨hx0, hx1⟩ := zmod3_sq_add_sq_eq_zero hid
  have hxy : x = y := by
    ext i; fin_cases i
    · exact sub_eq_zero.mp hx0
    · exact sub_eq_zero.mp hx1
    · change x 2 = y 2
      rw [hx, hy, sub_eq_zero.mp hx0, sub_eq_zero.mp hx1]
  refine ⟨hxy, ?_⟩
  subst hxy
  have h3x := three_smul_zmod3 x
  exact (add_left_cancel (hxyz.trans h3x.symm)).symm

/-- `Finset.capSetMaxCard 3 = 9`. -/
@[simp]
theorem capSetMaxCard_three : capSetMaxCard 3 = 9 := by
  refine capSetMaxCard_eq_iff.mpr
    ⟨⟨paraboloidCap3, isCapSet_paraboloidCap3, card_paraboloidCap3⟩, fun A hA ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨B, hBA, hBcard⟩ := exists_subset_card_eq (by omega : 10 ≤ A.card)
  have hBcap : B.IsCapSet := hA.subset hBA
  have hsum := sum_sq_card_capSlice B
  rw [hBcard] at hsum
  norm_num at hsum
  have hsum3 : ∀ f : ZMod 3 → ℕ, ∑ c : ZMod 3, f c = f 0 + f 1 + f 2 := fun f ↦ Fin.sum_univ_three f
  have hle36 : ∀ α ∈ (univ : Finset (Fin 3 → ZMod 3)).erase 0,
      ∑ c : ZMod 3, (B.capSlice α c).card ^ 2 ≤ 36 := fun α hα ↦ by
    have hα0 : α ≠ 0 := (mem_erase.mp hα).1
    have hc_le : ∀ c : ZMod 3, (B.capSlice α c).card ≤ 4 := fun c ↦
      (hBcap.card_capSlice_le hα0 c).trans (by simp)
    have hcsum : (B.capSlice α 0).card + (B.capSlice α 1).card + (B.capSlice α 2).card = 10 := by
      have hs := sum_card_capSlice B α
      rw [hBcard] at hs
      rwa [hsum3] at hs
    rw [hsum3]
    have h0 := hc_le 0; have h1 := hc_le 1; have h2 := hc_le 2
    have hn2 : (B.capSlice α 2).card =
        10 - (B.capSlice α 0).card - (B.capSlice α 1).card := by omega
    rw [hn2]
    interval_cases n0 : (B.capSlice α 0).card <;> interval_cases n1 : (B.capSlice α 1).card <;>
      omega
  have hbound : ∑ α ∈ (univ : Finset (Fin 3 → ZMod 3)).erase 0,
      ∑ c : ZMod 3, (B.capSlice α c).card ^ 2 ≤ 26 * 36 := by
    refine (sum_le_sum hle36).trans_eq ?_
    rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_pi]
    simp [ZMod.card]
  linarith

/-- Along every slanted direction `![a, b, 1]`, `Finset.paraboloidCap3` has slice sizes
`(1, 4, 4)`. -/
theorem paraboloidCap3_slice_counts_slanted (a b : ZMod 3) :
    ∃ c₀ : ZMod 3, (paraboloidCap3.capSlice ![a, b, 1] c₀).card = 1 ∧
      ∀ c ≠ c₀, (paraboloidCap3.capSlice ![a, b, 1] c).card = 4 := by
  have hcount : ∀ c : ZMod 3, (paraboloidCap3.capSlice ![a, b, 1] c).card =
      (univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.1 ^ 2 + p.2 ^ 2 = c + a ^ 2 + b ^ 2).card := by
    intro c
    refine card_bij (fun v _ ↦ (v 0 - a, v 1 - b))
      (fun v hv ↦ by
        rcases mem_capSlice.mp hv with ⟨hvP, hdot⟩
        rw [mem_paraboloidCap3] at hvP
        have hd : ![a, b, 1] ⬝ᵥ v = a * v 0 + b * v 1 + v 2 := by
          simp [dotProduct, Fin.sum_univ_three]
        rw [hd, hvP] at hdot
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have h3 : (3 : ZMod 3) = 0 := rfl
        have hr : (v 0 - a) ^ 2 + (v 1 - b) ^ 2 =
            (a * v 0 + b * v 1 + (v 0 ^ 2 + v 1 ^ 2)) + a ^ 2 + b ^ 2 -
              3 * (a * v 0 + b * v 1) := by ring
        rw [h3, zero_mul, sub_zero, hdot] at hr
        exact hr)
      (fun u hu v hv heq ↦ by
        have hu' := mem_paraboloidCap3.mp (mem_capSlice.mp hu).1
        have hv' := mem_paraboloidCap3.mp (mem_capSlice.mp hv).1
        have h0 : u 0 = v 0 := sub_left_inj.mp (congrArg Prod.fst heq)
        have h1 : u 1 = v 1 := sub_left_inj.mp (congrArg Prod.snd heq)
        ext i; fin_cases i
        · exact h0
        · exact h1
        · change u 2 = v 2; rw [hu', hv', h0, h1])
      (fun p hp ↦ by
        have hp' := (mem_filter.mp hp).2
        refine ⟨![p.1 + a, p.2 + b, (p.1 + a) ^ 2 + (p.2 + b) ^ 2],
          mem_capSlice.mpr ⟨mem_paraboloidCap3.mpr rfl, ?_⟩, by ext <;> simp⟩
        have hd : ![a, b, 1] ⬝ᵥ ![p.1 + a, p.2 + b, (p.1 + a) ^ 2 + (p.2 + b) ^ 2] =
            a * (p.1 + a) + b * (p.2 + b) + ((p.1 + a) ^ 2 + (p.2 + b) ^ 2) := by
          simp [dotProduct, Fin.sum_univ_three]
        have h3 : (3 : ZMod 3) = 0 := rfl
        have hr : a * (p.1 + a) + b * (p.2 + b) + ((p.1 + a) ^ 2 + (p.2 + b) ^ 2) =
            (p.1 ^ 2 + p.2 ^ 2) - a ^ 2 - b ^ 2 + 3 * (a * p.1 + b * p.2 + a ^ 2 + b ^ 2) := by
          ring
        rw [h3, zero_mul, add_zero, hp'] at hr
        rw [hd, hr]; ring)
  refine ⟨-(a ^ 2 + b ^ 2), ?_, ?_⟩
  · rw [hcount]
    have h0 : -(a ^ 2 + b ^ 2) + a ^ 2 + b ^ 2 = 0 := by ring
    rw [h0]
    decide
  · intro c hc
    rw [hcount]
    have hd : c + a ^ 2 + b ^ 2 ≠ 0 := fun h ↦ hc (by linear_combination h)
    have h4 : ∀ d : ZMod 3, d ≠ 0 →
        (univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.1 ^ 2 + p.2 ^ 2 = d).card = 4 := by
      decide
    exact h4 _ hd

private lemma affine_normalize_slices3 {A : Finset (Fin 3 → ZMod 3)} (hA : A.IsCapSet)
    {α : Fin 3 → ZMod 3} (hα : α ≠ 0) {c₀ c₁ c₂ : ZMod 3}
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    (h4 : (A.capSlice α c₀).card = 4) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3), ∃ b : Fin 3 → ZMod 3,
      let C := A.image fun x ↦ M.1.mulVec x + b
      C.capSlice ![0, 0, 1] 0 = unitSquareCap2.image (Fin.snoc · 0) ∧
      (C.capSlice ![0, 0, 1] 1).card = (A.capSlice α c₁).card ∧
      (C.capSlice ![0, 0, 1] 2).card = (A.capSlice α c₂).card := by
  obtain ⟨M₀, hM₀⟩ := exists_gl_last_eq_dotProduct α hα
  let a : ZMod 3 := (c₁ - c₀)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hc01.symm)
  let M₁ := blockLastGL (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) 0 a ha * M₀
  let b₁ : Fin 3 → ZMod 3 := ![0, 0, -(a * c₀)]
  let B := A.image fun x ↦ M₁.1.mulVec x + b₁
  have hBcap : B.IsCapSet := (isCapSet_image_affine_iff M₁ b₁ A).mpr hA
  have hlast : ∀ x : Fin 3 → ZMod 3, (M₁.1.mulVec x + b₁) 2 = a * (α ⬝ᵥ x - c₀) := fun x ↦ by
    have hsn : M₀.1.mulVec x = Fin.snoc (Fin.init (M₀.1.mulVec x)) (α ⬝ᵥ x) := by
      rw [← hM₀ x]; exact (Fin.snoc_init_self _).symm
    have h1 : (M₁.1.mulVec x) (Fin.last 2) = a * (α ⬝ᵥ x) := by
      simp only [M₁, Units.val_mul, ← Matrix.mulVec_mulVec]
      rw [hsn, blockLastGL_mulVec_snoc, Fin.snoc_last]
    have h2 : (M₁.1.mulVec x + b₁) 2 = (M₁.1.mulVec x) (Fin.last 2) + b₁ 2 := rfl
    have hb2 : b₁ 2 = -(a * c₀) := rfl
    rw [h2, h1, hb2]
    ring
  have hbij_slice : ∀ k c : ZMod 3, a * (c - c₀) = k →
      (B.capSlice ![0, 0, 1] k).card = (A.capSlice α c).card := fun k c hkc ↦ by
    refine card_bij (fun y _ ↦ M₁⁻¹.1.mulVec (y - b₁))
      (fun y hy ↦ ?_)
      (fun u _ v _ heq ↦ ?_)
      (fun x hx ↦ ?_)
    · rcases mem_capSlice.mp hy with ⟨hyB, hdot⟩
      rcases mem_image.mp hyB with ⟨x, hxA, rfl⟩
      have hdot' : (M₁.1.mulVec x + b₁) 2 = k := by
        simpa [dotProduct, Fin.sum_univ_three] using hdot
      rw [hlast x] at hdot'
      have hx_c : α ⬝ᵥ x = c := by
        have hmul : a * (α ⬝ᵥ x - c₀) = a * (c - c₀) := hdot'.trans hkc.symm
        have hsub : α ⬝ᵥ x - c₀ = c - c₀ := mul_left_cancel₀ ha hmul
        exact eq_of_sub_eq_zero (by linear_combination hsub)
      have hx_eq : M₁⁻¹.1.mulVec (M₁.1.mulVec x + b₁ - b₁) = x := by
        simp [Matrix.mulVec_mulVec, Matrix.one_mulVec]
      rw [hx_eq]
      exact mem_capSlice.mpr ⟨hxA, hx_c⟩
    · have h1 := congrArg (fun z ↦ M₁.1.mulVec z + b₁) heq
      simpa [Matrix.mulVec_mulVec, M₁.mul_inv, Matrix.one_mulVec] using h1
    · rcases mem_capSlice.mp hx with ⟨hxA, hxc⟩
      refine ⟨M₁.1.mulVec x + b₁, mem_capSlice.mpr ⟨mem_image.mpr ⟨x, hxA, rfl⟩, ?_⟩, ?_⟩
      · have h2 : (M₁.1.mulVec x + b₁) 2 = k := by rw [hlast x, hxc, hkc]
        simpa [dotProduct, Fin.sum_univ_three] using h2
      · simp [Matrix.mulVec_mulVec, Matrix.one_mulVec]
  have hk0 : a * (c₀ - c₀) = 0 := by simp
  have hk1 : a * (c₁ - c₀) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hc01.symm)
  have hk2 : a * (c₂ - c₀) = 2 := by
    have hne0 : a * (c₂ - c₀) ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hc02.symm)
    have hne1 : a * (c₂ - c₀) ≠ 1 := fun h ↦
      hc12 (by have : a * (c₁ - c₀) = a * (c₂ - c₀) := hk1.trans h.symm
               have h' := mul_left_cancel₀ ha this
               linear_combination h')
    have hz : ∀ x : ZMod 3, x ≠ 0 → x ≠ 1 → x = 2 := by decide
    exact hz _ hne0 hne1
  let S₀ : Finset (Fin 2 → ZMod 3) := (B.capSlice ![0, 0, 1] 0).image Fin.init
  have hB0_eq : B.capSlice ![0, 0, 1] 0 = S₀.image (Fin.snoc · 0) := by
    ext v
    simp only [S₀, mem_image, mem_capSlice]
    constructor
    · rintro ⟨hvB, hdot⟩
      have hv2 : v 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hdot
      exact ⟨Fin.init v, ⟨v, ⟨hvB, hdot⟩, rfl⟩, by rw [← hv2]; exact Fin.snoc_init_self v⟩
    · rintro ⟨w, ⟨u, ⟨huB, hudot⟩, rfl⟩, rfl⟩
      have hu2 : u (Fin.last 2) = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hudot
      have hsn : Fin.snoc (Fin.init u) (0 : ZMod 3) = u := by
        rw [← hu2]; exact Fin.snoc_init_self u
      rw [hsn]; exact ⟨huB, hudot⟩
  have hS₀_cap : S₀.IsCapSet := by
    let f : (Fin 2 → ZMod 3) →+ (Fin 3 → ZMod 3) :=
      { toFun := fun w ↦ Fin.snoc w 0
        map_zero' := by ext i; fin_cases i <;> rfl
        map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl }
    have hf : Function.Injective f := fun u v h ↦ by
      ext i; fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
    rw [← isCapSet_image_addHom_add_iff f hf 0 S₀]
    have himg : (S₀.image fun w ↦ f w + 0) = B.capSlice ![0, 0, 1] 0 := by
      simpa [f] using hB0_eq.symm
    rw [himg]
    exact hBcap.subset (filter_subset _ _)
  have hS₀_card : S₀.card = 4 := by
    have hcard_eq : (B.capSlice ![0, 0, 1] 0).card = S₀.card := by
      rw [hB0_eq]
      exact card_image_of_injective S₀ fun u v h ↦ by
        ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 1]
    rw [← hcard_eq, hbij_slice 0 c₀ hk0, h4]
  obtain ⟨M₂, b₂, hS₀_norm⟩ := isCapSet_two_affine_equiv_unitSquareCap2 hS₀_cap hS₀_card
  let M₃ := blockLastGL M₂ 0 1 one_ne_zero
  let b₃ : Fin 3 → ZMod 3 := Fin.snoc b₂ 0
  refine ⟨M₃ * M₁, M₃.1.mulVec b₁ + b₃, ?_⟩
  rw [← affine_image_comp M₁ M₃ b₁ b₃ A]
  change (B.image fun y ↦ M₃.1.mulVec y + b₃).capSlice ![0, 0, 1] 0 = _ ∧ _ ∧ _
  let C := B.image fun y ↦ M₃.1.mulVec y + b₃
  have hsnoc_map : ∀ y : Fin 3 → ZMod 3,
      M₃.1.mulVec y + b₃ = Fin.snoc (M₂.1.mulVec (Fin.init y) + b₂) (y 2) := fun y ↦ by
    conv_lhs => rw [← Fin.snoc_init_self y]
    rw [blockLastGL_mulVec_snoc]
    ext i
    cases i using Fin.lastCases with
    | last =>
      have hl : ∀ (u : Fin 2 → ZMod 3) (a : ZMod 3),
          Fin.snoc (α := fun _ ↦ ZMod 3) u a (Fin.last 2) = a := fun _ _ ↦ rfl
      change (Fin.snoc (α := fun _ ↦ ZMod 3)
          (M₂.1.mulVec (Fin.init y) + y (Fin.last 2) • (0 : Fin 2 → ZMod 3))
          (1 * y (Fin.last 2))) (Fin.last 2) + b₃ (Fin.last 2) =
        (Fin.snoc (α := fun _ ↦ ZMod 3) (M₂.1.mulVec (Fin.init y) + b₂)
          (y (Fin.last 2))) (Fin.last 2)
      rw [hl, hl]
      have hb3_last : b₃ (Fin.last 2) = 0 := rfl
      rw [hb3_last, add_zero, one_mul]
    | cast j => simp [b₃]
  have hC_slice : ∀ k : ZMod 3,
      C.capSlice ![0, 0, 1] k =
        (B.capSlice ![0, 0, 1] k).image fun y ↦ M₃.1.mulVec y + b₃ := fun k ↦ by
    ext z
    simp only [C, mem_capSlice, mem_image]
    constructor
    · rintro ⟨⟨y, hyB, rfl⟩, hdot⟩
      have h2 : (M₃.1.mulVec y + b₃) 2 = y 2 := by rw [hsnoc_map]; rfl
      have hy2 : y 2 = k := by
        rw [← h2]
        simpa [dotProduct, Fin.sum_univ_three] using hdot
      exact ⟨y, ⟨hyB, by simpa [dotProduct, Fin.sum_univ_three] using hy2⟩, rfl⟩
    · rintro ⟨y, ⟨hyB, hydot⟩, rfl⟩
      have hy2 : y 2 = k := by simpa [dotProduct, Fin.sum_univ_three] using hydot
      have h2 : (M₃.1.mulVec y + b₃) 2 = k := by rw [hsnoc_map]; exact hy2
      exact ⟨⟨y, hyB, rfl⟩, by simpa [dotProduct, Fin.sum_univ_three] using h2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hC_slice 0, hB0_eq, ← hS₀_norm]
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨M₂.1.mulVec w + b₂, ⟨w, hw, rfl⟩, ?_⟩
      rw [hsnoc_map]
      ext i; fin_cases i <;> rfl
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨Fin.snoc w 0, ⟨w, hw, rfl⟩, ?_⟩
      rw [hsnoc_map]
      ext i; fin_cases i <;> rfl
  · rw [hC_slice 1, card_image_affine, hbij_slice 1 c₁ hk1]
  · rw [hC_slice 2, card_image_affine, hbij_slice 2 c₂ hk2]

/-- No `9`-cap in `Fin 3 → ZMod 3` admits a hyperplane with slice sizes `(4, 3, 2)`. -/
theorem not_capSlice_perm_432 {A : Finset (Fin 3 → ZMod 3)} (hA : A.IsCapSet)
    {α : Fin 3 → ZMod 3} (hα : α ≠ 0) {c₀ c₁ c₂ : ZMod 3}
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    (h0 : (A.capSlice α c₀).card = 4) (h1 : (A.capSlice α c₁).card = 3)
    (h2 : (A.capSlice α c₂).card = 2) : False := by
  obtain ⟨M, b, hC0, hC1, hC2⟩ := affine_normalize_slices3 hA hα hc01 hc02 hc12 h0
  let C := A.image fun x ↦ M.1.mulVec x + b
  have hCcap : C.IsCapSet := (isCapSet_image_affine_iff M b A).mpr hA
  have hC0' : C.capSlice ![0, 0, 1] 0 = unitSquareCap2.image (Fin.snoc · 0) := hC0
  have hC1' : (C.capSlice ![0, 0, 1] 1).card = 3 := hC1.trans h1
  have hC2' : (C.capSlice ![0, 0, 1] 2).card = 2 := hC2.trans h2
  let S₁ : Finset (Fin 2 → ZMod 3) := (C.capSlice ![0, 0, 1] 1).image Fin.init
  let S₂ : Finset (Fin 2 → ZMod 3) := (C.capSlice ![0, 0, 1] 2).image Fin.init
  have hS₁_inj : ∀ k : ZMod 3, ∀ u ∈ C.capSlice ![0, 0, 1] k, ∀ v ∈ C.capSlice ![0, 0, 1] k,
      Fin.init u = Fin.init v → u = v := fun k u hu v hv heq ↦ by
    have hu2 : u (Fin.last 2) = k := by
      simpa [dotProduct, Fin.sum_univ_three] using (mem_capSlice.mp hu).2
    have hv2 : v (Fin.last 2) = k := by
      simpa [dotProduct, Fin.sum_univ_three] using (mem_capSlice.mp hv).2
    rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, heq, hu2, hv2]
  have hS₁_card : S₁.card = 3 := (card_image_of_injOn (hS₁_inj 1)).trans hC1'
  have hS₂_card : S₂.card = 2 := (card_image_of_injOn (hS₁_inj 2)).trans hC2'
  have hS₁_cap : S₁.IsCapSet := by
    let f : (Fin 2 → ZMod 3) →+ (Fin 3 → ZMod 3) :=
      { toFun := fun w ↦ Fin.snoc w 0
        map_zero' := by ext i; fin_cases i <;> rfl
        map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl }
    have hf : Function.Injective f := fun u v h ↦ by
      ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 1]
    rw [← isCapSet_image_addHom_add_iff f hf ![0, 0, 1] S₁]
    have himg : (S₁.image fun w ↦ f w + ![0, 0, 1]) = C.capSlice ![0, 0, 1] 1 := by
      ext v
      simp only [S₁, mem_image, mem_capSlice]
      constructor
      · rintro ⟨w, ⟨u, ⟨huC, hudot⟩, rfl⟩, rfl⟩
        have hu2 : u 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using hudot
        have hveq : Fin.snoc (Fin.init u) (0 : ZMod 3) + ![0, 0, 1] = u := by
          ext i; fin_cases i <;>
            [change u 0 + 0 = u 0; change u 1 + 0 = u 1; change (0 : ZMod 3) + 1 = u 2] <;>
            simp [hu2]
        change Fin.snoc (Fin.init u) 0 + ![0, 0, 1] ∈ C ∧
          ![0, 0, 1] ⬝ᵥ (Fin.snoc (Fin.init u) 0 + ![0, 0, 1]) = 1
        rw [hveq]; exact ⟨huC, hudot⟩
      · rintro ⟨hvC, hvdot⟩
        have hv2 : v 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using hvdot
        refine ⟨Fin.init v, ⟨v, ⟨hvC, hvdot⟩, rfl⟩, ?_⟩
        change Fin.snoc (Fin.init v) 0 + ![0, 0, 1] = v
        ext i; fin_cases i <;>
          [change v 0 + 0 = v 0; change v 1 + 0 = v 1; change (0 : ZMod 3) + 1 = v 2] <;>
          simp [hv2]
    rw [himg]
    exact hCcap.subset (filter_subset _ _)
  have hdisj : Disjoint S₂ ((unitSquareCap2 + S₁).image (-·)) := by
    rw [disjoint_left]
    intro x hx2 hxsum
    rcases mem_image.mp hxsum with ⟨y, hy, rfl⟩
    rcases mem_add.mp hy with ⟨q, hq, s, hs, rfl⟩
    rcases mem_image.mp hx2 with ⟨u₂, hu₂, hu₂_eq⟩
    rcases mem_image.mp hs with ⟨u₁, hu₁, hu₁_eq⟩
    have hu₀C : Fin.snoc q 0 ∈ C := by
      have hmem : Fin.snoc q 0 ∈ C.capSlice ![0, 0, 1] 0 := by
        rw [hC0']; exact mem_image.mpr ⟨q, hq, rfl⟩
      exact (mem_capSlice.mp hmem).1
    have hu₁C : Fin.snoc s 1 ∈ C := by
      have hu12 : u₁ (Fin.last 2) = 1 := by
        simpa [dotProduct, Fin.sum_univ_three] using (mem_capSlice.mp hu₁).2
      have heq : Fin.snoc s 1 = u₁ := by rw [← hu₁_eq, ← hu12]; exact Fin.snoc_init_self u₁
      exact heq ▸ (mem_capSlice.mp hu₁).1
    have hu₂C : Fin.snoc (α := fun _ ↦ ZMod 3) (-(q + s)) 2 ∈ C := by
      have hu22 : u₂ (Fin.last 2) = 2 := by
        simpa [dotProduct, Fin.sum_univ_three] using (mem_capSlice.mp hu₂).2
      have heq : Fin.snoc (α := fun _ ↦ ZMod 3) (-(q + s)) 2 = u₂ := by
        rw [← hu₂_eq, ← hu22]; exact Fin.snoc_init_self u₂
      exact heq ▸ (mem_capSlice.mp hu₂).1
    have hsum : Fin.snoc (α := fun _ ↦ ZMod 3) q 0 + Fin.snoc (α := fun _ ↦ ZMod 3) s 1 +
        Fin.snoc (α := fun _ ↦ ZMod 3) (-(q + s)) 2 = 0 := by
      ext i; fin_cases i
      · change q 0 + s 0 + -(q 0 + s 0) = 0; ring
      · change q 1 + s 1 + -(q 1 + s 1) = 0; ring
      · change (0 : ZMod 3) + 1 + 2 = 0; decide
    have h01 := (hCcap _ hu₀C _ hu₁C _ hu₂C hsum).1
    have hc2 : (0 : ZMod 3) = 1 := congrFun h01 2
    exact absurd hc2 (by decide)
  have hsum_card : ((unitSquareCap2 + S₁).image (-·)).card ≥ 8 := by
    rw [card_image_of_injective _ neg_injective]
    exact card_unitSquareCap2_add_ge_eight hS₁_cap hS₁_card
  have htot := card_le_univ (S₂ ∪ (unitSquareCap2 + S₁).image (-·))
  rw [card_union_of_disjoint hdisj, Fintype.card_pi] at htot
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- Every `9`-cap in `Fin 3 → ZMod 3` is affinely equivalent to `Finset.paraboloidCap3`. -/
theorem isCapSet_three_affine_equiv_paraboloidCap3 {A : Finset (Fin 3 → ZMod 3)}
    (hA : A.IsCapSet) (hcard : A.card = 9) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3), ∃ b : Fin 3 → ZMod 3,
      A.image (fun x ↦ M.1.mulVec x + b) = paraboloidCap3 := by
  have hsum := sum_sq_card_capSlice A
  rw [hcard] at hsum
  norm_num at hsum
  have havg : ∃ α ∈ (univ : Finset (Fin 3 → ZMod 3)).erase 0,
      27 < ∑ c : ZMod 3, (A.capSlice α c).card ^ 2 := by
    by_contra hall
    push Not at hall
    have hle : ∑ α ∈ (univ : Finset (Fin 3 → ZMod 3)).erase 0,
        ∑ c : ZMod 3, (A.capSlice α c).card ^ 2 ≤ 26 * 27 := by
      refine (sum_le_sum hall).trans_eq ?_
      rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_pi]
      simp [ZMod.card]
    linarith
  rcases havg with ⟨α, hα_mem, hα_gt⟩
  have hα : α ≠ 0 := (mem_erase.mp hα_mem).1
  have hsum3 : ∀ f : ZMod 3 → ℕ, ∑ c : ZMod 3, f c = f 0 + f 1 + f 2 := fun f ↦ Fin.sum_univ_three f
  have hcsum : (A.capSlice α 0).card + (A.capSlice α 1).card + (A.capSlice α 2).card = 9 := by
    have hs := sum_card_capSlice A α
    rw [hcard] at hs
    rwa [hsum3] at hs
  rw [hsum3] at hα_gt
  have h0_le : (A.capSlice α 0).card ≤ 4 := (hA.card_capSlice_le hα 0).trans (by simp)
  have h1_le : (A.capSlice α 1).card ≤ 4 := (hA.card_capSlice_le hα 1).trans (by simp)
  have h2_le : (A.capSlice α 2).card ≤ 4 := (hA.card_capSlice_le hα 2).trans (by simp)
  have hperm441 : ∃ c₀ c₁ c₂ : ZMod 3, c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
      (A.capSlice α c₀).card = 4 ∧ (A.capSlice α c₁).card = 4 ∧ (A.capSlice α c₂).card = 1 := by
    have hnot432 : ∀ {a b c : ZMod 3}, a ≠ b → a ≠ c → b ≠ c →
        (A.capSlice α a).card = 4 → (A.capSlice α b).card = 3 →
        (A.capSlice α c).card = 2 → False := fun hab hac hbc ha hb hc ↦
      not_capSlice_perm_432 hA hα hab hac hbc ha hb hc
    interval_cases n0 : (A.capSlice α 0).card <;> interval_cases n1 : (A.capSlice α 1).card <;>
      interval_cases n2 : (A.capSlice α 2).card
    all_goals first
      | omega
      | exact absurd (hnot432 (by decide) (by decide) (by decide) n0 n1 n2) id
      | exact absurd (hnot432 (by decide) (by decide) (by decide) n0 n2 n1) id
      | exact absurd (hnot432 (by decide) (by decide) (by decide) n1 n0 n2) id
      | exact absurd (hnot432 (by decide) (by decide) (by decide) n1 n2 n0) id
      | exact absurd (hnot432 (by decide) (by decide) (by decide) n2 n0 n1) id
      | exact absurd (hnot432 (by decide) (by decide) (by decide) n2 n1 n0) id
      | exact ⟨0, 1, 2, by decide, by decide, by decide, n0, n1, n2⟩
      | exact ⟨0, 2, 1, by decide, by decide, by decide, n0, n2, n1⟩
      | exact ⟨1, 2, 0, by decide, by decide, by decide, n1, n2, n0⟩
  rcases hperm441 with ⟨c₀, c₁, c₂, hc01, hc02, hc12, h4a, h4b, h1c⟩
  obtain ⟨M₁, b₁, hC0, hC1, hC2⟩ := affine_normalize_slices3 hA hα hc01 hc02 hc12 h4a
  let C := A.image fun x ↦ M₁.1.mulVec x + b₁
  have hCcap : C.IsCapSet := (isCapSet_image_affine_iff M₁ b₁ A).mpr hA
  have hC0' : C.capSlice ![0, 0, 1] 0 = unitSquareCap2.image (Fin.snoc · 0) := hC0
  have hC1' : (C.capSlice ![0, 0, 1] 1).card = 4 := hC1.trans h4b
  have hC2' : (C.capSlice ![0, 0, 1] 2).card = 1 := hC2.trans h1c
  obtain ⟨u₃, hu₃_eq⟩ := card_eq_one.mp hC2'
  have hu₃_mem : u₃ ∈ C.capSlice ![0, 0, 1] 2 := hu₃_eq ▸ mem_singleton_self u₃
  have hu₃_2 : u₃ 2 = 2 := by
    simpa [dotProduct, Fin.sum_univ_three] using (mem_capSlice.mp hu₃_mem).2
  let u := Fin.init u₃
  let M₂ := blockLastGL (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) u 1 one_ne_zero
  let D := C.image fun y ↦ M₂.1.mulVec y + 0
  have hDcap : D.IsCapSet := (isCapSet_image_affine_iff M₂ 0 C).mpr hCcap
  have hDcard : D.card = 9 :=
    (card_image_affine M₂ 0 C).trans ((card_image_affine M₁ b₁ A).trans hcard)
  have hM₂_snoc : ∀ w : Fin 2 → ZMod 3, ∀ z : ZMod 3,
      M₂.1.mulVec (Fin.snoc w z) + 0 = Fin.snoc (w + z • u) z := fun w z ↦ by
    simp [M₂, blockLastGL_mulVec_snoc]
  have hD0 : D.capSlice ![0, 0, 1] 0 = unitSquareCap2.image (Fin.snoc · 0) := by
    ext v
    simp only [D, mem_capSlice, mem_image]
    constructor
    · rintro ⟨⟨y, hyC, rfl⟩, hdot⟩
      have hy2 : y (Fin.last 2) = 0 := by
        have hy_sn := (Fin.snoc_init_self y).symm
        rw [hy_sn, hM₂_snoc] at hdot
        have hdot' : (Fin.snoc (α := fun _ ↦ ZMod 3)
            (Fin.init y + y (Fin.last 2) • u) (y (Fin.last 2))) 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using hdot
        rwa [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last] at hdot'
      have hy_s : y ∈ C.capSlice ![0, 0, 1] 0 := mem_capSlice.mpr ⟨hyC, by
        simpa [dotProduct, Fin.sum_univ_three] using hy2⟩
      rw [hC0'] at hy_s
      rcases mem_image.mp hy_s with ⟨q, hq, rfl⟩
      refine ⟨q, hq, ?_⟩
      rw [hM₂_snoc, zero_smul, add_zero]
    · rintro ⟨q, hq, rfl⟩
      have hq_s : Fin.snoc (α := fun _ ↦ ZMod 3) q 0 ∈ C.capSlice ![0, 0, 1] 0 := by
        rw [hC0']; exact mem_image.mpr ⟨q, hq, rfl⟩
      refine ⟨⟨Fin.snoc (α := fun _ ↦ ZMod 3) q 0, (mem_capSlice.mp hq_s).1, ?_⟩, ?_⟩
      · rw [hM₂_snoc, zero_smul, add_zero]
      · simp [dotProduct, Fin.sum_univ_three]; rfl
  have h002_in_D : ![0, 0, 2] ∈ D := by
    refine mem_image.mpr ⟨u₃, (mem_capSlice.mp hu₃_mem).1, ?_⟩
    have hu₃_last : u₃ (Fin.last 2) = 2 := hu₃_2
    rw [← Fin.snoc_init_self u₃, hu₃_last, hM₂_snoc]
    ext i; fin_cases i
    · have : (1 + 2 : ZMod 3) = 0 := rfl
      change u₃ 0 + 2 * u₃ 0 = 0
      linear_combination (u₃ 0) * this
    · have : (1 + 2 : ZMod 3) = 0 := rfl
      change u₃ 1 + 2 * u₃ 1 = 0
      linear_combination (u₃ 1) * this
    · rfl
  let D₁ : Finset (Fin 2 → ZMod 3) := (D.capSlice ![0, 0, 1] 1).image Fin.init
  have hD₁_slice_card : (D.capSlice ![0, 0, 1] 1).card = 4 := by
    have hbij : (D.capSlice ![0, 0, 1] 1).card = (C.capSlice ![0, 0, 1] 1).card := by
      refine card_bij (fun z _ ↦ M₂⁻¹.1.mulVec z)
        (fun z hz ↦ ?_)
        (fun a _ b _ heq ↦ ?_)
        (fun y hy ↦ ?_)
      · rcases mem_capSlice.mp hz with ⟨hzD, hzdot⟩
        rcases mem_image.mp hzD with ⟨y, hyC, rfl⟩
        have hy_sn := (Fin.snoc_init_self y).symm
        have hy2 : y (Fin.last 2) = 1 := by
          rw [hy_sn, hM₂_snoc] at hzdot
          have hzdot' : (Fin.snoc (α := fun _ ↦ ZMod 3)
              (Fin.init y + y (Fin.last 2) • u) (y (Fin.last 2))) 2 = 1 := by
            simpa [dotProduct, Fin.sum_univ_three] using hzdot
          rwa [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last] at hzdot'
        simpa [Matrix.mulVec_mulVec, M₂.inv_mul, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three]
          using ⟨hyC, hy2⟩
      · have := congrArg (M₂.1.mulVec) heq
        simpa [Matrix.mulVec_mulVec, M₂.mul_inv, Matrix.one_mulVec] using this
      · rcases mem_capSlice.mp hy with ⟨hyC, hydot⟩
        have hy2 : y (Fin.last 2) = 1 := by simpa [dotProduct, Fin.sum_univ_three] using hydot
        refine ⟨M₂.1.mulVec y + 0, mem_capSlice.mpr ⟨mem_image.mpr ⟨y, hyC, rfl⟩, ?_⟩, ?_⟩
        · conv_lhs => rw [← Fin.snoc_init_self y, hy2, hM₂_snoc]
          simp [dotProduct, Fin.sum_univ_three]; rfl
        · simp [Matrix.mulVec_mulVec, Matrix.one_mulVec]
    exact hbij.trans hC1'
  have hD₁_inj : ∀ a ∈ D.capSlice ![0, 0, 1] 1, ∀ b ∈ D.capSlice ![0, 0, 1] 1,
      Fin.init a = Fin.init b → a = b := fun a ha b hb heq ↦ by
    have ha2 : a (Fin.last 2) = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using (mem_capSlice.mp ha).2
    have hb2 : b (Fin.last 2) = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using (mem_capSlice.mp hb).2
    rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, heq, ha2, hb2]
  have hD₁_card : D₁.card = 4 := (card_image_of_injOn hD₁_inj).trans hD₁_slice_card
  have hD₁_cap : D₁.IsCapSet := by
    let f : (Fin 2 → ZMod 3) →+ (Fin 3 → ZMod 3) :=
      { toFun := fun w ↦ Fin.snoc w 0
        map_zero' := by ext i; fin_cases i <;> rfl
        map_add' := fun a b ↦ by ext i; fin_cases i <;> rfl }
    have hf : Function.Injective f := fun a b h ↦ by
      ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 1]
    rw [← isCapSet_image_addHom_add_iff f hf ![0, 0, 1] D₁]
    have himg : (D₁.image fun w ↦ f w + ![0, 0, 1]) = D.capSlice ![0, 0, 1] 1 := by
      ext v
      simp only [D₁, mem_image, mem_capSlice]
      constructor
      · rintro ⟨w, ⟨z, ⟨hzD, hzdot⟩, rfl⟩, rfl⟩
        have hz2 : z 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using hzdot
        have heq : Fin.snoc (Fin.init z) (0 : ZMod 3) + ![0, 0, 1] = z := by
          ext i; fin_cases i <;>
            [change z 0 + 0 = z 0; change z 1 + 0 = z 1; change (0 : ZMod 3) + 1 = z 2] <;>
            simp [hz2]
        change Fin.snoc (Fin.init z) 0 + ![0, 0, 1] ∈ D ∧
          ![0, 0, 1] ⬝ᵥ (Fin.snoc (Fin.init z) 0 + ![0, 0, 1]) = 1
        rw [heq]; exact ⟨hzD, hzdot⟩
      · rintro ⟨hvD, hvdot⟩
        have hv2 : v 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using hvdot
        refine ⟨Fin.init v, ⟨v, ⟨hvD, hvdot⟩, rfl⟩, ?_⟩
        change Fin.snoc (Fin.init v) 0 + ![0, 0, 1] = v
        ext i; fin_cases i <;>
          [change v 0 + 0 = v 0; change v 1 + 0 = v 1; change (0 : ZMod 3) + 1 = v 2] <;>
          simp [hv2]
    rw [himg]
    exact hDcap.subset (filter_subset _ _)
  have hD₁_sub : D₁ ⊆ {![1, 0], ![0, 1], ![1, 2], ![2, 1], ![1, 1]} := by
    intro s hs
    rcases mem_image.mp hs with ⟨v, hv, rfl⟩
    have hv2 : v 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using (mem_capSlice.mp hv).2
    have hsn : Fin.snoc (Fin.init v) 1 = v := by rw [← hv2]; exact Fin.snoc_init_self v
    have hvD : Fin.snoc (Fin.init v) 1 ∈ D := by rw [hsn]; exact (mem_capSlice.mp hv).1
    have hneg_not : -(Fin.init v) ∉ unitSquareCap2 := by
      intro hq
      have h0D : Fin.snoc (-(Fin.init v)) 0 ∈ D := by
        have hs0 : Fin.snoc (-(Fin.init v)) 0 ∈ D.capSlice ![0, 0, 1] 0 := by
          rw [hD0]; exact mem_image.mpr ⟨-(Fin.init v), hq, rfl⟩
        exact (mem_capSlice.mp hs0).1
      have hsum : Fin.snoc (-(Fin.init v)) 0 + Fin.snoc (Fin.init v) 1 + ![0, 0, 2] = 0 := by
        ext i; fin_cases i <;>
          [change -(v 0) + v 0 + 0 = 0; change -(v 1) + v 1 + 0 = 0;
            change (0 : ZMod 3) + 1 + 2 = 0]
        · simp
        · simp
        · decide
      have h01 := (hDcap _ h0D _ hvD _ h002_in_D hsum).1
      have hc2 := congrFun h01 2
      change (0 : ZMod 3) = 1 at hc2
      exact absurd hc2 (by decide)
    have hs_eq : Fin.init v = ![(Fin.init v) 0, (Fin.init v) 1] := by ext i; fin_cases i <;> rfl
    rw [hs_eq] at hneg_not ⊢
    have h012 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    rcases h012 ((Fin.init v) 0) with ha0 | ha0 | ha0 <;>
      rcases h012 ((Fin.init v) 1) with ha1 | ha1 | ha1
    all_goals rw [ha0, ha1] at hneg_not ⊢
    all_goals first
      | exact absurd (by decide : -![_, _] ∈ unitSquareCap2) hneg_not
      | decide
  have h11_not : ![1, 1] ∉ D₁ := by
    intro h11
    let T5 : Finset (Fin 2 → ZMod 3) := {![1, 0], ![0, 1], ![1, 2], ![2, 1], ![1, 1]}
    have hT5_card : T5.card = 5 := by decide
    have hdiff : (T5 \ D₁).card = 1 := by rw [card_sdiff_of_subset hD₁_sub, hT5_card, hD₁_card]
    have hcol1 : ∀ w ∈ T5, w ∈ ({![1, 0], ![1, 1], ![1, 2]} : Finset (Fin 2 → ZMod 3)) ∨
        w ∈ ({![0, 1], ![1, 1], ![2, 1]} : Finset (Fin 2 → ZMod 3)) := by decide
    by_cases ha : ![1, 0] ∈ D₁ ∧ ![1, 2] ∈ D₁
    · have hsum : (![1, 0] : Fin 2 → ZMod 3) + ![1, 1] + ![1, 2] = 0 := by
        ext i; fin_cases i <;> decide
      exact absurd (congrFun (hD₁_cap _ ha.1 _ h11 _ ha.2 hsum).1 1) (by decide)
    · by_cases hb : ![0, 1] ∈ D₁ ∧ ![2, 1] ∈ D₁
      · have hsum : (![0, 1] : Fin 2 → ZMod 3) + ![1, 1] + ![2, 1] = 0 := by
          ext i; fin_cases i <;> decide
        exact absurd (congrFun (hD₁_cap _ hb.1 _ h11 _ hb.2 hsum).1 0) (by decide)
      · have h2out : 2 ≤ (T5 \ D₁).card := by
          have hex1 : ∃ x ∈ ({![1, 0], ![1, 2]} : Finset (Fin 2 → ZMod 3)), x ∉ D₁ := by
            by_contra h; push Not at h; exact ha ⟨h _ (by simp), h _ (by simp)⟩
          have hex2 : ∃ y ∈ ({![0, 1], ![2, 1]} : Finset (Fin 2 → ZMod 3)), y ∉ D₁ := by
            by_contra h; push Not at h; exact hb ⟨h _ (by simp), h _ (by simp)⟩
          rcases hex1 with ⟨x, hx, hxD⟩
          rcases hex2 with ⟨y, hy, hyD⟩
          have hxy : x ≠ y := by
            simp only [mem_insert, mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
          have hsub2 : {x, y} ⊆ T5 \ D₁ := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · refine mem_sdiff.mpr ⟨?_, hxD⟩
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> decide
            · refine mem_sdiff.mpr ⟨?_, hyD⟩
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl <;> decide
          exact (card_pair hxy).symm.trans_le (card_le_card hsub2)
        omega
  have hD₁_eq : D₁ = {![1, 0], ![0, 1], ![1, 2], ![2, 1]} := by
    have hsub4 : D₁ ⊆ {![1, 0], ![0, 1], ![1, 2], ![2, 1]} := fun x hx ↦ by
      have hx5 := hD₁_sub hx
      simp only [mem_insert, mem_singleton] at hx5 ⊢
      rcases hx5 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd hx h11_not
    refine eq_of_subset_of_card_le hsub4 ?_
    have hc4 : ({![1, 0], ![0, 1], ![1, 2], ![2, 1]} : Finset (Fin 2 → ZMod 3)).card = 4 := by
      decide
    omega
  let M₃ := blockLastGL (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ![1, 1] (-1) (by decide)
  let b₃ : Fin 3 → ZMod 3 := ![1, 1, 2]
  refine ⟨M₃ * (M₂ * M₁), M₃.1.mulVec (M₂.1.mulVec b₁ + 0) + b₃, ?_⟩
  rw [← affine_image_comp (M₂ * M₁) M₃ (M₂.1.mulVec b₁ + 0) b₃ A,
    ← affine_image_comp M₁ M₂ b₁ 0 A]
  change D.image (fun z ↦ M₃.1.mulVec z + b₃) = paraboloidCap3
  have hD_sub_P : D.image (fun z ↦ M₃.1.mulVec z + b₃) ⊆ paraboloidCap3 := by
    intro v hv
    rcases mem_image.mp hv with ⟨z, hzD, rfl⟩
    have hz_split : z ∈ D.capSlice ![0, 0, 1] 0 ∨ z ∈ D.capSlice ![0, 0, 1] 1 ∨
        z ∈ D.capSlice ![0, 0, 1] 2 := by
      have hdot_val : ![0, 0, 1] ⬝ᵥ z = z 2 := by simp [dotProduct, Fin.sum_univ_three]
      have h012 : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
      rcases h012 (z 2) with hz2 | hz2 | hz2
      · left; exact mem_capSlice.mpr ⟨hzD, hdot_val.trans hz2⟩
      · right; left; exact mem_capSlice.mpr ⟨hzD, hdot_val.trans hz2⟩
      · right; right; exact mem_capSlice.mpr ⟨hzD, hdot_val.trans hz2⟩
    have hM₃_snoc : ∀ w : Fin 2 → ZMod 3, ∀ c : ZMod 3,
        M₃.1.mulVec (Fin.snoc w c) + b₃ =
          ![w 0 + c + 1, w 1 + c + 1, 2 - c] := fun w c ↦ by
      rw [blockLastGL_mulVec_snoc, Units.val_one, Matrix.one_mulVec]
      ext i; fin_cases i
      · change w 0 + c * 1 + 1 = w 0 + c + 1; ring
      · change w 1 + c * 1 + 1 = w 1 + c + 1; ring
      · change (-1) * c + 2 = 2 - c; ring
    rcases hz_split with hz0 | hz1 | hz2
    · rw [hD0] at hz0
      rcases mem_image.mp hz0 with ⟨q, hq, rfl⟩
      rw [hM₃_snoc q 0, mem_paraboloidCap3]
      simp only [unitSquareCap2_def, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide
    · have hz2_eq : z (Fin.last 2) = 1 := by
        simpa [dotProduct, Fin.sum_univ_three] using (mem_capSlice.mp hz1).2
      have hinit : Fin.init z ∈ D₁ := mem_image.mpr ⟨z, hz1, rfl⟩
      rw [hD₁_eq] at hinit
      rw [← Fin.snoc_init_self z, hz2_eq, hM₃_snoc, mem_paraboloidCap3]
      simp only [mem_insert, mem_singleton] at hinit
      rcases hinit with h | h | h | h <;> rw [h] <;> decide
    · have hcard_le1 : (D.capSlice ![0, 0, 1] 2).card = 1 := by
        have htot := sum_card_capSlice D ![0, 0, 1]
        rw [hsum3] at htot
        have h0c : (D.capSlice ![0, 0, 1] 0).card = 4 := by
          rw [hD0]
          have hcard_img : (unitSquareCap2.image (Fin.snoc (α := fun _ ↦ ZMod 3) · 0)).card =
              unitSquareCap2.card :=
            card_image_of_injective _ fun a b h ↦ by
              ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 1]
          rw [hcard_img, card_unitSquareCap2]
        omega
      obtain ⟨u0, hu0⟩ := card_eq_one.mp hcard_le1
      have h002_s : ![0, 0, 2] ∈ D.capSlice ![0, 0, 1] 2 :=
        mem_capSlice.mpr ⟨h002_in_D, by simp [dotProduct, Fin.sum_univ_three]⟩
      have hz_eq : z = ![0, 0, 2] := by
        have ha : z ∈ ({u0} : Finset (Fin 3 → ZMod 3)) := hu0 ▸ hz2
        have hb : ![0, 0, 2] ∈ ({u0} : Finset (Fin 3 → ZMod 3)) := hu0 ▸ h002_s
        rw [mem_singleton.mp ha, mem_singleton.mp hb]
      rw [hz_eq, mem_paraboloidCap3]
      decide
  refine eq_of_subset_of_card_le hD_sub_P ?_
  rw [card_image_affine, hDcard, card_paraboloidCap3]

end DimThree

end Finset
