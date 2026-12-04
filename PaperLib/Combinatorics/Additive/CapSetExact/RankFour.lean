module

public import PaperLib.Combinatorics.Additive.CapSetExact.SmallRanks
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Cap-Set Size `a_3(4) = 20`

This module defines the `20`-cap `Finset.coneCap4` in `Fin 4 → ZMod 3` and proves
`Finset.capSetMaxCard_four : Finset.capSetMaxCard 4 = 20` by slicing a hypothetical `21`-cap into
three `3`-dimensional hyperplanes and ruling out `(9, 9, 3)` and `(9, 8, 4)` slice triples.

## Main declarations

* `Finset.coneCap4`, `Finset.coneCap4_def`, `Finset.mem_coneCap4`, `Finset.card_coneCap4`,
  `Finset.isCapSet_coneCap4`, `Finset.capSetMaxCard_four`.
-/

@[expose] public section

open scoped BigOperators Pointwise

section Helpers

private lemma zmod3_three_smul {G : Type*} [AddCommGroup G] [Module (ZMod 3) G] (x : G) :
    x + x + x = 0 := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  calc x + x + x = (1 + 1 + 1 : ZMod 3) • x := by simp [add_smul]
    _ = (3 : ZMod 3) • x := by norm_num
    _ = 0 := by rw [h3, zero_smul]

private lemma exists_gl_last_eq_dotProduct4 {r : ℕ} (α : Fin (r + 1) → ZMod 3) (hα : α ≠ 0) :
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
    ext i j; simp only [Matrix.mul_apply, Matrix.one_apply, U, V, Matrix.of_apply]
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
        simp only [hne, ↓reduceIte]; ring_nf; rw [mul_assoc, mul_inv_cancel₀ hi₀, mul_one, sub_self]
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        have hne : i'.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last i').ne
        simp only [hne, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = i₀ <;> simp [hk, (Fin.succAbove_ne i₀ i').symm]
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
      by_cases hi : i = i₀ <;> [subst hi; simp [hi]]
      simp [inv_mul_cancel₀ hi₀]
    | p k' =>
      simp only [↓reduceIte, mul_zero, Fin.succAbove_right_injective.eq_iff,
        mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ]
      by_cases hi : i = i₀ <;> [subst hi; simp [hi]]
      simp; ring
  refine ⟨⟨U, V, hUV, hVU⟩, fun x ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply, Fin.lastCases_last]

private def blockLastMat4 {r : ℕ} (A : Matrix (Fin r) (Fin r) (ZMod 3))
    (u : Fin r → ZMod 3) (c : ZMod 3) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 3) :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases c (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ A i' j') j)
      i

private lemma blockLastMat4_one {r : ℕ} :
    blockLastMat4 (1 : Matrix (Fin r) (Fin r) (ZMod 3)) 0 1 = 1 := by
  ext i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => simp [blockLastMat4, Matrix.one_apply]
    | cast k => simp [blockLastMat4, Matrix.one_apply, (Fin.castSucc_lt_last k).ne']
  | cast i' =>
    cases j using Fin.lastCases with
    | last => simp [blockLastMat4, Matrix.one_apply, (Fin.castSucc_lt_last i').ne]
    | cast k => simp [blockLastMat4, Matrix.one_apply, Fin.castSucc_inj]

private lemma blockLastMat4_mul {r : ℕ} (A B : Matrix (Fin r) (Fin r) (ZMod 3))
    (u v : Fin r → ZMod 3) (c d : ZMod 3) :
    blockLastMat4 A u c * blockLastMat4 B v d =
      blockLastMat4 (A * B) (A.mulVec v + d • u) (c * d) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, blockLastMat4, Matrix.of_apply]
  cases i using Fin.lastCases with
  | last => cases j using Fin.lastCases <;> simp
  | cast i' =>
    cases j using Fin.lastCases with
    | last => simp [Matrix.mulVec, dotProduct, mul_comm, add_comm]
    | cast j' => simp

private def blockLastGL4 {r : ℕ} (M : Matrix.GeneralLinearGroup (Fin r) (ZMod 3))
    (u : Fin r → ZMod 3) (c : ZMod 3) (hc : c ≠ 0) :
    Matrix.GeneralLinearGroup (Fin (r + 1)) (ZMod 3) :=
  ⟨blockLastMat4 M.1 u c, blockLastMat4 M⁻¹.1 (-c⁻¹ • M⁻¹.1.mulVec u) c⁻¹,
    by
      rw [blockLastMat4_mul, M.mul_inv, mul_inv_cancel₀ hc, blockLastMat4_one.symm]; congr 1
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, M.mul_inv, Matrix.one_mulVec,
        neg_smul, neg_add_cancel],
    by
      rw [blockLastMat4_mul, M.inv_mul, inv_mul_cancel₀ hc, blockLastMat4_one.symm]; congr 1
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hc, neg_smul, one_smul, add_neg_cancel]⟩

private lemma blockLastGL4_mulVec_snoc {r : ℕ} (M : Matrix.GeneralLinearGroup (Fin r) (ZMod 3))
    (u : Fin r → ZMod 3) (c : ZMod 3) (hc : c ≠ 0) (v : Fin r → ZMod 3) (z : ZMod 3) :
    (blockLastGL4 M u c hc).1.mulVec (Fin.snoc v z) = Fin.snoc (M.1.mulVec v + z • u) (c * z) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, blockLastGL4, blockLastMat4,
    Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]
  cases i using Fin.lastCases with
  | last => simp
  | cast i' => simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma affine_image_comp4
    (M₁ M₂ : Matrix.GeneralLinearGroup (Fin 4) (ZMod 3)) (b₁ b₂ : Fin 4 → ZMod 3)
    (A : Finset (Fin 4 → ZMod 3)) :
    ((A.image fun x ↦ M₁.1.mulVec x + b₁).image fun y ↦ M₂.1.mulVec y + b₂) =
      A.image fun x ↦ (M₂ * M₁).1.mulVec x + (M₂.1.mulVec b₁ + b₂) := by
  rw [Finset.image_image]; refine Finset.image_congr fun x _ ↦ ?_
  simp only [Function.comp_apply, Units.val_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

end Helpers

namespace Finset

/-! ### `a_3(4) = 20` -/

section DimFour

/-- The canonical `20`-cap in `Fin 4 → ZMod 3`:
`{v ≠ 0 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = v 3 ^ 2}`. -/
def coneCap4 : Finset (Fin 4 → ZMod 3) :=
  univ.filter fun v ↦ v ≠ 0 ∧ (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = (v 3) ^ 2

theorem coneCap4_def :
    coneCap4 = univ.filter (fun v : Fin 4 → ZMod 3 ↦
      v ≠ 0 ∧ (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = (v 3) ^ 2) :=
  rfl

@[simp, grind =]
theorem mem_coneCap4 {v : Fin 4 → ZMod 3} :
    v ∈ coneCap4 ↔ v ≠ 0 ∧ (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = (v 3) ^ 2 := by
  simp [coneCap4_def]

/-- `Finset.coneCap4` has cardinality `20`. -/
@[simp]
theorem card_coneCap4 : coneCap4.card = 20 := by
  have hcount : coneCap4.card =
      ((univ : Finset (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3)).filter fun q ↦
        (q.1 ≠ 0 ∨ q.2.1 ≠ 0 ∨ q.2.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0) ∧
        q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 = q.2.2.2 ^ 2).card := by
    refine card_bij (fun v _ ↦ (v 0, v 1, v 2, v 3))
      (fun v hv ↦ by
        rcases mem_coneCap4.mp hv with ⟨hne, hsq⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_, hsq⟩
        by_contra h0; push Not at h0
        exact hne (funext fun i ↦ by
          fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2.1; exact h0.2.2.2]))
      (fun u _ v _ heq ↦ funext fun i ↦ by
        simp only [Prod.mk.injEq] at heq
        fin_cases i <;> [exact heq.1; exact heq.2.1; exact heq.2.2.1; exact heq.2.2.2])
      (fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨_, hne, hsq⟩
        refine ⟨![q.1, q.2.1, q.2.2.1, q.2.2.2], mem_coneCap4.mpr ⟨fun h0 ↦ ?_, hsq⟩, rfl⟩
        rcases hne with h | h | h | h
        · exact h (congrFun h0 0)
        · exact h (congrFun h0 1)
        · exact h (congrFun h0 2)
        · exact h (congrFun h0 3))
  rw [hcount]; decide

private lemma zmod3_three_sq_zero {a b c : ZMod 3}
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 0) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  revert a b c h hne; decide

private lemma zmod3_three_sq_one {a b c : ZMod 3}
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (a ≠ 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c ≠ 0) := by
  revert a b c h; decide

private lemma zmod3_dot_zero_all_nz {a₀ a₁ a₂ b₀ b₁ b₂ : ZMod 3}
    (ha0 : a₀ ≠ 0) (ha1 : a₁ ≠ 0) (ha2 : a₂ ≠ 0)
    (hb0 : b₀ ≠ 0) (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0)
    (hd : a₀ * b₀ + a₁ * b₁ + a₂ * b₂ = 0) :
    (a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂) ∨ (a₀ = -b₀ ∧ a₁ = -b₁ ∧ a₂ = -b₂) := by
  revert a₀ a₁ a₂ b₀ b₁ b₂ ha0 ha1 ha2 hb0 hb1 hb2 hd; decide

private lemma zmod3_sq_eq_one_of_ne_zero {a : ZMod 3} (ha : a ≠ 0) : a ^ 2 = 1 := by
  revert a ha; decide

private lemma zmod3_cone_last_nz_case :
    ∀ x₀ x₁ x₂ y₀ y₁ y₂ x₃ y₃ : ZMod 3,
      x₃ ≠ 0 → y₃ ≠ 0 →
      x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1 → y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 = 1 →
      x₀ * y₀ + x₁ * y₁ + x₂ * y₂ = x₃ * y₃ →
      (x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃) ∨
        (x₀ = -y₀ ∧ x₁ = -y₁ ∧ x₂ = -y₂ ∧ x₃ = -y₃) := by
  decide

/-- `Finset.coneCap4` is a cap set in `Fin 4 → ZMod 3`. -/
theorem isCapSet_coneCap4 : coneCap4.IsCapSet := by
  intro x hx y hy z hz hxyz
  have hx' := mem_coneCap4.mp hx; have hy' := mem_coneCap4.mp hy; have hz' := mem_coneCap4.mp hz
  have hz_eq : z = -(x + y) := eq_neg_of_add_eq_zero_right hxyz
  have hz_sq : (-(x 0 + y 0)) ^ 2 + (-(x 1 + y 1)) ^ 2 + (-(x 2 + y 2)) ^ 2 =
      (-(x 3 + y 3)) ^ 2 := by simpa [hz_eq] using hz'.2
  have hdot : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = x 3 * y 3 := by
    have hring2 : 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 - x 3 * y 3) =
        ((-(x 0 + y 0)) ^ 2 + (-(x 1 + y 1)) ^ 2 + (-(x 2 + y 2)) ^ 2 - (-(x 3 + y 3)) ^ 2) -
          (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2) -
          (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) := by ring
    rw [sub_eq_zero.mpr hz_sq, sub_eq_zero.mpr hx'.2, sub_eq_zero.mpr hy'.2,
      sub_zero, sub_zero] at hring2
    have h2nz : (2 : ZMod 3) ≠ 0 := by decide
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp (by simpa using hring2.symm)).resolve_left h2nz)
  have hxy_of : x = y → x = y ∧ y = z := fun h ↦ by
    refine ⟨h, ?_⟩; subst h
    exact (add_left_cancel (hxyz.trans (zmod3_three_smul x).symm)).symm
  have hne_neg : ¬ (x 0 = -y 0 ∧ x 1 = -y 1 ∧ x 2 = -y 2 ∧ x 3 = -y 3) := by
    rintro ⟨h0, h1, h2, h3⟩; apply hz'.1; rw [hz_eq]; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  have h0_nz : ∀ a b : Fin 4 → ZMod 3, a ∈ coneCap4 → b ∈ coneCap4 →
      a 3 = 0 → b 3 ≠ 0 → a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = a 3 * b 3 → False := by
    intro a b ha hb ha3 hb3 hdt
    have ha' := mem_coneCap4.mp ha; have hb' := mem_coneCap4.mp hb
    have hane : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact ha'.1 (funext fun i ↦ by
        fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2; exact ha3])
    obtain ⟨ha0, ha1, ha2⟩ := zmod3_three_sq_zero (by simpa [ha3] using ha'.2) hane
    have hb1 : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by
      rw [hb'.2, zmod3_sq_eq_one_of_ne_zero hb3]
    have hdt0 : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by simpa [ha3] using hdt
    rcases zmod3_three_sq_one hb1 with ⟨hb0, e1, e2⟩ | ⟨e0, hb1', e2⟩ | ⟨e0, e1, hb2⟩
    · simp only [e1, e2, mul_zero, add_zero] at hdt0; exact mul_ne_zero ha0 hb0 hdt0
    · simp only [e0, e2, mul_zero, zero_add, add_zero] at hdt0; exact mul_ne_zero ha1 hb1' hdt0
    · simp only [e0, e1, mul_zero, zero_add] at hdt0; exact mul_ne_zero ha2 hb2 hdt0
  by_cases hx3 : x 3 = 0
  · by_cases hy3 : y 3 = 0
    · have hxne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra h0; push Not at h0
        exact hx'.1 (funext fun i ↦ by
          fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2; exact hx3])
      have hyne : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0 := by
        by_contra h0; push Not at h0
        exact hy'.1 (funext fun i ↦ by
          fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2; exact hy3])
      obtain ⟨hx0, hx1, hx2⟩ := zmod3_three_sq_zero (by simpa [hx3] using hx'.2) hxne
      obtain ⟨hy0, hy1, hy2⟩ := zmod3_three_sq_zero (by simpa [hy3] using hy'.2) hyne
      rcases zmod3_dot_zero_all_nz hx0 hx1 hx2 hy0 hy1 hy2 (by simpa [hx3] using hdot) with
        ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
      · exact hxy_of (funext fun i ↦ by
          fin_cases i <;> [exact e0; exact e1; exact e2; exact hx3.trans hy3.symm])
      · exact absurd ⟨e0, e1, e2, by simp [hx3, hy3]⟩ hne_neg
    · exact absurd hdot (fun h ↦ h0_nz x y hx hy hx3 hy3 h)
  · by_cases hy3 : y 3 = 0
    · exact absurd (by linear_combination hdot :
        y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = y 3 * x 3) (fun h ↦ h0_nz y x hy hx hy3 hx3 h)
    · have hx1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
        rw [hx'.2, zmod3_sq_eq_one_of_ne_zero hx3]
      have hy1 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
        rw [hy'.2, zmod3_sq_eq_one_of_ne_zero hy3]
      rcases zmod3_cone_last_nz_case (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (x 3) (y 3)
          hx3 hy3 hx1 hy1 hdot with
        ⟨e0, e1, e2, e3⟩ | hneg
      · exact hxy_of (funext fun i ↦ by fin_cases i <;> [exact e0; exact e1; exact e2; exact e3])
      · exact absurd hneg hne_neg

/-! ### Affine Evaluation Reduction on `Fin 2 → ZMod 3` -/

private def affEval3 (f : ZMod 3 × ZMod 3 × ZMod 3) (p : Fin 2 → ZMod 3) : ZMod 3 :=
  f.1 * p 0 + f.2.1 * p 1 + f.2.2

private def toAff3 (t : Fin 3 → ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 :=
  (t 0, t 1, (t 0) ^ 2 + (t 1) ^ 2 + t 2)

private lemma toAff3_injective : Function.Injective toAff3 := by
  intro t₁ t₂ h
  have h0 : t₁ 0 = t₂ 0 := congrArg Prod.fst h
  have h1 : t₁ 1 = t₂ 1 := congrArg (fun p ↦ p.2.1) h
  have h2' : (t₁ 0) ^ 2 + (t₁ 1) ^ 2 + t₁ 2 = (t₂ 0) ^ 2 + (t₂ 1) ^ 2 + t₂ 2 :=
    congrArg (fun p ↦ p.2.2) h
  have h2 : t₁ 2 = t₂ 2 := by rw [h0, h1] at h2'; exact add_left_cancel h2'
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

private lemma mem_paraboloidCap3_add_iff (T : Finset (Fin 3 → ZMod 3)) (v : Fin 3 → ZMod 3) :
    v ∈ paraboloidCap3 + T ↔
      ∃ t ∈ T, v 2 - (v 0) ^ 2 - (v 1) ^ 2 = affEval3 (toAff3 t) ![v 0, v 1] := by
  rw [mem_add]
  have h3 : (3 : ZMod 3) = 0 := rfl
  constructor
  · rintro ⟨u, hu, t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [mem_paraboloidCap3] at hu
    simp only [affEval3, toAff3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hu]
    linear_combination -((u 0 * t 0 + u 1 * t 1 + t 0 ^ 2 + t 1 ^ 2) * h3)
  · rintro ⟨t, ht, heq⟩
    refine ⟨![v 0 - t 0, v 1 - t 1, (v 0 - t 0) ^ 2 + (v 1 - t 1) ^ 2],
      mem_paraboloidCap3.mpr rfl, t, ht, ?_⟩
    ext i; fin_cases i
    · simp
    · simp
    · change (v 0 - t 0) ^ 2 + (v 1 - t 1) ^ 2 + t 2 = v 2
      simp only [affEval3, toAff3, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      linear_combination -heq - (v 0 * t 0 + v 1 * t 1) * h3

private lemma card_paraboloidCap3_add_eq (T : Finset (Fin 3 → ZMod 3)) :
    (paraboloidCap3 + T).card =
      ∑ p : Fin 2 → ZMod 3, ((T.image toAff3).image fun f ↦ affEval3 f p).card := by
  have hfib : (paraboloidCap3 + T).card =
      ∑ p : Fin 2 → ZMod 3, ((paraboloidCap3 + T).filter fun v ↦ ![v 0, v 1] = p).card :=
    card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _
  rw [hfib]; refine sum_congr rfl fun p _ ↦ ?_
  refine card_bij (fun v _ ↦ v 2 - (v 0) ^ 2 - (v 1) ^ 2) (fun v hv ↦ ?_)
    (fun u hu v hv heq ↦ ?_) (fun y hy ↦ ?_)
  · rcases mem_filter.mp hv with ⟨hv_add, rfl⟩
    rcases (mem_paraboloidCap3_add_iff T v).mp hv_add with ⟨t, ht, hval⟩
    exact mem_image.mpr ⟨toAff3 t, mem_image.mpr ⟨t, ht, rfl⟩, hval.symm⟩
  · rcases mem_filter.mp hu with ⟨_, hu_p⟩; rcases mem_filter.mp hv with ⟨_, hv_p⟩
    have h0 : u 0 = v 0 := congrFun (hu_p.trans hv_p.symm) 0
    have h1 : u 1 = v 1 := congrFun (hu_p.trans hv_p.symm) 1
    ext i; fin_cases i
    · exact h0
    · exact h1
    · change u 2 = v 2; rw [h0, h1] at heq; linear_combination heq
  · rcases mem_image.mp hy with ⟨f, hf, rfl⟩; rcases mem_image.mp hf with ⟨t, ht, rfl⟩
    let v : Fin 3 → ZMod 3 := ![p 0, p 1, affEval3 (toAff3 t) p + (p 0) ^ 2 + (p 1) ^ 2]
    have hv_p : ![v 0, v 1] = p := by ext i; fin_cases i <;> rfl
    have hv_mem : v ∈ paraboloidCap3 + T := by
      rw [mem_paraboloidCap3_add_iff]; refine ⟨t, ht, ?_⟩; rw [hv_p]
      change (affEval3 (toAff3 t) p + (p 0) ^ 2 + (p 1) ^ 2) - (p 0) ^ 2 - (p 1) ^ 2 =
        affEval3 (toAff3 t) p
      ring
    refine ⟨v, mem_filter.mpr ⟨hv_mem, hv_p⟩, ?_⟩
    have hp' : ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
    change (affEval3 (toAff3 t) p + (p 0) ^ 2 + (p 1) ^ 2) - (p 0) ^ 2 - (p 1) ^ 2 =
      affEval3 (toAff3 t) ![p 0, p 1]
    rw [hp']; ring

private lemma affEval3_eq_line_card_eq {a b c : ZMod 3} (hab : a ≠ 0 ∨ b ≠ 0) :
    (univ.filter fun p : Fin 2 → ZMod 3 ↦ a * p 0 + b * p 1 = c).card = 3 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    refine card_bij (fun p _ ↦ p 0) (fun _ _ ↦ mem_univ _) (fun p hp q hq hpq ↦ ?_)
      (fun x _ ↦ ⟨![x, c * b⁻¹], mem_filter.mpr ⟨mem_univ _, by
        simp [ha, mul_comm b _, mul_assoc, inv_mul_cancel₀ hb]⟩, rfl⟩) |>.trans
      (by simp [ZMod.card])
    have hp' := (mem_filter.mp hp).2; have hq' := (mem_filter.mp hq).2
    have hp1 : p 1 = q 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      simp only [ha, zero_mul, zero_add] at hp' hq'; linear_combination hp' - hq')).resolve_left hb)
    ext i; fin_cases i <;> [exact hpq; exact hp1]
  · refine card_bij (fun p _ ↦ p 1) (fun _ _ ↦ mem_univ _) (fun p hp q hq hpq ↦ ?_)
      (fun y _ ↦ ⟨![(c - b * y) * a⁻¹, y], mem_filter.mpr ⟨mem_univ _, by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_comm a _, mul_assoc, inv_mul_cancel₀ ha, mul_one, sub_add_cancel]⟩, rfl⟩)
      |>.trans (by simp [ZMod.card])
    have hp' := (mem_filter.mp hp).2; have hq' := (mem_filter.mp hq).2
    have hp0 : p 0 = q 0 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hp' - hq' - b * (sub_eq_zero.mpr hpq))).resolve_left ha)
    ext i; fin_cases i <;> [exact hp0; exact hpq]

private lemma affEval3_eq_line_card_le {f g : ZMod 3 × ZMod 3 × ZMod 3} (hfg : f ≠ g) :
    (univ.filter fun p : Fin 2 → ZMod 3 ↦ affEval3 f p = affEval3 g p).card ≤ 3 := by
  by_cases h12 : f.1 = g.1 ∧ f.2.1 = g.2.1
  · have h3 : f.2.2 ≠ g.2.2 := fun h ↦ hfg (Prod.ext h12.1 (Prod.ext h12.2 h))
    have hempty : (univ.filter fun p : Fin 2 → ZMod 3 ↦ affEval3 f p = affEval3 g p) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro p hp
      have heq := (mem_filter.mp hp).2
      simp only [affEval3, h12.1, h12.2] at heq; exact h3 (add_left_cancel heq)
    simp [hempty]
  · have hnz : f.1 - g.1 ≠ 0 ∨ f.2.1 - g.2.1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact h12 ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩
    have heq : (univ.filter fun p : Fin 2 → ZMod 3 ↦ affEval3 f p = affEval3 g p) =
        univ.filter fun p : Fin 2 → ZMod 3 ↦
          (f.1 - g.1) * p 0 + (f.2.1 - g.2.1) * p 1 = g.2.2 - f.2.2 := by
      ext p; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, affEval3]
      constructor <;> intro h <;> linear_combination h
    rw [heq]; exact (affEval3_eq_line_card_eq hnz).le

private lemma zmod3_three_distinct_of_ne {u v : ZMod 3} (h : u ≠ v) :
    u ≠ -(u + v) ∧ v ≠ -(u + v) := by
  revert u v h; decide

private lemma unitSquareCap2_dot_le_two_count :
    ((univ.erase (0 : Fin 2 → ZMod 3)).filter fun q ↦
      (unitSquareCap2.image (· ⬝ᵥ q)).card ≤ 2).card = 4 := by
  decide

private lemma card_dotProduct_le_two_of_card_four {V : Finset (Fin 2 → ZMod 3)} (hV : V.card = 4) :
    ((univ.erase (0 : Fin 2 → ZMod 3)).filter fun q ↦
      (V.image (· ⬝ᵥ q)).card ≤ 2).card ≤ 4 := by
  classical
  by_cases hcap : V.IsCapSet
  · obtain ⟨M, b, hMV⟩ := isCapSet_two_affine_equiv_unitSquareCap2 hcap hV
    let MT : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
      ⟨Matrix.transpose M.1, Matrix.transpose M⁻¹.1,
        by rw [← Matrix.transpose_mul, M.inv_mul, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, M.mul_inv, Matrix.transpose_one]⟩
    have himg_eq : ∀ q' : Fin 2 → ZMod 3,
        (unitSquareCap2.image (· ⬝ᵥ q')).card =
          (V.image (· ⬝ᵥ (MT.1.mulVec q'))).card := fun q' ↦ by
      rw [← hMV, image_image]
      dsimp only [Function.comp_def]
      have hdot : ∀ v : Fin 2 → ZMod 3,
          (M.1.mulVec v + b) ⬝ᵥ q' = v ⬝ᵥ (MT.1.mulVec q') + b ⬝ᵥ q' := fun v ↦ by
        simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Fin.sum_univ_two, MT,
          Matrix.transpose_apply]
        ring
      have hshift : (V.image fun v ↦ (M.1.mulVec v + b) ⬝ᵥ q') =
          (V.image (· ⬝ᵥ (MT.1.mulVec q'))).image (· + b ⬝ᵥ q') := by
        rw [image_image]; exact image_congr fun v _ ↦ hdot v
      rw [hshift, card_image_of_injective _ (add_left_injective _)]
    have hbij : ((univ.erase (0 : Fin 2 → ZMod 3)).filter fun q ↦
          (V.image (· ⬝ᵥ q)).card ≤ 2).card =
        ((univ.erase (0 : Fin 2 → ZMod 3)).filter fun q' ↦
          (unitSquareCap2.image (· ⬝ᵥ q')).card ≤ 2).card := by
      refine card_bij (fun q _ ↦ MT⁻¹.1.mulVec q) (fun q hq ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_)
        (fun q' hq' ↦ ?_)
      · rcases mem_filter.mp hq with ⟨hq0, hqle⟩
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun hz ↦ (mem_erase.mp hq0).1 (by
          calc q = MT.1.mulVec (MT⁻¹.1.mulVec q) := by
                rw [Matrix.mulVec_mulVec, MT.mul_inv, Matrix.one_mulVec]
            _ = 0 := by rw [hz, Matrix.mulVec_zero]), mem_univ _⟩, ?_⟩
        rwa [himg_eq, Matrix.mulVec_mulVec, MT.mul_inv, Matrix.one_mulVec]
      · have h := congrArg MT.1.mulVec heq
        simpa [Matrix.mulVec_mulVec, MT.mul_inv, Matrix.one_mulVec] using h
      · rcases mem_filter.mp hq' with ⟨hq'0, hq'le⟩
        refine ⟨MT.1.mulVec q', mem_filter.mpr ⟨mem_erase.mpr ⟨fun hz ↦ (mem_erase.mp hq'0).1 (by
          calc q' = MT⁻¹.1.mulVec (MT.1.mulVec q') := by
                rw [Matrix.mulVec_mulVec, MT.inv_mul, Matrix.one_mulVec]
            _ = 0 := by rw [hz, Matrix.mulVec_zero]), mem_univ _⟩,
          by rwa [← himg_eq q']⟩, by rw [Matrix.mulVec_mulVec, MT.inv_mul, Matrix.one_mulVec]⟩
    rw [hbij, unitSquareCap2_dot_le_two_count]
  · simp only [isCapSet_iff, not_forall, not_and] at hcap
    rcases hcap with ⟨a, ha, b, hb, c, hc, hsum, hnot⟩
    have hab : a ≠ b := fun hab ↦ hnot hab (by
      subst hab
      exact (add_left_cancel (hsum.trans (zmod3_three_smul a).symm)).symm)
    have hsub : ((univ.erase (0 : Fin 2 → ZMod 3)).filter fun q ↦
          (V.image (· ⬝ᵥ q)).card ≤ 2) ⊆
        (univ.filter fun q : Fin 2 → ZMod 3 ↦ (b - a) ⬝ᵥ q = 0) := by
      intro q hq; refine mem_filter.mpr ⟨mem_univ _, ?_⟩; by_contra hnz
      have hne : a ⬝ᵥ q ≠ b ⬝ᵥ q := fun heq ↦ hnz (by
        calc (b - a) ⬝ᵥ q = b ⬝ᵥ q - a ⬝ᵥ q := by simp [sub_dotProduct]
          _ = 0 := sub_eq_zero.mpr heq.symm)
      have hc_eq : c ⬝ᵥ q = -(a ⬝ᵥ q + b ⬝ᵥ q) := eq_neg_of_add_eq_zero_right (by
        calc a ⬝ᵥ q + b ⬝ᵥ q + c ⬝ᵥ q = (a + b + c) ⬝ᵥ q := by simp [add_dotProduct]
          _ = 0 := by rw [hsum, zero_dotProduct])
      obtain ⟨h1, _⟩ := zmod3_three_distinct_of_ne hne
      have hsub3 : {a ⬝ᵥ q, b ⬝ᵥ q, c ⬝ᵥ q} ⊆ V.image (· ⬝ᵥ q) := fun z hz ↦ by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact mem_image.mpr ⟨_, by assumption, rfl⟩
      have hc3 : ({a ⬝ᵥ q, b ⬝ᵥ q, c ⬝ᵥ q} : Finset (ZMod 3)).card = 3 := by
        rw [card_insert_of_notMem, card_pair]
        · rwa [hc_eq]
        · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne, hc_eq ▸ h1⟩
      have := (card_le_card hsub3).trans (mem_filter.mp hq).2; omega
    have hline : (univ.filter fun q : Fin 2 → ZMod 3 ↦ (b - a) ⬝ᵥ q = 0).card = 3 := by
      have hne0 : (b - a) 0 ≠ 0 ∨ (b - a) 1 ≠ 0 := by
        by_contra h0; push Not at h0
        exact sub_ne_zero.mpr hab.symm (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2])
      simpa [dotProduct, Fin.sum_univ_two] using affEval3_eq_line_card_eq (c := 0) hne0
    exact (card_le_card hsub).trans (by omega)

private lemma zmod3_collinear_pairs :
    ∀ a₁ b₁ a₂ b₂ : ZMod 3, (a₁ ≠ 0 ∨ b₁ ≠ 0) → (a₂ ≠ 0 ∨ b₂ ≠ 0) →
      a₁ * b₂ - b₁ * a₂ = 0 → ∃ α : ZMod 3, α ≠ 0 ∧ a₂ = α * a₁ ∧ b₂ = α * b₁ := by
  decide

private lemma affEval3_two_zeros_prop {h₁ h₂ : ZMod 3 × ZMod 3 × ZMod 3}
    (hh1 : h₁ ≠ 0) (hh2 : h₂ ≠ 0)
    (h2 : 2 ≤ (univ.filter fun p : Fin 2 → ZMod 3 ↦
      affEval3 h₁ p = 0 ∧ affEval3 h₂ p = 0).card) :
    ∃ α : ZMod 3, α ≠ 0 ∧ h₂ = (α * h₁.1, α * h₁.2.1, α * h₁.2.2) := by
  have h2' : 1 < (univ.filter fun p : Fin 2 → ZMod 3 ↦
      affEval3 h₁ p = 0 ∧ affEval3 h₂ p = 0).card := Nat.lt_of_lt_of_le (by decide) h2
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp h2'
  have hp1 := (mem_filter.mp hp).2.1; have hp2 := (mem_filter.mp hp).2.2
  have hq1 := (mem_filter.mp hq).2.1; have hq2 := (mem_filter.mp hq).2.2
  have hlin1 : h₁.1 * (p 0 - q 0) + h₁.2.1 * (p 1 - q 1) = 0 := by
    simp only [affEval3] at hp1 hq1; linear_combination hp1 - hq1
  have hlin2 : h₂.1 * (p 0 - q 0) + h₂.2.1 * (p 1 - q 1) = 0 := by
    simp only [affEval3] at hp2 hq2; linear_combination hp2 - hq2
  have h1nz : h₁.1 ≠ 0 ∨ h₁.2.1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hh1 (Prod.ext h0.1 (Prod.ext h0.2 (by simpa [affEval3, h0.1, h0.2] using hp1)))
  have h2nz : h₂.1 ≠ 0 ∨ h₂.2.1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hh2 (Prod.ext h0.1 (Prod.ext h0.2 (by simpa [affEval3, h0.1, h0.2] using hp2)))
  have hdet : h₁.1 * h₂.2.1 - h₁.2.1 * h₂.1 = 0 := by
    by_cases hpq1 : p 1 - q 1 = 0
    · have hpq0 : p 0 - q 0 ≠ 0 := fun h0 ↦ hpq (funext fun i ↦ by
        fin_cases i <;> exact sub_eq_zero.mp (by assumption))
      have h10 : h₁.1 = 0 := (mul_eq_zero.mp (by simpa [hpq1] using hlin1)).resolve_right hpq0
      have h20 : h₂.1 = 0 := (mul_eq_zero.mp (by simpa [hpq1] using hlin2)).resolve_right hpq0
      simp [h10, h20]
    · exact (mul_eq_zero.mp (by linear_combination h₁.1 * hlin2 - h₂.1 * hlin1 :
        (h₁.1 * h₂.2.1 - h₁.2.1 * h₂.1) * (p 1 - q 1) = 0)).resolve_right hpq1
  obtain ⟨α, hα, e1, e2⟩ := zmod3_collinear_pairs h₁.1 h₁.2.1 h₂.1 h₂.2.1 h1nz h2nz hdet
  refine ⟨α, hα, Prod.ext e1 (Prod.ext e2 ?_)⟩
  simp only [affEval3] at hp1 hp2
  rw [e1, e2] at hp2; linear_combination hp2 - α * hp1

private lemma zmod3_zero_x_y_add_card_eq_two {x y : ZMod 3}
    (h : ({(0 : ZMod 3), x, y, x + y} : Finset (ZMod 3)).card = 2) :
    x = 0 ∨ y = 0 := by
  revert x y h; decide

private lemma not_P2_ge_7_of_alpha_one {g₁ g₂ g₃ g₄ : ZMod 3 × ZMod 3 × ZMod 3}
    (hg12 : g₁ ≠ g₂) (hg13 : g₁ ≠ g₃) (h12_34 : g₁ - g₂ = g₃ - g₄) :
    (univ.filter fun p : Fin 2 → ZMod 3 ↦
      (({g₁, g₂, g₃, g₄} : Finset _).image (fun f ↦ affEval3 f p)).card = 2).card ≤ 6 := by
  classical
  have h12' := congrArg Prod.fst h12_34
  have h12b := congrArg (fun q ↦ q.2.1) h12_34
  have h12c := congrArg (fun q ↦ q.2.2) h12_34
  simp only [Prod.fst_sub, Prod.snd_sub] at h12' h12b h12c
  have hsub : (univ.filter fun p : Fin 2 → ZMod 3 ↦
        (({g₁, g₂, g₃, g₄} : Finset _).image (fun f ↦ affEval3 f p)).card = 2) ⊆
      (univ.filter fun p : Fin 2 → ZMod 3 ↦ affEval3 g₁ p = affEval3 g₂ p) ∪
      (univ.filter fun p : Fin 2 → ZMod 3 ↦ affEval3 g₁ p = affEval3 g₃ p) := by
    intro p hp
    have hp2 := (mem_filter.mp hp).2
    let x := affEval3 g₂ p - affEval3 g₁ p
    let y := affEval3 g₃ p - affEval3 g₁ p
    have h4 : affEval3 g₄ p - affEval3 g₁ p = x + y := by
      simp only [x, y, affEval3]
      linear_combination p 0 * h12' + p 1 * h12b + h12c
    have hshift : (({g₁, g₂, g₃, g₄} : Finset _).image (fun f ↦ affEval3 f p)).image
          (· - affEval3 g₁ p) = {(0 : ZMod 3), x, y, x + y} := by
      ext z; simp only [mem_image, mem_insert, mem_singleton]
      constructor
      · rintro ⟨w, ⟨f, rfl | rfl | rfl | rfl, rfl⟩, rfl⟩
        · left; ring
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; exact h4
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨affEval3 g₁ p, ⟨g₁, Or.inl rfl, rfl⟩, sub_self _⟩
        · exact ⟨affEval3 g₂ p, ⟨g₂, Or.inr (Or.inl rfl), rfl⟩, rfl⟩
        · exact ⟨affEval3 g₃ p, ⟨g₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩
        · exact ⟨affEval3 g₄ p, ⟨g₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩, h4⟩
    have hc2 : ({(0 : ZMod 3), x, y, x + y} : Finset (ZMod 3)).card = 2 := by
      rw [← hshift, card_image_of_injective _ sub_left_injective]; exact hp2
    rcases zmod3_zero_x_y_add_card_eq_two hc2 with hx | hy
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (sub_eq_zero.mp hx).symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (sub_eq_zero.mp hy).symm⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (affEval3_eq_line_card_le hg12) (affEval3_eq_line_card_le hg13)))

private lemma not_P2_ge_7_of_match {g₁ g₂ g₃ g₄ : ZMod 3 × ZMod 3 × ZMod 3}
    (hg12 : g₁ ≠ g₂) (hg13 : g₁ ≠ g₃) (hg14 : g₁ ≠ g₄) (hg34 : g₃ ≠ g₄)
    (hm12 : 2 ≤ (univ.filter fun p : Fin 2 → ZMod 3 ↦
      affEval3 g₁ p = affEval3 g₂ p ∧ affEval3 g₃ p = affEval3 g₄ p).card) :
    (univ.filter fun p : Fin 2 → ZMod 3 ↦
      (({g₁, g₂, g₃, g₄} : Finset _).image (fun f ↦ affEval3 f p)).card = 2).card ≤ 6 := by
  have hfilt : (univ.filter fun p : Fin 2 → ZMod 3 ↦
        affEval3 g₁ p = affEval3 g₂ p ∧ affEval3 g₃ p = affEval3 g₄ p) ⊆
      univ.filter fun p ↦ affEval3 (g₁ - g₂) p = 0 ∧ affEval3 (g₃ - g₄) p = 0 := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨_, h12, h34⟩
    simp only [affEval3] at h12 h34
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · simp only [affEval3, Prod.fst_sub, Prod.snd_sub]; linear_combination h12
    · simp only [affEval3, Prod.fst_sub, Prod.snd_sub]; linear_combination h34
  obtain ⟨α, hα, hrel⟩ := affEval3_two_zeros_prop (sub_ne_zero.mpr hg12)
    (sub_ne_zero.mpr hg34) (hm12.trans (card_le_card hfilt))
  have hα_cases : α = 1 ∨ α = 2 := by clear hrel; revert α hα; decide
  rcases hα_cases with rfl | rfl
  · exact not_P2_ge_7_of_alpha_one hg12 hg13 (by simp only [one_mul] at hrel; exact hrel.symm)
  · have h12_43 : g₁ - g₂ = g₄ - g₃ := by
      have h2z : (2 : ZMod 3) = -1 := rfl
      have h1 := congrArg Prod.fst hrel
      have h2 := congrArg (fun q ↦ q.2.1) hrel
      have h3 := congrArg (fun q ↦ q.2.2) hrel
      simp only [Prod.fst_sub, Prod.snd_sub, h2z] at h1 h2 h3
      refine Prod.ext (by change g₁.1 - g₂.1 = g₄.1 - g₃.1; linear_combination h1)
        (Prod.ext (by change g₁.2.1 - g₂.2.1 = g₄.2.1 - g₃.2.1; linear_combination h2)
          (by change g₁.2.2 - g₂.2.2 = g₄.2.2 - g₃.2.2; linear_combination h3))
    have hF_swap : ({g₁, g₂, g₄, g₃} : Finset (ZMod 3 × ZMod 3 × ZMod 3)) =
        {g₁, g₂, g₃, g₄} := by ext x; simp [or_comm]
    simpa [hF_swap] using not_P2_ge_7_of_alpha_one hg12 hg14 h12_43

private lemma zmod3_four_vals_two_two {a b c d c₁ c₂ : ZMod 3} (hc12 : c₁ ≠ c₂)
    (ha : a = c₁ ∨ a = c₂) (hb : b = c₁ ∨ b = c₂)
    (hc : c = c₁ ∨ c = c₂) (hd : d = c₁ ∨ d = c₂)
    (h2 : (if a = c₁ then (1 : ℕ) else 0) + (if b = c₁ then 1 else 0) +
      (if c = c₁ then 1 else 0) + (if d = c₁ then 1 else 0) = 2) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases ha with rfl | rfl <;> rcases hb with h1 | h1 <;>
    rcases hc with h2' | h2' <;> rcases hd with h3 | h3 <;>
    simp [h1, h2', h3, hc12, hc12.symm] at h2 ⊢

private lemma sum_affEval3_card_ge_21 {F : Finset (ZMod 3 × ZMod 3 × ZMod 3)}
    (hF : F.card = 4) :
    21 ≤ ∑ p : Fin 2 → ZMod 3, (F.image fun f ↦ affEval3 f p).card := by
  classical
  let s : (Fin 2 → ZMod 3) → ℕ := fun p ↦ (F.image fun f ↦ affEval3 f p).card
  have hFne : F.Nonempty := card_pos.mp (by omega)
  have hs_bd : ∀ p : Fin 2 → ZMod 3, 1 ≤ s p ∧ s p ≤ 3 := fun p ↦
    ⟨card_pos.mpr (hFne.image _), (card_le_univ _).trans_eq (by simp [ZMod.card])⟩
  let P1 := univ.filter fun p : Fin 2 → ZMod 3 ↦ s p = 1
  let P2 := univ.filter fun p : Fin 2 → ZMod 3 ↦ s p = 2
  let P3 := univ.filter fun p : Fin 2 → ZMod 3 ↦ s p = 3
  have h12 : Disjoint P1 P2 := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have h123 : Disjoint (P1 ∪ P2) P3 := disjoint_left.mpr fun p hp hp3 ↦ by
    rcases mem_union.mp hp with hp1 | hp2
    · exact absurd ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp3).2) (by decide)
    · exact absurd ((mem_filter.mp hp2).2.symm.trans (mem_filter.mp hp3).2) (by decide)
  have huniv : P1 ∪ P2 ∪ P3 = univ := by
    ext p; simp only [mem_union, mem_univ, iff_true]
    rcases hs_bd p with ⟨h1, h3⟩; interval_cases hs : s p <;> simp [P1, P2, P3, hs]
  have hpart : P1.card + P2.card + P3.card = 9 := by
    have hc := congrArg card huniv
    rw [card_union_of_disjoint h123, card_union_of_disjoint h12, card_univ, Fintype.card_pi] at hc
    simpa [ZMod.card] using hc
  have hsum_eq : ∑ p : Fin 2 → ZMod 3, s p = P1.card + 2 * P2.card + 3 * P3.card := by
    rw [← huniv, sum_union h123, sum_union h12]
    have hsum_c : ∀ k (S : Finset (Fin 2 → ZMod 3)),
        (∀ p ∈ S, s p = k) → ∑ p ∈ S, s p = k * S.card := fun k S hk ↦ by
      rw [sum_congr rfl hk, sum_const, smul_eq_mul, mul_comm]
    rw [hsum_c 1 P1 fun _ hp ↦ (mem_filter.mp hp).2, hsum_c 2 P2 fun _ hp ↦ (mem_filter.mp hp).2,
      hsum_c 3 P3 fun _ hp ↦ (mem_filter.mp hp).2]; ring
  have hP1_le : P1.card ≤ 1 := by
    by_contra hlt; push Not at hlt
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hlt; obtain ⟨f₀, hf₀⟩ := hFne
    have hconst : ∀ r ∈ P1, ∀ f ∈ F, affEval3 f r = affEval3 f₀ r := fun r hr f hf ↦ by
      obtain ⟨c, hc⟩ := card_eq_one.mp (mem_filter.mp hr).2
      exact (mem_singleton.mp (hc ▸ mem_image.mpr ⟨f, hf, rfl⟩)).trans
        (mem_singleton.mp (hc ▸ mem_image.mpr ⟨f₀, hf₀, rfl⟩)).symm
    have hinj : Set.InjOn
        (fun f : ZMod 3 × ZMod 3 × ZMod 3 ↦ if p 0 = q 0 then f.1 else f.2.1) F := by
      intro f hf g hg heq
      have hfp := (hconst p hp f hf).trans (hconst p hp g hg).symm
      have hfq := (hconst q hq f hf).trans (hconst q hq g hg).symm
      by_cases h0 : p 0 = q 0
      · simp only [h0, ↓reduceIte] at heq
        have h1 : p 1 ≠ q 1 := fun h1 ↦ hpq (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1])
        have h21 : f.2.1 = g.2.1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
          simp only [affEval3, h0, heq] at hfp hfq; linear_combination hfp - hfq)).resolve_right
          (sub_ne_zero.mpr h1))
        simp only [affEval3, heq, h21] at hfp
        exact Prod.ext heq (Prod.ext h21 (add_left_cancel hfp))
      · simp only [h0, ↓reduceIte] at heq
        have h10 : f.1 = g.1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
          simp only [affEval3, heq] at hfp hfq; linear_combination hfp - hfq)).resolve_right
          (sub_ne_zero.mpr h0))
        simp only [affEval3, h10, heq] at hfp
        exact Prod.ext h10 (Prod.ext heq (add_left_cancel hfp))
    have hle3 : F.card ≤ 3 :=
      (card_le_card_of_injOn _ (fun _ _ ↦ mem_univ _) hinj).trans_eq (by simp [ZMod.card])
    omega
  have hgoal_bound : 2 * P1.card + P2.card ≤ 6 := by
    rcases Nat.lt_or_ge P1.card 1 with h0 | h1
    · have hP1_0 : P1.card = 0 := by omega
      let agreeCount : (Fin 2 → ZMod 3) → ℕ := fun p ↦
        (F.offDiag.filter fun fg ↦ affEval3 fg.1 p = affEval3 fg.2 p).card
      have hsum_agree_le : ∑ p : Fin 2 → ZMod 3, agreeCount p ≤ 36 := by
        have hswap : ∑ p : Fin 2 → ZMod 3, agreeCount p =
            ∑ fg ∈ F.offDiag, (univ.filter fun p : Fin 2 → ZMod 3 ↦
              affEval3 fg.1 p = affEval3 fg.2 p).card := by
          dsimp only [agreeCount]; simp only [card_filter]; rw [sum_comm]
        rw [hswap]
        calc ∑ fg ∈ F.offDiag, _ ≤ ∑ _fg ∈ F.offDiag, 3 :=
              sum_le_sum fun fg hfg ↦ affEval3_eq_line_card_le (mem_offDiag.mp hfg).2.2
          _ = F.offDiag.card * 3 := by rw [sum_const, smul_eq_mul]
          _ = 36 := by rw [offDiag_card, hF]
      have hagree_fib : ∀ p : Fin 2 → ZMod 3,
          agreeCount p = ∑ c ∈ F.image (fun f ↦ affEval3 f p),
            (F.filter fun f ↦ affEval3 f p = c).card *
              ((F.filter fun f ↦ affEval3 f p = c).card - 1) := fun p ↦ by
        have hfib_off : (F.offDiag.filter fun fg ↦ affEval3 fg.1 p = affEval3 fg.2 p) =
            (F.image fun f ↦ affEval3 f p).biUnion fun c ↦
              (F.filter fun f ↦ affEval3 f p = c).offDiag := by
          ext ⟨f, g⟩; simp only [mem_filter, mem_offDiag, mem_biUnion, mem_image]
          constructor
          · rintro ⟨⟨hf, hg, hne⟩, heq⟩
            exact ⟨affEval3 f p, ⟨f, hf, rfl⟩, ⟨hf, rfl⟩, ⟨hg, heq.symm⟩, hne⟩
          · rintro ⟨c, _, ⟨hf, rfl⟩, ⟨hg, heq⟩, hne⟩; exact ⟨⟨hf, hg, hne⟩, heq.symm⟩
        dsimp only [agreeCount]; rw [hfib_off, card_biUnion]
        · refine sum_congr rfl fun c _ ↦ by rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
        · intro c₁ _ c₂ _ hne; rw [Function.onFun, disjoint_left]; rintro ⟨f, g⟩ hf1 hf2
          exact hne (((mem_offDiag.mp hf1).1 |> mem_filter.mp).2.symm.trans
            ((mem_offDiag.mp hf2).1 |> mem_filter.mp).2)
      have hsum_fib : ∀ p : Fin 2 → ZMod 3,
          ∑ c ∈ F.image (fun f ↦ affEval3 f p),
            (F.filter fun f ↦ affEval3 f p = c).card = 4 := fun p ↦ by
        rw [← card_eq_sum_card_fiberwise (f := fun f ↦ affEval3 f p) (t := F.image _)
          (fun f hf ↦ mem_image.mpr ⟨f, hf, rfl⟩), hF]
      have hP2_agree : ∀ p ∈ P2, agreeCount p = 4 ∨ agreeCount p = 6 := fun p hp ↦ by
        obtain ⟨c₁, c₂, hc12, himg⟩ := card_eq_two.mp (mem_filter.mp hp).2
        have htot := hsum_fib p; rw [hagree_fib]; rw [himg, sum_pair hc12] at htot ⊢
        have hc1_pos : 1 ≤ (F.filter fun f ↦ affEval3 f p = c₁).card := card_pos.mpr (by
          rcases mem_image.mp (himg ▸ mem_insert_self _ _) with ⟨f, hf, rfl⟩
          exact ⟨f, mem_filter.mpr ⟨hf, rfl⟩⟩)
        have hc2_pos : 1 ≤ (F.filter fun f ↦ affEval3 f p = c₂).card := card_pos.mpr (by
          rcases mem_image.mp (himg ▸ mem_insert_of_mem (mem_singleton_self _)) with ⟨f, hf, rfl⟩
          exact ⟨f, mem_filter.mpr ⟨hf, rfl⟩⟩)
        have hc1_le : (F.filter fun f ↦ affEval3 f p = c₁).card ≤ 4 :=
          (card_filter_le _ _).trans hF.le
        have hc2_le : (F.filter fun f ↦ affEval3 f p = c₂).card ≤ 4 :=
          (card_filter_le _ _).trans hF.le
        interval_cases a : (F.filter fun f ↦ affEval3 f p = c₁).card <;>
          interval_cases b : (F.filter fun f ↦ affEval3 f p = c₂).card <;> omega
      have hP3_agree : ∀ p ∈ P3, 2 ≤ agreeCount p := fun p hp ↦ by
        have himg_u : F.image (fun f ↦ affEval3 f p) = univ :=
          eq_univ_of_card _ ((mem_filter.mp hp).2.trans (by simp [ZMod.card]))
        have hsum3 : ∀ g : ZMod 3 → ℕ, ∑ c : ZMod 3, g c = g 0 + g 1 + g 2 :=
          fun g ↦ Fin.sum_univ_three g
        have htot := hsum_fib p; rw [hagree_fib]; rw [himg_u, hsum3] at htot ⊢
        have hk_pos : ∀ c : ZMod 3, 1 ≤ (F.filter fun f ↦ affEval3 f p = c).card := fun c ↦
          card_pos.mpr (by
            rcases mem_image.mp (himg_u ▸ mem_univ c) with ⟨f, hf, rfl⟩
            exact ⟨f, mem_filter.mpr ⟨hf, rfl⟩⟩)
        have hk_le : ∀ c : ZMod 3, (F.filter fun f ↦ affEval3 f p = c).card ≤ 4 := fun c ↦
          (card_filter_le _ _).trans hF.le
        have k0 := hk_pos 0; have k1 := hk_pos 1; have k2 := hk_pos 2
        have k0' := hk_le 0; have k1' := hk_le 1; have k2' := hk_le 2
        interval_cases a : (F.filter fun f ↦ affEval3 f p = 0).card <;>
          interval_cases b : (F.filter fun f ↦ affEval3 f p = 1).card <;>
          interval_cases c : (F.filter fun f ↦ affEval3 f p = 2).card <;> omega
      let P31 := P2.filter fun p ↦ agreeCount p = 6
      let P22 := P2.filter fun p ↦ agreeCount p = 4
      have hP2_split : P31.card + P22.card = P2.card := by
        have hd : Disjoint P31 P22 := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hu : P31 ∪ P22 = P2 := by
          ext p; simp only [P31, P22, mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hp; rcases hP2_agree p hp with h | h <;> [right; left] <;> exact ⟨hp, h⟩
        rw [← hu, card_union_of_disjoint hd]
      have hbound36 : 6 * P31.card + 4 * P22.card + 2 * P3.card ≤ 36 := by
        have hdisj_p : Disjoint (P31 ∪ P22) P3 := disjoint_of_subset_left
          (fun p hp ↦ by rcases mem_union.mp hp with hp' | hp' <;> exact (mem_filter.mp hp').1)
          (disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega)
        have hd31 : Disjoint P31 P22 := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        calc 6 * P31.card + 4 * P22.card + 2 * P3.card
            = ∑ _p ∈ P31, 6 + ∑ _p ∈ P22, 4 + ∑ _p ∈ P3, 2 := by
              simp only [sum_const, smul_eq_mul]; ring
          _ ≤ ∑ p ∈ P31, agreeCount p + ∑ p ∈ P22, agreeCount p + ∑ p ∈ P3, agreeCount p :=
              Nat.add_le_add (Nat.add_le_add
                (le_of_eq (sum_congr rfl fun p hp ↦ (mem_filter.mp hp).2.symm))
                (le_of_eq (sum_congr rfl fun p hp ↦ (mem_filter.mp hp).2.symm)))
                (sum_le_sum hP3_agree)
          _ = ∑ p ∈ P31 ∪ P22 ∪ P3, agreeCount p := by rw [sum_union hdisj_p, sum_union hd31]
          _ ≤ ∑ p : Fin 2 → ZMod 3, agreeCount p := sum_le_sum_of_subset (subset_univ _)
          _ ≤ 36 := hsum_agree_le
      by_contra hlt; push Not at hlt
      have hP22_5 : 5 ≤ P22.card := by omega
      obtain ⟨g₁, S₁, hg1, rfl, hS1⟩ := card_eq_succ.mp hF
      obtain ⟨g₂, S₂, hg2, rfl, hS2⟩ := card_eq_succ.mp hS1
      obtain ⟨g₃, S₃, hg3, rfl, hS3⟩ := card_eq_succ.mp hS2
      obtain ⟨g₄, rfl⟩ := card_eq_one.mp hS3
      have hg12 : g₁ ≠ g₂ := fun h ↦ hg1 (h ▸ mem_insert_self _ _)
      have hg13 : g₁ ≠ g₃ := fun h ↦ hg1 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
      have hg14 : g₁ ≠ g₄ := fun h ↦
        hg1 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      have hg23 : g₂ ≠ g₃ := fun h ↦ hg2 (h ▸ mem_insert_self _ _)
      have hg24 : g₂ ≠ g₄ := fun h ↦ hg2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hg34 : g₃ ≠ g₄ := fun h ↦ hg3 (h ▸ mem_singleton_self _)
      let M₁ := univ.filter fun p : Fin 2 → ZMod 3 ↦
        affEval3 g₁ p = affEval3 g₂ p ∧ affEval3 g₃ p = affEval3 g₄ p
      let M₂ := univ.filter fun p : Fin 2 → ZMod 3 ↦
        affEval3 g₁ p = affEval3 g₃ p ∧ affEval3 g₂ p = affEval3 g₄ p
      let M₃ := univ.filter fun p : Fin 2 → ZMod 3 ↦
        affEval3 g₁ p = affEval3 g₄ p ∧ affEval3 g₂ p = affEval3 g₃ p
      have hP22_sub : P22 ⊆ M₁ ∪ M₂ ∪ M₃ := by
        intro p hp
        obtain ⟨c₁, c₂, hc12, himg⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp hp).1).2
        have htot := hsum_fib p; have hp4 := (mem_filter.mp hp).2
        rw [hagree_fib] at hp4; rw [himg, sum_pair hc12] at htot hp4
        have hc1_pos : 1 ≤ (({g₁, g₂, g₃, g₄} : Finset _).filter
            (fun f ↦ affEval3 f p = c₁)).card := card_pos.mpr (by
          rcases mem_image.mp (himg ▸ mem_insert_self _ _) with ⟨f, hf, rfl⟩
          exact ⟨f, mem_filter.mpr ⟨hf, rfl⟩⟩)
        have hc2_pos : 1 ≤ (({g₁, g₂, g₃, g₄} : Finset _).filter
            (fun f ↦ affEval3 f p = c₂)).card := card_pos.mpr (by
          rcases mem_image.mp (himg ▸ mem_insert_of_mem (mem_singleton_self _)) with ⟨f, hf, rfl⟩
          exact ⟨f, mem_filter.mpr ⟨hf, rfl⟩⟩)
        have h4le : ({g₁, g₂, g₃, g₄} : Finset (ZMod 3 × ZMod 3 × ZMod 3)).card ≤ 4 := by
          simp [hg1, hg2, hg3]
        have hc1_le : (({g₁, g₂, g₃, g₄} : Finset _).filter (fun f ↦ affEval3 f p = c₁)).card ≤ 4 :=
          (card_filter_le _ _).trans h4le
        have hc2_le : (({g₁, g₂, g₃, g₄} : Finset _).filter (fun f ↦ affEval3 f p = c₂)).card ≤ 4 :=
          (card_filter_le _ _).trans h4le
        have ha2 : (({g₁, g₂, g₃, g₄} : Finset _).filter (fun f ↦ affEval3 f p = c₁)).card = 2 := by
          interval_cases a : (({g₁, g₂, g₃, g₄} : Finset _).filter
            (fun f ↦ affEval3 f p = c₁)).card <;>
            interval_cases b : (({g₁, g₂, g₃, g₄} : Finset _).filter
              (fun f ↦ affEval3 f p = c₂)).card <;> omega
        have hmem_v : ∀ f ∈ ({g₁, g₂, g₃, g₄} : Finset _),
            affEval3 f p = c₁ ∨ affEval3 f p = c₂ := fun f hf ↦ by
          have h1 : affEval3 f p ∈ ({g₁, g₂, g₃, g₄} : Finset _).image (fun f ↦ affEval3 f p) :=
            mem_image.mpr ⟨f, hf, rfl⟩
          simp only [himg, mem_insert, mem_singleton] at h1; exact h1
        have hcnt1 : (if affEval3 g₁ p = c₁ then (1 : ℕ) else 0) +
            (if affEval3 g₂ p = c₁ then 1 else 0) + (if affEval3 g₃ p = c₁ then 1 else 0) +
            (if affEval3 g₄ p = c₁ then 1 else 0) = 2 := by
          simpa only [card_filter, sum_insert hg1, sum_insert hg2, sum_insert hg3,
            sum_singleton, add_assoc] using ha2
        have h4m : g₄ ∈ ({g₁, g₂, g₃, g₄} : Finset _) :=
          mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self g₄)))
        have hsplit := zmod3_four_vals_two_two hc12
          (hmem_v g₁ (mem_insert_self _ _))
          (hmem_v g₂ (mem_insert_of_mem (mem_insert_self _ _)))
          (hmem_v g₃ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
          (hmem_v g₄ h4m) hcnt1
        simp only [M₁, M₂, M₃, mem_union, mem_filter, mem_univ, true_and]
        rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl ⟨h1, h2⟩)
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr ⟨h1, h2⟩
      have hsum_m : 5 ≤ M₁.card + M₂.card + M₃.card := hP22_5.trans
        ((card_le_card hP22_sub).trans
          ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)))
      rcases Nat.lt_or_ge M₁.card 2 with h1m | h1m
      · rcases Nat.lt_or_ge M₂.card 2 with h2m | h2m
        · have h3m : 2 ≤ M₃.card := by omega
          have hF3 : ({g₁, g₄, g₂, g₃} : Finset (ZMod 3 × ZMod 3 × ZMod 3)) =
              {g₁, g₂, g₃, g₄} := by ext x; simp [or_comm, or_left_comm]
          have hP2' := not_P2_ge_7_of_match hg14 hg12 hg13 hg23 h3m
          rw [hF3] at hP2'; change P2.card ≤ 6 at hP2'; omega
        · have hF2 : ({g₁, g₃, g₂, g₄} : Finset (ZMod 3 × ZMod 3 × ZMod 3)) =
              {g₁, g₂, g₃, g₄} := by ext x; simp [or_left_comm]
          have hP2' := not_P2_ge_7_of_match hg13 hg12 hg14 hg24 h2m
          rw [hF2] at hP2'; change P2.card ≤ 6 at hP2'; omega
      · have hP2' := not_P2_ge_7_of_match hg12 hg13 hg14 hg34 h1m
        change P2.card ≤ 6 at hP2'; omega
    · have hP1_1 : P1.card = 1 := by omega
      obtain ⟨p₀, hp₀⟩ := card_eq_one.mp hP1_1
      have hp0_mem : p₀ ∈ P1 := hp₀ ▸ mem_singleton_self p₀
      obtain ⟨f₀, hf₀⟩ := hFne
      have hconst0 : ∀ f ∈ F, affEval3 f p₀ = affEval3 f₀ p₀ := fun f hf ↦ by
        obtain ⟨c, hc⟩ := card_eq_one.mp (mem_filter.mp hp0_mem).2
        exact (mem_singleton.mp (hc ▸ mem_image.mpr ⟨f, hf, rfl⟩)).trans
          (mem_singleton.mp (hc ▸ mem_image.mpr ⟨f₀, hf₀, rfl⟩)).symm
      let V : Finset (Fin 2 → ZMod 3) := F.image fun f ↦ ![f.1, f.2.1]
      have hinjV : Set.InjOn (fun f : ZMod 3 × ZMod 3 × ZMod 3 ↦ ![f.1, f.2.1]) F := by
        intro f hf g hg heq
        have hf0 := congrFun heq 0; have hf1 := congrFun heq 1
        have hfc := (hconst0 f hf).trans (hconst0 g hg).symm
        simp only [affEval3, Matrix.cons_val_zero, Matrix.cons_val_one] at hf0 hf1 hfc
        exact Prod.ext hf0 (Prod.ext hf1 (add_left_cancel (by rwa [hf0, hf1] at hfc)))
      have hV_card : V.card = 4 := (card_image_of_injOn hinjV).trans hF
      have hP2_sub : P2.image (· - p₀) ⊆
          (univ.erase (0 : Fin 2 → ZMod 3)).filter fun q ↦ (V.image (· ⬝ᵥ q)).card ≤ 2 := by
        intro q hq; rcases mem_image.mp hq with ⟨p, hp, rfl⟩
        have hne : p ≠ p₀ := fun h ↦ by
          have hp2 := (mem_filter.mp hp).2; have hp1 := (mem_filter.mp hp0_mem).2
          rw [h] at hp2; omega
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨sub_ne_zero.mpr hne, mem_univ _⟩, ?_⟩
        have himg_eq : (V.image (· ⬝ᵥ (p - p₀))) =
            (F.image (fun f ↦ affEval3 f p)).image (· - affEval3 f₀ p₀) := by
          ext y; simp only [V, mem_image]
          constructor
          · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
            refine ⟨affEval3 f p, ⟨f, hf, rfl⟩, ?_⟩
            rw [← hconst0 f hf]; simp only [affEval3, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one]; ring
          · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
            refine ⟨![f.1, f.2.1], ⟨f, hf, rfl⟩, ?_⟩
            rw [← hconst0 f hf]; simp only [affEval3, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        rw [himg_eq, card_image_of_injective _ sub_left_injective]
        exact (mem_filter.mp hp).2.le
      have hP2_le4 : P2.card ≤ 4 := by
        rw [← card_image_of_injective P2 sub_left_injective]
        exact (card_le_card hP2_sub).trans (card_dotProduct_le_two_of_card_four hV_card)
      omega
  change 21 ≤ ∑ p : Fin 2 → ZMod 3, s p
  omega

/-- For every `4`-element subset `T ⊆ Fin 3 → ZMod 3`, the sumset `Finset.paraboloidCap3 + T`
has cardinality at least `21`. -/
theorem card_paraboloidCap3_add_ge_of_four {T : Finset (Fin 3 → ZMod 3)} (hT : T.card = 4) :
    21 ≤ (paraboloidCap3 + T).card := by
  rw [card_paraboloidCap3_add_eq]
  exact sum_affEval3_card_ge_21 ((card_image_of_injective T toAff3_injective).trans hT)

private lemma zmod3_line_sq_hits_one_two :
    ∀ a b c r : ZMod 3, (a ≠ 0 ∨ b ≠ 0) → c ≠ 0 → r ≠ 0 →
      ∃ d₀ d₁ : ZMod 3, a * d₀ + b * d₁ = c ∧ 2 * (d₀ ^ 2 + d₁ ^ 2) = r := by
  decide

private lemma zmod3_three_card_bd (x₁ x₂ x₃ : ZMod 3) :
    3 ≤ ({x₁, x₂, x₃} : Finset (ZMod 3)).card +
        (if x₁ = x₂ then 1 else 0) + (if x₁ = x₃ then 1 else 0) +
        (if x₂ = x₃ then 1 else 0) := by
  have h1 : ({x₁, x₂, x₃} : Finset (ZMod 3)).card =
      if x₁ = x₂ ∧ x₁ = x₃ then 1 else if x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ then 2 else 3 := by
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;> decide
  rw [h1]; revert x₁ x₂ x₃; decide

private lemma paraboloidCap3_add_three_not_cap {H₁ T : Finset (Fin 3 → ZMod 3)}
    (hH1cap : H₁.IsCapSet) (hH1card : H₁.card = 9) (hTcard : T.card = 3)
    (hdisj : Disjoint (H₁.image (-·)) (paraboloidCap3 + T)) : False := by
  classical
  let F := T.image toAff3
  have hFcard : F.card = 3 := (card_image_of_injective T toAff3_injective).trans hTcard
  let s : (Fin 2 → ZMod 3) → ℕ := fun p ↦ (F.image fun f ↦ affEval3 f p).card
  have hsum_le : ∑ p : Fin 2 → ZMod 3, s p ≤ 18 := by
    have hle := card_le_univ (H₁.image (-·) ∪ (paraboloidCap3 + T))
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ neg_injective, hH1card,
      card_paraboloidCap3_add_eq, Fintype.card_pi] at hle
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    change 9 + ∑ p : Fin 2 → ZMod 3, s p ≤ 27 at hle
    omega
  obtain ⟨f₁, f₂, f₃, hf12, hf13, hf23, hFeq⟩ :
      ∃ f₁ f₂ f₃, f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ ∧ F = {f₁, f₂, f₃} := by
    obtain ⟨f₁, S₁, hf1, h1, hS1⟩ := card_eq_succ.mp hFcard
    obtain ⟨f₂, f₃, hf23, rfl⟩ := card_eq_two.mp hS1
    exact ⟨f₁, f₂, f₃, fun h ↦ hf1 (h ▸ mem_insert_self _ _),
      fun h ↦ hf1 (h ▸ mem_insert_of_mem (mem_singleton_self _)), hf23, h1.symm⟩
  let L₁₂ := univ.filter fun p : Fin 2 → ZMod 3 ↦ affEval3 f₁ p = affEval3 f₂ p
  let L₁₃ := univ.filter fun p : Fin 2 → ZMod 3 ↦ affEval3 f₁ p = affEval3 f₃ p
  let L₂₃ := univ.filter fun p : Fin 2 → ZMod 3 ↦ affEval3 f₂ p = affEval3 f₃ p
  have c12_le : L₁₂.card ≤ 3 := affEval3_eq_line_card_le hf12
  have c13_le : L₁₃.card ≤ 3 := affEval3_eq_line_card_le hf13
  have c23_le : L₂₃.card ≤ 3 := affEval3_eq_line_card_le hf23
  have hs_val : ∀ p : Fin 2 → ZMod 3,
      s p = ({affEval3 f₁ p, affEval3 f₂ p, affEval3 f₃ p} : Finset (ZMod 3)).card := fun p ↦ by
    have himg : F.image (affEval3 · p) = {affEval3 f₁ p, affEval3 f₂ p, affEval3 f₃ p} := by
      rw [hFeq]; ext z; simp
    simp [s, himg]
  have hpoint_bd : ∀ p : Fin 2 → ZMod 3,
      3 ≤ s p + (if p ∈ L₁₂ then 1 else 0) + (if p ∈ L₁₃ then 1 else 0) +
        (if p ∈ L₂₃ then 1 else 0) := fun p ↦ by
    rw [hs_val]
    simpa [L₁₂, L₁₃, L₂₃] using
      zmod3_three_card_bd (affEval3 f₁ p) (affEval3 f₂ p) (affEval3 f₃ p)
  have hs_ge2 : ∀ p : Fin 2 → ZMod 3, 2 ≤ s p := by
    by_contra hlt; push Not at hlt; rcases hlt with ⟨p₀, hp₀⟩
    have hs_ge1 : 1 ≤ s p₀ := by rw [hs_val]; exact card_pos.mpr ⟨_, mem_insert_self _ _⟩
    have hs1 : s p₀ = 1 := by omega
    obtain ⟨c₀, hc₀⟩ := card_eq_one.mp (hs_val p₀ ▸ hs1)
    have h12_0 : affEval3 f₁ p₀ = affEval3 f₂ p₀ :=
      (mem_singleton.mp (hc₀ ▸ mem_insert_self _ _)).trans
        (mem_singleton.mp (hc₀ ▸ mem_insert_of_mem (mem_insert_self _ _))).symm
    have h13_0 : affEval3 f₁ p₀ = affEval3 f₃ p₀ :=
      (mem_singleton.mp (hc₀ ▸ mem_insert_self _ _)).trans
        (mem_singleton.mp (hc₀ ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).symm
    have h23_0 : affEval3 f₂ p₀ = affEval3 f₃ p₀ := h12_0.symm.trans h13_0
    have hp0_val : 4 ≤ s p₀ + (if p₀ ∈ L₁₂ then 1 else 0) + (if p₀ ∈ L₁₃ then 1 else 0) +
        (if p₀ ∈ L₂₃ then 1 else 0) := by simp [L₁₂, L₁₃, L₂₃, h12_0, h23_0, hs1]
    have h_erase : 24 ≤ ∑ p ∈ univ.erase p₀,
        (s p + (if p ∈ L₁₂ then 1 else 0) + (if p ∈ L₁₃ then 1 else 0) +
          (if p ∈ L₂₃ then 1 else 0)) := by
      calc 24 = ∑ _p ∈ univ.erase p₀, 3 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ p₀), card_univ,
              Fintype.card_pi]; simp [ZMod.card]
        _ ≤ _ := sum_le_sum fun p _ ↦ hpoint_bd p
    have hsum_ge28 : 28 ≤ ∑ p : Fin 2 → ZMod 3,
        (s p + (if p ∈ L₁₂ then 1 else 0) + (if p ∈ L₁₃ then 1 else 0) +
          (if p ∈ L₂₃ then 1 else 0)) := by rw [← add_sum_erase univ _ (mem_univ p₀)]; omega
    have hsum_le27 : ∑ p : Fin 2 → ZMod 3,
        (s p + (if p ∈ L₁₂ then 1 else 0) + (if p ∈ L₁₃ then 1 else 0) +
          (if p ∈ L₂₃ then 1 else 0)) ≤ 27 := by
      simp only [sum_add_distrib, ← card_filter, filter_mem_eq_inter, univ_inter]; omega
    omega
  have hs_eq2 : ∀ p : Fin 2 → ZMod 3, s p = 2 := fun p ↦ by
    by_contra hne; have h3 : 3 ≤ s p := by have := hs_ge2 p; omega
    have hs_erase : 16 ≤ ∑ q ∈ univ.erase p, s q := by
      calc 16 = ∑ _q ∈ univ.erase p, 2 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ p), card_univ,
              Fintype.card_pi]; simp [ZMod.card]
        _ ≤ ∑ q ∈ univ.erase p, s q := sum_le_sum fun q _ ↦ hs_ge2 q
    rw [← add_sum_erase univ s (mem_univ p)] at hsum_le; omega
  have hs_not1 : ∀ {a b c : ZMod 3 × ZMod 3 × ZMod 3}, ({a, b, c} : Finset _) = {f₁, f₂, f₃} →
      Disjoint (univ.filter fun p : Fin 2 → ZMod 3 ↦ affEval3 a p = affEval3 b p)
        (univ.filter fun p : Fin 2 → ZMod 3 ↦ affEval3 a p = affEval3 c p) := by
    intro a b c hset; rw [disjoint_left]; intro p hp1 hp2
    have h1 := (mem_filter.mp hp1).2; have h2 := (mem_filter.mp hp2).2
    have hs1 : s p = 1 := by
      have himg : ({f₁, f₂, f₃} : Finset _).image (fun f ↦ affEval3 f p) = {affEval3 a p} := by
        rw [← hset]; ext y; simp only [mem_image, mem_insert, mem_singleton]
        constructor
        · rintro ⟨f, rfl | rfl | rfl, rfl⟩
          · rfl
          · exact h1.symm
          · exact h2.symm
        · rintro rfl; exact ⟨a, Or.inl rfl, rfl⟩
      dsimp only [s]; rw [hFeq, himg, card_singleton]
    exact absurd (hs1.symm.trans (hs_eq2 p)) (by decide)
  have h12_13_disj : Disjoint L₁₂ L₁₃ := hs_not1 rfl
  have h12_23_disj : Disjoint L₁₂ L₂₃ := by
    have heq : ({f₂, f₁, f₃} : Finset _) = {f₁, f₂, f₃} := Finset.insert_comm f₂ f₁ {f₃}
    simpa only [L₁₂, L₂₃, eq_comm] using hs_not1 heq
  have h13_23_disj : Disjoint L₁₃ L₂₃ := by
    have heq : ({f₃, f₁, f₂} : Finset _) = {f₁, f₂, f₃} := by
      rw [Finset.insert_comm f₃ f₁, Finset.pair_comm f₃ f₂]
    simpa only [L₁₃, L₂₃, eq_comm] using hs_not1 heq
  have hcov : L₁₂ ∪ L₁₃ ∪ L₂₃ = univ := by
    ext p; simp only [mem_union, mem_univ, iff_true]
    by_contra hall; rw [not_or, not_or] at hall
    simp only [L₁₂, L₁₃, L₂₃, mem_filter, mem_univ, true_and] at hall
    have h3 : ({affEval3 f₁ p, affEval3 f₂ p, affEval3 f₃ p} : Finset (ZMod 3)).card = 3 := by
      rw [card_insert_of_notMem, card_pair hall.2]
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hall.1.1, hall.1.2⟩
    exact absurd ((hs_val p).trans h3 |>.symm.trans (hs_eq2 p)) (by decide)
  have hc9 : L₁₂.card + L₁₃.card + L₂₃.card = 9 := by
    have hdisj123 : Disjoint (L₁₂ ∪ L₁₃) L₂₃ := disjoint_union_left.mpr ⟨h12_23_disj, h13_23_disj⟩
    have hc := congrArg card hcov
    rw [card_union_of_disjoint hdisj123, card_union_of_disjoint h12_13_disj, card_univ,
      Fintype.card_pi] at hc
    simpa [ZMod.card] using hc
  obtain ⟨p₁₂, hp₁₂⟩ := card_pos.mp (by omega : 0 < L₁₂.card)
  obtain ⟨p₁₃, hp₁₃⟩ := card_pos.mp (by omega : 0 < L₁₃.card)
  obtain ⟨p₂₃, hp₂₃⟩ := card_pos.mp (by omega : 0 < L₂₃.card)
  let d₂ := f₂ - f₁; let d₃ := f₃ - f₁
  have hdet0 : d₂.1 * d₃.2.1 - d₂.2.1 * d₃.1 = 0 := by
    by_contra hdet
    let detInv := (d₂.1 * d₃.2.1 - d₂.2.1 * d₃.1)⁻¹
    let pstar : Fin 2 → ZMod 3 :=
      ![detInv * (d₂.2.1 * d₃.2.2 - d₃.2.1 * d₂.2.2),
        detInv * (d₃.1 * d₂.2.2 - d₂.1 * d₃.2.2)]
    have hinv : detInv * (d₂.1 * d₃.2.1 - d₂.2.1 * d₃.1) = 1 := inv_mul_cancel₀ hdet
    have hp12 : pstar ∈ L₁₂ := mem_filter.mpr ⟨mem_univ _, by
      have hd2 : d₂.1 * pstar 0 + d₂.2.1 * pstar 1 + d₂.2.2 = 0 := by
        dsimp only [pstar]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -d₂.2.2 * hinv
      simp only [affEval3, d₂, Prod.fst_sub, Prod.snd_sub] at hd2 ⊢; linear_combination -hd2⟩
    have hp13 : pstar ∈ L₁₃ := mem_filter.mpr ⟨mem_univ _, by
      have hd3 : d₃.1 * pstar 0 + d₃.2.1 * pstar 1 + d₃.2.2 = 0 := by
        dsimp only [pstar]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -d₃.2.2 * hinv
      simp only [affEval3, d₃, Prod.fst_sub, Prod.snd_sub] at hd3 ⊢; linear_combination -hd3⟩
    exact disjoint_left.mp h12_13_disj hp12 hp13
  have hdiff_nz : ∀ {g₁ g₂ : ZMod 3 × ZMod 3 × ZMod 3} {p : Fin 2 → ZMod 3},
      g₁ ≠ g₂ → affEval3 g₁ p = affEval3 g₂ p → (g₂ - g₁).1 ≠ 0 ∨ (g₂ - g₁).2.1 ≠ 0 := by
    intro g₁ g₂ p hne heq; by_contra h0; push Not at h0; apply hne
    have h1 : g₁.1 = g₂.1 := (sub_eq_zero.mp h0.1).symm
    have h2 : g₁.2.1 = g₂.2.1 := (sub_eq_zero.mp h0.2).symm
    simp only [affEval3, h1, h2] at heq; exact Prod.ext h1 (Prod.ext h2 (add_left_cancel heq))
  have hd2_nz : d₂.1 ≠ 0 ∨ d₂.2.1 ≠ 0 := hdiff_nz hf12 (mem_filter.mp hp₁₂).2
  have hd3_nz : d₃.1 ≠ 0 ∨ d₃.2.1 ≠ 0 := hdiff_nz hf13 (mem_filter.mp hp₁₃).2
  obtain ⟨α, hα, hrel1, hrel2⟩ :=
    zmod3_collinear_pairs d₂.1 d₂.2.1 d₃.1 d₃.2.1 hd2_nz hd3_nz hdet0
  have hα_cases : α = 1 ∨ α = 2 := by clear hrel1 hrel2; revert α hα; decide
  rcases hα_cases with rfl | rfl
  · exfalso
    have heq23 := (mem_filter.mp hp₂₃).2
    have hc_eq : d₂.2.2 = d₃.2.2 := by
      simp only [affEval3, d₂, d₃, Prod.fst_sub, Prod.snd_sub, one_mul] at hrel1 hrel2 heq23 ⊢
      linear_combination heq23 + p₂₃ 0 * hrel1 + p₂₃ 1 * hrel2
    apply disjoint_left.mp h12_13_disj hp₁₂
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h12 := (mem_filter.mp hp₁₂).2
    simp only [affEval3, d₂, d₃, Prod.fst_sub, Prod.snd_sub, one_mul] at hrel1 hrel2 hc_eq h12 ⊢
    linear_combination h12 + hc_eq - p₁₂ 0 * hrel1 - p₁₂ 1 * hrel2
  · let c : ZMod 3 := d₃.2.2 - 2 * d₂.2.2
    have h2m : (2 : ZMod 3) = -1 := rfl
    have h3z : (3 : ZMod 3) = 0 := rfl
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      apply disjoint_left.mp h12_13_disj hp₁₂; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have h12 := (mem_filter.mp hp₁₂).2
      simp only [affEval3, d₂, d₃, c, Prod.fst_sub, Prod.snd_sub, h2m] at hrel1 hrel2 hc0 h12 ⊢
      linear_combination -h12 - p₁₂ 0 * hrel1 - p₁₂ 1 * hrel2 - hc0
    obtain ⟨d₀, d₁, hdl, hdq⟩ := zmod3_line_sq_hits_one_two d₂.1 d₂.2.1 (-c) c hd2_nz
      (neg_ne_zero.mpr hc_ne) hc_ne
    let q₁ : Fin 2 → ZMod 3 := p₁₃; let q₀ : Fin 2 → ZMod 3 := q₁ + ![d₀, d₁]
    let q₂ : Fin 2 → ZMod 3 := -(q₀ + q₁)
    have hq1_val : affEval3 d₂ q₁ = c := by
      have h13 := (mem_filter.mp hp₁₃).2
      simp only [affEval3, d₂, d₃, c, q₁, Prod.fst_sub, Prod.snd_sub, h2m] at hrel1 hrel2 h13 ⊢
      linear_combination h13 + p₁₃ 0 * hrel1 + p₁₃ 1 * hrel2
    have hq0_mem : q₀ ∈ L₁₂ := mem_filter.mpr ⟨mem_univ _, by
      have hd2_q0 : affEval3 d₂ q₀ = 0 := by
        simp only [affEval3] at hq1_val
        simp only [affEval3, q₀, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination hq1_val + hdl
      simp only [affEval3, d₂, Prod.fst_sub, Prod.snd_sub] at hd2_q0 ⊢; linear_combination -hd2_q0⟩
    have hq0_12 : affEval3 f₁ q₀ = affEval3 f₂ q₀ := (mem_filter.mp hq0_mem).2
    have hq0_d2 : affEval3 d₂ q₀ = 0 := by
      simp only [affEval3, d₂, Prod.fst_sub, Prod.snd_sub] at hq0_12 ⊢; linear_combination -hq0_12
    have hq2_d2 : affEval3 d₂ q₂ = 2 * c := by
      simp only [affEval3, q₂, Pi.neg_apply, Pi.add_apply] at hq0_d2 hq1_val ⊢
      linear_combination -hq0_d2 - hq1_val + (3 * d₂.2.2 - d₃.2.2) * h3z
    have hq2_mem : q₂ ∈ L₂₃ := mem_filter.mpr ⟨mem_univ _, by
      have hq2_d3 : affEval3 d₃ q₂ = 2 * c := by
        simp only [affEval3, d₂, d₃, c, Prod.fst_sub, Prod.snd_sub] at hrel1 hrel2 hq2_d2 ⊢
        linear_combination 2 * hq2_d2 + q₂ 0 * hrel1 + q₂ 1 * hrel2 +
          ((f₃.2.2 - f₁.2.2) - 2 * (f₂.2.2 - f₁.2.2)) * h3z
      simp only [affEval3, d₂, d₃, Prod.fst_sub, Prod.snd_sub] at hq2_d2 hq2_d3 ⊢
      linear_combination hq2_d2 - hq2_d3⟩
    have hmiss : ∀ (p : Fin 2 → ZMod 3) (z : ZMod 3),
        z ≠ affEval3 f₁ p → z ≠ affEval3 f₂ p → z ≠ affEval3 f₃ p →
        ![-p 0, -p 1, -(z + (p 0) ^ 2 + (p 1) ^ 2)] ∈ H₁ := fun p z hz1 hz2 hz3 ↦ by
      have hnot : ![p 0, p 1, z + (p 0) ^ 2 + (p 1) ^ 2] ∉ paraboloidCap3 + T := by
        rw [mem_paraboloidCap3_add_iff]; rintro ⟨t, ht, heq⟩
        have hmem_F : toAff3 t ∈ F := mem_image.mpr ⟨t, ht, rfl⟩
        have heq' : z = affEval3 (toAff3 t) p := by
          have hp_eq : ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
          change z + (p 0) ^ 2 + (p 1) ^ 2 - (p 0) ^ 2 - (p 1) ^ 2 =
            affEval3 (toAff3 t) ![p 0, p 1] at heq
          rw [hp_eq] at heq; linear_combination heq
        rw [hFeq] at hmem_F; simp only [mem_insert, mem_singleton] at hmem_F
        rcases hmem_F with h | h | h <;> rw [h] at heq'
        · exact hz1 heq'
        · exact hz2 heq'
        · exact hz3 heq'
      have hcard_u : (H₁.image (-·) ∪ (paraboloidCap3 + T)).card = 27 := by
        rw [card_union_of_disjoint hdisj, card_image_of_injective _ neg_injective, hH1card,
          card_paraboloidCap3_add_eq]
        have hsum18 : ∑ q : Fin 2 → ZMod 3, s q = 18 := by
          calc ∑ q : Fin 2 → ZMod 3, s q = ∑ _q : Fin 2 → ZMod 3, 2 :=
                sum_congr rfl fun q _ ↦ hs_eq2 q
            _ = 18 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_pi]; simp [ZMod.card]
        change 9 + ∑ q : Fin 2 → ZMod 3, s q = 27; omega
      have huniv := eq_univ_of_card (H₁.image (-·) ∪ (paraboloidCap3 + T))
        (by rw [hcard_u, Fintype.card_pi]; simp [ZMod.card])
      rcases mem_union.mp (huniv ▸ mem_univ ![p 0, p 1, z + (p 0) ^ 2 + (p 1) ^ 2]) with hH | hP
      · rcases mem_image.mp hH with ⟨u, hu, hu_eq⟩
        have hneg : u = ![-p 0, -p 1, -(z + (p 0) ^ 2 + (p 1) ^ 2)] := by
          rw [← neg_neg u, hu_eq]; ext i; fin_cases i <;> rfl
        exact hneg ▸ hu
      · exact absurd hP hnot
    let w₀ := -(affEval3 f₁ q₀ + affEval3 f₃ q₀)
    let w₁ := -(affEval3 f₁ q₁ + affEval3 f₂ q₁)
    let w₂ := -(affEval3 f₁ q₂ + affEval3 f₂ q₂)
    have hneq_sum : ∀ a b : ZMod 3, a ≠ b → -(a + b) ≠ a ∧ -(a + b) ≠ b := fun a b hab ↦ by
      revert a b hab; decide
    have hq0_13 : affEval3 f₁ q₀ ≠ affEval3 f₃ q₀ := fun h ↦
      disjoint_left.mp h12_13_disj hq0_mem (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hq1_13 : affEval3 f₁ q₁ = affEval3 f₃ q₁ := (mem_filter.mp hp₁₃).2
    have hq1_12 : affEval3 f₁ q₁ ≠ affEval3 f₂ q₁ := fun h ↦
      disjoint_left.mp h12_13_disj (mem_filter.mpr ⟨mem_univ _, h⟩) hp₁₃
    have hq2_23 : affEval3 f₂ q₂ = affEval3 f₃ q₂ := (mem_filter.mp hq2_mem).2
    have hq2_12 : affEval3 f₁ q₂ ≠ affEval3 f₂ q₂ := fun h ↦
      disjoint_left.mp h12_23_disj (mem_filter.mpr ⟨mem_univ _, h⟩) hq2_mem
    have hu₀ : ![-q₀ 0, -q₀ 1, -(w₀ + (q₀ 0) ^ 2 + (q₀ 1) ^ 2)] ∈ H₁ := hmiss q₀ w₀
      (hneq_sum _ _ hq0_13).1 (hq0_12 ▸ (hneq_sum _ _ hq0_13).1) (hneq_sum _ _ hq0_13).2
    have hu₁ : ![-q₁ 0, -q₁ 1, -(w₁ + (q₁ 0) ^ 2 + (q₁ 1) ^ 2)] ∈ H₁ := hmiss q₁ w₁
      (hneq_sum _ _ hq1_12).1 (hneq_sum _ _ hq1_12).2 (hq1_13 ▸ (hneq_sum _ _ hq1_12).1)
    have hu₂ : ![-q₂ 0, -q₂ 1, -(w₂ + (q₂ 0) ^ 2 + (q₂ 1) ^ 2)] ∈ H₁ := hmiss q₂ w₂
      (hneq_sum _ _ hq2_12).1 (hneq_sum _ _ hq2_12).2 (hq2_23 ▸ (hneq_sum _ _ hq2_12).2)
    have hsum_u : ![-q₀ 0, -q₀ 1, -(w₀ + (q₀ 0) ^ 2 + (q₀ 1) ^ 2)] +
        ![-q₁ 0, -q₁ 1, -(w₁ + (q₁ 0) ^ 2 + (q₁ 1) ^ 2)] +
        ![-q₂ 0, -q₂ 1, -(w₂ + (q₂ 0) ^ 2 + (q₂ 1) ^ 2)] = 0 := by
      have hq0_d3 : affEval3 d₃ q₀ = c := by
        simp only [affEval3, d₂, d₃, c, Prod.fst_sub, Prod.snd_sub] at hrel1 hrel2 hq0_d2 ⊢
        linear_combination 2 * hq0_d2 + q₀ 0 * hrel1 + q₀ 1 * hrel2
      have hf1_sum : affEval3 f₁ q₀ + affEval3 f₁ q₁ + affEval3 f₁ q₂ = 0 := by
        simp only [affEval3, q₂, Pi.neg_apply, Pi.add_apply]; linear_combination f₁.2.2 * h3z
      have hw_sum : w₀ + w₁ + w₂ = -c := by
        simp only [w₀, w₁, w₂, affEval3, d₂, d₃, Prod.fst_sub,
          Prod.snd_sub] at hq0_d3 hq1_val hq2_d2 hf1_sum ⊢
        linear_combination -2 * hf1_sum - hq0_d3 - hq1_val - hq2_d2 - c * h3z
      have hq_sq_sum : (q₀ 0) ^ 2 + (q₀ 1) ^ 2 + ((q₁ 0) ^ 2 + (q₁ 1) ^ 2) +
          ((q₂ 0) ^ 2 + (q₂ 1) ^ 2) = c := by
        have hd0 : q₀ 0 - q₁ 0 = d₀ := by dsimp [q₀]; simp
        have hd1 : q₀ 1 - q₁ 1 = d₁ := by dsimp [q₀]; simp
        have hq2_0 : q₂ 0 = -(q₀ 0 + q₁ 0) := rfl; have hq2_1 : q₂ 1 = -(q₀ 1 + q₁ 1) := rfl
        rw [hq2_0, hq2_1, ← hdq, ← hd0, ← hd1]
        linear_combination (2 * q₀ 0 * q₁ 0 + 2 * q₀ 1 * q₁ 1) * h3z
      ext i; fin_cases i
      · change -q₀ 0 + -q₁ 0 + -(-(q₀ 0 + q₁ 0)) = 0; ring
      · change -q₀ 1 + -q₁ 1 + -(-(q₀ 1 + q₁ 1)) = 0; ring
      · change -(w₀ + (q₀ 0) ^ 2 + (q₀ 1) ^ 2) + -(w₁ + (q₁ 0) ^ 2 + (q₁ 1) ^ 2) +
          -(w₂ + (q₂ 0) ^ 2 + (q₂ 1) ^ 2) = 0
        linear_combination -hw_sum - hq_sq_sum
    have h01 := (hH1cap _ hu₀ _ hu₁ _ hu₂ hsum_u).1
    have hq01 : q₀ = q₁ := funext fun i ↦ by
      fin_cases i
      · exact neg_inj.mp (by simpa using congrFun h01 0)
      · exact neg_inj.mp (by simpa using congrFun h01 1)
    exact disjoint_left.mp h12_13_disj hq0_mem (hq01 ▸ hp₁₃)

private lemma card_capSlice_affine_last4 (A : Finset (Fin 4 → ZMod 3))
    (M : Matrix.GeneralLinearGroup (Fin 4) (ZMod 3)) (b : Fin 4 → ZMod 3)
    (α : Fin 4 → ZMod 3) (c k : ZMod 3)
    (hmap : ∀ x : Fin 4 → ZMod 3, (M.1.mulVec x + b) 3 = k ↔ α ⬝ᵥ x = c) :
    ((A.image fun x ↦ M.1.mulVec x + b).capSlice ![0, 0, 0, 1] k).card =
      (A.capSlice α c).card := by
  refine card_bij (fun y _ ↦ M⁻¹.1.mulVec (y - b)) (fun y hy ↦ ?_)
    (fun u _ v _ heq ↦ by
      have h1 := congrArg M.1.mulVec heq
      simp only [Matrix.mulVec_mulVec, M.mul_inv, Matrix.one_mulVec] at h1
      exact sub_left_inj.mp h1)
    (fun x hx ↦ ?_)
  · rcases mem_capSlice.mp hy with ⟨hyB, hydot⟩; rcases mem_image.mp hyB with ⟨x, hxA, rfl⟩
    simp only [add_sub_cancel_right, Matrix.mulVec_mulVec, M.inv_mul, Matrix.one_mulVec]
    refine mem_capSlice.mpr ⟨hxA, (hmap x).mp ?_⟩
    simpa [dotProduct, Fin.sum_univ_four] using hydot
  · rcases mem_capSlice.mp hx with ⟨hxA, hxdot⟩
    refine ⟨M.1.mulVec x + b, mem_capSlice.mpr ⟨mem_image.mpr ⟨x, hxA, rfl⟩, ?_⟩,
      by simp [Matrix.mulVec_mulVec, Matrix.one_mulVec]⟩
    have hdot : (M.1.mulVec x + b) 3 = k := (hmap x).mpr hxdot
    simpa [dotProduct, Fin.sum_univ_four] using hdot

private lemma affine_normalize_slices4 {H : Finset (Fin 4 → ZMod 3)} (hH : H.IsCapSet)
    {α : Fin 4 → ZMod 3} (hα : α ≠ 0) {c₀ c₁ c₂ : ZMod 3}
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂) (h9 : (H.capSlice α c₀).card = 9) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 4) (ZMod 3), ∃ b : Fin 4 → ZMod 3,
      (H.image (fun x ↦ M.1.mulVec x + b)).capSlice ![0, 0, 0, 1] 0 =
        paraboloidCap3.image (Fin.snoc · 0) ∧
      ((H.image (fun x ↦ M.1.mulVec x + b)).capSlice ![0, 0, 0, 1] 1).card =
        (H.capSlice α c₁).card ∧
      ((H.image (fun x ↦ M.1.mulVec x + b)).capSlice ![0, 0, 0, 1] 2).card =
        (H.capSlice α c₂).card := by
  classical
  obtain ⟨M₀, hM₀⟩ := exists_gl_last_eq_dotProduct4 α hα
  let a : ZMod 3 := (c₁ - c₀)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hc01.symm)
  let M₁ : Matrix.GeneralLinearGroup (Fin 4) (ZMod 3) := blockLastGL4 1 0 a ha * M₀
  let b₁ : Fin 4 → ZMod 3 := ![0, 0, 0, -(a * c₀)]
  let B : Finset (Fin 4 → ZMod 3) := H.image fun x ↦ M₁.1.mulVec x + b₁
  have hBcap : B.IsCapSet := (isCapSet_image_affine_iff M₁ b₁ H).mpr hH
  have hlast : ∀ x : Fin 4 → ZMod 3, (M₁.1.mulVec x + b₁) 3 = a * (α ⬝ᵥ x - c₀) := fun x ↦ by
    have hsn : M₀.1.mulVec x = Fin.snoc (Fin.init (M₀.1.mulVec x)) (α ⬝ᵥ x) := by
      rw [← hM₀ x]; exact (Fin.snoc_init_self _).symm
    have h1 : (M₁.1.mulVec x) (Fin.last 3) = a * (α ⬝ᵥ x) := by
      simp only [M₁, Units.val_mul, ← Matrix.mulVec_mulVec]
      rw [hsn, blockLastGL4_mulVec_snoc, Fin.snoc_last]
    have h2 : (M₁.1.mulVec x + b₁) 3 = (M₁.1.mulVec x) (Fin.last 3) + b₁ 3 := rfl
    have hb3 : b₁ 3 = -(a * c₀) := rfl
    rw [h2, h1, hb3]; ring
  have hbij_slice : ∀ k c : ZMod 3, a * (c - c₀) = k →
      (B.capSlice ![0, 0, 0, 1] k).card = (H.capSlice α c).card := fun k c hkc ↦
    card_capSlice_affine_last4 H M₁ b₁ α c k fun x ↦ by
      rw [hlast x, ← hkc]; constructor <;> intro h
      · linear_combination mul_left_cancel₀ ha h
      · rw [h]
  have hk0 : a * (c₀ - c₀) = 0 := by simp
  have hk1 : a * (c₁ - c₀) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hc01.symm)
  have hk2 : a * (c₂ - c₀) = 2 := by
    have h012 : a * (c₂ - c₀) = 0 ∨ a * (c₂ - c₀) = 1 ∨ a * (c₂ - c₀) = 2 := by
      generalize a * (c₂ - c₀) = z; revert z; decide
    rcases h012 with h | h | h
    · exfalso; exact hc02 ((sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)).symm)
    · exfalso; exact hc12 ((sub_left_inj.mp (mul_left_cancel₀ ha (h.trans hk1.symm))).symm)
    · exact h
  let S₀ : Finset (Fin 3 → ZMod 3) := (B.capSlice ![0, 0, 0, 1] 0).image Fin.init
  have hS₀_inj : Set.InjOn (Fin.init : (Fin 4 → ZMod 3) → Fin 3 → ZMod 3)
      (B.capSlice ![0, 0, 0, 1] 0) := fun a ha b hb heq ↦ by
    have ha3 : a (Fin.last 3) = 0 := by
      simpa [dotProduct, Fin.sum_univ_four] using (mem_capSlice.mp ha).2
    have hb3 : b (Fin.last 3) = 0 := by
      simpa [dotProduct, Fin.sum_univ_four] using (mem_capSlice.mp hb).2
    rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, ha3, hb3, heq]
  have hB0_eq : B.capSlice ![0, 0, 0, 1] 0 = S₀.image (Fin.snoc · 0) := by
    ext y; simp only [S₀, mem_image, mem_capSlice]
    constructor
    · rintro ⟨hyB, hydot⟩
      have hy3 : y (Fin.last 3) = 0 := by simpa [dotProduct, Fin.sum_univ_four] using hydot
      exact ⟨Fin.init y, ⟨y, ⟨hyB, hydot⟩, rfl⟩, by rw [← hy3]; exact Fin.snoc_init_self y⟩
    · rintro ⟨_, ⟨y, ⟨hyB, hydot⟩, rfl⟩, rfl⟩
      have hy3 : y (Fin.last 3) = 0 := by simpa [dotProduct, Fin.sum_univ_four] using hydot
      have heq : Fin.snoc (Fin.init y) (0 : ZMod 3) = y := by rw [← hy3]; exact Fin.snoc_init_self y
      rw [heq]; exact ⟨hyB, hydot⟩
  have hS₀_cap : S₀.IsCapSet := by
    intro u hu v hv w hw huv
    have hu' : Fin.snoc (α := fun _ ↦ ZMod 3) u 0 ∈ B :=
      (mem_capSlice.mp (hB0_eq ▸ mem_image.mpr ⟨u, hu, rfl⟩)).1
    have hv' : Fin.snoc (α := fun _ ↦ ZMod 3) v 0 ∈ B :=
      (mem_capSlice.mp (hB0_eq ▸ mem_image.mpr ⟨v, hv, rfl⟩)).1
    have hw' : Fin.snoc (α := fun _ ↦ ZMod 3) w 0 ∈ B :=
      (mem_capSlice.mp (hB0_eq ▸ mem_image.mpr ⟨w, hw, rfl⟩)).1
    have hsum : Fin.snoc (α := fun _ ↦ ZMod 3) u 0 + Fin.snoc (α := fun _ ↦ ZMod 3) v 0 +
        Fin.snoc (α := fun _ ↦ ZMod 3) w 0 = 0 := by
      ext i; cases i using Fin.lastCases with
      | last => change (0 : ZMod 3) + 0 + 0 = 0; simp
      | cast j => have hj := congrFun huv j; simpa [Fin.snoc_castSucc] using hj
    rcases hBcap _ hu' _ hv' _ hw' hsum with ⟨h1, h2⟩
    exact ⟨funext fun j : Fin 3 ↦ by simpa using congrFun h1 j.castSucc,
      funext fun j : Fin 3 ↦ by simpa using congrFun h2 j.castSucc⟩
  have hS₀_card : S₀.card = 9 := by rw [card_image_of_injOn hS₀_inj, hbij_slice 0 c₀ hk0, h9]
  obtain ⟨M₂, b₂, hS₀_norm⟩ := isCapSet_three_affine_equiv_paraboloidCap3 hS₀_cap hS₀_card
  let M₃ := blockLastGL4 M₂ 0 1 one_ne_zero; let b₃ : Fin 4 → ZMod 3 := Fin.snoc b₂ 0
  let C : Finset (Fin 4 → ZMod 3) := B.image fun y ↦ M₃.1.mulVec y + b₃
  have hsnoc_map : ∀ y : Fin 4 → ZMod 3, M₃.1.mulVec y + b₃ =
      Fin.snoc (M₂.1.mulVec (Fin.init y) + b₂) (y (Fin.last 3)) := fun y ↦ by
    conv_lhs => rw [← Fin.snoc_init_self y]
    rw [blockLastGL4_mulVec_snoc, smul_zero, add_zero, one_mul]
    ext i; cases i using Fin.lastCases with
    | last =>
      have hl : ∀ (u : Fin 3 → ZMod 3) (z : ZMod 3),
          Fin.snoc (α := fun _ ↦ ZMod 3) u z (Fin.last 3) = z := fun _ _ ↦ rfl
      change (Fin.snoc (α := fun _ ↦ ZMod 3) (M₂.1.mulVec (Fin.init y)) (y (Fin.last 3)))
          (Fin.last 3) + b₃ (Fin.last 3) =
        (Fin.snoc (α := fun _ ↦ ZMod 3) (M₂.1.mulVec (Fin.init y) + b₂) (y (Fin.last 3)))
          (Fin.last 3)
      rw [hl, hl]; have hb3_last : b₃ (Fin.last 3) = 0 := rfl; rw [hb3_last, add_zero]
    | cast j => simp [b₃]
  have hbij_C : ∀ k : ZMod 3,
      (C.capSlice ![0, 0, 0, 1] k).card = (B.capSlice ![0, 0, 0, 1] k).card := fun k ↦
    card_capSlice_affine_last4 B M₃ b₃ ![0, 0, 0, 1] k k fun y ↦ by
      have h3l : (M₃.1.mulVec y + b₃) 3 = y (Fin.last 3) := by
        change (M₃.1.mulVec y + b₃) (Fin.last 3) = _; rw [hsnoc_map y, Fin.snoc_last]
      rw [h3l]; simp [dotProduct, Fin.sum_univ_four]
  refine ⟨M₃ * M₁, M₃.1.mulVec b₁ + b₃, ?_, ?_, ?_⟩
  all_goals rw [← affine_image_comp4 M₁ M₃ b₁ b₃ H]
  · change C.capSlice ![0, 0, 0, 1] 0 = paraboloidCap3.image (Fin.snoc · 0)
    ext z; simp only [C, mem_capSlice, mem_image]
    constructor
    · rintro ⟨⟨y, hyB, rfl⟩, hzdot⟩
      have hz' : (M₃.1.mulVec y + b₃) (Fin.last 3) = 0 := by
        simpa [dotProduct, Fin.sum_univ_four] using hzdot
      rw [hsnoc_map y, Fin.snoc_last] at hz'
      have hy_slice : y ∈ B.capSlice ![0, 0, 0, 1] 0 :=
        mem_capSlice.mpr ⟨hyB, by simpa [dotProduct, Fin.sum_univ_four] using hz'⟩
      have hmemP : M₂.1.mulVec (Fin.init y) + b₂ ∈ paraboloidCap3 := by
        rw [← hS₀_norm]; exact mem_image.mpr ⟨Fin.init y, mem_image.mpr ⟨y, hy_slice, rfl⟩, rfl⟩
      exact ⟨M₂.1.mulVec (Fin.init y) + b₂, hmemP, by rw [hsnoc_map y, hz']⟩
    · rintro ⟨w, hwP, rfl⟩
      rw [← hS₀_norm] at hwP; rcases mem_image.mp hwP with ⟨a', ha', rfl⟩
      rcases mem_image.mp ha' with ⟨y, hy_slice, rfl⟩
      have hy3 : y (Fin.last 3) = 0 := by
        simpa [dotProduct, Fin.sum_univ_four] using (mem_capSlice.mp hy_slice).2
      refine ⟨⟨y, (mem_capSlice.mp hy_slice).1, by rw [hsnoc_map y, hy3]⟩, ?_⟩
      simp [dotProduct, Fin.sum_univ_four]; rfl
  · exact (hbij_C 1).trans (hbij_slice 1 c₁ hk1)
  · exact (hbij_C 2).trans (hbij_slice 2 c₂ hk2)

/-- `Finset.capSetMaxCard 4 = 20`. -/
@[simp]
theorem capSetMaxCard_four : capSetMaxCard 4 = 20 := by
  classical
  refine capSetMaxCard_eq_iff.mpr
    ⟨⟨coneCap4, isCapSet_coneCap4, card_coneCap4⟩, fun K hK ↦ ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨H, hHK, hHcard⟩ := exists_subset_card_eq (by omega : 21 ≤ K.card)
  have hH : H.IsCapSet := hK.subset hHK
  have hsum := sum_sq_card_capSlice H; rw [hHcard] at hsum; norm_num at hsum
  have havg : ∃ α ∈ (univ : Finset (Fin 4 → ZMod 3)).erase 0,
      155 < ∑ c : ZMod 3, (H.capSlice α c).card ^ 2 := by
    by_contra hall; push Not at hall
    have hle : ∑ α ∈ (univ : Finset (Fin 4 → ZMod 3)).erase 0,
        ∑ c : ZMod 3, (H.capSlice α c).card ^ 2 ≤ 155 * 80 := by
      refine (sum_le_sum hall).trans_eq ?_
      rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_pi]
      simp [ZMod.card]
    linarith
  rcases havg with ⟨α, hα_mem, hα_gt⟩
  have hα : α ≠ 0 := (mem_erase.mp hα_mem).1
  have hsum3 : ∀ f : ZMod 3 → ℕ, ∑ c : ZMod 3, f c = f 0 + f 1 + f 2 :=
    fun f ↦ Fin.sum_univ_three f
  have hcsum : (H.capSlice α 0).card + (H.capSlice α 1).card +
      (H.capSlice α 2).card = 21 := by
    have hs := sum_card_capSlice H α; rw [hHcard] at hs; rwa [hsum3] at hs
  rw [hsum3] at hα_gt
  have h0_le : (H.capSlice α 0).card ≤ 9 := (hH.card_capSlice_le hα 0).trans (by simp)
  have h1_le : (H.capSlice α 1).card ≤ 9 := (hH.card_capSlice_le hα 1).trans (by simp)
  have h2_le : (H.capSlice α 2).card ≤ 9 := (hH.card_capSlice_le hα 2).trans (by simp)
  have hperm : ∃ c₀ c₁ c₂ : ZMod 3, c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
      (H.capSlice α c₀).card = 9 ∧
      (((H.capSlice α c₁).card = 9 ∧ (H.capSlice α c₂).card = 3) ∨
       ((H.capSlice α c₁).card = 8 ∧ (H.capSlice α c₂).card = 4)) := by
    interval_cases n0 : (H.capSlice α 0).card <;> interval_cases n1 : (H.capSlice α 1).card <;>
      interval_cases n2 : (H.capSlice α 2).card
    all_goals first | omega |
      exact ⟨0, 1, 2, by decide, by decide, by decide, n0, Or.inl ⟨n1, n2⟩⟩ |
      exact ⟨0, 1, 2, by decide, by decide, by decide, n0, Or.inr ⟨n1, n2⟩⟩ |
      exact ⟨0, 2, 1, by decide, by decide, by decide, n0, Or.inr ⟨n2, n1⟩⟩ |
      exact ⟨1, 2, 0, by decide, by decide, by decide, n1, Or.inl ⟨n2, n0⟩⟩ |
      exact ⟨1, 2, 0, by decide, by decide, by decide, n1, Or.inr ⟨n2, n0⟩⟩ |
      exact ⟨1, 0, 2, by decide, by decide, by decide, n1, Or.inr ⟨n0, n2⟩⟩ |
      exact ⟨2, 0, 1, by decide, by decide, by decide, n2, Or.inl ⟨n0, n1⟩⟩ |
      exact ⟨2, 0, 1, by decide, by decide, by decide, n2, Or.inr ⟨n0, n1⟩⟩ |
      exact ⟨2, 1, 0, by decide, by decide, by decide, n2, Or.inr ⟨n1, n0⟩⟩
  rcases hperm with ⟨c₀, c₁, c₂, hc01, hc02, hc12, h9, hrest⟩
  obtain ⟨M, b, hC0, hC1, hC2⟩ := affine_normalize_slices4 hH hα hc01 hc02 hc12 h9
  let C := H.image fun x ↦ M.1.mulVec x + b
  have hCcap : C.IsCapSet := (isCapSet_image_affine_iff M b H).mpr hH
  let S₁ := (C.capSlice ![0, 0, 0, 1] 1).image Fin.init
  let S₂ := (C.capSlice ![0, 0, 0, 1] 2).image Fin.init
  have hS_inj : ∀ k : ZMod 3,
      Set.InjOn (Fin.init : (Fin 4 → ZMod 3) → Fin 3 → ZMod 3) (C.capSlice ![0, 0, 0, 1] k) :=
    fun k a ha d hd heq ↦ by
      have ha3 : a (Fin.last 3) = k := by
        simpa [dotProduct, Fin.sum_univ_four] using (mem_capSlice.mp ha).2
      have hd3 : d (Fin.last 3) = k := by
        simpa [dotProduct, Fin.sum_univ_four] using (mem_capSlice.mp hd).2
      rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self d, ha3, hd3, heq]
  have hS1_card : S₁.card = (H.capSlice α c₁).card := (card_image_of_injOn (hS_inj 1)).trans hC1
  have hS2_card : S₂.card = (H.capSlice α c₂).card := (card_image_of_injOn (hS_inj 2)).trans hC2
  have hS1_cap : S₁.IsCapSet := by
    intro u hu v hv w hw huv
    rcases mem_image.mp hu with ⟨u', hu', rfl⟩; rcases mem_image.mp hv with ⟨v', hv', rfl⟩
    rcases mem_image.mp hw with ⟨w', hw', rfl⟩
    have hl : ∀ a ∈ C.capSlice ![0, 0, 0, 1] 1, a (Fin.last 3) = 1 := fun a ha ↦ by
      simpa [dotProduct, Fin.sum_univ_four] using (mem_capSlice.mp ha).2
    have hsum' : u' + v' + w' = 0 := by
      ext i; cases i using Fin.lastCases with
      | last =>
        change u' (Fin.last 3) + v' (Fin.last 3) + w' (Fin.last 3) = 0
        rw [hl _ hu', hl _ hv', hl _ hw']; decide
      | cast j => exact congrFun huv j
    rcases hCcap _ (mem_capSlice.mp hu').1 _ (mem_capSlice.mp hv').1 _
      (mem_capSlice.mp hw').1 hsum' with ⟨h1, h2⟩
    exact ⟨funext fun j ↦ congrFun h1 j.castSucc, funext fun j ↦ congrFun h2 j.castSucc⟩
  have hdisj : Disjoint (S₁.image (-·)) (paraboloidCap3 + S₂) := by
    rw [disjoint_left]; intro z hz1 hz2
    rcases mem_image.mp hz1 with ⟨s₁, hs₁, rfl⟩
    rcases mem_add.mp hz2 with ⟨p, hp, s₂, hs₂, hps⟩
    rcases mem_image.mp hs₁ with ⟨u₁, hu₁, hu₁_eq⟩; rcases mem_image.mp hs₂ with ⟨u₂, hu₂, hu₂_eq⟩
    have hsnoc_mem : ∀ k (s : Fin 3 → ZMod 3) (u : Fin 4 → ZMod 3),
        u ∈ C.capSlice ![0, 0, 0, 1] k → Fin.init u = s →
        Fin.snoc (α := fun _ ↦ ZMod 3) s k ∈ C := fun k s u hu heq ↦ by
      have hu3 : u (Fin.last 3) = k := by
        simpa [dotProduct, Fin.sum_univ_four] using (mem_capSlice.mp hu).2
      have hu_eq : Fin.snoc (α := fun _ ↦ ZMod 3) s k = u := by
        rw [← heq, ← hu3]; exact Fin.snoc_init_self u
      exact hu_eq ▸ (mem_capSlice.mp hu).1
    have hsum' : Fin.snoc (α := fun _ ↦ ZMod 3) p (0 : ZMod 3) +
        Fin.snoc (α := fun _ ↦ ZMod 3) s₁ (1 : ZMod 3) +
        Fin.snoc (α := fun _ ↦ ZMod 3) s₂ (2 : ZMod 3) = 0 := by
      ext i; cases i using Fin.lastCases with
      | last => change (0 : ZMod 3) + 1 + 2 = 0; decide
      | cast j =>
        have hj' : p j + s₂ j = -s₁ j := congrFun hps j
        simp only [Pi.add_apply, Fin.snoc_castSucc, Pi.zero_apply]; linear_combination hj'
    have h01 := (hCcap _ (mem_capSlice.mp (hC0 ▸ mem_image.mpr ⟨p, hp, rfl⟩)).1
      _ (hsnoc_mem 1 s₁ u₁ hu₁ hu₁_eq) _ (hsnoc_mem 2 s₂ u₂ hu₂ hu₂_eq) hsum').1
    have h01' := congrFun h01 (Fin.last 3)
    rw [Fin.snoc_last, Fin.snoc_last] at h01'
    exact absurd h01' (by decide)
  rcases hrest with ⟨h8a, h8b⟩ | ⟨h8a, h8b⟩
  · exact paraboloidCap3_add_three_not_cap hS1_cap (hS1_card.trans h8a) (hS2_card.trans h8b) hdisj
  · have hle27 := card_le_univ (S₁.image (-·) ∪ (paraboloidCap3 + S₂))
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ neg_injective,
      hS1_card, h8a, Fintype.card_pi] at hle27
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle27
    have hge21 := card_paraboloidCap3_add_ge_of_four (hS2_card.trans h8b); omega

end DimFour

end Finset
