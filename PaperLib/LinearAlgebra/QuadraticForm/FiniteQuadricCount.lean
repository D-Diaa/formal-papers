module

public import PaperLib.LinearAlgebra.QuadraticForm.SymmetricStandardForm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Quadric Solution Counts and Quadratic Character Identities over Odd Finite Fields

Develops affine conic and hyperbolic quadratic-equation counts, row-space quadric solution counts
`Matrix.rowSpaceQuadricCount` (Hirschfeld Theorem 5.2.6) for parabolic, hyperbolic, and elliptic
symmetric matrices over finite fields of odd characteristic, together with the Legendre quadratic
character `Matrix.qChar` and Jacobsthal difference identity.

## Main declarations

* `Matrix.card_conic_sub_mul_sq_eq`: point count `q + 1` for `x^2 - a y^2 = c` (`c ≠ 0`,
  `¬ IsSquare a`).
* `Matrix.card_hypSum_add_eq`: solution count for `∑ k < t, x_{2k} x_{2k+1} + c = 0`.
* `Matrix.dotProduct_mulVec_eq_of_mulVec_eq`: well-definedness of `x B x^T` on `RowSpan(B)`.
* `Matrix.rowSpaceQuadricCount`: cardinality of `RowSpan(B)` solutions to `x B x^T + c = 0`.
* `Matrix.rowSpaceQuadricCount_congr`, `Matrix.rowSpaceQuadricCount_zero`,
  `Matrix.rowSpaceQuadricCount_of_isHyperbolic`, `Matrix.rowSpaceQuadricCount_of_isElliptic`,
  `Matrix.rowSpaceQuadricCount_of_isParabolic_zero`,
  `Matrix.rowSpaceQuadricCount_of_isParabolic_of_isSquare`,
  `Matrix.rowSpaceQuadricCount_of_isParabolic_of_not_isSquare`: congruence invariance and
  closed-form row-space quadric counts across all three types over odd finite fields.
* `Matrix.qChar`, `Matrix.qChar_of_isSquare`, `Matrix.qChar_of_not_isSquare`, `Matrix.qChar_mul`,
  `Matrix.sum_qChar`, `Matrix.sum_qChar_mul_qChar_add_ne_zero`: Legendre quadratic character and
  Jacobsthal difference identity.
-/

public section

namespace Matrix

section QuadraticEquations

/-- Over an odd finite field, for non-square `a` and nonzero `c`, the conic `x^2 - a y^2 = c`
has exactly `q + 1` solutions `(x, y) ∈ F × F`. -/
theorem card_conic_sub_mul_sq_eq {F : Type*} [Field F] [Fintype F] [Invertible (2 : F)]
    {a c : F} (ha : ¬ IsSquare a) (hc : c ≠ 0) :
    Nat.card {p : F × F // p.1 ^ 2 - a * p.2 ^ 2 = c} = Fintype.card F + 1 := by
  classical
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ ⟨0, by ring⟩)
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_mul_sq_add_mul_sq_eq_one (F := F)
    (inv_ne_zero hc) (mul_ne_zero (neg_ne_zero.mpr ha0) (inv_ne_zero hc))
  have hbase : x₀ ^ 2 - a * y₀ ^ 2 = c := by
    calc
      x₀ ^ 2 - a * y₀ ^ 2 = c * (c⁻¹ * x₀ ^ 2 + (-a * c⁻¹) * y₀ ^ 2) := by
        field_simp [hc]; ring
      _ = c * 1 := by rw [hxy₀]
      _ = c := mul_one c
  have hxy0_ne : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
    by_contra h
    rw [not_or, not_ne_iff, not_ne_iff] at h
    rcases h with ⟨hx, hy⟩
    rw [hx, hy] at hbase
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero] at hbase
    exact hc hbase.symm
  have hden : ∀ t : F, 1 - a * t ^ 2 ≠ 0 := by
    intro t ht
    apply ha
    have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
    refine ⟨t⁻¹, ?_⟩
    have h1 : a * t ^ 2 = 1 := by linear_combination -ht
    field_simp [ht0]
    linear_combination h1
  let u : F → F := fun t ↦ -2 * (x₀ - a * t * y₀) / (1 - a * t ^ 2)
  have hu_mul : ∀ t : F, (1 - a * t ^ 2) * u t = -2 * (x₀ - a * t * y₀) := fun t ↦ by
    dsimp [u]
    field_simp [hden t]
  have hu_eq : ∀ t : F, (x₀ + u t) ^ 2 - a * (y₀ + t * u t) ^ 2 = c := fun t ↦ by
    have hquad : (x₀ + u t) ^ 2 - a * (y₀ + t * u t) ^ 2 =
        (x₀ ^ 2 - a * y₀ ^ 2) + u t * ((1 - a * t ^ 2) * u t + 2 * (x₀ - a * t * y₀)) := by
      ring
    rw [hquad, hu_mul t, hbase]
    ring
  let φ : Option F → {p : F × F // p.1 ^ 2 - a * p.2 ^ 2 = c}
    | none => ⟨(x₀, -y₀), by linear_combination hbase⟩
    | some t => ⟨(x₀ + u t, y₀ + t * u t), hu_eq t⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro s₁ s₂ h12
      rcases s₁ with _ | t₁ <;> rcases s₂ with _ | t₂
      · rfl
      · exfalso
        have hfst : x₀ = x₀ + u t₂ := congrArg (fun p ↦ p.1.1) h12
        have hsnd : -y₀ = y₀ + t₂ * u t₂ := congrArg (fun p ↦ p.1.2) h12
        have hu0 : u t₂ = 0 := by linear_combination -hfst
        have hy0 : y₀ = 0 := by
          rw [hu0, mul_zero, add_zero] at hsnd
          have h2y : (2 : F) * y₀ = 0 := by linear_combination -hsnd
          exact (mul_eq_zero.mp h2y).resolve_left (Invertible.ne_zero 2)
        have hmul0 : -2 * (x₀ - a * t₂ * y₀) = 0 := by rw [← hu_mul t₂, hu0, mul_zero]
        rw [hy0, mul_zero, sub_zero] at hmul0
        have hx0 : x₀ = 0 := by
          have h2x : (2 : F) * x₀ = 0 := by linear_combination -hmul0
          exact (mul_eq_zero.mp h2x).resolve_left (Invertible.ne_zero 2)
        exact hxy0_ne.elim (· hx0) (· hy0)
      · exfalso
        have hfst : x₀ + u t₁ = x₀ := congrArg (fun p ↦ p.1.1) h12
        have hsnd : y₀ + t₁ * u t₁ = -y₀ := congrArg (fun p ↦ p.1.2) h12
        have hu0 : u t₁ = 0 := by linear_combination hfst
        have hy0 : y₀ = 0 := by
          rw [hu0, mul_zero, add_zero] at hsnd
          have h2y : (2 : F) * y₀ = 0 := by linear_combination hsnd
          exact (mul_eq_zero.mp h2y).resolve_left (Invertible.ne_zero 2)
        have hmul0 : -2 * (x₀ - a * t₁ * y₀) = 0 := by rw [← hu_mul t₁, hu0, mul_zero]
        rw [hy0, mul_zero, sub_zero] at hmul0
        have hx0 : x₀ = 0 := by
          have h2x : (2 : F) * x₀ = 0 := by linear_combination -hmul0
          exact (mul_eq_zero.mp h2x).resolve_left (Invertible.ne_zero 2)
        exact hxy0_ne.elim (· hx0) (· hy0)
      · congr 1
        have hfst : x₀ + u t₁ = x₀ + u t₂ := congrArg (fun p ↦ p.1.1) h12
        have hsnd : y₀ + t₁ * u t₁ = y₀ + t₂ * u t₂ := congrArg (fun p ↦ p.1.2) h12
        have hu12 : u t₁ = u t₂ := by linear_combination hfst
        by_cases hu0 : u t₁ = 0
        · have hu0' : u t₂ = 0 := hu12.symm.trans hu0
          have h1 : x₀ - a * t₁ * y₀ = 0 := by
            have hm := hu_mul t₁
            rw [hu0, mul_zero] at hm
            have h2 : (-2 : F) * (x₀ - a * t₁ * y₀) = 0 := by linear_combination -hm
            exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (Invertible.ne_zero 2))
          have h2 : x₀ - a * t₂ * y₀ = 0 := by
            have hm := hu_mul t₂
            rw [hu0', mul_zero] at hm
            have h2' : (-2 : F) * (x₀ - a * t₂ * y₀) = 0 := by linear_combination -hm
            exact (mul_eq_zero.mp h2').resolve_left (neg_ne_zero.mpr (Invertible.ne_zero 2))
          have hy0 : y₀ ≠ 0 := by
            intro hy
            rw [hy, mul_zero, sub_zero] at h1
            exact hxy0_ne.elim (· h1) (· hy)
          have hdiff : a * y₀ * (t₁ - t₂) = 0 := by linear_combination -h1 + h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero ha0 hy0))
        · have hdiff : (t₁ - t₂) * u t₁ = 0 := by linear_combination hsnd - t₂ * hu12
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hu0)
    · rintro ⟨⟨x, y⟩, hxy⟩
      by_cases hx : x = x₀
      · have hy_sq : y ^ 2 = y₀ ^ 2 := by
          have hx2 : x ^ 2 = x₀ ^ 2 := by rw [hx]
          have hdiff : a * (y ^ 2 - y₀ ^ 2) = 0 := by
            linear_combination hbase - hxy + hx2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ha0)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy | hy
        · by_cases hy0 : y₀ = 0
          · refine ⟨none, Subtype.ext (Prod.ext hx.symm ?_)⟩
            simp [φ, hy, hy0]
          · let t := x₀ / (a * y₀)
            have hu0 : u t = 0 := by
              have hnum : x₀ - a * t * y₀ = 0 := by
                dsimp [t]; field_simp [ha0, hy0]; ring
              simp [u, hnum]
            refine ⟨some t, Subtype.ext (Prod.ext ?_ ?_)⟩
            · simp [φ, hu0, hx]
            · simp [φ, hu0, hy]
        · exact ⟨none, Subtype.ext (Prod.ext hx.symm hy.symm)⟩
      · let t := (y - y₀) / (x - x₀)
        have hv : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
        have hy_rep : y = y₀ + t * (x - x₀) := by
          dsimp [t]; field_simp [hv]; ring
        have hquad : (x - x₀) * ((1 - a * t ^ 2) * (x - x₀) + 2 * (x₀ - a * t * y₀)) = 0 := by
          have h1 : x ^ 2 - a * y ^ 2 - (x₀ ^ 2 - a * y₀ ^ 2) = 0 := by
            rw [hxy, hbase, sub_self]
          have h2 : x ^ 2 - a * y ^ 2 - (x₀ ^ 2 - a * y₀ ^ 2) =
              (x - x₀) * ((1 - a * t ^ 2) * (x - x₀) + 2 * (x₀ - a * t * y₀)) := by
            conv_lhs => rw [show x = x₀ + (x - x₀) by ring, hy_rep]
            ring
          exact h2.symm.trans h1
        have hlin : (1 - a * t ^ 2) * (x - x₀) + 2 * (x₀ - a * t * y₀) = 0 :=
          (mul_eq_zero.mp hquad).resolve_left hv
        have hu_val : u t = x - x₀ := by
          apply mul_left_cancel₀ (hden t)
          rw [hu_mul t]
          linear_combination -hlin
        refine ⟨some t, Subtype.ext (Prod.ext ?_ ?_)⟩
        · simp [φ, hu_val]
        · simp [φ, hu_val, ← hy_rep]
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.ofBijective φ hbij),
    Fintype.card_option]

/-- Solution count in `F ^ (2t)` for `∑ k < t, x_{2k} x_{2k+1} + c = 0` over any finite field
`F` of cardinality `q`. -/
theorem card_hypSum_add_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (t : ℕ) (c : F) :
    Nat.card {x : Fin (2 * t) → F //
      (∑ k : Fin t, x ⟨2 * k.1, by omega⟩ * x ⟨2 * k.1 + 1, by omega⟩) + c = 0} =
    if t = 0 then (if c = 0 then 1 else 0)
    else if c = 0 then
      Fintype.card F ^ (2 * t - 1) + Fintype.card F ^ t - Fintype.card F ^ (t - 1)
    else Fintype.card F ^ (2 * t - 1) - Fintype.card F ^ (t - 1) := by
  induction t generalizing c with
  | zero =>
    simp only [Nat.mul_zero, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    by_cases hc : c = 0
    · subst hc
      simp
    · simp only [hc, ↓reduceIte]
      have : IsEmpty {x : Fin 0 → F // c = 0} := ⟨fun x ↦ hc x.2⟩
      exact Nat.card_of_isEmpty
  | succ t ih =>
    let q := Fintype.card F
    let sumT : (Fin (2 * t) → F) → F := fun x ↦
      ∑ k : Fin t, x ⟨2 * k.1, by omega⟩ * x ⟨2 * k.1 + 1, by omega⟩
    let e : (Fin (2 * (t + 1)) → F) ≃ (Fin (2 * t) → F) × (F × F) :=
      { toFun := fun x ↦
          (fun i ↦ x ⟨i.1, by omega⟩, (x ⟨2 * t, by omega⟩, x ⟨2 * t + 1, by omega⟩))
        invFun := fun p i ↦
          if h : (i : ℕ) < 2 * t then p.1 ⟨i.1, h⟩
          else if (i : ℕ) = 2 * t then p.2.1 else p.2.2
        left_inv := fun x ↦ by
          ext i
          dsimp
          split_ifs with h1 h2
          · rfl
          · congr 1; exact Fin.ext h2.symm
          · have : (i : ℕ) = 2 * t + 1 := by have := i.isLt; omega
            congr 1; exact Fin.ext this.symm
        right_inv := fun ⟨x, u, v⟩ ↦ by
          ext i
          · simp
          · simp
          · simp }
    have hsplit : ∀ x : Fin (2 * (t + 1)) → F,
        (∑ k : Fin (t + 1), x ⟨2 * k.1, by omega⟩ * x ⟨2 * k.1 + 1, by omega⟩) =
          sumT (e x).1 + (e x).2.1 * (e x).2.2 := by
      intro x
      rw [Fin.sum_univ_castSucc]
      congr 1
    let S : Finset (Fin (2 * t) → F) := Finset.univ.filter fun x ↦ sumT x + c = 0
    have hS : S.card = Nat.card {x : Fin (2 * t) → F // sumT x + c = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let subEquiv : {x : Fin (2 * (t + 1)) → F //
          (∑ k : Fin (t + 1), x ⟨2 * k.1, by omega⟩ * x ⟨2 * k.1 + 1, by omega⟩) + c = 0} ≃
        {p : (Fin (2 * t) → F) × (F × F) // sumT p.1 + p.2.1 * p.2.2 + c = 0} :=
      { toFun := fun x ↦ ⟨e x.1, by simpa [hsplit x.1] using x.2⟩
        invFun := fun p ↦ ⟨e.symm p.1, by
          have := hsplit (e.symm p.1)
          rw [e.apply_symm_apply] at this
          rw [this]
          exact p.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun p ↦ Subtype.ext (e.apply_symm_apply p.1) }
    rw [Nat.card_congr subEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_prod :
        (Finset.univ.filter fun p : (Fin (2 * t) → F) × (F × F) ↦
            sumT p.1 + p.2.1 * p.2.2 + c = 0).card =
          ∑ x : Fin (2 * t) → F,
            (Finset.univ.filter fun uv : F × F ↦ sumT x + uv.1 * uv.2 + c = 0).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        cases h
        rfl
      · rintro ⟨x, uv⟩ h
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
        exact ⟨(x, uv), by simp [h], rfl⟩
    have hmul_zero : (Finset.univ.filter fun uv : F × F ↦ uv.1 * uv.2 = 0).card = 2 * q - 1 := by
      have hset : (Finset.univ.filter fun uv : F × F ↦ uv.1 * uv.2 = 0) =
          (Finset.univ.image fun v : F ↦ (0, v)) ∪
            (Finset.univ.image fun u : F ↦ (u, 0)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq, mul_eq_zero]
        constructor
        · rintro (rfl | rfl)
          · left; exact ⟨v, rfl, rfl⟩
          · right; exact ⟨u, rfl, rfl⟩
        · rintro (⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩)
          · left; rfl
          · right; rfl
      have hinter :
          ((Finset.univ.image fun v : F ↦ ((0 : F), v)) ∩
            (Finset.univ.image fun u : F ↦ (u, (0 : F)))).card = 1 := by
        have heq : (Finset.univ.image fun v : F ↦ ((0 : F), v)) ∩
            (Finset.univ.image fun u : F ↦ (u, (0 : F))) = {(0, 0)} := by
          ext ⟨u, v⟩
          simp [eq_comm]
        rw [heq, Finset.card_singleton]
      have h1 : (Finset.univ.image fun v : F ↦ ((0 : F), v)).card = q := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
          Finset.card_univ]
      have h2 : (Finset.univ.image fun u : F ↦ (u, (0 : F))).card = q := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
          Finset.card_univ]
      have hunion := Finset.card_union_add_card_inter
        (Finset.univ.image fun v : F ↦ ((0 : F), v))
        (Finset.univ.image fun u : F ↦ (u, (0 : F)))
      rw [h1, h2, hinter] at hunion
      rw [hset]
      omega
    have hmul_nz : ∀ b : F, b ≠ 0 →
        (Finset.univ.filter fun uv : F × F ↦ uv.1 * uv.2 = b).card = q - 1 := by
      intro b hb
      have heq : Finset.univ.filter (fun uv : F × F ↦ uv.1 * uv.2 = b) =
          (Finset.univ.erase (0 : F)).image (fun u : F ↦ (u, b / u)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, Prod.mk.injEq]
        constructor
        · intro huv
          have hu0 : u ≠ 0 := fun h ↦ by subst h; simp at huv; exact hb huv.symm
          exact ⟨u, ⟨hu0, trivial⟩, rfl, by rw [← huv, mul_div_cancel_left₀ _ hu0]⟩
        · rintro ⟨w, ⟨hw0, _⟩, rfl, rfl⟩
          exact mul_div_cancel₀ b hw0
      have hinj : Function.Injective (fun u : F ↦ (u, b / u)) :=
        fun _ _ h ↦ (Prod.ext_iff.mp h).1
      rw [heq, Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hfib : ∀ x : Fin (2 * t) → F,
        (Finset.univ.filter fun uv : F × F ↦ sumT x + uv.1 * uv.2 + c = 0).card =
          if x ∈ S then 2 * q - 1 else q - 1 := by
      intro x
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte]
        have hx0 : sumT x + c = 0 := (Finset.mem_filter.mp hx).2
        have hfilt : (Finset.univ.filter fun uv : F × F ↦ sumT x + uv.1 * uv.2 + c = 0) =
            Finset.univ.filter fun uv : F × F ↦ uv.1 * uv.2 = 0 := by
          ext uv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hre : sumT x + uv.1 * uv.2 + c = (sumT x + c) + uv.1 * uv.2 := by ring
          rw [hre, hx0, zero_add]
        rw [hfilt, hmul_zero]
      · simp only [hx, ↓reduceIte]
        have hx0 : -(sumT x + c) ≠ 0 := by
          intro h
          apply hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination -h⟩
        have hfilt : (Finset.univ.filter fun uv : F × F ↦ sumT x + uv.1 * uv.2 + c = 0) =
            Finset.univ.filter fun uv : F × F ↦ uv.1 * uv.2 = -(sumT x + c) := by
          ext uv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro h <;> linear_combination h
        rw [hfilt, hmul_nz _ hx0]
    have hsum_split : (∑ x : Fin (2 * t) → F,
          (Finset.univ.filter fun uv : F × F ↦ sumT x + uv.1 * uv.2 + c = 0).card) =
        (2 * q - 1) * S.card + (q - 1) * (q ^ (2 * t) - S.card) := by
      simp_rw [hfib, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
      have hcomp : (Finset.univ.filter fun x : Fin (2 * t) → F ↦ ¬ x ∈ S).card =
          q ^ (2 * t) - S.card := by
        have htot : (Finset.univ.filter fun x : Fin (2 * t) → F ↦ x ∈ S).card +
            (Finset.univ.filter fun x : Fin (2 * t) → F ↦ ¬ x ∈ S).card = q ^ (2 * t) := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin]
        have heq : (Finset.univ.filter fun x : Fin (2 * t) → F ↦ x ∈ S) = S := by
          ext x; simp
        rw [heq] at htot
        omega
      have heq : (Finset.univ.filter fun x : Fin (2 * t) → F ↦ x ∈ S) = S := by
        ext x; simp
      rw [heq, hcomp, mul_comm S.card, mul_comm (q ^ (2 * t) - S.card)]
    have hrec : (Finset.univ.filter fun p : (Fin (2 * t) → F) × (F × F) ↦
          sumT p.1 + p.2.1 * p.2.2 + c = 0).card =
        (q - 1) * q ^ (2 * t) + q * S.card := by
      rw [hcard_prod, hsum_split]
      have hq1 : 1 ≤ q := Fintype.card_pos
      have h2q : 1 ≤ 2 * q := by omega
      have hSle : S.card ≤ q ^ (2 * t) := by
        calc
          S.card ≤ (Finset.univ : Finset (Fin (2 * t) → F)).card := Finset.card_le_univ S
          _ = q ^ (2 * t) := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      zify [hq1, h2q, hSle]
      ring
    have hq_ge1 : 1 ≤ q := Fintype.card_pos
    have hrec' : (Finset.univ.filter fun p : (Fin (2 * t) → F) × (F × F) ↦
          sumT p.1 + p.2.1 * p.2.2 + c = 0).card =
        (q - 1) * q ^ (2 * t) + q * Nat.card {x : Fin (2 * t) → F // sumT x + c = 0} := by
      rw [hrec, hS]
    rw [hrec', ih c]
    have hts : t + 1 ≠ 0 := Nat.succ_ne_zero t
    simp only [hts, ↓reduceIte]
    change (q - 1) * q ^ (2 * t) + q * _ = _
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Nat.mul_zero, pow_zero, mul_one, ↓reduceIte]
      by_cases hc : c = 0
      · simp only [hc, ↓reduceIte, mul_one]
        change (q - 1) + q = q ^ 1 + q ^ 1 - q ^ 0
        rw [pow_one, pow_zero]
        omega
      · simp only [hc, ↓reduceIte, mul_zero, add_zero]
        simp [q]
    · simp only [ht0, ↓reduceIte]
      have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have hpow1 : q ^ (t - 1) ≤ q ^ (2 * t - 1) + q ^ t := by
        have hle : q ^ (t - 1) ≤ q ^ t := Nat.pow_le_pow_right hq_ge1 (by omega)
        omega
      have hpow2 : q ^ (t - 1) ≤ q ^ (2 * t - 1) :=
        Nat.pow_le_pow_right hq_ge1 (by omega)
      have hpow3 : q ^ t ≤ q ^ (2 * (t + 1) - 1) + q ^ (t + 1) := by
        have hle : q ^ t ≤ q ^ (t + 1) := Nat.pow_le_pow_right hq_ge1 (by omega)
        omega
      have hpow4 : q ^ t ≤ q ^ (2 * (t + 1) - 1) :=
        Nat.pow_le_pow_right hq_ge1 (by omega)
      have hpow_mul1 : q * q ^ (2 * t - 1) = q ^ (2 * t) := by
        conv_rhs => rw [show 2 * t = (2 * t - 1) + 1 by omega, pow_succ, mul_comm]
      have hpow_mul2 : q ^ (2 * (t + 1) - 1) = q ^ (2 * t) * q := by
        rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega, pow_succ]
      have hpow_mul3 : q * q ^ (t - 1) = q ^ t := by
        conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
      by_cases hc : c = 0
      · simp only [hc, ↓reduceIte]
        change (q - 1) * q ^ (2 * t) + q * (q ^ (2 * t - 1) + q ^ t - q ^ (t - 1)) =
          q ^ (2 * (t + 1) - 1) + q ^ (t + 1) - q ^ (t + 1 - 1)
        rw [show t + 1 - 1 = t by omega]
        zify [hq_ge1, hpow1, hpow3]
        have h1 : (q : ℤ) * (q : ℤ) ^ (2 * t - 1) = (q : ℤ) ^ (2 * t) := by exact_mod_cast hpow_mul1
        have h2 : (q : ℤ) ^ (2 * (t + 1) - 1) = (q : ℤ) ^ (2 * t) * (q : ℤ) := by
          exact_mod_cast hpow_mul2
        have h3 : (q : ℤ) * (q : ℤ) ^ (t - 1) = (q : ℤ) ^ t := by exact_mod_cast hpow_mul3
        rw [pow_succ (q : ℤ) t]
        linear_combination h1 - h2 - h3
      · simp only [hc, ↓reduceIte]
        change (q - 1) * q ^ (2 * t) + q * (q ^ (2 * t - 1) - q ^ (t - 1)) =
          q ^ (2 * (t + 1) - 1) - q ^ (t + 1 - 1)
        rw [show t + 1 - 1 = t by omega]
        zify [hq_ge1, hpow2, hpow4]
        have h1 : (q : ℤ) * (q : ℤ) ^ (2 * t - 1) = (q : ℤ) ^ (2 * t) := by exact_mod_cast hpow_mul1
        have h2 : (q : ℤ) ^ (2 * (t + 1) - 1) = (q : ℤ) ^ (2 * t) * (q : ℤ) := by
          exact_mod_cast hpow_mul2
        have h3 : (q : ℤ) * (q : ℤ) ^ (t - 1) = (q : ℤ) ^ t := by exact_mod_cast hpow_mul3
        linear_combination h1 - h2 - h3

end QuadraticEquations

section RowSpaceQuadricCount

variable {F : Type*}

/-- If `B` is symmetric and `B *ᵥ x = B *ᵥ y`, then `x ⬝ᵥ (B *ᵥ x) = y ⬝ᵥ (B *ᵥ y)`. -/
theorem dotProduct_mulVec_eq_of_mulVec_eq [CommSemiring F] {m : ℕ}
    {B : Matrix (Fin m) (Fin m) F} (hB : B.IsSymm) {x y : Fin m → F} (hxy : B *ᵥ x = B *ᵥ y) :
    x ⬝ᵥ (B *ᵥ x) = y ⬝ᵥ (B *ᵥ y) := by
  calc
    x ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by rw [hxy]
    _ = (x ᵥ* B) ⬝ᵥ y := dotProduct_mulVec x B y
    _ = (Bᵀ *ᵥ x) ⬝ᵥ y := by rw [mulVec_transpose]
    _ = (B *ᵥ x) ⬝ᵥ y := by rw [hB.eq]
    _ = (B *ᵥ y) ⬝ᵥ y := by rw [hxy]
    _ = y ⬝ᵥ (B *ᵥ y) := dotProduct_comm _ y

/-- Cardinality of row-space solutions to the affine quadric equation `x ⬝ᵥ (B *ᵥ x) + c = 0`,
namely `{v ∈ range B.mulVecLin | ∃ x, B *ᵥ x = v ∧ x ⬝ᵥ (B *ᵥ x) + c = 0}`. -/
noncomputable def rowSpaceQuadricCount [CommSemiring F] {m : ℕ}
    (B : Matrix (Fin m) (Fin m) F) (c : F) : ℕ :=
  Nat.card {v : LinearMap.range B.mulVecLin //
    ∃ x : Fin m → F, B *ᵥ x = v.1 ∧ x ⬝ᵥ (B *ᵥ x) + c = 0}

/-- Definitional equation for `Matrix.rowSpaceQuadricCount`. -/
theorem rowSpaceQuadricCount_def [CommSemiring F] {m : ℕ}
    (B : Matrix (Fin m) (Fin m) F) (c : F) :
    rowSpaceQuadricCount B c =
      Nat.card {v : LinearMap.range B.mulVecLin //
        ∃ x : Fin m → F, B *ᵥ x = v.1 ∧ x ⬝ᵥ (B *ᵥ x) + c = 0} := by
  unfold rowSpaceQuadricCount
  rfl

/-- `Matrix.rowSpaceQuadricCount` is invariant under invertible congruence `Pᵀ * B * P`. -/
theorem rowSpaceQuadricCount_congr [CommRing F] {m : ℕ} {B P : Matrix (Fin m) (Fin m) F}
    (hP : IsUnit P) (c : F) :
    rowSpaceQuadricCount (Pᵀ * B * P) c = rowSpaceQuadricCount B c := by
  obtain ⟨u, rfl⟩ := hP
  let U := (u : Matrix (Fin m) (Fin m) F)
  let Uinv := ((u⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ) : Matrix (Fin m) (Fin m) F)
  have hUU : U * Uinv = 1 := Units.mul_inv u
  have hUinvU : Uinv * U = 1 := Units.inv_mul u
  have hUT : Uᵀ * Uinvᵀ = 1 := by rw [← transpose_mul, hUinvU, transpose_one]
  have hUinvT : Uinvᵀ * Uᵀ = 1 := by rw [← transpose_mul, hUU, transpose_one]
  let e : {v : LinearMap.range (Uᵀ * B * U).mulVecLin //
        ∃ x : Fin m → F, (Uᵀ * B * U) *ᵥ x = v.1 ∧ x ⬝ᵥ ((Uᵀ * B * U) *ᵥ x) + c = 0} ≃
      {w : LinearMap.range B.mulVecLin //
        ∃ y : Fin m → F, B *ᵥ y = w.1 ∧ y ⬝ᵥ (B *ᵥ y) + c = 0} :=
    { toFun := fun v ↦
        ⟨⟨Uinvᵀ *ᵥ v.1.1, by
          obtain ⟨x, hx⟩ := v.1.2
          refine ⟨U *ᵥ x, ?_⟩
          have hx' : (Uᵀ * B * U) *ᵥ x = v.1.1 := hx
          calc
            B *ᵥ (U *ᵥ x) = (Uinvᵀ * Uᵀ) *ᵥ (B *ᵥ (U *ᵥ x)) := by rw [hUinvT, one_mulVec]
            _ = Uinvᵀ *ᵥ ((Uᵀ * B * U) *ᵥ x) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
            _ = Uinvᵀ *ᵥ v.1.1 := by rw [hx']⟩, by
          obtain ⟨x, hx, hquad⟩ := v.2
          refine ⟨U *ᵥ x, ?_, ?_⟩
          · calc
              B *ᵥ (U *ᵥ x) = (Uinvᵀ * Uᵀ) *ᵥ (B *ᵥ (U *ᵥ x)) := by rw [hUinvT, one_mulVec]
              _ = Uinvᵀ *ᵥ ((Uᵀ * B * U) *ᵥ x) := by
                simp only [mulVec_mulVec, Matrix.mul_assoc]
              _ = Uinvᵀ *ᵥ v.1.1 := by rw [hx]
          · have hq : (U *ᵥ x) ⬝ᵥ (B *ᵥ (U *ᵥ x)) = x ⬝ᵥ ((Uᵀ * B * U) *ᵥ x) := by
              calc
                (U *ᵥ x) ⬝ᵥ (B *ᵥ (U *ᵥ x))
                    = (x ᵥ* Uᵀ) ⬝ᵥ (B *ᵥ (U *ᵥ x)) := by rw [vecMul_transpose]
                _ = x ⬝ᵥ (Uᵀ *ᵥ (B *ᵥ (U *ᵥ x))) := (dotProduct_mulVec x Uᵀ _).symm
                _ = x ⬝ᵥ ((Uᵀ * B * U) *ᵥ x) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
            rw [hq]
            exact hquad⟩
      invFun := fun w ↦
        ⟨⟨Uᵀ *ᵥ w.1.1, by
          obtain ⟨y, hy⟩ := w.1.2
          refine ⟨Uinv *ᵥ y, ?_⟩
          have hy' : B *ᵥ y = w.1.1 := hy
          calc
            (Uᵀ * B * U) *ᵥ (Uinv *ᵥ y) = Uᵀ *ᵥ (B *ᵥ ((U * Uinv) *ᵥ y)) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
            _ = Uᵀ *ᵥ (B *ᵥ y) := by rw [hUU, one_mulVec]
            _ = Uᵀ *ᵥ w.1.1 := by rw [hy']⟩, by
          obtain ⟨y, hy, hquad⟩ := w.2
          refine ⟨Uinv *ᵥ y, ?_, ?_⟩
          · calc
              (Uᵀ * B * U) *ᵥ (Uinv *ᵥ y) = Uᵀ *ᵥ (B *ᵥ ((U * Uinv) *ᵥ y)) := by
                simp only [mulVec_mulVec, Matrix.mul_assoc]
              _ = Uᵀ *ᵥ (B *ᵥ y) := by rw [hUU, one_mulVec]
              _ = Uᵀ *ᵥ w.1.1 := by rw [hy]
          · have hq : (Uinv *ᵥ y) ⬝ᵥ ((Uᵀ * B * U) *ᵥ (Uinv *ᵥ y)) = y ⬝ᵥ (B *ᵥ y) := by
              calc
                (Uinv *ᵥ y) ⬝ᵥ ((Uᵀ * B * U) *ᵥ (Uinv *ᵥ y))
                    = (Uinv *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ (B *ᵥ ((U * Uinv) *ᵥ y))) := by
                  simp only [mulVec_mulVec, Matrix.mul_assoc]
                _ = (Uinv *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ (B *ᵥ y)) := by rw [hUU, one_mulVec]
                _ = ((Uinv *ᵥ y) ᵥ* Uᵀ) ⬝ᵥ (B *ᵥ y) := dotProduct_mulVec _ Uᵀ _
                _ = (U *ᵥ (Uinv *ᵥ y)) ⬝ᵥ (B *ᵥ y) := by rw [vecMul_transpose]
                _ = y ⬝ᵥ (B *ᵥ y) := by rw [mulVec_mulVec, hUU, one_mulVec]
            rw [hq]
            exact hquad⟩
      left_inv := fun v ↦ Subtype.ext (Subtype.ext (by
        change Uᵀ *ᵥ (Uinvᵀ *ᵥ v.1.1) = v.1.1
        rw [mulVec_mulVec, hUT, one_mulVec]))
      right_inv := fun w ↦ Subtype.ext (Subtype.ext (by
        change Uinvᵀ *ᵥ (Uᵀ *ᵥ w.1.1) = w.1.1
        rw [mulVec_mulVec, hUinvT, one_mulVec])) }
  exact Nat.card_congr e

private lemma natCard_quadric_eq_pow_mul_rowSpaceQuadricCount [Field F] [Fintype F] {m : ℕ}
    {B : Matrix (Fin m) (Fin m) F} (hB : B.IsSymm) (c : F) :
    Nat.card {x : Fin m → F // x ⬝ᵥ (B *ᵥ x) + c = 0} =
      Fintype.card F ^ (m - B.rank) * rowSpaceQuadricCount B c := by
  classical
  let proj : (Fin m → F) → LinearMap.range B.mulVecLin := fun x ↦ ⟨B *ᵥ x, ⟨x, rfl⟩⟩
  let S : Finset (LinearMap.range B.mulVecLin) := Finset.univ.filter fun v ↦
    ∃ x : Fin m → F, B *ᵥ x = v.1 ∧ x ⬝ᵥ (B *ᵥ x) + c = 0
  have hS : S.card = rowSpaceQuadricCount B c := by
    rw [rowSpaceQuadricCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hker_card : Nat.card (LinearMap.ker B.mulVecLin) = Fintype.card F ^ (m - B.rank) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
    have hdim := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hm : Module.finrank F (Fin m → F) = m := Module.finrank_fin_fun F
    have hr : Module.finrank F (LinearMap.range B.mulVecLin) = B.rank := rfl
    congr 1
    omega
  have hfib_card : ∀ v : LinearMap.range B.mulVecLin,
      (Finset.univ.filter fun x : Fin m → F ↦ proj x = v).card =
        Fintype.card F ^ (m - B.rank) := by
    intro v
    obtain ⟨x₀, hx₀⟩ := v.2
    rw [mulVecLin_apply] at hx₀
    have heq : (Finset.univ.filter fun x : Fin m → F ↦ proj x = v) =
        (Finset.univ : Finset (LinearMap.ker B.mulVecLin)).image
          fun k : LinearMap.ker B.mulVecLin ↦ x₀ + k.1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Subtype.exists,
        LinearMap.mem_ker]
      constructor
      · intro hp
        have hBx : B *ᵥ x = v.1 := congrArg Subtype.val hp
        refine ⟨x - x₀, ?_, by abel⟩
        change B *ᵥ (x - x₀) = 0
        rw [mulVec_sub, hBx, hx₀, sub_self]
      · rintro ⟨k, hk, rfl⟩
        ext i
        have hk0 : B *ᵥ k = 0 := hk
        change (B *ᵥ (x₀ + k)) i = v.1 i
        rw [mulVec_add, hk0, add_zero, hx₀]
    have hinj : Function.Injective (fun k : LinearMap.ker B.mulVecLin ↦ x₀ + k.1) := by
      intro k₁ k₂ h
      exact Subtype.ext (add_left_cancel h)
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hker_card]
  have hfilter : (Finset.univ.filter fun x : Fin m → F ↦ x ⬝ᵥ (B *ᵥ x) + c = 0) =
      Finset.univ.filter fun x : Fin m → F ↦ proj x ∈ S := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, proj]
    constructor
    · intro h
      exact ⟨x, rfl, h⟩
    · rintro ⟨y, hy, hquad⟩
      have hxy : B *ᵥ x = B *ᵥ y := hy.symm
      rw [dotProduct_mulVec_eq_of_mulVec_eq hB hxy]
      exact hquad
  have hmaps : ∀ x ∈ (Finset.univ.filter fun x : Fin m → F ↦ proj x ∈ S), proj x ∈ S :=
    fun _ hx ↦ (Finset.mem_filter.mp hx).2
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib_S : ∀ v ∈ S,
      ((Finset.univ.filter fun x : Fin m → F ↦ proj x ∈ S).filter fun x ↦ proj x = v).card =
        Fintype.card F ^ (m - B.rank) := by
    intro v hv
    have heq : ((Finset.univ.filter fun x : Fin m → F ↦ proj x ∈ S).filter fun x ↦ proj x = v) =
        Finset.univ.filter fun x : Fin m → F ↦ proj x = v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hv, h⟩⟩
    rw [heq, hfib_card v]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilter, hsum, Finset.sum_congr rfl hfib_S,
    Finset.sum_const, smul_eq_mul, mul_comm, hS]

/-- For the zero matrix, `rowSpaceQuadricCount 0 c` is `1` when `c = 0` and `0` otherwise. -/
theorem rowSpaceQuadricCount_zero [CommSemiring F] [DecidableEq F] {m : ℕ} (c : F) :
    rowSpaceQuadricCount (0 : Matrix (Fin m) (Fin m) F) c = if c = 0 then 1 else 0 := by
  rw [rowSpaceQuadricCount_def]
  have hr : ∀ v : LinearMap.range (0 : Matrix (Fin m) (Fin m) F).mulVecLin, v = 0 := by
    intro ⟨v, x, hx⟩
    ext i
    simp at hx
    simp [← hx]
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte]
    have hsub : Subsingleton {v : LinearMap.range (0 : Matrix (Fin m) (Fin m) F).mulVecLin //
        ∃ x : Fin m → F, (0 : Matrix (Fin m) (Fin m) F) *ᵥ x = v.1 ∧
          x ⬝ᵥ ((0 : Matrix (Fin m) (Fin m) F) *ᵥ x) + 0 = 0} :=
      ⟨fun a b ↦ Subtype.ext (@Subsingleton.elim _ ⟨fun u v ↦ by rw [hr u, hr v]⟩ a.1 b.1)⟩
    have hne : Nonempty {v : LinearMap.range (0 : Matrix (Fin m) (Fin m) F).mulVecLin //
        ∃ x : Fin m → F, (0 : Matrix (Fin m) (Fin m) F) *ᵥ x = v.1 ∧
          x ⬝ᵥ ((0 : Matrix (Fin m) (Fin m) F) *ᵥ x) + 0 = 0} :=
      ⟨⟨⟨0, 0, by simp⟩, ⟨0, by simp, by simp⟩⟩⟩
    exact @Nat.card_unique _ hne hsub
  · simp only [hc, ↓reduceIte]
    have hempty : IsEmpty {v : LinearMap.range (0 : Matrix (Fin m) (Fin m) F).mulVecLin //
        ∃ x : Fin m → F, (0 : Matrix (Fin m) (Fin m) F) *ᵥ x = v.1 ∧
          x ⬝ᵥ ((0 : Matrix (Fin m) (Fin m) F) *ᵥ x) + c = 0} :=
      ⟨fun ⟨_, ⟨x, _, hx⟩⟩ ↦ by simp [hc] at hx⟩
    exact Nat.card_of_isEmpty

private lemma rowSpaceQuadricCount_standardHyperbolic [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {m t : ℕ} (ht : 2 * t ≤ m) (c : F) :
    rowSpaceQuadricCount (standardHyperbolicMatrix (F := F) m t) c =
      if t = 0 then (if c = 0 then 1 else 0)
      else if c = 0 then
        Fintype.card F ^ (2 * t - 1) + Fintype.card F ^ t - Fintype.card F ^ (t - 1)
      else Fintype.card F ^ (2 * t - 1) - Fintype.card F ^ (t - 1) := by
  let H := standardHyperbolicMatrix (F := F) m t
  have hH_symm : H.IsSymm := isSymm_standardHyperbolicMatrix m t
  have hH_rank : H.rank = 2 * t := rank_standardHyperbolicMatrix ht
  let e : (Fin m → F) ≃ (Fin (2 * t) → F) × (Fin (m - 2 * t) → F) :=
    { toFun := fun x ↦ (fun i ↦ x ⟨i.1, by omega⟩, fun j ↦ x ⟨2 * t + j.1, by omega⟩)
      invFun := fun p i ↦
        if h : (i : ℕ) < 2 * t then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 2 * t, by omega⟩
      left_inv := fun x ↦ by
        ext i; dsimp; split_ifs with h
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨y, z⟩ ↦ by
        ext i
        · simp
        · dsimp; split_ifs with h
          · omega
          · congr 1; exact Fin.ext (by dsimp; omega) }
  have hsub : {x : Fin m → F // x ⬝ᵥ (H *ᵥ x) + c = 0} ≃
      {y : Fin (2 * t) → F //
        (∑ k : Fin t, y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩) + c = 0} ×
        (Fin (m - 2 * t) → F) :=
    { toFun := fun x ↦
        (⟨(e x.1).1, by
          have hx := x.2
          rw [dotProduct_standardHyperbolicMatrix_mulVec ht] at hx
          exact hx⟩, (e x.1).2)
      invFun := fun p ↦
        ⟨e.symm (p.1.1, p.2), by
          rw [dotProduct_standardHyperbolicMatrix_mulVec ht]
          have h1 : ∀ i : Fin (2 * t), e.symm (p.1.1, p.2) ⟨i.1, by omega⟩ = p.1.1 i := fun i ↦
            congrFun (congrArg Prod.fst (e.apply_symm_apply (p.1.1, p.2))) i
          have hsum : (∑ k : Fin t, e.symm (p.1.1, p.2) ⟨2 * k.1, by omega⟩ *
                e.symm (p.1.1, p.2) ⟨2 * k.1 + 1, by omega⟩) =
              ∑ k : Fin t, p.1.1 ⟨2 * k.1, by omega⟩ * p.1.1 ⟨2 * k.1 + 1, by omega⟩ :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [h1 ⟨2 * k.1, by omega⟩, h1 ⟨2 * k.1 + 1, by omega⟩]
          rw [hsum]
          exact p.1.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun ⟨y, z⟩ ↦ by
        ext i
        · exact congrFun (congrArg Prod.fst (e.apply_symm_apply (y.1, z))) i
        · exact congrFun (congrArg Prod.snd (e.apply_symm_apply (y.1, z))) i }
  have hcard1 := natCard_quadric_eq_pow_mul_rowSpaceQuadricCount hH_symm c
  have hcard2 : Nat.card {x : Fin m → F // x ⬝ᵥ (H *ᵥ x) + c = 0} =
      Fintype.card F ^ (m - 2 * t) *
        Nat.card {y : Fin (2 * t) → F //
          (∑ k : Fin t, y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩) + c = 0} := by
    rw [Nat.card_congr hsub, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (m - 2 * t) → F),
      Fintype.card_fun, Fintype.card_fin, mul_comm]
  rw [hH_rank] at hcard1
  have hpow_nz : Fintype.card F ^ (m - 2 * t) ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
  have hcancel : rowSpaceQuadricCount H c =
      Nat.card {y : Fin (2 * t) → F //
        (∑ k : Fin t, y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩) + c = 0} :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpow_nz) (hcard1.symm.trans hcard2)
  rw [hcancel, card_hypSum_add_eq]

/-- Closed form for `rowSpaceQuadricCount` on a nonzero hyperbolic symmetric matrix over an odd
finite field. -/
theorem rowSpaceQuadricCount_of_isHyperbolic [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {m : ℕ} {B : Matrix (Fin m) (Fin m) F} (hB : IsHyperbolicSymm B)
    (hr0 : B.rank ≠ 0) (c : F) :
    rowSpaceQuadricCount B c =
      if c = 0 then
        Fintype.card F ^ (B.rank - 1) + Fintype.card F ^ (B.rank / 2) -
          Fintype.card F ^ (B.rank / 2 - 1)
      else Fintype.card F ^ (B.rank - 1) - Fintype.card F ^ (B.rank / 2 - 1) := by
  obtain ⟨P, hP, hcongr⟩ := hB.exists_isUnit_congr_standardHyperbolic
  rcases hB.even_rank with ⟨t, ht⟩
  have hrank : B.rank = 2 * t := by omega
  have hdiv : B.rank / 2 = t := by omega
  have ht0 : t ≠ 0 := by omega
  have h2t : 2 * t ≤ m := by
    have : B.rank ≤ m := by simpa using B.rank_le_width
    omega
  rw [← rowSpaceQuadricCount_congr hP c, hcongr, hdiv, hrank,
    rowSpaceQuadricCount_standardHyperbolic h2t]
  simp [ht0]

private lemma rowSpaceQuadricCount_standardElliptic [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {m t : ℕ} (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ m) {a : F} (ha : ¬ IsSquare a)
    (c : F) :
    rowSpaceQuadricCount (standardEllipticMatrix (F := F) m t a) c =
      if c = 0 then
        Fintype.card F ^ (2 * t - 1) - Fintype.card F ^ t + Fintype.card F ^ (t - 1)
      else Fintype.card F ^ (2 * t - 1) + Fintype.card F ^ (t - 1) := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ ⟨0, by ring⟩)
  let E := standardEllipticMatrix (F := F) m t a
  have hE_symm : E.IsSymm := isSymm_standardEllipticMatrix m t a
  have hE_rank : E.rank = 2 * t := rank_standardEllipticMatrix ht1 ht2 ha0
  let q := Fintype.card F
  let e : (Fin m → F) ≃ (F × F) × (Fin (2 * (t - 1)) → F) × (Fin (m - 2 * t) → F) :=
    { toFun := fun x ↦
        ((x ⟨0, by omega⟩, x ⟨1, by omega⟩),
          fun i ↦ x ⟨2 + i.1, by omega⟩,
          fun j ↦ x ⟨2 * t + j.1, by omega⟩)
      invFun := fun p i ↦
        if h0 : (i : ℕ) = 0 then p.1.1
        else if h1 : (i : ℕ) = 1 then p.1.2
        else if h : (i : ℕ) < 2 * t then p.2.1 ⟨i.1 - 2, by omega⟩
        else p.2.2 ⟨i.1 - 2 * t, by omega⟩
      left_inv := fun x ↦ by
        ext i; dsimp
        split_ifs with h0 h1 h2
        · congr 1; exact Fin.ext h0.symm
        · congr 1; exact Fin.ext h1.symm
        · congr 1; exact Fin.ext (by dsimp; omega)
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨⟨u, v⟩, y, z⟩ ↦ by
        ext i
        · simp
        · simp
        · dsimp
          have hi := i.isLt
          split_ifs <;> try omega
          congr 1; exact Fin.ext (by dsimp; omega)
        · dsimp
          split_ifs <;> try omega
          congr 1; exact Fin.ext (by dsimp; omega) }
  let sumT : (Fin (2 * (t - 1)) → F) → F := fun y ↦
    ∑ k : Fin (t - 1), y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩
  have hsub : {x : Fin m → F // x ⬝ᵥ (E *ᵥ x) + c = 0} ≃
      {py : (F × F) × (Fin (2 * (t - 1)) → F) //
        py.1.1 ^ 2 - a * py.1.2 ^ 2 + sumT py.2 + c = 0} × (Fin (m - 2 * t) → F) :=
    { toFun := fun x ↦
        (⟨((e x.1).1, (e x.1).2.1), by
          have hx := x.2
          rw [dotProduct_standardEllipticMatrix_mulVec ht1 ht2] at hx
          have hshift : (∑ k : Fin (t - 1),
                x.1 ⟨2 * (k.1 + 1), by omega⟩ * x.1 ⟨2 * (k.1 + 1) + 1, by omega⟩) =
              sumT (e x.1).2.1 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp [e, sumT]
            have h0 : (⟨2 + 2 * k.1, by omega⟩ : Fin m) = ⟨2 * (k.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have h1 : (⟨2 + (2 * k.1 + 1), by omega⟩ : Fin m) = ⟨2 * (k.1 + 1) + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [h0, h1]
          simpa [e, hshift, add_assoc] using hx⟩, (e x.1).2.2)
      invFun := fun qx ↦
        ⟨e.symm (qx.1.1.1, qx.1.1.2, qx.2), by
          rw [dotProduct_standardEllipticMatrix_mulVec ht1 ht2]
          have happ := e.apply_symm_apply (qx.1.1.1, qx.1.1.2, qx.2)
          have h0 : e.symm (qx.1.1.1, qx.1.1.2, qx.2) ⟨0, by omega⟩ = qx.1.1.1.1 :=
            congrArg (fun p : (F × F) × _ ↦ p.1.1) happ
          have h1 : e.symm (qx.1.1.1, qx.1.1.2, qx.2) ⟨1, by omega⟩ = qx.1.1.1.2 :=
            congrArg (fun p : (F × F) × _ ↦ p.1.2) happ
          have htail : ∀ i : Fin (2 * (t - 1)),
              e.symm (qx.1.1.1, qx.1.1.2, qx.2) ⟨2 + i.1, by omega⟩ = qx.1.1.2 i := fun i ↦
            congrFun (congrArg (fun p : (F × F) × _ ↦ p.2.1) happ) i
          have hsum : (∑ k : Fin (t - 1),
                e.symm (qx.1.1.1, qx.1.1.2, qx.2) ⟨2 * (k.1 + 1), by omega⟩ *
                e.symm (qx.1.1.1, qx.1.1.2, qx.2) ⟨2 * (k.1 + 1) + 1, by omega⟩) =
              sumT qx.1.1.2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have ha0' : (⟨2 * (k.1 + 1), by omega⟩ : Fin m) = ⟨2 + 2 * k.1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have ha1' : (⟨2 * (k.1 + 1) + 1, by omega⟩ : Fin m) = ⟨2 + (2 * k.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [ha0', ha1', htail ⟨2 * k.1, by omega⟩, htail ⟨2 * k.1 + 1, by omega⟩]
          rw [h0, h1, hsum]
          simpa [add_assoc] using qx.1.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun ⟨qx, z⟩ ↦ by
        have happ := e.apply_symm_apply (qx.1.1, qx.1.2, z)
        exact Prod.ext (Subtype.ext (Prod.ext (congrArg (fun p ↦ p.1) happ)
          (congrArg (fun p ↦ p.2.1) happ))) (congrArg (fun p ↦ p.2.2) happ) }
  have hcard1 := natCard_quadric_eq_pow_mul_rowSpaceQuadricCount hE_symm c
  have hcard2 : Nat.card {x : Fin m → F // x ⬝ᵥ (E *ᵥ x) + c = 0} =
      q ^ (m - 2 * t) *
        Nat.card {py : (F × F) × (Fin (2 * (t - 1)) → F) //
          py.1.1 ^ 2 - a * py.1.2 ^ 2 + sumT py.2 + c = 0} := by
    rw [Nat.card_congr hsub, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (m - 2 * t) → F),
      Fintype.card_fun, Fintype.card_fin, mul_comm]
  rw [hE_rank] at hcard1
  have hpow_nz : q ^ (m - 2 * t) ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
  have hcancel : rowSpaceQuadricCount E c =
      Nat.card {py : (F × F) × (Fin (2 * (t - 1)) → F) //
        py.1.1 ^ 2 - a * py.1.2 ^ 2 + sumT py.2 + c = 0} :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpow_nz) (hcard1.symm.trans hcard2)
  rw [hcancel, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S : Finset (Fin (2 * (t - 1)) → F) := Finset.univ.filter fun y ↦ sumT y + c = 0
  have hS : S.card = Nat.card {y : Fin (2 * (t - 1)) → F // sumT y + c = 0} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hconic0 : (Finset.univ.filter fun p : F × F ↦ p.1 ^ 2 - a * p.2 ^ 2 = 0).card = 1 := by
    have heq : (Finset.univ.filter fun p : F × F ↦ p.1 ^ 2 - a * p.2 ^ 2 = 0) = {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        have hy : y = 0 := by
          by_contra hy0
          apply ha
          refine ⟨x / y, ?_⟩
          have h1 : x ^ 2 = a * y ^ 2 := sub_eq_zero.mp h
          field_simp [hy0]
          linear_combination -h1
        have hx : x = 0 := by
          rw [hy, zero_pow (by decide), mul_zero, sub_zero] at h
          exact eq_zero_of_pow_eq_zero h
        exact ⟨hx, hy⟩
      · rintro ⟨rfl, rfl⟩
        ring
    rw [heq, Finset.card_singleton]
  have hcard_prod :
      (Finset.univ.filter fun py : (F × F) × (Fin (2 * (t - 1)) → F) ↦
          py.1.1 ^ 2 - a * py.1.2 ^ 2 + sumT py.2 + c = 0).card =
        ∑ y : Fin (2 * (t - 1)) → F,
          (Finset.univ.filter fun p : F × F ↦ p.1 ^ 2 - a * p.2 ^ 2 = -(sumT y + c)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun py _ ↦ ⟨py.2, py.1⟩) ?_ ?_ ?_
    · intro py hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [show py.1.1 ^ 2 - a * py.1.2 ^ 2 = -(sumT py.2 + c) by linear_combination hp]
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h
      rfl
    · rintro ⟨y, p⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
      exact ⟨(p, y), by simp [show p.1 ^ 2 - a * p.2 ^ 2 + sumT y + c = 0 by
        linear_combination h], rfl⟩
  have hfib : ∀ y : Fin (2 * (t - 1)) → F,
      (Finset.univ.filter fun p : F × F ↦ p.1 ^ 2 - a * p.2 ^ 2 = -(sumT y + c)).card =
        if y ∈ S then 1 else q + 1 := by
    intro y
    by_cases hy : y ∈ S
    · simp only [hy, ↓reduceIte]
      have hy0 : sumT y + c = 0 := (Finset.mem_filter.mp hy).2
      rw [hy0, neg_zero, hconic0]
    · simp only [hy, ↓reduceIte]
      have hy0 : -(sumT y + c) ≠ 0 := by
        intro h
        apply hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination -h⟩
      simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using
        card_conic_sub_mul_sq_eq ha hy0
  have hsum_split :
      (Finset.univ.filter fun py : (F × F) × (Fin (2 * (t - 1)) → F) ↦
          py.1.1 ^ 2 - a * py.1.2 ^ 2 + sumT py.2 + c = 0).card =
        S.card + (q + 1) * (q ^ (2 * (t - 1)) - S.card) := by
    rw [hcard_prod]
    simp_rw [hfib, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
    have hcomp : (Finset.univ.filter fun y : Fin (2 * (t - 1)) → F ↦ ¬ y ∈ S).card =
        q ^ (2 * (t - 1)) - S.card := by
      have htot : (Finset.univ.filter fun y : Fin (2 * (t - 1)) → F ↦ y ∈ S).card +
          (Finset.univ.filter fun y : Fin (2 * (t - 1)) → F ↦ ¬ y ∈ S).card =
          q ^ (2 * (t - 1)) := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin]
      have heq : (Finset.univ.filter fun y : Fin (2 * (t - 1)) → F ↦ y ∈ S) = S := by
        ext y; simp
      rw [heq] at htot
      omega
    have heq : (Finset.univ.filter fun y : Fin (2 * (t - 1)) → F ↦ y ∈ S) = S := by
      ext y; simp
    rw [heq, hcomp, mul_one, mul_comm (q ^ (2 * (t - 1)) - S.card)]
  rw [hsum_split, hS, card_hypSum_add_eq (t - 1) c]
  have hq_ge1 : 1 ≤ q := Fintype.card_pos
  by_cases ht_one : t = 1
  · subst ht_one
    simp only [Nat.sub_self, Nat.mul_zero, pow_zero, ↓reduceIte]
    by_cases hc : c = 0 <;> simp [hc, q]
  · have ht2' : 2 ≤ t := by omega
    have htm1 : t - 1 ≠ 0 := by omega
    simp only [htm1, ↓reduceIte]
    have hpow_le : ∀ n : ℕ, n ≤ 2 * (t - 1) → q ^ n ≤ q ^ (2 * (t - 1)) :=
      fun n hn ↦ Nat.pow_le_pow_right hq_ge1 hn
    have hmul_q1 : q * q ^ (2 * (t - 1) - 1) = q ^ (2 * (t - 1)) := by
      conv_rhs => rw [show 2 * (t - 1) = (2 * (t - 1) - 1) + 1 by omega, pow_succ, mul_comm]
    have hmul_q2 : q * q ^ (2 * (t - 1)) = q ^ (2 * t - 1) := by
      conv_rhs => rw [show 2 * t - 1 = 2 * (t - 1) + 1 by omega, pow_succ, mul_comm]
    have hmul_q3 : q * q ^ (t - 1) = q ^ t := by
      conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
    have hmul_q4 : q * q ^ (t - 1 - 1) = q ^ (t - 1) := by
      conv_rhs => rw [show t - 1 = (t - 1 - 1) + 1 by omega, pow_succ, mul_comm]
    have z1 : (q : ℤ) * (q : ℤ) ^ (2 * (t - 1) - 1) = (q : ℤ) ^ (2 * (t - 1)) := by
      exact_mod_cast hmul_q1
    have z2 : (q : ℤ) * (q : ℤ) ^ (2 * (t - 1)) = (q : ℤ) ^ (2 * t - 1) := by
      exact_mod_cast hmul_q2
    have z4 : (q : ℤ) * (q : ℤ) ^ (t - 1 - 1) = (q : ℤ) ^ (t - 1) := by
      exact_mod_cast hmul_q4
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]
      have ha1 : q ^ (t - 1 - 1) ≤ q ^ (2 * (t - 1) - 1) + q ^ (t - 1) := by
        have : q ^ (t - 1 - 1) ≤ q ^ (t - 1) := Nat.pow_le_pow_right hq_ge1 (by omega)
        omega
      have ha2 : q ^ (2 * (t - 1) - 1) + q ^ (t - 1) - q ^ (t - 1 - 1) ≤ q ^ (2 * (t - 1)) := by
        have hsum_le : q ^ (2 * (t - 1) - 1) + q ^ (t - 1) ≤
            q ^ (2 * (t - 1)) + q ^ (t - 1 - 1) := by
          have : q ^ (2 * (t - 1) - 1) ≤ q ^ (2 * (t - 1)) := by
            apply hpow_le; omega
          have : q ^ (t - 1) ≤ q ^ (2 * (t - 1)) := by
            apply hpow_le; omega
          by_cases hq2 : q = 1
          · simp [hq2]
          · have hq3 : 2 ≤ q := by omega
            have h1 : 2 * q ^ (2 * (t - 1) - 1) ≤ q ^ (2 * (t - 1)) := by
              rw [← hmul_q1]; exact Nat.mul_le_mul_right _ hq3
            have h2 : q ^ (t - 1) ≤ q ^ (2 * (t - 1) - 1) := Nat.pow_le_pow_right hq_ge1 (by omega)
            omega
        omega
      have ha3 : q ^ t ≤ q ^ (2 * t - 1) := Nat.pow_le_pow_right hq_ge1 (by omega)
      change (q ^ (2 * (t - 1) - 1) + q ^ (t - 1) - q ^ (t - 1 - 1)) +
          (q + 1) * (q ^ (2 * (t - 1)) -
            (q ^ (2 * (t - 1) - 1) + q ^ (t - 1) - q ^ (t - 1 - 1))) =
        q ^ (2 * t - 1) - q ^ t + q ^ (t - 1)
      zify [hq_ge1, ha1, ha2, ha3]
      have z3 : (q : ℤ) * (q : ℤ) ^ (t - 1) = (q : ℤ) ^ t := by exact_mod_cast hmul_q3
      linear_combination -z1 + z2 - z3 + z4
    · simp only [hc, ↓reduceIte]
      have hb1 : q ^ (t - 1 - 1) ≤ q ^ (2 * (t - 1) - 1) :=
        Nat.pow_le_pow_right hq_ge1 (by omega)
      have hb2 : q ^ (2 * (t - 1) - 1) - q ^ (t - 1 - 1) ≤ q ^ (2 * (t - 1)) := by
        have : q ^ (2 * (t - 1) - 1) ≤ q ^ (2 * (t - 1)) := hpow_le _ (by omega)
        omega
      change (q ^ (2 * (t - 1) - 1) - q ^ (t - 1 - 1)) +
          (q + 1) * (q ^ (2 * (t - 1)) - (q ^ (2 * (t - 1) - 1) - q ^ (t - 1 - 1))) =
        q ^ (2 * t - 1) + q ^ (t - 1)
      zify [hq_ge1, hb1, hb2]
      linear_combination -z1 + z2 + z4

/-- Closed form for `rowSpaceQuadricCount` on an elliptic symmetric matrix over an odd finite
field. -/
theorem rowSpaceQuadricCount_of_isElliptic [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {m : ℕ} {B : Matrix (Fin m) (Fin m) F} (hB : IsEllipticSymm B)
    (c : F) :
    rowSpaceQuadricCount B c =
      if c = 0 then
        Fintype.card F ^ (B.rank - 1) - Fintype.card F ^ (B.rank / 2) +
          Fintype.card F ^ (B.rank / 2 - 1)
      else Fintype.card F ^ (B.rank - 1) + Fintype.card F ^ (B.rank / 2 - 1) := by
  obtain ⟨a, ha⟩ := exists_not_isSquare (F := F)
  obtain ⟨P, hP, hcongr⟩ := hB.exists_isUnit_congr_standardElliptic ha
  rcases hB.even_rank with ⟨t, ht⟩
  have hrank : B.rank = 2 * t := by omega
  have hdiv : B.rank / 2 = t := by omega
  have ht1 : 1 ≤ t := by have := hB.rank_ne_zero; omega
  have ht2 : 2 * t ≤ m := by
    have : B.rank ≤ m := by simpa using B.rank_le_width
    omega
  rw [← rowSpaceQuadricCount_congr hP c, hcongr, hdiv, hrank,
    rowSpaceQuadricCount_standardElliptic ht1 ht2 ha]

private lemma rowSpaceQuadricCount_standardParabolic [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {m t : ℕ} (ht : 2 * t + 1 ≤ m) {d : F} (hd : d ≠ 0) (c : F)
    [Decidable (IsSquare (-c / d))] :
    rowSpaceQuadricCount (standardParabolicMatrix (F := F) m t d) c =
      if c = 0 then Fintype.card F ^ (2 * t)
      else if IsSquare (-c / d) then Fintype.card F ^ (2 * t) + Fintype.card F ^ t
      else Fintype.card F ^ (2 * t) - Fintype.card F ^ t := by
  let Pmat := standardParabolicMatrix (F := F) m t d
  have hP_symm : Pmat.IsSymm := isSymm_standardParabolicMatrix m t d
  have hP_rank : Pmat.rank = 2 * t + 1 := rank_standardParabolicMatrix ht hd
  let q := Fintype.card F
  let e : (Fin m → F) ≃ F × (Fin (2 * t) → F) × (Fin (m - (2 * t + 1)) → F) :=
    { toFun := fun x ↦
        (x ⟨0, by omega⟩,
          fun i ↦ x ⟨1 + i.1, by omega⟩,
          fun j ↦ x ⟨2 * t + 1 + j.1, by omega⟩)
      invFun := fun p i ↦
        if h0 : (i : ℕ) = 0 then p.1
        else if h : (i : ℕ) < 2 * t + 1 then p.2.1 ⟨i.1 - 1, by omega⟩
        else p.2.2 ⟨i.1 - (2 * t + 1), by omega⟩
      left_inv := fun x ↦ by
        ext i; dsimp
        split_ifs with h0 h1
        · congr 1; exact Fin.ext h0.symm
        · congr 1; exact Fin.ext (by dsimp; omega)
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨x₀, y, z⟩ ↦ by
        ext i
        · simp
        · dsimp
          have hi := i.isLt
          split_ifs <;> try omega
          congr 1; exact Fin.ext (by dsimp; omega)
        · dsimp
          split_ifs <;> try omega
          congr 1; exact Fin.ext (by dsimp; omega) }
  let sumT : (Fin (2 * t) → F) → F := fun y ↦
    ∑ k : Fin t, y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩
  have hsub : {x : Fin m → F // x ⬝ᵥ (Pmat *ᵥ x) + c = 0} ≃
      {xy : F × (Fin (2 * t) → F) // d * xy.1 ^ 2 + sumT xy.2 + c = 0} ×
        (Fin (m - (2 * t + 1)) → F) :=
    { toFun := fun x ↦
        (⟨((e x.1).1, (e x.1).2.1), by
          have hx := x.2
          rw [dotProduct_standardParabolicMatrix_mulVec ht] at hx
          have hshift : (∑ k : Fin t,
                x.1 ⟨2 * k.1 + 1, by omega⟩ * x.1 ⟨2 * k.1 + 2, by omega⟩) =
              sumT (e x.1).2.1 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp [e, sumT]
            have h0 : (⟨1 + 2 * k.1, by omega⟩ : Fin m) = ⟨2 * k.1 + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have h1 : (⟨1 + (2 * k.1 + 1), by omega⟩ : Fin m) = ⟨2 * k.1 + 2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [h0, h1]
          simpa [e, hshift, add_assoc] using hx⟩, (e x.1).2.2)
      invFun := fun qx ↦
        ⟨e.symm (qx.1.1.1, qx.1.1.2, qx.2), by
          rw [dotProduct_standardParabolicMatrix_mulVec ht]
          have happ := e.apply_symm_apply (qx.1.1.1, qx.1.1.2, qx.2)
          let T := F × (Fin (2 * t) → F) × (Fin (m - (2 * t + 1)) → F)
          have h0 : e.symm (qx.1.1.1, qx.1.1.2, qx.2) ⟨0, by omega⟩ = qx.1.1.1 :=
            congrArg (fun p : T ↦ p.1) happ
          have htail : ∀ i : Fin (2 * t),
              e.symm (qx.1.1.1, qx.1.1.2, qx.2) ⟨1 + i.1, by omega⟩ = qx.1.1.2 i := fun i ↦
            congrFun (congrArg (fun p : T ↦ p.2.1) happ) i
          have hsum : (∑ k : Fin t,
                e.symm (qx.1.1.1, qx.1.1.2, qx.2) ⟨2 * k.1 + 1, by omega⟩ *
                e.symm (qx.1.1.1, qx.1.1.2, qx.2) ⟨2 * k.1 + 2, by omega⟩) =
              sumT qx.1.1.2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have ha0' : (⟨2 * k.1 + 1, by omega⟩ : Fin m) = ⟨1 + 2 * k.1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have ha1' : (⟨2 * k.1 + 2, by omega⟩ : Fin m) = ⟨1 + (2 * k.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [ha0', ha1', htail ⟨2 * k.1, by omega⟩, htail ⟨2 * k.1 + 1, by omega⟩]
          rw [h0, hsum]
          simpa [add_assoc] using qx.1.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun ⟨qx, z⟩ ↦ by
        have happ := e.apply_symm_apply (qx.1.1, qx.1.2, z)
        exact Prod.ext (Subtype.ext (Prod.ext (congrArg (fun p ↦ p.1) happ)
          (congrArg (fun p ↦ p.2.1) happ))) (congrArg (fun p ↦ p.2.2) happ) }
  have hcard1 := natCard_quadric_eq_pow_mul_rowSpaceQuadricCount hP_symm c
  have hcard2 : Nat.card {x : Fin m → F // x ⬝ᵥ (Pmat *ᵥ x) + c = 0} =
      q ^ (m - (2 * t + 1)) *
        Nat.card {xy : F × (Fin (2 * t) → F) // d * xy.1 ^ 2 + sumT xy.2 + c = 0} := by
    rw [Nat.card_congr hsub, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Fin (m - (2 * t + 1)) → F), Fintype.card_fun,
      Fintype.card_fin, mul_comm]
  rw [hP_rank] at hcard1
  have hpow_nz : q ^ (m - (2 * t + 1)) ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
  have hcancel : rowSpaceQuadricCount Pmat c =
      Nat.card {xy : F × (Fin (2 * t) → F) // d * xy.1 ^ 2 + sumT xy.2 + c = 0} :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpow_nz) (hcard1.symm.trans hcard2)
  rw [hcancel, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_prod :
      (Finset.univ.filter fun xy : F × (Fin (2 * t) → F) ↦
          d * xy.1 ^ 2 + sumT xy.2 + c = 0).card =
        ∑ x₀ : F, (Finset.univ.filter fun y : Fin (2 * t) → F ↦
          sumT y + (d * x₀ ^ 2 + c) = 0).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun xy _ ↦ ⟨xy.1, xy.2⟩) ?_ ?_ ?_
    · intro xy hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [show sumT xy.2 + (d * xy.1 ^ 2 + c) = 0 by linear_combination hp]
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h
      rfl
    · rintro ⟨x₀, y⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
      exact ⟨(x₀, y), by simp [show d * x₀ ^ 2 + sumT y + c = 0 by linear_combination h], rfl⟩
  let S0 : ℕ := if t = 0 then 1 else q ^ (2 * t - 1) + q ^ t - q ^ (t - 1)
  let Snz : ℕ := if t = 0 then 0 else q ^ (2 * t - 1) - q ^ (t - 1)
  have hfib : ∀ x₀ : F,
      (Finset.univ.filter fun y : Fin (2 * t) → F ↦ sumT y + (d * x₀ ^ 2 + c) = 0).card =
        if d * x₀ ^ 2 + c = 0 then S0 else Snz := by
    intro x₀
    have hcard_y : (Finset.univ.filter fun y : Fin (2 * t) → F ↦
          sumT y + (d * x₀ ^ 2 + c) = 0).card =
        Nat.card {y : Fin (2 * t) → F // sumT y + (d * x₀ ^ 2 + c) = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_y, card_hypSum_add_eq t (d * x₀ ^ 2 + c)]
    by_cases ht0 : t = 0 <;> by_cases hx : d * x₀ ^ 2 + c = 0 <;>
      simp [ht0, hx, S0, Snz, q]
  let Z : Finset F := Finset.univ.filter fun x₀ : F ↦ d * x₀ ^ 2 + c = 0
  have hsum_split : (∑ x₀ : F,
        (Finset.univ.filter fun y : Fin (2 * t) → F ↦ sumT y + (d * x₀ ^ 2 + c) = 0).card) =
      S0 * Z.card + Snz * (q - Z.card) := by
    simp_rw [hfib, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
    have heq : (Finset.univ.filter fun x₀ : F ↦ d * x₀ ^ 2 + c = 0) = Z := rfl
    have hcomp : (Finset.univ.filter fun x₀ : F ↦ ¬ d * x₀ ^ 2 + c = 0).card = q - Z.card := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun x₀ : F ↦ d * x₀ ^ 2 + c = 0)
      rw [Finset.card_univ] at htot
      change Z.card + _ = q at htot
      omega
    rw [heq, hcomp, mul_comm Z.card S0, mul_comm (q - Z.card) Snz]
  have hq_ge1 : 1 ≤ q := Fintype.card_pos
  have hcalc_t : ∀ k : ℕ, k ≤ q →
      S0 * k + Snz * (q - k) =
        if k = 1 then q ^ (2 * t)
        else if k = 2 then q ^ (2 * t) + q ^ t
        else if k = 0 then q ^ (2 * t) - q ^ t
        else S0 * k + Snz * (q - k) := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      simp only [↓reduceIte, mul_one]
      by_cases ht0 : t = 0
      · subst ht0; simp [S0, Snz]
      · simp only [ht0, ↓reduceIte, S0, Snz]
        have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        have hp1 : q ^ (t - 1) ≤ q ^ (2 * t - 1) + q ^ t := by
          have : q ^ (t - 1) ≤ q ^ t := Nat.pow_le_pow_right hq_ge1 (by omega)
          omega
        have hp2 : q ^ (t - 1) ≤ q ^ (2 * t - 1) := Nat.pow_le_pow_right hq_ge1 (by omega)
        zify [hk, hp1, hp2]
        have hm1 : (q : ℤ) * (q : ℤ) ^ (2 * t - 1) = (q : ℤ) ^ (2 * t) := by
          exact_mod_cast (show q * q ^ (2 * t - 1) = q ^ (2 * t) by
            conv_rhs => rw [show 2 * t = (2 * t - 1) + 1 by omega, pow_succ, mul_comm])
        have hm2 : (q : ℤ) * (q : ℤ) ^ (t - 1) = (q : ℤ) ^ t := by
          exact_mod_cast (show q * q ^ (t - 1) = q ^ t by
            conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm])
        linear_combination hm1 - hm2
    · by_cases hk2 : k = 2
      · subst hk2
        simp only [hk1, ↓reduceIte]
        by_cases ht0 : t = 0
        · subst ht0; simp [S0, Snz]
        · simp only [ht0, ↓reduceIte, S0, Snz]
          have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
          have hp1 : q ^ (t - 1) ≤ q ^ (2 * t - 1) + q ^ t := by
            have : q ^ (t - 1) ≤ q ^ t := Nat.pow_le_pow_right hq_ge1 (by omega)
            omega
          have hp2 : q ^ (t - 1) ≤ q ^ (2 * t - 1) := Nat.pow_le_pow_right hq_ge1 (by omega)
          zify [hk, hp1, hp2]
          have hm1 : (q : ℤ) * (q : ℤ) ^ (2 * t - 1) = (q : ℤ) ^ (2 * t) := by
            exact_mod_cast (show q * q ^ (2 * t - 1) = q ^ (2 * t) by
              conv_rhs => rw [show 2 * t = (2 * t - 1) + 1 by omega, pow_succ, mul_comm])
          have hm2 : (q : ℤ) * (q : ℤ) ^ (t - 1) = (q : ℤ) ^ t := by
            exact_mod_cast (show q * q ^ (t - 1) = q ^ t by
              conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm])
          linear_combination hm1 - hm2
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [hk1, hk2, ↓reduceIte, mul_zero, Nat.sub_zero, zero_add]
          by_cases ht0 : t = 0
          · subst ht0; simp [Snz]
          · simp only [ht0, ↓reduceIte, Snz]
            have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
            have hp2 : q ^ (t - 1) ≤ q ^ (2 * t - 1) := Nat.pow_le_pow_right hq_ge1 (by omega)
            have hp3 : q ^ t ≤ q ^ (2 * t) := Nat.pow_le_pow_right hq_ge1 (by omega)
            zify [hp2, hp3]
            have hm1 : (q : ℤ) * (q : ℤ) ^ (2 * t - 1) = (q : ℤ) ^ (2 * t) := by
              exact_mod_cast (show q * q ^ (2 * t - 1) = q ^ (2 * t) by
                conv_rhs => rw [show 2 * t = (2 * t - 1) + 1 by omega, pow_succ, mul_comm])
            have hm2 : (q : ℤ) * (q : ℤ) ^ (t - 1) = (q : ℤ) ^ t := by
              exact_mod_cast (show q * q ^ (t - 1) = q ^ t by
                conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm])
            linear_combination hm1 - hm2
        · simp [hk1, hk2, hk0]
  have hZle : Z.card ≤ q := by simpa [q] using Finset.card_le_univ Z
  rw [hcard_prod, hsum_split, hcalc_t Z.card hZle]
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte]
    have hZ1 : Z = {0} := by
      ext x₀
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, add_zero, mul_eq_zero, hd,
        false_or, sq_eq_zero_iff, Finset.mem_singleton]
    have hZc : Z.card = 1 := by rw [hZ1, Finset.card_singleton]
    simp [hZc, q]
  · simp only [hc, ↓reduceIte]
    by_cases hsq : IsSquare (-c / d)
    · simp only [hsq, ↓reduceIte]
      obtain ⟨w, hw⟩ := hsq
      have hw0 : w ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hw
        exact (div_ne_zero (neg_ne_zero.mpr hc) hd) hw
      have hw_ne : w ≠ -w := by
        intro h
        have h2 : (2 : F) * w = 0 := by linear_combination h
        exact hw0 ((mul_eq_zero.mp h2).resolve_left (Invertible.ne_zero 2))
      have hZ2 : Z = {w, -w} := by
        ext x₀
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have hxsq : x₀ ^ 2 = w ^ 2 := by
            have h1 : x₀ ^ 2 = -c / d := by
              field_simp [hd]
              linear_combination hx
            rw [h1, hw, pow_two]
          exact sq_eq_sq_iff_eq_or_eq_neg.mp hxsq
        · rintro (hx | hx)
          · rw [hx]
            have h1 : w * w = -c / d := hw.symm
            field_simp [hd] at h1
            linear_combination h1
          · rw [hx]
            have h1 : (-w) * (-w) = -c / d := by rw [hw]; ring
            field_simp [hd] at h1
            linear_combination h1
      have hZc : Z.card = 2 := by rw [hZ2, Finset.card_pair hw_ne]
      have h2ne1 : (2 : ℕ) ≠ 1 := by decide
      simp [hZc, h2ne1, q]
    · simp only [hsq, ↓reduceIte]
      have hZ0 : Z = ∅ := by
        ext x₀
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hx
        apply hsq
        refine ⟨x₀, ?_⟩
        field_simp [hd]
        linear_combination -hx
      have hZc : Z.card = 0 := by rw [hZ0, Finset.card_empty]
      simp [hZc, q]

/-- Closed form for `rowSpaceQuadricCount B 0` (`\lambda_B`) on a parabolic symmetric matrix over
an odd finite field. -/
theorem rowSpaceQuadricCount_of_isParabolic_zero [Field F] [Fintype F] [Invertible (2 : F)]
    {m : ℕ} {B : Matrix (Fin m) (Fin m) F} (hB : IsParabolicSymm B) :
    rowSpaceQuadricCount B 0 = Fintype.card F ^ (B.rank - 1) := by
  classical
  obtain ⟨P, d, hd, hP, hcongr⟩ := hB.exists_isUnit_congr_standardParabolic
  rcases hB.odd_rank with ⟨t, ht⟩
  have hdiv : B.rank / 2 = t := by omega
  have h2t : 2 * t + 1 ≤ m := by
    have : B.rank ≤ m := by simpa using B.rank_le_width
    omega
  rw [← rowSpaceQuadricCount_congr hP 0, hcongr, hdiv,
    rowSpaceQuadricCount_standardParabolic h2t hd 0]
  simp [ht]

/-- Closed form for `rowSpaceQuadricCount B c` (`\gamma_c(B)`) on a parabolic symmetric matrix
reduced to `standardParabolicMatrix m (B.rank / 2) d` when `-c / d` is a square (`c ≠ 0`). -/
theorem rowSpaceQuadricCount_of_isParabolic_of_isSquare [Field F] [Fintype F]
    [Invertible (2 : F)] {m : ℕ} {B P : Matrix (Fin m) (Fin m) F} {d c : F}
    (hB : IsParabolicSymm B) (hd : d ≠ 0) (hc : c ≠ 0) (hP : IsUnit P)
    (hcongr : Pᵀ * B * P = standardParabolicMatrix m (B.rank / 2) d)
    (hsq : IsSquare (-c / d)) :
    rowSpaceQuadricCount B c = Fintype.card F ^ (B.rank - 1) + Fintype.card F ^ (B.rank / 2) := by
  classical
  rcases hB.odd_rank with ⟨t, ht⟩
  have hdiv : B.rank / 2 = t := by omega
  have h2t : 2 * t + 1 ≤ m := by
    have : B.rank ≤ m := by simpa using B.rank_le_width
    omega
  rw [← rowSpaceQuadricCount_congr hP c, hcongr, hdiv,
    rowSpaceQuadricCount_standardParabolic h2t hd c]
  simp [hc, hsq, ht]

/-- Closed form for `rowSpaceQuadricCount B c` (`\gamma_c(B)`) on a parabolic symmetric matrix
reduced to `standardParabolicMatrix m (B.rank / 2) d` when `-c / d` is a nonsquare (`c ≠ 0`). -/
theorem rowSpaceQuadricCount_of_isParabolic_of_not_isSquare [Field F] [Fintype F]
    [Invertible (2 : F)] {m : ℕ} {B P : Matrix (Fin m) (Fin m) F} {d c : F}
    (hB : IsParabolicSymm B) (hd : d ≠ 0) (hc : c ≠ 0) (hP : IsUnit P)
    (hcongr : Pᵀ * B * P = standardParabolicMatrix m (B.rank / 2) d)
    (hnsq : ¬ IsSquare (-c / d)) :
    rowSpaceQuadricCount B c = Fintype.card F ^ (B.rank - 1) - Fintype.card F ^ (B.rank / 2) := by
  classical
  rcases hB.odd_rank with ⟨t, ht⟩
  have hdiv : B.rank / 2 = t := by omega
  have h2t : 2 * t + 1 ≤ m := by
    have : B.rank ≤ m := by simpa using B.rank_le_width
    omega
  rw [← rowSpaceQuadricCount_congr hP c, hcongr, hdiv,
    rowSpaceQuadricCount_standardParabolic h2t hd c]
  simp [hc, hnsq, ht]

end RowSpaceQuadricCount

section QuadraticCharacter

variable {F : Type*}

/-- Legendre quadratic character on a field: `0` at `0`, `1` on nonzero squares, and `-1` on
non-squares. -/
noncomputable def qChar (F : Type*) [Field F] (x : F) : ℤ := by
  classical
  exact if x = 0 then 0 else if IsSquare x then 1 else -1

@[simp]
theorem qChar_zero [Field F] : qChar F 0 = 0 := by
  classical
  simp [qChar]

@[simp]
theorem qChar_one [Field F] : qChar F 1 = 1 := by
  classical
  simp [qChar]

/-- Characterization of `qChar F x = 1` on nonzero squares. -/
theorem qChar_of_isSquare [Field F] {x : F} (hx : x ≠ 0) (h : IsSquare x) :
    qChar F x = 1 := by
  classical
  simp [qChar, hx, h]

/-- Characterization of `qChar F x = -1` on nonsquares. -/
theorem qChar_of_not_isSquare [Field F] {x : F} (h : ¬ IsSquare x) :
    qChar F x = -1 := by
  classical
  have hx : x ≠ 0 := fun h0 ↦ h (h0 ▸ IsSquare.zero)
  simp [qChar, hx, h]

/-- Multiplicativity of `qChar` over an odd finite field. -/
theorem qChar_mul [Field F] [Finite F] [Invertible (2 : F)] (x y : F) :
    qChar F (x * y) = qChar F x * qChar F y := by
  classical
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  by_cases hsx : IsSquare x <;> by_cases hsy : IsSquare y
  · have hsxy : IsSquare (x * y) :=
      (isSquare_mul_iff_of_ne_zero hx hy).mpr (iff_of_true hsx hsy)
    simp [qChar_of_isSquare hx hsx, qChar_of_isSquare hy hsy, qChar_of_isSquare hxy hsxy]
  · have hnsxy : ¬ IsSquare (x * y) := by
      rw [isSquare_mul_iff_of_ne_zero hx hy]
      exact fun h ↦ hsy (h.mp hsx)
    simp [qChar_of_isSquare hx hsx, qChar_of_not_isSquare hsy, qChar_of_not_isSquare hnsxy]
  · have hnsxy : ¬ IsSquare (x * y) := by
      rw [isSquare_mul_iff_of_ne_zero hx hy]
      exact fun h ↦ hsx (h.mpr hsy)
    simp [qChar_of_not_isSquare hsx, qChar_of_isSquare hy hsy, qChar_of_not_isSquare hnsxy]
  · have hsxy : IsSquare (x * y) :=
      (isSquare_mul_iff_of_ne_zero hx hy).mpr (iff_of_false hsx hsy)
    simp [qChar_of_not_isSquare hsx, qChar_of_not_isSquare hsy, qChar_of_isSquare hxy hsxy]

/-- `qChar F x⁻¹ = qChar F x` over any field. -/
theorem qChar_inv [Field F] (x : F) :
    qChar F x⁻¹ = qChar F x := by
  classical
  by_cases hx : x = 0
  · subst hx; simp
  have hxinv : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hsq : IsSquare x⁻¹ ↔ IsSquare x := by
    constructor
    · rintro ⟨w, hw⟩; refine ⟨w⁻¹, ?_⟩
      have hw1 : x⁻¹ = w * w := hw
      have hw0 : w ≠ 0 := fun h ↦ hxinv (by rw [hw1, h, mul_zero])
      calc
        x = (x⁻¹)⁻¹ := (inv_inv x).symm
        _ = (w * w)⁻¹ := by rw [hw1]
        _ = w⁻¹ * w⁻¹ := by field_simp [hw0]
    · rintro ⟨w, hw⟩; refine ⟨w⁻¹, ?_⟩
      have hw1 : x = w * w := hw
      have hw0 : w ≠ 0 := fun h ↦ hx (by rw [hw1, h, mul_zero])
      calc
        x⁻¹ = (w * w)⁻¹ := by rw [hw1]
        _ = w⁻¹ * w⁻¹ := by field_simp [hw0]
  by_cases hs : IsSquare x
  · rw [qChar_of_isSquare hx hs, qChar_of_isSquare hxinv (hsq.mpr hs)]
  · rw [qChar_of_not_isSquare hs, qChar_of_not_isSquare (fun h ↦ hs (hsq.mp h))]

/-- Over an odd finite field, `∑ x : F, qChar F x = 0`. -/
theorem sum_qChar [Field F] [Fintype F] [Invertible (2 : F)] :
    ∑ x : F, qChar F x = 0 := by
  classical
  have hsplit : (∑ x : F, qChar F x) =
      (Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ IsSquare x).card • (1 : ℤ) +
        (Finset.univ.filter fun x : F ↦ ¬ IsSquare x).card • (-1 : ℤ) := by
    have hfun : ∀ x : F, qChar F x =
        (if x ≠ 0 ∧ IsSquare x then (1 : ℤ) else 0) +
          (if ¬ IsSquare x then (-1 : ℤ) else 0) := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp [IsSquare.zero]
      · by_cases hsq : IsSquare x
        · simp [qChar_of_isSquare hx hsq, hx, hsq]
        · simp [qChar_of_not_isSquare hsq, hsq]
    simp_rw [hfun, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const]
  have h1 : (Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ IsSquare x).card =
      (Fintype.card F - 1) / 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using natCard_ne_zero_isSquare (F := F)
  have h2 : (Finset.univ.filter fun x : F ↦ ¬ IsSquare x).card =
      (Fintype.card F - 1) / 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using natCard_not_isSquare (F := F)
  rw [hsplit, h1, h2]
  simp

/-- Jacobsthal difference identity: for `α ≠ 0` in an odd finite field,
`∑ x : F, qChar F x * qChar F (x + α) = -1`. -/
theorem sum_qChar_mul_qChar_add_ne_zero [Field F] [Fintype F] [Invertible (2 : F)]
    {α : F} (hα : α ≠ 0) :
    ∑ x : F, qChar F x * qChar F (x + α) = -1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), qChar_zero, zero_mul,
    zero_add]
  have hterm : ∀ x : F, x ≠ 0 →
      qChar F x * qChar F (x + α) = qChar F (1 + α * x⁻¹) := by
    intro x hx
    rw [← qChar_inv x, ← qChar_mul x⁻¹ (x + α)]
    congr 1
    field_simp [hx]
  have heq : (∑ x ∈ Finset.univ.erase (0 : F), qChar F x * qChar F (x + α)) =
      ∑ x ∈ Finset.univ.erase (0 : F), qChar F (1 + α * x⁻¹) := by
    refine Finset.sum_congr rfl fun x hx ↦ hterm x (Finset.mem_erase.mp hx).1
  rw [heq]
  have hbij : (∑ x ∈ Finset.univ.erase (0 : F), qChar F (1 + α * x⁻¹)) =
      ∑ u ∈ Finset.univ.erase (1 : F), qChar F u := by
    refine Finset.sum_bij (fun x _ ↦ 1 + α * x⁻¹) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h1
      have hmul : α * x⁻¹ = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hmul with h | h
      · exact hα h
      · exact inv_ne_zero hx0 h
    · intro x₁ hx₁ x₂ hx₂ h12
      have hx₁0 : x₁ ≠ 0 := (Finset.mem_erase.mp hx₁).1
      have hx₂0 : x₂ ≠ 0 := (Finset.mem_erase.mp hx₂).1
      have hinv : x₁⁻¹ = x₂⁻¹ := by
        apply mul_left_cancel₀ hα
        linear_combination h12
      exact inv_injective hinv
    · intro u hu
      have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
      have hu0 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
      refine ⟨α * (u - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hα (inv_ne_zero hu0),
        Finset.mem_univ _⟩, ?_⟩
      field_simp [hα, hu0]
      ring
  rw [hbij]
  have hfull := Finset.add_sum_erase Finset.univ (qChar F) (Finset.mem_univ (1 : F))
  rw [sum_qChar, qChar_one] at hfull
  linear_combination hfull

end QuadraticCharacter

end Matrix
