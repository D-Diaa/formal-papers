/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.IntegerProgramming.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polyhedral Lifting for Interval-Bounded Variables and Conic Scaling

This module formalizes two general polyhedral lifting principles in real vector spaces and their
mixed-integer and rational polyhedrality specializations, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Interval-bounded variable lift (`PaperLib.Optimization.intervalLiftSet`)**: for `P : Set E`
   and linear maps `C D : E →ₗ[ℝ] (k → ℝ)` with `∀ x ∈ P, C x ≤ D x`, proves convexity,
   extreme-point characterization and projection, convex-hull lifting, `mixedIntegerHull` /
   `integerHull` / `Matrix k n ℝ` / graph-and-affine (`C = D`, `y = C x + c`) specializations,
   `prodSumEquiv` invariance, and `TauCeti.IsRationalPolyhedron` preservation.
2. **Conic right-hand-side scaling lift (`PaperLib.Optimization.conicScaleLiftSet`)**: for a
   convex cone `K : Set E` and nonempty `L : ι → Module.Dual ℝ E` with `0 ≤ L j x` and
   `(∀ j, L j x ≤ 0) → x = 0` on `K`, proves `0 ≤ p.2 ≤ 1`, extreme-point characterization
   (`(0, 0)` and `(x, 1)` for extreme points `x` of `unitSlice K L`), convex-hull lifting,
   `mixedIntegerHull` / `integerHull` invariance under `prodScalarSumEquiv`, and
   `TauCeti.IsRationalPolyhedron` preservation.
3. **Non-vacuity and sharpness witnesses on `Fin 2 → ℝ`**: positive witnesses and sharpness
   counterexamples when `∀ x ∈ P, C x ≤ D x`, `∀ x ∈ K, ∀ j, 0 ≤ L j x`, or
   `∀ x ∈ K, (∀ j, L j x ≤ 0) → x = 0` fails.

## Main definitions

- `PaperLib.Optimization.prodSumEquiv`, `PaperLib.Optimization.prodScalarSumEquiv`: coordinate-sum
  linear equivalences `(n → ℝ) × (k → ℝ) ≃ₗ[ℝ] ((n ⊕ k) → ℝ)` and
  `(n → ℝ) × ℝ ≃ₗ[ℝ] ((n ⊕ Unit) → ℝ)`.
- `PaperLib.Optimization.intervalLiftSet`: interval-bounded variable lift
  `{p : E × (k → ℝ) | p.1 ∈ P ∧ C p.1 ≤ p.2 ∧ p.2 ≤ D p.1}`.
- `PaperLib.Optimization.unitSlice`: unit slice `{x ∈ K | ∀ j, L j x ≤ 1}` of `K`.
- `PaperLib.Optimization.conicScaleLiftSet`: conic right-hand-side scaling lift
  `{p : E × ℝ | p.1 ∈ K ∧ (∀ j, L j p.1 ≤ p.2) ∧ p.2 ≤ 1}`.

## Main results

- `PaperLib.Optimization.convex_intervalLiftSet`,
  `PaperLib.Optimization.mem_extremePoints_intervalLiftSet_iff`,
  `PaperLib.Optimization.fst_mem_extremePoints_of_mem_extremePoints_intervalLiftSet`,
  `PaperLib.Optimization.fst_image_extremePoints_intervalLiftSet`,
  `PaperLib.Optimization.intervalLiftSet_eq_convexHull`,
  `PaperLib.Optimization.setOf_snd_eq_add_eq_convexHull`,
  `PaperLib.Optimization.mixedIntegerHull_image_prodSumEquiv_intervalLiftSet`,
  `PaperLib.Optimization.isRationalPolyhedron_image_prodSumEquiv_intervalLiftSet`: extreme-point
  characterization, convex-hull lifting, mixed-integer hull commutation, and rational polyhedrality
  for interval-bounded and affine-graph lifts.
- `PaperLib.Optimization.convex_conicScaleLiftSet`,
  `PaperLib.Optimization.zero_le_snd_and_snd_le_one_of_mem_conicScaleLiftSet`,
  `PaperLib.Optimization.mem_extremePoints_conicScaleLiftSet_iff`,
  `PaperLib.Optimization.conicScaleLiftSet_eq_convexHull`,
  `PaperLib.Optimization.mixedIntegerHull_image_prodScalarSumEquiv_conicScaleLiftSet`,
  `PaperLib.Optimization.integerHull_image_prodScalarSumEquiv_conicScaleLiftSet`,
  `PaperLib.Optimization.isRationalPolyhedron_image_prodScalarSumEquiv_conicScaleLiftSet`: scalar
  bounds, extreme-point characterization, convex-hull lifting, mixed-integer/integer hull
  commutation, and rational polyhedrality for conic right-hand-side scaling lifts.

## References

- E. Balas, *Disjunctive programming: Properties of the convex hull of feasible points*,
  Discrete Appl. Math. **89** (1998), no. 1–3, 3–44, `doi:10.1016/s0166-218x(98)00136-x`.
- E. Balas, *Disjunctive Programming*, Springer International Publishing, 2018,
  `doi:10.1007/978-3-030-00148-3`.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer International
  Publishing, 2014, `doi:10.1007/978-3-319-11008-0`.
- G. M. Ziegler, *Lectures on Polytopes*, Springer New York, 1995,
  `doi:10.1007/978-1-4613-8431-1`.
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

private lemma eq_of_combo_le {a b x y u : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : x ≤ u) (hy : y ≤ u) (hmix : a * x + b * y = u) : x = u ∧ y = u := by
  have hsum : a * (u - x) + b * (u - y) = 0 := by
    calc a * (u - x) + b * (u - y) = (a + b) * u - (a * x + b * y) := by ring
      _ = 0 := by rw [hab, one_mul, hmix, sub_self]
  have ht := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hx))
    (mul_nonneg hb.le (sub_nonneg.mpr hy))).mp hsum
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp ht.1).resolve_left ha.ne')).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp ht.2).resolve_left hb.ne')).symm⟩

private lemma eq_of_combo_ge {a b x y l : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : l ≤ x) (hy : l ≤ y) (hmix : a * x + b * y = l) : x = l ∧ y = l := by
  have h := eq_of_combo_le ha hb hab (neg_le_neg hx) (neg_le_neg hy) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-! ### Sum-coordinate product equivalences and mixed-integer bridges -/

section CoordinateBridges

/-- Linear equivalence identifying `(n → ℝ) × (k → ℝ)` with `(n ⊕ k) → ℝ` via `Sum.elim`. -/
@[expose] def prodSumEquiv (n k : Type*) : ((n → ℝ) × (k → ℝ)) ≃ₗ[ℝ] ((n ⊕ k) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow n k ℝ ℝ).symm

/-- Applying `prodSumEquiv n k` to `p` gives `Sum.elim p.1 p.2`. -/
@[simp, grind =] lemma prodSumEquiv_apply (n k : Type*) (p : (n → ℝ) × (k → ℝ)) :
    prodSumEquiv n k p = Sum.elim p.1 p.2 := rfl

/-- Applying `(prodSumEquiv n k).symm` to `z` restricts to `Sum.inl` and `Sum.inr`. -/
@[simp, grind =] lemma prodSumEquiv_symm_apply (n k : Type*) (z : (n ⊕ k) → ℝ) :
    (prodSumEquiv n k).symm z = (z ∘ Sum.inl, z ∘ Sum.inr) := rfl

/-- `prodSumEquiv n k p` is mixed-integer on `Sum.inl '' I` iff `p.1 ∈ mixedIntPoints I`. -/
theorem prodSumEquiv_mem_mixedIntPoints_iff {n k : Type*} {I : Set n} {p : (n → ℝ) × (k → ℝ)} :
    prodSumEquiv n k p ∈ mixedIntPoints (Sum.inl '' I) ↔ p.1 ∈ mixedIntPoints I := by
  simp only [mem_mixedIntPoints_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, prodSumEquiv_apply, Sum.elim_inl]

/-- `prodSumEquiv n k p` is mixed-integer on `Set.range Sum.inl` iff `p.1 ∈ intPoints n`. -/
theorem prodSumEquiv_mem_mixedIntPoints_range_iff {n k : Type*} {p : (n → ℝ) × (k → ℝ)} :
    prodSumEquiv n k p ∈ mixedIntPoints (Set.range Sum.inl) ↔ p.1 ∈ intPoints n := by
  rw [← Set.image_univ, prodSumEquiv_mem_mixedIntPoints_iff, mixedIntPoints_univ]

/-- Linear equivalence identifying `(n → ℝ) × ℝ` with `(n ⊕ Unit) → ℝ` via `Sum.elim`. -/
@[expose] def prodScalarSumEquiv (n : Type*) : ((n → ℝ) × ℝ) ≃ₗ[ℝ] ((n ⊕ Unit) → ℝ) where
  toFun p := Sum.elim p.1 (fun _ ↦ p.2)
  invFun z := (z ∘ Sum.inl, z (Sum.inr ()))
  map_add' _ _ := by ext i; cases i <;> rfl
  map_smul' _ _ := by ext i; cases i <;> rfl
  left_inv _ := rfl
  right_inv z := by ext i; rcases i with i | ⟨⟩ <;> rfl

/-- Applying `prodScalarSumEquiv n` to `p` gives `Sum.elim p.1 (fun _ ↦ p.2)`. -/
@[simp, grind =] lemma prodScalarSumEquiv_apply (n : Type*) (p : (n → ℝ) × ℝ) :
    prodScalarSumEquiv n p = Sum.elim p.1 (fun _ ↦ p.2) := rfl

/-- Applying `(prodScalarSumEquiv n).symm` to `z` extracts `z ∘ Sum.inl` and `z (Sum.inr ())`. -/
@[simp, grind =] lemma prodScalarSumEquiv_symm_apply (n : Type*) (z : (n ⊕ Unit) → ℝ) :
    (prodScalarSumEquiv n).symm z = (z ∘ Sum.inl, z (Sum.inr ())) := rfl

/-- `prodScalarSumEquiv n p` is mixed-integer on `Sum.inl '' I ∪ {Sum.inr ()}` iff
`p.1 ∈ mixedIntPoints I` and `p.2` is an integer. -/
theorem prodScalarSumEquiv_mem_mixedIntPoints_iff {n : Type*} {I : Set n} {p : (n → ℝ) × ℝ} :
    prodScalarSumEquiv n p ∈ mixedIntPoints (Sum.inl '' I ∪ {Sum.inr ()}) ↔
      p.1 ∈ mixedIntPoints I ∧ ∃ z : ℤ, (z : ℝ) = p.2 := by
  simp only [mem_mixedIntPoints_iff, Set.mem_union, Set.mem_image, Set.mem_singleton_iff,
    prodScalarSumEquiv_apply]
  refine ⟨fun h ↦ ⟨fun i hi ↦ by simpa using h _ (Or.inl ⟨i, hi, rfl⟩),
      by simpa using h _ (Or.inr rfl)⟩, fun ⟨h1, h2⟩ j hj ↦ ?_⟩
  rcases hj with ⟨i, hi, rfl⟩ | rfl <;> [exact h1 i hi; exact h2]

/-- `prodScalarSumEquiv n p` lies in `intPoints (n ⊕ Unit)` iff `p.1 ∈ intPoints n` and `p.2`
is an integer. -/
theorem prodScalarSumEquiv_mem_intPoints_iff {n : Type*} {p : (n → ℝ) × ℝ} :
    prodScalarSumEquiv n p ∈ intPoints (n ⊕ Unit) ↔
      p.1 ∈ intPoints n ∧ ∃ z : ℤ, (z : ℝ) = p.2 := by
  have huniv : (Set.univ : Set (n ⊕ Unit)) = Sum.inl '' (Set.univ : Set n) ∪ {Sum.inr ()} := by
    ext j; rcases j with i | ⟨⟩ <;> simp
  rw [← mixedIntPoints_univ, huniv, prodScalarSumEquiv_mem_mixedIntPoints_iff, mixedIntPoints_univ]

end CoordinateBridges

/-! ### Interval-bounded variable lift -/

section IntervalLift

variable {E k : Type*} [AddCommGroup E] [Module ℝ E]

/-- Interval-bounded variable lift `{p : E × (k → ℝ) | p.1 ∈ P ∧ C p.1 ≤ p.2 ∧ p.2 ≤ D p.1}`. -/
@[expose] def intervalLiftSet (P : Set E) (C D : E →ₗ[ℝ] (k → ℝ)) : Set (E × (k → ℝ)) :=
  {p | p.1 ∈ P ∧ C p.1 ≤ p.2 ∧ p.2 ≤ D p.1}

/-- Membership characterization for `intervalLiftSet`. -/
@[grind =] lemma mem_intervalLiftSet_iff {P : Set E} {C D : E →ₗ[ℝ] (k → ℝ)}
    {p : E × (k → ℝ)} : p ∈ intervalLiftSet P C D ↔ p.1 ∈ P ∧ C p.1 ≤ p.2 ∧ p.2 ≤ D p.1 := Iff.rfl

/-- If `P` is convex, then `intervalLiftSet P C D` is convex. -/
theorem convex_intervalLiftSet {P : Set E} (hP : Convex ℝ P) (C D : E →ₗ[ℝ] (k → ℝ)) :
    Convex ℝ (intervalLiftSet P C D) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨hP hp₁.1 hp₂.1 ha hb hab, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    simp only [Prod.fst_add, Prod.smul_fst, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Prod.snd_add, Prod.smul_snd]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hp₁.2.1 j) ha)
      (mul_le_mul_of_nonneg_left (hp₂.2.1 j) hb)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hp₁.2.2 j) ha)
      (mul_le_mul_of_nonneg_left (hp₂.2.2 j) hb)

/-- Under `∀ x ∈ P, C x ≤ D x`, `intervalLiftSet P C D` is nonempty iff `P` is nonempty. -/
theorem intervalLiftSet_nonempty_iff {P : Set E} {C D : E →ₗ[ℝ] (k → ℝ)}
    (hCD : ∀ x ∈ P, C x ≤ D x) : (intervalLiftSet P C D).Nonempty ↔ P.Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, hp.1⟩, fun ⟨x, hx⟩ ↦ ⟨(x, C x), hx, le_rfl, hCD x hx⟩⟩

private lemma exists_mem_Icc_linear_combo {a b c₁ d₁ c₂ d₂ y : ℝ}
    (h1 : c₁ ≤ d₁) (h2 : c₂ ≤ d₂) (hlow : a * c₁ + b * c₂ ≤ y) (hhigh : y ≤ a * d₁ + b * d₂) :
    ∃ y₁ y₂ : ℝ, c₁ ≤ y₁ ∧ y₁ ≤ d₁ ∧ c₂ ≤ y₂ ∧ y₂ ≤ d₂ ∧ a * y₁ + b * y₂ = y := by
  let lo := a * c₁ + b * c₂; let hi := a * d₁ + b * d₂
  by_cases hlo_hi : lo = hi
  · exact ⟨c₁, c₂, le_rfl, h1, le_rfl, h2, (le_antisymm (hhigh.trans hlo_hi.symm.le) hlow).symm⟩
  · have hden : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (hlow.trans hhigh) hlo_hi)
    let t := (y - lo) / (hi - lo)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlow) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hhigh lo)
    have hmul : t * (hi - lo) = y - lo := div_mul_cancel₀ (y - lo) hden.ne'
    refine ⟨(1 - t) * c₁ + t * d₁, (1 - t) * c₂ + t * d₂,
      by linarith [mul_nonneg ht0 (sub_nonneg.mpr h1)],
      by linarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h1)],
      by linarith [mul_nonneg ht0 (sub_nonneg.mpr h2)],
      by linarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h2)],
      by dsimp only [lo, hi] at hmul ⊢; linarith⟩

/-- Under `∀ x ∈ P, C x ≤ D x`, `p` is an extreme point of `intervalLiftSet P C D` iff
`p.1 ∈ Set.extremePoints ℝ P` and `∀ j, p.2 j = C p.1 j ∨ p.2 j = D p.1 j`. -/
theorem mem_extremePoints_intervalLiftSet_iff {P : Set E} {C D : E →ₗ[ℝ] (k → ℝ)}
    (hCD : ∀ x ∈ P, C x ≤ D x) {p : E × (k → ℝ)} :
    p ∈ Set.extremePoints ℝ (intervalLiftSet P C D) ↔
      p.1 ∈ Set.extremePoints ℝ P ∧ ∀ j : k, p.2 j = C p.1 j ∨ p.2 j = D p.1 j := by
  classical
  constructor
  · -- Step 1: Forward direction — project decompositions via `exists_mem_Icc_linear_combo` and
    -- rule out interior `y` coordinates by coordinatewise perturbation.
    rintro ⟨hp, hp_ext⟩
    refine ⟨⟨hp.1, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩, fun j ↦ ?_⟩
    · have hcoord (j : k) : ∃ y₁ y₂ : ℝ, C x₁ j ≤ y₁ ∧ y₁ ≤ D x₁ j ∧
          C x₂ j ≤ y₂ ∧ y₂ ≤ D x₂ j ∧ a * y₁ + b * y₂ = p.2 j := by
        have hC : a * C x₁ j + b * C x₂ j = C p.1 j := by
          simpa [map_add, map_smul, smul_eq_mul] using congrArg (fun u ↦ C u j) hmix
        have hD : a * D x₁ j + b * D x₂ j = D p.1 j := by
          simpa [map_add, map_smul, smul_eq_mul] using congrArg (fun u ↦ D u j) hmix
        exact exists_mem_Icc_linear_combo (hCD x₁ hx₁ j) (hCD x₂ hx₂ j)
          (hC.symm ▸ hp.2.1 j) ((hp.2.2 j).trans hD.symm.le)
      choose y₁ y₂ hy₁_lo hy₁_hi hy₂_lo hy₂_hi hy_mix using hcoord
      have hp₁ : (x₁, y₁) ∈ intervalLiftSet P C D := ⟨hx₁, hy₁_lo, hy₁_hi⟩
      have hp₂ : (x₂, y₂) ∈ intervalLiftSet P C D := ⟨hx₂, hy₂_lo, hy₂_hi⟩
      exact congrArg Prod.fst (hp_ext hp₁ hp₂ ⟨a, b, ha, hb, hab, Prod.ext hmix (by
        ext j; simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact hy_mix j)⟩)
    · by_contra hstrict; push Not at hstrict
      let ε := min (p.2 j - C p.1 j) (D p.1 j - p.2 j)
      have hε : 0 < ε := lt_min (sub_pos.mpr (lt_of_le_of_ne (hp.2.1 j) hstrict.1.symm))
        (sub_pos.mpr (lt_of_le_of_ne (hp.2.2 j) hstrict.2))
      have hupd (s : ℝ) (hs1 : C p.1 j ≤ p.2 j + s) (hs2 : p.2 j + s ≤ D p.1 j) :
          (p.1, Function.update p.2 j (p.2 j + s)) ∈ intervalLiftSet P C D := ⟨hp.1,
        fun i ↦ by by_cases hij : i = j <;> simp [hij, hs1, hp.2.1 i],
        fun i ↦ by by_cases hij : i = j <;> simp [hij, hs2, hp.2.2 i]⟩
      have hseg : p ∈ openSegment ℝ (p.1, Function.update p.2 j (p.2 j + -ε))
          (p.1, Function.update p.2 j (p.2 j + ε)) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, Prod.ext
          (by simp only [Prod.fst_add, Prod.smul_fst, ← add_smul]; norm_num)
          (funext fun i ↦ by by_cases hij : i = j <;> simp [hij] <;> ring)⟩
      have heq := congrFun (congrArg Prod.snd (hp_ext
        (hupd (-ε) (by linarith [min_le_left (p.2 j - C p.1 j) (D p.1 j - p.2 j)])
          (by linarith [hp.2.2 j]))
        (hupd ε (by linarith [hp.2.1 j])
          (by linarith [min_le_right (p.2 j - C p.1 j) (D p.1 j - p.2 j)])) hseg)) j
      simp only [Function.update_self] at heq; linarith
  · -- Step 2: Converse direction — extremality of `p.1` pins `p₁.1 = p₂.1 = p.1`, forcing each
    -- active bound `C p.1 j` or `D p.1 j` to match on both endpoints.
    rintro ⟨⟨hp1, hp1_ext⟩, hbound⟩
    refine ⟨⟨hp1, fun j ↦ (hbound j).elim (fun h ↦ h.ge) (fun h ↦ h ▸ hCD p.1 hp1 j),
        fun j ↦ (hbound j).elim (fun h ↦ h ▸ hCD p.1 hp1 j) (fun h ↦ h.le)⟩,
      fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hx₁ : p₁.1 = p.1 := hp1_ext hp₁.1 hp₂.1 ⟨a, b, ha, hb, hab, congrArg Prod.fst hmix⟩
    have hx₂ : p₂.1 = p.1 := by
      have hfst : a • p₁.1 + b • p₂.1 = p.1 := by simpa using congrArg Prod.fst hmix
      have h0 : b • (p₂.1 - p.1) = 0 := by
        calc b • (p₂.1 - p.1) = a • p₁.1 + b • p₂.1 - (a + b) • p.1 := by rw [hx₁]; module
          _ = 0 := by rw [hfst, hab, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hb.ne')
    refine Prod.ext hx₁ (funext fun j ↦ ?_)
    have hy_mix : a * p₁.2 j + b * p₂.2 j = p.2 j := by
      simpa [smul_eq_mul] using congrFun (congrArg Prod.snd hmix) j
    rcases hbound j with hj | hj
    · exact (eq_of_combo_ge ha hb hab (hx₁ ▸ hp₁.2.1 j) (hx₂ ▸ hp₂.2.1 j)
        (hy_mix.trans hj)).1.trans hj.symm
    · exact (eq_of_combo_le ha hb hab (hx₁ ▸ hp₁.2.2 j) (hx₂ ▸ hp₂.2.2 j)
        (hy_mix.trans hj)).1.trans hj.symm

/-- **Extreme-point projection.** If `∀ x ∈ P, C x ≤ D x`, every extreme point `p` of
`intervalLiftSet P C D` satisfies `p.1 ∈ Set.extremePoints ℝ P`. -/
theorem fst_mem_extremePoints_of_mem_extremePoints_intervalLiftSet
    {P : Set E} {C D : E →ₗ[ℝ] (k → ℝ)} (hCD : ∀ x ∈ P, C x ≤ D x) {p : E × (k → ℝ)}
    (hp : p ∈ Set.extremePoints ℝ (intervalLiftSet P C D)) : p.1 ∈ Set.extremePoints ℝ P :=
  ((mem_extremePoints_intervalLiftSet_iff hCD).mp hp).1

/-- Under `∀ x ∈ P, C x ≤ D x`, `Prod.fst '' Set.extremePoints ℝ (intervalLiftSet P C D)` equals
`Set.extremePoints ℝ P`. -/
theorem fst_image_extremePoints_intervalLiftSet {P : Set E} {C D : E →ₗ[ℝ] (k → ℝ)}
    (hCD : ∀ x ∈ P, C x ≤ D x) :
    Prod.fst '' Set.extremePoints ℝ (intervalLiftSet P C D) = Set.extremePoints ℝ P := by
  ext x
  exact ⟨fun ⟨_, hp, hpx⟩ ↦ hpx ▸ fst_mem_extremePoints_of_mem_extremePoints_intervalLiftSet hCD hp,
    fun hx ↦ ⟨(x, C x), (mem_extremePoints_intervalLiftSet_iff hCD).mpr ⟨hx, fun _ ↦ Or.inl rfl⟩,
      rfl⟩⟩

/-- **Convex-hull lift for `intervalLiftSet`.** If `P = convexHull ℝ S` and `∀ x ∈ P, C x ≤ D x`,
then `intervalLiftSet P C D = convexHull ℝ {p ∈ intervalLiftSet P C D | p.1 ∈ S}`. -/
theorem intervalLiftSet_eq_convexHull {P S : Set E} (hPS : P = convexHull ℝ S)
    (C D : E →ₗ[ℝ] (k → ℝ)) (hCD : ∀ x ∈ P, C x ≤ D x) :
    intervalLiftSet P C D = convexHull ℝ {p ∈ intervalLiftSet P C D | p.1 ∈ S} := by
  classical
  refine Set.Subset.antisymm ?_
    (convexHull_min (fun _ hp ↦ hp.1) (convex_intervalLiftSet (hPS ▸ convex_convexHull ℝ S) C D))
  -- Step 1: Decompose `x ∈ P` as a finite convex combination `∑ w i • z i` of points in `S` and
  -- extract coordinatewise interpolation ratios `θ j ∈ [0, 1]` between `C x j` and `D x j`.
  rintro ⟨x, y⟩ ⟨hxP, hCy, hyD⟩; dsimp only at hxP hCy hyD
  obtain ⟨ι, _, w, z, hw₀, hw₁, hzS, hwx⟩ := mem_convexHull_iff_exists_fintype.mp (hPS ▸ hxP)
  let θ : k → ℝ := fun j ↦ if C x j = D x j then 0 else (y j - C x j) / (D x j - C x j)
  have hθ (j : k) : 0 ≤ θ j ∧ θ j ≤ 1 ∧ (1 - θ j) * C x j + θ j * D x j = y j := by
    by_cases hCDx : C x j = D x j
    · have hy_eq : y j = C x j := le_antisymm ((hyD j).trans hCDx.symm.le) (hCy j)
      simp [θ, hCDx, hy_eq]
    · have hden : 0 < D x j - C x j := sub_pos.mpr (lt_of_le_of_ne (hCD x hxP j) hCDx)
      have hmul : (y j - C x j) / (D x j - C x j) * (D x j - C x j) = y j - C x j :=
        div_mul_cancel₀ _ hden.ne'
      simp only [θ, hCDx, ↓reduceIte]
      exact ⟨div_nonneg (sub_nonneg.mpr (hCy j)) hden.le,
        (div_le_one hden).mpr (sub_le_sub_right (hyD j) _), by linarith⟩
  -- Step 2: Lift each `z i` using the same ratios `θ` and verify convex-combination identity.
  let y' : ι → (k → ℝ) := fun i j ↦ (1 - θ j) * C (z i) j + θ j * D (z i) j
  refine mem_convexHull_of_exists_fintype w (fun i ↦ (z i, y' i)) hw₀ hw₁ (fun i ↦ ?_) ?_
  · have hziP : z i ∈ P := hPS ▸ subset_convexHull ℝ S (hzS i)
    have hcd := hCD (z i) hziP
    exact ⟨⟨hziP, fun j ↦ by linarith [mul_nonneg (hθ j).1 (sub_nonneg.mpr (hcd j))],
      fun j ↦ by linarith [mul_nonneg (sub_nonneg.mpr (hθ j).2.1) (sub_nonneg.mpr (hcd j))]⟩,
      hzS i⟩
  · refine Prod.ext (by simpa only [Prod.fst_sum, Prod.smul_fst] using hwx) (funext fun j ↦ ?_)
    have hsum (F : E →ₗ[ℝ] (k → ℝ)) : ∑ i : ι, w i * F (z i) j = F x j := by
      rw [← hwx, map_sum]; simp [map_smul, smul_eq_mul]
    have hcalc : (∑ i : ι, w i • (z i, y' i)).2 j =
        (1 - θ j) * (∑ i : ι, w i * C (z i) j) + θ j * (∑ i : ι, w i * D (z i) j) := by
      simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y',
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcalc, hsum C, hsum D, (hθ j).2.2]

/-- If `P = convexHull ℝ S` and `∀ x ∈ P, C x ≤ D x`, every extreme point `p` of
`intervalLiftSet P C D` satisfies `p.1 ∈ S`. -/
theorem fst_mem_of_mem_extremePoints_intervalLiftSet {P S : Set E} (hPS : P = convexHull ℝ S)
    {C D : E →ₗ[ℝ] (k → ℝ)} (hCD : ∀ x ∈ P, C x ≤ D x) {p : E × (k → ℝ)}
    (hp : p ∈ Set.extremePoints ℝ (intervalLiftSet P C D)) : p.1 ∈ S :=
  extremePoints_convexHull_subset
    (hPS ▸ fst_mem_extremePoints_of_mem_extremePoints_intervalLiftSet hCD hp)

end IntervalLift

/-! ### Graph and affine equality specializations -/

section GraphAndAffineLift

variable {E k : Type*} [AddCommGroup E] [Module ℝ E]

/-- When `C = D`, `intervalLiftSet P C C` is `{p | p.1 ∈ P ∧ p.2 = C p.1}`. -/
theorem intervalLiftSet_self (P : Set E) (C : E →ₗ[ℝ] (k → ℝ)) :
    intervalLiftSet P C C = {p | p.1 ∈ P ∧ p.2 = C p.1} := by
  ext p; simp only [mem_intervalLiftSet_iff, Set.mem_ofPred_eq, le_antisymm_iff]; tauto

/-- When `C = D`, `intervalLiftSet P C C` equals `(fun x ↦ (x, C x)) '' P`. -/
theorem intervalLiftSet_self_eq_image (P : Set E) (C : E →ₗ[ℝ] (k → ℝ)) :
    intervalLiftSet P C C = (fun x ↦ (x, C x)) '' P := by
  rw [intervalLiftSet_self]; ext ⟨x, y⟩; simp [eq_comm]

/-- Extreme-point characterization of `intervalLiftSet P C C`. -/
theorem mem_extremePoints_intervalLiftSet_self_iff {P : Set E} {C : E →ₗ[ℝ] (k → ℝ)}
    {p : E × (k → ℝ)} :
    p ∈ Set.extremePoints ℝ (intervalLiftSet P C C) ↔
      p.1 ∈ Set.extremePoints ℝ P ∧ p.2 = C p.1 := by
  rw [mem_extremePoints_intervalLiftSet_iff (fun _ _ ↦ le_rfl)]; simp [funext_iff]

/-- If `P` is convex, then `{p : E × (k → ℝ) | p.1 ∈ P ∧ p.2 = C p.1 + c}` is convex. -/
theorem convex_setOf_snd_eq_add {P : Set E} (hP : Convex ℝ P) (C : E →ₗ[ℝ] (k → ℝ))
    (c : k → ℝ) : Convex ℝ {p : E × (k → ℝ) | p.1 ∈ P ∧ p.2 = C p.1 + c} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨hP hp₁.1 hp₂.1 ha hb hab, ?_⟩
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂
  calc (a • p₁ + b • p₂).2 = a • (C p₁.1 + c) + b • (C p₂.1 + c) := by simp [hp₁.2, hp₂.2]
    _ = C (a • p₁.1 + b • p₂.1) + (a + b) • c := by
        simp only [map_add, map_smul, smul_add, add_smul]; abel
    _ = C (a • p₁ + b • p₂).1 + c := by rw [hab, one_smul]; rfl

/-- The affine graph `{p | p.1 ∈ P ∧ p.2 = C p.1 + c}` equals `(fun x ↦ (x, C x + c)) '' P`. -/
theorem setOf_snd_eq_add_eq_image (P : Set E) (C : E →ₗ[ℝ] (k → ℝ)) (c : k → ℝ) :
    {p : E × (k → ℝ) | p.1 ∈ P ∧ p.2 = C p.1 + c} = (fun x ↦ (x, C x + c)) '' P := by
  ext ⟨x, y⟩; simp [eq_comm]

/-- Extreme-point characterization for an affine graph `y = C x + c`. -/
theorem mem_extremePoints_setOf_snd_eq_add_iff {P : Set E} {C : E →ₗ[ℝ] (k → ℝ)} {c : k → ℝ}
    {p : E × (k → ℝ)} :
    p ∈ Set.extremePoints ℝ {q : E × (k → ℝ) | q.1 ∈ P ∧ q.2 = C q.1 + c} ↔
      p.1 ∈ Set.extremePoints ℝ P ∧ p.2 = C p.1 + c := by
  constructor
  · rintro ⟨hp, hp_ext⟩
    refine ⟨⟨hp.1, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩, hp.2⟩
    have hseg : p ∈ openSegment ℝ (x₁, C x₁ + c) (x₂, C x₂ + c) :=
      ⟨a, b, ha, hb, hab, Prod.ext hmix (by
        calc a • (C x₁ + c) + b • (C x₂ + c) = C (a • x₁ + b • x₂) + (a + b) • c := by
              simp only [map_add, map_smul, smul_add, add_smul]; abel
          _ = p.2 := by rw [hmix, hab, one_smul, hp.2])⟩
    exact congrArg Prod.fst (hp_ext ⟨hx₁, rfl⟩ ⟨hx₂, rfl⟩ hseg)
  · rintro ⟨⟨hp1, hp1_ext⟩, hp2⟩
    refine ⟨⟨hp1, hp2⟩, fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hx₁ : p₁.1 = p.1 := hp1_ext hp₁.1 hp₂.1 ⟨a, b, ha, hb, hab, congrArg Prod.fst hmix⟩
    exact Prod.ext hx₁ (by rw [hp₁.2, hx₁, ← hp2])

/-- Convex-hull lift for an affine graph `y = C x + c`. -/
theorem setOf_snd_eq_add_eq_convexHull {P S : Set E} (hPS : P = convexHull ℝ S)
    (C : E →ₗ[ℝ] (k → ℝ)) (c : k → ℝ) :
    {p : E × (k → ℝ) | p.1 ∈ P ∧ p.2 = C p.1 + c} =
      convexHull ℝ {p : E × (k → ℝ) | p.1 ∈ P ∧ p.2 = C p.1 + c ∧ p.1 ∈ S} := by
  let f : E →ᵃ[ℝ] (E × (k → ℝ)) := (LinearMap.id.prod C).toAffineMap + AffineMap.const ℝ E (0, c)
  have hf_apply (x : E) : f x = (x, C x + c) := by simp [f]
  have himg_P : {p : E × (k → ℝ) | p.1 ∈ P ∧ p.2 = C p.1 + c} = f '' P := by
    rw [setOf_snd_eq_add_eq_image]; simp [hf_apply]
  have himg_S : {p : E × (k → ℝ) | p.1 ∈ P ∧ p.2 = C p.1 + c ∧ p.1 ∈ S} = f '' S := by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_image, hf_apply, Prod.mk.injEq]
    exact ⟨fun ⟨_, hy, hxS⟩ ↦ ⟨x, hxS, rfl, hy.symm⟩, fun ⟨x', hxS, hx', hy⟩ ↦
      ⟨hPS ▸ subset_convexHull ℝ S (hx' ▸ hxS), by rw [← hy, hx'], hx' ▸ hxS⟩⟩
  rw [himg_P, himg_S, hPS, AffineMap.image_convexHull]

end GraphAndAffineLift

/-! ### Mixed-integer, integer, and rational polyhedron specializations for `intervalLiftSet` -/

section IntervalLiftSpecializations

variable {n k : Type*}

/-- If `P = mixedIntegerHull I P` and `∀ x ∈ P, C x ≤ D x`, extreme points project to
`P ∩ mixedIntPoints I`. -/
theorem fst_mem_inter_mixedIntPoints_of_mem_extremePoints_intervalLiftSet {I : Set n}
    {P : Set (n → ℝ)} (hP : P = mixedIntegerHull I P)
    {C D : (n → ℝ) →ₗ[ℝ] (k → ℝ)} (hCD : ∀ x ∈ P, C x ≤ D x) {p : (n → ℝ) × (k → ℝ)}
    (hp : p ∈ Set.extremePoints ℝ (intervalLiftSet P C D)) : p.1 ∈ P ∩ mixedIntPoints I :=
  fst_mem_of_mem_extremePoints_intervalLiftSet (hP.trans (mixedIntegerHull_def I P)) hCD hp

/-- If `P = mixedIntegerHull I P` and `∀ x ∈ P, C x ≤ D x`, `intervalLiftSet P C D` is the
convex hull of its points with `p.1 ∈ mixedIntPoints I`. -/
theorem intervalLiftSet_eq_convexHull_mixedIntPoints {I : Set n} {P : Set (n → ℝ)}
    (hP : P = mixedIntegerHull I P) (C D : (n → ℝ) →ₗ[ℝ] (k → ℝ)) (hCD : ∀ x ∈ P, C x ≤ D x) :
    intervalLiftSet P C D = convexHull ℝ {p ∈ intervalLiftSet P C D | p.1 ∈ mixedIntPoints I} := by
  have h1 := intervalLiftSet_eq_convexHull (hP.trans (mixedIntegerHull_def I P)) C D hCD
  have hset : {p ∈ intervalLiftSet P C D | p.1 ∈ P ∩ mixedIntPoints I} =
      {p ∈ intervalLiftSet P C D | p.1 ∈ mixedIntPoints I} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_intervalLiftSet_iff]; tauto
  rwa [hset] at h1

/-- If `P = integerHull P` and `∀ x ∈ P, C x ≤ D x`, extreme points project to `P ∩ intPoints n`.
-/
theorem fst_mem_inter_intPoints_of_mem_extremePoints_intervalLiftSet {P : Set (n → ℝ)}
    (hP : P = integerHull P) {C D : (n → ℝ) →ₗ[ℝ] (k → ℝ)} (hCD : ∀ x ∈ P, C x ≤ D x)
    {p : (n → ℝ) × (k → ℝ)} (hp : p ∈ Set.extremePoints ℝ (intervalLiftSet P C D)) :
    p.1 ∈ P ∩ intPoints n :=
  fst_mem_of_mem_extremePoints_intervalLiftSet (hP.trans (integerHull_def P)) hCD hp

/-- If `P = integerHull P` and `∀ x ∈ P, C x ≤ D x`, `intervalLiftSet P C D` is the convex hull
of its points with `p.1 ∈ intPoints n`. -/
theorem intervalLiftSet_eq_convexHull_intPoints {P : Set (n → ℝ)} (hP : P = integerHull P)
    (C D : (n → ℝ) →ₗ[ℝ] (k → ℝ)) (hCD : ∀ x ∈ P, C x ≤ D x) :
    intervalLiftSet P C D = convexHull ℝ {p ∈ intervalLiftSet P C D | p.1 ∈ intPoints n} := by
  rw [← mixedIntegerHull_univ] at hP
  simpa only [mixedIntPoints_univ] using intervalLiftSet_eq_convexHull_mixedIntPoints hP C D hCD

private lemma image_prodSumEquiv_inter_mixedIntPoints (n k : Type*) (I : Set n)
    (A : Set ((n → ℝ) × (k → ℝ))) :
    (prodSumEquiv n k '' A) ∩ mixedIntPoints (Sum.inl '' I) =
      prodSumEquiv n k '' {p ∈ A | p.1 ∈ mixedIntPoints I} := by
  ext z; constructor
  · rintro ⟨⟨p, hp, rfl⟩, hz⟩; exact ⟨p, ⟨hp, prodSumEquiv_mem_mixedIntPoints_iff.mp hz⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hpI⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, prodSumEquiv_mem_mixedIntPoints_iff.mpr hpI⟩

/-- Under `P = mixedIntegerHull I P` and `∀ x ∈ P, C x ≤ D x`, `prodSumEquiv n k ''
intervalLiftSet P C D` equals its `mixedIntegerHull (Sum.inl '' I)`. -/
theorem mixedIntegerHull_image_prodSumEquiv_intervalLiftSet {I : Set n} {P : Set (n → ℝ)}
    (hP : P = mixedIntegerHull I P) (C D : (n → ℝ) →ₗ[ℝ] (k → ℝ)) (hCD : ∀ x ∈ P, C x ≤ D x) :
    mixedIntegerHull (Sum.inl '' I) (prodSumEquiv n k '' intervalLiftSet P C D) =
      prodSumEquiv n k '' intervalLiftSet P C D := by
  have himg_conv :
      prodSumEquiv n k '' convexHull ℝ {p ∈ intervalLiftSet P C D | p.1 ∈ mixedIntPoints I} =
        convexHull ℝ (prodSumEquiv n k '' {p ∈ intervalLiftSet P C D | p.1 ∈ mixedIntPoints I}) :=
    LinearMap.image_convexHull (prodSumEquiv n k).toLinearMap _
  rw [mixedIntegerHull_def, image_prodSumEquiv_inter_mixedIntPoints, ← himg_conv,
    ← intervalLiftSet_eq_convexHull_mixedIntPoints hP C D hCD]

/-- Pure integer specialization: if `P = integerHull P` and `∀ x ∈ P, C x ≤ D x`, `prodSumEquiv n k
'' intervalLiftSet P C D` equals its `mixedIntegerHull (Set.range Sum.inl)`. -/
theorem mixedIntegerHull_range_image_prodSumEquiv_intervalLiftSet {P : Set (n → ℝ)}
    (hP : P = integerHull P) (C D : (n → ℝ) →ₗ[ℝ] (k → ℝ)) (hCD : ∀ x ∈ P, C x ≤ D x) :
    mixedIntegerHull (Set.range Sum.inl) (prodSumEquiv n k '' intervalLiftSet P C D) =
      prodSumEquiv n k '' intervalLiftSet P C D := by
  rw [← Set.image_univ]
  exact mixedIntegerHull_image_prodSumEquiv_intervalLiftSet (by simpa using hP) C D hCD

/-- Affine graph specialization: if `P = mixedIntegerHull I P`, `prodSumEquiv n k '' {p | p.1 ∈ P ∧
p.2 = C p.1 + c}` equals its `mixedIntegerHull (Sum.inl '' I)`. -/
theorem mixedIntegerHull_image_prodSumEquiv_setOf_snd_eq_add {I : Set n} {P : Set (n → ℝ)}
    (hP : P = mixedIntegerHull I P) (C : (n → ℝ) →ₗ[ℝ] (k → ℝ)) (c : k → ℝ) :
    mixedIntegerHull (Sum.inl '' I)
      (prodSumEquiv n k '' {p : (n → ℝ) × (k → ℝ) | p.1 ∈ P ∧ p.2 = C p.1 + c}) =
      prodSumEquiv n k '' {p : (n → ℝ) × (k → ℝ) | p.1 ∈ P ∧ p.2 = C p.1 + c} := by
  have hS : {p : (n → ℝ) × (k → ℝ) | p ∈ {q | q.1 ∈ P ∧ q.2 = C q.1 + c} ∧
      p.1 ∈ mixedIntPoints I} =
      {p : (n → ℝ) × (k → ℝ) | p.1 ∈ P ∧ p.2 = C p.1 + c ∧ p.1 ∈ P ∩ mixedIntPoints I} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
  have himg_conv :
      prodSumEquiv n k '' convexHull ℝ {p : (n → ℝ) × (k → ℝ) |
          p.1 ∈ P ∧ p.2 = C p.1 + c ∧ p.1 ∈ P ∩ mixedIntPoints I} =
        convexHull ℝ (prodSumEquiv n k '' {p : (n → ℝ) × (k → ℝ) |
          p.1 ∈ P ∧ p.2 = C p.1 + c ∧ p.1 ∈ P ∩ mixedIntPoints I}) :=
    LinearMap.image_convexHull (prodSumEquiv n k).toLinearMap _
  rw [mixedIntegerHull_def, image_prodSumEquiv_inter_mixedIntPoints, hS, ← himg_conv,
    ← setOf_snd_eq_add_eq_convexHull (hP.trans (mixedIntegerHull_def I P)) C c]

/-- Matrix specialization of `intervalLiftSet` for `C D : Matrix k n ℝ`. -/
theorem mem_intervalLiftSet_mulVecLin_iff [Fintype n] {P : Set (n → ℝ)} {C D : Matrix k n ℝ}
    {p : (n → ℝ) × (k → ℝ)} :
    p ∈ intervalLiftSet P C.mulVecLin D.mulVecLin ↔
      p.1 ∈ P ∧ C *ᵥ p.1 ≤ p.2 ∧ p.2 ≤ D *ᵥ p.1 := Iff.rfl

/-- Matrix specialization of `intervalLiftSet_eq_convexHull_mixedIntPoints`. -/
theorem intervalLiftSet_mulVecLin_eq_convexHull_mixedIntPoints [Fintype n] {I : Set n}
    {P : Set (n → ℝ)} (hP : P = mixedIntegerHull I P) (C D : Matrix k n ℝ)
    (hCD : ∀ x ∈ P, C *ᵥ x ≤ D *ᵥ x) :
    intervalLiftSet P C.mulVecLin D.mulVecLin =
      convexHull ℝ {p ∈ intervalLiftSet P C.mulVecLin D.mulVecLin | p.1 ∈ mixedIntPoints I} :=
  intervalLiftSet_eq_convexHull_mixedIntPoints hP C.mulVecLin D.mulVecLin hCD

private lemma isRationalFunctional_proj_coord {d : Type*} [Finite d] (j : d) :
    TauCeti.Toric.IsRationalFunctional (Pi.isIntegralLatticeInt d)
      (LinearMap.proj j : Module.Dual ℝ (d → ℝ)) := by
  have hchar : (LinearMap.proj j : Module.Dual ℝ (d → ℝ)) =
      (Pi.isIntegralLatticeInt d).realCharacter
        (LinearMap.proj j : Module.Dual ℤ (d → ℤ)).toAddMonoidHom :=
    (Pi.isIntegralLatticeInt d).eq_realCharacter fun _ ↦ rfl
  rw [hchar]; exact TauCeti.Toric.IsRationalFunctional.realCharacter (Pi.isIntegralLatticeInt d) _

private lemma exists_rat_dotProduct_of_rational {d : Type*} [Fintype d]
    {f : Module.Dual ℝ (d → ℝ)}
    (hf : TauCeti.Toric.IsRationalFunctional (Pi.isIntegralLatticeInt d) f) :
    ∃ a : d → ℚ, ∀ x : d → ℝ, f x = (fun j ↦ (a j : ℝ)) ⬝ᵥ x := by
  classical
  choose a ha using fun j : d ↦ hf.exists_rat_apply (Pi.single j 1)
  refine ⟨a, fun x ↦ ?_⟩
  have hsingle (j : d) : Pi.intCastAddMonoidHom d (Pi.single j 1) = Pi.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply, apply_ite]
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]; simp only [dotProduct, map_smul, hsingle] at ha ⊢
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ha j, smul_eq_mul, mul_comm]

/-- Left-multiplication by a rational matrix `C : Matrix k n ℚ` is a rational linear map. -/
theorem isRationalLinearMap_rat_mulVecLin [Finite k] [Fintype n] (C : Matrix k n ℚ) :
    TauCeti.Toric.IsRationalLinearMap (Pi.isIntegralLatticeInt n) (Pi.isIntegralLatticeInt k)
      (C.map (Rat.cast : ℚ → ℝ)).mulVecLin := by
  classical
  let _ := Fintype.ofFinite k
  rw [TauCeti.Toric.isRationalLinearMap_iff]; intro f hf
  obtain ⟨a, ha⟩ := exists_rat_dotProduct_of_rational hf
  have hcomp : f.comp (C.map (Rat.cast : ℚ → ℝ)).mulVecLin =
      ∑ i : n, ((∑ j : k, a j * C j i : ℚ) : ℝ) •
        (LinearMap.proj i : Module.Dual ℝ (n → ℝ)) := by
    refine LinearMap.ext fun x ↦ ?_; rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, ha]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomp]
  exact TauCeti.Toric.IsRationalFunctional.sum Finset.univ _ fun i _ ↦
    (isRationalFunctional_proj_coord i).rat_smul _

private lemma isRationalPolyhedron_offset_interval_rat [Fintype n] [Finite k]
    {m : ℕ} (A : Matrix (Fin m) n ℚ) (b : Fin m → ℚ) (C D : Matrix k n ℚ) (c₁ c₂ : k → ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (n ⊕ k))
      (prodSumEquiv n k '' {p : (n → ℝ) × (k → ℝ) |
        p.1 ∈ (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∧
        (∀ j, ((C.map (Rat.cast : ℚ → ℝ)) *ᵥ p.1) j + (c₁ j : ℝ) ≤ p.2 j) ∧
        (∀ j, p.2 j ≤ ((D.map (Rat.cast : ℚ → ℝ)) *ᵥ p.1) j + (c₂ j : ℝ))}) := by
  classical
  let _ := Fintype.ofFinite k
  let S : Set ((n → ℝ) × (k → ℝ)) := {p |
    p.1 ∈ (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∧
    (∀ j, ((C.map (Rat.cast : ℚ → ℝ)) *ᵥ p.1) j + (c₁ j : ℝ) ≤ p.2 j) ∧
    (∀ j, p.2 j ≤ ((D.map (Rat.cast : ℚ → ℝ)) *ᵥ p.1) j + (c₂ j : ℝ))}
  let M : Matrix (Fin m ⊕ k ⊕ k) (n ⊕ k) ℚ := Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => A i j | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (Sum.inl j), Sum.inl i => C j i
    | Sum.inr (Sum.inl j), Sum.inr j' => if j = j' then -1 else 0
    | Sum.inr (Sum.inr j), Sum.inl i => -D j i
    | Sum.inr (Sum.inr j), Sum.inr j' => if j = j' then 1 else 0
  let rhs : Fin m ⊕ k ⊕ k → ℚ := Sum.elim b (Sum.elim (-c₁) c₂)
  have heq : prodSumEquiv n k '' S =
      (M.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun r ↦ (rhs r : ℝ)) := by
    ext z
    have himg : z ∈ prodSumEquiv n k '' S ↔ (prodSumEquiv n k).symm z ∈ S :=
      ⟨fun ⟨p, hp, hpe⟩ ↦ hpe ▸ by simpa using hp,
        fun h ↦ ⟨(prodSumEquiv n k).symm z, h, (prodSumEquiv n k).apply_symm_apply z⟩⟩
    rw [himg, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Set.mem_ofPred_eq,
      prodSumEquiv_symm_apply, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
      Sum.forall, Sum.forall]
    simp only [M, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Rat.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Rat.cast_neg, Rat.cast_one, apply_ite, neg_mul, one_mul,
      ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib,
      Function.comp_apply]
    refine and_congr Iff.rfl (and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun j ↦ ?_)) <;>
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  change TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (n ⊕ k)) (prodSumEquiv n k '' S)
  rw [heq]; exact isRationalPolyhedron_rat_halfspacePolyhedron M rhs

/-- Rational polyhedrality of `prodSumEquiv n k '' intervalLiftSet P C D` for rational matrices
`C D : Matrix k n ℚ`. -/
theorem isRationalPolyhedron_image_prodSumEquiv_intervalLiftSet_ratMatrix
    [Fintype n] [Finite k] {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt n) P) (C D : Matrix k n ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (n ⊕ k))
      (prodSumEquiv n k '' intervalLiftSet P
        (C.map (Rat.cast : ℚ → ℝ)).mulVecLin (D.map (Rat.cast : ℚ → ℝ)).mulVecLin) := by
  let _ := Fintype.ofFinite k
  obtain ⟨m, A, b, rfl⟩ := isRationalPolyhedron_iff_exists_rat_matrix.mp hP
  have heq : prodSumEquiv n k ''
      intervalLiftSet ((A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)))
        (C.map (Rat.cast : ℚ → ℝ)).mulVecLin (D.map (Rat.cast : ℚ → ℝ)).mulVecLin =
      prodSumEquiv n k '' {p : (n → ℝ) × (k → ℝ) |
        p.1 ∈ (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∧
        (∀ j, ((C.map (Rat.cast : ℚ → ℝ)) *ᵥ p.1) j + ((0 : k → ℚ) j : ℝ) ≤ p.2 j) ∧
        (∀ j, p.2 j ≤ ((D.map (Rat.cast : ℚ → ℝ)) *ᵥ p.1) j + ((0 : k → ℚ) j : ℝ))} := by
    congr 1; ext ⟨x, y⟩; simp [mem_intervalLiftSet_iff, Pi.le_def]
  rw [heq]; exact isRationalPolyhedron_offset_interval_rat A b C D 0 0

private lemma exists_rat_matrix_of_isRationalLinearMap [Fintype n] [Finite k]
    {C : (n → ℝ) →ₗ[ℝ] (k → ℝ)}
    (hC : TauCeti.Toric.IsRationalLinearMap (Pi.isIntegralLatticeInt n)
      (Pi.isIntegralLatticeInt k) C) :
    ∃ Cm : Matrix k n ℚ, (Cm.map (Rat.cast : ℚ → ℝ)).mulVecLin = C := by
  classical
  let _ := Fintype.ofFinite k
  choose c hc using fun j : k ↦
    exists_rat_dotProduct_of_rational (hC.map_functional (isRationalFunctional_proj_coord j))
  refine ⟨Matrix.of c, LinearMap.ext fun x ↦ funext fun j ↦ ?_⟩
  simpa [Matrix.mulVec, dotProduct] using (hc j x).symm

/-- Rational polyhedrality of `prodSumEquiv n k '' intervalLiftSet P C D` for rational linear
maps `C D : (n → ℝ) →ₗ[ℝ] (k → ℝ)`. -/
theorem isRationalPolyhedron_image_prodSumEquiv_intervalLiftSet [Finite n] [Finite k]
    {P : Set (n → ℝ)} (hP : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt n) P)
    {C D : (n → ℝ) →ₗ[ℝ] (k → ℝ)}
    (hC : TauCeti.Toric.IsRationalLinearMap (Pi.isIntegralLatticeInt n)
      (Pi.isIntegralLatticeInt k) C)
    (hD : TauCeti.Toric.IsRationalLinearMap (Pi.isIntegralLatticeInt n)
      (Pi.isIntegralLatticeInt k) D) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (n ⊕ k))
      (prodSumEquiv n k '' intervalLiftSet P C D) := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite k
  obtain ⟨Cm, rfl⟩ := exists_rat_matrix_of_isRationalLinearMap hC
  obtain ⟨Dm, rfl⟩ := exists_rat_matrix_of_isRationalLinearMap hD
  exact isRationalPolyhedron_image_prodSumEquiv_intervalLiftSet_ratMatrix hP Cm Dm

/-- Affine graph rational polyhedrality for `y = C x + c` with rational `C` and `c : k → ℚ`. -/
theorem isRationalPolyhedron_image_prodSumEquiv_setOf_snd_eq_add_rat [Finite n] [Finite k]
    {P : Set (n → ℝ)} (hP : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt n) P)
    {C : (n → ℝ) →ₗ[ℝ] (k → ℝ)}
    (hC : TauCeti.Toric.IsRationalLinearMap (Pi.isIntegralLatticeInt n)
      (Pi.isIntegralLatticeInt k) C)
    (c : k → ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (n ⊕ k))
      (prodSumEquiv n k ''
        {p : (n → ℝ) × (k → ℝ) | p.1 ∈ P ∧ p.2 = C p.1 + fun j ↦ (c j : ℝ)}) := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite k
  obtain ⟨m, A, b, rfl⟩ := isRationalPolyhedron_iff_exists_rat_matrix.mp hP
  obtain ⟨Cm, rfl⟩ := exists_rat_matrix_of_isRationalLinearMap hC
  have heq : prodSumEquiv n k ''
      {p : (n → ℝ) × (k → ℝ) |
        p.1 ∈ (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∧
        p.2 = (Cm.map (Rat.cast : ℚ → ℝ)).mulVecLin p.1 + fun j ↦ (c j : ℝ)} =
      prodSumEquiv n k '' {p : (n → ℝ) × (k → ℝ) |
        p.1 ∈ (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∧
        (∀ j, ((Cm.map (Rat.cast : ℚ → ℝ)) *ᵥ p.1) j + (c j : ℝ) ≤ p.2 j) ∧
        (∀ j, p.2 j ≤ ((Cm.map (Rat.cast : ℚ → ℝ)) *ᵥ p.1) j + (c j : ℝ))} := by
    congr 1; ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Matrix.mulVecLin_apply, and_congr_right_iff]
    exact fun _ ↦ ⟨fun hy ↦ hy ▸ ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
      fun ⟨h1, h2⟩ ↦ funext fun j ↦ le_antisymm (h2 j) (h1 j)⟩
  rw [heq]; exact isRationalPolyhedron_offset_interval_rat A b Cm Cm c c

end IntervalLiftSpecializations

/-! ### Conic right-hand-side scaling lift -/

section ConicScaleLift

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- The unit slice `{x ∈ K | ∀ j, L j x ≤ 1}` of `K` cut out by `L : ι → Module.Dual ℝ E`. -/
@[expose] def unitSlice (K : Set E) (L : ι → Module.Dual ℝ E) : Set E := {x ∈ K | ∀ j, L j x ≤ 1}

/-- Membership characterization for `unitSlice`. -/
@[grind =] lemma mem_unitSlice_iff {K : Set E} {L : ι → Module.Dual ℝ E} {x : E} :
    x ∈ unitSlice K L ↔ x ∈ K ∧ ∀ j, L j x ≤ 1 := Iff.rfl

/-- If `K` is convex, then `unitSlice K L` is convex. -/
theorem convex_unitSlice {K : Set E} (hK : Convex ℝ K) (L : ι → Module.Dual ℝ E) :
    Convex ℝ (unitSlice K L) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨hK hx₁.1 hx₂.1 ha hb hab, fun j ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hx₁.2 j) ha, mul_le_mul_of_nonneg_left (hx₂.2 j) hb]

/-- Conic right-hand-side scaling lift `{p : E × ℝ | p.1 ∈ K ∧ (∀ j, L j p.1 ≤ p.2) ∧ p.2 ≤ 1}`.
-/
@[expose] def conicScaleLiftSet (K : Set E) (L : ι → Module.Dual ℝ E) : Set (E × ℝ) :=
  {p | p.1 ∈ K ∧ (∀ j, L j p.1 ≤ p.2) ∧ p.2 ≤ 1}

/-- Membership characterization for `conicScaleLiftSet`. -/
@[grind =] lemma mem_conicScaleLiftSet_iff {K : Set E} {L : ι → Module.Dual ℝ E}
    {p : E × ℝ} : p ∈ conicScaleLiftSet K L ↔ p.1 ∈ K ∧ (∀ j, L j p.1 ≤ p.2) ∧ p.2 ≤ 1 := Iff.rfl

/-- If `K` is convex, then `conicScaleLiftSet K L` is convex. -/
theorem convex_conicScaleLiftSet {K : Set E} (hK : Convex ℝ K) (L : ι → Module.Dual ℝ E) :
    Convex ℝ (conicScaleLiftSet K L) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨hK hp₁.1 hp₂.1 ha hb hab, fun j ↦ ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp₁.2.1 j) ha)
      (mul_le_mul_of_nonneg_left (hp₂.2.1 j) hb)
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hp₁.2.2 ha, mul_le_mul_of_nonneg_left hp₂.2.2 hb]

/-- **Scalar bounds on `conicScaleLiftSet`.** For a nonempty family `L` nonnegative on `K`, every
point `p ∈ conicScaleLiftSet K L` satisfies `0 ≤ p.2 ∧ p.2 ≤ 1`. -/
theorem zero_le_snd_and_snd_le_one_of_mem_conicScaleLiftSet [Nonempty ι]
    {K : Set E} {L : ι → Module.Dual ℝ E} (hL_nonneg : ∀ x ∈ K, ∀ j, 0 ≤ L j x)
    {p : E × ℝ} (hp : p ∈ conicScaleLiftSet K L) : 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›; exact ⟨(hL_nonneg p.1 hp.1 j₀).trans (hp.2.1 j₀), hp.2.2⟩

private lemma zero_le_snd_of_hL_zero [Nonempty ι] {K : Set E} {L : ι → Module.Dual ℝ E}
    (hL_zero : ∀ x ∈ K, (∀ j, L j x ≤ 0) → x = 0) {p : E × ℝ}
    (hp : p ∈ conicScaleLiftSet K L) : 0 ≤ p.2 := by
  by_contra hneg; push Not at hneg
  have hp1 : p.1 = 0 := hL_zero p.1 hp.1 fun j ↦ (hp.2.1 j).trans hneg.le
  obtain ⟨j₀⟩ := ‹Nonempty ι›; have h0 := hp.2.1 j₀; rw [hp1, map_zero] at h0; linarith

/-- Forward extreme-point projection for `conicScaleLiftSet`. -/
theorem mem_extremePoints_conicScaleLiftSet_imp {K : Set E} (hK0 : (0 : E) ∈ K)
    (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (L : ι → Module.Dual ℝ E)
    {p : E × ℝ} (hp : p ∈ Set.extremePoints ℝ (conicScaleLiftSet K L)) :
    (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 ∈ Set.extremePoints ℝ (unitSlice K L) ∧ p.2 = 1) := by
  rcases hp with ⟨hp_mem, hp_ext⟩
  have h0_mem : ((0 : E), (0 : ℝ)) ∈ conicScaleLiftSet K L := ⟨hK0, fun j ↦ by simp, zero_le_one⟩
  rcases le_or_gt p.2 0 with ht0 | ht_gt
  · have hscale {c : ℝ} (hc : 0 ≤ c) : (c • p.1, c * p.2) ∈ conicScaleLiftSet K L := by
      refine ⟨hK_smul c hc _ hp_mem.1, fun j ↦ ?_,
        (mul_nonpos_of_nonneg_of_nonpos hc ht0).trans zero_le_one⟩
      simpa [map_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left (hp_mem.2.1 j) hc
    have hseg : p ∈ openSegment ℝ ((1 / 2 : ℝ) • p.1, (1 / 2 : ℝ) * p.2)
        ((3 / 2 : ℝ) • p.1, (3 / 2 : ℝ) * p.2) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, Prod.ext
        (by simp only [Prod.fst_add, Prod.smul_fst, smul_smul, ← add_smul]; norm_num)
        (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)⟩
    have heq := hp_ext (hscale (by norm_num)) (hscale (by norm_num)) hseg
    have hp2 : p.2 = 0 := by linarith [congrArg Prod.snd heq]
    have hhalf : (1 / 2 : ℝ) • p.1 = 0 := by
      calc (1 / 2 : ℝ) • p.1 = p.1 - (1 / 2 : ℝ) • p.1 := by module
        _ = 0 := sub_eq_zero.mpr (congrArg Prod.fst heq).symm
    exact Or.inl ⟨(smul_eq_zero.mp hhalf).resolve_left (by norm_num), hp2⟩
  · rcases hp_mem.2.2.eq_or_lt with ht1 | ht_lt1
    · refine Or.inr ⟨⟨⟨hp_mem.1, fun j ↦ ht1 ▸ hp_mem.2.1 j⟩,
          fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hm⟩ ↦ ?_⟩, ht1⟩
      have hp₁ : (x₁, (1 : ℝ)) ∈ conicScaleLiftSet K L := ⟨hx₁.1, hx₁.2, le_rfl⟩
      have hp₂ : (x₂, (1 : ℝ)) ∈ conicScaleLiftSet K L := ⟨hx₂.1, hx₂.2, le_rfl⟩
      exact congrArg Prod.fst (hp_ext hp₁ hp₂
        ⟨a, b, ha, hb, hab, Prod.ext (by simpa using hm) (by simp [ht1, hab])⟩)
    · have hx_hat : (p.2⁻¹ • p.1, (1 : ℝ)) ∈ conicScaleLiftSet K L := by
        refine ⟨hK_smul _ (inv_nonneg.mpr ht_gt.le) _ hp_mem.1, fun j ↦ ?_, le_rfl⟩
        rw [map_smul, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_left (hp_mem.2.1 j) (inv_nonneg.mpr ht_gt.le)).trans_eq
          (inv_mul_cancel₀ ht_gt.ne')
      have hseg : p ∈ openSegment ℝ ((0 : E), (0 : ℝ)) (p.2⁻¹ • p.1, (1 : ℝ)) :=
        ⟨1 - p.2, p.2, sub_pos.mpr ht_lt1, ht_gt, sub_add_cancel 1 p.2,
          Prod.ext (by simp [smul_smul, mul_inv_cancel₀ ht_gt.ne']) (by simp)⟩
      exact False.elim (ht_gt.ne' (congrArg Prod.snd (hp_ext h0_mem hx_hat hseg)).symm)

/-- **Extreme-point characterization of `conicScaleLiftSet`.** `p ∈ Set.extremePoints ℝ
(conicScaleLiftSet K L)` iff `(p.1 = 0 ∧ p.2 = 0) ∨ (p.1 ∈ Set.extremePoints ℝ (unitSlice K L) ∧
p.2 = 1)`. -/
theorem mem_extremePoints_conicScaleLiftSet_iff [Nonempty ι] {K : Set E} (hK0 : (0 : E) ∈ K)
    (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) {L : ι → Module.Dual ℝ E}
    (hL_zero : ∀ x ∈ K, (∀ j, L j x ≤ 0) → x = 0) {p : E × ℝ} :
    p ∈ Set.extremePoints ℝ (conicScaleLiftSet K L) ↔
      (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 ∈ Set.extremePoints ℝ (unitSlice K L) ∧ p.2 = 1) := by
  refine ⟨mem_extremePoints_conicScaleLiftSet_imp hK0 hK_smul L, ?_⟩
  rintro (⟨hp1, hp2⟩ | ⟨⟨hx_mem, hx_ext⟩, hp2⟩)
  · have hp_eq : p = (0, 0) := Prod.ext hp1 hp2
    have hp_mem : p ∈ conicScaleLiftSet K L := by
      rw [hp_eq]; exact ⟨hK0, fun j ↦ by simp, zero_le_one⟩
    refine ⟨hp_mem, fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hsnd : a * p₁.2 + b * p₂.2 = 0 := by
      simpa [smul_eq_mul, hp2] using congrArg Prod.snd hmix
    have ht₁ := (eq_of_combo_ge ha hb hab (zero_le_snd_of_hL_zero hL_zero hp₁)
      (zero_le_snd_of_hL_zero hL_zero hp₂) hsnd).1
    exact Prod.ext ((hL_zero p₁.1 hp₁.1 fun j ↦ ht₁ ▸ hp₁.2.1 j).trans hp1.symm)
      (ht₁.trans hp2.symm)
  · have hp_eq : p = (p.1, 1) := Prod.ext rfl hp2
    have hp_mem : p ∈ conicScaleLiftSet K L := by
      rw [hp_eq]; exact ⟨hx_mem.1, hx_mem.2, le_rfl⟩
    refine ⟨hp_mem, fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hsnd : a * p₁.2 + b * p₂.2 = 1 := by
      simpa [smul_eq_mul, hp2] using congrArg Prod.snd hmix
    obtain ⟨ht₁, ht₂⟩ := eq_of_combo_le ha hb hab hp₁.2.2 hp₂.2.2 hsnd
    exact Prod.ext (hx_ext ⟨hp₁.1, fun j ↦ ht₁ ▸ hp₁.2.1 j⟩ ⟨hp₂.1, fun j ↦ ht₂ ▸ hp₂.2.1 j⟩
      ⟨a, b, ha, hb, hab, congrArg Prod.fst hmix⟩) (ht₁.trans hp2.symm)

/-- **Convex-hull lift for `conicScaleLiftSet`.** If `unitSlice K L = convexHull ℝ S`, then
`conicScaleLiftSet K L = convexHull ℝ (insert (0, 0) ((fun x ↦ (x, 1)) '' S))`. -/
theorem conicScaleLiftSet_eq_convexHull [Nonempty ι] {K : Set E} (hK0 : (0 : E) ∈ K)
    (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (hK_conv : Convex ℝ K)
    {L : ι → Module.Dual ℝ E} (hL_zero : ∀ x ∈ K, (∀ j, L j x ≤ 0) → x = 0)
    {S : Set E} (hS : unitSlice K L = convexHull ℝ S) :
    conicScaleLiftSet K L = convexHull ℝ (insert ((0 : E), (0 : ℝ)) ((fun x ↦ (x, 1)) '' S)) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_conicScaleLiftSet hK_conv L))
  · rintro ⟨x, t⟩ hp
    rcases (zero_le_snd_of_hL_zero hL_zero hp).eq_or_lt with rfl | ht_pos
    · rw [hL_zero x hp.1 fun j ↦ hp.2.1 j]; exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    · have hx_hat : t⁻¹ • x ∈ unitSlice K L := by
        refine ⟨hK_smul _ (inv_nonneg.mpr ht_pos.le) _ hp.1, fun j ↦ ?_⟩
        rw [map_smul, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_left (hp.2.1 j) (inv_nonneg.mpr ht_pos.le)).trans_eq
          (inv_mul_cancel₀ ht_pos.ne')
      let liftMap : E →ᵃ[ℝ] (E × ℝ) :=
        (LinearMap.inl ℝ E ℝ).toAffineMap + AffineMap.const ℝ E (0, 1)
      have hlift_apply (y : E) : liftMap y = (y, (1 : ℝ)) := by simp [liftMap]
      have hx1 : (t⁻¹ • x, (1 : ℝ)) ∈
          convexHull ℝ (insert ((0 : E), (0 : ℝ)) ((fun x ↦ (x, 1)) '' S)) := by
        have hmem_img : (t⁻¹ • x, (1 : ℝ)) ∈ liftMap '' convexHull ℝ S :=
          ⟨t⁻¹ • x, hS ▸ hx_hat, hlift_apply _⟩
        have hsub : liftMap '' S ⊆ insert ((0 : E), (0 : ℝ)) ((fun x ↦ (x, 1)) '' S) := by
          rintro _ ⟨y, hy, rfl⟩
          exact Set.mem_insert_of_mem _ ⟨y, hy, (hlift_apply y).symm⟩
        rw [AffineMap.image_convexHull] at hmem_img
        exact convexHull_mono hsub hmem_img
      rw [← show (1 - t) • ((0 : E), (0 : ℝ)) + t • (t⁻¹ • x, (1 : ℝ)) = (x, t) from
        Prod.ext (by simp [smul_smul, mul_inv_cancel₀ ht_pos.ne']) (by simp)]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_insert _ _)) hx1
        (sub_nonneg.mpr hp.2.2) ht_pos.le (sub_add_cancel 1 t)
  · rintro p (rfl | ⟨x, hxS, rfl⟩)
    · exact ⟨hK0, fun j ↦ by simp, zero_le_one⟩
    · have hx : x ∈ unitSlice K L := hS ▸ subset_convexHull ℝ S hxS
      exact ⟨hx.1, hx.2, le_rfl⟩

end ConicScaleLift

/-! ### Mixed-integer, integer, and rational polyhedron specializations for `conicScaleLiftSet` -/

section ConicScaleLiftSpecializations

variable {n ι : Type*}

/-- If `unitSlice K L = mixedIntegerHull I (unitSlice K L)`, every extreme point `p` of
`conicScaleLiftSet K L` satisfies `p.1 ∈ mixedIntPoints I` and `p.2 = 0 ∨ p.2 = 1`. -/
theorem mem_extremePoints_conicScaleLiftSet_mixedIntPoints {I : Set n} {K : Set (n → ℝ)}
    (hK0 : (0 : n → ℝ) ∈ K) (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    {L : ι → Module.Dual ℝ (n → ℝ)}
    (hslice : unitSlice K L = mixedIntegerHull I (unitSlice K L)) {p : (n → ℝ) × ℝ}
    (hp : p ∈ Set.extremePoints ℝ (conicScaleLiftSet K L)) :
    p.1 ∈ mixedIntPoints I ∧ (p.2 = 0 ∨ p.2 = 1) := by
  rcases mem_extremePoints_conicScaleLiftSet_imp hK0 hK_smul L hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · exact ⟨hp1 ▸ fun _ _ ↦ ⟨0, Int.cast_zero⟩, Or.inl hp2⟩
  · rw [hslice, mixedIntegerHull_def] at hp1
    exact ⟨(extremePoints_convexHull_subset hp1).2, Or.inr hp2⟩

/-- Pure integer specialization: if `unitSlice K L = integerHull (unitSlice K L)`, every extreme
point `p` of `conicScaleLiftSet K L` has `p.1 ∈ intPoints n` and `p.2 = 0 ∨ p.2 = 1`. -/
theorem mem_extremePoints_conicScaleLiftSet_intPoints {K : Set (n → ℝ)}
    (hK0 : (0 : n → ℝ) ∈ K) (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    {L : ι → Module.Dual ℝ (n → ℝ)}
    (hslice : unitSlice K L = integerHull (unitSlice K L)) {p : (n → ℝ) × ℝ}
    (hp : p ∈ Set.extremePoints ℝ (conicScaleLiftSet K L)) :
    p.1 ∈ intPoints n ∧ (p.2 = 0 ∨ p.2 = 1) := by
  rw [← mixedIntegerHull_univ] at hslice
  simpa only [mixedIntPoints_univ] using
    mem_extremePoints_conicScaleLiftSet_mixedIntPoints hK0 hK_smul hslice hp

/-- Mixed-integer hull invariance under `prodScalarSumEquiv`. -/
theorem mixedIntegerHull_image_prodScalarSumEquiv_conicScaleLiftSet [Nonempty ι] {I : Set n}
    {K : Set (n → ℝ)} (hK0 : (0 : n → ℝ) ∈ K)
    (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (hK_conv : Convex ℝ K)
    {L : ι → Module.Dual ℝ (n → ℝ)} (hL_zero : ∀ x ∈ K, (∀ j, L j x ≤ 0) → x = 0)
    (hslice : unitSlice K L = mixedIntegerHull I (unitSlice K L)) :
    mixedIntegerHull (Sum.inl '' I ∪ {Sum.inr ()})
        (prodScalarSumEquiv n '' conicScaleLiftSet K L) =
      prodScalarSumEquiv n '' conicScaleLiftSet K L := by
  let e := prodScalarSumEquiv n
  refine Set.Subset.antisymm (mixedIntegerHull_subset_of_convex
    ((convex_conicScaleLiftSet hK_conv L).linear_image e.toLinearMap)) ?_
  have hlift := conicScaleLiftSet_eq_convexHull hK0 hK_smul hK_conv hL_zero
    (hslice.trans (mixedIntegerHull_def I (unitSlice K L)))
  have himg_lift : e '' conicScaleLiftSet K L =
      convexHull ℝ (e '' insert ((0 : n → ℝ), (0 : ℝ))
        ((fun x ↦ (x, 1)) '' (unitSlice K L ∩ mixedIntPoints I))) :=
    hlift ▸ LinearMap.image_convexHull e.toLinearMap _
  rw [mixedIntegerHull_def]; nth_rw 1 [himg_lift]
  refine convexHull_mono ?_
  rintro _ ⟨p, rfl | ⟨x, ⟨hx_slice, hxI⟩, rfl⟩, rfl⟩
  · exact ⟨⟨((0 : n → ℝ), (0 : ℝ)), ⟨hK0, fun j ↦ by simp, zero_le_one⟩, rfl⟩,
      prodScalarSumEquiv_mem_mixedIntPoints_iff.mpr
        ⟨fun _ _ ↦ ⟨0, Int.cast_zero⟩, 0, Int.cast_zero⟩⟩
  · exact ⟨⟨(x, (1 : ℝ)), ⟨hx_slice.1, hx_slice.2, le_rfl⟩, rfl⟩,
      prodScalarSumEquiv_mem_mixedIntPoints_iff.mpr ⟨hxI, 1, Int.cast_one⟩⟩

/-- Pure integer hull invariance under `prodScalarSumEquiv`. -/
theorem integerHull_image_prodScalarSumEquiv_conicScaleLiftSet [Nonempty ι] {K : Set (n → ℝ)}
    (hK0 : (0 : n → ℝ) ∈ K) (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    (hK_conv : Convex ℝ K) {L : ι → Module.Dual ℝ (n → ℝ)}
    (hL_zero : ∀ x ∈ K, (∀ j, L j x ≤ 0) → x = 0)
    (hslice : unitSlice K L = integerHull (unitSlice K L)) :
    integerHull (prodScalarSumEquiv n '' conicScaleLiftSet K L) =
      prodScalarSumEquiv n '' conicScaleLiftSet K L := by
  have huniv : (Set.univ : Set (n ⊕ Unit)) = Sum.inl '' (Set.univ : Set n) ∪ {Sum.inr ()} := by
    ext j; rcases j with i | ⟨⟩ <;> simp
  rw [← mixedIntegerHull_univ, huniv]
  exact mixedIntegerHull_image_prodScalarSumEquiv_conicScaleLiftSet hK0 hK_smul hK_conv hL_zero
    (by simpa using hslice)

/-- Rational polyhedrality of `prodScalarSumEquiv n '' conicScaleLiftSet K L`. -/
theorem isRationalPolyhedron_image_prodScalarSumEquiv_conicScaleLiftSet [Finite n] [Finite ι]
    {K : Set (n → ℝ)} (hK : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt n) K)
    {L : ι → Module.Dual ℝ (n → ℝ)}
    (hL : ∀ j, TauCeti.Toric.IsRationalFunctional (Pi.isIntegralLatticeInt n) (L j)) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (n ⊕ Unit))
      (prodScalarSumEquiv n '' conicScaleLiftSet K L) := by
  classical
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite ι
  obtain ⟨m, A, b, rfl⟩ := isRationalPolyhedron_iff_exists_rat_matrix.mp hK
  choose c hc using fun j : ι ↦ exists_rat_dotProduct_of_rational (hL j)
  let S := conicScaleLiftSet ((A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) L
  let M : Matrix (Fin m ⊕ ι ⊕ Unit) (n ⊕ Unit) ℚ := Matrix.of fun r s ↦ match r, s with
    | Sum.inl i, Sum.inl k => A i k | Sum.inl _, Sum.inr () => 0
    | Sum.inr (Sum.inl j), Sum.inl k => c j k | Sum.inr (Sum.inl _), Sum.inr () => -1
    | Sum.inr (Sum.inr ()), Sum.inl _ => 0 | Sum.inr (Sum.inr ()), Sum.inr () => 1
  let rhs : Fin m ⊕ ι ⊕ Unit → ℚ := Sum.elim b (Sum.elim 0 (fun _ ↦ 1))
  have heq : prodScalarSumEquiv n '' S =
      (M.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun r ↦ (rhs r : ℝ)) := by
    ext z
    have himg : z ∈ prodScalarSumEquiv n '' S ↔ (prodScalarSumEquiv n).symm z ∈ S :=
      ⟨fun ⟨p, hp, hpe⟩ ↦ hpe ▸ by simpa using hp,
        fun h ↦ ⟨(prodScalarSumEquiv n).symm z, h, (prodScalarSumEquiv n).apply_symm_apply z⟩⟩
    rw [himg, mem_conicScaleLiftSet_iff, prodScalarSumEquiv_symm_apply,
      Matrix.mem_halfspacePolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.le_def,
      Sum.forall, Sum.forall]
    simp only [M, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.map_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Rat.cast_zero,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, Rat.cast_neg, Rat.cast_one, neg_mul,
      one_mul, Function.comp_apply, hc]
    refine and_congr Iff.rfl (and_congr (forall_congr' fun j ↦ ?_) ⟨fun h _ ↦ h, fun h ↦ h ()⟩)
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  change TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (n ⊕ Unit))
    (prodScalarSumEquiv n '' S)
  rw [heq]; exact isRationalPolyhedron_rat_halfspacePolyhedron M rhs

end ConicScaleLiftSpecializations

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → ℝ` -/

section Witnesses

private def fin2Quad : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

private lemma nonneg_quadrant_cone :
    (0 : Fin 2 → ℝ) ∈ fin2Quad ∧ (∀ c : ℝ, 0 ≤ c → ∀ x ∈ fin2Quad, c • x ∈ fin2Quad) ∧
      Convex ℝ fin2Quad :=
  ⟨⟨le_rfl, le_rfl⟩, fun _ hc _ hx ↦ ⟨mul_nonneg hc hx.1, mul_nonneg hc hx.2⟩,
    fun _ hx _ hy _ _ ha hb _ ↦ ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩⟩

private lemma intPair_mem_intPoints (a b : ℤ) : ![(a : ℝ), (b : ℝ)] ∈ intPoints (Fin 2) :=
  mem_intPoints_iff.mpr fun j ↦ by fin_cases j <;> [exact ⟨a, rfl⟩; exact ⟨b, rfl⟩]

private lemma unitBox_fin_two_eq_integerHull :
    Set.Icc (0 : Fin 2 → ℝ) 1 = integerHull (Set.Icc (0 : Fin 2 → ℝ) 1) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (integerHull_subset_of_convex (convex_Icc _ _))
  rw [integerHull_def]
  let w : Fin 4 → ℝ := ![(1 - x 0) * (1 - x 1), x 0 * (1 - x 1), (1 - x 0) * x 1, x 0 * x 1]
  let z : Fin 4 → (Fin 2 → ℝ) := ![0, ![1, 0], ![0, 1], 1]
  have hw0 (i : Fin 4) : 0 ≤ w i := by
    have h00 : 0 ≤ x 0 := hx.1 0; have h01 : 0 ≤ 1 - x 0 := sub_nonneg.mpr (hx.2 0)
    have h10 : 0 ≤ x 1 := hx.1 1; have h11 : 0 ≤ 1 - x 1 := sub_nonneg.mpr (hx.2 1)
    fin_cases i <;> dsimp [w] <;> exact mul_nonneg (by assumption) (by assumption)
  have hz_mem (i : Fin 4) : z i ∈ Set.Icc (0 : Fin 2 → ℝ) 1 ∩ intPoints (Fin 2) := by
    fin_cases i
    · exact ⟨⟨le_rfl, fun _ ↦ zero_le_one⟩, zero_mem_intPoints⟩
    · exact ⟨⟨by simp [Pi.le_def, Fin.forall_fin_two, z],
          by simp [Pi.le_def, Fin.forall_fin_two, z]⟩,
        by simpa [z] using intPair_mem_intPoints 1 0⟩
    · exact ⟨⟨by simp [Pi.le_def, Fin.forall_fin_two, z],
          by simp [Pi.le_def, Fin.forall_fin_two, z]⟩,
        by simpa [z] using intPair_mem_intPoints 0 1⟩
    · exact ⟨⟨fun _ ↦ zero_le_one, le_rfl⟩, ⟨fun _ ↦ 1, by ext j; simp [z]⟩⟩
  exact mem_convexHull_of_exists_fintype w z hw0 (by simp [Fin.sum_univ_four, w]; ring) hz_mem
    (by ext j; fin_cases j <;> simp [Fin.sum_univ_four, w, z] <;> ring)

/-- Nontrivial positive witness on `Fin 2 → ℝ` for `intervalLiftSet`. -/
private theorem exists_nontrivial_intervalLiftSet_positive :
    ∃ (I : Set (Fin 2)) (P : Set (Fin 2 → ℝ)) (C D : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)),
      Nontrivial ((Fin 2 → ℝ) × (Fin 1 → ℝ)) ∧
        TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin 2)) P ∧
        P = mixedIntegerHull I P ∧ (∀ x ∈ P, C x ≤ D x) ∧
        (![1, (1 / 2 : ℝ)], ![(1 : ℝ)]) ∈ intervalLiftSet P C D ∧
        mixedIntegerHull (Sum.inl '' I) (prodSumEquiv (Fin 2) (Fin 1) '' intervalLiftSet P C D) =
          prodSumEquiv (Fin 2) (Fin 1) '' intervalLiftSet P C D ∧
        TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin 2 ⊕ Fin 1))
          (prodSumEquiv (Fin 2) (Fin 1) '' intervalLiftSet P C D) := by
  let I : Set (Fin 2) := {0}; let P : Set (Fin 2 → ℝ) := Set.Icc 0 1
  let Dm : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
  let D : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := (Dm.map (Rat.cast : ℚ → ℝ)).mulVecLin
  have hP_mixed : P = mixedIntegerHull I P := Set.Subset.antisymm (by
    calc P = integerHull P := unitBox_fin_two_eq_integerHull
      _ ⊆ mixedIntegerHull I P := by
        rw [integerHull_def, mixedIntegerHull_def, ← mixedIntPoints_univ]
        exact convexHull_mono (Set.inter_subset_inter_right P
          (mixedIntPoints_anti (Set.subset_univ I))))
    (mixedIntegerHull_subset_of_convex (convex_Icc _ _))
  have hCD : ∀ x ∈ P, (0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) x ≤ D x := fun x hx j ↦ by
    fin_cases j; simp only [LinearMap.zero_apply, Pi.zero_apply, D, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Dm, Rat.cast_one, one_mul,
      Fin.sum_univ_two]
    exact add_nonneg (hx.1 0) (hx.1 1)
  have hpt : (![1, (1 / 2 : ℝ)], ![(1 : ℝ)]) ∈ intervalLiftSet P 0 D :=
    ⟨⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
      fun j ↦ by fin_cases j; norm_num,
      fun j ↦ by fin_cases j; simp [D, Dm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have h0_rat : TauCeti.Toric.IsRationalLinearMap (Pi.isIntegralLatticeInt (Fin 2))
      (Pi.isIntegralLatticeInt (Fin 1)) (0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) :=
    (TauCeti.Toric.isRationalLinearMap_iff _ _ _).mpr fun _ _ ↦ by simp
  exact ⟨I, P, 0, D, inferInstance, isRationalPolyhedron_Icc_zero_one_fin_two, hP_mixed, hCD, hpt,
    mixedIntegerHull_image_prodSumEquiv_intervalLiftSet hP_mixed 0 D hCD,
    isRationalPolyhedron_image_prodSumEquiv_intervalLiftSet
      isRationalPolyhedron_Icc_zero_one_fin_two h0_rat (isRationalLinearMap_rat_mulVecLin Dm)⟩

/-- Sharpness counterexample on `Fin 2 → ℝ` when `∀ x ∈ P, C x ≤ D x` fails. -/
private theorem exists_intervalLiftSet_sharpness_not_le :
    ∃ (P : Set (Fin 2 → ℝ)) (C D : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
      (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)),
      Nontrivial ((Fin 2 → ℝ) × (Fin 1 → ℝ)) ∧ P = integerHull P ∧ ¬ (∀ x ∈ P, C x ≤ D x) ∧
        p ∈ Set.extremePoints ℝ (intervalLiftSet P C D) ∧
        p.1 ∉ Set.extremePoints ℝ P ∧ p.1 ∉ intPoints (Fin 2) ∧
        intervalLiftSet P C D ≠
          convexHull ℝ {q ∈ intervalLiftSet P C D | q.1 ∈ intPoints (Fin 2)} := by
  let P : Set (Fin 2 → ℝ) := Set.Icc 0 1
  let C : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun x _ ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let D : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun x _ ↦ 2 * x 1, map_add' := fun _ _ ↦ by ext; simp [mul_add],
      map_smul' := fun _ _ ↦ by ext; simp; ring }
  let p : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (![1, (1 / 2 : ℝ)], ![(1 : ℝ)])
  have hmemP {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : ![a, b] ∈ P :=
    ⟨fun j ↦ by fin_cases j <;> simp [ha0, hb0], fun j ↦ by fin_cases j <;> simp [ha1, hb1]⟩
  have hnot_CD : ¬ (∀ x ∈ P, C x ≤ D x) := fun h ↦ by
    have hle := h ![1, 0] (hmemP zero_le_one le_rfl le_rfl zero_le_one) 0
    simp only [C, D, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero] at hle
    norm_num at hle
  have hp_ext : p ∈ Set.extremePoints ℝ (intervalLiftSet P C D) := by
    refine ⟨⟨hmemP zero_le_one le_rfl (by norm_num) (by norm_num),
      fun j ↦ by fin_cases j; simp [p, C], fun j ↦ by fin_cases j; simp [p, D]⟩, ?_⟩
    rintro p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hmix⟩
    obtain ⟨hp₁_0, hp₂_0⟩ := eq_of_combo_le ha hb hab (by simpa using hp₁.1.2 0)
      (by simpa using hp₂.1.2 0)
      (by simpa [p, smul_eq_mul] using congrFun (congrArg Prod.fst hmix) 0)
    have hge {q : (Fin 2 → ℝ) × (Fin 1 → ℝ)} (hq : q ∈ intervalLiftSet P C D) (hq0 : q.1 0 = 1) :
        1 / 2 ≤ q.1 1 := by
      have h1 := hq.2.1 0; have h2 := hq.2.2 0
      simp only [C, D, LinearMap.coe_mk, AddHom.coe_mk, hq0] at h1 h2; linarith
    have hp₁_1 : p₁.1 1 = 1 / 2 := (eq_of_combo_ge ha hb hab (hge hp₁ hp₁_0) (hge hp₂ hp₂_0)
      (by simpa [p, smul_eq_mul] using congrFun (congrArg Prod.fst hmix) 1)).1
    have hy₁_0 : p₁.2 0 = 1 := by
      have h1 := hp₁.2.1 0; have h2 := hp₁.2.2 0
      simp only [C, D, LinearMap.coe_mk, AddHom.coe_mk, hp₁_0, hp₁_1] at h1 h2; linarith
    exact Prod.ext (funext fun i ↦ by fin_cases i <;> simp [p, hp₁_0, hp₁_1])
      (funext fun i ↦ by fin_cases i; simp [p, hy₁_0])
  have hp1_not_ext : p.1 ∉ Set.extremePoints ℝ P := fun h ↦ by
    have heq := congrFun (h.2 (hmemP zero_le_one le_rfl le_rfl zero_le_one)
      (hmemP zero_le_one le_rfl zero_le_one le_rfl)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        by ext j; fin_cases j <;> norm_num [p]⟩) 1
    norm_num [p] at heq
  have hp1_not_int : p.1 ∉ intPoints (Fin 2) := fun h ↦ by
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp h 1
    have htwo : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast; linarith [show (z : ℝ) = 1 / 2 by simpa [p] using hz]
    have : 2 * z = 1 := Int.cast_injective htwo; omega
  have hne_conv :
      intervalLiftSet P C D ≠ convexHull ℝ {q ∈ intervalLiftSet P C D | q.1 ∈ intPoints (Fin 2)} :=
    fun hconv ↦ hp1_not_int (extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset
        (convexHull_min (Set.sep_subset _ _) (convex_intervalLiftSet (convex_Icc _ _) C D))
        ⟨hconv ▸ hp_ext.1, hp_ext⟩)).2
  exact ⟨P, C, D, p, inferInstance, unitBox_fin_two_eq_integerHull, hnot_CD, hp_ext, hp1_not_ext,
    hp1_not_int, hne_conv⟩

/-- Nontrivial positive witness on `Fin 2 → ℝ` for `conicScaleLiftSet`. -/
private theorem exists_nontrivial_conicScaleLiftSet_positive :
    ∃ (K : Set (Fin 2 → ℝ)) (L : Unit → Module.Dual ℝ (Fin 2 → ℝ)),
      Nontrivial ((Fin 2 → ℝ) × ℝ) ∧ (0 : Fin 2 → ℝ) ∈ K ∧
        (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) ∧ Convex ℝ K ∧
        (∀ x ∈ K, ∀ j, 0 ≤ L j x) ∧ (∀ x ∈ K, (∀ j, L j x ≤ 0) → x = 0) ∧
        unitSlice K L = integerHull (unitSlice K L) ∧
        (∀ p ∈ Set.extremePoints ℝ (conicScaleLiftSet K L),
          p.1 ∈ intPoints (Fin 2) ∧ (p.2 = 0 ∨ p.2 = 1)) ∧
        integerHull (prodScalarSumEquiv (Fin 2) '' conicScaleLiftSet K L) =
          prodScalarSumEquiv (Fin 2) '' conicScaleLiftSet K L ∧
        TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin 2 ⊕ Unit))
          (prodScalarSumEquiv (Fin 2) '' conicScaleLiftSet K L) := by
  let L : Unit → Module.Dual ℝ (Fin 2 → ℝ) := fun _ ↦
    (LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)) + (LinearMap.proj 1 : Module.Dual ℝ (Fin 2 → ℝ))
  obtain ⟨hK0, hK_smul, hK_conv⟩ := nonneg_quadrant_cone
  have hL_zero : ∀ x ∈ fin2Quad, (∀ j, L j x ≤ 0) → x = 0 := fun x hx hle ↦ by
    have hsum : x 0 + x 1 ≤ 0 := hle ()
    ext i; fin_cases i <;> simp <;> linarith [hx.1, hx.2, hsum]
  have hslice : unitSlice fin2Quad L = integerHull (unitSlice fin2Quad L) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (integerHull_subset_of_convex (convex_unitSlice hK_conv L))
    rw [integerHull_def]
    let w : Fin 3 → ℝ := ![1 - (x 0 + x 1), x 0, x 1]
    let z : Fin 3 → (Fin 2 → ℝ) := ![0, ![1, 0], ![0, 1]]
    have hw0 (i : Fin 3) : 0 ≤ w i := by
      have hsum : x 0 + x 1 ≤ 1 := hx.2 ()
      fin_cases i <;> dsimp [w] <;> linarith [hx.1.1, hx.1.2, hsum]
    have hz_mem (i : Fin 3) : z i ∈ unitSlice fin2Quad L ∩ intPoints (Fin 2) := by
      fin_cases i
      · exact ⟨⟨hK0, fun _ ↦ by simp [z]⟩, zero_mem_intPoints⟩
      · exact ⟨⟨⟨by simp [z], by simp [z]⟩, fun _ ↦ by simp [L, z]⟩,
          by simpa [z] using intPair_mem_intPoints 1 0⟩
      · exact ⟨⟨⟨by simp [z], by simp [z]⟩, fun _ ↦ by simp [L, z]⟩,
          by simpa [z] using intPair_mem_intPoints 0 1⟩
    exact mem_convexHull_of_exists_fintype w z hw0 (by simp [Fin.sum_univ_three, w]; ring) hz_mem
      (by ext j; fin_cases j <;> simp [Fin.sum_univ_three, w, z])
  have hK_rat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin 2)) fin2Quad := by
    have hK_eq : fin2Quad =
        (((-1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (fun _ ↦ ((0 : ℤ) : ℝ)) := by
      ext x; rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
      simp only [fin2Quad, Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply, Int.cast_neg,
        Int.cast_ite, Int.cast_one, Int.cast_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ⟨fun hx i ↦ by fin_cases i <;> simp <;> linarith [hx.1, hx.2],
        fun hx ↦ ⟨by simpa using hx 0, by simpa using hx 1⟩⟩
    rw [hK_eq]; exact isRationalPolyhedron_int_halfspacePolyhedron (-1) 0
  exact ⟨fin2Quad, L, inferInstance, hK0, hK_smul, hK_conv, fun _ hx _ ↦ add_nonneg hx.1 hx.2,
    hL_zero, hslice, fun _ hp ↦ mem_extremePoints_conicScaleLiftSet_intPoints hK0 hK_smul hslice hp,
    integerHull_image_prodScalarSumEquiv_conicScaleLiftSet hK0 hK_smul hK_conv hL_zero hslice,
    isRationalPolyhedron_image_prodScalarSumEquiv_conicScaleLiftSet hK_rat
      fun _ ↦ (isRationalFunctional_proj_coord 0).add (isRationalFunctional_proj_coord 1)⟩

/-- Sharpness counterexample on `Fin 2 → ℝ` when `∀ x ∈ K, ∀ j, 0 ≤ L j x` fails. -/
private theorem exists_conicScaleLiftSet_sharpness_not_nonneg :
    ∃ (K : Set (Fin 2 → ℝ)) (L : Unit → Module.Dual ℝ (Fin 2 → ℝ)) (p : (Fin 2 → ℝ) × ℝ),
      Nontrivial ((Fin 2 → ℝ) × ℝ) ∧ (0 : Fin 2 → ℝ) ∈ K ∧
        (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) ∧ Convex ℝ K ∧
        ¬ (∀ x ∈ K, ∀ j, 0 ≤ L j x) ∧ p ∈ conicScaleLiftSet K L ∧ p.2 < 0 ∧
        conicScaleLiftSet K L ≠
          convexHull ℝ (insert ((0 : Fin 2 → ℝ), (0 : ℝ)) ((fun x ↦ (x, 1)) '' unitSlice K L)) := by
  let L : Unit → Module.Dual ℝ (Fin 2 → ℝ) := fun _ ↦
    (LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)) - (LinearMap.proj 1 : Module.Dual ℝ (Fin 2 → ℝ))
  let p : (Fin 2 → ℝ) × ℝ := (![0, 1], -1)
  obtain ⟨hK0, hK_smul, hK_conv⟩ := nonneg_quadrant_cone
  have hnot_nonneg : ¬ (∀ x ∈ fin2Quad, ∀ j, 0 ≤ L j x) := fun h ↦ by
    have hle := h ![0, (1 : ℝ)] ⟨le_rfl, zero_le_one⟩ ()
    simp only [LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_nonneg, L] at hle
    norm_num at hle
  have hne_conv : conicScaleLiftSet fin2Quad L ≠
      convexHull ℝ (insert ((0 : Fin 2 → ℝ), (0 : ℝ))
        ((fun x ↦ (x, 1)) '' unitSlice fin2Quad L)) := by
    intro hconv
    have hsub : convexHull ℝ (insert ((0 : Fin 2 → ℝ), (0 : ℝ))
          ((fun x ↦ (x, 1)) '' unitSlice fin2Quad L)) ⊆ {q : (Fin 2 → ℝ) × ℝ | 0 ≤ q.2} :=
      convexHull_min (by rintro q (rfl | ⟨x, _, rfl⟩) <;> [exact show (0 : ℝ) ≤ 0 from le_rfl;
          exact show (0 : ℝ) ≤ 1 from zero_le_one])
        fun _ hq₁ _ hq₂ _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha hq₁) (mul_nonneg hb hq₂)
    have hp_nn : (0 : ℝ) ≤ p.2 := hsub (hconv ▸
      ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp [p, L], by norm_num⟩)
    norm_num [p] at hp_nn
  exact ⟨fin2Quad, L, p, inferInstance, hK0, hK_smul, hK_conv, hnot_nonneg,
    ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp [p, L], by norm_num⟩, by norm_num [p], hne_conv⟩

/-- Sharpness counterexample on `Fin 2 → ℝ` when `(∀ j, L j x ≤ 0) → x = 0` fails. -/
private theorem exists_conicScaleLiftSet_sharpness_not_zero_of_nonpos :
    ∃ (K : Set (Fin 2 → ℝ)) (L : Unit → Module.Dual ℝ (Fin 2 → ℝ)) (p : (Fin 2 → ℝ) × ℝ),
      Nontrivial ((Fin 2 → ℝ) × ℝ) ∧ (0 : Fin 2 → ℝ) ∈ K ∧
        (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) ∧ Convex ℝ K ∧
        (∀ x ∈ K, ∀ j, 0 ≤ L j x) ∧ ¬ (∀ x ∈ K, (∀ j, L j x ≤ 0) → x = 0) ∧
        p ∈ conicScaleLiftSet K L ∧ p.2 = 0 ∧ p.1 ≠ 0 ∧
        conicScaleLiftSet K L ≠
          convexHull ℝ (insert ((0 : Fin 2 → ℝ), (0 : ℝ)) ((fun x ↦ (x, 1)) '' unitSlice K L)) := by
  let L : Unit → Module.Dual ℝ (Fin 2 → ℝ) := fun _ ↦ (LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ))
  let p : (Fin 2 → ℝ) × ℝ := (![0, 1], 0)
  obtain ⟨hK0, hK_smul, hK_conv⟩ := nonneg_quadrant_cone
  have hp1_ne : p.1 ≠ 0 := fun h ↦ by simpa [p] using congrFun h 1
  have hnot_zero : ¬ (∀ x ∈ fin2Quad, (∀ j, L j x ≤ 0) → x = 0) :=
    fun h ↦ hp1_ne (h p.1 ⟨le_rfl, zero_le_one⟩ fun _ ↦ by simp [p, L])
  have hne_conv : conicScaleLiftSet fin2Quad L ≠
      convexHull ℝ (insert ((0 : Fin 2 → ℝ), (0 : ℝ))
        ((fun x ↦ (x, 1)) '' unitSlice fin2Quad L)) := by
    intro hconv
    have hsub : convexHull ℝ (insert ((0 : Fin 2 → ℝ), (0 : ℝ))
          ((fun x ↦ (x, 1)) '' unitSlice fin2Quad L)) ⊆
        {q : (Fin 2 → ℝ) × ℝ | 0 ≤ q.2 ∧ (q.2 = 0 → q.1 = 0)} := by
      refine convexHull_min ?_ ?_
      · rintro q (rfl | ⟨x, _, rfl⟩)
        · exact ⟨le_rfl, fun _ ↦ rfl⟩
        · exact ⟨zero_le_one, fun h ↦ absurd h one_ne_zero⟩
      · rintro q₁ ⟨hq₁0, hq₁z⟩ q₂ ⟨hq₂0, hq₂z⟩ a b ha hb _
        refine ⟨add_nonneg (mul_nonneg ha hq₁0) (mul_nonneg hb hq₂0), fun hsum0 ↦ ?_⟩
        have hterms := (add_eq_zero_iff_of_nonneg
          (mul_nonneg ha hq₁0) (mul_nonneg hb hq₂0)).mp hsum0
        have term1 : a • q₁.1 = 0 := by rcases mul_eq_zero.mp hterms.1 with rfl | hq <;> simp [*]
        have term2 : b • q₂.1 = 0 := by rcases mul_eq_zero.mp hterms.2 with rfl | hq <;> simp [*]
        change a • q₁.1 + b • q₂.1 = 0; rw [term1, term2, add_zero]
    exact hp1_ne ((hsub (hconv ▸
      ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp [p, L], zero_le_one⟩)).2 rfl)
  exact ⟨fin2Quad, L, p, inferInstance, hK0, hK_smul, hK_conv, fun _ hx _ ↦ hx.1, hnot_zero,
    ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp [p, L], zero_le_one⟩, rfl, hp1_ne, hne_conv⟩

end Witnesses

end PaperLib.Optimization
