module

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

import Mathlib.Tactic

/-!
# Planar Sub-Extremal Incidences, Unconditional Elekes Reduction, and Vinh's Sum–Product Bounds

This module proves the sub-extremal `N ^ (3 / 2 - ε / 4)` planar incidence bound in the medium-to-
high density regime `1 + ε ≤ α ≤ 2 - ε`, establishes Elekes's point–line incidence construction
unconditionally for arbitrary finite subsets `A` of any field `F` (including `0 ∈ A` and `A = ∅`),
and derives Vinh's explicit quadratic and regime-split sum–product estimates across all finite
fields (both odd and even characteristic). All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.FiniteFieldIncidence.elekesLines`: canonical Elekes affine-line family associated to a
  finite subset `A` of a field `F`, adjoining vertical lines when `0 ∈ A` so that
  `#(elekesLines A) = #A ^ 2` holds unconditionally.
- `PaperLib.FiniteFieldIncidence.vinhDenom`: denominator `q ^ (1 / 2) + √(q + 4 * #A ^ 3 / q)`
  appearing in Vinh's explicit finite-field sum–product lower bound.

## Main results

- `PaperLib.FiniteFieldIncidence.div_card_le_rpow_of_alpha_le`: upper bound
  `(#P * #L) / q ≤ N ^ (3 / 2 - ε / 4)` on the pseudorandom main term for `α ≤ 2 - ε`.
- `PaperLib.FiniteFieldIncidence.rpow_half_mul_sqrt_le_rpow_of_le_alpha`: upper bound
  `q ^ (1 / 2) * √(#P * #L) ≤ N ^ (3 / 2 - ε / 4)` on the spectral error term for `1 + ε ≤ α`.
- `PaperLib.FiniteFieldIncidence.pointLineIncidences_le_two_mul_rpow_of_alpha`: planar sub-extremal
  incidence bound `pointLineIncidences P L ≤ 2 * (q ^ α) ^ (3 / 2 - ε / 4)` for `1 + ε ≤ α ≤ 2 - ε`.
- `PaperLib.FiniteFieldIncidence.elekesLines_def`,
  `PaperLib.FiniteFieldIncidence.card_elekesLines`: explicit formula and exact cardinality `#A ^ 2`
  of the Elekes line family.
- `PaperLib.FiniteFieldIncidence.card_pow_three_le_elekes_incidences`,
  `PaperLib.FiniteFieldIncidence.card_pow_three_le_pointLineIncidences_elekesLines`,
  `PaperLib.FiniteFieldIncidence.exists_elekes_points_lines_field`,
  `PaperLib.FiniteFieldIncidence.exists_elekes_pointLineIncidences`: unconditional Elekes point–line
  incidence lower bounds over arbitrary fields and finite fields.
- `PaperLib.FiniteFieldIncidence.vinhDenom_def`,
  `PaperLib.FiniteFieldIncidence.vinhDenom_pos`,
  `PaperLib.FiniteFieldIncidence.vinhDenom_le_of_card_le_rpow_two_thirds`,
  `PaperLib.FiniteFieldIncidence.vinhDenom_le_of_rpow_two_thirds_le_card`: formula, strict
  positivity, and regime upper bounds for `vinhDenom`.
- `PaperLib.FiniteFieldIncidence.card_sq_le_sum_product_vinh`,
  `PaperLib.FiniteFieldIncidence.div_le_max_card_add_card_mul_vinh`: Vinh's bilinear and explicit
  quadratic finite-field sum–product inequalities.
- `PaperLib.FiniteFieldIncidence.max_card_add_card_mul_ge_of_le_rpow_two_thirds`,
  `PaperLib.FiniteFieldIncidence.max_card_add_card_mul_ge_of_le_rpow_two_thirds_half`,
  `PaperLib.FiniteFieldIncidence.max_card_add_card_mul_ge_of_rpow_two_thirds_le`,
  `PaperLib.FiniteFieldIncidence.max_card_add_card_mul_ge_of_rpow_two_thirds_le_half`: sharp
  (`2 / (1 + √5)`) and rational (`1 / 2`) regime-split sum–product lower bounds in the regimes
  `#A ≤ q ^ (2 / 3)` and `q ^ (2 / 3) ≤ #A`.

## References

- György Elekes, *On the number of sums and products*, Acta Arithmetica 81 (1997), 365–367,
  `doi:10.4064/aa-81-4-365-367`.
- Le Anh Vinh, *The Szemerédi–Trotter type theorem and the sum-product estimate in finite fields*,
  European Journal of Combinatorics 32 (2011), 1177–1181, `doi:10.1016/j.ejc.2011.06.008`.
- Terence Tao and Van H. Vu, *Additive Combinatorics*, Cambridge University Press (2006),
  `doi:10.1017/cbo9780511755149`.
-/

public section

open Finset FiniteFieldIncidence
open scoped Pointwise

namespace PaperLib.FiniteFieldIncidence

section PlanarAlphaCorollary

/-- Upper bound on the pseudorandom main term `(#P * #L) / q ≤ N ^ 2 / q ≤ N ^ (3 / 2 - ε / 4)`
whenever `1 ≤ q`, `0 ≤ ε`, `α ≤ 2 - ε`, `N = q ^ α`, `#P ≤ N`, and `#L ≤ N`. -/
theorem div_card_le_rpow_of_alpha_le {F : Type*} {q : ℝ} (hq : 1 ≤ q) {α ε : ℝ}
    (hε : 0 ≤ ε) (hα_le : α ≤ 2 - ε) {P : Finset (F × F)} {L : Finset (AffineLine F)}
    (hP : (#P : ℝ) ≤ q ^ α) (hL : (#L : ℝ) ≤ q ^ α) :
    (#P : ℝ) * (#L : ℝ) / q ≤ (q ^ α) ^ (3 / 2 - ε / 4 : ℝ) ∧
      (q ^ α) ^ 2 / q ≤ (q ^ α) ^ (3 / 2 - ε / 4 : ℝ) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hprod : (#P : ℝ) * (#L : ℝ) ≤ (q ^ α) ^ 2 := by
    rw [sq]
    exact mul_le_mul hP hL (Nat.cast_nonneg _) (Real.rpow_nonneg hq_pos.le α)
  have hdiv1 : (#P : ℝ) * (#L : ℝ) / q ≤ (q ^ α) ^ 2 / q :=
    div_le_div_of_nonneg_right hprod hq_pos.le
  have hexp_le : 2 * α - 1 ≤ α * (3 / 2 - ε / 4) := by
    have hquad : α * (2 + ε) ≤ 4 := by
      have : α * (2 + ε) ≤ (2 - ε) * (2 + ε) :=
        mul_le_mul_of_nonneg_right hα_le (by linarith)
      nlinarith [sq_nonneg ε]
    linarith
  have hpow_eq : (q ^ α) ^ 2 / q = q ^ (2 * α - 1) := by
    rw [← Real.rpow_natCast (q ^ α) 2, ← Real.rpow_mul hq_pos.le,
      show α * (2 : ℕ) = 2 * α by push_cast; ring,
      Real.rpow_sub hq_pos, Real.rpow_one]
  have hrhs_eq : (q ^ α) ^ (3 / 2 - ε / 4 : ℝ) = q ^ (α * (3 / 2 - ε / 4)) :=
    (Real.rpow_mul hq_pos.le α _).symm
  have hdiv2 : (q ^ α) ^ 2 / q ≤ (q ^ α) ^ (3 / 2 - ε / 4 : ℝ) := by
    rw [hpow_eq, hrhs_eq]
    exact Real.rpow_le_rpow_of_exponent_le hq hexp_le
  exact ⟨hdiv1.trans hdiv2, hdiv2⟩

/-- Upper bound on the spectral error term `q ^ (1 / 2) * √(#P * #L) ≤ q ^ (1 / 2) * N ≤
N ^ (3 / 2 - ε / 4)` whenever `1 ≤ q`, `0 ≤ ε`, `ε ≤ 1`, `1 + ε ≤ α`, `N = q ^ α`, `#P ≤ N`,
and `#L ≤ N`. -/
theorem rpow_half_mul_sqrt_le_rpow_of_le_alpha {F : Type*} {q : ℝ} (hq : 1 ≤ q) {α ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hα_ge : 1 + ε ≤ α) {P : Finset (F × F)}
    {L : Finset (AffineLine F)} (hP : (#P : ℝ) ≤ q ^ α) (hL : (#L : ℝ) ≤ q ^ α) :
    q ^ (1 / 2 : ℝ) * Real.sqrt ((#P : ℝ) * (#L : ℝ)) ≤ (q ^ α) ^ (3 / 2 - ε / 4 : ℝ) ∧
      q ^ (1 / 2 : ℝ) * q ^ α ≤ (q ^ α) ^ (3 / 2 - ε / 4 : ℝ) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hN_nn : 0 ≤ q ^ α := Real.rpow_nonneg hq_pos.le α
  have hsqrt : Real.sqrt ((#P : ℝ) * (#L : ℝ)) ≤ q ^ α := by
    rw [← Real.sqrt_sq hN_nn, sq]
    exact Real.sqrt_le_sqrt (mul_le_mul hP hL (Nat.cast_nonneg _) hN_nn)
  have hmul1 : q ^ (1 / 2 : ℝ) * Real.sqrt ((#P : ℝ) * (#L : ℝ)) ≤ q ^ (1 / 2 : ℝ) * q ^ α :=
    mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hq_pos.le _)
  have hexp_le : 1 / 2 + α ≤ α * (3 / 2 - ε / 4) := by
    have hprod : 2 ≤ α * (2 - ε) := by
      have h1 : (1 + ε) * (2 - ε) ≤ α * (2 - ε) :=
        mul_le_mul_of_nonneg_right hα_ge (by linarith)
      have h2 : 0 ≤ ε * (1 - ε) := mul_nonneg hε0 (by linarith)
      nlinarith
    linarith
  have hmul2 : q ^ (1 / 2 : ℝ) * q ^ α ≤ (q ^ α) ^ (3 / 2 - ε / 4 : ℝ) := by
    rw [← Real.rpow_add hq_pos, ← Real.rpow_mul hq_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hq hexp_le
  exact ⟨hmul1.trans hmul2, hmul2⟩

/-- **Sub-extremal finite-field planar Szemerédi–Trotter corollary (`1 + ε ≤ α ≤ 2 - ε`)**:
for any finite field `F` of cardinality `q = Fintype.card F`, `0 < ε`, `1 + ε ≤ α ≤ 2 - ε`,
and point/line sets `P, L` with `#P ≤ q ^ α` and `#L ≤ q ^ α`,
`pointLineIncidences P L ≤ 2 * (q ^ α) ^ (3 / 2 - ε / 4)`. -/
theorem pointLineIncidences_le_two_mul_rpow_of_alpha {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {α ε : ℝ} (hε : 0 < ε) (hα1 : 1 + ε ≤ α) (hα2 : α ≤ 2 - ε)
    (P : Finset (F × F)) (L : Finset (AffineLine F))
    (hP : (#P : ℝ) ≤ (Fintype.card F : ℝ) ^ α) (hL : (#L : ℝ) ≤ (Fintype.card F : ℝ) ^ α) :
    (pointLineIncidences P L : ℝ) ≤
      2 * ((Fintype.card F : ℝ) ^ α) ^ (3 / 2 - ε / 4 : ℝ) := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt Fintype.one_lt_card
  have hε1 : ε ≤ 1 := by linarith
  have ha1 := (div_card_le_rpow_of_alpha_le hq1 hε.le hα2 hP hL).1
  have ha2 := (rpow_half_mul_sqrt_le_rpow_of_le_alpha hq1 hε.le hε1 hα1 hP hL).1
  have hvinh := pointLineIncidences_le_vinh P L
  have hrpow_eq : ((Fintype.card F : ℝ) * (#P : ℝ) * (#L : ℝ)) ^ (1 / 2 : ℝ) =
      (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt ((#P : ℝ) * (#L : ℝ)) := by
    rw [mul_assoc, Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      ← Real.sqrt_eq_rpow ((#P : ℝ) * (#L : ℝ))]
  rw [hrpow_eq] at hvinh
  linarith

end PlanarAlphaCorollary

section ElekesConstruction

/-- Canonical Elekes line family associated to a finite subset `A` of a field `F`:
consists of the non-vertical lines `y = b * x - b * a` for `a ∈ A` and `b ∈ A.erase 0`, together
with the vertical lines `x = a` (`a ∈ A`) when `0 ∈ A` so that `#(elekesLines A) = #A ^ 2` holds
unconditionally even when `0 ∈ A`. -/
noncomputable def elekesLines {F : Type*} [Field F] (A : Finset F) : Finset (AffineLine F) := by
  classical
  let L₁ := (A ×ˢ A.erase 0).image fun ab ↦ AffineLine.nonVertical ab.2 (-ab.2 * ab.1)
  exact if (0 : F) ∈ A then L₁ ∪ A.image AffineLine.vertical else L₁

/-- Explicit formula for `PaperLib.FiniteFieldIncidence.elekesLines` under `[DecidableEq F]`. -/
theorem elekesLines_def {F : Type*} [Field F] [DecidableEq F] (A : Finset F) :
    elekesLines A =
      if (0 : F) ∈ A then
        (A ×ˢ A.erase 0).image (fun ab ↦ AffineLine.nonVertical ab.2 (-ab.2 * ab.1)) ∪
          A.image AffineLine.vertical
      else
        (A ×ˢ A.erase 0).image (fun ab ↦ AffineLine.nonVertical ab.2 (-ab.2 * ab.1)) := by
  ext ℓ
  dsimp only [elekesLines]
  split_ifs <;> simp

private lemma injOn_nonVertical_elekes {F : Type*} [Field F] [DecidableEq F] (A : Finset F) :
    Set.InjOn (fun ab : F × F ↦ AffineLine.nonVertical ab.2 (-ab.2 * ab.1))
      ((A ×ˢ A.erase 0 : Finset (F × F)) : Set (F × F)) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ _ heq
  have hb₁_mem : b₁ ∈ A.erase 0 := (mem_product.mp (mem_coe.mp h₁)).2
  have hb₁ : b₁ ≠ 0 := (mem_erase.mp hb₁_mem).1
  injection heq with hb hba
  subst hb
  have ha : a₁ = a₂ := mul_left_cancel₀ (neg_ne_zero.mpr hb₁) hba
  exact Prod.ext ha rfl

/-- For every finite subset `A` of any field `F`, `#(elekesLines A) = #A ^ 2`. -/
@[simp, grind =]
theorem card_elekesLines {F : Type*} [Field F] (A : Finset F) :
    #(elekesLines A) = #A ^ 2 := by
  classical
  rw [elekesLines_def]
  let L₁ := (A ×ˢ A.erase 0).image fun ab ↦ AffineLine.nonVertical ab.2 (-ab.2 * ab.1)
  have hcard1 : #L₁ = #A * #(A.erase 0) := by
    rw [card_image_of_injOn (injOn_nonVertical_elekes A), card_product]
  split_ifs with h0
  · have hdisj : Disjoint L₁ (A.image AffineLine.vertical) := by
      rw [disjoint_left]
      intro ℓ hℓ₁ hℓ₂
      obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_image.mp hℓ₁
      obtain ⟨x, _, hx⟩ := mem_image.mp hℓ₂
      cases hx
    rw [card_union_of_disjoint hdisj, hcard1, card_erase_of_mem h0,
      card_image_of_injective A (fun _ _ h ↦ AffineLine.vertical.inj h)]
    have hpos : 1 ≤ #A := card_pos.mpr ⟨0, h0⟩
    zify [hpos]
    ring
  · rw [erase_eq_of_notMem h0] at hcard1
    rw [hcard1, sq]

private lemma card_le_card_mul_self {F : Type*} [Field F] [DecidableEq F] {A : Finset F}
    (hA : A.Nonempty) : #A ≤ #(A * A) := by
  by_cases hsub : A = {0}
  · subst hsub
    have hmul : ({0} : Finset F) * {0} = {0} := by simp
    simp [hmul]
  · have hex : ∃ b₀ ∈ A, b₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hsub
      ext x
      simp only [mem_singleton]
      exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ by
        obtain ⟨y, hy⟩ := hA
        exact hall y hy ▸ hy⟩
    obtain ⟨b₀, hb₀A, hb₀⟩ := hex
    have hinj : Function.Injective (fun a : F ↦ b₀ * a) := mul_right_injective₀ hb₀
    have himg : A.image (fun a ↦ b₀ * a) ⊆ A * A := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact mul_mem_mul hb₀A ha
    calc #A = #(A.image fun a ↦ b₀ * a) := (card_image_of_injective A hinj).symm
      _ ≤ #(A * A) := card_le_card himg

/-- **Unconditional Elekes point–line incidence lower bound over arbitrary fields**: for every
finite subset `A` of any field `F`, the explicit point set `(A + A) ×ˢ (A * A)` and line family
`elekesLines A` determine at least `#A ^ 3` incident point–line pairs. -/
theorem card_pow_three_le_elekes_incidences {F : Type*} [Field F] [DecidableEq F] (A : Finset F) :
    #A ^ 3 ≤ #{pl ∈ ((A + A) ×ˢ (A * A)) ×ˢ elekesLines A | AffineLine.mem pl.1 pl.2} := by
  let P : Finset (F × F) := (A + A) ×ˢ (A * A)
  let L : Finset (AffineLine F) := elekesLines A
  change #A ^ 3 ≤ #{pl ∈ P ×ˢ L | AffineLine.mem pl.1 pl.2}
  let φ₁ : (F × F) × F → (F × F) × AffineLine F :=
    fun abc ↦ ((abc.1.1 + abc.2, abc.1.2 * abc.2),
      AffineLine.nonVertical abc.1.2 (-abc.1.2 * abc.1.1))
  let S₁ := ((A ×ˢ A.erase 0) ×ˢ A).image φ₁
  have hφ₁_inj : Set.InjOn φ₁ (((A ×ˢ A.erase 0) ×ˢ A : Finset ((F × F) × F)) : Set _) := by
    rintro ⟨⟨a₁, b₁⟩, c₁⟩ h₁ ⟨⟨a₂, b₂⟩, c₂⟩ _ heq
    have hb₁_mem : b₁ ∈ A.erase 0 := (mem_product.mp (mem_product.mp (mem_coe.mp h₁)).1).2
    have hb₁ : b₁ ≠ 0 := (mem_erase.mp hb₁_mem).1
    have hline : AffineLine.nonVertical b₁ (-b₁ * a₁) = AffineLine.nonVertical b₂ (-b₂ * a₂) :=
      (Prod.mk.inj heq).2
    injection hline with hb hba
    subst hb
    have ha : a₁ = a₂ := mul_left_cancel₀ (neg_ne_zero.mpr hb₁) hba
    subst ha
    have hpt : a₁ + c₁ = a₁ + c₂ := (Prod.mk.inj (Prod.mk.inj heq).1).1
    exact Prod.ext rfl (add_left_cancel hpt)
  have hS₁_card : #S₁ = #A ^ 2 * #(A.erase 0) := by
    rw [card_image_of_injOn hφ₁_inj, card_product, card_product]
    ring
  have hS₁_sub : S₁ ⊆ {pl ∈ P ×ˢ L | AffineLine.mem pl.1 pl.2} := by
    intro pl hpl
    obtain ⟨⟨⟨a, b⟩, c⟩, habc, rfl⟩ := mem_image.mp hpl
    rcases mem_product.mp habc with ⟨hab, hc⟩
    rcases mem_product.mp hab with ⟨ha, hb⟩
    rw [mem_filter, mem_product]
    refine ⟨⟨mem_product.mpr ⟨add_mem_add ha hc, mul_mem_mul (mem_of_mem_erase hb) hc⟩, ?_⟩, ?_⟩
    · dsimp only [L]
      rw [elekesLines_def]
      split_ifs
      · exact mem_union_left _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩)
      · exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · simp only [φ₁, AffineLine.mem_nonVertical]
      ring
  by_cases h0 : (0 : F) ∈ A
  · let φ₂ : F × F → (F × F) × AffineLine F := fun ay ↦ ((ay.1, ay.2), AffineLine.vertical ay.1)
    let S₂ := (A ×ˢ (A * A)).image φ₂
    have hφ₂_inj : Function.Injective φ₂ := by
      rintro ⟨a₁, y₁⟩ ⟨a₂, y₂⟩ heq
      rcases Prod.mk.inj (Prod.mk.inj heq).1 with ⟨rfl, rfl⟩
      rfl
    have hS₂_card : #S₂ = #A * #(A * A) := by
      rw [card_image_of_injective _ hφ₂_inj, card_product]
    have hS₂_sub : S₂ ⊆ {pl ∈ P ×ˢ L | AffineLine.mem pl.1 pl.2} := by
      intro pl hpl
      obtain ⟨⟨a, y⟩, hay, rfl⟩ := mem_image.mp hpl
      rcases mem_product.mp hay with ⟨ha, hy⟩
      rw [mem_filter, mem_product]
      have ha_sum : a ∈ A + A := by simpa using add_mem_add ha h0
      refine ⟨⟨mem_product.mpr ⟨ha_sum, hy⟩, ?_⟩, rfl⟩
      dsimp only [L]
      rw [elekesLines_def]
      simp only [h0, ↓reduceIte]
      exact mem_union_right _ (mem_image.mpr ⟨a, ha, rfl⟩)
    have hdisj : Disjoint S₁ S₂ := by
      rw [disjoint_left]
      intro pl h₁ h₂
      obtain ⟨⟨⟨a, b⟩, c⟩, _, rfl⟩ := mem_image.mp h₁
      obtain ⟨⟨x, y⟩, _, heq⟩ := mem_image.mp h₂
      cases (Prod.mk.inj heq).2
    have hpos : 1 ≤ #A := card_pos.mpr ⟨0, h0⟩
    have hAA : #A ≤ #(A * A) := card_le_card_mul_self ⟨0, h0⟩
    calc #A ^ 3 = #A ^ 2 * (#A - 1) + #A * #A := by zify [hpos]; ring
      _ ≤ #A ^ 2 * #(A.erase 0) + #A * #(A * A) := by
          rw [card_erase_of_mem h0]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left #A hAA) _
      _ = #(S₁ ∪ S₂) := by rw [card_union_of_disjoint hdisj, hS₁_card, hS₂_card]
      _ ≤ #{pl ∈ P ×ˢ L | AffineLine.mem pl.1 pl.2} :=
          card_le_card (union_subset hS₁_sub hS₂_sub)
  · calc #A ^ 3 = #A ^ 2 * #(A.erase 0) := by rw [erase_eq_of_notMem h0]; ring
      _ = #S₁ := hS₁_card.symm
      _ ≤ #{pl ∈ P ×ˢ L | AffineLine.mem pl.1 pl.2} := card_le_card hS₁_sub

/-- **Unconditional Elekes point–line construction over arbitrary fields**: for every finite
subset `A` of any field `F`, setting `P = (A + A) ×ˢ (A * A)` and `L = elekesLines A` gives
`#P = #(A + A) * #(A * A)`, `#L = #A ^ 2`, and at least `#A ^ 3` incident pairs in `P ×ˢ L`. -/
theorem exists_elekes_points_lines_field {F : Type*} [Field F] [DecidableEq F] (A : Finset F) :
    ∃ (P : Finset (F × F)) (L : Finset (AffineLine F)),
      #P = #(A + A) * #(A * A) ∧
      #L = #A ^ 2 ∧
      #A ^ 3 ≤ #{pl ∈ P ×ˢ L | AffineLine.mem pl.1 pl.2} :=
  ⟨(A + A) ×ˢ (A * A), elekesLines A, card_product _ _, card_elekesLines A,
    card_pow_three_le_elekes_incidences A⟩

/-- **Unconditional finite-field Elekes incidence lower bound**: for every finite subset `A` of a
finite field `F`, `#A ^ 3 ≤ pointLineIncidences ((A + A) ×ˢ (A * A)) (elekesLines A)`. -/
theorem card_pow_three_le_pointLineIncidences_elekesLines {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (A : Finset F) :
    #A ^ 3 ≤ pointLineIncidences ((A + A) ×ˢ (A * A)) (elekesLines A) := by
  rw [pointLineIncidences_eq_card_filter]
  exact card_pow_three_le_elekes_incidences A

/-- **Unconditional finite-field Elekes point–line incidence lemma**: for every finite subset `A`
of a finite field `F`, there exist `P : Finset (F × F)` and `L : Finset (AffineLine F)` with
`#P = #(A + A) * #(A * A)`, `#L = #A ^ 2`, and `#A ^ 3 ≤ pointLineIncidences P L`. -/
theorem exists_elekes_pointLineIncidences {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) :
    ∃ (P : Finset (F × F)) (L : Finset (AffineLine F)),
      #P = #(A + A) * #(A * A) ∧
      #L = #A ^ 2 ∧
      #A ^ 3 ≤ pointLineIncidences P L :=
  ⟨(A + A) ×ˢ (A * A), elekesLines A, card_product _ _, card_elekesLines A,
    card_pow_three_le_pointLineIncidences_elekesLines A⟩

end ElekesConstruction

section VinhDenom

/-- Denominator `q ^ (1 / 2) + √(q + 4 * #A ^ 3 / q)` appearing in Vinh's finite-field sum–product
inequality over a finite type `F` of cardinality `q = Fintype.card F`. -/
noncomputable def vinhDenom {F : Type*} [Fintype F] (A : Finset F) : ℝ :=
  (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) +
    Real.sqrt ((Fintype.card F : ℝ) + 4 * (#A : ℝ) ^ 3 / (Fintype.card F : ℝ))

/-- Definitional unfolding of `PaperLib.FiniteFieldIncidence.vinhDenom`. -/
theorem vinhDenom_def {F : Type*} [Fintype F] (A : Finset F) :
    vinhDenom A =
      (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) +
        Real.sqrt ((Fintype.card F : ℝ) + 4 * (#A : ℝ) ^ 3 / (Fintype.card F : ℝ)) := by
  rfl

/-- `PaperLib.FiniteFieldIncidence.vinhDenom A` is strictly positive over any finite field `F`
(including for `A = ∅`), guarding all divisions by `vinhDenom A` against junk values. -/
theorem vinhDenom_pos {F : Type*} [Field F] [Fintype F] (A : Finset F) : 0 < vinhDenom A := by
  rw [vinhDenom_def]
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  exact add_pos (Real.rpow_pos_of_pos hq _)
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hq (by positivity)))

/-- Denominator upper bound `vinhDenom A ≤ (1 + √5) * q ^ (1 / 2)` when `#A ≤ q ^ (2 / 3)`. -/
theorem vinhDenom_le_of_card_le_rpow_two_thirds {F : Type*} [Field F] [Fintype F]
    {A : Finset F} (hA : (#A : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 / 3 : ℝ)) :
    vinhDenom A ≤ (1 + Real.sqrt 5) * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) := by
  rw [vinhDenom_def]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  have hcube : (#A : ℝ) ^ 3 ≤ q ^ 2 := by
    calc (#A : ℝ) ^ 3 ≤ (q ^ (2 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hA 3
      _ = q ^ 2 := by
          rw [← Real.rpow_natCast (q ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hq.le]
          norm_num
  have hdiv : 4 * (#A : ℝ) ^ 3 / q ≤ 4 * q := by
    rw [div_le_iff₀ hq]
    nlinarith
  have hsqrt : Real.sqrt (q + 4 * (#A : ℝ) ^ 3 / q) ≤ Real.sqrt 5 * q ^ (1 / 2 : ℝ) := by
    calc Real.sqrt (q + 4 * (#A : ℝ) ^ 3 / q)
        ≤ Real.sqrt (5 * q) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 5 * q ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow q]
  linarith

/-- Denominator upper bound `vinhDenom A ≤ (1 + √5) * √(#A ^ 3 / q)` when `q ^ (2 / 3) ≤ #A`. -/
theorem vinhDenom_le_of_rpow_two_thirds_le_card {F : Type*} [Field F] [Fintype F]
    {A : Finset F} (hA : (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) ≤ (#A : ℝ)) :
    vinhDenom A ≤ (1 + Real.sqrt 5) * Real.sqrt ((#A : ℝ) ^ 3 / (Fintype.card F : ℝ)) := by
  rw [vinhDenom_def]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  have hcube : q ^ 2 ≤ (#A : ℝ) ^ 3 := by
    calc q ^ 2 = (q ^ (2 / 3 : ℝ)) ^ 3 := by
          rw [← Real.rpow_natCast (q ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hq.le]
          norm_num
      _ ≤ (#A : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.rpow_nonneg hq.le _) hA 3
  have hq_le : q ≤ (#A : ℝ) ^ 3 / q := (le_div_iff₀ hq).mpr (by nlinarith)
  have h1 : q ^ (1 / 2 : ℝ) ≤ Real.sqrt ((#A : ℝ) ^ 3 / q) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hq_le
  have h2 : Real.sqrt (q + 4 * (#A : ℝ) ^ 3 / q) ≤
      Real.sqrt 5 * Real.sqrt ((#A : ℝ) ^ 3 / q) := by
    have hsum : q + 4 * (#A : ℝ) ^ 3 / q ≤ 5 * ((#A : ℝ) ^ 3 / q) := by
      have h4 : 4 * (#A : ℝ) ^ 3 / q = 4 * ((#A : ℝ) ^ 3 / q) := by ring
      linarith
    calc Real.sqrt (q + 4 * (#A : ℝ) ^ 3 / q)
        ≤ Real.sqrt (5 * ((#A : ℝ) ^ 3 / q)) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt 5 * Real.sqrt ((#A : ℝ) ^ 3 / q) := Real.sqrt_mul (by norm_num) _
  linarith

end VinhDenom

section VinhSumProduct

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Vinh's bilinear sum–product inequality over arbitrary finite fields**: for every finite
field `F` (both odd and even characteristic) and every `A : Finset F`,
`(#A : ℝ) ^ 2 ≤ (#(A + A) * #(A * A) * #A) / q + q ^ (1 / 2) * √(#(A + A) * #(A * A))`. -/
theorem card_sq_le_sum_product_vinh (A : Finset F) :
    (#A : ℝ) ^ 2 ≤
      (#(A + A) : ℝ) * (#(A * A) : ℝ) * (#A : ℝ) / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt ((#(A + A) : ℝ) * (#(A * A) : ℝ)) := by
  by_cases hA0 : #A = 0
  · rw [hA0]
    simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
    obtain ⟨P, L, hP, hL, hinc⟩ := exists_elekes_pointLineIncidences A
    have hvinh := pointLineIncidences_le_vinh P L
    have hinc_real : ((#A : ℝ) ^ 3) ≤ (pointLineIncidences P L : ℝ) := by exact_mod_cast hinc
    have hcomb := hinc_real.trans hvinh
    have hP_real : (#P : ℝ) = (#(A + A) : ℝ) * (#(A * A) : ℝ) := by exact_mod_cast hP
    have hL_real : (#L : ℝ) = (#A : ℝ) ^ 2 := by exact_mod_cast hL
    rw [hP_real, hL_real] at hcomb
    have hrpow :
        ((Fintype.card F : ℝ) * ((#(A + A) : ℝ) * (#(A * A) : ℝ)) * (#A : ℝ) ^ 2) ^ (1 / 2 : ℝ) =
          (#A : ℝ) * ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ) *
            Real.sqrt ((#(A + A) : ℝ) * (#(A * A) : ℝ))) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hA_pos.le,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow (Fintype.card F : ℝ)]
      ring
    rw [hrpow] at hcomb
    have hmul : (#A : ℝ) * (#A : ℝ) ^ 2 ≤
        (#A : ℝ) * ((#(A + A) : ℝ) * (#(A * A) : ℝ) * (#A : ℝ) / (Fintype.card F : ℝ) +
          (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt ((#(A + A) : ℝ) * (#(A * A) : ℝ))) := by
      linarith [show (#(A + A) : ℝ) * (#(A * A) : ℝ) * (#A : ℝ) ^ 2 / (Fintype.card F : ℝ) =
        (#A : ℝ) * ((#(A + A) : ℝ) * (#(A * A) : ℝ) * (#A : ℝ) / (Fintype.card F : ℝ)) by ring]
    exact le_of_mul_le_mul_left hmul hA_pos

/-- **Vinh's explicit finite-field sum–product lower bound**: for every finite field `F` of
cardinality `q = Fintype.card F` and every `A : Finset F`,
`2 * (#A) ^ 2 / (q ^ (1 / 2) + √(q + 4 * (#A) ^ 3 / q)) ≤ max (#(A + A)) (#(A * A))`. -/
theorem div_le_max_card_add_card_mul_vinh (A : Finset F) :
    2 * (#A : ℝ) ^ 2 /
        ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ) +
          Real.sqrt ((Fintype.card F : ℝ) + 4 * (#A : ℝ) ^ 3 / (Fintype.card F : ℝ))) ≤
      max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  set x : ℝ := max (#(A + A) : ℝ) (#(A * A) : ℝ)
  have hx_nn : 0 ≤ x := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  by_cases hA0 : #A = 0
  · rw [hA0]
    simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div]
    exact hx_nn
  · have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
    have hbil := card_sq_le_sum_product_vinh A
    have hmn_le : (#(A + A) : ℝ) * (#(A * A) : ℝ) ≤ x ^ 2 := by
      rw [sq]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _) hx_nn
    have hsqrt_le : Real.sqrt ((#(A + A) : ℝ) * (#(A * A) : ℝ)) ≤ x := by
      rw [← Real.sqrt_sq hx_nn]
      exact Real.sqrt_le_sqrt hmn_le
    have hquad_div : (#A : ℝ) ^ 2 ≤ x ^ 2 * (#A : ℝ) / q + q ^ (1 / 2 : ℝ) * x := by
      have t1 : (#(A + A) : ℝ) * (#(A * A) : ℝ) * (#A : ℝ) / q ≤ x ^ 2 * (#A : ℝ) / q :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmn_le hA_pos.le) hq.le
      have t2 : q ^ (1 / 2 : ℝ) * Real.sqrt ((#(A + A) : ℝ) * (#(A * A) : ℝ)) ≤
          q ^ (1 / 2 : ℝ) * x :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hq.le _)
      linarith
    have hq_rpow_sq : (q ^ (1 / 2 : ℝ)) ^ 2 = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      norm_num
    have hquad : q * (#A : ℝ) ^ 2 ≤ (#A : ℝ) * x ^ 2 + q * q ^ (1 / 2 : ℝ) * x := by
      have := mul_le_mul_of_nonneg_left hquad_div hq.le
      have hcancel : q * (x ^ 2 * (#A : ℝ) / q) = (#A : ℝ) * x ^ 2 := by field_simp
      linarith
    set R : ℝ := Real.sqrt (q + 4 * (#A : ℝ) ^ 3 / q)
    have hR_sq : R ^ 2 = q + 4 * (#A : ℝ) ^ 3 / q := Real.sq_sqrt (by positivity)
    have hcomp_sq : (q * R) ^ 2 ≤ (2 * (#A : ℝ) * x + q * q ^ (1 / 2 : ℝ)) ^ 2 := by
      have hlhs : (q * R) ^ 2 = q ^ 3 + 4 * q * (#A : ℝ) ^ 3 := by
        rw [mul_pow, hR_sq]
        field_simp
      have hrhs : (2 * (#A : ℝ) * x + q * q ^ (1 / 2 : ℝ)) ^ 2 =
          4 * (#A : ℝ) * ((#A : ℝ) * x ^ 2 + q * q ^ (1 / 2 : ℝ) * x) + q ^ 3 := by
        calc (2 * (#A : ℝ) * x + q * q ^ (1 / 2 : ℝ)) ^ 2
            = 4 * (#A : ℝ) * ((#A : ℝ) * x ^ 2 + q * q ^ (1 / 2 : ℝ) * x) +
                q ^ 2 * (q ^ (1 / 2 : ℝ)) ^ 2 := by ring
          _ = 4 * (#A : ℝ) * ((#A : ℝ) * x ^ 2 + q * q ^ (1 / 2 : ℝ) * x) + q ^ 3 := by
              rw [hq_rpow_sq]; ring
      nlinarith [mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 4 * (#A : ℝ))]
    have hroot : q * R ≤ 2 * (#A : ℝ) * x + q * q ^ (1 / 2 : ℝ) := by
      have := Real.sqrt_le_sqrt hcomp_sq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
    set D : ℝ := q ^ (1 / 2 : ℝ) + R
    have hD_pos : 0 < D := by positivity
    rw [div_le_iff₀ hD_pos]
    have hconj : (R - q ^ (1 / 2 : ℝ)) * D = 4 * (#A : ℝ) ^ 3 / q := by
      dsimp only [D]
      calc (R - q ^ (1 / 2 : ℝ)) * (q ^ (1 / 2 : ℝ) + R)
          = R ^ 2 - (q ^ (1 / 2 : ℝ)) ^ 2 := by ring
        _ = 4 * (#A : ℝ) ^ 3 / q := by rw [hR_sq, hq_rpow_sq]; ring
    have hmulD : q * (R - q ^ (1 / 2 : ℝ)) * D ≤ 2 * (#A : ℝ) * x * D :=
      mul_le_mul_of_nonneg_right (by linarith) hD_pos.le
    have hlhsD : q * (R - q ^ (1 / 2 : ℝ)) * D = 4 * (#A : ℝ) ^ 3 := by
      rw [mul_assoc, hconj]
      field_simp
    rw [hlhsD] at hmulD
    exact le_of_mul_le_mul_left
      (by nlinarith : (2 * (#A : ℝ)) * (2 * (#A : ℝ) ^ 2) ≤ (2 * (#A : ℝ)) * (x * D))
      (by positivity)

private lemma one_half_le_two_div_one_add_sqrt_five :
    (1 / 2 : ℝ) ≤ 2 / (1 + Real.sqrt 5) := by
  have h5 : Real.sqrt 5 ≤ 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Regime 1 of Vinh's sum–product corollary (`#A ≤ q ^ (2 / 3)`, sharp constant)**:
for every finite field `F` of order `q = Fintype.card F` and `A : Finset F` with
`(#A : ℝ) ≤ q ^ (2 / 3)`,
`(2 / (1 + √5)) * (#A) ^ 2 / q ^ (1 / 2) ≤ max (#(A + A)) (#(A * A))`. -/
theorem max_card_add_card_mul_ge_of_le_rpow_two_thirds {A : Finset F}
    (hA : (#A : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 / 3 : ℝ)) :
    (2 / (1 + Real.sqrt 5)) * (#A : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) ≤
      max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  have hden := vinhDenom_le_of_card_le_rpow_two_thirds hA
  have hmain := div_le_max_card_add_card_mul_vinh A
  rw [← vinhDenom_def] at hmain
  have heq : (2 / (1 + Real.sqrt 5)) * (#A : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) =
      2 * (#A : ℝ) ^ 2 / ((1 + Real.sqrt 5) * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ)) := by
    field_simp
  rw [heq]
  exact (div_le_div_of_nonneg_left (by positivity) (vinhDenom_pos A) hden).trans hmain

/-- Rational-constant (`c = 1 / 2`) specialization of Regime 1 (`#A ≤ q ^ (2 / 3)`). -/
theorem max_card_add_card_mul_ge_of_le_rpow_two_thirds_half {A : Finset F}
    (hA : (#A : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 / 3 : ℝ)) :
    (1 / 2 : ℝ) * (#A : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) ≤
      max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  have hq_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) := by positivity
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right one_half_le_two_div_one_add_sqrt_five (sq_nonneg _))
    hq_nn).trans (max_card_add_card_mul_ge_of_le_rpow_two_thirds hA)

/-- **Regime 2 of Vinh's sum–product corollary (`q ^ (2 / 3) ≤ #A`, sharp constant)**:
for every finite field `F` of order `q = Fintype.card F` and `A : Finset F` with
`q ^ (2 / 3) ≤ (#A : ℝ)`,
`(2 / (1 + √5)) * (q * #A) ^ (1 / 2) ≤ max (#(A + A)) (#(A * A))`. -/
theorem max_card_add_card_mul_ge_of_rpow_two_thirds_le {A : Finset F}
    (hA : (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) ≤ (#A : ℝ)) :
    (2 / (1 + Real.sqrt 5)) * ((Fintype.card F : ℝ) * (#A : ℝ)) ^ (1 / 2 : ℝ) ≤
      max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  have hA_pos : 0 < (#A : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hq _) hA
  have hden := vinhDenom_le_of_rpow_two_thirds_le_card hA
  have hmain := div_le_max_card_add_card_mul_vinh A
  rw [← vinhDenom_def] at hmain
  have hR_pos : 0 < Real.sqrt ((#A : ℝ) ^ 3 / q) := Real.sqrt_pos.mpr (by positivity)
  have hid : (q * (#A : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt ((#A : ℝ) ^ 3 / q) = (#A : ℝ) ^ 2 := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    have hmul : q * (#A : ℝ) * ((#A : ℝ) ^ 3 / q) = ((#A : ℝ) ^ 2) ^ 2 := by
      field_simp
    rw [hmul, Real.sqrt_sq (by positivity)]
  have hdiv_eq : (2 / (1 + Real.sqrt 5)) * (q * (#A : ℝ)) ^ (1 / 2 : ℝ) =
      2 * (#A : ℝ) ^ 2 / ((1 + Real.sqrt 5) * Real.sqrt ((#A : ℝ) ^ 3 / q)) := by
    rw [eq_div_iff (by positivity)]
    calc (2 / (1 + Real.sqrt 5)) * (q * (#A : ℝ)) ^ (1 / 2 : ℝ) *
          ((1 + Real.sqrt 5) * Real.sqrt ((#A : ℝ) ^ 3 / q))
        = (2 / (1 + Real.sqrt 5) * (1 + Real.sqrt 5)) *
            ((q * (#A : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt ((#A : ℝ) ^ 3 / q)) := by ring
      _ = 2 * (#A : ℝ) ^ 2 := by
          rw [div_mul_cancel₀ 2 (by positivity), hid]
  rw [hdiv_eq]
  exact (div_le_div_of_nonneg_left (by positivity) (vinhDenom_pos A) hden).trans hmain

/-- Rational-constant (`c = 1 / 2`) specialization of Regime 2 (`q ^ (2 / 3) ≤ #A`). -/
theorem max_card_add_card_mul_ge_of_rpow_two_thirds_le_half {A : Finset F}
    (hA : (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) ≤ (#A : ℝ)) :
    (1 / 2 : ℝ) * ((Fintype.card F : ℝ) * (#A : ℝ)) ^ (1 / 2 : ℝ) ≤
      max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  exact (mul_le_mul_of_nonneg_right one_half_le_two_div_one_add_sqrt_five (by positivity)).trans
    (max_card_add_card_mul_ge_of_rpow_two_thirds_le hA)

end VinhSumProduct

section Witnesses

/- Non-vacuity witness on `ZMod 3`: `A = {0, 1}` (`0 ∈ A`, `#A = 2 ≤ 3 ^ (2 / 3)`) satisfies
`#(elekesLines A) = 4` and Vinh's Regime 1 inequality. -/
example :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ A : Finset (ZMod 3),
      (0 : ZMod 3) ∈ A ∧
      #A = 2 ∧
      (#A : ℝ) ≤ (Fintype.card (ZMod 3) : ℝ) ^ (2 / 3 : ℝ) ∧
      #(elekesLines A) = 4 ∧
      (1 / 2 : ℝ) * (#A : ℝ) ^ 2 / (Fintype.card (ZMod 3) : ℝ) ^ (1 / 2 : ℝ) ≤
        max (#(A + A) : ℝ) (#(A * A) : ℝ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h0 : (0 : ZMod 3) ∈ ({0, 1} : Finset (ZMod 3)) := by simp
  have hcard : #({0, 1} : Finset (ZMod 3)) = 2 := card_pair (by norm_num)
  let A : Finset (ZMod 3) := {0, 1}
  have hle : (#A : ℝ) ≤ (Fintype.card (ZMod 3) : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hcard, ZMod.card 3]
    have h89 : ((2 : ℝ)) ^ 3 ≤ ((3 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hgt
    push Not at hgt
    have : ((3 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith
  exact ⟨A, h0, hcard, hle, by rw [card_elekesLines, hcard]; norm_num,
    max_card_add_card_mul_ge_of_le_rpow_two_thirds_half hle⟩

end Witnesses

end PaperLib.FiniteFieldIncidence
