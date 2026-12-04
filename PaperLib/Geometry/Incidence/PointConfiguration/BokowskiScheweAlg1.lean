module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweCore
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Bokowski–Schewe Algebraic Coordinate Refutations (Part 1)

Algebraic projective-coordinate refutations of the non-realizable `(16_4)` and `(17_4)`
catalog configurations whose non-realizability is established via projective frame
normalization (`exists_stdFrame_of_triangle`) and exact polynomial identities rather than
mod-2 Plücker witnesses (Bokowski–Schewe, *Rev. Roumaine Math. Pures Appl.* 50 (2005),
483–493).
-/

public section

namespace PaperLib.PointConfiguration

private lemma join_unit_param_xy {n : ℕ} {inc : Fin n → Fin n → Bool}
    {v u : Fin n → Fin 3 → ℝ} (hu : ∀ l, u l ≠ 0)
    (hcrv : ∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (v p₁) (v p₂) ≠ 0)
    (hinc : ∀ p l, v p ⬝ᵥ u l = 0 ↔ inc p l = true)
    {d p l : Fin n} {t : ℝ} (hd : PropEq (v d) ![1, 1, 1]) (hp : PropEq (v p) ![1, t, 0])
    (hdp : d ≠ p) (h1 : inc d l = true) (h2 : inc p l = true) :
    PropEq (u l) ![t, -1, -t + 1] :=
  hd.line_join_eq hp (hu l) (hcrv d p hdp) ((hinc d l).mpr h1) ((hinc p l).mpr h2)
    (c := (-1 : ℝ)) (by norm_num)
    (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)

private lemma exists_param_xy_and_join {n : ℕ} {inc : Fin n → Fin n → Bool}
    {v u : Fin n → Fin 3 → ℝ} (hu : ∀ l, u l ≠ 0)
    (hcrv : ∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (v p₁) (v p₂) ≠ 0)
    (hinc : ∀ p l, v p ⬝ᵥ u l = 0 ↔ inc p l = true)
    {a b d p l0 lj : Fin n}
    (ha : PropEq (v a) ![1, 0, 0]) (hb : PropEq (v b) ![0, 1, 0]) (hd : PropEq (v d) ![1, 1, 1])
    (hcond : a ≠ b ∧ p ≠ a ∧ p ≠ b ∧ d ≠ p ∧
      inc a l0 = true ∧ inc b l0 = true ∧ inc p l0 = true ∧
      inc d lj = true ∧ inc p lj = true) :
    ∃ t : ℝ, PropEq (v p) ![1, t, 0] ∧ t ≠ 0 ∧ PropEq (u lj) ![t, -1, -t + 1] := by
  rcases hcond with ⟨hab, hpa, hpb, hdp, h1, h2, h3, h4, h5⟩
  obtain ⟨t, hp, ht0⟩ := exists_param_on_line_xy hu hcrv hinc ha hb hab hpa hpb h1 h2 h3
  exact ⟨t, hp, ht0, join_unit_param_xy hu hcrv hinc hd hp hdp h4 h5⟩

/-- Algebraic refutation of `n = 16` catalog configuration `4`
(original id `4`). -/
theorem not_hasRealGeom_alg16_4 :
    ¬ HasRealGeom 16 (unpackInc 16
      689073078229499582884927928687409487629652786558708137497548522885565706240) := by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP12, hP13, hP2, hP0,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 12 13 2 0 0 1 4 (by decide)
  have hL14 : PropEq (u 14) ![1, -1, 0] :=
    hP0.line_join_eq hP2 (hu 14) (hcrv 0 2 (by decide))
      ((hinc 0 14).mpr (by decide)) ((hinc 2 14).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨t, hP14raw⟩ : ∃ t : ℝ,
      PropEq (v 14) (![1, 0, 0] + t • ![0, 1, 0]) :=
    PropEq.param_on_line (hu 0)
      (hP12.dot_eq_zero (PropEq.refl _) ((hinc 12 0).mpr (by decide)))
      (hP13.dot_eq_zero (PropEq.refl _) ((hinc 13 0).mpr (by decide)))
      (hP12.cross_ne_zero hP13 (hcrv 12 13 (by decide)))
      ((hinc 14 0).mpr (by decide))
      ((PropEq.refl _).cross_ne_zero hP13 (hcrv 14 13 (by decide)))
  have hP14 : PropEq (v 14) ![1, t, 0] :=
    hP14raw.rescale one_ne_zero (by funext i; fin_cases i <;> dsimp <;> ring)
  have ht0 : t ≠ 0 := by
    intro h; subst h
    have hcr := hP14raw.cross_ne_zero hP12 (hcrv 14 12 (by decide))
    exact hcr (by funext i; fin_cases i <;> simp)
  have hL7 : PropEq (u 7) ![t, -1, -t + 1] :=
    hP0.line_join_eq hP14 (hu 7) (hcrv 0 14 (by decide))
      ((hinc 0 7).mpr (by decide)) ((hinc 14 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP9 : PropEq (v 9) ![t - 1, 0, t] :=
    hL1.point_meet_eq hL7 (hv 9) (hcru 1 7 (by decide))
      ((hinc 9 1).mpr (by decide)) ((hinc 9 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL6 : PropEq (u 6) ![t, 0, -t + 1] :=
    hP9.line_join_eq hP13 (hu 6) (hcrv 9 13 (by decide))
      ((hinc 9 6).mpr (by decide)) ((hinc 13 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t - 1, t - 1, t] :=
    hL6.point_meet_eq hL14 (hv 6) (hcru 6 14 (by decide))
      ((hinc 6 6).mpr (by decide)) ((hinc 6 14).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL2 : PropEq (u 2) ![0, t, -t + 1] :=
    hP6.line_join_eq hP12 (hu 2) (hcrv 6 12 (by decide))
      ((hinc 6 2).mpr (by decide)) ((hinc 12 2).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP3 : PropEq (v 3) ![0, t - 1, t] :=
    hL2.point_meet_eq hL4 (hv 3) (hcru 2 4 (by decide))
      ((hinc 3 2).mpr (by decide)) ((hinc 3 4).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![t ^ 2 - t, t ^ 2 - t, -t ^ 2 + 2 * t - 1] :=
    hP3.line_join_eq hP9 (hu 12) (hcrv 3 9 (by decide))
      ((hinc 3 12).mpr (by decide)) ((hinc 9 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL13 : PropEq (u 13) ![1, -t, t - 1] :=
    hP0.line_join_eq hP3 (hu 13) (hcrv 0 3 (by decide))
      ((hinc 0 13).mpr (by decide)) ((hinc 3 13).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP4 : PropEq (v 4) ![t - 1, 0, -1] :=
    hL1.point_meet_eq hL13 (hv 4) (hcru 1 13 (by decide))
      ((hinc 4 1).mpr (by decide)) ((hinc 4 13).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP5 : PropEq (v 5) ![t ^ 2 - 2 * t + 1, t ^ 2 - 2 * t + 1, 2 * t ^ 2 - 2 * t] :=
    hL12.point_meet_eq hL14 (hv 5) (hcru 12 14 (by decide))
      ((hinc 5 12).mpr (by decide)) ((hinc 5 14).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP15 : PropEq (v 15) ![t - 1, -t + 1, 0] :=
    hL0.point_meet_eq hL12 (hv 15) (hcru 0 12 (by decide))
      ((hinc 15 0).mpr (by decide)) ((hinc 15 12).mpr (by decide))
      (c := ((-1 : ℝ) * t)) ((mul_ne_zero (by norm_num) (ht0)))
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL5 : PropEq (u 5) ![t ^ 2 - 2 * t + 1, -2 * t ^ 3 + 3 * t ^ 2 - 1, t ^ 3 - 3 * t ^ 2 + 3 *
    t - 1] :=
    hP4.line_join_eq hP5 (hu 5) (hcrv 4 5 (by decide))
      ((hinc 4 5).mpr (by decide)) ((hinc 5 5).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL9 : PropEq (u 9) ![t, -1, t ^ 2 - t] :=
    hP4.line_join_eq hP14 (hu 9) (hcrv 4 14 (by decide))
      ((hinc 4 9).mpr (by decide)) ((hinc 14 9).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL10 : PropEq (u 10) ![t - 1, t - 1, -2 * t + 2] :=
    hP0.line_join_eq hP15 (hu 10) (hcrv 0 15 (by decide))
      ((hinc 0 10).mpr (by decide)) ((hinc 15 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP7 : PropEq (v 7) ![t ^ 3 - t ^ 2 - t + 1, -t ^ 2 + t, -t ^ 2] :=
    hL2.point_meet_eq hL9 (hv 7) (hcru 2 9 (by decide))
      ((hinc 7 2).mpr (by decide)) ((hinc 7 9).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP5.ne_zero (hv 5) (by funext i; fin_cases i <;> dsimp <;> ring)
  have heq1 : -2 * t ^ 3 + 3 * t ^ 2 - 1 = 0 := by
    have h := hP13.dot_eq_zero hL5 ((hinc 13 5).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : 2 * t + 1 = 0 := by
    have hfac : ((-1 : ℝ) * (t - 1) ^ 2) * (2 * t + 1) = 0 := by
      linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2
      (sub_ne_zero.mpr ht1)))
  have heq2 : t ^ 4 - t ^ 3 + t - 1 = 0 := by
    have h := hP7.dot_eq_zero hL10 ((hinc 7 10).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq2 : t ^ 3 + 1 = 0 := by
    have hfac : ((t - 1)) * (t ^ 3 + 1) = 0 := by
      linear_combination heq2
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ht1)
  have hC : (7 : ℝ) = 0 := by
    linear_combination (-4 * t ^ 2 + 2 * t - 1) * hq1 + (8) * hq2
  norm_num at hC

/-- Algebraic refutation of `n = 17` catalog configuration `3`
(original id `3`). -/
theorem not_hasRealGeom_alg17_3 :
    ¬ HasRealGeom 17 (unpackInc 17
      54425135174459422039269013701106985735470724002832652212109497318038608854914550587392) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP12, hP0,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 12 0 0 1 4 (by decide)
  obtain ⟨hL7, hP15⟩ :=
    diag_join_and_meet hv hu hcrv hcru hinc hP0 hP12 hL0 (pm := 15) (ld := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t, hP16, ht0, hL10⟩ :=
    exists_param_xy_and_join hu hcrv hinc hP13 hP14 hP0 (p := 16) (l0 := 0) (lj := 10) (by decide)
  have hP8 : PropEq (v 8) ![t - 1, 0, t] :=
    hL1.point_meet_eq hL10 (hv 8) (hcru 1 10 (by decide))
      ((hinc 8 1).mpr (by decide)) ((hinc 8 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL5 : PropEq (u 5) ![t, 0, -t + 1] :=
    hP8.line_join_eq hP14 (hu 5) (hcrv 8 14 (by decide))
      ((hinc 8 5).mpr (by decide)) ((hinc 14 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨s, hP4raw⟩ : ∃ s : ℝ,
      PropEq (v 4) (![t - 1, 0, t] + s • ![0, 0, 1]) :=
    PropEq.param_on_line (hu 1)
      (hP8.dot_eq_zero (PropEq.refl _) ((hinc 8 1).mpr (by decide)))
      (hP12.dot_eq_zero (PropEq.refl _) ((hinc 12 1).mpr (by decide)))
      (hP8.cross_ne_zero hP12 (hcrv 8 12 (by decide)))
      ((hinc 4 1).mpr (by decide))
      ((PropEq.refl _).cross_ne_zero hP12 (hcrv 4 12 (by decide)))
  have hP4 : PropEq (v 4) ![t - 1, 0, t + s] :=
    hP4raw.rescale one_ne_zero (by funext i; fin_cases i <;> dsimp <;> ring)
  have hs0 : s ≠ 0 := by
    intro h; subst h
    have hcr := hP4raw.cross_ne_zero hP8 (hcrv 4 8 (by decide))
    exact hcr (by funext i; fin_cases i <;> simp)
  have hL11 : PropEq (u 11) ![t ^ 2 + t * s, -t - s, -t ^ 2 + t] :=
    hP4.line_join_eq hP16 (hu 11) (hcrv 4 16 (by decide))
      ((hinc 4 11).mpr (by decide)) ((hinc 16 11).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL14 : PropEq (u 14) ![t + s, -s - 1, -t + 1] :=
    hP0.line_join_eq hP4 (hu 14) (hcrv 0 4 (by decide))
      ((hinc 0 14).mpr (by decide)) ((hinc 4 14).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP1 : PropEq (v 1) ![0, t ^ 2 - t, -t - s] :=
    hL4.point_meet_eq hL11 (hv 1) (hcru 4 11 (by decide))
      ((hinc 1 4).mpr (by decide)) ((hinc 1 11).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP5 : PropEq (v 5) ![t * s + t - s - 1, t * s - s, t * s + t] :=
    hL5.point_meet_eq hL14 (hv 5) (hcru 5 14 (by decide))
      ((hinc 5 5).mpr (by decide)) ((hinc 5 14).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![0, t - 1, -s - 1] :=
    hL4.point_meet_eq hL14 (hv 6) (hcru 4 14 (by decide))
      ((hinc 6 4).mpr (by decide)) ((hinc 6 14).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL2 : PropEq (u 2) ![0, t * s + t, -t * s + s] :=
    hP5.line_join_eq hP13 (hu 2) (hcrv 5 13 (by decide))
      ((hinc 5 2).mpr (by decide)) ((hinc 13 2).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL9 : PropEq (u 9) ![s + 1, -s - 1, -t + 1] :=
    hP6.line_join_eq hP15 (hu 9) (hcrv 6 15 (by decide))
      ((hinc 6 9).mpr (by decide)) ((hinc 15 9).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![t ^ 2 * s + t ^ 2, -t * s - t, -t ^ 2 * s - t ^ 2 + 2 * t * s + t -
    s] :=
    hP5.line_join_eq hP16 (hu 12) (hcrv 5 16 (by decide))
      ((hinc 5 12).mpr (by decide)) ((hinc 16 12).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL15 : PropEq (u 15) ![t ^ 3 - t ^ 2, -t ^ 2 - t * s + t + s, -t ^ 3 + 2 * t ^ 2 - t] :=
    hP1.line_join_eq hP8 (hu 15) (hcrv 1 8 (by decide))
      ((hinc 1 15).mpr (by decide)) ((hinc 8 15).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP3 : PropEq (v 3) ![t ^ 2 * s ^ 2 + t ^ 2 * s - 2 * t * s ^ 2 - 2 * t * s + s ^ 2 + s, -t
    ^ 3 * s - t ^ 3 + t ^ 2 * s ^ 2 + 3 * t ^ 2 * s + 2 * t ^ 2 - 2 * t * s ^ 2 - 3 * t * s - t +
    s ^ 2 + s, t ^ 2 * s ^ 2 + 2 * t ^ 2 * s + t ^ 2 - t * s ^ 2 - 2 * t * s - t] :=
    hL9.point_meet_eq hL12 (hv 3) (hcru 9 12 (by decide))
      ((hinc 3 9).mpr (by decide)) ((hinc 3 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP9 : PropEq (v 9) ![t * s - s, t * s - s, t * s + t] :=
    hL2.point_meet_eq hL7 (hv 9) (hcru 2 7 (by decide))
      ((hinc 9 2).mpr (by decide)) ((hinc 9 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP3.ne_zero (hv 3) (by funext i; fin_cases i <;> dsimp <;> ring)
  have heq : -t ^ 4 - t ^ 3 * s + 2 * t ^ 3 - t ^ 2 * s ^ 2 + 2 * t ^ 2 * s - t ^ 2 + 2 * t * s ^
    2 - t * s - s ^ 2 = 0 := by
    have h := hP9.dot_eq_zero hL15 ((hinc 9 15).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hfac : (t - 1) ^ 2 * (t ^ 2 + t * s + s ^ 2) = 0 := by
    linear_combination -heq
  have hq : t ^ 2 + t * s + s ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr ht1))
  have hs2 : s ^ 2 > 0 := sq_pos_of_ne_zero hs0
  nlinarith [sq_nonneg (2 * t + s)]

/-- Algebraic refutation of `n = 17` catalog configuration `9`
(original id `9`). -/
theorem not_hasRealGeom_alg17_9 :
    ¬ HasRealGeom 17 (unpackInc 17
      4310313626128769569287848781310918881268708357089078464047126650617780466643029319680) := by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP12, hP1,
      hL0, hL1, hL5⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 12 1 0 1 5 (by decide)
  obtain ⟨t, hP16, ht0⟩ :=
    exists_param_on_line_xy hu hcrv hinc hP13 hP14 (p := 16) (l := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL11 : PropEq (u 11) ![t, -1, -t + 1] :=
    hP1.line_join_eq hP16 (hu 11) (hcrv 1 16 (by decide))
      ((hinc 1 11).mpr (by decide)) ((hinc 16 11).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![t, -1, 0] :=
    hP12.line_join_eq hP16 (hu 12) (hcrv 12 16 (by decide))
      ((hinc 12 12).mpr (by decide)) ((hinc 16 12).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP7 : PropEq (v 7) ![t - 1, 0, t] :=
    hL1.point_meet_eq hL11 (hv 7) (hcru 1 11 (by decide))
      ((hinc 7 1).mpr (by decide)) ((hinc 7 11).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP11 : PropEq (v 11) ![0, t - 1, -1] :=
    hL5.point_meet_eq hL11 (hv 11) (hcru 5 11 (by decide))
      ((hinc 11 5).mpr (by decide)) ((hinc 11 11).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL2 : PropEq (u 2) ![0, 1, t - 1] :=
    hP11.line_join_eq hP13 (hu 2) (hcrv 11 13 (by decide))
      ((hinc 11 2).mpr (by decide)) ((hinc 13 2).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL6 : PropEq (u 6) ![t, 0, -t + 1] :=
    hP7.line_join_eq hP14 (hu 6) (hcrv 7 14 (by decide))
      ((hinc 7 6).mpr (by decide)) ((hinc 14 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP5 : PropEq (v 5) ![t - 1, -t ^ 2 + t, t] :=
    hL2.point_meet_eq hL6 (hv 5) (hcru 2 6 (by decide))
      ((hinc 5 2).mpr (by decide)) ((hinc 5 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t - 1, t ^ 2 - t, t] :=
    hL6.point_meet_eq hL12 (hv 6) (hcru 6 12 (by decide))
      ((hinc 6 6).mpr (by decide)) ((hinc 6 12).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![0, 1, -t + 1] :=
    hP6.line_join_eq hP13 (hu 3) (hcrv 6 13 (by decide))
      ((hinc 6 3).mpr (by decide)) ((hinc 13 3).mpr (by decide))
      (c := t) (ht0)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL13 : PropEq (u 13) ![t ^ 2 - 2 * t, 1, -t ^ 2 + 2 * t - 1] :=
    hP1.line_join_eq hP6 (hu 13) (hcrv 1 6 (by decide))
      ((hinc 1 13).mpr (by decide)) ((hinc 6 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL15 : PropEq (u 15) ![t ^ 2, -1, -t ^ 2 + 1] :=
    hP1.line_join_eq hP5 (hu 15) (hcrv 1 5 (by decide))
      ((hinc 1 15).mpr (by decide)) ((hinc 5 15).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP2 : PropEq (v 2) ![t ^ 2 - 1, t ^ 3 - t, t ^ 2 - t] :=
    hL12.point_meet_eq hL15 (hv 2) (hcru 12 15 (by decide))
      ((hinc 2 12).mpr (by decide)) ((hinc 2 15).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP3 : PropEq (v 3) ![t ^ 2 - 2 * t + 1, 0, t ^ 2 - 2 * t] :=
    hL1.point_meet_eq hL13 (hv 3) (hcru 1 13 (by decide))
      ((hinc 3 1).mpr (by decide)) ((hinc 3 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t ^ 2 + t - 2, t ^ 3 - t ^ 2, t ^ 2] :=
    hL3.point_meet_eq hL15 (hv 8) (hcru 3 15 (by decide))
      ((hinc 8 3).mpr (by decide)) ((hinc 8 15).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL4 : PropEq (u 4) ![t ^ 2 - t, 0, -t ^ 2 + 1] :=
    hP2.line_join_eq hP14 (hu 4) (hcrv 2 14 (by decide))
      ((hinc 2 4).mpr (by decide)) ((hinc 14 4).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL10 : PropEq (u 10) ![t ^ 2, -t, -2 * t + 2] :=
    hP8.line_join_eq hP16 (hu 10) (hcrv 8 16 (by decide))
      ((hinc 8 10).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := ((-1 : ℝ) * t)) ((mul_ne_zero (by norm_num) (ht0)))
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL16 : PropEq (u 16) ![t ^ 3 - 3 * t ^ 2 + 2 * t, -t + 1, -t ^ 3 + 3 * t ^ 2 - 3 * t + 1]
    :=
    hP3.line_join_eq hP5 (hu 16) (hcrv 3 5 (by decide))
      ((hinc 3 16).mpr (by decide)) ((hinc 5 16).mpr (by decide))
      (c := t) (ht0)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP9 : PropEq (v 9) ![t ^ 2 - 1, t ^ 3 - 2 * t ^ 2 + t, t ^ 2 - t] :=
    hL3.point_meet_eq hL4 (hv 9) (hcru 3 4 (by decide))
      ((hinc 9 3).mpr (by decide)) ((hinc 9 4).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP10 : PropEq (v 10) ![t ^ 2 - 1, -t ^ 3 + 2 * t ^ 2 - t, t ^ 2 - t] :=
    hL2.point_meet_eq hL4 (hv 10) (hcru 2 4 (by decide))
      ((hinc 10 2).mpr (by decide)) ((hinc 10 4).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP2.ne_zero (hv 2) (by funext i; fin_cases i <;> dsimp <;> ring)
  have heq1 : -2 * t ^ 3 + 4 * t ^ 2 - 2 * t = 0 := by
    have h := hP9.dot_eq_zero hL16 ((hinc 9 16).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : (1 : ℝ) = 0 := by
    have hfac : ((-2 : ℝ) * t * (t - 1) ^ 2) * (1) = 0 := by
      linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (ht0))
      (pow_ne_zero 2 (sub_ne_zero.mpr ht1)))
  have heq2 : 2 * t ^ 4 - 4 * t ^ 3 + 4 * t ^ 2 - 2 * t = 0 := by
    have h := hP10.dot_eq_zero hL10 ((hinc 10 10).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq2 : t ^ 2 - t + 1 = 0 := by
    have hfac : ((2 : ℝ) * t * (t - 1)) * (t ^ 2 - t + 1) = 0 := by
      linear_combination heq2
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (ht0))
      (sub_ne_zero.mpr ht1))
  have hC : (1 : ℝ) = 0 := by
    linear_combination (1) * hq1 + (0) * hq2
  norm_num at hC

/-- Algebraic refutation of `n = 17` catalog configuration `159`
(original id `166`). -/
theorem not_hasRealGeom_alg17_159 :
    ¬ HasRealGeom 17 (unpackInc 17
      11838161141495483449348733206954351434679715225370050751116662098371183691320233943040) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP11, hP0,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 11 0 0 1 4 (by decide)
  obtain ⟨t, hP15, ht0, hL7⟩ :=
    exists_param_xy_and_join hu hcrv hinc hP13 hP14 hP0 (p := 15) (l0 := 0) (lj := 7) (by decide)
  have hL9 : PropEq (u 9) ![t, -1, 0] :=
    hP11.line_join_eq hP15 (hu 9) (hcrv 11 15 (by decide))
      ((hinc 11 9).mpr (by decide)) ((hinc 15 9).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP10 : PropEq (v 10) ![t - 1, 0, t] :=
    hL1.point_meet_eq hL7 (hv 10) (hcru 1 7 (by decide))
      ((hinc 10 1).mpr (by decide)) ((hinc 10 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL6 : PropEq (u 6) ![t, 0, -t + 1] :=
    hP10.line_join_eq hP14 (hu 6) (hcrv 10 14 (by decide))
      ((hinc 10 6).mpr (by decide)) ((hinc 14 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨s, hP16, hs0⟩ :=
    exists_param_on_line_xy hu hcrv hinc hP13 hP14 (p := 16) (l := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL10 : PropEq (u 10) ![s, -1, -s + 1] :=
    hP0.line_join_eq hP16 (hu 10) (hcrv 0 16 (by decide))
      ((hinc 0 10).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![s, -1, 0] :=
    hP11.line_join_eq hP16 (hu 12) (hcrv 11 16 (by decide))
      ((hinc 11 12).mpr (by decide)) ((hinc 16 12).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP5 : PropEq (v 5) ![t - 1, t * s - s, t] :=
    hL6.point_meet_eq hL12 (hv 5) (hcru 6 12 (by decide))
      ((hinc 5 6).mpr (by decide)) ((hinc 5 12).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP9 : PropEq (v 9) ![0, s - 1, -1] :=
    hL4.point_meet_eq hL10 (hv 9) (hcru 4 10 (by decide))
      ((hinc 9 4).mpr (by decide)) ((hinc 9 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![0, 1, s - 1] :=
    hP9.line_join_eq hP13 (hu 3) (hcrv 9 13 (by decide))
      ((hinc 9 3).mpr (by decide)) ((hinc 13 3).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL13 : PropEq (u 13) ![t * s - t - s, 1, -t * s + t + s - 1] :=
    hP0.line_join_eq hP5 (hu 13) (hcrv 0 5 (by decide))
      ((hinc 0 13).mpr (by decide)) ((hinc 5 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP1 : PropEq (v 1) ![0, t * s - t - s + 1, 1] :=
    hL4.point_meet_eq hL13 (hv 1) (hcru 4 13 (by decide))
      ((hinc 1 4).mpr (by decide)) ((hinc 1 13).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP3 : PropEq (v 3) ![t * s - t - s + 1, t ^ 2 * s - t ^ 2 - t * s + t, t * s - s] :=
    hL9.point_meet_eq hL13 (hv 3) (hcru 9 13 (by decide))
      ((hinc 3 9).mpr (by decide)) ((hinc 3 13).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![s - 1, t * s - t, -t] :=
    hL3.point_meet_eq hL9 (hv 6) (hcru 3 9 (by decide))
      ((hinc 6 3).mpr (by decide)) ((hinc 6 9).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t - s, -t * s + t, t] :=
    hL3.point_meet_eq hL7 (hv 8) (hcru 3 7 (by decide))
      ((hinc 8 3).mpr (by decide)) ((hinc 8 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL5 : PropEq (u 5) ![t ^ 3 * s - t ^ 3 + t ^ 2 * s ^ 2 - 2 * t ^ 2 * s + t ^ 2 - t * s ^ 2
    + t * s, t ^ 2 - t * s ^ 2 - t + s ^ 2, -t ^ 3 * s + t ^ 3 + 2 * t ^ 2 * s - 2 * t ^ 2 - t * s
    + t] :=
    hP3.line_join_eq hP8 (hu 5) (hcrv 3 8 (by decide))
      ((hinc 3 5).mpr (by decide)) ((hinc 8 5).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL11 : PropEq (u 11) ![t ^ 2 * s - t ^ 2, -s + 1, t * s ^ 2 - 2 * t * s + t - s ^ 2 + 2 * s
    - 1] :=
    hP1.line_join_eq hP6 (hu 11) (hcrv 1 6 (by decide))
      ((hinc 1 11).mpr (by decide)) ((hinc 6 11).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP3.ne_zero (hv 3) (by funext i; fin_cases i <;> dsimp <;> ring)
  have hs1 : s ≠ 1 := fun h ↦ by
    subst h; exact hL11.ne_zero (hu 11) (by funext i; fin_cases i <;> dsimp <;> ring)
  have heq1 : t ^ 2 - t * s ^ 2 - t + s ^ 2 = 0 := by
    have h := hP14.dot_eq_zero hL5 ((hinc 14 5).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have heq2 : t ^ 2 * s - t ^ 2 - s ^ 2 + s = 0 := by
    have h := hP16.dot_eq_zero hL11 ((hinc 16 11).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have h1 : t - s ^ 2 = 0 := by
    have h : (t - 1) * (t - s ^ 2) = 0 := by linear_combination heq1
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ht1)
  have h2 : t ^ 2 - s = 0 := by
    have h : (s - 1) * (t ^ 2 - s) = 0 := by linear_combination heq2
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hs1)
  have h3 : t * (t - 1) * (t ^ 2 + t + 1) = 0 := by
    linear_combination (t ^ 2 + s) * h2 - h1
  have h4 : t ^ 2 + t + 1 = 0 :=
    (mul_eq_zero.mp h3).resolve_left (mul_ne_zero ht0 (sub_ne_zero.mpr ht1))
  nlinarith [sq_nonneg (2 * t + 1)]

/-- Algebraic refutation of `n = 17` catalog configuration `160`
(original id `167`). -/
theorem not_hasRealGeom_alg17_160 :
    ¬ HasRealGeom 17 (unpackInc 17
      11838161141495483449401388951054118986664953145054221490439333324396993697372965560320) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP12, hP0,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 12 0 0 1 4 (by decide)
  obtain ⟨t, hP15, ht0, hL7⟩ :=
    exists_param_xy_and_join hu hcrv hinc hP13 hP14 hP0 (p := 15) (l0 := 0) (lj := 7) (by decide)
  have hL9 : PropEq (u 9) ![t, -1, 0] :=
    hP12.line_join_eq hP15 (hu 9) (hcrv 12 15 (by decide))
      ((hinc 12 9).mpr (by decide)) ((hinc 15 9).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP10 : PropEq (v 10) ![t - 1, 0, t] :=
    hL1.point_meet_eq hL7 (hv 10) (hcru 1 7 (by decide))
      ((hinc 10 1).mpr (by decide)) ((hinc 10 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL6 : PropEq (u 6) ![t, 0, -t + 1] :=
    hP10.line_join_eq hP14 (hu 6) (hcrv 10 14 (by decide))
      ((hinc 10 6).mpr (by decide)) ((hinc 14 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t - 1, t ^ 2 - t, t] :=
    hL6.point_meet_eq hL9 (hv 6) (hcru 6 9 (by decide))
      ((hinc 6 6).mpr (by decide)) ((hinc 6 9).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL14 : PropEq (u 14) ![t ^ 2 - 2 * t, 1, -t ^ 2 + 2 * t - 1] :=
    hP0.line_join_eq hP6 (hu 14) (hcrv 0 6 (by decide))
      ((hinc 0 14).mpr (by decide)) ((hinc 6 14).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP2 : PropEq (v 2) ![t ^ 2 - 2 * t + 1, 0, t ^ 2 - 2 * t] :=
    hL1.point_meet_eq hL14 (hv 2) (hcru 1 14 (by decide))
      ((hinc 2 1).mpr (by decide)) ((hinc 2 14).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL8 : PropEq (u 8) ![t ^ 2 - 2 * t, -t + 2, -t ^ 2 + 2 * t - 1] :=
    hP2.line_join_eq hP15 (hu 8) (hcrv 2 15 (by decide))
      ((hinc 2 8).mpr (by decide)) ((hinc 15 8).mpr (by decide))
      (c := ((-1 : ℝ) * t)) ((mul_ne_zero (by norm_num) (ht0)))
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨s, hP16, hs0⟩ :=
    exists_param_on_line_xy hu hcrv hinc hP13 hP14 (p := 16) (l := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL10 : PropEq (u 10) ![s, -1, -s + 1] :=
    hP0.line_join_eq hP16 (hu 10) (hcrv 0 16 (by decide))
      ((hinc 0 10).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL11 : PropEq (u 11) ![t * s, -t, t ^ 2 - t * s - t + s] :=
    hP6.line_join_eq hP16 (hu 11) (hcrv 6 16 (by decide))
      ((hinc 6 11).mpr (by decide)) ((hinc 16 11).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![s, -1, 0] :=
    hP12.line_join_eq hP16 (hu 12) (hcrv 12 16 (by decide))
      ((hinc 12 12).mpr (by decide)) ((hinc 16 12).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP4 : PropEq (v 4) ![t ^ 2 - 2 * t + 1, t ^ 2 * s - 2 * t * s + s, t ^ 2 - 2 * t + s] :=
    hL12.point_meet_eq hL14 (hv 4) (hcru 12 14 (by decide))
      ((hinc 4 12).mpr (by decide)) ((hinc 4 14).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP5 : PropEq (v 5) ![t ^ 2 - 2 * t + 1, t ^ 2 * s - 2 * t * s + s, t ^ 2 - t * s - 2 * t +
    2 * s] :=
    hL8.point_meet_eq hL12 (hv 5) (hcru 8 12 (by decide))
      ((hinc 5 8).mpr (by decide)) ((hinc 5 12).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP7 : PropEq (v 7) ![t - 1, t - s, t] :=
    hL6.point_meet_eq hL10 (hv 7) (hcru 6 10 (by decide))
      ((hinc 7 6).mpr (by decide)) ((hinc 7 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP9 : PropEq (v 9) ![0, s - 1, -1] :=
    hL4.point_meet_eq hL10 (hv 9) (hcru 4 10 (by decide))
      ((hinc 9 4).mpr (by decide)) ((hinc 9 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP11 : PropEq (v 11) ![2 * t ^ 3 - t ^ 2 * s - 5 * t ^ 2 + 3 * t * s + 3 * t - 2 * s, t ^ 4
    - 3 * t ^ 3 + t ^ 2 * s + 2 * t ^ 2 - t * s, t ^ 3 - t ^ 2 * s - 2 * t ^ 2 + 2 * t * s] :=
    hL8.point_meet_eq hL11 (hv 11) (hcru 8 11 (by decide))
      ((hinc 11 8).mpr (by decide)) ((hinc 11 11).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL2 : PropEq (u 2) ![t ^ 3 * s - t ^ 3 - t ^ 2 * s + 2 * t ^ 2 - 2 * t * s + s ^ 2, -t ^ 2
    + t * s + t - s, -t ^ 3 * s + t ^ 3 + 2 * t ^ 2 * s - 2 * t ^ 2 - t * s + t] :=
    hP4.line_join_eq hP7 (hu 2) (hcrv 4 7 (by decide))
      ((hinc 4 2).mpr (by decide)) ((hinc 7 2).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![2 * t ^ 2 * s - t ^ 2 - t * s ^ 2 - 3 * t * s + 2 * t + 2 * s ^ 2 - s,
    -t ^ 2 + 2 * t - 1, -t ^ 2 * s + t ^ 2 + 2 * t * s - 2 * t - s + 1] :=
    hP5.line_join_eq hP9 (hu 3) (hcrv 5 9 (by decide))
      ((hinc 5 3).mpr (by decide)) ((hinc 9 3).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL5 : PropEq (u 5) ![t ^ 3 - t ^ 2 * s - 2 * t ^ 2 + 2 * t * s, 0, -2 * t ^ 3 + t ^ 2 * s +
    5 * t ^ 2 - 3 * t * s - 3 * t + 2 * s] :=
    hP11.line_join_eq hP14 (hu 5) (hcrv 11 14 (by decide))
      ((hinc 11 5).mpr (by decide)) ((hinc 14 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL16 : PropEq (u 16) ![2 * t ^ 2 * s - t ^ 2 - 4 * t * s + 2 * t + s ^ 2, -t ^ 2 + 2 * t -
    1, -t ^ 2 * s + t ^ 2 + 2 * t * s - 2 * t - s + 1] :=
    hP4.line_join_eq hP9 (hu 16) (hcrv 4 9 (by decide))
      ((hinc 4 16).mpr (by decide)) ((hinc 9 16).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![2 * t ^ 5 - t ^ 4 * s - 9 * t ^ 4 + 5 * t ^ 3 * s + 15 * t ^ 3 - 9 * t
    ^ 2 * s - 11 * t ^ 2 + 7 * t * s + 3 * t - 2 * s, 3 * t ^ 5 * s - t ^ 5 - 3 * t ^ 4 * s ^ 2 -
    12 * t ^ 4 * s + 5 * t ^ 4 + t ^ 3 * s ^ 3 + 14 * t ^ 3 * s ^ 2 + 13 * t ^ 3 * s - 8 * t ^ 3 -
    5 * t ^ 2 * s ^ 3 - 20 * t ^ 2 * s ^ 2 + t ^ 2 * s + 4 * t ^ 2 + 8 * t * s ^ 3 + 7 * t * s ^ 2
    - 5 * t * s - 4 * s ^ 3 + 2 * s ^ 2, t ^ 5 - t ^ 4 * s - 4 * t ^ 4 + 4 * t ^ 3 * s + 5 * t ^ 3
    - 5 * t ^ 2 * s - 2 * t ^ 2 + 2 * t * s] :=
    hL3.point_meet_eq hL5 (hv 8) (hcru 3 5 (by decide))
      ((hinc 8 3).mpr (by decide)) ((hinc 8 5).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP8.ne_zero (hv 8) (by funext i; fin_cases i <;> dsimp <;> ring)
  have heq1 : t ^ 3 * s - t ^ 3 - t ^ 2 * s + 2 * t ^ 2 - 2 * t * s + s ^ 2 = 0 := by
    have h := hP13.dot_eq_zero hL2 ((hinc 13 2).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have heq2 : t ^ 3 * s - 4 * t ^ 2 * s + t ^ 2 + t * s ^ 2 + 3 * t * s - t - s ^ 2 = 0 := by
    have h := hP10.dot_eq_zero hL16 ((hinc 10 16).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hs1 : s - 1 = 0 := by
    have h : t * (t - 1) ^ 3 * (s - 1) = 0 := by
      linear_combination (t - 1) * heq1 - heq2
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero ht0 (pow_ne_zero 3 (sub_ne_zero.mpr ht1)))
  have hfin : (t - 1) ^ 2 = 0 := by
    linear_combination heq1 - (s + t ^ 3 - t ^ 2 - 2 * t + 1) * hs1
  exact (pow_ne_zero 2 (sub_ne_zero.mpr ht1)) hfin

/-- Algebraic refutation of `n = 17` catalog configuration `282`
(original id `313`). -/
theorem not_hasRealGeom_alg17_282 :
    ¬ HasRealGeom 17 (unpackInc 17
      11747098768765415041659725403382590989326065155511655774661709720624192895505687764992) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP11, hP0,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 11 0 0 1 4 (by decide)
  have hL10 : PropEq (u 10) ![1, -1, 0] :=
    hP0.line_join_eq hP11 (hu 10) (hcrv 0 11 (by decide))
      ((hinc 0 10).mpr (by decide)) ((hinc 11 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP16 : PropEq (v 16) ![1, 1, 0] :=
    hL0.point_meet_eq hL10 (hv 16) (hcru 0 10 (by decide))
      ((hinc 16 0).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨t, hP15, ht0, hL7⟩ :=
    exists_param_xy_and_join hu hcrv hinc hP13 hP14 hP0 (p := 15) (l0 := 0) (lj := 7) (by decide)
  have hL9 : PropEq (u 9) ![t, -1, 0] :=
    hP11.line_join_eq hP15 (hu 9) (hcrv 11 15 (by decide))
      ((hinc 11 9).mpr (by decide)) ((hinc 15 9).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP9 : PropEq (v 9) ![0, t - 1, -1] :=
    hL4.point_meet_eq hL7 (hv 9) (hcru 4 7 (by decide))
      ((hinc 9 4).mpr (by decide)) ((hinc 9 7).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![0, 1, t - 1] :=
    hP9.line_join_eq hP13 (hu 3) (hcrv 9 13 (by decide))
      ((hinc 9 3).mpr (by decide)) ((hinc 13 3).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP7 : PropEq (v 7) ![t - 1, t - 1, -1] :=
    hL3.point_meet_eq hL10 (hv 7) (hcru 3 10 (by decide))
      ((hinc 7 3).mpr (by decide)) ((hinc 7 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL8 : PropEq (u 8) ![t, -1, t ^ 2 - 2 * t + 1] :=
    hP7.line_join_eq hP15 (hu 8) (hcrv 7 15 (by decide))
      ((hinc 7 8).mpr (by decide)) ((hinc 15 8).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP2 : PropEq (v 2) ![t ^ 2 - 2 * t + 1, 0, -t] :=
    hL1.point_meet_eq hL8 (hv 2) (hcru 1 8 (by decide))
      ((hinc 2 1).mpr (by decide)) ((hinc 2 8).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL13 : PropEq (u 13) ![t, -t ^ 2 + t - 1, t ^ 2 - 2 * t + 1] :=
    hP0.line_join_eq hP2 (hu 13) (hcrv 0 2 (by decide))
      ((hinc 0 13).mpr (by decide)) ((hinc 2 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL16 : PropEq (u 16) ![t ^ 2 - t, t ^ 2 - 2 * t + 1, t ^ 3 - 3 * t ^ 2 + 3 * t - 1] :=
    hP2.line_join_eq hP9 (hu 16) (hcrv 2 9 (by decide))
      ((hinc 2 16).mpr (by decide)) ((hinc 9 16).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP1 : PropEq (v 1) ![0, t ^ 2 - 2 * t + 1, t ^ 2 - t + 1] :=
    hL4.point_meet_eq hL13 (hv 1) (hcru 4 13 (by decide))
      ((hinc 1 4).mpr (by decide)) ((hinc 1 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP4 : PropEq (v 4) ![t ^ 2 - 2 * t + 1, t ^ 3 - 2 * t ^ 2 + t, t ^ 3 - t ^ 2] :=
    hL9.point_meet_eq hL13 (hv 4) (hcru 9 13 (by decide))
      ((hinc 4 9).mpr (by decide)) ((hinc 4 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP10 : PropEq (v 10) ![t ^ 3 - 3 * t ^ 2 + 3 * t - 1, t ^ 4 - 3 * t ^ 3 + 3 * t ^ 2 - t, -t
    ^ 3 + t ^ 2] :=
    hL9.point_meet_eq hL16 (hv 10) (hcru 9 16 (by decide))
      ((hinc 10 9).mpr (by decide)) ((hinc 10 16).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL6 : PropEq (u 6) ![t ^ 3 - t ^ 2, 0, t ^ 3 - 3 * t ^ 2 + 3 * t - 1] :=
    hP10.line_join_eq hP14 (hu 6) (hcrv 10 14 (by decide))
      ((hinc 10 6).mpr (by decide)) ((hinc 14 6).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL11 : PropEq (u 11) ![t ^ 2 - t + 1, -t ^ 2 + t - 1, t ^ 2 - 2 * t + 1] :=
    hP1.line_join_eq hP16 (hu 11) (hcrv 1 16 (by decide))
      ((hinc 1 11).mpr (by decide)) ((hinc 16 11).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t ^ 3 - 3 * t ^ 2 + 3 * t - 1, t ^ 4 - 2 * t ^ 3 + t ^ 2, -t ^ 3 + t ^
    2] :=
    hL3.point_meet_eq hL6 (hv 6) (hcru 3 6 (by decide))
      ((hinc 6 3).mpr (by decide)) ((hinc 6 6).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP4.ne_zero (hv 4) (by funext i; fin_cases i <;> dsimp <;> ring)
  have heq1 : -t ^ 6 + 3 * t ^ 5 - 5 * t ^ 4 + 7 * t ^ 3 - 7 * t ^ 2 + 4 * t - 1 = 0 := by
    have h := hP6.dot_eq_zero hL11 ((hinc 6 11).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : t ^ 4 - t ^ 3 + 2 * t ^ 2 - 2 * t + 1 = 0 := by
    have hfac : ((-1 : ℝ) * (t - 1) ^ 2) * (t ^ 4 - t ^ 3 + 2 * t ^ 2 - 2 * t + 1) = 0 := by
      linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2
      (sub_ne_zero.mpr ht1)))
  nlinarith [sq_nonneg (2 * t ^ 2 - t + 1), sq_nonneg (t - 1)]

/-- Algebraic refutation of `n = 17` catalog configuration `358`
(original id `410`). -/
theorem not_hasRealGeom_alg17_358 :
    ¬ HasRealGeom 17 (unpackInc 17
      11838161141495483449299368070237588666386235665772842234361068097317994276597905612800) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP2, hP0,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 2 0 0 1 4 (by decide)
  have hL14 : PropEq (u 14) ![1, -1, 0] :=
    hP0.line_join_eq hP2 (hu 14) (hcrv 0 2 (by decide))
      ((hinc 0 14).mpr (by decide)) ((hinc 2 14).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨t, hP16, ht0, hL10⟩ :=
    exists_param_xy_and_join hu hcrv hinc hP13 hP14 hP0 (p := 16) (l0 := 0) (lj := 10) (by decide)
  have hP11 : PropEq (v 11) ![t - 1, 0, t] :=
    hL1.point_meet_eq hL10 (hv 11) (hcru 1 10 (by decide))
      ((hinc 11 1).mpr (by decide)) ((hinc 11 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL6 : PropEq (u 6) ![t, 0, -t + 1] :=
    hP11.line_join_eq hP14 (hu 6) (hcrv 11 14 (by decide))
      ((hinc 11 6).mpr (by decide)) ((hinc 14 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP4 : PropEq (v 4) ![t - 1, t - 1, t] :=
    hL6.point_meet_eq hL14 (hv 4) (hcru 6 14 (by decide))
      ((hinc 4 6).mpr (by decide)) ((hinc 4 14).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![t ^ 2, -t, -t ^ 2 + 2 * t - 1] :=
    hP4.line_join_eq hP16 (hu 12) (hcrv 4 16 (by decide))
      ((hinc 4 12).mpr (by decide)) ((hinc 16 12).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP5 : PropEq (v 5) ![0, t ^ 2 - 2 * t + 1, -t] :=
    hL4.point_meet_eq hL12 (hv 5) (hcru 4 12 (by decide))
      ((hinc 5 4).mpr (by decide)) ((hinc 5 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL2 : PropEq (u 2) ![0, t, t ^ 2 - 2 * t + 1] :=
    hP5.line_join_eq hP13 (hu 2) (hcrv 5 13 (by decide))
      ((hinc 5 2).mpr (by decide)) ((hinc 13 2).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL13 : PropEq (u 13) ![t ^ 2 - t + 1, -t, -t ^ 2 + 2 * t - 1] :=
    hP0.line_join_eq hP5 (hu 13) (hcrv 0 5 (by decide))
      ((hinc 0 13).mpr (by decide)) ((hinc 5 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP3 : PropEq (v 3) ![t ^ 2 - 2 * t + 1, 0, t ^ 2 - t + 1] :=
    hL1.point_meet_eq hL13 (hv 3) (hcru 1 13 (by decide))
      ((hinc 3 1).mpr (by decide)) ((hinc 3 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP9 : PropEq (v 9) ![t - 1, -t ^ 3 + 2 * t ^ 2 - t, t ^ 2] :=
    hL2.point_meet_eq hL10 (hv 9) (hcru 2 10 (by decide))
      ((hinc 9 2).mpr (by decide)) ((hinc 9 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL5 : PropEq (u 5) ![t ^ 2 - t + 1, 0, -t ^ 2 + 2 * t - 1] :=
    hP3.line_join_eq hP14 (hu 5) (hcrv 3 14 (by decide))
      ((hinc 3 5).mpr (by decide)) ((hinc 14 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL16 : PropEq (u 16) ![t ^ 3 - 2 * t ^ 2 + 2 * t - 1, -t + 1, -t ^ 3 + 3 * t ^ 2 - 3 * t +
    1] :=
    hP3.line_join_eq hP4 (hu 16) (hcrv 3 4 (by decide))
      ((hinc 3 16).mpr (by decide)) ((hinc 4 16).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t ^ 2 - 2 * t + 1, t ^ 2 - 2 * t + 1, t ^ 2 - t + 1] :=
    hL5.point_meet_eq hL14 (hv 6) (hcru 5 14 (by decide))
      ((hinc 6 5).mpr (by decide)) ((hinc 6 14).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t ^ 3 - 2 * t ^ 2 + t, -t ^ 4 + 3 * t ^ 3 - 4 * t ^ 2 + 3 * t - 1, t ^
    3 - t ^ 2 + t] :=
    hL2.point_meet_eq hL5 (hv 8) (hcru 2 5 (by decide))
      ((hinc 8 2).mpr (by decide)) ((hinc 8 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP10 : PropEq (v 10) ![0, t ^ 3 - 3 * t ^ 2 + 3 * t - 1, -t + 1] :=
    hL4.point_meet_eq hL16 (hv 10) (hcru 4 16 (by decide))
      ((hinc 10 4).mpr (by decide)) ((hinc 10 16).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL7 : PropEq (u 7) ![t ^ 4 - 2 * t ^ 3 + 3 * t ^ 2 - 2 * t + 1, -t ^ 2, -t ^ 4 + 2 * t ^ 3
    - 2 * t ^ 2 + 2 * t - 1] :=
    hP0.line_join_eq hP8 (hu 7) (hcrv 0 8 (by decide))
      ((hinc 0 7).mpr (by decide)) ((hinc 8 7).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL8 : PropEq (u 8) ![t ^ 4 - 3 * t ^ 3 + 3 * t ^ 2 - t, -t ^ 2 + 2 * t - 1, -t ^ 4 + 4 * t
    ^ 3 - 6 * t ^ 2 + 4 * t - 1] :=
    hP10.line_join_eq hP11 (hu 8) (hcrv 10 11 (by decide))
      ((hinc 10 8).mpr (by decide)) ((hinc 11 8).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL9 : PropEq (u 9) ![t ^ 5 - 2 * t ^ 4 + 2 * t ^ 3 - 2 * t ^ 2 + t, -t ^ 4 + 3 * t ^ 3 - 3
    * t ^ 2 + 2 * t - 1, -t ^ 5 + 4 * t ^ 4 - 7 * t ^ 3 + 7 * t ^ 2 - 4 * t + 1] :=
    hP6.line_join_eq hP9 (hu 9) (hcrv 6 9 (by decide))
      ((hinc 6 9).mpr (by decide)) ((hinc 9 9).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP15 : PropEq (v 15) ![t ^ 2, t ^ 4 - 2 * t ^ 3 + 3 * t ^ 2 - 2 * t + 1, 0] :=
    hL0.point_meet_eq hL7 (hv 15) (hcru 0 7 (by decide))
      ((hinc 15 0).mpr (by decide)) ((hinc 15 7).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP10.ne_zero (hv 10) (by funext i; fin_cases i <;> dsimp <;> ring)
  have heq1 : t ^ 5 - 5 * t ^ 4 + 9 * t ^ 3 - 8 * t ^ 2 + 4 * t - 1 = 0 := by
    have h := hP15.dot_eq_zero hL8 ((hinc 15 8).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : t ^ 3 - 3 * t ^ 2 + 2 * t - 1 = 0 := by
    have hfac : ((t - 1) ^ 2) * (t ^ 3 - 3 * t ^ 2 + 2 * t - 1) = 0 := by
      linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr ht1))
  have heq2 : -t ^ 8 + 6 * t ^ 7 - 14 * t ^ 6 + 21 * t ^ 5 - 23 * t ^ 4 + 18 * t ^ 3 - 10 * t ^ 2
    + 4 * t - 1 = 0 := by
    have h := hP15.dot_eq_zero hL9 ((hinc 15 9).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq2 : t ^ 7 - 5 * t ^ 6 + 9 * t ^ 5 - 12 * t ^ 4 + 11 * t ^ 3 - 7 * t ^ 2 + 3 * t - 1 = 0
    := by
    have hfac : ((-1 : ℝ) * (t - 1)) * (t ^ 7 - 5 * t ^ 6 + 9 * t ^ 5 - 12 * t ^ 4 + 11 * t ^ 3 -
      7 * t ^ 2 + 3 * t - 1) = 0 := by
      linear_combination heq2
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ht1))
  have hC : (7 : ℝ) = 0 := by
    linear_combination (-10 * t ^ 6 + 39 * t ^ 5 - 38 * t ^ 4 + 39 * t ^ 3 - 16 * t ^ 2 - 5 * t +
      3) * hq1 + (10 * t ^ 2 - 19 * t - 10) * hq2
  norm_num at hC

/-- Algebraic refutation of `n = 17` catalog configuration `384`
(original id `442`). -/
theorem not_hasRealGeom_alg17_384 :
    ¬ HasRealGeom 17 (unpackInc 17
      54425135174459422039269013901972708772303676007582141428472918710704794770145512906752) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP12, hP0,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 12 0 0 1 4 (by decide)
  obtain ⟨hL7, hP15⟩ :=
    diag_join_and_meet hv hu hcrv hcru hinc hP0 hP12 hL0 (pm := 15) (ld := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t, hP16, ht0, hL10⟩ :=
    exists_param_xy_and_join hu hcrv hinc hP13 hP14 hP0 (p := 16) (l0 := 0) (lj := 10) (by decide)
  have hP8 : PropEq (v 8) ![t - 1, 0, t] :=
    hL1.point_meet_eq hL10 (hv 8) (hcru 1 10 (by decide))
      ((hinc 8 1).mpr (by decide)) ((hinc 8 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL5 : PropEq (u 5) ![t, 0, -t + 1] :=
    hP8.line_join_eq hP14 (hu 5) (hcrv 8 14 (by decide))
      ((hinc 8 5).mpr (by decide)) ((hinc 14 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨s, hP4raw⟩ : ∃ s : ℝ,
      PropEq (v 4) (![t - 1, 0, t] + s • ![0, 0, 1]) :=
    PropEq.param_on_line (hu 1)
      (hP8.dot_eq_zero (PropEq.refl _) ((hinc 8 1).mpr (by decide)))
      (hP12.dot_eq_zero (PropEq.refl _) ((hinc 12 1).mpr (by decide)))
      (hP8.cross_ne_zero hP12 (hcrv 8 12 (by decide)))
      ((hinc 4 1).mpr (by decide))
      ((PropEq.refl _).cross_ne_zero hP12 (hcrv 4 12 (by decide)))
  have hP4 : PropEq (v 4) ![t - 1, 0, t + s] :=
    hP4raw.rescale one_ne_zero (by funext i; fin_cases i <;> dsimp <;> ring)
  have hs0 : s ≠ 0 := by
    intro h; subst h
    have hcr := hP4raw.cross_ne_zero hP8 (hcrv 4 8 (by decide))
    exact hcr (by funext i; fin_cases i <;> simp)
  have hL11 : PropEq (u 11) ![t ^ 2 + t * s, -t - s, -t ^ 2 + t] :=
    hP4.line_join_eq hP16 (hu 11) (hcrv 4 16 (by decide))
      ((hinc 4 11).mpr (by decide)) ((hinc 16 11).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL14 : PropEq (u 14) ![t + s, -s - 1, -t + 1] :=
    hP0.line_join_eq hP4 (hu 14) (hcrv 0 4 (by decide))
      ((hinc 0 14).mpr (by decide)) ((hinc 4 14).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP1 : PropEq (v 1) ![0, t ^ 2 - t, -t - s] :=
    hL4.point_meet_eq hL11 (hv 1) (hcru 4 11 (by decide))
      ((hinc 1 4).mpr (by decide)) ((hinc 1 11).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP5 : PropEq (v 5) ![0, t - 1, -s - 1] :=
    hL4.point_meet_eq hL14 (hv 5) (hcru 4 14 (by decide))
      ((hinc 5 4).mpr (by decide)) ((hinc 5 14).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t * s + t - s - 1, t * s - s, t * s + t] :=
    hL5.point_meet_eq hL14 (hv 6) (hcru 5 14 (by decide))
      ((hinc 6 5).mpr (by decide)) ((hinc 6 14).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![0, t * s + t, -t * s + s] :=
    hP6.line_join_eq hP13 (hu 3) (hcrv 6 13 (by decide))
      ((hinc 6 3).mpr (by decide)) ((hinc 13 3).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL9 : PropEq (u 9) ![t * s + t, -t * s - t, -t + 1] :=
    hP6.line_join_eq hP15 (hu 9) (hcrv 6 15 (by decide))
      ((hinc 6 9).mpr (by decide)) ((hinc 15 9).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![t * s + t, -s - 1, -t + 1] :=
    hP5.line_join_eq hP16 (hu 12) (hcrv 5 16 (by decide))
      ((hinc 5 12).mpr (by decide)) ((hinc 16 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL15 : PropEq (u 15) ![t ^ 3 - t ^ 2, -t ^ 2 - t * s + t + s, -t ^ 3 + 2 * t ^ 2 - t] :=
    hP1.line_join_eq hP8 (hu 15) (hcrv 1 8 (by decide))
      ((hinc 1 15).mpr (by decide)) ((hinc 8 15).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP3 : PropEq (v 3) ![t ^ 2 * s + t ^ 2 - 2 * t * s - 2 * t + s + 1, 0, t ^ 2 * s ^ 2 + 2 *
    t ^ 2 * s + t ^ 2 - t * s ^ 2 - 2 * t * s - t] :=
    hL9.point_meet_eq hL12 (hv 3) (hcru 9 12 (by decide))
      ((hinc 3 9).mpr (by decide)) ((hinc 3 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP7 : PropEq (v 7) ![t * s - s, t * s - s, t * s + t] :=
    hL3.point_meet_eq hL7 (hv 7) (hcru 3 7 (by decide))
      ((hinc 7 3).mpr (by decide)) ((hinc 7 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP3.ne_zero (hv 3) (by funext i; fin_cases i <;> dsimp <;> ring)
  have heq : -t ^ 4 - t ^ 3 * s + 2 * t ^ 3 - t ^ 2 * s ^ 2 + 2 * t ^ 2 * s - t ^ 2 + 2 * t * s ^
    2 - t * s - s ^ 2 = 0 := by
    have h := hP7.dot_eq_zero hL15 ((hinc 7 15).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hfac : (t - 1) ^ 2 * (t ^ 2 + t * s + s ^ 2) = 0 := by
    linear_combination -heq
  have hq : t ^ 2 + t * s + s ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr ht1))
  have hs2 : s ^ 2 > 0 := sq_pos_of_ne_zero hs0
  nlinarith [sq_nonneg (2 * t + s)]

/-- Algebraic refutation of `n = 17` catalog configuration `479`
(original id `555`). -/
theorem not_hasRealGeom_alg17_479 :
    ¬ HasRealGeom 17 (unpackInc 17
      27258095473544275284164660484184295725286641324201474605551416174824947297944349564928) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP12, hP3,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 12 3 0 1 4 (by decide)
  have hL2 : PropEq (u 2) ![0, 1, -1] :=
    hP3.line_join_eq hP13 (hu 2) (hcrv 3 13 (by decide))
      ((hinc 3 2).mpr (by decide)) ((hinc 13 2).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL9 : PropEq (u 9) ![1, -1, 0] :=
    hP3.line_join_eq hP12 (hu 9) (hcrv 3 12 (by decide))
      ((hinc 3 9).mpr (by decide)) ((hinc 12 9).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP15 : PropEq (v 15) ![1, 1, 0] :=
    hL0.point_meet_eq hL9 (hv 15) (hcru 0 9 (by decide))
      ((hinc 15 0).mpr (by decide)) ((hinc 15 9).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨t, hP11raw⟩ : ∃ t : ℝ,
      PropEq (v 11) (![0, 0, 1] + t • ![1, 0, 0]) :=
    PropEq.param_on_line (hu 1)
      (hP12.dot_eq_zero (PropEq.refl _) ((hinc 12 1).mpr (by decide)))
      (hP13.dot_eq_zero (PropEq.refl _) ((hinc 13 1).mpr (by decide)))
      (hP12.cross_ne_zero hP13 (hcrv 12 13 (by decide)))
      ((hinc 11 1).mpr (by decide))
      ((PropEq.refl _).cross_ne_zero hP13 (hcrv 11 13 (by decide)))
  have hP11 : PropEq (v 11) ![t, 0, 1] :=
    hP11raw.rescale one_ne_zero (by funext i; fin_cases i <;> dsimp <;> ring)
  have ht0 : t ≠ 0 := by
    intro h; subst h
    have hcr := hP11raw.cross_ne_zero hP12 (hcrv 11 12 (by decide))
    exact hcr (by funext i; fin_cases i <;> simp)
  have hL5 : PropEq (u 5) ![1, 0, -t] :=
    hP11.line_join_eq hP14 (hu 5) (hcrv 11 14 (by decide))
      ((hinc 11 5).mpr (by decide)) ((hinc 14 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL7 : PropEq (u 7) ![1, -1, -t] :=
    hP11.line_join_eq hP15 (hu 7) (hcrv 11 15 (by decide))
      ((hinc 11 7).mpr (by decide)) ((hinc 15 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL16 : PropEq (u 16) ![1, t - 1, -t] :=
    hP3.line_join_eq hP11 (hu 16) (hcrv 3 11 (by decide))
      ((hinc 3 16).mpr (by decide)) ((hinc 11 16).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP7 : PropEq (v 7) ![t, 1, 1] :=
    hL2.point_meet_eq hL5 (hv 7) (hcru 2 5 (by decide))
      ((hinc 7 2).mpr (by decide)) ((hinc 7 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP10 : PropEq (v 10) ![0, t, t - 1] :=
    hL16.point_meet_eq hL4 (hv 10) (hcru 16 4 (by decide))
      ((hinc 10 16).mpr (by decide)) ((hinc 10 4).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![0, t - 1, -t] :=
    hP10.line_join_eq hP13 (hu 3) (hcrv 10 13 (by decide))
      ((hinc 10 3).mpr (by decide)) ((hinc 13 3).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL10 : PropEq (u 10) ![1, t ^ 2 - t, -t ^ 2] :=
    hP7.line_join_eq hP10 (hu 10) (hcrv 7 10 (by decide))
      ((hinc 7 10).mpr (by decide)) ((hinc 10 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t ^ 2, t, t - 1] :=
    hL3.point_meet_eq hL7 (hv 8) (hcru 3 7 (by decide))
      ((hinc 8 3).mpr (by decide)) ((hinc 8 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP16 : PropEq (v 16) ![t ^ 2 - t, -1, 0] :=
    hL0.point_meet_eq hL10 (hv 16) (hcru 0 10 (by decide))
      ((hinc 16 0).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL6 : PropEq (u 6) ![t - 1, 0, -t ^ 2] :=
    hP8.line_join_eq hP14 (hu 6) (hcrv 8 14 (by decide))
      ((hinc 8 6).mpr (by decide)) ((hinc 14 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![1, t ^ 2 - t, 0] :=
    hP12.line_join_eq hP16 (hu 12) (hcrv 12 16 (by decide))
      ((hinc 12 12).mpr (by decide)) ((hinc 16 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t ^ 2, t - 1, t - 1] :=
    hL2.point_meet_eq hL6 (hv 6) (hcru 2 6 (by decide))
      ((hinc 6 2).mpr (by decide)) ((hinc 6 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have heq1 : t ^ 3 - t ^ 2 + t = 0 := by
    have h := hP6.dot_eq_zero hL12 ((hinc 6 12).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : t ^ 2 - t + 1 = 0 := by
    have hfac : (t) * (t ^ 2 - t + 1) = 0 := by
      linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (ht0)
  nlinarith [sq_nonneg (2 * t - 1)]

end PaperLib.PointConfiguration
