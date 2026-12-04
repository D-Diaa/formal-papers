module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweCore
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Bokowski–Schewe Algebraic Coordinate Refutations (Part 2)

Algebraic projective-coordinate refutations of the non-realizable `(16_4)` and `(17_4)`
catalog configurations whose non-realizability is established via projective frame
normalization (`exists_stdFrame_of_triangle`) and exact polynomial identities rather than
mod-2 Plücker witnesses (Bokowski–Schewe, *Rev. Roumaine Math. Pures Appl.* 50 (2005),
483–493).
-/

public section

namespace PaperLib.PointConfiguration

private lemma join_param_zx_y {n : ℕ} {inc : Fin n → Fin n → Bool}
    {v u : Fin n → Fin 3 → ℝ} (hu : ∀ l, u l ≠ 0)
    (hcrv : ∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (v p₁) (v p₂) ≠ 0)
    (hinc : ∀ p l, v p ⬝ᵥ u l = 0 ↔ inc p l = true)
    {p b l : Fin n} {t : ℝ} (hp : PropEq (v p) ![t, 0, 1]) (hb : PropEq (v b) ![0, 1, 0])
    (hpb : p ≠ b) (h1 : inc p l = true) (h2 : inc b l = true) :
    PropEq (u l) ![1, 0, -t] :=
  hp.line_join_eq hb (hu l) (hcrv p b hpb) ((hinc p l).mpr h1) ((hinc b l).mpr h2)
    (c := (-1 : ℝ)) (by norm_num)
    (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)

private lemma join_unit_y {n : ℕ} {inc : Fin n → Fin n → Bool}
    {v u : Fin n → Fin 3 → ℝ} (hu : ∀ l, u l ≠ 0)
    (hcrv : ∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (v p₁) (v p₂) ≠ 0)
    (hinc : ∀ p l, v p ⬝ᵥ u l = 0 ↔ inc p l = true)
    {d b l : Fin n} (hd : PropEq (v d) ![1, 1, 1]) (hb : PropEq (v b) ![0, 1, 0])
    (hdb : d ≠ b) (h1 : inc d l = true) (h2 : inc b l = true) :
    PropEq (u l) ![1, 0, -1] :=
  hd.line_join_eq hb (hu l) (hcrv d b hdb) ((hinc d l).mpr h1) ((hinc b l).mpr h2)
    (c := (-1 : ℝ)) (by norm_num)
    (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)

/-- Algebraic refutation of `n = 17` catalog configuration `480`
(original id `556`). -/
theorem not_hasRealGeom_alg17_480 :
    ¬ HasRealGeom 17 (unpackInc 17
      27258095473544275284164660484184295725286641324201474605552035144844553959284780163072) :=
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
  obtain ⟨hL9, hP15⟩ :=
    diag_join_and_meet hv hu hcrv hcru hinc hP3 hP12 hL0 (pm := 15) (ld := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t, hP11, ht0⟩ :=
    exists_param_on_line_zx hu hcrv hinc hP12 hP13 (p := 11) (l := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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

/-- Algebraic refutation of `n = 17` catalog configuration `513`
(original id `599`). -/
theorem not_hasRealGeom_alg17_513 :
    ¬ HasRealGeom 17 (unpackInc 17
      27258095473544275284070969668890044786143937231202429214207092222269820987505700364288) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP7, hP0,
      hL0, hL1, hL5⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 7 0 0 1 5 (by decide)
  have hL10 : PropEq (u 10) ![1, -1, 0] :=
    hP0.line_join_eq hP7 (hu 10) (hcrv 0 7 (by decide))
      ((hinc 0 10).mpr (by decide)) ((hinc 7 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP16 : PropEq (v 16) ![1, 1, 0] :=
    hL0.point_meet_eq hL10 (hv 16) (hcru 0 10 (by decide))
      ((hinc 16 0).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨t, hP10raw⟩ : ∃ t : ℝ,
      PropEq (v 10) (![0, 0, 1] + t • ![1, 0, 0]) :=
    PropEq.param_on_line (hu 1)
      (hP7.dot_eq_zero (PropEq.refl _) ((hinc 7 1).mpr (by decide)))
      (hP13.dot_eq_zero (PropEq.refl _) ((hinc 13 1).mpr (by decide)))
      (hP7.cross_ne_zero hP13 (hcrv 7 13 (by decide)))
      ((hinc 10 1).mpr (by decide))
      ((PropEq.refl _).cross_ne_zero hP13 (hcrv 10 13 (by decide)))
  have hP10 : PropEq (v 10) ![t, 0, 1] :=
    hP10raw.rescale one_ne_zero (by funext i; fin_cases i <;> dsimp <;> ring)
  have ht0 : t ≠ 0 := by
    intro h; subst h
    have hcr := hP10raw.cross_ne_zero hP7 (hcrv 10 7 (by decide))
    exact hcr (by funext i; fin_cases i <;> simp)
  have hL6 : PropEq (u 6) ![1, 0, -t] :=
    join_param_zx_y hu hcrv hinc hP10 hP14 (l := 6) (by decide) (by decide) (by decide)
  have hL11 : PropEq (u 11) ![1, -1, -t] :=
    hP10.line_join_eq hP16 (hu 11) (hcrv 10 16 (by decide))
      ((hinc 10 11).mpr (by decide)) ((hinc 16 11).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP5 : PropEq (v 5) ![0, t, -1] :=
    hL5.point_meet_eq hL11 (hv 5) (hcru 5 11 (by decide))
      ((hinc 5 5).mpr (by decide)) ((hinc 5 11).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL2 : PropEq (u 2) ![0, 1, t] :=
    hP5.line_join_eq hP13 (hu 2) (hcrv 5 13 (by decide))
      ((hinc 5 2).mpr (by decide)) ((hinc 13 2).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL14 : PropEq (u 14) ![t + 1, -1, -t] :=
    hP0.line_join_eq hP5 (hu 14) (hcrv 0 5 (by decide))
      ((hinc 0 14).mpr (by decide)) ((hinc 5 14).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t, t ^ 2, 1] :=
    hL6.point_meet_eq hL14 (hv 6) (hcru 6 14 (by decide))
      ((hinc 6 6).mpr (by decide)) ((hinc 6 14).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t, -t, 1] :=
    hL2.point_meet_eq hL6 (hv 8) (hcru 2 6 (by decide))
      ((hinc 8 2).mpr (by decide)) ((hinc 8 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![0, 1, -t ^ 2] :=
    hP6.line_join_eq hP13 (hu 3) (hcrv 6 13 (by decide))
      ((hinc 6 3).mpr (by decide)) ((hinc 13 3).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL15 : PropEq (u 15) ![1, 1, 0] :=
    hP7.line_join_eq hP8 (hu 15) (hcrv 7 8 (by decide))
      ((hinc 7 15).mpr (by decide)) ((hinc 8 15).mpr (by decide))
      (c := t) (ht0)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP1 : PropEq (v 1) ![t, -t, 2] :=
    hL11.point_meet_eq hL15 (hv 1) (hcru 11 15 (by decide))
      ((hinc 1 11).mpr (by decide)) ((hinc 1 15).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP2 : PropEq (v 2) ![t, -t, t + 2] :=
    hL14.point_meet_eq hL15 (hv 2) (hcru 14 15 (by decide))
      ((hinc 2 14).mpr (by decide)) ((hinc 2 15).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP12 : PropEq (v 12) ![t ^ 2, t ^ 2, 1] :=
    hL3.point_meet_eq hL10 (hv 12) (hcru 3 10 (by decide))
      ((hinc 12 3).mpr (by decide)) ((hinc 12 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL4 : PropEq (u 4) ![2 * t + 1, -2 * t + 1, -2 * t ^ 2] :=
    hP1.line_join_eq hP12 (hu 4) (hcrv 1 12 (by decide))
      ((hinc 1 4).mpr (by decide)) ((hinc 12 4).mpr (by decide))
      (c := ((-1 : ℝ) * t)) ((mul_ne_zero (by norm_num) (ht0)))
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL8 : PropEq (u 8) ![t ^ 2 + 2 * t + 1, -t ^ 2 - 2 * t + 1, -2 * t ^ 2] :=
    hP2.line_join_eq hP12 (hu 8) (hcrv 2 12 (by decide))
      ((hinc 2 8).mpr (by decide)) ((hinc 12 8).mpr (by decide))
      (c := ((-1 : ℝ) * t)) ((mul_ne_zero (by norm_num) (ht0)))
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL13 : PropEq (u 13) ![t + 2, t - 2, -2 * t] :=
    hP0.line_join_eq hP1 (hu 13) (hcrv 0 1 (by decide))
      ((hinc 0 13).mpr (by decide)) ((hinc 1 13).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP3 : PropEq (v 3) ![0, 2 * t ^ 2, -t ^ 2 - 2 * t + 1] :=
    hL5.point_meet_eq hL8 (hv 3) (hcru 5 8 (by decide))
      ((hinc 3 5).mpr (by decide)) ((hinc 3 8).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have heq1 : -2 * t + 1 = 0 := by
    have h := hP14.dot_eq_zero hL4 ((hinc 14 4).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : 2 * t - 1 = 0 := by
    have hfac : ((-1 : ℝ)) * (2 * t - 1) = 0 := by
      linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (by norm_num)
  have heq2 : 4 * t ^ 3 - 2 * t = 0 := by
    have h := hP3.dot_eq_zero hL13 ((hinc 3 13).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq2 : 2 * t ^ 2 - 1 = 0 := by
    have hfac : ((2 : ℝ) * t) * (2 * t ^ 2 - 1) = 0 := by
      linear_combination heq2
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) (ht0))
  have hC : (1 : ℝ) = 0 := by
    linear_combination (2 * t + 1) * hq1 + (-2) * hq2
  norm_num at hC

/-- Algebraic refutation of `n = 17` catalog configuration `555`
(original id `651`). -/
theorem not_hasRealGeom_alg17_555 :
    ¬ HasRealGeom 17 (unpackInc 17
      58280089346273886385323017550085931610143426718419859787959792079056340296856449441792) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP3, hP0,
      hL0, hL1, hL5⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 3 0 0 1 5 (by decide)
  have hL13 : PropEq (u 13) ![1, -1, 0] :=
    hP0.line_join_eq hP3 (hu 13) (hcrv 0 3 (by decide))
      ((hinc 0 13).mpr (by decide)) ((hinc 3 13).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨t, hP15raw⟩ : ∃ t : ℝ,
      PropEq (v 15) (![1, 0, 0] + t • ![0, 1, 0]) :=
    PropEq.param_on_line (hu 0)
      (hP13.dot_eq_zero (PropEq.refl _) ((hinc 13 0).mpr (by decide)))
      (hP14.dot_eq_zero (PropEq.refl _) ((hinc 14 0).mpr (by decide)))
      (hP13.cross_ne_zero hP14 (hcrv 13 14 (by decide)))
      ((hinc 15 0).mpr (by decide))
      ((PropEq.refl _).cross_ne_zero hP14 (hcrv 15 14 (by decide)))
  have hP15 : PropEq (v 15) ![1, t, 0] :=
    hP15raw.rescale one_ne_zero (by funext i; fin_cases i <;> dsimp <;> ring)
  have ht0 : t ≠ 0 := by
    intro h; subst h
    have hcr := hP15raw.cross_ne_zero hP13 (hcrv 15 13 (by decide))
    exact hcr (by funext i; fin_cases i <;> simp)
  have hL7 : PropEq (u 7) ![t, -1, -t + 1] :=
    hP0.line_join_eq hP15 (hu 7) (hcrv 0 15 (by decide))
      ((hinc 0 7).mpr (by decide)) ((hinc 15 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL9 : PropEq (u 9) ![t, -1, 0] :=
    hP3.line_join_eq hP15 (hu 9) (hcrv 3 15 (by decide))
      ((hinc 3 9).mpr (by decide)) ((hinc 15 9).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP12 : PropEq (v 12) ![t - 1, 0, t] :=
    hL1.point_meet_eq hL7 (hv 12) (hcru 1 7 (by decide))
      ((hinc 12 1).mpr (by decide)) ((hinc 12 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL6 : PropEq (u 6) ![t, 0, -t + 1] :=
    hP12.line_join_eq hP14 (hu 6) (hcrv 12 14 (by decide))
      ((hinc 12 6).mpr (by decide)) ((hinc 14 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP4 : PropEq (v 4) ![t - 1, t - 1, t] :=
    hL6.point_meet_eq hL13 (hv 4) (hcru 6 13 (by decide))
      ((hinc 4 6).mpr (by decide)) ((hinc 4 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP7 : PropEq (v 7) ![t - 1, t ^ 2 - t, t] :=
    hL6.point_meet_eq hL9 (hv 7) (hcru 6 9 (by decide))
      ((hinc 7 6).mpr (by decide)) ((hinc 7 9).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL2 : PropEq (u 2) ![0, t, -t + 1] :=
    hP4.line_join_eq hP13 (hu 2) (hcrv 4 13 (by decide))
      ((hinc 4 2).mpr (by decide)) ((hinc 13 2).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL8 : PropEq (u 8) ![t ^ 2, -t, -t ^ 2 + 2 * t - 1] :=
    hP4.line_join_eq hP15 (hu 8) (hcrv 4 15 (by decide))
      ((hinc 4 8).mpr (by decide)) ((hinc 15 8).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL10 : PropEq (u 10) ![t ^ 2 - 2 * t, 1, -t ^ 2 + 2 * t - 1] :=
    hP0.line_join_eq hP7 (hu 10) (hcrv 0 7 (by decide))
      ((hinc 0 10).mpr (by decide)) ((hinc 7 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP2 : PropEq (v 2) ![t ^ 2 - 2 * t + 1, 0, t ^ 2] :=
    hL1.point_meet_eq hL8 (hv 2) (hcru 1 8 (by decide))
      ((hinc 2 1).mpr (by decide)) ((hinc 2 8).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP9 : PropEq (v 9) ![0, t ^ 2 - 2 * t + 1, -t] :=
    hL5.point_meet_eq hL8 (hv 9) (hcru 5 8 (by decide))
      ((hinc 9 5).mpr (by decide)) ((hinc 9 8).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP10 : PropEq (v 10) ![t - 1, t ^ 2 - t, t ^ 2] :=
    hL2.point_meet_eq hL9 (hv 10) (hcru 2 9 (by decide))
      ((hinc 10 2).mpr (by decide)) ((hinc 10 9).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP16 : PropEq (v 16) ![1, -t ^ 2 + 2 * t, 0] :=
    hL0.point_meet_eq hL10 (hv 16) (hcru 0 10 (by decide))
      ((hinc 16 0).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL11 : PropEq (u 11) ![t ^ 3 - 2 * t ^ 2, t, -t ^ 2 + 2 * t - 1] :=
    hP10.line_join_eq hP16 (hu 11) (hcrv 10 16 (by decide))
      ((hinc 10 11).mpr (by decide)) ((hinc 16 11).mpr (by decide))
      (c := t) (ht0)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![t ^ 3 - 2 * t ^ 2, t, t ^ 2 - 2 * t + 1] :=
    hP9.line_join_eq hP16 (hu 12) (hcrv 9 16 (by decide))
      ((hinc 9 12).mpr (by decide)) ((hinc 16 12).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL14 : PropEq (u 14) ![t ^ 2, -2 * t + 1, -t ^ 2 + 2 * t - 1] :=
    hP0.line_join_eq hP2 (hu 14) (hcrv 0 2 (by decide))
      ((hinc 0 14).mpr (by decide)) ((hinc 2 14).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP1 : PropEq (v 1) ![t ^ 2 - 2 * t + 1, t ^ 2 - 2 * t + 1, t ^ 3 - 2 * t ^ 2 + t] :=
    hL11.point_meet_eq hL13 (hv 1) (hcru 11 13 (by decide))
      ((hinc 1 11).mpr (by decide)) ((hinc 1 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![0, t ^ 2 - 2 * t + 1, t] :=
    hL5.point_meet_eq hL11 (hv 6) (hcru 5 11 (by decide))
      ((hinc 6 5).mpr (by decide)) ((hinc 6 11).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t - 1, -t ^ 4 + 2 * t ^ 3 - t, t ^ 3 - t ^ 2] :=
    hL7.point_meet_eq hL12 (hv 8) (hcru 7 12 (by decide))
      ((hinc 8 7).mpr (by decide)) ((hinc 8 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![2 * t ^ 5 - 5 * t ^ 4 + 3 * t ^ 3, t ^ 2 - t, -t ^ 3 + 3 * t ^ 2 - 3 *
    t + 1] :=
    hP6.line_join_eq hP8 (hu 3) (hcrv 6 8 (by decide))
      ((hinc 6 3).mpr (by decide)) ((hinc 8 3).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP1.ne_zero (hv 1) (by funext i; fin_cases i <;> dsimp <;> ring)
  have heq1 : 2 * t ^ 5 - 5 * t ^ 4 + 3 * t ^ 3 = 0 := by
    have h := hP13.dot_eq_zero hL3 ((hinc 13 3).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : 2 * t - 3 = 0 := by
    have hfac : (t ^ 3 * (t - 1)) * (2 * t - 3) = 0 := by
      linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (pow_ne_zero 3 ht0) (sub_ne_zero.mpr
      ht1))
  have heq2 : -3 * t ^ 3 + 7 * t ^ 2 - 5 * t + 1 = 0 := by
    have h := hP6.dot_eq_zero hL14 ((hinc 6 14).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq2 : 3 * t - 1 = 0 := by
    have hfac : ((-1 : ℝ) * (t - 1) ^ 2) * (3 * t - 1) = 0 := by
      linear_combination heq2
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2
      (sub_ne_zero.mpr ht1)))
  have hC : (7 : ℝ) = 0 := by
    linear_combination (-3) * hq1 + (2) * hq2
  norm_num at hC

/-- Algebraic refutation of `n = 17` catalog configuration `667`
(original id `802`). -/
theorem not_hasRealGeom_alg17_667 :
    ¬ HasRealGeom 17 (unpackInc 17
      4310313626128769569189427818336424227098351820730209925638781610257925174537835110400) := by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP2, hP1,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 2 1 0 1 4 (by decide)
  have hL15 : PropEq (u 15) ![1, -1, 0] :=
    hP1.line_join_eq hP2 (hu 15) (hcrv 1 2 (by decide))
      ((hinc 1 15).mpr (by decide)) ((hinc 2 15).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨t, hP16raw⟩ : ∃ t : ℝ,
      PropEq (v 16) (![1, 0, 0] + t • ![0, 1, 0]) :=
    PropEq.param_on_line (hu 0)
      (hP13.dot_eq_zero (PropEq.refl _) ((hinc 13 0).mpr (by decide)))
      (hP14.dot_eq_zero (PropEq.refl _) ((hinc 14 0).mpr (by decide)))
      (hP13.cross_ne_zero hP14 (hcrv 13 14 (by decide)))
      ((hinc 16 0).mpr (by decide))
      ((PropEq.refl _).cross_ne_zero hP14 (hcrv 16 14 (by decide)))
  have hP16 : PropEq (v 16) ![1, t, 0] :=
    hP16raw.rescale one_ne_zero (by funext i; fin_cases i <;> dsimp <;> ring)
  have ht0 : t ≠ 0 := by
    intro h; subst h
    have hcr := hP16raw.cross_ne_zero hP13 (hcrv 16 13 (by decide))
    exact hcr (by funext i; fin_cases i <;> simp)
  have hL11 : PropEq (u 11) ![t, -1, -t + 1] :=
    hP1.line_join_eq hP16 (hu 11) (hcrv 1 16 (by decide))
      ((hinc 1 11).mpr (by decide)) ((hinc 16 11).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP12 : PropEq (v 12) ![0, t - 1, -1] :=
    hL4.point_meet_eq hL11 (hv 12) (hcru 4 11 (by decide))
      ((hinc 12 4).mpr (by decide)) ((hinc 12 11).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![0, 1, t - 1] :=
    hP12.line_join_eq hP13 (hu 3) (hcrv 12 13 (by decide))
      ((hinc 12 3).mpr (by decide)) ((hinc 13 3).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t - 1, t - 1, -1] :=
    hL3.point_meet_eq hL15 (hv 8) (hcru 3 15 (by decide))
      ((hinc 8 3).mpr (by decide)) ((hinc 8 15).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![t, -1, t ^ 2 - 2 * t + 1] :=
    hP8.line_join_eq hP16 (hu 12) (hcrv 8 16 (by decide))
      ((hinc 8 12).mpr (by decide)) ((hinc 16 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t ^ 2 - 2 * t + 1, 0, -t] :=
    hL1.point_meet_eq hL12 (hv 6) (hcru 1 12 (by decide))
      ((hinc 6 1).mpr (by decide)) ((hinc 6 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL5 : PropEq (u 5) ![t, 0, t ^ 2 - 2 * t + 1] :=
    hP6.line_join_eq hP14 (hu 5) (hcrv 6 14 (by decide))
      ((hinc 6 5).mpr (by decide)) ((hinc 14 5).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL13 : PropEq (u 13) ![t, -t ^ 2 + t - 1, t ^ 2 - 2 * t + 1] :=
    hP1.line_join_eq hP6 (hu 13) (hcrv 1 6 (by decide))
      ((hinc 1 13).mpr (by decide)) ((hinc 6 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP3 : PropEq (v 3) ![0, t ^ 2 - 2 * t + 1, t ^ 2 - t + 1] :=
    hL4.point_meet_eq hL13 (hv 3) (hcru 4 13 (by decide))
      ((hinc 3 4).mpr (by decide)) ((hinc 3 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP5 : PropEq (v 5) ![t ^ 2 - 2 * t + 1, t ^ 2 - 2 * t + 1, -t] :=
    hL5.point_meet_eq hL15 (hv 5) (hcru 5 15 (by decide))
      ((hinc 5 5).mpr (by decide)) ((hinc 5 15).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL10 : PropEq (u 10) ![t ^ 2, -t, t ^ 3 - 3 * t ^ 2 + 3 * t - 1] :=
    hP5.line_join_eq hP16 (hu 10) (hcrv 5 16 (by decide))
      ((hinc 5 10).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL16 : PropEq (u 16) ![t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 - 2 * t + 1, -t ^ 4 + 3 * t ^ 3 - 4 *
    t ^ 2 + 3 * t - 1, t ^ 4 - 4 * t ^ 3 + 6 * t ^ 2 - 4 * t + 1] :=
    hP3.line_join_eq hP5 (hu 16) (hcrv 3 5 (by decide))
      ((hinc 3 16).mpr (by decide)) ((hinc 5 16).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP0 : PropEq (v 0) ![t ^ 5 - 4 * t ^ 4 + 6 * t ^ 3 - 5 * t ^ 2 + 3 * t - 1, -t ^ 3 + 2 * t
    ^ 2 - t, -t ^ 4 + t ^ 3] :=
    hL10.point_meet_eq hL13 (hv 0) (hcru 10 13 (by decide))
      ((hinc 0 10).mpr (by decide)) ((hinc 0 13).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP4 : PropEq (v 4) ![t ^ 6 - 5 * t ^ 5 + 10 * t ^ 4 - 10 * t ^ 3 + 5 * t ^ 2 - t, t ^ 6 - 5
    * t ^ 5 + 11 * t ^ 4 - 14 * t ^ 3 + 11 * t ^ 2 - 5 * t + 1, -t ^ 5 + 4 * t ^ 4 - 6 * t ^ 3 + 5
    * t ^ 2 - 3 * t + 1] :=
    hL12.point_meet_eq hL16 (hv 4) (hcru 12 16 (by decide))
      ((hinc 4 12).mpr (by decide)) ((hinc 4 16).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP9 : PropEq (v 9) ![t ^ 4 - 4 * t ^ 3 + 6 * t ^ 2 - 4 * t + 1, 0, -t ^ 4 + 2 * t ^ 3 - 2 *
    t ^ 2 + 2 * t - 1] :=
    hL1.point_meet_eq hL16 (hv 9) (hcru 1 16 (by decide))
      ((hinc 9 1).mpr (by decide)) ((hinc 9 16).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP10 : PropEq (v 10) ![t ^ 3 - 2 * t ^ 2 + 2 * t - 1, t ^ 3 - t ^ 2, -t ^ 2] :=
    hL3.point_meet_eq hL10 (hv 10) (hcru 3 10 (by decide))
      ((hinc 10 3).mpr (by decide)) ((hinc 10 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL6 : PropEq (u 6) ![t ^ 7 - 3 * t ^ 6 + 4 * t ^ 5 - 4 * t ^ 4 + 3 * t ^ 3 - t ^ 2, -t ^ 7
    + 5 * t ^ 6 - 12 * t ^ 5 + 17 * t ^ 4 - 15 * t ^ 3 + 9 * t ^ 2 - 4 * t + 1, t ^ 7 - 5 * t ^ 6
    + 10 * t ^ 5 - 10 * t ^ 4 + 5 * t ^ 3 - t ^ 2] :=
    hP9.line_join_eq hP10 (hu 6) (hcrv 9 10 (by decide))
      ((hinc 9 6).mpr (by decide)) ((hinc 10 6).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL8 : PropEq (u 8) ![t ^ 6 - 4 * t ^ 5 + 7 * t ^ 4 - 8 * t ^ 3 + 6 * t ^ 2 - 2 * t, -t ^ 6
    + 4 * t ^ 5 - 6 * t ^ 4 + 4 * t ^ 3 - 2 * t + 1, -t ^ 4 + 4 * t ^ 3 - 6 * t ^ 2 + 4 * t - 1]
    :=
    hP1.line_join_eq hP4 (hu 8) (hcrv 1 4 (by decide))
      ((hinc 1 8).mpr (by decide)) ((hinc 4 8).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP0.ne_zero (hv 0) (by funext i; fin_cases i <;> dsimp <;> ring)
  have heq1 : -t ^ 7 + 5 * t ^ 6 - 12 * t ^ 5 + 17 * t ^ 4 - 15 * t ^ 3 + 9 * t ^ 2 - 4 * t + 1 =
    0 := by
    have h := hP14.dot_eq_zero hL6 ((hinc 14 6).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : t ^ 4 - 2 * t ^ 3 + 3 * t ^ 2 - t + 1 = 0 := by
    have hfac : ((-1 : ℝ) * (t - 1) ^ 3) * (t ^ 4 - 2 * t ^ 3 + 3 * t ^ 2 - t + 1) = 0 := by
      linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3
      (sub_ne_zero.mpr ht1)))
  have heq2 : -t ^ 8 + 7 * t ^ 7 - 20 * t ^ 6 + 32 * t ^ 5 - 33 * t ^ 4 + 23 * t ^ 3 - 10 * t ^ 2
    + 2 * t = 0 := by
    have h := hP10.dot_eq_zero hL8 ((hinc 10 8).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq2 : t ^ 3 - 3 * t ^ 2 + 2 * t - 2 = 0 := by
    have hfac : ((-1 : ℝ) * t * (t - 1) ^ 4) * (t ^ 3 - 3 * t ^ 2 + 2 * t - 2) = 0 := by
      linear_combination heq2
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (ht0))
      (pow_ne_zero 4 (sub_ne_zero.mpr ht1)))
  have hC : (16 : ℝ) = 0 := by
    linear_combination (9 * t ^ 2 - 28 * t + 14) * hq1 + (-9 * t ^ 3 + 19 * t ^ 2 - 22 * t - 1) *
      hq2
  norm_num at hC

/-- Algebraic refutation of `n = 17` catalog configuration `850`
(original id `1050`). -/
theorem not_hasRealGeom_alg17_850 :
    ¬ HasRealGeom 17 (unpackInc 17
      27258095473544275284164660484184295725286641324201477039363507147810257323470923358208) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP12, hP3,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 12 3 0 1 4 (by decide)
  have hL5 : PropEq (u 5) ![1, 0, -1] :=
    join_unit_y hu hcrv hinc hP3 hP14 (l := 5) (by decide) (by decide) (by decide)
  obtain ⟨hL9, hP15⟩ :=
    diag_join_and_meet hv hu hcrv hcru hinc hP3 hP12 hL0 (pm := 15) (ld := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t, hP10, ht0⟩ :=
    exists_param_on_line_zx hu hcrv hinc hP12 hP13 (p := 10) (l := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL6 : PropEq (u 6) ![1, 0, -t] :=
    join_param_zx_y hu hcrv hinc hP10 hP14 (l := 6) (by decide) (by decide) (by decide)
  have hL16 : PropEq (u 16) ![1, t - 1, -t] :=
    hP3.line_join_eq hP10 (hu 16) (hcrv 3 10 (by decide))
      ((hinc 3 16).mpr (by decide)) ((hinc 10 16).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP11 : PropEq (v 11) ![0, t, t - 1] :=
    hL16.point_meet_eq hL4 (hv 11) (hcru 16 4 (by decide))
      ((hinc 11 16).mpr (by decide)) ((hinc 11 4).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL2 : PropEq (u 2) ![0, t - 1, -t] :=
    hP11.line_join_eq hP13 (hu 2) (hcrv 11 13 (by decide))
      ((hinc 11 2).mpr (by decide)) ((hinc 13 2).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL7 : PropEq (u 7) ![t - 1, -t + 1, t] :=
    hP11.line_join_eq hP15 (hu 7) (hcrv 11 15 (by decide))
      ((hinc 11 7).mpr (by decide)) ((hinc 15 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP7 : PropEq (v 7) ![t - 1, t, t - 1] :=
    hL2.point_meet_eq hL5 (hv 7) (hcru 2 5 (by decide))
      ((hinc 7 2).mpr (by decide)) ((hinc 7 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t ^ 2 - t, t ^ 2, t - 1] :=
    hL6.point_meet_eq hL7 (hv 8) (hcru 6 7 (by decide))
      ((hinc 8 6).mpr (by decide)) ((hinc 8 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![0, t - 1, -t ^ 2] :=
    hP8.line_join_eq hP13 (hu 3) (hcrv 8 13 (by decide))
      ((hinc 8 3).mpr (by decide)) ((hinc 13 3).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL10 : PropEq (u 10) ![t, t ^ 2 - 2 * t + 1, -t ^ 2] :=
    hP7.line_join_eq hP10 (hu 10) (hcrv 7 10 (by decide))
      ((hinc 7 10).mpr (by decide)) ((hinc 10 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL15 : PropEq (u 15) ![t ^ 3 - 2 * t ^ 2 + t, -t ^ 3 + 3 * t ^ 2 - 3 * t + 1, 0] :=
    hP7.line_join_eq hP8 (hu 15) (hcrv 7 8 (by decide))
      ((hinc 7 15).mpr (by decide)) ((hinc 8 15).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP1 : PropEq (v 1) ![0, 0, t ^ 3 - 3 * t ^ 2 + 3 * t - 1] :=
    hL4.point_meet_eq hL15 (hv 1) (hcru 4 15 (by decide))
      ((hinc 1 4).mpr (by decide)) ((hinc 1 15).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t - 1, t ^ 2, t - 1] :=
    hL3.point_meet_eq hL5 (hv 6) (hcru 3 5 (by decide))
      ((hinc 6 3).mpr (by decide)) ((hinc 6 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP16 : PropEq (v 16) ![t ^ 2 - 2 * t + 1, -t, 0] :=
    hL0.point_meet_eq hL10 (hv 16) (hcru 0 10 (by decide))
      ((hinc 16 0).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![t ^ 2, -t + 1, 0] :=
    hP6.line_join_eq hP12 (hu 12) (hcrv 6 12 (by decide))
      ((hinc 6 12).mpr (by decide)) ((hinc 12 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP1.ne_zero (hv 1) (by funext i; fin_cases i <;> dsimp; ring)
  have heq1 : t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 - t = 0 := by
    have h := hP16.dot_eq_zero hL12 ((hinc 16 12).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : t ^ 2 - t + 1 = 0 := by
    have hfac : (t * (t - 1)) * (t ^ 2 - t + 1) = 0 := by
      linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (ht0) (sub_ne_zero.mpr ht1))
  nlinarith [sq_nonneg (2 * t - 1)]

/-- Algebraic refutation of `n = 17` catalog configuration `1160`
(original id `1666`). -/
theorem not_hasRealGeom_alg17_1160 :
    ¬ HasRealGeom 17 (unpackInc 17
      27258095473544275284164660484184295725286641324201481501498571409103148963814206726144) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP12, hP4,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 12 4 0 1 4 (by decide)
  have hL6 : PropEq (u 6) ![1, 0, -1] :=
    hP4.line_join_eq hP14 (hu 6) (hcrv 4 14 (by decide))
      ((hinc 4 6).mpr (by decide)) ((hinc 14 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![1, -1, 0] :=
    hP4.line_join_eq hP12 (hu 12) (hcrv 4 12 (by decide))
      ((hinc 4 12).mpr (by decide)) ((hinc 12 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP11 : PropEq (v 11) ![1, 0, 1] :=
    hL1.point_meet_eq hL6 (hv 11) (hcru 1 6 (by decide))
      ((hinc 11 1).mpr (by decide)) ((hinc 11 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP16 : PropEq (v 16) ![1, 1, 0] :=
    hL0.point_meet_eq hL12 (hv 16) (hcru 0 12 (by decide))
      ((hinc 16 0).mpr (by decide)) ((hinc 16 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨t, hP10raw⟩ : ∃ t : ℝ,
      PropEq (v 10) (![0, 0, 1] + t • ![0, 1, 0]) :=
    PropEq.param_on_line (hu 4)
      (hP12.dot_eq_zero (PropEq.refl _) ((hinc 12 4).mpr (by decide)))
      (hP14.dot_eq_zero (PropEq.refl _) ((hinc 14 4).mpr (by decide)))
      (hP12.cross_ne_zero hP14 (hcrv 12 14 (by decide)))
      ((hinc 10 4).mpr (by decide))
      ((PropEq.refl _).cross_ne_zero hP14 (hcrv 10 14 (by decide)))
  have hP10 : PropEq (v 10) ![0, t, 1] :=
    hP10raw.rescale one_ne_zero (by funext i; fin_cases i <;> dsimp <;> ring)
  have ht0 : t ≠ 0 := by
    intro h; subst h
    have hcr := hP10raw.cross_ne_zero hP12 (hcrv 10 12 (by decide))
    exact hcr (by funext i; fin_cases i <;> simp)
  have hL2 : PropEq (u 2) ![0, 1, -t] :=
    hP10.line_join_eq hP13 (hu 2) (hcrv 10 13 (by decide))
      ((hinc 10 2).mpr (by decide)) ((hinc 13 2).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL10 : PropEq (u 10) ![1, -1, t] :=
    hP10.line_join_eq hP16 (hu 10) (hcrv 10 16 (by decide))
      ((hinc 10 10).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL16 : PropEq (u 16) ![t, 1, -t] :=
    hP10.line_join_eq hP11 (hu 16) (hcrv 10 11 (by decide))
      ((hinc 10 16).mpr (by decide)) ((hinc 11 16).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP7 : PropEq (v 7) ![1, t + 1, 1] :=
    hL6.point_meet_eq hL10 (hv 7) (hcru 6 10 (by decide))
      ((hinc 7 6).mpr (by decide)) ((hinc 7 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![0, 1, -t - 1] :=
    hP7.line_join_eq hP13 (hu 3) (hcrv 7 13 (by decide))
      ((hinc 7 3).mpr (by decide)) ((hinc 13 3).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t + 1, t + 1, 1] :=
    hL3.point_meet_eq hL12 (hv 6) (hcru 3 12 (by decide))
      ((hinc 6 3).mpr (by decide)) ((hinc 6 12).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP9 : PropEq (v 9) ![1, -t ^ 2 - t, -t] :=
    hL3.point_meet_eq hL16 (hv 9) (hcru 3 16 (by decide))
      ((hinc 9 3).mpr (by decide)) ((hinc 9 16).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL5 : PropEq (u 5) ![1, 0, -t - 1] :=
    hP6.line_join_eq hP14 (hu 5) (hcrv 6 14 (by decide))
      ((hinc 6 5).mpr (by decide)) ((hinc 14 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL8 : PropEq (u 8) ![t ^ 2, t + 1, -t ^ 2 - t - 1] :=
    hP4.line_join_eq hP9 (hu 8) (hcrv 4 9 (by decide))
      ((hinc 4 8).mpr (by decide)) ((hinc 9 8).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t + 1, t, 1] :=
    hL2.point_meet_eq hL5 (hv 8) (hcru 2 5 (by decide))
      ((hinc 8 2).mpr (by decide)) ((hinc 8 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP15 : PropEq (v 15) ![t + 1, -t ^ 2, 0] :=
    hL0.point_meet_eq hL8 (hv 15) (hcru 0 8 (by decide))
      ((hinc 15 0).mpr (by decide)) ((hinc 15 8).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL7 : PropEq (u 7) ![1, -1, -1] :=
    hP8.line_join_eq hP11 (hu 7) (hcrv 8 11 (by decide))
      ((hinc 8 7).mpr (by decide)) ((hinc 11 7).mpr (by decide))
      (c := t) (ht0)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have heq1 : t ^ 2 + t + 1 = 0 := by
    have h := hP15.dot_eq_zero hL7 ((hinc 15 7).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : t ^ 2 + t + 1 = 0 := heq1
  nlinarith [sq_nonneg (2 * t + 1)]

/-- Algebraic refutation of `n = 17` catalog configuration `1161`
(original id `1667`). -/
theorem not_hasRealGeom_alg17_1161 :
    ¬ HasRealGeom 17 (unpackInc 17
      27258095473544275284164660484184295725286641324201481582628209823709830659328333963264) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP12, hP4,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 12 4 0 1 4 (by decide)
  have hL2 : PropEq (u 2) ![0, 1, -1] :=
    hP4.line_join_eq hP13 (hu 2) (hcrv 4 13 (by decide))
      ((hinc 4 2).mpr (by decide)) ((hinc 13 2).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![1, -1, 0] :=
    hP4.line_join_eq hP12 (hu 12) (hcrv 4 12 (by decide))
      ((hinc 4 12).mpr (by decide)) ((hinc 12 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP10 : PropEq (v 10) ![0, 1, 1] :=
    hL2.point_meet_eq hL4 (hv 10) (hcru 2 4 (by decide))
      ((hinc 10 2).mpr (by decide)) ((hinc 10 4).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP16 : PropEq (v 16) ![1, 1, 0] :=
    hL0.point_meet_eq hL12 (hv 16) (hcru 0 12 (by decide))
      ((hinc 16 0).mpr (by decide)) ((hinc 16 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL10 : PropEq (u 10) ![1, -1, 1] :=
    hP10.line_join_eq hP16 (hu 10) (hcrv 10 16 (by decide))
      ((hinc 10 10).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  obtain ⟨t, hP11, ht0⟩ :=
    exists_param_on_line_zx hu hcrv hinc hP12 hP13 (p := 11) (l := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL6 : PropEq (u 6) ![1, 0, -t] :=
    hP11.line_join_eq hP14 (hu 6) (hcrv 11 14 (by decide))
      ((hinc 11 6).mpr (by decide)) ((hinc 14 6).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL16 : PropEq (u 16) ![1, t, -t] :=
    hP10.line_join_eq hP11 (hu 16) (hcrv 10 11 (by decide))
      ((hinc 10 16).mpr (by decide)) ((hinc 11 16).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP7 : PropEq (v 7) ![t, t + 1, 1] :=
    hL6.point_meet_eq hL10 (hv 7) (hcru 6 10 (by decide))
      ((hinc 7 6).mpr (by decide)) ((hinc 7 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![0, 1, -t - 1] :=
    hP7.line_join_eq hP13 (hu 3) (hcrv 7 13 (by decide))
      ((hinc 7 3).mpr (by decide)) ((hinc 13 3).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t + 1, t + 1, 1] :=
    hL3.point_meet_eq hL12 (hv 6) (hcru 3 12 (by decide))
      ((hinc 6 3).mpr (by decide)) ((hinc 6 12).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP9 : PropEq (v 9) ![t ^ 2, -t - 1, -1] :=
    hL3.point_meet_eq hL16 (hv 9) (hcru 3 16 (by decide))
      ((hinc 9 3).mpr (by decide)) ((hinc 9 16).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL5 : PropEq (u 5) ![1, 0, -t - 1] :=
    hP6.line_join_eq hP14 (hu 5) (hcrv 6 14 (by decide))
      ((hinc 6 5).mpr (by decide)) ((hinc 14 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL8 : PropEq (u 8) ![t, t ^ 2 + 1, -t ^ 2 - t - 1] :=
    hP4.line_join_eq hP9 (hu 8) (hcrv 4 9 (by decide))
      ((hinc 4 8).mpr (by decide)) ((hinc 9 8).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t + 1, 1, 1] :=
    hL2.point_meet_eq hL5 (hv 8) (hcru 2 5 (by decide))
      ((hinc 8 2).mpr (by decide)) ((hinc 8 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP15 : PropEq (v 15) ![t ^ 2 + 1, -t, 0] :=
    hL0.point_meet_eq hL8 (hv 15) (hcru 0 8 (by decide))
      ((hinc 15 0).mpr (by decide)) ((hinc 15 8).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL7 : PropEq (u 7) ![1, -1, -t] :=
    hP8.line_join_eq hP11 (hu 7) (hcrv 8 11 (by decide))
      ((hinc 8 7).mpr (by decide)) ((hinc 11 7).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have heq1 : t ^ 2 + t + 1 = 0 := by
    have h := hP15.dot_eq_zero hL7 ((hinc 15 7).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : t ^ 2 + t + 1 = 0 := heq1
  nlinarith [sq_nonneg (2 * t + 1)]

/-- Algebraic refutation of `n = 17` catalog configuration `1210`
(original id `1792`). -/
theorem not_hasRealGeom_alg17_1210 :
    ¬ HasRealGeom 17 (unpackInc 17
      11838161141495483449326107607173099437561072387090261696866957934996332624614759456768) :=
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
  obtain ⟨t, hP2raw⟩ : ∃ t : ℝ,
      PropEq (v 2) (![0, 0, 1] + t • ![1, 0, 0]) :=
    PropEq.param_on_line (hu 1)
      (hP11.dot_eq_zero (PropEq.refl _) ((hinc 11 1).mpr (by decide)))
      (hP13.dot_eq_zero (PropEq.refl _) ((hinc 13 1).mpr (by decide)))
      (hP11.cross_ne_zero hP13 (hcrv 11 13 (by decide)))
      ((hinc 2 1).mpr (by decide))
      ((PropEq.refl _).cross_ne_zero hP13 (hcrv 2 13 (by decide)))
  have hP2 : PropEq (v 2) ![t, 0, 1] :=
    hP2raw.rescale one_ne_zero (by funext i; fin_cases i <;> dsimp <;> ring)
  have ht0 : t ≠ 0 := by
    intro h; subst h
    have hcr := hP2raw.cross_ne_zero hP11 (hcrv 2 11 (by decide))
    exact hcr (by funext i; fin_cases i <;> simp)
  have hL5 : PropEq (u 5) ![1, 0, -t] :=
    hP2.line_join_eq hP14 (hu 5) (hcrv 2 14 (by decide))
      ((hinc 2 5).mpr (by decide)) ((hinc 14 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL14 : PropEq (u 14) ![1, t - 1, -t] :=
    hP0.line_join_eq hP2 (hu 14) (hcrv 0 2 (by decide))
      ((hinc 0 14).mpr (by decide)) ((hinc 2 14).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP4 : PropEq (v 4) ![0, t, t - 1] :=
    hL4.point_meet_eq hL14 (hv 4) (hcru 4 14 (by decide))
      ((hinc 4 4).mpr (by decide)) ((hinc 4 14).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL2 : PropEq (u 2) ![0, t - 1, -t] :=
    hP4.line_join_eq hP13 (hu 2) (hcrv 4 13 (by decide))
      ((hinc 4 2).mpr (by decide)) ((hinc 13 2).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP5 : PropEq (v 5) ![t ^ 2 - t, t, t - 1] :=
    hL2.point_meet_eq hL5 (hv 5) (hcru 2 5 (by decide))
      ((hinc 5 2).mpr (by decide)) ((hinc 5 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL8 : PropEq (u 8) ![1, -t + 1, 0] :=
    hP5.line_join_eq hP11 (hu 8) (hcrv 5 11 (by decide))
      ((hinc 5 8).mpr (by decide)) ((hinc 11 8).mpr (by decide))
      (c := t) (ht0)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL13 : PropEq (u 13) ![1, -t ^ 2 + 2 * t - 1, t ^ 2 - 2 * t] :=
    hP0.line_join_eq hP5 (hu 13) (hcrv 0 5 (by decide))
      ((hinc 0 13).mpr (by decide)) ((hinc 5 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP1 : PropEq (v 1) ![0, t ^ 2 - 2 * t, t ^ 2 - 2 * t + 1] :=
    hL4.point_meet_eq hL13 (hv 1) (hcru 4 13 (by decide))
      ((hinc 1 4).mpr (by decide)) ((hinc 1 13).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP3 : PropEq (v 3) ![t ^ 2 - 2 * t, 0, -1] :=
    hL1.point_meet_eq hL13 (hv 3) (hcru 1 13 (by decide))
      ((hinc 3 1).mpr (by decide)) ((hinc 3 13).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP15 : PropEq (v 15) ![t - 1, 1, 0] :=
    hL0.point_meet_eq hL8 (hv 15) (hcru 0 8 (by decide))
      ((hinc 15 0).mpr (by decide)) ((hinc 15 8).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL6 : PropEq (u 6) ![1, 0, t ^ 2 - 2 * t] :=
    hP3.line_join_eq hP14 (hu 6) (hcrv 3 14 (by decide))
      ((hinc 3 6).mpr (by decide)) ((hinc 14 6).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL15 : PropEq (u 15) ![t - 2, t ^ 2 - 2 * t + 1, -t ^ 2 + 2 * t] :=
    hP1.line_join_eq hP2 (hu 15) (hcrv 1 2 (by decide))
      ((hinc 1 15).mpr (by decide)) ((hinc 2 15).mpr (by decide))
      (c := t) (ht0)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL16 : PropEq (u 16) ![1, -t ^ 2 + 3 * t - 2, t ^ 2 - 2 * t] :=
    hP3.line_join_eq hP4 (hu 16) (hcrv 3 4 (by decide))
      ((hinc 3 16).mpr (by decide)) ((hinc 4 16).mpr (by decide))
      (c := t) (ht0)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t ^ 3 - 3 * t ^ 2 + 2 * t, -t ^ 2 + t, -t + 1] :=
    hL6.point_meet_eq hL14 (hv 6) (hcru 6 14 (by decide))
      ((hinc 6 6).mpr (by decide)) ((hinc 6 14).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t ^ 2 - 2 * t, t ^ 2 - 2 * t, t ^ 2 - t - 1] :=
    hL10.point_meet_eq hL15 (hv 8) (hcru 10 15 (by decide))
      ((hinc 8 10).mpr (by decide)) ((hinc 8 15).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP10 : PropEq (v 10) ![t ^ 3 - 3 * t ^ 2 + 2 * t, t ^ 2 - 2 * t, t ^ 2 - 4 * t + 3] :=
    hL8.point_meet_eq hL16 (hv 10) (hcru 8 16 (by decide))
      ((hinc 10 8).mpr (by decide)) ((hinc 10 16).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![3 * t ^ 2 - 10 * t + 8, -t ^ 4 + 5 * t ^ 3 - 10 * t ^ 2 + 10 * t - 4,
    t ^ 4 - 6 * t ^ 3 + 12 * t ^ 2 - 8 * t] :=
    hP8.line_join_eq hP10 (hu 3) (hcrv 8 10 (by decide))
      ((hinc 8 3).mpr (by decide)) ((hinc 10 3).mpr (by decide))
      (c := ((-1 : ℝ) * t)) ((mul_ne_zero (by norm_num) (ht0)))
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL9 : PropEq (u 9) ![t ^ 3 - 3 * t ^ 2 + 3 * t - 1, t ^ 4 - 4 * t ^ 3 + 5 * t ^ 2 - 2 * t,
    -t ^ 4 + 4 * t ^ 3 - 5 * t ^ 2 + 2 * t] :=
    hP6.line_join_eq hP8 (hu 9) (hcrv 6 8 (by decide))
      ((hinc 6 9).mpr (by decide)) ((hinc 8 9).mpr (by decide))
      (c := ((-1 : ℝ) * t)) ((mul_ne_zero (by norm_num) (ht0)))
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP6.ne_zero (hv 6) (by funext i; fin_cases i <;> dsimp <;> ring)
  have heq1 : 3 * t ^ 2 - 10 * t + 8 = 0 := by
    have h := hP13.dot_eq_zero hL3 ((hinc 13 3).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : 3 * t ^ 2 - 10 * t + 8 = 0 := heq1
  have heq2 : 2 * t ^ 4 - 8 * t ^ 3 + 11 * t ^ 2 - 6 * t + 1 = 0 := by
    have h := hP15.dot_eq_zero hL9 ((hinc 15 9).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq2 : 2 * t ^ 2 - 4 * t + 1 = 0 := by
    have hfac : ((t - 1) ^ 2) * (2 * t ^ 2 - 4 * t + 1) = 0 := by
      linear_combination heq2
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr ht1))
  have hC : (7 : ℝ) = 0 := by
    linear_combination (-16 * t + 6) * hq1 + (24 * t - 41) * hq2
  norm_num at hC

/-- Algebraic refutation of `n = 17` catalog configuration `1211`
(original id `1797`). -/
theorem not_hasRealGeom_alg17_1211 :
    ¬ HasRealGeom 17 (unpackInc 17
      27258095473544275284164660484184295725286641324201476958233868733203575627956796121088) :=
      by
  intro hr
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, hP13, hP14, hP12, hP3,
      hL0, hL1, hL4⟩ :=
    exists_stdFrame_of_triangle_sides hr 13 14 12 3 0 1 4 (by decide)
  have hL5 : PropEq (u 5) ![1, 0, -1] :=
    join_unit_y hu hcrv hinc hP3 hP14 (l := 5) (by decide) (by decide) (by decide)
  obtain ⟨hL9, hP15⟩ :=
    diag_join_and_meet hv hu hcrv hcru hinc hP3 hP12 hL0 (pm := 15) (ld := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t, hP10, ht0⟩ :=
    exists_param_on_line_zx hu hcrv hinc hP12 hP13 (p := 10) (l := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL6 : PropEq (u 6) ![1, 0, -t] :=
    join_param_zx_y hu hcrv hinc hP10 hP14 (l := 6) (by decide) (by decide) (by decide)
  have hL16 : PropEq (u 16) ![1, t - 1, -t] :=
    hP3.line_join_eq hP10 (hu 16) (hcrv 3 10 (by decide))
      ((hinc 3 16).mpr (by decide)) ((hinc 10 16).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP11 : PropEq (v 11) ![0, t, t - 1] :=
    hL16.point_meet_eq hL4 (hv 11) (hcru 16 4 (by decide))
      ((hinc 11 16).mpr (by decide)) ((hinc 11 4).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL2 : PropEq (u 2) ![0, t - 1, -t] :=
    hP11.line_join_eq hP13 (hu 2) (hcrv 11 13 (by decide))
      ((hinc 11 2).mpr (by decide)) ((hinc 13 2).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL7 : PropEq (u 7) ![t - 1, -t + 1, t] :=
    hP11.line_join_eq hP15 (hu 7) (hcrv 11 15 (by decide))
      ((hinc 11 7).mpr (by decide)) ((hinc 15 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP7 : PropEq (v 7) ![t - 1, t, t - 1] :=
    hL2.point_meet_eq hL5 (hv 7) (hcru 2 5 (by decide))
      ((hinc 7 2).mpr (by decide)) ((hinc 7 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP8 : PropEq (v 8) ![t ^ 2 - t, t ^ 2, t - 1] :=
    hL6.point_meet_eq hL7 (hv 8) (hcru 6 7 (by decide))
      ((hinc 8 6).mpr (by decide)) ((hinc 8 7).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL3 : PropEq (u 3) ![0, t - 1, -t ^ 2] :=
    hP8.line_join_eq hP13 (hu 3) (hcrv 8 13 (by decide))
      ((hinc 8 3).mpr (by decide)) ((hinc 13 3).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL10 : PropEq (u 10) ![t, t ^ 2 - 2 * t + 1, -t ^ 2] :=
    hP7.line_join_eq hP10 (hu 10) (hcrv 7 10 (by decide))
      ((hinc 7 10).mpr (by decide)) ((hinc 10 10).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL15 : PropEq (u 15) ![t ^ 3 - 2 * t ^ 2 + t, -t ^ 3 + 3 * t ^ 2 - 3 * t + 1, 0] :=
    hP7.line_join_eq hP8 (hu 15) (hcrv 7 8 (by decide))
      ((hinc 7 15).mpr (by decide)) ((hinc 8 15).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP1 : PropEq (v 1) ![0, 0, t ^ 3 - 3 * t ^ 2 + 3 * t - 1] :=
    hL4.point_meet_eq hL15 (hv 1) (hcru 4 15 (by decide))
      ((hinc 1 4).mpr (by decide)) ((hinc 1 15).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP6 : PropEq (v 6) ![t - 1, t ^ 2, t - 1] :=
    hL3.point_meet_eq hL5 (hv 6) (hcru 3 5 (by decide))
      ((hinc 6 3).mpr (by decide)) ((hinc 6 5).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hP16 : PropEq (v 16) ![t ^ 2 - 2 * t + 1, -t, 0] :=
    hL0.point_meet_eq hL10 (hv 16) (hcru 0 10 (by decide))
      ((hinc 16 0).mpr (by decide)) ((hinc 16 10).mpr (by decide))
      (c := (-1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hL12 : PropEq (u 12) ![t ^ 2, -t + 1, 0] :=
    hP6.line_join_eq hP12 (hu 12) (hcrv 6 12 (by decide))
      ((hinc 6 12).mpr (by decide)) ((hinc 12 12).mpr (by decide))
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have ht1 : t ≠ 1 := fun h ↦ by
    subst h; exact hP1.ne_zero (hv 1) (by funext i; fin_cases i <;> dsimp; ring)
  have heq1 : t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 - t = 0 := by
    have h := hP16.dot_eq_zero hL12 ((hinc 16 12).mpr (by decide))
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hq1 : t ^ 2 - t + 1 = 0 := by
    have hfac : (t * (t - 1)) * (t ^ 2 - t + 1) = 0 := by
      linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (ht0) (sub_ne_zero.mpr ht1))
  nlinarith [sq_nonneg (2 * t - 1)]

end PaperLib.PointConfiguration
