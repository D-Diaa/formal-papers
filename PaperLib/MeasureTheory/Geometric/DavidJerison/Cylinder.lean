/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.DavidJerison.Defs

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Rotated Corkscrew Cylinders, Good Base Sets, and Fiber Cardinality Bounds

This module develops the geometric localization and Vitali covering steps for the
David--Jerison theorem (1990) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. Rotated corkscrew cylinder alignment (`PaperLib.MeasureTheory.exists_corkscrewCylinder`):
   rotating the two-sided corkscrew balls at `(x₀, R / 2)` so their axis aligns with `e_{n+1}`
   produces an aligned cylinder `C₀ = closedBall u₀ (ρ / 2) × I₀ ⊆ ball x₀' (R / 2)` with
   bottom cap in `(closure Ω')ᶜ` and top cap in `Ω'`.
2. Projected Hausdorff measure `PaperLib.MeasureTheory.projADRMeasure`, maximal-function bad and
   good base sets (`PaperLib.MeasureTheory.badBaseSet`, `PaperLib.MeasureTheory.goodBaseSet`), and
   the Vitali lower bound on `goodBaseSet`
   (`PaperLib.MeasureTheory.badBaseSet_radius_lt`,
   `PaperLib.MeasureTheory.isOpen_badBaseSet`,
   `PaperLib.MeasureTheory.volume_goodBaseSet_ge`).
3. Uniform fiber cardinality bound on `goodBaseSet`
   (`PaperLib.MeasureTheory.fiberSlice`,
   `PaperLib.MeasureTheory.fiberSlice_subset_Ioo`,
   `PaperLib.MeasureTheory.fiberSlice_nonempty`,
   `PaperLib.MeasureTheory.fiberSlice_finite_and_ncard_le`).

## Main definitions

- `PaperLib.MeasureTheory.projADRMeasure`
- `PaperLib.MeasureTheory.badBaseSet`, `PaperLib.MeasureTheory.goodBaseSet`
- `PaperLib.MeasureTheory.fiberSlice`

## Main results

- `PaperLib.MeasureTheory.exists_corkscrewCylinder`
- `PaperLib.MeasureTheory.badBaseSet_radius_lt`,
  `PaperLib.MeasureTheory.isOpen_badBaseSet`,
  `PaperLib.MeasureTheory.measurableSet_goodBaseSet`,
  `PaperLib.MeasureTheory.volume_goodBaseSet_ge`
- `PaperLib.MeasureTheory.fiberSlice_subset_Ioo`,
  `PaperLib.MeasureTheory.fiberSlice_nonempty`,
  `PaperLib.MeasureTheory.fiberSlice_finite_and_ncard_le`

## References

- G. David and D. Jerison, "Lipschitz approximation to hypersurfaces, harmonic measure, and
  singular integrals", *Indiana Univ. Math. J.* **39** (1990), no. 3, 831–845.
- G. David and S. Semmes, *Analysis of and on Uniformly Rectifiable Sets*, Mathematical Surveys
  and Monographs **38**, American Mathematical Society (1993), `doi:10.1090/surv/038`.
-/

public section

open Filter MeasureTheory Module Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Rotated Corkscrew Cylinder Alignment -/

section Cylinder

private theorem corkscrew_balls_separation {n : ℕ} {ρ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {yPlus yMinus : EuclideanSpace ℝ (Fin (n + 1))}
    (hyPlus : Metric.ball yPlus ρ ⊆ Ω) (hyMinus : Metric.ball yMinus ρ ⊆ (closure Ω)ᶜ) :
    2 * ρ ≤ ‖yPlus - yMinus‖ := by
  by_contra hlt
  rw [not_le] at hlt
  let m : EuclideanSpace ℝ (Fin (n + 1)) := (1 / 2 : ℝ) • (yPlus + yMinus)
  have hm1 : ‖m - yPlus‖ < ρ := by
    have hm_eq : m - yPlus = (-(1 / 2 : ℝ)) • (yPlus - yMinus) := by
      ext i; simp [m]; ring
    rw [hm_eq, norm_smul, Real.norm_of_nonpos (by norm_num)]
    linarith
  have hm2 : ‖m - yMinus‖ < ρ := by
    have hm_eq : m - yMinus = (1 / 2 : ℝ) • (yPlus - yMinus) := by
      ext i; simp [m]; ring
    rw [hm_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hΩ : m ∈ Ω := hyPlus (by rwa [Metric.mem_ball, dist_eq_norm])
  have hcompl : m ∈ (closure Ω)ᶜ := hyMinus (by rwa [Metric.mem_ball, dist_eq_norm])
  exact hcompl (subset_closure hΩ)

private theorem mem_ball_euclidPair_of_dist {n : ℕ} {ρ t₀ : ℝ} (hρ : 0 < ρ)
    {u₀ w : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hw : w ∈ Metric.closedBall u₀ (ρ / 2)) (ht : |t - t₀| ≤ ρ / 2) :
    euclidPair n w t ∈ Metric.ball (euclidPair n u₀ t₀) ρ := by
  rw [Metric.mem_ball, dist_eq_norm, ← euclidPair_sub]
  have hw_dist : ‖w - u₀‖ ≤ ρ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hsq : ‖euclidPair n (w - u₀) (t - t₀)‖ ^ 2 < ρ ^ 2 := by
    rw [norm_sq_euclidPair]
    have h1 : ‖w - u₀‖ ^ 2 ≤ (ρ / 2) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (w - u₀)]) hw_dist
    have h2 : (t - t₀) ^ 2 ≤ (ρ / 2) ^ 2 := by
      rw [← sq_abs (t - t₀)]
      exact sq_le_sq' (by linarith [abs_nonneg (t - t₀)]) ht
    nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) hρ.le).mp hsq

private theorem corkscrewCylinder_mem_ball {n : ℕ} {ρ R tMinus tPlus : ℝ} (hρ : 0 < ρ)
    (ht_lt : tMinus < tPlus) {u₀ : EuclideanSpace ℝ (Fin n)}
    {x₀' : EuclideanSpace ℝ (Fin (n + 1))}
    (hzMinus : ‖euclidPair n u₀ tMinus - x₀'‖ ≤ R / 2 - ρ)
    (hzPlus : ‖euclidPair n u₀ tPlus - x₀'‖ ≤ R / 2 - ρ)
    {w : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hw : w ∈ Metric.closedBall u₀ (ρ / 2)) (ht : t ∈ Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)) :
    euclidPair n w t ∈ Metric.ball x₀' (R / 2) := by
  set tTilde := max tMinus (min t tPlus)
  have htTilde_ge : tMinus ≤ tTilde := le_max_left _ _
  have htTilde_le : tTilde ≤ tPlus := max_le ht_lt.le (min_le_right _ _)
  let lam : ℝ := (tTilde - tMinus) / (tPlus - tMinus)
  have hlam_nonneg : 0 ≤ lam := div_nonneg (sub_nonneg.mpr htTilde_ge) (sub_nonneg.mpr ht_lt.le)
  have hlam_le_one : lam ≤ 1 :=
    div_le_one_of_le₀ (sub_le_sub_right htTilde_le tMinus) (sub_nonneg.mpr ht_lt.le)
  have hz_conv : euclidPair n u₀ tTilde =
      (1 - lam) • euclidPair n u₀ tMinus + lam • euclidPair n u₀ tPlus := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [euclidPair_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [lam]
      have hne : tPlus - tMinus ≠ 0 := (sub_pos.mpr ht_lt).ne'
      field_simp [hne]
      ring
    · simp only [euclidPair_castSucc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have hz_dist : ‖euclidPair n u₀ tTilde - x₀'‖ ≤ R / 2 - ρ := by
    have hz_sub_conv : euclidPair n u₀ tTilde - x₀' =
        (1 - lam) • (euclidPair n u₀ tMinus - x₀') + lam • (euclidPair n u₀ tPlus - x₀') := by
      rw [hz_conv]; ext i; simp; ring
    rw [hz_sub_conv]
    calc
      ‖(1 - lam) • (euclidPair n u₀ tMinus - x₀') + lam • (euclidPair n u₀ tPlus - x₀')‖
          ≤ ‖(1 - lam) • (euclidPair n u₀ tMinus - x₀')‖ +
              ‖lam • (euclidPair n u₀ tPlus - x₀')‖ := norm_add_le _ _
      _ = (1 - lam) * ‖euclidPair n u₀ tMinus - x₀'‖ +
            lam * ‖euclidPair n u₀ tPlus - x₀'‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam_le_one),
            Real.norm_of_nonneg hlam_nonneg]
      _ ≤ (1 - lam) * (R / 2 - ρ) + lam * (R / 2 - ρ) := by gcongr
      _ = R / 2 - ρ := by ring
  have ht_diff_tilde : |t - tTilde| ≤ ρ / 2 := by
    have h1 : t - ρ / 2 ≤ tTilde := by
      dsimp [tTilde]
      rcases le_total t tPlus with htp | hpt
      · rw [min_eq_left htp]; exact le_max_of_le_right (by linarith)
      · rw [min_eq_right hpt]; exact le_max_of_le_right (by linarith [ht.2])
    have h2 : tTilde ≤ t + ρ / 2 := by
      dsimp [tTilde]
      exact max_le (by linarith [ht.1]) ((min_le_left _ _).trans (by linarith))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpt_dist : ‖euclidPair n w t - euclidPair n u₀ tTilde‖ < ρ := by
    have hm := mem_ball_euclidPair_of_dist hρ hw ht_diff_tilde
    rwa [Metric.mem_ball, dist_eq_norm] at hm
  rw [Metric.mem_ball, dist_eq_norm]
  calc
    ‖euclidPair n w t - x₀'‖
        = ‖(euclidPair n w t - euclidPair n u₀ tTilde) + (euclidPair n u₀ tTilde - x₀')‖ := by
          rw [sub_add_sub_cancel]
    _ ≤ ‖euclidPair n w t - euclidPair n u₀ tTilde‖ + ‖euclidPair n u₀ tTilde - x₀'‖ :=
        norm_add_le _ _
    _ < ρ + (R / 2 - ρ) := add_lt_add_of_lt_of_le hpt_dist hz_dist
    _ = R / 2 := by ring

private theorem exists_linearIsometryEquiv_map_eLast {n : ℕ}
    (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : ‖v‖ = 1) :
    ∃ T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      T v = eLast n := by
  let s : Set (Fin (n + 1)) := {Fin.last n}
  let vFull : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun _ ↦ v
  have hv_ortho : Orthonormal ℝ (s.domRestrict vFull) := by
    rw [orthonormal_iff_ite]
    have hs_eq : ∀ a b : s, a = b := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      simp only [s, Set.mem_singleton_iff] at ha hb
      exact Subtype.ext (ha.trans hb.symm)
    intro a b
    simp only [hs_eq a b, ↓reduceIte, Set.domRestrict_apply, vFull]
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) =
      Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hfinrank
  have hb_last : b (Fin.last n) = v := hb (Fin.last n) (Set.mem_singleton _)
  refine ⟨b.repr, ?_⟩
  change b.repr v = eLast n
  rw [← hb_last, OrthonormalBasis.repr_self]
  rfl

/-- Rotated corkscrew cylinder alignment: given interior and exterior corkscrew balls of radius
`ρ = c * R / 2` inside `ball x₀ (R / 2)`, there exist a linear isometry equivalence
`T : ℝⁿ⁺¹ ≃ₗᵢ[ℝ] ℝⁿ⁺¹`, a base center `u₀ : ℝⁿ`, and heights `tMinus < tPlus` such that the
rotated domain `Ω' = T '' Ω` satisfies `c * R ≤ tPlus - tMinus < R`, the bottom cap lies in
`(closure Ω')ᶜ`, the top cap lies in `Ω'`, and the full cylinder lies in `ball (T x₀) (R / 2)`. -/
theorem exists_corkscrewCylinder {n : ℕ} {c R : ℝ} (hc0 : 0 < c)
    (hR : 0 < R) {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀ yPlus yMinus : EuclideanSpace ℝ (Fin (n + 1))}
    (hyPlus : Metric.ball yPlus (c * R / 2) ⊆ Ω ∩ Metric.ball x₀ (R / 2))
    (hyMinus : Metric.ball yMinus (c * R / 2) ⊆ (closure Ω)ᶜ ∩ Metric.ball x₀ (R / 2)) :
    ∃ (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (u₀ : EuclideanSpace ℝ (Fin n)) (tMinus tPlus : ℝ),
      let ρ := c * R / 2
      let a₀ := tMinus - ρ / 2
      let b₀ := tPlus + ρ / 2
      let Ω' := T '' Ω
      tMinus < tPlus ∧ c * R ≤ tPlus - tMinus ∧ tPlus - tMinus < R ∧
        (∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
          w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc a₀ tMinus →
            euclidPair n w t ∈ (closure Ω')ᶜ) ∧
        (∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
          w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc tPlus b₀ →
            euclidPair n w t ∈ Ω') ∧
        (∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
          w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc a₀ b₀ →
            euclidPair n w t ∈ Metric.ball (T x₀) (R / 2)) := by
  set ρ : ℝ := c * R / 2
  have hρ : 0 < ρ := by positivity
  have hdiff_ge : 2 * ρ ≤ ‖yPlus - yMinus‖ :=
    corkscrew_balls_separation (hyPlus.trans Set.inter_subset_left)
      (hyMinus.trans Set.inter_subset_left)
  have hdiff_pos : 0 < ‖yPlus - yMinus‖ := by linarith only [hρ, hdiff_ge]
  have hyPlus_dist : ‖yPlus - x₀‖ + ρ ≤ R / 2 :=
    norm_sub_add_le_of_ball_subset (by omega) (by positivity) hρ
      (hyPlus.trans Set.inter_subset_right)
  have hyMinus_dist : ‖yMinus - x₀‖ + ρ ≤ R / 2 :=
    norm_sub_add_le_of_ball_subset (by omega) (by positivity) hρ
      (hyMinus.trans Set.inter_subset_right)
  have hyPlus_ball : yPlus ∈ Metric.ball x₀ (R / 2) := (hyPlus (Metric.mem_ball_self hρ)).2
  have hyMinus_ball : yMinus ∈ Metric.ball x₀ (R / 2) := (hyMinus (Metric.mem_ball_self hρ)).2
  have hdiff_lt : ‖yPlus - yMinus‖ < R := by
    have h1 : ‖yPlus - x₀‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hyPlus_ball
    have h2 : ‖x₀ - yMinus‖ < R / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hyMinus_ball
    calc
      ‖yPlus - yMinus‖ = ‖(yPlus - x₀) + (x₀ - yMinus)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖yPlus - x₀‖ + ‖x₀ - yMinus‖ := norm_add_le _ _
      _ < R / 2 + R / 2 := add_lt_add h1 h2
      _ = R := by ring
  let v : EuclideanSpace ℝ (Fin (n + 1)) := (‖yPlus - yMinus‖⁻¹) • (yPlus - yMinus)
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hdiff_pos.ne']
  obtain ⟨T, hTv⟩ := exists_linearIsometryEquiv_map_eLast v hv_norm
  let zPlus := T yPlus
  let zMinus := T yMinus
  let u₀ := euclidProj n zMinus
  let tMinus := zMinus (Fin.last n)
  let tPlus := zPlus (Fin.last n)
  have hz_sub : zPlus - zMinus = ‖yPlus - yMinus‖ • eLast n := by
    have hdiff_v : yPlus - yMinus = ‖yPlus - yMinus‖ • v := by
      dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hdiff_pos.ne', one_smul]
    dsimp [zPlus, zMinus]
    conv_lhs => rw [← map_sub, hdiff_v, map_smul, hTv]
  have hu₀_plus : euclidProj n zPlus = u₀ := by
    have h := congrArg (euclidProj n) hz_sub
    rw [map_sub, map_smul] at h
    have he0 : euclidProj n (eLast n) = 0 := by
      rw [← euclidPair_zero_one, euclidProj_euclidPair]
    rw [he0, smul_zero, sub_eq_zero] at h
    exact h
  have hzPlus_eq : zPlus = euclidPair n u₀ tPlus := by
    conv_lhs => rw [← euclidPair_eta n zPlus, hu₀_plus]
  have hzMinus_eq : zMinus = euclidPair n u₀ tMinus := by
    conv_lhs => rw [← euclidPair_eta n zMinus]
  have ht_diff : tPlus - tMinus = ‖yPlus - yMinus‖ := by
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin (n + 1)) ↦ p (Fin.last n)) hz_sub
    rw [← euclidPair_zero_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      euclidPair_last, mul_one] at h
    exact h
  have hΩ'_ball : Metric.ball zPlus ρ ⊆ T '' Ω := by
    intro p hp
    refine ⟨T.symm p, (hyPlus ?_).1, by simp⟩
    rw [Metric.mem_ball, dist_eq_norm] at hp ⊢
    have hnorm : ‖T.symm p - yPlus‖ = ‖p - zPlus‖ := by
      rw [← T.norm_map, map_sub]; simp [zPlus]
    rwa [hnorm]
  have hcompl'_ball : Metric.ball zMinus ρ ⊆ (closure (T '' Ω))ᶜ := by
    intro p hp
    have hmem_compl : T.symm p ∈ (closure Ω)ᶜ := by
      refine (hyMinus ?_).1
      rw [Metric.mem_ball, dist_eq_norm] at hp ⊢
      have hnorm : ‖T.symm p - yMinus‖ = ‖p - zMinus‖ := by
        rw [← T.norm_map, map_sub]; simp [zMinus]
      rwa [hnorm]
    have hcl_eq : closure (T '' Ω) = T '' closure Ω := T.toHomeomorph.image_closure Ω |>.symm
    rw [hcl_eq]
    rintro ⟨q, hq, hqp⟩
    apply hmem_compl
    have : T.symm p = q := by rw [← hqp]; simp
    rwa [this]
  have hcR : c * R ≤ tPlus - tMinus := by
    have h2ρ : c * R = 2 * ρ := by dsimp [ρ]; ring
    linarith only [ht_diff, hdiff_ge, h2ρ]
  have hltR : tPlus - tMinus < R := by linarith only [ht_diff, hdiff_lt]
  have ht_lt : tMinus < tPlus := by linarith only [hcR, mul_pos hc0 hR]
  have hzMinus_norm : ‖euclidPair n u₀ tMinus - T x₀‖ ≤ R / 2 - ρ := by
    rw [← hzMinus_eq]; dsimp [zMinus]; rw [← map_sub, T.norm_map]; linarith only [hyMinus_dist]
  have hzPlus_norm : ‖euclidPair n u₀ tPlus - T x₀‖ ≤ R / 2 - ρ := by
    rw [← hzPlus_eq]; dsimp [zPlus]; rw [← map_sub, T.norm_map]; linarith only [hyPlus_dist]
  refine ⟨T, u₀, tMinus, tPlus, ht_lt, hcR, hltR, ?_, ?_, ?_⟩
  · intro w t hw ht
    refine hcompl'_ball ?_
    rw [hzMinus_eq]
    exact mem_ball_euclidPair_of_dist hρ hw
      (abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2, hρ]⟩)
  · intro w t hw ht
    refine hΩ'_ball ?_
    rw [hzPlus_eq]
    exact mem_ball_euclidPair_of_dist hρ hw
      (abs_le.mpr ⟨by linarith only [ht.1, hρ], by linarith only [ht.2]⟩)
  · intro w t hw ht
    exact corkscrewCylinder_mem_ball hρ ht_lt hzMinus_norm hzPlus_norm hw ht

end Cylinder

/-! ### Maximal-Function Good Base Set and Uniform Fiber Cardinality Bound -/

section GoodBaseAndFibers

/-- Pushforward measure `ν` on `ℝⁿ` of `μH[n] llcorner (E' ∩ ball x₀' R)` under the orthogonal
projection `euclidProj n`. -/
noncomputable def projADRMeasure (n : ℕ) (E' : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x₀' : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ((μH[(n : ℝ)]).restrict (E' ∩ Metric.ball x₀' R)).map (euclidProj n)

/-- Evaluation of `projADRMeasure` on a measurable set `A ⊆ ℝⁿ`. -/
theorem projADRMeasure_apply {n : ℕ} (E' : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x₀' : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) :
    projADRMeasure n E' x₀' R A =
      μH[(n : ℝ)] (E' ∩ Metric.ball x₀' R ∩ (euclidProj n) ⁻¹' A) := by
  rw [projADRMeasure, Measure.map_apply (euclidProj n).continuous.measurable hA,
    Measure.restrict_apply ((euclidProj n).continuous.measurable hA)]
  rw [Set.inter_comm]

/-- Total mass of `projADRMeasure` is bounded by `C * R ^ n` when `E'` is `(n, C)`-ADR at
`x₀' ∈ E'` and `0 < R ≤ diam E'`. -/
theorem projADRMeasure_univ_le {n : ℕ} {C : ℝ} {E' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE' : IsGlobalAhlforsRegularWith n C E') {x₀' : EuclideanSpace ℝ (Fin (n + 1))}
    (hx₀' : x₀' ∈ E') {R : ℝ} (hR : 0 < R) (hRd : ENNReal.ofReal R ≤ Metric.ediam E') :
    projADRMeasure n E' x₀' R Set.univ ≤ ENNReal.ofReal (C * R ^ n) := by
  rw [projADRMeasure_apply E' x₀' R MeasurableSet.univ, Set.preimage_univ, Set.inter_univ]
  exact hE'.hausdorffMeasure_le hx₀' hR hRd

/-- Bad base set `B_bad ⊆ ball u₀ (ρ / 10)` where the `n`-dimensional closed-ball density of `ν`
exceeds `K`. -/
noncomputable def badBaseSet (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (u₀ : EuclideanSpace ℝ (Fin n)) (ρ K : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u ∈ Metric.ball u₀ (ρ / 10) |
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (K * r ^ n) < ν (Metric.closedBall u r)}

/-- Good base set `G₀ = ball u₀ (ρ / 10) \ B_bad`. -/
noncomputable def goodBaseSet (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (u₀ : EuclideanSpace ℝ (Fin n)) (ρ K : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball u₀ (ρ / 10) \ badBaseSet n ν u₀ ρ K

/-- Membership characterization for `badBaseSet`. -/
theorem mem_badBaseSet_iff {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {u₀ : EuclideanSpace ℝ (Fin n)} {ρ K : ℝ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ badBaseSet n ν u₀ ρ K ↔
      u ∈ Metric.ball u₀ (ρ / 10) ∧
        ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (K * r ^ n) < ν (Metric.closedBall u r) :=
  Iff.rfl

/-- Membership characterization for `goodBaseSet`. -/
theorem mem_goodBaseSet_iff {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {u₀ : EuclideanSpace ℝ (Fin n)} {ρ K : ℝ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ goodBaseSet n ν u₀ ρ K ↔
      u ∈ Metric.ball u₀ (ρ / 10) ∧
        ¬ ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (K * r ^ n) < ν (Metric.closedBall u r) := by
  simp only [goodBaseSet, Set.mem_sdiff, mem_badBaseSet_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hex ↦ h2 ⟨h1, hex⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, hex⟩ ↦ h2 hex⟩⟩

/-- Every point of `goodBaseSet` belongs to `ball u₀ (ρ / 10)`. -/
theorem goodBaseSet_subset_ball {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (u₀ : EuclideanSpace ℝ (Fin n)) (ρ K : ℝ) :
    goodBaseSet n ν u₀ ρ K ⊆ Metric.ball u₀ (ρ / 10) :=
  Set.sdiff_subset

/-- Every witness radius `r` for `u ∈ badBaseSet` satisfies `r < ρ / 50`. -/
theorem badBaseSet_radius_lt {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {C c R ρ K : ℝ} (hc0 : 0 < c) (hC : 0 < C) (hR : 0 < R) (hρ : ρ = c * R / 2)
    (hK : K = 2 * C * (100 / c) ^ n) (hν : ν Set.univ ≤ ENNReal.ofReal (C * R ^ n))
    {u : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hball : ENNReal.ofReal (K * r ^ n) < ν (Metric.closedBall u r)) :
    r < ρ / 50 := by
  have hK_pos : 0 < K := by rw [hK]; positivity
  have hlt_univ : ENNReal.ofReal (K * r ^ n) < ENNReal.ofReal (C * R ^ n) :=
    hball.trans_le ((measure_mono (Set.subset_univ _)).trans hν)
  have hreal : K * r ^ n < C * R ^ n :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos hC (pow_pos hR n))).mp hlt_univ
  have hrpow : r ^ n < (ρ / 50) ^ n := by
    have hK_eq : K * (ρ / 50) ^ n = 2 * C * R ^ n := by
      rw [hK, hρ]
      have h1 : (100 / c) * (c * R / 2 / 50) = R := by
        field_simp [hc0.ne']
        norm_num
      calc
        2 * C * (100 / c) ^ n * (c * R / 2 / 50) ^ n
            = 2 * C * ((100 / c) * (c * R / 2 / 50)) ^ n := by rw [mul_assoc, ← mul_pow]
        _ = 2 * C * R ^ n := by rw [h1]
    have hr_lt : r ^ n < (1 / 2 : ℝ) * (ρ / 50) ^ n := by
      have hprod : K * r ^ n < K * ((1 / 2 : ℝ) * (ρ / 50) ^ n) := by
        calc
          K * r ^ n < C * R ^ n := hreal
          _ = (1 / 2 : ℝ) * (2 * C * R ^ n) := by ring
          _ = (1 / 2 : ℝ) * (K * (ρ / 50) ^ n) := by rw [hK_eq]
          _ = K * ((1 / 2 : ℝ) * (ρ / 50) ^ n) := by ring
      exact lt_of_mul_lt_mul_left hprod hK_pos.le
    have hρ50_pos : 0 < ρ / 50 := by rw [hρ]; positivity
    linarith [pow_pos hρ50_pos n]
  have hρ50_pos : 0 < ρ / 50 := by rw [hρ]; positivity
  by_contra hnot
  rw [not_lt] at hnot
  have := pow_le_pow_left₀ hρ50_pos.le hnot n
  linarith

/-- `badBaseSet` is open in `ℝⁿ`. -/
theorem isOpen_badBaseSet {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (u₀ : EuclideanSpace ℝ (Fin n)) (ρ K : ℝ) :
    IsOpen (badBaseSet n ν u₀ ρ K) := by
  rw [Metric.isOpen_iff]
  rintro u ⟨hu_core, r, hr_pos, hr_lt⟩
  rw [Metric.mem_ball] at hu_core
  have hcont : ContinuousAt (fun s : ℝ ↦ ENNReal.ofReal (K * s ^ n)) r :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuous_const.mul (continuous_pow n)).continuousAt
  have hev : ∀ᶠ s in 𝓝 r, ENNReal.ofReal (K * s ^ n) < ν (Metric.closedBall u r) :=
    hcont.eventually (gt_mem_nhds hr_lt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let ε : ℝ := min ((ρ / 10 - dist u u₀) / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  refine ⟨ε, hε_pos, fun u' hu' ↦ ⟨?_, r + ε, by linarith, ?_⟩⟩
  · rw [Metric.mem_ball] at hu' ⊢
    calc
      dist u' u₀ ≤ dist u' u + dist u u₀ := dist_triangle _ _ _
      _ < ε + dist u u₀ := by gcongr
      _ ≤ (ρ / 10 - dist u u₀) / 2 + dist u u₀ := by gcongr; exact min_le_left _ _
      _ < ρ / 10 := by linarith
  · have hε_lt_δ : dist (r + ε) r < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hK_lt := hδ hε_lt_δ
    have hsub : Metric.closedBall u r ⊆ Metric.closedBall u' (r + ε) := by
      intro w hw
      rw [Metric.mem_closedBall] at hw ⊢
      rw [Metric.mem_ball, dist_comm] at hu'
      linarith [dist_triangle w u u']
    exact hK_lt.trans_le (measure_mono hsub)

/-- `goodBaseSet` is Borel measurable. -/
@[measurability]
theorem measurableSet_goodBaseSet {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (u₀ : EuclideanSpace ℝ (Fin n)) (ρ K : ℝ) :
    MeasurableSet (goodBaseSet n ν u₀ ρ K) :=
  Metric.isOpen_ball.measurableSet.diff (isOpen_badBaseSet ν u₀ ρ K).measurableSet

/-- Vitali lower bound on `volume (goodBaseSet ...)`. -/
theorem volume_goodBaseSet_ge {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {C c R ρ K : ℝ} (hc0 : 0 < c) (hC : 0 < C) (hR : 0 < R) (hρ : ρ = c * R / 2)
    (hK : K = 2 * C * (100 / c) ^ n) (hν : ν Set.univ ≤ ENNReal.ofReal (C * R ^ n))
    (u₀ : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal ((1 / 2) * euclidUnitBallVol n * (c / 20) ^ n * R ^ n) ≤
      volume (goodBaseSet n ν u₀ ρ K) := by
  classical
  have hK_pos : 0 < K := by rw [hK]; positivity
  have hρ_pos : 0 < ρ := by rw [hρ]; positivity
  have hρ10_pos : 0 < ρ / 10 := by positivity
  have hω_pos : 0 < euclidUnitBallVol n := euclidUnitBallVol_pos n
  have hcore_vol : volume (Metric.ball u₀ (ρ / 10)) =
      ENNReal.ofReal (euclidUnitBallVol n * (c / 20) ^ n * R ^ n) := by
    rw [euclideanSpace_volume_ball n u₀ hρ10_pos, hρ]
    have : (c * R / 2) / 10 = (c / 20) * R := by ring
    rw [this, mul_pow, mul_assoc]
  have hbad_le : volume (badBaseSet n ν u₀ ρ K) ≤
      ENNReal.ofReal ((1 / 2) * euclidUnitBallVol n * (c / 20) ^ n * R ^ n) := by
    by_cases hemp : badBaseSet n ν u₀ ρ K = ∅
    · rw [hemp, measure_empty]
      exact zero_le
    · choose r_u hr_u_pos hr_u_dens using
        fun u (hu : u ∈ badBaseSet n ν u₀ ρ K) ↦ hu.2
      let r : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun u ↦ if hu : u ∈ badBaseSet n ν u₀ ρ K then r_u u hu else 0
      have hr_pos : ∀ u ∈ badBaseSet n ν u₀ ρ K, 0 < r u := fun u hu ↦ by
        dsimp only [r]
        split_ifs
        exact hr_u_pos u hu
      have hr_lt : ∀ u ∈ badBaseSet n ν u₀ ρ K, r u ≤ ρ / 50 := fun u hu ↦ by
        dsimp only [r]
        split_ifs
        exact (badBaseSet_radius_lt hc0 hC hR hρ hK hν (hr_u_dens u hu)).le
      have hr_dens : ∀ u ∈ badBaseSet n ν u₀ ρ K,
          ENNReal.ofReal (K * (r u) ^ n) < ν (Metric.closedBall u (r u)) := fun u hu ↦ by
        dsimp only [r]
        split_ifs
        exact hr_u_dens u hu
      obtain ⟨J, hJ_sub, hJ_disj, hJ_cov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
          (badBaseSet n ν u₀ ρ K) id r (ρ / 50) hr_lt 5 (by norm_num)
      have hJ_count : J.Countable := by
        refine Set.PairwiseDisjoint.countable_of_isOpen ?_ (fun _ _ ↦ Metric.isOpen_ball)
          (fun u hu ↦ ⟨u, Metric.mem_ball_self (hr_pos u (hJ_sub hu))⟩)
        intro u₁ hu₁ u₂ hu₂ hne
        exact (hJ_disj hu₁ hu₂ hne).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
      have hbad_sub : badBaseSet n ν u₀ ρ K ⊆ ⋃ u ∈ J, Metric.closedBall u (5 * r u) := by
        intro u hu
        obtain ⟨b, hbJ, hcov_b⟩ := hJ_cov u hu
        exact Set.mem_biUnion hbJ (hcov_b (Metric.mem_closedBall_self (hr_pos u hu).le))
      have : Countable J := hJ_count.to_subtype
      have hsum_balls : volume (badBaseSet n ν u₀ ρ K) ≤
          ∑' u : J, volume (Metric.closedBall (u : EuclideanSpace ℝ (Fin n)) (5 * r u)) := by
        calc
          volume (badBaseSet n ν u₀ ρ K)
              ≤ volume (⋃ u ∈ J, Metric.closedBall u (5 * r u)) := measure_mono hbad_sub
          _ = volume (⋃ u : J, Metric.closedBall (u : EuclideanSpace ℝ (Fin n)) (5 * r u)) := by
              rw [Set.biUnion_eq_iUnion]
          _ ≤ ∑' u : J, volume (Metric.closedBall (u : EuclideanSpace ℝ (Fin n)) (5 * r u)) :=
              measure_iUnion_le _
      have hterm : ∀ u : J,
          volume (Metric.closedBall (u : EuclideanSpace ℝ (Fin n)) (5 * r u)) ≤
            ENNReal.ofReal (euclidUnitBallVol n * 5 ^ n / K) * ν (Metric.closedBall u (r u)) := by
        intro u
        have hu_bad : (u : EuclideanSpace ℝ (Fin n)) ∈ badBaseSet n ν u₀ ρ K := hJ_sub u.2
        have hru_pos : 0 < r u := hr_pos u hu_bad
        rw [euclideanSpace_volume_closedBall n u (by positivity)]
        have h1 : euclidUnitBallVol n * (5 * r u) ^ n =
            (euclidUnitBallVol n * 5 ^ n / K) * (K * (r u) ^ n) := by
          rw [mul_pow]; field_simp [hK_pos.ne']
        rw [h1, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_of_nonneg_left (hr_dens u hu_bad).le zero_le
      have hJ_meas_sum : ∑' u : J, ν (Metric.closedBall (u : EuclideanSpace ℝ (Fin n)) (r u)) ≤
          ν Set.univ := by
        calc
          ∑' u : J, ν (Metric.closedBall (u : EuclideanSpace ℝ (Fin n)) (r u))
              = ν (⋃ u : J, Metric.closedBall (u : EuclideanSpace ℝ (Fin n)) (r u)) := by
                symm
                refine measure_iUnion (fun u₁ u₂ hne ↦ ?_) (fun _ ↦ measurableSet_closedBall)
                exact hJ_disj u₁.2 u₂.2 (fun heq ↦ hne (Subtype.ext heq))
          _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      calc
        volume (badBaseSet n ν u₀ ρ K)
            ≤ ∑' u : J, ENNReal.ofReal (euclidUnitBallVol n * 5 ^ n / K) *
                ν (Metric.closedBall u (r u)) :=
              hsum_balls.trans (tsum_le_tsum hterm)
        _ = ENNReal.ofReal (euclidUnitBallVol n * 5 ^ n / K) *
              ∑' u : J, ν (Metric.closedBall u (r u)) := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (euclidUnitBallVol n * 5 ^ n / K) * ν Set.univ :=
              mul_le_mul_of_nonneg_left hJ_meas_sum zero_le
        _ ≤ ENNReal.ofReal (euclidUnitBallVol n * 5 ^ n / K) * ENNReal.ofReal (C * R ^ n) :=
              mul_le_mul_of_nonneg_left hν zero_le
        _ = ENNReal.ofReal ((euclidUnitBallVol n * 5 ^ n / K) * (C * R ^ n)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal ((1 / 2) * euclidUnitBallVol n * (c / 20) ^ n * R ^ n) := by
              congr 1
              rw [hK]
              have hdiv : (5 : ℝ) ^ n / (100 / c) ^ n = (c / 20) ^ n := by
                rw [← div_pow]
                congr 1
                field_simp
                norm_num
              calc
                (euclidUnitBallVol n * 5 ^ n / (2 * C * (100 / c) ^ n)) * (C * R ^ n)
                    = (1 / 2) * euclidUnitBallVol n * ((5 : ℝ) ^ n / (100 / c) ^ n) * R ^ n := by
                      field_simp [hC.ne']
                _ = (1 / 2) * euclidUnitBallVol n * (c / 20) ^ n * R ^ n := by rw [hdiv]
  have hsub_core : badBaseSet n ν u₀ ρ K ⊆ Metric.ball u₀ (ρ / 10) := fun _ hu ↦ hu.1
  have hmeas_bad : MeasurableSet (badBaseSet n ν u₀ ρ K) :=
    (isOpen_badBaseSet ν u₀ ρ K).measurableSet
  have hfin_bad : volume (badBaseSet n ν u₀ ρ K) ≠ ⊤ :=
    (hbad_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hgood_eq : volume (goodBaseSet n ν u₀ ρ K) =
      volume (Metric.ball u₀ (ρ / 10)) - volume (badBaseSet n ν u₀ ρ K) :=
    measure_sdiff hsub_core hmeas_bad.nullMeasurableSet hfin_bad
  rw [hgood_eq, hcore_vol]
  have hsplit : ENNReal.ofReal (euclidUnitBallVol n * (c / 20) ^ n * R ^ n) =
      ENNReal.ofReal ((1 / 2) * euclidUnitBallVol n * (c / 20) ^ n * R ^ n) +
        ENNReal.ofReal ((1 / 2) * euclidUnitBallVol n * (c / 20) ^ n * R ^ n) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hsplit]
  exact ENNReal.le_sub_of_add_le_left hfin_bad (add_le_add_left hbad_le _)

/-- Vertical fiber slice `S(u) = {t ∈ I₀ | (u, t) ∈ E'}` over a base point `u ∈ ℝⁿ`. -/
def fiberSlice (n : ℕ) (E' : Set (EuclideanSpace ℝ (Fin (n + 1)))) (I₀ : Set ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {t ∈ I₀ | euclidPair n u t ∈ E'}

/-- Membership characterization for `fiberSlice`. -/
theorem mem_fiberSlice_iff {n : ℕ} {E' : Set (EuclideanSpace ℝ (Fin (n + 1)))} {I₀ : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    t ∈ fiberSlice n E' I₀ u ↔ t ∈ I₀ ∧ euclidPair n u t ∈ E' :=
  Iff.rfl

/-- Fiber slice containment: on a cylinder over `u ∈ ball u₀ (ρ / 10)`, every point of `fiberSlice`
lies in the open vertical interval `(tMinus, tPlus)`. -/
theorem fiberSlice_subset_Ioo {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ' : IsOpen Ω') {u₀ : EuclideanSpace ℝ (Fin n)} {ρ tMinus tPlus : ℝ} (hρ : 0 < ρ)
    (hbot : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) tMinus →
        euclidPair n w t ∈ (closure Ω')ᶜ)
    (htop : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc tPlus (tPlus + ρ / 2) →
        euclidPair n w t ∈ Ω')
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.ball u₀ (ρ / 10)) :
    fiberSlice n (frontier Ω') (Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)) u ⊆
      Set.Ioo tMinus tPlus := by
  have hu_cl : u ∈ Metric.closedBall u₀ (ρ / 2) := by
    rw [Metric.mem_ball] at hu
    rw [Metric.mem_closedBall]
    linarith
  rintro t ⟨⟨ht_lo, ht_hi⟩, ht_fr⟩
  have hfr_eq : frontier Ω' = closure Ω' \ Ω' := hΩ'.frontier_eq
  rw [hfr_eq] at ht_fr
  refine ⟨?_, ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    exact (hbot u t hu_cl ⟨ht_lo, hle⟩) ht_fr.1
  · by_contra hge
    rw [not_lt] at hge
    exact ht_fr.2 (htop u t hu_cl ⟨hge, ht_hi⟩)

/-- Fiber slice nonemptiness: for `u ∈ ball u₀ (ρ / 10)`, `fiberSlice` is nonempty. -/
theorem fiberSlice_nonempty {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ' : IsOpen Ω') {u₀ : EuclideanSpace ℝ (Fin n)} {ρ tMinus tPlus : ℝ} (hρ : 0 < ρ)
    (ht_lt : tMinus < tPlus)
    (hbot : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) tMinus →
        euclidPair n w t ∈ (closure Ω')ᶜ)
    (htop : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc tPlus (tPlus + ρ / 2) →
        euclidPair n w t ∈ Ω')
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.ball u₀ (ρ / 10)) :
    (fiberSlice n (frontier Ω') (Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)) u).Nonempty := by
  have hu_cl : u ∈ Metric.closedBall u₀ (ρ / 2) := by
    rw [Metric.mem_ball] at hu
    rw [Metric.mem_closedBall]
    linarith
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ euclidPair n u t
  have hγ_cont : Continuous γ :=
    (continuous_euclidPair n).comp (continuous_const.prodMk continuous_id)
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcov : Set.Icc tMinus tPlus ⊆ γ ⁻¹' Ω' ∪ γ ⁻¹' (closure Ω')ᶜ := by
    intro t ht
    by_cases h1 : γ t ∈ Ω'
    · exact Or.inl h1
    · right
      by_contra h2
      simp only [Set.mem_preimage, Set.mem_compl_iff, not_not] at h2
      have ht_I₀ : t ∈ Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht_mem : t ∈ fiberSlice n (frontier Ω') (Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)) u :=
        ⟨ht_I₀, by rw [hΩ'.frontier_eq]; exact ⟨h2, h1⟩⟩
      rw [hemp] at ht_mem
      exact ht_mem
  have hdisj : Set.Icc tMinus tPlus ∩ (γ ⁻¹' Ω' ∩ γ ⁻¹' (closure Ω')ᶜ) = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro _ h1 h2
    exact h2 (subset_closure h1)
  have hm_minus : tMinus ∈ Set.Icc tMinus tPlus ∩ γ ⁻¹' (closure Ω')ᶜ :=
    ⟨⟨le_rfl, ht_lt.le⟩, hbot u tMinus hu_cl ⟨by linarith, le_rfl⟩⟩
  have hm_plus : tPlus ∈ Set.Icc tMinus tPlus ∩ γ ⁻¹' Ω' :=
    ⟨⟨ht_lt.le, le_rfl⟩, htop u tPlus hu_cl ⟨le_rfl, by linarith⟩⟩
  have hpre := isPreconnected_Icc (a := tMinus) (b := tPlus) (γ ⁻¹' Ω') (γ ⁻¹' (closure Ω')ᶜ)
    (hΩ'.preimage hγ_cont) (isClosed_closure.isOpen_compl.preimage hγ_cont)
    hcov ⟨tPlus, hm_plus⟩ ⟨tMinus, hm_minus⟩
  rw [hdisj] at hpre
  exact hpre.ne_empty rfl

private theorem projADRMeasure_closedBall_ge_of_mem_fiberSlice {n : ℕ} {C R ρ tMinus tPlus : ℝ}
    (hR : 0 < R) {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀' : EuclideanSpace ℝ (Fin (n + 1))} {u₀ : EuclideanSpace ℝ (Fin n)}
    (hE' : IsGlobalAhlforsRegularWith n C (frontier Ω'))
    (hRd : ENNReal.ofReal R ≤ Metric.ediam (frontier Ω'))
    (hcyl : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2) →
        euclidPair n w t ∈ Metric.ball x₀' (R / 2))
    {u : EuclideanSpace ℝ (Fin n)} (hu_cl : u ∈ Metric.closedBall u₀ (ρ / 2))
    {t₀ : ℝ}
    (ht₀_S : t₀ ∈ fiberSlice n (frontier Ω') (Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)) u) :
    ENNReal.ofReal (C⁻¹ * (R / 2) ^ n) ≤
      projADRMeasure n (frontier Ω') x₀' R (Metric.closedBall u (R / 2)) := by
  have hball_sub : Metric.ball (euclidPair n u t₀) (R / 2) ⊆
      Metric.ball x₀' R ∩ (euclidProj n) ⁻¹' Metric.closedBall u (R / 2) := by
    intro p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hxc : euclidPair n u t₀ ∈ Metric.ball x₀' (R / 2) := hcyl u t₀ hu_cl ht₀_S.1
    rw [Metric.mem_ball, dist_eq_norm] at hxc
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      calc ‖p - x₀'‖ = ‖(p - euclidPair n u t₀) + (euclidPair n u t₀ - x₀')‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖p - euclidPair n u t₀‖ + ‖euclidPair n u t₀ - x₀'‖ := norm_add_le _ _
        _ < R / 2 + R / 2 := add_lt_add hp hxc
        _ = R := by ring
    · rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
        ← euclidProj_euclidPair n u t₀, ← map_sub]
      exact (norm_euclidProj_le n _).trans hp.le
  have h1 : ENNReal.ofReal (C⁻¹ * (R / 2) ^ n) ≤
      μH[(n : ℝ)] (frontier Ω' ∩ Metric.ball (euclidPair n u t₀) (R / 2)) :=
    hE'.le_hausdorffMeasure ht₀_S.2 (by positivity)
      ((ENNReal.ofReal_le_ofReal (by linarith only [hR])).trans hRd)
  have h2 : μH[(n : ℝ)] (frontier Ω' ∩ Metric.ball (euclidPair n u t₀) (R / 2)) ≤
      projADRMeasure n (frontier Ω') x₀' R (Metric.closedBall u (R / 2)) := by
    rw [projADRMeasure_apply (frontier Ω') x₀' R measurableSet_closedBall]
    exact measure_mono fun p ⟨hp1, hp2⟩ ↦ ⟨⟨hp1, (hball_sub hp2).1⟩, (hball_sub hp2).2⟩
  exact h1.trans h2

private theorem exists_half_minGap_orderEmb {m : ℕ} (hm : 2 ≤ m) (e : Fin m ↪o ℝ)
    {tMinus tPlus R : ℝ} (ht_lt : tPlus - tMinus < R)
    (he_sub : ∀ i : Fin m, e i ∈ Set.Ioo tMinus tPlus) :
    ∃ r : ℝ, 0 < r ∧ r < R / 2 ∧ ∀ i j : Fin m, i ≠ j → 2 * r ≤ |e i - e j| := by
  let gaps : Finset (Fin (m - 1)) := Finset.univ
  have hgne : gaps.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let minGap : ℝ := gaps.inf' hgne fun i ↦ e ⟨i.1 + 1, by omega⟩ - e ⟨i.1, by omega⟩
  have hminGap_pos : 0 < minGap := by
    rw [Finset.lt_inf'_iff]
    intro i _
    have hlt : (⟨i.1, by omega⟩ : Fin m) < ⟨i.1 + 1, by omega⟩ := by
      rw [Fin.lt_def]; exact Nat.lt_succ_self i.1
    linarith only [e.strictMono hlt]
  have hminGap_le : ∀ i : Fin (m - 1), minGap ≤ e ⟨i.1 + 1, by omega⟩ - e ⟨i.1, by omega⟩ :=
    fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨minGap / 2, by positivity, ?_, ?_⟩
  · have h0_le : minGap ≤ e ⟨m - 1, by omega⟩ - e ⟨0, by omega⟩ := by
      have h1 : minGap ≤ e ⟨1, by omega⟩ - e ⟨0, by omega⟩ := hminGap_le ⟨0, by omega⟩
      have h2 : e ⟨1, by omega⟩ ≤ e ⟨m - 1, by omega⟩ :=
        e.monotone (by rw [Fin.le_def]; exact Nat.le_sub_one_of_lt (by omega))
      linarith only [h1, h2]
    have hmem0 := he_sub ⟨0, by omega⟩
    have hmemL := he_sub ⟨m - 1, by omega⟩
    linarith only [hmem0.1, hmemL.2, ht_lt, h0_le]
  · intro i j hij
    have hmin_ge : minGap ≤ |e i - e j| := by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hle_idx : (⟨i.1 + 1, by omega⟩ : Fin m) ≤ j := by rw [Fin.le_def]; exact hlt
        have h1 : e ⟨i.1 + 1, by omega⟩ ≤ e j := e.monotone hle_idx
        have h2 := hminGap_le ⟨i.1, by omega⟩
        have hle : minGap ≤ e j - e i := by linarith only [h1, h2]
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hle, hminGap_pos])]
        exact hle
      · exact absurd rfl hij
      · have hle_idx : (⟨j.1 + 1, by omega⟩ : Fin m) ≤ i := by rw [Fin.le_def]; exact hgt
        have h1 : e ⟨j.1 + 1, by omega⟩ ≤ e i := e.monotone hle_idx
        have h2 := hminGap_le ⟨j.1, by omega⟩
        have hle : minGap ≤ e i - e j := by linarith only [h1, h2]
        rw [abs_of_nonneg (by linarith only [hle, hminGap_pos])]
        exact hle
    linarith only [hmin_ge]

private theorem ball_euclidPair_pairwiseDisjoint (n : ℕ) (u : EuclideanSpace ℝ (Fin n))
    {m : ℕ} (f : Fin m → ℝ) {r : ℝ} (hsep : ∀ i j : Fin m, i ≠ j → 2 * r ≤ |f i - f j|) :
    ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      fun i ↦ Metric.ball (euclidPair n u (f i)) r := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro z hzi hzj
  rw [Metric.mem_ball] at hzi hzj
  have hdist_eq : dist (euclidPair n u (f i)) (euclidPair n u (f j)) = |f i - f j| := by
    rw [dist_eq_norm, ← euclidPair_sub, sub_self]
    have hsq : ‖euclidPair n 0 (f i - f j)‖ ^ 2 = |f i - f j| ^ 2 := by
      rw [norm_sq_euclidPair, norm_zero, zero_pow two_ne_zero, zero_add, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have htri := dist_triangle_left (euclidPair n u (f i)) (euclidPair n u (f j)) z
  linarith only [hsep i j hij, hdist_eq, htri, hzi, hzj]

private theorem card_le_of_finset_subset_fiberSlice_two_le {n : ℕ} {C R ρ K tMinus tPlus : ℝ}
    (hC : 0 < C) (ht_lt : tPlus - tMinus < R)
    {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀' : EuclideanSpace ℝ (Fin (n + 1))} {u₀ : EuclideanSpace ℝ (Fin n)}
    (hE' : IsGlobalAhlforsRegularWith n C (frontier Ω'))
    (hRd : ENNReal.ofReal R ≤ Metric.ediam (frontier Ω'))
    (hcyl : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2) →
        euclidPair n w t ∈ Metric.ball x₀' (R / 2))
    {u : EuclideanSpace ℝ (Fin n)}
    (hu_core : u ∈ Metric.ball u₀ (ρ / 10))
    (hu_not_bad : u ∉ badBaseSet n (projADRMeasure n (frontier Ω') x₀' R) u₀ ρ K)
    (hu_cl : u ∈ Metric.closedBall u₀ (ρ / 2))
    (hS_sub : fiberSlice n (frontier Ω') (Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)) u ⊆
      Set.Ioo tMinus tPlus)
    {F : Finset ℝ}
    (hFS : (F : Set ℝ) ⊆ fiberSlice n (frontier Ω') (Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)) u)
    (hcard2 : 2 ≤ F.card) :
    F.card ≤ Nat.floor (C * K) := by
  let e : Fin F.card ↪o ℝ := F.orderEmbOfFin rfl
  have he_S : ∀ i : Fin F.card,
      e i ∈ fiberSlice n (frontier Ω') (Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)) u :=
    fun i ↦ hFS (F.orderEmbOfFin_mem rfl i)
  obtain ⟨r, hr_pos, hr_lt_half, hsep⟩ :=
    exists_half_minGap_orderEmb hcard2 e ht_lt fun i ↦ hS_sub (he_S i)
  have hdisj := ball_euclidPair_pairwiseDisjoint n u e hsep
  have hsub_each : ∀ i : Fin F.card,
      Metric.ball (euclidPair n u (e i)) r ⊆
        Metric.ball x₀' R ∩ (euclidProj n) ⁻¹' Metric.closedBall u r := by
    intro i p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hxc : euclidPair n u (e i) ∈ Metric.ball x₀' (R / 2) := hcyl u (e i) hu_cl (he_S i).1
    rw [Metric.mem_ball, dist_eq_norm] at hxc
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      calc ‖p - x₀'‖ = ‖(p - euclidPair n u (e i)) + (euclidPair n u (e i) - x₀')‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖p - euclidPair n u (e i)‖ + ‖euclidPair n u (e i) - x₀'‖ := norm_add_le _ _
        _ < r + R / 2 := add_lt_add hp hxc
        _ < R := by linarith only [hr_lt_half]
    · rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
        ← euclidProj_euclidPair n u (e i), ← map_sub]
      exact (norm_euclidProj_le n _).trans hp.le
  have hsum_le :
      (F.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * r ^ n) ≤
        projADRMeasure n (frontier Ω') x₀' R (Metric.closedBall u r) := by
    have hterm : ∀ i : Fin F.card,
        ENNReal.ofReal (C⁻¹ * r ^ n) ≤
          μH[(n : ℝ)] (frontier Ω' ∩ Metric.ball (euclidPair n u (e i)) r) :=
      fun i ↦ hE'.le_hausdorffMeasure (he_S i).2 hr_pos
        ((ENNReal.ofReal_le_ofReal (by linarith only [hr_lt_half, hr_pos])).trans hRd)
    have hsum1 : (F.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * r ^ n) ≤
        ∑ i : Fin F.card,
          μH[(n : ℝ)] (frontier Ω' ∩ Metric.ball (euclidPair n u (e i)) r) := by
      calc
        (F.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * r ^ n)
            = ∑ _i : Fin F.card, ENNReal.ofReal (C⁻¹ * r ^ n) := by simp [Finset.sum_const]
        _ ≤ ∑ i : Fin F.card,
              μH[(n : ℝ)] (frontier Ω' ∩ Metric.ball (euclidPair n u (e i)) r) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
    have hdisj' : ((Finset.univ : Finset (Fin F.card)) : Set (Fin F.card)).PairwiseDisjoint
        fun i ↦ frontier Ω' ∩ Metric.ball (euclidPair n u (e i)) r :=
      fun _ hi _ hj hne ↦ (hdisj hi hj hne).mono Set.inter_subset_right Set.inter_subset_right
    have hmeas_each : ∀ i ∈ (Finset.univ : Finset (Fin F.card)),
        MeasurableSet (frontier Ω' ∩ Metric.ball (euclidPair n u (e i)) r) :=
      fun i _ ↦ hE'.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
    have hsum_eq : ∑ i : Fin F.card,
          μH[(n : ℝ)] (frontier Ω' ∩ Metric.ball (euclidPair n u (e i)) r) =
        μH[(n : ℝ)] (⋃ i ∈ (Finset.univ : Finset (Fin F.card)),
          (frontier Ω' ∩ Metric.ball (euclidPair n u (e i)) r)) :=
      (measure_biUnion_finset hdisj' hmeas_each).symm
    have hunion_sub : (⋃ i ∈ (Finset.univ : Finset (Fin F.card)),
          (frontier Ω' ∩ Metric.ball (euclidPair n u (e i)) r)) ⊆
        frontier Ω' ∩ Metric.ball x₀' R ∩ (euclidProj n) ⁻¹' Metric.closedBall u r := by
      intro p hp
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hp
      obtain ⟨i, hp_fr, hp_ball⟩ := hp
      exact ⟨⟨hp_fr, (hsub_each i hp_ball).1⟩, (hsub_each i hp_ball).2⟩
    calc
      (F.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * r ^ n)
          ≤ μH[(n : ℝ)] (⋃ i ∈ (Finset.univ : Finset (Fin F.card)),
              (frontier Ω' ∩ Metric.ball (euclidPair n u (e i)) r)) :=
            hsum1.trans_eq hsum_eq
      _ ≤ μH[(n : ℝ)] (frontier Ω' ∩ Metric.ball x₀' R ∩
            (euclidProj n) ⁻¹' Metric.closedBall u r) := measure_mono hunion_sub
      _ = projADRMeasure n (frontier Ω') x₀' R (Metric.closedBall u r) :=
          (projADRMeasure_apply (frontier Ω') x₀' R measurableSet_closedBall).symm
  have hnu_le : projADRMeasure n (frontier Ω') x₀' R (Metric.closedBall u r) ≤
      ENNReal.ofReal (K * r ^ n) := by
    by_contra hgt
    rw [not_le] at hgt
    exact hu_not_bad ⟨hu_core, r, hr_pos, hgt⟩
  have hprod_le :
      ENNReal.ofReal ((F.card : ℝ) * (C⁻¹ * r ^ n)) ≤ ENNReal.ofReal (K * r ^ n) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact hsum_le.trans hnu_le
  have hreal : (F.card : ℝ) * (C⁻¹ * r ^ n) ≤ K * r ^ n := by
    by_cases hKn : 0 ≤ K * r ^ n
    · exact (ENNReal.ofReal_le_ofReal_iff hKn).mp hprod_le
    · rw [not_le] at hKn
      have h0 : ENNReal.ofReal (K * r ^ n) = 0 := ENNReal.ofReal_eq_zero.mpr hKn.le
      have hpos : 0 < ENNReal.ofReal ((F.card : ℝ) * (C⁻¹ * r ^ n)) := by
        refine ENNReal.ofReal_pos.mpr ?_
        have hFpos : (0 : ℝ) < F.card := by exact_mod_cast (by omega : 0 < F.card)
        positivity
      exact absurd (hprod_le.trans_eq h0) (not_le_of_gt hpos)
  have hrpow : 0 < r ^ n := pow_pos hr_pos n
  have hCK : (F.card : ℝ) ≤ C * K := by
    have h1 : (F.card : ℝ) * C⁻¹ ≤ K :=
      le_of_mul_le_mul_right (by rw [mul_assoc]; exact hreal) hrpow
    calc (F.card : ℝ) = ((F.card : ℝ) * C⁻¹) * C := by field_simp [hC.ne']
      _ ≤ K * C := mul_le_mul_of_nonneg_right h1 hC.le
      _ = C * K := mul_comm K C
  exact Nat.le_floor hCK

/-- Uniform fiber cardinality bound: for `u ∈ goodBaseSet`, `fiberSlice` is finite with cardinality
at most `⌊C * K⌋₊`. -/
theorem fiberSlice_finite_and_ncard_le {n : ℕ} {C R ρ K tMinus tPlus : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hρ : 0 < ρ)
    (ht_lt : tPlus - tMinus < R)
    {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ' : IsOpen Ω')
    {x₀' : EuclideanSpace ℝ (Fin (n + 1))} {u₀ : EuclideanSpace ℝ (Fin n)}
    (hE' : IsGlobalAhlforsRegularWith n C (frontier Ω'))
    (hRd : ENNReal.ofReal R ≤ Metric.ediam (frontier Ω'))
    (hbot : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) tMinus →
        euclidPair n w t ∈ (closure Ω')ᶜ)
    (htop : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc tPlus (tPlus + ρ / 2) →
        euclidPair n w t ∈ Ω')
    (hcyl : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2) →
        euclidPair n w t ∈ Metric.ball x₀' (R / 2))
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ goodBaseSet n (projADRMeasure n (frontier Ω') x₀' R) u₀ ρ K) :
    let S := fiberSlice n (frontier Ω') (Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)) u
    S.Finite ∧ S.ncard ≤ Nat.floor (C * K) := by
  intro S
  set ν := projADRMeasure n (frontier Ω') x₀' R
  have hu_core : u ∈ Metric.ball u₀ (ρ / 10) := hu.1
  have hu_not_bad : u ∉ badBaseSet n ν u₀ ρ K := hu.2
  have hu_cl : u ∈ Metric.closedBall u₀ (ρ / 2) := by
    rw [Metric.mem_ball] at hu_core; rw [Metric.mem_closedBall]; linarith
  have hS_sub : S ⊆ Set.Ioo tMinus tPlus := fiberSlice_subset_Ioo hΩ' hρ hbot htop hu_core
  have hfin_bound : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ S → F.card ≤ Nat.floor (C * K) := by
    intro F hFS
    by_cases hF0 : F.card = 0
    · omega
    have hK_nonneg : 0 ≤ C * K := by
      rcases F.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
      · simp at hF0
      have hK_pos := projADRMeasure_closedBall_ge_of_mem_fiberSlice hR hE' hRd hcyl hu_cl (hFS ht₀)
      by_contra hlt0
      rw [not_le] at hlt0
      have hK_le : K ≤ 0 := by nlinarith [hC]
      have hnu_le : ν (Metric.closedBall u (R / 2)) ≤ ENNReal.ofReal (K * (R / 2) ^ n) := by
        by_contra hgt; rw [not_le] at hgt; exact hu_not_bad ⟨hu_core, R / 2, by positivity, hgt⟩
      have h0 : ENNReal.ofReal (K * (R / 2) ^ n) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hK_le (by positivity))
      rw [h0, nonpos_iff_eq_zero] at hnu_le
      have hpos_lhs : 0 < ENNReal.ofReal (C⁻¹ * (R / 2) ^ n) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      exact absurd (hpos_lhs.trans_le (hK_pos.trans_eq hnu_le)) (lt_irrefl 0)
    by_cases hcard : F.card = 1
    · rw [Finset.card_eq_one] at hcard
      obtain ⟨t₀, rfl⟩ := hcard
      have h12 := projADRMeasure_closedBall_ge_of_mem_fiberSlice hR hE' hRd hcyl hu_cl
        (hFS (Finset.mem_singleton_self t₀))
      have h3 : ν (Metric.closedBall u (R / 2)) ≤ ENNReal.ofReal (K * (R / 2) ^ n) := by
        by_contra hgt; rw [not_le] at hgt; exact hu_not_bad ⟨hu_core, R / 2, by positivity, hgt⟩
      have hreal : C⁻¹ * (R / 2) ^ n ≤ K * (R / 2) ^ n := by
        by_cases hKn : 0 ≤ K * (R / 2) ^ n
        · exact (ENNReal.ofReal_le_ofReal_iff hKn).mp (h12.trans h3)
        · rw [not_le] at hKn
          have h0 : ENNReal.ofReal (K * (R / 2) ^ n) = 0 := ENNReal.ofReal_eq_zero.mpr hKn.le
          have hpos : 0 < ENNReal.ofReal (C⁻¹ * (R / 2) ^ n) :=
            ENNReal.ofReal_pos.mpr (by positivity)
          exfalso
          exact absurd ((h12.trans h3).trans_eq h0) (not_le_of_gt hpos)
      have hrpow : 0 < (R / 2) ^ n := by positivity
      have hCK1 : 1 ≤ C * K := by
        have hCK' : C⁻¹ ≤ K := le_of_mul_le_mul_right hreal hrpow
        calc 1 = C * C⁻¹ := (mul_inv_cancel₀ hC.ne').symm
          _ ≤ C * K := mul_le_mul_of_nonneg_left hCK' hC.le
      exact Finset.card_singleton t₀ ▸ Nat.le_floor (by norm_num; exact hCK1)
    · exact card_le_of_finset_subset_fiberSlice_two_le hC ht_lt hE' hRd hcyl hu_core
        hu_not_bad hu_cl hS_sub hFS (by omega)
  have hS_fin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hFcard⟩ :=
      (Set.not_finite.mp hinf).exists_subset_card_eq (Nat.floor (C * K) + 1)
    have := hfin_bound F hFS
    omega
  refine ⟨hS_fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hS_fin]
  exact hfin_bound hS_fin.toFinset (le_of_eq hS_fin.coe_toFinset)

end GoodBaseAndFibers

end PaperLib.MeasureTheory
