/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Whole-Space Morrey Embedding

Whole-space Morrey embedding `W^{1,(q,p)}(E) ↪ L^∞(E)` for `finrank ℝ E < p` and `1 ≤ q` on an
arbitrary finite-dimensional real normed space `E` equipped with an additive Haar measure `μ` and
valued in a real Banach space `F`, proved under standard Lean axioms.

## Main declarations

* `PaperLib.Sobolev.exists_eLpNorm_top_le_add_fderiv_of_finrank_lt`: extended-nonnegative pointwise
  and `L^∞` Morrey bound `‖u x‖ₑ ≤ C * (eLpNorm u q μ + eLpNorm (fderiv ℝ u) p μ)` for all
  `C¹` maps `u : E → F` when `finrank ℝ E < p` and `1 ≤ q`.
* `PaperLib.Sobolev.exists_toReal_eLpNorm_top_le_add_fderiv_of_finrank_lt`: finite real-norm
  form showing `MemLp u ⊤ μ` and the corresponding pointwise and `L^∞` estimates when `MemLp u q μ`
  and `MemLp (fderiv ℝ u) p μ`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010 (DOI: `10.1007/978-0-387-70914-7`).
* H. Brezis and S. Wainger, *A note on limiting cases of Sobolev embeddings and convolution
  inequalities*, Comm. Partial Differential Equations **5** (1980), no. 7, 773–789
  (DOI: `10.1080/03605308008820154`).
* A. Cianchi and L. Pick, *Sobolev embeddings into BMO, VMO, and $L^\infty$*, Ark. Mat. **36**
  (1998), no. 2, 317–340 (DOI: `10.1007/bf02384772`).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  American Mathematical Society, 2010 (DOI: `10.1090/gsm/019`).
* S. L. Sobolev, *Applications of Functional Analysis in Mathematical Physics*, Translations of
  Mathematical Monographs **7**, American Mathematical Society, 1963 (DOI: `10.1090/mmono/007`).
-/

public section

noncomputable section

namespace PaperLib.Sobolev

open Filter Metric Module TauCeti _root_.MeasureTheory
open scoped ENNReal NNReal

section WholeSpaceMorrey

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma enorm_setAverage_ball_le_eLpNorm {q : ℝ≥0} (hq : 1 ≤ q) {u : E → F}
    (hu : Continuous u) (x : E) :
    ‖⨍ y in ball x 1, u y ∂μ‖ₑ ≤
      ENNReal.ofReal ((μ.real (ball (0 : E) 1)) ^ (-(1 / (q : ℝ)))) * eLpNorm u q μ := by
  have hpos : 0 < μ.real (ball (0 : E) 1) := Metric.measureReal_ball_pos μ 0 one_pos
  have hball : μ (ball x 1) = μ (ball (0 : E) 1) := by
    simpa using (Measure.addHaar_ball_of_pos μ x one_pos).trans
      (Measure.addHaar_ball_of_pos μ 0 one_pos).symm
  have havg : ‖⨍ y in ball x 1, u y ∂μ‖ₑ ≤ ⨍⁻ y in ball x 1, ‖u y‖ₑ ∂μ := by
    rw [average_eq, laverage_eq, eNorm_smul, Measure.real, Measure.restrict_apply_univ]
    refine (mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _).trans_eq ?_
    rw [Real.eNorm_eq_ofReal (inv_nonneg.2 ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos (by simpa [Measure.real, hball] using hpos),
      ENNReal.ofReal_toReal (by rw [hball]; exact measure_ball_lt_top.ne),
      ENNReal.div_eq_inv_mul]
  refine havg.trans ?_
  rw [laverage_eq, Measure.restrict_apply_univ, hball, ENNReal.div_eq_inv_mul]
  have hu_meas : AEMeasurable (fun y ↦ ‖u y‖ₑ) (μ.restrict (ball x 1)) :=
    hu.eNorm.aemeasurable
  rcases hq.eq_or_lt with rfl | hq1
  · rw [NNReal.coe_one, div_one, Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hpos,
      ofReal_measureReal]
    push_cast
    rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]
    exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  · have hqr : (1 : ℝ) < q := mod_cast hq1
    set q' : ℝ := (q : ℝ) / ((q : ℝ) - 1)
    have hpq : (q : ℝ).HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hqr).2 rfl
    have hhold : ∫⁻ y in ball x 1, ‖u y‖ₑ * (1 : ℝ≥0∞) ∂μ ≤
        (∫⁻ y in ball x 1, ‖u y‖ₑ ^ (q : ℝ) ∂μ) ^ (1 / (q : ℝ)) *
          (∫⁻ _y in ball x 1, (1 : ℝ≥0∞) ^ q' ∂μ) ^ (1 / q') :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hu_meas aemeasurable_const
    simp only [mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul, hball] at hhold
    have heLp : (∫⁻ y in ball x 1, ‖u y‖ₑ ^ (q : ℝ) ∂μ) ^ (1 / (q : ℝ)) ≤ eLpNorm u q μ := by
      rw [eLpNorm_nnreal_eq_lintegral (zero_lt_one.trans_le hq).ne' hu.aestronglyMeasurable]
      exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
    have hinv_exp : (-1 : ℝ) + 1 / q' = -(1 / (q : ℝ)) := by
      simp only [one_div]; linarith [hpq.inv_add_inv_eq_one]
    have hq'_pos : 0 < q' := hpq.symm.pos
    have hpow : ENNReal.ofReal (μ.real (ball (0 : E) 1)) ^ (1 / q') =
        ENNReal.ofReal (μ.real (ball (0 : E) 1) ^ (1 / q')) :=
      ENNReal.ofReal_rpow_of_nonneg hpos.le (by positivity)
    have hfac : (μ (ball (0 : E) 1))⁻¹ * (μ (ball (0 : E) 1)) ^ (1 / q') =
        ENNReal.ofReal ((μ.real (ball (0 : E) 1)) ^ (-(1 / (q : ℝ)))) := by
      rw [← ofReal_measureReal, ← ENNReal.ofReal_inv_of_pos hpos, hpow,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), ← Real.rpow_neg_one, ← Real.rpow_add hpos,
        hinv_exp]
    have h1 : ∫⁻ y in ball x 1, ‖u y‖ₑ ∂μ ≤ eLpNorm u q μ * (μ (ball (0 : E) 1)) ^ (1 / q') :=
      calc ∫⁻ y in ball x 1, ‖u y‖ₑ ∂μ
          ≤ (∫⁻ y in ball x 1, ‖u y‖ₑ ^ (q : ℝ) ∂μ) ^ (1 / (q : ℝ)) *
              (μ (ball (0 : E) 1)) ^ (1 / q') := hhold
        _ ≤ eLpNorm u q μ * (μ (ball (0 : E) 1)) ^ (1 / q') := by
            gcongr
    calc (μ (ball (0 : E) 1))⁻¹ * ∫⁻ y in ball x 1, ‖u y‖ₑ ∂μ
        ≤ (μ (ball (0 : E) 1))⁻¹ * (eLpNorm u q μ * (μ (ball (0 : E) 1)) ^ (1 / q')) := by
          gcongr
      _ = ((μ (ball (0 : E) 1))⁻¹ * (μ (ball (0 : E) 1)) ^ (1 / q')) * eLpNorm u q μ := by ring
      _ = ENNReal.ofReal ((μ.real (ball (0 : E) 1)) ^ (-(1 / (q : ℝ)))) * eLpNorm u q μ := by
          rw [hfac]

/-- **Whole-space Morrey embedding (`W^{1,(q,p)}(E) ↪ L^∞(E)`):** for `finrank ℝ E < p` and
`1 ≤ q`, every `C¹` map `u : E → F` satisfies
`‖u x‖ₑ ≤ C * (eLpNorm u q μ + eLpNorm (fderiv ℝ u) p μ)` for all `x : E`, hence
`eLpNorm u ⊤ μ ≤ C * (eLpNorm u q μ + eLpNorm (fderiv ℝ u) p μ)`. -/
theorem exists_eLpNorm_top_le_add_fderiv_of_finrank_lt [CompleteSpace F] {p q : ℝ≥0}
    (hp : (finrank ℝ E : ℝ≥0) < p) (hq : 1 ≤ q) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {u : E → F}, ContDiff ℝ 1 u →
      (∀ x : E, ‖u x‖ₑ ≤ C * (eLpNorm u q μ + eLpNorm (fderiv ℝ u) p μ)) ∧
        eLpNorm u ⊤ μ ≤ C * (eLpNorm u q μ + eLpNorm (fderiv ℝ u) p μ) := by
  have hω_pos : 0 < μ.real (ball (0 : E) 1) := Metric.measureReal_ball_pos μ 0 one_pos
  set C_avg : ℝ := (μ.real (ball (0 : E) 1)) ^ (-(1 / (q : ℝ)))
  have hC_avg_pos : 0 < C_avg := Real.rpow_pos_of_pos hω_pos _
  set C_mor : ℝ :=
    ((1 : ℝ) ^ finrank ℝ E / finrank ℝ E) / μ.real (ball (0 : E) 1) *
      (finrank ℝ E * μ.real (ball (0 : E) 1) * ((p : ℝ) - 1) / ((p : ℝ) - finrank ℝ E)) ^
        (1 - 1 / (p : ℝ)) * (1 : ℝ) ^ (1 - finrank ℝ E / (p : ℝ))
  set C : ℝ≥0 := ⟨max C_avg C_mor, le_max_of_le_left hC_avg_pos.le⟩
  have hC_pos : 0 < C := lt_max_of_lt_left hC_avg_pos
  refine ⟨C, hC_pos, fun {u} hu ↦ ?_⟩
  have hpt (x : E) : ‖u x‖ₑ ≤ C * (eLpNorm u q μ + eLpNorm (fderiv ℝ u) p μ) := by
    have hball_ne : μ (ball x 1) ≠ 0 := (measure_ball_pos μ x one_pos).ne'
    have hmor := enorm_sub_setAverage_le_of_starConvex_of_finrank_lt (μ := μ) isOpen_ball
      hu.contDiffOn ((convex_ball x 1).starConvex (mem_ball_self one_pos))
      (fun y hy ↦ mem_closedBall.2 (mem_ball.1 hy).le) subset_rfl hball_ne hp
    have hball_eq : μ (ball x 1) = ENNReal.ofReal (μ.real (ball (0 : E) 1)) := by
      have hxx : μ (ball x 1) = μ (ball (0 : E) 1) := by
        simpa using (Measure.addHaar_ball_of_pos μ x one_pos).trans
          (Measure.addHaar_ball_of_pos μ 0 one_pos).symm
      rw [hxx, ← ofReal_measureReal measure_ball_lt_top.ne]
    have hmor' : ‖u x - ⨍ y in ball x 1, u y ∂μ‖ₑ ≤
        ENNReal.ofReal C_mor * eLpNorm (fderiv ℝ u) p μ := by
      refine hmor.trans ?_
      have heq_fac : ENNReal.ofReal ((1 : ℝ) ^ finrank ℝ E / finrank ℝ E) / μ (ball x 1) *
          ENNReal.ofReal ((finrank ℝ E * μ.real (ball (0 : E) 1) * ((p : ℝ) - 1) /
            ((p : ℝ) - finrank ℝ E)) ^ (1 - 1 / (p : ℝ)) *
              (1 : ℝ) ^ (1 - finrank ℝ E / (p : ℝ))) =
          ENNReal.ofReal C_mor := by
        have hK_nn : 0 ≤ (finrank ℝ E * μ.real (ball (0 : E) 1) * ((p : ℝ) - 1) /
            ((p : ℝ) - finrank ℝ E)) ^ (1 - 1 / (p : ℝ)) *
            (1 : ℝ) ^ (1 - finrank ℝ E / (p : ℝ)) := by
          rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn0 | hn_pos
          · simp only [hn0, Nat.cast_zero, zero_mul, zero_div, Real.one_rpow, mul_one]
            exact Real.rpow_nonneg le_rfl _
          · have h1n : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn_pos
            have hnp : (finrank ℝ E : ℝ) < p := by exact_mod_cast hp
            have hK : 0 ≤ (finrank ℝ E * μ.real (ball (0 : E) 1) * ((p : ℝ) - 1) /
                ((p : ℝ) - finrank ℝ E)) :=
              div_nonneg (mul_nonneg (mul_nonneg (by positivity) hω_pos.le) (by linarith))
                (by linarith)
            exact mul_nonneg (Real.rpow_nonneg hK _) (by positivity)
        rw [hball_eq, ← ENNReal.ofReal_div_of_pos hω_pos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [C_mor, mul_assoc]
      rw [heq_fac]
      have hres := eLpNorm_mono_measure (p := p) (fderiv ℝ u)
        (Measure.restrict_le_self (μ := μ) (s := ball x 1))
      gcongr
    have havg := enorm_setAverage_ball_le_eLpNorm (μ := μ) hq hu.continuous x
    have hC1 : ENNReal.ofReal C_avg ≤ (C : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top)]
      exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (le_max_left _ _))
    have hC2 : ENNReal.ofReal C_mor ≤ (C : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top)]
      exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (le_max_right _ _))
    calc ‖u x‖ₑ = ‖(u x - ⨍ y in ball x 1, u y ∂μ) + ⨍ y in ball x 1, u y ∂μ‖ₑ := by
          rw [sub_add_cancel]
      _ ≤ ‖u x - ⨍ y in ball x 1, u y ∂μ‖ₑ + ‖⨍ y in ball x 1, u y ∂μ‖ₑ :=
          eNorm_add_le _ _
      _ ≤ ENNReal.ofReal C_mor * eLpNorm (fderiv ℝ u) p μ +
            ENNReal.ofReal C_avg * eLpNorm u q μ := add_le_add hmor' havg
      _ ≤ (C : ℝ≥0∞) * eLpNorm (fderiv ℝ u) p μ + (C : ℝ≥0∞) * eLpNorm u q μ := by gcongr
      _ = (C : ℝ≥0∞) * (eLpNorm u q μ + eLpNorm (fderiv ℝ u) p μ) := by ring
  refine ⟨hpt, ?_⟩
  rw [eLpNorm_exponent_top hu.continuous.aestronglyMeasurable]
  exact essSup_le_of_ae_le _ (Eventually.of_forall hpt)

/-- Real-valued `.toReal` whole-space Morrey embedding for `finrank ℝ E < p`, `1 ≤ q`. -/
theorem exists_toReal_eLpNorm_top_le_add_fderiv_of_finrank_lt [CompleteSpace F] {p q : ℝ≥0}
    (hp : (finrank ℝ E : ℝ≥0) < p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → F}, ContDiff ℝ 1 u →
      MemLp u q μ → MemLp (fderiv ℝ u) p μ →
      MemLp u ⊤ μ ∧
        (∀ x : E, ‖u x‖ ≤ C * ((eLpNorm u q μ).toReal + (eLpNorm (fderiv ℝ u) p μ).toReal)) ∧
        (eLpNorm u ⊤ μ).toReal ≤
          C * ((eLpNorm u q μ).toReal + (eLpNorm (fderiv ℝ u) p μ).toReal) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eLpNorm_top_le_add_fderiv_of_finrank_lt (E := E) (F := F) (μ := μ) hp hq
  refine ⟨C, hC_pos, fun {u} hu huq hdup ↦ ?_⟩
  obtain ⟨hpt, htop⟩ := hC hu
  have hfin : (C : ℝ≥0∞) * (eLpNorm u q μ + eLpNorm (fderiv ℝ u) p μ) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨huq.eLpNorm_ne_top,
      hdup.eLpNorm_ne_top⟩)
  have hmem : MemLp u ⊤ μ := memLp_iff.2 (htop.trans_lt hfin.lt_top)
  refine ⟨hmem, fun x ↦ ?_, ?_⟩
  · have hx := ENNReal.toReal_mono hfin (hpt x)
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_add huq.eLpNorm_ne_top hdup.eLpNorm_ne_top] at hx
  · have hx := ENNReal.toReal_mono hfin htop
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_add huq.eLpNorm_ne_top hdup.eLpNorm_ne_top] at hx

end WholeSpaceMorrey

end PaperLib.Sobolev
