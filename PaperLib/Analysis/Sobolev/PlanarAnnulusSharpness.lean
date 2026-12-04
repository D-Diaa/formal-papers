/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.PlanarHomogeneousPoincare

import PaperLib.Analysis.Sobolev.PlanarAnnulusPoincare
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient

/-!
# Uniform Poincaré–Sobolev and Morrey Estimates on Annuli and Thin-Annulus Sharpness

This module establishes scale-invariant Poincaré–Sobolev ($r' = 2r/(2-r)$ for $1 < r < 2$) and
Morrey–Hölder ($1 - 2/q$ for $2 < q$) inequalities on open planar annuli
$A(x_0, r_1, R_1) \subseteq \mathbb{R}^2$ (`PaperLib.Analysis.Sobolev.Planar`) of bounded aspect
ratio $1 < c_0 \le R_1 / r_1 \le C_0$, together with quantitative thin-annulus degeneration lower
bounds as $R \to 1^+$ demonstrating sharpness of the lower aspect-ratio hypothesis. All definitions
and theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `PaperLib.Analysis.Sobolev.exists_openAnnulus_poincare_sobolev`: uniform $(r', r)$
  Poincaré–Sobolev inequality and $L^{r'}$ integrability on $A(x_0, r_1, R_1)$ for $1 < r < 2$ and
  $1 < c_0 \le R_1 / r_1 \le C_0$.
* `PaperLib.Analysis.Sobolev.exists_openAnnulus_morrey_of_unitSquare`: uniform Morrey–Hölder
  continuity bound on $A(x_0, r_1, R_1)$ for $2 < q$ and $1 < c_0 \le R_1 / r_1 \le C_0$ deduced
  from the reference Morrey–Hölder estimate on $Q(0, 1)$.
* `PaperLib.Analysis.Sobolev.thinAnnulus_morrey_constant_ge`: explicit lower bound
  $(1 + R)^{2/q} ((R^2 - 1) |B(0, 1)|)^{-1/q} \le C$ on any Morrey–Hölder constant $C$ on the
  thin annulus $A(0, 1, R)$ ($R > 1$, $q > 2$).
* `PaperLib.Analysis.Sobolev.not_poincare_sobolev_uniform_thin_annulus`: non-existence of a uniform
  $(r', r)$ Poincaré–Sobolev constant across all thin annuli $A(0, 1, R)$ as $R \to 1^+$.

## References

* V. Maz'ya, *Sobolev Spaces* (2011), Springer Berlin Heidelberg,
  DOI `10.1007/978-3-642-15564-2` (`mazya2011`).
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations* (1994),
  Springer New York, DOI `10.1007/978-1-4757-3866-7` (`galdi1994`).
* W. P. Ziemer, *Weakly Differentiable Functions* (1989), Springer New York,
  DOI `10.1007/978-1-4612-1015-3` (`ziemer1989`).
* G. Leoni, *A First Course in Sobolev Spaces* (2017), American Mathematical Society,
  DOI `10.1090/gsm/181` (`leoni2017`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.Sobolev

/-! ### Section 1: Sector Estimates, Overlap Disc Gluing, and Uniform Annulus Bounds -/

section AnnulusGluing

private theorem memLp_of_integrableOn_rpow {E : Set Planar} {p : ℝ} (hp : 0 < p)
    {f : Planar → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict E))
    (hf_int : IntegrableOn (fun x => |f x| ^ p) E volume) :
    MemLp f (ENNReal.ofReal p) (volume.restrict E) := by
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hf_meas,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp.le) ?_
  have hfin := hf_int.2.ne
  have heq : (fun x => ‖|f x| ^ p‖ₑ) = fun x => ‖f x‖ₑ ^ p := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) p),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hp.le, Real.eNorm_eq_ofReal_abs]
  rwa [heq] at hfin

private theorem add_rpow_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h1 : ((a + b) / 2) ^ p ≤ (a ^ p + b ^ p) / 2 := by
    have heq1 : (a + b) / 2 = 1 / 2 * a + 1 / 2 * b := by ring
    have heq2 : (a ^ p + b ^ p) / 2 = 1 / 2 * a ^ p + 1 / 2 * b ^ p := by ring
    rw [heq1, heq2]; exact hconv
  rw [Real.div_rpow (add_nonneg ha hb) (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have h2 : (a + b) ^ p ≤ 2 ^ p * ((a ^ p + b ^ p) / 2) :=
    ((div_le_iff₀ h2p).1 h1).trans_eq (mul_comm _ _)
  calc (a + b) ^ p ≤ 2 ^ p * ((a ^ p + b ^ p) / 2) := h2
    _ = (2 ^ p * 2 ^ (-1 : ℝ)) * (a ^ p + b ^ p) := by rw [Real.rpow_neg_one]; ring
    _ = 2 ^ (p - 1) * (a ^ p + b ^ p) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← sub_eq_add_neg]

private theorem sobolevConj2D_props {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    let r' := 2 * r / (2 - r)
    2 < r' ∧ 0 < r' ∧ 1 ≤ r' := by
  dsimp only
  have h2 : 2 < 2 * r / (2 - r) := by rw [lt_div_iff₀ (by linarith)]; linarith
  exact ⟨h2, by linarith, by linarith⟩

private theorem abs_setAverage_sub_le {E : Set Planar} (hEm : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (hEpos : 0 < volume.real E) {p : ℝ} (hp : 1 ≤ p)
    {h : Planar → ℝ} (hh_int : IntegrableOn (fun x => |h x| ^ p) E volume)
    (hh_meas : AEStronglyMeasurable h (volume.restrict E)) (c : ℝ) :
    |⨍ x in E, h x - c| ≤
      (volume.real E) ^ (-1 / p) * (∫ x in E, |h x - c| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hEb.measure_lt_top⟩
  have hsub_mem : MemLp (fun x => h x - c) (ENNReal.ofReal p) (volume.restrict E) :=
    (memLp_of_integrableOn_rpow hp0 hh_meas hh_int).sub (memLp_const c)
  have hsub_rpow_int : IntegrableOn (fun x => |h x - c| ^ p) E volume := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hp0.le] using
      hsub_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
  have hsub_abs_int : Integrable (fun x => |h x - c|) (volume.restrict E) :=
    (hsub_mem.mono_exponent (ENNReal.one_le_ofReal.2 hp)).integrable le_rfl |>.norm
  have havg_abs : |⨍ x in E, h x - c| ≤ ⨍ x in E, |h x - c| :=
    abs_integral_le_integral_abs
  have hI_nn : 0 ≤ ∫ x in E, |h x - c| ^ p :=
    setIntegral_nonneg hEm fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
  rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
  · rw [← hI0, Real.zero_rpow (ne_of_gt (one_div_pos.2 hp0)), mul_zero]
    have hae0 : (fun x => |h x - c| ^ p) =ᵐ[volume.restrict E] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) p)
        hsub_rpow_int).1 hI0.symm
    have havg0 : ⨍ x in E, |h x - c| = 0 := by
      rw [setAverage_eq]
      have hae_abs0 : (fun x => |h x - c|) =ᵐ[volume.restrict E] 0 := by
        filter_upwards [hae0] with x hx
        simp only [Pi.zero_apply] at hx ⊢
        by_contra hne0
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne0)) p).ne' hx
      rw [integral_eq_zero_of_ae hae_abs0, smul_zero]
    linarith
  · set B : ℝ := ((volume.real E)⁻¹ * ∫ x in E, |h x - c| ^ p) ^ (1 / p)
    have hB_pos : 0 < B := Real.rpow_pos_of_pos (mul_pos (inv_pos.2 hEpos) hIpos) _
    have hBp : B ^ p = (volume.real E)⁻¹ * ∫ x in E, |h x - c| ^ p := by
      dsimp [B]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have havg_le_B : ⨍ x in E, |h x - c| ≤ B := by
      rcases eq_or_lt_of_le hp with rfl | hp_gt1
      · simp only [Real.rpow_one] at hBp ⊢
        rw [setAverage_eq, smul_eq_mul, ← hBp]
      · have hw1 : 0 ≤ 1 / p := one_div_nonneg.2 hp0.le
        have hw2 : 0 ≤ 1 - 1 / p := sub_nonneg.2 ((div_le_one hp0).2 hp)
        have hconst_int : Integrable (fun _ : Planar => (1 - 1 / p) * B) (volume.restrict E) :=
          integrableOn_const (C := (1 - 1 / p) * B) (hs := hEb.measure_lt_top.ne)
        have hpt_young : ∀ x, |h x - c| ≤
            (1 / p) * (|h x - c| ^ p / B ^ (p - 1)) + (1 - 1 / p) * B := fun x => by
          have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
            (p₁ := |h x - c| ^ p / B ^ (p - 1)) (p₂ := B)
            (div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg hB_pos.le _))
            hB_pos.le (add_sub_cancel (1 / p) 1)
          have hlhs : (|h x - c| ^ p / B ^ (p - 1)) ^ (1 / p) * B ^ (1 - 1 / p) = |h x - c| := by
            rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg hB_pos.le _),
              ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
              ← Real.rpow_mul hB_pos.le, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hB_pos]
            have : 1 - 1 / p - (p - 1) * (1 / p) = 0 := by field_simp; ring
            rw [this, Real.rpow_zero, mul_one]
          rwa [hlhs] at hy
        have hint_young := setIntegral_mono_on hsub_abs_int
          (((hsub_rpow_int.div_const _).const_mul _).add hconst_int) hEm fun x _ => hpt_young x
        simp only [Pi.add_apply] at hint_young
        rw [integral_add ((hsub_rpow_int.div_const _).const_mul _) hconst_int,
          integral_const_mul, integral_div, setIntegral_const, smul_eq_mul] at hint_young
        rw [setAverage_eq, smul_eq_mul]
        have hB_simp : B ^ p / B ^ (p - 1) = B := by
          rw [← Real.rpow_sub hB_pos, sub_sub_self, Real.rpow_one]
        calc (volume.real E)⁻¹ * ∫ x in E, |h x - c|
            ≤ (volume.real E)⁻¹ * ((1 / p) * ((∫ x in E, |h x - c| ^ p) / B ^ (p - 1)) +
                volume.real E * ((1 - 1 / p) * B)) :=
              mul_le_mul_of_nonneg_left hint_young (inv_nonneg.2 hEpos.le)
          _ = (1 / p) * (((volume.real E)⁻¹ * ∫ x in E, |h x - c| ^ p) / B ^ (p - 1)) +
                ((volume.real E)⁻¹ * volume.real E) * ((1 - 1 / p) * B) := by ring
          _ = (1 / p) * B + (1 - 1 / p) * B := by
              rw [← hBp, hB_simp, inv_mul_cancel₀ hEpos.ne', one_mul]
          _ = B := by ring
    have hB_eq : B = (volume.real E) ^ (-1 / p) * (∫ x in E, |h x - c| ^ p) ^ (1 / p) := by
      dsimp [B]
      rw [Real.mul_rpow (inv_nonneg.2 hEpos.le) hI_nn, ← Real.rpow_neg_one,
        ← Real.rpow_mul hEpos.le, neg_one_mul, ← neg_div]
    linarith

private theorem rpow_integral_sub_setAverage_le_two_mul {E : Set Planar} (hEm : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (hEpos : 0 < volume.real E) {p : ℝ} (hp : 1 ≤ p)
    {h : Planar → ℝ} (hh_int : IntegrableOn (fun x => |h x| ^ p) E volume)
    (hh_meas : AEStronglyMeasurable h (volume.restrict E)) (c : ℝ) :
    (∫ x in E, |h x - ⨍ y in E, h y| ^ p) ^ (1 / p) ≤
      2 * (∫ x in E, |h x - c| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hEb.measure_lt_top⟩
  have hh_mem : MemLp h (ENNReal.ofReal p) (volume.restrict E) :=
    memLp_of_integrableOn_rpow hp0 hh_meas hh_int
  have hh_int1 : Integrable h (volume.restrict E) :=
    (hh_mem.mono_exponent (ENNReal.one_le_ofReal.2 hp)).integrable le_rfl
  have havg_sub : (⨍ y in E, h y) - c = ⨍ y in E, h y - c := by
    rw [setAverage_eq, setAverage_eq, integral_sub hh_int1 (integrable_const c),
      setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hEpos.ne', one_mul]
  have hm_bound := abs_setAverage_sub_le hEm hEb hEpos hp hh_int hh_meas c
  rw [← havg_sub] at hm_bound
  set m := ⨍ y in E, h y
  have hsub_rpow_int : IntegrableOn (fun x => |h x - c| ^ p) E volume := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hp0.le] using
      (hh_mem.sub (memLp_const c)).integrable_norm_rpow
        (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
  have hm_rpow_int : IntegrableOn (fun x => |h x - m| ^ p) E volume := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hp0.le] using
      (hh_mem.sub (memLp_const m)).integrable_norm_rpow
        (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
  have hpt : ∀ x, |h x - m| ^ p ≤ 2 ^ (p - 1) * (|h x - c| ^ p + |m - c| ^ p) := fun x => by
    have htri : |h x - m| ≤ |h x - c| + |m - c| := by
      have : h x - m = (h x - c) - (m - c) := by ring
      rw [this]; exact abs_sub _ _
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
      (add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hp)
  have hm_rpow : volume.real E * |m - c| ^ p ≤ ∫ x in E, |h x - c| ^ p := by
    have hp1 := Real.rpow_le_rpow (abs_nonneg _) hm_bound hp0.le
    have hI_nn : 0 ≤ ∫ x in E, |h x - c| ^ p :=
      setIntegral_nonneg hEm fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
    rw [Real.mul_rpow (Real.rpow_nonneg hEpos.le _) (Real.rpow_nonneg hI_nn _),
      ← Real.rpow_mul hEpos.le, ← Real.rpow_mul hI_nn,
      div_mul_cancel₀ (-1 : ℝ) hp0.ne', one_div_mul_cancel hp0.ne',
      Real.rpow_neg_one, Real.rpow_one] at hp1
    calc volume.real E * |m - c| ^ p
        ≤ volume.real E * ((volume.real E)⁻¹ * ∫ x in E, |h x - c| ^ p) :=
          mul_le_mul_of_nonneg_left hp1 hEpos.le
      _ = ∫ x in E, |h x - c| ^ p := by rw [← mul_assoc, mul_inv_cancel₀ hEpos.ne', one_mul]
  have hint_le : ∫ x in E, |h x - m| ^ p ≤ 2 ^ p * ∫ x in E, |h x - c| ^ p := by
    have hconst_int : IntegrableOn (fun _ : Planar => |m - c| ^ p) E volume :=
      integrableOn_const (C := |m - c| ^ p) (hs := hEb.measure_lt_top.ne)
    calc ∫ x in E, |h x - m| ^ p
        ≤ ∫ x in E, 2 ^ (p - 1) * (|h x - c| ^ p + |m - c| ^ p) :=
          setIntegral_mono_on hm_rpow_int ((hsub_rpow_int.add hconst_int).const_mul _)
            hEm fun x _ => hpt x
      _ = 2 ^ (p - 1) * ((∫ x in E, |h x - c| ^ p) + volume.real E * |m - c| ^ p) := by
          rw [integral_const_mul, integral_add hsub_rpow_int hconst_int, setIntegral_const,
            smul_eq_mul]
      _ ≤ 2 ^ (p - 1) * ((∫ x in E, |h x - c| ^ p) + ∫ x in E, |h x - c| ^ p) := by gcongr
      _ = 2 ^ p * ∫ x in E, |h x - c| ^ p := by
          have : 2 ^ (p - 1) * (2 : ℝ) = 2 ^ p := by
            (conv_lhs => arg 2; rw [← Real.rpow_one (2 : ℝ)])
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
          linear_combination (∫ x in E, |h x - c| ^ p) * this
  calc (∫ x in E, |h x - m| ^ p) ^ (1 / p)
      ≤ (2 ^ p * ∫ x in E, |h x - c| ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (setIntegral_nonneg hEm fun _ _ => Real.rpow_nonneg (abs_nonneg _) p)
          hint_le (one_div_nonneg.2 hp0.le)
    _ = 2 * (∫ x in E, |h x - c| ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity)
          (setIntegral_nonneg hEm fun _ _ => Real.rpow_nonneg (abs_nonneg _) p),
          ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one]

private theorem rpow_integral_sub_setAverage_of_const {E : Set Planar} (hEm : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (hEpos : 0 < volume.real E) {p : ℝ} (hp : 1 ≤ p)
    {h : Planar → ℝ} (hh_meas : AEStronglyMeasurable h (volume.restrict E))
    {c : ℝ} (hsub_int : IntegrableOn (fun x => |h x - c| ^ p) E volume) :
    let m := ⨍ y in E, h y
    IntegrableOn (fun x => |h x - m| ^ p) E volume ∧
    (∫ x in E, |h x - m| ^ p) ^ (1 / p) ≤ 2 * (∫ x in E, |h x - c| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hEb.measure_lt_top⟩
  have hh_mem : MemLp h (ENNReal.ofReal p) (volume.restrict E) := by
    have h1 : MemLp (fun x => h x - c) (ENNReal.ofReal p) (volume.restrict E) :=
      memLp_of_integrableOn_rpow hp0 (hh_meas.sub aestronglyMeasurable_const) hsub_int
    convert h1.add (memLp_const c) using 1
    ext x; simp only [Pi.add_apply]; ring
  have hh_rpow : IntegrableOn (fun x => |h x| ^ p) E volume := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hp0.le] using
      hh_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
  dsimp only
  set m := ⨍ y in E, h y
  refine ⟨?_, rpow_integral_sub_setAverage_le_two_mul hEm hEb hEpos hp hh_rpow hh_meas c⟩
  simpa [IntegrableOn, ENNReal.toReal_ofReal hp0.le] using
    (hh_mem.sub (memLp_const m)).integrable_norm_rpow
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top

private theorem exists_sector₀_poincare_sobolev {r c₀ C₀ : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) :
    ∃ C > 0, ∀ {ρ : ℝ}, c₀ ≤ ρ → ρ ≤ C₀ → ∀ (F : Planar → ℝ),
      InHomogeneousW1q (annulusSector₀ ρ) r F →
      let r' := 2 * r / (2 - r)
      let m := ⨍ w in (annulusSector₀ ρ : Set Planar), F w
      IntegrableOn (fun w => |F w - m| ^ r') (annulusSector₀ ρ : Set Planar) volume ∧
      (∫ w in (annulusSector₀ ρ : Set Planar), |F w - m| ^ r') ^ (1 / r') ≤
        C * homogeneousW1qSeminorm (annulusSector₀ ρ) r F := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr1' : 1 ≤ r := hr1.le
  have hC₀_pos : 0 < C₀ := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  set r' : ℝ := 2 * r / (2 - r)
  obtain ⟨hr'2, hr'0, hr'1⟩ := sobolevConj2D_props hr1 hr2
  obtain ⟨C_sq, hC_sq0, hC_sq⟩ := exists_unitSquare_poincare_sobolev hr1 hr2
  let K_jac : ℝ := C₀ ^ 2 * (2 * Real.pi / 3)
  let K_pull : ℝ := (C₀ * (1 + 2 * Real.pi / 3)) * ((c₀ - 1) * (2 * Real.pi / 3)) ^ (-1 / r)
  have hK_jac : 0 < K_jac := by positivity
  have hK_pull : 0 < K_pull := by positivity
  refine ⟨2 * K_jac ^ (1 / r') * C_sq * K_pull, by positivity, fun {ρ} hρ1 hρ2 F hF => ?_⟩
  dsimp only
  obtain ⟨hF_sq, hsem_sq⟩ := inHomogeneousW1q_comp_polarChart hc₀ hρ1 hρ2 hr1' hF
  set m₀ : ℝ := ⨍ z in (openSquare 0 1 : Set Planar), F (polarChart ρ z)
  have hint_sq_int : IntegrableOn (fun z => |F (polarChart ρ z) - m₀| ^ r')
      (openSquare 0 1 : Set Planar) volume :=
    integrableOn_rpow_sub_of_inHomogeneousW1q_unitSquare hr1 hr2 hF_sq
  have hint_sq_le := hC_sq (fun z => F (polarChart ρ z)) hF_sq
  dsimp only at hint_sq_le
  have hlin := lintegral_polarChart_le hc₀ hρ1 hρ2
    (fun w => ENNReal.ofReal (|F w - m₀| ^ r'))
  have hsq_fin : (∫⁻ z in (openSquare 0 1 : Set Planar),
      ENNReal.ofReal (|F (polarChart ρ z) - m₀| ^ r')) ≠ ⊤ := by
    simpa [IntegrableOn, HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r')] using hint_sq_int.2.ne
  have hae_m_sec : AEStronglyMeasurable (fun w => |F w - m₀| ^ r')
      (volume.restrict (annulusSector₀ ρ : Set Planar)) :=
    (((hF.continuousOn.sub continuousOn_const).aestronglyMeasurable
      (annulusSector₀ ρ).isOpen.measurableSet).norm.aemeasurable.pow_const r').aestronglyMeasurable
  have hint_m₀_int : IntegrableOn (fun w => |F w - m₀| ^ r')
      (annulusSector₀ ρ : Set Planar) volume :=
    ⟨hae_m_sec, by
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r')] using
        hlin.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsq_fin.lt_top)⟩
  have hint_m₀_le : ∫ w in (annulusSector₀ ρ : Set Planar), |F w - m₀| ^ r' ≤
      K_jac * ∫ z in (openSquare 0 1 : Set Planar), |F (polarChart ρ z) - m₀| ^ r' := by
    rw [← integral_const_mul,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) r')
        hae_m_sec,
      integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun _ => mul_nonneg hK_jac.le (Real.rpow_nonneg (abs_nonneg _) r'))
        (hint_sq_int.1.const_mul K_jac)]
    simp_rw [ENNReal.ofReal_mul hK_jac.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsq_fin) hlin
  have hrpow_m₀ : (∫ w in (annulusSector₀ ρ : Set Planar), |F w - m₀| ^ r') ^ (1 / r') ≤
      K_jac ^ (1 / r') * C_sq * K_pull *
        homogeneousW1qSeminorm (annulusSector₀ ρ) r F := by
    calc (∫ w in (annulusSector₀ ρ : Set Planar), |F w - m₀| ^ r') ^ (1 / r')
        ≤ (K_jac * ∫ z in (openSquare 0 1 : Set Planar),
            |F (polarChart ρ z) - m₀| ^ r') ^ (1 / r') :=
          Real.rpow_le_rpow
            (setIntegral_nonneg (annulusSector₀ ρ).isOpen.measurableSet fun _ _ =>
              Real.rpow_nonneg (abs_nonneg _) r')
            hint_m₀_le (one_div_nonneg.2 hr'0.le)
      _ = K_jac ^ (1 / r') *
            (∫ z in (openSquare 0 1 : Set Planar), |F (polarChart ρ z) - m₀| ^ r') ^ (1 / r') :=
          Real.mul_rpow hK_jac.le
            (setIntegral_nonneg (openSquare 0 1).isOpen.measurableSet fun _ _ =>
              Real.rpow_nonneg (abs_nonneg _) r')
      _ ≤ K_jac ^ (1 / r') *
            (C_sq * homogeneousW1qSeminorm (openSquare 0 1) r
              (fun z => F (polarChart ρ z))) :=
          mul_le_mul_of_nonneg_left hint_sq_le (Real.rpow_nonneg hK_jac.le _)
      _ ≤ K_jac ^ (1 / r') *
            (C_sq * (K_pull * homogeneousW1qSeminorm (annulusSector₀ ρ) r F)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsem_sq hC_sq0.le) (Real.rpow_nonneg hK_jac.le _)
      _ = K_jac ^ (1 / r') * C_sq * K_pull *
            homogeneousW1qSeminorm (annulusSector₀ ρ) r F := by ring
  have hsec_b : Bornology.IsBounded (annulusSector₀ ρ : Set Planar) :=
    (isBounded_openAnnulus 0 1 ρ).subset
      fun _ hz => annulusSectorQuad_le_openAnnulus (ρ := ρ) 0 (mem_annulusSectorQuad_iff.2 hz)
  have hsec_ne : (annulusSector₀ ρ : Set Planar).Nonempty := by
    refine ⟨annulusOverlapCenter ρ, ?_⟩
    have hmem := mem_annulusSectorQuad_iff.1 (annulusOverlapBall_le_left hc₀ hρ1 0
      (Metric.mem_ball_self (by linarith [hc₀])))
    rwa [(rotQuad 0).symm_apply_apply] at hmem
  have hsec_vol : 0 < volume.real (annulusSector₀ ρ : Set Planar) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨(annulusSector₀ ρ).isOpen.measure_pos volume hsec_ne, hsec_b.measure_lt_top⟩
  obtain ⟨hint_m, hbound_m⟩ := rpow_integral_sub_setAverage_of_const
    (annulusSector₀ ρ).isOpen.measurableSet hsec_b hsec_vol hr'1
    (hF.continuousOn.aestronglyMeasurable (annulusSector₀ ρ).isOpen.measurableSet) hint_m₀_int
  refine ⟨hint_m, hbound_m.trans ?_⟩
  calc 2 * (∫ w in (annulusSector₀ ρ : Set Planar), |F w - m₀| ^ r') ^ (1 / r')
      ≤ 2 * (K_jac ^ (1 / r') * C_sq * K_pull *
          homogeneousW1qSeminorm (annulusSector₀ ρ) r F) :=
        mul_le_mul_of_nonneg_left hrpow_m₀ (by norm_num)
    _ = _ := by ring

private theorem exists_sector₀_morrey_of_unitSquare {q c₀ C₀ C_sq : ℝ}
    (hq : 2 < q) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) (hC_sq0 : 0 < C_sq)
    (hC_sq : ∀ (F : Planar → ℝ),
      InHomogeneousW1q (openSquare 0 1) q F →
      ∀ x ∈ openSquare 0 1, ∀ y ∈ openSquare 0 1,
        |F x - F y| ≤ C_sq * dist x y ^ (1 - 2 / q) *
          homogeneousW1qSeminorm (openSquare 0 1) q F) :
    ∃ C > 0, ∀ {ρ : ℝ}, c₀ ≤ ρ → ρ ≤ C₀ → ∀ (F : Planar → ℝ),
      InHomogeneousW1q (annulusSector₀ ρ) q F →
      ∀ w₁ ∈ annulusSector₀ ρ, ∀ w₂ ∈ annulusSector₀ ρ,
        |F w₁ - F w₂| ≤ C * dist w₁ w₂ ^ (1 - 2 / q) *
          homogeneousW1qSeminorm (annulusSector₀ ρ) q F := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hexp_nn : 0 ≤ 1 - 2 / q := by rw [sub_nonneg, div_le_one hq0]; linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  let L_inv : ℝ := 1 / (c₀ - 1) + 12 * C₀ / Real.pi
  let K_pull : ℝ := (C₀ * (1 + 2 * Real.pi / 3)) * ((c₀ - 1) * (2 * Real.pi / 3)) ^ (-1 / q)
  have hL_inv : 0 < L_inv := by positivity
  have hK_pull : 0 < K_pull := by positivity
  refine ⟨C_sq * L_inv ^ (1 - 2 / q) * K_pull, by positivity,
    fun {ρ} hρ1 hρ2 F hF w₁ hw₁ w₂ hw₂ => ?_⟩
  have hρ_gt1 : 1 < ρ := hc₀.trans_le hρ1
  obtain ⟨hF_sq, hsem_sq⟩ := inHomogeneousW1q_comp_polarChart hc₀ hρ1 hρ2 hq1 hF
  have hz₁ : polarInv ρ w₁ ∈ openSquare 0 1 := polarInv_mapsTo hρ_gt1 hw₁
  have hz₂ : polarInv ρ w₂ ∈ openSquare 0 1 := polarInv_mapsTo hρ_gt1 hw₂
  have hb := hC_sq (fun z => F (polarChart ρ z)) hF_sq (polarInv ρ w₁) hz₁ (polarInv ρ w₂) hz₂
  rw [polarChart_polarInv hρ_gt1 hw₁, polarChart_polarInv hρ_gt1 hw₂] at hb
  have hdist : dist (polarInv ρ w₁) (polarInv ρ w₂) ^ (1 - 2 / q) ≤
      L_inv ^ (1 - 2 / q) * dist w₁ w₂ ^ (1 - 2 / q) := by
    rw [← Real.mul_rpow hL_inv.le dist_nonneg]
    exact Real.rpow_le_rpow dist_nonneg (dist_polarInv_le hc₀ hρ1 hρ2 hw₁ hw₂) hexp_nn
  have hsem_nn : 0 ≤ homogeneousW1qSeminorm (openSquare 0 1) q
      (fun z => F (polarChart ρ z)) :=
    homogeneousW1qSeminorm_nonneg _ _ _
  calc |F w₁ - F w₂|
      ≤ C_sq * dist (polarInv ρ w₁) (polarInv ρ w₂) ^ (1 - 2 / q) *
          homogeneousW1qSeminorm (openSquare 0 1) q (fun z => F (polarChart ρ z)) := hb
    _ ≤ C_sq * (L_inv ^ (1 - 2 / q) * dist w₁ w₂ ^ (1 - 2 / q)) *
          (K_pull * homogeneousW1qSeminorm (annulusSector₀ ρ) q F) := by
        gcongr
    _ = (C_sq * L_inv ^ (1 - 2 / q) * K_pull) * dist w₁ w₂ ^ (1 - 2 / q) *
          homogeneousW1qSeminorm (annulusSector₀ ρ) q F := by ring

private theorem measurePreserving_rotQuad_local (ρ : ℝ) (k : Fin 4) :
    MeasurePreserving (rotQuad k)
      (volume.restrict (annulusSector₀ ρ : Set Planar))
      (volume.restrict (annulusSectorQuad ρ k : Set Planar)) := by
  have hmp0 := (rotQuad k).measurePreserving
  refine ⟨(rotQuad k).continuous.measurable, ?_⟩
  ext A hA
  have hpre : (rotQuad k) ⁻¹' A ∩ (annulusSector₀ ρ : Set Planar) =
      (rotQuad k) ⁻¹' (A ∩ (annulusSectorQuad ρ k : Set Planar)) := by
    ext z; simp [mem_annulusSectorQuad_iff]
  rw [Measure.map_apply (rotQuad k).continuous.measurable hA,
    Measure.restrict_apply ((rotQuad k).continuous.measurable hA),
    Measure.restrict_apply hA, hpre,
    ← Measure.map_apply (rotQuad k).continuous.measurable
      (hA.inter (annulusSectorQuad ρ k).isOpen.measurableSet),
    hmp0.map_eq]

private theorem exists_sectorQuad_poincare_sobolev {r c₀ C₀ : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) :
    ∃ C > 0, ∀ (k : Fin 4) {ρ : ℝ}, c₀ ≤ ρ → ρ ≤ C₀ → ∀ (F : Planar → ℝ),
      InHomogeneousW1q (annulusSectorQuad ρ k) r F →
      let r' := 2 * r / (2 - r)
      let m := ⨍ w in (annulusSectorQuad ρ k : Set Planar), F w
      IntegrableOn (fun w => |F w - m| ^ r') (annulusSectorQuad ρ k : Set Planar) volume ∧
      (∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m| ^ r') ^ (1 / r') ≤
        C * homogeneousW1qSeminorm (annulusSectorQuad ρ k) r F := by
  obtain ⟨C, hC0, hC⟩ := exists_sector₀_poincare_sobolev hr1 hr2 hc₀ hC₀
  refine ⟨C, hC0, fun k {ρ} hρ1 hρ2 F hF => ?_⟩
  dsimp only
  obtain ⟨hF₀, hsem₀⟩ := inHomogeneousW1q_comp_rotQuad k hF
  have hmp := measurePreserving_rotQuad_local ρ k
  have hemb := (rotQuad k).toHomeomorph.isOpenEmbedding.measurableEmbedding
  have hm_eq : ⨍ z in (annulusSector₀ ρ : Set Planar), F (rotQuad k z) =
      ⨍ w in (annulusSectorQuad ρ k : Set Planar), F w := by
    rw [setAverage_eq, setAverage_eq, hmp.integral_comp hemb F]
    congr 2
    have hvol := congrArg (fun m : Measure Planar => (m Set.univ).toReal) hmp.map_eq
    simpa [Measure.real, Measure.restrict_apply_univ,
      Measure.map_apply (rotQuad k).continuous.measurable MeasurableSet.univ] using hvol
  set r' := 2 * r / (2 - r)
  set m := ⨍ w in (annulusSectorQuad ρ k : Set Planar), F w
  obtain ⟨hint0, hb0⟩ := hC hρ1 hρ2 (fun z => F (rotQuad k z)) hF₀
  rw [hm_eq] at hint0 hb0
  rw [hsem₀] at hb0
  have hint_pre : IntegrableOn ((fun w => |F w - m| ^ r') ∘ rotQuad k)
      ((rotQuad k) ⁻¹' (annulusSectorQuad ρ k : Set Planar))
      (volume.restrict (annulusSector₀ ρ : Set Planar)) := by
    have hpre : (rotQuad k) ⁻¹' (annulusSectorQuad ρ k : Set Planar) =
        (annulusSector₀ ρ : Set Planar) := by
      ext z; simp [mem_annulusSectorQuad_iff]
    rw [hpre]; dsimp only [IntegrableOn]; rwa [Measure.restrict_restrict_of_subset subset_rfl]
  have hint_back := (hmp.integrableOn_comp_preimage hemb).1 hint_pre
  dsimp only [IntegrableOn] at hint_back
  rw [Measure.restrict_restrict_of_subset subset_rfl] at hint_back
  refine ⟨hint_back, ?_⟩
  rw [← hmp.integral_comp hemb (fun w => |F w - m| ^ r')]
  exact hb0

private theorem exists_sectorQuad_morrey_of_unitSquare {q c₀ C₀ C_sq : ℝ}
    (hq : 2 < q) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) (hC_sq0 : 0 < C_sq)
    (hC_sq : ∀ (F : Planar → ℝ),
      InHomogeneousW1q (openSquare 0 1) q F →
      ∀ x ∈ openSquare 0 1, ∀ y ∈ openSquare 0 1,
        |F x - F y| ≤ C_sq * dist x y ^ (1 - 2 / q) *
          homogeneousW1qSeminorm (openSquare 0 1) q F) :
    ∃ C > 0, ∀ (k : Fin 4) {ρ : ℝ}, c₀ ≤ ρ → ρ ≤ C₀ → ∀ (F : Planar → ℝ),
      InHomogeneousW1q (annulusSectorQuad ρ k) q F →
      ∀ w₁ ∈ annulusSectorQuad ρ k, ∀ w₂ ∈ annulusSectorQuad ρ k,
        |F w₁ - F w₂| ≤ C * dist w₁ w₂ ^ (1 - 2 / q) *
          homogeneousW1qSeminorm (annulusSectorQuad ρ k) q F := by
  obtain ⟨C, hC0, hC⟩ := exists_sector₀_morrey_of_unitSquare hq hc₀ hC₀ hC_sq0 hC_sq
  refine ⟨C, hC0, fun k {ρ} hρ1 hρ2 F hF w₁ hw₁ w₂ hw₂ => ?_⟩
  obtain ⟨hF₀, hsem₀⟩ := inHomogeneousW1q_comp_rotQuad k hF
  rw [mem_annulusSectorQuad_iff] at hw₁ hw₂
  have hb := hC hρ1 hρ2 (fun z => F (rotQuad k z)) hF₀ ((rotQuad k).symm w₁) hw₁
    ((rotQuad k).symm w₂) hw₂
  have hdist : dist ((rotQuad k).symm w₁) ((rotQuad k).symm w₂) = dist w₁ w₂ := by
    simp only [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [(rotQuad k).apply_symm_apply, (rotQuad k).apply_symm_apply, hsem₀, hdist] at hb
  exact hb

private theorem homogeneousW1qSeminorm_mono {Ω₁ Ω₂ : Opens Planar} (hΩ : Ω₁ ≤ Ω₂)
    {q : ℝ} {F : Planar → ℝ} (hF : InHomogeneousW1q Ω₂ q F) :
    homogeneousW1qSeminorm Ω₁ q F ≤
      homogeneousW1qSeminorm Ω₂ q F := by
  obtain ⟨hq, hc, g, hg_mem, hu⟩ := hF
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hfact : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq⟩
  have hF₁ : InHomogeneousW1q Ω₁ q F :=
    ⟨hq, hc.mono hΩ, g, hg_mem.mono_measure (Measure.restrict_mono hΩ le_rfl),
      fun U hUΩ₁ hUb => hu U (hUΩ₁.trans hΩ) hUb⟩
  rw [homogeneousW1qSeminorm_eq_of_ae_eq hF₁ (g := g)
      fun U hUΩ₁ hUb => ⟨hfact, hu U (hUΩ₁.trans hΩ) hUb⟩,
    homogeneousW1qSeminorm_eq_of_ae_eq ⟨hq, hc, g, hg_mem, hu⟩ (g := g)
      fun U hUΩ₂ hUb => ⟨hfact, hu U hUΩ₂ hUb⟩]
  have hg_int : IntegrableOn (fun x => ‖g x‖ ^ q) (Ω₂ : Set Planar) volume := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hq0.le] using
      hg_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
  exact Real.rpow_le_rpow
    (setIntegral_nonneg Ω₁.isOpen.measurableSet fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)
    (setIntegral_mono_set hg_int (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) q)
      (SetLike.coe_subset_coe.mpr hΩ).eventuallySubset)
    (one_div_nonneg.2 hq0.le)

private theorem volume_real_ball_pos {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball (0 : Planar) r) := by
  rw [Measure.real, ENNReal.toReal_pos_iff]
  exact ⟨Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr⟩,
    Metric.isBounded_ball.measure_lt_top⟩

private theorem exists_normAnnulus_poincare_sobolev {r c₀ C₀ : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) :
    ∃ C > 0, ∀ {ρ : ℝ}, c₀ ≤ ρ → ρ ≤ C₀ → ∀ (F : Planar → ℝ),
      InHomogeneousW1q (openAnnulus (0 : Planar) 1 ρ) r F →
      let r' := 2 * r / (2 - r)
      let m := ⨍ w in (openAnnulus (0 : Planar) 1 ρ : Set Planar), F w
      IntegrableOn (fun w => |F w - m| ^ r') (openAnnulus (0 : Planar) 1 ρ : Set Planar) volume ∧
      (∫ w in (openAnnulus (0 : Planar) 1 ρ : Set Planar), |F w - m| ^ r') ^ (1 / r') ≤
        C * homogeneousW1qSeminorm (openAnnulus (0 : Planar) 1 ρ) r F := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  set r' : ℝ := 2 * r / (2 - r)
  obtain ⟨hr'2, hr'0, hr'1⟩ := sobolevConj2D_props hr1 hr2
  have htr' : (ENNReal.ofReal r').toReal = r' := ENNReal.toReal_ofReal hr'0.le
  obtain ⟨C_sec, hC_sec0, hC_sec⟩ := exists_sectorQuad_poincare_sobolev hr1 hr2 hc₀ hC₀
  let δ_ov : ℝ := (c₀ - 1) / 16
  have hδ_ov : 0 < δ_ov := by dsimp [δ_ov]; linarith
  let v_ov : ℝ := volume.real (Metric.ball (0 : Planar) δ_ov)
  have hv_ov : 0 < v_ov := volume_real_ball_pos hδ_ov
  let V_max : ℝ := volume.real (Metric.ball (0 : Planar) C₀)
  have hV_max : 0 < V_max := volume_real_ball_pos (by linarith)
  let C_step : ℝ := 2 * v_ov ^ (-1 / r') * C_sec
  let C_mean : ℝ := 3 * C_step
  let C_piece : ℝ := 2 ^ (r' - 1) * (C_sec ^ r' + V_max * C_mean ^ r')
  let C_tot : ℝ := 2 * (4 * C_piece) ^ (1 / r')
  refine ⟨C_tot, by positivity, fun {ρ} hρ1 hρ2 F hF => ?_⟩
  dsimp only
  let A := openAnnulus (0 : Planar) 1 ρ
  have hA_b : Bornology.IsBounded (A : Set Planar) := isBounded_openAnnulus 0 1 ρ
  have hA_ne : (A : Set Planar).Nonempty := by
    have hρ_gt1 : 1 < ρ := hc₀.trans_le hρ1
    refine ⟨((1 + ρ) / 2) • EuclideanSpace.single 0 1, ?_⟩
    have hnorm : ‖((1 + ρ) / 2) • (EuclideanSpace.single 0 1 : Planar)‖ = (1 + ρ) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), PiLp.norm_single]; simp
    simp only [A, SetLike.mem_coe, mem_openAnnulus_iff, sub_zero, hnorm]
    constructor <;> linarith
  have hA_vol : 0 < volume.real (A : Set Planar) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨A.isOpen.measure_pos volume hA_ne, hA_b.measure_lt_top⟩
  let semA := homogeneousW1qSeminorm A r F
  have hsemA_nn : 0 ≤ semA := homogeneousW1qSeminorm_nonneg A r F
  have hCstep_nn : 0 ≤ C_step * semA := by positivity
  have hsec_data : ∀ k : Fin 4,
      let m_k := ⨍ w in (annulusSectorQuad ρ k : Set Planar), F w
      IntegrableOn (fun w => |F w - m_k| ^ r') (annulusSectorQuad ρ k : Set Planar) volume ∧
      (∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m_k| ^ r') ^ (1 / r') ≤
        C_sec * semA := by
    intro k
    have hk_le : annulusSectorQuad ρ k ≤ A := annulusSectorQuad_le_openAnnulus k
    obtain ⟨hint, hb⟩ := hC_sec k hρ1 hρ2 F (hF.mono hk_le)
    refine ⟨hint, hb.trans (mul_le_mul_of_nonneg_left ?_ hC_sec0.le)⟩
    exact homogeneousW1qSeminorm_mono hk_le hF
  have hsec_F_rpow : ∀ k : Fin 4,
      IntegrableOn (fun w => |F w| ^ r') (annulusSectorQuad ρ k : Set Planar) volume := by
    intro k
    have hk_le : annulusSectorQuad ρ k ≤ A := annulusSectorQuad_le_openAnnulus k
    have hk_b : Bornology.IsBounded (annulusSectorQuad ρ k : Set Planar) := hA_b.subset hk_le
    have hfin_k : IsFiniteMeasure (volume.restrict (annulusSectorQuad ρ k : Set Planar)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hk_b.measure_lt_top⟩
    set m_k := ⨍ w in (annulusSectorQuad ρ k : Set Planar), F w
    have hsub_mem : MemLp (fun w => F w - m_k) (ENNReal.ofReal r')
        (volume.restrict (annulusSectorQuad ρ k : Set Planar)) :=
      memLp_of_integrableOn_rpow hr'0
        (((hF.continuousOn.mono hk_le).aestronglyMeasurable
          (annulusSectorQuad ρ k).isOpen.measurableSet).sub aestronglyMeasurable_const)
        (hsec_data k).1
    have hF_mem : MemLp F (ENNReal.ofReal r')
        (volume.restrict (annulusSectorQuad ρ k : Set Planar)) := by
      convert hsub_mem.add (memLp_const m_k) using 1
      ext w; simp only [Pi.add_apply]; ring
    simpa [IntegrableOn, htr'] using
      hF_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr'0).ne' ENNReal.ofReal_ne_top
  have hstep : ∀ k : Fin 4,
      |(⨍ w in (annulusSectorQuad ρ k : Set Planar), F w) -
       (⨍ w in (annulusSectorQuad ρ (k + 1) : Set Planar), F w)| ≤ C_step * semA := by
    intro k
    let B := annulusOverlapBall ρ c₀ k
    have hBl : B ≤ annulusSectorQuad ρ k := annulusOverlapBall_le_left hc₀ hρ1 k
    have hBr : B ≤ annulusSectorQuad ρ (k + 1) := annulusOverlapBall_le_right hc₀ hρ1 k
    have hBb : Bornology.IsBounded (B : Set Planar) :=
      (hA_b.subset (annulusSectorQuad_le_openAnnulus k)).subset hBl
    have hBvol : volume.real (B : Set Planar) = v_ov := volume_real_annulusOverlapBall ρ c₀ k
    have hBpos : 0 < volume.real (B : Set Planar) := hBvol.symm ▸ hv_ov
    have hfin_B : IsFiniteMeasure (volume.restrict (B : Set Planar)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hBb.measure_lt_top⟩
    have hF_B_rpow : IntegrableOn (fun w => |F w| ^ r') (B : Set Planar) volume :=
      (hsec_F_rpow k).mono_set hBl
    have hF_B_meas : AEStronglyMeasurable F (volume.restrict (B : Set Planar)) :=
      (hF.continuousOn.mono (hBl.trans (annulusSectorQuad_le_openAnnulus k))).aestronglyMeasurable
        B.isOpen.measurableSet
    have hF_B_int1 : Integrable F (volume.restrict (B : Set Planar)) := by
      have hmem : MemLp F (ENNReal.ofReal r') (volume.restrict (B : Set Planar)) :=
        memLp_of_integrableOn_rpow hr'0 hF_B_meas hF_B_rpow
      exact (hmem.mono_exponent (ENNReal.one_le_ofReal.2 hr'1)).integrable le_rfl
    set m_k := ⨍ w in (annulusSectorQuad ρ k : Set Planar), F w
    set m_k1 := ⨍ w in (annulusSectorQuad ρ (k + 1) : Set Planar), F w
    have havg_eq : m_k - m_k1 =
        (⨍ w in (B : Set Planar), F w - m_k1) - (⨍ w in (B : Set Planar), F w - m_k) := by
      have h1 : ⨍ w in (B : Set Planar), F w - m_k1 = (⨍ w in (B : Set Planar), F w) - m_k1 := by
        rw [setAverage_eq, setAverage_eq, integral_sub hF_B_int1 (integrable_const m_k1),
          setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul]
      have h2 : ⨍ w in (B : Set Planar), F w - m_k = (⨍ w in (B : Set Planar), F w) - m_k := by
        rw [setAverage_eq, setAverage_eq, integral_sub hF_B_int1 (integrable_const m_k),
          setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul]
      rw [h1, h2]; ring
    have hb1 := abs_setAverage_sub_le B.isOpen.measurableSet hBb hBpos hr'1 hF_B_rpow hF_B_meas m_k1
    have hb2 := abs_setAverage_sub_le B.isOpen.measurableSet hBb hBpos hr'1 hF_B_rpow hF_B_meas m_k
    rw [hBvol] at hb1 hb2
    have hmono1 : (∫ w in (B : Set Planar), |F w - m_k1| ^ r') ^ (1 / r') ≤ C_sec * semA := by
      have h1 : ∫ w in (B : Set Planar), |F w - m_k1| ^ r' ≤
          ∫ w in (annulusSectorQuad ρ (k + 1) : Set Planar), |F w - m_k1| ^ r' :=
        setIntegral_mono_set (hsec_data (k + 1)).1
          (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) r')
          (SetLike.coe_subset_coe.mpr hBr).eventuallySubset
      exact (Real.rpow_le_rpow
        (setIntegral_nonneg B.isOpen.measurableSet fun _ _ => Real.rpow_nonneg (abs_nonneg _) r')
        h1 (one_div_nonneg.2 hr'0.le)).trans (hsec_data (k + 1)).2
    have hmono2 : (∫ w in (B : Set Planar), |F w - m_k| ^ r') ^ (1 / r') ≤ C_sec * semA := by
      have h1 : ∫ w in (B : Set Planar), |F w - m_k| ^ r' ≤
          ∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m_k| ^ r' :=
        setIntegral_mono_set (hsec_data k).1
          (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) r')
          (SetLike.coe_subset_coe.mpr hBl).eventuallySubset
      exact (Real.rpow_le_rpow
        (setIntegral_nonneg B.isOpen.measurableSet fun _ _ => Real.rpow_nonneg (abs_nonneg _) r')
        h1 (one_div_nonneg.2 hr'0.le)).trans (hsec_data k).2
    have hb1' : |⨍ w in (B : Set Planar), F w - m_k1| ≤ v_ov ^ (-1 / r') * (C_sec * semA) :=
      hb1.trans (mul_le_mul_of_nonneg_left hmono1 (Real.rpow_nonneg hv_ov.le _))
    have hb2' : |⨍ w in (B : Set Planar), F w - m_k| ≤ v_ov ^ (-1 / r') * (C_sec * semA) :=
      hb2.trans (mul_le_mul_of_nonneg_left hmono2 (Real.rpow_nonneg hv_ov.le _))
    calc |m_k - m_k1|
        ≤ |⨍ w in (B : Set Planar), F w - m_k1| + |⨍ w in (B : Set Planar), F w - m_k| := by
          rw [havg_eq]; exact abs_sub _ _
      _ ≤ v_ov ^ (-1 / r') * (C_sec * semA) + v_ov ^ (-1 / r') * (C_sec * semA) :=
          add_le_add hb1' hb2'
      _ = C_step * semA := by dsimp [C_step]; ring
  let m : Fin 4 → ℝ := fun k => ⨍ w in (annulusSectorQuad ρ k : Set Planar), F w
  have hmean_diff : ∀ k : Fin 4, |m k - m 0| ≤ C_mean * semA := by
    intro k
    have hs0 : |m 0 - m 1| ≤ C_step * semA := hstep 0
    have hs1 : |m 1 - m 2| ≤ C_step * semA := hstep 1
    have hs2 : |m 2 - m 3| ≤ C_step * semA := hstep 2
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, sub_self, abs_zero]
      exact mul_nonneg (by positivity) hsemA_nn
    · rw [abs_sub_comm]; dsimp [C_mean]; linarith
    · have htri : |m 2 - m 0| ≤ |m 1 - m 2| + |m 0 - m 1| := by
        have : m 2 - m 0 = -(m 1 - m 2) - (m 0 - m 1) := by ring
        rw [this]; exact (abs_sub _ _).trans (by rw [abs_neg])
      dsimp [C_mean]; linarith
    · have htri : |m 3 - m 0| ≤ |m 2 - m 3| + |m 1 - m 2| + |m 0 - m 1| := by
        have : m 3 - m 0 = -(m 2 - m 3) - (m 1 - m 2) - (m 0 - m 1) := by ring
        rw [this]
        calc _ ≤ |-(m 2 - m 3) - (m 1 - m 2)| + |m 0 - m 1| := abs_sub _ _
          _ ≤ _ := by gcongr; exact (abs_sub _ _).trans (by rw [abs_neg])
      dsimp [C_mean]; linarith
  set m₀ := m 0
  have hpiece : ∀ k : Fin 4,
      IntegrableOn (fun w => |F w - m₀| ^ r') (annulusSectorQuad ρ k : Set Planar) volume ∧
      ∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m₀| ^ r' ≤ C_piece * semA ^ r' := by
    intro k
    have hk_le : annulusSectorQuad ρ k ≤ A := annulusSectorQuad_le_openAnnulus k
    have hk_b : Bornology.IsBounded (annulusSectorQuad ρ k : Set Planar) := hA_b.subset hk_le
    have hVk : volume.real (annulusSectorQuad ρ k : Set Planar) ≤ V_max := by
      dsimp [V_max]
      refine ENNReal.toReal_mono (Metric.isBounded_ball.measure_lt_top.ne)
        (measure_mono ((SetLike.coe_subset_coe.mpr hk_le).trans fun w hw => ?_))
      simp only [A, SetLike.mem_coe, mem_openAnnulus_iff, sub_zero,
        Metric.mem_ball, dist_zero_right] at hw ⊢
      linarith [hw.2]
    have hsub_int :
        IntegrableOn (fun w => |F w - m₀| ^ r') (annulusSectorQuad ρ k : Set Planar) volume := by
      have hfin_k : IsFiniteMeasure (volume.restrict (annulusSectorQuad ρ k : Set Planar)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hk_b.measure_lt_top⟩
      have h1 : MemLp F (ENNReal.ofReal r')
          (volume.restrict (annulusSectorQuad ρ k : Set Planar)) :=
        memLp_of_integrableOn_rpow hr'0
          ((hF.continuousOn.mono hk_le).aestronglyMeasurable
            (annulusSectorQuad ρ k).isOpen.measurableSet)
          (hsec_F_rpow k)
      simpa [IntegrableOn, htr'] using
        (h1.sub (memLp_const m₀)).integrable_norm_rpow
          (ENNReal.ofReal_pos.2 hr'0).ne' ENNReal.ofReal_ne_top
    refine ⟨hsub_int, ?_⟩
    have hpt : ∀ w,
        |F w - m₀| ^ r' ≤ 2 ^ (r' - 1) * (|F w - m k| ^ r' + |m k - m₀| ^ r') := fun w => by
      have htri : |F w - m₀| ≤ |F w - m k| + |m k - m₀| := by
        have : F w - m₀ = (F w - m k) + (m k - m₀) := by ring
        rw [this]; exact abs_add_le _ _
      calc |F w - m₀| ^ r' ≤ (|F w - m k| + |m k - m₀|) ^ r' :=
            Real.rpow_le_rpow (abs_nonneg _) htri hr'0.le
        _ ≤ 2 ^ (r' - 1) * (|F w - m k| ^ r' + |m k - m₀| ^ r') :=
            add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hr'1
    have h1 : ∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m₀| ^ r' ≤
        2 ^ (r' - 1) * ((∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m k| ^ r') +
          volume.real (annulusSectorQuad ρ k : Set Planar) * |m k - m₀| ^ r') := by
      calc ∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m₀| ^ r'
          ≤ ∫ w in (annulusSectorQuad ρ k : Set Planar),
              2 ^ (r' - 1) * (|F w - m k| ^ r' + |m k - m₀| ^ r') :=
            setIntegral_mono_on hsub_int
              (((hsec_data k).1.add
                (integrableOn_const (C := |m k - m₀| ^ r')
                  (hs := hk_b.measure_lt_top.ne))).const_mul _)
              (annulusSectorQuad ρ k).isOpen.measurableSet fun w _ => hpt w
        _ = 2 ^ (r' - 1) *
              ((∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m k| ^ r') +
                volume.real (annulusSectorQuad ρ k : Set Planar) * |m k - m₀| ^ r') := by
            rw [integral_const_mul,
              integral_add (hsec_data k).1
                (integrableOn_const (C := |m k - m₀| ^ r') (hs := hk_b.measure_lt_top.ne)),
              setIntegral_const, smul_eq_mul]
    have h2 : ∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m k| ^ r' ≤
        (C_sec * semA) ^ r' := by
      have hI_nn : 0 ≤ ∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m k| ^ r' :=
        setIntegral_nonneg (annulusSectorQuad ρ k).isOpen.measurableSet fun _ _ =>
          Real.rpow_nonneg (abs_nonneg _) r'
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) (hsec_data k).2 hr'0.le
      rwa [← Real.rpow_mul hI_nn, one_div_mul_cancel hr'0.ne', Real.rpow_one] at hp
    have h3 : |m k - m₀| ^ r' ≤ (C_mean * semA) ^ r' :=
      Real.rpow_le_rpow (abs_nonneg _) (hmean_diff k) hr'0.le
    calc ∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m₀| ^ r'
        ≤ 2 ^ (r' - 1) * ((∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m k| ^ r') +
            volume.real (annulusSectorQuad ρ k : Set Planar) * |m k - m₀| ^ r') := h1
      _ ≤ 2 ^ (r' - 1) * ((C_sec * semA) ^ r' + V_max * (C_mean * semA) ^ r') := by
          refine mul_le_mul_of_nonneg_left (add_le_add h2 ?_) (by positivity)
          exact mul_le_mul hVk h3 (Real.rpow_nonneg (abs_nonneg _) r') (by positivity)
      _ = C_piece * semA ^ r' := by
          dsimp [C_piece]
          rw [Real.mul_rpow hC_sec0.le hsemA_nn, Real.mul_rpow (by positivity) hsemA_nn]; ring
  have hunion_eq : (⋃ k : Fin 4, (annulusSectorQuad ρ k : Set Planar)) =
      ((annulusSectorQuad ρ 0 : Set Planar) ∪ (annulusSectorQuad ρ 1 : Set Planar)) ∪
        ((annulusSectorQuad ρ 2 : Set Planar) ∪ (annulusSectorQuad ρ 3 : Set Planar)) := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨k, hk⟩; fin_cases k <;> tauto
    · rintro ((h | h) | (h | h))
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  have h_union_int : IntegrableOn (fun w => |F w - m₀| ^ r')
      (⋃ k : Fin 4, (annulusSectorQuad ρ k : Set Planar)) volume := by
    rw [hunion_eq]
    exact ((hpiece 0).1.union (hpiece 1).1).union ((hpiece 2).1.union (hpiece 3).1)
  have hA_int_m₀ : IntegrableOn (fun w => |F w - m₀| ^ r') (A : Set Planar) volume :=
    h_union_int.mono_set (openAnnulus_subset_iUnion_annulusSectorQuad ρ)
  have hA_sum_le : ∫ w in (A : Set Planar), |F w - m₀| ^ r' ≤ 4 * C_piece * semA ^ r' := by
    have h1 : ∫ w in (A : Set Planar), |F w - m₀| ^ r' ≤
        ∫ w in ⋃ k : Fin 4, (annulusSectorQuad ρ k : Set Planar), |F w - m₀| ^ r' :=
      setIntegral_mono_set h_union_int
        (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) r')
        (openAnnulus_subset_iUnion_annulusSectorQuad ρ).eventuallySubset
    have hnn_f : ∀ w, 0 ≤ |F w - m₀| ^ r' := fun _ => Real.rpow_nonneg (abs_nonneg _) r'
    have h2 : ∫ w in ⋃ k : Fin 4, (annulusSectorQuad ρ k : Set Planar), |F w - m₀| ^ r' ≤
        ∑ k : Fin 4, ∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m₀| ^ r' := by
      rw [hunion_eq, Fin.sum_univ_four]
      have h0123 := integral_mono_measure (Measure.restrict_union_le _ _) (.of_forall hnn_f)
        (Integrable.add_measure ((hpiece 0).1.union (hpiece 1).1)
          ((hpiece 2).1.union (hpiece 3).1))
      rw [integral_add_measure ((hpiece 0).1.union (hpiece 1).1)
        ((hpiece 2).1.union (hpiece 3).1)] at h0123
      have h01 := integral_mono_measure (Measure.restrict_union_le _ _) (.of_forall hnn_f)
        (Integrable.add_measure (hpiece 0).1 (hpiece 1).1)
      rw [integral_add_measure (hpiece 0).1 (hpiece 1).1] at h01
      have h23 := integral_mono_measure (Measure.restrict_union_le _ _) (.of_forall hnn_f)
        (Integrable.add_measure (hpiece 2).1 (hpiece 3).1)
      rw [integral_add_measure (hpiece 2).1 (hpiece 3).1] at h23
      linarith
    have h3 : ∑ k : Fin 4, ∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m₀| ^ r' ≤
        4 * C_piece * semA ^ r' := by
      calc ∑ k : Fin 4, ∫ w in (annulusSectorQuad ρ k : Set Planar), |F w - m₀| ^ r'
          ≤ ∑ _k : Fin 4, C_piece * semA ^ r' := Finset.sum_le_sum fun k _ => (hpiece k).2
        _ = 4 * C_piece * semA ^ r' := by simp; ring
    exact h1.trans (h2.trans h3)
  obtain ⟨hint_mA, hbound_mA⟩ := rpow_integral_sub_setAverage_of_const
    A.isOpen.measurableSet hA_b hA_vol hr'1
    (hF.continuousOn.aestronglyMeasurable A.isOpen.measurableSet) hA_int_m₀
  refine ⟨hint_mA, hbound_mA.trans ?_⟩
  calc 2 * (∫ w in (A : Set Planar), |F w - m₀| ^ r') ^ (1 / r')
      ≤ 2 * (4 * C_piece * semA ^ r') ^ (1 / r') :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow
            (setIntegral_nonneg A.isOpen.measurableSet fun _ _ =>
              Real.rpow_nonneg (abs_nonneg _) r')
            hA_sum_le (one_div_nonneg.2 hr'0.le))
          (by norm_num)
    _ = 2 * ((4 * C_piece) ^ (1 / r') * (semA ^ r') ^ (1 / r')) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hsemA_nn r')]
    _ = C_tot * semA := by
        rw [← Real.rpow_mul hsemA_nn, mul_one_div_cancel hr'0.ne', Real.rpow_one]
        dsimp [C_tot]; ring

private theorem exists_common_sectorQuad_of_dist_lt {c₀ ρ : ℝ} (_hc₀ : 1 < c₀) (_hρ1 : c₀ ≤ ρ)
    {x y : Planar} (hx : x ∈ openAnnulus 0 1 ρ) (hy : y ∈ openAnnulus 0 1 ρ)
    (hdist : dist x y < min ((c₀ - 1) / 16) (1 / 8)) :
    ∃ k : Fin 4, x ∈ annulusSectorQuad ρ k ∧ y ∈ annulusSectorQuad ρ k := by
  have hx' := openAnnulus_subset_iUnion_annulusSectorQuad ρ hx
  rw [Set.mem_iUnion] at hx'
  obtain ⟨k₁, hxk₁⟩ := hx'
  by_cases hyk₁ : y ∈ annulusSectorQuad ρ k₁
  · exact ⟨k₁, hxk₁, hyk₁⟩
  · let x' := (rotQuad k₁).symm x
    let y' := (rotQuad k₁).symm y
    have hx'0 : 1 < ‖x'‖ ∧ ‖x'‖ < ρ ∧ ‖x'‖ / 2 < x' 0 := by
      simpa [x', mem_annulusSectorQuad_iff, mem_annulusSector₀_iff] using hxk₁
    have hy'_ann : 1 < ‖y'‖ ∧ ‖y'‖ < ρ := by
      simp only [y', LinearIsometryEquiv.norm_map]; simpa [mem_openAnnulus_iff] using hy
    have hy'0_le : y' 0 ≤ ‖y'‖ / 2 := by
      by_contra hlt; push Not at hlt
      exact hyk₁ (mem_annulusSectorQuad_iff.2
        (mem_annulusSector₀_iff.2 ⟨hy'_ann.1, hy'_ann.2, hlt⟩))
    have hd_symm : ‖x' - y'‖ < 1 / 8 := by
      have : ‖x' - y'‖ = dist x y := by
        rw [← dist_eq_norm]
        simp only [x', y', dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
      linarith [min_le_right ((c₀ - 1) / 16) (1 / 8)]
    have hd0 : |x' 0 - y' 0| ≤ ‖x' - y'‖ := PiLp.norm_apply_le (x' - y') 0
    have hd1 : |x' 1 - y' 1| ≤ ‖x' - y'‖ := PiLp.norm_apply_le (x' - y') 1
    have hd1' : |x' 1 - y' 1| < 1 / 8 := hd1.trans_lt hd_symm
    have hy'0_pos : 0 < y' 0 := by linarith [hx'0.1, hx'0.2.2, (abs_le.1 hd0).2]
    have hysq : ‖y'‖ ^ 2 = (y' 0) ^ 2 + (y' 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
    have hy1_sq : (y' 1) ^ 2 ≥ (3 / 4) * ‖y'‖ ^ 2 := by nlinarith
    have hy1_abs : (3 / 4) * ‖y'‖ < |y' 1| := by
      have hpos : 0 < (3 / 4) * ‖y'‖ := by linarith [hy'_ann.1]
      have hsq : ((3 / 4) * ‖y'‖) ^ 2 < |y' 1| ^ 2 := by rw [sq_abs]; nlinarith [hy'_ann.1, hy1_sq]
      nlinarith [abs_nonneg (y' 1)]
    have hnorm_diff : ‖x'‖ ≤ ‖y'‖ + ‖x' - y'‖ := norm_le_insert' x' y'
    have hx1_abs : ‖x'‖ / 2 < |x' 1| := by
      have htri : |y' 1| ≤ |x' 1| + |x' 1 - y' 1| := by simpa using abs_sub (x' 1) (x' 1 - y' 1)
      linarith [hx'0.1]
    rcases le_total 0 (y' 1) with hy1_pos | hy1_neg
    · rw [abs_of_nonneg hy1_pos] at hy1_abs
      have hx1_pos : 0 < x' 1 := by linarith [hy'_ann.1, hy1_abs, (abs_le.1 hd1'.le).1]
      rw [abs_of_nonneg hx1_pos.le] at hx1_abs
      refine ⟨k₁ + 1, ?_, ?_⟩
      · rw [mem_annulusSectorQuad_iff]
        have hsymm : (rotQuad (k₁ + 1)).symm x = (rotQuad 1).symm x' := by
          apply (rotQuad (k₁ + 1)).injective
          rw [(rotQuad (k₁ + 1)).apply_symm_apply, rotQuad_succ, (rotQuad 1).apply_symm_apply,
            (rotQuad k₁).apply_symm_apply]
        rw [hsymm]; change (rotQuad 1).symm x' ∈ annulusSector₀ ρ
        rw [mem_annulusSector₀_iff, LinearIsometryEquiv.norm_map]
        have hcoord : (rotQuad 1).symm x' 0 = x' 1 := rfl
        rw [hcoord]; exact ⟨hx'0.1, hx'0.2.1, hx1_abs⟩
      · rw [mem_annulusSectorQuad_iff]
        have hsymm : (rotQuad (k₁ + 1)).symm y = (rotQuad 1).symm y' := by
          apply (rotQuad (k₁ + 1)).injective
          rw [(rotQuad (k₁ + 1)).apply_symm_apply, rotQuad_succ, (rotQuad 1).apply_symm_apply,
            (rotQuad k₁).apply_symm_apply]
        rw [hsymm]; change (rotQuad 1).symm y' ∈ annulusSector₀ ρ
        rw [mem_annulusSector₀_iff, LinearIsometryEquiv.norm_map]
        have hcoord : (rotQuad 1).symm y' 0 = y' 1 := rfl
        rw [hcoord]; exact ⟨hy'_ann.1, hy'_ann.2, by linarith [hy'_ann.1]⟩
    · rw [abs_of_nonpos hy1_neg] at hy1_abs
      have hx1_neg : x' 1 < 0 := by linarith [hy'_ann.1, hy1_abs, (abs_le.1 hd1'.le).2]
      rw [abs_of_nonpos hx1_neg.le] at hx1_abs
      have hrot3 : ∀ z : Planar, (rotQuad (k₁ + 3)).symm z = rotQuad 1 ((rotQuad k₁).symm z) := by
        intro z
        apply (rotQuad (k₁ + 3)).injective
        have hk : (k₁ + 3) + 1 = k₁ := by fin_cases k₁ <;> rfl
        rw [(rotQuad (k₁ + 3)).apply_symm_apply, ← rotQuad_succ, hk, (rotQuad k₁).apply_symm_apply]
      refine ⟨k₁ + 3, ?_, ?_⟩
      · rw [mem_annulusSectorQuad_iff, hrot3]; change rotQuad 1 x' ∈ annulusSector₀ ρ
        rw [mem_annulusSector₀_iff, LinearIsometryEquiv.norm_map]
        have hcoord : (rotQuad 1 x') 0 = -x' 1 := rfl
        rw [hcoord]; exact ⟨hx'0.1, hx'0.2.1, hx1_abs⟩
      · rw [mem_annulusSectorQuad_iff, hrot3]; change rotQuad 1 y' ∈ annulusSector₀ ρ
        rw [mem_annulusSector₀_iff, LinearIsometryEquiv.norm_map]
        have hcoord : (rotQuad 1 y') 0 = -y' 1 := rfl
        rw [hcoord]; exact ⟨hy'_ann.1, hy'_ann.2, by linarith [hy'_ann.1]⟩

private theorem exists_normAnnulus_morrey_of_unitSquare {q c₀ C₀ C_sq : ℝ}
    (hq : 2 < q) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) (hC_sq0 : 0 < C_sq)
    (hC_sq : ∀ (F : Planar → ℝ),
      InHomogeneousW1q (openSquare 0 1) q F →
      ∀ x ∈ openSquare 0 1, ∀ y ∈ openSquare 0 1,
        |F x - F y| ≤ C_sq * dist x y ^ (1 - 2 / q) *
          homogeneousW1qSeminorm (openSquare 0 1) q F) :
    ∃ C > 0, ∀ {ρ : ℝ}, c₀ ≤ ρ → ρ ≤ C₀ → ∀ (F : Planar → ℝ),
      InHomogeneousW1q (openAnnulus (0 : Planar) 1 ρ) q F →
      ∀ x ∈ openAnnulus (0 : Planar) 1 ρ, ∀ y ∈ openAnnulus (0 : Planar) 1 ρ,
        |F x - F y| ≤ C * dist x y ^ (1 - 2 / q) *
          homogeneousW1qSeminorm (openAnnulus (0 : Planar) 1 ρ) q F := by
  have hq0 : 0 < q := by linarith
  have hexp_pos : 0 < 1 - 2 / q := by rw [sub_pos, div_lt_one hq0]; exact hq
  have hC₀_pos : 0 < C₀ := by linarith
  obtain ⟨C_sec, hC_sec0, hC_sec⟩ :=
    exists_sectorQuad_morrey_of_unitSquare hq hc₀ hC₀ hC_sq0 hC_sq
  let δ_ov : ℝ := min ((c₀ - 1) / 16) (1 / 8)
  have hδ_ov : 0 < δ_ov := lt_min (by linarith) (by norm_num)
  let C_far : ℝ := 4 * C_sec * (2 * C₀ / δ_ov) ^ (1 - 2 / q)
  refine ⟨max C_sec C_far, lt_max_of_lt_left hC_sec0, fun {ρ} hρ1 hρ2 F hF x hx y hy => ?_⟩
  let A := openAnnulus (0 : Planar) 1 ρ
  let semA := homogeneousW1qSeminorm A q F
  have hsemA_nn : 0 ≤ semA := homogeneousW1qSeminorm_nonneg A q F
  have hsec_morrey : ∀ (k : Fin 4) {u v : Planar},
      u ∈ annulusSectorQuad ρ k → v ∈ annulusSectorQuad ρ k →
      |F u - F v| ≤ C_sec * dist u v ^ (1 - 2 / q) * semA := by
    intro k u v hu hv
    have hk_le : annulusSectorQuad ρ k ≤ A := annulusSectorQuad_le_openAnnulus k
    have hb := hC_sec k hρ1 hρ2 F (hF.mono hk_le) u hu v hv
    refine hb.trans ?_
    gcongr
    exact homogeneousW1qSeminorm_mono hk_le hF
  by_cases hclose : dist x y < δ_ov
  · obtain ⟨k, hxk, hyk⟩ := exists_common_sectorQuad_of_dist_lt hc₀ hρ1 hx hy hclose
    calc |F x - F y| ≤ C_sec * dist x y ^ (1 - 2 / q) * semA := hsec_morrey k hxk hyk
      _ ≤ max C_sec C_far * dist x y ^ (1 - 2 / q) * semA := by gcongr; exact le_max_left _ _
  · push Not at hclose
    have hdiam : ∀ {u v : Planar}, u ∈ A → v ∈ A → dist u v ≤ 2 * C₀ := by
      intro u v hu hv
      simp only [A, mem_openAnnulus_iff, sub_zero] at hu hv
      calc dist u v ≤ ‖u‖ + ‖v‖ := dist_le_norm_add_norm u v
        _ ≤ 2 * C₀ := by linarith [hu.2, hv.2]
    have hstep_far : ∀ (k : Fin 4) {u v : Planar},
        u ∈ annulusSectorQuad ρ k → v ∈ annulusSectorQuad ρ k →
        |F u - F v| ≤ C_sec * (2 * C₀) ^ (1 - 2 / q) * semA := by
      intro k u v hu hv
      have huA : u ∈ A := annulusSectorQuad_le_openAnnulus k hu
      have hvA : v ∈ A := annulusSectorQuad_le_openAnnulus k hv
      calc |F u - F v| ≤ C_sec * dist u v ^ (1 - 2 / q) * semA := hsec_morrey k hu hv
        _ ≤ C_sec * (2 * C₀) ^ (1 - 2 / q) * semA := by gcongr; exact hdiam huA hvA
    have hx' := openAnnulus_subset_iUnion_annulusSectorQuad ρ hx
    have hy' := openAnnulus_subset_iUnion_annulusSectorQuad ρ hy
    rw [Set.mem_iUnion] at hx' hy'
    obtain ⟨k₁, hxk₁⟩ := hx'
    obtain ⟨k₂, hyk₂⟩ := hy'
    let c : Fin 4 → Planar := fun j => rotQuad j (annulusOverlapCenter ρ)
    have hc_left : ∀ j : Fin 4, c j ∈ annulusSectorQuad ρ j := fun j =>
      annulusOverlapBall_le_left hc₀ hρ1 j (Metric.mem_ball_self (by linarith))
    have hc_right : ∀ j : Fin 4, c j ∈ annulusSectorQuad ρ (j + 1) := fun j =>
      annulusOverlapBall_le_right hc₀ hρ1 j (Metric.mem_ball_self (by linarith))
    have hchain : |F x - F y| ≤ 4 * (C_sec * (2 * C₀) ^ (1 - 2 / q) * semA) := by
      let S_step := C_sec * (2 * C₀) ^ (1 - 2 / q) * semA
      have hstep_nn : 0 ≤ S_step := by positivity
      let step : ℕ → Fin 4 := fun n => k₁ + ⟨n % 4, Nat.mod_lt n (by norm_num)⟩
      have hwalk : ∀ (n : ℕ) {z : Planar}, z ∈ annulusSectorQuad ρ (step n) →
          |F x - F z| ≤ (n + 1 : ℝ) * S_step := by
        intro n
        induction n with
        | zero =>
          intro z hz
          have h0 : step 0 = k₁ := by simp [step]
          rw [h0] at hz
          simpa [S_step] using hstep_far k₁ hxk₁ hz
        | succ m ih =>
          intro z hz
          have hs : step (m + 1) = step m + 1 := by
            dsimp [step]; ext; simp only [Fin.val_add]; omega
          rw [hs] at hz
          have hm1 := ih (hc_left (step m))
          have hm2 := hstep_far (step m + 1) (hc_right (step m)) hz
          have htri := abs_sub_le (F x) (F (c (step m))) (F z)
          push_cast; linarith
      have hk2_eq : step (k₂ - k₁).val = k₂ := by
        dsimp [step]; ext; simp only [Fin.val_add, Fin.val_sub]; omega
      have hyk₂' : y ∈ annulusSectorQuad ρ (step (k₂ - k₁).val) := by rwa [hk2_eq]
      have hval_le : ((k₂ - k₁).val : ℝ) + 1 ≤ 4 := by
        have : (k₂ - k₁).val ≤ 3 := Nat.le_of_lt_succ (k₂ - k₁).isLt
        exact_mod_cast Nat.succ_le_succ this
      exact (hwalk (k₂ - k₁).val hyk₂').trans (mul_le_mul_of_nonneg_right hval_le hstep_nn)
    have hratio : (2 * C₀) ^ (1 - 2 / q) ≤
        (2 * C₀ / δ_ov) ^ (1 - 2 / q) * dist x y ^ (1 - 2 / q) := by
      rw [← Real.mul_rpow (by positivity) dist_nonneg]
      refine Real.rpow_le_rpow (by positivity) ?_ hexp_pos.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_ov]; nlinarith
    calc |F x - F y|
        ≤ 4 * (C_sec * (2 * C₀) ^ (1 - 2 / q) * semA) := hchain
      _ ≤ 4 * (C_sec * ((2 * C₀ / δ_ov) ^ (1 - 2 / q) * dist x y ^ (1 - 2 / q)) * semA) := by
          gcongr
      _ = C_far * dist x y ^ (1 - 2 / q) * semA := by dsimp [C_far]; ring
      _ ≤ max C_sec C_far * dist x y ^ (1 - 2 / q) * semA := by gcongr; exact le_max_right _ _

private theorem preimage_openAnnulus_affineScale (x₀ : Planar) {r R : ℝ} (hr : 0 < r) :
    (openAnnulus (0 : Planar) 1 (R / r) : Set Planar) =
      (fun z => x₀ + r • z) ⁻¹' (openAnnulus x₀ r R : Set Planar) := by
  ext z
  simp only [SetLike.mem_coe, mem_openAnnulus_iff, Set.mem_preimage, add_sub_cancel_left,
    sub_zero, norm_smul, Real.norm_of_nonneg hr.le]
  rw [lt_div_iff₀ hr, mul_comm (‖z‖) r]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by nlinarith, h2⟩, fun ⟨h1, h2⟩ => ⟨by nlinarith, h2⟩⟩

private theorem measurePreserving_affineScale_local (x₀ : Planar) {s : ℝ} (hs : 0 < s)
    (Ω Ω' : Opens Planar)
    (hΩ' : (Ω' : Set Planar) = (fun z => x₀ + s • z) ⁻¹' (Ω : Set Planar)) :
    MeasurePreserving (fun z : Planar => x₀ + s • z)
      (volume.restrict (Ω' : Set Planar))
      ((ENNReal.ofReal (s⁻¹ ^ 2) • (volume : Measure Planar)).restrict (Ω : Set Planar)) := by
  have hT : Measurable (fun z : Planar => x₀ + s • z) := by fun_prop
  have hmap : (volume : Measure Planar).map (fun z : Planar => x₀ + s • z) =
      ENNReal.ofReal (s⁻¹ ^ 2) • (volume : Measure Planar) := by
    change (volume : Measure Planar).map ((fun y : Planar => x₀ + y) ∘ (fun z => s • z)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_addHaar_smul volume hs.ne', Measure.map_smul _ (by fun_prop),
      (measurePreserving_add_left volume x₀).map_eq,
      finrank_euclideanSpace, Fintype.card_fin, inv_pow, abs_of_pos (by positivity)]
  refine ⟨hT, ?_⟩
  ext A hA
  rw [Measure.map_apply hT hA, Measure.restrict_apply (hT hA),
    Measure.restrict_apply hA, hΩ', ← Set.preimage_inter,
    ← Measure.map_apply hT (hA.inter Ω.isOpen.measurableSet),
    hmap, smul_apply, smul_eq_mul]

private theorem affineScale_measurableEmbedding (x₀ : Planar) {s : ℝ} (hs : 0 < s) :
    MeasurableEmbedding (fun z : Planar => x₀ + s • z) :=
  (((LinearEquiv.smulOfNeZero ℝ Planar s hs.ne').toContinuousLinearEquiv.toHomeomorph).trans
    (Homeomorph.addLeft x₀)).measurableEmbedding

private theorem setIntegral_affineScale_local (x₀ : Planar) {s : ℝ} (hs : 0 < s)
    (Ω Ω' : Opens Planar)
    (hΩ' : (Ω' : Set Planar) = (fun z => x₀ + s • z) ⁻¹' (Ω : Set Planar))
    (f : Planar → ℝ) :
    ∫ z in (Ω' : Set Planar), f (x₀ + s • z) = s⁻¹ ^ 2 * ∫ y in (Ω : Set Planar), f y := by
  have h1 := (measurePreserving_affineScale_local x₀ hs Ω Ω' hΩ').integral_comp
    (affineScale_measurableEmbedding x₀ hs) f
  rwa [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at h1

private theorem setAverage_affineScale_local (x₀ : Planar) {s : ℝ} (hs : 0 < s)
    (Ω Ω' : Opens Planar)
    (hΩ' : (Ω' : Set Planar) = (fun z => x₀ + s • z) ⁻¹' (Ω : Set Planar))
    (f : Planar → ℝ) :
    ⨍ z in (Ω' : Set Planar), f (x₀ + s • z) = ⨍ y in (Ω : Set Planar), f y := by
  rw [setAverage_eq, setAverage_eq, setIntegral_affineScale_local x₀ hs Ω Ω' hΩ' f]
  have hvol : volume.real (Ω' : Set Planar) = s⁻¹ ^ 2 * volume.real (Ω : Set Planar) := by
    have h1 := setIntegral_affineScale_local x₀ hs Ω Ω' hΩ' (fun _ => (1 : ℝ))
    simpa [Measure.real, integral_const] using h1
  rw [hvol, smul_eq_mul, smul_eq_mul]
  have hs2 : s⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hs.ne')
  field_simp

/-- Scale-invariant $(r', r)$ Poincaré–Sobolev inequality ($r' = 2r/(2-r)$) on open planar
annuli $A(x_0, r_1, R_1)$ with positive inner radius $r_1 > 0$ and bounded aspect ratio
$1 < c_0 \le R_1 / r_1 \le C_0$, together with $L^{r'}$ integrability of $F - \fint_A F$. -/
theorem exists_openAnnulus_poincare_sobolev {r c₀ C₀ : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) :
    ∃ C > 0, ∀ (x₀ : Planar) {r₁ R₁ : ℝ}, 0 < r₁ → c₀ ≤ R₁ / r₁ → R₁ / r₁ ≤ C₀ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW1q (openAnnulus x₀ r₁ R₁) r F →
        let r' := 2 * r / (2 - r)
        let m := ⨍ x in (openAnnulus x₀ r₁ R₁ : Set Planar), F x
        IntegrableOn (fun x => |F x - m| ^ r') (openAnnulus x₀ r₁ R₁ : Set Planar) volume ∧
        (∫ x in (openAnnulus x₀ r₁ R₁ : Set Planar), |F x - m| ^ r') ^ (1 / r') ≤
          C * homogeneousW1qSeminorm (openAnnulus x₀ r₁ R₁) r F := by
  obtain ⟨C, hC0, hC⟩ := exists_normAnnulus_poincare_sobolev hr1 hr2 hc₀ hC₀
  refine ⟨C, hC0, fun x₀ {r₁ R₁} hr₁ hρ1 hρ2 F hF => ?_⟩
  dsimp only
  have hpre := preimage_openAnnulus_affineScale x₀ (R := R₁) hr₁
  obtain ⟨hF', hsem'⟩ := InHomogeneousW1q.comp_add_smul hF x₀ hr₁ hpre
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hsem'
  let r' := 2 * r / (2 - r)
  have hm_eq := setAverage_affineScale_local x₀ hr₁ (openAnnulus x₀ r₁ R₁)
    (openAnnulus (0 : Planar) 1 (R₁ / r₁)) hpre F
  let m := ⨍ x in (openAnnulus x₀ r₁ R₁ : Set Planar), F x
  obtain ⟨hint', hb⟩ := hC hρ1 hρ2 (fun z => F (x₀ + r₁ • z)) hF'
  rw [hm_eq] at hint' hb
  have hmp := measurePreserving_affineScale_local x₀ hr₁ (openAnnulus x₀ r₁ R₁)
    (openAnnulus (0 : Planar) 1 (R₁ / r₁)) hpre
  have hemb := affineScale_measurableEmbedding x₀ hr₁
  have hint_pre : IntegrableOn ((fun y => |F y - m| ^ r') ∘ fun z => x₀ + r₁ • z)
      ((fun z => x₀ + r₁ • z) ⁻¹' (openAnnulus x₀ r₁ R₁ : Set Planar))
      (volume.restrict (openAnnulus (0 : Planar) 1 (R₁ / r₁) : Set Planar)) := by
    rw [← hpre]; dsimp only [IntegrableOn]; rwa [Measure.restrict_restrict_of_subset subset_rfl]
  have hint_back := (hmp.integrableOn_comp_preimage hemb).1 hint_pre
  dsimp only [IntegrableOn] at hint_back
  rw [Measure.restrict_restrict_of_subset subset_rfl, Measure.restrict_smul] at hint_back
  refine ⟨(integrable_smul_measure (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).1 hint_back, ?_⟩
  have hscale_int : (∫ z in (openAnnulus (0 : Planar) 1 (R₁ / r₁) : Set Planar),
      |F (x₀ + r₁ • z) - m| ^ r') ^ (1 / r') =
      r₁ ^ (-2 / r') * (∫ x in (openAnnulus x₀ r₁ R₁ : Set Planar), |F x - m| ^ r') ^ (1 / r') := by
    rw [setIntegral_affineScale_local x₀ hr₁ (openAnnulus x₀ r₁ R₁)
        (openAnnulus (0 : Planar) 1 (R₁ / r₁)) hpre (fun y => |F y - m| ^ r'),
      Real.mul_rpow (sq_nonneg _)
        (setIntegral_nonneg (openAnnulus x₀ r₁ R₁).isOpen.measurableSet fun _ _ =>
          Real.rpow_nonneg (abs_nonneg _) r')]
    congr 1
    rw [inv_pow, ← Real.rpow_natCast r₁ 2, ← Real.rpow_neg hr₁.le, ← Real.rpow_mul hr₁.le]
    congr 1; norm_num; ring
  rw [hsem', hscale_int, show -2 / r' = 1 - 2 / r by dsimp [r']; field_simp; ring] at hb
  exact le_of_mul_le_mul_left (hb.trans_eq (by ring)) (Real.rpow_pos_of_pos hr₁ _)

/-- Scale-invariant Morrey–Hölder continuity bound on open planar annuli $A(x_0, r_1, R_1)$
with positive inner radius $r_1 > 0$ and bounded aspect ratio $1 < c_0 \le R_1 / r_1 \le C_0$
for $2 < q$, given the unit-square Morrey–Hölder estimate on $Q(0, 1)$. -/
theorem exists_openAnnulus_morrey_of_unitSquare {q c₀ C₀ C_sq : ℝ}
    (hq : 2 < q) (hc₀ : 1 < c₀) (hC₀ : c₀ ≤ C₀) (hC_sq0 : 0 < C_sq)
    (hC_sq : ∀ (F : Planar → ℝ),
      InHomogeneousW1q (openSquare 0 1) q F →
      ∀ x ∈ openSquare 0 1, ∀ y ∈ openSquare 0 1,
        |F x - F y| ≤ C_sq * dist x y ^ (1 - 2 / q) *
          homogeneousW1qSeminorm (openSquare 0 1) q F) :
    ∃ C > 0, ∀ (x₀ : Planar) {r₁ R₁ : ℝ}, 0 < r₁ → c₀ ≤ R₁ / r₁ → R₁ / r₁ ≤ C₀ →
      ∀ (F : Planar → ℝ),
        InHomogeneousW1q (openAnnulus x₀ r₁ R₁) q F →
        ∀ x ∈ openAnnulus x₀ r₁ R₁, ∀ y ∈ openAnnulus x₀ r₁ R₁,
          |F x - F y| ≤ C * dist x y ^ (1 - 2 / q) *
            homogeneousW1qSeminorm (openAnnulus x₀ r₁ R₁) q F := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_normAnnulus_morrey_of_unitSquare hq hc₀ hC₀ hC_sq0 hC_sq
  refine ⟨C, hC0, fun x₀ {r₁ R₁} hr₁ hρ1 hρ2 F hF x hx y hy => ?_⟩
  have hpre := preimage_openAnnulus_affineScale x₀ (R := R₁) hr₁
  obtain ⟨hF', hsem'⟩ := InHomogeneousW1q.comp_add_smul hF x₀ hr₁ hpre
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hsem'
  let pt : Planar → Planar := fun u => r₁⁻¹ • (u - x₀)
  have hpt_id : ∀ u : Planar, x₀ + r₁ • pt u = u := fun u => by
    simp [pt, smul_smul, mul_inv_cancel₀ hr₁.ne']
  have hpt_mem : ∀ {u : Planar}, u ∈ openAnnulus x₀ r₁ R₁ →
      pt u ∈ openAnnulus (0 : Planar) 1 (R₁ / r₁) := by
    intro u hu
    change pt u ∈ (openAnnulus (0 : Planar) 1 (R₁ / r₁) : Set Planar)
    rw [hpre, Set.mem_preimage, hpt_id]; exact hu
  have hdist : dist (pt x) (pt y) = r₁⁻¹ * dist x y := by
    dsimp [pt]
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr₁.le),
      ← dist_eq_norm, dist_sub_right]
  have hb := hC hρ1 hρ2 (fun z => F (x₀ + r₁ • z)) hF' (pt x) (hpt_mem hx) (pt y) (hpt_mem hy)
  rw [hpt_id, hpt_id, hsem', hdist, Real.mul_rpow (inv_nonneg.2 hr₁.le) dist_nonneg] at hb
  have hcancel : (r₁⁻¹) ^ (1 - 2 / q) * r₁ ^ (1 - 2 / q) = 1 := by
    rw [← Real.mul_rpow (inv_nonneg.2 hr₁.le) hr₁.le, inv_mul_cancel₀ hr₁.ne', Real.one_rpow]
  calc |F x - F y|
      ≤ C * ((r₁⁻¹) ^ (1 - 2 / q) * dist x y ^ (1 - 2 / q)) *
          (r₁ ^ (1 - 2 / q) * homogeneousW1qSeminorm (openAnnulus x₀ r₁ R₁) q F) := hb
    _ = C * dist x y ^ (1 - 2 / q) * homogeneousW1qSeminorm (openAnnulus x₀ r₁ R₁) q F := by
        calc _ = C * dist x y ^ (1 - 2 / q) *
              homogeneousW1qSeminorm (openAnnulus x₀ r₁ R₁) q F *
              ((r₁⁻¹) ^ (1 - 2 / q) * r₁ ^ (1 - 2 / q)) := by ring
          _ = _ := by rw [hcancel, mul_one]

end AnnulusGluing

/-! ### Section 2: Thin-Annulus Degeneration Lower Bounds -/

section ThinAnnulusSharpness

private theorem hasGradientAt_proj0 (z : Planar) :
    HasGradientAt (fun w : Planar => w 0) (EuclideanSpace.single 0 1) z := by
  have hproj : HasFDerivAt (fun w : Planar => w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hdual : InnerProductSpace.toDual ℝ Planar (EuclideanSpace.single 0 (1 : ℝ)) =
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 := by
    ext w; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.single_apply]
  rw [hasGradientAt_iff_hasFDerivAt, hdual]; exact hproj

private theorem volume_real_openAnnulus_le {R : ℝ} (hR : 1 < R) :
    volume.real (openAnnulus (0 : Planar) 1 R : Set Planar) ≤
      (R ^ 2 - 1) * volume.real (Metric.ball (0 : Planar) 1) := by
  let V₁ : ℝ := volume.real (Metric.ball (0 : Planar) 1)
  have hsub : (openAnnulus (0 : Planar) 1 R : Set Planar) ⊆
      Metric.ball (0 : Planar) R \ Metric.ball (0 : Planar) 1 := by
    intro z hz
    simp only [SetLike.mem_coe, mem_openAnnulus_iff, sub_zero, Set.mem_sdiff,
      Metric.mem_ball, dist_zero_right, not_lt] at hz ⊢
    exact ⟨hz.2, hz.1.le⟩
  have hb_sub : Metric.ball (0 : Planar) 1 ⊆ Metric.ball (0 : Planar) R := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz ⊢
    linarith
  have hmeas_diff : volume (openAnnulus (0 : Planar) 1 R : Set Planar) ≤
      volume (Metric.ball (0 : Planar) R) - volume (Metric.ball (0 : Planar) 1) :=
    (measure_mono hsub).trans (by
      rw [measure_sdiff hb_sub Metric.isOpen_ball.nullMeasurableSet
        Metric.isBounded_ball.measure_lt_top.ne])
  have hvol_R : volume.real (Metric.ball (0 : Planar) R) = R ^ 2 * V₁ := by
    have hpre : Metric.ball (0 : Planar) 1 =
        (fun z : Planar => 0 + R • z) ⁻¹' Metric.ball (0 : Planar) R := by
      ext z
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero, zero_add, Set.mem_preimage,
        norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R)]
      exact ⟨fun hz => by nlinarith, fun hz => by nlinarith⟩
    have h1 := setIntegral_affineScale_local 0 (by linarith : 0 < R)
      ⟨Metric.ball (0 : Planar) R, Metric.isOpen_ball⟩
      ⟨Metric.ball (0 : Planar) 1, Metric.isOpen_ball⟩ hpre (fun _ => (1 : ℝ))
    simp only [Opens.coe_mk, Measure.real, integral_const, Measure.restrict_apply_univ,
      smul_eq_mul, mul_one] at h1
    have hR2_ne : (R⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (by linarith))
    dsimp [V₁, Measure.real]
    calc (volume (Metric.ball (0 : Planar) R)).toReal
        = R ^ 2 * ((R⁻¹) ^ 2 * (volume (Metric.ball (0 : Planar) R)).toReal) := by field_simp
      _ = R ^ 2 * (volume (Metric.ball (0 : Planar) 1)).toReal := by rw [← h1]
  have hreal_diff : volume.real (openAnnulus (0 : Planar) 1 R : Set Planar) ≤
      volume.real (Metric.ball (0 : Planar) R) - V₁ := by
    dsimp [V₁, Measure.real]
    rw [← ENNReal.toReal_sub_of_le (measure_mono hb_sub)
      Metric.isBounded_ball.measure_lt_top.ne]
    exact ENNReal.toReal_mono
      (ENNReal.sub_ne_top Metric.isBounded_ball.measure_lt_top.ne) hmeas_diff
  linarith [hvol_R]

private theorem proj0_inHomogeneousW1q_openAnnulus {p R : ℝ} (hp : 1 ≤ p) :
    InHomogeneousW1q (openAnnulus (0 : Planar) 1 R) p (fun z : Planar => z 0) ∧
      homogeneousW1qSeminorm (openAnnulus (0 : Planar) 1 R) p (fun z : Planar => z 0) =
        (volume.real (openAnnulus (0 : Planar) 1 R : Set Planar)) ^ (1 / p) := by
  let F : Planar → ℝ := fun z => z 0
  have hF_cd : ContDiff ℝ 1 F := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hgrad_F : ∇ F = fun _ => EuclideanSpace.single 0 1 := by
    ext1 z; exact (hasGradientAt_proj0 z).gradient
  let Ω := openAnnulus (0 : Planar) 1 R
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set Planar)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_openAnnulus 0 1 R).measure_lt_top⟩
  have hgrad_mem : MemLp (∇ F) (ENNReal.ofReal p) (volume.restrict (Ω : Set Planar)) := by
    rw [hgrad_F]; exact memLp_const _
  have hF_W1p : InHomogeneousW1q Ω p F :=
    InHomogeneousW1q.of_contDiff hp hF_cd hgrad_mem
  refine ⟨hF_W1p, ?_⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  rw [homogeneousW1qSeminorm_eq_of_ae_eq hF_W1p (g := ∇ F) fun U _ hUb =>
    ⟨‹_›, TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      isOpen_univ hF_cd.contDiffOn hUb.isCompact_closure subset_closure (Set.subset_univ _)⟩]
  have hnorm1 : ∀ z : Planar, ‖∇ F z‖ ^ p = 1 := fun z => by
    rw [hgrad_F, PiLp.norm_single]; simp [Real.one_rpow]
  simp_rw [hnorm1]; rw [setIntegral_const, smul_eq_mul, mul_one]

/-- Quantitative lower bound on any Morrey–Hölder constant on the thin annulus
$A(0, 1, R) = \{1 < \|x\| < R\}$ ($R > 1$) for $q > 2$: testing the coordinate projection
$F(z_1, z_2) = z_1$ at antipodal points $\pm \frac{1 + R}{2} e_1$ forces
$C \ge (1 + R)^{2/q} ((R^2 - 1)|B(0, 1)|)^{-1/q}$, which diverges as $R \to 1^+$. -/
theorem thinAnnulus_morrey_constant_ge {q R C : ℝ} (hq : 2 < q) (hR : 1 < R) (hC0 : 0 ≤ C)
    (hC : ∀ (F : Planar → ℝ),
      InHomogeneousW1q (openAnnulus (0 : Planar) 1 R) q F →
      ContinuousOn F (openAnnulus (0 : Planar) 1 R) →
      ∀ x ∈ openAnnulus (0 : Planar) 1 R, ∀ y ∈ openAnnulus (0 : Planar) 1 R,
        |F x - F y| ≤ C * dist x y ^ (1 - 2 / q) *
          homogeneousW1qSeminorm (openAnnulus (0 : Planar) 1 R) q F) :
    (1 + R) ^ (2 / q) *
      ((R ^ 2 - 1) * volume.real (Metric.ball (0 : Planar) 1)) ^ (-1 / q) ≤ C := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  let F : Planar → ℝ := fun z => z 0
  let Ω := openAnnulus (0 : Planar) 1 R
  obtain ⟨hF_W1q, hsem_eq⟩ := proj0_inHomogeneousW1q_openAnnulus (R := R) hq1
  let V₁ : ℝ := volume.real (Metric.ball (0 : Planar) 1)
  let W : ℝ := (R ^ 2 - 1) * V₁
  have hW_pos : 0 < W := mul_pos (by nlinarith) (volume_real_ball_pos zero_lt_one)
  have hsem_le : homogeneousW1qSeminorm Ω q F ≤ W ^ (1 / q) := by
    rw [hsem_eq]
    exact Real.rpow_le_rpow MeasureTheory.measureReal_nonneg (volume_real_openAnnulus_le hR)
      (one_div_nonneg.2 hq0.le)
  let xR : Planar := ((1 + R) / 2) • EuclideanSpace.single 0 1
  let yR : Planar := -xR
  have hxR : xR ∈ Ω := by
    simp only [Ω, mem_openAnnulus_iff, sub_zero, xR, norm_smul,
      Real.norm_of_nonneg (by linarith : 0 ≤ (1 + R) / 2), PiLp.norm_single]
    simp; constructor <;> linarith
  have hyR : yR ∈ Ω := by simpa [Ω, yR, mem_openAnnulus_iff] using hxR
  have hdiff_F : |F xR - F yR| = 1 + R := by
    have hfx : F xR = (1 + R) / 2 := by simp [F, xR, PiLp.smul_apply]
    have hfy : F yR = -((1 + R) / 2) := by simp [F, yR, xR, PiLp.smul_apply]
    rw [hfx, hfy, abs_of_pos (by linarith)]; ring
  have hdist_xy : dist xR yR = 1 + R := by
    have hsub : xR - yR = (1 + R) • (EuclideanSpace.single 0 1 : Planar) := by
      dsimp [yR, xR]; rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]; congr 1; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by linarith), PiLp.norm_single]; simp
  have hbound := hC F hF_W1q hF_W1q.continuousOn xR hxR yR hyR
  rw [hdiff_F, hdist_xy] at hbound
  have h1R : 0 < 1 + R := by linarith
  have hstep : 1 + R ≤ C * (1 + R) ^ (1 - 2 / q) * W ^ (1 / q) :=
    hbound.trans (mul_le_mul_of_nonneg_left hsem_le (by positivity))
  let S : ℝ := (1 + R) ^ (2 / q - 1) * W ^ (-1 / q)
  have hS_pos : 0 < S := by positivity
  have h1 : (1 + R) * (1 + R) ^ (2 / q - 1) = (1 + R) ^ (2 / q) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (1 + R)]
    rw [← Real.rpow_add h1R]; congr 1; ring
  have h2 : (1 + R) ^ (1 - 2 / q) * (1 + R) ^ (2 / q - 1) = 1 := by
    rw [← Real.rpow_add h1R, show 1 - 2 / q + (2 / q - 1) = 0 by ring, Real.rpow_zero]
  have h3 : W ^ (1 / q) * W ^ (-1 / q) = 1 := by
    rw [← Real.rpow_add hW_pos, show 1 / q + -1 / q = 0 by ring, Real.rpow_zero]
  calc (1 + R) ^ (2 / q) * W ^ (-1 / q) = (1 + R) * S := by dsimp [S]; rw [← mul_assoc, h1]
    _ ≤ (C * (1 + R) ^ (1 - 2 / q) * W ^ (1 / q)) * S :=
        mul_le_mul_of_nonneg_right hstep hS_pos.le
    _ = C * ((1 + R) ^ (1 - 2 / q) * (1 + R) ^ (2 / q - 1)) * (W ^ (1 / q) * W ^ (-1 / q)) := by
        dsimp [S]; ring
    _ = C := by rw [h2, h3, mul_one, mul_one]

/-- Sharpness of the bounded-aspect-ratio assumption in the annulus Poincaré–Sobolev
inequality: for every $1 < r < 2$ and $r' = 2r/(2-r)$, no uniform constant $C > 0$ holds
across all thin annuli $A(0, 1, R) = \{1 < \|x\| < R\}$ as $R \to 1^+$. -/
theorem not_poincare_sobolev_uniform_thin_annulus {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    ¬ ∃ C > 0, ∀ {R : ℝ}, 1 < R →
      ∀ (F : Planar → ℝ),
        InHomogeneousW1q (openAnnulus (0 : Planar) 1 R) r F →
        let r' := 2 * r / (2 - r)
        let m := ⨍ x in (openAnnulus (0 : Planar) 1 R : Set Planar), F x
        (∫ x in (openAnnulus (0 : Planar) 1 R : Set Planar), |F x - m| ^ r') ^ (1 / r') ≤
          C * homogeneousW1qSeminorm (openAnnulus (0 : Planar) 1 R) r F := by
  rintro ⟨C, hC0, hC⟩
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr1' : 1 ≤ r := hr1.le
  set r' : ℝ := 2 * r / (2 - r)
  obtain ⟨hr'2, hr'0, hr'1⟩ := sobolevConj2D_props hr1 hr2
  let F : Planar → ℝ := fun z => z 0
  let V₁ : ℝ := volume.real (Metric.ball (0 : Planar) 1)
  have hV₁_pos : 0 < V₁ := volume_real_ball_pos zero_lt_one
  let K : ℝ := 2 * 2 ^ (1 + 2 / r') * C * V₁ ^ (1 / 2 : ℝ)
  have hK_pos : 0 < K := by positivity
  let ε : ℝ := min 1 ((1 / K) ^ 2 / 3)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  let R : ℝ := 1 + ε
  have hR1 : 1 < R := by dsimp [R]; linarith
  let Ω := openAnnulus (0 : Planar) 1 R
  have hΩ_b : Bornology.IsBounded (Ω : Set Planar) := isBounded_openAnnulus 0 1 R
  obtain ⟨hF_W1r, hsem_eq⟩ := proj0_inHomogeneousW1q_openAnnulus (R := R) hr1'
  have hm_zero : (⨍ x in (Ω : Set Planar), F x) = 0 := by
    rw [setAverage_eq]
    have hneg : MeasurePreserving (fun z : Planar => -z)
        (volume.restrict (Ω : Set Planar)) (volume.restrict (Ω : Set Planar)) := by
      have hmp0 : MeasurePreserving (fun z : Planar => -z) volume volume :=
        (LinearIsometryEquiv.neg ℝ (E := Planar)).measurePreserving
      refine ⟨continuous_neg.measurable, ?_⟩
      ext A hA
      rw [Measure.map_apply continuous_neg.measurable hA,
        Measure.restrict_apply (continuous_neg.measurable hA), Measure.restrict_apply hA]
      have hpre : (fun z : Planar => -z) ⁻¹' (A ∩ Ω) = ((fun z : Planar => -z) ⁻¹' A) ∩ Ω := by
        ext z; simp [Ω, mem_openAnnulus_iff]
      rw [← hpre, ← Measure.map_apply continuous_neg.measurable (hA.inter Ω.isOpen.measurableSet),
        hmp0.map_eq]
    have hint_neg : ∫ x in (Ω : Set Planar), F x = -∫ x in (Ω : Set Planar), F x := by
      have h1 := hneg.integral_comp (Homeomorph.neg Planar).measurableEmbedding F
      have hFneg : (fun z : Planar => F (-z)) = fun z => -F z := by ext z; simp [F]
      rw [hFneg, integral_neg] at h1; linarith
    have hint0 : ∫ x in (Ω : Set Planar), F x = 0 := by linarith
    rw [hint0, smul_zero]
  have hS_sub : (annulusSector₀ R : Set Planar) ⊆ (Ω : Set Planar) :=
    fun _ hz => annulusSectorQuad_le_openAnnulus (ρ := R) 0 (mem_annulusSectorQuad_iff.2 hz)
  have hint_low : (1 / 2 : ℝ) ^ r' * (volume.real (Ω : Set Planar) / 4) ≤
      ∫ x in (Ω : Set Planar), |F x| ^ r' := by
    have hF_rpow_int : IntegrableOn (fun x => |F x| ^ r') (Ω : Set Planar) volume :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.abs.rpow_const
        fun _ => Or.inr hr'0.le).continuousOn).integrableOn_compact
          hΩ_b.isCompact_closure).mono_set subset_closure
    have h1 : ∫ x in (annulusSector₀ R : Set Planar), (1 / 2 : ℝ) ^ r' ≤
        ∫ x in (annulusSector₀ R : Set Planar), |F x| ^ r' := by
      refine setIntegral_mono_on
        (integrableOn_const (hs := (hΩ_b.subset hS_sub).measure_lt_top.ne))
        (hF_rpow_int.mono_set hS_sub) (annulusSector₀ R).isOpen.measurableSet fun z hz => ?_
      rw [SetLike.mem_coe, mem_annulusSector₀_iff] at hz
      have hz0 : 1 / 2 ≤ |F z| := by
        dsimp [F]; rw [abs_of_pos (by linarith [hz.1, hz.2.2])]; linarith [hz.1, hz.2.2]
      exact Real.rpow_le_rpow (by positivity) hz0 hr'0.le
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : ∫ x in (annulusSector₀ R : Set Planar), |F x| ^ r' ≤
        ∫ x in (Ω : Set Planar), |F x| ^ r' :=
      setIntegral_mono_set hF_rpow_int (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) r')
        hS_sub.eventuallySubset
    have hpos_half : 0 < (1 / 2 : ℝ) ^ r' := Real.rpow_pos_of_pos (by norm_num) r'
    have hvol_s : volume.real (Ω : Set Planar) / 4 ≤
        volume.real (annulusSector₀ R : Set Planar) := by
      have hcov : (Ω : Set Planar) ⊆ ⋃ k : Fin 4, (annulusSectorQuad R k : Set Planar) :=
        openAnnulus_subset_iUnion_annulusSectorQuad R
      have hmeas_le : volume (Ω : Set Planar) ≤
          ∑ k : Fin 4, volume (annulusSectorQuad R k : Set Planar) :=
        (measure_mono hcov).trans (measure_iUnion_fintype_le volume _)
      have hrot_vol : ∀ k : Fin 4,
          volume (annulusSectorQuad R k : Set Planar) = volume (annulusSector₀ R : Set Planar) := by
        intro k
        have hmp := (rotQuad k).measurePreserving
        have hpre : (rotQuad k) ⁻¹' (annulusSectorQuad R k : Set Planar) =
            (annulusSector₀ R : Set Planar) := by ext z; simp [mem_annulusSectorQuad_iff]
        rw [← hpre, ← Measure.map_apply (rotQuad k).continuous.measurable
          (annulusSectorQuad R k).isOpen.measurableSet, hmp.map_eq]
      simp_rw [hrot_vol] at hmeas_le
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hmeas_le
      have hfin_s : volume (annulusSector₀ R : Set Planar) ≠ ⊤ :=
        (hΩ_b.subset hS_sub).measure_lt_top.ne
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin_s) hmeas_le
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
      dsimp [Measure.real]; norm_num at hto ⊢; linarith
    nlinarith
  have hΩ_ne : (Ω : Set Planar).Nonempty := by
    refine ⟨((1 + R) / 2) • EuclideanSpace.single 0 1, ?_⟩
    simp only [Ω, SetLike.mem_coe, mem_openAnnulus_iff, sub_zero, norm_smul,
      Real.norm_of_nonneg (by linarith : 0 ≤ (1 + R) / 2), PiLp.norm_single]
    simp; constructor <;> linarith
  have hΩ_vol_pos : 0 < volume.real (Ω : Set Planar) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Ω.isOpen.measure_pos volume hΩ_ne, hΩ_b.measure_lt_top⟩
  have hbound := hC hR1 F hF_W1r
  dsimp only at hbound
  rw [hm_zero, hsem_eq] at hbound
  simp only [sub_zero] at hbound
  let V : ℝ := volume.real (Ω : Set Planar)
  have hlow_rpow : 2 ^ (-1 - 2 / r') * V ^ (1 / r') ≤
      (∫ x in (Ω : Set Planar), |F x| ^ r') ^ (1 / r') := by
    have h4 : (4 : ℝ)⁻¹ ^ (1 / r') = 2 ^ (-2 / r') := by
      have : (4 : ℝ)⁻¹ = 2 ^ (-2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have heq : ((1 / 2 : ℝ) ^ r' * (V / 4)) ^ (1 / r') = 2 ^ (-1 - 2 / r') * V ^ (1 / r') := by
      calc ((1 / 2 : ℝ) ^ r' * (V / 4)) ^ (1 / r')
          = ((1 / 2 : ℝ) ^ r') ^ (1 / r') * (V / 4) ^ (1 / r') :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) * (V ^ (1 / r') * (4 : ℝ)⁻¹ ^ (1 / r')) := by
            rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hr'0.ne', Real.rpow_one]
            congr 1
            rw [div_eq_mul_inv, Real.mul_rpow MeasureTheory.measureReal_nonneg (by positivity)]
        _ = (2 ^ (-1 : ℝ) * 2 ^ (-2 / r')) * V ^ (1 / r') := by
            rw [h4, show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by norm_num]; ring
        _ = 2 ^ (-1 - 2 / r') * V ^ (1 / r') := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
    rw [← heq]
    exact Real.rpow_le_rpow (by positivity) hint_low (one_div_nonneg.2 hr'0.le)
  have hchain : 2 ^ (-1 - 2 / r') * V ^ (1 / r') ≤ C * V ^ (1 / r) := hlow_rpow.trans hbound
  have h1 : 1 ≤ 2 ^ (1 + 2 / r') * C * V ^ (1 / 2 : ℝ) := by
    have h2 : (2 : ℝ) ^ (1 + 2 / r') * 2 ^ (-1 - 2 / r') = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show 1 + 2 / r' + (-1 - 2 / r') = 0 by ring, Real.rpow_zero]
    have hv1 : V ^ (-1 / r') * V ^ (1 / r') = 1 := by
      rw [← Real.rpow_add hΩ_vol_pos, show -1 / r' + 1 / r' = 0 by ring, Real.rpow_zero]
    have hv2 : V ^ (-1 / r') * V ^ (1 / r) = V ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hΩ_vol_pos]; congr 1; dsimp [r']; field_simp; ring
    calc 1 = (2 ^ (1 + 2 / r') * 2 ^ (-1 - 2 / r')) * (V ^ (-1 / r') * V ^ (1 / r')) := by
          rw [h2, hv1, mul_one]
      _ = 2 ^ (1 + 2 / r') * V ^ (-1 / r') * (2 ^ (-1 - 2 / r') * V ^ (1 / r')) := by ring
      _ ≤ 2 ^ (1 + 2 / r') * V ^ (-1 / r') * (C * V ^ (1 / r)) :=
          mul_le_mul_of_nonneg_left hchain (by positivity)
      _ = 2 ^ (1 + 2 / r') * C * V ^ (1 / 2 : ℝ) := by
          rw [← hv2]; ring
  have hvol_small : V ≤ (1 / K) ^ 2 * V₁ := by
    have : R ^ 2 - 1 ≤ 3 * ε := by dsimp [R]; nlinarith [min_le_left 1 ((1 / K) ^ 2 / 3)]
    exact (volume_real_openAnnulus_le hR1).trans
      (mul_le_mul_of_nonneg_right (by linarith [min_le_right (1 : ℝ) ((1 / K) ^ 2 / 3)]) hV₁_pos.le)
  have hsqrt : V ^ (1 / 2 : ℝ) ≤ (1 / K) * V₁ ^ (1 / 2 : ℝ) := by
    calc V ^ (1 / 2 : ℝ) ≤ ((1 / K) ^ 2 * V₁) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow MeasureTheory.measureReal_nonneg hvol_small (by norm_num)
      _ = (1 / K) * V₁ ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by positivity) hV₁_pos.le,
            ← Real.rpow_natCast (1 / K) 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hcontra : 2 ^ (1 + 2 / r') * C * V ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
    calc 2 ^ (1 + 2 / r') * C * V ^ (1 / 2 : ℝ)
        ≤ 2 ^ (1 + 2 / r') * C * ((1 / K) * V₁ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (1 / 2) * (K * (1 / K)) := by dsimp [K]; ring
      _ = 1 / 2 := by rw [mul_one_div_cancel hK_pos.ne', mul_one]
  linarith

end ThinAnnulusSharpness

end PaperLib.Analysis.Sobolev

end
