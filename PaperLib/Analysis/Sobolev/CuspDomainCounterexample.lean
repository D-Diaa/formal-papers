/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoEmbedding
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Topology.Connected.PathConnected
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Algebraic Cusp Sharpness Counterexample for Fractional Sobolev Embeddings

This module constructs an explicit algebraic cusp domain `K ⊆ ℝ²` and its finite-horizon
space-time cylinder `K × (0, 1) ⊆ ℝ³` proving sharpness of the Lipschitz boundary hypothesis
for the critical fractional Sobolev embedding:
on `K = {(x₁, x₂) ∈ ℝ² | 0 < x₁ < 1, |x₂| < x₁⁴}`, the function `v(x₁, x₂) = x₁^{-11/5}` belongs
to `W^{1/4, 2}(K)` while failing critical `L^{8/3}(K)` integrability, and its time-independent lift
`w(x₁, x₂, t) = x₁^{-11/5}` belongs to `W^{1/4, 2}(K × (0, 1))` while failing critical
`L^{12/5}(K × (0, 1))` integrability.

All results rely solely on standard Lean axioms.

## Main declarations

* `MeasureTheory.exists_memWsp_cusp_not_memLp_fracSobolevConj`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

section CuspCounterexample

private def cuspDomain2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ x 0 < 1 ∧ |x 1| < x 0 ^ 4}

private def cuspProfile2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ (-11 / 5 : ℝ)

private def cuspProfile3D (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) : ℝ :=
  (z.fst 0) ^ (-11 / 5 : ℝ)

private lemma cuspDomain2D_isOpen : IsOpen cuspDomain2D := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter (isOpen_lt h1.abs (h0.pow 4)))

private lemma cuspDomain2D_isBounded : Bornology.IsBounded cuspDomain2D := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun x hx ↦ ?_
  rw [mem_ball, dist_zero_right]
  have hx0_pos : 0 < x 0 := hx.1
  have hx0_lt : x 0 < 1 := hx.2.1
  have hx1_lt : |x 1| < 1 := hx.2.2.trans_le (pow_le_one₀ hx0_pos.le hx0_lt.le)
  have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : (x 0) ^ 2 < 1 := by nlinarith
    have h2 : |x 1| ^ 2 < 1 := by nlinarith [abs_nonneg (x 1)]
    have h2' : (x 1) ^ 2 < 1 := by simpa [sq_abs] using h2
    linarith
  nlinarith [norm_nonneg x]

private lemma cuspDomain2D_isConnected : IsConnected cuspDomain2D := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hx₀_mem : x₀ ∈ cuspDomain2D := by
    refine ⟨by norm_num [x₀], by norm_num [x₀], ?_⟩
    simp [x₀]
  have hpc : IsPathConnected cuspDomain2D := by
    refine ⟨x₀, hx₀_mem, fun x hx ↦ ?_⟩
    let x_mid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, 0]
    have hx_mid_mem : x_mid ∈ cuspDomain2D := by
      refine ⟨hx.1, hx.2.1, ?_⟩
      simp [x_mid, pow_pos hx.1]
    have hjoin1 : JoinedIn cuspDomain2D x_mid x := by
      let γ : unitInterval → EuclideanSpace ℝ (Fin 2) :=
        fun t ↦ WithLp.toLp 2 ![x 0, (t : ℝ) * x 1]
      have hcont : Continuous γ := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact continuous_const
        · exact continuous_subtype_val.mul continuous_const
      refine ⟨⟨⟨γ, hcont⟩, ?_, ?_⟩, fun t ↦ ?_⟩
      · ext i; fin_cases i <;> simp [γ, x_mid]
      · ext i; fin_cases i <;> simp [γ]
      · refine ⟨hx.1, hx.2.1, ?_⟩
        change |(t : ℝ) * x 1| < x 0 ^ 4
        rw [abs_mul, abs_of_nonneg t.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans_lt hx.2.2
    have hjoin2 : JoinedIn cuspDomain2D x₀ x_mid := by
      let γ : unitInterval → EuclideanSpace ℝ (Fin 2) :=
        fun t ↦ WithLp.toLp 2 ![(1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * x 0, 0]
      have hcont : Continuous γ := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        · exact continuous_const
      refine ⟨⟨⟨γ, hcont⟩, ?_, ?_⟩, fun t ↦ ?_⟩
      · ext i; fin_cases i <;> simp [γ, x₀]
      · ext i; fin_cases i <;> simp [γ, x_mid]
      · have h_pos : 0 < (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * x 0 := by
          rcases eq_or_lt_of_le t.2.1 with h0_eq | h0_pos
          · rw [← h0_eq]; norm_num
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [t.2.2]) (by norm_num))
              (mul_pos h0_pos hx.1)
        have h_lt1 : (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * x 0 < 1 := by
          have h1' : (1 - (t : ℝ)) * (1 / 2) ≤ (1 - (t : ℝ)) * 1 := by nlinarith [t.2.2]
          rcases eq_or_lt_of_le t.2.1 with h0_eq | h0_pos
          · rw [← h0_eq]; norm_num
          · linarith [mul_lt_mul_of_pos_left hx.2.1 h0_pos]
        refine ⟨h_pos, h_lt1, ?_⟩
        change |(0 : ℝ)| < _
        rw [abs_zero]
        exact pow_pos h_pos 4
    exact hjoin2.trans hjoin1
  exact hpc.isConnected

private def cuspMap2D : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))

private lemma cuspMap2D_mp : MeasurePreserving cuspMap2D volume volume :=
  (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))

private def cuspProd2D : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (-p.1 ^ 4) (p.1 ^ 4)}

private lemma cuspProd2D_measurableSet : MeasurableSet cuspProd2D :=
  ((isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt (continuous_fst.pow 4).neg continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_fst.pow 4)))).measurableSet

private lemma cuspMap2D_preimage : cuspMap2D ⁻¹' cuspProd2D = cuspDomain2D := by
  ext x; simp [cuspProd2D, cuspDomain2D, cuspMap2D, abs_lt, and_assoc]

private lemma setLIntegral_cuspProd2D (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p in cuspProd2D, f p ∂volume =
      ∫⁻ x₁ in Set.Ioo (0 : ℝ) 1, ∫⁻ x₂ in Set.Ioo (-x₁ ^ 4) (x₁ ^ 4), f (x₁, x₂) ∂volume
        ∂volume := by
  rw [Measure.volume_eq_prod, ← lintegral_indicator cuspProd2D_measurableSet,
    lintegral_prod _ (hf.indicator cuspProd2D_measurableSet).aemeasurable]
  have h_row : ∀ x₁ : ℝ,
      (∫⁻ x₂ : ℝ, cuspProd2D.indicator f (x₁, x₂) ∂volume) =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun x₁ ↦ ∫⁻ x₂ in Set.Ioo (-x₁ ^ 4) (x₁ ^ 4), f (x₁, x₂) ∂volume) x₁ := fun x₁ ↦ by
    by_cases hx₁ : x₁ ∈ Set.Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx₁, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x₂ ↦ ?_
      by_cases hx₂ : x₂ ∈ Set.Ioo (-x₁ ^ 4) (x₁ ^ 4)
      · have hp : (x₁, x₂) ∈ cuspProd2D := ⟨hx₁, hx₂⟩
        rw [indicator_of_mem hp, indicator_of_mem hx₂]
      · have hp : (x₁, x₂) ∉ cuspProd2D := fun h ↦ hx₂ h.2
        rw [indicator_of_notMem hp, indicator_of_notMem hx₂]
    · rw [indicator_of_notMem hx₁]
      have hp : ∀ x₂ : ℝ, (x₁, x₂) ∉ cuspProd2D := fun _ h ↦ hx₁ h.1
      have h0 : ∀ x₂ : ℝ, cuspProd2D.indicator f (x₁, x₂) = 0 := fun x₂ ↦
        indicator_of_notMem (hp x₂) _
      rw [lintegral_congr h0, lintegral_zero]
  simp_rw [h_row]
  exact lintegral_indicator measurableSet_Ioo _

private lemma cuspDomain2D_eLp_lintegral {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in cuspDomain2D, ‖cuspProfile2D x‖ₑ ^ r ∂volume =
      2 * ∫⁻ x₁ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x₁ ^ (4 - (11 * r) / 5)) := by
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((p.1 ^ (-11 / 5 : ℝ)) ^ r)
  have hf_meas : Measurable f :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_fst.measurable.pow_const _).pow_const r)
  have hf_eq : Set.EqOn (fun x ↦ ‖cuspProfile2D x‖ₑ ^ r) (f ∘ cuspMap2D) cuspDomain2D := by
    intro x hx
    simp only [Function.comp_apply, f, cuspProfile2D, cuspMap2D]
    change ‖x 0 ^ (-11 / 5 : ℝ)‖ₑ ^ r = ENNReal.ofReal ((x 0 ^ (-11 / 5 : ℝ)) ^ r)
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg hx.1.le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.1.le _) hr.le]
  rw [setLIntegral_congr_fun cuspDomain2D_isOpen.measurableSet hf_eq, ← cuspMap2D_preimage]
  change ∫⁻ x in cuspMap2D ⁻¹' cuspProd2D, f (cuspMap2D x) ∂volume = _
  rw [cuspMap2D_mp.setLIntegral_comp_preimage_emb cuspMap2D.measurableEmbedding f cuspProd2D,
    setLIntegral_cuspProd2D f hf_meas]
  have hinner : Set.EqOn
      (fun x₁ ↦ ∫⁻ x₂ in Set.Ioo (-x₁ ^ 4) (x₁ ^ 4), f (x₁, x₂) ∂volume)
      (fun x₁ ↦ 2 * ENNReal.ofReal (x₁ ^ (4 - (11 * r) / 5))) (Set.Ioo (0 : ℝ) 1) := by
    intro x₁ hx₁
    dsimp only [f]
    have hx₁_pos : 0 < x₁ := hx₁.1
    rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hx₁_pos.le _) _),
      ← Real.rpow_mul hx₁_pos.le, mul_comm _ (2 * x₁ ^ 4), mul_assoc,
      ← Real.rpow_natCast x₁ 4, ← Real.rpow_add hx₁_pos, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]
    congr 2; ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner, lintegral_const_mul' _ _ (by simp)]

private lemma cuspCylinder_eLp_lintegral {r : ℝ} :
    ∫⁻ z in WithLp.equiv 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ⁻¹'
        (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1),
      ‖cuspProfile3D z‖ₑ ^ r ∂volume =
      ∫⁻ x in cuspDomain2D, ‖cuspProfile2D x‖ₑ ^ r ∂volume := by
  let Φ₃ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) × ℝ :=
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).symm
  let f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞ := fun p ↦ ‖cuspProfile2D p.1‖ₑ ^ r
  have hpull :
      ∫⁻ z in WithLp.equiv 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ⁻¹'
          (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1),
        ‖cuspProfile3D z‖ₑ ^ r ∂volume =
        ∫⁻ p in cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1, f p ∂volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 2)) ℝ).setLIntegral_comp_preimage_emb
      Φ₃.measurableEmbedding f (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1)
  rw [hpull, Measure.volume_eq_prod,
    setLIntegral_prod f
      (((((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp
        continuous_fst).measurable.pow_const _).eNorm.pow_const r).aemeasurable]
  refine setLIntegral_congr_fun cuspDomain2D_isOpen.measurableSet fun x _ ↦ ?_
  dsimp only [f]
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

private lemma lintegral_Ioo_rpow_lt_top {q : ℝ} (hq : -1 < q) :
    ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ q) ∂volume < ⊤ :=
  ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := q) (t := 1) one_pos).mpr
    hq).setLIntegral_lt_top

private lemma lintegral_Ioo_rpow_eq_top {q : ℝ} (hq : q ≤ -1) :
    ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ q) ∂volume = ⊤ := by
  by_contra htop
  have h1 : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) ∂volume < ⊤ :=
    (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hq)).trans_lt (lt_top_iff_ne_top.mpr htop)
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioo 0 1) volume := by
    refine ⟨(Measurable.pow_const measurable_id (-1 : ℝ)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]).trans_lt h1
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) (t := 1) one_pos).mp hint]

private lemma cusp2D_y1_kernel_bound {x₁ : ℝ} (hx1_0 : 0 < x₁) :
    ∫⁻ y₁ in Set.Ioo x₁ 1,
      ENNReal.ofReal ((x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
        y₁ ^ (4 : ℝ) * (y₁ - x₁) ^ (-5 / 2 : ℝ)) ∂volume ≤
      ENNReal.ofReal (4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ) +
        (2 * (11 / 5 : ℝ) ^ 2 * 16) * x₁ ^ (-12 / 5 : ℝ)) := by
  have hsub : Set.Ioo x₁ 1 ⊆ Set.Ioo x₁ (min 1 (2 * x₁)) ∪ Set.Ico (2 * x₁) 1 := by
    intro y hy
    rcases lt_or_ge y (2 * x₁) with hlt | hge
    · exact Or.inl ⟨hy.1, lt_min hy.2 hlt⟩
    · exact Or.inr ⟨hge, hy.2⟩
  have hfar : ∫⁻ y₁ in Set.Ico (2 * x₁) 1,
      ENNReal.ofReal ((x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
        y₁ ^ (4 : ℝ) * (y₁ - x₁) ^ (-5 / 2 : ℝ)) ∂volume ≤
      ENNReal.ofReal (4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ)) := by
    have hpt : ∀ y₁ ∈ Set.Ico (2 * x₁) 1,
        ENNReal.ofReal ((x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
          y₁ ^ (4 : ℝ) * (y₁ - x₁) ^ (-5 / 2 : ℝ)) ≤
        ENNReal.ofReal (4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ)) := by
      intro y₁ ⟨hy_ge, hy_lt⟩
      refine ENNReal.ofReal_le_ofReal ?_
      have hy_pos : 0 < y₁ := by linarith
      have hdiff_le : (x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 ≤ x₁ ^ (-22 / 5 : ℝ) := by
        have hy_le_x : y₁ ^ (-11 / 5 : ℝ) ≤ x₁ ^ (-11 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hx1_0 (by linarith) (by norm_num)
        have hdiff_nn : 0 ≤ x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ) := sub_nonneg.mpr hy_le_x
        have hdiff_ub : x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ) ≤ x₁ ^ (-11 / 5 : ℝ) :=
          sub_le_self _ (Real.rpow_nonneg hy_pos.le _)
        have hsq := pow_le_pow_left₀ hdiff_nn hdiff_ub 2
        exact hsq.trans_eq (by
          rw [← Real.rpow_natCast (x₁ ^ (-11 / 5 : ℝ)) 2, ← Real.rpow_mul hx1_0.le]; norm_num)
      have hrpow_gap : (y₁ - x₁) ^ (-5 / 2 : ℝ) ≤ (y₁ / 2) ^ (-5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      have hhalf : (y₁ / 2) ^ (-5 / 2 : ℝ) = (4 * Real.sqrt 2) * y₁ ^ (-5 / 2 : ℝ) := by
        rw [Real.div_rpow hy_pos.le zero_le_two, div_eq_mul_inv,
          ← Real.rpow_neg zero_le_two, mul_comm]
        congr 1
        rw [show -(-5 / 2 : ℝ) = 2 + (1 / 2 : ℝ) by norm_num, Real.rpow_add zero_lt_two,
          ← Real.sqrt_eq_rpow]
        norm_num
      have hy_prod : y₁ ^ (4 : ℝ) * (y₁ - x₁) ^ (-5 / 2 : ℝ) ≤ 4 * Real.sqrt 2 := by
        calc y₁ ^ (4 : ℝ) * (y₁ - x₁) ^ (-5 / 2 : ℝ)
            ≤ y₁ ^ (4 : ℝ) * ((4 * Real.sqrt 2) * y₁ ^ (-5 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hrpow_gap.trans_eq hhalf) (Real.rpow_nonneg hy_pos.le _)
          _ = (4 * Real.sqrt 2) * (y₁ ^ (4 : ℝ) * y₁ ^ (-5 / 2 : ℝ)) := by ring
          _ = (4 * Real.sqrt 2) * y₁ ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add hy_pos]; norm_num
          _ ≤ (4 * Real.sqrt 2) * 1 :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_one hy_pos.le hy_lt.le (by norm_num))
                (by positivity)
          _ = 4 * Real.sqrt 2 := mul_one _
      calc (x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
            y₁ ^ (4 : ℝ) * (y₁ - x₁) ^ (-5 / 2 : ℝ)
          ≤ x₁ ^ (-22 / 5 : ℝ) * (4 * Real.sqrt 2) := by
            rw [mul_assoc]
            exact mul_le_mul hdiff_le hy_prod
              (mul_nonneg (Real.rpow_nonneg hy_pos.le _) (Real.rpow_nonneg (by linarith) _))
              (Real.rpow_nonneg hx1_0.le _)
        _ = 4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ) := by ring
    refine (setLIntegral_mono' measurableSet_Ico hpt).trans ?_
    rw [setLIntegral_const, Real.volume_Ico]
    by_cases hle : 2 * x₁ ≤ 1
    · rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        calc 4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ) * (1 - 2 * x₁)
            ≤ 4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ) := mul_one _)
    · have h0 : ENNReal.ofReal (1 - 2 * x₁) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
      rw [h0, mul_zero]
      exact bot_le
  have hnear : ∫⁻ y₁ in Set.Ioo x₁ (min 1 (2 * x₁)),
      ENNReal.ofReal ((x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
        y₁ ^ (4 : ℝ) * (y₁ - x₁) ^ (-5 / 2 : ℝ)) ∂volume ≤
      ENNReal.ofReal ((2 * (11 / 5 : ℝ) ^ 2 * 16) * x₁ ^ (-12 / 5 : ℝ)) := by
    have hpt : ∀ y₁ ∈ Set.Ioo x₁ (min 1 (2 * x₁)),
        ENNReal.ofReal ((x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
          y₁ ^ (4 : ℝ) * (y₁ - x₁) ^ (-5 / 2 : ℝ)) ≤
        ENNReal.ofReal (((11 / 5 : ℝ) ^ 2 * 16 * x₁ ^ (-12 / 5 : ℝ)) *
          (y₁ - x₁) ^ (-1 / 2 : ℝ)) := by
      intro y₁ ⟨hy_gt, hy_lt⟩
      refine ENNReal.ofReal_le_ofReal ?_
      have hy_pos : 0 < y₁ := hx1_0.trans hy_gt
      have hy_lt2x : y₁ < 2 * x₁ := lt_of_lt_of_le hy_lt (min_le_right _ _)
      have hgap_pos : 0 < y₁ - x₁ := sub_pos.mpr hy_gt
      have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ (-11 / 5 : ℝ)) (Set.Icc x₁ y₁) :=
        ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by linarith [ht.1])
      have hf_deriv : ∀ t ∈ Set.Ioo x₁ y₁,
          HasDerivAt (fun t : ℝ ↦ t ^ (-11 / 5 : ℝ))
            ((-11 / 5 : ℝ) * t ^ (-16 / 5 : ℝ)) t := fun t ht ↦ by
        convert Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0)) using 2
        norm_num
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope _ _ hy_gt hf_cont hf_deriv
      have hdiff_eq : x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ) =
          (11 / 5 : ℝ) * ξ ^ (-16 / 5 : ℝ) * (y₁ - x₁) := by
        have h1 : y₁ ^ (-11 / 5 : ℝ) - x₁ ^ (-11 / 5 : ℝ) =
            (-11 / 5 : ℝ) * ξ ^ (-16 / 5 : ℝ) * (y₁ - x₁) := by
          rw [hξ_eq, div_mul_cancel₀ _ hgap_pos.ne']
        linarith
      have hdiff_le : x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ) ≤
          (11 / 5 : ℝ) * x₁ ^ (-16 / 5 : ℝ) * (y₁ - x₁) := by
        rw [hdiff_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hx1_0 hξ_mem.1.le (by norm_num)) (by norm_num))
          hgap_pos.le
      have hdiff_nn : 0 ≤ x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ) :=
        sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hx1_0 hy_gt.le (by norm_num))
      have hsq : (x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 ≤
          (11 / 5 : ℝ) ^ 2 * x₁ ^ (-32 / 5 : ℝ) * (y₁ - x₁) ^ 2 := by
        calc (x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2
            ≤ ((11 / 5 : ℝ) * x₁ ^ (-16 / 5 : ℝ) * (y₁ - x₁)) ^ 2 :=
              pow_le_pow_left₀ hdiff_nn hdiff_le 2
          _ = (11 / 5 : ℝ) ^ 2 * ((x₁ ^ (-16 / 5 : ℝ)) ^ 2) * (y₁ - x₁) ^ 2 := by ring
          _ = (11 / 5 : ℝ) ^ 2 * x₁ ^ (-32 / 5 : ℝ) * (y₁ - x₁) ^ 2 := by
              rw [← Real.rpow_natCast (x₁ ^ (-16 / 5 : ℝ)) 2, ← Real.rpow_mul hx1_0.le]; norm_num
      have hy4_le : y₁ ^ (4 : ℝ) ≤ 16 * x₁ ^ (4 : ℝ) := by
        calc y₁ ^ (4 : ℝ) ≤ (2 * x₁) ^ (4 : ℝ) :=
              Real.rpow_le_rpow hy_pos.le hy_lt2x.le (by norm_num)
          _ = (2 : ℝ) ^ (4 : ℝ) * x₁ ^ (4 : ℝ) := Real.mul_rpow zero_le_two hx1_0.le
          _ = 16 * x₁ ^ (4 : ℝ) := by norm_num
      have hgap_mul : (y₁ - x₁) ^ 2 * (y₁ - x₁) ^ (-5 / 2 : ℝ) = (y₁ - x₁) ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (y₁ - x₁) 2, ← Real.rpow_add hgap_pos]; norm_num
      have hx_mul : x₁ ^ (-32 / 5 : ℝ) * x₁ ^ (4 : ℝ) = x₁ ^ (-12 / 5 : ℝ) := by
        rw [← Real.rpow_add hx1_0]; norm_num
      calc (x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
            y₁ ^ (4 : ℝ) * (y₁ - x₁) ^ (-5 / 2 : ℝ)
          ≤ ((11 / 5 : ℝ) ^ 2 * x₁ ^ (-32 / 5 : ℝ) * (y₁ - x₁) ^ 2) *
              (16 * x₁ ^ (4 : ℝ)) * (y₁ - x₁) ^ (-5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hsq hy4_le (Real.rpow_nonneg hy_pos.le _) (by positivity))
              (Real.rpow_nonneg hgap_pos.le _)
        _ = (11 / 5 : ℝ) ^ 2 * 16 * (x₁ ^ (-32 / 5 : ℝ) * x₁ ^ (4 : ℝ)) *
              ((y₁ - x₁) ^ 2 * (y₁ - x₁) ^ (-5 / 2 : ℝ)) := by ring
        _ = ((11 / 5 : ℝ) ^ 2 * 16 * x₁ ^ (-12 / 5 : ℝ)) * (y₁ - x₁) ^ (-1 / 2 : ℝ) := by
            rw [hx_mul, hgap_mul]
    refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
    have hc : Set.EqOn
        (fun y₁ : ℝ ↦ ENNReal.ofReal (((11 / 5 : ℝ) ^ 2 * 16 * x₁ ^ (-12 / 5 : ℝ)) *
          (y₁ - x₁) ^ (-1 / 2 : ℝ)))
        (fun y₁ : ℝ ↦ ENNReal.ofReal ((11 / 5 : ℝ) ^ 2 * 16 * x₁ ^ (-12 / 5 : ℝ)) *
          ENNReal.ofReal ((y₁ - x₁) ^ (-1 / 2 : ℝ)))
        (Set.Ioo x₁ (min 1 (2 * x₁))) := fun _ _ ↦ ENNReal.ofReal_mul (by positivity)
    rw [setLIntegral_congr_fun measurableSet_Ioo hc,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpre : (fun y : ℝ ↦ y - x₁) ⁻¹' Set.Ioo 0 (min 1 (2 * x₁) - x₁) =
        Set.Ioo x₁ (min 1 (2 * x₁)) := by ext y; simp [Set.mem_Ioo]
    have hshift : ∫⁻ y₁ in Set.Ioo x₁ (min 1 (2 * x₁)),
          ENNReal.ofReal ((y₁ - x₁) ^ (-1 / 2 : ℝ)) ∂volume =
        ∫⁻ u in Set.Ioo 0 (min 1 (2 * x₁) - x₁), ENNReal.ofReal (u ^ (-1 / 2 : ℝ)) ∂volume := by
      rw [← hpre]
      exact (measurePreserving_sub_right (volume : Measure ℝ) x₁).setLIntegral_comp_preimage_emb
        (Homeomorph.subRight x₁).toMeasurableEquiv.measurableEmbedding
        (fun u : ℝ ↦ ENNReal.ofReal (u ^ (-1 / 2 : ℝ))) (Set.Ioo 0 (min 1 (2 * x₁) - x₁))
    have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Set.Ioo 0 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1 / 2) (t := 1) one_pos).mpr (by norm_num)
    have hu_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 1)] (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ Real.rpow_nonneg hu.1.le _
    have hu_eq : ∫⁻ u in Set.Ioo 0 1, ENNReal.ofReal (u ^ (-1 / 2 : ℝ)) ∂volume =
        ENNReal.ofReal 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u.integrable hu_nn,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by norm_num))]
      norm_num
    rw [hshift]
    calc ENNReal.ofReal ((11 / 5 : ℝ) ^ 2 * 16 * x₁ ^ (-12 / 5 : ℝ)) *
          ∫⁻ u in Set.Ioo 0 (min 1 (2 * x₁) - x₁),
            ENNReal.ofReal (u ^ (-1 / 2 : ℝ)) ∂volume
        ≤ ENNReal.ofReal ((11 / 5 : ℝ) ^ 2 * 16 * x₁ ^ (-12 / 5 : ℝ)) *
            ∫⁻ u in Set.Ioo 0 1, ENNReal.ofReal (u ^ (-1 / 2 : ℝ)) ∂volume :=
          mul_le_mul_right (lintegral_mono_set
            (Set.Ioo_subset_Ioo le_rfl (by linarith [min_le_left 1 (2 * x₁)]))) _
      _ = ENNReal.ofReal ((2 * (11 / 5 : ℝ) ^ 2 * 16) * x₁ ^ (-12 / 5 : ℝ)) := by
          rw [hu_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ∫⁻ y₁ in Set.Ioo x₁ 1,
        ENNReal.ofReal ((x₁ ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
          y₁ ^ (4 : ℝ) * (y₁ - x₁) ^ (-5 / 2 : ℝ)) ∂volume
      ≤ _ := (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal ((2 * (11 / 5 : ℝ) ^ 2 * 16) * x₁ ^ (-12 / 5 : ℝ)) +
          ENNReal.ofReal (4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ)) := add_le_add hnear hfar
    _ = ENNReal.ofReal (4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ) +
          (2 * (11 / 5 : ℝ) ^ 2 * 16) * x₁ ^ (-12 / 5 : ℝ)) := by
        rw [add_comm, ← ENNReal.ofReal_add (by positivity) (by positivity)]

private lemma cusp2D_gagliardoEnergy_ne_top :
    gagliardoEnergy 2 (1 / 4) cuspDomain2D cuspProfile2D ≠ ⊤ := by
  have hexp : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + (2 : ℝ) * (1 / 4 : ℝ) =
      5 / 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [gagliardoEnergy_def, hexp]
  let K_up : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x y ↦
    if x 0 < y 0 then
      ENNReal.ofReal ((x 0 ^ (-11 / 5 : ℝ) - y 0 ^ (-11 / 5 : ℝ)) ^ 2 *
        (y 0 - x 0) ^ (-5 / 2 : ℝ))
    else 0
  have hK_up_meas : Measurable (Function.uncurry K_up) := by
    have h0_fst : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p.1 0 :=
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst |>.measurable
    have h0_snd : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p.2 0 :=
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd |>.measurable
    have hlt_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        p.1 0 < p.2 0} :=
      (isOpen_lt
        (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst)
        (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd)).measurableSet
    refine Measurable.ite hlt_meas ?_ measurable_const
    exact ENNReal.continuous_ofReal.measurable.comp
      ((((h0_fst.pow_const _).sub (h0_snd.pow_const _)).pow_const 2).mul
        ((h0_snd.sub h0_fst).pow_const _))
  have h_one_side : ∀ a b : EuclideanSpace ℝ (Fin 2), a 0 < b 0 →
      ‖cuspProfile2D a - cuspProfile2D b‖ₑ ^ (2 : ℝ) / ‖a - b‖ₑ ^ (5 / 2 : ℝ) ≤ K_up a b := by
    intro a b hab
    have hgap_pos : 0 < b 0 - a 0 := sub_pos.mpr hab
    have hgap_le : b 0 - a 0 ≤ ‖a - b‖ := by
      have hsq : ‖a - b‖ ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (a - b), sq_nonneg (a 1 - b 1)]
    have hden_le : (‖a - b‖ₑ ^ (5 / 2 : ℝ))⁻¹ ≤ ENNReal.ofReal ((b 0 - a 0) ^ (-5 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_rpow_of_pos hgap_pos, show (-5 / 2 : ℝ) = -(5 / 2) by norm_num,
        ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
        ((ofReal_norm (a - b)).symm ▸ ENNReal.ofReal_le_ofReal hgap_le) (by norm_num))
    have hnum_eq : ‖cuspProfile2D a - cuspProfile2D b‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((a 0 ^ (-11 / 5 : ℝ) - b 0 ^ (-11 / 5 : ℝ)) ^ 2) := by
      rw [← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
      have hsq : |cuspProfile2D a - cuspProfile2D b| ^ (2 : ℝ) =
          (a 0 ^ (-11 / 5 : ℝ) - b 0 ^ (-11 / 5 : ℝ)) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
        rfl
      rw [hsq]
    rw [div_eq_mul_inv, hnum_eq]
    calc ENNReal.ofReal ((a 0 ^ (-11 / 5 : ℝ) - b 0 ^ (-11 / 5 : ℝ)) ^ 2) *
          (‖a - b‖ₑ ^ (5 / 2 : ℝ))⁻¹
        ≤ ENNReal.ofReal ((a 0 ^ (-11 / 5 : ℝ) - b 0 ^ (-11 / 5 : ℝ)) ^ 2) *
            ENNReal.ofReal ((b 0 - a 0) ^ (-5 / 2 : ℝ)) := mul_le_mul_right hden_le _
      _ = ENNReal.ofReal ((a 0 ^ (-11 / 5 : ℝ) - b 0 ^ (-11 / 5 : ℝ)) ^ 2 *
            (b 0 - a 0) ^ (-5 / 2 : ℝ)) := (ENNReal.ofReal_mul (sq_nonneg _)).symm
      _ = K_up a b := by
          change _ = ite (a 0 < b 0) _ _
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hab))]
  have hpt_add : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (5 / 2 : ℝ) ≤
        K_up x y + K_up y x := by
    intro x y
    rcases lt_trichotomy (x 0) (y 0) with hlt | heq | hgt
    · exact (h_one_side x y hlt).trans le_self_add
    · simp [cuspProfile2D, heq, ENNReal.zero_rpow_of_pos zero_lt_two]
    · have hsym : ‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (5 / 2 : ℝ) =
          ‖cuspProfile2D y - cuspProfile2D x‖ₑ ^ (2 : ℝ) / ‖y - x‖ₑ ^ (5 / 2 : ℝ) := by
        rw [← ofReal_norm (cuspProfile2D x - cuspProfile2D y), ← ofReal_norm (x - y),
          norm_sub_rev (cuspProfile2D x), norm_sub_rev x y, ofReal_norm, ofReal_norm]
      rw [hsym]
      exact (h_one_side y x hgt).trans le_add_self
  have h_le_sum : ∫⁻ x in cuspDomain2D, ∫⁻ y in cuspDomain2D,
        ‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (5 / 2 : ℝ) ∂volume
          ∂volume ≤
      2 * ∫⁻ x in cuspDomain2D, ∫⁻ y in cuspDomain2D, K_up x y ∂volume ∂volume := by
    have h1 : ∫⁻ x in cuspDomain2D, ∫⁻ y in cuspDomain2D,
          ‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (5 / 2 : ℝ) ∂volume
            ∂volume ≤
        ∫⁻ x in cuspDomain2D, ∫⁻ y in cuspDomain2D, K_up x y ∂volume ∂volume +
          ∫⁻ x in cuspDomain2D, ∫⁻ y in cuspDomain2D, K_up y x ∂volume ∂volume := by
      have hinner : ∀ x ∈ cuspDomain2D,
          ∫⁻ y in cuspDomain2D,
            ‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (5 / 2 : ℝ) ∂volume ≤
          ∫⁻ y in cuspDomain2D, K_up x y ∂volume +
            ∫⁻ y in cuspDomain2D, K_up y x ∂volume := fun x _ ↦
        (setLIntegral_mono' cuspDomain2D_isOpen.measurableSet fun y _ ↦ hpt_add x y).trans_eq
          (lintegral_add_left (hK_up_meas.comp (measurable_const.prodMk measurable_id)) _)
      refine (setLIntegral_mono' cuspDomain2D_isOpen.measurableSet hinner).trans_eq ?_
      exact lintegral_add_left hK_up_meas.lintegral_prod_right' _
    have hK_swap_meas : Measurable (Function.uncurry fun x y ↦ K_up y x) :=
      hK_up_meas.comp (measurable_snd.prodMk measurable_fst)
    have hswap : ∫⁻ x in cuspDomain2D, ∫⁻ y in cuspDomain2D, K_up y x ∂volume ∂volume =
        ∫⁻ x in cuspDomain2D, ∫⁻ y in cuspDomain2D, K_up x y ∂volume ∂volume :=
      lintegral_lintegral_swap hK_swap_meas.aemeasurable
    rw [hswap, ← two_mul] at h1
    exact h1
  have hK_up_bound : ∫⁻ x in cuspDomain2D, ∫⁻ y in cuspDomain2D, K_up x y ∂volume ∂volume < ⊤ := by
    let bound_fn : ℝ → ℝ≥0∞ := fun x₁ ↦
      ENNReal.ofReal (2 * (4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ) +
        (2 * (11 / 5 : ℝ) ^ 2 * 16) * x₁ ^ (-12 / 5 : ℝ)))
    have hinner_y : ∀ x ∈ cuspDomain2D,
        ∫⁻ y in cuspDomain2D, K_up x y ∂volume ≤ bound_fn (x 0) := by
      intro x hx
      have hx0 : 0 < x 0 := hx.1
      let g_y : ℝ × ℝ → ℝ≥0∞ := fun p ↦
        if x 0 < p.1 then
          ENNReal.ofReal ((x 0 ^ (-11 / 5 : ℝ) - p.1 ^ (-11 / 5 : ℝ)) ^ 2 *
            (p.1 - x 0) ^ (-5 / 2 : ℝ))
        else 0
      have hg_meas : Measurable g_y := Measurable.ite
        (isOpen_lt continuous_const continuous_fst).measurableSet
        (ENNReal.continuous_ofReal.measurable.comp
          ((((measurable_const.sub (continuous_fst.measurable.pow_const _)).pow_const 2)).mul
            ((continuous_fst.sub continuous_const).measurable.pow_const _)))
        measurable_const
      have h_pull : ∫⁻ y in cuspDomain2D, K_up x y ∂volume =
          ∫⁻ p in cuspProd2D, g_y p ∂volume := by
        rw [← cuspMap2D_preimage]
        exact cuspMap2D_mp.setLIntegral_comp_preimage_emb
          cuspMap2D.measurableEmbedding g_y cuspProd2D
      rw [h_pull, setLIntegral_cuspProd2D g_y hg_meas]
      have hy_row : ∀ y₁ : ℝ,
          (∫⁻ y₂ in Set.Ioo (-y₁ ^ 4) (y₁ ^ 4), g_y (y₁, y₂) ∂volume) =
            if y₁ ∈ Set.Ioo (x 0) 1 then
              2 * ENNReal.ofReal ((x 0 ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
                y₁ ^ (4 : ℝ) * (y₁ - x 0) ^ (-5 / 2 : ℝ))
            else
              (if x 0 < y₁ then
                ENNReal.ofReal (2 * y₁ ^ (4 : ℝ) *
                  ((x 0 ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
                    (y₁ - x 0) ^ (-5 / 2 : ℝ)))
              else 0) := fun y₁ ↦ by
        by_cases hxy₁ : x 0 < y₁
        · have hy₁_pos : 0 < y₁ := hx0.trans hxy₁
          have h_if : ∀ y₂ : ℝ, g_y (y₁, y₂) =
              ENNReal.ofReal ((x 0 ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
                (y₁ - x 0) ^ (-5 / 2 : ℝ)) := fun _ ↦
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxy₁))
          simp_rw [h_if]
          rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
          by_cases hy₁ : y₁ ∈ Set.Ioo (x 0) 1
          · have h_alg : (x 0 ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
                  (y₁ - x 0) ^ (-5 / 2 : ℝ) * (2 * y₁ ^ 4) =
                2 * ((x 0 ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
                  y₁ ^ (4 : ℝ) * (y₁ - x 0) ^ (-5 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast y₁ 4]; ring_nf
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy₁)),
              ← ENNReal.ofReal_mul (by positivity), h_alg,
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hy₁ h)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxy₁)),
              ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast y₁ 4]
            congr 1; ring_nf
        · have h_if : ∀ y₂ : ℝ, g_y (y₁, y₂) = 0 := fun _ ↦
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy₁ h))
          have hy₁_not : y₁ ∉ Set.Ioo (x 0) 1 := fun h ↦ hxy₁ h.1
          simp_rw [h_if, lintegral_zero]
          simp [hxy₁, hy₁_not]
      have h_sub_row : Set.EqOn
          (fun y₁ ↦ ∫⁻ y₂ in Set.Ioo (-y₁ ^ 4) (y₁ ^ 4), g_y (y₁, y₂) ∂volume)
          (fun y₁ ↦
            if y₁ ∈ Set.Ioo (x 0) 1 then
              2 * ENNReal.ofReal ((x 0 ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
                y₁ ^ (4 : ℝ) * (y₁ - x 0) ^ (-5 / 2 : ℝ))
            else 0)
          (Set.Ioo (0 : ℝ) 1) := by
        intro y₁ hy₁
        dsimp only
        rw [hy_row y₁]
        by_cases h : x 0 < y₁
        · have hmem : y₁ ∈ Set.Ioo (x 0) 1 := ⟨h, hy₁.2⟩
          simp [hmem]
        · have hnot : y₁ ∉ Set.Ioo (x 0) 1 := fun h' ↦ h h'.1
          simp [h, hnot]
      rw [setLIntegral_congr_fun measurableSet_Ioo h_sub_row]
      have hsplit_eq : ∫⁻ y₁ in Set.Ioo (0 : ℝ) 1,
            (if y₁ ∈ Set.Ioo (x 0) 1 then
              2 * ENNReal.ofReal ((x 0 ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
                y₁ ^ (4 : ℝ) * (y₁ - x 0) ^ (-5 / 2 : ℝ))
            else 0) ∂volume =
          2 * ∫⁻ y₁ in Set.Ioo (x 0) 1,
            ENNReal.ofReal ((x 0 ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
              y₁ ^ (4 : ℝ) * (y₁ - x 0) ^ (-5 / 2 : ℝ)) ∂volume := by
        have hind : (fun y₁ : ℝ ↦
            if y₁ ∈ Set.Ioo (x 0) 1 then
              2 * ENNReal.ofReal ((x 0 ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
                y₁ ^ (4 : ℝ) * (y₁ - x 0) ^ (-5 / 2 : ℝ))
            else 0) =
            (Set.Ioo (x 0) 1).indicator (fun y₁ ↦
              2 * ENNReal.ofReal ((x 0 ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
                y₁ ^ (4 : ℝ) * (y₁ - x 0) ^ (-5 / 2 : ℝ))) := by
          ext y₁; by_cases h : y₁ ∈ Set.Ioo (x 0) 1 <;> simp [h]
        rw [hind, ← lintegral_indicator measurableSet_Ioo, indicator_indicator,
          Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo hx0.le le_rfl),
          lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ (by simp)]
      rw [hsplit_eq]
      calc 2 * ∫⁻ y₁ in Set.Ioo (x 0) 1,
              ENNReal.ofReal ((x 0 ^ (-11 / 5 : ℝ) - y₁ ^ (-11 / 5 : ℝ)) ^ 2 *
                y₁ ^ (4 : ℝ) * (y₁ - x 0) ^ (-5 / 2 : ℝ)) ∂volume
          ≤ 2 * ENNReal.ofReal (4 * Real.sqrt 2 * x 0 ^ (-22 / 5 : ℝ) +
              (2 * (11 / 5 : ℝ) ^ 2 * 16) * x 0 ^ (-12 / 5 : ℝ)) :=
            mul_le_mul_right (cusp2D_y1_kernel_bound hx0) 2
        _ = bound_fn (x 0) := by
            dsimp only [bound_fn]
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have houter : ∫⁻ x in cuspDomain2D, bound_fn (x 0) ∂volume < ⊤ := by
      let h_fun : ℝ × ℝ → ℝ≥0∞ := fun p ↦ bound_fn p.1
      have hh_meas : Measurable h_fun :=
        ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.mul
            ((measurable_const.mul (continuous_fst.measurable.pow_const _)).add
              (measurable_const.mul (continuous_fst.measurable.pow_const _))))
      have hpull : ∫⁻ x in cuspDomain2D, bound_fn (x 0) ∂volume =
          ∫⁻ p in cuspProd2D, h_fun p ∂volume := by
        rw [← cuspMap2D_preimage]
        exact cuspMap2D_mp.setLIntegral_comp_preimage_emb
          cuspMap2D.measurableEmbedding h_fun cuspProd2D
      rw [hpull, setLIntegral_cuspProd2D h_fun hh_meas]
      have hrow_eq : Set.EqOn
          (fun x₁ ↦ ∫⁻ x₂ in Set.Ioo (-x₁ ^ 4) (x₁ ^ 4), h_fun (x₁, x₂) ∂volume)
          (fun x₁ ↦
            ENNReal.ofReal (4 * Real.sqrt 2 * 4) * ENNReal.ofReal (x₁ ^ (-2 / 5 : ℝ)) +
            ENNReal.ofReal (4 * (2 * (11 / 5 : ℝ) ^ 2 * 16)) * ENNReal.ofReal (x₁ ^ (8 / 5 : ℝ)))
          (Set.Ioo (0 : ℝ) 1) := by
        intro x₁ hx₁
        dsimp only [h_fun, bound_fn]
        have hx₁_pos : 0 < x₁ := hx₁.1
        have hx₁_nn : 0 ≤ x₁ := hx₁_pos.le
        rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
        have hpow1 : x₁ ^ (-22 / 5 : ℝ) * x₁ ^ 4 = x₁ ^ (-2 / 5 : ℝ) := by
          rw [← Real.rpow_natCast x₁ 4, ← Real.rpow_add hx₁_pos]; norm_num
        have hpow2 : x₁ ^ (-12 / 5 : ℝ) * x₁ ^ 4 = x₁ ^ (8 / 5 : ℝ) := by
          rw [← Real.rpow_natCast x₁ 4, ← Real.rpow_add hx₁_pos]; norm_num
        have heq : 2 * (4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ) +
                (2 * (11 / 5 : ℝ) ^ 2 * 16) * x₁ ^ (-12 / 5 : ℝ)) * (2 * x₁ ^ 4) =
              4 * Real.sqrt 2 * 4 * x₁ ^ (-2 / 5 : ℝ) +
                (4 * (2 * (11 / 5 : ℝ) ^ 2 * 16)) * x₁ ^ (8 / 5 : ℝ) := by
          calc 2 * (4 * Real.sqrt 2 * x₁ ^ (-22 / 5 : ℝ) +
                  (2 * (11 / 5 : ℝ) ^ 2 * 16) * x₁ ^ (-12 / 5 : ℝ)) * (2 * x₁ ^ 4)
              = 4 * Real.sqrt 2 * 4 * (x₁ ^ (-22 / 5 : ℝ) * x₁ ^ 4) +
                  (4 * (2 * (11 / 5 : ℝ) ^ 2 * 16)) * (x₁ ^ (-12 / 5 : ℝ) * x₁ ^ 4) := by ring
            _ = _ := by rw [hpow1, hpow2]
        rw [heq, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 4 * Real.sqrt 2 * 4) (by positivity),
          ENNReal.ofReal_mul (p := 4 * (2 * (11 / 5 : ℝ) ^ 2 * 16)) (by positivity)]
      have hm1 : Measurable fun x : ℝ ↦
          ENNReal.ofReal (4 * Real.sqrt 2 * 4) * ENNReal.ofReal (x ^ (-2 / 5 : ℝ)) :=
        measurable_const.mul
          (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const _))
      rw [setLIntegral_congr_fun measurableSet_Ioo hrow_eq, lintegral_add_left hm1,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioo_rpow_lt_top (by norm_num)),
         ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioo_rpow_lt_top (by norm_num))⟩
    exact (setLIntegral_mono' cuspDomain2D_isOpen.measurableSet hinner_y).trans_lt houter
  exact (h_le_sum.trans_lt (ENNReal.mul_lt_top (by simp) hK_up_bound)).ne

private lemma time_kernel_double_integral_le {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ t' in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((Δ ^ 2 + (t - t') ^ 2) ^ (-7 / 4 : ℝ)) ∂volume ∂volume ≤
      ENNReal.ofReal ((14 / 5 : ℝ) * Δ ^ (-5 / 2 : ℝ)) := by
  have hinner : ∀ t : ℝ,
      ∫⁻ t' in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((Δ ^ 2 + (t - t') ^ 2) ^ (-7 / 4 : ℝ)) ∂volume ≤
        ENNReal.ofReal ((14 / 5 : ℝ) * Δ ^ (-5 / 2 : ℝ)) := by
    intro t
    set g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((Δ ^ 2 + u ^ 2) ^ (-7 / 4 : ℝ))
    have hshift : ∫⁻ t' in Set.Ioo (0 : ℝ) 1, g (t - t') ∂volume ≤ ∫⁻ u : ℝ, g u ∂volume :=
      (setLIntegral_le_lintegral _ _).trans_eq (lintegral_sub_left_eq_self g t)
    have hsub : (Set.univ : Set ℝ) ⊆ Set.Icc (-Δ) Δ ∪ (Set.Iio (-Δ) ∪ Set.Ioi Δ) := by
      intro u _
      by_cases h1 : u < -Δ
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : Δ < u
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨not_lt.mp h1, not_lt.mp h2⟩
    have h_univ : ∫⁻ u : ℝ, g u ∂volume ≤
        ∫⁻ u in Set.Icc (-Δ) Δ, g u ∂volume +
          (∫⁻ u in Set.Iio (-Δ), g u ∂volume + ∫⁻ u in Set.Ioi Δ, g u ∂volume) := by
      rw [← setLIntegral_univ]
      exact (lintegral_mono_set hsub).trans
        ((lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _)))
    have hmid : ∫⁻ u in Set.Icc (-Δ) Δ, g u ∂volume ≤ ENNReal.ofReal (2 * Δ ^ (-5 / 2 : ℝ)) := by
      have hpt : ∀ u : ℝ, g u ≤ ENNReal.ofReal (Δ ^ (-7 / 2 : ℝ)) := fun u ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (Δ ^ 2 + u ^ 2) ^ (-7 / 4 : ℝ)
            ≤ (Δ ^ 2) ^ (-7 / 4 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity)
              (le_add_of_nonneg_right (sq_nonneg u)) (by norm_num)
          _ = Δ ^ (-7 / 2 : ℝ) := by
              rw [← Real.rpow_natCast Δ 2, ← Real.rpow_mul hΔ.le]; norm_num
      refine (setLIntegral_mono_ae measurable_const.aemeasurable
        (ae_of_all _ fun u _ ↦ hpt u)).trans ?_
      rw [setLIntegral_const, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hΔ.le _)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      calc Δ ^ (-7 / 2 : ℝ) * (2 * Δ)
          = 2 * (Δ ^ (-7 / 2 : ℝ) * Δ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * Δ ^ (-5 / 2 : ℝ) := by rw [← Real.rpow_add hΔ]; norm_num
    have htail_pos : ∫⁻ u in Set.Ioi Δ, g u ∂volume ≤
        ENNReal.ofReal ((2 / 5 : ℝ) * Δ ^ (-5 / 2 : ℝ)) := by
      have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (-7 / 2 : ℝ)) (Set.Ioi Δ) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hΔ
      have hpt : ∀ u ∈ Set.Ioi Δ, g u ≤ ENNReal.ofReal (u ^ (-7 / 2 : ℝ)) := fun u hu ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have hu_pos : 0 < u := hΔ.trans hu
        calc (Δ ^ 2 + u ^ 2) ^ (-7 / 4 : ℝ)
            ≤ (u ^ 2) ^ (-7 / 4 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity)
              (le_add_of_nonneg_left (sq_nonneg Δ)) (by norm_num)
          _ = u ^ (-7 / 2 : ℝ) := by
              rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; norm_num
      refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi Δ)] (fun u : ℝ ↦ u ^ (-7 / 2 : ℝ)) :=
        (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ Real.rpow_nonneg (hΔ.trans hu).le _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u.integrable hnn,
        integral_Ioi_rpow_of_lt (by norm_num) hΔ]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      norm_num [div_eq_mul_inv]
      ring
    have htail_neg : ∫⁻ u in Set.Iio (-Δ), g u ∂volume = ∫⁻ u in Set.Ioi Δ, g u ∂volume := by
      have hneg_pre : (fun u : ℝ ↦ -u) ⁻¹' Set.Ioi Δ = Set.Iio (-Δ) := by ext u; simp
      have hsym : ∫⁻ u in Set.Iio (-Δ), g u ∂volume =
          ∫⁻ u in (fun u : ℝ ↦ -u) ⁻¹' Set.Ioi Δ, g (-u) ∂volume := by
        rw [hneg_pre]
        exact setLIntegral_congr_fun measurableSet_Iio fun u _ ↦ by simp [g]
      rw [hsym]
      exact (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding g (Set.Ioi Δ)
    refine hshift.trans (h_univ.trans ?_)
    calc ∫⁻ u in Set.Icc (-Δ) Δ, g u ∂volume +
          (∫⁻ u in Set.Iio (-Δ), g u ∂volume + ∫⁻ u in Set.Ioi Δ, g u ∂volume)
        ≤ ENNReal.ofReal (2 * Δ ^ (-5 / 2 : ℝ)) +
            (ENNReal.ofReal ((2 / 5 : ℝ) * Δ ^ (-5 / 2 : ℝ)) +
             ENNReal.ofReal ((2 / 5 : ℝ) * Δ ^ (-5 / 2 : ℝ))) := by
          rw [htail_neg]; exact add_le_add hmid (add_le_add htail_pos htail_pos)
      _ = ENNReal.ofReal ((14 / 5 : ℝ) * Δ ^ (-5 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine (setLIntegral_mono_ae measurable_const.aemeasurable
    (ae_of_all _ fun t _ ↦ hinner t)).trans ?_
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

private lemma cusp3D_gagliardoEnergy_ne_top :
    gagliardoEnergy 2 (1 / 4)
      (WithLp.equiv 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ⁻¹'
        (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1))
      cuspProfile3D ≠ ⊤ := by
  set Q : Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
    WithLp.equiv 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ⁻¹' (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1)
  have hexp3 : (Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) : ℝ) +
      (2 : ℝ) * (1 / 4 : ℝ) = 7 / 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    norm_num
  have hexp2 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + (2 : ℝ) * (1 / 4 : ℝ) =
      5 / 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [gagliardoEnergy_def, hexp3]
  let Φ₃ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) × ℝ :=
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).symm
  let F_ker : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞ :=
    fun p q ↦
      if p.1 = q.1 then 0
      else ‖cuspProfile2D p.1 - cuspProfile2D q.1‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal ((‖p.1 - q.1‖ ^ 2 + (p.2 - q.2) ^ 2) ^ (-7 / 4 : ℝ))
  have hF_meas : Measurable (Function.uncurry F_ker) := by
    have h1 : Measurable fun a : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
        a.1.1 := continuous_fst.comp continuous_fst |>.measurable
    have h2 : Measurable fun a : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
        a.2.1 := continuous_fst.comp continuous_snd |>.measurable
    have h_eq_set : MeasurableSet
        {a : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) | a.1.1 = a.2.1} :=
      (isClosed_eq (continuous_fst.comp continuous_fst)
        (continuous_fst.comp continuous_snd)).measurableSet
    refine Measurable.ite h_eq_set measurable_const ?_
    have hv1 : Measurable fun a : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
        cuspProfile2D a.1.1 :=
      (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp
        (continuous_fst.comp continuous_fst)).measurable.pow_const _
    have hv2 : Measurable fun a : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
        cuspProfile2D a.2.1 :=
      (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp
        (continuous_fst.comp continuous_snd)).measurable.pow_const _
    have ht1 : Measurable fun a : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
        a.1.2 := continuous_snd.comp continuous_fst |>.measurable
    have ht2 : Measurable fun a : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
        a.2.2 := continuous_snd.comp continuous_snd |>.measurable
    refine ((hv1.sub hv2).eNorm.pow_const 2).mul (ENNReal.continuous_ofReal.measurable.comp ?_)
    exact ((((h1.sub h2).norm.pow_const 2).add ((ht1.sub ht2).pow_const 2)).pow_const _)
  have hpt_eq : ∀ z w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ),
      ‖cuspProfile3D z - cuspProfile3D w‖ₑ ^ (2 : ℝ) / ‖z - w‖ₑ ^ (7 / 2 : ℝ) ≤
        F_ker (Φ₃ z) (Φ₃ w) := by
    intro z w
    by_cases hxy : z.fst = w.fst
    · have h0 : cuspProfile3D z = cuspProfile3D w := by simp [cuspProfile3D, hxy]
      simp [h0, ENNReal.zero_rpow_of_pos zero_lt_two]
    · have hdist_pos : 0 < ‖z.fst - w.fst‖ ^ 2 + (z.snd - w.snd) ^ 2 := by
        have hpos : 0 < ‖z.fst - w.fst‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        positivity
      have hnorm_eq : ‖z - w‖ = Real.sqrt (‖z.fst - w.fst‖ ^ 2 + (z.snd - w.snd) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (z - w)), WithLp.prod_norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs]
      have hden_eq : (‖z - w‖ₑ ^ (7 / 2 : ℝ))⁻¹ =
          ENNReal.ofReal ((‖z.fst - w.fst‖ ^ 2 + (z.snd - w.snd) ^ 2) ^ (-7 / 4 : ℝ)) := by
        rw [← ofReal_norm, hnorm_eq, Real.sqrt_eq_rpow,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hdist_pos _),
          ← Real.rpow_mul hdist_pos.le,
          ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hdist_pos _),
          ← Real.rpow_neg hdist_pos.le]
        norm_num
      change ‖cuspProfile3D z - cuspProfile3D w‖ₑ ^ (2 : ℝ) / ‖z - w‖ₑ ^ (7 / 2 : ℝ) ≤
        if z.fst = w.fst then 0
        else ‖cuspProfile2D z.fst - cuspProfile2D w.fst‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal ((‖z.fst - w.fst‖ ^ 2 + (z.snd - w.snd) ^ 2) ^ (-7 / 4 : ℝ))
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h)), div_eq_mul_inv, hden_eq]
      rfl
  have hQ_meas : MeasurableSet Q :=
    ((cuspDomain2D_isOpen.preimage (WithLp.prod_continuous_ofLp 2 _ _).fst).inter
      (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 _ _).snd)).measurableSet
  have hQ_pre : Φ₃ ⁻¹' (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1) = Q := rfl
  have hΦ_mp : MeasurePreserving Φ₃ volume volume :=
    WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 2)) ℝ
  have h_pull1 : ∀ z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ),
      ∫⁻ w in Q, ‖cuspProfile3D z - cuspProfile3D w‖ₑ ^ (2 : ℝ) / ‖z - w‖ₑ ^ (7 / 2 : ℝ) ∂volume ≤
        ∫⁻ q in cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1, F_ker (Φ₃ z) q ∂volume := fun z ↦ by
    refine (setLIntegral_mono' hQ_meas fun w _ ↦ hpt_eq z w).trans_eq ?_
    rw [← hQ_pre]
    exact hΦ_mp.setLIntegral_comp_preimage_emb Φ₃.measurableEmbedding
      (F_ker (Φ₃ z)) (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1)
  have h_pull2 : ∫⁻ z in Q, ∫⁻ w in Q,
        ‖cuspProfile3D z - cuspProfile3D w‖ₑ ^ (2 : ℝ) / ‖z - w‖ₑ ^ (7 / 2 : ℝ) ∂volume ∂volume ≤
      ∫⁻ p in cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1,
        ∫⁻ q in cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1, F_ker p q ∂volume ∂volume := by
    refine (setLIntegral_mono' hQ_meas fun z _ ↦ h_pull1 z).trans_eq ?_
    rw [← hQ_pre]
    exact hΦ_mp.setLIntegral_comp_preimage_emb Φ₃.measurableEmbedding
      (fun p ↦ ∫⁻ q in cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1, F_ker p q ∂volume)
      (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1)
  have h_prod_bound : ∫⁻ p in cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1,
        ∫⁻ q in cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1, F_ker p q ∂volume ∂volume ≤
      ENNReal.ofReal (14 / 5 : ℝ) * gagliardoEnergy 2 (1 / 4) cuspDomain2D cuspProfile2D := by
    rw [Measure.volume_eq_prod]
    let g_dom : (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞ :=
      fun p ↦ ∫⁻ q in cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1, F_ker p q ∂(volume.prod volume)
    have hg_dom_meas : Measurable g_dom := by
      have h_ind : Measurable fun a :
          (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
          (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1).indicator (fun q ↦ F_ker a.1 q) a.2 := by
        have hS : MeasurableSet
            (Set.univ ×ˢ (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1) :
              Set ((EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ))) :=
          MeasurableSet.univ.prod (cuspDomain2D_isOpen.measurableSet.prod measurableSet_Ioo)
        convert hF_meas.indicator hS using 1
        ext ⟨p, q⟩; by_cases hq : q ∈ cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1 <;> simp [hq]
      have h_eq : g_dom = fun p ↦ ∫⁻ q,
          (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1).indicator (fun q ↦ F_ker p q) q
            ∂(volume.prod volume) := by
        ext p
        exact (lintegral_indicator (cuspDomain2D_isOpen.measurableSet.prod measurableSet_Ioo)
          (F_ker p)).symm
      rw [h_eq]; exact h_ind.lintegral_prod_right'
    rw [setLIntegral_prod g_dom hg_dom_meas.aemeasurable]
    have h_inner_swap : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
        g_dom p = ∫⁻ y in cuspDomain2D, ∫⁻ t' in Set.Ioo (0 : ℝ) 1, F_ker p (y, t') ∂volume
          ∂volume := fun p ↦
      setLIntegral_prod (F_ker p)
        (hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [h_inner_swap]
    have h_outer_swap : ∫⁻ x in cuspDomain2D, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ∫⁻ y in cuspDomain2D, ∫⁻ t' in Set.Ioo (0 : ℝ) 1, F_ker (x, t) (y, t') ∂volume ∂volume
            ∂volume =
        ∫⁻ x in cuspDomain2D, ∫⁻ y in cuspDomain2D,
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ t' in Set.Ioo (0 : ℝ) 1, F_ker (x, t) (y, t') ∂volume
            ∂volume ∂volume := by
      refine setLIntegral_congr_fun cuspDomain2D_isOpen.measurableSet fun x _ ↦ ?_
      let J_ty : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
        fun t y ↦ ∫⁻ t' in Set.Ioo (0 : ℝ) 1, F_ker (x, t) (y, t') ∂volume
      have hJ_meas : Measurable (Function.uncurry J_ty) := by
        have h_ind : Measurable fun b : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ ↦
            (Set.Ioo (0 : ℝ) 1).indicator (fun t' ↦ F_ker (x, b.1.1) (b.1.2, t')) b.2 := by
          have hS : MeasurableSet
              ((Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 2))) ×ˢ Set.Ioo (0 : ℝ) 1) :=
            MeasurableSet.univ.prod measurableSet_Ioo
          have hm : Measurable fun b : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ ↦
              F_ker (x, b.1.1) (b.1.2, b.2) :=
            hF_meas.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
          convert hm.indicator hS using 1
          ext ⟨⟨t, y⟩, t'⟩; by_cases ht' : t' ∈ Set.Ioo (0 : ℝ) 1 <;> simp [ht']
        have hJ_eq : Function.uncurry J_ty = fun a ↦ ∫⁻ t',
            (Set.Ioo (0 : ℝ) 1).indicator (fun t' ↦ F_ker (x, a.1) (a.2, t')) t' ∂volume := by
          ext ⟨t, y⟩; exact (lintegral_indicator measurableSet_Ioo _).symm
        rw [hJ_eq]; exact h_ind.lintegral_prod_right'
      exact lintegral_lintegral_swap hJ_meas.aemeasurable
    rw [h_outer_swap, gagliardoEnergy_def, hexp2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' cuspDomain2D_isOpen.measurableSet fun x _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' cuspDomain2D_isOpen.measurableSet fun y _ ↦ ?_
    by_cases hxy : x = y
    · simp [F_ker, hxy, ENNReal.zero_rpow_of_pos zero_lt_two]
    · have hΔ : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have h_if : ∀ t t' : ℝ, F_ker (x, t) (y, t') =
          ‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal ((‖x - y‖ ^ 2 + (t - t') ^ 2) ^ (-7 / 4 : ℝ)) := fun _ _ ↦
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h))
      have hinner_eq : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ∫⁻ t' in Set.Ioo (0 : ℝ) 1, F_ker (x, t) (y, t') ∂volume ∂volume =
          ‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ) *
            ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ t' in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((‖x - y‖ ^ 2 + (t - t') ^ 2) ^ (-7 / 4 : ℝ)) ∂volume ∂volume := by
        have hc : ∀ t : ℝ, ∫⁻ t' in Set.Ioo (0 : ℝ) 1, F_ker (x, t) (y, t') ∂volume =
            ‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ) *
              ∫⁻ t' in Set.Ioo (0 : ℝ) 1,
                ENNReal.ofReal ((‖x - y‖ ^ 2 + (t - t') ^ 2) ^ (-7 / 4 : ℝ)) ∂volume := fun t ↦ by
          simp_rw [h_if t]
          exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_ne_top)
        simp_rw [hc]
        exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_ne_top)
      rw [hinner_eq]
      calc ‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ) *
            ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ t' in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((‖x - y‖ ^ 2 + (t - t') ^ 2) ^ (-7 / 4 : ℝ)) ∂volume ∂volume
          ≤ ‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ) *
              ENNReal.ofReal ((14 / 5 : ℝ) * ‖x - y‖ ^ (-5 / 2 : ℝ)) :=
            mul_le_mul_right (time_kernel_double_integral_le hΔ) _
        _ = ENNReal.ofReal (14 / 5 : ℝ) *
              (‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (5 / 2 : ℝ)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_rpow_of_pos hΔ,
              show (-5 / 2 : ℝ) = -(5 / 2) by norm_num, ENNReal.rpow_neg, ofReal_norm,
              div_eq_mul_inv (‖cuspProfile2D x - cuspProfile2D y‖ₑ ^ (2 : ℝ))]
            ring
  have hfin2_ne_top : gagliardoEnergy 2 (1 / 4) cuspDomain2D cuspProfile2D ≠ ⊤ :=
    cusp2D_gagliardoEnergy_ne_top
  exact ((h_pull2.trans h_prod_bound).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin2_ne_top.lt_top)).ne

/-- **Sharpness of the Lipschitz boundary hypothesis via an algebraic cusp.**
On the planar algebraic cusp domain `K = {(x₁, x₂) ∈ ℝ² | 0 < x₁ < 1, |x₂| < x₁⁴}` and its
space-time cylinder `K × (0, 1) ⊆ ℝ³`, `K` is nonempty, open, connected, and bounded, yet
`v(x₁, x₂) = x₁^{-11/5}` satisfies `MemWsp 2 (1 / 4) K v` while failing `MemLp` at the planar
critical exponent `fracSobolevConj 2 (1 / 4) 2 = 8 / 3`, and `w(x₁, x₂, t) = x₁^{-11/5}` satisfies
`MemWsp 2 (1 / 4) (K × (0, 1)) w` while failing `MemLp` at the three-dimensional critical
exponent `fracSobolevConj 3 (1 / 4) 2 = 12 / 5`. -/
theorem exists_memWsp_cusp_not_memLp_fracSobolevConj :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2)))
      (v : EuclideanSpace ℝ (Fin 2) → ℝ)
      (w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ),
      K.Nonempty ∧ IsOpen K ∧ IsConnected K ∧ Bornology.IsBounded K ∧
      MemWsp 2 (1 / 4) K v ∧
      ¬ MemLp v (ENNReal.ofReal (fracSobolevConj 2 (1 / 4) 2)) (volume.restrict K) ∧
      MemWsp 2 (1 / 4)
        (WithLp.equiv 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ⁻¹' (K ×ˢ Set.Ioo 0 1)) w ∧
      ¬ MemLp w (ENNReal.ofReal (fracSobolevConj 3 (1 / 4) 2))
        (volume.restrict
          (WithLp.equiv 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ⁻¹' (K ×ˢ Set.Ioo 0 1))) := by
  set Q : Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
    WithLp.equiv 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ⁻¹' (cuspDomain2D ×ˢ Set.Ioo (0 : ℝ) 1)
  have hv_meas : Measurable cuspProfile2D :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable.pow_const (-11 / 5 : ℝ)
  have hw_meas : Measurable cuspProfile3D :=
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp
      (WithLp.prod_continuous_ofLp 2 _ _).fst).measurable.pow_const (-11 / 5 : ℝ)
  have hv_l2_fin : ∫⁻ x in cuspDomain2D, ‖cuspProfile2D x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    rw [cuspDomain2D_eLp_lintegral zero_lt_two]
    have hnorm : (4 - 11 * (2 : ℝ) / 5 : ℝ) = -2 / 5 := by norm_num
    rw [hnorm]
    exact ENNReal.mul_lt_top (by simp) (lintegral_Ioo_rpow_lt_top (by norm_num))
  have hw_l2_fin : ∫⁻ z in Q, ‖cuspProfile3D z‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    rw [cuspCylinder_eLp_lintegral]
    exact hv_l2_fin
  have hv_memLp2 : MemLp cuspProfile2D (ENNReal.ofReal 2) (volume.restrict cuspDomain2D) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp) ENNReal.ofReal_ne_top
      hv_meas.aestronglyMeasurable, ENNReal.toReal_ofReal zero_le_two]
    exact hv_l2_fin
  have hw_memLp2 : MemLp cuspProfile3D (ENNReal.ofReal 2) (volume.restrict Q) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp) ENNReal.ofReal_ne_top
      hw_meas.aestronglyMeasurable, ENNReal.toReal_ofReal zero_le_two]
    exact hw_l2_fin
  have hv_memWsp : MemWsp 2 (1 / 4) cuspDomain2D cuspProfile2D :=
    (memWsp_iff _ _ _ _).mpr ⟨hv_memLp2, cusp2D_gagliardoEnergy_ne_top⟩
  have hw_memWsp : MemWsp 2 (1 / 4) Q cuspProfile3D :=
    (memWsp_iff _ _ _ _).mpr ⟨hw_memLp2, cusp3D_gagliardoEnergy_ne_top⟩
  have hstar2 : fracSobolevConj 2 (1 / 4) 2 = 8 / 3 := by
    rw [fracSobolevConj_def]; norm_num
  have hstar3 : fracSobolevConj 3 (1 / 4) 2 = 12 / 5 := by
    rw [fracSobolevConj_def]; norm_num
  have hv_not_memLp :
      ¬ MemLp cuspProfile2D (ENNReal.ofReal (fracSobolevConj 2 (1 / 4) 2))
        (volume.restrict cuspDomain2D) := by
    rw [hstar2, memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top
      hv_meas.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num),
      cuspDomain2D_eLp_lintegral (by norm_num)]
    have hnorm : (4 - 11 * (8 / 3 : ℝ) / 5 : ℝ) = -28 / 15 := by norm_num
    rw [hnorm, lintegral_Ioo_rpow_eq_top (by norm_num), ENNReal.mul_top (by norm_num)]
    exact lt_irrefl ⊤
  have hw_not_memLp :
      ¬ MemLp cuspProfile3D (ENNReal.ofReal (fracSobolevConj 3 (1 / 4) 2))
        (volume.restrict Q) := by
    rw [hstar3, memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top
      hw_meas.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num),
      cuspCylinder_eLp_lintegral, cuspDomain2D_eLp_lintegral (by norm_num)]
    have hnorm : (4 - 11 * (12 / 5 : ℝ) / 5 : ℝ) = -32 / 25 := by norm_num
    rw [hnorm, lintegral_Ioo_rpow_eq_top (by norm_num), ENNReal.mul_top (by norm_num)]
    exact lt_irrefl ⊤
  exact ⟨cuspDomain2D, cuspProfile2D, cuspProfile3D,
    cuspDomain2D_isConnected.nonempty, cuspDomain2D_isOpen, cuspDomain2D_isConnected,
    cuspDomain2D_isBounded, hv_memWsp, hv_not_memLp, hw_memWsp, hw_not_memLp⟩

end CuspCounterexample

end MeasureTheory
