module

public import PaperLib.Analysis.StokesOseenExterior.TorusSpace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.OffDiagonal

/-!
# Weak Young Convolution Inequalities and Oseen Wake Kernels on $\mathbb{R}^3$

This module establishes:
1. The weak Young convolution inequality on $\mathbb{R}^3$ via off-diagonal Marcinkiewicz
   interpolation (`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow`).
2. Elementary weak-$L^2$ and weak-$L^{4/3}$ estimates for the 3D anisotropic Oseen velocity and
   gradient wake kernels `oseenWakeKernel0` and `oseenWakeKernel1` via Fubini box projections.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Weak Young Convolution Inequality on $\mathbb{R}^3$ -/

private lemma lintegral_rpow_Ioc_eq {a R : ℝ} (ha : -1 < a) (hR : 0 < R) :
    ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ a) =
      ENNReal.ofReal (R ^ (a + 1) / (a + 1)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ a) (Set.Ioc 0 R) volume :=
    (intervalIntegral.intervalIntegrable_rpow' ha).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _)]
  congr 1
  rw [← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl ha),
    Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]

private lemma lintegral_rpow_Ioi_eq {a R : ℝ} (ha : a < -1) (hR : 0 < R) :
    ∫⁻ t in Set.Ioi R, ENNReal.ofReal (t ^ a) =
      ENNReal.ofReal (-R ^ (a + 1) / (a + 1)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ a) (Set.Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt ha hR
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      Real.rpow_nonneg (hR.trans ht).le _)]
  congr 1
  exact integral_Ioi_rpow_of_lt ha hR

private lemma lintegral_indicator_gt_le_of_weak {r R : ℝ} (hr : 1 < r) (hR : 0 < R)
    {K : Euclid3 → ℝ} (hK_meas : Measurable K) (hK_nn : ∀ x, 0 ≤ K x)
    (hK_weak : ∀ α : ℝ, 0 < α →
      volume {x : Euclid3 | α < K x} ≤ ENNReal.ofReal (α ^ (-r))) :
    ∫⁻ x : Euclid3, ENNReal.ofReal (Set.indicator {x | R < K x} K x) ≤
      ENNReal.ofReal (r / (r - 1) * R ^ (1 - r)) := by
  let Kgt : Euclid3 → ℝ := Set.indicator {x | R < K x} K
  have hS_meas : MeasurableSet {x : Euclid3 | R < K x} := measurableSet_lt measurable_const hK_meas
  have hKgt_meas : Measurable Kgt := hK_meas.indicator hS_meas
  have hKgt_nn : 0 ≤ᵐ[volume] Kgt := Eventually.of_forall fun x ↦ by
    by_cases hx : R < K x <;> simp [Kgt, hx, hK_nn x]
  rw [lintegral_eq_lintegral_meas_lt volume hKgt_nn hKgt_meas.aemeasurable]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R :=
    (Set.Ioc_union_Ioi_eq_Ioi hR.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) R) (Set.Ioi R) := Set.Ioc_disjoint_Ioi_same
  rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  have h1 : (∫⁻ α in Set.Ioc (0 : ℝ) R, volume {x : Euclid3 | α < Kgt x}) ≤
      ENNReal.ofReal (R ^ (1 - r)) := by
    have hpt : ∀ α ∈ Set.Ioc (0 : ℝ) R,
        volume {x : Euclid3 | α < Kgt x} ≤ ENNReal.ofReal (R ^ (-r)) := by
      intro α hα
      have hsub : {x : Euclid3 | α < Kgt x} ⊆ {x : Euclid3 | R < K x} := by
        intro x hx
        by_contra hle
        have hmem : x ∉ {x : Euclid3 | R < K x} := hle
        simp only [Set.mem_ofPred_eq, Kgt, Set.indicator_of_notMem hmem] at hx
        exact not_lt.2 hα.1.le hx
      exact (measure_mono hsub).trans (hK_weak R hR)
    calc (∫⁻ α in Set.Ioc (0 : ℝ) R, volume {x : Euclid3 | α < Kgt x})
        ≤ ∫⁻ _α in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (R ^ (-r)) :=
          setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt)
      _ = ENNReal.ofReal (R ^ (-r)) * ENNReal.ofReal R := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (R ^ (1 - r)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), mul_comm,
            show R ^ (1 - r) = R * R ^ (-r) by
              rw [show (1 - r : ℝ) = 1 + (-r) by ring, Real.rpow_add hR, Real.rpow_one]]
  have h2 : (∫⁻ α in Set.Ioi R, volume {x : Euclid3 | α < Kgt x}) ≤
      ENNReal.ofReal (R ^ (1 - r) / (r - 1)) := by
    have hpt : ∀ α ∈ Set.Ioi R,
        volume {x : Euclid3 | α < Kgt x} ≤ ENNReal.ofReal (α ^ (-r)) := by
      intro α hα
      have hsub : {x : Euclid3 | α < Kgt x} ⊆ {x : Euclid3 | α < K x} := by
        intro x hx
        by_cases hRx : R < K x
        · simpa [Kgt, hRx] using hx
        · have hmem : x ∉ {x : Euclid3 | R < K x} := hRx
          simp only [Set.mem_ofPred_eq, Kgt, Set.indicator_of_notMem hmem] at hx
          exact absurd hx (not_lt.2 (hR.trans hα).le)
      exact (measure_mono hsub).trans (hK_weak α (hR.trans hα))
    calc (∫⁻ α in Set.Ioi R, volume {x : Euclid3 | α < Kgt x})
        ≤ ∫⁻ α in Set.Ioi R, ENNReal.ofReal (α ^ (-r)) :=
          setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpt)
      _ = ENNReal.ofReal (-R ^ (-r + 1) / (-r + 1)) := lintegral_rpow_Ioi_eq (by linarith) hR
      _ = ENNReal.ofReal (R ^ (1 - r) / (r - 1)) := by
          congr 1
          rw [show (-r + 1 : ℝ) = 1 - r by ring, show (1 - r : ℝ) = -(r - 1) by ring,
            neg_div_neg_eq, show -(r - 1 : ℝ) = 1 - r by ring]
  calc (∫⁻ α in Set.Ioc (0 : ℝ) R, volume {x : Euclid3 | α < Kgt x}) +
        (∫⁻ α in Set.Ioi R, volume {x : Euclid3 | α < Kgt x})
      ≤ ENNReal.ofReal (R ^ (1 - r)) + ENNReal.ofReal (R ^ (1 - r) / (r - 1)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (r / (r - 1) * R ^ (1 - r)) := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg hR.le _)
          (div_nonneg (Real.rpow_nonneg hR.le _) (by linarith))]
        congr 1
        have hr1 : r - 1 ≠ 0 := by linarith
        field_simp [hr1]
        ring

private lemma lintegral_indicator_le_rpow_le_of_weak {r s' R : ℝ}
    (hr : 1 < r) (hrs' : r < s') (hR : 0 < R)
    {K : Euclid3 → ℝ} (hK_meas : Measurable K) (hK_nn : ∀ x, 0 ≤ K x)
    (hK_weak : ∀ α : ℝ, 0 < α →
      volume {x : Euclid3 | α < K x} ≤ ENNReal.ofReal (α ^ (-r))) :
    ∫⁻ x : Euclid3, ENNReal.ofReal (Set.indicator {x | K x ≤ R} K x) ^ s' ≤
      ENNReal.ofReal (s' / (s' - r) * R ^ (s' - r)) := by
  have hs'0 : 0 < s' := by linarith
  have hs'1 : 0 < s' - 1 := by linarith
  let Kle : Euclid3 → ℝ := Set.indicator {x | K x ≤ R} K
  have hS_meas : MeasurableSet {x : Euclid3 | K x ≤ R} :=
    measurableSet_le hK_meas measurable_const
  have hKle_meas : Measurable Kle := hK_meas.indicator hS_meas
  have hKle_nn_all : ∀ x, 0 ≤ Kle x := fun x ↦ by
    by_cases hx : K x ≤ R <;> simp [Kle, hx, hK_nn x]
  have hpow_eq : ∀ x : Euclid3,
      ENNReal.ofReal (Kle x) ^ s' =
        ENNReal.ofReal (∫ t in (0 : ℝ)..Kle x, s' * t ^ (s' - 1)) := by
    intro x
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      show s' - 1 + 1 = s' by ring, Real.zero_rpow hs'0.ne', sub_zero,
      mul_div_cancel₀ _ hs'0.ne', ENNReal.ofReal_rpow_of_nonneg (hKle_nn_all x) hs'0.le]
  change ∫⁻ x : Euclid3, ENNReal.ofReal (Kle x) ^ s' ≤ _
  simp_rw [hpow_eq]
  rw [lintegral_comp_eq_lintegral_meas_lt_mul volume (Eventually.of_forall hKle_nn_all)
    hKle_meas.aemeasurable
    (fun t _ ↦ (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul s')
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg hs'0.le (Real.rpow_nonneg ht.le _))]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R :=
    (Set.Ioc_union_Ioi_eq_Ioi hR.le).symm
  rw [hunion, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  have hzero : ∫⁻ t in Set.Ioi R,
      volume {x : Euclid3 | t < Kle x} * ENNReal.ofReal (s' * t ^ (s' - 1)) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ ?_
    have hemp : {x : Euclid3 | t < Kle x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      by_cases hx : K x ≤ R
      · simpa [Kle, hx] using hx.trans ht.le
      · have hmem : x ∉ {x : Euclid3 | K x ≤ R} := hx
        simp only [Kle, Set.indicator_of_notMem hmem]
        exact (hR.trans ht).le
    rw [hemp, measure_empty, zero_mul]
    rfl
  rw [hzero, add_zero]
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) R,
      volume {x : Euclid3 | t < Kle x} * ENNReal.ofReal (s' * t ^ (s' - 1)) ≤
        ENNReal.ofReal s' * ENNReal.ofReal (t ^ (s' - r - 1)) := by
    intro t ht
    have hsub : {x : Euclid3 | t < Kle x} ⊆ {x : Euclid3 | t < K x} := by
      intro x hx
      by_cases hRx : K x ≤ R
      · simpa [Kle, hRx] using hx
      · have hmem : x ∉ {x : Euclid3 | K x ≤ R} := hRx
        simp only [Set.mem_ofPred_eq, Kle, Set.indicator_of_notMem hmem] at hx
        exact absurd hx (not_lt.2 ht.1.le)
    calc volume {x : Euclid3 | t < Kle x} * ENNReal.ofReal (s' * t ^ (s' - 1))
        ≤ ENNReal.ofReal (t ^ (-r)) * ENNReal.ofReal (s' * t ^ (s' - 1)) := by
          gcongr
          exact (measure_mono hsub).trans (hK_weak t ht.1)
      _ = ENNReal.ofReal (s' * (t ^ (-r) * t ^ (s' - 1))) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
          congr 1; ring
      _ = ENNReal.ofReal s' * ENNReal.ofReal (t ^ (s' - r - 1)) := by
          rw [← Real.rpow_add ht.1, show -r + (s' - 1) = s' - r - 1 by ring,
            ENNReal.ofReal_mul hs'0.le]
  calc (∫⁻ t in Set.Ioc (0 : ℝ) R,
          volume {x : Euclid3 | t < Kle x} * ENNReal.ofReal (s' * t ^ (s' - 1)))
      ≤ ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal s' * ENNReal.ofReal (t ^ (s' - r - 1)) :=
        setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt)
    _ = ENNReal.ofReal s' * ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (s' - r - 1)) :=
        lintegral_const_mul _ (measurable_id.pow_const _).ennreal_ofReal
    _ = ENNReal.ofReal s' * ENNReal.ofReal (R ^ (s' - r - 1 + 1) / (s' - r - 1 + 1)) := by
        rw [lintegral_rpow_Ioc_eq (by linarith) hR]
    _ = ENNReal.ofReal (s' / (s' - r) * R ^ (s' - r)) := by
        rw [← ENNReal.ofReal_mul hs'0.le]
        congr 1
        rw [show s' - r - 1 + 1 = s' - r by ring]
        ring

private def convOp (K : Euclid3 → ℝ) (g : Euclid3 → ℂ) (y : Euclid3) : ℝ≥0∞ :=
  ∫⁻ x : Euclid3, ENNReal.ofReal (K (y - x)) * ‖g x‖ₑ

private lemma aemeasurable_convOp {K : Euclid3 → ℝ} (hK_meas : Measurable K)
    {g : Euclid3 → ℂ} (hg : AEMeasurable g volume) :
    AEMeasurable (convOp K g) volume := by
  have hmk : Measurable fun p : Euclid3 × Euclid3 ↦
      ENNReal.ofReal (K (p.1 - p.2)) * ‖hg.mk g p.2‖ₑ :=
    ((hK_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).mul
      (hg.measurable_mk.eNorm.comp measurable_snd)
  have heq : convOp K g = fun y ↦ ∫⁻ x, ENNReal.ofReal (K (y - x)) * ‖hg.mk g x‖ₑ := by
    ext y
    exact lintegral_congr_ae (hg.ae_eq_mk.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [heq]
  exact hmk.lintegral_prod_right'.aemeasurable

private lemma convOp_add_le_of_aemeasurable {K : Euclid3 → ℝ} (hK_meas : Measurable K)
    {g h : Euclid3 → ℂ} (hg : AEMeasurable g volume) :
    convOp K (g + h) ≤ᵐ[volume] convOp K g + convOp K h := by
  refine Eventually.of_forall fun y ↦ ?_
  have hmeas_g :
      AEMeasurable (fun x : Euclid3 ↦ ENNReal.ofReal (K (y - x)) * ‖g x‖ₑ) volume :=
    ((hK_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable).mul
      hg.eNorm
  change (∫⁻ x, ENNReal.ofReal (K (y - x)) * ‖g x + h x‖ₑ) ≤
    (∫⁻ x, ENNReal.ofReal (K (y - x)) * ‖g x‖ₑ) +
      (∫⁻ x, ENNReal.ofReal (K (y - x)) * ‖h x‖ₑ)
  rw [← lintegral_add_left' hmeas_g]
  refine lintegral_mono fun x ↦ ?_
  calc ENNReal.ofReal (K (y - x)) * ‖g x + h x‖ₑ
      ≤ ENNReal.ofReal (K (y - x)) * (‖g x‖ₑ + ‖h x‖ₑ) := by
        gcongr; exact eNorm_add_le (g x) (h x)
    _ = ENNReal.ofReal (K (y - x)) * ‖g x‖ₑ + ENNReal.ofReal (K (y - x)) * ‖h x‖ₑ :=
        mul_add _ _ _

private lemma lintegral_convOp_eq {K : Euclid3 → ℝ} (hK_meas : Measurable K)
    {f : Euclid3 → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ y : Euclid3, (∫⁻ x : Euclid3, ENNReal.ofReal (K (y - x)) * f x) =
      (∫⁻ z : Euclid3, ENNReal.ofReal (K z)) * ∫⁻ x : Euclid3, f x := by
  have hmk : Measurable fun p : Euclid3 × Euclid3 ↦
      ENNReal.ofReal (K (p.1 - p.2)) * hf.mk f p.2 :=
    ((hK_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).mul
      (hf.measurable_mk.comp measurable_snd)
  have hcongr : ∀ y : Euclid3,
      (∫⁻ x, ENNReal.ofReal (K (y - x)) * f x) =
        ∫⁻ x, ENNReal.ofReal (K (y - x)) * hf.mk f x := fun y ↦
    lintegral_congr_ae (hf.ae_eq_mk.mono fun x hx ↦ by dsimp only; rw [hx])
  simp_rw [hcongr]
  rw [MeasureTheory.lintegral_lintegral_swap hmk.aemeasurable]
  have hinner : ∀ x : Euclid3,
      (∫⁻ y, ENNReal.ofReal (K (y - x)) * hf.mk f x) =
        (∫⁻ z, ENNReal.ofReal (K z)) * hf.mk f x := by
    intro x
    have hmy : Measurable (fun y : Euclid3 ↦ ENNReal.ofReal (K (y - x))) :=
      (hK_meas.comp (measurable_id.sub measurable_const)).ennreal_ofReal
    rw [lintegral_mul_const _ hmy,
      lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (K z)) x]
  simp_rw [hinner]
  rw [lintegral_const_mul _ hf.measurable_mk, lintegral_congr_ae hf.ae_eq_mk.symm]

private lemma lintegral_convOp_rpow_le' {p : ℝ} (hp : 1 < p)
    {K : Euclid3 → ℝ} (hK_meas : Measurable K)
    {g : Euclid3 → ℂ} (hg : AEMeasurable g volume) :
    ∫⁻ y : Euclid3, convOp K g y ^ p ≤
      (∫⁻ z : Euclid3, ENNReal.ofReal (K z)) ^ p * ∫⁻ x : Euclid3, ‖g x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  let p' : ℝ := p / (p - 1)
  have hp_conj : p.HolderConjugate p' := Real.holderConjugate_iff.2 ⟨hp, by
    have : p - 1 ≠ 0 := by linarith
    dsimp only [p']; field_simp [hp0.ne', this]; ring⟩
  have hp'_conj : p'.HolderConjugate p := hp_conj.symm
  have hp'_pos : 0 < p' := hp'_conj.pos
  have hinner_meas : Measurable fun y : Euclid3 ↦
      ∫⁻ x : Euclid3, ENNReal.ofReal (K (y - x)) * ‖hg.mk g x‖ₑ ^ p :=
    (((hK_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).mul
      ((hg.measurable_mk.eNorm.pow_const p).comp measurable_snd)).lintegral_prod_right'
  have hpt : ∀ y : Euclid3,
      convOp K g y ^ p ≤
        (∫⁻ z : Euclid3, ENNReal.ofReal (K z)) ^ (p / p') *
          ∫⁻ x : Euclid3, ENNReal.ofReal (K (y - x)) * ‖hg.mk g x‖ₑ ^ p := by
    intro y
    have hsplit : (fun x : Euclid3 ↦ ENNReal.ofReal (K (y - x)) * ‖g x‖ₑ) =
        (fun x : Euclid3 ↦ ENNReal.ofReal (K (y - x)) ^ (1 / p')) *
        (fun x : Euclid3 ↦ ENNReal.ofReal (K (y - x)) ^ (1 / p) * ‖g x‖ₑ) := by
      ext x
      simp only [Pi.mul_apply, ← mul_assoc]
      rw [← ENNReal.rpow_add_of_nonneg (1 / p') (1 / p) (by positivity) (by positivity),
        one_div, one_div, hp'_conj.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hmeas1 : AEMeasurable
        (fun x : Euclid3 ↦ ENNReal.ofReal (K (y - x)) ^ (1 / p')) volume :=
      ((hK_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal.pow_const
        (1 / p')).aemeasurable
    have hmeas2 : AEMeasurable
        (fun x : Euclid3 ↦ ENNReal.ofReal (K (y - x)) ^ (1 / p) * ‖g x‖ₑ) volume :=
      (((hK_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal.pow_const
        (1 / p)).aemeasurable).mul hg.eNorm
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp'_conj hmeas1 hmeas2
    rw [← hsplit] at hhold
    have h1 : ∫⁻ x, (ENNReal.ofReal (K (y - x)) ^ (1 / p')) ^ p' =
        ∫⁻ z, ENNReal.ofReal (K z) := by
      simp_rw [← ENNReal.rpow_mul, one_div_mul_cancel hp'_pos.ne', ENNReal.rpow_one]
      exact lintegral_sub_left_eq_self (fun z ↦ ENNReal.ofReal (K z)) y
    have h2 : ∫⁻ x, (ENNReal.ofReal (K (y - x)) ^ (1 / p) * ‖g x‖ₑ) ^ p =
        ∫⁻ x, ENNReal.ofReal (K (y - x)) * ‖hg.mk g x‖ₑ ^ p := by
      refine lintegral_congr_ae (hg.ae_eq_mk.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [h1, h2] at hhold
    have hpow := ENNReal.rpow_le_rpow hhold hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, one_div_mul_eq_div] at hpow
    exact hpow
  have hcongr_g : (∫⁻ x, ‖hg.mk g x‖ₑ ^ p) = ∫⁻ x, ‖g x‖ₑ ^ p :=
    lintegral_congr_ae (hg.ae_eq_mk.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  calc ∫⁻ y, convOp K g y ^ p
      ≤ ∫⁻ y, (∫⁻ z, ENNReal.ofReal (K z)) ^ (p / p') *
          ∫⁻ x, ENNReal.ofReal (K (y - x)) * ‖hg.mk g x‖ₑ ^ p := lintegral_mono hpt
    _ = (∫⁻ z, ENNReal.ofReal (K z)) ^ (p / p') *
          ∫⁻ y, ∫⁻ x, ENNReal.ofReal (K (y - x)) * ‖hg.mk g x‖ₑ ^ p :=
        lintegral_const_mul _ hinner_meas
    _ = (∫⁻ z, ENNReal.ofReal (K z)) ^ (p / p') *
          ((∫⁻ z, ENNReal.ofReal (K z)) * ∫⁻ x, ‖hg.mk g x‖ₑ ^ p) := by
        rw [lintegral_convOp_eq hK_meas (hg.measurable_mk.eNorm.pow_const p).aemeasurable]
    _ = ((∫⁻ z, ENNReal.ofReal (K z)) ^ (p / p') *
          (∫⁻ z, ENNReal.ofReal (K z)) ^ (1 : ℝ)) * ∫⁻ x, ‖g x‖ₑ ^ p := by
        rw [ENNReal.rpow_one, ← mul_assoc, hcongr_g]
    _ = (∫⁻ z, ENNReal.ofReal (K z)) ^ p * ∫⁻ x, ‖g x‖ₑ ^ p := by
        rw [← ENNReal.rpow_add_of_nonneg (p / p') 1 (by positivity) zero_le_one]
        congr 2
        have hp1 : p - 1 ≠ 0 := by linarith
        dsimp only [p']
        field_simp [hp0.ne', hp1]
        ring

private lemma weakType_convOp_one {r : ℝ} (hr : 1 < r)
    {K : Euclid3 → ℝ} (hK_meas : Measurable K) (hK_nn : ∀ x, 0 ≤ K x)
    (hK_weak : ∀ α : ℝ, 0 < α →
      volume {x : Euclid3 | α < K x} ≤ ENNReal.ofReal (α ^ (-r)))
    {g : Euclid3 → ℂ} (hg : AEMeasurable g volume) (t : ℝ≥0∞) :
    t ^ r * volume {y : Euclid3 | t < convOp K g y} ≤
      ENNReal.ofReal (r / (r - 1) * 2 ^ r) *
        (∫⁻ x : Euclid3, ‖g x‖ₑ ^ (1 : ℝ)) ^ (r / 1) := by
  have hr0 : 0 < r := by linarith
  simp_rw [ENNReal.rpow_one, div_one]
  by_cases ht0 : t = 0
  · rw [ht0, ENNReal.zero_rpow_of_pos hr0, zero_mul]; exact zero_le
  by_cases httop : t = ⊤
  · have hemp : {y : Euclid3 | (⊤ : ℝ≥0∞) < convOp K g y} = ∅ := by
      ext y; simp
    rw [httop, hemp, measure_empty, mul_zero]; exact zero_le
  set N : ℝ≥0∞ := ∫⁻ x : Euclid3, ‖g x‖ₑ
  by_cases hN0 : N = 0
  · have hg0 : ∀ᵐ x : Euclid3, ‖g x‖ₑ = 0 := (lintegral_eq_zero_iff' hg.eNorm).1 hN0
    have hT0 : ∀ y : Euclid3, convOp K g y = 0 := fun y ↦ by
      refine (lintegral_eq_zero_iff'
        (((hK_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable).mul
          hg.eNorm)).2 (hg0.mono fun x hx ↦ by simp [hx])
    have hemp : {y : Euclid3 | t < convOp K g y} = ∅ := by
      ext y; simp [hT0 y]
    rw [hemp, measure_empty, mul_zero]; exact zero_le
  by_cases hNtop : N = ⊤
  · rw [hNtop, ENNReal.top_rpow_of_pos hr0,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  let tR : ℝ := t.toReal
  let NR : ℝ := N.toReal
  have htR : 0 < tR := ENNReal.toReal_pos ht0 httop
  have hNR : 0 < NR := ENNReal.toReal_pos hN0 hNtop
  have ht_eq : t = ENNReal.ofReal tR := (ENNReal.ofReal_toReal httop).symm
  have hN_eq : N = ENNReal.ofReal NR := (ENNReal.ofReal_toReal hNtop).symm
  let R : ℝ := tR / (2 * NR)
  have hR : 0 < R := by positivity
  let Kgt : Euclid3 → ℝ := Set.indicator {x | R < K x} K
  let Kle : Euclid3 → ℝ := Set.indicator {x | K x ≤ R} K
  have hKgt_meas : Measurable Kgt := hK_meas.indicator (measurableSet_lt measurable_const hK_meas)
  have hK_split : ∀ z : Euclid3, K z = Kgt z + Kle z := fun z ↦ by
    by_cases hz : R < K z
    · simp [Kgt, Kle, hz, not_le.2 hz]
    · simp [Kgt, Kle, hz, not_lt.1 hz]
  have hKle_le : ∀ y : Euclid3, convOp Kle g y ≤ ENNReal.ofReal (tR / 2) := by
    intro y
    calc convOp Kle g y
        ≤ ∫⁻ x, ENNReal.ofReal R * ‖g x‖ₑ := lintegral_mono fun x ↦ by
          gcongr
          by_cases hx : K (y - x) ≤ R
          · simp [Kle, hx]
          · simp [Kle, hx, hR.le]
      _ = ENNReal.ofReal R * N := lintegral_const_mul'' _ hg.eNorm
      _ = ENNReal.ofReal (tR / 2) := by
          rw [hN_eq, ← ENNReal.ofReal_mul hR.le]
          congr 1; dsimp only [R]; field_simp [hNR.ne']
  have hsub : {y : Euclid3 | t < convOp K g y} ⊆
      {y : Euclid3 | ENNReal.ofReal (tR / 2) ≤ convOp Kgt g y} := by
    intro y hy
    have hsplit_y : convOp K g y = convOp Kgt g y + convOp Kle g y := by
      have hm1 :
          AEMeasurable (fun x : Euclid3 ↦ ENNReal.ofReal (Kgt (y - x)) * ‖g x‖ₑ) volume :=
        ((hKgt_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable).mul
          hg.eNorm
      change (∫⁻ x, ENNReal.ofReal (K (y - x)) * ‖g x‖ₑ) =
        (∫⁻ x, ENNReal.ofReal (Kgt (y - x)) * ‖g x‖ₑ) +
          (∫⁻ x, ENNReal.ofReal (Kle (y - x)) * ‖g x‖ₑ)
      rw [← lintegral_add_left' hm1]
      refine lintegral_congr fun x ↦ ?_
      have hnn1 : 0 ≤ Kgt (y - x) := by
        by_cases hx : R < K (y - x) <;> simp [Kgt, hx, hK_nn]
      have hnn2 : 0 ≤ Kle (y - x) := by
        by_cases hx : K (y - x) ≤ R <;> simp [Kle, hx, hK_nn]
      rw [hK_split (y - x), ENNReal.ofReal_add hnn1 hnn2, add_mul]
    by_contra hlt
    change ¬ ENNReal.ofReal (tR / 2) ≤ convOp Kgt g y at hlt
    rw [not_le] at hlt
    have hsum : convOp K g y ≤ t := by
      rw [hsplit_y, ht_eq]
      calc convOp Kgt g y + convOp Kle g y
          ≤ ENNReal.ofReal (tR / 2) + ENNReal.ofReal (tR / 2) := add_le_add hlt.le (hKle_le y)
        _ = ENNReal.ofReal tR := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    exact not_lt.2 hsum hy
  have hmarkov : ENNReal.ofReal (tR / 2) * volume {y : Euclid3 | t < convOp K g y} ≤
      ENNReal.ofReal (r / (r - 1) * R ^ (1 - r)) * N := by
    calc ENNReal.ofReal (tR / 2) * volume {y : Euclid3 | t < convOp K g y}
        ≤ ENNReal.ofReal (tR / 2) *
            volume {y : Euclid3 | ENNReal.ofReal (tR / 2) ≤ convOp Kgt g y} := by
          gcongr
      _ ≤ ∫⁻ y, convOp Kgt g y :=
          mul_meas_ge_le_lintegral₀ (aemeasurable_convOp hKgt_meas hg) _
      _ = (∫⁻ z, ENNReal.ofReal (Kgt z)) * N := lintegral_convOp_eq hKgt_meas hg.eNorm
      _ ≤ ENNReal.ofReal (r / (r - 1) * R ^ (1 - r)) * N := by
          gcongr; exact lintegral_indicator_gt_le_of_weak hr hR hK_meas hK_nn hK_weak
  have hmul : ENNReal.ofReal (2 * tR ^ (r - 1)) *
      (ENNReal.ofReal (tR / 2) * volume {y : Euclid3 | t < convOp K g y}) ≤
      ENNReal.ofReal (2 * tR ^ (r - 1)) *
        (ENNReal.ofReal (r / (r - 1) * R ^ (1 - r)) * N) := by gcongr
  have hlhs : ENNReal.ofReal (2 * tR ^ (r - 1)) *
      (ENNReal.ofReal (tR / 2) * volume {y : Euclid3 | t < convOp K g y}) =
      t ^ r * volume {y : Euclid3 | t < convOp K g y} := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ht_eq,
      ENNReal.ofReal_rpow_of_pos htR]
    congr 2
    calc 2 * tR ^ (r - 1) * (tR / 2) = tR ^ (r - 1) * tR ^ (1 : ℝ) := by
          rw [Real.rpow_one]; ring
      _ = tR ^ r := by rw [← Real.rpow_add htR]; congr 1; ring
  have hrhs : ENNReal.ofReal (2 * tR ^ (r - 1)) *
      (ENNReal.ofReal (r / (r - 1) * R ^ (1 - r)) * N) =
      ENNReal.ofReal (r / (r - 1) * 2 ^ r) * N ^ r := by
    rw [hN_eq, ENNReal.ofReal_rpow_of_pos hNR, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hRpow : R ^ (1 - r) = tR ^ (1 - r) * (2 ^ (r - 1) * NR ^ (r - 1)) := by
      dsimp only [R]
      rw [Real.div_rpow htR.le (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), show -(1 - r) = r - 1 by ring,
        Real.mul_rpow (by positivity) hNR.le]
    rw [hRpow]
    have ht_can : tR ^ (r - 1) * tR ^ (1 - r) = 1 := by
      rw [← Real.rpow_add htR, show r - 1 + (1 - r) = 0 by ring, Real.rpow_zero]
    have h2_pow : (2 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r := by
      calc (2 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (r - 1) := by
            rw [Real.rpow_one]
        _ = (2 : ℝ) ^ r := by rw [← Real.rpow_add two_pos]; congr 1; ring
    have hN_pow : NR ^ (r - 1) * NR = NR ^ r := by
      calc NR ^ (r - 1) * NR = NR ^ (r - 1) * NR ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = NR ^ r := by rw [← Real.rpow_add hNR]; congr 1; ring
    calc 2 * tR ^ (r - 1) * (r / (r - 1) * (tR ^ (1 - r) * (2 ^ (r - 1) * NR ^ (r - 1)))) * NR
        = (r / (r - 1)) * (2 * 2 ^ (r - 1)) * (tR ^ (r - 1) * tR ^ (1 - r)) *
            (NR ^ (r - 1) * NR) := by ring
      _ = r / (r - 1) * 2 ^ r * NR ^ r := by rw [h2_pow, ht_can, hN_pow, mul_one]
  rw [hlhs, hrhs] at hmul
  exact hmul

private lemma weakType_convOp_p {r p s : ℝ} (hr : 1 < r) (hp : 1 < p)
    (hs_eq : s⁻¹ = p⁻¹ + r⁻¹ - 1) (hs_pos : 0 < s)
    {K : Euclid3 → ℝ} (hK_meas : Measurable K) (hK_nn : ∀ x, 0 ≤ K x)
    (hK_weak : ∀ α : ℝ, 0 < α →
      volume {x : Euclid3 | α < K x} ≤ ENNReal.ofReal (α ^ (-r)))
    {g : Euclid3 → ℂ} (hg : AEMeasurable g volume) (t : ℝ≥0∞) :
    let p' : ℝ := p / (p - 1)
    let C1 : ℝ := (p' / (p' - r)) ^ (1 / p')
    let A1 : ℝ := (r / (r - 1)) ^ p * (2 * C1) ^ (s - p) * 2 ^ p
    t ^ s * volume {y : Euclid3 | t < convOp K g y} ≤
      ENNReal.ofReal A1 * (∫⁻ x : Euclid3, ‖g x‖ₑ ^ p) ^ (s / p) := by
  intro p' C1 A1
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp_conj : p.HolderConjugate p' := Real.holderConjugate_iff.2 ⟨hp, by
    have : p - 1 ≠ 0 := by linarith
    dsimp only [p']; field_simp [hp0.ne', this]; ring⟩
  have hp'_pos : 0 < p' := hp_conj.symm.pos
  have hrs' : r < p' := by
    have hinv : p'⁻¹ < r⁻¹ := by
      have h1 : p⁻¹ + p'⁻¹ = 1 := hp_conj.inv_add_inv_eq_one
      have h2 : 0 < s⁻¹ := inv_pos.2 hs_pos
      linarith
    exact (inv_lt_inv₀ hp'_pos hr0).1 hinv
  have hC1_pos : 0 < C1 := Real.rpow_pos_of_pos (div_pos hp'_pos (by linarith)) _
  have hA1_pos : 0 < A1 := by positivity
  by_cases ht0 : t = 0
  · rw [ht0, ENNReal.zero_rpow_of_pos hs_pos, zero_mul]; exact zero_le
  by_cases httop : t = ⊤
  · have hemp : {y : Euclid3 | (⊤ : ℝ≥0∞) < convOp K g y} = ∅ := by ext y; simp
    rw [httop, hemp, measure_empty, mul_zero]; exact zero_le
  set Np : ℝ≥0∞ := ∫⁻ x : Euclid3, ‖g x‖ₑ ^ p
  by_cases hN0 : Np = 0
  · have hg0 : ∀ᵐ x : Euclid3, ‖g x‖ₑ = 0 := by
      have h1 := (lintegral_eq_zero_iff' (hg.eNorm.pow_const p)).1 hN0
      exact h1.mono fun x hx ↦ by
        by_contra hne
        exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hne) hp0.le |>.ne' hx)
    have hT0 : ∀ y : Euclid3, convOp K g y = 0 := fun y ↦
      (lintegral_eq_zero_iff'
        (((hK_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable).mul
          hg.eNorm)).2 (hg0.mono fun x hx ↦ by simp [hx])
    have hemp : {y : Euclid3 | t < convOp K g y} = ∅ := by ext y; simp [hT0 y]
    rw [hemp, measure_empty, mul_zero]; exact zero_le
  by_cases hNtop : Np = ⊤
  · rw [hNtop, ENNReal.top_rpow_of_pos (div_pos hs_pos hp0),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hA1_pos).ne']
    exact le_top
  let tR : ℝ := t.toReal
  let NR : ℝ := (Np ^ (1 / p)).toReal
  have htR : 0 < tR := ENNReal.toReal_pos ht0 httop
  have hNp_pos : 0 < Np.toReal := ENNReal.toReal_pos hN0 hNtop
  have hN_pow_ne0 : Np ^ (1 / p) ≠ 0 := by
    intro h; exact hN0 ((ENNReal.rpow_eq_zero_iff.1 h).elim (fun h1 ↦ h1.1)
      (fun h2 ↦ absurd h2.2 (not_lt.2 (by positivity))))
  have hN_pow_netop : Np ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hNtop
  have hNR : 0 < NR := ENNReal.toReal_pos hN_pow_ne0 hN_pow_netop
  have ht_eq : t = ENNReal.ofReal tR := (ENNReal.ofReal_toReal httop).symm
  have hN_eq : Np ^ (1 / p) = ENNReal.ofReal NR := (ENNReal.ofReal_toReal hN_pow_netop).symm
  have hNp_eq : Np = ENNReal.ofReal (NR ^ p) := by
    have := congrArg (fun z : ℝ≥0∞ ↦ z ^ p) hN_eq
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos hNR] at this
    exact this
  let R : ℝ := (tR / (2 * C1 * NR)) ^ (s / r)
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  let Kgt : Euclid3 → ℝ := Set.indicator {x | R < K x} K
  let Kle : Euclid3 → ℝ := Set.indicator {x | K x ≤ R} K
  have hKgt_meas : Measurable Kgt := hK_meas.indicator (measurableSet_lt measurable_const hK_meas)
  have hKle_meas : Measurable Kle := hK_meas.indicator (measurableSet_le hK_meas measurable_const)
  have hK_split : ∀ z : Euclid3, K z = Kgt z + Kle z := fun z ↦ by
    by_cases hz : R < K z
    · simp [Kgt, Kle, hz, not_le.2 hz]
    · simp [Kgt, Kle, hz, not_lt.1 hz]
  have hKle_le : ∀ y : Euclid3, convOp Kle g y ≤ ENNReal.ofReal (tR / 2) := by
    intro y
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp_conj.symm
      (f := fun x : Euclid3 ↦ ENNReal.ofReal (Kle (y - x)))
      (g := fun x : Euclid3 ↦ ‖g x‖ₑ)
      ((hKle_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable) hg.eNorm
    have hshift : (∫⁻ x : Euclid3, ENNReal.ofReal (Kle (y - x)) ^ p') =
        ∫⁻ z : Euclid3, ENNReal.ofReal (Kle z) ^ p' :=
      lintegral_sub_left_eq_self (fun z ↦ ENNReal.ofReal (Kle z) ^ p') y
    rw [hshift] at hhold
    have hbd := ENNReal.rpow_le_rpow
      (lintegral_indicator_le_rpow_le_of_weak hr hrs' hR hK_meas hK_nn hK_weak)
      (by positivity : 0 ≤ 1 / p')
    calc convOp Kle g y
        ≤ (∫⁻ z, ENNReal.ofReal (Kle z) ^ p') ^ (1 / p') * Np ^ (1 / p) := hhold
      _ ≤ ENNReal.ofReal (p' / (p' - r) * R ^ (p' - r)) ^ (1 / p') * ENNReal.ofReal NR := by
          rw [hN_eq]; gcongr
      _ = ENNReal.ofReal (tR / 2) := by
          rw [ENNReal.ofReal_rpow_of_pos (mul_pos (div_pos hp'_pos (by linarith))
            (Real.rpow_pos_of_pos hR _)), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (div_nonneg hp'_pos.le (by linarith)) (Real.rpow_nonneg hR.le _),
            ← Real.rpow_mul hR.le]
          have hexp : (p' - r) * (1 / p') = r / s := by
            have h1 : p⁻¹ + p'⁻¹ = 1 := hp_conj.inv_add_inv_eq_one
            have h2 : s⁻¹ = p⁻¹ + r⁻¹ - 1 := hs_eq
            have h3 : (p' - r) * (1 / p') = 1 - r * p'⁻¹ := by field_simp [hp'_pos.ne']
            rw [h3]
            have h4 : r / s = r * s⁻¹ := div_eq_mul_inv r s
            rw [h4, h2]
            have h5 : p'⁻¹ = 1 - p⁻¹ := by linarith
            rw [h5]
            field_simp [hr0.ne']
            ring
          rw [hexp]
          dsimp only [R, C1]
          rw [← Real.rpow_mul (by positivity),
            show s / r * (r / s) = 1 by field_simp [hs_pos.ne', hr0.ne'], Real.rpow_one]
          field_simp [hC1_pos.ne', hNR.ne']
  have hsub : {y : Euclid3 | t < convOp K g y} ⊆
      {y : Euclid3 | ENNReal.ofReal (tR / 2) ^ p ≤ convOp Kgt g y ^ p} := by
    intro y hy
    have hsplit_y : convOp K g y = convOp Kgt g y + convOp Kle g y := by
      have hm1 :
          AEMeasurable (fun x : Euclid3 ↦ ENNReal.ofReal (Kgt (y - x)) * ‖g x‖ₑ) volume :=
        ((hKgt_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable).mul
          hg.eNorm
      change (∫⁻ x, ENNReal.ofReal (K (y - x)) * ‖g x‖ₑ) =
        (∫⁻ x, ENNReal.ofReal (Kgt (y - x)) * ‖g x‖ₑ) +
          (∫⁻ x, ENNReal.ofReal (Kle (y - x)) * ‖g x‖ₑ)
      rw [← lintegral_add_left' hm1]
      refine lintegral_congr fun x ↦ ?_
      have hnn1 : 0 ≤ Kgt (y - x) := by
        by_cases hx : R < K (y - x) <;> simp [Kgt, hx, hK_nn]
      have hnn2 : 0 ≤ Kle (y - x) := by
        by_cases hx : K (y - x) ≤ R <;> simp [Kle, hx, hK_nn]
      rw [hK_split (y - x), ENNReal.ofReal_add hnn1 hnn2, add_mul]
    have hge : ENNReal.ofReal (tR / 2) ≤ convOp Kgt g y := by
      by_contra hlt
      rw [not_le] at hlt
      have hsum : convOp K g y ≤ t := by
        rw [hsplit_y, ht_eq]
        calc convOp Kgt g y + convOp Kle g y
            ≤ ENNReal.ofReal (tR / 2) + ENNReal.ofReal (tR / 2) := add_le_add hlt.le (hKle_le y)
          _ = ENNReal.ofReal tR := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      exact not_lt.2 hsum hy
    exact ENNReal.rpow_le_rpow hge hp0.le
  have hmarkov : ENNReal.ofReal (tR / 2) ^ p * volume {y : Euclid3 | t < convOp K g y} ≤
      ENNReal.ofReal (r / (r - 1) * R ^ (1 - r)) ^ p * Np := by
    calc ENNReal.ofReal (tR / 2) ^ p * volume {y : Euclid3 | t < convOp K g y}
        ≤ ENNReal.ofReal (tR / 2) ^ p *
            volume {y : Euclid3 | ENNReal.ofReal (tR / 2) ^ p ≤ convOp Kgt g y ^ p} := by
          gcongr
      _ ≤ ∫⁻ y, convOp Kgt g y ^ p :=
          mul_meas_ge_le_lintegral₀ ((aemeasurable_convOp hKgt_meas hg).pow_const p) _
      _ ≤ (∫⁻ z, ENNReal.ofReal (Kgt z)) ^ p * Np :=
          lintegral_convOp_rpow_le' hp hKgt_meas hg
      _ ≤ ENNReal.ofReal (r / (r - 1) * R ^ (1 - r)) ^ p * Np := by
          gcongr
          exact lintegral_indicator_gt_le_of_weak hr hR hK_meas hK_nn hK_weak
  have hmul : ENNReal.ofReal (2 ^ p * tR ^ (s - p)) *
      (ENNReal.ofReal (tR / 2) ^ p * volume {y : Euclid3 | t < convOp K g y}) ≤
      ENNReal.ofReal (2 ^ p * tR ^ (s - p)) *
        (ENNReal.ofReal (r / (r - 1) * R ^ (1 - r)) ^ p * Np) := by gcongr
  have hlhs : ENNReal.ofReal (2 ^ p * tR ^ (s - p)) *
      (ENNReal.ofReal (tR / 2) ^ p * volume {y : Euclid3 | t < convOp K g y}) =
      t ^ s * volume {y : Euclid3 | t < convOp K g y} := by
    rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ht_eq, ENNReal.ofReal_rpow_of_pos htR]
    congr 2
    rw [Real.div_rpow htR.le two_pos.le]
    calc 2 ^ p * tR ^ (s - p) * (tR ^ p / 2 ^ p) = tR ^ (s - p) * tR ^ p := by
          field_simp [(Real.rpow_pos_of_pos two_pos p).ne']
      _ = tR ^ s := by rw [← Real.rpow_add htR]; congr 1; ring
  have hrhs : ENNReal.ofReal (2 ^ p * tR ^ (s - p)) *
      (ENNReal.ofReal (r / (r - 1) * R ^ (1 - r)) ^ p * Np) =
      ENNReal.ofReal A1 * Np ^ (s / p) := by
    rw [hNp_eq, ENNReal.ofReal_rpow_of_pos (mul_pos (div_pos hr0 (by linarith))
      (Real.rpow_pos_of_pos hR _)), ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hNR _),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (div_nonneg hr0.le (by linarith)) (Real.rpow_nonneg hR.le _),
      ← Real.rpow_mul hR.le, ← Real.rpow_mul hNR.le]
    have hexpR : (1 - r) * p = -(r * (s - p) / s) := by
      have h1 : s⁻¹ = p⁻¹ + r⁻¹ - 1 := hs_eq
      have h2 : 1 - r = r * (r⁻¹ - 1) := by field_simp [hr0.ne']
      have h3 : r⁻¹ - 1 = s⁻¹ - p⁻¹ := by linarith
      rw [h2, h3]
      field_simp [hs_pos.ne', hp0.ne']
      ring
    have hRpow : R ^ ((1 - r) * p) = (tR / (2 * C1 * NR)) ^ (p - s) := by
      dsimp only [R]
      rw [← Real.rpow_mul (by positivity), hexpR]
      congr 1
      field_simp [hr0.ne', hs_pos.ne']
      ring
    rw [hRpow, Real.div_rpow htR.le (by positivity), div_eq_mul_inv (tR ^ (p - s)),
      ← Real.rpow_neg (by positivity), show -(p - s) = s - p by ring,
      Real.mul_rpow (by positivity) hNR.le]
    have ht_can : tR ^ (s - p) * tR ^ (p - s) = 1 := by
      rw [← Real.rpow_add htR, show s - p + (p - s) = 0 by ring, Real.rpow_zero]
    have hN_pow : NR ^ (s - p) * NR ^ p = NR ^ (p * (s / p)) := by
      rw [← Real.rpow_add hNR, show s - p + p = s by ring, mul_div_cancel₀ _ hp0.ne']
    dsimp only [A1]
    calc 2 ^ p * tR ^ (s - p) *
          ((r / (r - 1)) ^ p * (tR ^ (p - s) * ((2 * C1) ^ (s - p) * NR ^ (s - p)))) * NR ^ p
        = (r / (r - 1)) ^ p * (2 * C1) ^ (s - p) * 2 ^ p *
            (tR ^ (s - p) * tR ^ (p - s)) * (NR ^ (s - p) * NR ^ p) := by ring
      _ = (r / (r - 1)) ^ p * (2 * C1) ^ (s - p) * 2 ^ p * NR ^ (p * (s / p)) := by
          rw [ht_can, hN_pow, mul_one]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **Weak Young convolution inequality on $\mathbb{R}^3$**: for $1 < r < \infty$, $1 < q < r'$,
and $1/s = 1/q + 1/r - 1$, convolution with any nonnegative measurable kernel $K \in L^{r,\infty}$
is bounded from $L^q(\mathbb{R}^3)$ into $L^s(\mathbb{R}^3)$ with constant $C_{q,r} M^{1/r}$. -/
theorem exists_weakYoung_conv_bound {r q : ℝ} (hr : 1 < r) (hq : 1 < q)
    (hqr : 1 < q⁻¹ + r⁻¹) :
    let s : ℝ := (q⁻¹ + r⁻¹ - 1)⁻¹
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℝ), 0 < M → ∀ (K : Euclid3 → ℝ), Measurable K → (∀ x, 0 ≤ K x) →
        (∀ α : ℝ, 0 < α →
          volume {x : Euclid3 | α < K x} ≤ ENNReal.ofReal (M * α ^ (-r))) →
        ∀ (g : Euclid3 → ℂ), AEStronglyMeasurable g volume →
          (∫⁻ y : Euclid3,
              (∫⁻ x : Euclid3, ENNReal.ofReal (K (y - x)) * ‖g x‖ₑ) ^ s) ^ (1 / s) ≤
            ENNReal.ofReal (C * M ^ (1 / r)) *
              (∫⁻ x : Euclid3, ‖g x‖ₑ ^ q) ^ (1 / q) := by
  intro s
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hs_inv_pos : 0 < q⁻¹ + r⁻¹ - 1 := by linarith
  have hs_pos : 0 < s := inv_pos.2 hs_inv_pos
  have hs_inv : s⁻¹ = q⁻¹ + r⁻¹ - 1 := inv_inv _
  let r' : ℝ := r / (r - 1)
  have hr'_pos : 0 < r' := div_pos hr0 (by linarith)
  have hq_lt_r' : q < r' := by
    have h1 : r'⁻¹ = 1 - r⁻¹ := by
      have : r - 1 ≠ 0 := by linarith
      dsimp only [r']; field_simp [hr0.ne', this]
    have h2 : r'⁻¹ < q⁻¹ := by linarith
    exact (inv_lt_inv₀ hr'_pos hq0).1 h2
  let p₁ : ℝ := (q + r') / 2
  have hp₁_gt_q : q < p₁ := by dsimp only [p₁]; linarith
  have hp₁_gt_1 : 1 < p₁ := hq.trans hp₁_gt_q
  have hp₁_pos : 0 < p₁ := by linarith
  have hp₁_lt_r' : p₁ < r' := by dsimp only [p₁]; linarith
  have hs₁_inv_pos : 0 < p₁⁻¹ + r⁻¹ - 1 := by
    have h1 : r'⁻¹ = 1 - r⁻¹ := by
      have : r - 1 ≠ 0 := by linarith
      dsimp only [r']; field_simp [hr0.ne', this]
    have h2 : r'⁻¹ < p₁⁻¹ := (inv_lt_inv₀ hr'_pos hp₁_pos).2 hp₁_lt_r'
    linarith
  let s₁ : ℝ := (p₁⁻¹ + r⁻¹ - 1)⁻¹
  have hs₁_pos : 0 < s₁ := inv_pos.2 hs₁_inv_pos
  have hs₁_inv : s₁⁻¹ = p₁⁻¹ + r⁻¹ - 1 := inv_inv _
  let θ : ℝ := (1 - q⁻¹) / (1 - p₁⁻¹)
  have h1p₁ : 0 < 1 - p₁⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hp₁_gt_1)
  have h1q : 0 < 1 - q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
  have hp₁q_inv : p₁⁻¹ < q⁻¹ := (inv_lt_inv₀ hp₁_pos hq0).2 hp₁_gt_q
  have hθ0 : 0 < θ := div_pos h1q h1p₁
  have hθ1 : θ < 1 := (div_lt_one h1p₁).2 (by linarith)
  have hq_interp : q⁻¹ = (1 - θ) / 1 + θ / p₁ := by
    dsimp only [θ]
    field_simp [h1p₁.ne', hp₁_pos.ne']
    ring
  have hs_interp : s⁻¹ = (1 - θ) / r + θ / s₁ := by
    rw [hs_inv, div_eq_mul_inv, div_eq_mul_inv, hs₁_inv]
    have h1 : (1 - θ) * 1 + θ * p₁⁻¹ = q⁻¹ := by
      rw [hq_interp]; field_simp [hp₁_pos.ne']
    linarith
  have hp₁_le_s₁ : p₁ ≤ s₁ := by
    refine (inv_le_inv₀ hs₁_pos hp₁_pos).1 ?_
    rw [hs₁_inv]
    have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr.le
    linarith
  have hr_ne_s₁ : r ≠ s₁ := by
    intro heq
    have : s₁⁻¹ = r⁻¹ := by rw [heq]
    rw [hs₁_inv] at this
    have : p₁⁻¹ = 1 := by linarith
    have : p₁ = 1 := by rw [← inv_inv p₁, this, inv_one]
    linarith
  let A₀ : ℝ := r / (r - 1) * 2 ^ r
  let p₁' : ℝ := p₁ / (p₁ - 1)
  let C₁ : ℝ := (p₁' / (p₁' - r)) ^ (1 / p₁')
  let A₁ : ℝ := (r / (r - 1)) ^ p₁ * (2 * C₁) ^ (s₁ - p₁) * 2 ^ p₁
  let Cpow : ℝ := s / |s - r| * (A₀ * (1 / 2 : ℝ) ^ (-r)) +
    s / |s - s₁| * (A₁ * (1 / 2 : ℝ) ^ (-s₁))
  have hA₀_pos : 0 < A₀ := by positivity
  have hp₁'_pos : 0 < p₁' := div_pos hp₁_pos (by linarith)
  have hr_lt_p₁' : r < p₁' := by
    have h1 : p₁'⁻¹ = 1 - p₁⁻¹ := by
      have : p₁ - 1 ≠ 0 := by linarith
      dsimp only [p₁']; field_simp [hp₁_pos.ne', this]
    have h2 : p₁'⁻¹ < r⁻¹ := by linarith
    exact (inv_lt_inv₀ hp₁'_pos hr0).1 h2
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (div_pos hp₁'_pos (by linarith)) _
  have hA₁_pos : 0 < A₁ := by positivity
  have hs_ne_r : s ≠ r := by
    intro heq
    have : s⁻¹ = r⁻¹ := by rw [heq]
    rw [hs_inv] at this
    have : q⁻¹ = 1 := by linarith
    have : q = 1 := by rw [← inv_inv q, this, inv_one]
    linarith
  have hs_ne_s₁ : s ≠ s₁ := by
    intro heq
    have : s⁻¹ = s₁⁻¹ := by rw [heq]
    rw [hs_inv, hs₁_inv] at this
    linarith
  have hCpow_pos : 0 < Cpow := by
    have h1 : 0 < |s - r| := abs_pos.2 (sub_ne_zero.2 hs_ne_r)
    have h2 : 0 < |s - s₁| := abs_pos.2 (sub_ne_zero.2 hs_ne_s₁)
    dsimp only [Cpow]
    positivity
  refine ⟨Cpow ^ (1 / s), Real.rpow_pos_of_pos hCpow_pos _,
    fun M hM K hK_meas hK_nn hK_weak g hg ↦ ?_⟩
  let K0 : Euclid3 → ℝ := fun x ↦ M ^ (-(1 / r)) * K x
  have hK0_meas : Measurable K0 := measurable_const.mul hK_meas
  have hK0_nn : ∀ x, 0 ≤ K0 x := fun x ↦ mul_nonneg (Real.rpow_nonneg hM.le _) (hK_nn x)
  have hK0_weak : ∀ α : ℝ, 0 < α →
      volume {x : Euclid3 | α < K0 x} ≤ ENNReal.ofReal (α ^ (-r)) := by
    intro α hα
    have hMp : 0 < M ^ (1 / r) := Real.rpow_pos_of_pos hM _
    have hset : {x : Euclid3 | α < K0 x} = {x : Euclid3 | M ^ (1 / r) * α < K x} := by
      ext x
      simp only [Set.mem_ofPred_eq, K0]
      constructor
      · intro h
        have h1 := mul_lt_mul_of_pos_left h hMp
        rw [← mul_assoc, ← Real.rpow_add hM, add_neg_cancel, Real.rpow_zero, one_mul] at h1
        exact h1
      · intro h
        have h1 := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos hM (-(1 / r)))
        rw [← mul_assoc, ← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero, one_mul] at h1
        exact h1
    rw [hset]
    refine (hK_weak (M ^ (1 / r) * α) (mul_pos hMp hα)).trans_eq ?_
    congr 1
    rw [Real.mul_rpow hMp.le hα.le, ← Real.rpow_mul hM.le,
      show 1 / r * -r = -1 by field_simp [hr0.ne'], Real.rpow_neg_one, ← mul_assoc,
      mul_inv_cancel₀ hM.ne', one_mul]
  have hinterp := TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow
    (μ := volume) (ν := volume) (T := convOp K0) (v := g)
    hg.aemeasurable (aemeasurable_convOp hK0_meas hg.aemeasurable)
    (p₀ := 1) (p₁ := p₁) (q₀ := r) (q₁ := s₁) (p := q) (q := s)
    (A₀ := ENNReal.ofReal A₀) (A₁ := ENNReal.ofReal A₁)
    (d := 1 / 2) (e := 1 / 2)
    (ne_of_lt hp₁_gt_1) zero_lt_one hp₁_pos hr.le hp₁_le_s₁ hr_ne_s₁
    hθ0 hθ1 hq_interp hs_interp (by norm_num) (by norm_num) (by norm_num)
    (fun g1 g2 hg1 _ ↦ convOp_add_le_of_aemeasurable hK0_meas hg1)
    (fun g1 hg1 t ↦ weakType_convOp_one hr hK0_meas hK0_nn hK0_weak hg1 t)
    (fun g1 hg1 t ↦
      weakType_convOp_p hr hp₁_gt_1 hs₁_inv hs₁_pos hK0_meas hK0_nn hK0_weak hg1 t)
  have hconst_eq :
      ENNReal.ofReal (s / |s - r|) *
        (ENNReal.ofReal A₀ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-r))) +
      ENNReal.ofReal (s / |s - s₁|) *
        (ENNReal.ofReal A₁ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-s₁))) =
        ENNReal.ofReal Cpow := by
    have h1 : 0 ≤ s / |s - r| := div_nonneg hs_pos.le (abs_nonneg _)
    have h2 : 0 ≤ s / |s - s₁| := div_nonneg hs_pos.le (abs_nonneg _)
    rw [← ENNReal.ofReal_mul hA₀_pos.le, ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_mul hA₁_pos.le, ← ENNReal.ofReal_mul h2,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hconst_eq] at hinterp
  have hpow := ENNReal.rpow_le_rpow hinterp (by positivity : 0 ≤ 1 / s)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, show s / q * (1 / s) = 1 / q by field_simp [hs_pos.ne', hq0.ne'],
    ENNReal.ofReal_rpow_of_pos hCpow_pos] at hpow
  have hscale : ∀ y : Euclid3,
      (∫⁻ x : Euclid3, ENNReal.ofReal (K (y - x)) * ‖g x‖ₑ) =
        ENNReal.ofReal (M ^ (1 / r)) * convOp K0 g y := by
    intro y
    have hm0 :
        AEMeasurable (fun x : Euclid3 ↦ ENNReal.ofReal (K0 (y - x)) * ‖g x‖ₑ) volume :=
      ((hK0_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable).mul
        hg.aemeasurable.eNorm
    change (∫⁻ x, ENNReal.ofReal (K (y - x)) * ‖g x‖ₑ) =
      ENNReal.ofReal (M ^ (1 / r)) * ∫⁻ x, ENNReal.ofReal (K0 (y - x)) * ‖g x‖ₑ
    rw [← lintegral_const_mul'' _ hm0]
    refine lintegral_congr fun x ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
    congr 2
    dsimp only [K0]
    rw [← mul_assoc, ← Real.rpow_add hM, add_neg_cancel, Real.rpow_zero, one_mul]
  simp_rw [hscale, ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le]
  rw [lintegral_const_mul'' _ ((aemeasurable_convOp hK0_meas hg.aemeasurable).pow_const s),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]
  calc ENNReal.ofReal (M ^ (1 / r)) * (∫⁻ y, convOp K0 g y ^ s) ^ (1 / s)
      ≤ ENNReal.ofReal (M ^ (1 / r)) *
          (ENNReal.ofReal (Cpow ^ (1 / s)) * (∫⁻ x, ‖g x‖ₑ ^ q) ^ (1 / q)) := by gcongr
    _ = ENNReal.ofReal (Cpow ^ (1 / s) * M ^ (1 / r)) * (∫⁻ x, ‖g x‖ₑ ^ q) ^ (1 / q) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _),
          mul_comm (M ^ (1 / r))]

/-! ### Section 2: Elementary Weak-$L^2$ and Weak-$L^{4/3}$ Oseen Wake Kernels -/

/-- The split linear isometry `WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) ≃ₗᵢ[ℝ] Euclid3`. -/
private def euclid3SplitLI : WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) ≃ₗᵢ[ℝ] Euclid3 :=
  { toFun := fun p ↦ WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2.ofLp.1, p.ofLp.2.ofLp.2]
    invFun := fun x ↦ WithLp.toLp 2 (x 0, WithLp.toLp 2 (x 1, x 2))
    map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
    map_smul' := fun c p ↦ by ext i; fin_cases i <;> rfl
    left_inv := fun p ↦ rfl
    right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
    norm_map' := fun p ↦ by
      change ‖(WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2.ofLp.1, p.ofLp.2.ofLp.2] : Euclid3)‖ = ‖p‖
      have hsq : ‖(WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2.ofLp.1, p.ofLp.2.ofLp.2] : Euclid3)‖ ^ 2 =
          ‖p‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs, add_assoc]
      have hnn :
          0 ≤ ‖(WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2.ofLp.1, p.ofLp.2.ofLp.2] : Euclid3)‖ :=
        norm_nonneg _
      nlinarith [hnn, norm_nonneg p] }

private lemma volume_preserving_euclid3Unpack :
    MeasurePreserving
      (fun p : ℝ × (ℝ × ℝ) ↦ (WithLp.toLp 2 ![p.1, p.2.1, p.2.2] : Euclid3))
      (volume.prod (volume.prod volume)) volume := by
  have h1 : MeasurePreserving
      (fun p : ℝ × (ℝ × ℝ) ↦ WithLp.toLp 2 (p.1, WithLp.toLp 2 p.2))
      (volume.prod (volume.prod volume)) volume := by
    have ha : MeasurePreserving (Prod.map id (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)))
        (volume.prod (volume.prod volume)) (volume.prod volume) :=
      (MeasurePreserving.id (volume : Measure ℝ)).prod
        (WithLp.volume_preserving_toLp (U := ℝ) (V := ℝ))
    exact (WithLp.volume_preserving_toLp (U := ℝ) (V := WithLp 2 (ℝ × ℝ))).comp ha
  exact euclid3SplitLI.measurePreserving.comp h1

private lemma volume_box_fiber_le {A : ℝ} (_hA : 0 ≤ A) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ t, 0 ≤ f t) (S : Set Euclid3)
    (hS : ∀ x ∈ S, |x 0| ≤ A ∧ |x 1| ≤ f (x 0) ∧ |x 2| ≤ f (x 0)) :
    volume S ≤ ENNReal.ofReal 4 * ∫⁻ t in Set.Icc (-A) A, ENNReal.ofReal (f t ^ 2) := by
  let B : Set Euclid3 := {x : Euclid3 | |x 0| ≤ A ∧ |x 1| ≤ f (x 0) ∧ |x 2| ≤ f (x 0)}
  have h0m : Measurable (fun x : Euclid3 ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable
  have h1m : Measurable (fun x : Euclid3 ↦ |x 1|) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).abs.measurable
  have h2m : Measurable (fun x : Euclid3 ↦ |x 2|) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).abs.measurable
  have hB_meas : MeasurableSet B :=
    (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).abs.measurable
      measurable_const).inter
      ((measurableSet_le h1m (hf_meas.comp h0m)).inter
        (measurableSet_le h2m (hf_meas.comp h0m)))
  have hSB : S ⊆ B := hS
  refine (measure_mono hSB).trans ?_
  rw [← volume_preserving_euclid3Unpack.measure_preimage hB_meas.nullMeasurableSet]
  let unpack : ℝ × (ℝ × ℝ) → Euclid3 := fun p ↦ WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  let g : ℝ × (ℝ × ℝ) → ℝ≥0∞ := Set.indicator (unpack ⁻¹' B) 1
  have hpre_meas : MeasurableSet (unpack ⁻¹' B) :=
    hB_meas.preimage volume_preserving_euclid3Unpack.measurable
  have hvol_eq : (volume.prod (volume.prod volume)) (unpack ⁻¹' B) =
      ∫⁻ p, g p ∂(volume.prod (volume.prod volume)) := by
    rw [lintegral_indicator_one hpre_meas]
  have hg_aem : AEMeasurable g (volume.prod (volume.prod volume)) :=
    (measurable_const.indicator hpre_meas).aemeasurable
  rw [hvol_eq, MeasureTheory.lintegral_prod g hg_aem]
  have hslice : ∀ t : ℝ,
      (∫⁻ q : ℝ × ℝ, g (t, q) ∂(volume.prod volume)) =
        Set.indicator (Set.Icc (-A) A) (fun t ↦ ENNReal.ofReal (4 * f t ^ 2)) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (-A) A
    · have ht_abs : |t| ≤ A := abs_le.2 ht
      have hset : (fun q : ℝ × ℝ ↦ g (t, q)) =
          Set.indicator (Set.Icc (-f t) (f t) ×ˢ Set.Icc (-f t) (f t)) 1 := by
        ext ⟨y, z⟩
        have hmem1 : (t, (y, z)) ∈ unpack ⁻¹' B ↔ |y| ≤ f t ∧ |z| ≤ f t := by
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, unpack, B,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, ht_abs, true_and]
        have hmem2 : (y, z) ∈ Set.Icc (-f t) (f t) ×ˢ Set.Icc (-f t) (f t) ↔
            |y| ≤ f t ∧ |z| ≤ f t := by
          simp only [Set.mem_prod, Set.mem_Icc, abs_le]
        by_cases h : |y| ≤ f t ∧ |z| ≤ f t
        · simp only [g, Set.indicator_of_mem (hmem1.2 h), Set.indicator_of_mem (hmem2.2 h),
            Pi.one_apply]
        · simp only [g, Set.indicator_of_notMem (mt hmem1.1 h),
            Set.indicator_of_notMem (mt hmem2.1 h)]
      rw [hset, lintegral_indicator_one (measurableSet_Icc.prod measurableSet_Icc),
        Measure.prod_prod, Real.volume_Icc, Set.indicator_of_mem ht,
        ← ENNReal.ofReal_mul (by linarith [hf_nn t])]
      congr 1; ring
    · have ht_abs : ¬ |t| ≤ A := fun h ↦ ht (abs_le.1 h)
      have hzero : ∀ q : ℝ × ℝ, g (t, q) = 0 := fun ⟨y, z⟩ ↦ by
        simp [g, unpack, B, ht_abs]
      simp [hzero, Set.indicator_of_notMem ht]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have h4 : ∀ t : ℝ,
      ENNReal.ofReal (4 * f t ^ 2) = ENNReal.ofReal 4 * ENNReal.ofReal (f t ^ 2) :=
    fun t ↦ ENNReal.ofReal_mul (by norm_num)
  simp_rw [h4]
  rw [lintegral_const_mul _ (hf_meas.pow_const 2).ennreal_ofReal]

/-- Anisotropic Oseen velocity wake kernel $K_0(x) = \|x\|^{-1} e^{-(\|x\| + x_0)/2}$. -/
def oseenWakeKernel0 (x : Euclid3) : ℝ :=
  if x = 0 then 0 else ‖x‖⁻¹ * Real.exp (-(‖x‖ + x 0) / 2)

/-- Anisotropic Oseen gradient wake kernel
$K_1(x) = (\|x\|^{-2} + \|x\|^{-3/2}) e^{-(\|x\| + x_0)/4}$. -/
def oseenWakeKernel1 (x : Euclid3) : ℝ :=
  if x = 0 then 0 else
    (‖x‖ ^ (-2 : ℝ) + ‖x‖ ^ (-3 / 2 : ℝ)) * Real.exp (-(‖x‖ + x 0) / 4)

/-- Evaluation of `oseenWakeKernel0` away from the origin. -/
lemma oseenWakeKernel0_of_ne_zero {x : Euclid3} (hx : x ≠ 0) :
    oseenWakeKernel0 x = ‖x‖⁻¹ * Real.exp (-(‖x‖ + x 0) / 2) := by
  simp only [oseenWakeKernel0, hx, ↓reduceIte]

/-- Evaluation of `oseenWakeKernel1` away from the origin. -/
lemma oseenWakeKernel1_of_ne_zero {x : Euclid3} (hx : x ≠ 0) :
    oseenWakeKernel1 x =
      (‖x‖ ^ (-2 : ℝ) + ‖x‖ ^ (-3 / 2 : ℝ)) * Real.exp (-(‖x‖ + x 0) / 4) := by
  simp only [oseenWakeKernel1, hx, ↓reduceIte]

/-- Measurability of the Oseen velocity wake kernel `oseenWakeKernel0`. -/
lemma measurable_oseenWakeKernel0 : Measurable oseenWakeKernel0 :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (continuous_norm.measurable.inv.mul
      (Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.add
          (PiLp.continuous_apply 2 _ (0 : Fin 3)).measurable).neg).div_const 2)))

/-- Measurability of the Oseen gradient wake kernel `oseenWakeKernel1`. -/
lemma measurable_oseenWakeKernel1 : Measurable oseenWakeKernel1 :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (((continuous_norm.measurable.pow_const (-2 : ℝ)).add
      (continuous_norm.measurable.pow_const (-3 / 2 : ℝ))).mul
      (Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.add
          (PiLp.continuous_apply 2 _ (0 : Fin 3)).measurable).neg).div_const 4)))

/-- Nonnegativity of the Oseen velocity wake kernel `oseenWakeKernel0`. -/
lemma oseenWakeKernel0_nonneg (x : Euclid3) : 0 ≤ oseenWakeKernel0 x := by
  by_cases hx : x = 0
  · simp [oseenWakeKernel0, hx]
  · simp only [oseenWakeKernel0, hx, ↓reduceIte]; positivity

/-- Nonnegativity of the Oseen gradient wake kernel `oseenWakeKernel1`. -/
lemma oseenWakeKernel1_nonneg (x : Euclid3) : 0 ≤ oseenWakeKernel1 x := by
  by_cases hx : x = 0
  · simp [oseenWakeKernel1, hx]
  · simp only [oseenWakeKernel1, hx, ↓reduceIte]; positivity

private lemma wake_phase_ge_transverse_sq (x : Euclid3) :
    (x 1) ^ 2 + (x 2) ^ 2 ≤ 2 * ‖x‖ * (‖x‖ + x 0) := by
  have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hx0 : |x 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 3)
  have h1 : ‖x‖ - x 0 ≤ 2 * ‖x‖ := by linarith [(abs_le.1 hx0).1]
  have h2 : 0 ≤ ‖x‖ + x 0 := by linarith [(abs_le.1 hx0).1]
  calc (x 1) ^ 2 + (x 2) ^ 2 = (‖x‖ - x 0) * (‖x‖ + x 0) := by linarith [hnorm_sq]
    _ ≤ (2 * ‖x‖) * (‖x‖ + x 0) := mul_le_mul_of_nonneg_right h1 h2

/-- Weak-$L^2$ tail bound for the Oseen velocity wake kernel `oseenWakeKernel0`. -/
theorem weakL2_oseenWakeKernel0 {α : ℝ} (hα : 0 < α) :
    volume {x : Euclid3 | α < oseenWakeKernel0 x} ≤ ENNReal.ofReal (32 * α ^ (-2 : ℝ)) := by
  have hsub : ∀ x ∈ {x : Euclid3 | α < oseenWakeKernel0 x},
      |x 0| ≤ α⁻¹ ∧ |x 1| ≤ 2 * α ^ (-1 / 2 : ℝ) ∧
        |x 2| ≤ 2 * α ^ (-1 / 2 : ℝ) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, oseenWakeKernel0] at hx
    have hx0 : x ≠ 0 := by
      intro h; simp only [h, ↓reduceIte] at hx; linarith
    simp only [hx0, ↓reduceIte] at hx
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hax0 : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 3)
    have hu_nn : 0 ≤ (‖x‖ + x 0) / 2 := by linarith [(abs_le.1 hax0).1]
    have hexp1 : Real.exp (-(‖x‖ + x 0) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hr_lt : ‖x‖ < α⁻¹ := by
      have h1 : α < ‖x‖⁻¹ :=
        hx.trans_le (mul_le_of_le_one_right (inv_nonneg.2 hr_pos.le) hexp1)
      exact (lt_inv_comm₀ hα hr_pos).1 h1
    have hbd_u : (‖x‖ + x 0) / 2 * Real.exp (-(‖x‖ + x 0) / 2) ≤ 1 := by
      have h1 : (‖x‖ + x 0) / 2 ≤ Real.exp ((‖x‖ + x 0) / 2) :=
        (Real.add_one_le_exp _).trans' (by linarith)
      rw [show -(‖x‖ + x 0) / 2 = -((‖x‖ + x 0) / 2) by ring, Real.exp_neg]
      exact (mul_inv_le_iff₀ (Real.exp_pos _)).2 (by linarith)
    have htrans : (x 1) ^ 2 + (x 2) ^ 2 ≤ 4 / α := by
      have h1 : α * (‖x‖ * ((‖x‖ + x 0) / 2)) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right hx.le
          (mul_nonneg hr_pos.le hu_nn)
        calc α * (‖x‖ * ((‖x‖ + x 0) / 2))
            ≤ ‖x‖⁻¹ * Real.exp (-(‖x‖ + x 0) / 2) *
                (‖x‖ * ((‖x‖ + x 0) / 2)) := hmul
          _ = (‖x‖⁻¹ * ‖x‖) *
                ((‖x‖ + x 0) / 2 * Real.exp (-(‖x‖ + x 0) / 2)) := by ring
          _ ≤ 1 * 1 := by
              rw [inv_mul_cancel₀ hr_pos.ne']
              exact mul_le_mul_of_nonneg_left hbd_u zero_le_one
          _ = 1 := one_mul 1
      have h2 := wake_phase_ge_transverse_sq x
      have h3 : (x 1) ^ 2 + (x 2) ^ 2 ≤ 4 * (‖x‖ * ((‖x‖ + x 0) / 2)) := by linarith
      rw [le_div_iff₀ hα]
      nlinarith
    have hsq_bd : (2 * α ^ (-1 / 2 : ℝ)) ^ 2 = 4 / α := by
      rw [mul_pow, ← Real.rpow_natCast (α ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hα.le]
      norm_num
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    have h1_le : |x 1| ≤ 2 * α ^ (-1 / 2 : ℝ) := by
      have hsq : |x 1| ^ 2 ≤ (2 * α ^ (-1 / 2 : ℝ)) ^ 2 := by
        rw [sq_abs, hsq_bd]; linarith [sq_nonneg (x 2)]
      nlinarith [abs_nonneg (x 1), Real.rpow_pos_of_pos hα (-1 / 2 : ℝ)]
    have h2_le : |x 2| ≤ 2 * α ^ (-1 / 2 : ℝ) := by
      have hsq : |x 2| ^ 2 ≤ (2 * α ^ (-1 / 2 : ℝ)) ^ 2 := by
        rw [sq_abs, hsq_bd]; linarith [sq_nonneg (x 1)]
      nlinarith [abs_nonneg (x 2), Real.rpow_pos_of_pos hα (-1 / 2 : ℝ)]
    exact ⟨hax0.trans hr_lt.le, h1_le, h2_le⟩
  refine (volume_box_fiber_le (inv_nonneg.2 hα.le) measurable_const
    (fun _ ↦ by positivity) _ hsub).trans ?_
  rw [setLIntegral_const, Real.volume_Icc, show α⁻¹ - -α⁻¹ = 2 * α⁻¹ by ring,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hsq : (2 * α ^ (-1 / 2 : ℝ)) ^ 2 = 4 * α⁻¹ := by
    rw [mul_pow, ← Real.rpow_natCast (α ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hα.le]
    norm_num
    rw [Real.rpow_neg_one]
  rw [hsq, show α ^ (-2 : ℝ) = α⁻¹ * α⁻¹ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hα.le, Real.rpow_natCast,
      sq, mul_inv]]
  ring

private lemma lintegral_Icc_neg_abs_rpow_neg_half {A : ℝ} (hA : 0 < A) :
    ∫⁻ t in Set.Icc (-A) A, ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ)) =
      ENNReal.ofReal (4 * A ^ (1 / 2 : ℝ)) := by
  have hnull : (volume : Measure ℝ) {0} = 0 := Real.volume_singleton
  have hsplit : (∫⁻ t in Set.Icc (-A) A, ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ))) =
      (∫⁻ t in Set.Ico (-A) 0, ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ))) +
      (∫⁻ t in Set.Ioc 0 A, ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ))) := by
    have h1 : Set.Icc (-A) A =ᵐ[volume] Set.Ico (-A) 0 ∪ Set.Ioc 0 A := by
      have hdiff : Set.Icc (-A) A \ (Set.Ico (-A) 0 ∪ Set.Ioc 0 A) ⊆ ({0} : Set ℝ) := by
        intro t ⟨ht, hnot⟩
        simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, not_or] at ht hnot
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnot.1 ⟨ht.1, hlt⟩
        · exact hnot.2 ⟨hgt, ht.2⟩
      have hsub : Set.Ico (-A) 0 ∪ Set.Ioc 0 A ⊆ Set.Icc (-A) A :=
        Set.union_subset (fun t ht ↦ ⟨ht.1, ht.2.le.trans hA.le⟩)
          (fun t ht ↦ ⟨(neg_nonpos.2 hA.le).trans ht.1.le, ht.2⟩)
      exact (MeasureTheory.ae_eq_set.2 ⟨measure_mono_null hdiff hnull,
        by rw [Set.sdiff_eq_empty.2 hsub, measure_empty]⟩)
    rw [setLIntegral_congr h1, lintegral_union measurableSet_Ioc
      (Set.disjoint_left.2 fun t h1 h2 ↦
        not_lt.2 (Set.mem_Ico.1 h1).2.le (Set.mem_Ioc.1 h2).1)]
  rw [hsplit]
  have hpos : ∫⁻ t in Set.Ioc (0 : ℝ) A, ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ)) =
      ENNReal.ofReal (2 * A ^ (1 / 2 : ℝ)) := by
    have hcongr : ∫⁻ t in Set.Ioc (0 : ℝ) A, ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ)) =
        ∫⁻ t in Set.Ioc (0 : ℝ) A, ENNReal.ofReal (t ^ (-1 / 2 : ℝ)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [abs_of_pos ht.1]
    rw [hcongr, lintegral_rpow_Ioc_eq (by norm_num) hA]
    congr 1
    norm_num
    ring
  have hneg : ∫⁻ t in Set.Ico (-A) (0 : ℝ), ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ)) =
      ENNReal.ofReal (2 * A ^ (1 / 2 : ℝ)) := by
    have hpre : Neg.neg ⁻¹' Set.Ico (-A) (0 : ℝ) = Set.Ioc 0 A := by
      ext t; simp [Set.mem_Ioc]
    have hmp :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ))) (Set.Ico (-A) 0)
    rw [hpre] at hmp
    rw [← hmp]
    have hcongr : ∫⁻ t in Set.Ioc (0 : ℝ) A, ENNReal.ofReal (|-t| ^ (-1 / 2 : ℝ)) =
        ∫⁻ t in Set.Ioc (0 : ℝ) A, ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [abs_neg]
    rw [hcongr, hpos]
  rw [hneg, hpos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma weakL43_piece_le {α : ℝ} (hα : 0 < α) {p : ℝ} (hp1 : p = 2 ∨ p = 3 / 2) :
    volume {x : Euclid3 | x ≠ 0 ∧ α < ‖x‖ ^ (-p) * Real.exp (-(‖x‖ + x 0) / 4)} ≤
      ENNReal.ofReal (256 * α ^ (-4 / 3 : ℝ)) := by
  have hp_pos : 0 < p := by rcases hp1 with rfl | rfl <;> norm_num
  by_cases hcase : p = 2 ∧ 1 ≤ α
  · rcases hcase with ⟨rfl, hα1⟩
    have hsub : ∀ x ∈
        {x : Euclid3 | x ≠ 0 ∧ α < ‖x‖ ^ (-2 : ℝ) * Real.exp (-(‖x‖ + x 0) / 4)},
        |x 0| ≤ α ^ (-1 / 2 : ℝ) ∧ |x 1| ≤ α ^ (-1 / 2 : ℝ) ∧
          |x 2| ≤ α ^ (-1 / 2 : ℝ) := by
      intro x ⟨hx0, hx⟩
      have hr_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hax0 : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 3)
      have hexp1 : Real.exp (-(‖x‖ + x 0) / 4) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith [(abs_le.1 hax0).1])
      have h1 : α < ‖x‖ ^ (-2 : ℝ) :=
        hx.trans_le (mul_le_of_le_one_right (Real.rpow_nonneg hr_pos.le _) hexp1)
      have hr_le : ‖x‖ ≤ α ^ (-1 / 2 : ℝ) := by
        have hpow := Real.rpow_le_rpow_of_nonpos hα h1.le (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        rw [← Real.rpow_mul hr_pos.le] at hpow
        norm_num at hpow
        simpa [neg_div] using hpow
      have hax1 : |x 1| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 3)
      have hax2 : |x 2| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (2 : Fin 3)
      exact ⟨hax0.trans hr_le, hax1.trans hr_le, hax2.trans hr_le⟩
    refine (volume_box_fiber_le (Real.rpow_nonneg hα.le _) measurable_const
      (fun _ ↦ Real.rpow_nonneg hα.le _) _ hsub).trans ?_
    rw [setLIntegral_const, Real.volume_Icc,
      show α ^ (-1 / 2 : ℝ) - -α ^ (-1 / 2 : ℝ) = 2 * α ^ (-1 / 2 : ℝ) by ring,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcube :
        4 * ((α ^ (-1 / 2 : ℝ)) ^ 2 * (2 * α ^ (-1 / 2 : ℝ))) = 8 * α ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (α ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hα.le]
      calc 4 * (α ^ ((-1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) * (2 * α ^ (-1 / 2 : ℝ)))
          = 8 * (α ^ ((-1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) * α ^ (-1 / 2 : ℝ)) := by ring
        _ = 8 * α ^ (-3 / 2 : ℝ) := by rw [← Real.rpow_add hα]; congr 2; norm_num
    rw [hcube]
    have hpow_le : α ^ (-3 / 2 : ℝ) ≤ α ^ (-4 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hα1 (by norm_num)
    linarith [Real.rpow_pos_of_pos hα (-4 / 3 : ℝ)]
  let A : ℝ := α ^ (-(1 / p))
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hα _
  let f : ℝ → ℝ := fun t ↦ if t = 0 then 0 else Real.sqrt (8 / (α * |t| ^ (1 / 2 : ℝ)))
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      ((measurable_const.div
        (measurable_const.mul (continuous_abs.measurable.pow_const _))).sqrt)
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ by
    by_cases ht : t = 0
    · simp [f, ht]
    · simp only [f, ht, ↓reduceIte]; exact Real.sqrt_nonneg _
  have hnull : volume {x : Euclid3 | x 0 = 0} = 0 := by
    have hmeas_z : MeasurableSet {x : Euclid3 | x 0 = 0} :=
      measurableSet_eq_fun (PiLp.continuous_apply 2 _ (0 : Fin 3)).measurable measurable_const
    rw [← volume_preserving_euclid3Unpack.measure_preimage hmeas_z.nullMeasurableSet]
    have hpre :
        (fun p : ℝ × (ℝ × ℝ) ↦ (WithLp.toLp 2 ![p.1, p.2.1, p.2.2] : Euclid3)) ⁻¹'
          {x : Euclid3 | x 0 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by
      ext ⟨t, y, z⟩; simp
    rw [hpre, Measure.prod_prod, Real.volume_singleton, zero_mul]
  let S : Set Euclid3 :=
    {x : Euclid3 | x ≠ 0 ∧ α < ‖x‖ ^ (-p) * Real.exp (-(‖x‖ + x 0) / 4)}
  have hsub_union : S ⊆ {x : Euclid3 | x 0 = 0} ∪ (S ∩ {x : Euclid3 | x 0 ≠ 0}) := by
    intro x hx
    by_cases h0 : x 0 = 0
    · exact Or.inl h0
    · exact Or.inr ⟨hx, h0⟩
  have hS_split : volume S ≤ volume (S ∩ {x : Euclid3 | x 0 ≠ 0}) := by
    calc volume S ≤ volume ({x : Euclid3 | x 0 = 0} ∪ (S ∩ {x : Euclid3 | x 0 ≠ 0})) :=
          measure_mono hsub_union
      _ ≤ volume {x : Euclid3 | x 0 = 0} + volume (S ∩ {x : Euclid3 | x 0 ≠ 0}) :=
          measure_union_le _ _
      _ = volume (S ∩ {x : Euclid3 | x 0 ≠ 0}) := by rw [hnull, zero_add]
  have hbox : ∀ x ∈ S ∩ {x : Euclid3 | x 0 ≠ 0},
      |x 0| ≤ A ∧ |x 1| ≤ f (x 0) ∧ |x 2| ≤ f (x 0) := by
    intro x ⟨⟨hx0, hx⟩, hx0_ne⟩
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hax0 : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 3)
    have hax0_pos : 0 < |x 0| := abs_pos.2 hx0_ne
    have hu_nn : 0 ≤ (‖x‖ + x 0) / 4 := by linarith [(abs_le.1 hax0).1]
    have hexp1 : Real.exp (-(‖x‖ + x 0) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hr_le : ‖x‖ ≤ A := by
      have h1 : α < ‖x‖ ^ (-p) :=
        hx.trans_le (mul_le_of_le_one_right (Real.rpow_nonneg hr_pos.le _) hexp1)
      have hpow := Real.rpow_le_rpow_of_nonpos hα h1.le
        (neg_nonpos.2 (one_div_nonneg.2 hp_pos.le))
      rw [← Real.rpow_mul hr_pos.le,
        show -p * -(1 / p) = 1 by field_simp [hp_pos.ne'], Real.rpow_one] at hpow
      exact hpow
    have hbd_u : (‖x‖ + x 0) / 4 * Real.exp (-(‖x‖ + x 0) / 4) ≤ 1 := by
      have h1 : (‖x‖ + x 0) / 4 ≤ Real.exp ((‖x‖ + x 0) / 4) :=
        (Real.add_one_le_exp _).trans' (by linarith)
      rw [show -(‖x‖ + x 0) / 4 = -((‖x‖ + x 0) / 4) by ring, Real.exp_neg]
      exact (mul_inv_le_iff₀ (Real.exp_pos _)).2 (by linarith)
    have htrans_raw : (x 1) ^ 2 + (x 2) ^ 2 ≤ 8 / (α * |x 0| ^ (p - 1)) := by
      have hp1_nn : 0 ≤ p - 1 := by rcases hp1 with rfl | rfl <;> norm_num
      have hpow_le : |x 0| ^ (p - 1) ≤ ‖x‖ ^ (p - 1) :=
        Real.rpow_le_rpow hax0_pos.le hax0 hp1_nn
      have h2 := wake_phase_ge_transverse_sq x
      have hrp : ‖x‖ ^ (p - 1) * ‖x‖ = ‖x‖ ^ p := by
        calc ‖x‖ ^ (p - 1) * ‖x‖ = ‖x‖ ^ (p - 1) * ‖x‖ ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = ‖x‖ ^ p := by rw [← Real.rpow_add hr_pos]; congr 1; ring
      have hmul : α * (‖x‖ ^ p * ((‖x‖ + x 0) / 4)) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_right hx.le
          (mul_nonneg (Real.rpow_nonneg hr_pos.le p) hu_nn)
        calc α * (‖x‖ ^ p * ((‖x‖ + x 0) / 4))
            ≤ ‖x‖ ^ (-p) * Real.exp (-(‖x‖ + x 0) / 4) *
                (‖x‖ ^ p * ((‖x‖ + x 0) / 4)) := h1
          _ = (‖x‖ ^ (-p) * ‖x‖ ^ p) *
                ((‖x‖ + x 0) / 4 * Real.exp (-(‖x‖ + x 0) / 4)) := by ring
          _ ≤ 1 * 1 := by
              rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
              exact mul_le_mul_of_nonneg_left hbd_u zero_le_one
          _ = 1 := one_mul 1
      have hnn_lhs2 : 0 ≤ α * |x 0| ^ (p - 1) :=
        mul_nonneg hα.le (Real.rpow_nonneg hax0_pos.le _)
      have hnn_rhs1 : 0 ≤ 2 * ‖x‖ * (‖x‖ + x 0) :=
        mul_nonneg (mul_nonneg (by norm_num) hr_pos.le) (by linarith [(abs_le.1 hax0).1])
      rw [le_div_iff₀ (mul_pos hα (Real.rpow_pos_of_pos hax0_pos _))]
      calc ((x 1) ^ 2 + (x 2) ^ 2) * (α * |x 0| ^ (p - 1))
          ≤ (2 * ‖x‖ * (‖x‖ + x 0)) * (α * ‖x‖ ^ (p - 1)) :=
            mul_le_mul h2 (mul_le_mul_of_nonneg_left hpow_le hα.le) hnn_lhs2 hnn_rhs1
        _ = 8 * (α * ((‖x‖ ^ (p - 1) * ‖x‖) * ((‖x‖ + x 0) / 4))) := by ring
        _ = 8 * (α * (‖x‖ ^ p * ((‖x‖ + x 0) / 4))) := by rw [hrp]
        _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 8 := mul_one 8
    have htrans : (x 1) ^ 2 + (x 2) ^ 2 ≤ 8 / (α * |x 0| ^ (1 / 2 : ℝ)) := by
      rcases hp1 with rfl | rfl
      · have hnorm_sq : (x 1) ^ 2 + (x 2) ^ 2 ≤ α⁻¹ := by
          have hsq : ‖x‖ ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hr_le
          have hA2 : A ^ 2 = α⁻¹ := by
            dsimp only [A]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hα.le]
            norm_num
            rw [Real.rpow_neg_one]
          have hle_n : (x 1) ^ 2 + (x 2) ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            simp only [Real.norm_eq_abs, sq_abs]
            linarith [sq_nonneg (x 0)]
          exact hle_n.trans (hsq.trans_eq hA2)
        have hprod : ((x 1) ^ 2 + (x 2) ^ 2) ^ 2 ≤ (8 / (α * |x 0| ^ (1 / 2 : ℝ))) ^ 2 := by
          have htr1 : (x 1) ^ 2 + (x 2) ^ 2 ≤ 8 / (α * |x 0|) := by
            simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using htrans_raw
          have h1 := mul_le_mul hnorm_sq htr1 (by positivity) (by positivity)
          have hsq_rhs : (8 / (α * |x 0| ^ (1 / 2 : ℝ))) ^ 2 = 64 / (α ^ 2 * |x 0|) := by
            rw [div_pow, mul_pow, ← Real.rpow_natCast (|x 0| ^ (1 / 2 : ℝ)) 2,
              ← Real.rpow_mul hax0_pos.le]
            norm_num
          rw [sq, hsq_rhs]
          refine h1.trans ?_
          rw [inv_mul_eq_div, div_div, show α * |x 0| * α = α ^ 2 * |x 0| by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2),
          show (0 : ℝ) < 8 / (α * |x 0| ^ (1 / 2 : ℝ)) by positivity]
      · simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using htrans_raw
    have hsq_f : f (x 0) ^ 2 = 8 / (α * |x 0| ^ (1 / 2 : ℝ)) := by
      have hne : x 0 ≠ 0 := hx0_ne
      simp only [f, hne, ↓reduceIte]
      exact Real.sq_sqrt (by positivity)
    refine ⟨hax0.trans hr_le, ?_, ?_⟩
    · have hsq : |x 1| ^ 2 ≤ f (x 0) ^ 2 := by
        rw [sq_abs, hsq_f]; linarith [sq_nonneg (x 2)]
      nlinarith [abs_nonneg (x 1), hf_nn (x 0)]
    · have hsq : |x 2| ^ 2 ≤ f (x 0) ^ 2 := by
        rw [sq_abs, hsq_f]; linarith [sq_nonneg (x 1)]
      nlinarith [abs_nonneg (x 2), hf_nn (x 0)]
  refine hS_split.trans ((volume_box_fiber_le hA_pos.le hf_meas hf_nn _ hbox).trans ?_)
  have hf2_le : ∀ t : ℝ,
      ENNReal.ofReal (f t ^ 2) ≤
        ENNReal.ofReal (8 / α) * ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ)) := by
    intro t
    by_cases ht : t = 0
    · simp [f, ht]
    · have ht_pos : 0 < |t| := abs_pos.2 ht
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      simp only [f, ht, ↓reduceIte,
        Real.sq_sqrt (by positivity : 0 ≤ 8 / (α * |t| ^ (1 / 2 : ℝ)))]
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht_pos.le,
        div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  calc ENNReal.ofReal 4 * ∫⁻ t in Set.Icc (-A) A, ENNReal.ofReal (f t ^ 2)
      ≤ ENNReal.ofReal 4 *
          ∫⁻ t in Set.Icc (-A) A,
            ENNReal.ofReal (8 / α) * ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ)) := by
        gcongr
        exact hf2_le _
    _ = ENNReal.ofReal 4 *
          (ENNReal.ofReal (8 / α) * ENNReal.ofReal (4 * A ^ (1 / 2 : ℝ))) := by
        rw [lintegral_const_mul _ (continuous_abs.measurable.pow_const _).ennreal_ofReal,
          lintegral_Icc_neg_abs_rpow_neg_half hA_pos]
    _ = ENNReal.ofReal (128 * (α⁻¹ * A ^ (1 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (256 * α ^ (-4 / 3 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hA_pow : α⁻¹ * A ^ (1 / 2 : ℝ) = α ^ (-(1 + 1 / (2 * p))) := by
          dsimp only [A]
          rw [← Real.rpow_mul hα.le, ← Real.rpow_neg_one α, ← Real.rpow_add hα]
          congr 1; field_simp [hp_pos.ne']; ring
        rw [hA_pow]
        rcases hp1 with rfl | rfl
        · have hα_lt1 : α < 1 := by
            by_contra hge; exact hcase ⟨rfl, not_lt.1 hge⟩
          have hpow : α ^ (-(1 + 1 / (2 * (2 : ℝ)))) ≤ α ^ (-4 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hα hα_lt1.le (by norm_num)
          linarith [Real.rpow_pos_of_pos hα (-4 / 3 : ℝ)]
        · have hexp : -(1 + 1 / (2 * (3 / 2 : ℝ))) = (-4 / 3 : ℝ) := by norm_num
          rw [hexp]
          linarith [Real.rpow_pos_of_pos hα (-4 / 3 : ℝ)]

/-- Weak-$L^{4/3}$ tail bound for the Oseen gradient wake kernel `oseenWakeKernel1`. -/
theorem weakL43_oseenWakeKernel1 {α : ℝ} (hα : 0 < α) :
    volume {x : Euclid3 | α < oseenWakeKernel1 x} ≤
      ENNReal.ofReal (2048 * α ^ (-4 / 3 : ℝ)) := by
  let S1 : Set Euclid3 :=
    {x : Euclid3 | x ≠ 0 ∧ α / 2 < ‖x‖ ^ (-2 : ℝ) * Real.exp (-(‖x‖ + x 0) / 4)}
  let S2 : Set Euclid3 :=
    {x : Euclid3 | x ≠ 0 ∧ α / 2 < ‖x‖ ^ (-3 / 2 : ℝ) * Real.exp (-(‖x‖ + x 0) / 4)}
  have hsub : {x : Euclid3 | α < oseenWakeKernel1 x} ⊆ S1 ∪ S2 := by
    intro x hx
    simp only [Set.mem_ofPred_eq, oseenWakeKernel1] at hx
    have hx0 : x ≠ 0 := by intro h; simp only [h, ↓reduceIte] at hx; linarith
    simp only [hx0, ↓reduceIte, add_mul] at hx
    by_contra hnot
    simp only [S1, S2, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_lt] at hnot
    linarith [hnot.1 hx0, hnot.2 hx0]
  have hS1 : volume S1 ≤ ENNReal.ofReal (256 * (α / 2) ^ (-4 / 3 : ℝ)) :=
    weakL43_piece_le (half_pos hα) (Or.inl rfl)
  have hS2 : volume S2 ≤ ENNReal.ofReal (256 * (α / 2) ^ (-4 / 3 : ℝ)) := by
    simpa only [S2, neg_div] using weakL43_piece_le (half_pos hα) (Or.inr rfl)
  calc volume {x : Euclid3 | α < oseenWakeKernel1 x}
      ≤ volume (S1 ∪ S2) := measure_mono hsub
    _ ≤ volume S1 + volume S2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal (256 * (α / 2) ^ (-4 / 3 : ℝ)) +
        ENNReal.ofReal (256 * (α / 2) ^ (-4 / 3 : ℝ)) := add_le_add hS1 hS2
    _ = ENNReal.ofReal (512 * (α / 2) ^ (-4 / 3 : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (2048 * α ^ (-4 / 3 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.div_rpow hα.le two_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg two_pos.le, show -(-4 / 3 : ℝ) = 4 / 3 by norm_num]
        have h2pow : (2 : ℝ) ^ (4 / 3 : ℝ) ≤ 4 := by
          calc (2 : ℝ) ^ (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
        nlinarith [Real.rpow_pos_of_pos hα (-4 / 3 : ℝ)]

end TauCeti.PDE
end
end
