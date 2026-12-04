module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Hardy's Integral Inequality and Quantitative Stein–Weiss Interpolation

This module develops two quantitative estimates in harmonic analysis and real interpolation:

1. **Hardy's integral inequality (`MeasureTheory.hardy_integral_ineq`)**: for `1 ≤ p` and
   an almost everywhere measurable `f : ℝ → ℝ≥0∞` on `Set.Ioi (0 : ℝ)`,
   `∫⁻ u in Set.Ioi 0, (∫⁻ s in Set.Ioo 0 u, f s) ^ (2 * p) * ENNReal.ofReal (u ^ (-p - 1)) ≤`
   `ENNReal.ofReal (4 ^ p) * ∫⁻ u in Set.Ioi 0, f u ^ (2 * p) * ENNReal.ofReal (u ^ (p - 1))`.
2. **Quantitative Stein–Weiss restricted strong-type to `L^p` (`p ≥ 3`) interpolation
   (`MeasureTheory.eLpNorm_le_of_restrictedStrongType_and_L2`)**: on any `σ`-finite measure space
   `(α, μ)`, an additive, positively homogeneous, monotone operator `T` with `L^q` a priori
   control for `2 ≤ q`, `L^2` bound `B`, and restricted strong-type `L^q` bound `A * q` on
   finite-measure indicators satisfies
   `eLpNorm (T f) (ENNReal.ofReal p) μ ≤`
   `ENNReal.ofReal (128 * max A B * p) * eLpNorm f (ENNReal.ofReal p) μ` for all `p ≥ 3`.

## Main declarations

* `MeasureTheory.hardy_integral_ineq`
* `MeasureTheory.eLpNorm_le_of_restrictedStrongType_and_L2`
-/

namespace MeasureTheory

public section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Hardy's Integral Inequality -/

/-- **Hardy's integral inequality with exact constant `4 ^ p`.** For any `1 ≤ p` and any almost
everywhere measurable `f : ℝ → ℝ≥0∞` on `Set.Ioi (0 : ℝ)`,
`∫⁻ u in Set.Ioi (0 : ℝ), (∫⁻ s in Set.Ioo 0 u, f s) ^ (2 * p) * ENNReal.ofReal (u ^ (-p - 1))`
is at most
`ENNReal.ofReal (4 ^ p) * ∫⁻ u in Set.Ioi (0 : ℝ), f u ^ (2 * p) * ENNReal.ofReal (u ^ (p - 1))`.
-/
theorem hardy_integral_ineq {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Set.Ioi (0 : ℝ)))) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ u in Set.Ioi (0 : ℝ),
        (∫⁻ s in Set.Ioo 0 u, f s) ^ (2 * p) * ENNReal.ofReal (u ^ (-p - 1)) ≤
      ENNReal.ofReal (4 ^ p) *
        ∫⁻ u in Set.Ioi (0 : ℝ), f u ^ (2 * p) * ENNReal.ofReal (u ^ (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p1 : 1 ≤ 2 * p := by linarith
  have h2p0 : 0 < 2 * p := by linarith
  let g : ℝ → ℝ≥0∞ := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hfg : f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := hf.ae_eq_mk
  have hlhs_eq :
      ∫⁻ u in Set.Ioi (0 : ℝ),
          (∫⁻ s in Set.Ioo 0 u, f s) ^ (2 * p) * ENNReal.ofReal (u ^ (-p - 1)) =
        ∫⁻ u in Set.Ioi (0 : ℝ),
          (∫⁻ s in Set.Ioo 0 u, g s) ^ (2 * p) * ENNReal.ofReal (u ^ (-p - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hae : f =ᵐ[volume.restrict (Set.Ioo 0 u)] g :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hfg
    rw [lintegral_congr_ae hae]
  have hrhs_eq :
      ∫⁻ u in Set.Ioi (0 : ℝ), f u ^ (2 * p) * ENNReal.ofReal (u ^ (p - 1)) =
        ∫⁻ u in Set.Ioi (0 : ℝ), g u ^ (2 * p) * ENNReal.ofReal (u ^ (p - 1)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfg] with u hu
    rw [hu]
  rw [hlhs_eq, hrhs_eq]
  have hscale_inner : ∀ u ∈ Set.Ioi (0 : ℝ),
      ∫⁻ s in Set.Ioo 0 u, g s = ENNReal.ofReal u * ∫⁻ r in Set.Ioo 0 1, g (r * u) := by
    intro u (hu : 0 < u)
    have hch := TauCeti.setLIntegral_comp_mul_left_mul_rpow g hu measurableSet_Ioo
      (S := Set.Ioo 0 u) (T := Set.Ioo 0 1)
      (fun r ↦ by
        simp only [mem_Ioo, mul_pos_iff_of_pos_left hu]
        exact ⟨fun h ↦ ⟨h.1, (mul_lt_iff_lt_one_right hu).2 h.2⟩,
          fun h ↦ ⟨h.1, (mul_lt_iff_lt_one_right hu).1 h.2⟩⟩)
      (fun _ hr ↦ hr.1.le) 0
    simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_add, Real.rpow_neg_one] at hch
    have hcomm : ∫⁻ r in Set.Ioo 0 1, g (r * u) = ∫⁻ r in Set.Ioo 0 1, g (u * r) :=
      setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by rw [mul_comm]
    rw [hcomm, hch, ← mul_assoc, ← ENNReal.ofReal_mul hu.le, mul_inv_cancel₀ hu.ne',
      ENNReal.ofReal_one, one_mul]
  let w : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (u ^ (p - 1))
  let μw : Measure ℝ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity w
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hF_meas : Measurable (Function.uncurry fun u r : ℝ ↦ g (r * u)) :=
    hg.comp (measurable_snd.mul measurable_fst)
  have hG_meas : Measurable fun u : ℝ ↦ (∫⁻ r, g (r * u) ∂ν) ^ (2 * p) :=
    (hF_meas.lintegral_prod_right' (ν := ν)).pow_const (2 * p)
  have hlhs_rewrite :
      ∫⁻ u in Set.Ioi (0 : ℝ),
          (∫⁻ s in Set.Ioo 0 u, g s) ^ (2 * p) * ENNReal.ofReal (u ^ (-p - 1)) =
        ∫⁻ u, (∫⁻ r, g (r * u) ∂ν) ^ (2 * p) ∂μw := by
    rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Set.Ioi (0 : ℝ))) hw_meas hG_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [hscale_inner u hu, ENNReal.mul_rpow_of_nonneg _ _ h2p0.le,
      ENNReal.ofReal_rpow_of_nonneg hu.le h2p0.le,
      mul_right_comm,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _), ← Real.rpow_add hu,
      show 2 * p + (-p - 1) = p - 1 by ring, Pi.mul_apply, mul_comm (w u)]
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := μw) (ν := ν)
    (f := fun u r ↦ g (r * u)) hF_meas.aemeasurable h2p1
  rw [one_div, ENNReal.rpow_inv_le_iff h2p0, ← one_div] at hmink
  have hrhs_slice : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ u, g (r * u) ^ (2 * p) ∂μw) ^ (1 / (2 * p)) =
        ENNReal.ofReal (r ^ (-1 / 2 : ℝ)) *
          (∫⁻ v in Set.Ioi (0 : ℝ), g v ^ (2 * p) * w v) ^ (1 / (2 * p)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr_meas : Measurable fun u : ℝ ↦ g (r * u) ^ (2 * p) :=
      (hg.comp (measurable_const_mul r)).pow_const (2 * p)
    rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Set.Ioi (0 : ℝ))) hw_meas hr_meas]
    have hcongr :
        (∫⁻ u in Set.Ioi (0 : ℝ), (w * fun u ↦ g (r * u) ^ (2 * p)) u) =
          ∫⁻ u in Set.Ioi (0 : ℝ), g (r * u) ^ (2 * p) * w u :=
      setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ mul_comm _ _
    rw [hcongr]
    have hch := TauCeti.setLIntegral_comp_mul_left_mul_rpow (fun v ↦ g v ^ (2 * p)) hr0
      measurableSet_Ioi (S := Set.Ioi (0 : ℝ)) (T := Set.Ioi (0 : ℝ))
      (fun u ↦ ⟨fun hu ↦ mul_pos hr0 hu, fun hu ↦ pos_of_mul_pos_right hu hr0.le⟩)
      (fun _ hu ↦ hu.le) (p - 1)
    rw [sub_add_cancel] at hch
    rw [hch, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr0.le _) (by positivity),
      ← Real.rpow_mul hr0.le, show -p * (1 / (2 * p)) = (-1 / 2 : ℝ) by field_simp]
  have hrhs_int :
      ∫⁻ r, (∫⁻ u, g (r * u) ^ (2 * p) ∂μw) ^ (1 / (2 * p)) ∂ν =
        2 * (∫⁻ v in Set.Ioi (0 : ℝ), g v ^ (2 * p) * w v) ^ (1 / (2 * p)) := by
    calc ∫⁻ r, (∫⁻ u, g (r * u) ^ (2 * p) ∂μw) ^ (1 / (2 * p)) ∂ν
        = ∫⁻ r in Set.Ioo 0 1, ENNReal.ofReal (r ^ (-1 / 2 : ℝ)) *
            (∫⁻ v in Set.Ioi (0 : ℝ), g v ^ (2 * p) * w v) ^ (1 / (2 * p)) :=
          setLIntegral_congr_fun measurableSet_Ioo hrhs_slice
      _ = (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-1 / 2 : ℝ))) *
            (∫⁻ v in Set.Ioi (0 : ℝ), g v ^ (2 * p) * w v) ^ (1 / (2 * p)) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
      _ = 2 * (∫⁻ v in Set.Ioi (0 : ℝ), g v ^ (2 * p) * w v) ^ (1 / (2 * p)) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) zero_le_one]
          norm_num
  have hconst : (2 : ℝ≥0∞) ^ (2 * p) = ENNReal.ofReal (4 ^ p) := by
    rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos two_pos,
      Real.rpow_mul two_pos.le]
    norm_num
  rw [hlhs_rewrite]
  calc ∫⁻ u, (∫⁻ r, g (r * u) ∂ν) ^ (2 * p) ∂μw
      ≤ (∫⁻ r, (∫⁻ u, g (r * u) ^ (2 * p) ∂μw) ^ (1 / (2 * p)) ∂ν) ^ (2 * p) := hmink
    _ = (2 * (∫⁻ v in Set.Ioi (0 : ℝ), g v ^ (2 * p) * w v) ^ (1 / (2 * p))) ^ (2 * p) := by
        rw [hrhs_int]
    _ = (2 : ℝ≥0∞) ^ (2 * p) *
          ((∫⁻ v in Set.Ioi (0 : ℝ), g v ^ (2 * p) * w v) ^ (1 / (2 * p))) ^ (2 * p) :=
        ENNReal.mul_rpow_of_nonneg _ _ h2p0.le
    _ = ENNReal.ofReal (4 ^ p) * ∫⁻ v in Set.Ioi (0 : ℝ), g v ^ (2 * p) * w v := by
        rw [hconst, ← ENNReal.rpow_mul, one_div_mul_cancel h2p0.ne', ENNReal.rpow_one]

/-! ### 2. Quantitative Stein–Weiss Restricted Strong-Type to `L^p` Interpolation -/

section SteinWeissLp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma T_finset_sum_ae {T : (α → ℝ) → (α → ℝ)} {q : ℝ} (hq : 2 ≤ q)
    (hT_add : ∀ q : ℝ, 2 ≤ q → ∀ f g : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → MemLp g (ENNReal.ofReal q) μ →
      T (f + g) =ᵐ[μ] T f + T g)
    (hT_smul : ∀ q : ℝ, 2 ≤ q → ∀ (c : ℝ) (f : α → ℝ),
      MemLp f (ENNReal.ofReal q) μ → T (c • f) =ᵐ[μ] c • T f)
    {ι : Type*} (s : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ i ∈ s, MemLp (g i) (ENNReal.ofReal q) μ) :
    T (∑ i ∈ s, g i) =ᵐ[μ] ∑ i ∈ s, T (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : T ((0 : ℝ) • (0 : α → ℝ)) =ᵐ[μ] (0 : ℝ) • T 0 :=
      hT_smul q hq 0 0 (MemLp.zero)
    simpa only [zero_smul] using h0
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have ha : MemLp (g a) (ENNReal.ofReal q) μ := hg a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, MemLp (g i) (ENNReal.ofReal q) μ :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : MemLp (∑ i ∈ s, g i) (ENNReal.ofReal q) μ :=
      memLp_finsetSum' s hs
    exact (hT_add q hq (g a) (∑ i ∈ s, g i) ha hsum).trans
      (EventuallyEq.add EventuallyEq.rfl (ih hs))

private lemma eLpNorm_dyadic_tail_le {T : (α → ℝ) → (α → ℝ)} {p : ℝ} (hp : 3 ≤ p)
    (hT_meas : ∀ q : ℝ, 2 ≤ q → ∀ f : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → AEStronglyMeasurable (T f) μ)
    (hT_add : ∀ q : ℝ, 2 ≤ q → ∀ f g : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → MemLp g (ENNReal.ofReal q) μ →
      T (f + g) =ᵐ[μ] T f + T g)
    (hT_smul : ∀ q : ℝ, 2 ≤ q → ∀ (c : ℝ) (f : α → ℝ),
      MemLp f (ENNReal.ofReal q) μ → T (c • f) =ᵐ[μ] c • T f)
    (hT_mono : ∀ q : ℝ, 2 ≤ q → ∀ f g : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → MemLp g (ENNReal.ofReal q) μ →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ g x) → ∀ᵐ x ∂μ, 0 ≤ T f x ∧ T f x ≤ T g x)
    (hT_apriori : ∀ q : ℝ, 2 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ f,
      MemLp f (ENNReal.ofReal q) μ →
      eLpNorm (T f) (ENNReal.ofReal q) μ ≤ M * eLpNorm f (ENNReal.ofReal q) μ)
    (hT_rwt : ∀ U : Set α, MeasurableSet U → μ U < ⊤ → ∀ q : ℝ, 2 ≤ q →
      eLpNorm (T (U.indicator 1)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (1 * q) * μ U ^ (1 / q))
    {b : α → ℝ} (hb_meas : Measurable b) (hb_nn : ∀ x, 0 ≤ b x)
    (hb_Lp : MemLp b (ENNReal.ofReal (2 * p)) μ) :
    eLpNorm (T b) (ENNReal.ofReal (2 * p)) μ ≤
      ENNReal.ofReal (8 * p) * ∫⁻ s in Set.Ioi (0 : ℝ), μ {x | s < b x} ^ (1 / (2 * p)) := by
  let q : ℝ := 2 * p
  have hq : 2 ≤ q := by dsimp [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hq_ne_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let E : ℤ → Set α := fun m ↦ {x | (2 : ℝ) ^ m < b x ∧ b x ≤ (2 : ℝ) ^ (m + 1)}
  have hE_meas : ∀ m : ℤ, MeasurableSet (E m) := fun m ↦
    (measurableSet_lt measurable_const hb_meas).inter (measurableSet_le hb_meas measurable_const)
  have hE_disj : Pairwise fun m₁ m₂ ↦ Disjoint (E m₁) (E m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm : m₁ + 1 ≤ m₂ := hlt
      have hpow : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ m₂ :=
        zpow_le_zpow_right₀ (by norm_num) hm
      exact (hx₁.2.trans hpow).not_gt hx₂.1
    · have hm : m₂ + 1 ≤ m₁ := hlt
      have hpow : (2 : ℝ) ^ (m₂ + 1) ≤ (2 : ℝ) ^ m₁ :=
        zpow_le_zpow_right₀ (by norm_num) hm
      exact (hx₂.2.trans hpow).not_gt hx₁.1
  have hE_fin : ∀ m : ℤ, μ (E m) < ⊤ := fun m ↦ by
    have hsub : E m ⊆ {x | ENNReal.ofReal ((2 : ℝ) ^ m) ≤ ‖b x‖ₑ} := by
      intro x hx
      rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hb_nn x)]
      exact ENNReal.ofReal_le_ofReal hx.1.le
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos two_pos m
    exact (measure_mono hsub).trans_lt <| hb_Lp.meas_ge_lt_top'_eNorm
      (ENNReal.ofReal_pos.2 hq_pos).ne' hq_ne_top (ENNReal.ofReal_pos.2 hpow_pos).ne'
      (fun h ↦ absurd h ENNReal.ofReal_ne_top)
  let bSeq : ℕ → α → ℝ := fun M ↦
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (E m).indicator b
  let gSeq : ℕ → α → ℝ := fun M ↦
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((2 : ℝ) ^ (m + 1)) • (E m).indicator (1 : α → ℝ)
  have hbSeq_Lp : ∀ M : ℕ, MemLp (bSeq M) (ENNReal.ofReal q) μ := fun M ↦
    memLp_finsetSum' _ fun m _ ↦ hb_Lp.indicator (hE_meas m).nullMeasurableSet
  have hgSeq_Lp : ∀ M : ℕ, MemLp (gSeq M) (ENNReal.ofReal q) μ := fun M ↦
    memLp_finsetSum' _ fun m _ ↦
      (memLp_indicator_const (ENNReal.ofReal q) (hE_meas m).nullMeasurableSet (1 : ℝ)
        (Or.inr (hE_fin m).ne)).const_smul _
  have hS_disj : Pairwise fun m₁ m₂ : ℤ ↦
      Disjoint (Set.Ioo ((2 : ℝ) ^ (m₁ - 1)) ((2 : ℝ) ^ m₁))
        (Set.Ioo ((2 : ℝ) ^ (m₂ - 1)) ((2 : ℝ) ^ m₂)) := by
    intro m₁ m₂ hne
    rw [Set.Ioo_disjoint_Ioo]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm : m₁ ≤ m₂ - 1 := Int.le_sub_one_of_lt hlt
      exact (min_le_left _ _).trans
        ((zpow_le_zpow_right₀ (by norm_num) hm).trans (le_max_right _ _))
    · have hm : m₂ ≤ m₁ - 1 := Int.le_sub_one_of_lt hlt
      exact (min_le_right _ _).trans
        ((zpow_le_zpow_right₀ (by norm_num) hm).trans (le_max_left _ _))
  let R : ℝ≥0∞ :=
    ENNReal.ofReal (8 * p) * ∫⁻ s in Set.Ioi (0 : ℝ), μ {x | s < b x} ^ (1 / q)
  have hbSeq_bound : ∀ M : ℕ, eLpNorm (T (bSeq M)) (ENNReal.ofReal q) μ ≤ R := by
    intro M
    have hbM_nn : ∀ x, 0 ≤ bSeq M x := fun x ↦ by
      dsimp [bSeq]
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun m _ ↦ indicator_nonneg (fun _ _ ↦ hb_nn _) _
    have hbM_le : ∀ x, bSeq M x ≤ gSeq M x := fun x ↦ by
      dsimp [bSeq, gSeq]
      rw [Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      by_cases hx : x ∈ E m
      · simp only [indicator_of_mem hx, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        exact hx.2
      · simp [indicator_of_notMem hx]
    have hmono_ae := hT_mono q hq (bSeq M) (gSeq M) (hbSeq_Lp M) (hgSeq_Lp M) hbM_nn hbM_le
    have hnorm_ae : ∀ᵐ x ∂μ, ‖T (bSeq M) x‖ₑ ≤ ‖T (gSeq M) x‖ₑ := by
      filter_upwards [hmono_ae] with x ⟨hx0, hxg⟩
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx0,
        abs_of_nonneg (hx0.trans hxg)]
      exact ENNReal.ofReal_le_ofReal hxg
    have hstep1 : eLpNorm (T (bSeq M)) (ENNReal.ofReal q) μ ≤
        eLpNorm (T (gSeq M)) (ENNReal.ofReal q) μ :=
      eLpNorm_mono_eNorm_ae (hT_meas q hq _ (hbSeq_Lp M)) hnorm_ae
    have hTg_sum : T (gSeq M) =ᵐ[μ]
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((2 : ℝ) ^ (m + 1)) • T ((E m).indicator 1) := by
      have h1 := T_finset_sum_ae hq hT_add hT_smul (Finset.Icc (-(M : ℤ)) (M : ℤ))
        (fun m ↦ ((2 : ℝ) ^ (m + 1)) • (E m).indicator (1 : α → ℝ))
        (fun m _ ↦ (memLp_indicator_const (ENNReal.ofReal q) (hE_meas m).nullMeasurableSet
          (1 : ℝ) (Or.inr (hE_fin m).ne)).const_smul _)
      have h2 : ∀ᵐ x ∂μ, ∀ m : ℤ,
          T (((2 : ℝ) ^ (m + 1)) • (E m).indicator (1 : α → ℝ)) x =
            (((2 : ℝ) ^ (m + 1)) • T ((E m).indicator 1)) x :=
        ae_all_iff.2 fun m ↦ hT_smul q hq ((2 : ℝ) ^ (m + 1)) ((E m).indicator 1)
          (memLp_indicator_const (ENNReal.ofReal q) (hE_meas m).nullMeasurableSet (1 : ℝ)
            (Or.inr (hE_fin m).ne))
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun m _ ↦ hx2 m
    have hstep2 : eLpNorm (T (gSeq M)) (ENNReal.ofReal q) μ ≤
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) *
            eLpNorm (T ((E m).indicator 1)) (ENNReal.ofReal q) μ := by
      rw [eLpNorm_congr_ae hTg_sum]
      refine (eLpNorm_sum_le hq_ge_one).trans ?_
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (zpow_pos two_pos _)]
    have hstep3 :
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) *
            eLpNorm (T ((E m).indicator 1)) (ENNReal.ofReal q) μ ≤
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ENNReal.ofReal (4 * q) *
            ∫⁻ s in Set.Ioo ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m), μ {x | s < b x} ^ (1 / q) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hrwt := hT_rwt (E m) (hE_meas m) (hE_fin m) q hq
      have hEm_sub : E m ⊆ {x | (2 : ℝ) ^ m < b x} := fun _ hx ↦ hx.1
      have hEm_pow : μ (E m) ^ (1 / q) ≤ μ {x | (2 : ℝ) ^ m < b x} ^ (1 / q) :=
        ENNReal.rpow_le_rpow (measure_mono hEm_sub) (by positivity)
      have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
        nth_rw 1 [show m = (m - 1) + 1 by ring]
        rw [zpow_add₀ two_ne_zero, zpow_one]
      have h2m1 : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (m - 1) := by
        nth_rw 1 [show m + 1 = (m - 1) + 2 by ring]
        rw [zpow_add₀ two_ne_zero]
        norm_num
        ring
      have hvol : volume (Set.Ioo ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m)) =
          ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) := by
        rw [Real.volume_Ioo, h2m]
        congr 1
        ring
      have hlen : ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) =
          ENNReal.ofReal 4 * volume (Set.Ioo ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m)) := by
        rw [hvol, ← ENNReal.ofReal_mul (by norm_num), h2m1]
      have hint_mono :
          volume (Set.Ioo ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m)) * μ {x | (2 : ℝ) ^ m < b x} ^ (1 / q) ≤
            ∫⁻ s in Set.Ioo ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m), μ {x | s < b x} ^ (1 / q) := by
        rw [mul_comm, ← setLIntegral_const]
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        exact ENNReal.rpow_le_rpow (measure_mono fun x hx ↦ hs.2.trans hx) (by positivity)
      calc ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * eLpNorm (T ((E m).indicator 1)) (ENNReal.ofReal q) μ
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * (ENNReal.ofReal (1 * q) * μ (E m) ^ (1 / q)) := by
            gcongr
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) *
              (ENNReal.ofReal q * μ {x | (2 : ℝ) ^ m < b x} ^ (1 / q)) := by
            rw [one_mul]
            gcongr
        _ = ENNReal.ofReal (4 * q) *
              (volume (Set.Ioo ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m)) *
                μ {x | (2 : ℝ) ^ m < b x} ^ (1 / q)) := by
            rw [hlen, ENNReal.ofReal_mul (p := 4) (q := q) (by norm_num)]
            ring
        _ ≤ ENNReal.ofReal (4 * q) *
              ∫⁻ s in Set.Ioo ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m), μ {x | s < b x} ^ (1 / q) := by
            gcongr
    have hstep4 :
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ENNReal.ofReal (4 * q) *
            ∫⁻ s in Set.Ioo ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m), μ {x | s < b x} ^ (1 / q) ≤ R := by
      rw [← Finset.mul_sum]
      have hunion :
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∫⁻ s in Set.Ioo ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m), μ {x | s < b x} ^ (1 / q) =
          ∫⁻ s in ⋃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Set.Ioo ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m),
            μ {x | s < b x} ^ (1 / q) :=
        (lintegral_biUnion_finset (hS_disj.set_pairwise _) (fun _ _ ↦ measurableSet_Ioo) _).symm
      dsimp only [R]
      rw [hunion, show (8 * p : ℝ) = 4 * q by dsimp [q]; ring]
      gcongr
      refine iUnion₂_subset fun m _ s hs ↦ ?_
      exact (zpow_pos two_pos (m - 1)).trans hs.1
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  have hbSeq_lim : ∀ x, Tendsto (fun M ↦ bSeq M x) atTop (𝓝 (b x)) := by
    intro x
    rcases (hb_nn x).eq_or_lt with hx0 | hxpos
    · have hzero : ∀ M : ℕ, bSeq M x = 0 := fun M ↦ by
        dsimp [bSeq]
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hm : x ∈ E m
        · simp [indicator_of_mem hm, ← hx0]
        · simp [indicator_of_notMem hm]
      simp [hzero, ← hx0]
    · let y : ℝ := Real.log (b x) / Real.log 2
      let m : ℤ := Int.ceil y - 1
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hm_lt : (m : ℝ) < y := by
        dsimp [m]
        push_cast
        linarith [Int.ceil_lt_add_one y]
      have hy_le : y ≤ ((m + 1 : ℤ) : ℝ) := by
        dsimp [m]
        push_cast
        linarith [Int.le_ceil y]
      have hx_mem : x ∈ E m := by
        refine ⟨?_, ?_⟩
        · have h1 : (m : ℝ) * Real.log 2 < Real.log (b x) := (lt_div_iff₀ hlog2).1 hm_lt
          have h2 : Real.exp ((m : ℝ) * Real.log 2) < b x := by
            simpa [Real.exp_log hxpos] using Real.exp_lt_exp.2 h1
          rw [← Real.rpow_intCast (2 : ℝ) m, Real.rpow_def_of_pos two_pos, mul_comm]
          exact h2
        · have h1 : Real.log (b x) ≤ ((m + 1 : ℤ) : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).1 hy_le
          have h2 : b x ≤ Real.exp (((m + 1 : ℤ) : ℝ) * Real.log 2) := by
            simpa [Real.exp_log hxpos] using Real.exp_le_exp.2 h1
          rw [← Real.rpow_intCast (2 : ℝ) (m + 1), Real.rpow_def_of_pos two_pos, mul_comm]
          exact h2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m.natAbs] with M hM
      have hm_mem : m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        rw [Finset.mem_Icc]
        omega
      dsimp [bSeq]
      rw [Finset.sum_apply, Finset.sum_eq_single m]
      · exact (indicator_of_mem hx_mem b).symm
      · intro k _ hkm
        have hnot : x ∉ E k := fun hxk ↦ Set.disjoint_left.1 (hE_disj hkm) hxk hx_mem
        exact indicator_of_notMem hnot b
      · intro hnot
        exact absurd hm_mem hnot
  have hbSeq_dom : ∀ M : ℕ, ∀ x : α, ‖bSeq M x - b x‖ₑ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * ‖b x‖ₑ := by
    intro M x
    rw [ENNReal.coe_one, one_mul]
    have hval : bSeq M x = 0 ∨ bSeq M x = b x := by
      dsimp [bSeq]
      rw [Finset.sum_apply]
      by_cases hex : ∃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), x ∈ E m
      · obtain ⟨m, hm, hxm⟩ := hex
        right
        rw [Finset.sum_eq_single m]
        · exact indicator_of_mem hxm b
        · intro k _ hkm
          exact indicator_of_notMem (fun hxk ↦ Set.disjoint_left.1 (hE_disj hkm) hxk hxm) b
        · intro hnot
          exact absurd hm hnot
      · left
        push Not at hex
        exact Finset.sum_eq_zero fun m hm ↦ indicator_of_notMem (hex m hm) b
    rcases hval with h0 | h1
    · rw [h0, zero_sub, eNorm_neg]
    · simp [h1]
  have hconv : Tendsto (fun M ↦ eLpNorm (bSeq M - b) (ENNReal.ofReal q) μ) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hq_ne_top
      (Eventually.of_forall fun M ↦ (hbSeq_Lp M).aestronglyMeasurable) hb_Lp
      (Eventually.of_forall fun M ↦ Eventually.of_forall (hbSeq_dom M))
      (Eventually.of_forall hbSeq_lim)
  obtain ⟨K, hK_top, hK⟩ := hT_apriori q hq
  change eLpNorm (T b) (ENNReal.ofReal q) μ ≤ R
  rcases eq_or_ne R ∞ with hRtop | _
  · rw [hRtop]
    exact le_top
  have hbound_seq : ∀ M : ℕ,
      eLpNorm (T b) (ENNReal.ofReal q) μ ≤
        R + K * eLpNorm (bSeq M - b) (ENNReal.ofReal q) μ := fun M ↦ by
    have hsplit : b = bSeq M + (b - bSeq M) := (add_sub_cancel _ _).symm
    have hT_eq : T b =ᵐ[μ] T (bSeq M) + T (b - bSeq M) := by
      conv_lhs => rw [hsplit]
      exact hT_add q hq (bSeq M) (b - bSeq M) (hbSeq_Lp M) (hb_Lp.sub (hbSeq_Lp M))
    rw [eLpNorm_congr_ae hT_eq]
    refine (eLpNorm_add_le (f := T (bSeq M)) (g := T (b - bSeq M)) hq_ge_one).trans
      (add_le_add (hbSeq_bound M) ?_)
    have hneg : b - bSeq M = -(bSeq M - b) := by ext x; simp
    refine (hK (b - bSeq M) (hb_Lp.sub (hbSeq_Lp M))).trans_eq ?_
    rw [hneg, eLpNorm_neg]
  have htend : Tendsto (fun M ↦ R + K * eLpNorm (bSeq M - b) (ENNReal.ofReal q) μ) atTop (𝓝 R) := by
    have hKconv : Tendsto (fun M ↦ K * eLpNorm (bSeq M - b) (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr hK_top.ne)
    simpa only [add_zero] using tendsto_const_nhds.add hKconv
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound_seq)

private lemma term_I_le [SigmaFinite μ] {p : ℝ} (hp : 3 ≤ p)
    {h : α → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x) :
    ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
        (ENNReal.ofReal (4 / t ^ 2) *
          ∫⁻ x, ({x | 1 / (16 * p) * t < h x}.indicator
            (fun x ↦ ENNReal.ofReal (h x ^ 2))) x ∂μ) *
          ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal ((64 * p) ^ p) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have h16p : 0 < 16 * p := by linarith
  let γ : ℝ := 1 / (16 * p)
  have hγ : 0 < γ := by positivity
  let F : ℝ → α → ℝ≥0∞ := fun t x ↦
    ENNReal.ofReal (4 * t ^ (p - 3)) *
      ({x | γ * t < h x}.indicator (fun x ↦ ENNReal.ofReal (h x ^ 2))) x
  have hF_meas : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet {z : ℝ × α | γ * z.1 < h z.2} :=
      measurableSet_lt (measurable_const.mul measurable_fst) (hh_meas.comp measurable_snd)
    have hpow : Measurable fun z : ℝ × α ↦ ENNReal.ofReal (4 * z.1 ^ (p - 3)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _))
    have hind : Measurable fun z : ℝ × α ↦
        {z : ℝ × α | γ * z.1 < h z.2}.indicator (fun z ↦ ENNReal.ofReal (h z.2 ^ 2)) z :=
      (ENNReal.measurable_ofReal.comp ((hh_meas.comp measurable_snd).pow_const 2)).indicator hset
    exact hpow.mul hind
  have hcongr_t :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal (4 / t ^ 2) *
            ∫⁻ x, ({x | γ * t < h x}.indicator (fun x ↦ ENNReal.ofReal (h x ^ 2))) x ∂μ) *
            ENNReal.ofReal (t ^ (p - 1)) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x, F t x ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hmeas_x : Measurable fun x ↦
        ({x | γ * t < h x}.indicator (fun x ↦ ENNReal.ofReal (h x ^ 2))) x :=
      (ENNReal.measurable_ofReal.comp (hh_meas.pow_const 2)).indicator
        (measurableSet_lt measurable_const hh_meas)
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
      show 4 / t ^ 2 * t ^ (p - 1) = 4 * t ^ (p - 3) by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le,
          ← Real.rpow_add ht]; norm_num; ring_nf,
      ← lintegral_const_mul _ hmeas_x]
  rw [hcongr_t, lintegral_lintegral_swap hF_meas.aemeasurable]
  have hG_meas_x : Measurable fun x : α ↦ ∫⁻ t in Set.Ioi (0 : ℝ), F t x :=
    hF_meas.lintegral_prod_left'
  have hinner : ∀ x,
      ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ), F t x ∂volume =
        ENNReal.ofReal (4 * p / (p - 2) * (16 * p) ^ (p - 2)) * ‖h x‖ₑ ^ p := fun x ↦ by
    rcases (hh_nn x).eq_or_lt with hx0 | hxpos
    · have hFx_meas : Measurable fun t ↦ F t x :=
        hF_meas.comp (measurable_id.prodMk measurable_const)
      have hzero : ∫⁻ t in Set.Ioi (0 : ℝ), F t x = 0 := by
        rw [lintegral_eq_zero_iff' hFx_meas.aemeasurable]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hnot : ¬ γ * t < h x := by rw [← hx0]; linarith [mul_pos hγ ht]
        simp only [F]
        rw [indicator_of_notMem (show x ∉ {x | γ * t < h x} from hnot), mul_zero]
        rfl
      rw [hzero, mul_zero, ← hx0, eNorm_zero, ENNReal.zero_rpow_of_pos hp0, mul_zero]
    · have hind_t : ∀ t ∈ Set.Ioi (0 : ℝ),
          F t x = ENNReal.ofReal (4 * h x ^ 2) *
            (Set.Ioo (0 : ℝ) (16 * p * h x)).indicator
              (fun t ↦ ENNReal.ofReal (t ^ (p - 3))) t := fun t (ht : 0 < t) ↦ by
        have hiff : γ * t < h x ↔ t ∈ Set.Ioo (0 : ℝ) (16 * p * h x) := by
          simp only [mem_Ioo, ht, true_and, γ, one_div, inv_mul_eq_div, div_lt_iff₀ h16p]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        by_cases hmem : t ∈ Set.Ioo (0 : ℝ) (16 * p * h x)
        · have hmem' : γ * t < h x := hiff.2 hmem
          simp only [F]
          rw [indicator_of_mem (show x ∈ {x | γ * t < h x} from hmem'),
            indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) (16 * p * h x) from hmem),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        · have hmem' : ¬ γ * t < h x := mt hiff.1 hmem
          simp only [F]
          rw [indicator_of_notMem (show x ∉ {x | γ * t < h x} from hmem'),
            indicator_of_notMem (show t ∉ Set.Ioo (0 : ℝ) (16 * p * h x) from hmem),
            mul_zero, mul_zero]
      have hIoo_meas : Measurable ((Set.Ioo (0 : ℝ) (16 * p * h x)).indicator
          (fun t ↦ ENNReal.ofReal (t ^ (p - 3)))) :=
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Ioo
      rw [setLIntegral_congr_fun measurableSet_Ioi hind_t,
        lintegral_const_mul (ENNReal.ofReal (4 * h x ^ 2)) hIoo_meas,
        setLIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
        TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < p - 3) (by positivity),
        Real.eNorm_eq_ofReal_abs, abs_of_pos hxpos,
        ENNReal.ofReal_rpow_of_pos hxpos,
        ← mul_assoc, ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (by positivity) (by linarith))
          (Real.rpow_nonneg h16p.le _))]
      congr 1
      rw [show p - 3 + 1 = p - 2 by ring, Real.mul_rpow (by positivity) hxpos.le,
        ← Real.rpow_two (h x),
        show p * (4 * h x ^ (2 : ℝ)) * ((16 * p) ^ (p - 2) * h x ^ (p - 2) / (p - 2)) =
          4 * p / (p - 2) * (16 * p) ^ (p - 2) * (h x ^ (2 : ℝ) * h x ^ (p - 2)) by ring,
        ← Real.rpow_add hxpos, show (2 : ℝ) + (p - 2) = p by ring]
  rw [← lintegral_const_mul (ENNReal.ofReal p) hG_meas_x]
  calc ∫⁻ x, ENNReal.ofReal p * (∫⁻ t in Set.Ioi (0 : ℝ), F t x) ∂μ
      = ∫⁻ x, ENNReal.ofReal (4 * p / (p - 2) * (16 * p) ^ (p - 2)) * ‖h x‖ₑ ^ p ∂μ :=
        lintegral_congr hinner
    _ = ENNReal.ofReal (4 * p / (p - 2) * (16 * p) ^ (p - 2)) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ :=
        lintegral_const_mul _ (hh_meas.eNorm.pow_const p)
    _ ≤ ENNReal.ofReal ((64 * p) ^ p) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
        gcongr
        have hp2 : 0 < p - 2 := by linarith
        have h1 : 4 * p / (p - 2) ≤ 12 := by
          rw [div_le_iff₀ hp2]
          linarith
        have h2 : (12 : ℝ) ≤ (16 * p) ^ 2 := by nlinarith
        calc 4 * p / (p - 2) * (16 * p) ^ (p - 2)
            ≤ (16 * p) ^ 2 * (16 * p) ^ (p - 2) :=
              mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg h16p.le _)
          _ = (16 * p) ^ p := by
              rw [← Real.rpow_two (16 * p), ← Real.rpow_add h16p,
                show (2 : ℝ) + (p - 2) = p by ring]
          _ ≤ (64 * p) ^ p := Real.rpow_le_rpow h16p.le (by linarith) hp0.le

private lemma term_II_le {p : ℝ} (hp : 3 ≤ p)
    {h : α → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x) :
    ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
        (ENNReal.ofReal ((16 * p / t) ^ (2 * p)) *
          (∫⁻ s in Set.Ioo 0 (1 / (16 * p) * t),
            μ {x | s < h x} ^ (1 / (2 * p))) ^ (2 * p)) *
          ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal ((64 * p) ^ p) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have h16p : 0 < 16 * p := by linarith
  let γ : ℝ := 1 / (16 * p)
  have hγ : 0 < γ := by positivity
  let H : ℝ → ℝ≥0∞ := fun s ↦ μ {x | s < h x} ^ (1 / (2 * p))
  have hH_anti : Antitone H := fun s₁ s₂ hle ↦
    ENNReal.rpow_le_rpow (measure_mono fun x hx ↦ hle.trans_lt hx) (by positivity)
  have hH_meas : Measurable H := hH_anti.measurable
  let G : ℝ → ℝ≥0∞ := fun u ↦ (∫⁻ s in Set.Ioo 0 u, H s) ^ (2 * p)
  have hcongr_t :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal ((16 * p / t) ^ (2 * p)) * G (γ * t)) * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal ((16 * p) ^ (2 * p)) *
          ∫⁻ t in Set.Ioi (0 : ℝ), G (γ * t) * ENNReal.ofReal (t ^ (-p - 1)) := by
    have hmeas_G : Measurable fun t ↦ G (γ * t) * ENNReal.ofReal (t ^ (-p - 1)) := by
      have hG_mono : Monotone fun t ↦ G (γ * t) := fun t₁ t₂ hle ↦
        ENNReal.rpow_le_rpow (lintegral_mono_set (Ioo_subset_Ioo_right (mul_le_mul_of_nonneg_left
          hle hγ.le))) (by positivity)
      exact hG_mono.measurable.mul
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
    rw [← lintegral_const_mul _ hmeas_G]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Real.div_rpow h16p.le ht.le, ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ht _),
      div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht _),
      ← Real.rpow_neg ht.le]
    calc ENNReal.ofReal ((16 * p) ^ (2 * p)) * ENNReal.ofReal (t ^ (-(2 * p))) * G (γ * t) *
            ENNReal.ofReal (t ^ (p - 1))
        = ENNReal.ofReal ((16 * p) ^ (2 * p)) *
            (G (γ * t) * (ENNReal.ofReal (t ^ (-(2 * p))) * ENNReal.ofReal (t ^ (p - 1)))) := by
          ring
      _ = ENNReal.ofReal ((16 * p) ^ (2 * p)) * (G (γ * t) * ENNReal.ofReal (t ^ (-p - 1))) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht,
            show -(2 * p) + (p - 1) = -p - 1 by ring]
  have hch := TauCeti.setLIntegral_comp_mul_left_mul_rpow G hγ measurableSet_Ioi
    (S := Set.Ioi (0 : ℝ)) (T := Set.Ioi (0 : ℝ))
    (fun t ↦ ⟨fun ht ↦ mul_pos hγ ht, fun ht ↦ pos_of_mul_pos_right ht hγ.le⟩)
    (fun _ ht ↦ ht.le) (-p - 1)
  rw [show -((-p - 1) + 1) = p by ring] at hch
  have hhardy := hardy_integral_ineq hH_meas.aemeasurable (by linarith : 1 ≤ p)
  have hlayer :
      ENNReal.ofReal p * ∫⁻ u in Set.Ioi (0 : ℝ), H u ^ (2 * p) * ENNReal.ofReal (u ^ (p - 1)) =
        ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
    have hH_pow : ∀ u, H u ^ (2 * p) = μ {x | u < h x} := fun u ↦ by
      dsimp [H]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
    simp_rw [hH_pow]
    rw [← lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hh_nn) hh_meas.aemeasurable hp0]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn x),
      ← ENNReal.ofReal_rpow_of_nonneg (hh_nn x) hp0.le]
  have hconst :
      ENNReal.ofReal ((16 * p) ^ (2 * p)) * ENNReal.ofReal (γ ^ p) * ENNReal.ofReal (4 ^ p) =
        ENNReal.ofReal ((64 * p) ^ p) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h16p.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h16p.le _) (Real.rpow_nonneg hγ.le _))]
    congr 1
    have hγ_pow : γ ^ p = (16 * p) ^ (-p) := by
      dsimp [γ]
      rw [one_div, Real.inv_rpow h16p.le, Real.rpow_neg h16p.le]
    rw [hγ_pow, ← Real.rpow_add h16p, show 2 * p + -p = p by ring,
      ← Real.mul_rpow h16p.le (by norm_num)]
    ring_nf
  calc ENNReal.ofReal p *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal ((16 * p / t) ^ (2 * p)) * G (γ * t)) * ENNReal.ofReal (t ^ (p - 1))
      = ENNReal.ofReal p * (ENNReal.ofReal ((16 * p) ^ (2 * p)) *
          (ENNReal.ofReal (γ ^ p) *
            ∫⁻ u in Set.Ioi (0 : ℝ), G u * ENNReal.ofReal (u ^ (-p - 1)))) := by
        rw [hcongr_t, hch]
    _ ≤ ENNReal.ofReal p * (ENNReal.ofReal ((16 * p) ^ (2 * p)) *
          (ENNReal.ofReal (γ ^ p) *
            (ENNReal.ofReal (4 ^ p) *
              ∫⁻ u in Set.Ioi (0 : ℝ), H u ^ (2 * p) * ENNReal.ofReal (u ^ (p - 1))))) := by
        gcongr
    _ = ENNReal.ofReal ((16 * p) ^ (2 * p)) * ENNReal.ofReal (γ ^ p) * ENNReal.ofReal (4 ^ p) *
          (ENNReal.ofReal p *
            ∫⁻ u in Set.Ioi (0 : ℝ), H u ^ (2 * p) * ENNReal.ofReal (u ^ (p - 1))) := by
        ring
    _ = ENNReal.ofReal ((64 * p) ^ p) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
        rw [hconst, hlayer]

private lemma eLpNorm_nonneg_le_one [SigmaFinite μ] {T : (α → ℝ) → (α → ℝ)} {p : ℝ} (hp : 3 ≤ p)
    (hT_meas : ∀ q : ℝ, 2 ≤ q → ∀ f : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → AEStronglyMeasurable (T f) μ)
    (hT_add : ∀ q : ℝ, 2 ≤ q → ∀ f g : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → MemLp g (ENNReal.ofReal q) μ →
      T (f + g) =ᵐ[μ] T f + T g)
    (hT_smul : ∀ q : ℝ, 2 ≤ q → ∀ (c : ℝ) (f : α → ℝ),
      MemLp f (ENNReal.ofReal q) μ → T (c • f) =ᵐ[μ] c • T f)
    (hT_mono : ∀ q : ℝ, 2 ≤ q → ∀ f g : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → MemLp g (ENNReal.ofReal q) μ →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ g x) → ∀ᵐ x ∂μ, 0 ≤ T f x ∧ T f x ≤ T g x)
    (hT_apriori : ∀ q : ℝ, 2 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ f,
      MemLp f (ENNReal.ofReal q) μ →
      eLpNorm (T f) (ENNReal.ofReal q) μ ≤ M * eLpNorm f (ENNReal.ofReal q) μ)
    (hT_rwt : ∀ U : Set α, MeasurableSet U → μ U < ⊤ → ∀ q : ℝ, 2 ≤ q →
      eLpNorm (T (U.indicator 1)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (1 * q) * μ U ^ (1 / q))
    (hT_L2 : ∀ f, MemLp f 2 μ → eLpNorm (T f) 2 μ ≤ ENNReal.ofReal 1 * eLpNorm f 2 μ)
    {h : α → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_Lp : MemLp h (ENNReal.ofReal p) μ) :
    eLpNorm (T h) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ (1 / p) * (64 * p)) * eLpNorm h (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hp2 : 2 ≤ p := by linarith
  have h2p : 2 ≤ 2 * p := by linarith
  have h16p : 0 < 16 * p := by linarith
  let γ : ℝ := 1 / (16 * p)
  have hγ : 0 < γ := by positivity
  have hTh_meas : AEStronglyMeasurable (T h) μ := hT_meas p hp2 h hh_Lp
  let a : ℝ → α → ℝ := fun t ↦ {x | γ * t < h x}.indicator h
  let b : ℝ → α → ℝ := fun t ↦ {x | h x ≤ γ * t}.indicator h
  have ha_Lp_p : ∀ t, MemLp (a t) (ENNReal.ofReal p) μ := fun t ↦
    hh_Lp.indicator (measurableSet_lt measurable_const hh_meas).nullMeasurableSet
  have hb_Lp_p : ∀ t, MemLp (b t) (ENNReal.ofReal p) μ := fun t ↦
    hh_Lp.indicator (measurableSet_le hh_meas measurable_const).nullMeasurableSet
  have ha_Lp_2 : ∀ t ∈ Set.Ioi (0 : ℝ), MemLp (a t) 2 μ := by
    intro t (ht : 0 < t)
    have ha_meas : AEStronglyMeasurable (a t) μ :=
      (hh_meas.indicator (measurableSet_lt measurable_const hh_meas)).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top ha_meas,
      ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hint : ∫⁻ x, ‖a t x‖ₑ ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal ((γ * t) ^ (2 - p)) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
      rw [← lintegral_const_mul _ (hh_meas.eNorm.pow_const p)]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : γ * t < h x
      · have hx_pos : 0 < h x := (mul_pos hγ ht).trans hx
        dsimp [a]
        rw [indicator_of_mem (show x ∈ {x | γ * t < h x} from hx), Real.eNorm_eq_ofReal_abs,
          abs_of_pos hx_pos, ENNReal.ofReal_rpow_of_pos hx_pos,
          ENNReal.ofReal_rpow_of_pos hx_pos,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hγ ht).le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : h x ^ (2 - p) ≤ (γ * t) ^ (2 - p) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hγ ht) hx.le (by linarith)
        calc h x ^ (2 : ℝ) = h x ^ (2 - p) * h x ^ p := by
              rw [← Real.rpow_add hx_pos, sub_add_cancel]
          _ ≤ (γ * t) ^ (2 - p) * h x ^ p :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hx_pos.le _)
      · dsimp [a]
        rw [indicator_of_notMem (show x ∉ {x | γ * t < h x} from hx), eNorm_zero,
          ENNReal.zero_rpow_of_pos two_pos]
        exact zero_le
    have hLp_fin : ∫⁻ x, ‖h x‖ₑ ^ p ∂μ < ∞ := by
      have hfin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top hh_Lp.eLpNorm_lt_top
      rwa [ENNReal.toReal_ofReal hp0.le] at hfin
    exact (hint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLp_fin)).ne
  have hb_Lp_2p : ∀ t ∈ Set.Ioi (0 : ℝ), MemLp (b t) (ENNReal.ofReal (2 * p)) μ := by
    intro t (ht : 0 < t)
    have hb_meas : AEStronglyMeasurable (b t) μ :=
      (hh_meas.indicator (measurableSet_le hh_meas measurable_const)).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top hb_meas, ENNReal.toReal_ofReal (by linarith)]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hint : ∫⁻ x, ‖b t x‖ₑ ^ (2 * p) ∂μ ≤
        ENNReal.ofReal ((γ * t) ^ p) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
      rw [← lintegral_const_mul _ (hh_meas.eNorm.pow_const p)]
      refine lintegral_mono fun x ↦ ?_
      have hbx_nn : 0 ≤ b t x := indicator_nonneg (fun _ _ ↦ hh_nn _) _
      have hbx_le : b t x ≤ γ * t := by
        dsimp [b]
        by_cases hx : h x ≤ γ * t
        · rwa [indicator_of_mem (show x ∈ {x | h x ≤ γ * t} from hx)]
        · rw [indicator_of_notMem (show x ∉ {x | h x ≤ γ * t} from hx)]
          exact (mul_pos hγ ht).le
      have hbx_le_h : ‖b t x‖ₑ ≤ ‖h x‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hbx_nn,
          abs_of_nonneg (hh_nn x)]
        exact ENNReal.ofReal_le_ofReal (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hh_nn _) x)
      rw [show 2 * p = p + p by ring, ENNReal.rpow_add_of_nonneg _ _ hp0.le hp0.le]
      refine mul_le_mul' ?_ (ENNReal.rpow_le_rpow hbx_le_h hp0.le)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hbx_nn,
        ← ENNReal.ofReal_rpow_of_nonneg (mul_pos hγ ht).le hp0.le]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hbx_le) hp0.le
    have hLp_fin : ∫⁻ x, ‖h x‖ₑ ^ p ∂μ < ∞ := by
      have hfin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top hh_Lp.eLpNorm_lt_top
      rwa [ENNReal.toReal_ofReal hp0.le] at hfin
    exact (hint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLp_fin)).ne
  let A_bd : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (4 / t ^ 2) *
    ∫⁻ x, ({x | γ * t < h x}.indicator (fun x ↦ ENNReal.ofReal (h x ^ 2))) x ∂μ
  let B_bd : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((16 * p / t) ^ (2 * p)) *
    (∫⁻ s in Set.Ioo 0 (γ * t), μ {x | s < h x} ^ (1 / (2 * p))) ^ (2 * p)
  have hA_meas : Measurable A_bd := by
    have hanti : Antitone fun t ↦
        ∫⁻ x, ({x | γ * t < h x}.indicator (fun x ↦ ENNReal.ofReal (h x ^ 2))) x ∂μ :=
      fun t₁ t₂ hle ↦ lintegral_mono fun x ↦ indicator_le_indicator_of_subset
        (ofPred_subset_ofPred.2 fun _ hx ↦ (mul_le_mul_of_nonneg_left hle hγ.le).trans_lt hx)
        (fun _ ↦ zero_le) x
    exact (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.pow_const 2))).mul
      hanti.measurable
  have hB_meas : Measurable B_bd := by
    have hmono : Monotone fun t ↦
        (∫⁻ s in Set.Ioo 0 (γ * t), μ {x | s < h x} ^ (1 / (2 * p))) ^ (2 * p) :=
      fun t₁ t₂ hle ↦ ENNReal.rpow_le_rpow
        (lintegral_mono_set (Ioo_subset_Ioo_right (mul_le_mul_of_nonneg_left hle hγ.le)))
        (by positivity)
    exact (ENNReal.measurable_ofReal.comp
      ((measurable_const.div measurable_id).pow_const (2 * p))).mul hmono.measurable
  have hpointwise : ∀ t ∈ Set.Ioi (0 : ℝ), μ {x | t < |T h x|} ≤ A_bd t + B_bd t := by
    intro t (ht : 0 < t)
    have hsplit : h = a t + b t := by
      ext x
      by_cases hx : γ * t < h x
      · simp [a, b, hx, hx.not_ge]
      · have hx' : h x ≤ γ * t := le_of_not_gt hx
        simp [a, b, hx, hx']
    have hT_split : T h =ᵐ[μ] T (a t) + T (b t) := by
      conv_lhs => rw [hsplit]
      exact hT_add p hp2 (a t) (b t) (ha_Lp_p t) (hb_Lp_p t)
    have hsub_ae : {x | t < |T h x|} ≤ᵐ[μ]
        ({x | t / 2 < |T (a t) x|} ∪ {x | t / 2 < |T (b t) x|} : Set α) := by
      filter_upwards [hT_split] with x hx
      intro hlt
      change t < |T h x| at hlt
      rw [hx, Pi.add_apply] at hlt
      have htri : t < |T (a t) x| + |T (b t) x| := hlt.trans_le (abs_add_le _ _)
      rcases lt_or_ge (t / 2) |T (a t) x| with ha | ha
      · exact Or.inl ha
      · exact Or.inr (by change t / 2 < |T (b t) x|; linarith)
    have hmeas_sum : μ {x | t < |T h x|} ≤
        μ {x | t / 2 < |T (a t) x|} + μ {x | t / 2 < |T (b t) x|} :=
      (measure_mono_ae hsub_ae).trans (measure_union_le _ _)
    have ht2 : 0 < t / 2 := by positivity
    have hmarkov_I : μ {x | t / 2 < |T (a t) x|} ≤ A_bd t := by
      have hsub : {x | t / 2 < |T (a t) x|} ⊆ {x | ENNReal.ofReal (t / 2) ≤ ‖T (a t) x‖ₑ} :=
        fun x hx ↦ by
          rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal hx.le
      have hmk := meas_ge_le_mul_pow_eLpNorm_eNorm (p := 2) μ two_ne_zero ENNReal.ofNat_ne_top
        (f := T (a t)) (ENNReal.ofReal_pos.2 ht2).ne' (fun h ↦ absurd h ENNReal.ofReal_ne_top)
      have hL2 := hT_L2 (a t) (ha_Lp_2 t ht)
      rw [ENNReal.ofReal_one, one_mul] at hL2
      have ha2_eq : eLpNorm (a t) 2 μ ^ (2 : ℝ) =
          ∫⁻ x, ({x | γ * t < h x}.indicator (fun x ↦ ENNReal.ofReal (h x ^ 2))) x ∂μ := by
        have ha_meas : AEStronglyMeasurable (a t) μ :=
          (hh_meas.indicator (measurableSet_lt measurable_const hh_meas)).aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top ha_meas,
          ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
          ENNReal.rpow_one]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : γ * t < h x
        · dsimp [a]
          rw [indicator_of_mem (show x ∈ {x | γ * t < h x} from hx),
            indicator_of_mem (show x ∈ {x | γ * t < h x} from hx),
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn x),
            ENNReal.rpow_two, ENNReal.ofReal_pow (hh_nn x) 2]
        · dsimp [a]
          rw [indicator_of_notMem (show x ∉ {x | γ * t < h x} from hx),
            indicator_of_notMem (show x ∉ {x | γ * t < h x} from hx),
            eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
      have hcoef : (ENNReal.ofReal (t / 2))⁻¹ ^ (2 : ℝ) = ENNReal.ofReal (4 / t ^ 2) := by
        rw [← ENNReal.ofReal_inv_of_pos ht2, ENNReal.ofReal_rpow_of_nonneg (by positivity)
          (by norm_num), Real.rpow_two]
        congr 1
        field_simp
        norm_num
      refine (measure_mono hsub).trans (hmk.trans ?_)
      rw [ENNReal.toReal_ofNat, hcoef]
      exact mul_le_mul_right ((ENNReal.rpow_le_rpow hL2 (by norm_num)).trans_eq ha2_eq) _
    have hmarkov_II : μ {x | t / 2 < |T (b t) x|} ≤ B_bd t := by
      have hsub : {x | t / 2 < |T (b t) x|} ⊆ {x | ENNReal.ofReal (t / 2) ≤ ‖T (b t) x‖ₑ} :=
        fun x hx ↦ by
          rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal hx.le
      have hmk := meas_ge_le_mul_pow_eLpNorm_eNorm (p := ENNReal.ofReal (2 * p)) μ
        (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top (f := T (b t))
        (ENNReal.ofReal_pos.2 ht2).ne' (fun h ↦ absurd h ENNReal.ofReal_ne_top)
      rw [ENNReal.toReal_ofReal (by linarith)] at hmk
      have hdyad := eLpNorm_dyadic_tail_le hp hT_meas hT_add hT_smul hT_mono hT_apriori hT_rwt
        (hh_meas.indicator (measurableSet_le hh_meas measurable_const))
        (fun x ↦ indicator_nonneg (fun _ _ ↦ hh_nn _) x) (hb_Lp_2p t ht)
      have htail_le :
          ∫⁻ s in Set.Ioi (0 : ℝ), μ {x | s < b t x} ^ (1 / (2 * p)) ≤
            ∫⁻ s in Set.Ioo 0 (γ * t), μ {x | s < h x} ^ (1 / (2 * p)) := by
        have hIoo_eq :
            ∫⁻ s in Set.Ioo 0 (γ * t), μ {x | s < h x} ^ (1 / (2 * p)) =
              ∫⁻ s in Set.Ioi (0 : ℝ), (Set.Ioo 0 (γ * t)).indicator
                (fun s ↦ μ {x | s < h x} ^ (1 / (2 * p))) s := by
          rw [setLIntegral_indicator measurableSet_Ioo,
            inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        rw [hIoo_eq]
        exact setLIntegral_mono' measurableSet_Ioi fun s (hs : 0 < s) ↦ by
          by_cases hlt : s < γ * t
          · rw [indicator_of_mem (show s ∈ Set.Ioo 0 (γ * t) from ⟨hs, hlt⟩)]
            exact ENNReal.rpow_le_rpow (measure_mono fun x hx ↦ hx.trans_le
              (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hh_nn _) x)) (by positivity)
          · have hempty : {x | s < b t x} = ∅ := by
              rw [eq_empty_iff_forall_notMem]
              intro x hx
              have hbx_le : b t x ≤ γ * t := by
                dsimp [b]
                by_cases hle : h x ≤ γ * t
                · rwa [indicator_of_mem (show x ∈ {x | h x ≤ γ * t} from hle)]
                · rw [indicator_of_notMem (show x ∉ {x | h x ≤ γ * t} from hle)]
                  exact (mul_pos hγ ht).le
              exact hlt (hx.trans_le hbx_le)
            rw [hempty, measure_empty, ENNReal.zero_rpow_of_pos (by positivity)]
            exact zero_le
      have hbd_pow :
          (ENNReal.ofReal (t / 2))⁻¹ ^ (2 * p) *
            (ENNReal.ofReal (8 * p) *
              ∫⁻ s in Set.Ioo 0 (γ * t), μ {x | s < h x} ^ (1 / (2 * p))) ^ (2 * p) =
            B_bd t := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_inv_of_pos ht2,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
          ← Real.mul_rpow (by positivity) (by positivity),
          show (t / 2)⁻¹ * (8 * p) = 16 * p / t by field_simp; ring]
      refine (measure_mono hsub).trans (hmk.trans ?_)
      calc (ENNReal.ofReal (t / 2))⁻¹ ^ (2 * p) *
              eLpNorm (T (b t)) (ENNReal.ofReal (2 * p)) μ ^ (2 * p)
          ≤ (ENNReal.ofReal (t / 2))⁻¹ ^ (2 * p) *
              (ENNReal.ofReal (8 * p) *
                ∫⁻ s in Set.Ioi (0 : ℝ), μ {x | s < b t x} ^ (1 / (2 * p))) ^ (2 * p) :=
            mul_le_mul_right (ENNReal.rpow_le_rpow hdyad (by positivity)) _
        _ ≤ (ENNReal.ofReal (t / 2))⁻¹ ^ (2 * p) *
              (ENNReal.ofReal (8 * p) *
                ∫⁻ s in Set.Ioo 0 (γ * t), μ {x | s < h x} ^ (1 / (2 * p))) ^ (2 * p) := by
            gcongr
        _ = B_bd t := hbd_pow
    exact hmeas_sum.trans (add_le_add hmarkov_I hmarkov_II)
  have hp_layer :
      eLpNorm (T h) (ENNReal.ofReal p) μ ^ p =
        ENNReal.ofReal p *
          ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < |T h x|} * ENNReal.ofReal (t ^ (p - 1)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top hTh_meas,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
    have hnorm_eq : ∫⁻ x, ‖T h x‖ₑ ^ p ∂μ = ∫⁻ x, ENNReal.ofReal (|T h x| ^ p) ∂μ :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [hnorm_eq, lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (ae_of_all _ fun _ ↦ abs_nonneg _) hTh_meas.norm.aemeasurable hp0]
  have hsum_bound :
      eLpNorm (T h) (ENNReal.ofReal p) μ ^ p ≤
        ENNReal.ofReal (2 * (64 * p) ^ p) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
    have hw_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 1)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    calc eLpNorm (T h) (ENNReal.ofReal p) μ ^ p
        = ENNReal.ofReal p *
            ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < |T h x|} * ENNReal.ofReal (t ^ (p - 1)) := hp_layer
      _ ≤ ENNReal.ofReal p *
            ∫⁻ t in Set.Ioi (0 : ℝ),
              (A_bd t * ENNReal.ofReal (t ^ (p - 1)) + B_bd t * ENNReal.ofReal (t ^ (p - 1))) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_) _
          rw [← add_mul]
          exact mul_le_mul_left (hpointwise t ht) _
      _ = ENNReal.ofReal p * (∫⁻ t in Set.Ioi (0 : ℝ), A_bd t * ENNReal.ofReal (t ^ (p - 1))) +
            ENNReal.ofReal p *
              (∫⁻ t in Set.Ioi (0 : ℝ), B_bd t * ENNReal.ofReal (t ^ (p - 1))) := by
          rw [lintegral_add_left (f := fun t ↦ A_bd t * ENNReal.ofReal (t ^ (p - 1)))
            (hA_meas.mul hw_meas), mul_add]
      _ ≤ ENNReal.ofReal ((64 * p) ^ p) * (∫⁻ x, ‖h x‖ₑ ^ p ∂μ) +
            ENNReal.ofReal ((64 * p) ^ p) * (∫⁻ x, ‖h x‖ₑ ^ p ∂μ) :=
          add_le_add (term_I_le hp hh_meas hh_nn) (term_II_le hp hh_meas hh_nn)
      _ = ENNReal.ofReal (2 * (64 * p) ^ p) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
          rw [← add_mul, ← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hroot := ENNReal.rpow_le_rpow hsum_bound (one_div_nonneg.2 hp0.le)
  have hh_eLp : eLpNorm h (ENNReal.ofReal p) μ = (∫⁻ x, ‖h x‖ₑ ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hh_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hp0.le),
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one, ← hh_eLp] at hroot
  exact hroot

private lemma eLpNorm_le_one [SigmaFinite μ] {T : (α → ℝ) → (α → ℝ)} {p : ℝ} (hp : 3 ≤ p)
    (hT_meas : ∀ q : ℝ, 2 ≤ q → ∀ f : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → AEStronglyMeasurable (T f) μ)
    (hT_add : ∀ q : ℝ, 2 ≤ q → ∀ f g : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → MemLp g (ENNReal.ofReal q) μ →
      T (f + g) =ᵐ[μ] T f + T g)
    (hT_smul : ∀ q : ℝ, 2 ≤ q → ∀ (c : ℝ) (f : α → ℝ),
      MemLp f (ENNReal.ofReal q) μ → T (c • f) =ᵐ[μ] c • T f)
    (hT_mono : ∀ q : ℝ, 2 ≤ q → ∀ f g : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → MemLp g (ENNReal.ofReal q) μ →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ g x) → ∀ᵐ x ∂μ, 0 ≤ T f x ∧ T f x ≤ T g x)
    (hT_apriori : ∀ q : ℝ, 2 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ f,
      MemLp f (ENNReal.ofReal q) μ →
      eLpNorm (T f) (ENNReal.ofReal q) μ ≤ M * eLpNorm f (ENNReal.ofReal q) μ)
    (hT_rwt : ∀ U : Set α, MeasurableSet U → μ U < ⊤ → ∀ q : ℝ, 2 ≤ q →
      eLpNorm (T (U.indicator 1)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (1 * q) * μ U ^ (1 / q))
    (hT_L2 : ∀ f, MemLp f 2 μ → eLpNorm (T f) 2 μ ≤ ENNReal.ofReal 1 * eLpNorm f 2 μ)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (T f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (128 * p) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp2 : 2 ≤ p := by linarith
  have hp_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  let g : α → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_Lp : MemLp g (ENNReal.ofReal p) μ := hf.ae_eq hfg
  have hTf_eq : T f =ᵐ[μ] T g := by
    have hdiff_zero : f - g =ᵐ[μ] 0 := hfg.mono fun x hx ↦ by simp [hx]
    have hdiff_Lp : MemLp (f - g) (ENNReal.ofReal p) μ := hf.sub hg_Lp
    obtain ⟨M, _, hM⟩ := hT_apriori p hp2
    have hTdiff_eLp : eLpNorm (T (f - g)) (ENNReal.ofReal p) μ = 0 := by
      refine nonpos_iff_eq_zero.1 ?_
      calc eLpNorm (T (f - g)) (ENNReal.ofReal p) μ
          ≤ M * eLpNorm (f - g) (ENNReal.ofReal p) μ := hM (f - g) hdiff_Lp
        _ = 0 := by rw [eLpNorm_eq_zero_of_ae_zero hdiff_zero, mul_zero]
    have hTdiff_zero : T (f - g) =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp0).ne').1 hTdiff_eLp
    have hf_split : f = g + (f - g) := (add_sub_cancel _ _).symm
    have hadd : T f =ᵐ[μ] T g + T (f - g) := by
      conv_lhs => rw [hf_split]
      exact hT_add p hp2 g (f - g) hg_Lp hdiff_Lp
    exact hadd.trans (hTdiff_zero.mono fun x hx ↦ by simp [hx])
  rw [eLpNorm_congr_ae hTf_eq, eLpNorm_congr_ae hfg]
  let gp : α → ℝ := fun x ↦ max (g x) 0
  let gn : α → ℝ := fun x ↦ max (-g x) 0
  have hgp_meas : Measurable gp := hg_meas.max measurable_const
  have hgn_meas : Measurable gn := hg_meas.neg.max measurable_const
  have hgp_nn : ∀ x, 0 ≤ gp x := fun x ↦ le_max_right _ _
  have hgn_nn : ∀ x, 0 ≤ gn x := fun x ↦ le_max_right _ _
  have hgp_Lp : MemLp gp (ENNReal.ofReal p) μ :=
    hg_Lp.mono hgp_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simp only [gp, Real.norm_eq_abs]
        rcases le_total 0 (g x) with hx | hx
        · simp [hx, abs_of_nonneg hx]
        · rw [max_eq_right hx]
          simp)
  have hgn_Lp : MemLp gn (ENNReal.ofReal p) μ :=
    hg_Lp.mono hgn_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simp only [gn, Real.norm_eq_abs]
        rcases le_total 0 (g x) with hx | hx
        · rw [max_eq_right (by linarith)]
          simp
        · simp [hx, abs_of_nonpos hx])
  have hg_split : g = gp + (-1 : ℝ) • gn := by
    ext x
    simp only [gp, gn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg]
    exact (max_zero_sub_max_neg_zero_eq_self (g x)).symm
  have hTg_eq : T g =ᵐ[μ] T gp + (-1 : ℝ) • T gn := by
    have hadd : T g =ᵐ[μ] T gp + T ((-1 : ℝ) • gn) := by
      conv_lhs => rw [hg_split]
      exact hT_add p hp2 gp ((-1 : ℝ) • gn) hgp_Lp (hgn_Lp.const_smul (-1))
    exact hadd.trans (EventuallyEq.add EventuallyEq.rfl (hT_smul p hp2 (-1) gn hgn_Lp))
  have hTg_tri : eLpNorm (T g) (ENNReal.ofReal p) μ ≤
      eLpNorm (T gp) (ENNReal.ofReal p) μ + eLpNorm (T gn) (ENNReal.ofReal p) μ := by
    rw [eLpNorm_congr_ae hTg_eq]
    refine (eLpNorm_add_le (f := T gp) (g := (-1 : ℝ) • T gn) hp_ge_one).trans ?_
    rw [eLpNorm_const_smul, eNorm_neg, eNorm_one, one_mul]
  have hgp_bd := eLpNorm_nonneg_le_one hp hT_meas hT_add hT_smul hT_mono hT_apriori hT_rwt hT_L2
    hgp_meas hgp_nn hgp_Lp
  have hgn_bd := eLpNorm_nonneg_le_one hp hT_meas hT_add hT_smul hT_mono hT_apriori hT_rwt hT_L2
    hgn_meas hgn_nn hgn_Lp
  have hsum_nn :
      eLpNorm gp (ENNReal.ofReal p) μ + eLpNorm gn (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (2 ^ ((p - 1) / p)) * eLpNorm g (ENNReal.ofReal p) μ := by
    have hrpow :
        (eLpNorm gp (ENNReal.ofReal p) μ + eLpNorm gn (ENNReal.ofReal p) μ) ^ p ≤
          (2 : ℝ≥0∞) ^ (p - 1) * eLpNorm g (ENNReal.ofReal p) μ ^ p := by
      have hpow_eq :
          eLpNorm gp (ENNReal.ofReal p) μ ^ p + eLpNorm gn (ENNReal.ofReal p) μ ^ p =
            eLpNorm g (ENNReal.ofReal p) μ ^ p := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
            ENNReal.ofReal_ne_top hgp_meas.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
            ENNReal.ofReal_ne_top hgn_meas.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
            ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]
        simp_rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        rw [← lintegral_add_left (hgp_meas.eNorm.pow_const p)]
        refine lintegral_congr fun x ↦ ?_
        rcases le_total 0 (g x) with hx | hx
        · simp [gp, gn, hx, ENNReal.zero_rpow_of_pos hp0]
        · simp [gp, gn, hx, Real.eNorm_eq_ofReal_abs, abs_of_nonpos hx,
            ENNReal.zero_rpow_of_pos hp0]
      rw [← hpow_eq]
      exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1
    have hroot := ENNReal.rpow_le_rpow hrpow (one_div_nonneg.2 hp0.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos two_pos,
      ← div_eq_mul_one_div] at hroot
    exact hroot
  have hconst_prod :
      ENNReal.ofReal (2 ^ (1 / p) * (64 * p)) * ENNReal.ofReal (2 ^ ((p - 1) / p)) =
        ENNReal.ofReal (128 * p) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc 2 ^ (1 / p) * (64 * p) * 2 ^ ((p - 1) / p)
        = (2 ^ (1 / p) * 2 ^ ((p - 1) / p)) * (64 * p) := by ring
      _ = 2 ^ (1 / p + (p - 1) / p) * (64 * p) := by rw [← Real.rpow_add two_pos]
      _ = 2 ^ (1 : ℝ) * (64 * p) := by
          congr 2
          field_simp
          ring
      _ = 128 * p := by norm_num; ring
  calc eLpNorm (T g) (ENNReal.ofReal p) μ
      ≤ eLpNorm (T gp) (ENNReal.ofReal p) μ + eLpNorm (T gn) (ENNReal.ofReal p) μ := hTg_tri
    _ ≤ ENNReal.ofReal (2 ^ (1 / p) * (64 * p)) * eLpNorm gp (ENNReal.ofReal p) μ +
          ENNReal.ofReal (2 ^ (1 / p) * (64 * p)) * eLpNorm gn (ENNReal.ofReal p) μ :=
        add_le_add hgp_bd hgn_bd
    _ = ENNReal.ofReal (2 ^ (1 / p) * (64 * p)) *
          (eLpNorm gp (ENNReal.ofReal p) μ + eLpNorm gn (ENNReal.ofReal p) μ) :=
        (mul_add _ _ _).symm
    _ ≤ ENNReal.ofReal (2 ^ (1 / p) * (64 * p)) *
          (ENNReal.ofReal (2 ^ ((p - 1) / p)) * eLpNorm g (ENNReal.ofReal p) μ) :=
        mul_le_mul_right hsum_nn _
    _ = ENNReal.ofReal (128 * p) * eLpNorm g (ENNReal.ofReal p) μ := by
        rw [← mul_assoc, hconst_prod]

private lemma eLpNorm_le_of_le_pos [SigmaFinite μ] {T : (α → ℝ) → (α → ℝ)} {A B M : ℝ}
    (hM : 0 < M) (hAM : A ≤ M) (hBM : B ≤ M)
    (hT_meas : ∀ q : ℝ, 2 ≤ q → ∀ f : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → AEStronglyMeasurable (T f) μ)
    (hT_add : ∀ q : ℝ, 2 ≤ q → ∀ f g : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → MemLp g (ENNReal.ofReal q) μ →
      T (f + g) =ᵐ[μ] T f + T g)
    (hT_smul : ∀ q : ℝ, 2 ≤ q → ∀ (c : ℝ) (f : α → ℝ),
      MemLp f (ENNReal.ofReal q) μ → T (c • f) =ᵐ[μ] c • T f)
    (hT_mono : ∀ q : ℝ, 2 ≤ q → ∀ f g : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → MemLp g (ENNReal.ofReal q) μ →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ g x) → ∀ᵐ x ∂μ, 0 ≤ T f x ∧ T f x ≤ T g x)
    (hT_apriori : ∀ q : ℝ, 2 ≤ q → ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ f,
      MemLp f (ENNReal.ofReal q) μ →
      eLpNorm (T f) (ENNReal.ofReal q) μ ≤ K * eLpNorm f (ENNReal.ofReal q) μ)
    (hT_rwt : ∀ U : Set α, MeasurableSet U → μ U < ⊤ → ∀ q : ℝ, 2 ≤ q →
      eLpNorm (T (U.indicator 1)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (A * q) * μ U ^ (1 / q))
    (hT_L2 : ∀ f, MemLp f 2 μ → eLpNorm (T f) 2 μ ≤ ENNReal.ofReal B * eLpNorm f 2 μ)
    {p : ℝ} (hp : 3 ≤ p) {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (T f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (128 * M * p) * eLpNorm f (ENNReal.ofReal p) μ := by
  let T' : (α → ℝ) → (α → ℝ) := fun g ↦ M⁻¹ • T g
  have hMinv : 0 < M⁻¹ := inv_pos.2 hM
  have hT'_meas : ∀ q : ℝ, 2 ≤ q → ∀ g : α → ℝ,
      MemLp g (ENNReal.ofReal q) μ → AEStronglyMeasurable (T' g) μ := fun q hq g hg ↦
    (hT_meas q hq g hg).const_smul M⁻¹
  have hT'_add : ∀ q : ℝ, 2 ≤ q → ∀ g₁ g₂ : α → ℝ,
      MemLp g₁ (ENNReal.ofReal q) μ → MemLp g₂ (ENNReal.ofReal q) μ →
      T' (g₁ + g₂) =ᵐ[μ] T' g₁ + T' g₂ := fun q hq g₁ g₂ hg₁ hg₂ ↦ by
    filter_upwards [hT_add q hq g₁ g₂ hg₁ hg₂] with x hx
    simp only [T', Pi.smul_apply, Pi.add_apply, smul_eq_mul, hx, mul_add]
  have hT'_smul : ∀ q : ℝ, 2 ≤ q → ∀ (c : ℝ) (g : α → ℝ),
      MemLp g (ENNReal.ofReal q) μ → T' (c • g) =ᵐ[μ] c • T' g := fun q hq c g hg ↦ by
    filter_upwards [hT_smul q hq c g hg] with x hx
    simp only [T', Pi.smul_apply, smul_eq_mul, hx]
    ring
  have hT'_mono : ∀ q : ℝ, 2 ≤ q → ∀ g₁ g₂ : α → ℝ,
      MemLp g₁ (ENNReal.ofReal q) μ → MemLp g₂ (ENNReal.ofReal q) μ →
      (∀ x, 0 ≤ g₁ x) → (∀ x, g₁ x ≤ g₂ x) → ∀ᵐ x ∂μ, 0 ≤ T' g₁ x ∧ T' g₁ x ≤ T' g₂ x :=
    fun q hq g₁ g₂ hg₁ hg₂ h1 h2 ↦ by
      filter_upwards [hT_mono q hq g₁ g₂ hg₁ hg₂ h1 h2] with x ⟨hx0, hxg⟩
      exact ⟨mul_nonneg hMinv.le hx0, mul_le_mul_of_nonneg_left hxg hMinv.le⟩
  have hT'_apriori : ∀ q : ℝ, 2 ≤ q → ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ g,
      MemLp g (ENNReal.ofReal q) μ →
      eLpNorm (T' g) (ENNReal.ofReal q) μ ≤ K * eLpNorm g (ENNReal.ofReal q) μ := fun q hq ↦ by
    obtain ⟨K, hK_top, hK⟩ := hT_apriori q hq
    refine ⟨ENNReal.ofReal M⁻¹ * K, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_top, fun g hg ↦ ?_⟩
    dsimp [T']
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hMinv, mul_assoc]
    exact mul_le_mul_right (hK g hg) _
  have hT'_rwt : ∀ U : Set α, MeasurableSet U → μ U < ⊤ → ∀ q : ℝ, 2 ≤ q →
      eLpNorm (T' (U.indicator 1)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (1 * q) * μ U ^ (1 / q) :=
    fun U hU hμU q hq ↦ by
      dsimp [T']
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hMinv]
      refine (mul_le_mul_right (hT_rwt U hU hμU q hq) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hMinv.le]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [one_mul, ← mul_assoc]
      exact mul_le_of_le_one_left (by linarith) ((inv_mul_le_one₀ hM).2 hAM)
  have hT'_L2 : ∀ g, MemLp g 2 μ → eLpNorm (T' g) 2 μ ≤ ENNReal.ofReal 1 * eLpNorm g 2 μ :=
    fun g hg ↦ by
      dsimp [T']
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hMinv]
      refine (mul_le_mul_right (hT_L2 g hg) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hMinv.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((inv_mul_le_one₀ hM).2 hBM)) _
  have hscaled := eLpNorm_le_one hp hT'_meas hT'_add hT'_smul hT'_mono hT'_apriori hT'_rwt hT'_L2 hf
  dsimp [T'] at hscaled
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hMinv] at hscaled
  have hmul := mul_le_mul_right hscaled (ENNReal.ofReal M)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le, mul_inv_cancel₀ hM.ne', ENNReal.ofReal_one, one_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul hM.le] at hmul
  simpa only [show M * (128 * p) = 128 * M * p by ring] using hmul

/-- **Quantitative Stein–Weiss restricted strong-type to `L^p` (`p ≥ 3`) interpolation theorem.**
On any `σ`-finite measure space `(α, μ)`, suppose an operator `T : (α → ℝ) → (α → ℝ)` satisfies
a.e. measurability, additivity, scalar homogeneity, positivity/monotonicity, finite a priori
`L^q` bounds for all `q ≥ 2`, restricted strong type `‖T 1_U‖_q ≤ A * q * μ(U)^(1/q)` for
`q ≥ 2` and finite-measure measurable sets `U`, and strong `L^2` boundedness with constant `B`.
Then for every `p ≥ 3` and every `f ∈ L^p(μ)`,
`eLpNorm (T f) (ENNReal.ofReal p) μ ≤`
`ENNReal.ofReal (128 * max A B * p) * eLpNorm f (ENNReal.ofReal p) μ`.
-/
theorem eLpNorm_le_of_restrictedStrongType_and_L2 [SigmaFinite μ]
    {T : (α → ℝ) → (α → ℝ)} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT_meas : ∀ q : ℝ, 2 ≤ q → ∀ f : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → AEStronglyMeasurable (T f) μ)
    (hT_add : ∀ q : ℝ, 2 ≤ q → ∀ f g : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → MemLp g (ENNReal.ofReal q) μ →
      T (f + g) =ᵐ[μ] T f + T g)
    (hT_smul : ∀ q : ℝ, 2 ≤ q → ∀ (c : ℝ) (f : α → ℝ),
      MemLp f (ENNReal.ofReal q) μ → T (c • f) =ᵐ[μ] c • T f)
    (hT_mono : ∀ q : ℝ, 2 ≤ q → ∀ f g : α → ℝ,
      MemLp f (ENNReal.ofReal q) μ → MemLp g (ENNReal.ofReal q) μ →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ g x) → ∀ᵐ x ∂μ, 0 ≤ T f x ∧ T f x ≤ T g x)
    (hT_apriori : ∀ q : ℝ, 2 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ f,
      MemLp f (ENNReal.ofReal q) μ →
      eLpNorm (T f) (ENNReal.ofReal q) μ ≤ M * eLpNorm f (ENNReal.ofReal q) μ)
    (hT_rwt : ∀ U : Set α, MeasurableSet U → μ U < ⊤ → ∀ q : ℝ, 2 ≤ q →
      eLpNorm (T (U.indicator 1)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (A * q) * μ U ^ (1 / q))
    (hT_L2 : ∀ f, MemLp f 2 μ → eLpNorm (T f) 2 μ ≤ ENNReal.ofReal B * eLpNorm f 2 μ)
    {p : ℝ} (hp : 3 ≤ p) {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (T f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (128 * max A B * p) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hmax : 0 ≤ max A B := le_max_of_le_left hA
  rcases hmax.eq_or_lt with h0 | hpos
  · have hA0 : A = 0 := le_antisymm (le_trans (le_max_left A B) h0.symm.le) hA
    have hB0 : B = 0 := le_antisymm (le_trans (le_max_right A B) h0.symm.le) hB
    rw [← h0, mul_zero, zero_mul, ENNReal.ofReal_zero, zero_mul]
    have hbound : ∀ ε : ℝ, 0 < ε →
        eLpNorm (T f) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (128 * ε * p) * eLpNorm f (ENNReal.ofReal p) μ := fun ε hε ↦
      eLpNorm_le_of_le_pos hε (hA0 ▸ hε.le) (hB0 ▸ hε.le)
        hT_meas hT_add hT_smul hT_mono hT_apriori hT_rwt hT_L2 hp hf
    have htend :
        Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (128 * ε * p) * eLpNorm f (ENNReal.ofReal p) μ)
          (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (128 * ε * p)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun ε : ℝ ↦ ENNReal.ofReal (128 * ε * p) :=
          ENNReal.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)
        simpa only [mul_zero, zero_mul, ENNReal.ofReal_zero] using
          (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hf.eLpNorm_ne_top)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (eventually_nhdsWithin_of_forall fun ε (hε : ε ∈ Set.Ioi 0) ↦ hbound ε hε)
  · exact eLpNorm_le_of_le_pos hpos (le_max_left A B) (le_max_right A B)
      hT_meas hT_add hT_smul hT_mono hT_apriori hT_rwt hT_L2 hp hf

end SteinWeissLp

end

end MeasureTheory
