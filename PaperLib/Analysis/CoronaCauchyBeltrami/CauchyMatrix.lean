module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyHaar
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dyadic Haar Matrix, Far-Field Decay, and Nested Splitting for the Lipschitz Cauchy Operator

This module develops the decidable dyadic arithmetic predicates, far-field smoothness and universal
interval $L^1$ estimates for `Complex.lipschitzCauchyOp` on Haar functions, elementary geometric
and telescoping series helpers, and the Haar matrix entries with skew-symmetry and nested
paraproduct/remainder splitting.

## Main declarations

- `Complex.stronglyMeasurable_lipschitzCauchyOp`: strong measurability of `lipschitzCauchyOp`.
- `Complex.dyadicSub`, `Complex.dyadicDisjLe`, `Complex.dyadicSub_iff`,
  `Complex.dyadicDisjLe_iff`: decidable integer predicates for inclusion and disjointness of
  dyadic intervals.
- `Complex.norm_lipschitzCauchyOp_haarFun_le_of_far`,
  `Complex.lintegral_lipschitzCauchyOp_haarFun_Icc_far_right`,
  `Complex.lintegral_lipschitzCauchyOp_haarFun_Icc_far_left`,
  `Complex.lintegral_lipschitzCauchyOp_haarFun_Icc_univ_right`,
  `Complex.lintegral_lipschitzCauchyOp_haarFun_Icc_univ_left`: far-field and universal interval
  $L^1$ bounds on Haar functions.
- `Complex.haarMatrix`, `Complex.haarMatrix_skew`, `Complex.haarMatrix_diag_eq_zero`,
  `Complex.haarSign`, `Complex.haarChild`, `Complex.haarSibling`,
  `Complex.haarMatrixNestedRem`, `Complex.haarMatrix_eq_paraproduct_add_rem`: Haar matrix API.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### 1. Strong measurability and decidable dyadic arithmetic predicates -/

/-- `Complex.lipschitzCauchyOp` produces a strongly measurable function whenever its input is
a.e. strongly measurable. -/
theorem stronglyMeasurable_lipschitzCauchyOp {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    StronglyMeasurable (lipschitzCauchyOp φ ε f) := by
  have hγ : Continuous (lipschitzGraphPt φ) :=
    Complex.continuous_ofReal.add
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
  have heq : lipschitzCauchyOp φ ε f = lipschitzCauchyOp φ ε (hf.mk f) := by
    ext x
    exact integral_congr_ae (hf.ae_eq_mk.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [heq]
  have hK : StronglyMeasurable (fun p : ℝ × ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ p.2 - lipschitzGraphPt φ p.1) * hf.mk f p.2) :=
    (((continuous_smoothCauchyKernel hε).comp
      ((hγ.comp continuous_snd).sub (hγ.comp continuous_fst))).stronglyMeasurable).mul
      (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)
  exact hK.integral_prod_right

/-- Decidable integer predicate expressing `dyadicIco I.1 I.2 ⊆ dyadicIco J.1 J.2`. -/
def dyadicSub (I J : ℤ × ℤ) : Prop :=
  I.1 ≤ J.1 ∧ J.2 * 2 ^ (J.1 - I.1).toNat ≤ I.2 ∧ I.2 < (J.2 + 1) * 2 ^ (J.1 - I.1).toNat

instance instDecidableDyadicSub (I J : ℤ × ℤ) : Decidable (dyadicSub I J) := by
  unfold dyadicSub
  infer_instance

/-- Decidable integer predicate expressing
`I.1 ≤ J.1 ∧ Disjoint (dyadicIco I.1 I.2) (dyadicIco J.1 J.2)`. -/
def dyadicDisjLe (I J : ℤ × ℤ) : Prop :=
  I.1 ≤ J.1 ∧ (I.2 + 1 ≤ J.2 * 2 ^ (J.1 - I.1).toNat ∨
    (J.2 + 1) * 2 ^ (J.1 - I.1).toNat ≤ I.2)

instance instDecidableDyadicDisjLe (I J : ℤ × ℤ) : Decidable (dyadicDisjLe I J) := by
  unfold dyadicDisjLe
  infer_instance

theorem zpow_eq_pow_mul_zpow {k l : ℤ} (hkl : k ≤ l) :
    (2 : ℝ) ^ l = (2 : ℝ) ^ (l - k).toNat * (2 : ℝ) ^ k := by
  have h1 : l = ((l - k).toNat : ℤ) + k := by omega
  conv_lhs => rw [h1]
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]

theorem dyadicSub_iff {I J : ℤ × ℤ} :
    dyadicSub I J ↔ dyadicIco I.1 I.2 ⊆ dyadicIco J.1 J.2 := by
  constructor
  · rintro ⟨hle, hlo, hhi⟩ x hx
    rw [dyadicIco_def, Set.mem_Ico] at hx ⊢
    have hpow := zpow_eq_pow_mul_zpow hle
    have h2I : (0 : ℝ) < (2 : ℝ) ^ I.1 := zpow_pos two_pos I.1
    have hlo' : (J.2 : ℝ) * (2 : ℝ) ^ (J.1 - I.1).toNat ≤ (I.2 : ℝ) := by exact_mod_cast hlo
    have hhi' : (I.2 : ℝ) + 1 ≤ ((J.2 : ℝ) + 1) * (2 : ℝ) ^ (J.1 - I.1).toNat := by
      have : I.2 + 1 ≤ (J.2 + 1) * 2 ^ (J.1 - I.1).toNat := by omega
      exact_mod_cast this
    rw [hpow]
    constructor
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  · intro hsub
    have hvol : volume (dyadicIco I.1 I.2) ≤ volume (dyadicIco J.1 J.2) := measure_mono hsub
    rw [volume_dyadicIco, volume_dyadicIco,
      ENNReal.ofReal_le_ofReal_iff (zpow_pos two_pos J.1).le] at hvol
    have hle : I.1 ≤ J.1 := by
      by_contra hlt
      push Not at hlt
      have : (2 : ℝ) ^ J.1 < (2 : ℝ) ^ I.1 :=
        zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
      linarith
    have hmem : (I.2 : ℝ) * (2 : ℝ) ^ I.1 ∈ dyadicIco J.1 J.2 := by
      apply hsub
      rw [dyadicIco_def, Set.mem_Ico]
      have h2I : (0 : ℝ) < (2 : ℝ) ^ I.1 := zpow_pos two_pos I.1
      exact ⟨le_rfl, by linarith⟩
    rw [dyadicIco_def, Set.mem_Ico, zpow_eq_pow_mul_zpow hle] at hmem
    have h2I : (0 : ℝ) < (2 : ℝ) ^ I.1 := zpow_pos two_pos I.1
    have hlo' : (J.2 : ℝ) * (2 : ℝ) ^ (J.1 - I.1).toNat ≤ (I.2 : ℝ) := by nlinarith [hmem.1]
    have hhi' : (I.2 : ℝ) < ((J.2 : ℝ) + 1) * (2 : ℝ) ^ (J.1 - I.1).toNat := by nlinarith [hmem.2]
    refine ⟨hle, ?_, ?_⟩
    · exact_mod_cast hlo'
    · exact_mod_cast hhi'

theorem dyadicDisjLe_iff {I J : ℤ × ℤ} :
    dyadicDisjLe I J ↔ I.1 ≤ J.1 ∧ Disjoint (dyadicIco I.1 I.2) (dyadicIco J.1 J.2) := by
  constructor
  · rintro ⟨hle, hor⟩
    refine ⟨hle, ?_⟩
    rcases dyadicIco_subset_or_disjoint hle I.2 J.2 with hsub | hdisj
    · exfalso
      have hds := dyadicSub_iff.mpr hsub
      rcases hds with ⟨_, hlo, hhi⟩
      omega
    · exact hdisj
  · rintro ⟨hle, hdisj⟩
    refine ⟨hle, ?_⟩
    have hnot : ¬ dyadicSub I J := by
      intro hsub
      have hsub' := dyadicSub_iff.mp hsub
      have hmem : (I.2 : ℝ) * (2 : ℝ) ^ I.1 ∈ dyadicIco I.1 I.2 := by
        rw [dyadicIco_def, Set.mem_Ico]
        exact ⟨le_rfl, by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) I.1]⟩
      exact Set.disjoint_left.mp hdisj hmem (hsub' hmem)
    unfold dyadicSub at hnot
    omega

/-! ### 2. Far-field smoothness and interval integral estimates for `T(h_I)` -/

/-- Pointwise far-field smoothness decay of `Complex.lipschitzCauchyOp` applied to a dyadic Haar
function $h_{k, m}$: whenever $(1 + L_0) 2^k \le |x - c_{k, m}|$,
$\|T(h_{k, m})(x)\| \le 3 (1 + L_0) 2^k \sqrt{2^k} / (x - c_{k, m})^2$. -/
theorem norm_lipschitzCauchyOp_haarFun_le_of_far {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) (k m : ℤ) {x : ℝ}
    (hfar : (1 + (L₀ : ℝ)) * (2 : ℝ) ^ k ≤ |x - ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k|) :
    ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ ≤
      3 * (1 + (L₀ : ℝ)) * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) /
        (x - ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k) ^ 2 := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set c : ℝ := ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k
  have hL₁ : 1 ≤ L₁ := by simp [L₁]
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hxc_pos : 0 < |x - c| := lt_of_lt_of_le (by positivity) hfar
  have hγ : Continuous (lipschitzGraphPt φ) :=
    Complex.continuous_ofReal.add
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
  have hint_h : Integrable (fun y : ℝ ↦ (haarFun k m y : ℂ)) :=
    (integrable_haarFun k m).ofReal
  have hint_K : Integrable (fun y : ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) *
        (haarFun k m y : ℂ)) := by
    refine Integrable.mono' (hint_h.norm.const_mul ε⁻¹)
      (((continuous_smoothCauchyKernel hε).comp (hγ.sub continuous_const)).measurable.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_haarFun k m))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_smoothCauchyKernel_le_inv_eps hε _) (norm_nonneg _)
  have hint_c : Integrable (fun y : ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ c - lipschitzGraphPt φ x) *
        (haarFun k m y : ℂ)) := hint_h.const_mul _
  have hzero_c : ∫ y : ℝ, smoothCauchyKernel ε (lipschitzGraphPt φ c - lipschitzGraphPt φ x) *
      (haarFun k m y : ℂ) = 0 := by
    rw [integral_const_mul, integral_complex_ofReal, integral_haarFun,
      Complex.ofReal_zero, mul_zero]
  have hrew : lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x =
      ∫ y : ℝ, (smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
        smoothCauchyKernel ε (lipschitzGraphPt φ c - lipschitzGraphPt φ x)) *
          (haarFun k m y : ℂ) := by
    rw [lipschitzCauchyOp_def]
    have hsub := integral_sub hint_K hint_c
    rw [hzero_c, sub_zero] at hsub
    rw [← hsub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  rw [hrew]
  have hpt : ∀ y : ℝ,
      ‖(smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
        smoothCauchyKernel ε (lipschitzGraphPt φ c - lipschitzGraphPt φ x)) *
          (haarFun k m y : ℂ)‖ ≤
        Set.indicator (dyadicIco k m)
          (fun _ ↦ 3 * L₁ * (2 : ℝ) ^ k / (x - c) ^ 2 * (Real.sqrt ((2 : ℝ) ^ k))⁻¹) y := by
    intro y
    by_cases hy : y ∈ dyadicIco k m
    · rw [Set.indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [dyadicIco_def, Set.mem_Ico] at hy
      have hyc : |y - c| ≤ (2 : ℝ) ^ k / 2 := by
        rw [abs_le]; dsimp [c]
        constructor <;> linarith [hy.1, hy.2]
      set z : ℂ := lipschitzGraphPt φ c - lipschitzGraphPt φ x
      set w : ℂ := lipschitzGraphPt φ y - lipschitzGraphPt φ x
      have hzw_eq : z - w = lipschitzGraphPt φ c - lipschitzGraphPt φ y := by ring
      have hzw_le : ‖z - w‖ ≤ L₁ * ((2 : ℝ) ^ k / 2) := by
        rw [hzw_eq]
        calc ‖lipschitzGraphPt φ c - lipschitzGraphPt φ y‖
            ≤ L₁ * |c - y| := norm_lipschitzGraphPt_sub_le hφ c y
          _ = L₁ * |y - c| := by rw [abs_sub_comm]
          _ ≤ L₁ * ((2 : ℝ) ^ k / 2) := mul_le_mul_of_nonneg_left hyc (by positivity)
      have hz_ge : |x - c| ≤ ‖z‖ := by
        rw [abs_sub_comm]
        exact abs_sub_le_norm_lipschitzGraphPt_sub φ c x
      have h2zw : 2 * ‖z - w‖ ≤ ‖z‖ := by linarith
      have hKdiff : ‖smoothCauchyKernel ε w - smoothCauchyKernel ε z‖ ≤
          3 * L₁ * (2 : ℝ) ^ k / (x - c) ^ 2 := by
        rw [norm_sub_rev]
        calc ‖smoothCauchyKernel ε z - smoothCauchyKernel ε w‖
            ≤ 6 * ‖z - w‖ / ‖z‖ ^ 2 := norm_smoothCauchyKernel_sub_le hε h2zw
          _ ≤ 6 * (L₁ * ((2 : ℝ) ^ k / 2)) / |x - c| ^ 2 := by
              refine div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hxc_pos) ?_
              exact pow_le_pow_left₀ (abs_nonneg _) hz_ge 2
          _ = 3 * L₁ * (2 : ℝ) ^ k / (x - c) ^ 2 := by rw [sq_abs]; ring
      exact mul_le_mul hKdiff (abs_haarFun_le k m y) (abs_nonneg _) (by positivity)
    · rw [haarFun_eq_zero_of_not_mem hy, Complex.ofReal_zero, mul_zero, norm_zero,
        Set.indicator_of_notMem hy]
  have hint_diff : Integrable (fun y : ℝ ↦
      (smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
        smoothCauchyKernel ε (lipschitzGraphPt φ c - lipschitzGraphPt φ x)) *
          (haarFun k m y : ℂ)) := by
    convert hint_K.sub hint_c using 1
    ext y; simp only [Pi.sub_apply]; ring
  have hint_dom : Integrable (Set.indicator (dyadicIco k m)
      (fun _ : ℝ ↦ 3 * L₁ * (2 : ℝ) ^ k / (x - c) ^ 2 * (Real.sqrt ((2 : ℝ) ^ k))⁻¹)) :=
    (integrableOn_const (hs := volume_dyadicIco_ne_top k m)).integrable_indicator
      (measurableSet_dyadicIco k m)
  calc ‖∫ y : ℝ, (smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
          smoothCauchyKernel ε (lipschitzGraphPt φ c - lipschitzGraphPt φ x)) *
            (haarFun k m y : ℂ)‖
      ≤ ∫ y : ℝ, ‖(smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
          smoothCauchyKernel ε (lipschitzGraphPt φ c - lipschitzGraphPt φ x)) *
            (haarFun k m y : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, Set.indicator (dyadicIco k m)
          (fun _ ↦ 3 * L₁ * (2 : ℝ) ^ k / (x - c) ^ 2 * (Real.sqrt ((2 : ℝ) ^ k))⁻¹) y :=
        integral_mono hint_diff.norm hint_dom hpt
    _ = 3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) / (x - c) ^ 2 := by
        rw [integral_indicator (measurableSet_dyadicIco k m), setIntegral_const, smul_eq_mul,
          Measure.real_def, volume_dyadicIco, ENNReal.toReal_ofReal h2k.le]
        have hsq : Real.sqrt ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ k := Real.sq_sqrt h2k.le
        have hsr_ne : Real.sqrt ((2 : ℝ) ^ k) ≠ 0 := (Real.sqrt_pos.mpr h2k).ne'
        field_simp [hsr_ne, (sq_pos_of_pos hxc_pos).ne']
        rw [hsq]

private lemma lintegral_inv_sq_sub_Icc_eq {c₀ c d : ℝ} (hc₀ : c₀ < c) (hcd : c ≤ d) :
    ∫⁻ x in Set.Icc c d, ENNReal.ofReal ((x - c₀) ^ 2)⁻¹ =
      ENNReal.ofReal ((d - c) / ((c - c₀) * (d - c₀))) := by
  have hIoc : volume.restrict (Set.Icc c d) = volume.restrict (Set.Ioc c d) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [hIoc]
  have hcont : ContinuousOn (fun t : ℝ ↦ ((t - c₀) ^ 2)⁻¹) (Set.Icc c d) := by
    refine ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow 2) fun t ht ↦ ?_
    exact pow_ne_zero 2 (sub_pos.mpr (lt_of_lt_of_le hc₀ ht.1)).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ ((t - c₀) ^ 2)⁻¹) (Set.Ioc c d) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ by positivity),
    ← intervalIntegral.integral_of_le hcd]
  have hderiv : ∀ t ∈ Set.uIcc c d,
      HasDerivAt (fun s : ℝ ↦ -((s - c₀)⁻¹)) (((t - c₀) ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hcd] at ht
    have hne : t - c₀ ≠ 0 := (sub_pos.mpr (lt_of_lt_of_le hc₀ ht.1)).ne'
    have h1 := ((hasDerivAt_id t).sub_const c₀).inv hne |>.neg
    convert h1 using 1
    · ext s; simp
    · simp [div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hcd)]
  congr 1
  have hc1 : c - c₀ ≠ 0 := (sub_pos.mpr hc₀).ne'
  have hd1 : d - c₀ ≠ 0 := (sub_pos.mpr (lt_of_lt_of_le hc₀ hcd)).ne'
  field_simp [hc1, hd1]
  ring

private lemma lintegral_inv_sq_sub_Icc_eq_left {c₀ c d : ℝ} (hcd : c ≤ d) (hd₀ : d < c₀) :
    ∫⁻ x in Set.Icc c d, ENNReal.ofReal ((x - c₀) ^ 2)⁻¹ =
      ENNReal.ofReal ((d - c) / ((c₀ - d) * (c₀ - c))) := by
  have hIoc : volume.restrict (Set.Icc c d) = volume.restrict (Set.Ioc c d) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [hIoc]
  have hcont : ContinuousOn (fun t : ℝ ↦ ((t - c₀) ^ 2)⁻¹) (Set.Icc c d) := by
    refine ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow 2) fun t ht ↦ ?_
    exact pow_ne_zero 2 (sub_neg.mpr (lt_of_le_of_lt ht.2 hd₀)).ne
  have hint : IntegrableOn (fun t : ℝ ↦ ((t - c₀) ^ 2)⁻¹) (Set.Ioc c d) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ by positivity),
    ← intervalIntegral.integral_of_le hcd]
  have hderiv : ∀ t ∈ Set.uIcc c d,
      HasDerivAt (fun s : ℝ ↦ -((s - c₀)⁻¹)) (((t - c₀) ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hcd] at ht
    have hne : t - c₀ ≠ 0 := (sub_neg.mpr (lt_of_le_of_lt ht.2 hd₀)).ne
    have h1 := ((hasDerivAt_id t).sub_const c₀).inv hne |>.neg
    convert h1 using 1
    · ext s; simp
    · simp [div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hcd)]
  congr 1
  have hc1 : c - c₀ ≠ 0 := (sub_neg.mpr (lt_of_le_of_lt hcd hd₀)).ne
  have hd1 : d - c₀ ≠ 0 := (sub_neg.mpr hd₀).ne
  have hc2 : c₀ - c ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt hcd hd₀)).ne'
  have hd2 : c₀ - d ≠ 0 := (sub_pos.mpr hd₀).ne'
  field_simp [hc1, hd1, hc2, hd2]
  ring

/-- Far-field $L^1$ bound for `lipschitzCauchyOp` of a Haar function over a right interval
$[c, d]$ separated from $c_{k, m}$ by at least $(1 + L_0) 2^k$. -/
theorem lintegral_lipschitzCauchyOp_haarFun_Icc_far_right {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) (k m : ℤ) {c d : ℝ}
    (hfar : ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k + (1 + (L₀ : ℝ)) * (2 : ℝ) ^ k ≤ c) (hcd : c ≤ d) :
    ∫⁻ x in Set.Icc c d, ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ ≤
      ENNReal.ofReal (3 * (1 + (L₀ : ℝ)) * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) * (d - c) /
        ((c - ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k) * (d - ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k))) := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set c₀ : ℝ := ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hc₀ : c₀ < c := by linarith [show (0 : ℝ) < L₁ * (2 : ℝ) ^ k by positivity]
  calc ∫⁻ x in Set.Icc c d, ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ
      ≤ ∫⁻ x in Set.Icc c d,
          ENNReal.ofReal (3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k)) *
            ENNReal.ofReal ((x - c₀) ^ 2)⁻¹ := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfx : L₁ * (2 : ℝ) ^ k ≤ |x - c₀| := by
          rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
        have hbound := norm_lipschitzCauchyOp_haarFun_le_of_far hφ hε k m hfx
        dsimp only [L₁, c₀] at hbound ⊢
        simpa [div_eq_mul_inv] using hbound
    _ = ENNReal.ofReal (3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k)) *
          ∫⁻ x in Set.Icc c d, ENNReal.ofReal ((x - c₀) ^ 2)⁻¹ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) * (d - c) /
          ((c - c₀) * (d - c₀))) := by
        rw [lintegral_inv_sq_sub_Icc_eq hc₀ hcd, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Far-field $L^1$ bound for `lipschitzCauchyOp` of a Haar function over a left interval $[c, d]$
separated from $c_{k, m}$ by at least $(1 + L_0) 2^k$. -/
theorem lintegral_lipschitzCauchyOp_haarFun_Icc_far_left {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) (k m : ℤ) {c d : ℝ}
    (hcd : c ≤ d)
    (hfar : d ≤ ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k - (1 + (L₀ : ℝ)) * (2 : ℝ) ^ k) :
    ∫⁻ x in Set.Icc c d, ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ ≤
      ENNReal.ofReal (3 * (1 + (L₀ : ℝ)) * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) * (d - c) /
        ((((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k - d) * (((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k - c))) := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set c₀ : ℝ := ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hd₀ : d < c₀ := by linarith [show (0 : ℝ) < L₁ * (2 : ℝ) ^ k by positivity]
  calc ∫⁻ x in Set.Icc c d, ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ
      ≤ ∫⁻ x in Set.Icc c d,
          ENNReal.ofReal (3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k)) *
            ENNReal.ofReal ((x - c₀) ^ 2)⁻¹ := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfx : L₁ * (2 : ℝ) ^ k ≤ |x - c₀| := by
          rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
        have hbound := norm_lipschitzCauchyOp_haarFun_le_of_far hφ hε k m hfx
        dsimp only [L₁, c₀] at hbound ⊢
        simpa [div_eq_mul_inv] using hbound
    _ = ENNReal.ofReal (3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k)) *
          ∫⁻ x in Set.Icc c d, ENNReal.ofReal ((x - c₀) ^ 2)⁻¹ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) * (d - c) /
          ((c₀ - d) * (c₀ - c))) := by
        rw [lintegral_inv_sq_sub_Icc_eq_left hcd hd₀, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma enorm_lipschitzCauchyOp_haarFun_le_lintegral (φ : ℝ → ℝ) (ε : ℝ) (k m : ℤ) (x : ℝ) :
    ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
        ∫⁻ y in Set.Icc ((m : ℝ) * (2 : ℝ) ^ k) (((m : ℝ) + 1) * (2 : ℝ) ^ k),
          ENNReal.ofReal |y - x|⁻¹ := by
  calc ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ
      ≤ ∫⁻ y : ℝ, ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) *
          (haarFun k m y : ℂ)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y : ℝ, Set.indicator (Set.Icc ((m : ℝ) * (2 : ℝ) ^ k) (((m : ℝ) + 1) * (2 : ℝ) ^ k))
          (fun y ↦ ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ k))⁻¹ * ENNReal.ofReal |y - x|⁻¹) y := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ dyadicIco k m
        · have hy' : y ∈ Set.Icc ((m : ℝ) * (2 : ℝ) ^ k) (((m : ℝ) + 1) * (2 : ℝ) ^ k) :=
            Set.Ico_subset_Icc_self hy
          rw [Set.indicator_of_mem hy', ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          have hker : ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ ≤
              |y - x|⁻¹ := by
            by_cases hyx : y = x
            · subst hyx; simp
            · have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
              have hge := abs_sub_le_norm_lipschitzGraphPt_sub φ y x
              exact (norm_smoothCauchyKernel_le_inv ε _).trans
                ((inv_le_inv₀ (lt_of_lt_of_le hpos hge) hpos).mpr hge)
          exact mul_le_mul (abs_haarFun_le k m y) hker (norm_nonneg _) (by positivity)
        · rw [haarFun_eq_zero_of_not_mem hy, Complex.ofReal_zero, mul_zero, eNorm_zero]
          exact bot_le
    _ = ∫⁻ y in Set.Icc ((m : ℝ) * (2 : ℝ) ^ k) (((m : ℝ) + 1) * (2 : ℝ) ^ k),
          ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ k))⁻¹ * ENNReal.ofReal |y - x|⁻¹ :=
        lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
          ∫⁻ y in Set.Icc ((m : ℝ) * (2 : ℝ) ^ k) (((m : ℝ) + 1) * (2 : ℝ) ^ k),
            ENNReal.ofReal |y - x|⁻¹ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Universal $L^1$ bound for `lipschitzCauchyOp` of a Haar function over any disjoint interval
$[c, d]$ to the right of $I = \mathrm{dyadicIco}\ k\ m$. -/
theorem lintegral_lipschitzCauchyOp_haarFun_Icc_univ_right {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) (k m : ℤ) {c d : ℝ}
    (hbc : ((m : ℝ) + 1) * (2 : ℝ) ^ k ≤ c) (_hcd : c ≤ d) :
    ∫⁻ x in Set.Icc c d, ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ ≤
      ENNReal.ofReal ((2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) * Real.sqrt ((2 : ℝ) ^ k)) := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set a : ℝ := (m : ℝ) * (2 : ℝ) ^ k
  set b : ℝ := ((m : ℝ) + 1) * (2 : ℝ) ^ k
  set c₀ : ℝ := ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k
  set s : ℝ := c₀ + L₁ * (2 : ℝ) ^ k
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hL₁ : 1 ≤ L₁ := by simp [L₁]
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hba : b - a = (2 : ℝ) ^ k := by dsimp [a, b]; ring
  have hsub : Set.Icc c d ⊆ Set.Icc c (min d s) ∪ Set.Icc (max c s) d := by
    intro x hx
    rcases le_total x s with hxs | hsx
    · exact Or.inl ⟨hx.1, le_min hx.2 hxs⟩
    · exact Or.inr ⟨max_le hx.1 hsx, hx.2⟩
  have hnear : ∫⁻ x in Set.Icc c (min d s),
      ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ ≤
      ENNReal.ofReal (2 * Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k)) := by
    by_cases hcs : c ≤ min d s
    · calc ∫⁻ x in Set.Icc c (min d s),
              ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ
          ≤ ∫⁻ x in Set.Icc c (min d s),
              ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
                ∫⁻ y in Set.Icc a b, ENNReal.ofReal |y - x|⁻¹ :=
            setLIntegral_mono' measurableSet_Icc fun x _ ↦
              enorm_lipschitzCauchyOp_haarFun_le_lintegral φ ε k m x
        _ = ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
              ∫⁻ x in Set.Icc c (min d s), ∫⁻ y in Set.Icc a b, ENNReal.ofReal |y - x|⁻¹ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
              ENNReal.ofReal (2 * Real.sqrt (b - a) * Real.sqrt (min d s - c)) :=
            mul_le_mul_right (lintegral_inv_abs_sub_Icc_le hab hbc hcs) _
        _ ≤ ENNReal.ofReal (2 * Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k)) := by
            rw [← ENNReal.ofReal_mul (by positivity), hba]
            refine ENNReal.ofReal_le_ofReal ?_
            have hsr : (Real.sqrt ((2 : ℝ) ^ k))⁻¹ * (2 * Real.sqrt ((2 : ℝ) ^ k)) = 2 := by
              field_simp [(Real.sqrt_pos.mpr h2k).ne']
            have hlen : min d s - c ≤ L₁ * (2 : ℝ) ^ k := by
              have : min d s ≤ s := min_le_right d s
              dsimp [s, c₀, b] at this hbc ⊢
              linarith
            have hsq : Real.sqrt (min d s - c) ≤ Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k) := by
              rw [← Real.sqrt_mul (by positivity)]
              exact Real.sqrt_le_sqrt hlen
            calc (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
                    (2 * Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (min d s - c))
                = 2 * Real.sqrt (min d s - c) := by rw [← mul_assoc, hsr]
              _ ≤ 2 * (Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k)) := by linarith
              _ = 2 * Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k) := by ring
    · have hemp : Set.Icc c (min d s) = ∅ := Set.Icc_eq_empty hcs
      rw [hemp, setLIntegral_empty]; exact bot_le
  have hfar : ∫⁻ x in Set.Icc (max c s) d,
      ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ ≤
      ENNReal.ofReal (3 * Real.sqrt ((2 : ℝ) ^ k)) := by
    by_cases hsd : max c s ≤ d
    · refine (lintegral_lipschitzCauchyOp_haarFun_Icc_far_right hφ hε k m
        (le_max_right c s) hsd).trans (ENNReal.ofReal_le_ofReal ?_)
      have hm1 : L₁ * (2 : ℝ) ^ k ≤ max c s - c₀ := by
        have := le_max_right c s; dsimp [s] at this; linarith
      have hm2 : 0 < max c s - c₀ := lt_of_lt_of_le (by positivity) hm1
      have hm3 : 0 < d - c₀ := lt_of_lt_of_le hm2 (by linarith)
      have hfrac : (d - max c s) / ((max c s - c₀) * (d - c₀)) ≤ (L₁ * (2 : ℝ) ^ k)⁻¹ := by
        calc (d - max c s) / ((max c s - c₀) * (d - c₀))
            ≤ (d - c₀) / ((max c s - c₀) * (d - c₀)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = (max c s - c₀)⁻¹ := by field_simp [hm2.ne', hm3.ne']
          _ ≤ (L₁ * (2 : ℝ) ^ k)⁻¹ := (inv_le_inv₀ hm2 (by positivity)).mpr hm1
      have hmul := mul_le_mul_of_nonneg_left hfrac
        (show (0 : ℝ) ≤ 3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) by positivity)
      calc 3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) * (d - max c s) /
              ((max c s - c₀) * (d - c₀))
          = 3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) *
              ((d - max c s) / ((max c s - c₀) * (d - c₀))) := by ring
        _ ≤ 3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) * (L₁ * (2 : ℝ) ^ k)⁻¹ := hmul
        _ = 3 * Real.sqrt ((2 : ℝ) ^ k) := by
            field_simp [(by positivity : (0 : ℝ) < L₁).ne', h2k.ne']
    · have hemp : Set.Icc (max c s) d = ∅ := Set.Icc_eq_empty hsd
      rw [hemp, setLIntegral_empty]; exact bot_le
  calc ∫⁻ x in Set.Icc c d, ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ
      ≤ ∫⁻ x in Set.Icc c (min d s) ∪ Set.Icc (max c s) d,
          ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in Set.Icc c (min d s),
            ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ) +
          ∫⁻ x in Set.Icc (max c s) d,
            ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (2 * Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k)) +
          ENNReal.ofReal (3 * Real.sqrt ((2 : ℝ) ^ k)) := add_le_add hnear hfar
    _ = ENNReal.ofReal ((2 * Real.sqrt L₁ + 3) * Real.sqrt ((2 : ℝ) ^ k)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Universal $L^1$ bound for `lipschitzCauchyOp` of a Haar function over any disjoint interval
$[c, d]$ to the left of $I = \mathrm{dyadicIco}\ k\ m$. -/
theorem lintegral_lipschitzCauchyOp_haarFun_Icc_univ_left {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) (k m : ℤ) {c d : ℝ}
    (_hcd : c ≤ d) (hda : d ≤ (m : ℝ) * (2 : ℝ) ^ k) :
    ∫⁻ x in Set.Icc c d, ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ ≤
      ENNReal.ofReal ((2 * Real.sqrt (1 + (L₀ : ℝ)) + 3) * Real.sqrt ((2 : ℝ) ^ k)) := by
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  set a : ℝ := (m : ℝ) * (2 : ℝ) ^ k
  set b : ℝ := ((m : ℝ) + 1) * (2 : ℝ) ^ k
  set c₀ : ℝ := ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ k
  set s : ℝ := c₀ - L₁ * (2 : ℝ) ^ k
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hL₁ : 1 ≤ L₁ := by simp [L₁]
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hba : b - a = (2 : ℝ) ^ k := by dsimp [a, b]; ring
  have hsub : Set.Icc c d ⊆ Set.Icc c (min d s) ∪ Set.Icc (max c s) d := by
    intro x hx
    rcases le_total x s with hxs | hsx
    · exact Or.inl ⟨hx.1, le_min hx.2 hxs⟩
    · exact Or.inr ⟨max_le hx.1 hsx, hx.2⟩
  have hfar : ∫⁻ x in Set.Icc c (min d s),
      ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ ≤
      ENNReal.ofReal (3 * Real.sqrt ((2 : ℝ) ^ k)) := by
    by_cases hcs : c ≤ min d s
    · refine (lintegral_lipschitzCauchyOp_haarFun_Icc_far_left hφ hε k m
        hcs (min_le_right d s)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hm1 : L₁ * (2 : ℝ) ^ k ≤ c₀ - min d s := by
        have := min_le_right d s; dsimp [s] at this; linarith
      have hm2 : 0 < c₀ - min d s := lt_of_lt_of_le (by positivity) hm1
      have hm3 : 0 < c₀ - c := lt_of_lt_of_le hm2 (by linarith)
      have hfrac : (min d s - c) / ((c₀ - min d s) * (c₀ - c)) ≤ (L₁ * (2 : ℝ) ^ k)⁻¹ := by
        calc (min d s - c) / ((c₀ - min d s) * (c₀ - c))
            ≤ (c₀ - c) / ((c₀ - min d s) * (c₀ - c)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = (c₀ - min d s)⁻¹ := by field_simp [hm2.ne', hm3.ne']
          _ ≤ (L₁ * (2 : ℝ) ^ k)⁻¹ := (inv_le_inv₀ hm2 (by positivity)).mpr hm1
      have hmul := mul_le_mul_of_nonneg_left hfrac
        (show (0 : ℝ) ≤ 3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) by positivity)
      calc 3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) * (min d s - c) /
              ((c₀ - min d s) * (c₀ - c))
          = 3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) *
              ((min d s - c) / ((c₀ - min d s) * (c₀ - c))) := by ring
        _ ≤ 3 * L₁ * (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k) * (L₁ * (2 : ℝ) ^ k)⁻¹ := hmul
        _ = 3 * Real.sqrt ((2 : ℝ) ^ k) := by
            field_simp [(by positivity : (0 : ℝ) < L₁).ne', h2k.ne']
    · have hemp : Set.Icc c (min d s) = ∅ := Set.Icc_eq_empty hcs
      rw [hemp, setLIntegral_empty]; exact bot_le
  have hnear : ∫⁻ x in Set.Icc (max c s) d,
      ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ ≤
      ENNReal.ofReal (2 * Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k)) := by
    by_cases hsd : max c s ≤ d
    · calc ∫⁻ x in Set.Icc (max c s) d,
              ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ
          ≤ ∫⁻ x in Set.Icc (max c s) d,
              ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
                ∫⁻ y in Set.Icc a b, ENNReal.ofReal |y - x|⁻¹ :=
            setLIntegral_mono' measurableSet_Icc fun x _ ↦
              enorm_lipschitzCauchyOp_haarFun_le_lintegral φ ε k m x
        _ = ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
              ∫⁻ x in Set.Icc (max c s) d, ∫⁻ y in Set.Icc a b, ENNReal.ofReal |y - x|⁻¹ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
              ENNReal.ofReal (2 * Real.sqrt (b - a) * Real.sqrt (d - max c s)) :=
            mul_le_mul_right (lintegral_inv_abs_sub_Icc_le_left hsd hda hab) _
        _ ≤ ENNReal.ofReal (2 * Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k)) := by
            rw [← ENNReal.ofReal_mul (by positivity), hba]
            refine ENNReal.ofReal_le_ofReal ?_
            have hsr : (Real.sqrt ((2 : ℝ) ^ k))⁻¹ * (2 * Real.sqrt ((2 : ℝ) ^ k)) = 2 := by
              field_simp [(Real.sqrt_pos.mpr h2k).ne']
            have hlen : d - max c s ≤ L₁ * (2 : ℝ) ^ k := by
              have : s ≤ max c s := le_max_right c s
              dsimp [s, c₀, a] at this hda ⊢
              linarith
            have hsq : Real.sqrt (d - max c s) ≤ Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k) := by
              rw [← Real.sqrt_mul (by positivity)]
              exact Real.sqrt_le_sqrt hlen
            calc (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
                    (2 * Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (d - max c s))
                = 2 * Real.sqrt (d - max c s) := by rw [← mul_assoc, hsr]
              _ ≤ 2 * (Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k)) := by linarith
              _ = 2 * Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k) := by ring
    · have hemp : Set.Icc (max c s) d = ∅ := Set.Icc_eq_empty hsd
      rw [hemp, setLIntegral_empty]; exact bot_le
  calc ∫⁻ x in Set.Icc c d, ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ
      ≤ ∫⁻ x in Set.Icc c (min d s) ∪ Set.Icc (max c s) d,
          ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in Set.Icc c (min d s),
            ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ) +
          ∫⁻ x in Set.Icc (max c s) d,
            ‖lipschitzCauchyOp φ ε (fun y ↦ (haarFun k m y : ℂ)) x‖ₑ :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (3 * Real.sqrt ((2 : ℝ) ^ k)) +
          ENNReal.ofReal (2 * Real.sqrt L₁ * Real.sqrt ((2 : ℝ) ^ k)) := add_le_add hfar hnear
    _ = ENNReal.ofReal ((2 * Real.sqrt L₁ + 3) * Real.sqrt ((2 : ℝ) ^ k)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-! ### 3. Elementary series and Finset helpers -/

theorem sum_inv_mul_succ_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Ico a b, (((j : ℝ) * ((j : ℝ) + 1))⁻¹) ≤ (a : ℝ)⁻¹ := by
  have htel : ∀ n : ℕ, ∑ j ∈ Finset.Ico a n, (((j : ℝ)⁻¹) - ((j : ℝ) + 1)⁻¹) =
      if a ≤ n then (a : ℝ)⁻¹ - (n : ℝ)⁻¹ else 0 := by
    intro n
    induction n with
    | zero =>
      have : ¬ a ≤ 0 := by omega
      simp [this]
    | succ n ih =>
      by_cases han : a ≤ n
      · rw [Finset.sum_Ico_succ_top han, ih]
        simp only [han, ↓reduceIte, show a ≤ n + 1 by omega, Nat.cast_add, Nat.cast_one]
        ring
      · have hne : ¬ a ≤ n + 1 ∨ a = n + 1 := by omega
        rcases hne with hnot | rfl
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
          simp [hnot]
        · rw [Finset.Ico_self, Finset.sum_empty]
          simp
  have heq : ∑ j ∈ Finset.Ico a b, (((j : ℝ) * ((j : ℝ) + 1))⁻¹) =
      ∑ j ∈ Finset.Ico a b, (((j : ℝ)⁻¹) - ((j : ℝ) + 1)⁻¹) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := le_trans ha (Finset.mem_Ico.mp hj).1
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    field_simp [hjpos.ne', (by linarith : (j : ℝ) + 1 ≠ 0)]
    ring
  rw [heq, htel b]
  split_ifs
  · linarith [inv_nonneg.mpr (Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℝ))]
  · positivity

theorem sum_succ_mul_three_quarters_le (D : ℕ) :
    ∑ d ∈ Finset.range D, ((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d ≤ 16 := by
  have hid : ∀ n : ℕ, (∑ d ∈ Finset.range n, ((d : ℝ) + 1) * (3 / 4 : ℝ) ^ d) +
      (4 * (n : ℝ) + 16) * (3 / 4 : ℝ) ^ n = 16 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, pow_succ]
      linarith
  have hnn : (0 : ℝ) ≤ (4 * (D : ℝ) + 16) * (3 / 4 : ℝ) ^ D := by positivity
  linarith [hid D]

theorem inv_sqrt_two_pow_le (d : ℕ) :
    (Real.sqrt ((2 : ℝ) ^ d))⁻¹ ≤ (3 / 4 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h2 : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
      have hsq : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      rw [inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr two_pos)]
      linarith
    rw [pow_succ, Real.sqrt_mul (by positivity), mul_inv, pow_succ]
    exact mul_le_mul ih h2 (by positivity) (by positivity)

theorem sum_union_le_add {α : Type*} [DecidableEq α] {A B : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

/-! ### 4. Haar matrix entries, skew-symmetry, and nested splitting -/

/-- Matrix entry $\langle T(h_I), h_J \rangle = \int_{\mathbb{R}} T(h_I)(x) h_J(x) \, dx$ for
`Complex.lipschitzCauchyOp` in the dyadic Haar basis. -/
noncomputable def haarMatrix (φ : ℝ → ℝ) (ε : ℝ) (I J : ℤ × ℤ) : ℂ :=
  ∫ x : ℝ, lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x *
    (haarFun J.1 J.2 x : ℂ)

theorem haarMatrix_def (φ : ℝ → ℝ) (ε : ℝ) (I J : ℤ × ℤ) :
    haarMatrix φ ε I J =
      ∫ x : ℝ, lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x *
        (haarFun J.1 J.2 x : ℂ) := rfl

theorem haarFun_supp_bound (q : ℤ × ℤ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, R < |x| → (haarFun q.1 q.2 x : ℂ) = 0 := by
  refine ⟨(|(q.2 : ℝ)| + 1) * (2 : ℝ) ^ q.1, by positivity, fun x hx ↦ ?_⟩
  have hnot : x ∉ dyadicIco q.1 q.2 := by
    rw [dyadicIco_def, Set.mem_Ico]
    rintro ⟨h1, h2⟩
    have h2q : (0 : ℝ) < (2 : ℝ) ^ q.1 := zpow_pos two_pos q.1
    have hle : |x| ≤ (|(q.2 : ℝ)| + 1) * (2 : ℝ) ^ q.1 := by
      rw [abs_le]
      constructor
      · nlinarith [neg_abs_le (q.2 : ℝ)]
      · nlinarith [le_abs_self (q.2 : ℝ)]
    linarith
  rw [haarFun_eq_zero_of_not_mem hnot, Complex.ofReal_zero]

/-- Skew-symmetry of `Complex.haarMatrix`: $M(J, I) = -M(I, J)$. -/
theorem haarMatrix_skew {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε)
    (I J : ℤ × ℤ) : haarMatrix φ ε J I = -haarMatrix φ ε I J := by
  obtain ⟨R₁, hR₁, hsupp₁⟩ := haarFun_supp_bound I
  obtain ⟨R₂, hR₂, hsupp₂⟩ := haarFun_supp_bound J
  set R : ℝ := max R₁ R₂
  set M : ℝ := max (Real.sqrt ((2 : ℝ) ^ I.1))⁻¹ (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹
  have hI_meas : Measurable (fun x : ℝ ↦ (haarFun I.1 I.2 x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_haarFun I.1 I.2)
  have hJ_meas : Measurable (fun x : ℝ ↦ (haarFun J.1 J.2 x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_haarFun J.1 J.2)
  have hskew := integral_lipschitzCauchyOp_mul_skew hφ hε hJ_meas hI_meas
    (show 0 ≤ M by positivity) (le_trans hR₁ (le_max_left R₁ R₂))
    (fun y ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_haarFun_le J.1 J.2 y).trans (le_max_right _ _))
    (fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_haarFun_le I.1 I.2 x).trans (le_max_left _ _))
    (fun y hy ↦ hsupp₂ y (lt_of_le_of_lt (le_max_right R₁ R₂) hy))
    (fun x hx ↦ hsupp₁ x (lt_of_le_of_lt (le_max_left R₁ R₂) hx))
  rw [haarMatrix_def, hskew, haarMatrix_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- Vanishing of the diagonal Haar matrix entries $M(I, I) = 0$. -/
theorem haarMatrix_diag_eq_zero {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε : ℝ} (hε : 0 < ε) (I : ℤ × ℤ) : haarMatrix φ ε I I = 0 := by
  have h := haarMatrix_skew hφ hε I I
  have h2 : (2 : ℂ) * haarMatrix φ ε I I = 0 := by
    calc (2 : ℂ) * haarMatrix φ ε I I
        = haarMatrix φ ε I I + haarMatrix φ ε I I := by ring
      _ = haarMatrix φ ε I I + (-haarMatrix φ ε I I) := by conv_rhs => rw [← h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Sign $+1$ or $-1$ of the Haar function $h_J$ on a strictly smaller subinterval
$I \subsetneq J$. -/
def haarSign (I J : ℤ × ℤ) : ℝ :=
  if dyadicSub I (J.1 - 1, 2 * J.2) then 1 else -1

theorem haarSign_def (I J : ℤ × ℤ) :
    haarSign I J = if dyadicSub I (J.1 - 1, 2 * J.2) then 1 else -1 := rfl

@[simp]
theorem abs_haarSign (I J : ℤ × ℤ) : |haarSign I J| = 1 := by
  unfold haarSign; split_ifs <;> norm_num

/-- The dyadic child of $J$ containing $I$ when $I \subsetneq J$. -/
noncomputable def haarChild (I J : ℤ × ℤ) : Set ℝ :=
  if dyadicSub I (J.1 - 1, 2 * J.2) then dyadicIco (J.1 - 1) (2 * J.2)
  else dyadicIco (J.1 - 1) (2 * J.2 + 1)

theorem haarChild_def (I J : ℤ × ℤ) :
    haarChild I J = if dyadicSub I (J.1 - 1, 2 * J.2) then dyadicIco (J.1 - 1) (2 * J.2)
      else dyadicIco (J.1 - 1) (2 * J.2 + 1) := rfl

/-- The dyadic child of $J$ disjoint from $I$ when $I \subsetneq J$. -/
noncomputable def haarSibling (I J : ℤ × ℤ) : Set ℝ :=
  if dyadicSub I (J.1 - 1, 2 * J.2) then dyadicIco (J.1 - 1) (2 * J.2 + 1)
  else dyadicIco (J.1 - 1) (2 * J.2)

theorem haarSibling_def (I J : ℤ × ℤ) :
    haarSibling I J = if dyadicSub I (J.1 - 1, 2 * J.2) then dyadicIco (J.1 - 1) (2 * J.2 + 1)
      else dyadicIco (J.1 - 1) (2 * J.2) := rfl

/-- Off-paraproduct remainder for nested Haar pairs $I \subsetneq J$ inside the window $[-R, R]$. -/
noncomputable def haarMatrixNestedRem (φ : ℝ → ℝ) (ε R : ℝ) (I J : ℤ × ℤ) : ℂ :=
  ((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) *
    (-(∫ x in Set.Icc (-R) R \ haarChild I J,
        lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x) -
      ∫ x in haarSibling I J,
        lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x)

theorem haarMatrixNestedRem_def (φ : ℝ → ℝ) (ε R : ℝ) (I J : ℤ × ℤ) :
    haarMatrixNestedRem φ ε R I J =
      ((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) *
        (-(∫ x in Set.Icc (-R) R \ haarChild I J,
            lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x) -
          ∫ x in haarSibling I J,
            lipschitzCauchyOp φ ε (fun y ↦ (haarFun I.1 I.2 y : ℂ)) x) := rfl

/-- Splitting a nested Haar matrix entry $M(I, J)$ ($I \subsetneq J \subseteq [-R, R]$) into the
paraproduct term involving $T(\mathbf{1}_{[-R, R]})$ and the exterior/sibling remainder
`haarMatrixNestedRem`. -/
theorem haarMatrix_eq_paraproduct_add_rem {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {I J : ℤ × ℤ}
    (hJW : dyadicIco J.1 J.2 ⊆ Set.Icc (-R) R) :
    haarMatrix φ ε I J =
      -(((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, lipschitzCauchyOp φ ε (Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℂ))) y *
            (haarFun I.1 I.2 y : ℂ)) +
        haarMatrixNestedRem φ ε R I J := by
  set W : Set ℝ := Set.Icc (-R) R
  set hI : ℝ → ℂ := fun y ↦ (haarFun I.1 I.2 y : ℂ)
  set ThI : ℝ → ℂ := lipschitzCauchyOp φ ε hI
  have hI_meas : Measurable hI :=
    Complex.continuous_ofReal.measurable.comp (measurable_haarFun I.1 I.2)
  have hThI_mem : MemLp ThI 2 volume := by
    obtain ⟨RI, hRI, hsuppI⟩ := haarFun_supp_bound I
    exact memLp_two_lipschitzCauchyOp_of_compact_bdd hφ hε hI_meas
      (show 0 ≤ (Real.sqrt ((2 : ℝ) ^ I.1))⁻¹ by positivity)
      (show 0 < max RI 1 by positivity)
      (fun y ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_haarFun_le I.1 I.2 y)
      (fun y hy ↦ hsuppI y (lt_of_le_of_lt (le_max_left RI 1) hy))
  have hint_on : ∀ E : Set ℝ, MeasurableSet E → E ⊆ W → IntegrableOn ThI E volume := by
    intro E hE hEW
    have hfin : volume E < ⊤ := lt_of_le_of_lt (measure_mono hEW) measure_Icc_lt_top
    have h1 : MemLp (Set.indicator E (fun _ : ℝ ↦ (1 : ℂ))) 2 volume := by
      have hmeas : Measurable (Set.indicator E (fun _ : ℝ ↦ (1 : ℂ))) :=
        measurable_const.indicator hE
      rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
      have heq : (fun x : ℝ ↦ ‖Set.indicator E (fun _ : ℝ ↦ (1 : ℂ)) x‖ ^ 2) =
          Set.indicator E (fun _ : ℝ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ E <;> simp [hx]
      rw [heq]
      exact (integrableOn_const (hs := hfin.ne)).integrable_indicator hE
    have hprod := hThI_mem.integrable_mul h1
    refine (integrable_indicator_iff hE).mp ?_
    convert hprod using 1
    ext x; by_cases hx : x ∈ E <;> simp [hx]
  have hch_meas : MeasurableSet (haarChild I J) := by
    unfold haarChild; split_ifs <;> exact measurableSet_dyadicIco _ _
  have hsib_meas : MeasurableSet (haarSibling I J) := by
    unfold haarSibling; split_ifs <;> exact measurableSet_dyadicIco _ _
  have hch_sub_J : haarChild I J ⊆ dyadicIco J.1 J.2 := by
    unfold haarChild; rw [dyadicIco_split J.1 J.2]
    split_ifs
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  have hsib_sub_J : haarSibling I J ⊆ dyadicIco J.1 J.2 := by
    unfold haarSibling; rw [dyadicIco_split J.1 J.2]
    split_ifs
    · exact Set.subset_union_right
    · exact Set.subset_union_left
  have hdisj_cs : Disjoint (haarChild I J) (haarSibling I J) := by
    unfold haarChild haarSibling
    split_ifs
    · exact disjoint_dyadicIco_children J.1 J.2
    · exact (disjoint_dyadicIco_children J.1 J.2).symm
  have hpt : ∀ x : ℝ, (haarFun J.1 J.2 x : ℂ) =
      ((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) *
        (Set.indicator W (fun _ ↦ (1 : ℂ)) x -
          Set.indicator (W \ haarChild I J) (fun _ ↦ (1 : ℂ)) x -
          Set.indicator (haarSibling I J) (fun _ ↦ (1 : ℂ)) x) := by
    intro x
    by_cases hxc : x ∈ haarChild I J
    · have hxW : x ∈ W := hJW (hch_sub_J hxc)
      have hxs : x ∉ haarSibling I J := Set.disjoint_left.mp hdisj_cs hxc
      have hxnotd : x ∉ W \ haarChild I J := fun h ↦ h.2 hxc
      rw [Set.indicator_of_mem hxW, Set.indicator_of_notMem hxnotd, Set.indicator_of_notMem hxs]
      unfold haarChild at hxc
      unfold haarSign
      split_ifs at hxc ⊢
      · rw [haarFun_on_left hxc]; push_cast; ring
      · rw [haarFun_on_right hxc]; push_cast; ring
    · by_cases hxs : x ∈ haarSibling I J
      · have hxW : x ∈ W := hJW (hsib_sub_J hxs)
        have hxd : x ∈ W \ haarChild I J := ⟨hxW, hxc⟩
        rw [Set.indicator_of_mem hxW, Set.indicator_of_mem hxd, Set.indicator_of_mem hxs]
        unfold haarSibling at hxs
        unfold haarSign
        split_ifs at hxs ⊢
        · rw [haarFun_on_right hxs]; push_cast; ring
        · rw [haarFun_on_left hxs]; push_cast; ring
      · have hnotJ : x ∉ dyadicIco J.1 J.2 := by
          rw [dyadicIco_split J.1 J.2]
          unfold haarChild at hxc
          unfold haarSibling at hxs
          split_ifs at hxc hxs
          · exact fun h ↦ h.elim hxc hxs
          · exact fun h ↦ h.elim hxs hxc
        rw [haarFun_eq_zero_of_not_mem hnotJ, Complex.ofReal_zero]
        by_cases hxW : x ∈ W
        · have hxd : x ∈ W \ haarChild I J := ⟨hxW, hxc⟩
          rw [Set.indicator_of_mem hxW, Set.indicator_of_mem hxd, Set.indicator_of_notMem hxs]
          ring
        · have hxnotd : x ∉ W \ haarChild I J := fun h ↦ hxW h.1
          rw [Set.indicator_of_notMem hxW, Set.indicator_of_notMem hxnotd,
            Set.indicator_of_notMem hxs]
          ring
  have hint1 : Integrable (Set.indicator W ThI) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hint_on W measurableSet_Icc Subset.rfl)
  have hint2 : Integrable (Set.indicator (W \ haarChild I J) ThI) :=
    (integrable_indicator_iff (measurableSet_Icc.diff hch_meas)).mpr
      (hint_on _ (measurableSet_Icc.diff hch_meas) Set.sdiff_subset)
  have hint3 : Integrable (Set.indicator (haarSibling I J) ThI) :=
    (integrable_indicator_iff hsib_meas).mpr
      (hint_on _ hsib_meas (hsib_sub_J.trans hJW))
  have hmat : haarMatrix φ ε I J =
      ((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) *
        ((∫ x in W, ThI x) - (∫ x in W \ haarChild I J, ThI x) -
          ∫ x in haarSibling I J, ThI x) := by
    rw [haarMatrix_def]
    have hfun : (fun x : ℝ ↦ ThI x * (haarFun J.1 J.2 x : ℂ)) =
        fun x ↦ ((haarSign I J * (Real.sqrt ((2 : ℝ) ^ J.1))⁻¹ : ℝ) : ℂ) *
          ((Set.indicator W ThI x - Set.indicator (W \ haarChild I J) ThI x) -
            Set.indicator (haarSibling I J) ThI x) := by
      ext x
      rw [hpt x]
      by_cases h1 : x ∈ W <;> by_cases h2 : x ∈ W \ haarChild I J <;>
        by_cases h3 : x ∈ haarSibling I J <;> simp [h1, h2, h3] <;> ring
    rw [hfun, integral_const_mul,
      integral_sub (f := fun x ↦ Set.indicator W ThI x - Set.indicator (W \ haarChild I J) ThI x)
        (hint1.sub hint2) hint3,
      integral_sub hint1 hint2,
      integral_indicator measurableSet_Icc,
      integral_indicator (measurableSet_Icc.diff hch_meas),
      integral_indicator hsib_meas]
  have hskew_W : ∫ x in W, ThI x =
      -∫ y : ℝ, lipschitzCauchyOp φ ε (Set.indicator W (fun _ ↦ (1 : ℂ))) y * hI y := by
    obtain ⟨RI, hRI, hsuppI⟩ := haarFun_supp_bound I
    set M' : ℝ := max 1 (Real.sqrt ((2 : ℝ) ^ I.1))⁻¹
    have hs := integral_lipschitzCauchyOp_mul_skew hφ hε hI_meas
      (measurable_const.indicator measurableSet_Icc)
      (show 0 ≤ M' by positivity) (le_trans hR.le (le_max_left R RI))
      (fun y ↦ by
        dsimp [hI]
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_haarFun_le I.1 I.2 y).trans (le_max_right _ _))
      (fun x ↦ by
        by_cases hx : x ∈ W
        · rw [Set.indicator_of_mem hx, norm_one]; exact le_max_left _ _
        · rw [Set.indicator_of_notMem hx, norm_zero]; positivity)
      (fun y hy ↦ hsuppI y (lt_of_le_of_lt (le_max_right R RI) hy))
      (fun x hx ↦ by
        have hnot : x ∉ W := by
          rw [Set.mem_Icc]; intro h
          have : |x| ≤ R := abs_le.mpr h
          linarith [le_max_left R RI]
        exact Set.indicator_of_notMem hnot _)
    have hlhs : ∫ x in W, ThI x = ∫ x : ℝ, ThI x * Set.indicator W (fun _ ↦ (1 : ℂ)) x := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ W
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    rw [hlhs, hs]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
  rw [hmat, hskew_W, haarMatrixNestedRem]
  ring

end Complex
