module

public import PaperLib.InformationTheory.Entropy.Euclidean
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.Entropy.Stability.GaussianVector
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Continuity and `L¹`-Stability of Differential Entropy on `(α, ν, m)`-Bounded AC Classes

This module formalizes the `(α, ν, m)`-bounded absolutely continuous density class and proves
Ghourchian–Gohari–Amini (2017) Theorem 1 (`ghourchian_stability_entropy`), establishing existence
of Shannon differential entropy and an explicit quantitative `δ * (c₁ - c₂ * log δ)` continuity
bound in total-variation / `L¹` distance `δ = ∫ y, |p y - q y|`.

## Main definitions

- `PaperLib.InformationTheory.IsBoundedACClass`: the `(α, ν, m)`-bounded absolutely continuous
  density class on `EuclideanSpace ℝ (Fin d)`.

## Main results

- `PaperLib.InformationTheory.isBoundedACClass_iff`,
  `PaperLib.InformationTheory.IsBoundedACClass.isProbabilityDensity`,
  `PaperLib.InformationTheory.IsBoundedACClass.ae_lt`,
  `PaperLib.InformationTheory.IsBoundedACClass.integrable_moment`,
  `PaperLib.InformationTheory.IsBoundedACClass.integral_moment_lt`.
- `PaperLib.InformationTheory.ghourchian_stability_entropy`.
- `PaperLib.InformationTheory.isBoundedACClass_stdGaussian_fin`,
  `PaperLib.InformationTheory.exists_two_isBoundedACClass`,
  `PaperLib.InformationTheory.not_isBoundedACClass_cauchy`.

## References

- H. Ghourchian, A. Gohari, and A. Amini, *Existence and Continuity of Differential Entropy for a
  Class of Distributions*, IEEE Communications Letters 21 (2017), 1469–1472
  (DOI `10.1109/lcomm.2017.2689770`).
- J. V. Michalowicz, J. M. Nichols, and F. Bucholtz, *Handbook of Differential Entropy*,
  Chapman and Hall/CRC, 2013 (DOI `10.1201/b15991`).
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006 (ISBN `978-0-471-24195-9`, DOI `10.1002/047174882x`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### 1. The `(α, ν, m)`-bounded absolutely continuous density class -/

section BoundedACClass

/-- The `(α, ν, m)`-bounded AC class of Lebesgue probability densities
`p : EuclideanSpace ℝ (Fin d) → ℝ` satisfying `p y < m` Lebesgue-a.e., integrable `α`-th
coordinate power moment `∫ y, (∑ i, |y i| ^ α) * p y`, and moment strictly bounded by `ν`. -/
def IsBoundedACClass {d : ℕ} (α ν m : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsProbabilityDensity p ∧ (∀ᵐ y, p y < m) ∧
    Integrable (fun y ↦ (∑ i : Fin d, |y i| ^ α) * p y) volume ∧
    (∫ y, (∑ i : Fin d, |y i| ^ α) * p y ∂volume) < ν

/-- Characterization of membership in `IsBoundedACClass`. -/
theorem isBoundedACClass_iff {d : ℕ} (α ν m : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBoundedACClass α ν m p ↔
      IsProbabilityDensity p ∧ (∀ᵐ y, p y < m) ∧
        Integrable (fun y ↦ (∑ i : Fin d, |y i| ^ α) * p y) volume ∧
        (∫ y, (∑ i : Fin d, |y i| ^ α) * p y ∂volume) < ν := Iff.rfl

theorem IsBoundedACClass.isProbabilityDensity {d : ℕ} {α ν m : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsBoundedACClass α ν m p) :
    IsProbabilityDensity p := hp.1

theorem IsBoundedACClass.ae_lt {d : ℕ} {α ν m : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsBoundedACClass α ν m p) :
    ∀ᵐ y, p y < m := hp.2.1

theorem IsBoundedACClass.integrable_moment {d : ℕ} {α ν m : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsBoundedACClass α ν m p) :
    Integrable (fun y ↦ (∑ i : Fin d, |y i| ^ α) * p y) volume := hp.2.2.1

theorem IsBoundedACClass.integral_moment_lt {d : ℕ} {α ν m : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsBoundedACClass α ν m p) :
    (∫ y, (∑ i : Fin d, |y i| ^ α) * p y ∂volume) < ν := hp.2.2.2

end BoundedACClass

/-! ### 2. Scalar `t log t` continuity and exponential-power reference integrals -/

section Helpers

private lemma mul_log_add_mul_log_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a + b * Real.log b ≤ (a + b) * Real.log (a + b) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp
  have h1 : Real.log a ≤ Real.log (a + b) := Real.log_le_log ha_pos (by linarith)
  have h2 : Real.log b ≤ Real.log (a + b) := Real.log_le_log hb_pos (by linarith)
  nlinarith

private lemma antitoneOn_mul_log_Icc :
    AntitoneOn (fun x : ℝ ↦ x * Real.log x) (Set.Icc 0 (Real.exp 1)⁻¹) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.exp 1)⁻¹)
    Real.continuous_mul_log.continuousOn ?_ ?_
  · refine Real.differentiableOn_mul_log.mono fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact hx.1.ne'
  · intro x hx
    rw [interior_Icc] at hx
    rw [Real.deriv_mul_log hx.1.ne']
    have hlog : Real.log x ≤ Real.log (Real.exp 1)⁻¹ := Real.log_le_log hx.1 hx.2.le
    rw [Real.log_inv, Real.log_exp] at hlog
    linarith

private lemma abs_mul_log_sub_mul_log_le_neg_mul_log_abs_sub {u v : ℝ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hu : u ≤ (Real.exp 1)⁻¹) (hv : v ≤ (Real.exp 1)⁻¹) :
    |u * Real.log u - v * Real.log v| ≤ -(|u - v| * Real.log |u - v|) := by
  wlog hvu : v ≤ u generalizing u v
  · rw [abs_sub_comm (u * Real.log u), abs_sub_comm u v]
    exact this hv0 hu0 hv hu (le_of_not_ge hvu)
  rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
  have hanti : u * Real.log u ≤ v * Real.log v :=
    antitoneOn_mul_log_Icc ⟨hv0, hv⟩ ⟨hu0, hu⟩ hvu
  rw [abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub]
  have hsup := mul_log_add_mul_log_le_add (sub_nonneg.mpr hvu) hv0
  rw [sub_add_cancel] at hsup
  linarith

private lemma abs_mul_log_div_sub_mul_log_div_le {a b m : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hm : 0 < m) (ha : a ≤ m) (hb : b ≤ m) :
    let C := m * Real.exp 1
    |a * Real.log (a / C) - b * Real.log (b / C)| ≤
      |a - b| * |Real.log C| - |a - b| * Real.log |a - b| := by
  intro C
  have hC : 0 < C := mul_pos hm (Real.exp_pos 1)
  have hu0 : 0 ≤ a / C := div_nonneg ha0 hC.le
  have hv0 : 0 ≤ b / C := div_nonneg hb0 hC.le
  have hu : a / C ≤ (Real.exp 1)⁻¹ := by
    rw [div_le_iff₀ hC, inv_mul_eq_div, div_eq_mul_inv, mul_assoc,
      mul_inv_cancel₀ (Real.exp_pos 1).ne', mul_one]
    exact ha
  have hv : b / C ≤ (Real.exp 1)⁻¹ := by
    rw [div_le_iff₀ hC, inv_mul_eq_div, div_eq_mul_inv, mul_assoc,
      mul_inv_cancel₀ (Real.exp_pos 1).ne', mul_one]
    exact hb
  have hsc := abs_mul_log_sub_mul_log_le_neg_mul_log_abs_sub hu0 hv0 hu hv
  have hmul : C * |(a / C) * Real.log (a / C) - (b / C) * Real.log (b / C)| ≤
      C * (-(|a / C - b / C| * Real.log |a / C - b / C|)) :=
    mul_le_mul_of_nonneg_left hsc hC.le
  have hlhs : C * |(a / C) * Real.log (a / C) - (b / C) * Real.log (b / C)| =
      |a * Real.log (a / C) - b * Real.log (b / C)| := by
    rw [← abs_of_pos hC, ← abs_mul, abs_of_pos hC]
    congr 1
    field_simp [hC.ne']
  have hrhs_eq : |a / C - b / C| = |a - b| / C := by
    rw [← sub_div, abs_div, abs_of_pos hC]
  rw [hlhs, hrhs_eq] at hmul
  rcases eq_or_lt_of_le (abs_nonneg (a - b)) with h0 | hr
  · have hab : a = b := sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
    subst hab
    simp
  · have hlog_eq : C * (-((|a - b| / C) * Real.log (|a - b| / C))) =
        |a - b| * Real.log C - |a - b| * Real.log |a - b| := by
      rw [Real.log_div hr.ne' hC.ne']
      field_simp [hC.ne']
      ring
    rw [hlog_eq] at hmul
    refine hmul.trans ?_
    have hlogC : |a - b| * Real.log C ≤ |a - b| * |Real.log C| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hr.le
    linarith

private lemma integrable_and_integral_exp_neg_mul_abs_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun t : ℝ ↦ Real.exp (-β * |t| ^ α)) volume ∧
      ∫ t : ℝ, Real.exp (-β * |t| ^ α) = 2 * β ^ (-α⁻¹) * Real.Gamma (1 + α⁻¹) := by
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-β * |t| ^ α)) (Set.Ioi 0) volume := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := α) (s := 0) (b := β) (by norm_num) hα hβ
    refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at ht
    simp [abs_of_pos ht]
  have hneg_mp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hneg_emb := (Homeomorph.neg ℝ).measurableEmbedding
  have hint_Iio : IntegrableOn (fun t : ℝ ↦ Real.exp (-β * |t| ^ α)) (Set.Iio 0) volume := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext t; simp
    have hcomp := (hneg_mp.integrableOn_comp_preimage hneg_emb (s := Set.Ioi 0)).mpr hint_Ioi
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun t _ ↦ ?_) measurableSet_Iio
    simp [abs_neg]
  have hint_Iic : IntegrableOn (fun t : ℝ ↦ Real.exp (-β * |t| ^ α)) (Set.Iic 0) volume :=
    hint_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-β * |t| ^ α)) volume := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 from
      (Set.Iic_union_Ioi).symm]
    exact hint_Iic.union hint_Ioi
  have hval_Ioi : ∫ t in Set.Ioi 0, Real.exp (-β * |t| ^ α) =
      β ^ (-1 / α) * Real.Gamma (1 / α + 1) := by
    rw [← integral_exp_neg_mul_rpow hα hβ]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Set.mem_Ioi] at ht
    simp [abs_of_pos ht]
  have hval_Iic : ∫ t in Set.Iic 0, Real.exp (-β * |t| ^ α) =
      ∫ t in Set.Ioi 0, Real.exp (-β * |t| ^ α) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext t; simp
    have heq := hneg_mp.setIntegral_preimage_emb hneg_emb
      (fun t : ℝ ↦ Real.exp (-β * |t| ^ α)) (Set.Ioi 0)
    rw [hpre] at heq
    rw [← heq]
    refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
    simp [abs_neg]
  have hadd := integral_add_compl (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) hint
  rw [compl_Ioi, hval_Iic, hval_Ioi] at hadd
  refine ⟨hint, ?_⟩
  rw [← hadd]
  have h1 : (-1 : ℝ) / α = -α⁻¹ := by ring
  have h2 : 1 / α + 1 = 1 + α⁻¹ := by ring
  rw [h1, h2]
  ring

private lemma integrable_and_integral_exp_neg_mul_sum_abs_rpow {d : ℕ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-β * ∑ i : Fin d, |y i| ^ α)) volume ∧
    ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-β * ∑ i : Fin d, |y i| ^ α) =
      (2 * β ^ (-α⁻¹) * Real.Gamma (1 + α⁻¹)) ^ d := by
  obtain ⟨h1_int, h1_val⟩ := integrable_and_integral_exp_neg_mul_abs_rpow hα hβ
  let g : Fin d → ℝ → ℝ := fun _ t ↦ Real.exp (-β * |t| ^ α)
  have hprod_int : Integrable (fun z : Fin d → ℝ ↦ ∏ i : Fin d, g i (z i)) volume :=
    Integrable.fintype_prod fun _ ↦ h1_int
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have hemb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hcomp_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-β * ∑ i : Fin d, |y i| ^ α)) ∘
      (WithLp.toLp 2) = fun z : Fin d → ℝ ↦ ∏ i : Fin d, g i (z i) := by
    funext z
    simp only [Function.comp_apply, g, Finset.mul_sum, Real.exp_sum]
  have hint_E : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-β * ∑ i : Fin d, |y i| ^ α)) volume := by
    rw [← hmp.integrable_comp_emb hemb]
    change Integrable ((fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-β * ∑ i : Fin d, |y i| ^ α)) ∘ (WithLp.toLp 2)) volume
    rw [hcomp_eq]
    exact hprod_int
  have hval_E : ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-β * ∑ i : Fin d, |y i| ^ α) =
      (2 * β ^ (-α⁻¹) * Real.Gamma (1 + α⁻¹)) ^ d := by
    rw [← hmp.integral_comp hemb]
    change ∫ z : Fin d → ℝ, ((fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-β * ∑ i : Fin d, |y i| ^ α)) ∘ (WithLp.toLp 2)) z ∂volume = _
    rw [hcomp_eq, integral_fintype_prod_volume_eq_prod]
    simp_rw [g, h1_val, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ⟨hint_E, hval_E⟩

private lemma integrable_mul_log_of_ae_lt_of_integrable_moment {d : ℕ} {α M : ℝ}
    (hα : 0 < α) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f volume) (hf_lt : ∀ᵐ y, f y < M)
    (hf_mom : Integrable (fun y ↦ (∑ i : Fin d, |y i| ^ α) * f y) volume) :
    Integrable (fun y ↦ f y * Real.log (f y)) volume := by
  obtain ⟨hg_int, _⟩ :=
    integrable_and_integral_exp_neg_mul_sum_abs_rpow (d := d) hα one_pos
  set Z₁ : ℝ := (2 * (1 : ℝ) ^ (-α⁻¹) * Real.Gamma (1 + α⁻¹)) ^ d
  have hZ₁ : 0 < Z₁ :=
    pow_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))) d
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ Z₁⁻¹ * Real.exp (-(1 : ℝ) * ∑ i : Fin d, |y i| ^ α)
  have hg₁_pos : ∀ y, 0 < g₁ y := fun y ↦ mul_pos (inv_pos.mpr hZ₁) (Real.exp_pos _)
  have hg₁_int : Integrable g₁ volume := hg_int.const_mul Z₁⁻¹
  let L : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (f y - g₁ y) + (-Real.log Z₁) * f y - (∑ i : Fin d, |y i| ^ α) * f y
  let U : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (Real.log M) 0 * f y
  have hL_int : Integrable L volume :=
    ((hf_int.sub hg₁_int).add (hf_int.const_mul _)).sub hf_mom
  have hU_int : Integrable U volume := hf_int.const_mul _
  have h_ae_bound : ∀ᵐ y, |f y * Real.log (f y)| ≤ |L y| + |U y| := by
    filter_upwards [hf_lt] with y hy
    have hlow : L y ≤ f y * Real.log (f y) := by
      have hklein := Real.sub_le_mul_log_sub_mul_log (hf_nn y) (hg₁_pos y).le
        fun h0 ↦ absurd h0 (hg₁_pos y).ne'
      have hlog_g : Real.log (g₁ y) = -Real.log Z₁ - ∑ i : Fin d, |y i| ^ α := by
        dsimp only [g₁]
        rw [Real.log_mul (inv_pos.mpr hZ₁).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
        ring
      rw [hlog_g] at hklein
      dsimp only [L]
      nlinarith
    have hup : f y * Real.log (f y) ≤ U y := by
      rcases (hf_nn y).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
        exact mul_nonneg (le_max_right _ _) (hf_nn y)
      · have hlog_le : Real.log (f y) ≤ max (Real.log M) 0 :=
          (Real.log_le_log hpos hy.le).trans (le_max_left _ _)
        exact (mul_le_mul_of_nonneg_left hlog_le hpos.le).trans_eq (by dsimp only [U]; ring)
    rw [abs_le]
    constructor <;> [linarith [neg_abs_le (L y), abs_nonneg (U y)];
      linarith [le_abs_self (U y), abs_nonneg (L y)]]
  refine Integrable.mono' (hL_int.abs.add hU_int.abs)
    (Real.continuous_mul_log.comp_aestronglyMeasurable hf_int.aestronglyMeasurable) ?_
  filter_upwards [h_ae_bound] with y hy
  simpa [Real.norm_eq_abs] using hy

end Helpers

/-! ### 3. Ghourchian–Gohari–Amini (2017) entropy continuity theorem -/

section ContinuityTheorem

/-- **Ghourchian–Gohari–Amini (2017) Theorem 1**: for `0 < d`, `0 < α`, `0 < m`, `0 < ν`, and
any `p, q` in `IsBoundedACClass α ν m`:
1. Both `p * log ∘ p` and `q * log ∘ q` are Lebesgue-integrable.
2. Letting `δ := ∫ y, |p y - q y| ∂volume`,
   `|shannonDiffEntropy p - shannonDiffEntropy q| ≤ δ * (c₁ - c₂ * Real.log δ)`
   with the explicit constants `c₁` and `c₂`. -/
theorem ghourchian_stability_entropy {d : ℕ} {α ν m : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hm : 0 < m) (hν : 0 < ν)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsBoundedACClass α ν m p) (hq : IsBoundedACClass α ν m q) :
    Integrable (fun y ↦ p y * Real.log (p y)) volume ∧
    Integrable (fun y ↦ q y * Real.log (q y)) volume ∧
    (let δ := ∫ y, |p y - q y| ∂volume
     let c₁ := (d : ℝ) / α * |Real.log (2 * α * ν / d)| + |Real.log (m * Real.exp 1)| +
       Real.log (Real.exp 1 / 2) + (d : ℝ) * Real.log (2 * Real.Gamma (1 + α⁻¹)) +
       (d : ℝ) / α + 1
     let c₂ := (d : ℝ) / α + 2
     |shannonDiffEntropy p - shannonDiffEntropy q| ≤ δ * (c₁ - c₂ * Real.log δ)) := by
  have hp_int_log : Integrable (fun y ↦ p y * Real.log (p y)) volume :=
    integrable_mul_log_of_ae_lt_of_integrable_moment hα hp.1.nonneg hp.1.integrable
      hp.ae_lt hp.integrable_moment
  have hq_int_log : Integrable (fun y ↦ q y * Real.log (q y)) volume :=
    integrable_mul_log_of_ae_lt_of_integrable_moment hα hq.1.nonneg hq.1.integrable
      hq.ae_lt hq.integrable_moment
  refine ⟨hp_int_log, hq_int_log, ?_⟩
  intro δ c₁ c₂
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ |p y - q y|
  have hr_nn : ∀ y, 0 ≤ r y := fun y ↦ abs_nonneg _
  have hr_int : Integrable r volume := (hp.1.integrable.sub hq.1.integrable).abs
  have hδ_nn : 0 ≤ δ := integral_nonneg hr_nn
  rcases hδ_nn.eq_or_lt with hδ0 | hδ_pos
  · have hr_ae : r =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hr_nn) hr_int).mp hδ0.symm
    have hpq_ae : p =ᵐ[volume] q := hr_ae.mono fun y hy ↦ by
      dsimp only [r, Pi.zero_apply] at hy
      exact sub_eq_zero.mp (abs_eq_zero.mp hy)
    have hlog_ae : (fun y ↦ p y * Real.log (p y)) =ᵐ[volume] fun y ↦ q y * Real.log (q y) :=
      hpq_ae.mono fun y hy ↦ by dsimp only; rw [hy]
    rw [shannonDiffEntropy_def, shannonDiffEntropy_def, integral_congr_ae hlog_ae, sub_self,
      abs_zero, ← hδ0, zero_mul]
  · have hr_lt : ∀ᵐ y, r y < 2 * m := by
      filter_upwards [hp.ae_lt, hq.ae_lt] with y hyp hyq
      calc r y = |p y - q y| := rfl
        _ ≤ |p y| + |q y| := abs_sub _ _
        _ = p y + q y := by rw [abs_of_nonneg (hp.1.nonneg y), abs_of_nonneg (hq.1.nonneg y)]
        _ < m + m := add_lt_add hyp hyq
        _ = 2 * m := by ring
    have hr_mom_bound : ∀ y, |(∑ i : Fin d, |y i| ^ α) * r y| ≤
        (∑ i : Fin d, |y i| ^ α) * p y + (∑ i : Fin d, |y i| ^ α) * q y := fun y ↦ by
      have hsum_nn : 0 ≤ ∑ i : Fin d, |y i| ^ α :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      rw [abs_of_nonneg (mul_nonneg hsum_nn (hr_nn y)), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hsum_nn
      calc |p y - q y| ≤ |p y| + |q y| := abs_sub _ _
        _ = p y + q y := by rw [abs_of_nonneg (hp.1.nonneg y), abs_of_nonneg (hq.1.nonneg y)]
    have hr_mom_int : Integrable (fun y ↦ (∑ i : Fin d, |y i| ^ α) * r y) volume := by
      refine Integrable.mono' (hp.integrable_moment.add hq.integrable_moment) ?_ ?_
      · refine AEStronglyMeasurable.mul ?_ hr_int.aestronglyMeasurable
        exact (continuous_finsetSum _ fun i _ ↦
          (continuous_abs.comp (PiLp.continuous_apply 2 _ i)).rpow_const
            fun _ ↦ Or.inr hα.le).aestronglyMeasurable
      · filter_upwards with y
        simpa [Real.norm_eq_abs] using hr_mom_bound y
    have hr_int_log : Integrable (fun y ↦ r y * Real.log (r y)) volume :=
      integrable_mul_log_of_ae_lt_of_integrable_moment hα hr_nn hr_int hr_lt hr_mom_int
    let C : ℝ := m * Real.exp 1
    have hC : 0 < C := mul_pos hm (Real.exp_pos 1)
    have hp_div_eq : (fun y ↦ p y * Real.log (p y)) =
        fun y ↦ p y * Real.log (p y / C) + Real.log C * p y := by
      funext y
      rcases (hp.1.nonneg y).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hC.ne']; ring
    have hq_div_eq : (fun y ↦ q y * Real.log (q y)) =
        fun y ↦ q y * Real.log (q y / C) + Real.log C * q y := by
      funext y
      rcases (hq.1.nonneg y).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hC.ne']; ring
    have hp_div_int : Integrable (fun y ↦ p y * Real.log (p y / C)) volume := by
      have h1 : (fun y ↦ p y * Real.log (p y / C)) =
          fun y ↦ p y * Real.log (p y) - Real.log C * p y := by
        funext y; rw [congrFun hp_div_eq y]; ring
      rw [h1]
      exact hp_int_log.sub (hp.1.integrable.const_mul _)
    have hq_div_int : Integrable (fun y ↦ q y * Real.log (q y / C)) volume := by
      have h1 : (fun y ↦ q y * Real.log (q y / C)) =
          fun y ↦ q y * Real.log (q y) - Real.log C * q y := by
        funext y; rw [congrFun hq_div_eq y]; ring
      rw [h1]
      exact hq_int_log.sub (hq.1.integrable.const_mul _)
    have hdiff_eq : shannonDiffEntropy p - shannonDiffEntropy q =
        ∫ y, (q y * Real.log (q y / C) - p y * Real.log (p y / C)) := by
      rw [shannonDiffEntropy_def, shannonDiffEntropy_def, hp_div_eq, hq_div_eq,
        integral_add hp_div_int (hp.1.integrable.const_mul _),
        integral_add hq_div_int (hq.1.integrable.const_mul _),
        integral_const_mul, integral_const_mul, hp.1.integral_eq_one, hq.1.integral_eq_one,
        integral_sub hq_div_int hp_div_int]
      ring
    have hbound_div : |shannonDiffEntropy p - shannonDiffEntropy q| ≤
        ∫ y, (r y * |Real.log C| - r y * Real.log (r y)) := by
      rw [hdiff_eq]
      refine (abs_integral_le_integral_abs).trans ?_
      refine integral_mono_ae (hq_div_int.sub hp_div_int).abs
        ((hr_int.mul_const _).sub hr_int_log) ?_
      filter_upwards [hp.ae_lt, hq.ae_lt] with y hyp hyq
      rw [abs_sub_comm]
      exact abs_mul_log_div_sub_mul_log_div_le (hp.1.nonneg y) (hq.1.nonneg y) hm hyp.le hyq.le
    rw [integral_sub (hr_int.mul_const _) hr_int_log, integral_mul_const] at hbound_div
    have hδ_le_2 : δ ≤ 2 := by
      have hle : ∫ y, r y ≤ ∫ y, (p y + q y) :=
        integral_mono hr_int (hp.1.integrable.add hq.1.integrable) fun y ↦ by
          calc |p y - q y| ≤ |p y| + |q y| := abs_sub _ _
            _ = p y + q y := by rw [abs_of_nonneg (hp.1.nonneg y), abs_of_nonneg (hq.1.nonneg y)]
      rw [integral_add hp.1.integrable hq.1.integrable, hp.1.integral_eq_one,
        hq.1.integral_eq_one] at hle
      linarith
    have hβ : 0 < (d : ℝ) * δ / (2 * α * ν) := by positivity
    set β : ℝ := (d : ℝ) * δ / (2 * α * ν)
    obtain ⟨hgβ_int, hgβ_val⟩ :=
      integrable_and_integral_exp_neg_mul_sum_abs_rpow (d := d) hα hβ
    set Zβ : ℝ := (2 * β ^ (-α⁻¹) * Real.Gamma (1 + α⁻¹)) ^ d
    have hGamma : 0 < Real.Gamma (1 + α⁻¹) := Real.Gamma_pos_of_pos (by positivity)
    have hZβ_pos : 0 < Zβ := by positivity
    let gβ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ Zβ⁻¹ * Real.exp (-β * ∑ i : Fin d, |y i| ^ α)
    have hgβ_pos : ∀ y, 0 < gβ y := fun y ↦ mul_pos (inv_pos.mpr hZβ_pos) (Real.exp_pos _)
    have hgβ_prob : ∫ y, gβ y = 1 := by
      dsimp only [gβ]
      rw [integral_const_mul, hgβ_val, inv_mul_cancel₀ hZβ_pos.ne']
    let r_norm : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ r y / δ
    have hr_norm_nn : ∀ y, 0 ≤ r_norm y := fun y ↦ div_nonneg (hr_nn y) hδ_pos.le
    have hr_norm_int : Integrable r_norm volume := hr_int.div_const δ
    have hr_norm_prob : ∫ y, r_norm y = 1 := by
      dsimp only [r_norm]
      rw [integral_div, div_self hδ_pos.ne']
    have hr_norm_mom : Integrable (fun y ↦ (∑ i : Fin d, |y i| ^ α) * r_norm y) volume := by
      have heq : (fun y ↦ (∑ i : Fin d, |y i| ^ α) * r_norm y) =
          fun y ↦ δ⁻¹ * ((∑ i : Fin d, |y i| ^ α) * r y) := by
        funext y; dsimp only [r_norm]; ring
      rw [heq]
      exact hr_mom_int.const_mul _
    have hr_norm_log_int : Integrable (fun y ↦ r_norm y * Real.log (r_norm y)) volume := by
      have heq : (fun y ↦ r_norm y * Real.log (r_norm y)) =
          fun y ↦ δ⁻¹ * (r y * Real.log (r y)) - (δ⁻¹ * Real.log δ) * r y := by
        funext y
        rcases (hr_nn y).eq_or_lt with h0 | hpos
        · simp [r_norm, ← h0]
        · dsimp only [r_norm]
          rw [Real.log_div hpos.ne' hδ_pos.ne']
          ring
      rw [heq]
      exact (hr_int_log.const_mul _).sub (hr_int.const_mul _)
    have hgibbs_int : Integrable (fun y ↦ r_norm y * Real.log (gβ y)) volume := by
      have heq : (fun y ↦ r_norm y * Real.log (gβ y)) =
          fun y ↦ (-Real.log Zβ) * r_norm y - β * ((∑ i : Fin d, |y i| ^ α) * r_norm y) := by
        funext y
        dsimp only [gβ]
        rw [Real.log_mul (inv_pos.mpr hZβ_pos).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
        ring
      rw [heq]
      exact (hr_norm_int.const_mul _).sub (hr_norm_mom.const_mul _)
    have hklein_int : ∫ y, (r_norm y - gβ y) ≤
        ∫ y, (r_norm y * Real.log (r_norm y) - r_norm y * Real.log (gβ y)) :=
      integral_mono (hr_norm_int.sub (hgβ_int.const_mul _)) (hr_norm_log_int.sub hgibbs_int)
        fun y ↦ Real.sub_le_mul_log_sub_mul_log (hr_norm_nn y) (hgβ_pos y).le
          fun h0 ↦ absurd h0 (hgβ_pos y).ne'
    rw [integral_sub hr_norm_int (hgβ_int.const_mul _), hr_norm_prob, hgβ_prob, sub_self,
      integral_sub hr_norm_log_int hgibbs_int] at hklein_int
    have hgibbs_val : -∫ y, r_norm y * Real.log (gβ y) =
        Real.log Zβ + β * ∫ y, (∑ i : Fin d, |y i| ^ α) * r_norm y := by
      have heq : (fun y ↦ -(r_norm y * Real.log (gβ y))) =
          fun y ↦ Real.log Zβ * r_norm y + β * ((∑ i : Fin d, |y i| ^ α) * r_norm y) := by
        funext y
        dsimp only [gβ]
        rw [Real.log_mul (inv_pos.mpr hZβ_pos).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
        ring
      rw [← integral_neg, heq, integral_add (hr_norm_int.const_mul _) (hr_norm_mom.const_mul _),
        integral_const_mul, integral_const_mul, hr_norm_prob, mul_one]
    have hmom_bound : ∫ y, (∑ i : Fin d, |y i| ^ α) * r_norm y ≤ 2 * ν / δ := by
      have heq : ∫ y, (∑ i : Fin d, |y i| ^ α) * r_norm y =
          (∫ y, (∑ i : Fin d, |y i| ^ α) * r y) / δ := by
        rw [← integral_div]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only [r_norm]
        ring
      rw [heq, div_le_div_iff_of_pos_right hδ_pos]
      have h1 : ∫ y, (∑ i : Fin d, |y i| ^ α) * r y ≤
          ∫ y, ((∑ i : Fin d, |y i| ^ α) * p y + (∑ i : Fin d, |y i| ^ α) * q y) :=
        integral_mono hr_mom_int (hp.integrable_moment.add hq.integrable_moment) fun y ↦
          (le_abs_self _).trans (hr_mom_bound y)
      rw [integral_add hp.integrable_moment hq.integrable_moment] at h1
      linarith [hp.integral_moment_lt, hq.integral_moment_lt]
    have hneg_r_log : -∫ y, r y * Real.log (r y) =
        δ * (-Real.log δ + -∫ y, r_norm y * Real.log (r_norm y)) := by
      have heq : (fun y ↦ -(r y * Real.log (r y))) =
          fun y ↦ δ * (-Real.log δ * r_norm y - r_norm y * Real.log (r_norm y)) := by
        funext y
        rcases (hr_nn y).eq_or_lt with h0 | hpos
        · simp [r_norm, ← h0]
        · dsimp only [r_norm]
          rw [Real.log_div hpos.ne' hδ_pos.ne']
          field_simp [hδ_pos.ne']
          ring
      rw [← integral_neg, heq, integral_const_mul,
        integral_sub (hr_norm_int.const_mul _) hr_norm_log_int, integral_const_mul, hr_norm_prob]
      ring
    have hZβ_log : Real.log Zβ =
        (d : ℝ) / α * Real.log (2 * α * ν / d) - (d : ℝ) / α * Real.log δ +
          (d : ℝ) * Real.log (2 * Real.Gamma (1 + α⁻¹)) := by
      dsimp only [Zβ]
      rw [Real.log_pow, Real.log_mul (by positivity) hGamma.ne',
        Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hβ _).ne', Real.log_rpow hβ]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hβ_eq : β = (d : ℝ) / (2 * α * ν) * δ := by dsimp only [β]; ring
      rw [hβ_eq, Real.log_mul (by positivity) hδ_pos.ne']
      have hinv : Real.log ((d : ℝ) / (2 * α * ν)) = -Real.log (2 * α * ν / d) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv, show Real.log (2 * (Real.Gamma (1 + α⁻¹))) =
        Real.log 2 + Real.log (Real.Gamma (1 + α⁻¹)) from Real.log_mul two_ne_zero hGamma.ne']
      field_simp [hα.ne', hd_ne]
      ring
    have hβ_mom : β * (2 * ν / δ) = (d : ℝ) / α := by
      dsimp only [β]
      field_simp [hδ_pos.ne', hν.ne', hα.ne']
    have hneg_r_bound : -∫ y, r y * Real.log (r y) ≤
        δ * ((d : ℝ) / α * |Real.log (2 * α * ν / d)| +
          (d : ℝ) * Real.log (2 * Real.Gamma (1 + α⁻¹)) + (d : ℝ) / α -
          ((d : ℝ) / α + 1) * Real.log δ) := by
      have h1 : -∫ y, r_norm y * Real.log (r_norm y) ≤ Real.log Zβ + β * (2 * ν / δ) := by
        have h2 : -∫ y, r_norm y * Real.log (r_norm y) ≤ -∫ y, r_norm y * Real.log (gβ y) := by
          linarith
        exact h2.trans (hgibbs_val ▸ add_le_add_right
          (mul_le_mul_of_nonneg_left hmom_bound hβ.le) _)
      rw [hZβ_log, hβ_mom] at h1
      have hlog_abs : (d : ℝ) / α * Real.log (2 * α * ν / d) ≤
          (d : ℝ) / α * |Real.log (2 * α * ν / d)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      rw [hneg_r_log]
      refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
      linarith
    have hextra_nonneg : 0 ≤ Real.log (Real.exp 1 / 2) + 1 - Real.log δ := by
      have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hlog2 : Real.log 2 < 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log two_pos h2e
      have hlog_mul : Real.log (2 * δ) ≤ 2 * Real.log 2 := by
        have h1 : 2 * δ ≤ (2 : ℝ) ^ 2 := by linarith
        exact (Real.log_le_log (by positivity) h1).trans_eq (by rw [Real.log_pow]; norm_num)
      rw [Real.log_div (Real.exp_pos 1).ne' two_ne_zero, Real.log_exp]
      rw [Real.log_mul two_ne_zero hδ_pos.ne'] at hlog_mul
      linarith
    have hmain : δ * |Real.log C| - ∫ y, r y * Real.log (r y) ≤
        δ * (c₁ - c₂ * Real.log δ) := by
      have hmul_extra : 0 ≤ δ * (Real.log (Real.exp 1 / 2) + 1 - Real.log δ) :=
        mul_nonneg hδ_pos.le hextra_nonneg
      dsimp only [c₁, c₂, C] at *
      linarith
    exact hbound_div.trans (by linarith)

end ContinuityTheorem

/-! ### 4. Domain-authentic positive and negative witnesses -/

section Witnesses

/-- Positive witness: the standard multivariate Gaussian density `multivariateGaussianPDFReal 0 1`
on `EuclideanSpace ℝ (Fin d)` belongs to `IsBoundedACClass 2 (d + 1) 1` for every `d ≥ 1`. -/
theorem isBoundedACClass_stdGaussian_fin {d : ℕ} (hd : 0 < d) :
    IsBoundedACClass 2 (d + 1 : ℝ) 1
      (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hQ : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  have hdens := isProbabilityDensity_multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) hQ
  have hlt : ∀ᵐ y : EuclideanSpace ℝ (Fin d),
      multivariateGaussianPDFReal 0 1 y < 1 := by
    refine ae_of_all _ fun y ↦ ?_
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    have hdet : (1 : Matrix (Fin d) (Fin d) ℝ).det = 1 := Matrix.det_one
    have hquad : 0 ≤ ⟪y - 0, (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (y - 0)⟫ := by
      simp
    have hexp : Real.exp (-⟪y - 0, (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (y - 0)⟫ / 2) ≤
        1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2pi_lt : (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) < 1 := by
      rw [Fintype.card_fin]
      have h2pi : 1 < 2 * π := by linarith [Real.two_le_pi]
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      exact Real.rpow_lt_one_of_one_lt_of_neg h2pi (by linarith)
    rw [hdet, Real.one_rpow, mul_one]
    exact (mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hexp).trans_lt h2pi_lt
  have hlaw : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1 =
      volume.withDensity fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal 0 1 x) := by
    rw [multivariateGaussian_eq_withDensity hQ 0, multivariateGaussianPDF_def]
  have hmem2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      (multivariateGaussian 0 1) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
  rw [hlaw, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_multivariateGaussianPDFReal 0 1).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg 0 1))] at hmem2
  have hsum_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, |y i| ^ (2 : ℝ)) * multivariateGaussianPDFReal 0 1 y =
        multivariateGaussianPDFReal 0 1 y • ‖y‖ ^ 2 := fun y ↦ by
    have hnorm : ∑ i : Fin d, |y i| ^ (2 : ℝ) = ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs]
    rw [hnorm, smul_eq_mul, mul_comm]
  have hmom_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (∑ i : Fin d, |y i| ^ (2 : ℝ)) * multivariateGaussianPDFReal 0 1 y) volume :=
    hmem2.congr (ae_of_all _ fun y ↦ (hsum_eq y).symm)
  have hmom_val : ∫ y : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, |y i| ^ (2 : ℝ)) * multivariateGaussianPDFReal 0 1 y = (d : ℝ) := by
    simp_rw [hsum_eq]
    rw [← TauCeti.Probability.integral_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal 0 1).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg 0 1)), ← hlaw]
    have hcoord := integral_inner_toEuclideanLin_sub_eq_trace_add
      (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) IsGaussian.memLp_two_id
      Matrix.isHermitian_one 0
    have hid_quad : ∀ y : EuclideanSpace ℝ (Fin d),
        ⟪y - 0, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (y - 0)⟫ = ‖y‖ ^ 2 := fun y ↦ by
      simp [sq]
    simp_rw [hid_quad] at hcoord
    rw [hcoord, integral_id_multivariateGaussian, covMatrix_multivariateGaussian 0 hQ.posSemidef,
      Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
    simp
  exact ⟨hdens, hlt, hmom_int, by linarith⟩

/-- Positive witness of two distinct members of `IsBoundedACClass 2 3 1` on
`EuclideanSpace ℝ (Fin 1)` (standard Gaussian vs mean-`1/2` Gaussian). -/
theorem exists_two_isBoundedACClass :
    ∃ (p q : EuclideanSpace ℝ (Fin 1) → ℝ),
      p ≠ q ∧ IsBoundedACClass 2 3 1 p ∧ IsBoundedACClass 2 3 1 q := by
  let p := multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 1)) 1
  let m₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2⁻¹ : ℝ))
  let q := multivariateGaussianPDFReal m₁ 1
  have hp₀ := isBoundedACClass_stdGaussian_fin (d := 1) one_pos
  have hp : IsBoundedACClass 2 3 1 p :=
    ⟨hp₀.isProbabilityDensity, hp₀.ae_lt, hp₀.integrable_moment,
      lt_trans hp₀.integral_moment_lt (by norm_num)⟩
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hq_dens := isProbabilityDensity_multivariateGaussianPDFReal m₁ hQ
  have hq_lt : ∀ᵐ y : EuclideanSpace ℝ (Fin 1), q y < 1 := by
    refine ae_of_all _ fun y ↦ ?_
    dsimp only [q]
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    have hdet : (1 : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := Matrix.det_one
    have hquad : 0 ≤ ⟪y - m₁, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (y - m₁)⟫ := by
      simp
    have hexp : Real.exp (-⟪y - m₁, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (y - m₁)⟫ / 2) ≤
        1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2pi_lt : (2 * π) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) < 1 := by
      have h2pi : 1 < 2 * π := by linarith [Real.two_le_pi]
      exact Real.rpow_lt_one_of_one_lt_of_neg h2pi (by norm_num)
    rw [hdet, Real.one_rpow, mul_one]
    exact (mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hexp).trans_lt h2pi_lt
  have hlaw : multivariateGaussian m₁ 1 =
      volume.withDensity fun x ↦ ENNReal.ofReal (q x) := by
    rw [multivariateGaussian_eq_withDensity hQ m₁, multivariateGaussianPDF_def]
  have hmem2 : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
      (multivariateGaussian m₁ 1) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
  rw [hlaw, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_multivariateGaussianPDFReal m₁ 1).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m₁ 1))] at hmem2
  have hsum_eq : ∀ y : EuclideanSpace ℝ (Fin 1),
      (∑ i : Fin 1, |y i| ^ (2 : ℝ)) * q y = q y • ‖y‖ ^ 2 := fun y ↦ by
    have hnorm : ∑ i : Fin 1, |y i| ^ (2 : ℝ) = ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs]
    rw [hnorm, smul_eq_mul, mul_comm]
  have hmom_int : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (∑ i : Fin 1, |y i| ^ (2 : ℝ)) * q y) volume :=
    hmem2.congr (ae_of_all _ fun y ↦ (hsum_eq y).symm)
  have hmom_val : ∫ y : EuclideanSpace ℝ (Fin 1),
      (∑ i : Fin 1, |y i| ^ (2 : ℝ)) * q y = (5 / 4 : ℝ) := by
    simp_rw [hsum_eq]
    rw [← TauCeti.Probability.integral_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal m₁ 1).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg m₁ 1)), ← hlaw]
    have hcoord := integral_inner_toEuclideanLin_sub_eq_trace_add
      (P := multivariateGaussian m₁ 1) IsGaussian.memLp_two_id Matrix.isHermitian_one 0
    have hid_quad : ∀ y : EuclideanSpace ℝ (Fin 1),
        ⟪y - 0, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (y - 0)⟫ = ‖y‖ ^ 2 := fun y ↦ by
      simp [sq]
    simp_rw [hid_quad] at hcoord
    rw [hcoord, integral_id_multivariateGaussian, covMatrix_multivariateGaussian m₁ hQ.posSemidef,
      Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
    have hm_norm : ‖m₁‖ ^ 2 = 4⁻¹ := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [m₁]; norm_num
    rw [hm_norm]
    norm_num
  have hne : p ≠ q := fun heq ↦ by
    have h0 := congrFun heq 0
    dsimp only [p, q] at h0
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def] at h0
    have hpos : (0 : ℝ) < (2 * π) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).det ^ (-(1 : ℝ) / 2) := by
      rw [Matrix.det_one, Real.one_rpow, mul_one]
      positivity
    have h1 : Real.exp (-⟪0 - 0, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (0 - 0)⟫ / 2) =
        Real.exp (-⟪0 - m₁, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (0 - m₁)⟫ / 2) :=
      mul_left_cancel₀ hpos.ne' h0
    have h2 := Real.exp_injective h1
    have hquad_m₁ : ⟪0 - m₁, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (0 - m₁)⟫ = 4⁻¹ := by
      simp only [zero_sub, inv_one, Matrix.toLpLin_one, LinearMap.id_coe, id_eq,
        inner_self_eq_norm_sq_to_K, norm_neg, RCLike.ofReal_real_eq_id]
      rw [PiLp.norm_sq_eq_of_L2]
      simp [m₁]; norm_num
    rw [sub_self, map_zero, inner_zero_right, neg_zero, zero_div, hquad_m₁] at h2
    norm_num at h2
  exact ⟨p, q, hne, hp, ⟨hq_dens, hq_lt, hmom_int, by linarith⟩⟩

/-- Negative witness: the 1D Cauchy density `y ↦ (π * (1 + (y 0) ^ 2))⁻¹` on
`EuclideanSpace ℝ (Fin 1)` is a bounded Lebesgue probability density (`< 1` everywhere), yet fails
`IsBoundedACClass 2 ν m` for every `ν` and `m` because its second moment is infinite. -/
theorem not_isBoundedACClass_cauchy (ν m : ℝ) :
    let cauchy : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (π * (1 + (y 0) ^ 2))⁻¹
    IsProbabilityDensity cauchy ∧ (∀ y, cauchy y < 1) ∧ ¬ IsBoundedACClass 2 ν m cauchy := by
  intro cauchy
  have h1d := isProbabilityDensity_cauchy_not_hasFiniteSecondMoment
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := realToEuclideanFin1
  have hmp := e.measurePreserving
  have hemb := e.toHomeomorph.measurableEmbedding
  have hcauchy_norm : ∀ y : EuclideanSpace ℝ (Fin 1), cauchy y = (π * (1 + ‖y‖ ^ 2))⁻¹ := by
    intro y
    have hy : ‖y‖ ^ 2 = (y 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    dsimp only [cauchy]
    rw [hy]
  have hcomp : cauchy ∘ e = fun t : ℝ ↦ (π * (1 + t ^ 2))⁻¹ := by
    funext t
    rw [Function.comp_apply, hcauchy_norm (e t), e.norm_map, Real.norm_eq_abs, sq_abs]
  have hcauchy_dens : IsProbabilityDensity cauchy := by
    refine ⟨fun _ ↦ by positivity, ?_, ?_⟩
    · rw [← hmp.integrable_comp_emb hemb, hcomp]
      exact h1d.1.integrable
    · rw [← hmp.integral_comp hemb cauchy]
      change ∫ x, (cauchy ∘ e) x ∂volume = 1
      rw [hcomp]
      exact h1d.1.integral_eq_one
  have hcauchy_lt : ∀ y, cauchy y < 1 := fun y ↦ by
    dsimp only [cauchy]
    rw [inv_lt_one_iff₀]
    right
    nlinarith [Real.two_le_pi, sq_nonneg (y 0)]
  refine ⟨hcauchy_dens, hcauchy_lt, fun hmem ↦ h1d.2 ?_⟩
  refine ⟨h1d.1, ?_⟩
  have hmom := hmem.integrable_moment
  have hsum_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (∑ i : Fin 1, |y i| ^ (2 : ℝ)) * cauchy y) =
      fun y ↦ ‖y‖ ^ 2 * cauchy y := funext fun y ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs]
  rw [hsum_eq, ← hmp.integrable_comp_emb hemb] at hmom
  refine hmom.congr (ae_of_all _ fun t ↦ ?_)
  simp only [Function.comp_apply, e.norm_map, Real.norm_eq_abs, sq_abs]
  have hct := congrFun hcomp t
  simp only [Function.comp_apply] at hct
  rw [hct]

end Witnesses

end PaperLib.InformationTheory
