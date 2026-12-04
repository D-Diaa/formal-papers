module

public import PaperLib.Probability.PointProcess.SecondOrderPoincare

import PaperLib.Probability.PointProcess.MehlerInverse
import PaperLib.Probability.PointProcess.SkorokhodIsometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Poisson Skorokhod Domain Existence and Second-Order Rate Bounds

Domain membership criteria for the adjoint Skorokhod divergence `InPoissonDivDomain` on Poisson
configuration spaces `(Measure X, Λ.poissonLaw)` of a sigma-finite intensity measure
`Λ : Measure X`, proved under standard Lean axioms.

## Main definitions

This module introduces no new definitions; it operates on `ProbabilityTheory.InPoissonSobolev`,
`ProbabilityTheory.InPoissonDivDomain`, `ProbabilityTheory.HasPoissonSkorokhodDiv`, and
`ProbabilityTheory.poissonSecondOrderA1ENN`–`poissonSecondOrderA5ENN`.

## Main results

* `PaperLib.ProbabilityTheory.inPoissonDivDomain_of_secondOrderPoincare_ne_top`:
  proves under standard Lean axioms (Lachièze-Rey, Peccati, and Yang 2022, Theorem 1.15) that
  `u_F(x, μ) = D_x F(μ) |D_x L⁻¹ F(μ)|` belongs to `InPoissonDivDomain Λ` whenever
  `F ∈ InPoissonSobolev Λ` is centered with finite second-order Poincaré functionals `A₃, A₄, A₅`.
* `PaperLib.ProbabilityTheory.exists_poissonSecondOrder_rate_bounds`:
  combines existence of the Skorokhod divergence `K` with `L²` Stein-weight and divergence bounds
  and the uniform Kolmogorov normal approximation bound.
* `PaperLib.ProbabilityTheory.hasPoissonSkorokhodDiv_zero`,
  `PaperLib.ProbabilityTheory.inPoissonDivDomain_zero`,
  `PaperLib.ProbabilityTheory.inPoissonDivDomain_fst`,
  `PaperLib.ProbabilityTheory.hasPoissonSkorokhodDiv_const_mul`,
  `PaperLib.ProbabilityTheory.inPoissonDivDomain_const_mul`,
  `PaperLib.ProbabilityTheory.hasPoissonSkorokhodDiv_add`,
  `PaperLib.ProbabilityTheory.inPoissonDivDomain_add`,
  `PaperLib.ProbabilityTheory.hasPoissonSkorokhodDiv_integral_sub`,
  `PaperLib.ProbabilityTheory.inPoissonDivDomain_integral_sub`:
  vector-space closure and first-chaos evaluation theorems under standard Lean axioms.

## References

* R. Lachièze-Rey, G. Peccati, and X. Yang, *Quantitative Voronoi percolation*,
  Ann. Appl. Probab. 32(4), 3085–3145 (2022), Theorem 1.15.
* G. Last, G. Peccati, and M. Schulte, *Normal approximation on Poisson spaces: Mehler's formula,
  second order Poincaré inequalities and stabilization*, Probab. Theory Related Fields 165,
  667–723 (2016), Theorem 1.2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Skorokhod Domain Existence and Second-Order Rate Bounds -/

section SecondOrderDomain

private lemma lintegral_pow_four_eq_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (hg : Measurable g) :
    ∫⁻ ω, ENNReal.ofReal (g ω ^ 4) ∂P = eLpNorm g 4 P ^ (4 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.rpow_one]
  refine lintegral_congr fun ω ↦ ?_
  have hpow : g ω ^ 4 = |g ω| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [hpow, ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

private lemma lintegral_sq_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ 2 * g ω ^ 2) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (f ω ^ 4) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ENNReal.ofReal (g ω ^ 4) ∂P) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq
    ((hf.pow_const 2).ennreal_ofReal.aemeasurable)
    ((hg.pow_const 2).ennreal_ofReal.aemeasurable)
  have hprod : (fun ω ↦ ENNReal.ofReal (f ω ^ 2 * g ω ^ 2)) =
      (fun ω ↦ ENNReal.ofReal (f ω ^ 2)) * (fun ω ↦ ENNReal.ofReal (g ω ^ 2)) := by
    ext ω; simp [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [hprod]
  refine hle.trans_eq ?_
  have hp2 : ∀ h : Ω → ℝ, (fun ω ↦ ENNReal.ofReal (h ω ^ 2) ^ (2 : ℝ)) =
      fun ω ↦ ENNReal.ofReal (h ω ^ 4) := fun h ↦ by
    ext ω; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
  rw [hp2 f, hp2 g]

/-- **Skorokhod domain existence for the Lachièze-Rey–Peccati–Yang integrand**
(Lachièze-Rey, Peccati, and Yang 2022, *Ann. Appl. Probab.* 32(4), 3085–3145, Theorem 1.15):
for any centered functional `F ∈ InPoissonSobolev Λ` on `Λ.poissonLaw` with finite second-order
Poincaré integrals `A₃ENN Λ F ≠ ⊤`, `A₄ENN Λ F ≠ ⊤`, and `A₅ENN Λ F ≠ ⊤`, the integrand
`(x, μ) ↦ D_x F(μ) |D_x L⁻¹ F(μ)|` belongs to `InPoissonDivDomain Λ`. -/
theorem inPoissonDivDomain_of_secondOrderPoincare_ne_top
    {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ)
    (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hA3 : poissonSecondOrderA3ENN Λ F ≠ ⊤)
    (hA4 : poissonSecondOrderA4ENN Λ F ≠ ⊤)
    (hA5 : poissonSecondOrderA5ENN Λ F ≠ ⊤) :
    InPoissonDivDomain Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) := by
  let P := Λ.poissonLaw
  let A : X → Measure X → ℝ := fun x μ ↦ addOneDiff F x μ
  let B : X → Measure X → ℝ := fun x μ ↦ addOneDiff (poissonPseudoInvOU Λ F) x μ
  let D2 : X × X → Measure X → ℝ := fun q μ ↦ addTwoDiff F q.1 q.2 μ
  let D2B : X × X → Measure X → ℝ := fun q μ ↦ addTwoDiff (poissonPseudoInvOU Λ F) q.1 q.2 μ
  let u : X × Measure X → ℝ := fun p ↦ A p.1 p.2 * |B p.1 p.2|
  let Du : X × X × Measure X → ℝ := fun q ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2
  have hAm : Measurable (Function.uncurry A) := Measurable.addOneDiff hF.measurable
  have hBm : Measurable (Function.uncurry B) :=
    Measurable.addOneDiff (measurable_poissonPseudoInvOU Λ F)
  have hD2m : Measurable (Function.uncurry D2) :=
    (Measurable.addTwoDiff hF.measurable).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hD2Bm : Measurable (Function.uncurry D2B) :=
    (Measurable.addTwoDiff (measurable_poissonPseudoInvOU Λ F)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hu_m : Measurable u := hAm.mul (continuous_abs.measurable.comp hBm)
  have hDu_m : Measurable Du := by
    simp only [Du, addOneDiff_apply]
    exact (hu_m.comp (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).add
      (Measure.measurable_dirac.comp (measurable_fst.comp measurable_snd))))).sub
      (hu_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have h_eLp_B := eLpNorm_addOneDiff_poissonPseudoInvOU_le hF hmean
    (p := 4) (by norm_num) ENNReal.ofNat_ne_top
  have h_D2_four_ae : ∀ᵐ q : X × X ∂(Λ.prod Λ), ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P < ⊤ := by
    have hlt : ∫⁻ q : X × X, ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P ∂(Λ.prod Λ) < ⊤ := by
      have h3lt : (3 : ℝ≥0∞) * ∫⁻ q : X × X, ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P ∂(Λ.prod Λ) <
          ⊤ := (poissonSecondOrderA5ENN_apply Λ F ▸ Ne.lt_top hA5)
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop] at h3lt
      simp at h3lt
    exact ae_lt_top' (((hD2m.pow_const 4).ennreal_ofReal.lintegral_prod_right').aemeasurable)
      hlt.ne
  have h_D2_int : ∀ᵐ q : X × X ∂(Λ.prod Λ), Integrable (D2 q) P := by
    filter_upwards [h_D2_four_ae] with q hq
    have hqm : Measurable (D2 q) := hD2m.comp (measurable_const.prodMk measurable_id)
    have hp4 : eLpNorm (D2 q) 4 P ^ (4 : ℝ) < ⊤ := by
      rwa [← lintegral_pow_four_eq_eLpNorm hqm]
    have hmem : MemLp (D2 q) 4 P := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hp4
    exact hmem.integrable (by norm_num)
  have h_eLp_D2B := eLpNorm_addTwoDiff_poissonPseudoInvOU_le hF hmean h_D2_int
    (p := 4) (by norm_num) ENNReal.ofNat_ne_top
  have h_B_pow4 : ∀ᵐ x ∂Λ,
      ∫⁻ μ, ENNReal.ofReal (B x μ ^ 4) ∂P ≤ ∫⁻ μ, ENNReal.ofReal (A x μ ^ 4) ∂P := by
    filter_upwards [h_eLp_B] with x hx
    have hBm_x : Measurable (B x) := hBm.comp (measurable_const.prodMk measurable_id)
    have hAm_x : Measurable (A x) := hAm.comp (measurable_const.prodMk measurable_id)
    have hB4 := lintegral_pow_four_eq_eLpNorm (P := P) hBm_x
    have hA4' := lintegral_pow_four_eq_eLpNorm (P := P) hAm_x
    dsimp only [A, B] at hB4 hA4' ⊢
    rw [hB4, hA4']
    exact ENNReal.rpow_le_rpow hx (by positivity)
  have h_D2B_pow4 : ∀ᵐ q : X × X ∂(Λ.prod Λ),
      ∫⁻ μ, ENNReal.ofReal (D2B q μ ^ 4) ∂P ≤ ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P := by
    filter_upwards [h_eLp_D2B] with q hq
    have hD2Bm_q : Measurable (D2B q) := hD2Bm.comp (measurable_const.prodMk measurable_id)
    have hD2m_q : Measurable (D2 q) := hD2m.comp (measurable_const.prodMk measurable_id)
    have hD2B4 := lintegral_pow_four_eq_eLpNorm (P := P) hD2Bm_q
    have hD24 := lintegral_pow_four_eq_eLpNorm (P := P) hD2m_q
    dsimp only [D2, D2B] at hD2B4 hD24 ⊢
    rw [hD2B4, hD24]
    have hle1 : ENNReal.ofReal (1 / 2) * eLpNorm (D2 q) 4 P ≤ 1 * eLpNorm (D2 q) 4 P :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr (by norm_num)) bot_le
    rw [one_mul] at hle1
    exact ENNReal.rpow_le_rpow (hq.trans hle1) (by positivity)
  have hu_sq_le : ∫⁻ p : X × Measure X, ENNReal.ofReal (u p ^ 2) ∂(Λ.prod P) ≤
      poissonSecondOrderA3ENN Λ F := by
    rw [lintegral_prod _ ((hu_m.pow_const 2).ennreal_ofReal.aemeasurable),
      poissonSecondOrderA3ENN_apply]
    refine lintegral_mono_ae ?_
    filter_upwards [h_B_pow4] with x hx
    calc ∫⁻ μ, ENNReal.ofReal (u (x, μ) ^ 2) ∂P
        = ∫⁻ μ, ENNReal.ofReal (A x μ ^ 2 * B x μ ^ 2) ∂P := by
          refine lintegral_congr fun μ ↦ ?_; dsimp only [u]; rw [mul_pow, sq_abs]
      _ ≤ (∫⁻ μ, ENNReal.ofReal (A x μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ μ, ENNReal.ofReal (B x μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
          lintegral_sq_mul_sq_le (hAm.comp (measurable_const.prodMk measurable_id))
            (hBm.comp (measurable_const.prodMk measurable_id))
      _ ≤ (∫⁻ μ, ENNReal.ofReal (A x μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ μ, ENNReal.ofReal (A x μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hx (by positivity)) bot_le
      _ = ∫⁻ μ, ENNReal.ofReal (A x μ ^ 4) ∂P := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  have hDu_sq_le : ∫⁻ q : X × X × Measure X, ENNReal.ofReal (Du q ^ 2) ∂(Λ.prod (Λ.prod P)) ≤
      poissonSecondOrderA4ENN Λ F + poissonSecondOrderA5ENN Λ F := by
    have h_B_fst : ∀ᵐ q : X × X ∂(Λ.prod Λ),
        ∫⁻ μ, ENNReal.ofReal (B q.1 μ ^ 4) ∂P ≤ ∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P :=
      Measure.quasiMeasurePreserving_fst.ae h_B_pow4
    have h_pt : ∀ (q : X × X) (μ : Measure X), Du (q.1, q.2, μ) ^ 2 ≤
        3 * (D2 q μ ^ 2 * B q.1 μ ^ 2 + A q.1 μ ^ 2 * D2B q μ ^ 2 +
          D2 q μ ^ 2 * D2B q μ ^ 2) := fun q μ ↦ by
      have hA_sh : A q.1 (μ + Measure.dirac q.2) = A q.1 μ + D2 q μ := by
        simp only [A, D2, addTwoDiff_apply, addOneDiff_apply]; ring
      have hB_sh : B q.1 (μ + Measure.dirac q.2) = B q.1 μ + D2B q μ := by
        simp only [B, D2B, addTwoDiff_apply, addOneDiff_apply]; ring
      have h_abs : |Du (q.1, q.2, μ)| ≤
          |D2 q μ| * |B q.1 μ| + |A q.1 μ| * |D2B q μ| + |D2 q μ| * |D2B q μ| := by
        have h_eq : Du (q.1, q.2, μ) =
            D2 q μ * |B q.1 μ + D2B q μ| + A q.1 μ * (|B q.1 μ + D2B q μ| - |B q.1 μ|) := by
          simp only [Du, u, addOneDiff_apply]; rw [hA_sh, hB_sh]; ring
        rw [h_eq]
        have h1 : |(D2 q μ * |B q.1 μ + D2B q μ|)| ≤
            |D2 q μ| * |B q.1 μ| + |D2 q μ| * |D2B q μ| := by
          rw [abs_mul, abs_abs]
          calc |D2 q μ| * |B q.1 μ + D2B q μ|
              ≤ |D2 q μ| * (|B q.1 μ| + |D2B q μ|) :=
                mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
            _ = |D2 q μ| * |B q.1 μ| + |D2 q μ| * |D2B q μ| := mul_add _ _ _
        have h2 : |(A q.1 μ * (|B q.1 μ + D2B q μ| - |B q.1 μ|))| ≤ |A q.1 μ| * |D2B q μ| := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hrev := abs_abs_sub_abs_le_abs_sub (B q.1 μ + D2B q μ) (B q.1 μ)
          simpa only [add_sub_cancel_left] using hrev
        linarith [abs_add_le (D2 q μ * |B q.1 μ + D2B q μ|)
          (A q.1 μ * (|B q.1 μ + D2B q μ| - |B q.1 μ|))]
      have hsq : Du (q.1, q.2, μ) ^ 2 ≤
          (|D2 q μ| * |B q.1 μ| + |A q.1 μ| * |D2B q μ| + |D2 q μ| * |D2B q μ|) ^ 2 := by
        rw [← sq_abs (Du (q.1, q.2, μ))]
        exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
      have h3 : (|D2 q μ| * |B q.1 μ| + |A q.1 μ| * |D2B q μ| + |D2 q μ| * |D2B q μ|) ^ 2 ≤
          3 * ((|D2 q μ| * |B q.1 μ|) ^ 2 + (|A q.1 μ| * |D2B q μ|) ^ 2 +
            (|D2 q μ| * |D2B q μ|) ^ 2) := by
        nlinarith [sq_nonneg (|D2 q μ| * |B q.1 μ| - |A q.1 μ| * |D2B q μ|),
          sq_nonneg (|A q.1 μ| * |D2B q μ| - |D2 q μ| * |D2B q μ|),
          sq_nonneg (|D2 q μ| * |D2B q μ| - |D2 q μ| * |B q.1 μ|)]
      have hrw : (|D2 q μ| * |B q.1 μ|) ^ 2 + (|A q.1 μ| * |D2B q μ|) ^ 2 +
            (|D2 q μ| * |D2B q μ|) ^ 2 =
          D2 q μ ^ 2 * B q.1 μ ^ 2 + A q.1 μ ^ 2 * D2B q μ ^ 2 + D2 q μ ^ 2 * D2B q μ ^ 2 := by
        simp only [mul_pow, sq_abs]
      linarith
    have h_fiber : ∀ᵐ q : X × X ∂(Λ.prod Λ),
        ∫⁻ μ, ENNReal.ofReal (Du (q.1, q.2, μ) ^ 2) ∂P ≤
          6 * (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
              (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) +
            3 * ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P := by
      filter_upwards [h_B_fst, h_D2B_pow4] with q hB_le hD2B_le
      have hAm_q : Measurable (A q.1) := hAm.comp (measurable_const.prodMk measurable_id)
      have hBm_q : Measurable (B q.1) := hBm.comp (measurable_const.prodMk measurable_id)
      have hD2m_q : Measurable (D2 q) := hD2m.comp (measurable_const.prodMk measurable_id)
      have hD2Bm_q : Measurable (D2B q) := hD2Bm.comp (measurable_const.prodMk measurable_id)
      have hm1 : Measurable fun μ ↦ ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) :=
        ((hD2m_q.pow_const 2).mul (hBm_q.pow_const 2)).ennreal_ofReal
      have hm2 : Measurable fun μ ↦ ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) :=
        ((hAm_q.pow_const 2).mul (hD2Bm_q.pow_const 2)).ennreal_ofReal
      have hm3 : Measurable fun μ ↦ ENNReal.ofReal (D2 q μ ^ 2 * D2B q μ ^ 2) :=
        ((hD2m_q.pow_const 2).mul (hD2Bm_q.pow_const 2)).ennreal_ofReal
      have hm12 : Measurable fun μ ↦
          ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) + ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) :=
        hm1.add hm2
      have hm123 : Measurable fun μ ↦
          ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) +
            ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) +
            ENNReal.ofReal (D2 q μ ^ 2 * D2B q μ ^ 2) := hm12.add hm3
      have h_le1 : ∫⁻ μ, ENNReal.ofReal (Du (q.1, q.2, μ) ^ 2) ∂P ≤
          3 * ((∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) ∂P) +
            (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) ∂P) +
            (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 2 * D2B q μ ^ 2) ∂P)) := by
        have h_sum_eq : (fun μ ↦ ENNReal.ofReal (3 * (D2 q μ ^ 2 * B q.1 μ ^ 2 +
            A q.1 μ ^ 2 * D2B q μ ^ 2 + D2 q μ ^ 2 * D2B q μ ^ 2))) =
            fun μ ↦ 3 * (ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) +
              ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) +
              ENNReal.ofReal (D2 q μ ^ 2 * D2B q μ ^ 2)) := by
          ext μ
          rw [ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_add (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
            ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          norm_num
        refine (lintegral_mono fun μ ↦ ENNReal.ofReal_le_ofReal (h_pt q μ)).trans ?_
        rw [h_sum_eq, lintegral_const_mul (3 : ℝ≥0∞) hm123, lintegral_add_left hm12,
          lintegral_add_left hm1]
      have h_t1 : ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) ∂P ≤
          (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) := by
        refine (lintegral_sq_mul_sq_le hD2m_q hBm_q).trans ?_
        rw [mul_comm ((∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ))]
        exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hB_le (by positivity)) bot_le
      have h_t2 : ∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) ∂P ≤
          (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
        (lintegral_sq_mul_sq_le hAm_q hD2Bm_q).trans
          (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hD2B_le (by positivity)) bot_le)
      have h_t3 : ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 2 * D2B q μ ^ 2) ∂P ≤
          ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P := by
        refine (lintegral_sq_mul_sq_le hD2m_q hD2Bm_q).trans ?_
        calc (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
              (∫⁻ μ, ENNReal.ofReal (D2B q μ ^ 4) ∂P) ^ (1 / 2 : ℝ)
            ≤ (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hD2B_le (by positivity)) bot_le
          _ = ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
                show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
      calc ∫⁻ μ, ENNReal.ofReal (Du (q.1, q.2, μ) ^ 2) ∂P
          ≤ 3 * ((∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) +
              (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) +
              ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) :=
            h_le1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h_t1 h_t2) h_t3) bot_le)
        _ = 6 * (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) +
              3 * ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P := by ring
    have h_ton_q : ∫⁻ q : X × X × Measure X, ENNReal.ofReal (Du q ^ 2) ∂(Λ.prod (Λ.prod P)) =
        ∫⁻ q : X × X, ∫⁻ μ, ENNReal.ofReal (Du (q.1, q.2, μ) ^ 2) ∂P ∂(Λ.prod Λ) := by
      have hm_d : Measurable fun q : X × X × Measure X ↦ ENNReal.ofReal (Du q ^ 2) :=
        (hDu_m.pow_const 2).ennreal_ofReal
      have hm_r : Measurable fun r : X × X ↦ ∫⁻ μ, ENNReal.ofReal (Du (r.1, r.2, μ) ^ 2) ∂P :=
        (hm_d.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
      rw [lintegral_prod _ hm_d.aemeasurable, lintegral_prod _ hm_r.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      exact lintegral_prod _ (hm_d.comp (measurable_const.prodMk measurable_id)).aemeasurable
    calc ∫⁻ q : X × X × Measure X, ENNReal.ofReal (Du q ^ 2) ∂(Λ.prod (Λ.prod P))
        = ∫⁻ q : X × X, ∫⁻ μ, ENNReal.ofReal (Du (q.1, q.2, μ) ^ 2) ∂P ∂(Λ.prod Λ) := h_ton_q
      _ ≤ ∫⁻ q : X × X, (6 * (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
              (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) +
            3 * ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ∂(Λ.prod Λ) :=
          lintegral_mono_ae h_fiber
      _ = poissonSecondOrderA4ENN Λ F + poissonSecondOrderA5ENN Λ F := by
          have hmA4 : Measurable fun q : X × X ↦
              (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
            ((((hAm.comp ((measurable_fst.comp measurable_fst).prodMk
              measurable_snd)).pow_const 4).ennreal_ofReal).lintegral_prod_right').pow_const _
          have hmD4 : Measurable fun q : X × X ↦ ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P :=
            ((hD2m.pow_const 4).ennreal_ofReal).lintegral_prod_right'
          have hmProd : Measurable fun q : X × X ↦
              (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
            hmA4.mul (hmD4.pow_const _)
          have hm_t1 : Measurable fun q : X × X ↦
              6 * (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
            (measurable_const.mul hmA4).mul (hmD4.pow_const _)
          rw [lintegral_add_left hm_t1]
          have h_c6 : ∫⁻ q : X × X, 6 * (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) ∂(Λ.prod Λ) =
              poissonSecondOrderA4ENN Λ F := by
            simp_rw [mul_assoc]
            rw [lintegral_const_mul (6 : ℝ≥0∞) hmProd, poissonSecondOrderA4ENN_apply]
          have h_c3 : ∫⁻ q : X × X, 3 * ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P ∂(Λ.prod Λ) =
              poissonSecondOrderA5ENN Λ F := by
            rw [lintegral_const_mul (3 : ℝ≥0∞) hmD4, poissonSecondOrderA5ENN_apply]
          rw [h_c6, h_c3]
  have hu_L2 : MemLp u 2 (Λ.prod P) := by
    rw [memLp_two_iff_integrable_sq hu_m.aestronglyMeasurable]
    refine ⟨(hu_m.pow_const 2).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _)] using
      hu_sq_le.trans_lt (Ne.lt_top hA3)
  have hDu_L2 : MemLp Du 2 (Λ.prod (Λ.prod P)) := by
    rw [memLp_two_iff_integrable_sq hDu_m.aestronglyMeasurable]
    refine ⟨(hDu_m.pow_const 2).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _)] using
      hDu_sq_le.trans_lt (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hA4, Ne.lt_top hA5⟩)
  exact inPoissonDivDomain_iff.mpr
    (hasPoissonSkorokhodDiv_of_inPoissonSobolev_param hu_m hu_L2 hDu_L2)

/-- **Combined second-order Poisson Poincaré existence and rate bounds**: under finiteness of all
five second-order Poincaré functionals `A₁ENN..A₅ENN`, there exists a Skorokhod divergence `K`
satisfying `L²` Stein-weight and divergence bounds together with the uniform Kolmogorov normal
approximation inequality. -/
theorem exists_poissonSecondOrder_rate_bounds
    {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ)
    (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1)
    (hA1 : poissonSecondOrderA1ENN Λ F ≠ ⊤)
    (hA2 : poissonSecondOrderA2ENN Λ F ≠ ⊤)
    (hA3 : poissonSecondOrderA3ENN Λ F ≠ ⊤)
    (hA4 : poissonSecondOrderA4ENN Λ F ≠ ⊤)
    (hA5 : poissonSecondOrderA5ENN Λ F ≠ ⊤) :
    ∃ K : Measure X → ℝ,
      HasPoissonSkorokhodDiv Λ
        (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K ∧
      MemLp (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw ∧
      Real.sqrt (∫ μ, (1 - poissonSteinWeight Λ F μ) ^ 2 ∂Λ.poissonLaw) ≤
        2 * Real.sqrt (poissonSecondOrderA1 Λ F) + Real.sqrt (poissonSecondOrderA2 Λ F) ∧
      Real.sqrt (∫ μ, K μ ^ 2 ∂Λ.poissonLaw) ≤
        Real.sqrt (poissonSecondOrderA3 Λ F) +
          Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F) ∧
      ∀ z : ℝ, |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
        2 * Real.sqrt (poissonSecondOrderA1 Λ F) + Real.sqrt (poissonSecondOrderA2 Λ F) +
          2 * (Real.sqrt (poissonSecondOrderA3 Λ F) +
            Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F)) := by
  have hdom := inPoissonDivDomain_of_secondOrderPoincare_ne_top Λ F hF hmean hA3 hA4 hA5
  obtain ⟨K, hdiv⟩ := inPoissonDivDomain_iff.mp hdom
  exact ⟨K, hdiv,
    memLp_one_sub_steinWeight_of_secondOrderPoincare_ne_top Λ F hF hmean hvar hA1 hA2,
    sqrt_integral_one_sub_steinWeight_sq_le_secondOrderPoincare Λ F hF hmean hvar hA1 hA2,
    sqrt_integral_skorokhodDiv_sq_le_secondOrderPoincare Λ F hF hmean hvar K hdiv hA3 hA4 hA5,
    fun z ↦ abs_measureReal_le_sub_cdf_le_secondOrderPoincare Λ F hF hmean hvar K hdiv
      hA1 hA2 hA3 hA4 hA5 z⟩

end SecondOrderDomain

/-! ### 2. Unconditional Skorokhod Domain Closure, Linear Evaluation, and Witness -/

section UnconditionalDomain

variable {X : Type*} [MeasurableSpace X]

/-- The zero integrand has zero Poisson Skorokhod divergence. -/
theorem hasPoissonSkorokhodDiv_zero (Λ : Measure X) [SigmaFinite Λ] :
    HasPoissonSkorokhodDiv Λ (0 : X × Measure X → ℝ) (0 : Measure X → ℝ) := by
  rw [hasPoissonSkorokhodDiv_iff]
  refine ⟨measurable_const, MemLp.zero, measurable_const, MemLp.zero, fun G _ ↦ ?_⟩
  simp

/-- The zero integrand belongs to `InPoissonDivDomain Λ`. -/
theorem inPoissonDivDomain_zero (Λ : Measure X) [SigmaFinite Λ] :
    InPoissonDivDomain Λ (0 : X × Measure X → ℝ) :=
  inPoissonDivDomain_iff.mpr ⟨0, hasPoissonSkorokhodDiv_zero Λ⟩

/-- Every deterministic integrand `(x, μ) ↦ g x` with `g ∈ L¹(Λ) ∩ L²(Λ)` belongs to
`InPoissonDivDomain Λ`. -/
theorem inPoissonDivDomain_fst (Λ : Measure X) [SigmaFinite Λ] {g : X → ℝ} (hg : Measurable g)
    (hgi : Integrable g Λ) (hg2 : MemLp g 2 Λ) :
    InPoissonDivDomain Λ (fun p : X × Measure X ↦ g p.1) :=
  inPoissonDivDomain_iff.mpr
    ⟨fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ, hasPoissonSkorokhodDiv_fst hg hgi hg2⟩

/-- Scalar multiplication closure for `HasPoissonSkorokhodDiv`. -/
theorem hasPoissonSkorokhodDiv_const_mul {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K : Measure X → ℝ} (h : HasPoissonSkorokhodDiv Λ u K) (c : ℝ) :
    HasPoissonSkorokhodDiv Λ (fun p ↦ c * u p) (fun μ ↦ c * K μ) := by
  have h' := hasPoissonSkorokhodDiv_iff.mp h
  rw [hasPoissonSkorokhodDiv_iff]
  refine ⟨h'.1.const_mul c, h'.2.1.const_mul c, h'.2.2.1.const_mul c, h'.2.2.2.1.const_mul c, ?_⟩
  intro G hG
  have h1 : (fun p : X × Measure X ↦ addOneDiff G p.1 p.2 * (c * u p)) =
      fun p ↦ c * (addOneDiff G p.1 p.2 * u p) := funext fun _ ↦ by ring
  have h2 : (fun μ : Measure X ↦ G μ * (c * K μ)) =
      fun μ ↦ c * (G μ * K μ) := funext fun _ ↦ by ring
  rw [h1, h2, integral_const_mul, integral_const_mul, h'.2.2.2.2 G hG]

/-- Scalar multiplication closure for `InPoissonDivDomain`. -/
theorem inPoissonDivDomain_const_mul {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} (h : InPoissonDivDomain Λ u) (c : ℝ) :
    InPoissonDivDomain Λ (fun p ↦ c * u p) := by
  obtain ⟨K, hK⟩ := inPoissonDivDomain_iff.mp h
  exact inPoissonDivDomain_iff.mpr ⟨fun μ ↦ c * K μ, hasPoissonSkorokhodDiv_const_mul hK c⟩

/-- Additive closure for `HasPoissonSkorokhodDiv`. -/
theorem hasPoissonSkorokhodDiv_add {Λ : Measure X} [SigmaFinite Λ]
    {u v : X × Measure X → ℝ} {K L : Measure X → ℝ}
    (hu : HasPoissonSkorokhodDiv Λ u K) (hv : HasPoissonSkorokhodDiv Λ v L) :
    HasPoissonSkorokhodDiv Λ (fun p ↦ u p + v p) (fun μ ↦ K μ + L μ) := by
  have hu' := hasPoissonSkorokhodDiv_iff.mp hu
  have hv' := hasPoissonSkorokhodDiv_iff.mp hv
  rw [hasPoissonSkorokhodDiv_iff]
  refine ⟨hu'.1.add hv'.1, hu'.2.1.add hv'.2.1, hu'.2.2.1.add hv'.2.2.1,
    hu'.2.2.2.1.add hv'.2.2.2.1, ?_⟩
  intro G hG
  have hi_u : Integrable (fun p : X × Measure X ↦ addOneDiff G p.1 p.2 * u p)
      (Λ.prod Λ.poissonLaw) := hG.memLp_addOneDiff.integrable_mul hu'.2.1
  have hi_v : Integrable (fun p : X × Measure X ↦ addOneDiff G p.1 p.2 * v p)
      (Λ.prod Λ.poissonLaw) := hG.memLp_addOneDiff.integrable_mul hv'.2.1
  have hi_K : Integrable (fun μ ↦ G μ * K μ) Λ.poissonLaw :=
    hG.memLp.integrable_mul hu'.2.2.2.1
  have hi_L : Integrable (fun μ ↦ G μ * L μ) Λ.poissonLaw :=
    hG.memLp.integrable_mul hv'.2.2.2.1
  have h1 : (fun p : X × Measure X ↦ addOneDiff G p.1 p.2 * (u p + v p)) =
      fun p ↦ addOneDiff G p.1 p.2 * u p + addOneDiff G p.1 p.2 * v p :=
    funext fun _ ↦ mul_add _ _ _
  have h2 : (fun μ ↦ G μ * (K μ + L μ)) = fun μ ↦ G μ * K μ + G μ * L μ :=
    funext fun _ ↦ mul_add _ _ _
  rw [h1, h2, integral_add hi_u hi_v, integral_add hi_K hi_L, hu'.2.2.2.2 G hG, hv'.2.2.2.2 G hG]

/-- Additive closure for `InPoissonDivDomain`. -/
theorem inPoissonDivDomain_add {Λ : Measure X} [SigmaFinite Λ]
    {u v : X × Measure X → ℝ} (hu : InPoissonDivDomain Λ u) (hv : InPoissonDivDomain Λ v) :
    InPoissonDivDomain Λ (fun p ↦ u p + v p) := by
  obtain ⟨K, hK⟩ := inPoissonDivDomain_iff.mp hu
  obtain ⟨L, hL⟩ := inPoissonDivDomain_iff.mp hv
  exact inPoissonDivDomain_iff.mpr ⟨fun μ ↦ K μ + L μ, hasPoissonSkorokhodDiv_add hK hL⟩

/-- Explicit Skorokhod divergence of `u_F(x, μ) = D_x F(μ) |D_x L⁻¹ F(μ)|` for centered linear
functionals `F μ = (∫ x, g x ∂μ) - ∫ x, g x ∂Λ` when `g ∈ L¹ ∩ L²` and `g * |g| ∈ L¹ ∩ L²`. -/
theorem hasPoissonSkorokhodDiv_integral_sub (Λ : Measure X) [SigmaFinite Λ] {g : X → ℝ}
    (hg : Measurable g) (hgi : Integrable g Λ) (hg2 : MemLp g 2 Λ)
    (habs1 : Integrable (fun x ↦ g x * |g x|) Λ)
    (habs2 : MemLp (fun x ↦ g x * |g x|) 2 Λ) :
    let F : Measure X → ℝ := fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ
    HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|)
      (fun μ ↦ (∫ x, g x * |g x| ∂μ) - ∫ x, g x * |g x| ∂Λ) := by
  intro F
  have hhm : Measurable (fun x ↦ g x * |g x|) := hg.mul (continuous_abs.measurable.comp hg)
  have hfst := hasPoissonSkorokhodDiv_fst hhm habs1 habs2
  have hsob := inPoissonSobolev_integral_sub (Λ := Λ) hg hgi hg2
  have hou := poissonPseudoInvOU_integral_sub_ae_eq (Λ := Λ) hg hgi hg2
  have hu_ae : (fun p : X × Measure X ↦ g p.1 * |g p.1|) =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2| := by
    filter_upwards [hsob.2, hou.2] with p hp1 hp2
    dsimp only [F] at hp1 hp2 ⊢
    rw [hp1, hp2, abs_neg]
  have hFm : Measurable F := (measurable_integral_measure hg).sub measurable_const
  have hu_meas : Measurable (fun p : X × Measure X ↦
      addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) :=
    (Measurable.addOneDiff hFm).mul
      (continuous_abs.measurable.comp (Measurable.addOneDiff (measurable_poissonPseudoInvOU Λ F)))
  exact hfst.congr_u hu_meas hu_ae

/-- Unconditional Skorokhod domain membership of `u_F(x, μ) = D_x F(μ) |D_x L⁻¹ F(μ)|` for
centered linear functionals `F μ = (∫ x, g x ∂μ) - ∫ x, g x ∂Λ` under `g, g * |g| ∈ L¹ ∩ L²`. -/
theorem inPoissonDivDomain_integral_sub (Λ : Measure X) [SigmaFinite Λ] {g : X → ℝ}
    (hg : Measurable g) (hgi : Integrable g Λ) (hg2 : MemLp g 2 Λ)
    (habs1 : Integrable (fun x ↦ g x * |g x|) Λ)
    (habs2 : MemLp (fun x ↦ g x * |g x|) 2 Λ) :
    let F : Measure X → ℝ := fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ
    InPoissonDivDomain Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) :=
  inPoissonDivDomain_iff.mpr ⟨_, hasPoissonSkorokhodDiv_integral_sub Λ hg hgi hg2 habs1 habs2⟩

/-- **Unconditional unit-rate `[0, 1]` Skorokhod domain witness under standard Lean axioms**:
for `Λ = volume.restrict (Icc 0 1)` and `F μ = (∫ x, (Icc 0 1).indicator 1 x ∂μ) - 1`,
`u_F(x, μ) = D_x F(μ) |D_x L⁻¹ F(μ)|` belongs unconditionally to `InPoissonDivDomain Λ` with
exact integrals `A₃ENN = 1` and `A₄ENN = A₅ENN = 0`. -/
private theorem exists_poisson_skorokhodDomain_unit_witness_real :
    let Λ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator 1
    let F : Measure ℝ → ℝ := fun μ ↦ (∫ x, g x ∂μ) - 1
    InPoissonSobolev Λ F ∧ ∫ μ, F μ ∂Λ.poissonLaw = 0 ∧ Var[F; Λ.poissonLaw] = 1 ∧
      poissonSecondOrderA3ENN Λ F = 1 ∧ poissonSecondOrderA4ENN Λ F = 0 ∧
      poissonSecondOrderA5ENN Λ F = 0 ∧
      InPoissonDivDomain Λ
        (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) := by
  intro Λ g F
  obtain ⟨hF, hmean, hvar, _, _, _, hA3, hA4, hA5, _, _, _, _, _, hdiv, _, _, _, _⟩ :=
    exists_poisson_secondOrderPoincare_unit_witness_real
  exact ⟨hF, hmean, hvar, hA3, hA4, hA5, inPoissonDivDomain_iff.mpr ⟨F, hdiv⟩⟩

end UnconditionalDomain

end PaperLib.ProbabilityTheory
