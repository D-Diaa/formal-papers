module

public import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Adams
import TauCeti.Analysis.Sobolev.Poincare.Potential
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Domain BMO, Domain Morrey Equivalence, and Morrey–Sobolev Embeddings on Balls

This module develops reusable domain-BMO and Morrey–Sobolev embedding theory on open sets and
Euclidean balls:

1. **Domain BMO seminorms** (`TauCeti.PDE.domainBmoSeminorm`,
   `TauCeti.PDE.domainBmoInfSeminorm`): mean oscillation and infimal constant oscillation over
   intersections `Ω ∩ ball y r` centered at `y ∈ Ω`, with equivalence up to factor `2`,
   `L^∞` domination, homogeneity, subadditivity, a.e. congruence, and stability under `L¹(Ω)`
   limits.
2. **Domain Morrey equivalence and Fatou's lemma**: equivalence between the intrinsic `y ∈ Ω`
   open-ball Morrey supremum and `MeasureTheory.eMorreySeminorm (μ.restrict Ω)` up to the explicit
   factor `3 ^ ((finrank ℝ E - β) / p)`, plus Fatou's lemma for `eMorreySeminorm` under a.e.
   convergence.
3. **Borderline Morrey-gradient → BMO embedding on a ball** (`β = 2`, `n ≥ 2`): uniform bound
   `domainBmoSeminorm volume (ball x₀ R) u ≤ C * ‖Du‖_{ℳ^{2, n - 2}(ball x₀ R)}`.
4. **Adams–Morrey–Sobolev embedding on a ball** (`2 < β < n`, `q = 2β / (β - 2)`): uniform
   embedding of `u - ⨍_{ball x₀ R} u` and `u` from `W^{1,(2,n-β)}` into `ℳ^{q, n - β}(ball x₀ R)`.
5. **Non-vacuity witnesses**: linear coordinate witness on `ball 0 1` with positive finite
   domain-BMO and gradient-Morrey seminorms.

## Main declarations

* `TauCeti.PDE.domainBmoSeminorm`, `TauCeti.PDE.domainBmoInfSeminorm`: domain BMO seminorms and
  their algebraic, order, and `L¹`-limit API.
* `MeasureTheory.iSup_inter_ball_le_eMorreySeminorm_restrict`,
  `MeasureTheory.eMorreySeminorm_restrict_le_mul_iSup_inter_ball`: domain open-ball Morrey norm
  comparison with `eMorreySeminorm (μ.restrict Ω)`.
* `MeasureTheory.eMorreySeminorm_le_of_ae_tendsto`,
  `MeasureTheory.eMorreySeminorm_restrict_le_of_ae_tendsto`: Fatou's lemma for Morrey seminorms.
* `TauCeti.PDE.exists_domainBmoSeminorm_ball_le_eMorreySeminorm_fderiv`: borderline `β = 2`
  Morrey-gradient to domain-BMO embedding on balls.
* `TauCeti.PDE.exists_eMorreySeminorm_ball_sub_average_le_eMorreySeminorm_fderiv`,
  `TauCeti.PDE.exists_eMorreySeminorm_ball_le_eMorreySeminorm_fderiv_add_L1`: Adams–Morrey–Sobolev
  embeddings on balls for `2 < β < n`.
* `TauCeti.PDE.domainBmoSeminorm_ball_inner_pos_and_lt_top`: non-vacuity witness on `ball 0 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. Domain BMO Seminorms (`TauCeti.PDE`) -/

namespace TauCeti.PDE

section DomainBMO

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
  {u v : E → ℝ} {C : ℝ≥0∞} {y : E} {r : ℝ}

/-- The **domain BMO seminorm** of `u : E → ℝ` on `Ω` with respect to `μ`: the supremum over
balls `ball y r` centered at `y ∈ Ω` (`r > 0`) of
`⨍⁻ x in Ω ∩ ball y r, ‖u x - ⨍ z in Ω ∩ ball y r, u z ∂μ‖ₑ ∂μ`. -/
def domainBmoSeminorm (μ : Measure E) (Ω : Set E) (u : E → ℝ) : ℝ≥0∞ :=
  ⨆ (y : E) (_ : y ∈ Ω) (r : ℝ) (_ : 0 < r),
    ⨍⁻ x in Ω ∩ ball y r, ‖u x - ⨍ z in Ω ∩ ball y r, u z ∂μ‖ₑ ∂μ

/-- The **infimal domain BMO seminorm** of `u : E → ℝ` on `Ω` with respect to `μ`: the supremum
over balls `ball y r` centered at `y ∈ Ω` (`r > 0`) of
`⨅ c : ℝ, ⨍⁻ x in Ω ∩ ball y r, ‖u x - c‖ₑ ∂μ`. -/
def domainBmoInfSeminorm (μ : Measure E) (Ω : Set E) (u : E → ℝ) : ℝ≥0∞ :=
  ⨆ (y : E) (_ : y ∈ Ω) (r : ℝ) (_ : 0 < r),
    ⨅ c : ℝ, ⨍⁻ x in Ω ∩ ball y r, ‖u x - c‖ₑ ∂μ

theorem domainBmoSeminorm_def (μ : Measure E) (Ω : Set E) (u : E → ℝ) :
    domainBmoSeminorm μ Ω u =
      ⨆ (y : E) (_ : y ∈ Ω) (r : ℝ) (_ : 0 < r),
        ⨍⁻ x in Ω ∩ ball y r, ‖u x - ⨍ z in Ω ∩ ball y r, u z ∂μ‖ₑ ∂μ := rfl

theorem domainBmoInfSeminorm_def (μ : Measure E) (Ω : Set E) (u : E → ℝ) :
    domainBmoInfSeminorm μ Ω u =
      ⨆ (y : E) (_ : y ∈ Ω) (r : ℝ) (_ : 0 < r),
        ⨅ c : ℝ, ⨍⁻ x in Ω ∩ ball y r, ‖u x - c‖ₑ ∂μ := rfl

/-- The mean oscillation of `u` on `Ω ∩ ball y r` (`y ∈ Ω`, `r > 0`) is at most
`domainBmoSeminorm μ Ω u`. -/
theorem setLAverage_enorm_sub_setAverage_le_domainBmoSeminorm (hy : y ∈ Ω) (hr : 0 < r) :
    ⨍⁻ x in Ω ∩ ball y r, ‖u x - ⨍ z in Ω ∩ ball y r, u z ∂μ‖ₑ ∂μ ≤
      domainBmoSeminorm μ Ω u :=
  le_iSup₂_of_le y hy (le_iSup₂_of_le r hr le_rfl)

theorem domainBmoSeminorm_le_iff :
    domainBmoSeminorm μ Ω u ≤ C ↔
      ∀ y ∈ Ω, ∀ r : ℝ, 0 < r →
        ⨍⁻ x in Ω ∩ ball y r, ‖u x - ⨍ z in Ω ∩ ball y r, u z ∂μ‖ₑ ∂μ ≤ C := by
  simp only [domainBmoSeminorm_def, iSup_le_iff]

theorem domainBmoInfSeminorm_le_iff :
    domainBmoInfSeminorm μ Ω u ≤ C ↔
      ∀ y ∈ Ω, ∀ r : ℝ, 0 < r →
        (⨅ c : ℝ, ⨍⁻ x in Ω ∩ ball y r, ‖u x - c‖ₑ ∂μ) ≤ C := by
  simp only [domainBmoInfSeminorm_def, iSup_le_iff]

/-- The infimal domain BMO seminorm is at most the average-centered domain BMO seminorm. -/
theorem domainBmoInfSeminorm_le_domainBmoSeminorm (μ : Measure E) (Ω : Set E) (u : E → ℝ) :
    domainBmoInfSeminorm μ Ω u ≤ domainBmoSeminorm μ Ω u :=
  domainBmoInfSeminorm_le_iff.mpr fun y hy r hr ↦
    (iInf_le _ (⨍ z in Ω ∩ ball y r, u z ∂μ)).trans
      (setLAverage_enorm_sub_setAverage_le_domainBmoSeminorm hy hr)

/-- The domain BMO seminorm is at most twice the infimal domain BMO seminorm for every
`μ.restrict Ω`-a.e. strongly measurable function `u`. -/
theorem domainBmoSeminorm_le_two_mul_domainBmoInfSeminorm
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    domainBmoSeminorm μ Ω u ≤ 2 * domainBmoInfSeminorm μ Ω u := by
  refine domainBmoSeminorm_le_iff.mpr fun y hy r hr ↦ ?_
  let S := Ω ∩ ball y r
  have hinf : (⨅ c : ℝ, ⨍⁻ x in S, ‖u x - c‖ₑ ∂μ) ≤ domainBmoInfSeminorm μ Ω u :=
    le_iSup₂_of_le y hy (le_iSup₂_of_le r hr le_rfl)
  rcases eq_or_ne (μ S) 0 with hS0 | hS0
  · simp [S, Measure.restrict_eq_zero.mpr hS0]
  rcases eq_or_ne (μ S) ∞ with hStop | hStop
  · simp [S, setLAverage_eq, hStop]
  have huS : AEStronglyMeasurable u (μ.restrict S) :=
    hu.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  by_cases hu_int : IntegrableOn u S μ
  · suffices h : ⨍⁻ x in S, ‖u x - ⨍ z in S, u z ∂μ‖ₑ ∂μ ≤
        2 * ⨅ c : ℝ, ⨍⁻ x in S, ‖u x - c‖ₑ ∂μ from
      h.trans (by gcongr)
    rw [mul_comm (2 : ℝ≥0∞), ← ENNReal.div_le_iff_le_mul (.inl two_ne_zero)
      (.inl ENNReal.ofNat_ne_top)]
    refine le_iInf fun c ↦ ENNReal.div_le_of_le_mul ?_
    rw [mul_comm]
    exact TauCeti.setLAverage_enorm_sub_setAverage_le hu_int c
  · have htop : (⨅ c : ℝ, ⨍⁻ x in S, ‖u x - c‖ₑ ∂μ) = ∞ := by
      simp [TauCeti.setLAverage_enorm_sub_const_eq_top huS hStop hu_int]
    have hinf_top : domainBmoInfSeminorm μ Ω u = ∞ := top_unique (htop ▸ hinf)
    rw [hinf_top, ENNReal.mul_top two_ne_zero]
    exact le_top

/-- Essentially bounded functions on `Ω` have finite domain BMO seminorm:
`domainBmoSeminorm μ Ω u ≤ 2 * eLpNorm u ⊤ (μ.restrict Ω)`. -/
theorem domainBmoSeminorm_le_two_mul_eLpNorm_top (μ : Measure E) (Ω : Set E) (u : E → ℝ) :
    domainBmoSeminorm μ Ω u ≤ 2 * eLpNorm u ⊤ (μ.restrict Ω) := by
  refine domainBmoSeminorm_le_iff.mpr fun y _ r _ ↦ ?_
  let S := Ω ∩ ball y r
  have hae : ∀ᵐ x ∂μ.restrict S, ‖u x‖ₑ ≤ eLpNorm u ⊤ (μ.restrict Ω) :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl)
      (ae_le_eLpNormEssSup.mono fun _ hx ↦ hx.trans eLpNormEssSup_le_eLpNorm_top)
  have havg : ‖⨍ z in S, u z ∂μ‖ₑ ≤ eLpNorm u ⊤ (μ.restrict Ω) :=
    (TauCeti.enorm_setAverage_le_setLAverage μ u S).trans
      ((laverage_le_essSup _).trans (essSup_le_of_ae_le _ hae))
  refine (laverage_le_essSup _).trans (essSup_le_of_ae_le _ (hae.mono fun x hx ↦ ?_))
  rw [two_mul]
  exact eNorm_sub_le.trans (add_le_add hx havg)

@[simp]
theorem domainBmoSeminorm_zero (μ : Measure E) (Ω : Set E) :
    domainBmoSeminorm μ Ω 0 = 0 := by
  simp [domainBmoSeminorm_def]

@[simp]
theorem domainBmoSeminorm_const (μ : Measure E) (Ω : Set E) (c : ℝ) :
    domainBmoSeminorm μ Ω (fun _ ↦ c) = 0 := by
  refine nonpos_iff_eq_zero.mp (domainBmoSeminorm_le_iff.mpr fun y _ r _ ↦ ?_)
  let S := Ω ∩ ball y r
  rcases eq_or_ne (μ S) 0 with h0 | h0
  · simp [S, Measure.restrict_eq_zero.mpr h0]
  rcases eq_or_ne (μ S) ∞ with htop | htop
  · simp [S, setLAverage_eq, htop]
  simp [S, setAverage_const h0 htop]

@[simp]
theorem domainBmoSeminorm_const_smul (μ : Measure E) (Ω : Set E) (c : ℝ) (u : E → ℝ) :
    domainBmoSeminorm μ Ω (c • u) = ‖c‖ₑ * domainBmoSeminorm μ Ω u := by
  simp only [domainBmoSeminorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun y ↦ iSup_congr fun _ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  simpa only [Pi.smul_apply] using
    TauCeti.setLAverage_enorm_const_smul_sub_setAverage c (Ω ∩ ball y r)

@[simp]
theorem domainBmoSeminorm_neg (μ : Measure E) (Ω : Set E) (u : E → ℝ) :
    domainBmoSeminorm μ Ω (-u) = domainBmoSeminorm μ Ω u := by
  simpa using domainBmoSeminorm_const_smul μ Ω (-1 : ℝ) u

/-- Subadditivity of `domainBmoSeminorm` for `μ.restrict Ω`-a.e. strongly measurable functions. -/
theorem domainBmoSeminorm_add_le (hu : AEStronglyMeasurable u (μ.restrict Ω))
    (hv : AEStronglyMeasurable v (μ.restrict Ω)) :
    domainBmoSeminorm μ Ω (u + v) ≤ domainBmoSeminorm μ Ω u + domainBmoSeminorm μ Ω v := by
  refine domainBmoSeminorm_le_iff.mpr fun y hy r hr ↦ ?_
  have hS : μ.restrict (Ω ∩ ball y r) ≤ μ.restrict Ω :=
    Measure.restrict_mono inter_subset_left le_rfl
  exact (TauCeti.setLAverage_enorm_add_sub_le (hu.mono_measure hS) (hv.mono_measure hS)).trans
    (add_le_add (setLAverage_enorm_sub_setAverage_le_domainBmoSeminorm hy hr)
      (setLAverage_enorm_sub_setAverage_le_domainBmoSeminorm hy hr))

/-- Congruence of `domainBmoSeminorm` under `μ.restrict Ω`-almost everywhere equality. -/
theorem domainBmoSeminorm_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    domainBmoSeminorm μ Ω u = domainBmoSeminorm μ Ω v := by
  simp only [domainBmoSeminorm_def]
  refine iSup_congr fun y ↦ iSup_congr fun _ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hS : u =ᵐ[μ.restrict (Ω ∩ ball y r)] v :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) h
  rw [average_congr hS]
  exact laverage_congr (hS.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Congruence of `domainBmoInfSeminorm` under `μ.restrict Ω`-almost everywhere equality. -/
theorem domainBmoInfSeminorm_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    domainBmoInfSeminorm μ Ω u = domainBmoInfSeminorm μ Ω v := by
  simp only [domainBmoInfSeminorm_def]
  refine iSup_congr fun y ↦ iSup_congr fun _ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  refine iInf_congr fun _ ↦ ?_
  have hS : u =ᵐ[μ.restrict (Ω ∩ ball y r)] v :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) h
  exact laverage_congr (hS.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Stability of `domainBmoSeminorm` under `L¹(Ω)` limits: if `v k → u` in `L¹(μ.restrict Ω)` and
eventually `domainBmoSeminorm μ Ω (v k) ≤ C`, then `domainBmoSeminorm μ Ω u ≤ C`. -/
theorem domainBmoSeminorm_le_of_tendsto_L1 {ι : Type*} {l : Filter ι} [l.NeBot]
    {v : ι → E → ℝ} (hv : ∀ k, AEStronglyMeasurable (v k) (μ.restrict Ω))
    (hu : AEStronglyMeasurable u (μ.restrict Ω))
    (hL1 : Tendsto (fun k ↦ eLpNorm (v k - u) 1 (μ.restrict Ω)) l (𝓝 0))
    (hbound : ∀ᶠ k in l, domainBmoSeminorm μ Ω (v k) ≤ C) :
    domainBmoSeminorm μ Ω u ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hCtop
  · exact le_top
  refine domainBmoSeminorm_le_iff.mpr fun y hy r hr ↦ ?_
  let S := Ω ∩ ball y r
  rcases eq_or_ne (μ S) 0 with hS0 | hS0
  · simp [S, Measure.restrict_eq_zero.mpr hS0]
  rcases eq_or_ne (μ S) ∞ with hStop | hStop
  · simp [S, setLAverage_eq, hStop]
  have hS_le : μ.restrict S ≤ μ.restrict Ω := Measure.restrict_mono inter_subset_left le_rfl
  have hmain : ∀ᶠ k in l,
      ⨍⁻ x in S, ‖u x - ⨍ z in S, u z ∂μ‖ₑ ∂μ ≤
        2 * (μ S)⁻¹ * eLpNorm (v k - u) 1 (μ.restrict Ω) + C := by
    have hL1_fin : ∀ᶠ k in l, eLpNorm (v k - u) 1 (μ.restrict Ω) < ∞ :=
      (ENNReal.tendsto_nhds_zero.mp hL1) 1 one_pos |>.mono fun _ hk ↦ hk.trans_lt ENNReal.one_lt_top
    filter_upwards [hbound, hL1_fin] with k hkb hkL1
    have hvkS : AEStronglyMeasurable (v k) (μ.restrict S) := (hv k).mono_measure hS_le
    have huS : AEStronglyMeasurable u (μ.restrict S) := hu.mono_measure hS_le
    have hvk_osc : ⨍⁻ x in S, ‖v k x - ⨍ z in S, v k z ∂μ‖ₑ ∂μ ≤ C :=
      (setLAverage_enorm_sub_setAverage_le_domainBmoSeminorm hy hr).trans hkb
    have hvk_int : IntegrableOn (v k) S μ := by
      have hint_sub : ∫⁻ x in S, ‖v k x - ⨍ z in S, v k z ∂μ‖ₑ ∂μ < ∞ := by
        rw [setLAverage_eq] at hvk_osc
        have hmul : (∫⁻ x in S, ‖v k x - ⨍ z in S, v k z ∂μ‖ₑ ∂μ) / μ S * μ S ≤ C * μ S := by
          gcongr
        rw [ENNReal.div_mul_cancel hS0 hStop] at hmul
        exact hmul.trans_lt (ENNReal.mul_lt_top hCtop.lt_top hStop.lt_top)
      have h1 : IntegrableOn (fun x ↦ v k x - ⨍ z in S, v k z ∂μ) S μ :=
        ⟨hvkS.sub aestronglyMeasurable_const, hint_sub⟩
      exact (h1.add (integrableOn_const hStop)).congr
        (.of_forall fun x ↦ sub_add_cancel (v k x) _)
    have hdiff_int_le : ∫⁻ x in S, ‖v k x - u x‖ₑ ∂μ ≤ eLpNorm (v k - u) 1 (μ.restrict Ω) := by
      rw [eLpNorm_one_eq_lintegral_eNorm ((hv k).sub hu)]
      exact lintegral_mono_set inter_subset_left
    have hdiff_int : IntegrableOn (fun x ↦ v k x - u x) S μ :=
      ⟨hvkS.sub huS, hdiff_int_le.trans_lt hkL1⟩
    have hu_int : IntegrableOn u S μ :=
      (hvk_int.sub hdiff_int).congr (.of_forall fun x ↦ sub_sub_cancel (v k x) (u x))
    have havg : ‖(⨍ z in S, v k z ∂μ) - ⨍ z in S, u z ∂μ‖ₑ ≤
        (μ S)⁻¹ * eLpNorm (v k - u) 1 (μ.restrict Ω) := by
      rw [← setAverage_fun_sub hvk_int hu_int]
      refine (TauCeti.enorm_setAverage_le_setLAverage μ _ S).trans ?_
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
      gcongr
    have h1m : AEMeasurable (fun x ↦ ‖v k x - u x‖ₑ) (μ.restrict S) := (hvkS.sub huS).eNorm
    calc ⨍⁻ x in S, ‖u x - ⨍ z in S, u z ∂μ‖ₑ ∂μ
      _ ≤ ⨍⁻ x in S, (‖v k x - u x‖ₑ + ‖v k x - ⨍ z in S, v k z ∂μ‖ₑ +
            ‖(⨍ z in S, v k z ∂μ) - ⨍ z in S, u z ∂μ‖ₑ) ∂μ := by
          refine setLAverage_mono_ae S (.of_forall fun x ↦ ?_)
          dsimp only
          have hsub : u x - ⨍ z in S, u z ∂μ =
              -(v k x - u x) + (v k x - ⨍ z in S, v k z ∂μ) +
                ((⨍ z in S, v k z ∂μ) - ⨍ z in S, u z ∂μ) := by ring
          rw [hsub]
          refine (eNorm_add_le _ _).trans (add_le_add_left ?_ _)
          exact (eNorm_add_le _ _).trans_eq (by rw [eNorm_neg])
      _ = ⨍⁻ x in S, ‖v k x - u x‖ₑ ∂μ +
            ⨍⁻ x in S, ‖v k x - ⨍ z in S, v k z ∂μ‖ₑ ∂μ +
              ‖(⨍ z in S, v k z ∂μ) - ⨍ z in S, u z ∂μ‖ₑ := by
          rw [setLAverage_eq, setLAverage_eq, setLAverage_eq,
            lintegral_add_right _ measurable_const, lintegral_add_left' h1m _,
            setLIntegral_const, ENNReal.add_div, ENNReal.add_div,
            ENNReal.mul_div_cancel_right hS0 hStop]
      _ ≤ (μ S)⁻¹ * eLpNorm (v k - u) 1 (μ.restrict Ω) + C +
            (μ S)⁻¹ * eLpNorm (v k - u) 1 (μ.restrict Ω) := by
          refine add_le_add (add_le_add ?_ hvk_osc) havg
          rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
          gcongr
      _ = 2 * (μ S)⁻¹ * eLpNorm (v k - u) 1 (μ.restrict Ω) + C := by ring
  have htend :
      Tendsto (fun k ↦ 2 * (μ S)⁻¹ * eLpNorm (v k - u) 1 (μ.restrict Ω) + C) l (𝓝 C) := by
    have hcoeff : 2 * (μ S)⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.mpr hS0)
    simpa [mul_zero, zero_add] using (ENNReal.Tendsto.const_mul hL1 (.inr hcoeff)).add_const C
  exact ge_of_tendsto htend hmain

end DomainBMO

end TauCeti.PDE

/-! ### 2. Domain Morrey Norm Comparison and Fatou's Lemma -/

namespace MeasureTheory

section DomainMorrey

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [ENorm F]

/-- Upper bound for the intrinsic `y ∈ Ω` open-ball Morrey supremum by
`eMorreySeminorm (μ.restrict Ω) p (finrank ℝ E - β) u`. -/
theorem iSup_inter_ball_le_eMorreySeminorm_restrict (μ : Measure E) (Ω : Set E) {p β : ℝ}
    (hp : 0 < p) (u : E → F) :
    (⨆ (y : E) (_ : y ∈ Ω) (r : ℝ) (_ : 0 < r),
      (ENNReal.ofReal (r ^ (β - (finrank ℝ E : ℝ))) *
        ∫⁻ x in Ω ∩ ball y r, ‖u x‖ₑ ^ p ∂μ) ^ (1 / p)) ≤
      eMorreySeminorm (μ.restrict Ω) p ((finrank ℝ E : ℝ) - β) u := by
  refine iSup_le fun y ↦ iSup_le fun _ ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
  rw [eMorreySeminorm_def]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hint : ∫⁻ x in Ω ∩ ball y r, ‖u x‖ₑ ^ p ∂μ ≤
      ∫⁻ x in closedBall y r, ‖u x‖ₑ ^ p ∂(μ.restrict Ω) := by
    rw [Measure.restrict_restrict measurableSet_closedBall, inter_comm (closedBall y r) Ω]
    exact lintegral_mono_set (inter_subset_inter_right Ω ball_subset_closedBall)
  rw [show β - (finrank ℝ E : ℝ) = -((finrank ℝ E : ℝ) - β) by ring]
  exact (by gcongr : ENNReal.ofReal (r ^ (-((finrank ℝ E : ℝ) - β))) *
      ∫⁻ x in Ω ∩ ball y r, ‖u x‖ₑ ^ p ∂μ ≤
    ENNReal.ofReal (r ^ (-((finrank ℝ E : ℝ) - β))) *
      ∫⁻ x in closedBall y r, ‖u x‖ₑ ^ p ∂(μ.restrict Ω)).trans (le_eMorreySeminormPow y hr)

/-- Equivalence upper bound: `eMorreySeminorm (μ.restrict Ω) p (finrank ℝ E - β) u` is at most
`3 ^ ((finrank ℝ E - β) / p)` times the intrinsic `y ∈ Ω` open-ball Morrey supremum. -/
theorem eMorreySeminorm_restrict_le_mul_iSup_inter_ball (μ : Measure E) (Ω : Set E) {p β : ℝ}
    (hp : 0 < p) (u : E → F) :
    eMorreySeminorm (μ.restrict Ω) p ((finrank ℝ E : ℝ) - β) u ≤
      ENNReal.ofReal ((3 : ℝ) ^ (((finrank ℝ E : ℝ) - β) / p)) *
        ⨆ (y : E) (_ : y ∈ Ω) (r : ℝ) (_ : 0 < r),
          (ENNReal.ofReal (r ^ (β - (finrank ℝ E : ℝ))) *
            ∫⁻ x in Ω ∩ ball y r, ‖u x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set D := ⨆ (y : E) (_ : y ∈ Ω) (r : ℝ) (_ : 0 < r),
    (ENNReal.ofReal (r ^ (β - n)) * ∫⁻ x in Ω ∩ ball y r, ‖u x‖ₑ ^ p ∂μ) ^ (1 / p)
  have hpow : eMorreySeminormPow (μ.restrict Ω) p (n - β) u ≤
      ENNReal.ofReal ((3 : ℝ) ^ (n - β)) * D ^ p := by
    refine eMorreySeminormPow_le_iff.mpr fun x r hr ↦ ?_
    rw [Measure.restrict_restrict measurableSet_closedBall, inter_comm (closedBall x r) Ω]
    rcases (Ω ∩ closedBall x r).eq_empty_or_nonempty with hempty | ⟨y, hyΩ, hyB⟩
    · simp [hempty]
    have hsub : Ω ∩ closedBall x r ⊆ Ω ∩ ball y (3 * r) := by
      rintro z ⟨hzΩ, hzB⟩
      refine ⟨hzΩ, mem_ball.mpr ?_⟩
      calc dist z y ≤ dist z x + dist y x := dist_triangle_right z y x
        _ ≤ r + r := add_le_add (mem_closedBall.mp hzB) (mem_closedBall.mp hyB)
        _ < 3 * r := by linarith
    have h3r : 0 < 3 * r := by positivity
    have hD_term : ENNReal.ofReal ((3 * r) ^ (β - n)) *
        ∫⁻ z in Ω ∩ ball y (3 * r), ‖u z‖ₑ ^ p ∂μ ≤ D ^ p := by
      have hle : (ENNReal.ofReal ((3 * r) ^ (β - n)) *
          ∫⁻ z in Ω ∩ ball y (3 * r), ‖u z‖ₑ ^ p ∂μ) ^ (1 / p) ≤ D :=
        le_iSup₂_of_le y hyΩ (le_iSup₂_of_le (3 * r) h3r le_rfl)
      have hle' := ENNReal.rpow_le_rpow hle hp.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hle'
    have hscale : ENNReal.ofReal (r ^ (-(n - β))) =
        ENNReal.ofReal ((3 : ℝ) ^ (n - β)) * ENNReal.ofReal ((3 * r) ^ (β - n)) := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_three hr.le, ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        show n - β + (β - n) = 0 by ring, Real.rpow_zero, one_mul,
        show -(n - β) = β - n by ring]
    calc ENNReal.ofReal (r ^ (-(n - β))) * ∫⁻ z in Ω ∩ closedBall x r, ‖u z‖ₑ ^ p ∂μ
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (n - β)) *
            (ENNReal.ofReal ((3 * r) ^ (β - n)) * ∫⁻ z in Ω ∩ ball y (3 * r), ‖u z‖ₑ ^ p ∂μ) := by
          rw [hscale, mul_assoc]
          gcongr
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (n - β)) * D ^ p := by gcongr
  rw [eMorreySeminorm_def]
  refine (ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg zero_le_three _) (by positivity),
    ← Real.rpow_mul zero_le_three, mul_one_div]

end DomainMorrey

section Fatou

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [TopologicalSpace F] [ContinuousENorm F]

/-- **Fatou's lemma for `eMorreySeminorm`**: along any countably generated filter `l`, if
`u k → u` `μ`-a.e. and `eMorreySeminorm μ p lam (u k) ≤ C` frequently along `l` (`0 < p`),
then `eMorreySeminorm μ p lam u ≤ C`. -/
theorem eMorreySeminorm_le_of_ae_tendsto {μ : Measure X} {p lam : ℝ} (hp : 0 < p)
    {ι : Type*} {l : Filter ι} [IsCountablyGenerated l] {v : ι → X → F} {u : X → F}
    {C : ℝ≥0∞} (hv : ∀ i, AEMeasurable (fun x ↦ ‖v i x‖ₑ) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ v i x) l (𝓝 (u x)))
    (hle : ∃ᶠ i in l, eMorreySeminorm μ p lam (v i) ≤ C) :
    eMorreySeminorm μ p lam u ≤ C := by
  obtain ⟨ns, hns, hle_seq⟩ := exists_seq_forall_of_frequently hle
  have hlim_seq : ∀ᵐ x ∂μ, Tendsto (fun k ↦ v (ns k) x) atTop (𝓝 (u x)) :=
    hlim.mono fun _ hx ↦ hx.comp hns
  rw [← ENNReal.rpow_le_rpow_iff hp, eMorreySeminorm_rpow_eq hp]
  refine eMorreySeminormPow_le_iff.mpr fun x r hr ↦ ?_
  have hlim_r : ∀ᵐ y ∂μ.restrict (closedBall x r),
      Tendsto (fun k ↦ ‖v (ns k) y‖ₑ ^ p) atTop (𝓝 (‖u y‖ₑ ^ p)) :=
    (ae_restrict_of_ae hlim_seq).mono fun y hy ↦
      ((ENNReal.continuous_rpow_const.comp continuous_eNorm).tendsto (u y)).comp hy
  have hfatou : ∫⁻ y in closedBall x r, ‖u y‖ₑ ^ p ∂μ ≤
      atTop.liminf fun k ↦ ∫⁻ y in closedBall x r, ‖v (ns k) y‖ₑ ^ p ∂μ := by
    calc ∫⁻ y in closedBall x r, ‖u y‖ₑ ^ p ∂μ
      _ = ∫⁻ y in closedBall x r, atTop.liminf (fun k ↦ ‖v (ns k) y‖ₑ ^ p) ∂μ :=
          lintegral_congr_ae (hlim_r.mono fun y hy ↦ hy.liminf_eq.symm)
      _ ≤ atTop.liminf fun k ↦ ∫⁻ y in closedBall x r, ‖v (ns k) y‖ₑ ^ p ∂μ :=
          lintegral_liminf_le' fun k ↦ ((hv (ns k)).pow_const p).restrict
  calc ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖u y‖ₑ ^ p ∂μ
    _ ≤ ENNReal.ofReal (r ^ (-lam)) *
          atTop.liminf (fun k ↦ ∫⁻ y in closedBall x r, ‖v (ns k) y‖ₑ ^ p ∂μ) := by gcongr
    _ = atTop.liminf fun k ↦
          ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖v (ns k) y‖ₑ ^ p ∂μ :=
        (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
    _ ≤ C ^ p := by
        refine liminf_le_of_frequently_le' (.of_forall fun k ↦ ?_)
        have hk := ENNReal.rpow_le_rpow (hle_seq k) hp.le
        rw [eMorreySeminorm_rpow_eq hp] at hk
        exact (le_eMorreySeminormPow x hr).trans hk

/-- **Fatou's lemma for `eMorreySeminorm (μ.restrict Ω)`**: if `v k → u` a.e. on `Ω` with
`eMorreySeminorm (μ.restrict Ω) p lam (v k) ≤ C` frequently along `l` (`0 < p`), then
`eMorreySeminorm (μ.restrict Ω) p lam u ≤ C`. -/
theorem eMorreySeminorm_restrict_le_of_ae_tendsto {μ : Measure X} {Ω : Set X} {p lam : ℝ}
    (hp : 0 < p) {ι : Type*} {l : Filter ι} [IsCountablyGenerated l] {v : ι → X → F} {u : X → F}
    {C : ℝ≥0∞} (hv : ∀ i, AEMeasurable (fun x ↦ ‖v i x‖ₑ) (μ.restrict Ω))
    (hlim : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun i ↦ v i x) l (𝓝 (u x)))
    (hle : ∃ᶠ i in l, eMorreySeminorm (μ.restrict Ω) p lam (v i) ≤ C) :
    eMorreySeminorm (μ.restrict Ω) p lam u ≤ C :=
  eMorreySeminorm_le_of_ae_tendsto hp hv hlim hle

end Fatou

end MeasureTheory

/-! ### 3. Borderline Morrey-Gradient → BMO Embedding on a Ball (`β = 2`, `n ≥ 2`) -/

namespace TauCeti.PDE

section BorderlineBMO

/-- Any intersection `ball x₀ R ∩ ball y r` with `y ∈ ball x₀ R` and `0 < r` contains an open ball
of radius `min r R / 2`. -/
private lemma exists_ball_subset_ball_inter_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x₀ y : E} {R r : ℝ} (hy : y ∈ ball x₀ R) (hr : 0 < r) :
    ∃ w : E, ball w (min r R / 2) ⊆ ball x₀ R ∩ ball y r := by
  have hR : 0 < R := pos_of_mem_ball hy
  set s := min r R
  have hs : 0 < s := lt_min hr hR
  by_cases hdist : dist y x₀ < s / 2
  · refine ⟨y, fun z hz ↦ ⟨?_, ?_⟩⟩
    · exact mem_ball.mpr (calc dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
        _ < s / 2 + s / 2 := add_lt_add (mem_ball.mp hz) hdist
        _ = s := add_halves s
        _ ≤ R := min_le_right r R)
    · exact mem_ball.mpr ((mem_ball.mp hz).trans_le ((half_le_self hs.le).trans (min_le_left r R)))
  · have hd : s / 2 ≤ dist y x₀ := le_of_not_gt hdist
    have hd_pos : 0 < dist y x₀ := lt_of_lt_of_le (half_pos hs) hd
    set t : ℝ := (s / 2) / dist y x₀
    have ht_nonneg : 0 ≤ t := by positivity
    have ht_le_one : t ≤ 1 := div_le_one_of_le₀ (hd.trans_eq (by ring)) hd_pos.le
    set w : E := y + t • (x₀ - y)
    have hwy : dist w y = s / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nonneg,
        ← dist_eq_norm, dist_comm, div_mul_cancel₀ _ hd_pos.ne']
    have hwx : dist w x₀ = dist y x₀ - s / 2 := by
      have hvec : w - x₀ = (1 - t) • (y - x₀) := by simp only [w]; module
      rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le_one),
        ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
    refine ⟨w, fun z hz ↦ ⟨?_, ?_⟩⟩
    · exact mem_ball.mpr (calc dist z x₀ ≤ dist z w + dist w x₀ := dist_triangle z w x₀
        _ < s / 2 + (dist y x₀ - s / 2) := add_lt_add_of_lt_of_le (mem_ball.mp hz) hwx.le
        _ = dist y x₀ := by ring
        _ < R := mem_ball.mp hy)
    · exact mem_ball.mpr (calc dist z y ≤ dist z w + dist w y := dist_triangle z w y
        _ < s / 2 + s / 2 := add_lt_add_of_lt_of_le (mem_ball.mp hz) hwy.le
        _ = s := add_halves s
        _ ≤ r := min_le_left r R)

private lemma borderlineBMO_const_eq {nr ω s : ℝ} (hnr0 : nr ≠ 0) (hω_pos : 0 < ω)
    (hs_pos : 0 < s) :
    (2 * s) ^ nr * ω ^ (1 - nr⁻¹) * ((s / 2) ^ nr * ω) ^ (nr⁻¹ - 3 / 2) * s ^ (nr / 2 - 1) =
      2 ^ (5 * nr / 2 - 1) * ω ^ (-(1 / 2 : ℝ)) := by
  rw [Real.mul_rpow (by positivity) hω_pos.le, Real.mul_rpow zero_le_two hs_pos.le,
    Real.div_rpow hs_pos.le zero_le_two,
    Real.div_rpow (Real.rpow_nonneg hs_pos.le _) (Real.rpow_nonneg zero_le_two _),
    ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul zero_le_two]
  have hs_exp : nr + nr * (nr⁻¹ - 3 / 2) + (nr / 2 - 1) = 0 := by
    calc nr + nr * (nr⁻¹ - 3 / 2) + (nr / 2 - 1)
      _ = nr + (nr * nr⁻¹ - 3 / 2 * nr) + (nr / 2 - 1) := by ring
      _ = nr + (1 - 3 / 2 * nr) + (nr / 2 - 1) := by rw [mul_inv_cancel₀ hnr0]
      _ = 0 := by ring
  have h2_exp : nr - nr * (nr⁻¹ - 3 / 2) = 5 * nr / 2 - 1 := by
    calc nr - nr * (nr⁻¹ - 3 / 2)
      _ = nr - (nr * nr⁻¹ - 3 / 2 * nr) := by ring
      _ = nr - (1 - 3 / 2 * nr) := by rw [mul_inv_cancel₀ hnr0]
      _ = 5 * nr / 2 - 1 := by ring
  calc (2 : ℝ) ^ nr * s ^ nr * ω ^ (1 - nr⁻¹) *
        (s ^ (nr * (nr⁻¹ - 3 / 2)) / (2 : ℝ) ^ (nr * (nr⁻¹ - 3 / 2)) * ω ^ (nr⁻¹ - 3 / 2)) *
          s ^ (nr / 2 - 1)
    _ = ((2 : ℝ) ^ nr / (2 : ℝ) ^ (nr * (nr⁻¹ - 3 / 2))) *
          (ω ^ (1 - nr⁻¹) * ω ^ (nr⁻¹ - 3 / 2)) *
          (s ^ nr * s ^ (nr * (nr⁻¹ - 3 / 2)) * s ^ (nr / 2 - 1)) := by ring
    _ = (2 : ℝ) ^ (nr - nr * (nr⁻¹ - 3 / 2)) * ω ^ (1 - nr⁻¹ + (nr⁻¹ - 3 / 2)) *
          s ^ (nr + nr * (nr⁻¹ - 3 / 2) + (nr / 2 - 1)) := by
        rw [← Real.rpow_sub two_pos, ← Real.rpow_add hω_pos, ← Real.rpow_add hs_pos,
          ← Real.rpow_add hs_pos]
    _ = 2 ^ (5 * nr / 2 - 1) * ω ^ (-(1 / 2 : ℝ)) := by
        rw [h2_exp, hs_exp, Real.rpow_zero, mul_one]; norm_num

/-- **Borderline Morrey-gradient → BMO embedding on a ball** for any finite-dimensional real normed
space `E` of dimension `n ≥ 1` with additive Haar measure `μ`:
`domainBmoSeminorm μ (ball x₀ R) u ≤ C * ‖Du‖_{ℳ^{2, n - 2}(ball x₀ R)}`. -/
theorem exists_domainBmoSeminorm_ball_le_eMorreySeminorm_fderiv_of_isAddHaarMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x₀ : E) {R : ℝ}, 0 < R →
      ∀ {u : E → ℝ}, ContDiffOn ℝ 1 u (ball x₀ R) →
        domainBmoSeminorm μ (ball x₀ R) u ≤
          C * eMorreySeminorm (μ.restrict (ball x₀ R)) 2 ((finrank ℝ E : ℝ) - 2) (fderiv ℝ u) := by
  set n : ℕ := finrank ℝ E
  set nr : ℝ := (n : ℝ)
  have hn_pos : 0 < n := finrank_pos
  have hnr_ge1 : (1 : ℝ) ≤ nr := Nat.one_le_cast.mpr hn_pos
  set ω : ℝ := μ.real (ball (0 : E) 1)
  have hω_pos : 0 < ω := Metric.measureReal_ball_pos μ 0 one_pos
  set C₀ : ℝ := 2 ^ (5 * nr / 2 - 1) * ω ^ (-(1 / 2 : ℝ))
  have hC₀_pos : 0 < C₀ := by positivity
  let C₀nn : ℝ≥0 := ⟨C₀, hC₀_pos.le⟩
  refine ⟨C₀nn, hC₀_pos, fun x₀ {R} hR {u} hu ↦ ?_⟩
  refine domainBmoSeminorm_le_iff.mpr fun y hy r hr ↦ ?_
  set B : Set E := ball x₀ R
  set B' : Set E := B ∩ ball y r
  set s : ℝ := min r R
  have hs_pos : 0 < s := lt_min hr hR
  obtain ⟨w, hw_sub⟩ := exists_ball_subset_ball_inter_ball hy hr
  have hB'_open : IsOpen B' := isOpen_ball.inter isOpen_ball
  have hB'_conv : Convex ℝ B' := (convex_ball x₀ R).inter (convex_ball y r)
  have hB'_bdd : Bornology.IsBounded B' := isBounded_ball.subset inter_subset_left
  have hB'_meas_pos : μ B' ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (measure_ball_pos μ w (half_pos hs_pos)) (measure_mono hw_sub))
  have hB'_meas_top : μ B' ≠ ∞ :=
    (measure_mono (inter_subset_left : B' ⊆ B)).trans_lt measure_ball_lt_top |>.ne
  have hB'_vol_lb : ENNReal.ofReal ((s / 2) ^ n * ω) ≤ μ B' := by
    have hball_vol : μ (ball w (s / 2)) = ENNReal.ofReal ((s / 2) ^ n * ω) := by
      rw [μ.addHaar_ball_of_pos w (half_pos hs_pos), ← MeasureTheory.ofReal_measureReal
        measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
    exact hball_vol ▸ measure_mono hw_sub
  have hdiam : diam B' ≤ 2 * s := by
    rw [mul_min_of_nonneg r R zero_le_two]
    exact le_min
      ((diam_mono inter_subset_right isBounded_ball).trans (diam_ball hr.le))
      ((diam_mono inter_subset_left isBounded_ball).trans (diam_ball hR.le))
  have hsp := TauCeti.eLpNorm_sub_setAverage_le_mul_measure_rpow_of_convex (μ := μ)
    (u := u) hB'_open hB'_conv hB'_bdd (hu.mono inter_subset_left) subset_rfl hB'_meas_pos
    (p := 1) (q := 1) le_rfl le_rfl (δ := 0) (by simp) (by positivity)
  have hsub_meas : AEStronglyMeasurable (fun x ↦ u x - ⨍ z in B', u z ∂μ) (μ.restrict B') :=
    ((hu.mono inter_subset_left).continuousOn.aestronglyMeasurable hB'_open.measurableSet).sub
      aestronglyMeasurable_const
  have hDu_meas : AEStronglyMeasurable (fderiv ℝ u) (μ.restrict B') :=
    ((hu.mono inter_subset_left).continuousOn_fderiv_of_isOpen hB'_open le_rfl).aestronglyMeasurable
      hB'_open.measurableSet
  simp only [ENNReal.coe_one] at hsp
  rw [eLpNorm_one_eq_lintegral_eNorm hsub_meas, eLpNorm_one_eq_lintegral_eNorm hDu_meas] at hsp
  have hcs : ∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ∂μ ≤
      (μ B') ^ (1 / 2 : ℝ) * (∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    have h2 := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (μ := μ.restrict B')
      (u := fun x ↦ ‖fderiv ℝ u x‖ₑ) one_le_two
    rw [Measure.restrict_apply_univ] at h2
    have h2root := ENNReal.rpow_le_rpow h2 (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show (2 - 1 : ℝ) * (1 / 2 : ℝ) = 1 / 2 by norm_num] at h2root
    exact h2root
  have hmorrey_term : (∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (s ^ (nr / 2 - 1)) *
        eMorreySeminorm (μ.restrict B) 2 (nr - 2) (fderiv ℝ u) := by
    obtain ⟨c, hc_sub⟩ : ∃ c : E, B' ⊆ closedBall c s := by
      rcases le_or_gt r R with hrR | hRr
      · exact ⟨y, inter_subset_right.trans (by simp [s, min_eq_left hrR, ball_subset_closedBall])⟩
      · exact ⟨x₀, inter_subset_left.trans
          ((ball_subset_closedBall : B ⊆ closedBall x₀ R).trans (by simp [s, min_eq_right hRr.le]))⟩
    have hint_le : ∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂μ ≤
        ∫⁻ x in closedBall c s, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂(μ.restrict B) := by
      rw [Measure.restrict_restrict measurableSet_closedBall, inter_comm (closedBall c s) B]
      exact lintegral_mono_set (subset_inter inter_subset_left hc_sub)
    have hpow_le : ENNReal.ofReal (s ^ (-(nr - 2))) *
        ∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂μ ≤
          eMorreySeminormPow (μ.restrict B) 2 (nr - 2) (fderiv ℝ u) :=
      (by gcongr : ENNReal.ofReal (s ^ (-(nr - 2))) * ∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂μ ≤
          ENNReal.ofReal (s ^ (-(nr - 2))) *
            ∫⁻ x in closedBall c s, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂(μ.restrict B)).trans
        (le_eMorreySeminormPow c hs_pos)
    have hroot := ENNReal.rpow_le_rpow hpow_le (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs_pos _), ← Real.rpow_mul hs_pos.le,
      ← eMorreySeminorm_def] at hroot
    have hcancel : ENNReal.ofReal (s ^ (nr / 2 - 1)) *
        ENNReal.ofReal (s ^ (-(nr - 2) * (1 / 2))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs_pos,
        show nr / 2 - 1 + -(nr - 2) * (1 / 2) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    calc (∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
      _ = ENNReal.ofReal (s ^ (nr / 2 - 1)) *
            (ENNReal.ofReal (s ^ (-(nr - 2) * (1 / 2))) *
              (∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ _ := by gcongr
  have hvol_exp : (μ B')⁻¹ * ((μ B')⁻¹ * (μ B') ^ (nr⁻¹) * (μ B') ^ (1 / 2 : ℝ)) =
      (μ B') ^ (nr⁻¹ - 3 / 2 : ℝ) := by
    have h1 : (μ B')⁻¹ = (μ B') ^ (-1 : ℝ) := (ENNReal.rpow_neg_one _).symm
    rw [h1, mul_assoc, ← ENNReal.rpow_add _ _ hB'_meas_pos hB'_meas_top,
      ← ENNReal.rpow_add _ _ hB'_meas_pos hB'_meas_top,
      ← ENNReal.rpow_add _ _ hB'_meas_pos hB'_meas_top]
    congr 1; ring
  have hexp_neg : nr⁻¹ - 3 / 2 ≤ 0 := by
    have hinv_le : nr⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnr_ge1
    linarith
  have hvol_ub : (μ B') ^ (nr⁻¹ - 3 / 2 : ℝ) ≤
      ENNReal.ofReal (((s / 2) ^ n * ω) ^ (nr⁻¹ - 3 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
    exact ENNReal.rpow_le_rpow_of_nonpos hB'_vol_lb hexp_neg
  have hsp_simp : diam B' ^ n / n * (((1 - 0) / (nr⁻¹ - 0)) ^ ((1 : ℝ) - 0) * ω ^ (1 - nr⁻¹)) =
      diam B' ^ n * ω ^ (1 - nr⁻¹) := by
    have hnr0 : nr ≠ 0 := by positivity
    change diam B' ^ n / nr * (((1 - 0) / (nr⁻¹ - 0)) ^ ((1 : ℝ) - 0) * ω ^ (1 - nr⁻¹)) = _
    simp only [sub_zero, Real.rpow_one, one_div, inv_inv]
    field_simp
  have hsp_const : ENNReal.ofReal (diam B' ^ n * ω ^ (1 - nr⁻¹)) ≤
      ENNReal.ofReal ((2 * s) ^ n * ω ^ (1 - nr⁻¹)) :=
    ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ diam_nonneg hdiam n) (by positivity))
  have hsp' : ∫⁻ x in B', ‖u x - ⨍ z in B', u z ∂μ‖ₑ ∂μ ≤
      ENNReal.ofReal (diam B' ^ n * ω ^ (1 - nr⁻¹)) / μ B' *
        μ B' ^ nr⁻¹ * ∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ∂μ := by
    change ∫⁻ x in B', ‖u x - ⨍ z in B', u z ∂μ‖ₑ ∂μ ≤
      ENNReal.ofReal (diam B' ^ n / n *
        (((1 - 0) / (nr⁻¹ - 0)) ^ ((1 : ℝ) - 0) * ω ^ (1 - nr⁻¹))) / μ B' *
        μ B' ^ (nr⁻¹ - 0) * ∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ∂μ at hsp
    rwa [hsp_simp, sub_zero] at hsp
  have hC₀_eq : ENNReal.ofReal C₀ = (C₀nn : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := C₀nn)
  rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  calc (μ B')⁻¹ * ∫⁻ x in B', ‖u x - ⨍ z in B', u z ∂μ‖ₑ ∂μ
    _ ≤ (μ B')⁻¹ * (ENNReal.ofReal (diam B' ^ n * ω ^ (1 - nr⁻¹)) / μ B' *
          μ B' ^ nr⁻¹ * ∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ∂μ) := by gcongr
    _ ≤ (μ B')⁻¹ * ((μ B')⁻¹ * ENNReal.ofReal ((2 * s) ^ n * ω ^ (1 - nr⁻¹)) *
          (μ B') ^ nr⁻¹ * ∫⁻ x in B', ‖fderiv ℝ u x‖ₑ ∂μ) := by
        rw [ENNReal.div_eq_inv_mul]; gcongr
    _ ≤ (μ B')⁻¹ * ((μ B')⁻¹ * ENNReal.ofReal ((2 * s) ^ n * ω ^ (1 - nr⁻¹)) *
          (μ B') ^ nr⁻¹ * ((μ B') ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (s ^ (nr / 2 - 1)) *
              eMorreySeminorm (μ.restrict B) 2 (nr - 2) (fderiv ℝ u)))) := by
        gcongr
        exact hcs.trans (by gcongr)
    _ = ENNReal.ofReal ((2 * s) ^ n * ω ^ (1 - nr⁻¹)) *
          ((μ B')⁻¹ * ((μ B')⁻¹ * (μ B') ^ (nr⁻¹) * (μ B') ^ (1 / 2 : ℝ))) *
          ENNReal.ofReal (s ^ (nr / 2 - 1)) *
          eMorreySeminorm (μ.restrict B) 2 (nr - 2) (fderiv ℝ u) := by ring
    _ ≤ ENNReal.ofReal ((2 * s) ^ n * ω ^ (1 - nr⁻¹)) *
          ENNReal.ofReal (((s / 2) ^ n * ω) ^ (nr⁻¹ - 3 / 2 : ℝ)) *
          ENNReal.ofReal (s ^ (nr / 2 - 1)) *
          eMorreySeminorm (μ.restrict B) 2 (nr - 2) (fderiv ℝ u) := by
        rw [hvol_exp]; gcongr
    _ = (C₀nn : ℝ≥0∞) * eMorreySeminorm (μ.restrict B) 2 (nr - 2) (fderiv ℝ u) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_natCast (2 * s), ← Real.rpow_natCast (s / 2),
          borderlineBMO_const_eq (by positivity) hω_pos hs_pos, ← hC₀_eq]

/-- **Borderline Morrey-gradient → BMO embedding on a Euclidean ball (`β = 2`, `n ≥ 2`)**:
there exists `C > 0` depending only on `n` such that for every `x₀ : EuclideanSpace ℝ (Fin n)`,
`R > 0`, and `u ∈ C¹(ball x₀ R)`,
`domainBmoSeminorm volume (ball x₀ R) u ≤ C * ‖Du‖_{ℳ^{2, n - 2}(ball x₀ R)}`. -/
theorem exists_domainBmoSeminorm_ball_le_eMorreySeminorm_fderiv {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 1 u (ball x₀ R) →
        domainBmoSeminorm volume (ball x₀ R) u ≤
          C * eMorreySeminorm (volume.restrict (ball x₀ R)) 2 ((n : ℝ) - 2) (fderiv ℝ u) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  simpa only [finrank_euclideanSpace_fin] using
    exists_domainBmoSeminorm_ball_le_eMorreySeminorm_fderiv_of_isAddHaarMeasure
      (E := EuclideanSpace ℝ (Fin n)) volume

end BorderlineBMO

/-! ### 4. Adams–Morrey–Sobolev Embedding on a Ball (`2 < β < n`, `q = 2β / (β - 2)`) -/

section AdamsMorreySobolev

/-- **Adams–Morrey–Sobolev mean-oscillation embedding on a ball** for any finite-dimensional real
normed space `E` with additive Haar measure `μ`: for `2 < β < finrank ℝ E` and
`q = 2 * β / (β - 2)`,
`‖u - u_{B_R}‖_{ℳ^{q, n - β}(B_R)} ≤ C * ‖Du‖_{ℳ^{2, n - β}(B_R)}`. -/
theorem exists_eMorreySeminorm_ball_sub_average_le_eMorreySeminorm_fderiv_of_isAddHaarMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {β : ℝ} (hβ2 : 2 < β) (hβn : β < finrank ℝ E) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x₀ : E) {R : ℝ}, 0 < R →
      ∀ {u : E → ℝ}, ContDiffOn ℝ 1 u (ball x₀ R) →
        eMorreySeminorm (μ.restrict (ball x₀ R)) (2 * β / (β - 2)) ((finrank ℝ E : ℝ) - β)
            (fun x ↦ u x - ⨍ z in ball x₀ R, u z ∂μ) ≤
          C * eMorreySeminorm (μ.restrict (ball x₀ R)) 2 ((finrank ℝ E : ℝ) - β) (fderiv ℝ u) := by
  set n : ℕ := finrank ℝ E
  set nr : ℝ := (n : ℝ)
  set q : ℝ := 2 * β / (β - 2)
  have hnr_pos : 0 < nr := by linarith
  have hn_pos : 0 < n := Nat.cast_pos.mp hnr_pos
  have : Nontrivial E := Module.finrank_pos_iff.mp hn_pos
  have hlam₀ : 0 ≤ nr - β := sub_nonneg.mpr hβn.le
  have hlam_lt : nr - β < nr := sub_lt_self nr (by positivity)
  have hαp : (1 : ℝ) * 2 < nr - (nr - β) := by linarith
  have hpq : q⁻¹ = (2 : ℝ)⁻¹ - 1 / (nr - (nr - β)) := by
    have hβ0 : β ≠ 0 := by positivity
    have hβ20 : β - 2 ≠ 0 := sub_ne_zero.mpr hβ2.ne'
    simp only [q, sub_sub_cancel, inv_div]
    field_simp
  have hq_pos : 0 < q := div_pos (by positivity) (sub_pos.mpr hβ2)
  obtain ⟨K, hK_pos, hK⟩ := exists_eMorreySeminorm_rieszPotential_le (E := E)
    (F := E →L[ℝ] ℝ) μ one_pos one_lt_two hlam₀ hlam_lt hαp hpq
  set ω : ℝ := μ.real (ball (0 : E) 1)
  have hω_pos : 0 < ω := Metric.measureReal_ball_pos μ 0 one_pos
  set C₀ : ℝ := 2 ^ n / (nr * ω)
  have hC₀_pos : 0 < C₀ := by positivity
  let C₀nn : ℝ≥0 := ⟨C₀, hC₀_pos.le⟩
  set C : ℝ≥0 := C₀nn * K
  refine ⟨C, mul_pos hC₀_pos hK_pos, fun x₀ {R} hR {u} hu ↦ ?_⟩
  set B : Set E := ball x₀ R
  let g : E → (E →L[ℝ] ℝ) := B.indicator (fderiv ℝ u)
  have hg_meas : AEMeasurable (fun y ↦ ‖g y‖ₑ) μ := by
    have hcont : ContinuousOn (fderiv ℝ u) B := hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    have heq : (fun y ↦ ‖g y‖ₑ) = B.indicator (fun y ↦ ‖fderiv ℝ u y‖ₑ) := by
      ext y; by_cases hy : y ∈ B <;> simp [g, hy]
    rw [heq]
    exact (aemeasurable_indicator_iff measurableSet_ball).mpr
      (hcont.aestronglyMeasurable measurableSet_ball).eNorm
  have hC₀_ball : ENNReal.ofReal (diam B ^ n / n) / μ B ≤ ENNReal.ofReal C₀ := by
    have hvolB : μ B = ENNReal.ofReal (R ^ n * ω) := by
      rw [μ.addHaar_ball_of_pos x₀ hR, ← MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne,
        ← ENNReal.ofReal_mul (by positivity)]
    have hdiamB : diam B ^ n / n ≤ (2 * R) ^ n / n :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ diam_nonneg (diam_ball hR.le) n) (by positivity)
    rw [hvolB, ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (div_le_div_of_nonneg_right hdiamB (by positivity)).trans_eq ?_
    rw [mul_pow, div_div]
    have hRn0 : R ^ n ≠ 0 := pow_ne_zero n hR.ne'
    change (2 ^ n * R ^ n) / (nr * (R ^ n * ω)) = 2 ^ n / (nr * ω)
    field_simp
  have hpt : ∀ x ∈ B, ‖u x - ⨍ z in B, u z ∂μ‖ₑ ≤
      ENNReal.ofReal C₀ * TauCeti.rieszPotential μ 1 g x := by
    intro x hx
    have hpot := TauCeti.enorm_sub_setAverage_le_of_convex (μ := μ) isOpen_ball
      (convex_ball x₀ R) isBounded_ball hu hx subset_rfl (measure_ball_pos μ x₀ hR).ne'
    have hrp_eq : ∫⁻ y in B, ‖fderiv ℝ u y‖ₑ * ‖x - y‖ₑ ^ (1 - nr) ∂μ =
        TauCeti.rieszPotential μ 1 g x := by
      rw [TauCeti.rieszPotential_def, ← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ B <;> simp [B, g, hy, mul_comm, nr, n]
    rw [hrp_eq] at hpot
    exact hpot.trans (by gcongr)
  have hmorrey_sub : eMorreySeminorm (μ.restrict B) q (nr - β)
      (fun x ↦ u x - ⨍ z in B, u z ∂μ) ≤
      ENNReal.ofReal C₀ * eMorreySeminorm μ q (nr - β) (TauCeti.rieszPotential μ 1 g) := by
    rw [← ENNReal.rpow_le_rpow_iff hq_pos, eMorreySeminorm_rpow_eq hq_pos]
    refine eMorreySeminormPow_le_iff.mpr fun c ρ hρ ↦ ?_
    rw [Measure.restrict_restrict measurableSet_closedBall, inter_comm (closedBall c ρ) B]
    have hint : ∫⁻ x in B ∩ closedBall c ρ, ‖u x - ⨍ z in B, u z ∂μ‖ₑ ^ q ∂μ ≤
        ENNReal.ofReal C₀ ^ q *
          ∫⁻ x in closedBall c ρ, ‖TauCeti.rieszPotential μ 1 g x‖ₑ ^ q ∂μ := by
      calc ∫⁻ x in B ∩ closedBall c ρ, ‖u x - ⨍ z in B, u z ∂μ‖ₑ ^ q ∂μ
        _ ≤ ∫⁻ x in B ∩ closedBall c ρ,
              (ENNReal.ofReal C₀ * ‖TauCeti.rieszPotential μ 1 g x‖ₑ) ^ q ∂μ :=
            setLIntegral_mono' (measurableSet_ball.inter measurableSet_closedBall)
              fun x hx ↦ ENNReal.rpow_le_rpow (by simpa using hpt x hx.1) hq_pos.le
        _ ≤ ∫⁻ x in closedBall c ρ,
              ENNReal.ofReal C₀ ^ q * ‖TauCeti.rieszPotential μ 1 g x‖ₑ ^ q ∂μ := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
            exact lintegral_mono_set inter_subset_right
        _ = ENNReal.ofReal C₀ ^ q *
              ∫⁻ x in closedBall c ρ, ‖TauCeti.rieszPotential μ 1 g x‖ₑ ^ q ∂μ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)
    calc ENNReal.ofReal (ρ ^ (-(nr - β))) *
          ∫⁻ x in B ∩ closedBall c ρ, ‖u x - ⨍ z in B, u z ∂μ‖ₑ ^ q ∂μ
      _ ≤ ENNReal.ofReal C₀ ^ q * (ENNReal.ofReal (ρ ^ (-(nr - β))) *
            ∫⁻ x in closedBall c ρ, ‖TauCeti.rieszPotential μ 1 g x‖ₑ ^ q ∂μ) := by
          rw [mul_left_comm]
          gcongr
      _ ≤ ENNReal.ofReal C₀ ^ q *
            eMorreySeminormPow μ q (nr - β) (TauCeti.rieszPotential μ 1 g) := by
          gcongr
          exact le_eMorreySeminormPow c hρ
      _ = (ENNReal.ofReal C₀ *
            eMorreySeminorm μ q (nr - β) (TauCeti.rieszPotential μ 1 g)) ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, eMorreySeminorm_rpow_eq hq_pos]
  have hmorrey_g : eMorreySeminorm μ 2 (nr - β) g =
      eMorreySeminorm (μ.restrict B) 2 (nr - β) (fderiv ℝ u) := by
    rw [eMorreySeminorm_def, eMorreySeminorm_def]
    congr 1
    simp only [eMorreySeminormPow_def]
    refine iSup_congr fun c ↦ iSup_congr fun ρ ↦ iSup_congr fun _ ↦ ?_
    congr 1
    conv_rhs =>
      rw [Measure.restrict_restrict measurableSet_closedBall, inter_comm (closedBall c ρ) B]
    rw [← lintegral_indicator measurableSet_closedBall,
      ← lintegral_indicator (measurableSet_ball.inter measurableSet_closedBall)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hyC : y ∈ closedBall c ρ <;> by_cases hyB : y ∈ B <;> simp [B, g, hyC, hyB]
  calc eMorreySeminorm (μ.restrict B) q (nr - β) (fun x ↦ u x - ⨍ z in B, u z ∂μ)
    _ ≤ ENNReal.ofReal C₀ * eMorreySeminorm μ q (nr - β) (TauCeti.rieszPotential μ 1 g) :=
        hmorrey_sub
    _ ≤ ENNReal.ofReal C₀ * (K * eMorreySeminorm μ 2 (nr - β) g) := by gcongr; exact hK hg_meas
    _ = (C : ℝ≥0∞) * eMorreySeminorm (μ.restrict B) 2 (nr - β) (fderiv ℝ u) := by
        have hC₀_eq : ENNReal.ofReal C₀ = (C₀nn : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := C₀nn)
        dsimp only [C]
        rw [hmorrey_g, ← mul_assoc, ENNReal.coe_mul, ← hC₀_eq]

/-- **Adams–Morrey–Sobolev mean-oscillation embedding on a Euclidean ball (`2 < β < n`, hence
`n ≥ 3`, `q = 2β / (β - 2)`)**:
there exists `C > 0` depending only on `n` and `β` such that for every
`x₀ : EuclideanSpace ℝ (Fin n)`, `R > 0`, and `u ∈ C¹(ball x₀ R)`,
`‖u - u_{B_R}‖_{ℳ^{q, n - β}(B_R)} ≤ C * ‖Du‖_{ℳ^{2, n - β}(B_R)}`. -/
theorem exists_eMorreySeminorm_ball_sub_average_le_eMorreySeminorm_fderiv {n : ℕ}
    {β : ℝ} (hβ2 : 2 < β) (hβn : β < n) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 1 u (ball x₀ R) →
        eMorreySeminorm (volume.restrict (ball x₀ R)) (2 * β / (β - 2)) ((n : ℝ) - β)
            (fun x ↦ u x - ⨍ z in ball x₀ R, u z) ≤
          C * eMorreySeminorm (volume.restrict (ball x₀ R)) 2 ((n : ℝ) - β) (fderiv ℝ u) := by
  have hβn' : β < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rwa [finrank_euclideanSpace_fin]
  simpa only [finrank_euclideanSpace_fin] using
    exists_eMorreySeminorm_ball_sub_average_le_eMorreySeminorm_fderiv_of_isAddHaarMeasure
      (E := EuclideanSpace ℝ (Fin n)) volume hβ2 hβn'

/-- **Adams–Morrey–Sobolev embedding on a Euclidean ball (`2 < β < n`, hence `n ≥ 3`,
`q = 2β / (β - 2)`)**:
there exists `C > 0` depending only on `n` and `β` such that for every
`x₀ : EuclideanSpace ℝ (Fin n)`, `R > 0`, and `u ∈ C¹(ball x₀ R)`,
`‖u‖_{ℳ^{q, n - β}(B_R)} ≤ C * (‖Du‖_{ℳ^{2, n - β}(B_R)} + R ^ (β / q - n) * ∫_{B_R} |u|)`. -/
theorem exists_eMorreySeminorm_ball_le_eMorreySeminorm_fderiv_add_L1 {n : ℕ}
    {β : ℝ} (hβ2 : 2 < β) (hβn : β < n) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 1 u (ball x₀ R) →
        eMorreySeminorm (volume.restrict (ball x₀ R)) (2 * β / (β - 2)) ((n : ℝ) - β) u ≤
          C * (eMorreySeminorm (volume.restrict (ball x₀ R)) 2 ((n : ℝ) - β) (fderiv ℝ u) +
            ENNReal.ofReal (R ^ (β / (2 * β / (β - 2)) - (n : ℝ))) *
              ∫⁻ x in ball x₀ R, ‖u x‖ₑ) := by
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hn_pos)
  set q : ℝ := 2 * β / (β - 2)
  have hq_gt2 : 2 < q := by
    rw [← sub_pos]
    have hq_eq : q - 2 = 4 / (β - 2) := by
      have hβ20 : β - 2 ≠ 0 := sub_ne_zero.mpr hβ2.ne'
      simp only [q]; field_simp; ring
    rw [hq_eq]
    exact div_pos (by norm_num) (sub_pos.mpr hβ2)
  have hq_ge1 : 1 ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_eMorreySeminorm_ball_sub_average_le_eMorreySeminorm_fderiv hβ2 hβn
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω := Metric.measureReal_ball_pos volume 0 one_pos
  set C₂ : ℝ := ω ^ (1 / q - 1)
  have hC₂_pos : 0 < C₂ := by positivity
  set C : ℝ≥0 := max C₁ ⟨C₂, hC₂_pos.le⟩
  refine ⟨C, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun x₀ {R} hR {u} hu ↦ ?_⟩
  set B : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ R
  set uB : ℝ := ⨍ z in B, u z
  have hvolB : volume B = ENNReal.ofReal (R ^ n * ω) := by
    rw [volume.addHaar_ball_of_pos x₀ hR, finrank_euclideanSpace_fin,
      ← MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne,
      ← ENNReal.ofReal_mul (by positivity)]
  have hconst_morrey : eMorreySeminorm (volume.restrict B) q ((n : ℝ) - β) (fun _ ↦ uB) ≤
      ENNReal.ofReal C₂ * ENNReal.ofReal (R ^ (β / q - (n : ℝ))) * ∫⁻ x in B, ‖u x‖ₑ := by
    have huB_le : ‖uB‖ₑ ≤ ENNReal.ofReal (ω⁻¹ * R ^ (-(n : ℝ))) * ∫⁻ x in B, ‖u x‖ₑ := by
      refine (TauCeti.enorm_setAverage_le_setLAverage volume u B).trans ?_
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul, hvolB,
        ← ENNReal.ofReal_inv_of_pos (by positivity)]
      gcongr
      rw [mul_inv, Real.rpow_neg hR.le, Real.rpow_natCast, mul_comm]
    have hpow_le : eMorreySeminormPow (volume.restrict B) q ((n : ℝ) - β) (fun _ ↦ uB) ≤
        ENNReal.ofReal (R ^ β * ω) * ‖uB‖ₑ ^ q := by
      refine eMorreySeminormPow_le_iff.mpr fun c ρ hρ ↦ ?_
      rw [Measure.restrict_restrict measurableSet_closedBall, inter_comm (closedBall c ρ) B,
        setLIntegral_const]
      have hmeas_min : ENNReal.ofReal (ρ ^ (β - (n : ℝ))) * volume (B ∩ closedBall c ρ) ≤
          ENNReal.ofReal (R ^ β * ω) := by
        rcases le_or_gt ρ R with hρR | hRρ
        · have hvol_c : volume (B ∩ closedBall c ρ) ≤ ENNReal.ofReal (ρ ^ n * ω) :=
            (measure_mono inter_subset_right).trans (by
              rw [volume.addHaar_closedBall_eq_addHaar_ball, volume.addHaar_ball_of_pos c hρ,
                finrank_euclideanSpace_fin,
                ← MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne,
                ← ENNReal.ofReal_mul (by positivity)])
          calc ENNReal.ofReal (ρ ^ (β - (n : ℝ))) * volume (B ∩ closedBall c ρ)
            _ ≤ ENNReal.ofReal (ρ ^ (β - (n : ℝ))) * ENNReal.ofReal (ρ ^ n * ω) := by gcongr
            _ = ENNReal.ofReal (ρ ^ β * ω) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast ρ, ← mul_assoc,
                  ← Real.rpow_add hρ, show β - (n : ℝ) + n = β by ring]
            _ ≤ ENNReal.ofReal (R ^ β * ω) :=
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hρ.le hρR (by positivity)) hω_pos.le)
        · have hpow_dec : ρ ^ (β - (n : ℝ)) ≤ R ^ (β - (n : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hR hRρ.le (sub_nonpos.mpr hβn.le)
          calc ENNReal.ofReal (ρ ^ (β - (n : ℝ))) * volume (B ∩ closedBall c ρ)
            _ ≤ ENNReal.ofReal (R ^ (β - (n : ℝ))) * ENNReal.ofReal (R ^ n * ω) :=
                mul_le_mul (ENNReal.ofReal_le_ofReal hpow_dec)
                  ((measure_mono inter_subset_left).trans_eq hvolB) zero_le zero_le
            _ = ENNReal.ofReal (R ^ β * ω) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast R, ← mul_assoc,
                  ← Real.rpow_add hR, show β - (n : ℝ) + n = β by ring]
      calc ENNReal.ofReal (ρ ^ (-((n : ℝ) - β))) *
            (‖uB‖ₑ ^ q * volume (B ∩ closedBall c ρ))
        _ = (ENNReal.ofReal (ρ ^ (β - (n : ℝ))) * volume (B ∩ closedBall c ρ)) * ‖uB‖ₑ ^ q := by
            rw [show -((n : ℝ) - β) = β - (n : ℝ) by ring]; ring
        _ ≤ ENNReal.ofReal (R ^ β * ω) * ‖uB‖ₑ ^ q := by gcongr
    have hroot := ENNReal.rpow_le_rpow hpow_le (by positivity : (0 : ℝ) ≤ 1 / q)
    rw [← eMorreySeminorm_def, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hroot
    refine hroot.trans ?_
    refine (by gcongr : ENNReal.ofReal ((R ^ β * ω) ^ (1 / q)) * ‖uB‖ₑ ≤
      ENNReal.ofReal ((R ^ β * ω) ^ (1 / q)) *
        (ENNReal.ofReal (ω⁻¹ * R ^ (-(n : ℝ))) * ∫⁻ x in B, ‖u x‖ₑ)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Real.mul_rpow (by positivity) hω_pos.le, ← Real.rpow_mul hR.le]
    have hω_comb : ω ^ (1 / q) * ω⁻¹ = C₂ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hω_pos, ← sub_eq_add_neg]
    have hR_comb : R ^ (β * (1 / q)) * R ^ (-(n : ℝ)) = R ^ (β / q - (n : ℝ)) := by
      rw [← Real.rpow_add hR, mul_one_div, sub_eq_add_neg]
    calc (R ^ (β * (1 / q)) * ω ^ (1 / q)) * (ω⁻¹ * R ^ (-(n : ℝ)))
      _ = (ω ^ (1 / q) * ω⁻¹) * (R ^ (β * (1 / q)) * R ^ (-(n : ℝ))) := by ring
      _ = C₂ * R ^ (β / q - (n : ℝ)) := by rw [hω_comb, hR_comb]
  have hu_meas : AEStronglyMeasurable u (volume.restrict B) :=
    hu.continuousOn.aestronglyMeasurable measurableSet_ball
  have hsplit : u = (fun x ↦ u x - uB) + (fun _ ↦ uB) := by ext x; simp
  calc eMorreySeminorm (volume.restrict B) q ((n : ℝ) - β) u
    _ = eMorreySeminorm (volume.restrict B) q ((n : ℝ) - β)
          ((fun x ↦ u x - uB) + (fun _ ↦ uB)) := by rw [← hsplit]
    _ ≤ eMorreySeminorm (volume.restrict B) q ((n : ℝ) - β) (fun x ↦ u x - uB) +
          eMorreySeminorm (volume.restrict B) q ((n : ℝ) - β) (fun _ ↦ uB) :=
        eMorreySeminorm_add_le hq_ge1 (hu_meas.sub aestronglyMeasurable_const).eNorm
          aestronglyMeasurable_const.eNorm
    _ ≤ (C₁ : ℝ≥0∞) * eMorreySeminorm (volume.restrict B) 2 ((n : ℝ) - β) (fderiv ℝ u) +
          ENNReal.ofReal C₂ * (ENNReal.ofReal (R ^ (β / q - (n : ℝ))) * ∫⁻ x in B, ‖u x‖ₑ) := by
        refine add_le_add (hC₁ x₀ hR hu) ?_
        rwa [← mul_assoc]
    _ ≤ (C : ℝ≥0∞) * (eMorreySeminorm (volume.restrict B) 2 ((n : ℝ) - β) (fderiv ℝ u) +
          ENNReal.ofReal (R ^ (β / q - (n : ℝ))) * ∫⁻ x in B, ‖u x‖ₑ) := by
        rw [mul_add]
        refine add_le_add ?_ ?_
        · gcongr; exact le_max_left C₁ ⟨C₂, hC₂_pos.le⟩
        · gcongr
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by exact_mod_cast le_max_right C₁ ⟨C₂, hC₂_pos.le⟩)

end AdamsMorreySobolev

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

private lemma eMorreySeminormPow_ball_unit_fderiv_inner_le {n : ℕ} (hn : 2 ≤ n)
    (e₀ : EuclideanSpace ℝ (Fin n)) (he₀ : ‖e₀‖ = 1) :
    eMorreySeminormPow (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      2 ((n : ℝ) - 2) (fderiv ℝ (fun x ↦ ⟪x, e₀⟫_ℝ)) ≤
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  have hu_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e₀⟫_ℝ) = innerSL ℝ e₀ := by
    ext x; simp [innerSL_apply_apply, real_inner_comm]
  have hfderiv_eq : ∀ x, ‖fderiv ℝ (fun x ↦ ⟪x, e₀⟫_ℝ) x‖ₑ = 1 := fun x ↦ by
    have hfd : fderiv ℝ (fun x ↦ ⟪x, e₀⟫_ℝ) x = innerSL ℝ e₀ := by
      rw [hu_eq]; exact ContinuousLinearMap.fderiv _
    rw [hfd, ← ofReal_norm, innerSL_apply_norm, he₀, ENNReal.ofReal_one]
  refine eMorreySeminormPow_le_iff.mpr fun c ρ hρ ↦ ?_
  rw [Measure.restrict_restrict measurableSet_closedBall,
    inter_comm (closedBall c ρ) (ball 0 1),
    setLIntegral_congr_fun (measurableSet_ball.inter measurableSet_closedBall)
      (fun x _ ↦ by rw [hfderiv_eq x, ENNReal.one_rpow]),
    setLIntegral_const, one_mul]
  rcases le_or_gt ρ 1 with hρ1 | h1ρ
  · have hvol_c : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ closedBall c ρ) ≤
        ENNReal.ofReal (ρ ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      (measure_mono inter_subset_right).trans
        (by rw [volume.addHaar_closedBall_eq_addHaar_ball, volume.addHaar_ball_of_pos c hρ,
          finrank_euclideanSpace_fin])
    calc ENNReal.ofReal (ρ ^ (-((n : ℝ) - 2))) * volume (ball 0 1 ∩ closedBall c ρ)
      _ ≤ ENNReal.ofReal (ρ ^ (-((n : ℝ) - 2))) *
            (ENNReal.ofReal (ρ ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
          gcongr
      _ = ENNReal.ofReal (ρ ^ (2 : ℝ)) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast ρ,
            ← Real.rpow_add hρ, show -((n : ℝ) - 2) + n = 2 by ring]
      _ ≤ 1 * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
          gcongr
          exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one hρ.le hρ1 (by norm_num))
      _ = volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := one_mul _
  · have hle1 : ρ ^ (-((n : ℝ) - 2)) ≤ 1 := by
      have h2n : -((n : ℝ) - 2) ≤ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos h1ρ.le h2n
    calc ENNReal.ofReal (ρ ^ (-((n : ℝ) - 2))) * volume (ball 0 1 ∩ closedBall c ρ)
      _ ≤ 1 * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
          mul_le_mul (ENNReal.ofReal_le_one.mpr hle1)
            (measure_mono inter_subset_left) zero_le zero_le
      _ = volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := one_mul _

/-- Non-vacuity witness on `ball (0 : EuclideanSpace ℝ (Fin n)) 1` (`n ≥ 2`): the linear
coordinate function `u x = ⟪x, EuclideanSpace.single 0 1⟫_ℝ` is smooth and satisfies
`0 < domainBmoSeminorm volume (ball 0 1) u < ∞` and
`0 < eMorreySeminorm (volume.restrict (ball 0 1)) 2 ((n : ℝ) - 2) (fderiv ℝ u) < ∞`. -/
theorem domainBmoSeminorm_ball_inner_pos_and_lt_top {n : ℕ} (hn : 2 ≤ n) :
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪x, e₀⟫_ℝ
    ContDiffOn ℝ 1 u (ball 0 1) ∧
    0 < domainBmoSeminorm volume (ball 0 1) u ∧
    domainBmoSeminorm volume (ball 0 1) u < ∞ ∧
    0 < eMorreySeminorm (volume.restrict (ball 0 1)) 2 ((n : ℝ) - 2) (fderiv ℝ u) ∧
    eMorreySeminorm (volume.restrict (ball 0 1)) 2 ((n : ℝ) - 2) (fderiv ℝ u) < ∞ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  intro e₀ u
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hu_eq : u = innerSL ℝ e₀ := by
    ext x; simp [u, innerSL_apply_apply, real_inner_comm]
  have hu_cd : ContDiff ℝ 1 u := by
    rw [hu_eq]; exact (innerSL ℝ e₀).contDiff
  have havg0 : ⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, u z = 0 := by
    have hneg_set : (fun z : EuclideanSpace ℝ (Fin n) ↦ -z) ⁻¹' ball 0 1 = ball 0 1 := by
      ext z; simp [mem_ball, dist_zero_right]
    have hneg_avg : ⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, u (-z) =
        ⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, u z := by
      simpa only [MeasurableEquiv.neg_apply, hneg_set] using
        TauCeti.setAverage_comp_preimage_of_map_eq_smul (e := MeasurableEquiv.neg _)
          (μ := volume) (ν := volume) (a := 1) (by simp) one_ne_zero ENNReal.one_ne_top u
          (ball 0 1)
    have hneg_eq : (⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, u (-z)) =
        -⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, u z := by
      have hfun : (fun z ↦ u (-z)) = fun z ↦ -u z := funext fun z ↦ inner_neg_left z e₀
      simp only [hfun, setAverage_eq, integral_neg, smul_neg]
    linarith
  have hbmo_pos : 0 < domainBmoSeminorm volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) u := by
    refine lt_of_lt_of_le ?_ (setLAverage_enorm_sub_setAverage_le_domainBmoSeminorm
      (y := 0) (r := 1) (mem_ball_self one_pos) one_pos)
    rw [inter_self, havg0, setLAverage_eq]
    have hvol_lt : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) < ∞ := measure_ball_lt_top
    have hsub : ball ((1 / 2 : ℝ) • e₀) (1 / 4) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      intro x hx
      rw [mem_ball, dist_zero_right]
      calc ‖x‖ = ‖(x - (1 / 2 : ℝ) • e₀) + (1 / 2 : ℝ) • e₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - (1 / 2 : ℝ) • e₀‖ + ‖(1 / 2 : ℝ) • e₀‖ := norm_add_le _ _
        _ < 1 / 4 + 1 / 2 := by
            refine add_lt_add_of_lt_of_le (mem_ball.mp hx) ?_
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
        _ < 1 := by norm_num
    have hlb : ENNReal.ofReal (1 / 4) * volume (ball ((1 / 2 : ℝ) • e₀) (1 / 4)) ≤
        ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖u x - 0‖ₑ ∂volume := by
      calc ENNReal.ofReal (1 / 4) * volume (ball ((1 / 2 : ℝ) • e₀) (1 / 4))
        _ = ∫⁻ _ in ball ((1 / 2 : ℝ) • e₀) (1 / 4), ENNReal.ofReal (1 / 4) ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in ball ((1 / 2 : ℝ) • e₀) (1 / 4), ‖u x - 0‖ₑ ∂volume := by
            refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
            rw [sub_zero, ← ofReal_norm, Real.norm_eq_abs]
            refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self (u x)))
            have h1 : u x = 1 / 2 + ⟪x - (1 / 2 : ℝ) • e₀, e₀⟫_ℝ := by
              calc u x = ⟪(1 / 2 : ℝ) • e₀ + (x - (1 / 2 : ℝ) • e₀), e₀⟫_ℝ := by
                    simp only [u]; congr 1; abel
                _ = 1 / 2 * ⟪e₀, e₀⟫_ℝ + ⟪x - (1 / 2 : ℝ) • e₀, e₀⟫_ℝ := by
                    rw [inner_add_left, real_inner_smul_left]
                _ = 1 / 2 + ⟪x - (1 / 2 : ℝ) • e₀, e₀⟫_ℝ := by
                    rw [real_inner_self_eq_norm_sq, he₀_norm]; norm_num
            have h2 : |⟪x - (1 / 2 : ℝ) • e₀, e₀⟫_ℝ| ≤ 1 / 4 := by
              calc |⟪x - (1 / 2 : ℝ) • e₀, e₀⟫_ℝ|
                _ ≤ ‖x - (1 / 2 : ℝ) • e₀‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
                _ ≤ 1 / 4 := by rw [he₀_norm, mul_one]; exact (mem_ball.mp hx).le
            linarith [(abs_le.mp h2).1]
        _ ≤ ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖u x - 0‖ₑ ∂volume :=
            lintegral_mono_set hsub
    refine ENNReal.div_pos (lt_of_lt_of_le (ENNReal.mul_pos (by simp) ?_) hlb).ne' hvol_lt.ne
    exact (measure_ball_pos volume _ (by norm_num)).ne'
  have hbmo_top : domainBmoSeminorm volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) u < ∞ := by
    refine (domainBmoSeminorm_le_two_mul_eLpNorm_top volume (ball 0 1) u).trans_lt ?_
    have heLp : eLpNorm u ⊤ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤ 1 := by
      rw [eLpNorm_exponent_top hu_cd.continuous.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_)
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |u x| ≤ ‖x‖ * ‖e₀‖ := abs_real_inner_le_norm x e₀
        _ ≤ 1 := by rw [he₀_norm, mul_one]; exact (mem_ball_zero_iff.mp hx).le
    exact ENNReal.mul_lt_top (by norm_num) (heLp.trans_lt ENNReal.one_lt_top)
  have hpow_top : eMorreySeminormPow (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      2 ((n : ℝ) - 2) (fderiv ℝ u) ≠ ∞ :=
    ((eMorreySeminormPow_ball_unit_fderiv_inner_le hn e₀ he₀_norm).trans_lt
      measure_ball_lt_top).ne
  have hmorrey_pos :
      0 < eMorreySeminorm (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
        2 ((n : ℝ) - 2) (fderiv ℝ u) := by
    rw [eMorreySeminorm_def]
    refine ENNReal.rpow_pos ?_ hpow_top
    have hfderiv_eq : ∀ x, ‖fderiv ℝ u x‖ₑ = 1 := fun x ↦ by
      have hfd : fderiv ℝ u x = innerSL ℝ e₀ := by
        rw [hu_eq]; exact ContinuousLinearMap.fderiv _
      rw [hfd, ← ofReal_norm, innerSL_apply_norm, he₀_norm, ENNReal.ofReal_one]
    have h1 := le_eMorreySeminormPow (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      (p := 2) (lam := (n : ℝ) - 2) (f := fderiv ℝ u) 0 one_pos
    rw [Real.one_rpow, ENNReal.ofReal_one, one_mul,
      Measure.restrict_restrict measurableSet_closedBall,
      inter_eq_right.mpr ball_subset_closedBall,
      setLIntegral_congr_fun measurableSet_ball (fun x _ ↦ by rw [hfderiv_eq x, ENNReal.one_rpow]),
      setLIntegral_const, one_mul] at h1
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).trans_le h1
  have hmorrey_top :
      eMorreySeminorm (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
        2 ((n : ℝ) - 2) (fderiv ℝ u) < ∞ := by
    rw [eMorreySeminorm_def]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hpow_top
  exact ⟨hu_cd.contDiffOn, hbmo_pos, hbmo_top, hmorrey_pos, hmorrey_top⟩

end Witnesses

end TauCeti.PDE
