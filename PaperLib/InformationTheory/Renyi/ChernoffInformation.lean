module

public import PaperLib.InformationTheory.Divergence.Contraction.FAlpha
public import PaperLib.InformationTheory.Renyi.SkewedBhattacharyya
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Chernoff Information and Divergence Bounds

Measure-theoretic and finite-alphabet (`PMF`) Chernoff information
$C(\mu \Vert \nu) = \sup_{\lambda \in (0, 1)} \mathcal{B}_\lambda(\mu \Vert \nu)$
defined as the supremum of skewed Bhattacharyya divergences over $\lambda \in (0, 1)$, together
with its fundamental properties and information-theoretic bounds.

## Main declarations

* `InformationTheory.chernoffInfo`, `InformationTheory.chernoffInfo_def`: measure-level Chernoff
  information in `ℝ≥0∞`.
* `InformationTheory.skewedBhattacharyyaDiv_le_chernoffInfo`,
  `InformationTheory.bhattacharyyaDist_le_chernoffInfo`: lower bounds by skewed and symmetric
  Bhattacharyya divergences.
* `InformationTheory.chernoffInfo_comm`, `InformationTheory.chernoffInfo_self`,
  `InformationTheory.chernoffInfo_eq_zero_iff`,
  `InformationTheory.chernoffInfo_eq_top_iff_mutuallySingular`: symmetry, identity of
  indiscernibles, and mutual-singularity characterization.
* `InformationTheory.chernoffInfo_map_le`, `InformationTheory.chernoffInfo_comp_right_le`,
  `InformationTheory.chernoffInfo_le_klDiv`: data-processing inequalities and KL upper bound.
* `InformationTheory.ofReal_neg_half_mul_log_one_sub_tvDist_sq_div_four_le_bhattacharyyaDist`,
  `InformationTheory.ofReal_neg_half_mul_log_one_sub_tvDist_sq_div_four_le_chernoffInfo`:
  Sason's total-variation lower bounds on Bhattacharyya distance and Chernoff information.
* `InformationTheory.fAlphaDiv_lt_one_of_not_mutuallySingular`,
  `InformationTheory.skewedBhattacharyyaDiv_eq_ofReal_neg_log_one_sub_fAlphaDiv`,
  `InformationTheory.chernoffInfo_eq_iSup_ofReal_neg_log_one_sub_fAlphaDiv`,
  `InformationTheory.toReal_chernoffInfo_eq_neg_log_one_sub_iSup_fAlphaDiv`: exact representation
  of Chernoff information via power-type $f_\lambda$-divergences.
* `InformationTheory.pmfChernoffInfo_eq_iSup`,
  `InformationTheory.exists_mem_Ioo_chernoffInfo_eq_skewedBhattacharyyaDiv`: finite-alphabet `PMF`
  supremum formula and interior attainment of the optimal Chernoff exponent.
* `InformationTheory.exists_bool_chernoffInfo_pos_lt_top`: non-vacuity witness on `Bool`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

open PaperLib.InformationTheory

namespace InformationTheory

/-! ### Measure-level Chernoff information and basic properties -/

section MeasureLevel

variable {X : Type*} [MeasurableSpace X]

/-- The **Chernoff information** $C(\mu \Vert \nu) \in [0, \infty]$ between two measures $\mu$
and $\nu$, defined as the supremum $\sup_{\lambda \in (0, 1)} \mathcal{B}_\lambda(\mu \Vert \nu)$
of the skewed Bhattacharyya divergences. -/
noncomputable def chernoffInfo (μ ν : Measure X) : ℝ≥0∞ :=
  ⨆ lam : Set.Ioo (0 : ℝ) 1, skewedBhattacharyyaDiv lam.1 μ ν

/-- Definitional unfolding of `chernoffInfo`. -/
theorem chernoffInfo_def (μ ν : Measure X) :
    chernoffInfo μ ν = ⨆ lam : Set.Ioo (0 : ℝ) 1, skewedBhattacharyyaDiv lam.1 μ ν := by rfl

/-- For any $\lambda \in (0, 1)$, the skewed Bhattacharyya divergence of order $\lambda$ is at
most the Chernoff information. -/
theorem skewedBhattacharyyaDiv_le_chernoffInfo {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (μ ν : Measure X) :
    skewedBhattacharyyaDiv lam μ ν ≤ chernoffInfo μ ν :=
  le_iSup (fun t : Set.Ioo (0 : ℝ) 1 ↦ skewedBhattacharyyaDiv t.1 μ ν) ⟨lam, hlam₀, hlam₁⟩

/-- The symmetric Bhattacharyya distance is at most the Chernoff information. -/
theorem bhattacharyyaDist_le_chernoffInfo (μ ν : Measure X) :
    bhattacharyyaDist μ ν ≤ chernoffInfo μ ν := by
  rw [← skewedBhattacharyyaDiv_half]
  exact skewedBhattacharyyaDiv_le_chernoffInfo (by norm_num) (by norm_num) μ ν

/-- **Symmetry of Chernoff information**: for $\sigma$-finite measures $\mu$ and $\nu$,
$C(\mu \Vert \nu) = C(\nu \Vert \mu)$. -/
theorem chernoffInfo_comm (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    chernoffInfo μ ν = chernoffInfo ν μ := by
  have hle (P Q : Measure X) [SigmaFinite P] [SigmaFinite Q] :
      chernoffInfo P Q ≤ chernoffInfo Q P := by
    refine iSup_le fun t ↦ ?_
    have h0 : 0 < 1 - t.1 := sub_pos.2 t.2.2
    have h1 : 1 - t.1 < 1 := sub_lt_self 1 t.2.1
    rw [show skewedBhattacharyyaDiv t.1 P Q = skewedBhattacharyyaDiv (1 - (1 - t.1)) P Q by
      ring_nf, skewedBhattacharyyaDiv_one_sub h0 h1]
    exact skewedBhattacharyyaDiv_le_chernoffInfo h0 h1 Q P
  exact le_antisymm (hle μ ν) (hle ν μ)

/-- Chernoff information of a probability measure with itself vanishes. -/
@[simp, grind =]
theorem chernoffInfo_self (μ : Measure X) [IsProbabilityMeasure μ] :
    chernoffInfo μ μ = 0 := by
  refine le_antisymm (iSup_le fun t ↦ ?_) zero_le
  exact (skewedBhattacharyyaDiv_self μ t.2.1.le).le

/-- **Positive definiteness of Chernoff information**: for probability measures $\mu$ and $\nu$,
$C(\mu \Vert \nu) = 0$ if and only if $\mu = \nu$. -/
theorem chernoffInfo_eq_zero_iff (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    chernoffInfo μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ chernoffInfo_self ν⟩
  have hb : bhattacharyyaDist μ ν = 0 :=
    le_antisymm ((bhattacharyyaDist_le_chernoffInfo μ ν).trans_eq h) zero_le
  exact bhattacharyyaDist_eq_zero_iff.1 hb

private lemma exists_nat_measure_pos_inv_le_rnDeriv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hns : ¬ μ ⟂ₘ ν) :
    ∃ n : ℕ, 0 < ν {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ.rnDeriv ν x} := by
  have hpos0 : ν {x | 0 < μ.rnDeriv ν x} ≠ 0 := by
    rw [← hellingerIntegral_zero]
    exact (hellingerIntegral_eq_zero_iff le_rfl zero_le_one).not.mpr hns
  have hunion : {x | 0 < μ.rnDeriv ν x} =
      ⋃ n : ℕ, {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ.rnDeriv ν x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      by_cases htop : μ.rnDeriv ν x = ∞
      · exact ⟨0, by simp [htop]⟩
      · have hpos_real : 0 < (μ.rnDeriv ν x).toReal := ENNReal.toReal_pos hx.ne' htop
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos_real
        refine ⟨n, ?_⟩
        have hcast : ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]
        rw [hcast, ← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal hn.le
    · rintro ⟨n, hn⟩
      have hinv : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
        ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
      exact hinv.trans_le hn
  by_contra hall
  push Not at hall
  have hzero : ∀ n : ℕ, ν {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ.rnDeriv ν x} = 0 :=
    fun n ↦ le_antisymm (hall n) zero_le
  apply hpos0
  rw [hunion]
  exact measure_iUnion_null hzero

private lemma chernoffInfo_lt_top_of_not_mutuallySingular {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hns : ¬ μ ⟂ₘ ν) :
    chernoffInfo μ ν < ∞ := by
  obtain ⟨n, hE_pos⟩ := exists_nat_measure_pos_inv_le_rnDeriv hns
  set E : Set X := {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ.rnDeriv ν x}
  set a : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹
  set c : ℝ≥0∞ := a * ν E
  have ha_pos : 0 < a :=
    ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
  have ha_le_one : a ≤ 1 := by
    refine ENNReal.inv_le_one.2 ?_
    exact le_add_self
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (μ.measurable_rnDeriv ν)
  have hE_le_one : ν E ≤ 1 := (measure_mono (Set.subset_univ E)).trans_eq measure_univ
  have hc_pos : 0 < c := ENNReal.mul_pos ha_pos.ne' hE_pos.ne'
  have hc_le_one : c ≤ 1 := (mul_le_mul' ha_le_one hE_le_one).trans_eq (mul_one 1)
  have hc_ne_top : c ≠ ∞ := (hc_le_one.trans_lt ENNReal.one_lt_top).ne
  have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_ne_top
  suffices hbd : chernoffInfo μ ν ≤ ENNReal.ofReal (-Real.log c.toReal) from
    hbd.trans_lt ENNReal.ofReal_lt_top
  refine iSup_le fun t ↦ ?_
  have ht₀ : 0 < t.1 := t.2.1
  have ht₁ : t.1 < 1 := t.2.2
  have hpt : ∀ x ∈ E, a ≤ μ.rnDeriv ν x ^ t.1 := by
    intro x hx
    rcases le_total (μ.rnDeriv ν x) 1 with hx1 | h1x
    · have hrpow : μ.rnDeriv ν x ^ (1 : ℝ) ≤ μ.rnDeriv ν x ^ t.1 :=
        ENNReal.rpow_le_rpow_of_exponent_ge hx1 ht₁.le
      rw [ENNReal.rpow_one] at hrpow
      exact hx.trans hrpow
    · have hrpow : (1 : ℝ≥0∞) ^ t.1 ≤ μ.rnDeriv ν x ^ t.1 :=
        ENNReal.rpow_le_rpow h1x ht₀.le
      rw [ENNReal.one_rpow] at hrpow
      exact ha_le_one.trans hrpow
  have hc_le_coeff : c ≤ skewedBhattacharyyaCoeff t.1 μ ν := by
    rw [skewedBhattacharyyaCoeff_def, hellingerIntegral_of_pos_of_le_one ht₀ ht₁.le]
    calc c = ∫⁻ _ in E, a ∂ν := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in E, μ.rnDeriv ν x ^ t.1 ∂ν := setLIntegral_mono' hE_meas hpt
      _ ≤ ∫⁻ x, μ.rnDeriv ν x ^ t.1 ∂ν := setLIntegral_le_lintegral _ _
  have hcoeff_le_one : skewedBhattacharyyaCoeff t.1 μ ν ≤ 1 :=
    skewedBhattacharyyaCoeff_le_one ht₁.le
  have hcoeff_ne0 : skewedBhattacharyyaCoeff t.1 μ ν ≠ 0 :=
    (hc_pos.trans_le hc_le_coeff).ne'
  have hcoeff_ne_top : skewedBhattacharyyaCoeff t.1 μ ν ≠ ∞ :=
    (hcoeff_le_one.trans_lt ENNReal.one_lt_top).ne
  rw [skewedBhattacharyyaDiv_of_coeff_ne_zero hcoeff_ne0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc_toReal_le : c.toReal ≤ (skewedBhattacharyyaCoeff t.1 μ ν).toReal :=
    ENNReal.toReal_mono hcoeff_ne_top hc_le_coeff
  exact neg_le_neg (Real.log_le_log hc_real_pos hc_toReal_le)

/-- **Singularity characterization of Chernoff information**: for probability measures $\mu$ and
$\nu$, $C(\mu \Vert \nu) = \infty$ if and only if $\mu \perp \nu$. -/
theorem chernoffInfo_eq_top_iff_mutuallySingular (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    chernoffInfo μ ν = ∞ ↔ μ ⟂ₘ ν := by
  refine ⟨fun htop ↦ ?_, fun hsing ↦ ?_⟩
  · by_contra hns
    exact (chernoffInfo_lt_top_of_not_mutuallySingular hns).ne htop
  · have hb : bhattacharyyaDist μ ν = ∞ :=
      bhattacharyyaDist_eq_top_iff_mutuallySingular.2 hsing
    exact top_unique (hb ▸ bhattacharyyaDist_le_chernoffInfo μ ν)

/-- **Data-processing inequality for measurable maps**: for probability measures $\mu, \nu$ and
any measurable map $g : X \to Y$, $C(g_* \mu \Vert g_* \nu) \le C(\mu \Vert \nu)$. -/
theorem chernoffInfo_map_le {Y : Type*} [MeasurableSpace Y] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : X → Y} (hg : Measurable g) :
    chernoffInfo (μ.map g) (ν.map g) ≤ chernoffInfo μ ν := by
  refine iSup_le fun t ↦ ?_
  have hstep : skewedBhattacharyyaDiv t.1 (μ.map g) (ν.map g) ≤
      skewedBhattacharyyaDiv t.1 μ ν := by
    rw [skewedBhattacharyyaDiv_eq_mul_renyiDiv t.2.1 t.2.2,
      skewedBhattacharyyaDiv_eq_mul_renyiDiv t.2.1 t.2.2]
    exact mul_le_mul_right (renyiDiv_map_le (ENNReal.ofReal t.1) hg) _
  exact hstep.trans (skewedBhattacharyyaDiv_le_chernoffInfo t.2.1 t.2.2 μ ν)

/-- **Data-processing inequality for Markov kernels**: for probability measures $\mu, \nu$ and
any Markov kernel $\kappa : \mathrm{Kernel}\ X\ Y$,
$C(\kappa \circ \mu \Vert \kappa \circ \nu) \le C(\mu \Vert \nu)$. -/
theorem chernoffInfo_comp_right_le {Y : Type*} [MeasurableSpace Y] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (κ : Kernel X Y) [IsMarkovKernel κ] :
    chernoffInfo (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ chernoffInfo μ ν := by
  refine iSup_le fun t ↦ ?_
  have hstep : skewedBhattacharyyaDiv t.1 (κ ∘ₘ μ) (κ ∘ₘ ν) ≤
      skewedBhattacharyyaDiv t.1 μ ν := by
    rw [skewedBhattacharyyaDiv_eq_mul_renyiDiv t.2.1 t.2.2,
      skewedBhattacharyyaDiv_eq_mul_renyiDiv t.2.1 t.2.2]
    exact mul_le_mul_right (renyiDiv_comp_right_le (ENNReal.ofReal t.1) κ) _
  exact hstep.trans (skewedBhattacharyyaDiv_le_chernoffInfo t.2.1 t.2.2 μ ν)

/-- **Kullback–Leibler upper bound**: for probability measures $\mu$ and $\nu$,
$C(\mu \Vert \nu) \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem chernoffInfo_le_klDiv (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    chernoffInfo μ ν ≤ klDiv μ ν := by
  refine iSup_le fun t ↦ ?_
  have h1 : ENNReal.ofReal (1 - t.1) ≤ 1 := ENNReal.ofReal_le_one.2 (sub_le_self 1 t.2.1.le)
  calc skewedBhattacharyyaDiv t.1 μ ν
      ≤ ENNReal.ofReal (1 - t.1) * klDiv μ ν := skewedBhattacharyyaDiv_le_mul_klDiv t.2.1 t.2.2
    _ ≤ 1 * klDiv μ ν := mul_le_mul_left h1 _
    _ = klDiv μ ν := one_mul _

end MeasureLevel

/-! ### Sason's total-variation lower bounds -/

section SasonInequality

variable {X : Type*} [MeasurableSpace X]

/-- **Sason's inequality for Bhattacharyya distance**: for probability measures $\mu$ and $\nu$,
$-\frac{1}{2} \log(1 - \mathrm{TV}(\mu, \nu)^2 / 4) \le \mathcal{B}_{1/2}(\mu \Vert \nu)$. -/
theorem ofReal_neg_half_mul_log_one_sub_tvDist_sq_div_four_le_bhattacharyyaDist
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (-(1 / 2 : ℝ) * Real.log (1 - tvDist μ ν ^ 2 / 4)) ≤
      bhattacharyyaDist μ ν := by
  by_cases h0 : ehellingerAffinity μ ν = 0
  · rw [bhattacharyyaDist_of_ehellingerAffinity_eq_zero h0]
    exact le_top
  · have haff_eq : ehellingerAffinity μ ν = ENNReal.ofReal (hellingerAffinity μ ν) :=
      ehellingerAffinity_eq_ofReal_hellingerAffinity
    have haff_pos : 0 < hellingerAffinity μ ν := by
      rw [haff_eq] at h0
      exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h0)
    have hlecam := tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity μ ν
    have hsq_le : hellingerAffinity μ ν ^ 2 ≤ 1 - tvDist μ ν ^ 2 / 4 := by linarith
    have hsq_pos : 0 < hellingerAffinity μ ν ^ 2 := sq_pos_of_pos haff_pos
    have hlog_le : Real.log (hellingerAffinity μ ν ^ 2) ≤ Real.log (1 - tvDist μ ν ^ 2 / 4) :=
      Real.log_le_log hsq_pos hsq_le
    have hlog_sq : Real.log (hellingerAffinity μ ν ^ 2) = 2 * Real.log (hellingerAffinity μ ν) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    have hreal_le : -(1 / 2 : ℝ) * Real.log (1 - tvDist μ ν ^ 2 / 4) ≤
        -Real.log (hellingerAffinity μ ν) := by
      linarith
    rw [bhattacharyyaDist_of_ehellingerAffinity_ne_zero h0, haff_eq,
      ENNReal.toReal_ofReal haff_pos.le]
    exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Sason's inequality for Chernoff information**: for probability measures $\mu$ and $\nu$,
$-\frac{1}{2} \log(1 - \mathrm{TV}(\mu, \nu)^2 / 4) \le C(\mu \Vert \nu)$. -/
theorem ofReal_neg_half_mul_log_one_sub_tvDist_sq_div_four_le_chernoffInfo
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (-(1 / 2 : ℝ) * Real.log (1 - tvDist μ ν ^ 2 / 4)) ≤ chernoffInfo μ ν :=
  (ofReal_neg_half_mul_log_one_sub_tvDist_sq_div_four_le_bhattacharyyaDist μ ν).trans
    (bhattacharyyaDist_le_chernoffInfo μ ν)

end SasonInequality

/-! ### Power-type $f_\alpha$-divergence representation of Chernoff information -/

section FAlphaRepresentation

variable {X : Type*} [MeasurableSpace X]

/-- For probability measures $\mu \ll \nu$ that are not mutually singular and $\lambda \in (0, 1)$,
the power divergence $D_{f_\lambda}(\mu \Vert \nu)$ is strictly less than $1$. -/
theorem fAlphaDiv_lt_one_of_not_mutuallySingular {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (hns : ¬ μ ⟂ₘ ν) :
    fAlphaDiv lam μ ν < 1 := by
  have hsum := fAlphaDiv_add_hellingerIntegral_eq_one_of_lt_one hlam₀ hlam₁ μ ν hμν
  have hf_ne_top : fAlphaDiv lam μ ν ≠ ∞ :=
    ((le_self_add.trans_eq hsum).trans_lt ENNReal.one_lt_top).ne
  have hH_ne0 : hellingerIntegral lam μ ν ≠ 0 :=
    (hellingerIntegral_eq_zero_iff hlam₀.le hlam₁.le).not.mpr hns
  exact (ENNReal.lt_add_right hf_ne_top hH_ne0).trans_eq hsum

/-- For probability measures $\mu \ll \nu$ that are not mutually singular and $\lambda \in (0, 1)$,
$\mathcal{B}_\lambda(\mu \Vert \nu) = -\log(1 - D_{f_\lambda}(\mu \Vert \nu))$. -/
theorem skewedBhattacharyyaDiv_eq_ofReal_neg_log_one_sub_fAlphaDiv {lam : ℝ}
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) (hns : ¬ μ ⟂ₘ ν) :
    skewedBhattacharyyaDiv lam μ ν =
      ENNReal.ofReal (-Real.log (1 - (fAlphaDiv lam μ ν).toReal)) := by
  have hsum := fAlphaDiv_add_hellingerIntegral_eq_one_of_lt_one hlam₀ hlam₁ μ ν hμν
  have hf_lt : fAlphaDiv lam μ ν < 1 :=
    fAlphaDiv_lt_one_of_not_mutuallySingular hlam₀ hlam₁ μ ν hμν hns
  have hf_ne_top : fAlphaDiv lam μ ν ≠ ∞ := (hf_lt.trans ENNReal.one_lt_top).ne
  have hH_ne0 : hellingerIntegral lam μ ν ≠ 0 :=
    (hellingerIntegral_eq_zero_iff hlam₀.le hlam₁.le).not.mpr hns
  have hH_le_one : hellingerIntegral lam μ ν ≤ 1 := hellingerIntegral_le_one hlam₁.le
  have hH_ne_top : hellingerIntegral lam μ ν ≠ ∞ := (hH_le_one.trans_lt ENNReal.one_lt_top).ne
  have htr : (fAlphaDiv lam μ ν).toReal + (hellingerIntegral lam μ ν).toReal = 1 := by
    have h := congrArg ENNReal.toReal hsum
    rwa [ENNReal.toReal_add hf_ne_top hH_ne_top, ENNReal.toReal_one] at h
  have hcoeff_ne0 : skewedBhattacharyyaCoeff lam μ ν ≠ 0 := by
    rw [skewedBhattacharyyaCoeff_def]
    exact hH_ne0
  rw [skewedBhattacharyyaDiv_of_coeff_ne_zero hcoeff_ne0, skewedBhattacharyyaCoeff_def,
    show (hellingerIntegral lam μ ν).toReal = 1 - (fAlphaDiv lam μ ν).toReal by linarith]

/-- For probability measures $\mu \ll \nu$ that are not mutually singular, Chernoff information is
expressed via $f_\lambda$-divergences as
$C(\mu \Vert \nu) = \sup_{\lambda \in (0, 1)} (-\log(1 - D_{f_\lambda}(\mu \Vert \nu)))$. -/
theorem chernoffInfo_eq_iSup_ofReal_neg_log_one_sub_fAlphaDiv (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) (hns : ¬ μ ⟂ₘ ν) :
    chernoffInfo μ ν =
      ⨆ lam : Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (-Real.log (1 - (fAlphaDiv lam.1 μ ν).toReal)) := by
  rw [chernoffInfo_def]
  refine iSup_congr fun lam ↦ ?_
  exact skewedBhattacharyyaDiv_eq_ofReal_neg_log_one_sub_fAlphaDiv lam.2.1 lam.2.2 μ ν hμν hns

/-- For probability measures $\mu \ll \nu$ that are not mutually singular, the real-valued Chernoff
information satisfies
$C(\mu \Vert \nu) = -\log\bigl(1 - \sup_{\lambda \in (0, 1)} D_{f_\lambda}(\mu \Vert \nu)\bigr)$. -/
theorem toReal_chernoffInfo_eq_neg_log_one_sub_iSup_fAlphaDiv (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) (hns : ¬ μ ⟂ₘ ν) :
    (chernoffInfo μ ν).toReal =
      -Real.log (1 - ⨆ lam : Set.Ioo (0 : ℝ) 1, (fAlphaDiv lam.1 μ ν).toReal) := by
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  set M : ℝ := (chernoffInfo μ ν).toReal
  set S : ℝ := ⨆ lam : Set.Ioo (0 : ℝ) 1, (fAlphaDiv lam.1 μ ν).toReal
  have hfin : chernoffInfo μ ν ≠ ∞ := (chernoffInfo_lt_top_of_not_mutuallySingular hns).ne
  have hC_eq : chernoffInfo μ ν = ENNReal.ofReal M := (ENNReal.ofReal_toReal hfin).symm
  have hpt_le : ∀ lam : Set.Ioo (0 : ℝ) 1,
      (fAlphaDiv lam.1 μ ν).toReal ≤ 1 - Real.exp (-M) := by
    intro lam
    have hf_lt : fAlphaDiv lam.1 μ ν < 1 :=
      fAlphaDiv_lt_one_of_not_mutuallySingular lam.2.1 lam.2.2 μ ν hμν hns
    have hf_real_lt : (fAlphaDiv lam.1 μ ν).toReal < 1 := by
      simpa using (ENNReal.toReal_strict_mono ENNReal.one_ne_top hf_lt)
    have h1f_pos : 0 < 1 - (fAlphaDiv lam.1 μ ν).toReal := sub_pos.2 hf_real_lt
    have h1f_le_one : 1 - (fAlphaDiv lam.1 μ ν).toReal ≤ 1 :=
      sub_le_self 1 ENNReal.toReal_nonneg
    have hlog_nonneg : 0 ≤ -Real.log (1 - (fAlphaDiv lam.1 μ ν).toReal) :=
      neg_nonneg.2 (Real.log_nonpos h1f_pos.le h1f_le_one)
    have hdiv_le : skewedBhattacharyyaDiv lam.1 μ ν ≤ chernoffInfo μ ν :=
      skewedBhattacharyyaDiv_le_chernoffInfo lam.2.1 lam.2.2 μ ν
    rw [skewedBhattacharyyaDiv_eq_ofReal_neg_log_one_sub_fAlphaDiv lam.2.1 lam.2.2 μ ν hμν hns,
      hC_eq] at hdiv_le
    have hreal_le : -Real.log (1 - (fAlphaDiv lam.1 μ ν).toReal) ≤ M :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hdiv_le
    have hexp_le : Real.exp (-M) ≤ 1 - (fAlphaDiv lam.1 μ ν).toReal := by
      have h := Real.exp_le_exp.2 (neg_le_neg hreal_le)
      rwa [neg_neg, Real.exp_log h1f_pos] at h
    linarith
  have hS_le_bd : S ≤ 1 - Real.exp (-M) := ciSup_le hpt_le
  have hS_lt_one : S < 1 := by linarith [Real.exp_pos (-M)]
  have h1S_pos : 0 < 1 - S := sub_pos.2 hS_lt_one
  have hS_nonneg : 0 ≤ S := by
    have hbdd : BddAbove (Set.range fun lam : Set.Ioo (0 : ℝ) 1 ↦ (fAlphaDiv lam.1 μ ν).toReal) :=
      ⟨1 - Real.exp (-M), Set.forall_mem_range.2 hpt_le⟩
    exact le_trans ENNReal.toReal_nonneg
      (le_ciSup hbdd ⟨1 / 2, by norm_num, by norm_num⟩)
  have h1S_le_one : 1 - S ≤ 1 := sub_le_self 1 hS_nonneg
  have hlogS_nonneg : 0 ≤ -Real.log (1 - S) := neg_nonneg.2 (Real.log_nonpos h1S_pos.le h1S_le_one)
  have hle : M ≤ -Real.log (1 - S) := by
    have hC_le : chernoffInfo μ ν ≤ ENNReal.ofReal (-Real.log (1 - S)) := by
      rw [chernoffInfo_eq_iSup_ofReal_neg_log_one_sub_fAlphaDiv μ ν hμν hns]
      refine iSup_le fun lam ↦ ENNReal.ofReal_le_ofReal ?_
      have hbdd :
          BddAbove (Set.range fun t : Set.Ioo (0 : ℝ) 1 ↦ (fAlphaDiv t.1 μ ν).toReal) :=
        ⟨1 - Real.exp (-M), Set.forall_mem_range.2 hpt_le⟩
      have hlam_le : (fAlphaDiv lam.1 μ ν).toReal ≤ S := le_ciSup hbdd lam
      exact neg_le_neg (Real.log_le_log h1S_pos (by linarith))
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hC_le
    rwa [ENNReal.toReal_ofReal hlogS_nonneg] at htoReal
  have hge : -Real.log (1 - S) ≤ M := by
    have hexp_le : Real.exp (-M) ≤ 1 - S := by linarith
    have hlog := (Real.le_log_iff_exp_le h1S_pos).2 hexp_le
    linarith
  exact le_antisymm hle hge

end FAlphaRepresentation

/-! ### Finite-alphabet `PMF` supremum and interior attainment -/

section FinitePMF

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma pmf_not_mutuallySingular_of_forall_zero_iff {P Q : PMF X}
    (hsupp : ∀ x : X, P x = 0 ↔ Q x = 0) :
    ¬ P.toMeasure ⟂ₘ Q.toMeasure := by
  intro hsing
  obtain ⟨S, hS, hPS, hQSc⟩ := hsing
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  have hPx₀ : P x₀ ≠ 0 := (P.mem_support_iff x₀).1 hx₀
  have hQx₀ : Q x₀ ≠ 0 := (mt (hsupp x₀).2) hPx₀
  by_cases hxS : x₀ ∈ S
  · have hle : P.toMeasure {x₀} ≤ P.toMeasure S := measure_mono (Set.singleton_subset_iff.2 hxS)
    rw [hPS, nonpos_iff_eq_zero, P.toMeasure_apply_singleton x₀ (measurableSet_singleton x₀)] at hle
    exact hPx₀ hle
  · have hle : Q.toMeasure {x₀} ≤ Q.toMeasure Sᶜ :=
      measure_mono (Set.singleton_subset_iff.2 hxS)
    rw [hQSc, nonpos_iff_eq_zero,
      Q.toMeasure_apply_singleton x₀ (measurableSet_singleton x₀)] at hle
    exact hQx₀ hle

private lemma pmfSkewedBhattacharyyaCoeff_pos_of_not_mutuallySingular [Fintype X] {P Q : PMF X}
    (hns : ¬ P.toMeasure ⟂ₘ Q.toMeasure) {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1) :
    0 < pmfSkewedBhattacharyyaCoeff lam P Q := by
  have hH_ne0 : skewedBhattacharyyaCoeff lam P.toMeasure Q.toMeasure ≠ 0 := by
    rw [skewedBhattacharyyaCoeff_def]
    exact (hellingerIntegral_eq_zero_iff hlam₀.le hlam₁.le).not.mpr hns
  rw [← ofReal_pmfSkewedBhattacharyyaCoeff hlam₀ hlam₁ P Q] at hH_ne0
  exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hH_ne0)

/-- For finite-alphabet probability mass functions $P, Q$ that are not mutually singular,
$C(P \Vert Q) = \sup_{\lambda \in (0, 1)} \mathcal{B}_\lambda^{\mathrm{PMF}}(P \Vert Q)$. -/
theorem pmfChernoffInfo_eq_iSup [Fintype X] {P Q : PMF X} (hns : ¬ P.toMeasure ⟂ₘ Q.toMeasure) :
    chernoffInfo P.toMeasure Q.toMeasure =
      ⨆ lam : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (pmfSkewedBhattacharyyaDiv lam.1 P Q) := by
  rw [chernoffInfo_def]
  refine iSup_congr fun lam ↦ ?_
  have hpos := pmfSkewedBhattacharyyaCoeff_pos_of_not_mutuallySingular hns lam.2.1 lam.2.2
  exact (ofReal_pmfSkewedBhattacharyyaDiv lam.2.1 lam.2.2 hpos).symm

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma pmfSkewedBhattacharyyaCoeff_zero [Fintype X] (P Q : PMF X) :
    pmfSkewedBhattacharyyaCoeff 0 P Q = 1 := by
  rw [pmfSkewedBhattacharyyaCoeff_def]
  simp only [Real.rpow_zero, sub_zero, Real.rpow_one, one_mul]
  have hsum_enn : ∑ x : X, Q x = 1 := by
    simpa [tsum_fintype] using Q.tsum_coe
  have hsum_real := congrArg ENNReal.toReal hsum_enn
  rwa [ENNReal.toReal_sum (fun x _ ↦ Q.apply_ne_top x), ENNReal.toReal_one] at hsum_real

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma pmfSkewedBhattacharyyaCoeff_one [Fintype X] (P Q : PMF X) :
    pmfSkewedBhattacharyyaCoeff 1 P Q = 1 := by
  rw [pmfSkewedBhattacharyyaCoeff_def]
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
  have hsum_enn : ∑ x : X, P x = 1 := by
    simpa [tsum_fintype] using P.tsum_coe
  have hsum_real := congrArg ENNReal.toReal hsum_enn
  rwa [ENNReal.toReal_sum (fun x _ ↦ P.apply_ne_top x), ENNReal.toReal_one] at hsum_real

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma continuous_pmfSkewedBhattacharyyaCoeff [Fintype X] {P Q : PMF X}
    (hsupp : ∀ x : X, P x = 0 ↔ Q x = 0) :
    Continuous (fun lam : ℝ ↦ pmfSkewedBhattacharyyaCoeff lam P Q) := by
  simp_rw [pmfSkewedBhattacharyyaCoeff_def]
  refine continuous_finsetSum Finset.univ fun x _ ↦ ?_
  by_cases hPx : P x = 0
  · have hQx : Q x = 0 := (hsupp x).1 hPx
    have hfun : (fun lam : ℝ ↦ (P x).toReal ^ lam * (Q x).toReal ^ (1 - lam)) = fun _ ↦ 0 := by
      ext lam
      simp only [hPx, hQx, ENNReal.toReal_zero]
      by_cases hlam : lam = 0
      · subst hlam
        simp
      · rw [Real.zero_rpow hlam, zero_mul]
    rw [hfun]
    exact continuous_const
  · have hQx : Q x ≠ 0 := (mt (hsupp x).2) hPx
    have hP_pos : (P x).toReal ≠ 0 := (ENNReal.toReal_pos hPx (P.apply_ne_top x)).ne'
    have hQ_pos : (Q x).toReal ≠ 0 := (ENNReal.toReal_pos hQx (Q.apply_ne_top x)).ne'
    exact (continuous_const.rpow continuous_id (fun _ ↦ Or.inl hP_pos)).mul
      (continuous_const.rpow (continuous_const.sub continuous_id) (fun _ ↦ Or.inl hQ_pos))

/-- **Attainment of Chernoff information on finite alphabets**: for distinct finite-alphabet
probability mass functions $P \neq Q$ with common support ($\forall x,\ P(x) = 0 \iff Q(x) = 0$),
there exists an interior exponent $\lambda \in (0, 1)$ attaining
$C(P \Vert Q) = \mathcal{B}_\lambda(P \Vert Q)$. -/
theorem exists_mem_Ioo_chernoffInfo_eq_skewedBhattacharyyaDiv [Finite X] {P Q : PMF X}
    (hsupp : ∀ x : X, P x = 0 ↔ Q x = 0) (hne : P ≠ Q) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      chernoffInfo P.toMeasure Q.toMeasure =
        skewedBhattacharyyaDiv lam P.toMeasure Q.toMeasure := by
  let _ : Fintype X := Fintype.ofFinite X
  have hns : ¬ P.toMeasure ⟂ₘ Q.toMeasure :=
    pmf_not_mutuallySingular_of_forall_zero_iff hsupp
  have hcont : ContinuousOn (fun lam : ℝ ↦ pmfSkewedBhattacharyyaCoeff lam P Q) (Set.Icc 0 1) :=
    (continuous_pmfSkewedBhattacharyyaCoeff hsupp).continuousOn
  have hne_Icc : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨lam₀, hlam₀_mem, hlam₀_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hcont
  have hhalf_lt_one : pmfSkewedBhattacharyyaCoeff (1 / 2) P Q < 1 := by
    have hne_meas : P.toMeasure ≠ Q.toMeasure := PMF.toMeasure_injective.ne hne
    have hH_ne_one : hellingerIntegral (1 / 2) P.toMeasure Q.toMeasure ≠ 1 :=
      (hellingerIntegral_eq_one_iff (by norm_num) (by norm_num)).not.mpr hne_meas
    have hH_lt_one : hellingerIntegral (1 / 2) P.toMeasure Q.toMeasure < 1 :=
      lt_of_le_of_ne (hellingerIntegral_le_one (by norm_num)) hH_ne_one
    rw [← skewedBhattacharyyaCoeff_def,
      ← ofReal_pmfSkewedBhattacharyyaCoeff (by norm_num) (by norm_num) P Q,
      ← ENNReal.ofReal_one] at hH_lt_one
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 hH_lt_one
  have hmin_lt_one : pmfSkewedBhattacharyyaCoeff lam₀ P Q < 1 :=
    (hlam₀_min ⟨by norm_num, by norm_num⟩).trans_lt hhalf_lt_one
  have hlam₀_ne0 : lam₀ ≠ 0 := by
    intro h0
    rw [h0, pmfSkewedBhattacharyyaCoeff_zero] at hmin_lt_one
    exact (lt_irrefl (1 : ℝ)) hmin_lt_one
  have hlam₀_ne1 : lam₀ ≠ 1 := by
    intro h1
    rw [h1, pmfSkewedBhattacharyyaCoeff_one] at hmin_lt_one
    exact (lt_irrefl (1 : ℝ)) hmin_lt_one
  have hlam₀_Ioo : lam₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hlam₀_mem.1 hlam₀_ne0.symm, lt_of_le_of_ne hlam₀_mem.2 hlam₀_ne1⟩
  refine ⟨lam₀, hlam₀_Ioo, le_antisymm ?_ ?_⟩
  · rw [pmfChernoffInfo_eq_iSup hns]
    refine iSup_le fun lam ↦ ?_
    have hpos₀ : 0 < pmfSkewedBhattacharyyaCoeff lam₀ P Q :=
      pmfSkewedBhattacharyyaCoeff_pos_of_not_mutuallySingular hns hlam₀_Ioo.1 hlam₀_Ioo.2
    have hle_coeff : pmfSkewedBhattacharyyaCoeff lam₀ P Q ≤
        pmfSkewedBhattacharyyaCoeff lam.1 P Q :=
      hlam₀_min ⟨lam.2.1.le, lam.2.2.le⟩
    rw [← ofReal_pmfSkewedBhattacharyyaDiv hlam₀_Ioo.1 hlam₀_Ioo.2 hpos₀]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pmfSkewedBhattacharyyaDiv_def, pmfSkewedBhattacharyyaDiv_def]
    exact neg_le_neg (Real.log_le_log hpos₀ hle_coeff)
  · exact skewedBhattacharyyaDiv_le_chernoffInfo hlam₀_Ioo.1 hlam₀_Ioo.2 P.toMeasure Q.toMeasure

end FinitePMF

/-! ### Non-vacuity witness on `Bool` -/

section Witness

private noncomputable def boolPMF (a : ℝ≥0) (ha : a ≤ 1) : PMF Bool :=
  ⟨fun b : Bool ↦ if b then (a : ℝ≥0∞) else ((1 - a : ℝ≥0) : ℝ≥0∞), by
    convert hasSum_fintype _
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le ha, ENNReal.coe_one]⟩

private lemma boolPMF_apply_true (a : ℝ≥0) (ha : a ≤ 1) :
    boolPMF a ha true = (a : ℝ≥0∞) := rfl

private lemma boolPMF_apply_false (a : ℝ≥0) (ha : a ≤ 1) :
    boolPMF a ha false = ((1 - a : ℝ≥0) : ℝ≥0∞) := rfl

/-- Explicit non-vacuity witness on `Bool`: there exist probability mass functions `P, Q` with
strictly positive and finite Chernoff information dominating their Bhattacharyya distance. -/
theorem exists_bool_chernoffInfo_pos_lt_top :
    ∃ P Q : PMF Bool,
      0 < chernoffInfo P.toMeasure Q.toMeasure ∧
      chernoffInfo P.toMeasure Q.toMeasure < ∞ ∧
      bhattacharyyaDist P.toMeasure Q.toMeasure ≤ chernoffInfo P.toMeasure Q.toMeasure := by
  have h14 : (1 / 4 : ℝ≥0) ≤ 1 := by exact_mod_cast (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have h34 : (3 / 4 : ℝ≥0) ≤ 1 := by exact_mod_cast (by norm_num : (3 / 4 : ℝ) ≤ 1)
  let P : PMF Bool := boolPMF (1 / 4) h14
  let Q : PMF Bool := boolPMF (3 / 4) h34
  have hne : P ≠ Q := by
    intro heq
    have htrue := congrArg (fun p : PMF Bool ↦ p true) heq
    rw [boolPMF_apply_true, boolPMF_apply_true] at htrue
    have htrue_real := congrArg ENNReal.toReal htrue
    norm_num at htrue_real
  have hns : ¬ P.toMeasure ⟂ₘ Q.toMeasure := by
    refine pmf_not_mutuallySingular_of_forall_zero_iff fun b ↦ ?_
    cases b
    · rw [boolPMF_apply_false, boolPMF_apply_false]
      constructor <;> intro h0
      · exfalso
        have h1 : (1 - (1 / 4 : ℝ≥0)) = 0 := ENNReal.coe_eq_zero.1 h0
        exact (by norm_num : ¬ ((1 : ℝ≥0) ≤ 1 / 4)) (tsub_eq_zero_iff_le.1 h1)
      · exfalso
        have h1 : (1 - (3 / 4 : ℝ≥0)) = 0 := ENNReal.coe_eq_zero.1 h0
        exact (by norm_num : ¬ ((1 : ℝ≥0) ≤ 3 / 4)) (tsub_eq_zero_iff_le.1 h1)
    · rw [boolPMF_apply_true, boolPMF_apply_true]
      constructor <;> intro h0 <;> norm_num at h0
  refine ⟨P, Q, ?_, ?_, bhattacharyyaDist_le_chernoffInfo P.toMeasure Q.toMeasure⟩
  · rw [pos_iff_ne_zero, ne_eq, chernoffInfo_eq_zero_iff]
    exact PMF.toMeasure_injective.ne hne
  · exact lt_top_iff_ne_top.2 ((chernoffInfo_eq_top_iff_mutuallySingular _ _).not.mpr hns)

end Witness

end InformationTheory
