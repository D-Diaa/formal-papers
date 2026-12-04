/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.SupremalTransport

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# General-Cost $L^p$-to-$L^\infty$ Optimal Transport Convergence

This module extends the Givens–Shortt $L^p$-to-$L^\infty$ convergence and attainment theory from
metric extended distances (`TauCeti.wassersteinEDist`) to general extended-nonnegative costs
`c : X × Y → ℝ≥0∞` between distinct measurable spaces `X` and `Y`, covering both the Polish Borel
lower-semicontinuous setting and the topology-free discrete setting. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.lpTransportCost`: general-cost $L^p$ optimal transport cost
  $\mathrm{OT}_p(\mu, \nu) = \inf_{\pi \in \Pi(\mu, \nu)} \lVert c \rVert_{L^p(\pi)}$.

## Main results

* `MeasureTheory.lpTransportCost_def`, `MeasureTheory.lpTransportCost_le_eLpNorm`,
  `MeasureTheory.le_lpTransportCost`, `MeasureTheory.lpTransportCost_lt_iff`,
  `MeasureTheory.lpTransportCost_eq_top_iff`,
  `MeasureTheory.lpTransportCost_eq_top_of_not_exists_isCoupling`,
  `MeasureTheory.exists_isCoupling_of_lpTransportCost_ne_top`,
  `MeasureTheory.lpTransportCost_edist_eq`: universal infimum properties, infeasibility, and
  reduction to `TauCeti.wassersteinEDist`.
* `MeasureTheory.lpTransportCost_mono`, `MeasureTheory.lpTransportCost_exponent_zero`,
  `MeasureTheory.lpTransportCost_mono_exponent`,
  `MeasureTheory.lpTransportCost_top_eq_supTransportCost`,
  `MeasureTheory.lpTransportCost_le_supTransportCost`,
  `MeasureTheory.lpTransportCost_rpow_eq_transportCost`,
  `MeasureTheory.lpTransportCost_eq_transportCost_rpow`,
  `MeasureTheory.lpTransportCost_eq_iInf_lintegral_rpow`,
  `MeasureTheory.lpTransportCost_one_eq_transportCost`, `MeasureTheory.lpTransportCost_smul`,
  `MeasureTheory.supTransportCost_smul`, `MeasureTheory.lpTransportCost_comp_swap`,
  `MeasureTheory.lpTransportCost_comm`, `MeasureTheory.lpTransportCost_dirac_dirac`,
  `MeasureTheory.lpTransportCost_dirac_right`, `MeasureTheory.supTransportCost_dirac_right`,
  `MeasureTheory.lintegral_convex_comb_coupling`: monotonicity, Kantorovich power reductions,
  scaling, symmetry, Dirac evaluations, and affine linearity on couplings.
* `LowerSemicontinuous.ennreal_rpow_const`,
  `MeasureTheory.exists_isCoupling_lpTransportCost_eq_of_lowerSemicontinuous`,
  `MeasureTheory.exists_isCoupling_supTransportCost_eq_of_lowerSemicontinuous`,
  `MeasureTheory.supTransportCost_le_iff_of_lowerSemicontinuous`,
  `MeasureTheory.supTransportCost_eq_iSup_lpTransportCost_of_lowerSemicontinuous`,
  `MeasureTheory.supTransportCost_eq_iSup_one_le_lpTransportCost_of_lowerSemicontinuous`,
  `MeasureTheory.tendsto_lpTransportCost_atTop_of_lowerSemicontinuous`: Polish Borel $L^p$ and
  $L^\infty$ attainment and $L^p$-to-$L^\infty$ convergence for lower semicontinuous costs.
* `MeasureTheory.eLpNorm_discreteCouplingMeasure_eq`,
  `MeasureTheory.lpTransportCost_finiteProbMeasure_eq`,
  `MeasureTheory.lpTransportCost_finiteProbMeasure_nnreal_eq`,
  `MeasureTheory.lowerSemicontinuous_eLpNorm_discreteCouplingMeasure`,
  `MeasureTheory.exists_isDiscreteCoupling_lpTransportCost_eq`,
  `MeasureTheory.supTransportCost_finiteProbMeasure_eq_iSup_lpTransportCost`,
  `MeasureTheory.supTransportCost_finiteProbMeasure_eq_iSup_one_le_lpTransportCost`,
  `MeasureTheory.exists_isDiscreteCoupling_supTransportCost_ennreal_eq`,
  `MeasureTheory.tendsto_lpTransportCost_atTop_finiteProbMeasure`: topology-free discrete
  reduction, attainment, and $L^p$-to-$L^\infty$ convergence for arbitrary costs.
* `MeasureTheory.exists_lpTransportCost_strict_mono_finTwo`,
  `MeasureTheory.exists_not_lpTransportCost_le_supTransportCost_nonprob`,
  `MeasureTheory.exists_lpTransportCost_eq_top_infinite_measure`: strict gap and sharpness
  witnesses for probability and finite-measure hypotheses.

## References

* C. R. Givens and R. M. Shortt, *A class of Wasserstein metrics for probability distributions*,
  Michigan Math. J. 31 (1984), 231–240, Proposition 1.
* [P. Billingsley, *Convergence of probability measures*][billingsley1999] (1999), John Wiley &
  Sons, Inc., New York, Ch. 1, Section 5, doi:10.1002/9780470316962, ISBN 0-471-19745-9, MR1700749.
* [V. I. Bogachev, *Measure theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol.
  I, Ch. 2; Vol. II, Ch. 8, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* C. Villani, *Optimal Transport: Old and New* (2009), Grundlehren der mathematischen Wissenschaften
  338, Ch. 4 (Theorem 4.1) and Ch. 6, doi:10.1007/978-3-540-71050-9, ISBN 978-3-540-71049-3.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians* (2015), Progress in Nonlinear
  Differential Equations and Their Applications 87, Ch. 1 and §5.1, doi:10.1007/978-3-319-20828-2,
  ISBN 978-3-319-20827-5.

## Tags

optimal transport, supremal transport, Wasserstein distance, Givens-Shortt, lower semicontinuity
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private lemma essSup_eq_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) :
    essSup f μ = eLpNorm f ∞ μ := by
  rw [eLpNorm_exponent_top hf, eLpNormEssSup_eq_essSup_eNorm]
  simp only [eNorm_eq_self]

/-! ### 1. General-cost $L^p$ optimal transport -/

section LpTransportCost

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {c c' : X × Y → ℝ≥0∞} {p q a : ℝ≥0∞} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}

/-- The general-cost $L^p$ optimal transport cost between `μ` and `ν` with respect to
`c : X × Y → ℝ≥0∞`: the infimum of `eLpNorm c p π` over all couplings `π` of `μ` and `ν`. -/
@[expose] def lpTransportCost (c : X × Y → ℝ≥0∞) (p : ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), eLpNorm c p π

/-- Definitional equation for `MeasureTheory.lpTransportCost`. -/
theorem lpTransportCost_def (c : X × Y → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    lpTransportCost c p μ ν =
      ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), eLpNorm c p π :=
  rfl

/-- Every coupling bounds `MeasureTheory.lpTransportCost` from above by its `L^p` seminorm. -/
theorem lpTransportCost_le_eLpNorm (hπ : TauCeti.IsCoupling π μ ν) (c : X × Y → ℝ≥0∞)
    (p : ℝ≥0∞) : lpTransportCost c p μ ν ≤ eLpNorm c p π :=
  iInf₂_le π hπ

/-- A lower bound on `eLpNorm c p π` over all couplings bounds `MeasureTheory.lpTransportCost`
from below. -/
theorem le_lpTransportCost (h : ∀ π, TauCeti.IsCoupling π μ ν → a ≤ eLpNorm c p π) :
    a ≤ lpTransportCost c p μ ν :=
  le_iInf₂ h

/-- Characterization of `MeasureTheory.lpTransportCost` being strictly below a threshold. -/
theorem lpTransportCost_lt_iff :
    lpTransportCost c p μ ν < a ↔
      ∃ π, TauCeti.IsCoupling π μ ν ∧ eLpNorm c p π < a := by
  simp only [lpTransportCost, iInf_lt_iff, exists_prop]

/-- Characterization of when `MeasureTheory.lpTransportCost` takes the value `⊤`. -/
@[simp]
theorem lpTransportCost_eq_top_iff :
    lpTransportCost c p μ ν = ⊤ ↔
      ∀ π, TauCeti.IsCoupling π μ ν → eLpNorm c p π = ⊤ := by
  simp only [lpTransportCost, iInf_eq_top]

/-- When `μ` and `ν` admit no coupling, `MeasureTheory.lpTransportCost` equals `⊤`. -/
theorem lpTransportCost_eq_top_of_not_exists_isCoupling (h : ¬ ∃ π, TauCeti.IsCoupling π μ ν)
    (c : X × Y → ℝ≥0∞) (p : ℝ≥0∞) : lpTransportCost c p μ ν = ⊤ :=
  lpTransportCost_eq_top_iff.2 fun π hπ ↦ absurd ⟨π, hπ⟩ h

/-- A finite `MeasureTheory.lpTransportCost` is witnessed by some coupling. -/
theorem exists_isCoupling_of_lpTransportCost_ne_top (h : lpTransportCost c p μ ν ≠ ⊤) :
    ∃ π, TauCeti.IsCoupling π μ ν := by
  obtain ⟨π, hπ, -⟩ := lpTransportCost_lt_iff.1 h.lt_top
  exact ⟨π, hπ⟩

/-- When `c` is the extended distance `edist` on an extended-distance space,
`MeasureTheory.lpTransportCost` reduces definitionally to `TauCeti.wassersteinEDist`. -/
theorem lpTransportCost_edist_eq [EDist X] (p : ℝ≥0∞) (μ ν : Measure X) :
    lpTransportCost (fun z : X × X ↦ edist z.1 z.2) p μ ν = TauCeti.wassersteinEDist p μ ν :=
  le_antisymm (TauCeti.le_wassersteinEDist fun _ hπ ↦ lpTransportCost_le_eLpNorm hπ _ p)
    (le_lpTransportCost fun _ hπ ↦ TauCeti.wassersteinEDist_le hπ p)

/-- `MeasureTheory.lpTransportCost` is monotone in the cost function when the lower cost is
measurable. -/
@[gcongr]
theorem lpTransportCost_mono (hc : Measurable c) (h : c ≤ c') :
    lpTransportCost c p μ ν ≤ lpTransportCost c' p μ ν :=
  iInf₂_mono fun _ _ ↦
    eLpNorm_mono_eNorm hc.aestronglyMeasurable fun z ↦ by simpa only [eNorm_eq_self] using h z

/-- At exponent `p = 0`, `MeasureTheory.lpTransportCost` vanishes for any measurable cost whenever
a coupling exists. -/
theorem lpTransportCost_exponent_zero (hc : Measurable c) (h : ∃ π, TauCeti.IsCoupling π μ ν) :
    lpTransportCost c 0 μ ν = 0 := by
  obtain ⟨π, hπ⟩ := h
  exact nonpos_iff_eq_zero.1 ((lpTransportCost_le_eLpNorm hπ c 0).trans_eq
    (eLpNorm_exponent_zero hc.aestronglyMeasurable))

/-- If the first marginal is a probability measure, `MeasureTheory.lpTransportCost` is monotone in
the exponent `p`. -/
theorem lpTransportCost_mono_exponent (hpq : p ≤ q) (c : X × Y → ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] :
    lpTransportCost c p μ ν ≤ lpTransportCost c q μ ν := by
  refine iInf₂_mono fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- At exponent `p = ∞`, `MeasureTheory.lpTransportCost` equals `MeasureTheory.supTransportCost`
for any measurable cost. -/
theorem lpTransportCost_top_eq_supTransportCost (hc : Measurable c)
    (μ : Measure X) (ν : Measure Y) :
    lpTransportCost c ∞ μ ν = supTransportCost c μ ν := by
  refine le_antisymm (le_supTransportCost fun π hπ ↦ ?_) (le_lpTransportCost fun π hπ ↦ ?_)
  · exact (lpTransportCost_le_eLpNorm hπ c ∞).trans_eq
      (essSup_eq_eLpNorm_top hc.aestronglyMeasurable).symm
  · exact (supTransportCost_le_essSup hπ c).trans_eq
      (essSup_eq_eLpNorm_top hc.aestronglyMeasurable)

/-- If the first marginal is a probability measure and `c` is measurable, then
`MeasureTheory.lpTransportCost c p μ ν ≤ MeasureTheory.supTransportCost c μ ν` for all `p`. -/
theorem lpTransportCost_le_supTransportCost (hc : Measurable c) (p : ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] :
    lpTransportCost c p μ ν ≤ supTransportCost c μ ν :=
  (lpTransportCost_mono_exponent le_top c μ ν).trans_eq
    (lpTransportCost_top_eq_supTransportCost hc μ ν)

/-- For a finite nonzero exponent `p` and measurable cost `c`, raising `lpTransportCost c p μ ν`
to the power `p.toReal` equals `TauCeti.transportCost (fun z ↦ c z ^ p.toReal) μ ν`. -/
theorem lpTransportCost_rpow_eq_transportCost (hc : Measurable c) (hp0 : 0 < p) (hp : p ≠ ⊤)
    (μ : Measure X) (ν : Measure Y) :
    lpTransportCost c p μ ν ^ p.toReal =
      TauCeti.transportCost (fun z ↦ c z ^ p.toReal) μ ν := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  have key (π : Measure (X × Y)) :
      eLpNorm c p π ^ p.toReal = ∫⁻ z, c z ^ p.toReal ∂π :=
    TauCeti.eLpNorm_rpow_eq_lintegral hp0.ne' hp hc.aemeasurable
  refine le_antisymm (TauCeti.le_transportCost fun π hπ ↦ ?_) ?_
  · rw [← key π]
    exact ENNReal.rpow_le_rpow (lpTransportCost_le_eLpNorm hπ c p) hr.le
  · have hle : TauCeti.transportCost (fun z ↦ c z ^ p.toReal) μ ν ^ (1 / p.toReal) ≤
        lpTransportCost c p μ ν := by
      refine le_lpTransportCost fun π hπ ↦ ?_
      calc
        TauCeti.transportCost (fun z ↦ c z ^ p.toReal) μ ν ^ (1 / p.toReal)
            ≤ (eLpNorm c p π ^ p.toReal) ^ (1 / p.toReal) := by
              refine ENNReal.rpow_le_rpow ?_ (by positivity)
              rw [key π]
              exact TauCeti.transportCost_le_lintegral hπ _
        _ = eLpNorm c p π := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
    calc
      TauCeti.transportCost (fun z ↦ c z ^ p.toReal) μ ν
          = (TauCeti.transportCost (fun z ↦ c z ^ p.toReal) μ ν ^ (1 / p.toReal)) ^ p.toReal := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
      _ ≤ lpTransportCost c p μ ν ^ p.toReal := ENNReal.rpow_le_rpow hle hr.le

/-- Root form of `MeasureTheory.lpTransportCost_rpow_eq_transportCost`. -/
theorem lpTransportCost_eq_transportCost_rpow (hc : Measurable c) (hp0 : 0 < p) (hp : p ≠ ⊤)
    (μ : Measure X) (ν : Measure Y) :
    lpTransportCost c p μ ν =
      TauCeti.transportCost (fun z ↦ c z ^ p.toReal) μ ν ^ (1 / p.toReal) := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  rw [← lpTransportCost_rpow_eq_transportCost hc hp0 hp, ← ENNReal.rpow_mul,
    mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- Representation of `MeasureTheory.lpTransportCost` for `0 < p < ∞` and measurable `c` as the
infimum of `(∫⁻ z, c z ^ p.toReal ∂π) ^ (1 / p.toReal)` over couplings `π`. -/
theorem lpTransportCost_eq_iInf_lintegral_rpow (hc : Measurable c) (hp0 : 0 < p) (hp : p ≠ ⊤)
    (μ : Measure X) (ν : Measure Y) :
    lpTransportCost c p μ ν =
      ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν),
        (∫⁻ z, c z ^ p.toReal ∂π) ^ (1 / p.toReal) := by
  simp only [lpTransportCost]
  exact iInf_congr fun π ↦ iInf_congr fun _ ↦
    TauCeti.eLpNorm_eq_lintegral_rpow hp0.ne' hp hc.aemeasurable

/-- At exponent `p = 1`, `MeasureTheory.lpTransportCost` agrees with `TauCeti.transportCost` for
every measurable cost `c`. -/
theorem lpTransportCost_one_eq_transportCost (hc : Measurable c)
    (μ : Measure X) (ν : Measure Y) :
    lpTransportCost c 1 μ ν = TauCeti.transportCost c μ ν := by
  simpa using lpTransportCost_eq_transportCost_rpow hc zero_lt_one ENNReal.one_ne_top μ ν

/-- Scaling both marginals by a nonzero finite factor scales `MeasureTheory.lpTransportCost` by
`a ^ (1 / p).toReal`. -/
theorem lpTransportCost_smul (ha0 : a ≠ 0) (hatop : a ≠ ⊤) (c : X × Y → ℝ≥0∞) (p : ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) :
    lpTransportCost c p (a • μ) (a • ν) = a ^ (1 / p).toReal * lpTransportCost c p μ ν := by
  have ha0' : a ^ (1 / p).toReal ≠ 0 := by
    intro h
    rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨ha, -⟩ | ⟨ha, -⟩
    · exact ha0 ha
    · exact hatop ha
  have hatop' : a ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hatop
  refine le_antisymm ?_ ?_
  · nth_rewrite 2 [lpTransportCost]
    rw [ENNReal.mul_iInf_of_ne ha0' hatop']
    simp_rw [ENNReal.mul_iInf_of_ne ha0' hatop']
    refine le_iInf fun π ↦ le_iInf fun hπ ↦ ?_
    calc
      lpTransportCost c p (a • μ) (a • ν) ≤ eLpNorm c p (a • π) :=
        lpTransportCost_le_eLpNorm (hπ.smul a) c p
      _ = a ^ (1 / p).toReal * eLpNorm c p π := by
        simpa only [smul_eq_mul] using eLpNorm_smul_measure_of_ne_zero ha0 c p π
  · refine le_lpTransportCost fun π hπ ↦ ?_
    have hπ' : TauCeti.IsCoupling (a⁻¹ • π) μ ν := by
      simpa only [smul_smul, ENNReal.inv_mul_cancel ha0 hatop, one_smul] using hπ.smul a⁻¹
    calc
      a ^ (1 / p).toReal * lpTransportCost c p μ ν
          ≤ a ^ (1 / p).toReal * eLpNorm c p (a⁻¹ • π) := by
            simpa only [mul_comm] using
              mul_le_mul_left (lpTransportCost_le_eLpNorm hπ' c p) (a ^ (1 / p).toReal)
      _ = eLpNorm c p π := by
            simpa only [smul_eq_mul, smul_smul, ENNReal.mul_inv_cancel ha0 hatop, one_smul] using
              (eLpNorm_smul_measure_of_ne_zero ha0 c p (a⁻¹ • π)).symm

/-- Scaling both marginals by a nonzero finite factor leaves `MeasureTheory.supTransportCost`
invariant for measurable costs. -/
theorem supTransportCost_smul (hc : Measurable c) (ha0 : a ≠ 0) (hatop : a ≠ ⊤)
    (μ : Measure X) (ν : Measure Y) :
    supTransportCost c (a • μ) (a • ν) = supTransportCost c μ ν := by
  rw [← lpTransportCost_top_eq_supTransportCost hc, ← lpTransportCost_top_eq_supTransportCost hc,
    lpTransportCost_smul ha0 hatop]
  simp

/-- Exchanging the two factors pulls back the cost along `Prod.swap`. -/
theorem lpTransportCost_comp_swap (c : X × Y → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    lpTransportCost (c ∘ Prod.swap) p ν μ = lpTransportCost c p μ ν := by
  refine le_antisymm (le_lpTransportCost fun π hπ ↦ ?_) (le_lpTransportCost fun π hπ ↦ ?_)
  · calc
      lpTransportCost (c ∘ Prod.swap) p ν μ ≤ eLpNorm (c ∘ Prod.swap) p (π.map Prod.swap) :=
        lpTransportCost_le_eLpNorm hπ.swap _ p
      _ = eLpNorm ((c ∘ Prod.swap) ∘ Prod.swap) p π :=
        (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X).measurableEmbedding.eLpNorm_map_measure
      _ = eLpNorm c p π := by congr 1
  · calc
      lpTransportCost c p μ ν ≤ eLpNorm c p (π.map Prod.swap) :=
        lpTransportCost_le_eLpNorm hπ.swap _ p
      _ = eLpNorm (c ∘ Prod.swap) p π :=
        (MeasurableEquiv.prodComm : Y × X ≃ᵐ X × Y).measurableEmbedding.eLpNorm_map_measure

/-- For a symmetric cost on `X × X`, `MeasureTheory.lpTransportCost` is symmetric in its
marginals. -/
theorem lpTransportCost_comm {c : X × X → ℝ≥0∞} (hc : ∀ x y, c (x, y) = c (y, x)) (p : ℝ≥0∞)
    (μ ν : Measure X) : lpTransportCost c p μ ν = lpTransportCost c p ν μ := by
  have hswap : c ∘ Prod.swap = c := by funext ⟨x, y⟩; exact hc y x
  rw [← lpTransportCost_comp_swap, hswap]

/-- Between two Dirac measures, `MeasureTheory.lpTransportCost` equals `c (x, y)` for every nonzero
exponent `p`. -/
theorem lpTransportCost_dirac_dirac [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {p : ℝ≥0∞} (hp : p ≠ 0) (c : X × Y → ℝ≥0∞) (x : X) (y : Y) :
    lpTransportCost c p (Measure.dirac x) (Measure.dirac y) = c (x, y) := by
  have hdirac : eLpNorm c p (Measure.dirac (x, y)) = c (x, y) := by
    rw [eLpNorm_dirac _ (x, y) hp, eNorm_eq_self]
  refine le_antisymm ?_ (le_lpTransportCost fun π hπ ↦ ?_)
  · exact hdirac ▸ lpTransportCost_le_eLpNorm (TauCeti.isCoupling_dirac_dirac x y) c p
  · rw [hπ.eq_dirac, hdirac]

/-- Into a Dirac target `Measure.dirac y`, `MeasureTheory.lpTransportCost` equals the `L^p(μ)`
seminorm of `x ↦ c (x, y)` when `c` is measurable and `μ` is a probability measure. -/
theorem lpTransportCost_dirac_right (hc : Measurable c) (p : ℝ≥0∞) (μ : Measure X)
    [IsProbabilityMeasure μ] (y : Y) :
    lpTransportCost c p μ (Measure.dirac y) = eLpNorm (fun x ↦ c (x, y)) p μ := by
  have hmap : eLpNorm c p (μ.map fun x ↦ (x, y)) = eLpNorm (fun x ↦ c (x, y)) p μ := by
    rw [eLpNorm_map_measure hc.aestronglyMeasurable
      (measurable_id'.prodMk measurable_const).aemeasurable]
    rfl
  have hcoup : TauCeti.IsCoupling (μ.map fun x ↦ (x, y)) μ (Measure.dirac y) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (measurable_id'.prodMk measurable_const)]
        exact Measure.map_id,
      by rw [Measure.snd, Measure.map_map measurable_snd (measurable_id'.prodMk measurable_const)]
         exact (Measure.map_const μ y).trans (by simp)⟩
  refine le_antisymm (hmap ▸ lpTransportCost_le_eLpNorm hcoup c p)
    (le_lpTransportCost fun π hπ ↦ ?_)
  have hswap : π = μ.map fun x ↦ (x, y) := by
    have h1 := hπ.swap.eq_map_prodMk
    have h2 : (π.map Prod.swap).map Prod.swap = π :=
      MeasurableEquiv.map_map_symm (ν := π) MeasurableEquiv.prodComm
    rw [← h2, h1, Measure.map_map measurable_swap measurable_prodMk_left]
    rfl
  rw [hswap, hmap]

/-- Into a Dirac target `Measure.dirac y`, `MeasureTheory.supTransportCost` equals the `μ`-essential
supremum of `x ↦ c (x, y)` when `c` is measurable and `μ` is a probability measure. -/
theorem supTransportCost_dirac_right (hc : Measurable c) (μ : Measure X) [IsProbabilityMeasure μ]
    (y : Y) :
    supTransportCost c μ (Measure.dirac y) = essSup (fun x ↦ c (x, y)) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ c (x, y)) μ :=
    (hc.comp (measurable_id'.prodMk measurable_const)).aestronglyMeasurable
  rw [← lpTransportCost_top_eq_supTransportCost hc, lpTransportCost_dirac_right hc ∞ μ y,
    ← essSup_eq_eLpNorm_top hmeas]

/-- **Affine convexity of power transport integrals on couplings.** Any convex combination of two
couplings remains a coupling of the same marginals, and the Lebesgue integral of `c ^ q` is
exact-affine under convex combinations, in contrast to the non-convexity of `π ↦ essSup c π`. -/
theorem lintegral_convex_comb_coupling {π₁ π₂ : Measure (X × Y)}
    (hπ₁ : TauCeti.IsCoupling π₁ μ ν) (hπ₂ : TauCeti.IsCoupling π₂ μ ν)
    {a b : ℝ≥0} (hab : a + b = 1) (c : X × Y → ℝ≥0∞) (q : ℝ) :
    TauCeti.IsCoupling (a • π₁ + b • π₂) μ ν ∧
      ∫⁻ z, c z ^ q ∂(a • π₁ + b • π₂) =
        (a : ℝ≥0∞) * ∫⁻ z, c z ^ q ∂π₁ + (b : ℝ≥0∞) * ∫⁻ z, c z ^ q ∂π₂ := by
  refine ⟨hπ₁.smul_add_smul hπ₂ hab, ?_⟩
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  simp only [ENNReal.smul_def, smul_eq_mul]

end LpTransportCost

/-! ### 2. Polish Borel lower-semicontinuous attainment and $L^p \to L^\infty$ limit -/

end MeasureTheory

/-- Positive real powers preserve lower semicontinuity of `ℝ≥0∞`-valued functions. -/
theorem LowerSemicontinuous.ennreal_rpow_const {α : Type*} [TopologicalSpace α]
    {c : α → ℝ≥0∞} (hc : LowerSemicontinuous c) {q : ℝ} (hq : 0 < q) :
    LowerSemicontinuous fun z ↦ c z ^ q :=
  ENNReal.continuous_rpow_const.comp_lowerSemicontinuous hc fun _ _ h ↦
    ENNReal.rpow_le_rpow h hq.le

namespace MeasureTheory

section PolishLscLimit

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {c : X × Y → ℝ≥0∞}

/-- **Polish Borel attainment of `MeasureTheory.lpTransportCost` for `0 < p < ∞`.** For any
lower semicontinuous cost `c`, finite `μ`, and `0 < p < ∞`, if `μ` and `ν` admit a coupling then
some coupling attains `eLpNorm c p π = lpTransportCost c p μ ν`. -/
theorem exists_isCoupling_lpTransportCost_eq_of_lowerSemicontinuous (hc : LowerSemicontinuous c)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    (hcoup : ∃ π, TauCeti.IsCoupling π μ ν) :
    ∃ π, TauCeti.IsCoupling π μ ν ∧ eLpNorm c p π = lpTransportCost c p μ ν := by
  obtain ⟨π₀, hπ₀⟩ := hcoup
  have hνfin : IsFiniteMeasure ν := ⟨by rw [← hπ₀.measure_univ_eq]; exact measure_lt_top μ univ⟩
  by_cases hμ : μ = 0
  · have hν : ν = 0 := Measure.measure_univ_eq_zero.mp <| by
      rw [← hπ₀.measure_univ_eq, hμ]; simp
    subst hμ hν
    exact ⟨0, TauCeti.isCoupling_zero, le_antisymm (by simp)
      (lpTransportCost_le_eLpNorm TauCeti.isCoupling_zero c p)⟩
  have hν : ν ≠ 0 := fun hν ↦ hμ <| Measure.measure_univ_eq_zero.mp <| by
    rw [hπ₀.measure_univ_eq, hν]; simp
  let m := μ univ
  have hm0 : m ≠ 0 := by simp [m, Measure.measure_univ_eq_zero, hμ]
  have hmtop : m ≠ ∞ := by simp [m]
  let μ' := m⁻¹ • μ
  let ν' := m⁻¹ • ν
  have : NeZero μ := ⟨hμ⟩
  have hμ'eq : μ' = (μ univ)⁻¹ • μ := rfl
  have hν'eq : ν' = (ν univ)⁻¹ • ν := by simp only [ν', m, hπ₀.measure_univ_eq]
  have : IsProbabilityMeasure μ' := hμ'eq ▸ inferInstance
  have : NeZero ν := ⟨hν⟩
  have : IsProbabilityMeasure ν' := hν'eq ▸ inferInstance
  have hμeq : m • μ' = μ := by simp [μ', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop]
  have hνeq : m • ν' = ν := by simp [ν', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop]
  have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling μ' ν' (hc.ennreal_rpow_const hrpos)
  have hpow : eLpNorm c p π ^ p.toReal = lpTransportCost c p μ' ν' ^ p.toReal := by
    rw [TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp hc.measurable.aemeasurable, hπ.lintegral_eq,
      lpTransportCost_rpow_eq_transportCost hc.measurable (pos_iff_ne_zero.2 hp0) hp]
  have hval : eLpNorm c p π = lpTransportCost c p μ' ν' :=
    ENNReal.rpow_left_injective hrpos.ne' hpow
  have hscaled : TauCeti.IsCoupling (m • π) μ ν := hμeq ▸ hνeq ▸ hπ.toIsCoupling.smul m
  refine ⟨m • π, hscaled, ?_⟩
  rw [eLpNorm_smul_measure_of_ne_zero hm0, smul_eq_mul, hval, ← hμeq, ← hνeq,
    lpTransportCost_smul hm0 hmtop]

private theorem exists_isCoupling_eLpNorm_top_le_iSup_of_lsc (hc : LowerSemicontinuous c)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π, TauCeti.IsCoupling π μ ν ∧
      eLpNorm c ∞ π ≤ ⨆ p : ℝ≥0, lpTransportCost c p μ ν := by
  let L := ⨆ p : ℝ≥0, lpTransportCost c p μ ν
  let μ' : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  let ν' : ProbabilityMeasure Y := ⟨ν, inferInstance⟩
  let q : ℕ → ℝ≥0 := fun n ↦ n + 1
  have hq0 (n : ℕ) : (q n : ℝ≥0∞) ≠ 0 := by simp [q]
  have hqpos (n : ℕ) : 0 < (q n : ℝ) := by positivity
  have hiff (n : ℕ) (π : Measure (X × Y)) :
      ∫⁻ z, c z ^ (q n : ℝ) ∂π ≤ L ^ (q n : ℝ) ↔ eLpNorm c (q n) π ≤ L := by
    have h := TauCeti.eLpNorm_rpow_eq_lintegral (hq0 n) ENNReal.coe_ne_top (f := c) (μ := π)
      hc.measurable.aemeasurable
    rw [ENNReal.coe_toReal] at h
    rw [← h, ENNReal.rpow_le_rpow_iff (hqpos n)]
  let t : ℕ → Set (ProbabilityMeasure (X × Y)) := fun n ↦
    {π | TauCeti.IsCoupling π.toMeasure μ ν} ∩
      {π | ∫⁻ z, c z ^ (q n : ℝ) ∂π.toMeasure ≤ L ^ (q n : ℝ)}
  have hclosed (n : ℕ) : IsClosed {π : ProbabilityMeasure (X × Y) |
      ∫⁻ z, c z ^ (q n : ℝ) ∂π.toMeasure ≤ L ^ (q n : ℝ)} := by
    let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × Y)
    exact TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure
      (hc.ennreal_rpow_const (hqpos n)) _
  have htcl (n : ℕ) : IsClosed (t n) :=
    (TauCeti.isClosed_setOfPred_isCoupling μ' ν').inter (hclosed n)
  have ht0 : IsCompact (t 0) :=
    (TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace μ' ν').inter_right (hclosed 0)
  have htd (n : ℕ) : t (n + 1) ⊆ t n := by
    rintro π ⟨hπ, hle⟩
    refine ⟨hπ, (hiff n π).2 ((eLpNorm_le_eLpNorm_of_exponent_le
      ?_).trans ((hiff (n + 1) π).1 hle))⟩
    simp [q]
  have htn (n : ℕ) : (t n).Nonempty := by
    obtain ⟨π, hπ, hval⟩ := exists_isCoupling_lpTransportCost_eq_of_lowerSemicontinuous hc (hq0 n)
      ENNReal.coe_ne_top μ ν ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    exact ⟨⟨π, this⟩, hπ,
      (hiff n π).2 (hval.trans_le (le_iSup (fun p : ℝ≥0 ↦ lpTransportCost c p μ ν) (q n)))⟩
  obtain ⟨π, hπ⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn ht0 htcl
  rw [mem_iInter] at hπ
  refine ⟨π, (hπ 0).1, ?_⟩
  have hq : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_self_add) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ eLpNorm c (q n) π.toMeasure) atTop
      (𝓝 (eLpNorm c ∞ π.toMeasure)) :=
    TauCeti.tendsto_eLpNorm_atTop.comp hq
  exact le_of_tendsto' hlim fun n ↦ (hiff n π).1 (hπ n).2

/-- **Supremum identity for lower semicontinuous costs on Polish Borel spaces.** For any
probability measure `μ` and arbitrary measure `ν`, `supTransportCost c μ ν` equals the supremum
of `lpTransportCost c p μ ν` over all finite exponents `p : ℝ≥0`. -/
theorem supTransportCost_eq_iSup_lpTransportCost_of_lowerSemicontinuous
    (hc : LowerSemicontinuous c) (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] :
    supTransportCost c μ ν = ⨆ p : ℝ≥0, lpTransportCost c p μ ν := by
  refine le_antisymm ?_ (iSup_le fun p ↦ lpTransportCost_le_supTransportCost hc.measurable p μ ν)
  by_cases hcoup : ∃ π, TauCeti.IsCoupling π μ ν
  · obtain ⟨π₀, hπ₀⟩ := hcoup
    have : IsProbabilityMeasure ν := hπ₀.isProbabilityMeasure_right
    obtain ⟨π, hπ, hle⟩ := exists_isCoupling_eLpNorm_top_le_iSup_of_lsc hc μ ν
    rw [← lpTransportCost_top_eq_supTransportCost hc.measurable]
    exact (lpTransportCost_le_eLpNorm hπ c ∞).trans hle
  · have htop : supTransportCost c μ ν = ⊤ := by
      rw [← lpTransportCost_top_eq_supTransportCost hc.measurable]
      exact lpTransportCost_eq_top_of_not_exists_isCoupling hcoup c ∞
    rw [htop]
    exact le_iSup_of_le (0 : ℝ≥0)
      (by rw [ENNReal.coe_zero, lpTransportCost_eq_top_of_not_exists_isCoupling hcoup c 0])

/-- **Supremum identity over `1 ≤ p < ∞` for lower semicontinuous costs on Polish Borel spaces.**
Restricting the exponent supremum of `MeasureTheory.lpTransportCost` to `1 ≤ p` preserves the
identity with `MeasureTheory.supTransportCost` whenever `μ` is a probability measure. -/
theorem supTransportCost_eq_iSup_one_le_lpTransportCost_of_lowerSemicontinuous
    (hc : LowerSemicontinuous c) (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] :
    supTransportCost c μ ν = ⨆ p : {p : ℝ≥0 // 1 ≤ p}, lpTransportCost c (p : ℝ≥0∞) μ ν := by
  refine le_antisymm ?_
    (iSup_le fun p ↦ lpTransportCost_le_supTransportCost hc.measurable p.1 μ ν)
  rw [supTransportCost_eq_iSup_lpTransportCost_of_lowerSemicontinuous hc μ ν]
  refine iSup_le fun p ↦ ?_
  exact (lpTransportCost_mono_exponent (ENNReal.coe_le_coe.2 (le_max_left p 1)) c μ ν).trans
    (le_iSup (fun q : {q : ℝ≥0 // 1 ≤ q} ↦ lpTransportCost c q.1 μ ν) ⟨max p 1, le_max_right p 1⟩)

/-- **$L^p$-to-$L^\infty$ convergence for lower semicontinuous costs on Polish Borel spaces.** For a
probability source measure `μ`, `lpTransportCost c p μ ν` tends to `supTransportCost c μ ν` in
`[0, ∞]` as `p → ∞`. -/
theorem tendsto_lpTransportCost_atTop_of_lowerSemicontinuous (hc : LowerSemicontinuous c)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] :
    Tendsto (fun p : ℝ≥0 ↦ lpTransportCost c p μ ν) atTop (𝓝 (supTransportCost c μ ν)) := by
  rw [supTransportCost_eq_iSup_lpTransportCost_of_lowerSemicontinuous hc μ ν]
  exact tendsto_atTop_iSup fun _ _ hpq ↦
    lpTransportCost_mono_exponent (ENNReal.coe_le_coe.2 hpq) c μ ν

/-- **Polish Borel attainment of `MeasureTheory.supTransportCost`.** For any lower semicontinuous
cost `c` and finite `μ`, if `μ` and `ν` admit a coupling then some coupling attains
`essSup c π = supTransportCost c μ ν`. -/
theorem exists_isCoupling_supTransportCost_eq_of_lowerSemicontinuous (hc : LowerSemicontinuous c)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    (hcoup : ∃ π, TauCeti.IsCoupling π μ ν) :
    ∃ π, TauCeti.IsCoupling π μ ν ∧ essSup c π = supTransportCost c μ ν := by
  obtain ⟨π₀, hπ₀⟩ := hcoup
  rcases eq_zero_or_neZero μ with rfl | _
  · have hπ₀0 : π₀ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Measure.fst_univ, hπ₀.fst_eq, FunLike.coe_zero,
        Pi.zero_apply]
    subst hπ₀0
    exact ⟨0, hπ₀, le_antisymm (by simp) (supTransportCost_le_essSup hπ₀ c)⟩
  obtain ⟨m, hm⟩ : ∃ m, μ Set.univ = m := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := hm ▸ by simp [NeZero.ne μ]
  have hmtop : m ≠ ∞ := hm ▸ measure_ne_top μ _
  have : IsProbabilityMeasure (m⁻¹ • μ) := ⟨by
    rw [smul_apply, smul_eq_mul, hm, ENNReal.inv_mul_cancel hm0 hmtop]⟩
  have : IsProbabilityMeasure (m⁻¹ • ν) := ⟨by
    rw [smul_apply, smul_eq_mul, ← hπ₀.measure_univ_eq, hm, ENNReal.inv_mul_cancel hm0 hmtop]⟩
  obtain ⟨π, hπ, hle⟩ := exists_isCoupling_eLpNorm_top_le_iSup_of_lsc hc (m⁻¹ • μ) (m⁻¹ • ν)
  have hscale : supTransportCost c (m⁻¹ • μ) (m⁻¹ • ν) = supTransportCost c μ ν :=
    supTransportCost_smul hc.measurable (ENNReal.inv_ne_zero.mpr hmtop)
      (ENNReal.inv_ne_top.mpr hm0) μ ν
  have hcoupling : TauCeti.IsCoupling (m • π) μ ν := by
    simpa [smul_smul, ENNReal.mul_inv_cancel hm0 hmtop] using hπ.smul m
  refine ⟨m • π, hcoupling, le_antisymm ?_ (supTransportCost_le_essSup hcoupling c)⟩
  have hess : essSup c (m • π) = eLpNorm c ∞ (m • π) :=
    essSup_eq_eLpNorm_top hc.measurable.aestronglyMeasurable
  rw [hess, eLpNorm_smul_measure_of_ne_zero hm0, ← hscale,
    supTransportCost_eq_iSup_lpTransportCost_of_lowerSemicontinuous hc]
  simpa using hle

/-- Sublevel characterization of `MeasureTheory.supTransportCost` for lower semicontinuous costs on
Polish Borel spaces. -/
theorem supTransportCost_le_iff_of_lowerSemicontinuous (hc : LowerSemicontinuous c)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    (hcoup : ∃ π, TauCeti.IsCoupling π μ ν) {r : ℝ≥0∞} :
    supTransportCost c μ ν ≤ r ↔ ∃ π, TauCeti.IsCoupling π μ ν ∧ ∀ᵐ z ∂π, c z ≤ r := by
  constructor
  · intro h
    obtain ⟨π, hπ, hval⟩ :=
      exists_isCoupling_supTransportCost_eq_of_lowerSemicontinuous hc μ ν hcoup
    exact ⟨π, hπ, (ENNReal.ae_le_essSup c).mono fun _ hz ↦ hz.trans (hval.trans_le h)⟩
  · rintro ⟨π, hπ, hbound⟩
    exact (supTransportCost_le_essSup hπ c).trans (essSup_le_of_ae_le r hbound)

end PolishLscLimit

/-! ### 3. Discrete arbitrary-cost $L^p \to L^\infty$ limit -/

section DiscreteLimit

variable {ι κ X Y : Type*} [Fintype ι] [Fintype κ]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Exact evaluation of `eLpNorm c p (discreteCouplingMeasure x y W)` for `0 < (p : ℝ≥0)`, without
any measurability assumption on `c`. -/
theorem eLpNorm_discreteCouplingMeasure_eq (x : ι → X) (y : κ → Y) (W : ι → κ → ℝ)
    (c : X × Y → ℝ≥0∞) {p : ℝ≥0} (hp : 0 < p) :
    eLpNorm c p (discreteCouplingMeasure x y W) =
      (∑ i, ∑ j, ENNReal.ofReal (W i j) * c (x i, y j) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
  rw [TauCeti.eLpNorm_eq_lintegral_rpow (ENNReal.coe_ne_zero.2 hp.ne') ENNReal.coe_ne_top
    (aemeasurable_discreteCouplingMeasure x y W c), ENNReal.coe_toReal,
    lintegral_discreteCouplingMeasure]

/-- Exact discrete reduction of `MeasureTheory.lpTransportCost` between two `finiteProbMeasure`s
to the transportation polytope `{W | IsDiscreteCoupling w v W}`. -/
theorem lpTransportCost_finiteProbMeasure_eq (x : ι → X) (y : κ → Y)
    {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v)
    (c : X × Y → ℝ≥0∞) (p : ℝ≥0∞) :
    lpTransportCost c p (finiteProbMeasure x w) (finiteProbMeasure y v) =
      ⨅ (W : ι → κ → ℝ) (_ : IsDiscreteCoupling w v W),
        eLpNorm c p (discreteCouplingMeasure x y W) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun W hW ↦ lpTransportCost_le_eLpNorm
      (isCoupling_discreteCouplingMeasure x y hW) c p
  · refine le_lpTransportCost fun π hπ ↦ ?_
    obtain ⟨W, hW, rfl⟩ := exists_isDiscreteCoupling_discreteCouplingMeasure_eq x y hw hv hπ
    exact iInf₂_le W hW

/-- Sum-of-powers discrete reduction of `MeasureTheory.lpTransportCost` for `0 < (p : ℝ≥0)`. -/
theorem lpTransportCost_finiteProbMeasure_nnreal_eq (x : ι → X) (y : κ → Y)
    {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v)
    (c : X × Y → ℝ≥0∞) {p : ℝ≥0} (hp : 0 < p) :
    lpTransportCost c p (finiteProbMeasure x w) (finiteProbMeasure y v) =
      ⨅ (W : ι → κ → ℝ) (_ : IsDiscreteCoupling w v W),
        (∑ i, ∑ j, ENNReal.ofReal (W i j) * c (x i, y j) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
  rw [lpTransportCost_finiteProbMeasure_eq x y hw hv c p]
  exact iInf_congr fun W ↦ iInf_congr fun _ ↦ eLpNorm_discreteCouplingMeasure_eq x y W c hp

private lemma lowerSemicontinuous_ofReal_mul (a : ℝ≥0∞) :
    LowerSemicontinuous fun r : ℝ ↦ ENNReal.ofReal r * a := by
  by_cases ha : a = ⊤
  · subst ha
    refine lowerSemicontinuous_iff_isOpen_preimage.2 fun b ↦ ?_
    by_cases hb : b = ⊤
    · subst hb; simp [isOpen_empty]
    · have hpre : (fun r : ℝ ↦ ENNReal.ofReal r * ⊤) ⁻¹' Set.Ioi b = Set.Ioi (0 : ℝ) := by
        ext r; simp only [Set.mem_preimage, Set.mem_Ioi]
        by_cases hr : 0 < r
        · simp [hr, ENNReal.mul_top (ENNReal.ofReal_pos.2 hr).ne', Ne.lt_top hb]
        · simp [hr, ENNReal.ofReal_eq_zero.2 (not_lt.1 hr)]
      rw [hpre]; exact isOpen_Ioi
  · exact ((ENNReal.continuous_mul_const ha).comp ENNReal.continuous_ofReal).lowerSemicontinuous

/-- Lower semicontinuity of `W ↦ eLpNorm c p (discreteCouplingMeasure x y W)` on `ι → κ → ℝ` for
every finite nonzero exponent `p` and arbitrary `c : X × Y → ℝ≥0∞` (including `c` taking `⊤`). -/
theorem lowerSemicontinuous_eLpNorm_discreteCouplingMeasure (x : ι → X) (y : κ → Y)
    (c : X × Y → ℝ≥0∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    LowerSemicontinuous fun W : ι → κ → ℝ ↦ eLpNorm c p (discreteCouplingMeasure x y W) := by
  lift p to ℝ≥0 using hp
  have hp_pos : 0 < p := pos_iff_ne_zero.2 (by simpa using hp0)
  have heq : (fun W : ι → κ → ℝ ↦ eLpNorm c p (discreteCouplingMeasure x y W)) =
      fun W ↦ (∑ i, ∑ j, ENNReal.ofReal (W i j) * c (x i, y j) ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
    funext fun W ↦ eLpNorm_discreteCouplingMeasure_eq x y W c hp_pos
  rw [heq]
  have hsum : LowerSemicontinuous
      fun W : ι → κ → ℝ ↦ ∑ i, ∑ j, ENNReal.ofReal (W i j) * c (x i, y j) ^ (p : ℝ) := by
    refine lowerSemicontinuous_sum fun i _ ↦ lowerSemicontinuous_sum fun j _ ↦ ?_
    exact (lowerSemicontinuous_ofReal_mul (c (x i, y j) ^ (p : ℝ))).comp
      ((continuous_apply j).comp (continuous_apply i))
  exact ENNReal.continuous_rpow_const.comp_lowerSemicontinuous hsum fun _ _ h ↦
    ENNReal.rpow_le_rpow h (by positivity)

/-- **Discrete attainment of `MeasureTheory.lpTransportCost`.** For arbitrary `c : X × Y → ℝ≥0∞`,
any weight vectors `w` and `v`, and any finite nonzero `p`, some discrete coupling matrix `W₀`
attains `eLpNorm c p (discreteCouplingMeasure x y W₀) = lpTransportCost c p ...`. -/
theorem exists_isDiscreteCoupling_lpTransportCost_eq (x : ι → X) (y : κ → Y)
    {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v)
    (c : X × Y → ℝ≥0∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    ∃ W₀ : ι → κ → ℝ, IsDiscreteCoupling w v W₀ ∧
      eLpNorm c p (discreteCouplingMeasure x y W₀) =
        lpTransportCost c p (finiteProbMeasure x w) (finiteProbMeasure y v) := by
  let S : Set (ι → κ → ℝ) := {W | IsDiscreteCoupling w v W}
  have hne : S.Nonempty := ⟨fun i j ↦ w i * v j, isDiscreteCoupling_mul hw hv⟩
  have hlsc := lowerSemicontinuous_eLpNorm_discreteCouplingMeasure x y c hp0 hp
  obtain ⟨W₀, hW₀, hmin⟩ :=
    (hlsc.lowerSemicontinuousOn S).exists_isMinOn hne (isCompact_setOf_isDiscreteCoupling w v)
  refine ⟨W₀, hW₀, le_antisymm ?_
    (lpTransportCost_le_eLpNorm (isCoupling_discreteCouplingMeasure x y hW₀) c p)⟩
  rw [lpTransportCost_finiteProbMeasure_eq x y hw hv c p]
  exact le_iInf₂ fun W hW ↦ isMinOn_iff.1 hmin W hW

private theorem exists_isDiscreteCoupling_eLpNorm_top_le_iSup (x : ι → X) (y : κ → Y)
    {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v) (c : X × Y → ℝ≥0∞) :
    ∃ W₀ : ι → κ → ℝ, IsDiscreteCoupling w v W₀ ∧
      eLpNorm c ∞ (discreteCouplingMeasure x y W₀) ≤
        ⨆ p : ℝ≥0, lpTransportCost c p (finiteProbMeasure x w) (finiteProbMeasure y v) := by
  let μ := finiteProbMeasure x w
  let ν := finiteProbMeasure y v
  have : IsProbabilityMeasure (finiteProbMeasure x w) := isProbabilityMeasure_finiteProbMeasure x hw
  let L := ⨆ p : ℝ≥0, lpTransportCost c p μ ν
  let q : ℕ → ℝ≥0 := fun n ↦ n + 1
  have hq0 (n : ℕ) : (q n : ℝ≥0∞) ≠ 0 := by simp [q]
  let S : ℕ → Set (ι → κ → ℝ) := fun n ↦
    {W | IsDiscreteCoupling w v W} ∩ {W | eLpNorm c (q n) (discreteCouplingMeasure x y W) ≤ L}
  have hclosed (n : ℕ) :
      IsClosed {W : ι → κ → ℝ | eLpNorm c (q n) (discreteCouplingMeasure x y W) ≤ L} :=
    (lowerSemicontinuous_eLpNorm_discreteCouplingMeasure x y c (hq0 n)
      ENNReal.coe_ne_top).isClosed_preimage L
  have hScl (n : ℕ) : IsClosed (S n) :=
    (isCompact_setOf_isDiscreteCoupling w v).isClosed.inter (hclosed n)
  have hS0 : IsCompact (S 0) := (isCompact_setOf_isDiscreteCoupling w v).inter_right (hclosed 0)
  have hSd (n : ℕ) : S (n + 1) ⊆ S n := by
    rintro W ⟨hW, hle⟩
    have : IsProbabilityMeasure (discreteCouplingMeasure x y W) :=
      (isCoupling_discreteCouplingMeasure x y hW).isProbabilityMeasure
    refine ⟨hW, (eLpNorm_le_eLpNorm_of_exponent_le ?_).trans hle⟩
    simp [q]
  have hSn (n : ℕ) : (S n).Nonempty := by
    obtain ⟨W, hW, hval⟩ :=
      exists_isDiscreteCoupling_lpTransportCost_eq x y hw hv c (hq0 n) ENNReal.coe_ne_top
    exact ⟨W, hW, hval.trans_le (le_iSup (fun p : ℝ≥0 ↦ lpTransportCost c p μ ν) (q n))⟩
  obtain ⟨W₀, hW₀⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hSd hSn hS0 hScl
  rw [mem_iInter] at hW₀
  have hq : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_self_add) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ eLpNorm c (q n) (discreteCouplingMeasure x y W₀)) atTop
      (𝓝 (eLpNorm c ∞ (discreteCouplingMeasure x y W₀))) :=
    TauCeti.tendsto_eLpNorm_atTop.comp hq
  exact ⟨W₀, (hW₀ 0).1, le_of_tendsto' hlim fun n ↦ (hW₀ n).2⟩

/-- **Discrete $L^p$-to-$L^\infty$ supremum identity without topology.** For arbitrary
`c : X × Y → ℝ≥0∞` (with no topology or measurability assumptions), `supTransportCost` between two
`finiteProbMeasure`s equals the supremum of `lpTransportCost` over `p : ℝ≥0`. -/
theorem supTransportCost_finiteProbMeasure_eq_iSup_lpTransportCost (x : ι → X) (y : κ → Y)
    {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v) (c : X × Y → ℝ≥0∞) :
    supTransportCost c (finiteProbMeasure x w) (finiteProbMeasure y v) =
      ⨆ p : ℝ≥0, lpTransportCost c p (finiteProbMeasure x w) (finiteProbMeasure y v) := by
  let μ := finiteProbMeasure x w
  let ν := finiteProbMeasure y v
  have : IsProbabilityMeasure (finiteProbMeasure x w) := isProbabilityMeasure_finiteProbMeasure x hw
  refine le_antisymm ?_ (iSup_le fun p ↦ le_supTransportCost fun π hπ ↦ ?_)
  · obtain ⟨W₀, hW₀, htop_le⟩ := exists_isDiscreteCoupling_eLpNorm_top_le_iSup x y hw hv c
    have hcoup : TauCeti.IsCoupling (discreteCouplingMeasure x y W₀) μ ν :=
      isCoupling_discreteCouplingMeasure x y hW₀
    have hess : essSup c (discreteCouplingMeasure x y W₀) =
        eLpNorm c ∞ (discreteCouplingMeasure x y W₀) :=
      essSup_eq_eLpNorm_top (aemeasurable_discreteCouplingMeasure x y W₀ c).aestronglyMeasurable
    exact (supTransportCost_le_essSup hcoup c).trans (hess ▸ htop_le)
  · obtain ⟨W, _, rfl⟩ := exists_isDiscreteCoupling_discreteCouplingMeasure_eq x y hw hv hπ
    have : IsProbabilityMeasure (discreteCouplingMeasure x y W) := hπ.isProbabilityMeasure
    calc
      lpTransportCost c p μ ν ≤ eLpNorm c p (discreteCouplingMeasure x y W) :=
        lpTransportCost_le_eLpNorm hπ c p
      _ ≤ eLpNorm c ∞ (discreteCouplingMeasure x y W) :=
        eLpNorm_le_eLpNorm_of_exponent_le le_top
      _ = essSup c (discreteCouplingMeasure x y W) :=
        (essSup_eq_eLpNorm_top
          (aemeasurable_discreteCouplingMeasure x y W c).aestronglyMeasurable).symm

/-- **Discrete $L^p$-to-$L^\infty$ supremum identity over `1 ≤ p < ∞` without topology.** -/
theorem supTransportCost_finiteProbMeasure_eq_iSup_one_le_lpTransportCost (x : ι → X) (y : κ → Y)
    {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v) (c : X × Y → ℝ≥0∞) :
    supTransportCost c (finiteProbMeasure x w) (finiteProbMeasure y v) =
      ⨆ p : {p : ℝ≥0 // 1 ≤ p},
        lpTransportCost c (p : ℝ≥0∞) (finiteProbMeasure x w) (finiteProbMeasure y v) := by
  have hprob : IsProbabilityMeasure (finiteProbMeasure x w) :=
    isProbabilityMeasure_finiteProbMeasure x hw
  refine le_antisymm ?_ (iSup_le fun p ↦ ?_)
  · rw [supTransportCost_finiteProbMeasure_eq_iSup_lpTransportCost x y hw hv c]
    refine iSup_le fun p ↦ ?_
    exact (lpTransportCost_mono_exponent (ENNReal.coe_le_coe.2 (le_max_left p 1)) c _ _).trans
      (le_iSup (fun q : {q : ℝ≥0 // 1 ≤ q} ↦
        lpTransportCost c q.1 (finiteProbMeasure x w) (finiteProbMeasure y v))
        ⟨max p 1, le_max_right p 1⟩)
  · rw [supTransportCost_finiteProbMeasure_eq_iSup_lpTransportCost x y hw hv c]
    exact le_iSup (fun q : ℝ≥0 ↦
      lpTransportCost c q (finiteProbMeasure x w) (finiteProbMeasure y v)) p.1

/-- **Discrete attainment of `MeasureTheory.supTransportCost` for arbitrary `ℝ≥0∞`-valued
costs.** -/
theorem exists_isDiscreteCoupling_supTransportCost_ennreal_eq (x : ι → X) (y : κ → Y)
    {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v) (c : X × Y → ℝ≥0∞) :
    ∃ W₀ : ι → κ → ℝ, IsDiscreteCoupling w v W₀ ∧
      essSup c (discreteCouplingMeasure x y W₀) =
        supTransportCost c (finiteProbMeasure x w) (finiteProbMeasure y v) := by
  obtain ⟨W₀, hW₀, htop_le⟩ := exists_isDiscreteCoupling_eLpNorm_top_le_iSup x y hw hv c
  have hcoup : TauCeti.IsCoupling (discreteCouplingMeasure x y W₀)
      (finiteProbMeasure x w) (finiteProbMeasure y v) :=
    isCoupling_discreteCouplingMeasure x y hW₀
  have hess : essSup c (discreteCouplingMeasure x y W₀) =
      eLpNorm c ∞ (discreteCouplingMeasure x y W₀) :=
    essSup_eq_eLpNorm_top (aemeasurable_discreteCouplingMeasure x y W₀ c).aestronglyMeasurable
  rw [← supTransportCost_finiteProbMeasure_eq_iSup_lpTransportCost x y hw hv c] at htop_le
  exact ⟨W₀, hW₀, le_antisymm (hess ▸ htop_le) (supTransportCost_le_essSup hcoup c)⟩

/-- **Discrete $L^p$-to-$L^\infty$ convergence without topology.** For arbitrary `c : X × Y → ℝ≥0∞`,
`lpTransportCost c p (finiteProbMeasure x w) (finiteProbMeasure y v)` converges to
`supTransportCost c (finiteProbMeasure x w) (finiteProbMeasure y v)` as `p → ∞`. -/
theorem tendsto_lpTransportCost_atTop_finiteProbMeasure (x : ι → X) (y : κ → Y)
    {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v) (c : X × Y → ℝ≥0∞) :
    Tendsto (fun p : ℝ≥0 ↦ lpTransportCost c p (finiteProbMeasure x w) (finiteProbMeasure y v))
      atTop (𝓝 (supTransportCost c (finiteProbMeasure x w) (finiteProbMeasure y v))) := by
  have : IsProbabilityMeasure (finiteProbMeasure x w) := isProbabilityMeasure_finiteProbMeasure x hw
  rw [supTransportCost_finiteProbMeasure_eq_iSup_lpTransportCost x y hw hv c]
  exact tendsto_atTop_iSup fun _ _ hpq ↦
    lpTransportCost_mono_exponent (ENNReal.coe_le_coe.2 hpq) c _ _

end DiscreteLimit

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma supTransportCost_const_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (hμ : μ Set.univ ≠ 0)
    (hcoup : ∃ π, TauCeti.IsCoupling π μ ν) :
    supTransportCost (fun _ : X × Y ↦ (1 : ℝ≥0∞)) μ ν = 1 := by
  obtain ⟨π₀, hπ₀⟩ := hcoup
  refine le_antisymm ?_ (le_supTransportCost fun π hπ ↦ ?_)
  · exact (supTransportCost_le_essSup hπ₀ _).trans
      (essSup_le_of_ae_le 1 (ae_of_all _ fun _ ↦ le_rfl))
  · have hπ0 : π ≠ 0 := fun h0 ↦
      hμ (by rw [hπ.measure_univ_left, h0, FunLike.coe_zero, Pi.zero_apply])
    rw [essSup_const _ hπ0]

/-- **Strict monotonicity witness (`OT_1 < OT_2 < OT_∞`).** On `Fin 2` with
`μ = ½ δ₀ + ½ δ₁`, `ν = δ₀`, and discrete metric cost `c(i, j) = if i = j then 0 else 1`, the
transport costs satisfy `OT_1 = 1/2 < OT_2 = 1/√2 < OT_∞ = 1`. -/
theorem exists_lpTransportCost_strict_mono_finTwo :
    ∃ (μ ν : Measure (Fin 2)) (c : Fin 2 × Fin 2 → ℝ≥0∞),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        lpTransportCost c 1 μ ν < lpTransportCost c 2 μ ν ∧
        lpTransportCost c 2 μ ν < supTransportCost c μ ν := by
  let μ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  let ν : Measure (Fin 2) := Measure.dirac 0
  let c : Fin 2 × Fin 2 → ℝ≥0∞ := fun p ↦ if p.1 = p.2 then 0 else 1
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.add_halves]⟩
  have hν : IsProbabilityMeasure ν := inferInstance
  have hc : Measurable c := Measurable.of_discrete
  have h1 : lpTransportCost c 1 μ ν = (1 / 2 : ℝ≥0∞) := by
    rw [lpTransportCost_dirac_right hc 1 μ 0,
      eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable]
    simp only [eNorm_eq_self, μ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, c, ite_true, mul_zero, zero_add]
    simp
  have h2 : lpTransportCost c 2 μ ν = (1 / 2 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    rw [lpTransportCost_dirac_right hc 2 μ 0,
      TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
        Measurable.of_discrete.aemeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, μ, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, c, ite_true]
    simp
  have hinf : supTransportCost c μ ν = 1 := by
    rw [supTransportCost_dirac_right hc μ 0]
    refine le_antisymm (essSup_le_of_ae_le 1 (ae_of_all _ fun i ↦ ?_)) ?_
    · fin_cases i <;> simp [c]
    · by_contra hlt
      push Not at hlt
      have hae := ae_iff.1 (ENNReal.ae_le_essSup (fun i ↦ c (i, 0)) (μ := μ))
      have h1_mem : (1 : Fin 2) ∈ {i : Fin 2 | ¬ c (i, 0) ≤ essSup (fun j ↦ c (j, 0)) μ} := by
        simpa [c] using hlt
      have h0 : μ {1} = 0 := measure_mono_null (Set.singleton_subset_iff.2 h1_mem) hae
      have hpos : 0 < μ {1} := by simp [μ]
      exact hpos.ne' h0
  refine ⟨μ, ν, c, hμ, hν, ?_, ?_⟩
  · rw [h1, h2, ← ENNReal.rpow_lt_rpow_iff zero_lt_two, ← ENNReal.rpow_mul,
      one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_two,
      one_div, ← ENNReal.inv_pow, ENNReal.inv_lt_inv]
    norm_num
  · rw [h2, hinf, ← ENNReal.rpow_lt_rpow_iff zero_lt_two, ← ENNReal.rpow_mul,
      one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.one_rpow,
      one_div, ENNReal.inv_lt_one]
    norm_num

/-- **Sharpness of `[IsProbabilityMeasure]` for `lpTransportCost ≤ supTransportCost`.** For
`μ = ν = 2 • δ₀` on `ℝ` and `c = 1`, `OT_1 = 2 > 1 = OT_∞`, showing the probability-measure
assumption cannot be dropped. -/
theorem exists_not_lpTransportCost_le_supTransportCost_nonprob :
    ∃ (μ ν : Measure ℝ) (c : ℝ × ℝ → ℝ≥0∞),
      IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ LowerSemicontinuous c ∧
        (∃ π, TauCeti.IsCoupling π μ ν) ∧
        lpTransportCost c 1 μ ν = 2 ∧ supTransportCost c μ ν = 1 ∧
        ¬ lpTransportCost c 1 μ ν ≤ supTransportCost c μ ν := by
  let μ : Measure ℝ := (2 : ℝ≥0∞) • Measure.dirac 0
  have hμfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let c : ℝ × ℝ → ℝ≥0∞ := fun _ ↦ 1
  have hc_lsc : LowerSemicontinuous c := continuous_const.lowerSemicontinuous
  have hc_meas : Measurable c := measurable_const
  have hcoup : TauCeti.IsCoupling ((2 : ℝ≥0∞) • Measure.dirac (0, 0)) μ μ :=
    (TauCeti.isCoupling_dirac_dirac 0 0).smul 2
  have h1 : lpTransportCost c 1 μ μ = 2 := by
    rw [lpTransportCost_one_eq_transportCost hc_meas, TauCeti.transportCost_const ⟨_, hcoup⟩]
    simp [μ]
  have hinf : supTransportCost c μ μ = 1 :=
    supTransportCost_const_one (by simp [μ]) ⟨_, hcoup⟩
  refine ⟨μ, μ, c, hμfin, hμfin, hc_lsc, ⟨_, hcoup⟩, h1, hinf, ?_⟩
  rw [h1, hinf]
  norm_num

/-- **Sharpness of finite-measure assumptions for `L^p → L^∞` convergence.** For Lebesgue measure
`volume` on `ℝ` and constant cost `c = 1`, `OT_p = ⊤` for every `0 < p < ∞` while `OT_∞ = 1`, so
`lpTransportCost c p volume volume` does not converge to `supTransportCost c volume volume`. -/
theorem exists_lpTransportCost_eq_top_infinite_measure :
    ∃ (μ ν : Measure ℝ) (c : ℝ × ℝ → ℝ≥0∞),
      LowerSemicontinuous c ∧ (∃ π, TauCeti.IsCoupling π μ ν) ∧
        (∀ p : ℝ≥0, 0 < p → lpTransportCost c p μ ν = ⊤) ∧
        supTransportCost c μ ν = 1 ∧
        ¬ Tendsto (fun p : ℝ≥0 ↦ lpTransportCost c p μ ν) atTop (𝓝 (supTransportCost c μ ν)) := by
  let μ : Measure ℝ := volume
  let c : ℝ × ℝ → ℝ≥0∞ := fun _ ↦ 1
  have hc_lsc : LowerSemicontinuous c := continuous_const.lowerSemicontinuous
  have hcoup : TauCeti.IsCoupling μ.diagonalCoupling μ μ := μ.isCoupling_diagonalCoupling
  have hp_top : ∀ p : ℝ≥0, 0 < p → lpTransportCost c p μ μ = ⊤ := fun p hp ↦ by
    rw [lpTransportCost_eq_top_iff]
    intro π hπ
    have hπuniv : π Set.univ = ⊤ := by
      rw [← hπ.measure_univ_left]
      simp [μ]
    have hπ0 : π ≠ 0 := fun h0 ↦ by simp [h0] at hπuniv
    rw [eLpNorm_const (1 : ℝ≥0∞) (ENNReal.coe_ne_zero.2 hp.ne') hπ0]
    simp only [eNorm_eq_self, one_mul, hπuniv]
    have hdiv : 0 < 1 / (p : ℝ≥0∞).toReal := by
      rw [ENNReal.coe_toReal]
      exact one_div_pos.mpr hp
    exact ENNReal.top_rpow_of_pos hdiv
  have hinf : supTransportCost c μ μ = 1 :=
    supTransportCost_const_one (by simp [μ]) ⟨_, hcoup⟩
  refine ⟨μ, μ, c, hc_lsc, ⟨_, hcoup⟩, hp_top, hinf, ?_⟩
  intro htend
  have hev : (fun p : ℝ≥0 ↦ lpTransportCost c p μ μ) =ᶠ[atTop] fun _ ↦ ⊤ :=
    (eventually_gt_atTop (0 : ℝ≥0)).mono fun p hp ↦ hp_top p hp
  have htop_lim : Tendsto (fun p : ℝ≥0 ↦ lpTransportCost c p μ μ) atTop (𝓝 ⊤) :=
    tendsto_const_nhds.congr' hev.symm
  have heq : supTransportCost c μ μ = ⊤ := tendsto_nhds_unique htend htop_lim
  rw [hinf] at heq
  exact ENNReal.one_ne_top heq

end Witnesses

end MeasureTheory
