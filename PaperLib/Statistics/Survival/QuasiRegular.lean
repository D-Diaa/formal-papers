/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Survival.HazardAging
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Quasi-Regular Distributions and Virtual Value Monotonicity

The quasi-regularity class `IsQuasiRegular` (weak regularity / quasiconcavity of revenue in
quantile space) for real Borel measures on `ℝ`, defined in division-free cross-multiplied form via
`survivalFun` and `ProbabilityTheory.cdf`, together with the conditional expected virtual value
`condExpVirtualVal`, quantile-space inscribed-triangle characterization, quantile uniqueness on
`(0, 1)`, atom-at-zero dichotomy, inclusion of `IsIFRA`, and concrete parametric witnesses.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `ProbabilityTheory.condExpVirtualVal`: conditional expected virtual value
  $-v \, S_\mu(v) / F_\mu(v)$ (totalized to `0` where `cdf μ v = 0`).
* `ProbabilityTheory.IsQuasiRegular`: division-free quasi-regularity class on `Measure ℝ`.

## Main results

* `ProbabilityTheory.condExpVirtualVal_eq_neg_mul_one_sub_div`,
  `ProbabilityTheory.condExpVirtualVal_zero_right`, `ProbabilityTheory.condExpVirtualVal_nonpos`,
  `ProbabilityTheory.condExpVirtualVal_of_cdf_eq_zero`,
  `ProbabilityTheory.condExpVirtualVal_of_survivalFun_eq_zero`: basic properties and boundary
  vanishing of the conditional expected virtual value.
* `ProbabilityTheory.isQuasiRegular_iff`, `ProbabilityTheory.survivalFun_mul_cdf_le`,
  `ProbabilityTheory.isQuasiRegular_iff_monotoneOn_condExpVirtualVal`,
  `ProbabilityTheory.cdf_le_div_of_isQuasiRegular`,
  `ProbabilityTheory.isQuasiRegular_iff_cdf_le_div`: virtual-value monotonicity and CDF-ratio
  characterizations of quasi-regularity.
* `ProbabilityTheory.cdf_lt_cdf_of_lt_of_isQuasiRegular`,
  `ProbabilityTheory.cdf_zero_eq_zero_or_eq_dirac_zero_of_isQuasiRegular`,
  `ProbabilityTheory.quantile_eq_upperQuantile_of_isQuasiRegular`: strict CDF growth on
  positive interior levels, atom-at-zero dichotomy, and quantile coincidence on `(0, 1)`.
* `ProbabilityTheory.isQuasiRegular_iff_inscribedTriangle`: inscribed-triangle quantile-space
  characterization for probability laws on `[0, ∞)`.
* `ProbabilityTheory.isQuasiRegular_of_isIFRA`, `ProbabilityTheory.isQuasiRegular_dirac`,
  `ProbabilityTheory.isQuasiRegular_expMeasure`,
  `ProbabilityTheory.isQuasiRegular_uniformMeasure`,
  `ProbabilityTheory.isQuasiRegular_paretoMeasure_iff`,
  `ProbabilityTheory.not_isIFRA_paretoMeasure_one`,
  `ProbabilityTheory.exists_isQuasiRegular_and_not_isIFRA`,
  `ProbabilityTheory.exists_not_isQuasiRegular`: aging-class inclusion and parametric separation
  witnesses.

## References

* R. B. Myerson, *Optimal Auction Design*, Math. Oper. Res. 6 (1981), 58–73,
  doi:10.1287/moor.6.1.58.
* R. J. Cole and S. Rao, *Applications of $\alpha$-Strongly Regular Distributions to Bayesian
  Auctions*, ACM Trans. Econ. Comput. 5 (2017), doi:10.1145/3157083 (`arXiv:1512.02285`).
* R. E. Barlow and F. Proschan, *Mathematical Theory of Reliability*, SIAM, 1996,
  doi:10.1137/1.9781611971194.
* A. W. Marshall and I. Olkin, *Life Distributions*, Springer, 2007,
  doi:10.1007/978-0-387-68477-2.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Conditional expected virtual value -/

section CondExpVirtualVal

/-- Conditional expected virtual value $-v \, S_\mu(v) / F_\mu(v)$ of a real measure $\mu$ at
`v` (totalized to `0` where `cdf μ v = 0`). -/
noncomputable def condExpVirtualVal (μ : Measure ℝ) (v : ℝ) : ℝ :=
  -v * (survivalFun μ v / cdf μ v)

/-- Definitional expansion of `condExpVirtualVal`. -/
theorem condExpVirtualVal_def (μ : Measure ℝ) (v : ℝ) :
    condExpVirtualVal μ v = -v * (survivalFun μ v / cdf μ v) := by rfl

/-- Expression of `condExpVirtualVal μ v` solely in terms of `cdf μ v`. -/
theorem condExpVirtualVal_eq_neg_mul_one_sub_div (μ : Measure ℝ) (v : ℝ) :
    condExpVirtualVal μ v = -v * ((1 - cdf μ v) / cdf μ v) := by
  rw [condExpVirtualVal_def, survivalFun_def]

/-- At `v = 0`, `condExpVirtualVal μ 0` vanishes unconditionally. -/
@[simp]
theorem condExpVirtualVal_zero_right (μ : Measure ℝ) : condExpVirtualVal μ 0 = 0 := by
  simp [condExpVirtualVal_def]

/-- On `[0, ∞)`, `condExpVirtualVal μ v` is nonpositive for every measure `μ`. -/
theorem condExpVirtualVal_nonpos {μ : Measure ℝ} {v : ℝ} (hv : 0 ≤ v) :
    condExpVirtualVal μ v ≤ 0 := by
  rw [condExpVirtualVal_def]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv)
    (div_nonneg (survivalFun_nonneg μ v) (cdf_nonneg μ v))

/-- Where `cdf μ v = 0`, `condExpVirtualVal μ v` evaluates to `0` by totalized division. -/
theorem condExpVirtualVal_of_cdf_eq_zero {μ : Measure ℝ} {v : ℝ} (hv : cdf μ v = 0) :
    condExpVirtualVal μ v = 0 := by
  simp [condExpVirtualVal_def, hv]

/-- Where `survivalFun μ v = 0`, `condExpVirtualVal μ v` vanishes. -/
theorem condExpVirtualVal_of_survivalFun_eq_zero {μ : Measure ℝ} {v : ℝ}
    (hv : survivalFun μ v = 0) : condExpVirtualVal μ v = 0 := by
  simp [condExpVirtualVal_def, hv]

end CondExpVirtualVal

/-! ### 2. Quasi-regularity class and virtual-value / CDF-ratio characterizations -/

section QuasiRegularClass

/-- Quasi-regular distribution class (weak regularity / quasiconcave revenue in quantile space):
for all $0 \le v' \le v$, $v \, S_\mu(v) \, F_\mu(v') \le v' \, S_\mu(v') \, F_\mu(v)$. -/
class IsQuasiRegular (μ : Measure ℝ) : Prop where
  /-- Cross-multiplied monotonicity of $v \mapsto -v \, S_\mu(v) / F_\mu(v)$ on `[0, ∞)`. -/
  survivalFun_mul_cdf_le :
    ∀ ⦃v' v : ℝ⦄, 0 ≤ v' → v' ≤ v →
      v * survivalFun μ v * cdf μ v' ≤ v' * survivalFun μ v' * cdf μ v

/-- Characterization of `IsQuasiRegular μ` via cross-multiplied inequalities on `[0, ∞)`. -/
@[simp, grind =]
theorem isQuasiRegular_iff {μ : Measure ℝ} :
    IsQuasiRegular μ ↔ ∀ ⦃v' v : ℝ⦄, 0 ≤ v' → v' ≤ v →
      v * survivalFun μ v * cdf μ v' ≤ v' * survivalFun μ v' * cdf μ v :=
  ⟨fun h ↦ h.survivalFun_mul_cdf_le, fun h ↦ ⟨h⟩⟩

/-- Cross-multiplied quasi-regularity inequality under `[IsQuasiRegular μ]`. -/
theorem survivalFun_mul_cdf_le (μ : Measure ℝ) [IsQuasiRegular μ] {v' v : ℝ}
    (hv' : 0 ≤ v') (hvv' : v' ≤ v) :
    v * survivalFun μ v * cdf μ v' ≤ v' * survivalFun μ v' * cdf μ v :=
  IsQuasiRegular.survivalFun_mul_cdf_le hv' hvv'

/-- A real measure `μ` is quasi-regular iff `condExpVirtualVal μ` is monotone nondecreasing on
`{v : ℝ | 0 ≤ v ∧ 0 < cdf μ v}` (unconditional for any `μ : Measure ℝ`). -/
theorem isQuasiRegular_iff_monotoneOn_condExpVirtualVal {μ : Measure ℝ} :
    IsQuasiRegular μ ↔ MonotoneOn (condExpVirtualVal μ) {v : ℝ | 0 ≤ v ∧ 0 < cdf μ v} := by
  rw [isQuasiRegular_iff]
  constructor
  · intro h v' hv' v hv hvv'
    rw [condExpVirtualVal_def, condExpVirtualVal_def, neg_mul, neg_mul, neg_le_neg_iff,
      mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hv.2 hv'.2]
    exact h hv'.1 hvv'
  · intro hmono v' v hv' hvv'
    rcases (cdf_nonneg μ v').eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact mul_nonneg (mul_nonneg hv' (survivalFun_nonneg μ v')) (cdf_nonneg μ v)
    · have hvpos : 0 < cdf μ v := hpos.trans_le (monotone_cdf μ hvv')
      have hm := hmono ⟨hv', hpos⟩ ⟨hv'.trans hvv', hvpos⟩ hvv'
      rwa [condExpVirtualVal_def, condExpVirtualVal_def, neg_mul, neg_mul, neg_le_neg_iff,
        mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hvpos hpos] at hm

/-- Upper bound on `cdf μ v'` under `[IsQuasiRegular μ]` when `0 < v' ≤ v` and `0 < cdf μ v`. -/
theorem cdf_le_div_of_isQuasiRegular (μ : Measure ℝ) [IsQuasiRegular μ] {v' v : ℝ}
    (hv' : 0 < v') (hvv' : v' ≤ v) (hv : 0 < cdf μ v) :
    cdf μ v' ≤ v' / (v' + (survivalFun μ v / cdf μ v) * v) := by
  have hv_nonneg : 0 ≤ v := hv'.le.trans hvv'
  have hden : 0 < v' + (survivalFun μ v / cdf μ v) * v :=
    add_pos_of_pos_of_nonneg hv'
      (mul_nonneg (div_nonneg (survivalFun_nonneg μ v) hv.le) hv_nonneg)
  refine (le_div_iff₀ hden).mpr (le_of_mul_le_mul_right ?_ hv)
  have hqr := survivalFun_mul_cdf_le μ hv'.le hvv'
  rw [survivalFun_def μ v'] at hqr
  have h1 : cdf μ v' * (v' + (survivalFun μ v / cdf μ v) * v) * cdf μ v =
      cdf μ v' * v' * cdf μ v + v * survivalFun μ v * cdf μ v' := by
    field_simp [hv.ne']
  linarith only [hqr, h1,
    show cdf μ v' * v' * cdf μ v + v' * (1 - cdf μ v') * cdf μ v = v' * cdf μ v by ring]

/-- CDF-ratio characterization of `IsQuasiRegular μ` when `cdf μ 0 = 0`. -/
theorem isQuasiRegular_iff_cdf_le_div {μ : Measure ℝ} (h0 : cdf μ 0 = 0) :
    IsQuasiRegular μ ↔ ∀ ⦃v : ℝ⦄, 0 < cdf μ v → ∀ ⦃v' : ℝ⦄, 0 ≤ v' → v' < v →
      cdf μ v' ≤ v' / (v' + (survivalFun μ v / cdf μ v) * v) := by
  constructor
  · intro _ v hv v' hv' hlt
    rcases hv'.eq_or_lt with rfl | hv'_pos
    · rw [h0, zero_div]
    · exact cdf_le_div_of_isQuasiRegular μ hv'_pos hlt.le hv
  · intro hbound
    rw [isQuasiRegular_iff]
    intro v' v hv' hvv'
    rcases hvv'.eq_or_lt with rfl | hlt
    · rfl
    · rcases hv'.eq_or_lt with rfl | hv'_pos
      · rw [h0, mul_zero, zero_mul, zero_mul]
      · rcases (cdf_nonneg μ v).eq_or_lt with hv0 | hv_pos
        · have hv'0 : cdf μ v' = 0 :=
            le_antisymm ((monotone_cdf μ hlt.le).trans hv0.symm.le) (cdf_nonneg μ v')
          rw [hv'0, mul_zero, ← hv0, mul_zero]
        · have hv_nonneg : 0 ≤ v := hv'.trans hlt.le
          have hden : 0 < v' + (survivalFun μ v / cdf μ v) * v :=
            add_pos_of_pos_of_nonneg hv'_pos
              (mul_nonneg (div_nonneg (survivalFun_nonneg μ v) hv_pos.le) hv_nonneg)
          have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hden).mp (hbound hv_pos hv' hlt))
            hv_pos.le
          have h1 : cdf μ v' * (v' + (survivalFun μ v / cdf μ v) * v) * cdf μ v =
              cdf μ v' * v' * cdf μ v + v * survivalFun μ v * cdf μ v' := by
            field_simp [hv_pos.ne']
          have h2 : v' * cdf μ v - cdf μ v' * v' * cdf μ v =
              v' * survivalFun μ v' * cdf μ v := by
            rw [survivalFun_def]
            ring
          linarith

end QuasiRegularClass

/-! ### 3. Strict growth, atom-at-zero dichotomy, and quantile coincidence -/

section StructuralProperties

private theorem ae_nonneg_of_Iio_zero_eq_zero {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, x ∈ Set.Ici 0 := by
  rw [ae_iff]
  convert h0 using 2
  ext x
  simp

/-- Under `IsQuasiRegular μ`, `cdf μ` increases strictly across `0 ≤ v' < v` whenever
`0 < cdf μ v'` and `0 < survivalFun μ v`. -/
theorem cdf_lt_cdf_of_lt_of_isQuasiRegular (μ : Measure ℝ) [IsQuasiRegular μ] {v' v : ℝ}
    (hv' : 0 ≤ v') (hvv' : v' < v) (hFv' : 0 < cdf μ v') (hSv : 0 < survivalFun μ v) :
    cdf μ v' < cdf μ v := by
  by_contra hle
  push Not at hle
  have heq : cdf μ v' = cdf μ v := le_antisymm (monotone_cdf μ hvv'.le) hle
  have hSeq : survivalFun μ v' = survivalFun μ v := by
    rw [survivalFun_def, survivalFun_def, heq]
  have hqr := survivalFun_mul_cdf_le μ hv' hvv'.le
  rw [heq, hSeq] at hqr
  have hpos : 0 < survivalFun μ v * cdf μ v := mul_pos hSv (heq ▸ hFv')
  have hvv_le : v ≤ v' := le_of_mul_le_mul_right (by linarith) hpos
  exact hvv'.not_ge hvv_le

/-- Atom-at-zero dichotomy: a quasi-regular probability measure on `[0, ∞)` either has
`cdf μ 0 = 0` or is the Dirac point mass `Measure.dirac 0`. -/
theorem cdf_zero_eq_zero_or_eq_dirac_zero_of_isQuasiRegular (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsQuasiRegular μ] (h0 : μ (Set.Iio 0) = 0) :
    cdf μ 0 = 0 ∨ μ = Measure.dirac 0 := by
  rcases (cdf_nonneg μ 0).eq_or_lt with hzero | hpos
  · exact Or.inl hzero.symm
  · right
    have hS_zero : ∀ v > 0, survivalFun μ v = 0 := fun v hv ↦ by
      have hqr := survivalFun_mul_cdf_le μ le_rfl hv.le
      rw [zero_mul, zero_mul] at hqr
      have hnonpos : survivalFun μ v ≤ 0 := by
        by_contra hlt
        push Not at hlt
        have : 0 < v * survivalFun μ v * cdf μ 0 := mul_pos (mul_pos hv hlt) hpos
        linarith
      exact le_antisymm hnonpos (survivalFun_nonneg μ v)
    have hcdf_one : ∀ v > 0, cdf μ v = 1 := fun v hv ↦ by
      have := hS_zero v hv
      rw [survivalFun_def] at this
      linarith
    have hrc : Tendsto (cdf μ) (𝓝[>] 0) (𝓝 (cdf μ 0)) :=
      ((cdf μ).right_continuous 0).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hev : cdf μ =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
      eventually_nhdsWithin_of_forall hcdf_one
    have hcdf0 : cdf μ 0 = 1 := tendsto_nhds_unique hrc (tendsto_const_nhds.congr' hev.symm)
    refine (survivalFun_eq_iff μ (Measure.dirac 0)).mp fun x ↦ ?_
    rw [survivalFun_dirac]
    by_cases hx : x < 0
    · rw [ite_eq_left hx, survivalFun_def,
        Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ h0 hx, sub_zero]
    · rw [ite_eq_right hx, survivalFun_def]
      have hx0 : 0 ≤ x := not_lt.mp hx
      have hx1 : cdf μ x = 1 :=
        le_antisymm (cdf_le_one μ x) (hcdf0.symm.trans_le (monotone_cdf μ hx0))
      rw [hx1, sub_self]

/-- For a quasi-regular probability measure on `[0, ∞)`, lower and upper quantiles agree on
`(0, 1)`. -/
theorem quantile_eq_upperQuantile_of_isQuasiRegular (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsQuasiRegular μ] (h0 : μ (Set.Iio 0) = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    μ.quantile t = μ.upperQuantile t := by
  refine le_antisymm (Measure.quantile_le_upperQuantile μ ht.1 ht.2) (not_lt.mp fun hlt ↦ ?_)
  set v' : ℝ := μ.quantile t
  set v : ℝ := μ.upperQuantile t
  set y : ℝ := (v' + v) / 2
  have hv' : 0 ≤ v' :=
    Set.OrdConnected.quantile_mem ordConnected_Ici (ae_nonneg_of_Iio_zero_eq_zero h0) ht.1 ht.2
  have hv'y : v' < y := by dsimp only [y]; linarith
  have hyv : y < v := by dsimp only [y]; linarith
  have hFv' : 0 < cdf μ v' := ht.1.trans_le (Measure.le_cdf_quantile μ ht.2)
  have hFy : cdf μ y ≤ t := by
    rw [cdf_eq_real]
    exact (measureReal_mono (Set.Iic_subset_Iio.mpr hyv)).trans
      (Measure.measureReal_Iio_upperQuantile_le μ ht.1)
  have hSy : 0 < survivalFun μ y := survivalFun_pos_iff_cdf_lt_one.mpr (hFy.trans_lt ht.2)
  have hlt_cdf := cdf_lt_cdf_of_lt_of_isQuasiRegular μ hv' hv'y hFv' hSy
  linarith [Measure.le_cdf_quantile μ ht.2]

end StructuralProperties

/-! ### 4. Inscribed triangle characterization in quantile space -/

section InscribedTriangle

private theorem inscribedTriangle_of_isQuasiRegular {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsQuasiRegular μ] (h0 : μ (Set.Iio 0) = 0) {q q' : ℝ} (hq : 0 < q) (hqq' : q ≤ q')
    (hq' : q' < 1) :
    (1 - q') * (q * μ.upperQuantile (1 - q)) ≤ (1 - q) * (q' * μ.upperQuantile (1 - q')) := by
  set v : ℝ := μ.upperQuantile (1 - q)
  set v' : ℝ := μ.upperQuantile (1 - q')
  have hq1_pos : 0 < 1 - q' := sub_pos.mpr hq'
  have hq_lt1 : 1 - q < 1 := sub_lt_self 1 hq
  have hle_lvl : 1 - q' ≤ 1 - q := sub_le_sub_left hqq' 1
  have hv' : 0 ≤ v' := Set.OrdConnected.upperQuantile_mem ordConnected_Ici
    (ae_nonneg_of_Iio_zero_eq_zero h0) hq1_pos (sub_lt_self 1 (hq.trans_le hqq'))
  have hv'v : v' ≤ v :=
    Measure.monotoneOn_upperQuantile μ ⟨hq1_pos, sub_lt_self 1 (hq.trans_le hqq')⟩
      ⟨hq1_pos.trans_le hle_lvl, hq_lt1⟩ hle_lvl
  -- Step 1: Equal-quantile case.
  rcases hv'v.eq_or_lt with heq | hlt
  · rw [heq]
    nlinarith [sub_nonneg.mpr hqq', hv']
  -- Step 2: Strict-quantile perturbation using `x₁ = v' + ε ≤ v - ε = x₂`.
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set C : ℝ := q * (1 - q') + q' * (1 - q) + 1
    have hC_pos : 0 < C := by
      have h1 : 0 ≤ q * (1 - q') := mul_nonneg hq.le hq1_pos.le
      have h2 : 0 ≤ q' * (1 - q) :=
        mul_nonneg (hq.trans_le hqq').le (hq1_pos.trans_le hle_lvl).le
      dsimp only [C]
      linarith only [h1, h2]
    set ε : ℝ := min ((v - v') / 4) (δ / C)
    have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hδ hC_pos)
    have hε_half : ε < (v - v') / 2 := (min_le_left _ _).trans_lt (by linarith)
    have hε_δ : ε * (q * (1 - q') + q' * (1 - q)) ≤ δ := by
      have h1 : ε ≤ δ / C := min_le_right _ _
      have h2 : ε * C ≤ δ := (le_div_iff₀ hC_pos).mp h1
      have hsum : q * (1 - q') + q' * (1 - q) ≤ C := by dsimp only [C]; linarith
      exact (mul_le_mul_of_nonneg_left hsum hε_pos.le).trans h2
    set x₁ : ℝ := v' + ε
    set x₂ : ℝ := v - ε
    have hx₁_nonneg : 0 ≤ x₁ := add_nonneg hv' hε_pos.le
    have hx₁₂ : x₁ ≤ x₂ := by dsimp only [x₁, x₂]; linarith
    have hx₁_cdf : 1 - q' ≤ cdf μ x₁ :=
      (Measure.lt_cdf_of_upperQuantile_lt μ (sub_lt_self 1 (hq.trans_le hqq'))
        (by dsimp only [x₁, v']; linarith)).le
    have hx₁_surv : survivalFun μ x₁ ≤ q' := by rw [survivalFun_def]; linarith
    have hx₂_lt : x₂ < v := by dsimp only [x₂]; linarith
    have hx₂_cdf : cdf μ x₂ ≤ 1 - q := by
      rw [cdf_eq_real]
      exact (measureReal_mono (Set.Iic_subset_Iio.mpr hx₂_lt)).trans
        (Measure.measureReal_Iio_upperQuantile_le μ (hq1_pos.trans_le hle_lvl))
    have hx₂_surv : q ≤ survivalFun μ x₂ := by rw [survivalFun_def]; linarith
    have hqr_x := survivalFun_mul_cdf_le μ hx₁_nonneg hx₁₂
    have hx₂_nonneg : 0 ≤ x₂ := hx₁_nonneg.trans hx₁₂
    have h_lhs : x₂ * q * (1 - q') ≤ x₂ * survivalFun μ x₂ * cdf μ x₁ := by
      refine mul_le_mul ?_ hx₁_cdf hq1_pos.le
        (mul_nonneg hx₂_nonneg (survivalFun_nonneg μ x₂))
      exact mul_le_mul_of_nonneg_left hx₂_surv hx₂_nonneg
    have h_rhs : x₁ * survivalFun μ x₁ * cdf μ x₂ ≤ x₁ * q' * (1 - q) := by
      refine mul_le_mul ?_ hx₂_cdf (cdf_nonneg μ x₂)
        (mul_nonneg hx₁_nonneg (hq.trans_le hqq').le)
      exact mul_le_mul_of_nonneg_left hx₁_surv hx₁_nonneg
    have htr := h_lhs.trans (hqr_x.trans h_rhs)
    linarith only [htr, hε_δ,
      show (v - ε) * q * (1 - q') = (1 - q') * (q * v) - ε * (q * (1 - q')) by ring,
      show (v' + ε) * q' * (1 - q) = (1 - q) * (q' * v') + ε * (q' * (1 - q)) by ring,
      show ε * (q * (1 - q') + q' * (1 - q)) =
        ε * (q * (1 - q')) + ε * (q' * (1 - q)) by ring]

private theorem isQuasiRegular_of_inscribedTriangle {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (htri : ∀ ⦃q q' : ℝ⦄, 0 < q → q ≤ q' → q' < 1 →
      (1 - q') * (q * μ.upperQuantile (1 - q)) ≤ (1 - q) * (q' * μ.upperQuantile (1 - q'))) :
    IsQuasiRegular μ := by
  rw [isQuasiRegular_iff]
  intro v' v hv' hvv'
  -- Step 1: Boundary cases where `cdf μ v' = 0` or `survivalFun μ v = 0`.
  rcases (cdf_nonneg μ v').eq_or_lt with hFv'0 | hFv'
  · rw [← hFv'0, mul_zero]
    exact mul_nonneg (mul_nonneg hv' (survivalFun_nonneg μ v')) (cdf_nonneg μ v)
  · rcases (survivalFun_nonneg μ v).eq_or_lt with hSv0 | hSv
    · rw [← hSv0, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hv' (survivalFun_nonneg μ v')) (cdf_nonneg μ v)
    -- Step 2: Interior perturbation at `q = 1 - cdf μ v` and `q' = 1 - (cdf μ v' - ε)`.
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set t : ℝ := cdf μ v
      set t' : ℝ := cdf μ v'
      have ht't : t' ≤ t := monotone_cdf μ hvv'
      have ht_pos : 0 < t := hFv'.trans_le ht't
      have ht1 : t < 1 := survivalFun_pos_iff_cdf_lt_one.mp hSv
      set K : ℝ := v * survivalFun μ v + v' * t + 1
      have hv_nonneg : 0 ≤ v := hv'.trans hvv'
      have hK_pos : 0 < K := by
        have h1 : 0 ≤ v * survivalFun μ v := mul_nonneg hv_nonneg hSv.le
        have h2 : 0 ≤ v' * t := mul_nonneg hv' ht_pos.le
        dsimp only [K]
        linarith only [h1, h2]
      set ε : ℝ := min (t' / 2) (δ / K)
      have hε_pos : 0 < ε := lt_min (half_pos hFv') (div_pos hδ hK_pos)
      have hε_lt : ε < t' := (min_le_left _ _).trans_lt (half_lt_self hFv')
      have hε_δ : ε * (v * survivalFun μ v + v' * t) ≤ δ := by
        have h1 : ε ≤ δ / K := min_le_right _ _
        have h2 : ε * K ≤ δ := (le_div_iff₀ hK_pos).mp h1
        have hsum : v * survivalFun μ v + v' * t ≤ K := by dsimp only [K]; linarith
        exact (mul_le_mul_of_nonneg_left hsum hε_pos.le).trans h2
      set q : ℝ := 1 - t
      set q' : ℝ := 1 - (t' - ε)
      have hq_pos : 0 < q := sub_pos.mpr ht1
      have hqq' : q ≤ q' := by dsimp only [q, q']; linarith
      have hq'_lt1 : q' < 1 := by dsimp only [q']; linarith
      have hv_le_uq : v ≤ μ.upperQuantile (1 - q) := by
        have hsub : 1 - q = t := by dsimp only [q]; ring
        rw [hsub, Measure.le_upperQuantile_iff μ ht_pos ht1]
        exact (measureReal_mono Set.Iio_subset_Iic_self).trans_eq (cdf_eq_real μ v).symm
      have huq_le_v' : μ.upperQuantile (1 - q') ≤ v' := by
        have hsub : 1 - q' = t' - ε := by dsimp only [q']; ring
        rw [hsub]
        exact Measure.upperQuantile_le_of_lt_cdf μ (sub_pos.mpr hε_lt) (by linarith)
      have htri_q := htri hq_pos hqq' hq'_lt1
      have h1 : (1 - q') * (q * v) ≤ (1 - q') * (q * μ.upperQuantile (1 - q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_le_uq hq_pos.le)
          (by dsimp only [q']; linarith)
      have h2 : (1 - q) * (q' * μ.upperQuantile (1 - q')) ≤ (1 - q) * (q' * v') :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huq_le_v' (by linarith))
          (by dsimp only [q]; linarith)
      have hmain := h1.trans (htri_q.trans h2)
      have hq_eq : q = survivalFun μ v := by dsimp only [q, t]; rw [survivalFun_def]
      have h1q'_eq : 1 - q' = t' - ε := by dsimp only [q']; ring
      have h1q_eq : 1 - q = t := by dsimp only [q]; ring
      have hq'_eq : q' = survivalFun μ v' + ε := by
        dsimp only [q', t']; rw [survivalFun_def]; ring
      rw [h1q'_eq, h1q_eq, hq_eq, hq'_eq] at hmain
      dsimp only [t, t'] at hmain hε_δ
      linarith only [hmain, hε_δ,
        show (cdf μ v' - ε) * (survivalFun μ v * v) =
          v * survivalFun μ v * cdf μ v' - ε * (v * survivalFun μ v) by ring,
        show cdf μ v * ((survivalFun μ v' + ε) * v') =
          v' * survivalFun μ v' * cdf μ v + ε * (v' * cdf μ v) by ring,
        show ε * (v * survivalFun μ v + v' * cdf μ v) =
          ε * (v * survivalFun μ v) + ε * (v' * cdf μ v) by ring]

/-- Inscribed-triangle characterization of `IsQuasiRegular` for probability measures on `[0, ∞)`.
In exceedance-quantile coordinates $v(q) = F_\mu^{-1,+}(1 - q)$, quasi-regularity holds iff
$(1 - q') q v(q) \le (1 - q) q' v(q')$ for all $0 < q \le q' < 1$. -/
theorem isQuasiRegular_iff_inscribedTriangle {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    IsQuasiRegular μ ↔ ∀ ⦃q q' : ℝ⦄, 0 < q → q ≤ q' → q' < 1 →
      (1 - q') * (q * μ.upperQuantile (1 - q)) ≤
        (1 - q) * (q' * μ.upperQuantile (1 - q')) :=
  ⟨fun _ _ _ hq hqq' hq' ↦ inscribedTriangle_of_isQuasiRegular h0 hq hqq' hq',
    isQuasiRegular_of_inscribedTriangle⟩

end InscribedTriangle

/-! ### 5. Hierarchy and parametric separation witnesses -/

section HierarchyAndWitnesses

/-- Every `IsIFRA` measure on `ℝ` is unconditionally `IsQuasiRegular`. -/
theorem isQuasiRegular_of_isIFRA (μ : Measure ℝ) [IsIFRA μ] : IsQuasiRegular μ := by
  rw [isQuasiRegular_iff]
  intro v' v hv' hvv'
  -- Step 1: Boundary case `v' = 0`.
  rcases hv'.eq_or_lt with rfl | hv'_pos
  · rw [zero_mul, zero_mul]
    rcases (survivalFun_nonneg μ 0).eq_or_lt with hS0 | hS0_pos
    · have hSv0 : survivalFun μ v = 0 :=
        le_antisymm ((antitone_survivalFun μ hvv').trans hS0.symm.le) (survivalFun_nonneg μ v)
      rw [hSv0, mul_zero, zero_mul]
    · have hhalf := IsIFRA.survivalFun_rpow_le (μ := μ) (α := 1 / 2) (t := 0)
        (by norm_num) (by norm_num) le_rfl
      rw [mul_zero] at hhalf
      have hsq : survivalFun μ 0 = (survivalFun μ 0 ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (survivalFun_nonneg μ 0)]
        norm_num
      have hle_sq : survivalFun μ 0 ≤ survivalFun μ 0 * survivalFun μ 0 := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (survivalFun_nonneg μ 0) _) hhalf
          (by norm_num : (0 : ℝ) ≤ 2)
        rw [← hsq, Real.rpow_two, sq] at hpow
        exact hpow
      have h1_le : 1 ≤ survivalFun μ 0 := le_of_mul_le_mul_right (by linarith) hS0_pos
      have hS01 : survivalFun μ 0 = 1 := le_antisymm (survivalFun_le_one μ 0) h1_le
      have hF0 : cdf μ 0 = 0 := by
        have := survivalFun_def μ 0
        linarith
      rw [hF0, mul_zero]
  -- Step 2: Positive case `0 < v' ≤ v` via convexity of `exp`.
  · have hv_pos : 0 < v := hv'_pos.trans_le hvv'
    rcases (survivalFun_nonneg μ v).eq_or_lt with hSv0 | hSv_pos
    · rw [← hSv0, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hv'_pos.le (survivalFun_nonneg μ v')) (cdf_nonneg μ v)
    · set α : ℝ := v' / v
      have hα_pos : 0 < α := div_pos hv'_pos hv_pos
      have hα_le1 : α ≤ 1 := (div_le_one hv_pos).mpr hvv'
      have hαv : α * v = v' := div_mul_cancel₀ v' hv_pos.ne'
      have hifra := IsIFRA.survivalFun_rpow_le (μ := μ) hα_pos hα_le1 hv_pos.le
      rw [hαv] at hifra
      set s : ℝ := survivalFun μ v
      set u : ℝ := -Real.log s
      have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ u)
        (sub_nonneg.mpr hα_le1) hα_pos.le (sub_add_cancel 1 α)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      have hexp_u : Real.exp u = s⁻¹ := by
        dsimp only [u]
        rw [Real.exp_neg, Real.exp_log hSv_pos]
      have hexp_αu : Real.exp (α * u) = (s ^ α)⁻¹ := by
        dsimp only [u]
        rw [show α * (-Real.log s) = -(α * Real.log s) by ring, Real.exp_neg,
          Real.rpow_def_of_pos hSv_pos, mul_comm]
      rw [hexp_αu, hexp_u] at hconv
      have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hSv_pos α
      have hmul := mul_le_mul_of_nonneg_right hconv (mul_pos hSv_pos hsα_pos).le
      have hlhs : (s ^ α)⁻¹ * (s * s ^ α) = s := by field_simp [hsα_pos.ne']
      have hrhs : ((1 - α) + α * s⁻¹) * (s * s ^ α) = (1 - α) * s * s ^ α + α * s ^ α := by
        field_simp [hSv_pos.ne']
      rw [hlhs, hrhs] at hmul
      have hcore : s * (1 - s ^ α) ≤ α * s ^ α * (1 - s) := by linarith
      have hv_core : v * (s * (1 - s ^ α)) ≤ v * (α * s ^ α * (1 - s)) :=
        mul_le_mul_of_nonneg_left hcore hv_pos.le
      have hleft : v * s * cdf μ v' ≤ v * (s * (1 - s ^ α)) := by
        rw [show v * (s * (1 - s ^ α)) = v * s * (1 - s ^ α) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hv_pos.le hSv_pos.le)
        rw [show cdf μ v' = 1 - survivalFun μ v' by rw [survivalFun_def]; ring]
        exact sub_le_sub_left hifra 1
      have hright : v * (α * s ^ α * (1 - s)) ≤ v' * survivalFun μ v' * cdf μ v := by
        have h1 : v * (α * s ^ α * (1 - s)) = v' * s ^ α * (1 - s) := by
          calc v * (α * s ^ α * (1 - s)) = (α * v) * s ^ α * (1 - s) := by ring
            _ = v' * s ^ α * (1 - s) := by rw [hαv]
        rw [h1, show cdf μ v = 1 - s by dsimp only [s]; rw [survivalFun_def]; ring]
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (survivalFun_le_one μ v))
        exact mul_le_mul_of_nonneg_left hifra hv'_pos.le
      exact hleft.trans (hv_core.trans hright)

/-- Every Dirac point mass `Measure.dirac a` on `ℝ` is quasi-regular. -/
theorem isQuasiRegular_dirac (a : ℝ) : IsQuasiRegular (Measure.dirac a) := by
  rw [isQuasiRegular_iff]
  intro v' v hv' hvv'
  have hF : ∀ x : ℝ, cdf (Measure.dirac a) x = if x < a then 0 else 1 := fun x ↦ by
    have := survivalFun_def (Measure.dirac a) x
    rw [survivalFun_dirac] at this
    by_cases hx : x < a <;> simp only [hx, ite_true, ite_false] at this ⊢ <;> linarith
  rw [survivalFun_dirac, survivalFun_dirac, hF v', hF v]
  by_cases hv'a : v' < a <;> by_cases hva : v < a
  · simp only [hv'a, hva, ite_true, mul_one, mul_zero, le_refl]
  · simp only [hv'a, hva, ite_true, ite_false, mul_zero, mul_one]
    exact hv'
  · exact absurd (hvv'.trans_lt hva) hv'a
  · simp only [hv'a, hva, ite_false, mul_zero, zero_mul, le_refl]

/-- Every positive-rate exponential law is quasi-regular. -/
theorem isQuasiRegular_expMeasure {r : ℝ} (hr : 0 < r) : IsQuasiRegular (expMeasure r) :=
  @isQuasiRegular_of_isIFRA (expMeasure r) (isIFRA_expMeasure hr)

/-- Every uniform law on `[a, b]` with `0 ≤ a < b` is quasi-regular. -/
theorem isQuasiRegular_uniformMeasure {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsQuasiRegular (TauCeti.Probability.uniformMeasure a b) := by
  rw [isQuasiRegular_iff]
  intro v' v hv' hvv'
  have hba : 0 < b - a := sub_pos.mpr hab
  by_cases hv'a : v' ≤ a
  · have hFv' : cdf (TauCeti.Probability.uniformMeasure a b) v' = 0 := by
      rw [TauCeti.Probability.cdf_uniformMeasure hab, ite_eq_left hv'a]
    rw [hFv', mul_zero]
    exact mul_nonneg (mul_nonneg hv' (survivalFun_nonneg _ v')) (cdf_nonneg _ v)
  · by_cases hbv : b ≤ v
    · have hSv : survivalFun (TauCeti.Probability.uniformMeasure a b) v = 0 := by
        rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure hab,
          ite_eq_right (not_le.mpr (hab.trans_le hbv)), ite_eq_left hbv, sub_self]
      rw [hSv, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hv' (survivalFun_nonneg _ v')) (cdf_nonneg _ v)
    · have hav' : a < v' := not_le.mp hv'a
      have hvb : v < b := not_le.mp hbv
      have hv'b : v' < b := hvv'.trans_lt hvb
      have hav : a < v := hav'.trans_le hvv'
      have hFv' : cdf (TauCeti.Probability.uniformMeasure a b) v' = (v' - a) / (b - a) := by
        rw [TauCeti.Probability.cdf_uniformMeasure hab, ite_eq_right hv'a,
          ite_eq_right (not_le.mpr hv'b)]
      have hFv : cdf (TauCeti.Probability.uniformMeasure a b) v = (v - a) / (b - a) := by
        rw [TauCeti.Probability.cdf_uniformMeasure hab, ite_eq_right (not_le.mpr hav),
          ite_eq_right hbv]
      have hSv' : survivalFun (TauCeti.Probability.uniformMeasure a b) v' =
          (b - v') / (b - a) := by
        rw [survivalFun_def, hFv']; field_simp [hba.ne']; ring
      have hSv : survivalFun (TauCeti.Probability.uniformMeasure a b) v = (b - v) / (b - a) := by
        rw [survivalFun_def, hFv]; field_simp [hba.ne']; ring
      rw [hFv', hFv, hSv', hSv]
      have hgap : v' * ((b - v') / (b - a)) * ((v - a) / (b - a)) -
          v * ((b - v) / (b - a)) * ((v' - a) / (b - a)) =
            (v - v') * (a * (b - v) + v' * (v - a)) / (b - a) ^ 2 := by
        field_simp [hba.ne']
        ring
      have hpos : 0 ≤ (v - v') * (a * (b - v) + v' * (v - a)) / (b - a) ^ 2 :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hvv')
          (add_nonneg (mul_nonneg ha (sub_nonneg.mpr hvb.le))
            (mul_nonneg hv' (sub_nonneg.mpr hav.le)))) (sq_nonneg _)
      linarith

private theorem survivalFun_paretoMeasure_of_le {t r x : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hx : t ≤ x) : survivalFun (paretoMeasure t r) x = (t / x) ^ r := by
  rw [survivalFun_def, TauCeti.Probability.cdf_paretoMeasure_eq ht hr,
    ite_eq_right (not_lt.mpr hx), sub_sub_cancel]

private theorem le_one_of_isQuasiRegular_paretoMeasure {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hqr : IsQuasiRegular (paretoMeasure t r)) : 1 ≤ r := by
  by_contra hr1
  push Not at hr1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h12 : (1 / 2 : ℝ) ^ r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hr
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) ^ r := sub_pos.mpr h12
  set B : ℝ := max 2 ((2 ^ (1 - r) / (1 - (1 / 2 : ℝ) ^ r)) ^ (1 / (1 - r)))
  obtain ⟨M, hM2, hMB⟩ :
      ∃ M : ℝ, 2 ≤ M ∧ 2 ^ (1 - r) ≤ M ^ (1 - r) * (1 - (1 / 2 : ℝ) ^ r) := by
    refine ⟨B + 1, (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one), ?_⟩
    have hB_ge : (2 ^ (1 - r) / (1 - (1 / 2 : ℝ) ^ r)) ^ (1 / (1 - r)) ≤ B + 1 :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hbase_nn : 0 ≤ 2 ^ (1 - r) / (1 - (1 / 2 : ℝ) ^ r) := by positivity
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hB_ge h1r.le
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel h1r.ne', Real.rpow_one] at hrpow
    exact (div_le_iff₀ hden_pos).mp hrpow
  set v' : ℝ := 2 * t
  set v : ℝ := M * t
  have hv'_ge : t ≤ v' := by dsimp only [v']; linarith only [ht]
  have hv_ge : t ≤ v := by
    dsimp only [v]
    exact le_mul_of_one_le_left ht.le (by linarith only [hM2])
  have hqr_ineq := (isQuasiRegular_iff.mp hqr) (v' := v') (v := v)
    (by dsimp only [v']; positivity)
    (by dsimp only [v', v]; exact mul_le_mul_of_nonneg_right hM2 ht.le)
  have hSv' : survivalFun (paretoMeasure t r) v' = (1 / 2 : ℝ) ^ r := by
    rw [survivalFun_paretoMeasure_of_le ht hr hv'_ge,
      show t / v' = 1 / 2 by dsimp only [v']; field_simp [ht.ne']]
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM2
  have hSv : survivalFun (paretoMeasure t r) v = M ^ (-r) := by
    rw [survivalFun_paretoMeasure_of_le ht hr hv_ge,
      show t / v = M⁻¹ by dsimp only [v]; field_simp [ht.ne', hM_pos.ne'],
      Real.inv_rpow hM_pos.le, Real.rpow_neg hM_pos.le]
  have hFv' : cdf (paretoMeasure t r) v' = 1 - (1 / 2 : ℝ) ^ r := by
    linarith only [survivalFun_def (paretoMeasure t r) v', hSv']
  have hFv : cdf (paretoMeasure t r) v = 1 - M ^ (-r) := by
    linarith only [survivalFun_def (paretoMeasure t r) v, hSv]
  rw [hSv', hSv, hFv', hFv] at hqr_ineq
  have hlhs : v * M ^ (-r) * (1 - (1 / 2 : ℝ) ^ r) =
      t * (M ^ (1 - r) * (1 - (1 / 2 : ℝ) ^ r)) := by
    have hMp : M * M ^ (-r) = M ^ (1 - r) := by
      calc M * M ^ (-r) = M ^ (1 : ℝ) * M ^ (-r) := by rw [Real.rpow_one]
        _ = M ^ (1 + -r) := (Real.rpow_add hM_pos _ _).symm
        _ = M ^ (1 - r) := by rw [sub_eq_add_neg]
    dsimp only [v]
    calc M * t * M ^ (-r) * (1 - (1 / 2 : ℝ) ^ r)
        = t * (M * M ^ (-r) * (1 - (1 / 2 : ℝ) ^ r)) := by ring
      _ = t * (M ^ (1 - r) * (1 - (1 / 2 : ℝ) ^ r)) := by rw [hMp]
  have hrhs : v' * (1 / 2 : ℝ) ^ r * (1 - M ^ (-r)) =
      t * (2 ^ (1 - r) * (1 - M ^ (-r))) := by
    have h2p : (2 : ℝ) * (1 / 2 : ℝ) ^ r = 2 ^ (1 - r) := by
      calc (2 : ℝ) * (1 / 2 : ℝ) ^ r
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-r) := by
              rw [Real.rpow_one, one_div, Real.inv_rpow zero_le_two,
                ← Real.rpow_neg zero_le_two]
        _ = (2 : ℝ) ^ (1 + -r) := (Real.rpow_add zero_lt_two _ _).symm
        _ = (2 : ℝ) ^ (1 - r) := by rw [sub_eq_add_neg]
    dsimp only [v']
    calc 2 * t * (1 / 2 : ℝ) ^ r * (1 - M ^ (-r))
        = t * ((2 * (1 / 2 : ℝ) ^ r) * (1 - M ^ (-r))) := by ring
      _ = t * (2 ^ (1 - r) * (1 - M ^ (-r))) := by rw [h2p]
  rw [hlhs, hrhs] at hqr_ineq
  have hcancel := le_of_mul_le_mul_left hqr_ineq ht
  have hMr_pos : 0 < M ^ (-r) := Real.rpow_pos_of_pos hM_pos (-r)
  have h2_pos : 0 < (2 : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos zero_lt_two (1 - r)
  have hlt1 : M ^ (1 - r) * (1 - (1 / 2 : ℝ) ^ r) < 2 ^ (1 - r) * 1 :=
    hcancel.trans_lt (mul_lt_mul_of_pos_left (sub_lt_self 1 hMr_pos) h2_pos)
  exact absurd hlt1 (not_lt_of_ge (by simpa [mul_one] using hMB))

private theorem isQuasiRegular_paretoMeasure_of_one_le {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hr1 : 1 ≤ r) : IsQuasiRegular (paretoMeasure t r) := by
  rw [isQuasiRegular_iff]
  intro v' v hv' hvv'
  by_cases hv't : v' < t
  · rw [TauCeti.Probability.cdf_paretoMeasure_eq ht hr, ite_eq_left hv't, mul_zero]
    exact mul_nonneg (mul_nonneg hv' (survivalFun_nonneg _ v')) (cdf_nonneg _ v)
  · have htv' : t ≤ v' := not_lt.mp hv't
    have htv : t ≤ v := htv'.trans hvv'
    have hv'_pos : 0 < v' := ht.trans_le htv'
    have hv_pos : 0 < v := ht.trans_le htv
    set u : ℝ := t / v
    set u' : ℝ := t / v'
    have hu_pos : 0 < u := div_pos ht hv_pos
    have hu'_pos : 0 < u' := div_pos ht hv'_pos
    have huu' : u ≤ u' := div_le_div_of_nonneg_left ht.le hv'_pos hvv'
    set x : ℝ := u / u'
    have hx_pos : 0 < x := div_pos hu_pos hu'_pos
    have hx_le1 : x ≤ 1 := (div_le_one hu'_pos).mpr huu'
    have hxr1 : x ^ (r - 1) ≤ 1 := Real.rpow_le_one hx_pos.le hx_le1 (sub_nonneg.mpr hr1)
    have hxr_le : x ^ r ≤ x ^ (r - 1) := by
      have hxmul : x ^ r = x ^ (r - 1) * x := by
        rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
      rw [hxmul]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hx_pos.le _) hx_le1
    have hxu' : x * u' = u := div_mul_cancel₀ u hu'_pos.ne'
    have hur : u ^ r = x ^ r * u' ^ r := by rw [← hxu', Real.mul_rpow hx_pos.le hu'_pos.le]
    have hur1 : u ^ (r - 1) = x ^ (r - 1) * u' ^ (r - 1) := by
      rw [← hxu', Real.mul_rpow hx_pos.le hu'_pos.le]
    have hu'_nn : 0 ≤ u' ^ r := Real.rpow_nonneg hu'_pos.le r
    have hu'1_pos : 0 < u' ^ (r - 1) := Real.rpow_pos_of_pos hu'_pos (r - 1)
    have hineq_x : x ^ (r - 1) * (1 - u' ^ r) ≤ 1 - x ^ r * u' ^ r := by
      have h1 : x ^ (r - 1) * (1 - u' ^ r) = x ^ (r - 1) - x ^ (r - 1) * u' ^ r := by ring
      have h2 : x ^ r * u' ^ r ≤ x ^ (r - 1) * u' ^ r :=
        mul_le_mul_of_nonneg_right hxr_le hu'_nn
      linarith only [hxr1, h1, h2]
    have hineq_u := mul_le_mul_of_nonneg_left hineq_x hu'1_pos.le
    have hSv' : survivalFun (paretoMeasure t r) v' = u' ^ r :=
      survivalFun_paretoMeasure_of_le ht hr htv'
    have hSv : survivalFun (paretoMeasure t r) v = u ^ r :=
      survivalFun_paretoMeasure_of_le ht hr htv
    have hFv' : cdf (paretoMeasure t r) v' = 1 - u' ^ r := by
      linarith only [survivalFun_def (paretoMeasure t r) v', hSv']
    have hFv : cdf (paretoMeasure t r) v = 1 - u ^ r := by
      linarith only [survivalFun_def (paretoMeasure t r) v, hSv]
    rw [hSv', hSv, hFv', hFv]
    have hlhs : v * u ^ r * (1 - u' ^ r) = t * (u ^ (r - 1) * (1 - u' ^ r)) := by
      have huv : v * u ^ r = t * u ^ (r - 1) := by
        have : u ^ r = u ^ (r - 1) * u := by
          rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
        rw [this, mul_comm (u ^ (r - 1)) u, ← mul_assoc,
          show v * u = t by dsimp only [u]; field_simp [hv_pos.ne']]
      rw [huv, mul_assoc]
    have hrhs : v' * u' ^ r * (1 - u ^ r) = t * (u' ^ (r - 1) * (1 - u ^ r)) := by
      have hu'v' : v' * u' ^ r = t * u' ^ (r - 1) := by
        have : u' ^ r = u' ^ (r - 1) * u' := by
          rw [← Real.rpow_add_one hu'_pos.ne', sub_add_cancel]
        rw [this, mul_comm (u' ^ (r - 1)) u', ← mul_assoc,
          show v' * u' = t by dsimp only [u']; field_simp [hv'_pos.ne']]
      rw [hu'v', mul_assoc]
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    calc u ^ (r - 1) * (1 - u' ^ r)
        = u' ^ (r - 1) * (x ^ (r - 1) * (1 - u' ^ r)) := by rw [hur1]; ring
      _ ≤ u' ^ (r - 1) * (1 - x ^ r * u' ^ r) := hineq_u
      _ = u' ^ (r - 1) * (1 - u ^ r) := by rw [hur]

/-- A nondegenerate Pareto law `paretoMeasure t r` (`0 < t`, `0 < r`) is quasi-regular if and
only if `1 ≤ r`. -/
theorem isQuasiRegular_paretoMeasure_iff {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    IsQuasiRegular (paretoMeasure t r) ↔ 1 ≤ r :=
  ⟨le_one_of_isQuasiRegular_paretoMeasure ht hr, isQuasiRegular_paretoMeasure_of_one_le ht hr⟩

/-- The Pareto distribution `paretoMeasure t 1` (`0 < t`) is not IFRA, witnessed at `v = 9 * t`
and `α = 1 / 2`. -/
theorem not_isIFRA_paretoMeasure_one {t : ℝ} (ht : 0 < t) : ¬ IsIFRA (paretoMeasure t 1) := by
  rw [isIFRA_iff]
  intro h
  have hle := h (α := 1 / 2) (t := 9 * t) (by norm_num) (by norm_num) (by positivity)
  have h9 : t ≤ 9 * t := by linarith
  have h92 : t ≤ (1 / 2 : ℝ) * (9 * t) := by linarith
  have hS9 : survivalFun (paretoMeasure t 1) (9 * t) = 1 / 9 := by
    rw [survivalFun_paretoMeasure_of_le ht one_pos h9, Real.rpow_one]
    field_simp [ht.ne']
  have hS92 : survivalFun (paretoMeasure t 1) ((1 / 2 : ℝ) * (9 * t)) = 2 / 9 := by
    rw [survivalFun_paretoMeasure_of_le ht one_pos h92, Real.rpow_one]
    field_simp [ht.ne']
  have hpow : (1 / 9 : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 := by
    rw [show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hS9, hS92, hpow] at hle
  norm_num at hle

private theorem paretoMeasure_one_Iio_zero (r : ℝ) :
    paretoMeasure 1 r (Set.Iio 0) = 0 :=
  measure_mono_null (fun x (hx : x < 0) ↦ show ¬ (1 ≤ x) by linarith)
    (ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 r))

/-- Strict separation witness: a probability measure on `[0, ∞)` that is quasi-regular and not
IFRA (`paretoMeasure 1 1`). -/
theorem exists_isQuasiRegular_and_not_isIFRA :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      IsQuasiRegular μ ∧ ¬ IsIFRA μ :=
  ⟨paretoMeasure 1 1, isProbabilityMeasure_paretoMeasure one_pos one_pos,
    paretoMeasure_one_Iio_zero 1, (isQuasiRegular_paretoMeasure_iff one_pos one_pos).mpr le_rfl,
    not_isIFRA_paretoMeasure_one one_pos⟩

/-- Negative witness: a probability measure on `[0, ∞)` that is not quasi-regular
(`paretoMeasure 1 (1 / 2)`). -/
theorem exists_not_isQuasiRegular :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ ¬ IsQuasiRegular μ :=
  ⟨paretoMeasure 1 (1 / 2), isProbabilityMeasure_paretoMeasure one_pos (by norm_num),
    paretoMeasure_one_Iio_zero (1 / 2), fun h ↦ by
      linarith [(isQuasiRegular_paretoMeasure_iff one_pos (by norm_num)).mp h]⟩

end HierarchyAndWitnesses

end ProbabilityTheory
