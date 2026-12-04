/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.FundamentalDomain
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.PoissonSummation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Intended-Domain Non-Vacuity and Normalization Witnesses for Weil's Formula and Poisson Summation

This module instantiates Weil's quotient integral formula, the $\sigma$-finite Tonelli converse
criterion, measurable fundamental domains and domain-independence, the Plancherel measure on the
quotient dual, and the general Poisson Summation Formula on the non-compact, non-discrete,
second-countable locally compact Hausdorff abelian group $G = \mathrm{Multiplicative}\,\mathbb{R}$
with its infinite closed discrete lattice $H = \mathbb{Z} \le \mathrm{Multiplicative}\,\mathbb{R}$
and two distinct Borel measurable fundamental domains $\Delta_1 = [0, 1)$ and
$\Delta_2 = [1/2, 3/2)$.

In addition to establishing joint satisfiability of all hypothesis bundles on a genuine
non-degenerate object, the witness verifies exact quantitative normalization: for Lebesgue Haar
measure on $\mathbb{R}$ and counting measure on $\mathbb{Z}$, the induced Weil quotient measure on
$\mathbb{R}/\mathbb{Z}$ has total mass $1$, the integral of the non-constant $\mathbb{Z}$-periodic
fractional-part function over both $\Delta_1$ and $\Delta_2$ equals $1/2$, and the annihilator
Plancherel measure assigns mass $1$ to the trivial character in $\mathbb{Z}^\perp$.

## Main declarations

* `MeasureTheory.intSubgroup`: the closed discrete integer lattice inside `Multiplicative ℝ`, with
  `MeasureTheory.isClosed_intSubgroup`, `MeasureTheory.instDiscreteTopologyIntSubgroup`,
  `MeasureTheory.infinite_intSubgroup`, and `MeasureTheory.intSubgroup_ne_top`.
* `MeasureTheory.unitIntervalDomain` and `MeasureTheory.shiftedIntervalDomain`: two distinct Borel
  measurable fundamental domains for `intSubgroup` in `Multiplicative ℝ`.
* `PontryaginDual.exists_realInt_weil_fundamentalDomain_poisson`: joint non-vacuity and
  quantitative normalization witness for Weil's formula, Tonelli's converse criterion, measurable
  fundamental domains, domain independence, and the Poisson Summation Formula on
  `(Multiplicative ℝ, intSubgroup)`.

## Source correspondence

* Intended-domain non-vacuity and normalization checks for Theorem D.1.2.1, Lemma D.1.2.3,
  Proposition D.1.2.4, Corollary D.1.2.5, Situation D.1.2.6, Theorem D.1.2.7, and Remark D.1.2.8.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

@[expose] public section
noncomputable section

namespace MeasureTheory

/-- The closed discrete subgroup of integers inside `Multiplicative ℝ`. -/
def intSubgroup : Subgroup (Multiplicative ℝ) where
  carrier := {x | ∃ n : ℤ, Multiplicative.ofAdd (n : ℝ) = x}
  mul_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, by simp [Int.cast_add]⟩
  one_mem' := ⟨0, by simp⟩
  inv_mem' := by
    rintro _ ⟨n, rfl⟩
    exact ⟨-n, by simp [Int.cast_neg]⟩

@[simp, grind =]
theorem mem_intSubgroup_iff {x : Multiplicative ℝ} :
    x ∈ intSubgroup ↔ ∃ n : ℤ, Multiplicative.ofAdd (n : ℝ) = x :=
  Iff.rfl

/-- `intSubgroup` is closed in `Multiplicative ℝ`. -/
theorem isClosed_intSubgroup : IsClosed (intSubgroup : Set (Multiplicative ℝ)) := by
  have heq : (intSubgroup : Set (Multiplicative ℝ)) =
      Multiplicative.toAdd ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp only [SetLike.mem_coe, mem_intSubgroup_iff, mem_preimage, mem_range]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by rw [← hn]; rfl⟩,
      fun ⟨n, hn⟩ ↦ ⟨n, by rw [hn]; rfl⟩⟩
  rw [heq]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_toAdd

/-- `intSubgroup` carries the discrete subspace topology. -/
instance instDiscreteTopologyIntSubgroup : DiscreteTopology intSubgroup := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨x, ⟨n, rfl⟩⟩
  have hpre : ({⟨Multiplicative.ofAdd (n : ℝ), ⟨n, rfl⟩⟩} : Set intSubgroup) =
      ((↑) : intSubgroup → Multiplicative ℝ) ⁻¹'
        (Multiplicative.toAdd ⁻¹' Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) := by
    ext ⟨y, ⟨m, rfl⟩⟩
    simp only [mem_singleton_iff, mem_preimage, toAdd_ofAdd, mem_Ioo]
    constructor
    · intro h
      have hm : (m : ℝ) = (n : ℝ) :=
        congrArg (fun z : intSubgroup ↦ Multiplicative.toAdd z.1) h
      rw [hm]
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have hlt1 : (n - 1 : ℤ) < m := by
        exact_mod_cast (by push_cast; linarith : ((n - 1 : ℤ) : ℝ) < (m : ℝ))
      have hlt2 : m < (n + 1 : ℤ) := by
        exact_mod_cast (by push_cast; linarith : (m : ℝ) < ((n + 1 : ℤ) : ℝ))
      have hmn : m = n := by omega
      subst hmn
      rfl
  rw [hpre]
  exact (isOpen_Ioo.preimage continuous_toAdd).preimage continuous_subtype_val

/-- `intSubgroup` is infinite. -/
theorem infinite_intSubgroup : Infinite intSubgroup :=
  Infinite.of_injective (fun n : ℤ ↦ (⟨Multiplicative.ofAdd (n : ℝ), ⟨n, rfl⟩⟩ : intSubgroup))
    fun m n h ↦ by
      have hm : (m : ℝ) = (n : ℝ) := congrArg (fun z : intSubgroup ↦ Multiplicative.toAdd z.1) h
      exact_mod_cast hm

/-- `intSubgroup` is a proper subgroup of `Multiplicative ℝ`. -/
theorem intSubgroup_ne_top : intSubgroup ≠ ⊤ := by
  intro htop
  have hmem : Multiplicative.ofAdd (1 / 2 : ℝ) ∈ intSubgroup := by rw [htop]; trivial
  obtain ⟨n, hn⟩ := hmem
  have hval : (n : ℝ) = 1 / 2 := congrArg Multiplicative.toAdd hn
  have hlt0 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  have hlt1 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < (1 : ℝ))
  omega

/-- The standard fundamental domain `[0, 1)` for `intSubgroup` in `Multiplicative ℝ`. -/
def unitIntervalDomain : Set (Multiplicative ℝ) :=
  Multiplicative.ofAdd '' Set.Ico (0 : ℝ) 1

/-- The shifted fundamental domain `[1/2, 3/2)` for `intSubgroup` in `Multiplicative ℝ`. -/
def shiftedIntervalDomain : Set (Multiplicative ℝ) :=
  Multiplicative.ofAdd '' Set.Ico (1 / 2 : ℝ) (3 / 2)

/-- `unitIntervalDomain` and `shiftedIntervalDomain` are distinct subsets of `Multiplicative ℝ`. -/
theorem unitIntervalDomain_ne_shiftedIntervalDomain :
    unitIntervalDomain ≠ shiftedIntervalDomain := by
  intro heq
  have h0 : Multiplicative.ofAdd (0 : ℝ) ∈ unitIntervalDomain :=
    ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  rw [heq] at h0
  obtain ⟨r, ⟨hr1, _⟩, hr0⟩ := h0
  have : r = 0 := congrArg Multiplicative.toAdd hr0
  linarith

private lemma bijOn_mk_Ico (a : ℝ) :
    BijOn (QuotientGroup.mk : Multiplicative ℝ → Multiplicative ℝ ⧸ intSubgroup)
      (Multiplicative.ofAdd '' Set.Ico a (a + 1)) univ := by
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩ _ ⟨y, ⟨hy1, hy2⟩, rfl⟩ hxy
    have hmem : (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y ∈ intSubgroup :=
      QuotientGroup.eq.mp hxy
    obtain ⟨n, hn⟩ := hmem
    have hval : (n : ℝ) = y - x := by
      have h := congrArg Multiplicative.toAdd hn
      simpa [sub_eq_neg_add] using h
    have hlt1 : (-1 : ℤ) < n := by
      exact_mod_cast (by push_cast; linarith : ((-1 : ℤ) : ℝ) < (n : ℝ))
    have hlt2 : n < (1 : ℤ) := by
      exact_mod_cast (by push_cast; linarith : (n : ℝ) < ((1 : ℤ) : ℝ))
    have hn0 : n = 0 := by omega
    have hxy' : x = y := by subst hn0; simp at hval; linarith
    rw [hxy']
  · intro q _
    induction q using QuotientGroup.induction_on with
    | H g =>
      let x : ℝ := Multiplicative.toAdd g
      let n : ℤ := ⌊x - a⌋
      let r : ℝ := x - (n : ℝ)
      have hr1 : a ≤ r := by
        have := Int.floor_le (x - a)
        dsimp [r, n]; linarith
      have hr2 : r < a + 1 := by
        have := Int.lt_floor_add_one (x - a)
        dsimp [r, n]; linarith
      refine ⟨Multiplicative.ofAdd r, ⟨r, ⟨hr1, hr2⟩, rfl⟩, ?_⟩
      rw [QuotientGroup.eq]
      refine ⟨n, ?_⟩
      apply Multiplicative.toAdd.injective
      simp [r, x]

/-- `unitIntervalDomain` is mapped bijectively onto `Multiplicative ℝ ⧸ intSubgroup` by the
quotient projection. -/
theorem bijOn_mk_unitIntervalDomain :
    BijOn (QuotientGroup.mk : Multiplicative ℝ → Multiplicative ℝ ⧸ intSubgroup)
      unitIntervalDomain univ := by
  simpa [unitIntervalDomain] using bijOn_mk_Ico 0

/-- `shiftedIntervalDomain` is mapped bijectively onto `Multiplicative ℝ ⧸ intSubgroup` by the
quotient projection. -/
theorem bijOn_mk_shiftedIntervalDomain :
    BijOn (QuotientGroup.mk : Multiplicative ℝ → Multiplicative ℝ ⧸ intSubgroup)
      shiftedIntervalDomain univ := by
  have heq : shiftedIntervalDomain =
      Multiplicative.ofAdd '' Set.Ico (1 / 2 : ℝ) (1 / 2 + 1) := by
    simp only [shiftedIntervalDomain]; norm_num
  rw [heq]
  exact bijOn_mk_Ico (1 / 2)

end MeasureTheory

namespace PontryaginDual

private def realHomeoMul : ℝ ≃ₜ Multiplicative ℝ where
  toFun := Multiplicative.ofAdd
  invFun := Multiplicative.toAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_ofAdd
  continuous_invFun := continuous_toAdd

/-- **Joint intended-domain non-vacuity and quantitative normalization witness**:
on the non-compact, non-discrete, second-countable LCA group `G = Multiplicative ℝ` with its
infinite closed discrete lattice `H = intSubgroup`, Lebesgue Haar measure `μG`, counting measure
`Measure.count` on `H`, and the two distinct Borel measurable fundamental domains
`Δ₁ = unitIntervalDomain` and `Δ₂ = shiftedIntervalDomain`:

1. Weil's quotient integral formula (both the `L¹` formula and the converse Tonelli criterion)
   holds for `f = Δ₁.indicator 1` with `∫ f ∂μG = 1`.
2. The measurable fundamental domain coset sum equals `1` and the induced Weil quotient measure
   assigns total mass `1` to `Multiplicative ℝ ⧸ intSubgroup`.
3. The non-constant `intSubgroup`-invariant fractional-part function has equal integrals `1 / 2`
   over both `Δ₁` and `Δ₂`.
4. The annihilator Plancherel measure on `dualAnnihilator intSubgroup` is a regular Haar measure,
   `f̂|_{H^⊥}` is integrable, the pointwise Poisson Summation Formula holds for every
   `x : Multiplicative ℝ`, and the annihilator Plancherel measure assigns exact mass `1` to the
   trivial character `{1}`. -/
theorem exists_realInt_weil_fundamentalDomain_poisson :
    let _ : MeasurableSpace (Multiplicative ℝ) := borel (Multiplicative ℝ)
    let _ : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩
    let _ : MeasurableSpace (Multiplicative ℝ ⧸ intSubgroup) :=
      borel (Multiplicative ℝ ⧸ intSubgroup)
    let _ : BorelSpace (Multiplicative ℝ ⧸ intSubgroup) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) :=
      borel (PontryaginDual (Multiplicative ℝ))
    let _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ ⧸ intSubgroup)) :=
      borel (PontryaginDual (Multiplicative ℝ ⧸ intSubgroup))
    let _ : BorelSpace (PontryaginDual (Multiplicative ℝ ⧸ intSubgroup)) := ⟨rfl⟩
    ∃ (μG : Measure (Multiplicative ℝ)) (_ : μG.IsHaarMeasure) (_ : μG.Regular)
      (_ : SigmaFinite μG) (f g : Multiplicative ℝ → ℂ),
      Integrable f μG ∧
      ∫ x, f x ∂μG = 1 ∧
      (∀ x : Multiplicative ℝ,
        ∫ h : intSubgroup, f ((h : Multiplicative ℝ) * x) ∂Measure.count = 1) ∧
      ∫ q, quotientIntegral (Measure.count : Measure intSubgroup) f q
          ∂(weilQuotientMeasure isClosed_intSubgroup μG Measure.count) = 1 ∧
      ∑' h : intSubgroup, cosetDomainIntegral μG unitIntervalDomain f h = 1 ∧
      weilQuotientMeasure isClosed_intSubgroup μG Measure.count Set.univ = 1 ∧
      (∀ (x : Multiplicative ℝ) (h : intSubgroup), g (x * (h : Multiplicative ℝ)) = g x) ∧
      g (Multiplicative.ofAdd 0) ≠ g (Multiplicative.ofAdd (1 / 2)) ∧
      ∫ x in unitIntervalDomain, g x ∂μG = ∫ x in shiftedIntervalDomain, g x ∂μG ∧
      ∫ x in unitIntervalDomain, g x ∂μG = (1 / 2 : ℂ) ∧
      Integrable (fun χ : dualAnnihilator intSubgroup ↦ l1FourierTransform μG f χ.1)
        (annihilatorPlancherelMeasure isClosed_intSubgroup μG Measure.count) ∧
      (∀ x : Multiplicative ℝ,
        ∫ h : intSubgroup, f ((h : Multiplicative ℝ)⁻¹ * x) ∂Measure.count =
          ∫ χ : dualAnnihilator intSubgroup,
            l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
              ∂(annihilatorPlancherelMeasure isClosed_intSubgroup μG Measure.count)) ∧
      annihilatorPlancherelMeasure isClosed_intSubgroup μG Measure.count {1} = 1 := by
  let _ : MeasurableSpace (Multiplicative ℝ) := borel (Multiplicative ℝ)
  have _ : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩
  let _ : MeasurableSpace (Multiplicative ℝ ⧸ intSubgroup) :=
    borel (Multiplicative ℝ ⧸ intSubgroup)
  have _ : BorelSpace (Multiplicative ℝ ⧸ intSubgroup) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) :=
    borel (PontryaginDual (Multiplicative ℝ))
  have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ ⧸ intSubgroup)) :=
    borel (PontryaginDual (Multiplicative ℝ ⧸ intSubgroup))
  have _ : BorelSpace (PontryaginDual (Multiplicative ℝ ⧸ intSubgroup)) := ⟨rfl⟩
  have _ : IsClosed (intSubgroup : Set (Multiplicative ℝ)) := isClosed_intSubgroup
  let em : ℝ ≃ᵐ Multiplicative ℝ := realHomeoMul.toMeasurableEquiv
  let μG : Measure (Multiplicative ℝ) := (volume : Measure ℝ).map em
  have hμG_left : μG.IsMulLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    change (Measure.map em volume).map (a * ·) = Measure.map em volume
    rw [Measure.map_map (continuous_const_mul a).measurable em.measurable]
    have hcomp : (fun x : Multiplicative ℝ ↦ a * x) ∘ (em : ℝ → Multiplicative ℝ) =
        (em : ℝ → Multiplicative ℝ) ∘ (fun x : ℝ ↦ Multiplicative.toAdd a + x) := by
      ext x; rfl
    rw [hcomp, ← Measure.map_map em.measurable (continuous_const_add _).measurable,
      map_add_left_eq_self]
  have hμG_fin : IsFiniteMeasureOnCompacts μG :=
    Measure.IsFiniteMeasureOnCompacts.map volume realHomeoMul
  have hμG_pos : μG.IsOpenPosMeasure :=
    realHomeoMul.continuous.isOpenPosMeasure_map realHomeoMul.surjective
  have hμG_haar : μG.IsHaarMeasure := ⟨⟩
  have hμG_reg : μG.Regular := Measure.Regular.map (μ := volume) realHomeoMul
  have hμG_sf : SigmaFinite μG := inferInstance
  have hΔ1_meas : MeasurableSet unitIntervalDomain := by
    have : unitIntervalDomain = em '' Set.Ico (0 : ℝ) 1 := rfl
    rw [this]
    exact em.measurableSet_image.mpr measurableSet_Ico
  have hΔ2_meas : MeasurableSet shiftedIntervalDomain := by
    have : shiftedIntervalDomain = em '' Set.Ico (1 / 2 : ℝ) (3 / 2) := rfl
    rw [this]
    exact em.measurableSet_image.mpr measurableSet_Ico
  have hμG_Δ1 : μG unitIntervalDomain = 1 := by
    have hpre : em ⁻¹' unitIntervalDomain = Set.Ico (0 : ℝ) 1 := by
      ext x; simp [unitIntervalDomain, em, realHomeoMul]
    rw [Measure.map_apply em.measurable hΔ1_meas, hpre, Real.volume_Ico]
    norm_num
  let f : Multiplicative ℝ → ℂ := unitIntervalDomain.indicator (fun _ ↦ (1 : ℂ))
  let g : Multiplicative ℝ → ℂ := fun x ↦ ((Int.fract (Multiplicative.toAdd x) : ℝ) : ℂ)
  have hf_int : Integrable f μG :=
    (integrableOn_const (by rw [hμG_Δ1]; exact ENNReal.one_ne_top)).integrable_indicator hΔ1_meas
  have hf_integral : ∫ x, f x ∂μG = 1 := by
    simp [f, integral_indicator_const _ hΔ1_meas, measureReal_def, hμG_Δ1]
  have hcount_one (x : Multiplicative ℝ) :
      ∫ h : intSubgroup, f ((h : Multiplicative ℝ) * x) ∂Measure.count = 1 := by
    obtain ⟨d, hdΔ, hdq⟩ := bijOn_mk_unitIntervalDomain.2.2 (mem_univ (x : _ ⧸ intSubgroup))
    have hmemH : d * x⁻¹ ∈ intSubgroup := by
      have h1 : x⁻¹ * d ∈ intSubgroup := QuotientGroup.eq.mp hdq.symm
      rwa [mul_comm] at h1
    let h₀ : intSubgroup := ⟨d * x⁻¹, hmemH⟩
    have hfun : (fun h : intSubgroup ↦ f ((h : Multiplicative ℝ) * x)) =
        ({h₀} : Set intSubgroup).indicator (fun _ ↦ (1 : ℂ)) := by
      ext h
      by_cases hh : h = h₀
      · subst hh
        have hmul : ((h₀ : Multiplicative ℝ) * x) = d := by simp [h₀]
        simp [f, hmul, hdΔ]
      · simp only [Set.indicator_of_notMem (show h ∉ ({h₀} : Set intSubgroup) from hh)]
        refine Set.indicator_of_notMem (fun hmem ↦ hh ?_) _
        have hq : (((h : Multiplicative ℝ) * x : Multiplicative ℝ) : _ ⧸ intSubgroup) =
            (d : _ ⧸ intSubgroup) := by
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (h : Multiplicative ℝ)).mpr h.2,
            one_mul, hdq]
        have heq : (h : Multiplicative ℝ) * x = d :=
          bijOn_mk_unitIntervalDomain.2.1 hmem hdΔ hq
        exact Subtype.ext (by
          have := congrArg (· * x⁻¹) heq
          simpa [h₀, mul_assoc] using this)
    rw [hfun, integral_indicator_const _ (MeasurableSet.singleton h₀)]
    simp [measureReal_def]
  have hf_cont : Continuous (fun x : Multiplicative ℝ ↦
      ∫ h : intSubgroup, f ((h : Multiplicative ℝ) * x) ∂Measure.count) := by
    simp_rw [hcount_one]
    exact continuous_const
  let ν := weilQuotientMeasure isClosed_intSubgroup μG (Measure.count : Measure intSubgroup)
  have hν_haar : ν.IsHaarMeasure :=
    weilQuotientMeasure_isHaarMeasure isClosed_intSubgroup μG Measure.count
  have hν_reg : ν.Regular :=
    weilQuotientMeasure_regular isClosed_intSubgroup μG Measure.count
  have hq_one : quotientIntegral (Measure.count : Measure intSubgroup) f = fun _ ↦ (1 : ℂ) := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H x => rw [quotientIntegral_mk_comm, hcount_one]
  have hweil_eq : ∫ q, quotientIntegral (Measure.count : Measure intSubgroup) f q ∂ν = 1 :=
    (hf_int.integral_quotientIntegral_eq isClosed_intSubgroup Measure.count).trans hf_integral
  have htsum_eq : ∑' h : intSubgroup, cosetDomainIntegral μG unitIntervalDomain f h = 1 := by
    simp_rw [cosetDomainIntegral_def]
    rw [← integral_eq_tsum_cosetDomainIntegral μG hΔ1_meas bijOn_mk_unitIntervalDomain hf_int,
      hf_integral]
  have hν_univ : ν Set.univ = 1 := by
    dsimp only [ν]
    rw [weilQuotientMeasure_count_eq_map_restrict isClosed_intSubgroup μG hΔ1_meas
      bijOn_mk_unitIntervalDomain,
      Measure.map_apply QuotientGroup.continuous_mk.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, hμG_Δ1]
  have hg_inv (x : Multiplicative ℝ) (h : intSubgroup) : g (x * (h : Multiplicative ℝ)) = g x := by
    obtain ⟨n, hn⟩ := h.2
    have hadd : Multiplicative.toAdd (x * (h : Multiplicative ℝ)) =
        Multiplicative.toAdd x + (n : ℝ) := by
      have : (h : Multiplicative ℝ) = Multiplicative.ofAdd (n : ℝ) := hn.symm
      rw [this]; rfl
    simp [g, hadd, Int.fract_add_intCast]
  have hg_ne : g (Multiplicative.ofAdd 0) ≠ g (Multiplicative.ofAdd (1 / 2)) := by
    simp only [g, toAdd_ofAdd, Int.fract_zero, Complex.ofReal_zero]
    have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [hfr]
    norm_num
  have hg_Δ1_val : ∫ x in unitIntervalDomain, g x ∂μG = (1 / 2 : ℂ) := by
    have hmap := integral_map_equiv (μ := (volume : Measure ℝ)) em (unitIntervalDomain.indicator g)
    rw [← integral_indicator hΔ1_meas, show ∫ x, unitIntervalDomain.indicator g x ∂μG =
        ∫ r : ℝ, unitIntervalDomain.indicator g (em r) ∂volume from hmap]
    have heq : (fun r : ℝ ↦ unitIntervalDomain.indicator g (em r)) =
        (Set.Ico (0 : ℝ) 1).indicator (fun r : ℝ ↦ (r : ℂ)) := by
      ext r
      by_cases hr : r ∈ Set.Ico (0 : ℝ) 1
      · have hmem : em r ∈ unitIntervalDomain := ⟨r, hr, rfl⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hr]
        simp [g, em, realHomeoMul, Int.fract_eq_self.mpr hr]
      · have hnot : em r ∉ unitIntervalDomain := by
          rintro ⟨s, hs, hsr⟩
          exact hr (by have : s = r := congrArg Multiplicative.toAdd hsr; rwa [← this])
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr]
    rw [heq, integral_indicator measurableSet_Ico, integral_complex_ofReal,
      MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num
  have hg_dom_eq : ∫ x in unitIntervalDomain, g x ∂μG =
      ∫ x in shiftedIntervalDomain, g x ∂μG :=
    setIntegral_fundamentalDomain_eq μG hΔ1_meas bijOn_mk_unitIntervalDomain
      hΔ2_meas bijOn_mk_shiftedIntervalDomain hg_inv
  have hhat_q (ψ : PontryaginDual (Multiplicative ℝ ⧸ intSubgroup)) :
      l1FourierTransform ν (quotientIntegral (Measure.count : Measure intSubgroup) f) ψ =
        ({(1 : PontryaginDual (Multiplicative ℝ ⧸ intSubgroup))} : Set _).indicator
          (fun _ ↦ (1 : ℂ)) ψ := by
    by_cases hψ : ψ = 1
    · subst hψ
      rw [Set.indicator_of_mem (mem_singleton 1), l1FourierTransform_def, hq_one]
      simp [integral_const, measureReal_def, hν_univ]
    · rw [Set.indicator_of_notMem (show ψ ∉ ({1} : Set _) from hψ)]
      have hex : ∃ q₀ : Multiplicative ℝ ⧸ intSubgroup, ψ q₀ ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hψ (PontryaginDual.ext hall)
      obtain ⟨q₀, hq₀⟩ := hex
      have hshift : l1FourierTransform ν
          (quotientIntegral (Measure.count : Measure intSubgroup) f) ψ =
          star (ψ q₀ : ℂ) * l1FourierTransform ν
            (quotientIntegral (Measure.count : Measure intSubgroup) f) ψ := by
        rw [l1FourierTransform_def, hq_one]
        conv_lhs =>
          rw [← integral_mul_left_eq_self (fun q ↦ (1 : ℂ) * star (ψ q : ℂ)) q₀ (μ := ν)]
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        simp only [one_mul, _root_.map_mul, Circle.coe_mul, star_mul']
      have hne : (1 : ℂ) - star (ψ q₀ : ℂ) ≠ 0 := by
        intro hz
        have heq1 : star (ψ q₀ : ℂ) = 1 := (sub_eq_zero.mp hz).symm
        have heq2 : (ψ q₀ : ℂ) = 1 := by simpa using congrArg star heq1
        exact hq₀ (Subtype.ext heq2)
      have hmul0 : ((1 : ℂ) - star (ψ q₀ : ℂ)) *
          l1FourierTransform ν
            (quotientIntegral (Measure.count : Measure intSubgroup) f) ψ = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hhat_q_int : Integrable
      (l1FourierTransform ν (quotientIntegral (Measure.count : Measure intSubgroup) f))
      (quotientPlancherelMeasure isClosed_intSubgroup μG Measure.count) := by
    rw [funext hhat_q]
    exact (integrableOn_const
      (isCompact_singleton
        (x := (1 : PontryaginDual (Multiplicative ℝ ⧸ intSubgroup)))).measure_lt_top.ne
      ).integrable_indicator (MeasurableSet.singleton 1)
  have hf_hat_int : Integrable
      (fun χ : dualAnnihilator intSubgroup ↦ l1FourierTransform μG f χ.1)
      (annihilatorPlancherelMeasure isClosed_intSubgroup μG Measure.count) :=
    (integrable_l1FourierTransform_quotientIntegral_iff isClosed_intSubgroup μG
      Measure.count hf_int).mp hhat_q_int
  have hpsf : ∀ x : Multiplicative ℝ,
      ∫ h : intSubgroup, f ((h : Multiplicative ℝ)⁻¹ * x) ∂Measure.count =
        ∫ χ : dualAnnihilator intSubgroup,
          l1FourierTransform μG f χ.1 * (χ.1 x : ℂ)
            ∂(annihilatorPlancherelMeasure isClosed_intSubgroup μG Measure.count) :=
    poissonSummation_of_continuous isClosed_intSubgroup μG Measure.count hf_int hf_hat_int hf_cont
  have hμHperp_one :
      annihilatorPlancherelMeasure isClosed_intSubgroup μG Measure.count {1} = 1 := by
    have h1 := poissonSummation_one_of_continuous isClosed_intSubgroup μG Measure.count
      hf_int hf_hat_int hf_cont
    have hlhs : ∫ h : intSubgroup, f (h : Multiplicative ℝ) ∂Measure.count = 1 := by
      simpa using hcount_one 1
    have hfun : (fun χ : dualAnnihilator intSubgroup ↦ l1FourierTransform μG f χ.1) =
        ({(1 : dualAnnihilator intSubgroup)} : Set _).indicator (fun _ ↦ (1 : ℂ)) := by
      ext χ
      rw [← l1FourierTransform_quotientIntegral_dualAnnihilatorEquiv isClosed_intSubgroup μG
        Measure.count hf_int χ, hhat_q]
      by_cases hχ : χ = 1
      · subst hχ
        simp [_root_.map_one]
      · have hne : dualAnnihilatorEquivQuotientDual isClosed_intSubgroup χ ≠ 1 := fun h1' ↦
          hχ ((dualAnnihilatorEquivQuotientDual isClosed_intSubgroup).injective
            (h1'.trans (_root_.map_one _).symm))
        simp [hχ, hne]
    rw [hlhs, hfun, integral_indicator_const _ (MeasurableSet.singleton 1),
      Complex.real_smul, mul_one] at h1
    have hreal :
        (annihilatorPlancherelMeasure isClosed_intSubgroup μG Measure.count).real {1} = 1 :=
      Complex.ofReal_injective (by simpa using h1.symm)
    have hne_top :
        annihilatorPlancherelMeasure isClosed_intSubgroup μG Measure.count {1} ≠ ∞ :=
      (isCompact_singleton (x := (1 : dualAnnihilator intSubgroup))).measure_lt_top.ne
    rw [measureReal_def] at hreal
    rw [← ENNReal.ofReal_toReal hne_top, hreal, ENNReal.ofReal_one]
  exact ⟨μG, hμG_haar, hμG_reg, hμG_sf, f, g, hf_int, hf_integral, hcount_one, hweil_eq,
    htsum_eq, hν_univ, hg_inv, hg_ne, hg_dom_eq, hg_Δ1_val, hf_hat_int, hpsf, hμHperp_one⟩

end PontryaginDual

end
