/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Group.RuzsaDistance.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# General Multiplicative Ruzsa Inequality and Zero-Distance Subgroup Rigidity

This module extends `PaperLib.MeasureTheory.Group.RuzsaDistance.Basic` in three directions, with all
results proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **General (non-unimodular) multiplicative Ruzsa inequality**: on any locally compact topological
   group `G` equipped with a regular left Haar measure `μ` (without assuming `IsUnimodularGroup G`),
   any three compact or $\sigma$-compact subsets `A, B, C ⊆ G` satisfy
   `μ B⁻¹ * μ (A * C⁻¹) ≤ μ (A * B⁻¹) * μ (B * C⁻¹)`.
2. **Zero self-distance rigidity for compact sets**: on a unimodular locally compact Hausdorff
   group `G` equipped with a regular left Haar measure `μ`, a compact subset `A ⊆ G` with
   `0 < μ A` satisfies `haarRuzsaDist μ A A = 0` if and only if `A = (U : Set G) * {g}` for a
   compact open subgroup `U : OpenSubgroup G` and an element `g : G`.
3. **Concrete positive and negative examples**: on `Multiplicative UnitAddCircle` with Haar
   probability measure `volume`, `Set.univ` is a compact open subgroup with
   `haarRuzsaDist volume Set.univ Set.univ = 0`, whereas on `Multiplicative ℝ` with Lebesgue
   measure, the compact interval `[0, 1]` has nonzero self-distance and is not a translate of a
   compact open subgroup.

## Main results

- `MeasureTheory.measure_inv_mul_measure_mul_inv_le_of_isCompact`,
  `MeasureTheory.measure_inv_mul_measure_mul_inv_le_of_isSigmaCompact`,
  `MeasureTheory.measure_inv_le_measure_mul_inv_of_isSigmaCompact`: general (non-unimodular)
  multiplicative Ruzsa inequality for compact and $\sigma$-compact sets and its self-product
  measure lower bound.
- `MeasureTheory.haarRuzsaDist_eq_zero_of_eq_openSubgroup_mul_singleton`,
  `MeasureTheory.exists_openSubgroup_mul_singleton_of_haarRuzsaDist_self_eq_zero`,
  `MeasureTheory.haarRuzsaDist_self_eq_zero_iff_of_isCompact`,
  `MeasureTheory.haarRuzsaDist_smul_openSubgroup_eq_zero`: characterization of compact sets of
  positive Haar measure having zero Haar–Ruzsa self-distance as cosets of compact open subgroups.
- `MeasureTheory.haarRuzsaDist_univ_unitAddCircle`,
  `MeasureTheory.exists_openSubgroup_mul_singleton_univ_unitAddCircle`,
  `MeasureTheory.haarRuzsaDist_Icc_real_ne_zero`,
  `MeasureTheory.not_exists_openSubgroup_mul_singleton_Icc_real`: concrete positive and negative
  examples on `Multiplicative UnitAddCircle` and `Multiplicative ℝ`.

## References

- T. Tao, *Product set estimates for non-commutative groups*, Combinatorica **28** (2008),
  547–594, `doi:10.1007/s00493-008-2271-7`.
- J. H. B. Kemperman, *On products of sets in a locally compact group*, Fund. Math. **56** (1964),
  51–68, `doi:10.4064/fm-56-1-51-68`.
- M. Kneser, *Summenmengen in lokalkompakten abelschen Gruppen*, Math. Z. **66** (1956), 88–110,
  `doi:10.1007/bf01186598`.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics,
  vol. 105, Cambridge University Press, 2006, `doi:10.1017/cbo9780511755149`, ISBN `0-521-85386-9`.
- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Vol. I, 2nd ed., Grundlehren der
  mathematischen Wissenschaften, vol. 115, Springer-Verlag, 1979,
  `doi:10.1007/978-1-4419-8638-2`.

## Tags

Ruzsa inequality, Haar measure, Haar–Ruzsa distance, open subgroup, rigidity, locally compact group
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory

/-! ### 1. General (Non-Unimodular) Multiplicative Ruzsa Inequality -/

section NonUnimodular

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
private lemma real_mul_measure_le_integral {f : G → ℝ} {s : Set G} {c : ℝ}
    (hf_int : Integrable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hc : 0 ≤ c) (hs : ∀ x ∈ s, c ≤ f x) :
    c * (μ s).toReal ≤ ∫ x, f x ∂μ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using integral_nonneg_of_ae hf_nn
  · have hdiv_int : Integrable (fun x ↦ c⁻¹ * f x) μ := hf_int.const_mul _
    have hdiv_nn : 0 ≤ᵐ[μ] (fun x ↦ c⁻¹ * f x) :=
      hf_nn.mono fun x hx ↦ mul_nonneg (inv_nonneg.mpr hc) hx
    have hdiv_one : ∀ x ∈ s, 1 ≤ c⁻¹ * f x := fun x hx ↦ by
      rw [← div_eq_inv_mul, one_le_div hc_pos]
      exact hs x hx
    have hmeas := hdiv_int.measure_le_integral hdiv_nn hdiv_one
    rw [integral_const_mul] at hmeas
    have htoReal : (μ s).toReal ≤ c⁻¹ * ∫ x, f x ∂μ :=
      ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (inv_nonneg.mpr hc) (integral_nonneg_of_ae hf_nn)) hmeas
    exact (le_inv_mul_iff₀ hc_pos).mp htoReal

omit [μ.Regular] in
private lemma measure_inv_mul_measure_mul_inv_le_open_of_isCompact {A B C U V : Set G}
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hAU : A * B⁻¹ ⊆ U) (hU : IsOpen U) (hU_lt : μ U < ⊤)
    (hBV : B * C⁻¹ ⊆ V) (hV : IsOpen V) (hV_lt : μ V < ⊤) :
    μ B⁻¹ * μ (A * C⁻¹) ≤ μ U * μ V := by
  by_cases hB0 : μ B⁻¹ = 0
  · rw [hB0, zero_mul]
    exact zero_le
  have hB_lt : μ B⁻¹ < ⊤ := hB.inv.measure_lt_top
  have hAC_lt : μ (A * C⁻¹) < ⊤ := (hA.mul hC.inv).measure_lt_top
  -- Step 1: Build Urysohn bump functions supported in `U` and `V` dominating `1_{A*B⁻¹}` and
  -- `1_{B*C⁻¹}`.
  obtain ⟨f, hf_one, hf_zero, hf_supp, hf_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact (hA.mul hB.inv) hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hAU)
  obtain ⟨g, hg_one, hg_zero, hg_supp, hg_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact (hB.mul hC.inv) hV.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hBV)
  have hf_int_le : ∫ y, f y ∂μ ≤ (μ U).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hU_lt.ne).mp
      (integral_le_measure (fun y _ ↦ (hf_Icc y).2) (fun y hy ↦ (hf_zero hy).le))
  have hg_int_le : ∫ z, g z ∂μ ≤ (μ V).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hV_lt.ne).mp
      (integral_le_measure (fun z _ ↦ (hg_Icc z).2) (fun z hz ↦ (hg_zero hz).le))
  have hg_int_nn : 0 ≤ ∫ z, g z ∂μ := integral_nonneg fun z ↦ (hg_Icc z).1
  -- Step 2: Define the convolution `h x = ∫ y, f y * g (y⁻¹ * x) ∂μ` and lower-bound it on
  -- `A * C⁻¹` by `(μ B⁻¹).toReal`.
  let F : G → G → ℝ := fun x y ↦ f y * g (y⁻¹ * x)
  have hF_cont : Continuous F.uncurry := by
    rw [Function.uncurry_def]
    exact (f.continuous.comp continuous_snd).mul
      (g.continuous.comp (continuous_snd.inv.mul continuous_fst))
  have hF_mem : ∀ x y, F x y ≠ 0 → y ∈ tsupport f ∧ y⁻¹ * x ∈ tsupport g := fun x y hxy ↦
    ⟨subset_tsupport _ (left_ne_zero_of_mul hxy),
      subset_tsupport _ (right_ne_zero_of_mul hxy)⟩
  let h : G → ℝ := fun x ↦ ∫ y, F x y ∂μ
  have hh_cont : Continuous h :=
    TauCeti.continuous_integral_of_compact_support μ hf_supp hF_cont
      fun x y hxy ↦ (hF_mem x y hxy).1
  have hh_supp : HasCompactSupport h :=
    TauCeti.hasCompactSupport_integral_of_inv_mul_mem μ hf_supp hg_supp hF_mem
  have hh_int : Integrable h μ := hh_cont.integrable_of_hasCompactSupport hh_supp
  have hh_nn : 0 ≤ᵐ[μ] h := ae_of_all μ fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (hf_Icc y).1 (hg_Icc _).1
  have hh_lower : ∀ x ∈ A * C⁻¹, (μ B⁻¹).toReal ≤ h x := by
    rintro x ⟨a, ha, c, hc, rfl⟩
    have hslice_cont : Continuous (fun y ↦ F (a * c) y) :=
      hF_cont.comp (Continuous.prodMk continuous_const continuous_id)
    have hslice_supp : HasCompactSupport (fun y ↦ F (a * c) y) :=
      hf_supp.mono' fun y hy ↦ (hF_mem (a * c) y hy).1
    have hslice_int : Integrable (fun y ↦ F (a * c) y) μ :=
      hslice_cont.integrable_of_hasCompactSupport hslice_supp
    have hslice_nn : 0 ≤ᵐ[μ] (fun y ↦ F (a * c) y) :=
      ae_of_all μ fun y ↦ mul_nonneg (hf_Icc y).1 (hg_Icc _).1
    have hslice_one : ∀ y ∈ a • B⁻¹, 1 ≤ F (a * c) y := by
      rintro y ⟨b', hb', rfl⟩
      have hb : b'⁻¹ ∈ B := Set.mem_inv.mp hb'
      have hyAB : a * b' ∈ A * B⁻¹ := Set.mul_mem_mul ha hb'
      have hyxBC : (a * b')⁻¹ * (a * c) ∈ B * C⁻¹ := by
        have hid : (a * b')⁻¹ * (a * c) = b'⁻¹ * c := by group
        rw [hid]
        exact Set.mul_mem_mul hb hc
      dsimp only [F, smul_eq_mul]
      rw [hf_one hyAB, hg_one hyxBC]
      simp
    have hmeas_le := hslice_int.measure_le_integral hslice_nn hslice_one
    rw [measure_smul] at hmeas_le
    exact ENNReal.toReal_le_of_le_ofReal
      (integral_nonneg fun y ↦ mul_nonneg (hf_Icc y).1 (hg_Icc _).1) hmeas_le
  -- Step 3: Integrate the lower bound over `A * C⁻¹` and swap integrals via Fubini + left Haar
  -- invariance.
  have hAC_real_le : (μ B⁻¹).toReal * (μ (A * C⁻¹)).toReal ≤ ∫ x, h x ∂μ :=
    real_mul_measure_le_integral μ hh_int hh_nn ENNReal.toReal_nonneg hh_lower
  have hh_eval : ∫ x, h x ∂μ = (∫ y, f y ∂μ) * ∫ z, g z ∂μ := by
    have hF_supp : HasCompactSupport F.uncurry :=
      TauCeti.hasCompactSupport_uncurry_of_inv_mul_mem hf_supp hg_supp hF_mem
    rw [integral_integral_swap_of_hasCompactSupport hF_cont hF_supp]
    have hinner : ∀ y : G, ∫ x, F x y ∂μ = f y * ∫ z, g z ∂μ := fun y ↦ by
      dsimp only [F]
      rw [integral_const_mul, integral_mul_left_eq_self g y⁻¹]
    simp_rw [hinner, integral_mul_const]
  have hreal_bound : (μ B⁻¹).toReal * (μ (A * C⁻¹)).toReal ≤ (μ U).toReal * (μ V).toReal :=
    hAC_real_le.trans (hh_eval ▸ mul_le_mul hf_int_le hg_int_le hg_int_nn ENNReal.toReal_nonneg)
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hB_lt.ne hAC_lt.ne)
    (ENNReal.mul_ne_top hU_lt.ne hV_lt.ne), ENNReal.toReal_mul, ENNReal.toReal_mul]
  exact hreal_bound

/-- **General multiplicative Ruzsa inequality for compact sets**: on any locally compact
topological group `G` equipped with a regular left Haar measure `μ` (without assuming
unimodularity), any three compact subsets `A, B, C ⊆ G` satisfy
`μ B⁻¹ * μ (A * C⁻¹) ≤ μ (A * B⁻¹) * μ (B * C⁻¹)`. -/
theorem measure_inv_mul_measure_mul_inv_le_of_isCompact {A B C : Set G}
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C) :
    μ B⁻¹ * μ (A * C⁻¹) ≤ μ (A * B⁻¹) * μ (B * C⁻¹) := by
  have hAB_lt : μ (A * B⁻¹) < ⊤ := (hA.mul hB.inv).measure_lt_top
  have hBC_lt : μ (B * C⁻¹) < ⊤ := (hB.mul hC.inv).measure_lt_top
  have hbound : ∀ ε : ℝ≥0, 0 < ε →
      μ B⁻¹ * μ (A * C⁻¹) ≤ (μ (A * B⁻¹) + (ε : ℝ≥0∞)) * (μ (B * C⁻¹) + (ε : ℝ≥0∞)) := by
    intro ε hε
    obtain ⟨U, hAU, hUo, hU_lt⟩ := (A * B⁻¹).exists_isOpen_lt_add hAB_lt.ne
      (ENNReal.coe_ne_zero.mpr hε.ne')
    obtain ⟨V, hBV, hVo, hV_lt⟩ := (B * C⁻¹).exists_isOpen_lt_add hBC_lt.ne
      (ENNReal.coe_ne_zero.mpr hε.ne')
    have hUV : μ B⁻¹ * μ (A * C⁻¹) ≤ μ U * μ V :=
      measure_inv_mul_measure_mul_inv_le_open_of_isCompact μ hA hB hC hAU hUo
        (hU_lt.trans (ENNReal.add_lt_top.mpr ⟨hAB_lt, ENNReal.coe_lt_top⟩)) hBV hVo
        (hV_lt.trans (ENNReal.add_lt_top.mpr ⟨hBC_lt, ENNReal.coe_lt_top⟩))
    exact hUV.trans (mul_le_mul' hU_lt.le hV_lt.le)
  have htend : Tendsto
      (fun n : ℕ ↦ (μ (A * B⁻¹) + ((1 : ℝ≥0) / (n + 1) : ℝ≥0)) *
        (μ (B * C⁻¹) + ((1 : ℝ≥0) / (n + 1) : ℝ≥0)))
      atTop (𝓝 (μ (A * B⁻¹) * μ (B * C⁻¹))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (((1 : ℝ≥0) / (n + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      have hnn : Tendsto (fun n : ℕ ↦ ((1 : ℝ≥0) / ((n : ℝ≥0) + 1))) atTop (𝓝 0) := by
        rw [← NNReal.tendsto_coe]
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
      simpa only [Function.comp_def, ENNReal.coe_zero] using
        (ENNReal.continuous_coe.tendsto 0).comp hnn
    have h1 : Tendsto (fun n : ℕ ↦ μ (A * B⁻¹) + ((1 : ℝ≥0) / (n + 1) : ℝ≥0))
        atTop (𝓝 (μ (A * B⁻¹))) := by
      simpa using tendsto_const_nhds.add h0
    have h2 : Tendsto (fun n : ℕ ↦ μ (B * C⁻¹) + ((1 : ℝ≥0) / (n + 1) : ℝ≥0))
        atTop (𝓝 (μ (B * C⁻¹))) := by
      simpa using tendsto_const_nhds.add h0
    exact ENNReal.Tendsto.mul h1 (Or.inr hBC_lt.ne) h2 (Or.inr hAB_lt.ne)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall fun n ↦ hbound ((1 : ℝ≥0) / (n + 1)) (by positivity))

/-- **General multiplicative Ruzsa inequality for $\sigma$-compact sets**: on any locally compact
topological group `G` equipped with a regular left Haar measure `μ` (without assuming
unimodularity), any three $\sigma$-compact subsets `A, B, C ⊆ G` satisfy
`μ B⁻¹ * μ (A * C⁻¹) ≤ μ (A * B⁻¹) * μ (B * C⁻¹)`. -/
theorem measure_inv_mul_measure_mul_inv_le_of_isSigmaCompact {A B C : Set G}
    (hA : IsSigmaCompact A) (hB : IsSigmaCompact B) (hC : IsSigmaCompact C) :
    μ B⁻¹ * μ (A * C⁻¹) ≤ μ (A * B⁻¹) * μ (B * C⁻¹) := by
  by_cases hB0 : μ B⁻¹ = 0
  · rw [hB0, zero_mul]
    exact zero_le
  by_cases hAC0 : μ (A * C⁻¹) = 0
  · rw [hAC0, mul_zero]
    exact zero_le
  obtain ⟨K₀, hK₀, hKA⟩ := hA
  obtain ⟨L₀, hL₀, hLB⟩ := hB
  obtain ⟨M₀, hM₀, hMC⟩ := hC
  let K : ℕ → Set G := accumulate K₀
  let L : ℕ → Set G := accumulate L₀
  let M : ℕ → Set G := accumulate M₀
  have hKc : ∀ n, IsCompact (K n) := fun n ↦ isCompact_accumulate hK₀ n
  have hLc : ∀ n, IsCompact (L n) := fun n ↦ isCompact_accumulate hL₀ n
  have hMc : ∀ n, IsCompact (M n) := fun n ↦ isCompact_accumulate hM₀ n
  have hKm : Monotone K := monotone_accumulate
  have hLm : Monotone L := monotone_accumulate
  have hMm : Monotone M := monotone_accumulate
  have hKu : ⋃ n, K n = A := (iUnion_accumulate).trans hKA
  have hLu : ⋃ n, L n = B := (iUnion_accumulate).trans hLB
  have hMu : ⋃ n, M n = C := (iUnion_accumulate).trans hMC
  have hLinv_mono : Monotone (fun n ↦ (L n)⁻¹) := fun _ _ hmn ↦
    Set.inv_subset_inv.mpr (hLm hmn)
  have hLinv_union : ⋃ n, (L n)⁻¹ = B⁻¹ := by
    rw [← Set.iUnion_inv, hLu]
  have hKM_mono : Monotone (fun n ↦ K n * (M n)⁻¹) := fun _ _ hmn ↦
    Set.mul_subset_mul (hKm hmn) (Set.inv_subset_inv.mpr (hMm hmn))
  have hKM_union : ⋃ n, K n * (M n)⁻¹ = A * C⁻¹ := by
    refine Subset.antisymm ?_ ?_
    · refine iUnion_subset fun n ↦ Set.mul_subset_mul ?_ (Set.inv_subset_inv.mpr ?_)
      · exact hKu ▸ subset_iUnion K n
      · exact hMu ▸ subset_iUnion M n
    · rintro x ⟨a, ha, c, hc, rfl⟩
      rw [← hKu, mem_iUnion] at ha
      rw [Set.mem_inv, ← hMu, mem_iUnion] at hc
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hc
      exact mem_iUnion.mpr ⟨max m n, Set.mul_mem_mul (hKm (le_max_left m n) hm)
        (hMm (le_max_right m n) hn)⟩
  have hLinv_tend : Tendsto (fun n ↦ μ (L n)⁻¹) atTop (𝓝 (μ B⁻¹)) := by
    simpa only [Function.comp_def, hLinv_union] using
      tendsto_measure_iUnion_atTop (μ := μ) hLinv_mono
  have hKM_tend : Tendsto (fun n ↦ μ (K n * (M n)⁻¹)) atTop (𝓝 (μ (A * C⁻¹))) := by
    simpa only [Function.comp_def, hKM_union] using tendsto_measure_iUnion_atTop (μ := μ) hKM_mono
  have hprod_tend : Tendsto (fun n ↦ μ (L n)⁻¹ * μ (K n * (M n)⁻¹)) atTop
      (𝓝 (μ B⁻¹ * μ (A * C⁻¹))) :=
    ENNReal.Tendsto.mul hLinv_tend (Or.inl hB0) hKM_tend (Or.inl hAC0)
  refine le_of_tendsto hprod_tend (Eventually.of_forall fun n ↦ ?_)
  refine (measure_inv_mul_measure_mul_inv_le_of_isCompact μ (hKc n) (hLc n) (hMc n)).trans ?_
  have hKL_sub : K n * (L n)⁻¹ ⊆ A * B⁻¹ :=
    Set.mul_subset_mul (hKu ▸ subset_iUnion K n) (Set.inv_subset_inv.mpr (hLu ▸ subset_iUnion L n))
  have hLM_sub : L n * (M n)⁻¹ ⊆ B * C⁻¹ :=
    Set.mul_subset_mul (hLu ▸ subset_iUnion L n) (Set.inv_subset_inv.mpr (hMu ▸ subset_iUnion M n))
  exact mul_le_mul' (measure_mono hKL_sub) (measure_mono hLM_sub)

/-- On any locally compact topological group equipped with a regular left Haar measure `μ`, any
$\sigma$-compact subset `A` with `0 < μ (A * A⁻¹) < ⊤` satisfies `μ A⁻¹ ≤ μ (A * A⁻¹)`. -/
theorem measure_inv_le_measure_mul_inv_of_isSigmaCompact {A : Set G}
    (hA : IsSigmaCompact A) (hAA0 : 0 < μ (A * A⁻¹)) (hAA : μ (A * A⁻¹) ≠ ⊤) :
    μ A⁻¹ ≤ μ (A * A⁻¹) := by
  have hineq := measure_inv_mul_measure_mul_inv_le_of_isSigmaCompact μ hA hA hA
  exact (ENNReal.mul_le_mul_iff_left hAA0.ne' hAA).mp hineq

end NonUnimodular

/-! ### 2. Zero Self-Distance Rigidity for Compact Sets -/

section Rigidity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

private lemma measure_inv_eq_self_of_unimodular (huni : IsUnimodularGroup G) (s : Set G) :
    μ s⁻¹ = μ s := by
  have hc : (fun x : G ↦ (Measure.modularCharacter x : ℝ≥0∞)) = 1 := by
    ext x
    simp [(isUnimodularGroup_iff G).mp huni x]
  rw [← Measure.inv_apply, Measure.inv_eq_withDensity_modularCharacter_of_regular, hc,
    withDensity_one]

private lemma measure_mul_singleton_eq_self_of_unimodular (huni : IsUnimodularGroup G)
    (s : Set G) (g : G) : μ (s * {g}) = μ s := by
  have hpre : s * {g} = (· * g⁻¹) ⁻¹' s := by
    ext x
    simp only [Set.mem_mul, Set.mem_singleton_iff, exists_eq_left, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ by simpa using ha,
      fun hx ↦ ⟨x * g⁻¹, hx, by simp⟩⟩
  rw [hpre, Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular,
    (isUnimodularGroup_iff G).mp huni g⁻¹, ENNReal.coe_one, one_mul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma openSubgroup_mul_singleton_mul_inv (U : OpenSubgroup G) (g : G) :
    ((U : Set G) * {g}) * ((U : Set G) * {g})⁻¹ = (U : Set G) := by
  ext x
  simp only [Set.mem_mul, Set.mem_inv, Set.mem_singleton_iff, exists_eq_left, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, z, ⟨v, hv, hzv⟩, rfl⟩
    have hz : z = g⁻¹ * v⁻¹ := by
      simpa [mul_inv_rev] using congrArg Inv.inv hzv.symm
    have hprod : u * g * z = u * v⁻¹ := by
      rw [hz]
      group
    rw [hprod]
    exact U.mul_mem hu (U.inv_mem hv)
  · intro hx
    refine ⟨x * g, ⟨x, hx, rfl⟩, g⁻¹, ⟨1, U.one_mem, by simp⟩, by group⟩

/-- Any right coset `(U : Set G) * {g}` of a compact open subgroup `U : OpenSubgroup G` in a
unimodular locally compact topological group has zero Haar–Ruzsa self-distance. -/
theorem haarRuzsaDist_eq_zero_of_eq_openSubgroup_mul_singleton (huni : IsUnimodularGroup G)
    {U : OpenSubgroup G} (hU : IsCompact (U : Set G)) (g : G) :
    haarRuzsaDist μ ((U : Set G) * {g}) ((U : Set G) * {g}) = 0 := by
  have hU0 : 0 < μ (U : Set G) := U.isOpen.measure_pos μ ⟨1, U.one_mem⟩
  have hU_lt : μ (U : Set G) < ⊤ := hU.measure_lt_top
  have hU_pos : 0 < (μ (U : Set G)).toReal := ENNReal.toReal_pos hU0.ne' hU_lt.ne
  rw [haarRuzsaDist_def, openSubgroup_mul_singleton_mul_inv,
    measure_mul_singleton_eq_self_of_unimodular μ huni, Real.sqrt_mul_self ENNReal.toReal_nonneg,
    div_self hU_pos.ne', Real.log_one]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
private lemma ae_eq_of_subset_of_measure_eq {s t : Set G} (hst : s ⊆ t)
    (hs : NullMeasurableSet s μ) (ht : μ t ≠ ⊤) (heq : μ s = μ t) :
    s =ᵐ[μ] t := by
  have hdiff : μ (t \ s) = 0 := by
    rw [measure_sdiff hst hs (heq ▸ ht), heq, tsub_self]
  change ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ t
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hdiff
  simp only [Set.mem_ofPred_eq, not_iff] at hx
  by_cases hxs : x ∈ s
  · exact False.elim ((hx.mpr (hst hxs)) hxs)
  · exact ⟨hx.mp hxs, hxs⟩

omit [LocallyCompactSpace G] [μ.Regular] in
private lemma ae_eq_smul_of_ae_eq {s t : Set G} (g : G) (h : s =ᵐ[μ] t) :
    (g • s) =ᵐ[μ] (g • t) := by
  change ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ t at h
  change ∀ᵐ x ∂μ, x ∈ g • s ↔ x ∈ g • t
  rw [ae_iff] at h ⊢
  have heq : {x : G | ¬(x ∈ g • s ↔ x ∈ g • t)} = g • {x : G | ¬(x ∈ s ↔ x ∈ t)} := by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [heq, measure_smul]
  exact h

private lemma measure_mul_inv_eq_self_of_haarRuzsaDist_self_eq_zero {A : Set G}
    (hA : IsCompact A) (hA0 : 0 < μ A) (hd : haarRuzsaDist μ A A = 0) :
    μ (A * A⁻¹) = μ A := by
  have hA_lt : μ A < ⊤ := hA.measure_lt_top
  have hAA_lt : μ (A * A⁻¹) < ⊤ := (hA.mul hA.inv).measure_lt_top
  have hexp := exp_haarRuzsaDist μ hA0 hA_lt.ne hA0 hA_lt.ne hAA_lt.ne
  rw [hd, Real.exp_zero, Real.sqrt_mul_self ENNReal.toReal_nonneg] at hexp
  have hA_pos : 0 < (μ A).toReal := ENNReal.toReal_pos hA0.ne' hA_lt.ne
  have hAA_toReal : (μ (A * A⁻¹)).toReal = (μ A).toReal := by
    have h1 := congrArg (· * (μ A).toReal) hexp
    simpa [div_mul_cancel₀ _ hA_pos.ne'] using h1.symm
  rw [← ENNReal.ofReal_toReal hAA_lt.ne, ← ENNReal.ofReal_toReal hA_lt.ne, hAA_toReal]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
private noncomputable def aeLeftStabilizer (B : Set G) : Subgroup G where
  carrier := {u : G | u • B =ᵐ[μ] B}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    change (u * v) • B =ᵐ[μ] B
    rw [mul_smul]
    exact (ae_eq_smul_of_ae_eq μ u hv).trans hu
  inv_mem' {u} hu := by
    change u⁻¹ • B =ᵐ[μ] B
    have h := ae_eq_smul_of_ae_eq μ u⁻¹ hu
    rw [inv_smul_smul] at h
    exact h.symm

private lemma aeLeftStabilizer_carrier_eq_mul_inv [T2Space G] (huni : IsUnimodularGroup G)
    {B : Set G} (hB_compact : IsCompact B) (hB0 : 0 < μ B) (h1B : (1 : G) ∈ B)
    (hBB_meas : μ (B * B⁻¹) = μ B) :
    ((aeLeftStabilizer μ B : Subgroup G) : Set G) = B * B⁻¹ ∧
      B ⊆ (aeLeftStabilizer μ B : Set G) := by
  have hB_mset : MeasurableSet B := hB_compact.measurableSet
  have hBB_lt : μ (B * B⁻¹) < ⊤ := (hB_compact.mul hB_compact.inv).measure_lt_top
  have hB_ae_BB : B =ᵐ[μ] B * B⁻¹ := by
    refine ae_eq_of_subset_of_measure_eq μ ?_ hB_mset.nullMeasurableSet hBB_lt.ne hBB_meas.symm
    intro b hb
    exact ⟨b, hb, 1, by simpa using h1B, by group⟩
  have hslice : ∀ b ∈ B, b • B⁻¹ =ᵐ[μ] B * B⁻¹ := by
    intro b hb
    refine ae_eq_of_subset_of_measure_eq μ ?_ (hB_compact.inv.smul b).nullMeasurableSet
      hBB_lt.ne ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact Set.mul_mem_mul hb hy
    · rw [measure_smul, measure_inv_eq_self_of_unimodular μ huni, hBB_meas]
  have hBinv_ae_B : B⁻¹ =ᵐ[μ] B := by
    have h1 := hslice 1 h1B
    rw [one_smul] at h1
    exact h1.trans hB_ae_BB.symm
  have hBU_sub : B ⊆ (aeLeftStabilizer μ B : Set G) := by
    intro b hb
    change b • B =ᵐ[μ] B
    exact (ae_eq_smul_of_ae_eq μ b hBinv_ae_B.symm).trans
      ((hslice b hb).trans hB_ae_BB.symm)
  have hU_carrier : ((aeLeftStabilizer μ B : Subgroup G) : Set G) = B * B⁻¹ := by
    ext u
    simp only [SetLike.mem_coe, aeLeftStabilizer]
    change u • B =ᵐ[μ] B ↔ u ∈ B * B⁻¹
    constructor
    · intro hu
      have hae : (B ∩ u • B : Set G) =ᵐ[μ] B :=
        hu.mono fun x hx ↦ by simp only [Set.mem_inter_iff, hx, and_self]
      have hinter_pos : 0 < μ (B ∩ u • B) := (measure_congr hae).symm ▸ hB0
      obtain ⟨y, hyB, hyuB⟩ := nonempty_of_measure_ne_zero hinter_pos.ne'
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hyuB
      exact ⟨y, hyB, (u⁻¹ * y)⁻¹, Set.inv_mem_inv.mpr hyuB, by group⟩
    · rintro ⟨b₁, hb₁, y, hy, rfl⟩
      have hb₂ : y⁻¹ ∈ B := Set.mem_inv.mp hy
      have hy_mem : y ∈ (aeLeftStabilizer μ B : Set G) := by
        have h := (aeLeftStabilizer μ B).inv_mem (hBU_sub hb₂)
        simpa using h
      exact (aeLeftStabilizer μ B).mul_mem (hBU_sub hb₁) hy_mem
  exact ⟨hU_carrier, hBU_sub⟩

omit [LocallyCompactSpace G] in
private lemma isOpen_aeLeftStabilizer_of_isCompact [T2Space G] {B : Set G}
    (hB_compact : IsCompact B) (hB0 : 0 < μ B)
    (hU_carrier : ((aeLeftStabilizer μ B : Subgroup G) : Set G) = B * B⁻¹) :
    IsOpen ((aeLeftStabilizer μ B : Subgroup G) : Set G) := by
  have hB_lt : μ B < ⊤ := hB_compact.measure_lt_top
  obtain ⟨W, hBW, hWo, hW_lt⟩ := B.exists_isOpen_lt_add hB_lt.ne hB0.ne'
  have htube : ({1} : Set G) ×ˢ B ⊆ (fun p : G × G ↦ p.1 * p.2) ⁻¹' W := by
    rintro ⟨v, b⟩ ⟨hv, hb⟩
    rw [Set.mem_singleton_iff] at hv
    dsimp only at hv hb
    change v * b ∈ W
    rw [hv, one_mul]
    exact hBW hb
  obtain ⟨V, _, hVo, _, h1V, hBW', hVW'⟩ :=
    generalized_tube_lemma isCompact_singleton hB_compact (hWo.preimage continuous_mul) htube
  have hVU : V ⊆ (aeLeftStabilizer μ B : Set G) := by
    intro v hv
    have hvW : v • B ⊆ W := by
      rintro _ ⟨b, hb, rfl⟩
      exact hVW' (Set.mk_mem_prod hv (hBW' hb))
    have hunion_le : μ (B ∪ v • B) ≤ μ W := measure_mono (union_subset hBW hvW)
    have hadd := measure_union_add_inter (μ := μ) B (hB_compact.smul v).measurableSet
    rw [measure_smul] at hadd
    have hinter_pos : 0 < μ (B ∩ v • B) := by
      by_contra h0
      have hzero : μ (B ∩ v • B) = 0 := (not_lt.mp h0).antisymm zero_le
      rw [hzero, add_zero] at hadd
      have hge : μ B + μ B ≤ μ W := calc
        μ B + μ B = μ (B ∪ v • B) := hadd.symm
        _ ≤ μ W := hunion_le
      exact not_lt_of_ge hge hW_lt
    obtain ⟨y, hyB, hyvB⟩ := nonempty_of_measure_ne_zero hinter_pos.ne'
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hyvB
    rw [hU_carrier]
    exact ⟨y, hyB, (v⁻¹ * y)⁻¹, Set.inv_mem_inv.mpr hyvB, by group⟩
  exact Subgroup.isOpen_of_mem_nhds (aeLeftStabilizer μ B)
    (mem_nhds_iff.mpr ⟨V, hVU, hVo, h1V (Set.mem_singleton 1)⟩)

/-- **Zero self-distance rigidity for compact sets**: on a unimodular locally compact Hausdorff
group `G` equipped with a regular left Haar measure `μ`, any compact subset `A ⊆ G` with `0 < μ A`
and `haarRuzsaDist μ A A = 0` is a right coset `(U : Set G) * {g}` of a compact open subgroup
`U : OpenSubgroup G`. -/
theorem exists_openSubgroup_mul_singleton_of_haarRuzsaDist_self_eq_zero
    (huni : IsUnimodularGroup G) [T2Space G] {A : Set G}
    (hA : IsCompact A) (hA0 : 0 < μ A) (hd : haarRuzsaDist μ A A = 0) :
    ∃ (U : OpenSubgroup G) (g : G), IsCompact (U : Set G) ∧ A = (U : Set G) * {g} := by
  -- Step 1: Exponentiating `haarRuzsaDist μ A A = 0` yields `μ (A * A⁻¹) = μ A`.
  have hAA_eq : μ (A * A⁻¹) = μ A :=
    measure_mul_inv_eq_self_of_haarRuzsaDist_self_eq_zero μ hA hA0 hd
  -- Step 2: Left-translate `A` by `g⁻¹` for `g ∈ A` so `1 ∈ B := g⁻¹ • A` and `μ (B * B⁻¹) = μ B`.
  obtain ⟨g, hg⟩ := nonempty_of_measure_ne_zero hA0.ne'
  let B : Set G := g⁻¹ • A
  have h1B : (1 : G) ∈ B := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul, mul_one]
    exact hg
  have hB_compact : IsCompact B := hA.smul g⁻¹
  have hB_meas : μ B = μ A := measure_smul μ g⁻¹ A
  have hB0 : 0 < μ B := hB_meas ▸ hA0
  have hB_lt : μ B < ⊤ := hB_meas ▸ hA.measure_lt_top
  have hBB_eq_set : B * B⁻¹ = g⁻¹ • ((A * A⁻¹) * {g}) := by
    ext x
    simp only [B, Set.mem_mul, Set.mem_inv, Set.mem_smul_set_iff_inv_smul_mem, inv_inv,
      smul_eq_mul, Set.mem_singleton_iff, exists_eq_left]
    constructor
    · rintro ⟨w, hw, z, hz, rfl⟩
      refine ⟨(g * w) * (g * z⁻¹)⁻¹, ⟨g * w, hw, (g * z⁻¹)⁻¹, by simpa using hz, rfl⟩, ?_⟩
      group
    · rintro ⟨_, ⟨a, ha, y, hy, rfl⟩, hgx⟩
      have hx : x = (g⁻¹ * a) * (y * g) := by
        have h1 : g⁻¹ * (a * y * g) = g⁻¹ * (g * x) := congrArg (g⁻¹ * ·) hgx
        simpa [mul_assoc] using h1.symm
      refine ⟨g⁻¹ * a, by simpa using ha, y * g, ?_, hx.symm⟩
      have hyA : y⁻¹ ∈ A := Set.mem_inv.mp hy
      simpa [mul_inv_rev, mul_assoc] using hyA
  have hBB_meas : μ (B * B⁻¹) = μ B := by
    rw [hBB_eq_set, measure_smul, measure_mul_singleton_eq_self_of_unimodular μ huni,
      hAA_eq, hB_meas]
  -- Step 3: Identify the a.e. stabilizer `U_sub := aeLeftStabilizer μ B` with `B * B⁻¹` and prove
  -- it is open by outer regularity and the generalized tube lemma.
  let U_sub : Subgroup G := aeLeftStabilizer μ B
  obtain ⟨hU_carrier, hBU_sub⟩ :=
    aeLeftStabilizer_carrier_eq_mul_inv μ huni hB_compact hB0 h1B hBB_meas
  have hU_open : IsOpen (U_sub : Set G) :=
    isOpen_aeLeftStabilizer_of_isCompact μ hB_compact hB0 hU_carrier
  -- Step 4: Since `(U_sub \ B)` is open and has measure zero, `B = U_sub`.
  have hdiff_zero : μ ((U_sub : Set G) \ B) = 0 := by
    have hU_meas : μ (U_sub : Set G) = μ B := by
      rw [hU_carrier, hBB_meas]
    rw [measure_sdiff hBU_sub hB_compact.measurableSet.nullMeasurableSet (hU_meas ▸ hB_lt.ne),
      hU_meas, tsub_self]
  have hdiff_empty : (U_sub : Set G) \ B = ∅ :=
    ((hU_open.sdiff hB_compact.isClosed).measure_eq_zero_iff μ).mp hdiff_zero
  have hB_eq_Usub : B = (U_sub : Set G) :=
    Subset.antisymm hBU_sub (Set.sdiff_eq_empty.mp hdiff_empty)
  -- Step 5: Conjugate `U_sub` back by `g` to obtain a compact open subgroup `U` with `A = U * {g}`.
  let U : OpenSubgroup G :=
    { carrier := {x : G | g⁻¹ * x * g ∈ U_sub}
      isOpen' := hU_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy ↦ by
        change g⁻¹ * (x * y) * g ∈ U_sub
        have hmul : g⁻¹ * (x * y) * g = (g⁻¹ * x * g) * (g⁻¹ * y * g) := by group
        rw [hmul]
        exact U_sub.mul_mem hx hy
      inv_mem' := fun {x} hx ↦ by
        change g⁻¹ * x⁻¹ * g ∈ U_sub
        have hinv : g⁻¹ * x⁻¹ * g = (g⁻¹ * x * g)⁻¹ := by group
        rw [hinv]
        exact U_sub.inv_mem hx }
  have hU_eq_image : (U : Set G) = (fun y : G ↦ g * y * g⁻¹) '' (U_sub : Set G) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_image, U]
    constructor
    · intro hx
      exact ⟨g⁻¹ * x * g, hx, by group⟩
    · rintro ⟨y, hy, rfl⟩
      change g⁻¹ * (g * y * g⁻¹) * g ∈ U_sub
      have hid : g⁻¹ * (g * y * g⁻¹) * g = y := by group
      rwa [hid]
  have hU_compact : IsCompact (U : Set G) := by
    rw [hU_eq_image, ← hB_eq_Usub]
    exact hB_compact.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hA_eq : A = (U : Set G) * {g} := by
    ext a
    simp only [Set.mem_mul, Set.mem_singleton_iff, exists_eq_left, SetLike.mem_coe, U]
    constructor
    · intro ha
      have haB : g⁻¹ * a ∈ B := by
        rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul]
        simpa [mul_assoc] using ha
      rw [hB_eq_Usub] at haB
      refine ⟨a * g⁻¹, ?_, by group⟩
      change g⁻¹ * (a * g⁻¹) * g ∈ U_sub
      simpa [mul_assoc] using haB
    · rintro ⟨u, hu, rfl⟩
      have huB : g⁻¹ * u * g ∈ B := by
        rw [hB_eq_Usub]
        exact hu
      rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul] at huB
      simpa [mul_assoc] using huB
  exact ⟨U, g, hU_compact, hA_eq⟩

/-- **Characterization of compact sets with zero Haar–Ruzsa self-distance**: on a unimodular
locally compact Hausdorff group `G` equipped with a regular left Haar measure `μ`, a compact
subset `A ⊆ G` with `0 < μ A` has `haarRuzsaDist μ A A = 0` if and only if `A = (U : Set G) * {g}`
for a compact open subgroup `U : OpenSubgroup G` and an element `g : G`. -/
theorem haarRuzsaDist_self_eq_zero_iff_of_isCompact
    (huni : IsUnimodularGroup G) [T2Space G] {A : Set G}
    (hA : IsCompact A) (hA0 : 0 < μ A) :
    haarRuzsaDist μ A A = 0 ↔
      ∃ (U : OpenSubgroup G) (g : G), IsCompact (U : Set G) ∧ A = (U : Set G) * {g} := by
  constructor
  · exact exists_openSubgroup_mul_singleton_of_haarRuzsaDist_self_eq_zero μ huni hA hA0
  · rintro ⟨U, g, hU, rfl⟩
    exact haarRuzsaDist_eq_zero_of_eq_openSubgroup_mul_singleton μ huni hU g

/-- Any left coset `g • (U : Set G)` of a compact open subgroup `U : OpenSubgroup G` in a
unimodular locally compact topological group has zero Haar–Ruzsa self-distance. -/
theorem haarRuzsaDist_smul_openSubgroup_eq_zero (huni : IsUnimodularGroup G)
    {U : OpenSubgroup G} (hU : IsCompact (U : Set G)) (g : G) :
    haarRuzsaDist μ (g • (U : Set G)) (g • (U : Set G)) = 0 := by
  rw [haarRuzsaDist_smul_left_smul_left μ huni]
  simpa using haarRuzsaDist_eq_zero_of_eq_openSubgroup_mul_singleton μ huni hU 1

end Rigidity

/-! ### 3. Concrete Positive and Negative Examples -/

section Witnesses

/-- Concrete positive example on the compact connected abelian group
`Multiplicative UnitAddCircle` equipped with its normalized Haar measure `volume`:
`Set.univ` is compact and has zero Haar–Ruzsa self-distance. -/
theorem haarRuzsaDist_univ_unitAddCircle :
    IsCompact (Set.univ : Set (Multiplicative UnitAddCircle)) ∧
      haarRuzsaDist (G := Multiplicative UnitAddCircle) (volume : Measure UnitAddCircle)
        Set.univ Set.univ = 0 := by
  have hreg : Measure.Regular (α := Multiplicative UnitAddCircle)
      (volume : Measure UnitAddCircle) :=
    inferInstanceAs (Measure.Regular (volume : Measure UnitAddCircle))
  refine ⟨isCompact_univ, ?_⟩
  have huniv : (Set.univ : Set (Multiplicative UnitAddCircle)) =
      ((⊤ : OpenSubgroup (Multiplicative UnitAddCircle)) : Set (Multiplicative UnitAddCircle)) *
        {(1 : Multiplicative UnitAddCircle)} := by
    simp
  rw [huniv]
  exact haarRuzsaDist_eq_zero_of_eq_openSubgroup_mul_singleton
    (G := Multiplicative UnitAddCircle) (volume : Measure UnitAddCircle)
    (isUnimodularGroup_of_commGroup _) (U := ⊤) isCompact_univ 1

/-- Example showing that `Set.univ` in `Multiplicative UnitAddCircle` decomposes as a coset of a
compact open subgroup, matching `MeasureTheory.haarRuzsaDist_self_eq_zero_iff_of_isCompact`. -/
theorem exists_openSubgroup_mul_singleton_univ_unitAddCircle :
    ∃ (U : OpenSubgroup (Multiplicative UnitAddCircle)) (g : Multiplicative UnitAddCircle),
      IsCompact (U : Set (Multiplicative UnitAddCircle)) ∧
        (Set.univ : Set (Multiplicative UnitAddCircle)) =
          (U : Set (Multiplicative UnitAddCircle)) * {g} := by
  refine ⟨⊤, 1, isCompact_univ, ?_⟩
  simp

/-- Concrete negative example on `Multiplicative ℝ` equipped with Lebesgue measure: the compact
unit interval `[0, 1]` has nonzero Haar–Ruzsa self-distance. -/
theorem haarRuzsaDist_Icc_real_ne_zero :
    haarRuzsaDist (G := Multiplicative ℝ) (volume : Measure ℝ)
        (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1)
        (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1) ≠ 0 :=
  haarRuzsaDist_Icc_real.2.ne'

/-- Because `[0, 1]` in `Multiplicative ℝ` has nonzero Haar–Ruzsa self-distance, it cannot be
written as a coset of a compact open subgroup of `Multiplicative ℝ`. -/
theorem not_exists_openSubgroup_mul_singleton_Icc_real :
    ¬ ∃ (U : OpenSubgroup (Multiplicative ℝ)) (g : Multiplicative ℝ),
      IsCompact (U : Set (Multiplicative ℝ)) ∧
        Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1 = (U : Set (Multiplicative ℝ)) * {g} := by
  have hreg : Measure.Regular (α := Multiplicative ℝ) (volume : Measure ℝ) :=
    inferInstanceAs (Measure.Regular (volume : Measure ℝ))
  let I : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1
  have hI_compact : IsCompact I := isCompact_Icc.image continuous_ofAdd
  have hI_eq : (I : Set ℝ) = Set.Icc (0 : ℝ) 1 :=
    Set.ext fun x ↦ ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hI0 : 0 < (volume : Measure ℝ) I := by
    have hvol : (volume : Measure ℝ) I = volume (Set.Icc (0 : ℝ) 1) := congrArg volume hI_eq
    rw [hvol, Real.volume_Icc]
    simp
  rw [← haarRuzsaDist_self_eq_zero_iff_of_isCompact (G := Multiplicative ℝ)
    (volume : Measure ℝ) (isUnimodularGroup_of_commGroup _) hI_compact hI0]
  exact haarRuzsaDist_Icc_real_ne_zero

end Witnesses

end MeasureTheory
