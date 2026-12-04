module

public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Algebra.Group.SigmaCompact

/-!
# Continuous Haar–Ruzsa Distance on Locally Compact Unimodular Groups

This module defines the continuous Haar–Ruzsa distance `MeasureTheory.haarRuzsaDist` and its
extended-real counterpart `MeasureTheory.ehaarRuzsaDist` on locally compact topological groups
equipped with a regular left Haar measure `μ` (`[μ.IsHaarMeasure] [μ.Regular]`), without assuming
second-countability or product-Borel measurability of multiplication.

## Main declarations

- `MeasureTheory.haarRuzsaDist`, `MeasureTheory.haarRuzsaDist_def`,
  `MeasureTheory.exp_haarRuzsaDist`: continuous Haar–Ruzsa distance
  $\log(\mu(A B^{-1}) / \sqrt{\mu(A)\mu(B)})$ and its exponential evaluation under explicit
  positivity and finiteness guards.
- `MeasureTheory.ehaarRuzsaDist`, `MeasureTheory.ehaarRuzsaDist_def`,
  `MeasureTheory.ehaarRuzsaDist_of_ne_top`, `MeasureTheory.ehaarRuzsaDist_of_eq_top`: extended-real
  Haar–Ruzsa distance taking `⊤` when $\mu(A B^{-1}) = \infty$.
- `MeasureTheory.measure_mul_inv_le_of_isCompact`,
  `MeasureTheory.measure_mul_inv_le_of_isSigmaCompact`: multiplicative Ruzsa inequality
  $\mu(B)\,\mu(A C^{-1}) \le \mu(A B^{-1})\,\mu(B C^{-1})$ on unimodular locally compact groups
  for compact and $\sigma$-compact subsets.
- `MeasureTheory.haarRuzsaDist_nonneg_of_isSigmaCompact`,
  `MeasureTheory.ehaarRuzsaDist_nonneg_of_isSigmaCompact`, `MeasureTheory.haarRuzsaDist_symm`,
  `MeasureTheory.ehaarRuzsaDist_symm`, `MeasureTheory.haarRuzsaDist_triangle`,
  `MeasureTheory.ehaarRuzsaDist_triangle`, `MeasureTheory.haarRuzsaDist_smul_left_smul_left`,
  `MeasureTheory.haarRuzsaDist_mul_singleton_right`: nonnegativity, symmetry, triangle
  inequality, and left/right translation invariance of the Haar–Ruzsa distance.
- `MeasureTheory.haarRuzsaDist_Icc_real`: concrete witness showing that the self-distance of
  $[0, 1]$ in `Multiplicative ℝ` under Lebesgue measure equals $\log 2 > 0$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory

/-! ### 1. Definitions and Exponential Evaluation -/

section Basic

variable {G : Type*} [Mul G] [Inv G] [MeasurableSpace G]

/-- The **Haar–Ruzsa distance** between subsets `A` and `B` of a group `G` with respect to a
measure `μ`, defined by `Real.log ((μ (A * B⁻¹)).toReal / Real.sqrt ((μ A).toReal * (μ B).toReal))`.
When `0 < μ A`, `μ A ≠ ⊤`, `0 < μ B`, `μ B ≠ ⊤`, and `μ (A * B⁻¹) ≠ ⊤`, this is the logarithm
of $\mu(A B^{-1}) / \sqrt{\mu(A)\mu(B)}$. -/
noncomputable def haarRuzsaDist (μ : Measure G) (A B : Set G) : ℝ :=
  Real.log ((μ (A * B⁻¹)).toReal / Real.sqrt ((μ A).toReal * (μ B).toReal))

/-- Definitional unfolding of `MeasureTheory.haarRuzsaDist`. -/
theorem haarRuzsaDist_def (μ : Measure G) (A B : Set G) :
    haarRuzsaDist μ A B =
      Real.log ((μ (A * B⁻¹)).toReal / Real.sqrt ((μ A).toReal * (μ B).toReal)) :=
  rfl

/-- The **extended-real Haar–Ruzsa distance** between subsets `A` and `B` of `G` with respect to
a measure `μ`, equal to `⊤` when `μ (A * B⁻¹) = ⊤` and `(haarRuzsaDist μ A B : EReal)`
otherwise. -/
noncomputable def ehaarRuzsaDist (μ : Measure G) (A B : Set G) : EReal :=
  if μ (A * B⁻¹) = ⊤ then ⊤ else (haarRuzsaDist μ A B : EReal)

/-- Definitional unfolding of `MeasureTheory.ehaarRuzsaDist`. -/
theorem ehaarRuzsaDist_def (μ : Measure G) (A B : Set G) :
    ehaarRuzsaDist μ A B = if μ (A * B⁻¹) = ⊤ then ⊤ else (haarRuzsaDist μ A B : EReal) :=
  rfl

/-- Evaluation of `MeasureTheory.ehaarRuzsaDist` when `μ (A * B⁻¹) ≠ ⊤`. -/
@[simp, grind =]
theorem ehaarRuzsaDist_of_ne_top {μ : Measure G} {A B : Set G} (h : μ (A * B⁻¹) ≠ ⊤) :
    ehaarRuzsaDist μ A B = (haarRuzsaDist μ A B : EReal) := by
  simp [ehaarRuzsaDist_def, h]

/-- Evaluation of `MeasureTheory.ehaarRuzsaDist` when `μ (A * B⁻¹) = ⊤`. -/
@[simp, grind =]
theorem ehaarRuzsaDist_of_eq_top {μ : Measure G} {A B : Set G} (h : μ (A * B⁻¹) = ⊤) :
    ehaarRuzsaDist μ A B = ⊤ := by
  simp [ehaarRuzsaDist_def, h]

end Basic

/-! ### 2. Unimodular Haar Measure Helpers and Multiplicative Ruzsa Inequality -/

section HaarGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

private lemma measure_mul_inv_pos {A B : Set G} (hA : 0 < μ A) (hB : 0 < μ B) :
    0 < μ (A * B⁻¹) := by
  have hBne : B.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hB
  obtain ⟨b, hb⟩ := hBne
  have hsub : (· * b) ⁻¹' A ⊆ A * B⁻¹ := fun x hx ↦
    ⟨x * b, hx, b⁻¹, Set.inv_mem_inv.mpr hb, by simp⟩
  have hpos : 0 < μ ((· * b) ⁻¹' A) := by
    rw [Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular]
    exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr (Measure.modularCharacterFun_pos b).ne') hA.ne'
  exact hpos.trans_le (measure_mono hsub)

/-- Exponential of `MeasureTheory.haarRuzsaDist` under positivity and finiteness guards on
`μ A`, `μ B`, and `μ (A * B⁻¹)`. -/
theorem exp_haarRuzsaDist {A B : Set G} (hA0 : 0 < μ A) (hA : μ A ≠ ⊤)
    (hB0 : 0 < μ B) (hB : μ B ≠ ⊤) (hAB : μ (A * B⁻¹) ≠ ⊤) :
    Real.exp (haarRuzsaDist μ A B) =
      (μ (A * B⁻¹)).toReal / Real.sqrt ((μ A).toReal * (μ B).toReal) := by
  rw [haarRuzsaDist_def]
  have hA_pos : 0 < (μ A).toReal := ENNReal.toReal_pos hA0.ne' hA
  have hB_pos : 0 < (μ B).toReal := ENNReal.toReal_pos hB0.ne' hB
  have hAB_pos : 0 < (μ (A * B⁻¹)).toReal :=
    ENNReal.toReal_pos (measure_mul_inv_pos μ hA0 hB0).ne' hAB
  exact Real.exp_log (div_pos hAB_pos (Real.sqrt_pos.mpr (mul_pos hA_pos hB_pos)))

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
    simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_preimage]
    refine ⟨?_, fun hx ↦ ⟨x * g⁻¹, hx, g, rfl, by simp⟩⟩
    rintro ⟨a, ha, y, rfl, rfl⟩
    simpa using ha
  rw [hpre, Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular,
    (isUnimodularGroup_iff G).mp huni g⁻¹, ENNReal.coe_one, one_mul]

private lemma measure_mul_inv_le_open_of_isCompact (huni : IsUnimodularGroup G) {A B C U V : Set G}
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hAU : A * B⁻¹ ⊆ U) (hU : IsOpen U) (hU_lt : μ U < ⊤)
    (hBV : B * C⁻¹ ⊆ V) (hV : IsOpen V) (hV_lt : μ V < ⊤) :
    μ B * μ (A * C⁻¹) ≤ μ U * μ V := by
  by_cases hB0 : μ B = 0
  · rw [hB0, zero_mul]
    exact zero_le
  have hB_lt : μ B < ⊤ := hB.measure_lt_top
  have hAC_lt : μ (A * C⁻¹) < ⊤ := (hA.mul hC.inv).measure_lt_top
  have hB_pos : 0 < (μ B).toReal := ENNReal.toReal_pos hB0 hB_lt.ne
  obtain ⟨f, hf_one, hf_zero, hf_supp, hf_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact (hA.mul hB.inv) hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hAU)
  obtain ⟨g, hg_one, hg_zero, hg_supp, hg_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact (hB.mul hC.inv) hV.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hBV)
  have hf_int_le : ∫ y, f y ∂μ ≤ (μ U).toReal := by
    have hle : ENNReal.ofReal (∫ y, f y ∂μ) ≤ μ U :=
      integral_le_measure (fun y _ ↦ (hf_Icc y).2) (fun y hy ↦ (hf_zero hy).le)
    exact (ENNReal.ofReal_le_iff_le_toReal hU_lt.ne).mp hle
  have hg_int_le : ∫ z, g z ∂μ ≤ (μ V).toReal := by
    have hle : ENNReal.ofReal (∫ z, g z ∂μ) ≤ μ V :=
      integral_le_measure (fun z _ ↦ (hg_Icc z).2) (fun z hz ↦ (hg_zero hz).le)
    exact (ENNReal.ofReal_le_iff_le_toReal hV_lt.ne).mp hle
  have hf_int_nn : 0 ≤ ∫ y, f y ∂μ := integral_nonneg fun y ↦ (hf_Icc y).1
  have hg_int_nn : 0 ≤ ∫ z, g z ∂μ := integral_nonneg fun z ↦ (hg_Icc z).1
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
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (hf_Icc y).1 (hg_Icc _).1
  have hh_lower : ∀ x ∈ A * C⁻¹, (μ B).toReal ≤ h x := by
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
    rw [measure_smul, measure_inv_eq_self_of_unimodular μ huni B] at hmeas_le
    exact ENNReal.toReal_le_of_le_ofReal (hh_nn _) hmeas_le
  have hAC_real_le : (μ B).toReal * (μ (A * C⁻¹)).toReal ≤ ∫ x, h x ∂μ := by
    have hdiv_int : Integrable (fun x ↦ ((μ B).toReal)⁻¹ * h x) μ := hh_int.const_mul _
    have hdiv_nn : 0 ≤ᵐ[μ] (fun x ↦ ((μ B).toReal)⁻¹ * h x) :=
      ae_of_all μ fun x ↦ mul_nonneg (inv_nonneg.mpr hB_pos.le) (hh_nn x)
    have hdiv_one : ∀ x ∈ A * C⁻¹, 1 ≤ ((μ B).toReal)⁻¹ * h x := fun x hx ↦ by
      rw [← div_eq_inv_mul, one_le_div hB_pos]
      exact hh_lower x hx
    have hmeas_AC := hdiv_int.measure_le_integral hdiv_nn hdiv_one
    rw [integral_const_mul] at hmeas_AC
    have htoReal : (μ (A * C⁻¹)).toReal ≤ ((μ B).toReal)⁻¹ * ∫ x, h x ∂μ :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg (inv_nonneg.mpr hB_pos.le)
        (integral_nonneg hh_nn)) hmeas_AC
    exact (le_inv_mul_iff₀ hB_pos).mp htoReal
  have hh_eval : ∫ x, h x ∂μ = (∫ y, f y ∂μ) * ∫ z, g z ∂μ := by
    have hF_supp : HasCompactSupport F.uncurry :=
      TauCeti.hasCompactSupport_uncurry_of_inv_mul_mem hf_supp hg_supp hF_mem
    rw [integral_integral_swap_of_hasCompactSupport hF_cont hF_supp]
    have hinner : ∀ y : G, ∫ x, F x y ∂μ = f y * ∫ z, g z ∂μ := fun y ↦ by
      dsimp only [F]
      rw [integral_const_mul, integral_mul_left_eq_self g y⁻¹]
    simp_rw [hinner, integral_mul_const]
  have hreal_bound : (μ B).toReal * (μ (A * C⁻¹)).toReal ≤ (μ U).toReal * (μ V).toReal :=
    hAC_real_le.trans (hh_eval ▸ mul_le_mul hf_int_le hg_int_le hg_int_nn (by positivity))
  calc
    μ B * μ (A * C⁻¹) = ENNReal.ofReal ((μ B).toReal * (μ (A * C⁻¹)).toReal) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hB_lt.ne, ENNReal.ofReal_toReal hAC_lt.ne]
    _ ≤ ENNReal.ofReal ((μ U).toReal * (μ V).toReal) := ENNReal.ofReal_le_ofReal hreal_bound
    _ = μ U * μ V := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hU_lt.ne, ENNReal.ofReal_toReal hV_lt.ne]

/-- **Multiplicative Ruzsa inequality for compact sets**: on a unimodular locally compact
topological group `G` equipped with a regular left Haar measure `μ`, any three compact subsets
`A, B, C ⊆ G` satisfy `μ B * μ (A * C⁻¹) ≤ μ (A * B⁻¹) * μ (B * C⁻¹)`. No second-countability
or product-measurability assumption is needed. -/
theorem measure_mul_inv_le_of_isCompact (huni : IsUnimodularGroup G) {A B C : Set G}
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C) :
    μ B * μ (A * C⁻¹) ≤ μ (A * B⁻¹) * μ (B * C⁻¹) := by
  have hAB_lt : μ (A * B⁻¹) < ⊤ := (hA.mul hB.inv).measure_lt_top
  have hBC_lt : μ (B * C⁻¹) < ⊤ := (hB.mul hC.inv).measure_lt_top
  have hbound : ∀ ε : ℝ≥0, 0 < ε →
      μ B * μ (A * C⁻¹) ≤ (μ (A * B⁻¹) + (ε : ℝ≥0∞)) * (μ (B * C⁻¹) + (ε : ℝ≥0∞)) := by
    intro ε hε
    obtain ⟨U, hAU, hUo, hU_lt⟩ := (A * B⁻¹).exists_isOpen_lt_add hAB_lt.ne
      (ENNReal.coe_ne_zero.mpr hε.ne')
    obtain ⟨V, hBV, hVo, hV_lt⟩ := (B * C⁻¹).exists_isOpen_lt_add hBC_lt.ne
      (ENNReal.coe_ne_zero.mpr hε.ne')
    have hUV : μ B * μ (A * C⁻¹) ≤ μ U * μ V :=
      measure_mul_inv_le_open_of_isCompact μ huni hA hB hC hAU hUo
        (hU_lt.trans (ENNReal.add_lt_top.mpr ⟨hAB_lt, ENNReal.coe_lt_top⟩)) hBV hVo
        (hV_lt.trans (ENNReal.add_lt_top.mpr ⟨hBC_lt, ENNReal.coe_lt_top⟩))
    exact hUV.trans (mul_le_mul' hU_lt.le hV_lt.le)
  have htend : Tendsto
      (fun n : ℕ ↦ (μ (A * B⁻¹) + ((1 : ℝ≥0) / (n + 1) : ℝ≥0)) *
        (μ (B * C⁻¹) + ((1 : ℝ≥0) / (n + 1) : ℝ≥0)))
      atTop (𝓝 (μ (A * B⁻¹) * μ (B * C⁻¹))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (((1 : ℝ≥0) / (n + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hnn : Tendsto (fun n : ℕ ↦ ((1 : ℝ≥0) / ((n : ℝ≥0) + 1))) atTop (𝓝 0) := by
        rw [← NNReal.tendsto_coe]
        simpa using hreal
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

/-- **Multiplicative Ruzsa inequality for $\sigma$-compact sets**: on a unimodular locally compact
topological group `G` equipped with a regular left Haar measure `μ`, any three $\sigma$-compact
subsets `A, B, C ⊆ G` satisfy `μ B * μ (A * C⁻¹) ≤ μ (A * B⁻¹) * μ (B * C⁻¹)`. No
second-countability or product-measurability assumption is needed. -/
theorem measure_mul_inv_le_of_isSigmaCompact (huni : IsUnimodularGroup G) {A B C : Set G}
    (hA : IsSigmaCompact A) (hB : IsSigmaCompact B) (hC : IsSigmaCompact C) :
    μ B * μ (A * C⁻¹) ≤ μ (A * B⁻¹) * μ (B * C⁻¹) := by
  by_cases hB0 : μ B = 0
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
  have hKM_mono : Monotone (fun n ↦ K n * (M n)⁻¹) := fun m n hmn ↦
    Set.mul_subset_mul (hKm hmn) (Set.inv_subset_inv.mpr (hMm hmn))
  have hKM_union : ⋃ n, K n * (M n)⁻¹ = A * C⁻¹ := by
    refine Subset.antisymm ?_ ?_
    · refine iUnion_subset fun n ↦ Set.mul_subset_mul ?_ (Set.inv_subset_inv.mpr ?_)
      · exact hKu ▸ subset_iUnion K n
      · exact hMu ▸ subset_iUnion M n
    · rintro x ⟨a, ha, c', hc', rfl⟩
      rw [← hKu, mem_iUnion] at ha
      have hc : c'⁻¹ ∈ C := Set.mem_inv.mp hc'
      rw [← hMu, mem_iUnion] at hc
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hc
      have hc'mem : c' ∈ (M (max m n))⁻¹ := by
        simpa using (hMm (le_max_right m n) hn)
      exact mem_iUnion.mpr ⟨max m n, Set.mul_mem_mul (hKm (le_max_left m n) hm) hc'mem⟩
  have hL_tend : Tendsto (fun n ↦ μ (L n)) atTop (𝓝 (μ B)) := by
    simpa only [Function.comp_def, hLu] using tendsto_measure_iUnion_atTop (μ := μ) hLm
  have hKM_tend : Tendsto (fun n ↦ μ (K n * (M n)⁻¹)) atTop (𝓝 (μ (A * C⁻¹))) := by
    simpa only [Function.comp_def, hKM_union] using tendsto_measure_iUnion_atTop (μ := μ) hKM_mono
  have hprod_tend : Tendsto (fun n ↦ μ (L n) * μ (K n * (M n)⁻¹)) atTop
      (𝓝 (μ B * μ (A * C⁻¹))) :=
    ENNReal.Tendsto.mul hL_tend (Or.inl hB0) hKM_tend (Or.inl hAC0)
  refine le_of_tendsto_of_tendsto hprod_tend tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
  refine (measure_mul_inv_le_of_isCompact μ huni (hKc n) (hLc n) (hMc n)).trans ?_
  have hKL_sub : K n * (L n)⁻¹ ⊆ A * B⁻¹ :=
    Set.mul_subset_mul (hKu ▸ subset_iUnion K n) (Set.inv_subset_inv.mpr (hLu ▸ subset_iUnion L n))
  have hLM_sub : L n * (M n)⁻¹ ⊆ B * C⁻¹ :=
    Set.mul_subset_mul (hLu ▸ subset_iUnion L n) (Set.inv_subset_inv.mpr (hMu ▸ subset_iUnion M n))
  exact mul_le_mul' (measure_mono hKL_sub) (measure_mono hLM_sub)

/-! ### 3. Haar–Ruzsa Distance Laws -/

/-- Nonnegativity of self-distance: on a unimodular locally compact group with regular Haar
measure `μ`, any $\sigma$-compact set `A` with `0 < μ A`, `μ A ≠ ⊤`, and `μ (A * A⁻¹) ≠ ⊤`
satisfies `0 ≤ haarRuzsaDist μ A A`. -/
theorem haarRuzsaDist_nonneg_of_isSigmaCompact (huni : IsUnimodularGroup G) {A : Set G}
    (hA_sc : IsSigmaCompact A) (hA0 : 0 < μ A) (hA : μ A ≠ ⊤) (hAA : μ (A * A⁻¹) ≠ ⊤) :
    0 ≤ haarRuzsaDist μ A A := by
  have hAA0 : 0 < μ (A * A⁻¹) := measure_mul_inv_pos μ hA0 hA0
  have hineq : μ A * μ (A * A⁻¹) ≤ μ (A * A⁻¹) * μ (A * A⁻¹) :=
    measure_mul_inv_le_of_isSigmaCompact μ huni hA_sc hA_sc hA_sc
  have hle : μ A ≤ μ (A * A⁻¹) :=
    (ENNReal.mul_le_mul_iff_left hAA0.ne' hAA).mp hineq
  have hA_pos : 0 < (μ A).toReal := ENNReal.toReal_pos hA0.ne' hA
  have hle_real : (μ A).toReal ≤ (μ (A * A⁻¹)).toReal := ENNReal.toReal_mono hAA hle
  rw [haarRuzsaDist_def, Real.sqrt_mul_self ENNReal.toReal_nonneg]
  exact Real.log_nonneg ((one_le_div hA_pos).mpr hle_real)

/-- Extended-real nonnegativity of self-distance without requiring `μ (A * A⁻¹) ≠ ⊤`. -/
theorem ehaarRuzsaDist_nonneg_of_isSigmaCompact (huni : IsUnimodularGroup G) {A : Set G}
    (hA_sc : IsSigmaCompact A) (hA0 : 0 < μ A) (hA : μ A ≠ ⊤) :
    (0 : EReal) ≤ ehaarRuzsaDist μ A A := by
  by_cases hAA : μ (A * A⁻¹) = ⊤
  · rw [ehaarRuzsaDist_of_eq_top hAA]
    exact le_top
  · rw [ehaarRuzsaDist_of_ne_top hAA]
    exact EReal.coe_nonneg.mpr (haarRuzsaDist_nonneg_of_isSigmaCompact μ huni hA_sc hA0 hA hAA)

/-- Symmetry of the Haar–Ruzsa distance on a unimodular locally compact group with regular Haar
measure `μ`, holding unconditionally for all sets `A, B ⊆ G`. -/
theorem haarRuzsaDist_symm (huni : IsUnimodularGroup G) (A B : Set G) :
    haarRuzsaDist μ A B = haarRuzsaDist μ B A := by
  have hinv_eq : (A * B⁻¹)⁻¹ = B * A⁻¹ := by
    ext x
    simp only [Set.mem_inv, Set.mem_mul, mul_inv_rev, inv_inv]
  rw [haarRuzsaDist_def, haarRuzsaDist_def, ← hinv_eq,
    measure_inv_eq_self_of_unimodular μ huni (A * B⁻¹), mul_comm (μ A).toReal (μ B).toReal]

/-- Symmetry of the extended-real Haar–Ruzsa distance on a unimodular locally compact group. -/
theorem ehaarRuzsaDist_symm (huni : IsUnimodularGroup G) (A B : Set G) :
    ehaarRuzsaDist μ A B = ehaarRuzsaDist μ B A := by
  have hinv_eq : (A * B⁻¹)⁻¹ = B * A⁻¹ := by
    ext x
    simp only [Set.mem_inv, Set.mem_mul, mul_inv_rev, inv_inv]
  have hmeas : μ (B * A⁻¹) = μ (A * B⁻¹) := by
    rw [← hinv_eq, measure_inv_eq_self_of_unimodular μ huni (A * B⁻¹)]
  rw [ehaarRuzsaDist_def, ehaarRuzsaDist_def, hmeas, haarRuzsaDist_symm μ huni A B]

/-- **Haar–Ruzsa triangle inequality**: on a unimodular locally compact group with regular Haar
measure `μ`, any three $\sigma$-compact sets `A, B, C ⊆ G` with positive finite measure and
`μ (A * B⁻¹) ≠ ⊤`, `μ (B * C⁻¹) ≠ ⊤` satisfy
`haarRuzsaDist μ A C ≤ haarRuzsaDist μ A B + haarRuzsaDist μ B C`. -/
theorem haarRuzsaDist_triangle (huni : IsUnimodularGroup G) {A B C : Set G}
    (hA_sc : IsSigmaCompact A) (hB_sc : IsSigmaCompact B) (hC_sc : IsSigmaCompact C)
    (hA0 : 0 < μ A) (hA : μ A ≠ ⊤) (hB0 : 0 < μ B) (hB : μ B ≠ ⊤)
    (hC0 : 0 < μ C) (hC : μ C ≠ ⊤) (hAB : μ (A * B⁻¹) ≠ ⊤) (hBC : μ (B * C⁻¹) ≠ ⊤) :
    haarRuzsaDist μ A C ≤ haarRuzsaDist μ A B + haarRuzsaDist μ B C := by
  have hineq := measure_mul_inv_le_of_isSigmaCompact μ huni hA_sc hB_sc hC_sc
  have hAC : μ (A * C⁻¹) ≠ ⊤ := by
    intro htop
    have hmul_top : μ B * μ (A * C⁻¹) = ⊤ := by
      rw [htop, ENNReal.mul_top hB0.ne']
    exact (ENNReal.mul_lt_top hAB.lt_top hBC.lt_top).ne (top_le_iff.mp (hmul_top ▸ hineq))
  have ha_pos : 0 < (μ A).toReal := ENNReal.toReal_pos hA0.ne' hA
  have hb_pos : 0 < (μ B).toReal := ENNReal.toReal_pos hB0.ne' hB
  have hc_pos : 0 < (μ C).toReal := ENNReal.toReal_pos hC0.ne' hC
  have hab_pos : 0 < (μ (A * B⁻¹)).toReal :=
    ENNReal.toReal_pos (measure_mul_inv_pos μ hA0 hB0).ne' hAB
  have hbc_pos : 0 < (μ (B * C⁻¹)).toReal :=
    ENNReal.toReal_pos (measure_mul_inv_pos μ hB0 hC0).ne' hBC
  have hac_pos : 0 < (μ (A * C⁻¹)).toReal :=
    ENNReal.toReal_pos (measure_mul_inv_pos μ hA0 hC0).ne' hAC
  have hsab : 0 < Real.sqrt ((μ A).toReal * (μ B).toReal) :=
    Real.sqrt_pos.mpr (mul_pos ha_pos hb_pos)
  have hsbc : 0 < Real.sqrt ((μ B).toReal * (μ C).toReal) :=
    Real.sqrt_pos.mpr (mul_pos hb_pos hc_pos)
  have hsac : 0 < Real.sqrt ((μ A).toReal * (μ C).toReal) :=
    Real.sqrt_pos.mpr (mul_pos ha_pos hc_pos)
  have hineq_real : (μ B).toReal * (μ (A * C⁻¹)).toReal ≤
      (μ (A * B⁻¹)).toReal * (μ (B * C⁻¹)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hAB hBC) hineq
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  have hdenom :
      Real.sqrt ((μ A).toReal * (μ B).toReal) * Real.sqrt ((μ B).toReal * (μ C).toReal) =
        Real.sqrt ((μ A).toReal * (μ C).toReal) * (μ B).toReal := by
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg,
      Real.sqrt_mul ENNReal.toReal_nonneg]
    have hsq : Real.sqrt (μ B).toReal * Real.sqrt (μ B).toReal = (μ B).toReal :=
      Real.mul_self_sqrt ENNReal.toReal_nonneg
    calc
      Real.sqrt (μ A).toReal * Real.sqrt (μ B).toReal *
          (Real.sqrt (μ B).toReal * Real.sqrt (μ C).toReal)
        = Real.sqrt (μ A).toReal * Real.sqrt (μ C).toReal *
            (Real.sqrt (μ B).toReal * Real.sqrt (μ B).toReal) := by ring
      _ = Real.sqrt (μ A).toReal * Real.sqrt (μ C).toReal * (μ B).toReal := by rw [hsq]
  rw [haarRuzsaDist_def, haarRuzsaDist_def, haarRuzsaDist_def,
    ← Real.log_mul (div_pos hab_pos hsab).ne' (div_pos hbc_pos hsbc).ne']
  apply Real.log_le_log (div_pos hac_pos hsac)
  rw [div_mul_div_comm, hdenom, div_le_div_iff₀ hsac (mul_pos hsac hb_pos)]
  calc
    (μ (A * C⁻¹)).toReal * (Real.sqrt ((μ A).toReal * (μ C).toReal) * (μ B).toReal)
      = Real.sqrt ((μ A).toReal * (μ C).toReal) * ((μ B).toReal * (μ (A * C⁻¹)).toReal) := by
          ring
    _ ≤ Real.sqrt ((μ A).toReal * (μ C).toReal) *
          ((μ (A * B⁻¹)).toReal * (μ (B * C⁻¹)).toReal) :=
        mul_le_mul_of_nonneg_left hineq_real hsac.le
    _ = (μ (A * B⁻¹)).toReal * (μ (B * C⁻¹)).toReal *
          Real.sqrt ((μ A).toReal * (μ C).toReal) := by ring

/-- Extended-real **Haar–Ruzsa triangle inequality** without finiteness hypotheses on
`μ (A * B⁻¹)` or `μ (B * C⁻¹)`. -/
theorem ehaarRuzsaDist_triangle (huni : IsUnimodularGroup G) {A B C : Set G}
    (hA_sc : IsSigmaCompact A) (hB_sc : IsSigmaCompact B) (hC_sc : IsSigmaCompact C)
    (hA0 : 0 < μ A) (hA : μ A ≠ ⊤) (hB0 : 0 < μ B) (hB : μ B ≠ ⊤)
    (hC0 : 0 < μ C) (hC : μ C ≠ ⊤) :
    ehaarRuzsaDist μ A C ≤ ehaarRuzsaDist μ A B + ehaarRuzsaDist μ B C := by
  by_cases hAB : μ (A * B⁻¹) = ⊤
  · have hBC_ne : ehaarRuzsaDist μ B C ≠ ⊥ := by
      by_cases hBC : μ (B * C⁻¹) = ⊤ <;> simp [hBC]
    rw [ehaarRuzsaDist_of_eq_top hAB, EReal.top_add_of_ne_bot hBC_ne]
    exact le_top
  by_cases hBC : μ (B * C⁻¹) = ⊤
  · have hAB_ne : ehaarRuzsaDist μ A B ≠ ⊥ := by simp [hAB]
    rw [ehaarRuzsaDist_of_eq_top hBC, EReal.add_top_of_ne_bot hAB_ne]
    exact le_top
  have hineq := measure_mul_inv_le_of_isSigmaCompact μ huni hA_sc hB_sc hC_sc
  have hAC : μ (A * C⁻¹) ≠ ⊤ := by
    intro htop
    have hmul_top : μ B * μ (A * C⁻¹) = ⊤ := by
      rw [htop, ENNReal.mul_top hB0.ne']
    exact (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hAB)
      (lt_top_iff_ne_top.mpr hBC)).ne (top_le_iff.mp (hmul_top ▸ hineq))
  rw [ehaarRuzsaDist_of_ne_top hAC, ehaarRuzsaDist_of_ne_top hAB,
    ehaarRuzsaDist_of_ne_top hBC, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact haarRuzsaDist_triangle μ huni hA_sc hB_sc hC_sc hA0 hA hB0 hB hC0 hC hAB hBC

/-- Left-translation invariance of `MeasureTheory.haarRuzsaDist` on a unimodular locally compact
group: `haarRuzsaDist μ (a • A) (b • B) = haarRuzsaDist μ A B`. -/
theorem haarRuzsaDist_smul_left_smul_left (huni : IsUnimodularGroup G) (a b : G) (A B : Set G) :
    haarRuzsaDist μ (a • A) (b • B) = haarRuzsaDist μ A B := by
  have hset : (a • A) * (b • B)⁻¹ = a • ((A * B⁻¹) * {b⁻¹}) := by
    ext x
    simp only [Set.mem_mul, Set.mem_inv, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul,
      Set.mul_singleton, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      refine ⟨a⁻¹ * u * (v * b), ⟨a⁻¹ * u, hu, v * b, by simpa [mul_inv_rev] using hv, rfl⟩,
        by group⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, hxy⟩
      refine ⟨a * u, by simpa using hu, (b * v⁻¹)⁻¹, by simpa using hv, ?_⟩
      calc
        a * u * (b * v⁻¹)⁻¹ = a * (u * v * b⁻¹) := by group
        _ = a * (a⁻¹ * x) := by rw [hxy]
        _ = x := by group
  rw [haarRuzsaDist_def, haarRuzsaDist_def, hset, measure_smul,
    measure_mul_singleton_eq_self_of_unimodular μ huni (A * B⁻¹) b⁻¹, measure_smul, measure_smul]

/-- Simultaneous right-translation invariance of `MeasureTheory.haarRuzsaDist` on a unimodular
locally compact group: `haarRuzsaDist μ (A * {c}) (B * {c}) = haarRuzsaDist μ A B`. -/
theorem haarRuzsaDist_mul_singleton_right (huni : IsUnimodularGroup G) (A B : Set G) (c : G) :
    haarRuzsaDist μ (A * {c}) (B * {c}) = haarRuzsaDist μ A B := by
  have hset : (A * {c}) * (B * {c})⁻¹ = A * B⁻¹ := by
    ext x
    simp only [Set.mem_mul, Set.mem_inv, Set.mul_singleton, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, y, ⟨b, hb, hbc⟩, rfl⟩
      have hyb : y = c⁻¹ * b⁻¹ := by
        calc
          y = (y⁻¹)⁻¹ := (inv_inv y).symm
          _ = (b * c)⁻¹ := by rw [hbc]
          _ = c⁻¹ * b⁻¹ := mul_inv_rev b c
      refine ⟨a, ha, b⁻¹, by simpa using hb, ?_⟩
      rw [hyb]
      group
    · rintro ⟨a, ha, z, hz, rfl⟩
      refine ⟨a * c, ⟨a, ha, rfl⟩, (z⁻¹ * c)⁻¹, ⟨z⁻¹, hz, by simp⟩, by group⟩
  rw [haarRuzsaDist_def, haarRuzsaDist_def, hset,
    measure_mul_singleton_eq_self_of_unimodular μ huni A c,
    measure_mul_singleton_eq_self_of_unimodular μ huni B c]

end HaarGroups

/-! ### 4. Concrete Positive-Distance Witness -/

section Witnesses

/-- Concrete witness on `Multiplicative ℝ` equipped with Lebesgue measure: the compact interval
`I = [0, 1]` has `I * I⁻¹ = [-1, 1]` and strictly positive Haar–Ruzsa self-distance
`haarRuzsaDist μ I I = Real.log 2 > 0`. -/
theorem haarRuzsaDist_Icc_real :
    haarRuzsaDist (G := Multiplicative ℝ) (volume : Measure ℝ)
        (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1)
        (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1) = Real.log 2 ∧
      0 < haarRuzsaDist (G := Multiplicative ℝ) (volume : Measure ℝ)
        (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1)
        (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1) := by
  let μ : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  let I : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1
  have hI_eq : (I : Set ℝ) = Set.Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hI_meas : μ I = 1 := by
    have hvol : (volume : Measure ℝ) I = volume (Set.Icc (0 : ℝ) 1) := congrArg volume hI_eq
    change (volume : Measure ℝ) I = 1
    rw [hvol, Real.volume_Icc]
    norm_num
  have hdiff : I * I⁻¹ = Multiplicative.ofAdd '' Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [I, Set.mem_mul, Set.mem_inv, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, v, ⟨b, hb, hbv⟩, rfl⟩
      have hxb : v = (Multiplicative.ofAdd b)⁻¹ := by
        rw [← inv_inv v, ← hbv]
      have hto : Multiplicative.toAdd (Multiplicative.ofAdd a * v) = a - b := by
        rw [hxb, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, sub_eq_add_neg]
      refine ⟨a - b, ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩, ?_⟩
      rw [← hto, ofAdd_toAdd]
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      by_cases ht0 : 0 ≤ t
      · refine ⟨Multiplicative.ofAdd t, ⟨t, ⟨ht0, ht2⟩, rfl⟩,
          (Multiplicative.ofAdd 0)⁻¹, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ?_⟩
        simp [ofAdd_zero]
      · refine ⟨Multiplicative.ofAdd 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
          (Multiplicative.ofAdd (-t))⁻¹, ⟨-t, ⟨by linarith, by linarith⟩, by simp⟩, ?_⟩
        simp
  have hdiff_eq : ((I * I⁻¹ : Set (Multiplicative ℝ)) : Set ℝ) = Set.Icc (-1 : ℝ) 1 := by
    rw [hdiff]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hdiff_meas : μ (I * I⁻¹) = 2 := by
    have hvol : (volume : Measure ℝ) (I * I⁻¹) = volume (Set.Icc (-1 : ℝ) 1) :=
      congrArg volume hdiff_eq
    change (volume : Measure ℝ) (I * I⁻¹) = 2
    rw [hvol, Real.volume_Icc]
    norm_num
  have hval : haarRuzsaDist μ I I = Real.log 2 := by
    rw [haarRuzsaDist_def, hI_meas, hdiff_meas]
    norm_num
  exact ⟨hval, hval ▸ Real.log_pos one_lt_two⟩

end Witnesses

end MeasureTheory
