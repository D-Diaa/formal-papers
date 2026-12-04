module

public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Hausdorff Continuity, Uniform Hölder Measures, and Last's Spectral Closure Theorem

This module develops the measure-theoretic and Hilbert-space spectral theory of uniformly
`α`-Hölder continuous (`UαH`), `α`-Hausdorff continuous (`αc`), and `α`-Hausdorff singular (`αs`)
Borel measures on `ℝ`, together with the Rogers–Taylor–Last dyadic truncation theorem and Last's
norm-closure theorem on projection-valued measures and self-adjoint operators.

## Main declarations

- Measure predicates and equivalences (`PaperLib.MeasureTheory.Measure`): `IsUniformHolder`,
  `isUniformHolder_def`, `isUniformHolder_iff`, `isUniformHolder_iff_Ioo`,
  `isUniformHolder_iff_le_Ioo`, `isUniformHolder_zero`, `IsUniformHolder.mono_measure`,
  `IsUniformHolder.mono`, `IsUniformHolder.add`, `IsUniformHolder.smul`,
  `isUniformHolder_zero_exp`, `not_isUniformHolder_of_singleton_ne_zero`,
  `IsHausdorffContinuous`, `isHausdorffContinuous_def`, `isHausdorffContinuous_iff`,
  `isHausdorffContinuous_iff_absolutelyContinuous`, `IsHausdorffSingular`,
  `isHausdorffSingular_def`, `isHausdorffSingular_iff`,
  `isHausdorffSingular_iff_mutuallySingular`, `isHausdorffContinuous_zero`,
  `isHausdorffContinuous_one_iff`, `IsHausdorffContinuous.mono`,
  `IsHausdorffContinuous.measure_singleton_eq_zero`, `IsUniformHolder.isHausdorffContinuous`,
  `exists_hausdorff_decomposition`, `exists_restrict_isUniformHolder_of_isHausdorffContinuous`.
- Spectral subspaces, projections, decomposition, and closure (`PaperLib.ProjValMeasure`):
  `hausdorffContinuousSubspace`, `hausdorffSingularSubspace`, `uniformHolderSubspace`,
  `IsPurelyHausdorffContinuous`, `isPurelyHausdorffContinuous_iff_subspace_eq_top`,
  `instIsClosedHausdorffContinuousSubspace`, `instIsClosedHausdorffSingularSubspace`,
  `hausdorffSingularSubspace_eq_orthogonal`, `orthogonal_hausdorffSingularSubspace`,
  `isCompl_hausdorffSubspaces`, `sup_hausdorffSubspaces_eq_top`,
  `hausdorffContinuousProjection`, `hausdorffSingularProjection`,
  `hausdorffContinuousProjection_add_hausdorffSingularProjection`,
  `diag_eq_add_diag_hausdorffProjections`, `integral_apply_mem_hausdorffContinuousSubspace`,
  `integral_apply_mem_hausdorffSingularSubspace`, `integral_apply_mem_uniformHolderSubspace`,
  `commute_hausdorffContinuousProjection_integral`,
  `commute_hausdorffSingularProjection_integral`, `hausdorffContinuousSubspace_zero_eq_top`,
  `hausdorffContinuousSubspace_one_eq`, `hausdorffContinuousSubspace_anti`,
  `hausdorffContinuousSubspace_le_continuousSubspace`,
  `uniformHolderSubspace_le_hausdorffContinuousSubspace`,
  `topologicalClosure_uniformHolderSubspace_eq`.
- Bounded and unbounded self-adjoint specializations and separation witnesses
  (`PaperLib.ContinuousLinearMap`, `PaperLib.LinearPMap`, `PaperLib.MeasureTheory`):
  `PaperLib.ContinuousLinearMap.apply_mem_hausdorffContinuousSubspace_realSpectralPVM`,
  `PaperLib.ContinuousLinearMap.apply_mem_hausdorffSingularSubspace_realSpectralPVM`,
  `PaperLib.ContinuousLinearMap.apply_mem_uniformHolderSubspace_realSpectralPVM`,
  `PaperLib.ContinuousLinearMap.commute_hausdorffContinuousProjection_realSpectralPVM`,
  `PaperLib.ContinuousLinearMap.topologicalClosure_uniformHolderSubspace_realSpectralPVM`,
  `PaperLib.LinearPMap.intertwines_hausdorffContinuousProjection_realSpectralPVM`,
  `PaperLib.LinearPMap.intertwines_hausdorffSingularProjection_realSpectralPVM`,
  `PaperLib.LinearPMap.apply_mem_hausdorffContinuousSubspace_realSpectralPVM`,
  `PaperLib.LinearPMap.apply_mem_hausdorffSingularSubspace_realSpectralPVM`,
  `PaperLib.LinearPMap.topologicalClosure_uniformHolderSubspace_realSpectralPVM`,
  `PaperLib.MeasureTheory.isPurelyHausdorffContinuous_dirac_zero`,
  `PaperLib.MeasureTheory.not_isPurelyHausdorffContinuous_dirac`,
  `PaperLib.MeasureTheory.isPurelyHausdorffContinuous_mulIndicator_volume`,
  `PaperLib.MeasureTheory.uniformHolderSubspace_mulIndicator_volume_ne_bot`,
  `PaperLib.MeasureTheory.exists_isPurelyHausdorffContinuous_and_not`.
-/

public section

noncomputable section

open MeasureTheory Metric Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory
open _root_.MeasureTheory.Measure

/-! ### Uniformly `α`-Hölder continuous Borel measures on `ℝ` -/

section UniformHolder

/-- A Borel measure `μ` on `ℝ` is uniformly `α`-Hölder continuous (`UαH`) if there exists `C > 0`
such that every order-connected set `I ⊆ ℝ` with `0 < volume.real I < 1` has finite `μ`-measure
satisfying `(μ I).toReal < C * (volume.real I) ^ α`. -/
def IsUniformHolder (α : ℝ) (μ : Measure ℝ) : Prop :=
  ∃ C > 0, ∀ I : Set ℝ, I.OrdConnected → 0 < volume.real I → volume.real I < 1 →
    μ I ≠ ⊤ ∧ (μ I).toReal < C * (volume.real I) ^ α

/-- Definitional equality for `Measure.IsUniformHolder`. -/
theorem isUniformHolder_def (α : ℝ) (μ : Measure ℝ) :
    IsUniformHolder α μ =
      (∃ C > 0, ∀ I : Set ℝ, I.OrdConnected → 0 < volume.real I → volume.real I < 1 →
        μ I ≠ ⊤ ∧ (μ I).toReal < C * (volume.real I) ^ α) := (rfl)

/-- Unfolding equivalence for `Measure.IsUniformHolder`. -/
@[grind =] theorem isUniformHolder_iff (α : ℝ) (μ : Measure ℝ) :
    IsUniformHolder α μ ↔
      ∃ C > 0, ∀ I : Set ℝ, I.OrdConnected → 0 < volume.real I → volume.real I < 1 →
        μ I ≠ ⊤ ∧ (μ I).toReal < C * (volume.real I) ^ α := (Iff.rfl)

private lemma ordConnected_subset_Icc_and_volume_real {I : Set ℝ} (hI : I.OrdConnected)
    (hpos : 0 < volume.real I) :
    sInf I < sSup I ∧ I ⊆ Icc (sInf I) (sSup I) ∧ volume.real I = sSup I - sInf I := by
  have hvol_ne_zero : volume I ≠ 0 := fun h0 ↦ by simp [Measure.real_def, h0] at hpos
  have hvol_ne_top : volume I ≠ ⊤ := fun htop ↦ by simp [Measure.real_def, htop] at hpos
  rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact False.elim (hvol_ne_zero measure_empty)
  have habove : BddAbove I := by
    by_contra hna
    have hsub : Ici x₀ ⊆ I := fun y hy ↦ by
      obtain ⟨z, hzI, hyz⟩ := not_bddAbove_iff.1 hna y
      exact hI.out hx₀ hzI ⟨hy, hyz.le⟩
    exact hvol_ne_top (top_unique (Real.volume_Ici.symm.trans_le (measure_mono hsub)))
  have hbelow : BddBelow I := by
    by_contra hnb
    have hsub : Iic x₀ ⊆ I := fun y hy ↦ by
      obtain ⟨z, hzI, hzy⟩ := not_bddBelow_iff.1 hnb y
      exact hI.out hzI hx₀ ⟨hzy.le, hy⟩
    exact hvol_ne_top (top_unique (Real.volume_Iic.symm.trans_le (measure_mono hsub)))
  have hsub_Icc : I ⊆ Icc (sInf I) (sSup I) := fun x hx ↦ ⟨csInf_le hbelow hx, le_csSup habove hx⟩
  have hIoo_sub : Ioo (sInf I) (sSup I) ⊆ I := fun x hx ↦ by
    obtain ⟨y, hyI, hyx⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hx.1
    obtain ⟨z, hzI, hxz⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hx.2
    exact hI.out hyI hzI ⟨hyx.le, hxz.le⟩
  have hab_le : sInf I ≤ sSup I := (csInf_le hbelow hx₀).trans (le_csSup habove hx₀)
  have hvol_eq : volume I = ENNReal.ofReal (sSup I - sInf I) :=
    le_antisymm (Real.volume_Icc (a := sInf I) (b := sSup I) ▸ measure_mono hsub_Icc)
      (Real.volume_Ioo (a := sInf I) (b := sSup I) ▸ measure_mono hIoo_sub)
  have hvreal : volume.real I = sSup I - sInf I := by
    rw [Measure.real_def, hvol_eq, ENNReal.toReal_ofReal (sub_nonneg.2 hab_le)]
  exact ⟨sub_pos.1 (hvreal ▸ hpos), hsub_Icc, hvreal⟩

/-- Open-interval characterization of `Measure.IsUniformHolder`: it suffices to bound open
intervals `Ioo a b` of length `0 < b - a < 1`. -/
theorem isUniformHolder_iff_Ioo {α : ℝ} {μ : Measure ℝ} :
    IsUniformHolder α μ ↔
      ∃ C > 0, ∀ a b : ℝ, a < b → b - a < 1 →
        μ (Ioo a b) ≠ ⊤ ∧ (μ (Ioo a b)).toReal < C * (b - a) ^ α := by
  rw [isUniformHolder_iff]
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun a b hab hba ↦ ?_⟩, fun ⟨C, hC, h⟩ ↦ ?_⟩
  · have hv : volume.real (Ioo a b) = b - a := Real.volume_real_Ioo_of_le hab.le
    simpa only [hv] using h (Ioo a b) ordConnected_Ioo (hv.symm ▸ sub_pos.2 hab) (hv.symm ▸ hba)
  · let K : ℝ := max 1 ((3 / 2 : ℝ) ^ α)
    refine ⟨C * K, mul_pos hC (lt_max_of_lt_left zero_lt_one), fun I hI hpos hlt1 ↦ ?_⟩
    obtain ⟨hab, hsub, hv⟩ := ordConnected_subset_Icc_and_volume_real hI hpos
    set a := sInf I; set b := sSup I; set L := b - a
    have hL_pos : 0 < L := sub_pos.2 hab
    have hL_lt1 : L < 1 := hv ▸ hlt1
    let δ : ℝ := min ((1 - L) / 4) (L / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hsub_Ioo : I ⊆ Ioo (a - δ) (b + δ) :=
      hsub.trans fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlen_eq : (b + δ) - (a - δ) = L + 2 * δ := by ring
    have hlen_lt1 : (b + δ) - (a - δ) < 1 := by linarith [min_le_left ((1 - L) / 4) (L / 4)]
    obtain ⟨hne_top, hlt⟩ := h (a - δ) (b + δ) (by linarith) hlen_lt1
    refine ⟨ne_top_of_le_ne_top hne_top (measure_mono hsub_Ioo), ?_⟩
    have hrpow : (L + 2 * δ) ^ α ≤ K * L ^ α := by
      rcases le_or_gt 0 α with hα | hα
      · have h32 : L + 2 * δ ≤ (3 / 2 : ℝ) * L := by linarith [min_le_right ((1 - L) / 4) (L / 4)]
        exact (Real.rpow_le_rpow (by positivity) h32 hα).trans
          ((Real.mul_rpow (by positivity) hL_pos.le).trans_le
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL_pos.le α)))
      · have hneg : (L + 2 * δ) ^ α ≤ L ^ α := by
          rw [show α = -(-α) by ring, Real.rpow_neg (by positivity), Real.rpow_neg hL_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hL_pos _)
            (Real.rpow_le_rpow hL_pos.le (by linarith) (by linarith))
        exact hneg.trans ((one_mul (L ^ α)).symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL_pos.le α)))
    rw [hv]; rw [hlen_eq] at hlt
    exact (ENNReal.toReal_mono hne_top (measure_mono hsub_Ioo)).trans_lt
      (hlt.trans_le ((mul_le_mul_of_nonneg_left hrpow hC.le).trans_eq (mul_assoc C K _).symm))

/-- For a finite Borel measure `μ` on `ℝ` and `0 ≤ α`, `Measure.IsUniformHolder α μ` is
equivalent to a global non-strict open-interval bound `(μ (Ioo a b)).toReal ≤ C * (b - a) ^ α`
for all `a < b`. -/
theorem isUniformHolder_iff_le_Ioo {α : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hα : 0 ≤ α) :
    IsUniformHolder α μ ↔
      ∃ C > 0, ∀ a b : ℝ, a < b → (μ (Ioo a b)).toReal ≤ C * (b - a) ^ α := by
  rw [isUniformHolder_iff_Ioo]
  refine ⟨fun ⟨C₁, hC₁, h⟩ ↦ ?_, fun ⟨C, hC, h⟩ ↦ ?_⟩
  · let C : ℝ := max C₁ ((μ Set.univ).toReal + 1)
    refine ⟨C, lt_max_of_lt_left hC₁, fun a b hab ↦ ?_⟩
    have hba : 0 < b - a := sub_pos.2 hab
    by_cases hlt1 : b - a < 1
    · exact (h a b hab hlt1).2.le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hba.le α))
    · push Not at hlt1
      have h1 : 1 ≤ (b - a) ^ α := Real.one_le_rpow hlt1 hα
      have hμle : (μ (Ioo a b)).toReal ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (subset_univ _))
      exact (show (μ (Ioo a b)).toReal ≤ ((μ Set.univ).toReal + 1) * 1 by linarith).trans
        ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hba.le α)))
  · refine ⟨C + 1, by linarith, fun a b hab _ ↦ ⟨measure_ne_top μ _, ?_⟩⟩
    linarith [h a b hab, Real.rpow_pos_of_pos (sub_pos.2 hab) α]

/-- The zero measure on `ℝ` is uniformly `α`-Hölder continuous for every exponent `α`. -/
theorem isUniformHolder_zero (α : ℝ) : IsUniformHolder α (0 : Measure ℝ) :=
  ⟨1, zero_lt_one, fun _ _ hpos _ ↦ ⟨by simp, by simpa using Real.rpow_pos_of_pos hpos α⟩⟩

/-- Uniform `α`-Hölder continuity is downward closed under domination of measures `μ ≤ ν`. -/
theorem IsUniformHolder.mono_measure {α : ℝ} {μ ν : Measure ℝ} (hμν : μ ≤ ν)
    (hν : IsUniformHolder α ν) : IsUniformHolder α μ := by
  obtain ⟨C, hC, h⟩ := hν
  refine ⟨C, hC, fun I hI hpos hlt1 ↦ ?_⟩
  obtain ⟨hν_top, hν_lt⟩ := h I hI hpos hlt1
  exact ⟨ne_top_of_le_ne_top hν_top (hμν I), (ENNReal.toReal_mono hν_top (hμν I)).trans_lt hν_lt⟩

/-- Monotonicity of `IsUniformHolder` in the Hölder exponent: if `β ≤ α`, every `UαH` measure on
`ℝ` is also `UβH`. -/
theorem IsUniformHolder.mono {α β : ℝ} {μ : Measure ℝ} (hβα : β ≤ α)
    (hμ : IsUniformHolder α μ) : IsUniformHolder β μ := by
  obtain ⟨C, hC, h⟩ := hμ
  refine ⟨C, hC, fun I hI hpos hlt1 ↦ ?_⟩
  obtain ⟨hne_top, hlt⟩ := h I hI hpos hlt1
  exact ⟨hne_top, hlt.trans_le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hpos hlt1.le hβα) hC.le)⟩

/-- Uniform `α`-Hölder continuity is closed under addition of measures. -/
theorem IsUniformHolder.add {α : ℝ} {μ ν : Measure ℝ} (hμ : IsUniformHolder α μ)
    (hν : IsUniformHolder α ν) : IsUniformHolder α (μ + ν) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hμ; obtain ⟨C₂, hC₂, h₂⟩ := hν
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun I hI hpos hlt1 ↦ ?_⟩
  obtain ⟨ht₁, hl₁⟩ := h₁ I hI hpos hlt1; obtain ⟨ht₂, hl₂⟩ := h₂ I hI hpos hlt1
  refine ⟨by rw [add_apply]; exact ENNReal.add_ne_top.2 ⟨ht₁, ht₂⟩, ?_⟩
  rw [add_apply, ENNReal.toReal_add ht₁ ht₂, add_mul]; exact add_lt_add hl₁ hl₂

/-- Uniform `α`-Hölder continuity is closed under scaling by finite `ℝ≥0∞` constants. -/
theorem IsUniformHolder.smul {α : ℝ} {μ : Measure ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hμ : IsUniformHolder α μ) : IsUniformHolder α (c • μ) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using isUniformHolder_zero α
  · obtain ⟨C, hC, h⟩ := hμ
    have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
    refine ⟨c.toReal * C, mul_pos hcr hC, fun I hI hpos hlt1 ↦ ?_⟩
    obtain ⟨ht, hl⟩ := h I hI hpos hlt1
    refine ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top hc ht, ?_⟩
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, mul_assoc]
    exact mul_lt_mul_of_pos_left hl hcr

/-- Every finite Borel measure on `ℝ` is uniformly `0`-Hölder continuous (`U0H`). -/
theorem isUniformHolder_zero_exp (μ : Measure ℝ) [IsFiniteMeasure μ] : IsUniformHolder 0 μ := by
  refine ⟨(μ Set.univ).toReal + 1, by positivity, fun I _ _ _ ↦ ⟨measure_ne_top μ I, ?_⟩⟩
  rw [Real.rpow_zero, mul_one]
  linarith [ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (subset_univ I))]

/-- For `0 < α`, a Borel measure on `ℝ` charging a singleton `{x}` cannot be uniformly `α`-Hölder
continuous. -/
theorem not_isUniformHolder_of_singleton_ne_zero {α : ℝ} {μ : Measure ℝ} (hα : 0 < α) {x : ℝ}
    (hx : μ {x} ≠ 0) : ¬ IsUniformHolder α μ := by
  intro hμ
  obtain ⟨C, hC, h⟩ := isUniformHolder_iff_Ioo.1 hμ
  obtain ⟨h1_top, -⟩ := h (x - 1 / 4) (x + 1 / 4) (by linarith) (by linarith)
  have hx_top : μ {x} ≠ ⊤ := ne_top_of_le_ne_top h1_top
    (measure_mono (singleton_subset_iff.2 ⟨by linarith, by linarith⟩))
  have hx_pos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hx hx_top
  have hbase : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  have hrpow : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 2)) ^ α) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hα.ne'] using
      (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hbase
  have hlim : Tendsto (fun n : ℕ ↦ C * (1 / (2 : ℝ) ^ (n + 2)) ^ α) atTop (𝓝 0) := by
    simpa [one_div_pow] using hrpow.const_mul C
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hx_pos)).exists
  let r : ℝ := 1 / (2 : ℝ) ^ (n + 3)
  have hr_pos : 0 < r := by positivity
  have hlen : (x + r) - (x - r) = 1 / (2 : ℝ) ^ (n + 2) := by
    dsimp only [r]; rw [pow_succ (2 : ℝ) (n + 2)]; ring
  have hlen_lt1 : (x + r) - (x - r) < 1 := by
    rw [hlen]
    exact (div_lt_one (by positivity)).2 (one_lt_pow₀ (by norm_num) (by omega))
  obtain ⟨htop, hlt⟩ := h (x - r) (x + r) (by linarith) hlen_lt1
  have hle : (μ {x}).toReal ≤ (μ (Ioo (x - r) (x + r))).toReal :=
    ENNReal.toReal_mono htop (measure_mono (singleton_subset_iff.2 ⟨by linarith, by linarith⟩))
  rw [hlen] at hlt; linarith

end UniformHolder

/-! ### `α`-Hausdorff continuous and `α`-Hausdorff singular measures on `ℝ` -/

section HausdorffContinuity

/-- A Borel measure `μ` on `ℝ` is `α`-Hausdorff continuous (`αc`) if `μ Λ = 0` for every Borel
set `Λ ⊆ ℝ` of zero `α`-dimensional Hausdorff measure `μH[α] Λ = 0`. -/
def IsHausdorffContinuous (α : ℝ) (μ : Measure ℝ) : Prop :=
  ∀ Λ : Set ℝ, MeasurableSet Λ → μH[α] Λ = 0 → μ Λ = 0

/-- Definitional equality for `Measure.IsHausdorffContinuous`. -/
theorem isHausdorffContinuous_def (α : ℝ) (μ : Measure ℝ) :
    IsHausdorffContinuous α μ = ∀ Λ : Set ℝ, MeasurableSet Λ → μH[α] Λ = 0 → μ Λ = 0 := (rfl)

/-- Unfolding equivalence for `Measure.IsHausdorffContinuous`. -/
@[grind =] theorem isHausdorffContinuous_iff (α : ℝ) (μ : Measure ℝ) :
    IsHausdorffContinuous α μ ↔ ∀ Λ : Set ℝ, MeasurableSet Λ → μH[α] Λ = 0 → μ Λ = 0 := (Iff.rfl)

/-- A Borel measure `μ` on `ℝ` is `α`-Hausdorff singular (`αs`) if it is supported on a Borel set
`Λ ⊆ ℝ` with `μH[α] Λ = 0`. -/
def IsHausdorffSingular (α : ℝ) (μ : Measure ℝ) : Prop :=
  ∃ Λ : Set ℝ, MeasurableSet Λ ∧ μH[α] Λ = 0 ∧ μ Λᶜ = 0

/-- Definitional equality for `Measure.IsHausdorffSingular`. -/
theorem isHausdorffSingular_def (α : ℝ) (μ : Measure ℝ) :
    IsHausdorffSingular α μ = ∃ Λ : Set ℝ, MeasurableSet Λ ∧ μH[α] Λ = 0 ∧ μ Λᶜ = 0 := (rfl)

/-- Unfolding equivalence for `Measure.IsHausdorffSingular`. -/
@[grind =] theorem isHausdorffSingular_iff (α : ℝ) (μ : Measure ℝ) :
    IsHausdorffSingular α μ ↔ ∃ Λ : Set ℝ, MeasurableSet Λ ∧ μH[α] Λ = 0 ∧ μ Λᶜ = 0 := (Iff.rfl)

/-- `α`-Hausdorff continuity coincides with measure-theoretic absolute continuity `μ ≪ μH[α]`. -/
theorem isHausdorffContinuous_iff_absolutelyContinuous {α : ℝ} {μ : Measure ℝ} :
    IsHausdorffContinuous α μ ↔ μ ≪ μH[α] :=
  ⟨fun h ↦ AbsolutelyContinuous.mk fun s hs h0 ↦ h s hs h0, fun h _ _ h0 ↦ h h0⟩

/-- `α`-Hausdorff singularity coincides with mutual singularity `μ ⟂ₘ μH[α]`. -/
theorem isHausdorffSingular_iff_mutuallySingular {α : ℝ} {μ : Measure ℝ} :
    IsHausdorffSingular α μ ↔ μ ⟂ₘ μH[α] :=
  ⟨fun ⟨Λ, hΛm, hH, hμ⟩ ↦ ⟨Λᶜ, hΛm.compl, hμ, by simpa using hH⟩,
    fun h ↦ ⟨h.nullSetᶜ, h.measurableSet_nullSet.compl, h.measure_compl_nullSet,
      by simp [h.measure_nullSet]⟩⟩

/-- Every Borel measure on `ℝ` is `0`-Hausdorff continuous, since `μH[0] Λ = 0` forces `Λ = ∅`. -/
theorem isHausdorffContinuous_zero (μ : Measure ℝ) : IsHausdorffContinuous 0 μ := by
  intro Λ _ h0
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · exact measure_empty
  · exact absurd (one_le_hausdorffMeasure_zero_of_nonempty hne) (by simp [h0])

/-- `1`-Hausdorff continuity on `ℝ` coincides with absolute continuity relative to Lebesgue measure
`volume`. -/
theorem isHausdorffContinuous_one_iff {μ : Measure ℝ} :
    IsHausdorffContinuous 1 μ ↔ μ ≪ volume := by
  rw [isHausdorffContinuous_iff_absolutelyContinuous, hausdorffMeasure_real]

/-- Monotonicity of `IsHausdorffContinuous` in the Hausdorff exponent: if `α ≤ β`, every `βc`
measure on `ℝ` is also `αc`. -/
theorem IsHausdorffContinuous.mono {α β : ℝ} {μ : Measure ℝ} (hαβ : α ≤ β)
    (hμ : IsHausdorffContinuous β μ) : IsHausdorffContinuous α μ :=
  fun Λ hΛm h0 ↦ hμ Λ hΛm (nonpos_iff_eq_zero.1 ((hausdorffMeasure_mono hαβ Λ).trans_eq h0))

/-- For `0 < α`, every `α`-Hausdorff continuous measure on `ℝ` is atomless. -/
theorem IsHausdorffContinuous.measure_singleton_eq_zero {α : ℝ} {μ : Measure ℝ} (hα : 0 < α)
    (hμ : IsHausdorffContinuous α μ) (x : ℝ) : μ {x} = 0 := by
  have := nullSingletonClass_hausdorff ℝ hα
  exact hμ {x} (measurableSet_singleton x) (measure_singleton x)

/-- Every uniformly `α`-Hölder continuous measure on `ℝ` with `0 ≤ α` is `α`-Hausdorff
continuous. -/
theorem IsUniformHolder.isHausdorffContinuous {α : ℝ} {μ : Measure ℝ} (hα : 0 ≤ α)
    (hμ : IsUniformHolder α μ) : IsHausdorffContinuous α μ := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact isHausdorffContinuous_zero μ
  · obtain ⟨C, hC, hIoo⟩ := isUniformHolder_iff_Ioo.1 hμ
    have hK_pos : 0 < C * (3 : ℝ) ^ α := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) α)
    let K : ℝ≥0∞ := ENNReal.ofReal (C * (3 : ℝ) ^ α)
    have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.2 hK_pos).ne'
    have hK_top : K ≠ ⊤ := ENNReal.ofReal_ne_top
    have hleH : K⁻¹ • μ ≤ μH[α] := by
      refine le_hausdorffMeasure α (K⁻¹ • μ) (ENNReal.ofReal (1 / 4))
        (ENNReal.ofReal_pos.2 (by norm_num)) fun s hs ↦ ?_
      rcases eq_or_ne (ediam s) 0 with hdiam0 | hdiam_ne0
      · rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
        · simp
        · have hs_eq : s = {x₀} := Subset.antisymm
            (fun y hy ↦ edist_le_zero.1 ((edist_le_ediam_of_mem hy hx₀).trans_eq hdiam0))
            (singleton_subset_iff.2 hx₀)
          have hμ0 : μ {x₀} = 0 := by
            by_contra hne
            exact not_isUniformHolder_of_singleton_ne_zero hα_pos hne hμ
          simp [hs_eq, hμ0]
      · have hdiam_top : ediam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
        let d : ℝ := (ediam s).toReal
        have hd_pos : 0 < d := ENNReal.toReal_pos hdiam_ne0 hdiam_top
        have hd_le : d ≤ 1 / 4 := by simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
        rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
        · exact False.elim (hdiam_ne0 ediam_empty)
        have hsub : s ⊆ Ioo (x₀ - 3 / 2 * d) (x₀ + 3 / 2 * d) := fun y hy ↦ by
          have hdist : |y - x₀| ≤ d := by
            rw [← Real.dist_eq, dist_edist]
            exact ENNReal.toReal_mono hdiam_top (edist_le_ediam_of_mem hy hx₀)
          rw [abs_le] at hdist; exact ⟨by linarith, by linarith⟩
        have hlen : (x₀ + 3 / 2 * d) - (x₀ - 3 / 2 * d) = 3 * d := by ring
        obtain ⟨htop, hlt⟩ := hIoo (x₀ - 3 / 2 * d) (x₀ + 3 / 2 * d) (by linarith) (by linarith)
        have h1 : μ s ≤ ENNReal.ofReal (C * (3 * d) ^ α) :=
          (measure_mono hsub).trans ((ENNReal.ofReal_toReal htop).symm.trans_le
            (hlen ▸ ENNReal.ofReal_le_ofReal hlt.le))
        have h2 : ENNReal.ofReal (C * (3 * d) ^ α) = K * ediam s ^ α := by
          rw [Real.mul_rpow (by norm_num) hd_pos.le, ← mul_assoc, ENNReal.ofReal_mul hK_pos.le,
            ← ENNReal.ofReal_rpow_of_pos hd_pos, show ENNReal.ofReal d = ediam s from
              ENNReal.ofReal_toReal hdiam_top]
        simpa [smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hK0 hK_top] using
          mul_le_mul_right (h1.trans_eq h2) K⁻¹
    intro Λ _ h0
    have hmul0 : K⁻¹ * μ Λ = 0 := nonpos_iff_eq_zero.1 ((hleH Λ).trans_eq h0)
    exact (mul_eq_zero.1 hmul0).resolve_left (ENNReal.inv_ne_zero.2 hK_top)

/-- **Variational Hausdorff decomposition of a finite Borel measure on `ℝ`**: for every finite
measure `μ` and exponent `α : ℝ`, there exists a Borel set `Λ₀` with `μH[α] Λ₀ = 0` such that
`μ.restrict Λ₀ᶜ` is `α`-Hausdorff continuous and `μ.restrict Λ₀` is `α`-Hausdorff singular. -/
theorem exists_hausdorff_decomposition (α : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ Λ₀ : Set ℝ, MeasurableSet Λ₀ ∧ μH[α] Λ₀ = 0 ∧
      IsHausdorffContinuous α (μ.restrict Λ₀ᶜ) ∧ IsHausdorffSingular α (μ.restrict Λ₀) := by
  let 𝒩 : Set (Set ℝ) := {Λ : Set ℝ | MeasurableSet Λ ∧ μH[α] Λ = 0}
  let S : Set ℝ := (fun Λ : Set ℝ ↦ (μ Λ).toReal) '' 𝒩
  have hS_ne : S.Nonempty := ⟨(μ ∅).toReal, ∅, ⟨MeasurableSet.empty, measure_empty⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨(μ Set.univ).toReal, by
    rintro _ ⟨Λ, -, rfl⟩
    exact ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (subset_univ Λ))⟩
  let M : ℝ := sSup S
  have hex (n : ℕ) : ∃ Λ ∈ 𝒩, M - 1 / ((n : ℝ) + 1) < (μ Λ).toReal := by
    obtain ⟨_, ⟨Λ, hΛ, rfl⟩, hy⟩ :=
      exists_lt_of_lt_csSup hS_ne (sub_lt_self M (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨Λ, hΛ, hy⟩
  choose Λ hΛ_mem hΛ_gt using hex
  let Λ₀ : Set ℝ := ⋃ n : ℕ, Λ n
  have hΛ₀m : MeasurableSet Λ₀ := MeasurableSet.iUnion fun n ↦ (hΛ_mem n).1
  have hΛ₀H : μH[α] Λ₀ = 0 := measure_iUnion_null fun n ↦ (hΛ_mem n).2
  have hM_le : M ≤ (μ Λ₀).toReal := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    linarith [hΛ_gt n, ENNReal.toReal_mono (measure_ne_top μ Λ₀)
      (measure_mono (subset_iUnion Λ n))]
  have hΛ₀_eq : (μ Λ₀).toReal = M :=
    le_antisymm (le_csSup hS_bdd ⟨Λ₀, ⟨hΛ₀m, hΛ₀H⟩, rfl⟩) hM_le
  refine ⟨Λ₀, hΛ₀m, hΛ₀H, ?_, ⟨Λ₀, hΛ₀m, hΛ₀H, ?_⟩⟩
  · intro B hBm hBH
    rw [restrict_apply hBm]
    have h_union_mem : Λ₀ ∪ B ∩ Λ₀ᶜ ∈ 𝒩 :=
      ⟨hΛ₀m.union (hBm.inter hΛ₀m.compl),
        measure_union_null hΛ₀H (measure_mono_null inter_subset_left hBH)⟩
    have h_union_le : (μ (Λ₀ ∪ B ∩ Λ₀ᶜ)).toReal ≤ M := le_csSup hS_bdd ⟨_, h_union_mem, rfl⟩
    have hdisj : Disjoint Λ₀ (B ∩ Λ₀ᶜ) := disjoint_compl_right.mono_right inter_subset_right
    have h_add : (μ (Λ₀ ∪ B ∩ Λ₀ᶜ)).toReal = (μ Λ₀).toReal + (μ (B ∩ Λ₀ᶜ)).toReal := by
      rw [measure_union hdisj (hBm.inter hΛ₀m.compl),
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    have h0_real : (μ (B ∩ Λ₀ᶜ)).toReal = 0 :=
      le_antisymm (by linarith [h_union_le, h_add, hΛ₀_eq]) ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).1 h0_real |>.resolve_right (measure_ne_top μ _)
  · rw [restrict_apply hΛ₀m.compl, compl_inter_self, measure_empty]

end HausdorffContinuity

/-! ### Rogers–Taylor–Last dyadic truncation theorem -/

section DyadicTruncation

private def dyadicInterval (n : ℕ) (k : ℤ) : Set ℝ :=
  Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)

private lemma measurableSet_dyadicInterval (n : ℕ) (k : ℤ) :
    MeasurableSet (dyadicInterval n k) := measurableSet_Ico

private lemma mem_dyadicInterval_iff {n : ℕ} {k : ℤ} {x : ℝ} :
    x ∈ dyadicInterval n k ↔ ⌊x * (2 : ℝ) ^ n⌋ = k := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [dyadicInterval, mem_Ico, div_le_iff₀ h2, lt_div_iff₀ h2, Int.floor_eq_iff]

private lemma mem_dyadicInterval_floor (n : ℕ) (x : ℝ) :
    x ∈ dyadicInterval n ⌊x * (2 : ℝ) ^ n⌋ := mem_dyadicInterval_iff.2 rfl

private lemma eq_of_mem_dyadicInterval {n : ℕ} {k₁ k₂ : ℤ} {x : ℝ}
    (h₁ : x ∈ dyadicInterval n k₁) (h₂ : x ∈ dyadicInterval n k₂) : k₁ = k₂ :=
  (mem_dyadicInterval_iff.1 h₁).symm.trans (mem_dyadicInterval_iff.1 h₂)

private lemma ediam_dyadicInterval_le (n : ℕ) (k : ℤ) :
    ediam (dyadicInterval n k) ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ n) :=
  (ediam_mono Ico_subset_Icc_self).trans_eq (by rw [Real.ediam_Icc]; congr 1; ring)

private lemma dyadicInterval_subset_of_le {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {k₁ k₂ : ℤ}
    (hne : (dyadicInterval n₁ k₁ ∩ dyadicInterval n₂ k₂).Nonempty) :
    dyadicInterval n₂ k₂ ⊆ dyadicInterval n₁ k₁ := by
  obtain ⟨x₀, hx₁, hx₂⟩ := hne
  let m : ℕ := n₂ - n₁
  have hn₂ : n₂ = n₁ + m := (Nat.add_sub_of_le hle).symm
  have hpow : (2 : ℝ) ^ n₂ = (2 : ℝ) ^ n₁ * (2 : ℝ) ^ m := by rw [hn₂, pow_add]
  have h2n₁ : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2n₂ : (0 : ℝ) < (2 : ℝ) ^ n₂ := by positivity
  obtain ⟨h1l, h1u⟩ := hx₁; obtain ⟨h2l, h2u⟩ := hx₂
  rw [div_le_iff₀ h2n₁] at h1l; rw [lt_div_iff₀ h2n₁] at h1u
  rw [div_le_iff₀ h2n₂] at h2l; rw [lt_div_iff₀ h2n₂] at h2u
  have h1l' : ((k₁ * 2 ^ m : ℤ) : ℝ) < (k₂ + 1 : ℤ) := by
    push_cast
    exact (mul_le_mul_of_nonneg_right h1l h2m.le).trans_lt (by rwa [mul_assoc, ← hpow])
  have h1u' : (k₂ : ℝ) < (((k₁ + 1) * 2 ^ m : ℤ) : ℝ) := by
    push_cast
    exact h2l.trans_lt (by rw [hpow, ← mul_assoc]; exact mul_lt_mul_of_pos_right h1u h2m)
  have hk_low : (k₁ : ℝ) * (2 : ℝ) ^ m ≤ k₂ := by
    have : k₁ * 2 ^ m < k₂ + 1 := by exact_mod_cast h1l'
    exact_mod_cast (by omega : k₁ * 2 ^ m ≤ k₂)
  have hk_high : (k₂ : ℝ) + 1 ≤ ((k₁ + 1) * (2 : ℝ) ^ m) := by
    have : k₂ < (k₁ + 1) * 2 ^ m := by exact_mod_cast h1u'
    exact_mod_cast (by omega : k₂ + 1 ≤ (k₁ + 1) * 2 ^ m)
  intro y ⟨hyl, hyu⟩
  rw [div_le_iff₀ h2n₂] at hyl; rw [lt_div_iff₀ h2n₂] at hyu
  rw [dyadicInterval, mem_Ico, div_le_iff₀ h2n₁, lt_div_iff₀ h2n₁]
  exact ⟨le_of_mul_le_mul_right (hk_low.trans (hyl.trans_eq (by rw [hpow, mul_assoc]))) h2m,
    lt_of_mul_lt_mul_right ((by rw [hpow, mul_assoc] :
      y * (2 : ℝ) ^ n₁ * (2 : ℝ) ^ m = y * (2 : ℝ) ^ n₂).trans_lt (hyu.trans_le hk_high)) h2m.le⟩

private def dyadicGoodSet (μ : Measure ℝ) (α : ℝ) (M : ℕ) : Set ℝ :=
  {x : ℝ | ∀ n : ℕ,
    (μ (dyadicInterval n ⌊x * (2 : ℝ) ^ n⌋)).toReal ≤ (M : ℝ) * (1 / (2 : ℝ) ^ n) ^ α}

private lemma measurableSet_dyadicGoodSet (μ : Measure ℝ) (α : ℝ) (M : ℕ) :
    MeasurableSet (dyadicGoodSet μ α M) := by
  have heq : dyadicGoodSet μ α M =
      ⋂ n : ℕ, ⋃ (k : ℤ)
        (_ : (μ (dyadicInterval n k)).toReal ≤ (M : ℝ) * (1 / (2 : ℝ) ^ n) ^ α),
          dyadicInterval n k := by
    ext x; simp only [dyadicGoodSet, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    exact forall_congr' fun n ↦ ⟨fun h ↦ ⟨⌊x * (2 : ℝ) ^ n⌋, h, mem_dyadicInterval_floor n x⟩,
      fun ⟨k, hk, hx⟩ ↦ by rwa [mem_dyadicInterval_iff.1 hx]⟩
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_dyadicInterval n k

private lemma dyadicGoodSet_mono (μ : Measure ℝ) (α : ℝ) {M₁ M₂ : ℕ} (hle : M₁ ≤ M₂) :
    dyadicGoodSet μ α M₁ ⊆ dyadicGoodSet μ α M₂ :=
  fun _ hx n ↦ (hx n).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity))

private def isMaxBadDyadic (μ : Measure ℝ) (α : ℝ) (M N : ℕ) (p : ℕ × ℤ) : Prop :=
  N ≤ p.1 ∧
  (M : ℝ) * (1 / (2 : ℝ) ^ p.1) ^ α < (μ (dyadicInterval p.1 p.2)).toReal ∧
  ∀ m : ℕ, N ≤ m → m < p.1 → ∀ j : ℤ,
    dyadicInterval p.1 p.2 ⊆ dyadicInterval m j →
    (μ (dyadicInterval m j)).toReal ≤ (M : ℝ) * (1 / (2 : ℝ) ^ m) ^ α

private lemma pairwise_disjoint_isMaxBadDyadic (μ : Measure ℝ) (α : ℝ) (M N : ℕ) :
    Pairwise fun i j : {p : ℕ × ℤ // isMaxBadDyadic μ α M N p} ↦
      Disjoint (dyadicInterval i.1.1 i.1.2) (dyadicInterval j.1.1 j.1.2) := by
  intro i j hij
  by_contra hnot
  rw [not_disjoint_iff_nonempty_inter] at hnot
  rcases lt_trichotomy i.1.1 j.1.1 with hlt | heq | hgt
  · linarith [i.2.2.1, j.2.2.2 i.1.1 i.2.1 hlt i.1.2 (dyadicInterval_subset_of_le hlt.le hnot)]
  · obtain ⟨x, hxi, hxj⟩ := hnot; rw [heq] at hxi
    exact hij (Subtype.ext (Prod.ext heq (eq_of_mem_dyadicInterval hxi hxj)))
  · linarith [j.2.2.1, i.2.2.2 j.1.1 j.2.1 hgt j.1.2
      (dyadicInterval_subset_of_le hgt.le (inter_comm _ _ ▸ hnot))]

private lemma hausdorffMeasure_compl_iUnion_dyadicGoodSet_eq_zero (μ : Measure ℝ)
    [IsFiniteMeasure μ] {α : ℝ} (hα : 0 < α) :
    μH[α] (⋃ m : ℕ, dyadicGoodSet μ α (m + 1))ᶜ = 0 := by
  set A : Set ℝ := (⋃ m : ℕ, dyadicGoodSet μ α (m + 1))ᶜ
  have hle_div (M : ℕ) (hM : 1 ≤ M) : μH[α] A ≤ μ Set.univ / (M : ℝ≥0∞) := by
    let ι : ℕ → Type := fun N ↦ {p : ℕ × ℤ // isMaxBadDyadic μ α M N p}
    let t : ∀ N : ℕ, ι N → Set ℝ := fun _ i ↦ dyadicInterval i.1.1 i.1.2
    let r : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (1 / (2 : ℝ) ^ N)
    have hr : Tendsto r atTop (𝓝 0) := by
      simpa [r, one_div_pow] using ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have ht : ∀ᶠ N in atTop, ∀ i : ι N, ediam (t N i) ≤ r N :=
      Eventually.of_forall fun _ i ↦ (ediam_dyadicInterval_le i.1.1 i.1.2).trans <|
        ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) i.2.1))
    have hcov : ∀ᶠ N in atTop, A ⊆ ⋃ i : ι N, t N i := by
      refine Eventually.of_forall fun N x hx ↦ ?_
      classical
      have hex : ∃ n : ℕ, N ≤ n ∧
          (M : ℝ) * (1 / (2 : ℝ) ^ n) ^ α < (μ (dyadicInterval n ⌊x * (2 : ℝ) ^ n⌋)).toReal := by
        let rN : ℝ := (1 / (2 : ℝ) ^ N) ^ α
        have hrN_pos : 0 < rN := by positivity
        obtain ⟨K, hK⟩ := exists_nat_gt ((μ Set.univ).toReal / rN)
        let m : ℕ := max M K
        have hnot : x ∉ dyadicGoodSet μ α (m + 1) := fun hmem ↦ hx (mem_iUnion.2 ⟨m, hmem⟩)
        simp only [dyadicGoodSet, mem_ofPred_eq] at hnot; push Not at hnot
        obtain ⟨n, hn⟩ := hnot
        have hN_le : N ≤ n := by
          by_contra! hlt
          have h1 : rN ≤ (1 / (2 : ℝ) ^ n) ^ α := Real.rpow_le_rpow (by positivity)
            (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hlt.le))
            hα.le
          have h2 : (μ Set.univ).toReal < ((m + 1 : ℕ) : ℝ) * rN :=
            (div_lt_iff₀ hrN_pos).1 (hK.trans
              (by exact_mod_cast Nat.lt_succ_of_le (le_max_right M K)))
          have h3 : (μ (dyadicInterval n ⌊x * (2 : ℝ) ^ n⌋)).toReal ≤ (μ Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (subset_univ _))
          linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]
        refine ⟨n, hN_le, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) hn⟩
        exact_mod_cast (le_max_left M K).trans (Nat.le_succ m)
      let n₀ : ℕ := Nat.find hex
      obtain ⟨hN₀, hbad₀⟩ := Nat.find_spec hex
      let p₀ : ℕ × ℤ := (n₀, ⌊x * (2 : ℝ) ^ n₀⌋)
      have hp₀ : isMaxBadDyadic μ α M N p₀ := ⟨hN₀, hbad₀, fun m hNm hmn₀ j hsub ↦ by
        have hj : ⌊x * (2 : ℝ) ^ m⌋ = j :=
          mem_dyadicInterval_iff.1 (hsub (mem_dyadicInterval_floor n₀ x))
        have hmin := Nat.find_min hex hmn₀
        rw [hj] at hmin; push Not at hmin; exact hmin hNm⟩
      exact mem_iUnion.2 ⟨⟨p₀, hp₀⟩, mem_dyadicInterval_floor n₀ x⟩
    have hsum (N : ℕ) : (∑' i : ι N, ediam (t N i) ^ α) ≤ μ Set.univ / (M : ℝ≥0∞) := by
      have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hM)
      have hM_top : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
      rw [ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hM_top), mul_comm,
        ← ENNReal.tsum_mul_left]
      have hterm (i : ι N) : (M : ℝ≥0∞) * ediam (t N i) ^ α ≤ μ (t N i) := by
        calc (M : ℝ≥0∞) * ediam (t N i) ^ α
            ≤ (M : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ i.1.1) ^ α := by
              gcongr; exact ediam_dyadicInterval_le i.1.1 i.1.2
          _ = ENNReal.ofReal ((M : ℝ) * (1 / (2 : ℝ) ^ i.1.1) ^ α) := by
              rw [ENNReal.ofReal_rpow_of_pos (by positivity),
                ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
          _ ≤ ENNReal.ofReal (μ (t N i)).toReal := ENNReal.ofReal_le_ofReal i.2.2.1.le
          _ = μ (t N i) := ENNReal.ofReal_toReal (measure_ne_top μ _)
      exact (tsum_le_tsum hterm).trans
        ((measure_iUnion (pairwise_disjoint_isMaxBadDyadic μ α M N)
          fun i ↦ measurableSet_dyadicInterval i.1.1 i.1.2).symm.trans_le
            (measure_mono (subset_univ _)))
    exact (hausdorffMeasure_le_liminf_tsum α A r hr t ht hcov).trans
      ((liminf_le_liminf (Eventually.of_forall hsum)).trans_eq (liminf_const _))
  have hlim0 : Tendsto (fun m : ℕ ↦ μ Set.univ / ((m + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [div_eq_mul_inv, mul_zero] using
      ENNReal.Tendsto.const_mul hinv (Or.inr (measure_ne_top μ Set.univ))
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto hlim0
    (Eventually.of_forall fun m ↦ hle_div (m + 1) (Nat.succ_pos m)))

private lemma isUniformHolder_restrict_dyadicGoodSet (μ : Measure ℝ) [IsFiniteMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) :
    ∀ M : ℕ, IsUniformHolder α (μ.restrict (dyadicGoodSet μ α M)) := by
  intro M
  set E := dyadicGoodSet μ α M
  rw [isUniformHolder_iff_Ioo]
  refine ⟨3 * (M : ℝ) + 1, by positivity, fun a b hab hba1 ↦ ⟨measure_ne_top _ _, ?_⟩⟩
  classical
  have hba_pos : 0 < b - a := sub_pos.2 hab
  have hex : ∃ n : ℕ, 1 / (2 : ℝ) ^ (n + 1) ≤ b - a := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hba_pos)).exists
    exact ⟨n, by simpa only [one_div_pow] using hn.le⟩
  let n₀ : ℕ := Nat.find hex
  have hn₀_low : 1 / (2 : ℝ) ^ (n₀ + 1) ≤ b - a := Nat.find_spec hex
  have hn₀_high : b - a < 1 / (2 : ℝ) ^ n₀ := by
    rcases eq_or_ne n₀ 0 with hn0 | hn0
    · simpa [hn0] using hba1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hmin := Nat.find_min hex (hm ▸ Nat.lt_succ_self m)
      push Not at hmin; simpa [hm] using hmin
  let k₀ : ℤ := ⌊a * (2 : ℝ) ^ (n₀ + 1)⌋
  have hcov : Ioo a b ⊆ dyadicInterval (n₀ + 1) k₀ ∪
      dyadicInterval (n₀ + 1) (k₀ + 1) ∪ dyadicInterval (n₀ + 1) (k₀ + 2) := by
    intro x hx
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (n₀ + 1) := by positivity
    let kx : ℤ := ⌊x * (2 : ℝ) ^ (n₀ + 1)⌋
    have hxk : x ∈ dyadicInterval (n₀ + 1) kx := mem_dyadicInterval_floor (n₀ + 1) x
    have hkl : k₀ ≤ kx := Int.floor_mono (mul_le_mul_of_nonneg_right hx.1.le h2.le)
    have hku : kx < k₀ + 3 := by
      rw [Int.floor_lt]
      have hlen2 : b - a < 2 / (2 : ℝ) ^ (n₀ + 1) :=
        hn₀_high.trans_eq (by rw [pow_succ]; field_simp)
      have hxb : x * (2 : ℝ) ^ (n₀ + 1) < a * (2 : ℝ) ^ (n₀ + 1) + 2 :=
        (mul_lt_mul_of_pos_right (by linarith [hx.2] : x < a + 2 / (2 : ℝ) ^ (n₀ + 1)) h2).trans_eq
          (by field_simp [h2.ne'])
      have hak : a * (2 : ℝ) ^ (n₀ + 1) < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
      push_cast; linarith
    rcases (by omega : kx = k₀ ∨ kx = k₀ + 1 ∨ kx = k₀ + 2) with h0 | h1 | h2'
    · exact Or.inl (Or.inl (h0 ▸ hxk))
    · exact Or.inl (Or.inr (h1 ▸ hxk))
    · exact Or.inr (h2' ▸ hxk)
  have hcell (k : ℤ) : ((μ.restrict E) (dyadicInterval (n₀ + 1) k)).toReal ≤
      (M : ℝ) * (b - a) ^ α := by
    rw [restrict_apply (measurableSet_dyadicInterval (n₀ + 1) k)]
    rcases (dyadicInterval (n₀ + 1) k ∩ E).eq_empty_or_nonempty with hemp | ⟨x, hxD, hxE⟩
    · rw [hemp]; simp only [measure_empty, ENNReal.toReal_zero]
      exact mul_nonneg (Nat.cast_nonneg M) (Real.rpow_nonneg hba_pos.le α)
    · have hk : ⌊x * (2 : ℝ) ^ (n₀ + 1)⌋ = k := mem_dyadicInterval_iff.1 hxD
      exact ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono inter_subset_left)).trans
        (hk ▸ hxE (n₀ + 1))).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn₀_low hα)
            (Nat.cast_nonneg M))
  let ν := μ.restrict E
  have hsub_meas : ν (Ioo a b) ≤
      ν (dyadicInterval (n₀ + 1) k₀) + ν (dyadicInterval (n₀ + 1) (k₀ + 1)) +
        ν (dyadicInterval (n₀ + 1) (k₀ + 2)) :=
    (measure_mono hcov).trans ((measure_union_le _ _).trans
      (add_le_add_left (measure_union_le _ _) _))
  have htop12 : ν (dyadicInterval (n₀ + 1) k₀) + ν (dyadicInterval (n₀ + 1) (k₀ + 1)) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have htop123 : ν (dyadicInterval (n₀ + 1) k₀) + ν (dyadicInterval (n₀ + 1) (k₀ + 1)) +
      ν (dyadicInterval (n₀ + 1) (k₀ + 2)) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨htop12, measure_ne_top _ _⟩
  have hreal_le : (ν (Ioo a b)).toReal ≤
      (ν (dyadicInterval (n₀ + 1) k₀)).toReal + (ν (dyadicInterval (n₀ + 1) (k₀ + 1))).toReal +
        (ν (dyadicInterval (n₀ + 1) (k₀ + 2))).toReal := by
    refine (ENNReal.toReal_mono htop123 hsub_meas).trans_eq ?_
    rw [ENNReal.toReal_add htop12 (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  linarith [hcell k₀, hcell (k₀ + 1), hcell (k₀ + 2), Real.rpow_pos_of_pos hba_pos α]

/-- **Rogers–Taylor–Last dyadic truncation theorem**: if `μ` is a finite `α`-Hausdorff continuous
Borel measure on `ℝ` with `α ∈ [0, 1]`, then for every `ε > 0` there exists a Borel set `E ⊆ ℝ`
such that `(μ Eᶜ).toReal < ε` and `μ.restrict E` is uniformly `α`-Hölder continuous. -/
theorem exists_restrict_isUniformHolder_of_isHausdorffContinuous {α : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hα : α ∈ Icc 0 1) (hμ : IsHausdorffContinuous α μ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ E : Set ℝ, MeasurableSet E ∧ (μ Eᶜ).toReal < ε ∧ IsUniformHolder α (μ.restrict E) := by
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · refine ⟨Set.univ, MeasurableSet.univ, by simpa using hε, ?_⟩
    rw [restrict_univ]; exact isUniformHolder_zero_exp μ
  · let F : ℕ → Set ℝ := fun m ↦ (dyadicGoodSet μ α (m + 1))ᶜ
    have hFm (m : ℕ) : MeasurableSet (F m) := (measurableSet_dyadicGoodSet μ α (m + 1)).compl
    have hF_anti : Antitone F := fun m₁ m₂ hle ↦
      compl_subset_compl.2 (dyadicGoodSet_mono μ α (Nat.add_le_add_right hle 1))
    have hμA : μ (⋂ m : ℕ, F m) = 0 := by
      refine hμ _ (MeasurableSet.iInter hFm) ?_
      rw [(compl_iUnion _).symm]
      exact hausdorffMeasure_compl_iUnion_dyadicGoodSet_eq_zero μ hα_pos
    have htend : Tendsto (fun m : ℕ ↦ μ (F m)) atTop (𝓝 0) :=
      hμA ▸ tendsto_measure_iInter_atTop (fun m ↦ (hFm m).nullMeasurableSet) hF_anti
        ⟨0, measure_ne_top μ _⟩
    have htend_real : Tendsto (fun m : ℕ ↦ (μ (F m)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    obtain ⟨m, hm⟩ := (htend_real.eventually (gt_mem_nhds hε)).exists
    exact ⟨dyadicGoodSet μ α (m + 1), measurableSet_dyadicGoodSet μ α (m + 1), hm,
      isUniformHolder_restrict_dyadicGoodSet μ hα_pos.le (m + 1)⟩

end DyadicTruncation

end PaperLib.MeasureTheory.Measure

/-! ### Hausdorff spectral subspaces, orthogonal splitting, and Last's closure theorem -/

namespace PaperLib.ProjValMeasure

open TauCeti
open TauCeti.ProjValMeasure
open PaperLib.MeasureTheory.Measure

section HausdorffSubspaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma diag_smul_eq (P : ProjValMeasure ℝ H) (c : ℂ) (ψ : H) :
    P.diag (c • ψ) = (‖c‖ₑ ^ 2) • P.diag ψ := by
  ext B hB
  rw [← P.enorm_sq_proj_apply B hB (c • ψ), map_smul, eNorm_smul, mul_pow,
    P.enorm_sq_proj_apply B hB ψ, smul_apply, smul_eq_mul]

private lemma diag_add_le_two_smul (P : ProjValMeasure ℝ H) (ψ φ : H) :
    P.diag (ψ + φ) ≤ (2 : ℝ≥0∞) • P.diag ψ + (2 : ℝ≥0∞) • P.diag φ := by
  rw [Measure.le_iff]; intro B hB
  have hnorm_sq : ‖P.proj B hB (ψ + φ)‖ ^ 2 ≤
      2 * ‖P.proj B hB ψ‖ ^ 2 + 2 * ‖P.proj B hB φ‖ ^ 2 := by
    have htri : ‖P.proj B hB (ψ + φ)‖ ≤ ‖P.proj B hB ψ‖ + ‖P.proj B hB φ‖ := by
      rw [map_add]; exact norm_add_le _ _
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖P.proj B hB ψ‖ - ‖P.proj B hB φ‖)]
  rw [P.norm_sq_proj_apply B hB (ψ + φ), P.norm_sq_proj_apply B hB ψ,
    P.norm_sq_proj_apply B hB φ] at hnorm_sq
  have h1 : P.diag (ψ + φ) B = ENNReal.ofReal (P.diag (ψ + φ) B).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have h2 : ((2 : ℝ≥0∞) • P.diag ψ + (2 : ℝ≥0∞) • P.diag φ) B =
      ENNReal.ofReal (2 * (P.diag ψ B).toReal + 2 * (P.diag φ B).toReal) := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [h1, h2]; exact ENNReal.ofReal_le_ofReal hnorm_sq

/-- The `α`-Hausdorff continuous spectral subspace `ℋ_{αc}(P)` of a Borel projection-valued
measure `P` on `ℝ`. -/
def hausdorffContinuousSubspace (P : ProjValMeasure ℝ H) (α : ℝ) : Submodule ℂ H where
  carrier := {ψ : H | IsHausdorffContinuous α (P.diag ψ)}
  zero_mem' Λ _ _ := by simp
  add_mem' {ψ φ} hψ hφ Λ hΛm hΛ0 := by
    rw [P.diag_apply_eq_zero_iff hΛm, map_add,
      (P.diag_apply_eq_zero_iff hΛm ψ).1 (hψ Λ hΛm hΛ0),
      (P.diag_apply_eq_zero_iff hΛm φ).1 (hφ Λ hΛm hΛ0), add_zero]
  smul_mem' c {ψ} hψ Λ hΛm hΛ0 := by
    rw [P.diag_apply_eq_zero_iff hΛm, map_smul,
      (P.diag_apply_eq_zero_iff hΛm ψ).1 (hψ Λ hΛm hΛ0), smul_zero]

/-- Carrier set of `hausdorffContinuousSubspace P α`. -/
theorem hausdorffContinuousSubspace_def (P : ProjValMeasure ℝ H) (α : ℝ) :
    (hausdorffContinuousSubspace P α : Set H) =
      {ψ : H | IsHausdorffContinuous α (P.diag ψ)} := (rfl)

/-- Membership criterion for `hausdorffContinuousSubspace P α`. -/
@[simp, grind =] theorem mem_hausdorffContinuousSubspace_iff (P : ProjValMeasure ℝ H) (α : ℝ)
    (ψ : H) : ψ ∈ hausdorffContinuousSubspace P α ↔ IsHausdorffContinuous α (P.diag ψ) :=
  (Iff.rfl)

/-- The `α`-Hausdorff singular spectral subspace `ℋ_{αs}(P)` of a Borel projection-valued
measure `P` on `ℝ`. -/
def hausdorffSingularSubspace (P : ProjValMeasure ℝ H) (α : ℝ) : Submodule ℂ H where
  carrier := {ψ : H | IsHausdorffSingular α (P.diag ψ)}
  zero_mem' := ⟨∅, MeasurableSet.empty, measure_empty, by simp⟩
  add_mem' {ψ φ} hψ hφ := by
    obtain ⟨Λ₁, h1m, h1H, h1μ⟩ := hψ; obtain ⟨Λ₂, h2m, h2H, h2μ⟩ := hφ
    refine ⟨Λ₁ ∪ Λ₂, h1m.union h2m, measure_union_null h1H h2H, ?_⟩
    have hc1 : P.diag ψ (Λ₁ ∪ Λ₂)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 subset_union_left) h1μ
    have hc2 : P.diag φ (Λ₁ ∪ Λ₂)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 subset_union_right) h2μ
    rw [P.diag_apply_eq_zero_iff (h1m.union h2m).compl, map_add,
      (P.diag_apply_eq_zero_iff (h1m.union h2m).compl ψ).1 hc1,
      (P.diag_apply_eq_zero_iff (h1m.union h2m).compl φ).1 hc2, add_zero]
  smul_mem' c {ψ} hψ := by
    obtain ⟨Λ, hΛm, hΛH, hΛμ⟩ := hψ
    refine ⟨Λ, hΛm, hΛH, ?_⟩
    rw [P.diag_apply_eq_zero_iff hΛm.compl, map_smul,
      (P.diag_apply_eq_zero_iff hΛm.compl ψ).1 hΛμ, smul_zero]

/-- Carrier set of `hausdorffSingularSubspace P α`. -/
theorem hausdorffSingularSubspace_def (P : ProjValMeasure ℝ H) (α : ℝ) :
    (hausdorffSingularSubspace P α : Set H) =
      {ψ : H | IsHausdorffSingular α (P.diag ψ)} := (rfl)

/-- Membership criterion for `hausdorffSingularSubspace P α`. -/
@[simp, grind =] theorem mem_hausdorffSingularSubspace_iff (P : ProjValMeasure ℝ H) (α : ℝ)
    (ψ : H) : ψ ∈ hausdorffSingularSubspace P α ↔ IsHausdorffSingular α (P.diag ψ) := (Iff.rfl)

/-- The uniformly `α`-Hölder continuous spectral subspace `ℋ_{uH}(P; α)` of a Borel
projection-valued measure `P` on `ℝ`. -/
def uniformHolderSubspace (P : ProjValMeasure ℝ H) (α : ℝ) : Submodule ℂ H where
  carrier := {ψ : H | IsUniformHolder α (P.diag ψ)}
  zero_mem' := by rw [Set.mem_ofPred_eq, P.diag_zero]; exact isUniformHolder_zero α
  add_mem' {ψ φ} hψ hφ :=
    ((hψ.smul (by simp)).add (hφ.smul (by simp))).mono_measure (diag_add_le_two_smul P ψ φ)
  smul_mem' c {ψ} hψ := by
    rw [Set.mem_ofPred_eq, diag_smul_eq P c ψ]
    exact hψ.smul (ENNReal.pow_ne_top eNorm_ne_top)

/-- Carrier set of `uniformHolderSubspace P α`. -/
theorem uniformHolderSubspace_def (P : ProjValMeasure ℝ H) (α : ℝ) :
    (uniformHolderSubspace P α : Set H) = {ψ : H | IsUniformHolder α (P.diag ψ)} := (rfl)

/-- Membership criterion for `uniformHolderSubspace P α`. -/
@[simp, grind =] theorem mem_uniformHolderSubspace_iff (P : ProjValMeasure ℝ H) (α : ℝ) (ψ : H) :
    ψ ∈ uniformHolderSubspace P α ↔ IsUniformHolder α (P.diag ψ) := (Iff.rfl)

/-- A Borel projection-valued measure `P` on `ℝ` is purely `α`-Hausdorff continuous if every
diagonal scalar measure `P.diag ψ` is `α`-Hausdorff continuous. -/
def IsPurelyHausdorffContinuous (P : ProjValMeasure ℝ H) (α : ℝ) : Prop :=
  ∀ ψ : H, IsHausdorffContinuous α (P.diag ψ)

/-- Definitional equality for `IsPurelyHausdorffContinuous P α`. -/
theorem isPurelyHausdorffContinuous_def (P : ProjValMeasure ℝ H) (α : ℝ) :
    IsPurelyHausdorffContinuous P α = ∀ ψ : H, IsHausdorffContinuous α (P.diag ψ) := (rfl)

/-- Unfolding equivalence for `IsPurelyHausdorffContinuous P α`. -/
@[grind =] theorem isPurelyHausdorffContinuous_iff (P : ProjValMeasure ℝ H) (α : ℝ) :
    IsPurelyHausdorffContinuous P α ↔ ∀ ψ : H, IsHausdorffContinuous α (P.diag ψ) := (Iff.rfl)

/-- `P` is purely `α`-Hausdorff continuous if and only if
`hausdorffContinuousSubspace P α = ⊤`. -/
theorem isPurelyHausdorffContinuous_iff_subspace_eq_top (P : ProjValMeasure ℝ H) (α : ℝ) :
    IsPurelyHausdorffContinuous P α ↔ hausdorffContinuousSubspace P α = ⊤ := by
  rw [eq_top_iff]; exact ⟨fun h ψ _ ↦ h ψ, fun h ψ ↦ h Submodule.mem_top⟩

/-! ### Closedness, orthogonal decomposition, projections, and Borel calculus invariance -/

/-- The `α`-Hausdorff continuous spectral subspace `hausdorffContinuousSubspace P α` is closed. -/
instance instIsClosedHausdorffContinuousSubspace (P : ProjValMeasure ℝ H) (α : ℝ) :
    IsClosed (hausdorffContinuousSubspace P α : Set H) := by
  have hset : (hausdorffContinuousSubspace P α : Set H) =
      ⋂ (Λ : Set ℝ) (hΛ : MeasurableSet Λ) (_ : μH[α] Λ = 0), ((P.proj Λ hΛ).ker : Set H) := by
    ext ψ
    simp only [SetLike.mem_coe, mem_hausdorffContinuousSubspace_iff,
      isHausdorffContinuous_iff, mem_iInter, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    exact forall_congr' fun Λ ↦ ⟨fun h hΛ h0 ↦ (P.diag_apply_eq_zero_iff hΛ ψ).1 (h hΛ h0),
      fun h hΛ h0 ↦ (P.diag_apply_eq_zero_iff hΛ ψ).2 (h hΛ h0)⟩
  rw [hset]
  exact isClosed_iInter fun Λ ↦ isClosed_iInter fun hΛ ↦ isClosed_iInter fun _ ↦
    (P.proj Λ hΛ).isClosed_ker

/-- The `α`-Hausdorff singular spectral subspace `hausdorffSingularSubspace P α` is closed. -/
instance instIsClosedHausdorffSingularSubspace (P : ProjValMeasure ℝ H) (α : ℝ) :
    IsClosed (hausdorffSingularSubspace P α : Set H) := by
  refine IsSeqClosed.isClosed fun u ψ hu hlim ↦ ?_
  choose Λ hΛm hΛH hΛμ using hu
  let S : Set ℝ := ⋃ n : ℕ, Λ n
  have hSm : MeasurableSet S := MeasurableSet.iUnion hΛm
  have hu0 (n : ℕ) : P.proj Sᶜ hSm.compl (u n) = 0 :=
    (P.diag_apply_eq_zero_iff hSm.compl (u n)).1
      (measure_mono_null (compl_subset_compl.2 (subset_iUnion Λ n)) (hΛμ n))
  have hψ0 : P.proj Sᶜ hSm.compl ψ = 0 :=
    tendsto_nhds_unique (((P.proj Sᶜ hSm.compl).continuous.tendsto ψ).comp hlim)
      (by simp [Function.comp_def, hu0])
  exact ⟨S, hSm, measure_iUnion_null hΛH, (P.diag_apply_eq_zero_iff hSm.compl ψ).2 hψ0⟩

private lemma hausdorffSingularSubspace_le_orthogonal (P : ProjValMeasure ℝ H) (α : ℝ) :
    hausdorffSingularSubspace P α ≤ (hausdorffContinuousSubspace P α)ᗮ := by
  intro η hη; rw [Submodule.mem_orthogonal]; intro φ hφ
  obtain ⟨Λ, hΛm, hΛH, hηc⟩ := hη
  have hηΛ : P.proj Λ hΛm η = η := (P.proj_apply_eq_self_iff_diag_compl_eq_zero hΛm η).2 hηc
  have hφΛ : P.proj Λ hΛm φ = 0 := (P.diag_apply_eq_zero_iff hΛm φ).1 (hφ Λ hΛm hΛH)
  calc ⟪φ, η⟫_ℂ = ⟪φ, P.proj Λ hΛm η⟫_ℂ := by rw [hηΛ]
    _ = ⟪P.proj Λ hΛm φ, η⟫_ℂ := ((P.isSelfAdjoint_proj Λ hΛm).isSymmetric φ η).symm
    _ = 0 := by rw [hφΛ, inner_zero_left]

/-- The `α`-Hausdorff singular subspace is the orthogonal complement of the `α`-Hausdorff
continuous subspace: `ℋ_{αs}(P) = ℋ_{αc}(P)ᗮ`. -/
theorem hausdorffSingularSubspace_eq_orthogonal (P : ProjValMeasure ℝ H) (α : ℝ) :
    hausdorffSingularSubspace P α = (hausdorffContinuousSubspace P α)ᗮ := by
  refine le_antisymm (hausdorffSingularSubspace_le_orthogonal P α) fun ψ hψ ↦ ?_
  obtain ⟨Λ₀, hΛ₀m, hΛ₀H, hac, hsing⟩ := exists_hausdorff_decomposition α (P.diag ψ)
  let ψ_ac : H := P.proj Λ₀ᶜ hΛ₀m.compl ψ
  let ψ_s : H := P.proj Λ₀ hΛ₀m ψ
  have hsum : ψ_ac + ψ_s = ψ := by
    simp only [ψ_ac, ψ_s, P.proj_compl Λ₀ hΛ₀m, sub_apply, ContinuousLinearMap.id_apply,
      sub_add_cancel]
  have hac_mem : ψ_ac ∈ hausdorffContinuousSubspace P α := by
    rw [mem_hausdorffContinuousSubspace_iff, P.diag_proj hΛ₀m.compl]; exact hac
  have hs_mem : ψ_s ∈ hausdorffSingularSubspace P α := by
    rw [mem_hausdorffSingularSubspace_iff, P.diag_proj hΛ₀m]; exact hsing
  have hac_orth : ψ_ac ∈ (hausdorffContinuousSubspace P α)ᗮ := by
    rw [eq_sub_of_add_eq hsum]
    exact (hausdorffContinuousSubspace P α)ᗮ.sub_mem hψ
      (hausdorffSingularSubspace_le_orthogonal P α hs_mem)
  have hac_zero : ψ_ac = 0 :=
    Submodule.disjoint_def.1 (hausdorffContinuousSubspace P α).orthogonal_disjoint ψ_ac
      hac_mem hac_orth
  rw [← hsum, hac_zero, zero_add]; exact hs_mem

/-- The orthogonal complement of `hausdorffSingularSubspace P α` is
`hausdorffContinuousSubspace P α`. -/
theorem orthogonal_hausdorffSingularSubspace (P : ProjValMeasure ℝ H) (α : ℝ) :
    (hausdorffSingularSubspace P α)ᗮ = hausdorffContinuousSubspace P α := by
  rw [hausdorffSingularSubspace_eq_orthogonal P α, Submodule.orthogonal_orthogonal]

/-- `hausdorffContinuousSubspace P α` and `hausdorffSingularSubspace P α` are complementary
subspaces of `H`. -/
theorem isCompl_hausdorffSubspaces (P : ProjValMeasure ℝ H) (α : ℝ) :
    IsCompl (hausdorffContinuousSubspace P α) (hausdorffSingularSubspace P α) := by
  rw [hausdorffSingularSubspace_eq_orthogonal P α]
  exact (hausdorffContinuousSubspace P α).isCompl_orthogonal

/-- `hausdorffContinuousSubspace P α` and `hausdorffSingularSubspace P α` span `H`. -/
theorem sup_hausdorffSubspaces_eq_top (P : ProjValMeasure ℝ H) (α : ℝ) :
    hausdorffContinuousSubspace P α ⊔ hausdorffSingularSubspace P α = ⊤ :=
  (isCompl_hausdorffSubspaces P α).sup_eq_top

/-- Orthogonal projection onto `hausdorffContinuousSubspace P α`. -/
def hausdorffContinuousProjection (P : ProjValMeasure ℝ H) (α : ℝ) : H →L[ℂ] H :=
  (hausdorffContinuousSubspace P α).starProjection

/-- Definitional equality for `hausdorffContinuousProjection P α`. -/
theorem hausdorffContinuousProjection_def (P : ProjValMeasure ℝ H) (α : ℝ) :
    hausdorffContinuousProjection P α = (hausdorffContinuousSubspace P α).starProjection := (rfl)

/-- For every `ψ : H`,
`hausdorffContinuousProjection P α ψ ∈ hausdorffContinuousSubspace P α`. -/
theorem hausdorffContinuousProjection_apply_mem (P : ProjValMeasure ℝ H) (α : ℝ) (ψ : H) :
    hausdorffContinuousProjection P α ψ ∈ hausdorffContinuousSubspace P α :=
  Submodule.starProjection_apply_mem _ ψ

/-- `hausdorffContinuousProjection P α` fixes `ψ` iff
`ψ ∈ hausdorffContinuousSubspace P α`. -/
@[simp] theorem hausdorffContinuousProjection_eq_self_iff (P : ProjValMeasure ℝ H) (α : ℝ)
    (ψ : H) :
    hausdorffContinuousProjection P α ψ = ψ ↔ ψ ∈ hausdorffContinuousSubspace P α :=
  Submodule.starProjection_eq_self_iff

/-- Orthogonal projection onto `hausdorffSingularSubspace P α`. -/
def hausdorffSingularProjection (P : ProjValMeasure ℝ H) (α : ℝ) : H →L[ℂ] H :=
  (hausdorffSingularSubspace P α).starProjection

/-- Definitional equality for `hausdorffSingularProjection P α`. -/
theorem hausdorffSingularProjection_def (P : ProjValMeasure ℝ H) (α : ℝ) :
    hausdorffSingularProjection P α = (hausdorffSingularSubspace P α).starProjection := (rfl)

/-- For every `ψ : H`,
`hausdorffSingularProjection P α ψ ∈ hausdorffSingularSubspace P α`. -/
theorem hausdorffSingularProjection_apply_mem (P : ProjValMeasure ℝ H) (α : ℝ) (ψ : H) :
    hausdorffSingularProjection P α ψ ∈ hausdorffSingularSubspace P α :=
  Submodule.starProjection_apply_mem _ ψ

/-- `hausdorffSingularProjection P α` fixes `ψ` iff `ψ ∈ hausdorffSingularSubspace P α`. -/
@[simp] theorem hausdorffSingularProjection_eq_self_iff (P : ProjValMeasure ℝ H) (α : ℝ) (ψ : H) :
    hausdorffSingularProjection P α ψ = ψ ↔ ψ ∈ hausdorffSingularSubspace P α :=
  Submodule.starProjection_eq_self_iff

/-- The `α`-Hausdorff continuous and singular orthogonal projections sum to the identity on `H`. -/
theorem hausdorffContinuousProjection_add_hausdorffSingularProjection (P : ProjValMeasure ℝ H)
    (α : ℝ) :
    hausdorffContinuousProjection P α + hausdorffSingularProjection P α =
      ContinuousLinearMap.id ℂ H := by
  have hs : hausdorffSingularProjection P α =
      (hausdorffContinuousSubspace P α)ᗮ.starProjection := by
    rw [hausdorffSingularProjection_def]; congr 1
    exact hausdorffSingularSubspace_eq_orthogonal P α
  rw [hausdorffContinuousProjection_def, hs, Submodule.starProjection_orthogonal, add_sub_cancel]

/-- Spectral projections `P.proj U hU` preserve `hausdorffContinuousSubspace P α`. -/
theorem proj_apply_mem_hausdorffContinuousSubspace (P : ProjValMeasure ℝ H) {α : ℝ} {U : Set ℝ}
    (hU : MeasurableSet U) {ψ : H} (hψ : ψ ∈ hausdorffContinuousSubspace P α) :
    P.proj U hU ψ ∈ hausdorffContinuousSubspace P α :=
  fun Λ hΛm hΛ0 ↦ P.diag_proj hU ψ ▸
    le_antisymm ((Measure.restrict_apply_le _ _).trans (hψ Λ hΛm hΛ0).le) zero_le

/-- Spectral projections `P.proj U hU` preserve `hausdorffSingularSubspace P α`. -/
theorem proj_apply_mem_hausdorffSingularSubspace (P : ProjValMeasure ℝ H) {α : ℝ} {U : Set ℝ}
    (hU : MeasurableSet U) {ψ : H} (hψ : ψ ∈ hausdorffSingularSubspace P α) :
    P.proj U hU ψ ∈ hausdorffSingularSubspace P α := by
  obtain ⟨Λ, hΛm, hΛ0, hΛc⟩ := hψ
  exact ⟨Λ, hΛm, hΛ0, P.diag_proj hU ψ ▸
    le_antisymm ((Measure.restrict_apply_le _ _).trans hΛc.le) zero_le⟩

/-- Spectral projections `P.proj U hU` preserve `uniformHolderSubspace P α`. -/
theorem proj_apply_mem_uniformHolderSubspace (P : ProjValMeasure ℝ H) {α : ℝ} {U : Set ℝ}
    (hU : MeasurableSet U) {ψ : H} (hψ : ψ ∈ uniformHolderSubspace P α) :
    P.proj U hU ψ ∈ uniformHolderSubspace P α := by
  rw [mem_uniformHolderSubspace_iff, P.diag_proj hU]
  exact hψ.mono_measure Measure.restrict_le_self

/-- Every bounded Borel spectral integral `P.integral f` preserves
`hausdorffContinuousSubspace P α`. -/
theorem integral_apply_mem_hausdorffContinuousSubspace (P : ProjValMeasure ℝ H) {α : ℝ}
    (f : BoundedBorelFunction ℝ) {ψ : H} (hψ : ψ ∈ hausdorffContinuousSubspace P α) :
    P.integral f ψ ∈ hausdorffContinuousSubspace P α :=
  fun Λ hΛm hΛ0 ↦ P.diag_integral_apply f ψ ▸
    withDensity_absolutelyContinuous (P.diag ψ) _ (hψ Λ hΛm hΛ0)

/-- Every bounded Borel spectral integral `P.integral f` preserves
`hausdorffSingularSubspace P α`. -/
theorem integral_apply_mem_hausdorffSingularSubspace (P : ProjValMeasure ℝ H) {α : ℝ}
    (f : BoundedBorelFunction ℝ) {ψ : H} (hψ : ψ ∈ hausdorffSingularSubspace P α) :
    P.integral f ψ ∈ hausdorffSingularSubspace P α := by
  obtain ⟨Λ, hΛm, hΛ0, hΛc⟩ := hψ
  exact ⟨Λ, hΛm, hΛ0, P.diag_integral_apply f ψ ▸
    withDensity_absolutelyContinuous (P.diag ψ) _ hΛc⟩

/-- Every bounded Borel spectral integral `P.integral f` preserves `uniformHolderSubspace P α`. -/
theorem integral_apply_mem_uniformHolderSubspace (P : ProjValMeasure ℝ H) {α : ℝ}
    (f : BoundedBorelFunction ℝ) {ψ : H} (hψ : ψ ∈ uniformHolderSubspace P α) :
    P.integral f ψ ∈ uniformHolderSubspace P α := by
  rw [mem_uniformHolderSubspace_iff, P.diag_integral_apply]
  refine (hψ.smul (c := ENNReal.ofReal (‖f‖ ^ 2)) ENNReal.ofReal_ne_top).mono_measure
    (Measure.le_iff.2 fun B hB ↦ ?_)
  rw [withDensity_apply _ hB, smul_apply, smul_eq_mul]
  calc ∫⁻ x in B, ENNReal.ofReal (‖f x‖ ^ 2) ∂(P.diag ψ)
      ≤ ∫⁻ _ in B, ENNReal.ofReal (‖f‖ ^ 2) ∂(P.diag ψ) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm x) 2)
    _ = ENNReal.ofReal (‖f‖ ^ 2) * (P.diag ψ) B := by simp

/-- Every diagonal scalar measure decomposes as the sum of its `αc` and `αs` projection diagonal
measures. -/
theorem diag_eq_add_diag_hausdorffProjections (P : ProjValMeasure ℝ H) (α : ℝ) (ψ : H) :
    P.diag ψ = P.diag (hausdorffContinuousProjection P α ψ) +
      P.diag (hausdorffSingularProjection P α ψ) := by
  have hsum : hausdorffContinuousProjection P α ψ + hausdorffSingularProjection P α ψ = ψ := by
    simpa using DFunLike.congr_fun
      (hausdorffContinuousProjection_add_hausdorffSingularProjection P α) ψ
  conv_lhs => rw [← hsum]
  exact P.diag_add_of_forall_inner_proj_eq_zero fun B hB ↦
    (Submodule.mem_orthogonal _ _).1
      (hausdorffSingularSubspace_le_orthogonal P α
        (proj_apply_mem_hausdorffSingularSubspace P hB
          (hausdorffSingularProjection_apply_mem P α ψ)))
      _ (proj_apply_mem_hausdorffContinuousSubspace P hB
        (hausdorffContinuousProjection_apply_mem P α ψ))

/-- `hausdorffContinuousProjection P α` commutes with every spectral projection `P.proj U hU`. -/
theorem commute_hausdorffContinuousProjection_proj (P : ProjValMeasure ℝ H) (α : ℝ) {U : Set ℝ}
    (hU : MeasurableSet U) :
    Commute (hausdorffContinuousProjection P α) (P.proj U hU) := by
  ext ψ
  change (hausdorffContinuousSubspace P α).starProjection (P.proj U hU ψ) =
    P.proj U hU ((hausdorffContinuousSubspace P α).starProjection ψ)
  refine (hausdorffContinuousSubspace P α).eq_starProjection_of_mem_orthogonal
    (proj_apply_mem_hausdorffContinuousSubspace P hU
      ((hausdorffContinuousSubspace P α).starProjection_apply_mem ψ)) ?_
  have hsum := DFunLike.congr_fun
    (hausdorffContinuousProjection_add_hausdorffSingularProjection P α) ψ
  simp only [add_apply, ContinuousLinearMap.id_apply, hausdorffContinuousProjection_def] at hsum
  have hsub : P.proj U hU ψ - P.proj U hU ((hausdorffContinuousSubspace P α).starProjection ψ) =
      P.proj U hU (hausdorffSingularProjection P α ψ) := by
    conv_lhs => enter [1, 2]; rw [← hsum]
    rw [map_add, add_sub_cancel_left]
  rw [hsub, ← hausdorffSingularSubspace_eq_orthogonal P α]
  exact proj_apply_mem_hausdorffSingularSubspace P hU (hausdorffSingularProjection_apply_mem P α ψ)

/-- `hausdorffSingularProjection P α` commutes with every spectral projection `P.proj U hU`. -/
theorem commute_hausdorffSingularProjection_proj (P : ProjValMeasure ℝ H) (α : ℝ) {U : Set ℝ}
    (hU : MeasurableSet U) :
    Commute (hausdorffSingularProjection P α) (P.proj U hU) := by
  rw [eq_sub_of_add_eq' (hausdorffContinuousProjection_add_hausdorffSingularProjection P α),
    ← ContinuousLinearMap.one_def]
  exact (Commute.one_left _).sub_left (commute_hausdorffContinuousProjection_proj P α hU)

/-- `hausdorffContinuousProjection P α` commutes with every bounded Borel spectral integral. -/
theorem commute_hausdorffContinuousProjection_integral (P : ProjValMeasure ℝ H) (α : ℝ)
    (f : BoundedBorelFunction ℝ) :
    Commute (hausdorffContinuousProjection P α) (P.integral f) :=
  (P.forall_commute_integral_iff _).2
    (fun _ hB ↦ commute_hausdorffContinuousProjection_proj P α hB) f

/-- `hausdorffSingularProjection P α` commutes with every bounded Borel spectral integral. -/
theorem commute_hausdorffSingularProjection_integral (P : ProjValMeasure ℝ H) (α : ℝ)
    (f : BoundedBorelFunction ℝ) :
    Commute (hausdorffSingularProjection P α) (P.integral f) :=
  (P.forall_commute_integral_iff _).2
    (fun _ hB ↦ commute_hausdorffSingularProjection_proj P α hB) f

/-! ### Endpoint comparisons and Last's norm-closure theorem -/

/-- At `α = 0`, the `0`-Hausdorff continuous subspace is the entire Hilbert space `⊤`. -/
@[simp] theorem hausdorffContinuousSubspace_zero_eq_top (P : ProjValMeasure ℝ H) :
    hausdorffContinuousSubspace P 0 = ⊤ := by
  rw [eq_top_iff]; exact fun ψ _ ↦ isHausdorffContinuous_zero (P.diag ψ)

/-- At `α = 1`, the `1`-Hausdorff continuous subspace coincides with the Lebesgue absolutely
continuous subspace `P.absolutelyContinuousSubspace`. -/
theorem hausdorffContinuousSubspace_one_eq (P : ProjValMeasure ℝ H) :
    hausdorffContinuousSubspace P 1 = P.absolutelyContinuousSubspace := by
  ext ψ
  rw [mem_hausdorffContinuousSubspace_iff, mem_absolutelyContinuousSubspace_iff,
    isHausdorffContinuous_one_iff]

/-- The family `α ↦ hausdorffContinuousSubspace P α` is antitone in `α`. -/
theorem hausdorffContinuousSubspace_anti (P : ProjValMeasure ℝ H) {α β : ℝ} (hαβ : α ≤ β) :
    hausdorffContinuousSubspace P β ≤ hausdorffContinuousSubspace P α :=
  fun _ hψ ↦ hψ.mono hαβ

/-- For `0 < α`, every vector in `hausdorffContinuousSubspace P α` belongs to the continuous
spectral subspace `P.continuousSubspace`. -/
theorem hausdorffContinuousSubspace_le_continuousSubspace (P : ProjValMeasure ℝ H) {α : ℝ}
    (hα : 0 < α) : hausdorffContinuousSubspace P α ≤ P.continuousSubspace :=
  fun _ hψ ↦ (P.mem_continuousSubspace_iff _).2 (hψ.measure_singleton_eq_zero hα)

/-- For `0 ≤ α`, `uniformHolderSubspace P α` is contained in `hausdorffContinuousSubspace P α`. -/
theorem uniformHolderSubspace_le_hausdorffContinuousSubspace (P : ProjValMeasure ℝ H) {α : ℝ}
    (hα : 0 ≤ α) : uniformHolderSubspace P α ≤ hausdorffContinuousSubspace P α :=
  fun _ hψ ↦ hψ.isHausdorffContinuous hα

/-- **Last's closure theorem**: for any Borel projection-valued measure `P` on `ℝ` and any
`α ∈ [0, 1]`, the norm closure of `uniformHolderSubspace P α` equals
`hausdorffContinuousSubspace P α`. -/
theorem topologicalClosure_uniformHolderSubspace_eq (P : ProjValMeasure ℝ H) {α : ℝ}
    (hα : α ∈ Icc 0 1) :
    (uniformHolderSubspace P α).topologicalClosure = hausdorffContinuousSubspace P α := by
  refine le_antisymm
    (Submodule.topologicalClosure_minimal _
      (uniformHolderSubspace_le_hausdorffContinuousSubspace P hα.1)
      (instIsClosedHausdorffContinuousSubspace P α))
    fun ψ hψ ↦ ?_
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨E, hEm, hEc, hEuH⟩ :=
    exists_restrict_isUniformHolder_of_isHausdorffContinuous hα hψ (sq_pos_of_pos hδ)
  refine ⟨P.proj E hEm ψ, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_uniformHolderSubspace_iff, P.diag_proj hEm]; exact hEuH
  · rw [dist_eq_norm, show ψ - P.proj E hEm ψ = P.proj Eᶜ hEm.compl ψ by
      rw [P.proj_compl E hEm, sub_apply, ContinuousLinearMap.id_apply]]
    exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).1 (P.norm_sq_proj_apply Eᶜ hEm.compl ψ ▸ hEc)

end HausdorffSubspaces

end PaperLib.ProjValMeasure

/-! ### Bounded and unbounded self-adjoint operator specializations -/

namespace PaperLib.ContinuousLinearMap

open PaperLib.ProjValMeasure

section SelfAdjointHausdorff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_integral_realSpectralPVM_eq_self (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    ∃ g : TauCeti.BoundedBorelFunction ℝ, (T.realSpectralPVM hT).integral g = T := by
  have := hT.isStarNormal
  let f₀ : ℝ → ℂ := (Icc (-‖T‖) ‖T‖).indicator fun x : ℝ ↦ (x : ℂ)
  have hf₀_meas : Measurable f₀ :=
    Complex.continuous_ofReal.measurable.indicator measurableSet_Icc
  have hf₀_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖f₀ x‖ ≤ M := ⟨‖T‖, norm_nonneg T, fun x ↦ by
    by_cases hx : x ∈ Icc (-‖T‖) ‖T‖
    · simp only [f₀, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
    · simp [f₀, indicator_of_notMem hx, norm_nonneg T]⟩
  let g : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.BoundedBorelFunction.ofFunction f₀ hf₀_meas hf₀_bound
  refine ⟨g, ?_⟩
  rw [T.integral_realSpectralPVM hT g]
  have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
      (fun z : _root_.spectrum ℂ T ↦ (z : ℂ).re)
      (Complex.continuous_re.measurable.comp measurable_subtype_coe) g =
      TauCeti.BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (_root_.spectrum ℂ T)) := by
    ext z
    by_cases hH : Nontrivial H
    · have hzIcc : (z : ℂ).re ∈ Icc (-‖T‖) ‖T‖ := abs_le.1
        ((Complex.abs_re_le_norm (z : ℂ)).trans (_root_.spectrum.norm_le_norm_of_mem z.2))
      rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
        TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply]
      dsimp only [g]; rw [TauCeti.BoundedBorelFunction.ofFunction_apply]
      simpa only [f₀, indicator_of_mem hzIcc] using (hT.mem_spectrum_eq_re z.2).symm
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
      exact False.elim (by simpa [_root_.spectrum.of_subsingleton] using z.2)
  rw [hcomp, T.borelCalculus_restrict_id]

/-- A bounded self-adjoint operator `T` leaves
`hausdorffContinuousSubspace (T.realSpectralPVM hT) α` invariant. -/
theorem apply_mem_hausdorffContinuousSubspace_realSpectralPVM (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) {α : ℝ} {ψ : H}
    (hψ : ψ ∈ hausdorffContinuousSubspace (T.realSpectralPVM hT) α) :
    T ψ ∈ hausdorffContinuousSubspace (T.realSpectralPVM hT) α := by
  obtain ⟨g, hg⟩ := exists_integral_realSpectralPVM_eq_self T hT
  rw [DFunLike.congr_fun hg.symm ψ]
  exact integral_apply_mem_hausdorffContinuousSubspace (T.realSpectralPVM hT) g hψ

/-- A bounded self-adjoint operator `T` leaves
`hausdorffSingularSubspace (T.realSpectralPVM hT) α` invariant. -/
theorem apply_mem_hausdorffSingularSubspace_realSpectralPVM (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) {α : ℝ} {ψ : H}
    (hψ : ψ ∈ hausdorffSingularSubspace (T.realSpectralPVM hT) α) :
    T ψ ∈ hausdorffSingularSubspace (T.realSpectralPVM hT) α := by
  obtain ⟨g, hg⟩ := exists_integral_realSpectralPVM_eq_self T hT
  rw [DFunLike.congr_fun hg.symm ψ]
  exact integral_apply_mem_hausdorffSingularSubspace (T.realSpectralPVM hT) g hψ

/-- A bounded self-adjoint operator `T` leaves `uniformHolderSubspace (T.realSpectralPVM hT) α`
invariant. -/
theorem apply_mem_uniformHolderSubspace_realSpectralPVM (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) {α : ℝ} {ψ : H}
    (hψ : ψ ∈ uniformHolderSubspace (T.realSpectralPVM hT) α) :
    T ψ ∈ uniformHolderSubspace (T.realSpectralPVM hT) α := by
  obtain ⟨g, hg⟩ := exists_integral_realSpectralPVM_eq_self T hT
  rw [DFunLike.congr_fun hg.symm ψ]
  exact integral_apply_mem_uniformHolderSubspace (T.realSpectralPVM hT) g hψ

/-- The orthogonal projection onto `hausdorffContinuousSubspace (T.realSpectralPVM hT) α`
commutes with `T`. -/
theorem commute_hausdorffContinuousProjection_realSpectralPVM (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (α : ℝ) :
    Commute (hausdorffContinuousProjection (T.realSpectralPVM hT) α) T := by
  obtain ⟨g, hg⟩ := exists_integral_realSpectralPVM_eq_self T hT
  conv_rhs => rw [← hg]
  exact commute_hausdorffContinuousProjection_integral (T.realSpectralPVM hT) α g

/-- **Last's closure theorem for bounded self-adjoint operators**: for `α ∈ [0, 1]`, the norm
closure of `uniformHolderSubspace (T.realSpectralPVM hT) α` equals
`hausdorffContinuousSubspace (T.realSpectralPVM hT) α`. -/
theorem topologicalClosure_uniformHolderSubspace_realSpectralPVM (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) {α : ℝ} (hα : α ∈ Icc 0 1) :
    (uniformHolderSubspace (T.realSpectralPVM hT) α).topologicalClosure =
      hausdorffContinuousSubspace (T.realSpectralPVM hT) α :=
  topologicalClosure_uniformHolderSubspace_eq (T.realSpectralPVM hT) hα

end SelfAdjointHausdorff

end PaperLib.ContinuousLinearMap

namespace PaperLib.LinearPMap

open PaperLib.ProjValMeasure

section UnboundedSelfAdjointHausdorff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The orthogonal projection onto `hausdorffContinuousSubspace (A.realSpectralPVM hA) α`
intertwines an unbounded self-adjoint operator `A : H →ₗ.[ℂ] H`. -/
theorem intertwines_hausdorffContinuousProjection_realSpectralPVM {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (α : ℝ) :
    A.Intertwines A (hausdorffContinuousProjection (A.realSpectralPVM hA) α) :=
  (A.intertwines_iff_forall_commute_realSpectralPVM_proj hA _).2 fun _ hs ↦
    commute_hausdorffContinuousProjection_proj (A.realSpectralPVM hA) α hs

/-- The orthogonal projection onto `hausdorffSingularSubspace (A.realSpectralPVM hA) α`
intertwines an unbounded self-adjoint operator `A : H →ₗ.[ℂ] H`. -/
theorem intertwines_hausdorffSingularProjection_realSpectralPVM {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (α : ℝ) :
    A.Intertwines A (hausdorffSingularProjection (A.realSpectralPVM hA) α) :=
  (A.intertwines_iff_forall_commute_realSpectralPVM_proj hA _).2 fun _ hs ↦
    commute_hausdorffSingularProjection_proj (A.realSpectralPVM hA) α hs

/-- Domain invariance of `hausdorffContinuousSubspace (A.realSpectralPVM hA) α` under an
unbounded self-adjoint operator `A`. -/
theorem apply_mem_hausdorffContinuousSubspace_realSpectralPVM {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {α : ℝ} (x : A.domain)
    (hx : (x : H) ∈ hausdorffContinuousSubspace (A.realSpectralPVM hA) α) :
    A x ∈ hausdorffContinuousSubspace (A.realSpectralPVM hA) α := by
  have hint := intertwines_hausdorffContinuousProjection_realSpectralPVM hA α
  have hfix := (hausdorffContinuousProjection_eq_self_iff (A.realSpectralPVM hA) α (x : H)).2 hx
  have hdom : (⟨hausdorffContinuousProjection (A.realSpectralPVM hA) α (x : H),
      hint.mem_domain x⟩ : A.domain) = x := Subtype.ext hfix
  have heq := hint.apply_eq x; rw [hdom] at heq
  exact (hausdorffContinuousProjection_eq_self_iff (A.realSpectralPVM hA) α (A x)).1 heq

/-- Domain invariance of `hausdorffSingularSubspace (A.realSpectralPVM hA) α` under an unbounded
self-adjoint operator `A`. -/
theorem apply_mem_hausdorffSingularSubspace_realSpectralPVM {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {α : ℝ} (x : A.domain)
    (hx : (x : H) ∈ hausdorffSingularSubspace (A.realSpectralPVM hA) α) :
    A x ∈ hausdorffSingularSubspace (A.realSpectralPVM hA) α := by
  have hint := intertwines_hausdorffSingularProjection_realSpectralPVM hA α
  have hfix := (hausdorffSingularProjection_eq_self_iff (A.realSpectralPVM hA) α (x : H)).2 hx
  have hdom : (⟨hausdorffSingularProjection (A.realSpectralPVM hA) α (x : H),
      hint.mem_domain x⟩ : A.domain) = x := Subtype.ext hfix
  have heq := hint.apply_eq x; rw [hdom] at heq
  exact (hausdorffSingularProjection_eq_self_iff (A.realSpectralPVM hA) α (A x)).1 heq

/-- **Last's closure theorem for unbounded self-adjoint operators**: for `α ∈ [0, 1]`, the norm
closure of `uniformHolderSubspace (A.realSpectralPVM hA) α` equals
`hausdorffContinuousSubspace (A.realSpectralPVM hA) α`. -/
theorem topologicalClosure_uniformHolderSubspace_realSpectralPVM {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {α : ℝ} (hα : α ∈ Icc 0 1) :
    (uniformHolderSubspace (A.realSpectralPVM hA) α).topologicalClosure =
      hausdorffContinuousSubspace (A.realSpectralPVM hA) α :=
  topologicalClosure_uniformHolderSubspace_eq (A.realSpectralPVM hA) hα

end UnboundedSelfAdjointHausdorff

end PaperLib.LinearPMap

/-! ### Canonical `dirac` vs `mulIndicator` separation and non-vacuity witnesses -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory
open TauCeti.ProjValMeasure
open PaperLib.ProjValMeasure PaperLib.MeasureTheory.Measure

section Witnesses

/-- At `α = 0`, the point-mass PVM `dirac x₀ H` is purely `0`-Hausdorff continuous. -/
theorem isPurelyHausdorffContinuous_dirac_zero (x₀ : ℝ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsPurelyHausdorffContinuous (dirac x₀ H) 0 :=
  fun ψ ↦ isHausdorffContinuous_zero ((dirac x₀ H).diag ψ)

/-- For `0 < α` on any nontrivial Hilbert space `H`, `dirac x₀ H` is not purely `α`-Hausdorff
continuous. -/
theorem not_isPurelyHausdorffContinuous_dirac {α : ℝ} (hα : 0 < α) (x₀ : ℝ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ¬ IsPurelyHausdorffContinuous (dirac x₀ H) α := by
  intro h; obtain ⟨ψ, hψ⟩ := exists_ne (0 : H)
  have h0 : (dirac x₀ H).diag ψ {x₀} = 0 := (h ψ).measure_singleton_eq_zero hα x₀
  rw [dirac_diag, smul_apply,
    _root_.MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton x₀)] at h0
  simp [hψ] at h0

/-- For every `α ≤ 1`, indicator multiplication on `Lp ℂ 2 (volume : Measure ℝ)` is purely
`α`-Hausdorff continuous. -/
theorem isPurelyHausdorffContinuous_mulIndicator_volume {α : ℝ} (hα : α ≤ 1) :
    IsPurelyHausdorffContinuous (mulIndicator (volume : Measure ℝ)) α := fun f ↦ by
  have hac : IsHausdorffContinuous 1 ((mulIndicator (volume : Measure ℝ)).diag f) := by
    rw [isHausdorffContinuous_one_iff, mulIndicator_diag]
    exact withDensity_absolutelyContinuous _ _
  exact hac.mono hα

/-- For every `α ≤ 1`, `uniformHolderSubspace (mulIndicator (volume : Measure ℝ)) α` is
nontrivial (`≠ ⊥`), witnessed by the indicator of `[0, 1]` in `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem uniformHolderSubspace_mulIndicator_volume_ne_bot {α : ℝ} (hα : α ≤ 1) :
    uniformHolderSubspace (mulIndicator (volume : Measure ℝ)) α ≠ ⊥ := by
  have hfin : (volume : Measure ℝ) (Icc 0 1) ≠ ∞ := by simp
  let f₀ : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hfin (1 : ℂ)
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    have hnorm : ‖f₀‖ = 0 := by rw [h0, norm_zero]
    rw [norm_indicatorConstLp (by norm_num) (by simp)] at hnorm
    simp [Real.volume_real_Icc_of_le zero_le_one] at hnorm
  have hf₀_mem : f₀ ∈ uniformHolderSubspace (mulIndicator (volume : Measure ℝ)) α := by
    rw [mem_uniformHolderSubspace_iff, mulIndicator_diag]
    have hle : (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (‖(f₀ : ℝ → ℂ) x‖ ^ 2)) ≤
        volume := _root_.MeasureTheory.Measure.le_iff.2 fun B hB ↦ by
      rw [withDensity_apply _ hB]
      have hcoe : (f₀ : ℝ → ℂ) =ᵐ[volume] (Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ) :=
        indicatorConstLp_coeFn
      have hae : ∀ᵐ x ∂volume, ENNReal.ofReal (‖(f₀ : ℝ → ℂ) x‖ ^ 2) ≤ 1 := by
        filter_upwards [hcoe] with x hx
        rw [hx]; by_cases hxI : x ∈ Icc (0 : ℝ) 1 <;> simp [hxI]
      exact (lintegral_mono_ae (ae_restrict_of_ae hae)).trans_eq (by simp)
    have hvol1 : IsUniformHolder 1 (volume : Measure ℝ) :=
      isUniformHolder_iff_Ioo.2 ⟨2, by norm_num, fun a b hab _ ↦ ⟨by simp, by
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.2 hab).le, Real.rpow_one]
        linarith [sub_pos.2 hab]⟩⟩
    exact (hvol1.mono hα).mono_measure hle
  exact fun hbot ↦ hf₀_ne ((Submodule.mem_bot ℂ).1 (hbot ▸ hf₀_mem))

/-- Joint separation witness: for every `α ∈ (0, 1]`, on the infinite-dimensional Hilbert space
`Lp ℂ 2 (volume : Measure ℝ)`, `mulIndicator volume` is purely `α`-Hausdorff continuous with
nonzero `uniformHolderSubspace α`, whereas `dirac 0` is not purely `α`-Hausdorff continuous. -/
theorem exists_isPurelyHausdorffContinuous_and_not {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) ∧
      ∃ P Q : TauCeti.ProjValMeasure ℝ (Lp ℂ 2 (volume : Measure ℝ)),
        IsPurelyHausdorffContinuous P α ∧ uniformHolderSubspace P α ≠ ⊥ ∧
          ¬ IsPurelyHausdorffContinuous Q α := by
  have := nontrivial_lp_two_volume_real
  exact ⟨this, mulIndicator (volume : Measure ℝ), dirac 0 (Lp ℂ 2 (volume : Measure ℝ)),
    isPurelyHausdorffContinuous_mulIndicator_volume hα1,
    uniformHolderSubspace_mulIndicator_volume_ne_bot hα1,
    not_isPurelyHausdorffContinuous_dirac hα0 0 _⟩

end Witnesses

end PaperLib.MeasureTheory
