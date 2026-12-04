module

public import PaperLib.Analysis.HarmonicAnalysis.MultipleWeight.WeightedMaximal

import TauCeti.MeasureTheory.Integral.Average

/-!
# Converse and Weighted Characterizations for Multiple Muckenhoupt Weights (LOPTT)

This module proves the converse directions and full `↔` weighted characterizations of
Lerner–Ombrosi–Pérez–Torres–Trujillo-González (LOPTT) for the multi-sublinear Hardy–Littlewood
maximal operator $\mathbf{M}_\mu(\vec{f})$ on finite-dimensional real normed spaces $E$ equipped
with an additive Haar measure $\mu$:

1. **Converse of the weak-type $(p_1, \dots, p_m) \to (P, \infty)$ bound** (`1 ≤ p_j < ∞`):
   testing truncated dual indicators (`p_j > 1`) and small-weight indicators (`p_j = 1`) on open
   balls recovers `IsMultipleMuckenhouptWeight μ p w`.
2. **Full `↔` characterizations**: for positive finite a.e.-measurable weights `w`,
   `IsMultipleMuckenhouptWeight μ p w` is equivalent to the uniform weak-type bound (`1 ≤ p_j < ∞`)
   and, for `1 < p_j < ∞`, to the uniform strong-type `(p₁, ..., pₘ) → P` bound.
3. **Nontrivial positive and negative witnesses** on $(\mathbb{R}, \mathrm{volume})$.

## Main declarations

* `MeasureTheory.isMultipleMuckenhouptWeight_of_weak_multilinearMaximalFunction_le`: weak-type
  converse (`1 ≤ p_j < ∞`).
* `MeasureTheory.isMultipleMuckenhouptWeight_iff_weak_multilinearMaximalFunction`: LOPTT weak-type
  characterization (`1 ≤ p_j < ∞`).
* `MeasureTheory.isMultipleMuckenhouptWeight_of_strong_multilinearMaximalFunction_le`: strong-type
  converse (`1 < p_j < ∞`).
* `MeasureTheory.isMultipleMuckenhouptWeight_iff_strong_multilinearMaximalFunction`: LOPTT
  strong-type characterization (`1 < p_j < ∞`).
* `MeasureTheory.exists_eLpNorm_multilinearMaximalFunction_withDensity_real`,
  `MeasureTheory.exists_not_eLpNorm_multilinearMaximalFunction_withDensity_real`: positive and
  negative witnesses on $(\mathbb{R}, \mathrm{volume})$.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

section ConverseAndCharacterization

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ennreal_prod_rpow_sum_converse {ι : Type*} (s : Finset ι) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ∞) (e : ι → ℝ) :
    ∏ i ∈ s, c ^ e i = c ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ENNReal.rpow_add _ _ hc₀ hc_top]

private lemma essInf_lt_top_of_ae_lt_top_converse {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hB0 : μ s ≠ 0) {w : α → ℝ≥0∞} (hw : ∀ᵐ y ∂μ.restrict s, w y < ∞) :
    essInf w (μ.restrict s) < ∞ := by
  have : (ae (μ.restrict s)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hB0)
  exact ((ae_essInf_le (f := w) (μ := μ.restrict s)).and hw).exists.elim fun _ h ↦ h.1.trans_lt h.2

/-- Per-coordinate test-function approximation of `multipleMuckenhouptFactor μ P q u (ball c R)`
for `1 ≤ q < ∞` via truncated dual indicators (`q > 1`) and small-weight indicators (`q = 1`). -/
private lemma exists_test_seq_multipleMuckenhouptFactor {μ : Measure E} [μ.IsAddHaarMeasure]
    {P q : ℝ} (hP : 0 < P) (hq : 1 ≤ q) {u : E → ℝ≥0∞} (hu_m : AEMeasurable u μ)
    (hu_p : ∀ᵐ x ∂μ, 0 < u x ∧ u x < ∞) {c : E} {R : ℝ} (hR : 0 < R) :
    ∃ g : ℕ → E → ℝ, (∀ k, AEMeasurable (fun x ↦ ‖g k x‖ₑ) μ) ∧
      (∀ k, 0 < ⨍⁻ y in ball c R, ‖g k y‖ₑ ∂μ) ∧
      (∀ k, ∫⁻ y, ‖g k y‖ₑ ^ q ∂(μ.withDensity u) < ∞) ∧
      multipleMuckenhouptFactor μ P q u (ball c R) ≤
        ⨆ k : ℕ, (⨍⁻ y in ball c R, ‖g k y‖ₑ ∂μ) ^ P /
          ((∫⁻ y, ‖g k y‖ₑ ^ q ∂(μ.withDensity u)) / μ (ball c R)) ^ (P / q) := by
  let B : Set E := ball c R
  have hB0 : 0 < μ B := measure_ball_pos μ c hR
  have hBtop : μ B ≠ ∞ := measure_ball_lt_top.ne
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  by_cases hj : 1 < q
  · have hq1 : 0 < q - 1 := sub_pos.mpr hj
    let α : ℝ := 1 / (q - 1)
    have hα : 0 < α := by positivity
    let g : ℕ → E → ℝ := fun k y ↦
      B.indicator (fun z ↦ (max (u z) (((k : ℝ≥0∞) + 1)⁻¹)).toReal ^ (-α)) y
    have hgenorm : ∀ k, ∀ᵐ y ∂μ, ‖g k y‖ₑ =
        B.indicator (fun z ↦ (max (u z) (((k : ℝ≥0∞) + 1)⁻¹)) ^ (-α)) y := fun k ↦ by
      filter_upwards [hu_p] with y ⟨_, hyt⟩
      dsimp [g]; by_cases hy : y ∈ B
      · rw [indicator_of_mem hy, indicator_of_mem hy,
          Real.eNorm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
        have hm0 : 0 < max (u y) (((k : ℝ≥0∞) + 1)⁻¹) :=
          lt_of_lt_of_le (ENNReal.inv_pos.mpr (by simp)) (le_max_right _ _)
        have hmt : max (u y) (((k : ℝ≥0∞) + 1)⁻¹) ≠ ∞ :=
          (max_lt_iff.mpr ⟨hyt, ENNReal.inv_lt_top.mpr (by simp)⟩).ne
        rw [← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hm0.ne' hmt),
          ENNReal.ofReal_toReal hmt]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, eNorm_zero]
    have hg_meas : ∀ k, AEMeasurable (fun y ↦ ‖g k y‖ₑ) μ := fun k ↦
      (AEMeasurable.indicator (f := fun z ↦ max (u z) (((k : ℝ≥0∞) + 1)⁻¹) ^ (-α)) (s := B)
        ((hu_m.sup aemeasurable_const).pow_const (-α)) measurableSet_ball).congr
        ((hgenorm k).mono fun _ h ↦ h.symm)
    have hg_int_eq : ∀ k, ⨍⁻ y in B, ‖g k y‖ₑ ∂μ =
        ⨍⁻ y in B, (max (u y) (((k : ℝ≥0∞) + 1)⁻¹)) ^ (-α) ∂μ := fun k ↦
      laverage_congr <| ((ae_restrict_of_ae (hgenorm k)).and (ae_restrict_mem measurableSet_ball))
        |>.mono fun y ⟨hy, hyB⟩ ↦ by dsimp only; rw [hy, indicator_of_mem hyB]
    have hg_pos : ∀ k, 0 < ⨍⁻ y in B, ‖g k y‖ₑ ∂μ := fun k ↦ by
      rw [hg_int_eq k, setLAverage_eq]
      refine ENNReal.div_pos (fun h0 ↦ ?_) hBtop
      have h0_ae :=
        (lintegral_eq_zero_iff' ((hu_m.restrict.sup aemeasurable_const).pow_const _)).mp h0
      have : (ae (μ.restrict B)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hB0.ne')
      obtain ⟨y, hy0, ⟨_, hyt⟩⟩ := (h0_ae.and (ae_restrict_of_ae hu_p)).exists
      exact (ENNReal.rpow_pos (lt_of_lt_of_le (ENNReal.inv_pos.mpr (by simp)) (le_max_right _ _))
        (max_lt_iff.mpr ⟨hyt, ENNReal.inv_lt_top.mpr (by simp)⟩).ne).ne' hy0
    have hg_le_int : ∀ k, ∫⁻ y, ‖g k y‖ₑ ^ q ∂(μ.withDensity u) ≤
        ∫⁻ y in B, (max (u y) (((k : ℝ≥0∞) + 1)⁻¹)) ^ (-α) ∂μ := fun k ↦ by
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hu_m (hu_p.mono fun _ h ↦ h.2),
        ← lintegral_indicator measurableSet_ball]
      refine lintegral_mono_ae ((hgenorm k).and hu_p |>.mono fun y ⟨hy, _, hyt⟩ ↦ ?_)
      change u y * ‖g k y‖ₑ ^ q ≤
        B.indicator (fun z ↦ max (u z) (((k : ℝ≥0∞) + 1)⁻¹) ^ (-α)) y
      rw [hy]; by_cases hyB : y ∈ B
      · rw [indicator_of_mem hyB, ← ENNReal.rpow_mul]
        have hm0 : 0 < max (u y) (((k : ℝ≥0∞) + 1)⁻¹) :=
          lt_of_lt_of_le (ENNReal.inv_pos.mpr (by simp)) (le_max_right _ _)
        have hmt : max (u y) (((k : ℝ≥0∞) + 1)⁻¹) ≠ ∞ :=
          (max_lt_iff.mpr ⟨hyt, ENNReal.inv_lt_top.mpr (by simp)⟩).ne
        calc u y * max (u y) (((k : ℝ≥0∞) + 1)⁻¹) ^ (-α * q)
          _ ≤ max (u y) (((k : ℝ≥0∞) + 1)⁻¹) ^ (1 : ℝ) *
                max (u y) (((k : ℝ≥0∞) + 1)⁻¹) ^ (-α * q) := by
              rw [ENNReal.rpow_one]; exact mul_le_mul_left (le_max_left _ _) _
          _ = max (u y) (((k : ℝ≥0∞) + 1)⁻¹) ^ (-α) := by
              rw [← ENNReal.rpow_add _ _ hm0.ne' hmt]
              congr 1; dsimp [α]; field_simp [hq1.ne']; ring
      · rw [indicator_of_notMem hyB, ENNReal.zero_rpow_of_pos hq_pos, mul_zero]
    have hg_fin : ∀ k : ℕ,
        ∫⁻ y in B, (max (u y) (((k : ℝ≥0∞) + 1)⁻¹)) ^ (-α) ∂μ < ∞ := fun k ↦ by
      refine (setLIntegral_mono' measurableSet_ball
        (g := fun _ ↦ ((((k : ℝ≥0∞) + 1)⁻¹)) ^ (-α)) fun y _ ↦ ?_).trans_lt ?_
      · rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.inv_rpow]
        exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (le_max_right _ _)) hα.le
      · rw [setLIntegral_const, ENNReal.rpow_neg, ← ENNReal.inv_rpow, inv_inv]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hα.le (by simp))
          (lt_top_iff_ne_top.mpr hBtop)
    refine ⟨g, hg_meas, hg_pos, fun k ↦ (hg_le_int k).trans_lt (hg_fin k), ?_⟩
    rw [multipleMuckenhouptFactor_of_one_lt _ _ hj]
    have hmono_k : ∀ k : ℕ, (⨍⁻ y in B, (max (u y) (((k : ℝ≥0∞) + 1)⁻¹)) ^ (-α) ∂μ) ^
          (P * (q - 1) / q) ≤
        (⨍⁻ y in B, ‖g k y‖ₑ ∂μ) ^ P /
          ((∫⁻ y, ‖g k y‖ₑ ^ q ∂(μ.withDensity u)) / μ B) ^ (P / q) := fun k ↦ by
      set I_k : ℝ≥0∞ := ⨍⁻ y in B, (max (u y) (((k : ℝ≥0∞) + 1)⁻¹)) ^ (-α) ∂μ
      have hIk_pos : 0 < I_k := by simpa [I_k, hg_int_eq k] using hg_pos k
      have hIk_top : I_k ≠ ∞ := by
        dsimp [I_k]; rw [setLAverage_eq]; exact ENNReal.div_ne_top (hg_fin k).ne hB0.ne'
      have hden_le : (∫⁻ y, ‖g k y‖ₑ ^ q ∂(μ.withDensity u)) / μ B ≤ I_k := by
        dsimp [I_k]; rw [setLAverage_eq]; exact ENNReal.div_le_div_right (hg_le_int k) _
      rw [hg_int_eq k]
      refine le_trans ?_
        (ENNReal.div_le_div_left (ENNReal.rpow_le_rpow hden_le (by positivity)) _)
      change I_k ^ (P * (q - 1) / q) ≤ I_k ^ P / I_k ^ (P / q)
      rw [div_eq_mul_inv (I_k ^ P), ← ENNReal.rpow_neg,
        ← ENNReal.rpow_add _ _ hIk_pos.ne' hIk_top]
      exact le_of_eq (congrArg (I_k ^ ·) (by field_simp [hq_pos.ne']; ring))
    have hpt_sup : ∀ᵐ y ∂μ.restrict B,
        u y ^ (-α) = ⨆ k : ℕ, (max (u y) (((k : ℝ≥0∞) + 1)⁻¹)) ^ (-α) := by
      filter_upwards [ae_restrict_of_ae hu_p] with y ⟨hy0, _⟩
      refine le_antisymm ?_ (iSup_le fun k ↦ by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (le_max_left _ _) hα.le))
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hy0.ne'
      exact le_iSup_of_le k (le_of_eq (congrArg (· ^ (-α)) (max_eq_left
        ((ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ k)).trans hk.le)).symm))
    have hmono_fn : Monotone fun (k : ℕ) (y : E) ↦ (max (u y) (((k : ℝ≥0∞) + 1)⁻¹)) ^ (-α) :=
      fun _ _ hle y ↦ by
        dsimp only; rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr
          (ENNReal.rpow_le_rpow (max_le_max_left _ (ENNReal.inv_le_inv.mpr (by gcongr))) hα.le)
    have hint_sup : ⨍⁻ y in B, u y ^ (-α) ∂μ =
        ⨆ k : ℕ, ⨍⁻ y in B, (max (u y) (((k : ℝ≥0∞) + 1)⁻¹)) ^ (-α) ∂μ := by
      rw [laverage_congr hpt_sup, setLAverage_eq,
        lintegral_iSup' (fun k ↦
          ((hu_m.restrict.max aemeasurable_const).pow_const _ :
            AEMeasurable (fun y ↦ max (u y) (((k : ℝ≥0∞) + 1)⁻¹) ^ (-α)) (μ.restrict B)))
          (.of_forall fun y _ _ h ↦ hmono_fn h y), ENNReal.iSup_div]
      exact iSup_congr fun k ↦ (setLAverage_eq _ _ _).symm
    have hexp_pos : 0 < P * (q - 1) / q := div_pos (mul_pos hP hq1) hq_pos
    rw [hint_sup, Monotone.map_iSup_of_continuousAt ENNReal.continuous_rpow_const.continuousAt
      (ENNReal.monotone_rpow_of_nonneg hexp_pos.le) (by simp [hexp_pos])]
    exact iSup_le fun k ↦ (hmono_k k).trans (le_iSup (fun n : ℕ ↦
      (⨍⁻ y in B, ‖g n y‖ₑ ∂μ) ^ P /
        ((∫⁻ y, ‖g n y‖ₑ ^ q ∂(μ.withDensity u)) / μ B) ^ (P / q)) k)
  · have hq_eq : q = 1 := le_antisymm (not_lt.mp hj) hq
    rw [hq_eq, multipleMuckenhouptFactor_one, div_one]
    set e_inf : ℝ≥0∞ := essInf u (μ.restrict B)
    have he_top : e_inf < ∞ :=
      essInf_lt_top_of_ae_lt_top_converse hB0.ne' (ae_restrict_of_ae (hu_p.mono fun _ h ↦ h.2))
    have hAk_ex : ∀ k : ℕ, ∃ S : Set E, MeasurableSet S ∧ S ⊆ B ∧ 0 < μ S ∧
        ∀ᵐ y ∂μ.restrict S, u y ≤ e_inf + (((k : ℝ≥0∞) + 1)⁻¹) := fun k ↦ by
      let wk := hu_m.mk u
      let S : Set E := B ∩ {y | wk y < e_inf + (((k : ℝ≥0∞) + 1)⁻¹)}
      have hSm : MeasurableSet S :=
        measurableSet_ball.inter (measurableSet_lt hu_m.measurable_mk measurable_const)
      have hSpos : 0 < μ S := by
        by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
        have h1 : ∀ᵐ y ∂μ.restrict B, e_inf + (((k : ℝ≥0∞) + 1)⁻¹) ≤ wk y := by
          rw [ae_restrict_iff' measurableSet_ball, ae_iff]
          rwa [show {a | ¬ (a ∈ B → e_inf + (((k : ℝ≥0∞) + 1)⁻¹) ≤ wk a)} = S by
            ext a; simp [S, not_le]]
        have hge : ∀ᵐ y ∂μ.restrict B, e_inf + (((k : ℝ≥0∞) + 1)⁻¹) ≤ u y :=
          (h1.and (ae_restrict_of_ae hu_m.ae_eq_mk)).mono fun _ ⟨h, heq⟩ ↦ by rwa [heq]
        exact (ENNReal.lt_add_right he_top.ne (ENNReal.inv_pos.mpr (by simp)).ne').not_ge
          (le_essInf_of_ae_le (e_inf + (((k : ℝ≥0∞) + 1)⁻¹)) hge)
      refine ⟨S, hSm, inter_subset_left, hSpos, ?_⟩
      filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae hu_m.ae_eq_mk] with y hyS hyeq
      rw [hyeq]; exact hyS.2.le
    choose S hSm hSB hSpos hSw using hAk_ex
    let g : ℕ → E → ℝ := fun k y ↦ (S k).indicator (fun _ ↦ (1 : ℝ)) y
    have hg_enorm : ∀ k y, ‖g k y‖ₑ = (S k).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun k y ↦ by
      dsimp [g]; by_cases hy : y ∈ S k <;> simp [hy]
    have hg_meas : ∀ k, AEMeasurable (fun y ↦ ‖g k y‖ₑ) μ := fun k ↦
      (measurable_const (a := (1 : ℝ≥0∞)).indicator (hSm k)).aemeasurable.congr
        (.of_forall fun y ↦ (hg_enorm k y).symm)
    have hg_avg : ∀ k, ⨍⁻ y in B, ‖g k y‖ₑ ∂μ = μ (S k) / μ B := fun k ↦ by
      simp_rw [hg_enorm]
      rw [setLAverage_eq, setLIntegral_indicator (hSm k), setLIntegral_one,
        inter_eq_left.mpr (hSB k)]
    have hg_wd : ∀ k, ∫⁻ y, ‖g k y‖ₑ ^ (1 : ℝ) ∂(μ.withDensity u) ≤
        (e_inf + (((k : ℝ≥0∞) + 1)⁻¹)) * μ (S k) := fun k ↦ by
      simp_rw [ENNReal.rpow_one, hg_enorm]
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hu_m (hu_p.mono fun _ h ↦ h.2),
        show (u * (S k).indicator (fun _ ↦ (1 : ℝ≥0∞))) = (S k).indicator u by
          ext y; change u y * (S k).indicator (fun _ ↦ (1 : ℝ≥0∞)) y = (S k).indicator u y
          by_cases hy : y ∈ S k <;> simp [hy],
        lintegral_indicator (hSm k)]
      exact (lintegral_mono_ae (hSw k)).trans_eq (setLIntegral_const _ _)
    have hg_fin : ∀ k, ∫⁻ y, ‖g k y‖ₑ ^ (1 : ℝ) ∂(μ.withDensity u) < ∞ := fun k ↦
      (hg_wd k).trans_lt (ENNReal.mul_lt_top
        (ENNReal.add_lt_top.mpr ⟨he_top, ENNReal.inv_lt_top.mpr (by simp)⟩)
        ((measure_mono (hSB k)).trans_lt (lt_top_iff_ne_top.mpr hBtop)))
    refine ⟨g, hg_meas, fun k ↦ by rw [hg_avg k]; exact ENNReal.div_pos (hSpos k).ne' hBtop,
      hg_fin, ?_⟩
    have hterm_ge : ∀ k : ℕ, (e_inf + (((k : ℝ≥0∞) + 1)⁻¹))⁻¹ ^ P ≤
        (⨍⁻ y in B, ‖g k y‖ₑ ∂μ) ^ P /
          ((∫⁻ y, ‖g k y‖ₑ ^ (1 : ℝ) ∂(μ.withDensity u)) / μ B) ^ P := fun k ↦ by
      have hden : (∫⁻ y, ‖g k y‖ₑ ^ (1 : ℝ) ∂(μ.withDensity u)) / μ B ≤
          (e_inf + (((k : ℝ≥0∞) + 1)⁻¹)) * (μ (S k) / μ B) := by
        rw [← mul_div_assoc]; exact ENNReal.div_le_div_right (hg_wd k) _
      have hadd_pos : 0 < e_inf + (((k : ℝ≥0∞) + 1)⁻¹) :=
        lt_of_lt_of_le (ENNReal.inv_pos.mpr (by simp)) le_add_self
      have hadd_top : e_inf + (((k : ℝ≥0∞) + 1)⁻¹) ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨he_top.ne, (ENNReal.inv_lt_top.mpr (by simp)).ne⟩
      have hrat_pos : 0 < μ (S k) / μ B := ENNReal.div_pos (hSpos k).ne' hBtop
      have hrat_top : μ (S k) / μ B ≠ ∞ :=
        ENNReal.div_ne_top (ne_top_of_le_ne_top hBtop (measure_mono (hSB k))) hB0.ne'
      rw [hg_avg k]
      refine le_trans ?_ (ENNReal.div_le_div_left (ENNReal.rpow_le_rpow hden hP.le) _)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (.inl (ENNReal.rpow_pos hadd_pos hadd_top).ne')
          (.inl (ENNReal.rpow_ne_top_of_nonneg hP.le hadd_top)),
        mul_assoc, ENNReal.inv_mul_cancel (ENNReal.rpow_pos hrat_pos hrat_top).ne'
          (ENNReal.rpow_ne_top_of_nonneg hP.le hrat_top), mul_one, ENNReal.inv_rpow]
    have h1 : e_inf⁻¹ = ⨆ k : ℕ, (e_inf + (((k : ℝ≥0∞) + 1)⁻¹))⁻¹ := by
      refine le_antisymm ?_ (iSup_le fun k ↦ ENNReal.inv_le_inv.mpr le_self_add)
      refine le_of_forall_lt fun z hz ↦ ?_
      rcases eq_or_ne z 0 with rfl | hz0
      · exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨he_top.ne, by simp⟩))
          (le_iSup (fun k : ℕ ↦ (e_inf + (((k : ℝ≥0∞) + 1)⁻¹))⁻¹) 0)
      · have hlt : e_inf < z⁻¹ := by rwa [ENNReal.lt_inv_iff_lt_inv]
        obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hlt).ne'
        refine lt_of_lt_of_le ?_ (le_iSup (fun k : ℕ ↦ (e_inf + (((k : ℝ≥0∞) + 1)⁻¹))⁻¹) k)
        rw [ENNReal.lt_inv_iff_lt_inv]
        calc e_inf + (((k : ℝ≥0∞) + 1)⁻¹) ≤ e_inf + (k : ℝ≥0∞)⁻¹ :=
              add_le_add_right (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ k)) _
          _ < e_inf + (z⁻¹ - e_inf) := ENNReal.add_lt_add_left he_top.ne hk
          _ = z⁻¹ := add_tsub_cancel_of_le hlt.le
    rw [h1, Monotone.map_iSup_of_continuousAt ENNReal.continuous_rpow_const.continuousAt
      (ENNReal.monotone_rpow_of_nonneg hP.le) (by simp [hP])]
    exact iSup_le fun k ↦ (hterm_ge k).trans (le_iSup (fun n : ℕ ↦
      (⨍⁻ y in B, ‖g n y‖ₑ ∂μ) ^ P /
        ((∫⁻ y, ‖g n y‖ₑ ^ (1 : ℝ) ∂(μ.withDensity u)) / μ B) ^ P) k)

/-- **Converse of the LOPTT weighted weak-type inequality**: if `1 ≤ p_j < ∞`, `w_j` are
`μ`-almost everywhere measurable, positive, and finite, and `multilinearMaximalFunction μ` satisfies
the uniform weak-type `(p₁, ..., pₘ) → (P, ∞)` bound on `ℝ`-valued functions with constant `C`,
then `w ∈ A_{\vec{p}}(μ)` with `multipleMuckenhouptConst μ p w ≤ C ^ P`. -/
theorem isMultipleMuckenhouptWeight_of_weak_multilinearMaximalFunction_le [NeZero m]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j)
    {w : Fin m → E → ℝ≥0∞} (hw_meas : ∀ j, AEMeasurable (w j) μ)
    (hw_pos : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) {C : ℝ≥0}
    (hweak : ∀ (f : Fin m → E → ℝ),
      (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) → ∀ t : ℝ≥0∞,
        t * (μ.withDensity (multipleWeightProduct p w))
            {x | t < multilinearMaximalFunction μ f x} ^ (1 / multipleWeightExp p) ≤
          (C : ℝ≥0∞) * ∏ j : Fin m,
            eLpNorm (fun x ↦ ‖f j x‖ₑ) (ENNReal.ofReal (p j)) (μ.withDensity (w j))) :
    IsMultipleMuckenhouptWeight μ p w := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  set P := multipleWeightExp p
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  let v : E → ℝ≥0∞ := multipleWeightProduct p w
  let ν : Measure E := μ.withDensity v
  have hweak_P : ∀ (f : Fin m → E → ℝ),
      (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) → ∀ t : ℝ≥0∞,
        t ^ P * ν {x | t < multilinearMaximalFunction μ f x} ≤
          (C : ℝ≥0∞) ^ P * ∏ j : Fin m,
            (∫⁻ x, ‖f j x‖ₑ ^ p j ∂(μ.withDensity (w j))) ^ (P / p j) := fun f hf t ↦ by
    have h1 := ENNReal.rpow_le_rpow (hweak f hf t) hP_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hP_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hP_pos.ne', ENNReal.rpow_one,
      ← ENNReal.prod_rpow_of_nonneg hP_pos.le] at h1
    refine h1.trans_eq (congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (hp_pos j)).ne'
        ENNReal.ofReal_ne_top
        ((hf j).mono_ac (withDensity_absolutelyContinuous μ (w j))).aestronglyMeasurable,
      ENNReal.toReal_ofReal (hp_pos j).le]
    simp only [eNorm_eq_self]
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  refine ⟨hw_meas, hw_pos, ((multipleMuckenhouptConst_le_iff (K := (C : ℝ≥0∞) ^ P)).mpr
      fun c R hR ↦ ?_).trans_lt (ENNReal.rpow_lt_top_of_nonneg hP_pos.le ENNReal.coe_ne_top)⟩
  let B : Set E := ball c R
  have hB0 : 0 < μ B := measure_ball_pos μ c hR
  have hBtop : μ B ≠ ∞ := measure_ball_lt_top.ne
  have htest : ∀ (f : Fin m → E → ℝ), (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) →
      (∏ j : Fin m, ⨍⁻ y in B, ‖f j y‖ₑ ∂μ) ^ P * ν B ≤
        (C : ℝ≥0∞) ^ P *
          ∏ j : Fin m, (∫⁻ y, ‖f j y‖ₑ ^ p j ∂(μ.withDensity (w j))) ^ (P / p j) := fun f hf ↦ by
    set A : ℝ≥0∞ := ∏ j : Fin m, ⨍⁻ y in B, ‖f j y‖ₑ ∂μ
    rcases eq_or_ne A 0 with hA0 | _
    · rw [hA0, ENNReal.zero_rpow_of_pos hP_pos, zero_mul]; exact zero_le
    · have hsup : A ^ P = ⨆ (t : ℝ≥0∞) (_ : t < A), t ^ P := by
        refine le_antisymm ?_ (iSup₂_le fun t ht ↦ ENNReal.rpow_le_rpow ht.le hP_pos.le)
        refine le_of_forall_lt fun z hz ↦ ?_
        have hlt_A : z ^ P⁻¹ < A := by
          by_contra hge; push Not at hge
          have h1 := ENNReal.rpow_le_rpow hge hP_pos.le
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hP_pos.ne', ENNReal.rpow_one] at h1
          exact hz.not_ge h1
        obtain ⟨t, hzt, htA⟩ := exists_between hlt_A
        refine lt_of_lt_of_le ?_ (le_iSup₂_of_le t htA le_rfl)
        have h1 := ENNReal.rpow_lt_rpow hzt hP_pos
        rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hP_pos.ne', ENNReal.rpow_one] at h1
      rw [hsup, ENNReal.iSup_mul]
      refine iSup_le fun t ↦ ?_; rw [ENNReal.iSup_mul]
      exact iSup_le fun ht ↦ (mul_le_mul_right (measure_mono fun _ hx ↦
        ht.trans_le (prod_setLAverage_le_multilinearMaximalFunction μ f hx)) _).trans
        (hweak_P f hf t)
  choose g hg_meas hg_pos hg_fin hfac_le using fun j ↦
    exists_test_seq_multipleMuckenhouptFactor hP_pos (hp j) (hw_meas j) (hw_pos j) hR
  have hcomb : ∀ k : Fin m → ℕ,
      (⨍⁻ y in B, v y ∂μ) * ∏ j : Fin m, (⨍⁻ y in B, ‖g j (k j) y‖ₑ ∂μ) ^ P /
        ((∫⁻ y, ‖g j (k j) y‖ₑ ^ p j ∂(μ.withDensity (w j))) / μ B) ^ (P / p j) ≤
      (C : ℝ≥0∞) ^ P := fun k ↦ by
    have htest_k := htest (fun j ↦ g j (k j)) (fun j ↦ hg_meas j (k j))
    let D_j : Fin m → ℝ≥0∞ := fun j ↦
      ((∫⁻ y, ‖g j (k j) y‖ₑ ^ p j ∂(μ.withDensity (w j))) / μ B) ^ (P / p j)
    have hDj_pos : ∀ j, 0 < D_j j := fun j ↦ by
      have hnum : 0 < ∫⁻ y, ‖g j (k j) y‖ₑ ^ p j ∂(μ.withDensity (w j)) := by
        by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
        rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ (hw_meas j)
          ((hw_pos j).mono fun _ h ↦ h.2)] at h0
        have h0_ae :=
          (lintegral_eq_zero_iff' ((hw_meas j).mul ((hg_meas j (k j)).pow_const _))).mp h0
        have hg0 : ∀ᵐ y ∂μ, ‖g j (k j) y‖ₑ = 0 :=
          (h0_ae.and (hw_pos j)).mono fun y ⟨hpr, hy0, _⟩ ↦
            ((ENNReal.rpow_eq_zero_iff.mp
              ((mul_eq_zero.mp hpr).resolve_left hy0.ne')).resolve_right
                (fun h ↦ (hp_pos j).not_gt h.2)).1
        exact (hg_pos j (k j)).ne' (by
          rw [setLAverage_eq, lintegral_congr_ae (ae_restrict_of_ae hg0), lintegral_zero,
            ENNReal.zero_div])
      exact ENNReal.rpow_pos (ENNReal.div_pos hnum.ne' hBtop)
        (ENNReal.div_ne_top (hg_fin j (k j)).ne hB0.ne')
    have hDj_top : ∀ j, D_j j ≠ ∞ := fun j ↦
      ENNReal.rpow_ne_top_of_nonneg (div_nonneg hP_pos.le (hp_pos j).le)
        (ENNReal.div_ne_top (hg_fin j (k j)).ne hB0.ne')
    have hprod_D_eq : ∏ j : Fin m, D_j j =
        (μ B)⁻¹ * ∏ j : Fin m, (∫⁻ y, ‖g j (k j) y‖ₑ ^ p j ∂(μ.withDensity (w j))) ^ (P / p j) := by
      rw [show (μ B)⁻¹ = ∏ j : Fin m, (μ B)⁻¹ ^ (P / p j) by
        rw [ennreal_prod_rpow_sum_converse _ (ENNReal.inv_ne_zero.mpr hBtop)
          (ENNReal.inv_ne_top.mpr hB0.ne'), sum_multipleWeightExp_div hp_pos, ENNReal.rpow_one],
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        dsimp [D_j]
        rw [ENNReal.div_eq_inv_mul,
          ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hP_pos.le (hp_pos j).le)]
    have hmul_le : (⨍⁻ y in B, v y ∂μ) * (∏ j : Fin m, (⨍⁻ y in B, ‖g j (k j) y‖ₑ ∂μ) ^ P) ≤
        (C : ℝ≥0∞) ^ P * ∏ j : Fin m, D_j j := by
      rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball, ENNReal.div_eq_inv_mul,
        hprod_D_eq, ENNReal.prod_rpow_of_nonneg hP_pos.le,
        show (μ B)⁻¹ * ν B * (∏ j : Fin m, ⨍⁻ y in B, ‖g j (k j) y‖ₑ ∂μ) ^ P =
          (μ B)⁻¹ * ((∏ j : Fin m, ⨍⁻ y in B, ‖g j (k j) y‖ₑ ∂μ) ^ P * ν B) by ring,
        mul_left_comm ((C : ℝ≥0∞) ^ P)]
      exact mul_le_mul_right htest_k _
    rw [show ∏ j : Fin m, (⨍⁻ y in B, ‖g j (k j) y‖ₑ ∂μ) ^ P / D_j j =
        (∏ j : Fin m, (⨍⁻ y in B, ‖g j (k j) y‖ₑ ∂μ) ^ P) * (∏ j : Fin m, D_j j)⁻¹ by
      rw [ENNReal.prod_inv_distrib fun _ _ j _ _ ↦ Or.inr (hDj_top j), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ div_eq_mul_inv _ _, ← mul_assoc]
    exact (mul_le_mul_left hmul_le _).trans_eq (by
      rw [mul_assoc, ENNReal.mul_inv_cancel
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hDj_pos j).ne')
        (ENNReal.prod_lt_top fun j _ ↦ lt_top_iff_ne_top.mpr (hDj_top j)).ne, mul_one])
  have hprod_iSup : ∀ (s : Finset (Fin m)) (F_fn : Fin m → ℕ → ℝ≥0∞) (a : ℝ≥0∞),
      (∀ k : Fin m → ℕ, a * ∏ j ∈ s, F_fn j (k j) ≤ (C : ℝ≥0∞) ^ P) →
        a * ∏ j ∈ s, (⨆ n : ℕ, F_fn j n) ≤ (C : ℝ≥0∞) ^ P := by
    intro s; classical
    induction s using Finset.induction with
    | empty => intro F_fn a h; simpa using h (fun _ ↦ 0)
    | insert j₀ s hj₀ ih =>
        intro F_fn a h
        rw [Finset.prod_insert hj₀, ← mul_assoc, ENNReal.mul_iSup, ENNReal.iSup_mul]
        refine iSup_le fun n₀ ↦ ih F_fn (a * F_fn j₀ n₀) fun k ↦ ?_
        have hk := h (Function.update k j₀ n₀)
        rw [Finset.prod_insert hj₀, Function.update_self] at hk
        refine le_trans (le_of_eq ?_) hk
        rw [mul_assoc]; congr 2
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (fun (hjeq : j = j₀) ↦ hj₀ (hjeq ▸ hj))]
  exact (mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ hfac_le j) _).trans
    (hprod_iSup Finset.univ
      (fun j k ↦ (⨍⁻ y in B, ‖g j k y‖ₑ ∂μ) ^ P /
        ((∫⁻ y, ‖g j k y‖ₑ ^ p j ∂(μ.withDensity (w j))) / μ B) ^ (P / p j))
      (⨍⁻ y in B, v y ∂μ) hcomb)

/-- **LOPTT weak-type characterization of multiple Muckenhoupt weights** (`1 ≤ p_j < ∞`):
on a finite-dimensional real normed space with additive Haar measure `μ`, for a.e.-measurable
positive finite weights `w`, `IsMultipleMuckenhouptWeight μ p w` holds if and only if
`multilinearMaximalFunction μ` is uniformly weak-type `(p₁, ..., pₘ) → (P, ∞)` bounded. -/
theorem isMultipleMuckenhouptWeight_iff_weak_multilinearMaximalFunction [NeZero m]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j)
    {w : Fin m → E → ℝ≥0∞} (hw_meas : ∀ j, AEMeasurable (w j) μ)
    (hw_pos : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) :
    IsMultipleMuckenhouptWeight μ p w ↔
      ∃ C : ℝ≥0, ∀ (f : Fin m → E → ℝ),
        (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) → ∀ t : ℝ≥0∞,
          t * (μ.withDensity (multipleWeightProduct p w))
              {x | t < multilinearMaximalFunction μ f x} ^ (1 / multipleWeightExp p) ≤
            (C : ℝ≥0∞) * ∏ j : Fin m,
              eLpNorm (fun x ↦ ‖f j x‖ₑ) (ENNReal.ofReal (p j)) (μ.withDensity (w j)) :=
  ⟨fun hw ↦ let ⟨C, _, hC⟩ :=
      exists_rpow_mul_withDensity_lt_multilinearMaximalFunction_le (F := ℝ) hp hw; ⟨C, hC⟩,
    fun ⟨_, hC⟩ ↦ isMultipleMuckenhouptWeight_of_weak_multilinearMaximalFunction_le hp hw_meas
      hw_pos hC⟩

/-- **Converse of the LOPTT weighted strong-type inequality** (`1 < p_j < ∞`): if `w_j` are
a.e.-measurable, positive, and finite, and `multilinearMaximalFunction μ` is strong-type
`(p₁, ..., pₘ) → P` bounded on `ℝ`-valued functions, then `w ∈ A_{\vec{p}}(μ)`. -/
theorem isMultipleMuckenhouptWeight_of_strong_multilinearMaximalFunction_le [NeZero m]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : Fin m → ℝ} (hp : ∀ j, 1 < p j)
    {w : Fin m → E → ℝ≥0∞} (hw_meas : ∀ j, AEMeasurable (w j) μ)
    (hw_pos : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) {C : ℝ≥0}
    (hstrong : ∀ (f : Fin m → E → ℝ),
      (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) →
        eLpNorm (multilinearMaximalFunction μ f) (ENNReal.ofReal (multipleWeightExp p))
            (μ.withDensity (multipleWeightProduct p w)) ≤
          (C : ℝ≥0∞) * ∏ j : Fin m,
            eLpNorm (fun x ↦ ‖f j x‖ₑ) (ENNReal.ofReal (p j)) (μ.withDensity (w j))) :
    IsMultipleMuckenhouptWeight μ p w := by
  set P := multipleWeightExp p
  have hP_pos : 0 < P := multipleWeightExp_pos fun j ↦ zero_lt_one.trans (hp j)
  refine isMultipleMuckenhouptWeight_of_weak_multilinearMaximalFunction_le (fun j ↦ (hp j).le)
    hw_meas hw_pos (C := C) fun f hf t ↦ le_trans ?_ (hstrong f hf)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hP_pos).ne'
      ENNReal.ofReal_ne_top (measurable_multilinearMaximalFunction μ f).aestronglyMeasurable,
    ENNReal.toReal_ofReal hP_pos.le]
  simp only [eNorm_eq_self]
  have hmarkov : t ^ P * (μ.withDensity (multipleWeightProduct p w))
      {x | t < multilinearMaximalFunction μ f x} ≤
      ∫⁻ x, multilinearMaximalFunction μ f x ^ P
        ∂(μ.withDensity (multipleWeightProduct p w)) :=
    ((setLIntegral_const _ _).symm.trans_le (setLIntegral_mono'
      (measurableSet_lt measurable_const (measurable_multilinearMaximalFunction μ f))
      fun _ hx ↦ ENNReal.rpow_le_rpow hx.le hP_pos.le)).trans (setLIntegral_le_lintegral _ _)
  have hr := ENNReal.rpow_le_rpow hmarkov (show 0 ≤ 1 / P by positivity)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP_pos.ne', ENNReal.rpow_one] at hr

/-- **LOPTT strong-type characterization of multiple Muckenhoupt weights** (`1 < p_j < ∞`):
on a finite-dimensional real normed space with additive Haar measure `μ`, for a.e.-measurable
positive finite weights `w`, `IsMultipleMuckenhouptWeight μ p w` holds if and only if
`multilinearMaximalFunction μ` is uniformly strong-type `(p₁, ..., pₘ) → P` bounded. -/
theorem isMultipleMuckenhouptWeight_iff_strong_multilinearMaximalFunction [NeZero m]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : Fin m → ℝ} (hp : ∀ j, 1 < p j)
    {w : Fin m → E → ℝ≥0∞} (hw_meas : ∀ j, AEMeasurable (w j) μ)
    (hw_pos : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) :
    IsMultipleMuckenhouptWeight μ p w ↔
      ∃ C : ℝ≥0, ∀ (f : Fin m → E → ℝ),
        (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) →
          eLpNorm (multilinearMaximalFunction μ f) (ENNReal.ofReal (multipleWeightExp p))
              (μ.withDensity (multipleWeightProduct p w)) ≤
            (C : ℝ≥0∞) * ∏ j : Fin m,
              eLpNorm (fun x ↦ ‖f j x‖ₑ) (ENNReal.ofReal (p j)) (μ.withDensity (w j)) :=
  ⟨fun hw ↦ let ⟨C, _, hC⟩ :=
      exists_eLpNorm_multilinearMaximalFunction_withDensity_le (F := ℝ) hp hw; ⟨C, hC⟩,
    fun ⟨_, hC⟩ ↦ isMultipleMuckenhouptWeight_of_strong_multilinearMaximalFunction_le hp hw_meas
      hw_pos hC⟩

end ConverseAndCharacterization

/-! ### Nontrivial Positive and Negative Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: for every `m ≥ 1` and `1 < p_1, ..., p_m < ∞`, there exists a
weight tuple `w` for which `multilinearMaximalFunction volume` satisfies the strong-type
`(p₁, ..., pₘ) → P` weighted bound. -/
theorem exists_eLpNorm_multilinearMaximalFunction_withDensity_real {m : ℕ} [NeZero m]
    {p : Fin m → ℝ} (hp : ∀ j, 1 < p j) :
    ∃ (w : Fin m → ℝ → ℝ≥0∞) (C : ℝ≥0), 0 < C ∧
      ∀ (f : Fin m → ℝ → ℝ),
        (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) (volume : Measure ℝ)) →
          eLpNorm (multilinearMaximalFunction (volume : Measure ℝ) f)
              (ENNReal.ofReal (multipleWeightExp p))
              ((volume : Measure ℝ).withDensity (multipleWeightProduct p w)) ≤
            (C : ℝ≥0∞) * ∏ j : Fin m,
              eLpNorm (fun x ↦ ‖f j x‖ₑ) (ENNReal.ofReal (p j))
                ((volume : Measure ℝ).withDensity (w j)) := by
  refine ⟨fun _ _ ↦ 1, ?_⟩
  exact exists_eLpNorm_multilinearMaximalFunction_withDensity_le hp
    (isMultipleMuckenhouptWeight_const volume (fun j ↦ (hp j).le) zero_lt_one ENNReal.one_lt_top)

/-- Negative witness on `ℝ`: for every `m ≥ 1` and `1 < p_1, ..., p_m < ∞`, there exists a tuple
of positive finite measurable weights `w` for which no strong-type `(p₁, ..., pₘ) → P` weighted
bound for `multilinearMaximalFunction volume` holds. -/
theorem exists_not_eLpNorm_multilinearMaximalFunction_withDensity_real {m : ℕ} [NeZero m]
    {p : Fin m → ℝ} (hp : ∀ j, 1 < p j) :
    ∃ w : Fin m → ℝ → ℝ≥0∞,
      (∀ j, AEMeasurable (w j) (volume : Measure ℝ)) ∧
      (∀ j, ∀ᵐ x ∂(volume : Measure ℝ), 0 < w j x ∧ w j x < ∞) ∧
      ¬ ∃ C : ℝ≥0, ∀ (f : Fin m → ℝ → ℝ),
        (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) (volume : Measure ℝ)) →
          eLpNorm (multilinearMaximalFunction (volume : Measure ℝ) f)
              (ENNReal.ofReal (multipleWeightExp p))
              ((volume : Measure ℝ).withDensity (multipleWeightProduct p w)) ≤
            (C : ℝ≥0∞) * ∏ j : Fin m,
              eLpNorm (fun x ↦ ‖f j x‖ₑ) (ENNReal.ofReal (p j))
                ((volume : Measure ℝ).withDensity (w j)) := by
  obtain ⟨w, hw_meas, hw_pos, hw_not⟩ :=
    exists_not_isMultipleMuckenhouptWeight_real (m := m) (fun j ↦ (hp j).le)
  exact ⟨w, hw_meas, hw_pos, fun h ↦ hw_not
    ((isMultipleMuckenhouptWeight_iff_strong_multilinearMaximalFunction hp hw_meas hw_pos).mpr h)⟩

end Witnesses

end MeasureTheory

end
