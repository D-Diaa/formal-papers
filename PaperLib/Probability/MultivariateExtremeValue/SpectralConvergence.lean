module

public import PaperLib.Probability.MultivariateExtremeValue.RegularVariation

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# de Haan–Resnick (1977) Spectral Convergence Equivalence

This module proves the four-way de Haan–Resnick (1977) spectral convergence equivalence on
`Fin d → ℝ` (`[NeZero d]`) for nonnegative probability laws `∀ᵐ z ∂μ, ∀ i, 0 ≤ z i`, together
with domain-authentic self-max-stable and sharpness witnesses:

1. **Pseudo-angular convergence to regular variation (`tendsto_regVar_of_spectral`)**:
   partitioning the simplex by continuity levels of the continuous angular radius
   `φ(w) = (sup_i w_i / x_i)⁻¹` proves regular variation of `μ` against `exponentMeasure H`
   on `(0, ∞)^d`.
2. **Four-way TFAE**: `tfae_blockMaxLaw_sublevel_regVar`,
   `tfae_deHaanResnick_spectralConvergence`, `tendsto_blockMaxLaw_iff_spectral`, and
   `tendsto_condPseudoAngleLaw_of_tendsto_blockMaxLaw`.
3. **Domain-authentic and sharpness witnesses**: exact block-maximum stability
   `normBlockMax_mevMeasure_eq`, satisfaction of all four equivalence conditions on `mevMeasure H`
   (`deHaanResnick_mevMeasure`), separation between `perfectDepAngularMeasure 2` and
   `indepAngularMeasure 2`, radial tail-scale sharpness, and a non-nonnegative coordinate
   counterexample demonstrating why `∀ᵐ z ∂μ, ∀ i, 0 ≤ z i` cannot be dropped.

## Main declarations

* `ProbabilityTheory.tendsto_regVar_of_spectral`,
  `ProbabilityTheory.tfae_blockMaxLaw_sublevel_regVar`,
  `ProbabilityTheory.tfae_deHaanResnick_spectralConvergence`,
  `ProbabilityTheory.tendsto_blockMaxLaw_iff_spectral`,
  `ProbabilityTheory.tendsto_condPseudoAngleLaw_of_tendsto_blockMaxLaw`.
* `ProbabilityTheory.normBlockMax_mevMeasure_eq`,
  `ProbabilityTheory.blockMaxLaw_mevMeasure_eq`,
  `ProbabilityTheory.deHaanResnick_mevMeasure`,
  `ProbabilityTheory.not_tendsto_condPseudoAngleLaw_perfectDep_to_indep`,
  `ProbabilityTheory.exists_tendsto_condPseudoAngleLaw_not_tendsto_blockMaxLaw`,
  `ProbabilityTheory.exists_neg_coord_spectral_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Radial–Angular Spectral Convergence Implies Regular Variation -/

/-- Under coordinatewise nonnegativity in `[NeZero d]`, radial tail regularity
`u * μ.real {z | u < pseudoRadius z} → d` together with weak convergence
`condPseudoAngleLaw μ u → H` implies multivariate regular variation against `exponentMeasure H`
on `(0, ∞)^d`. -/
theorem tendsto_regVar_of_spectral {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ z ∂μ, ∀ i : Fin d, 0 ≤ z i)
    (hR : Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | u < pseudoRadius z}) atTop (𝓝 (d : ℝ)))
    (hW : Tendsto (condPseudoAngleLaw μ) atTop (𝓝 H.toProbabilityMeasure)) :
    ∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
      Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | ∃ i, u * x i < z i})
        atTop (𝓝 (exponentMeasure H x)) := by
  intro x hx
  have hd : 0 < d := NeZero.pos d
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let m_x : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  let M_x : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  have hm_x : 0 < m_x := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hx i
  have hM_x : 0 < M_x := (hx 0).trans_le (Finset.le_sup' x (Finset.mem_univ 0))
  let ψ : (Fin d → ℝ) → ℝ := fun w ↦
    max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i / x i) (((d : ℝ) * M_x)⁻¹)
  let φ : (Fin d → ℝ) → ℝ := fun w ↦ (ψ w)⁻¹
  have hψ_pos (w : Fin d → ℝ) : 0 < ψ w :=
    lt_of_lt_of_le (inv_pos.mpr (mul_pos hdR hM_x)) (le_max_right _ _)
  have hφ_pos (w : Fin d → ℝ) : 0 < φ w := inv_pos.mpr (hψ_pos w)
  have hψ_cont : Continuous ψ :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      ((continuous_apply i : Continuous fun w : Fin d → ℝ ↦ w i).div_const (x i))).max
      continuous_const
  have hφ_cont : Continuous φ := hψ_cont.inv₀ fun w ↦ (hψ_pos w).ne'
  have hψ_simplex {w : Fin d → ℝ} (hw : w ∈ simplexSet d) :
      ψ w = Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i / x i := by
    have hex : ∃ i : Fin d, (d : ℝ)⁻¹ ≤ w i := by
      by_contra hnot
      push Not at hnot
      have hlt : ∑ i : Fin d, w i < ∑ _i : Fin d, (d : ℝ)⁻¹ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hnot i
      rw [(mem_simplexSet_iff.mp hw).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_inv_cancel₀ hdR.ne'] at hlt
      exact lt_irrefl 1 hlt
    obtain ⟨i₀, hi₀⟩ := hex
    have hge : ((d : ℝ) * M_x)⁻¹ ≤ w i₀ / x i₀ := by
      rw [mul_inv, div_eq_mul_inv]
      exact mul_le_mul hi₀ (inv_anti₀ (hx i₀) (Finset.le_sup' x (Finset.mem_univ i₀)))
        (inv_nonneg.mpr hM_x.le) ((inv_nonneg.mpr hdR.le).trans hi₀)
    exact max_eq_left (hge.trans (Finset.le_sup' (fun i ↦ w i / x i) (Finset.mem_univ i₀)))
  have hφ_bounds {w : Fin d → ℝ} (hw : w ∈ simplexSet d) :
      m_x ≤ φ w ∧ φ w ≤ (d : ℝ) * M_x := by
    have h1 : ψ w ≤ m_x⁻¹ := by
      rw [hψ_simplex hw]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [div_eq_mul_inv]
      calc w i * (x i)⁻¹ ≤ 1 * m_x⁻¹ :=
            mul_le_mul (mem_Icc_of_mem_simplexSet hw i).2
              (inv_anti₀ hm_x (Finset.inf'_le x (Finset.mem_univ i)))
              (inv_nonneg.mpr (hx i).le) zero_le_one
        _ = m_x⁻¹ := one_mul _
    have h2 : ((d : ℝ) * M_x)⁻¹ ≤ ψ w := le_max_right _ _
    exact ⟨(le_inv_comm₀ (hψ_pos w) hm_x).mp h1, (inv_le_comm₀ (mul_pos hdR hM_x) (hψ_pos w)).mp h2⟩
  have hevent_iff {u : ℝ} (hu : 0 < u) {z : Fin d → ℝ} (hz : ∀ i : Fin d, 0 ≤ z i) :
      (∃ i : Fin d, u * x i < z i) ↔ u * φ (pseudoAngle z) < pseudoRadius z := by
    constructor
    · rintro ⟨i, hi⟩
      have hzi : 0 < z i := (mul_pos hu (hx i)).trans hi
      have hrz : 0 < pseudoRadius z := by
        rw [pseudoRadius_def]
        exact hzi.trans_le (Finset.single_le_sum (fun j _ ↦ hz j) (Finset.mem_univ i))
      have hw : pseudoAngle z ∈ simplexSet d := pseudoAngle_mem_simplexSet hz hrz
      have hlt1 : u < pseudoRadius z * (pseudoAngle z i / x i) := by
        have hz_eq : pseudoRadius z * pseudoAngle z i = z i := by
          rw [pseudoAngle_def, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrz.ne',
            one_mul]
        rw [mul_div_assoc', hz_eq]
        exact (lt_div_iff₀ (hx i)).mpr hi
      have hlt2 : u < pseudoRadius z * ψ (pseudoAngle z) := by
        rw [hψ_simplex hw]
        exact hlt1.trans_le (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ pseudoAngle z j / x j) (Finset.mem_univ i)) hrz.le)
      dsimp [φ]
      rwa [mul_inv_lt_iff₀' (hψ_pos _), mul_comm]
    · intro hlt
      have hrz : 0 < pseudoRadius z := (mul_pos hu (hφ_pos _)).trans hlt
      have hw : pseudoAngle z ∈ simplexSet d := pseudoAngle_mem_simplexSet hz hrz
      have hlt2 : u < pseudoRadius z * ψ (pseudoAngle z) := by
        dsimp [φ] at hlt
        rwa [mul_inv_lt_iff₀' (hψ_pos _), mul_comm] at hlt
      rw [hψ_simplex hw] at hlt2
      have hlt3 : u / pseudoRadius z <
          Finset.univ.sup' Finset.univ_nonempty fun i ↦ pseudoAngle z i / x i :=
        (div_lt_iff₀' hrz).mpr hlt2
      obtain ⟨i, _, hi⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hlt3
      refine ⟨i, ?_⟩
      have hz_eq : pseudoRadius z * pseudoAngle z i = z i := by
        rw [pseudoAngle_def, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrz.ne',
          one_mul]
      rw [div_lt_div_iff₀ hrz (hx i), mul_comm (pseudoAngle z i)] at hi
      rwa [hz_eq] at hi
  let νH : Measure ℝ := H.measure.map φ
  have : IsProbabilityMeasure νH := inferInstance
  let D : Set ℝ := {s : ℝ | ContinuousAt (cdf νH) s}
  have hD_dense : Dense D := by
    have hc : Set.Countable {s : ℝ | ¬ContinuousAt (cdf νH) s} :=
      (cdf νH).mono.countable_not_continuousAt
    simpa [D, Set.compl_ofPred] using Set.Countable.dense_compl ℝ hc
  have hD_null {s : ℝ} (hs : s ∈ D) : H.measure (φ ⁻¹' {s}) = 0 := by
    rw [← Measure.map_apply hφ_cont.measurable (measurableSet_singleton s)]
    exact (Measure.continuousAt_cdf_iff νH s).mp hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s₀, ⟨hs₀_lo, hs₀_hi⟩, hs₀_D⟩ :=
    hD_dense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr (half_lt_self hm_x))
  obtain ⟨s_end, hs_end_gt, hs_end_D⟩ :=
    hD_dense.inter_open_nonempty _ isOpen_Ioi (nonempty_Ioi (a := (d : ℝ) * M_x))
  have hs₀_pos : 0 < s₀ := (half_pos hm_x).trans hs₀_lo
  have hs₀_lt_end : s₀ < s_end := hs₀_hi.trans (calc
    m_x ≤ x 0 := Finset.inf'_le x (Finset.mem_univ 0)
    _ ≤ M_x := Finset.le_sup' x (Finset.mem_univ 0)
    _ = 1 * M_x := (one_mul _).symm
    _ ≤ (d : ℝ) * M_x := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hd) hM_x.le
    _ < s_end := hs_end_gt)
  let δ : ℝ := min (ε * s₀ ^ 2 / (8 * (d : ℝ))) 1
  have hδ_pos : 0 < δ := by positivity
  let N : ℕ := Nat.ceil ((s_end - s₀) / (δ / 2)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let step : ℝ := (s_end - s₀) / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hs₀_lt_end) (Nat.cast_pos.mpr hN_pos)
  have hstep_lt : step < δ / 2 := by
    have hlt : (s_end - s₀) / (δ / 2) < (N : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    rwa [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos), ← div_lt_iff₀' (half_pos hδ_pos)]
  have hgrid (k : Fin (N + 1)) : ∃ t ∈ D,
      (k.1 = 0 → t = s₀) ∧ (k.1 = N → t = s_end) ∧
      (s₀ + (k.1 : ℝ) * step - step / 4 ≤ t ∧ t ≤ s₀ + (k.1 : ℝ) * step + step / 4) := by
    by_cases hk0 : k.1 = 0
    · refine ⟨s₀, hs₀_D, fun _ ↦ rfl, fun hN ↦ absurd (hk0.symm.trans hN) hN_pos.ne, ?_⟩
      simp only [hk0, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨by linarith, by linarith⟩
    · by_cases hkN : k.1 = N
      · refine ⟨s_end, hs_end_D, fun h0 ↦ absurd h0 hk0, fun _ ↦ rfl, ?_⟩
        have hstepN : (N : ℝ) * step = s_end - s₀ :=
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')
        rw [hkN, hstepN]
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨t, ⟨ht1, ht2⟩, htD⟩ := hD_dense.inter_open_nonempty _ isOpen_Ioo
          (nonempty_Ioo.mpr (by linarith : s₀ + (k.1 : ℝ) * step - step / 4 <
            s₀ + (k.1 : ℝ) * step + step / 4))
        exact ⟨t, htD, fun h0 ↦ absurd h0 hk0, fun hN ↦ absurd hN hkN, ht1.le, ht2.le⟩
  choose t htD ht0 htN ht_bnd using hgrid
  have ht_zero : t 0 = s₀ := ht0 0 rfl
  have ht_last : t ⟨N, Nat.lt_succ_self N⟩ = s_end := htN ⟨N, Nat.lt_succ_self N⟩ rfl
  have ht_mono : ∀ k : Fin N, t k.castSucc < t k.succ := fun k ↦ by
    have h1 := (ht_bnd k.castSucc).2
    have h2 := (ht_bnd k.succ).1
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2
    linarith
  have ht_gap : ∀ k : Fin N, t k.succ - t k.castSucc < δ := fun k ↦ by
    have h1 := (ht_bnd k.castSucc).1
    have h2 := (ht_bnd k.succ).2
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2
    linarith
  have ht_pos (k : Fin (N + 1)) : s₀ ≤ t k := by
    have h1 := (ht_bnd k).1
    have hkn : (0 : ℝ) ≤ (k.1 : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
    by_cases hk0 : k.1 = 0
    · rw [ht0 k hk0]
    · have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      nlinarith
  let B (k : Fin N) : Set (Fin d → ℝ) := {w | t k.castSucc < φ w ∧ φ w ≤ t k.succ}
  have hB_meas (k : Fin N) : MeasurableSet (B k) :=
    (measurableSet_lt measurable_const hφ_cont.measurable).inter
      (measurableSet_le hφ_cont.measurable measurable_const)
  have hB_null_frontier (k : Fin N) : H.measure (frontier (B k)) = 0 := by
    have h_open : {w : Fin d → ℝ | t k.castSucc < φ w ∧ φ w < t k.succ} ⊆ interior (B k) :=
      interior_maximal (fun w ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩)
        ((isOpen_lt continuous_const hφ_cont).inter (isOpen_lt hφ_cont continuous_const))
    have h_closed : closure (B k) ⊆ {w : Fin d → ℝ | t k.castSucc ≤ φ w ∧ φ w ≤ t k.succ} :=
      ((isClosed_le continuous_const hφ_cont).inter
        (isClosed_le hφ_cont continuous_const)).closure_subset_iff.mpr
        fun w ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩
    have hfr : frontier (B k) ⊆ φ ⁻¹' {t k.castSucc} ∪ φ ⁻¹' {t k.succ} := fun w hw ↦ by
      have hcl := h_closed hw.1
      by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, not_or] at hnot
      exact hw.2 (h_open ⟨lt_of_le_of_ne hcl.1 (Ne.symm hnot.1),
        lt_of_le_of_ne hcl.2 hnot.2⟩)
    exact measure_mono_null hfr
      (measure_union_null (hD_null (htD k.castSucc)) (hD_null (htD k.succ)))
  have hB_disj : Pairwise fun k₁ k₂ : Fin N ↦ Disjoint (B k₁) (B k₂) :=
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun w h1 h2 ↦ by
    have h_mono : ∀ m n : ℕ, (hm : m < N + 1) → (hn : n < N + 1) → m ≤ n →
        t ⟨m, hm⟩ ≤ t ⟨n, hn⟩ := by
      intro m n hm hn hmn
      induction hmn with
      | refl => exact le_refl _
      | @step p hp ih =>
        exact (ih (Nat.lt_of_succ_lt hn)).trans (ht_mono ⟨p, Nat.lt_of_succ_lt_succ hn⟩).le
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : t k₁.succ ≤ t k₂.castSucc :=
        h_mono k₁.succ.1 k₂.castSucc.1 k₁.succ.2 k₂.castSucc.2 (Nat.succ_le_of_lt hlt)
      linarith [h1.2, h2.1]
    · have hle : t k₂.succ ≤ t k₁.castSucc :=
        h_mono k₂.succ.1 k₁.castSucc.1 k₂.succ.2 k₁.castSucc.2 (Nat.succ_le_of_lt hlt)
      linarith [h2.2, h1.1]
  have hB_union_ae : ∀ᵐ w ∂H.measure, w ∈ ⋃ k : Fin N, B k := by
    filter_upwards [H.ae_mem_simplexSet] with w hw
    have ⟨hlo, hhi⟩ := hφ_bounds hw
    have hmem_Ioc : φ w ∈ Set.Ioc (t 0) (t ⟨N, Nat.lt_succ_self N⟩) := by
      rw [ht_zero, ht_last]; exact ⟨hs₀_hi.trans_le hlo, hhi.trans hs_end_gt.le⟩
    have hcov : ∀ m (hm : m ≤ N), φ w ∈ Set.Ioc (t 0) (t ⟨m, Nat.lt_succ_of_le hm⟩) →
        ∃ k : Fin N, k.1 < m ∧ w ∈ B k := by
      intro m hm hmem
      induction m with
      | zero => exact False.elim (lt_irrefl (t 0) (hmem.1.trans_le hmem.2))
      | @succ m ih =>
        have hm_ltN : m < N := hm
        by_cases hgt : t ⟨m, Nat.lt_succ_of_lt hm_ltN⟩ < φ w
        · exact ⟨⟨m, hm_ltN⟩, Nat.lt_succ_self m, hgt, hmem.2⟩
        · obtain ⟨k, hk_lt, hwk⟩ := ih (Nat.le_of_succ_le hm) ⟨hmem.1, not_lt.mp hgt⟩
          exact ⟨k, hk_lt.trans (Nat.lt_succ_self m), hwk⟩
    obtain ⟨k, _, hwk⟩ := hcov N le_rfl hmem_Ioc
    exact Set.mem_iUnion.mpr ⟨k, hwk⟩
  have hpiece_lim (k : Fin N) (r : ℝ) (hr : 0 < r) :
      Tendsto (fun u : ℝ ↦
          u * μ.real {z : Fin d → ℝ | u * r < pseudoRadius z ∧ pseudoAngle z ∈ B k})
        atTop (𝓝 (((d : ℝ) / r) * H.measure.real (B k))) := by
    have hmul_top : Tendsto (fun u : ℝ ↦ u * r) atTop atTop :=
      tendsto_id.atTop_mul_const hr
    have hR_r : Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | u * r < pseudoRadius z})
        atTop (𝓝 ((d : ℝ) / r)) := by
      have h1 := ((hR.comp hmul_top).div_const r)
      refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u _ ↦ ?_)
      dsimp only [Function.comp_def]
      field_simp [hr.ne']
    have hW_r : Tendsto (fun u : ℝ ↦ ((condPseudoAngleLaw μ (u * r) : ProbabilityMeasure _) :
        Measure _).real (B k)) atTop (𝓝 (H.measure.real (B k))) := by
      have hmeas := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
        (hW.comp hmul_top) (hB_null_frontier k)
      simpa only [Function.comp_def, measureReal_def, AngularMeasure.coe_toProbabilityMeasure]
        using (ENNReal.tendsto_toReal (measure_ne_top H.measure _)).comp hmeas
    refine (hR_r.mul hW_r).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hR_r.eventually (Ioi_mem_nhds
        (by linarith [div_pos hdR hr] : ((d : ℝ) / r) / 2 < (d : ℝ) / r))]
      with u hu hpos_u
    have hpos_real : 0 < μ.real {z : Fin d → ℝ | u * r < pseudoRadius z} := by
      by_contra hle
      have h0 : μ.real {z : Fin d → ℝ | u * r < pseudoRadius z} = 0 :=
        le_antisymm (not_lt.mp hle) measureReal_nonneg
      rw [h0, mul_zero] at hpos_u
      linarith [div_pos hdR hr]
    have hpos_meas : 0 < μ {z : Fin d → ℝ | u * r < pseudoRadius z} := by
      by_contra hle
      have h0 : μ {z : Fin d → ℝ | u * r < pseudoRadius z} = 0 :=
        le_antisymm (not_lt.mp hle) bot_le
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos_real
      exact lt_irrefl 0 hpos_real
    have hm_r : MeasurableSet {z : Fin d → ℝ | u * r < pseudoRadius z} :=
      measurableSet_lt measurable_const measurable_pseudoRadius
    rw [coe_condPseudoAngleLaw_of_pos μ hpos_meas,
      map_measureReal_apply measurable_pseudoAngle (hB_meas k)]
    rw [show μ[|{z : Fin d → ℝ | u * r < pseudoRadius z}].real (pseudoAngle ⁻¹' B k) =
        (μ {z : Fin d → ℝ | u * r < pseudoRadius z}).toReal⁻¹ *
          μ.real ({z : Fin d → ℝ | u * r < pseudoRadius z} ∩ pseudoAngle ⁻¹' B k) by
      rw [measureReal_def, cond_apply hm_r, ENNReal.toReal_mul, ENNReal.toReal_inv,
        measureReal_def]]
    rw [← mul_assoc (u * μ.real _), mul_assoc u, ← measureReal_def,
      mul_inv_cancel₀ hpos_real.ne', mul_one]
    rfl
  let Lsum : ℝ := ∑ k : Fin N, ((d : ℝ) / t k.succ) * H.measure.real (B k)
  let Usum : ℝ := ∑ k : Fin N, ((d : ℝ) / t k.castSucc) * H.measure.real (B k)
  have hsum_B_le : ∑ k : Fin N, H.measure.real (B k) = 1 := by
    rw [← measureReal_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hB_disj hne)
      (fun k _ ↦ hB_meas k) (fun k _ ↦ measure_ne_top _ _)]
    have huniv : (⋃ k ∈ (Finset.univ : Finset (Fin N)), B k) = ⋃ k : Fin N, B k := by simp
    rw [huniv]
    have hU : H.measure (⋃ k : Fin N, B k) = 1 := by
      rw [← measure_univ (μ := H.measure)]
      exact measure_congr (hB_union_ae.mono fun _ hw ↦ ⟨fun _ ↦ trivial, fun _ ↦ hw⟩)
    rw [measureReal_def, hU, ENNReal.toReal_one]
  have hLU_gap : Usum - Lsum < ε / 4 := by
    have hterm (k : Fin N) : ((d : ℝ) / t k.castSucc) * H.measure.real (B k) -
        ((d : ℝ) / t k.succ) * H.measure.real (B k) ≤
        ((d : ℝ) * (δ / s₀ ^ 2)) * H.measure.real (B k) := by
      have hk1 : s₀ ≤ t k.castSucc := ht_pos k.castSucc
      have hk2 : s₀ ≤ t k.succ := ht_pos k.succ
      have hdiff : (d : ℝ) / t k.castSucc - (d : ℝ) / t k.succ =
          (d : ℝ) * (t k.succ - t k.castSucc) / (t k.castSucc * t k.succ) := by
        field_simp [(hs₀_pos.trans_le hk1).ne', (hs₀_pos.trans_le hk2).ne']
      rw [← sub_mul, hdiff]
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hdR.le
      rw [sq]
      exact div_le_div₀ hδ_pos.le (ht_gap k).le (by positivity)
        (mul_le_mul hk1 hk2 hs₀_pos.le (hs₀_pos.trans_le hk1).le)
    have hbound : (d : ℝ) * (δ / s₀ ^ 2) ≤ ε / 8 := by
      calc (d : ℝ) * (δ / s₀ ^ 2)
          ≤ (d : ℝ) * ((ε * s₀ ^ 2 / (8 * (d : ℝ))) / s₀ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) hdR.le
        _ = ε / 8 := by field_simp [hdR.ne', hs₀_pos.ne']
    calc Usum - Lsum = ∑ k : Fin N, (((d : ℝ) / t k.castSucc) * H.measure.real (B k) -
          ((d : ℝ) / t k.succ) * H.measure.real (B k)) := by
          dsimp [Usum, Lsum]; rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ k : Fin N, ((d : ℝ) * (δ / s₀ ^ 2)) * H.measure.real (B k) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (d : ℝ) * (δ / s₀ ^ 2) * ∑ k : Fin N, H.measure.real (B k) := by
          rw [← Finset.mul_sum]
      _ = (d : ℝ) * (δ / s₀ ^ 2) := by rw [hsum_B_le, mul_one]
      _ ≤ ε / 8 := hbound
      _ < ε / 4 := by linarith
  have hEM_in : Lsum ≤ exponentMeasure H x ∧ exponentMeasure H x ≤ Usum := by
    rw [exponentMeasure_of_pos H hd]
    have hψ_ae : (fun w : Fin d → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i / x i)
        =ᵐ[H.measure] fun w ↦ (φ w)⁻¹ := by
      filter_upwards [H.ae_mem_simplexSet] with w hw
      rw [← hψ_simplex hw, inv_inv]
    have hint_φ : Integrable (fun w ↦ (φ w)⁻¹) H.measure :=
      (integrable_sup_div H hd x).congr hψ_ae
    rw [integral_congr_ae hψ_ae]
    have hsplit_int : ∫ w, (φ w)⁻¹ ∂H.measure =
        ∑ k : Fin N, ∫ w in B k, (φ w)⁻¹ ∂H.measure := by
      have hae_sum : (fun w ↦ (φ w)⁻¹) =ᵐ[H.measure]
          fun w ↦ ∑ k : Fin N, (B k).indicator (fun w ↦ (φ w)⁻¹) w := by
        filter_upwards [hB_union_ae] with w hw
        obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hw
        symm
        rw [Finset.sum_eq_single k₀]
        · exact Set.indicator_of_mem hk₀ _
        · intro k _ hne
          exact Set.indicator_of_notMem (Set.disjoint_right.mp (hB_disj hne) hk₀) _
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
      have hint_ind : ∀ k ∈ (Finset.univ : Finset (Fin N)),
          Integrable (fun w ↦ (B k).indicator (fun w ↦ (φ w)⁻¹) w) H.measure :=
        fun k _ ↦ hint_φ.indicator (hB_meas k)
      rw [integral_congr_ae hae_sum, integral_finsetSum Finset.univ hint_ind]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact integral_indicator (hB_meas k)
    rw [hsplit_int, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun k _ ↦ ?_, Finset.sum_le_sum fun k _ ↦ ?_⟩
    · have hlo : ∫ _ in B k, (t k.succ)⁻¹ ∂H.measure ≤ ∫ w in B k, (φ w)⁻¹ ∂H.measure := by
        refine integral_mono_ae integrableOn_const hint_φ.integrableOn ?_
        filter_upwards [ae_restrict_mem (hB_meas k)] with w hw
        exact inv_anti₀ (hφ_pos w) hw.2
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hlo
      calc ((d : ℝ) / t k.succ) * H.measure.real (B k)
          = (d : ℝ) * ((t k.succ)⁻¹ * H.measure.real (B k)) := by ring
        _ ≤ (d : ℝ) * ∫ w in B k, (φ w)⁻¹ ∂H.measure :=
            mul_le_mul_of_nonneg_left hlo hdR.le
    · have hhi : ∫ w in B k, (φ w)⁻¹ ∂H.measure ≤ ∫ _ in B k, (t k.castSucc)⁻¹ ∂H.measure := by
        refine integral_mono_ae hint_φ.integrableOn integrableOn_const ?_
        filter_upwards [ae_restrict_mem (hB_meas k)] with w hw
        exact inv_anti₀ (hs₀_pos.trans_le (ht_pos k.castSucc)) hw.1.le
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hhi
      calc (d : ℝ) * ∫ w in B k, (φ w)⁻¹ ∂H.measure
          ≤ (d : ℝ) * ((t k.castSucc)⁻¹ * H.measure.real (B k)) :=
            mul_le_mul_of_nonneg_left hhi hdR.le
        _ = ((d : ℝ) / t k.castSucc) * H.measure.real (B k) := by ring
  have hL_tend : Tendsto (fun u : ℝ ↦ ∑ k : Fin N, u *
        μ.real {z : Fin d → ℝ | u * t k.succ < pseudoRadius z ∧ pseudoAngle z ∈ B k})
      atTop (𝓝 Lsum) :=
    tendsto_finsetSum Finset.univ fun k _ ↦
      hpiece_lim k (t k.succ) (hs₀_pos.trans_le (ht_pos k.succ))
  have hU_tend : Tendsto (fun u : ℝ ↦ ∑ k : Fin N, u *
        μ.real {z : Fin d → ℝ | u * t k.castSucc < pseudoRadius z ∧ pseudoAngle z ∈ B k})
      atTop (𝓝 Usum) :=
    tendsto_finsetSum Finset.univ fun k _ ↦
      hpiece_lim k (t k.castSucc) (hs₀_pos.trans_le (ht_pos k.castSucc))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Metric.tendsto_nhds.mp hL_tend) (ε / 4) (by positivity),
    (Metric.tendsto_nhds.mp hU_tend) (ε / 4) (by positivity)] with u hu hLu hUu
  let E : Set (Fin d → ℝ) := {z | ∃ i : Fin d, u * x i < z i}
  let L_sets (k : Fin N) : Set (Fin d → ℝ) :=
    {z | u * t k.succ < pseudoRadius z ∧ pseudoAngle z ∈ B k}
  let U_sets (k : Fin N) : Set (Fin d → ℝ) :=
    {z | u * t k.castSucc < pseudoRadius z ∧ pseudoAngle z ∈ B k}
  have hL_disj : Pairwise fun k₁ k₂ : Fin N ↦ Disjoint (L_sets k₁) (L_sets k₂) :=
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦
      Set.disjoint_left.mp (hB_disj hne) hz1.2 hz2.2
  have hU_disj : Pairwise fun k₁ k₂ : Fin N ↦ Disjoint (U_sets k₁) (U_sets k₂) :=
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦
      Set.disjoint_left.mp (hB_disj hne) hz1.2 hz2.2
  have hL_sub : ∀ᵐ z ∂μ, z ∈ (⋃ k : Fin N, L_sets k) → z ∈ E :=
    hnn.mono fun z hz_nn hzm ↦ by
      obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hzm
      exact (hevent_iff hu hz_nn).mpr ((mul_le_mul_of_nonneg_left hzk.2.2 hu.le).trans_lt hzk.1)
  have hU_sup : ∀ᵐ z ∂μ, z ∈ E → z ∈ ⋃ k : Fin N, U_sets k :=
    hnn.mono fun z hz_nn hzE ↦ by
      have hlt : u * φ (pseudoAngle z) < pseudoRadius z := (hevent_iff hu hz_nn).mp hzE
      have hrz : 0 < pseudoRadius z := (mul_pos hu (hφ_pos _)).trans hlt
      have hw : pseudoAngle z ∈ simplexSet d := pseudoAngle_mem_simplexSet hz_nn hrz
      have ⟨hlo, hhi⟩ := hφ_bounds hw
      have hmem_Ioc : φ (pseudoAngle z) ∈ Set.Ioc (t 0) (t ⟨N, Nat.lt_succ_self N⟩) := by
        rw [ht_zero, ht_last]; exact ⟨hs₀_hi.trans_le hlo, hhi.trans hs_end_gt.le⟩
      have hcov : ∀ m (hm : m ≤ N),
          φ (pseudoAngle z) ∈ Set.Ioc (t 0) (t ⟨m, Nat.lt_succ_of_le hm⟩) →
          ∃ k : Fin N, k.1 < m ∧ pseudoAngle z ∈ B k := by
        intro m hm hmem
        induction m with
        | zero => exact False.elim (lt_irrefl (t 0) (hmem.1.trans_le hmem.2))
        | @succ m ih =>
          have hm_ltN : m < N := hm
          by_cases hgt : t ⟨m, Nat.lt_succ_of_lt hm_ltN⟩ < φ (pseudoAngle z)
          · exact ⟨⟨m, hm_ltN⟩, Nat.lt_succ_self m, hgt, hmem.2⟩
          · obtain ⟨k, hk_lt, hwk⟩ := ih (Nat.le_of_succ_le hm) ⟨hmem.1, not_lt.mp hgt⟩
            exact ⟨k, hk_lt.trans (Nat.lt_succ_self m), hwk⟩
      obtain ⟨k, _, hwk⟩ := hcov N le_rfl hmem_Ioc
      refine Set.mem_iUnion.mpr ⟨k, ?_, hwk⟩
      exact (mul_lt_mul_of_pos_left hwk.1 hu).trans hlt
  have hmL (k : Fin N) : MeasurableSet (L_sets k) :=
    (measurableSet_lt measurable_const measurable_pseudoRadius).inter
      (measurable_pseudoAngle (hB_meas k))
  have hmU (k : Fin N) : MeasurableSet (U_sets k) :=
    (measurableSet_lt measurable_const measurable_pseudoRadius).inter
      (measurable_pseudoAngle (hB_meas k))
  have hL_le : (∑ k : Fin N, u * μ.real (L_sets k)) ≤ u * μ.real E := by
    have hunivL : (⋃ k ∈ (Finset.univ : Finset (Fin N)), L_sets k) = ⋃ k : Fin N, L_sets k := by
      simp
    rw [← Finset.mul_sum,
      ← measureReal_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hL_disj hne)
        (fun k _ ↦ hmL k) (fun k _ ↦ measure_ne_top _ _),
      hunivL]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hL_sub)) hu.le
  have hU_ge : u * μ.real E ≤ ∑ k : Fin N, u * μ.real (U_sets k) := by
    have hunivU : (⋃ k ∈ (Finset.univ : Finset (Fin N)), U_sets k) = ⋃ k : Fin N, U_sets k := by
      simp
    rw [← Finset.mul_sum,
      ← measureReal_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hU_disj hne)
        (fun k _ ↦ hmU k) (fun k _ ↦ measure_ne_top _ _),
      hunivU]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hU_sup)) hu.le
  rw [Real.dist_eq] at hLu hUu ⊢
  rw [abs_lt]
  exact ⟨by linarith [abs_lt.mp hLu, hEM_in.2], by linarith [abs_lt.mp hUu, hEM_in.1]⟩

/-! ### 2. Main de Haan–Resnick Equivalence Theorems -/

/-- Three-way equivalence for general probability measures `μ` on `Fin d → ℝ` (`[NeZero d]`):
weak convergence of `blockMaxLaw μ (n + 1)` to `mevMeasure H`, pointwise sublevel CDF convergence
to `mevJointCdf H`, and multivariate regular variation against `exponentMeasure H` on `(0, ∞)^d`.
-/
theorem tfae_blockMaxLaw_sublevel_regVar {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    List.TFAE
      [ Tendsto (fun n : ℕ ↦ blockMaxLaw μ (n + 1)) atTop (𝓝 ⟨mevMeasure H, inferInstance⟩)
      , ∀ x : Fin d → ℝ, Tendsto (fun n : ℕ ↦
          ((blockMaxLaw μ (n + 1) : ProbabilityMeasure (Fin d → ℝ)) :
            Measure (Fin d → ℝ)).real {z : Fin d → ℝ | ∀ i, z i ≤ x i})
          atTop (𝓝 (mevJointCdf H x))
      , ∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
          Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | ∃ i, u * x i < z i})
            atTop (𝓝 (exponentMeasure H x)) ] := by
  tfae_have 1 ↔ 2 := tendsto_mevMeasure_iff_forall_sublevel H (fun n : ℕ ↦ blockMaxLaw μ (n + 1))
  tfae_have 2 ↔ 3 := tendsto_blockMaxLaw_sublevel_iff_regVar H μ
  tfae_finish

/-- **de Haan–Resnick (1977) four-way spectral convergence equivalence**: for `[NeZero d]` and
coordinatewise nonnegative probability laws `∀ᵐ z ∂μ, ∀ i, 0 ≤ z i`, weak convergence of
normalized block maxima to `mevMeasure H`, pointwise sublevel convergence to `mevJointCdf H`,
multivariate regular variation against `exponentMeasure H` on `(0, ∞)^d`, and radial tail
regularity `u * μ.real {z | u < pseudoRadius z} → d` together with conditional pseudo-angular
convergence `condPseudoAngleLaw μ u → H` are all equivalent. -/
theorem tfae_deHaanResnick_spectralConvergence {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ z ∂μ, ∀ i : Fin d, 0 ≤ z i) :
    List.TFAE
      [ Tendsto (fun n : ℕ ↦ blockMaxLaw μ (n + 1)) atTop (𝓝 ⟨mevMeasure H, inferInstance⟩)
      , ∀ x : Fin d → ℝ, Tendsto (fun n : ℕ ↦
          ((blockMaxLaw μ (n + 1) : ProbabilityMeasure (Fin d → ℝ)) :
            Measure (Fin d → ℝ)).real {z : Fin d → ℝ | ∀ i, z i ≤ x i})
          atTop (𝓝 (mevJointCdf H x))
      , ∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
          Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | ∃ i, u * x i < z i})
            atTop (𝓝 (exponentMeasure H x))
      , Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | u < pseudoRadius z}) atTop (𝓝 (d : ℝ)) ∧
          Tendsto (condPseudoAngleLaw μ) atTop (𝓝 H.toProbabilityMeasure) ] := by
  tfae_have 1 ↔ 2 := tendsto_mevMeasure_iff_forall_sublevel H (fun n : ℕ ↦ blockMaxLaw μ (n + 1))
  tfae_have 2 ↔ 3 := tendsto_blockMaxLaw_sublevel_iff_regVar H μ
  tfae_have 3 → 4 := fun h3 ↦
    ⟨tendsto_pseudoRadius_of_regVar H μ hnn h3, tendsto_condPseudoAngleLaw_of_regVar H μ hnn h3⟩
  tfae_have 4 → 3 := fun ⟨hR, hW⟩ ↦ tendsto_regVar_of_spectral H μ hnn hR hW
  tfae_finish

/-- Equivalence between weak convergence of normalized block maxima and radial–angular spectral
convergence (`tfae_deHaanResnick_spectralConvergence`, `(1) ↔ (4)`). -/
theorem tendsto_blockMaxLaw_iff_spectral {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ z ∂μ, ∀ i : Fin d, 0 ≤ z i) :
    Tendsto (fun n : ℕ ↦ blockMaxLaw μ (n + 1)) atTop (𝓝 ⟨mevMeasure H, inferInstance⟩) ↔
      Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | u < pseudoRadius z}) atTop (𝓝 (d : ℝ)) ∧
        Tendsto (condPseudoAngleLaw μ) atTop (𝓝 H.toProbabilityMeasure) :=
  (tfae_deHaanResnick_spectralConvergence H μ hnn).out 1 4

/-- Weak convergence of normalized block maxima to `mevMeasure H` implies weak convergence of the
conditional pseudo-angle laws `condPseudoAngleLaw μ u` to `H`. -/
theorem tendsto_condPseudoAngleLaw_of_tendsto_blockMaxLaw {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ z ∂μ, ∀ i : Fin d, 0 ≤ z i)
    (h : Tendsto (fun n : ℕ ↦ blockMaxLaw μ (n + 1)) atTop (𝓝 ⟨mevMeasure H, inferInstance⟩)) :
    Tendsto (condPseudoAngleLaw μ) atTop (𝓝 H.toProbabilityMeasure) :=
  ((tendsto_blockMaxLaw_iff_spectral H μ hnn).mp h).2

/-! ### 3. Domain-Authentic Positive Witness and Sharpness Counterexamples -/

/-- Exact max-stability of `mevMeasure H`: for every `n ≥ 1`, `normBlockMax (mevMeasure H) n` equals
`mevMeasure H`. -/
theorem normBlockMax_mevMeasure_eq {d : ℕ} [NeZero d] (H : AngularMeasure d) {n : ℕ} (hn : 0 < n) :
    normBlockMax (mevMeasure H) n = mevMeasure H := by
  have hsub : ∀ x : Fin d → ℝ,
      ((blockMaxLaw (mevMeasure H) n : ProbabilityMeasure (Fin d → ℝ)) :
        Measure (Fin d → ℝ)).real {z : Fin d → ℝ | ∀ i, z i ≤ x i} = mevJointCdf H x := by
    intro x
    rw [coe_blockMaxLaw, measureReal_normBlockMax_sublevel (mevMeasure H) hn x,
      measureReal_mevMeasure_sublevel H (fun i ↦ (n : ℝ) * x i)]
    exact mevJointCdf_pow_nat H hn x
  have hlim := (tendsto_mevMeasure_iff_forall_sublevel H
    (fun _ : ℕ ↦ blockMaxLaw (mevMeasure H) n) (l := atTop)).mpr fun x ↦ by
      simpa only [hsub x] using (tendsto_const_nhds (x := mevJointCdf H x))
  have heq : blockMaxLaw (mevMeasure H) n = ⟨mevMeasure H, inferInstance⟩ :=
    tendsto_nhds_unique (tendsto_const_nhds (f := atTop)) hlim
  exact congrArg (fun P : ProbabilityMeasure (Fin d → ℝ) ↦ (P : Measure (Fin d → ℝ))) heq

/-- Bundled `ProbabilityMeasure` equality `blockMaxLaw (mevMeasure H) n = ⟨mevMeasure H, _⟩` for
`0 < n`. -/
@[simp]
theorem blockMaxLaw_mevMeasure_eq {d : ℕ} [NeZero d] (H : AngularMeasure d) {n : ℕ} (hn : 0 < n) :
    blockMaxLaw (mevMeasure H) n = ⟨mevMeasure H, inferInstance⟩ :=
  Subtype.ext (normBlockMax_mevMeasure_eq H hn)

/-- Domain-authentic positive witness: for every `[NeZero d]` and `H : AngularMeasure d`,
`mevMeasure H` satisfies all four statements of `tfae_deHaanResnick_spectralConvergence`. -/
theorem deHaanResnick_mevMeasure {d : ℕ} [NeZero d] (H : AngularMeasure d) :
    (∀ᵐ z ∂mevMeasure H, ∀ i : Fin d, 0 ≤ z i) ∧
    Tendsto (fun n : ℕ ↦ blockMaxLaw (mevMeasure H) (n + 1)) atTop
      (𝓝 ⟨mevMeasure H, inferInstance⟩) ∧
    (∀ x : Fin d → ℝ, Tendsto (fun n : ℕ ↦
      ((blockMaxLaw (mevMeasure H) (n + 1) : ProbabilityMeasure (Fin d → ℝ)) :
        Measure (Fin d → ℝ)).real {z : Fin d → ℝ | ∀ i, z i ≤ x i})
      atTop (𝓝 (mevJointCdf H x))) ∧
    (∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
      Tendsto (fun u : ℝ ↦ u * (mevMeasure H).real {z : Fin d → ℝ | ∃ i, u * x i < z i})
        atTop (𝓝 (exponentMeasure H x))) ∧
    (Tendsto (fun u : ℝ ↦ u * (mevMeasure H).real {z : Fin d → ℝ | u < pseudoRadius z})
      atTop (𝓝 (d : ℝ)) ∧
      Tendsto (condPseudoAngleLaw (mevMeasure H)) atTop (𝓝 H.toProbabilityMeasure)) := by
  have hnn : ∀ᵐ z ∂mevMeasure H, ∀ i : Fin d, 0 ≤ z i :=
    (ae_pos_mevMeasure H).mono fun _ hz i ↦ (hz i).le
  have h1 : Tendsto (fun n : ℕ ↦ blockMaxLaw (mevMeasure H) (n + 1)) atTop
      (𝓝 ⟨mevMeasure H, inferInstance⟩) := by
    simp only [blockMaxLaw_mevMeasure_eq H (Nat.succ_pos _)]
    exact tendsto_const_nhds
  have htfae := tfae_deHaanResnick_spectralConvergence H (mevMeasure H) hnn
  exact ⟨hnn, h1, (htfae.out 1 2).mp h1, (htfae.out 1 3).mp h1, (htfae.out 1 4).mp h1⟩

/-- Angular-measure separation witness: the conditional pseudo-angle laws of
`mevMeasure (perfectDepAngularMeasure 2)` do not converge weakly to `indepAngularMeasure 2`. -/
theorem not_tendsto_condPseudoAngleLaw_perfectDep_to_indep :
    ¬ Tendsto (condPseudoAngleLaw (mevMeasure (perfectDepAngularMeasure 2))) atTop
        (𝓝 (indepAngularMeasure 2).toProbabilityMeasure) := by
  intro hbad
  have hgood := (deHaanResnick_mevMeasure (perfectDepAngularMeasure 2)).2.2.2.2.2
  have heq : (perfectDepAngularMeasure 2).toProbabilityMeasure =
      (indepAngularMeasure 2).toProbabilityMeasure := tendsto_nhds_unique hgood hbad
  have hmeas : (perfectDepAngularMeasure 2).measure = (indepAngularMeasure 2).measure :=
    congrArg (fun P : ProbabilityMeasure (Fin 2 → ℝ) ↦ (P : Measure (Fin 2 → ℝ))) heq
  let s : Set (Fin 2 → ℝ) := {fun _ : Fin 2 ↦ (1 / 2 : ℝ)}
  have h1 : (perfectDepAngularMeasure 2).measure s = 1 := by
    rw [measure_perfectDepAngularMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have h0 : (indepAngularMeasure 2).measure s = 0 := by
    rw [measure_indepAngularMeasure, smul_apply, smul_eq_mul, Fin.sum_univ_two, add_apply]
    have hdir (i : Fin 2) : (Measure.dirac (Pi.single i (1 : ℝ))) s = 0 := by
      have hne : Pi.single i (1 : ℝ) ∉ s := fun h ↦ by
        have := congrFun h i
        simp at this
      rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem hne]
    simp [hdir]
  rw [hmeas, h0] at h1
  exact zero_ne_one h1

/-- Radial tail-scale sharpness witness: scaling `mevMeasure (indepAngularMeasure 2)` by `2`
preserves weak convergence of `condPseudoAngleLaw` to `indepAngularMeasure 2`, yet violates
convergence of `blockMaxLaw` to `mevMeasure (indepAngularMeasure 2)` because the radial tail limit
doubles to `4 ≠ 2`. -/
theorem exists_tendsto_condPseudoAngleLaw_not_tendsto_blockMaxLaw :
    ∃ μ : Measure (Fin 2 → ℝ), ∃ _ : IsProbabilityMeasure μ,
      Tendsto (condPseudoAngleLaw μ) atTop (𝓝 (indepAngularMeasure 2).toProbabilityMeasure) ∧
      ¬ Tendsto (fun n : ℕ ↦ blockMaxLaw μ (n + 1)) atTop
          (𝓝 ⟨mevMeasure (indepAngularMeasure 2), inferInstance⟩) := by
  let H := indepAngularMeasure 2
  let μ : Measure (Fin 2 → ℝ) := (mevMeasure H).map ((2 : ℝ) • ·)
  have hm_smul : Measurable (fun z : Fin 2 → ℝ ↦ (2 : ℝ) • z) := measurable_const_smul (2 : ℝ)
  have hprob : IsProbabilityMeasure μ := inferInstance
  refine ⟨μ, hprob, ?_, ?_⟩
  · have hgood := (deHaanResnick_mevMeasure H).2.2.2.2.2
    have hhalf : Tendsto (fun u : ℝ ↦ u / 2) atTop atTop :=
      tendsto_id.atTop_div_const zero_lt_two
    refine (hgood.comp hhalf).congr fun u ↦ ?_
    exact (condPseudoAngleLaw_map_smul (mevMeasure H) zero_lt_two u).symm
  · intro hbad
    have hnn : ∀ᵐ z ∂μ, ∀ i : Fin 2, 0 ≤ z i := by
      have hm : MeasurableSet {z : Fin 2 → ℝ | ∀ i : Fin 2, 0 ≤ z i} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
      dsimp only [μ]
      rw [ae_map_iff hm_smul.aemeasurable hm]
      filter_upwards [(deHaanResnick_mevMeasure H).1] with z hz i
      exact mul_nonneg zero_le_two (hz i)
    have hrad2 := ((tendsto_blockMaxLaw_iff_spectral H μ hnn).mp hbad).1
    have hrad4 : Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin 2 → ℝ | u < pseudoRadius z})
        atTop (𝓝 4) := by
      have hgoodR := (deHaanResnick_mevMeasure H).2.2.2.2.1
      have hhalf : Tendsto (fun u : ℝ ↦ u / 2) atTop atTop :=
        tendsto_id.atTop_div_const zero_lt_two
      have hscaled := (hgoodR.comp hhalf).const_mul (2 : ℝ)
      norm_num at hscaled
      refine hscaled.congr fun u ↦ ?_
      have hm_r : MeasurableSet {z : Fin 2 → ℝ | u < pseudoRadius z} :=
        measurableSet_lt measurable_const measurable_pseudoRadius
      dsimp only [μ]
      rw [map_measureReal_apply hm_smul hm_r]
      have hpre : (fun z : Fin 2 → ℝ ↦ (2 : ℝ) • z) ⁻¹' {z | u < pseudoRadius z} =
          {z | u / 2 < pseudoRadius z} := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, pseudoRadius_smul]
        exact (div_lt_iff₀' zero_lt_two).symm
      rw [hpre]
      ring
    have heq : (4 : ℝ) = (2 : ℕ) := tendsto_nhds_unique hrad4 hrad2
    norm_num at heq

/-- Nonnegativity-hypothesis sharpness witness: a mixture of
`(mevMeasure (indepAngularMeasure 2)).map (2 • ·)` and `(frechetMeasure 1).map (fun t ↦ ![-t, t])`
satisfies both radial tail convergence `u * μ.real {u < pseudoRadius z} → 2` and
`condPseudoAngleLaw μ u → indepAngularMeasure 2`, yet violates multivariate regular variation `(3)`
(at `![1, 1]`, the limit is `5 / 2 ≠ 2`). -/
theorem exists_neg_coord_spectral_counterexample :
    ∃ μ : Measure (Fin 2 → ℝ), ∃ _ : IsProbabilityMeasure μ,
      Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin 2 → ℝ | u < pseudoRadius z}) atTop (𝓝 (2 : ℝ)) ∧
      Tendsto (condPseudoAngleLaw μ) atTop (𝓝 (indepAngularMeasure 2).toProbabilityMeasure) ∧
      ¬ Tendsto (fun u : ℝ ↦ u * μ.real
            {z : Fin 2 → ℝ | ∃ i : Fin 2, u * (![1, 1] : Fin 2 → ℝ) i < z i})
          atTop (𝓝 (exponentMeasure (indepAngularMeasure 2) ![1, 1])) := by
  let H := indepAngularMeasure 2
  let μ₁ : Measure (Fin 2 → ℝ) := (mevMeasure H).map ((2 : ℝ) • ·)
  let fneg : ℝ → Fin 2 → ℝ := fun t ↦ ![-t, t]
  have hfneg : Measurable fneg := measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop
  let μ₂ : Measure (Fin 2 → ℝ) := (frechetMeasure 1).map fneg
  let μ : Measure (Fin 2 → ℝ) := ((1 / 2 : ℝ≥0∞) • μ₁) + ((1 / 2 : ℝ≥0∞) • μ₂)
  have hm_smul : Measurable (fun z : Fin 2 → ℝ ↦ (2 : ℝ) • z) := measurable_const_smul (2 : ℝ)
  have h1_prob : IsProbabilityMeasure μ₁ := inferInstance
  have hf_prob : IsProbabilityMeasure (frechetMeasure 1) :=
    isProbabilityMeasure_frechetMeasure one_pos
  have h2_prob : IsProbabilityMeasure μ₂ := inferInstance
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← two_mul, mul_one_div, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hrad_neg (u : ℝ) (hu : 0 < u) : μ₂ {z : Fin 2 → ℝ | u < pseudoRadius z} = 0 := by
    rw [Measure.map_apply hfneg (measurableSet_lt measurable_const measurable_pseudoRadius)]
    have hem : fneg ⁻¹' {z : Fin 2 → ℝ | u < pseudoRadius z} = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, pseudoRadius_def, Fin.sum_univ_two, fneg,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_add_cancel, Set.mem_empty_iff_false,
        iff_false, not_lt]
      exact hu.le
    rw [hem, measure_empty]
  have hμ_rad (u : ℝ) (hu : 0 < u) :
      μ {z : Fin 2 → ℝ | u < pseudoRadius z} =
        (1 / 2 : ℝ≥0∞) * μ₁ {z : Fin 2 → ℝ | u < pseudoRadius z} := by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, hrad_neg u hu, mul_zero, add_zero]
  have hμ₁_eq (u : ℝ) : μ₁ {z : Fin 2 → ℝ | u < pseudoRadius z} =
      (mevMeasure H) {z : Fin 2 → ℝ | u / 2 < pseudoRadius z} := by
    dsimp only [μ₁]
    rw [Measure.map_apply hm_smul (measurableSet_lt measurable_const measurable_pseudoRadius)]
    congr 1; ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, pseudoRadius_smul]
    exact (div_lt_iff₀' zero_lt_two).symm
  refine ⟨μ, hprob, ?_, ?_, ?_⟩
  · have hgoodR := (deHaanResnick_mevMeasure H).2.2.2.2.1
    have hhalf : Tendsto (fun u : ℝ ↦ u / 2) atTop atTop :=
      tendsto_id.atTop_div_const zero_lt_two
    refine (hgoodR.comp hhalf).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    have hμ_real : μ.real {z : Fin 2 → ℝ | u < pseudoRadius z} =
        (1 / 2 : ℝ) * (mevMeasure H).real {z : Fin 2 → ℝ | u / 2 < pseudoRadius z} := by
      rw [measureReal_def, hμ_rad u hu, ENNReal.toReal_mul, hμ₁_eq u,
        show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) from by simp]
      rfl
    dsimp only [Function.comp_def]
    rw [hμ_real]
    ring
  · have hgoodW := (deHaanResnick_mevMeasure H).2.2.2.2.2
    have hhalf : Tendsto (fun u : ℝ ↦ u / 2) atTop atTop :=
      tendsto_id.atTop_div_const zero_lt_two
    refine (hgoodW.comp hhalf).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← condPseudoAngleLaw_map_smul (mevMeasure H) zero_lt_two u]
    change condPseudoAngleLaw μ₁ u = condPseudoAngleLaw μ u
    have hm_s : MeasurableSet {z : Fin 2 → ℝ | u < pseudoRadius z} :=
      measurableSet_lt measurable_const measurable_pseudoRadius
    have hμ_cond : μ[|{z : Fin 2 → ℝ | u < pseudoRadius z}] =
        μ₁[|{z : Fin 2 → ℝ | u < pseudoRadius z}] := by
      refine Measure.ext fun t ht ↦ ?_
      rw [cond_apply hm_s, cond_apply hm_s, hμ_rad u hu]
      have hμ₂_inter : μ₂ ({z : Fin 2 → ℝ | u < pseudoRadius z} ∩ t) = 0 :=
        measure_mono_null Set.inter_subset_left (hrad_neg u hu)
      have hμ_inter : μ ({z : Fin 2 → ℝ | u < pseudoRadius z} ∩ t) =
          (1 / 2 : ℝ≥0∞) * μ₁ ({z : Fin 2 → ℝ | u < pseudoRadius z} ∩ t) := by
        simp only [μ, add_apply, smul_apply, smul_eq_mul, hμ₂_inter, mul_zero, add_zero]
      rw [hμ_inter, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm ((1 / 2 : ℝ≥0∞)⁻¹), mul_assoc _ ((1 / 2 : ℝ≥0∞)⁻¹),
        ← mul_assoc ((1 / 2 : ℝ≥0∞)⁻¹),
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [condPseudoAngleLaw_def, condPseudoAngleLaw_def]
    dsimp only
    by_cases h : μ₁ {z | u < pseudoRadius z} ≠ 0 ∧ μ₁ {z | u < pseudoRadius z} ≠ ∞
    · have h' : μ {z | u < pseudoRadius z} ≠ 0 ∧ μ {z | u < pseudoRadius z} ≠ ∞ := by
        rw [hμ_rad u hu]
        exact ⟨mul_ne_zero (by norm_num) h.1, ENNReal.mul_ne_top (by norm_num) h.2⟩
      rw [dite_eq_left h', dite_eq_left h]
      exact Subtype.ext (by simp [hμ_cond])
    · have h' : ¬ (μ {z | u < pseudoRadius z} ≠ 0 ∧ μ {z | u < pseudoRadius z} ≠ ∞) := by
        rw [hμ_rad u hu]
        intro h1; apply h
        refine ⟨fun h0 ↦ h1.1 (by simp [h0]), measure_ne_top _ _⟩
      rw [dite_eq_right h', dite_eq_right h]
  · intro hbad
    have hexp : exponentMeasure H ![1, 1] = 2 := by
      dsimp only [H]
      rw [exponentMeasure_indep (z := ![1, 1]) (fun i ↦ by fin_cases i <;> norm_num),
        Fin.sum_univ_two]
      norm_num
    have hgood1 : Tendsto (fun u : ℝ ↦ u * (mevMeasure H).real
          {z : Fin 2 → ℝ | ∃ i : Fin 2, u * (![1, 1] : Fin 2 → ℝ) i < z i})
        atTop (𝓝 (exponentMeasure H ![1, 1])) :=
      (deHaanResnick_mevMeasure H).2.2.2.1 ![1, 1] fun i ↦ by fin_cases i <;> norm_num
    rw [hexp] at hgood1 hbad
    have hhalf : Tendsto (fun u : ℝ ↦ u / 2) atTop atTop :=
      tendsto_id.atTop_div_const zero_lt_two
    have h1_lim : Tendsto (fun u : ℝ ↦ u * ((1 / 2 : ℝ) * μ₁.real
          {z : Fin 2 → ℝ | ∃ i : Fin 2, u * (![1, 1] : Fin 2 → ℝ) i < z i}))
        atTop (𝓝 2) := by
      refine (hgood1.comp hhalf).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u _ ↦ ?_)
      have hm_e : MeasurableSet
          {z : Fin 2 → ℝ | ∃ i : Fin 2, u * (![1, 1] : Fin 2 → ℝ) i < z i} := by
        rw [show {z : Fin 2 → ℝ | ∃ i : Fin 2, u * (![1, 1] : Fin 2 → ℝ) i < z i} =
          ⋃ i : Fin 2, {z : Fin 2 → ℝ | u * (![1, 1] : Fin 2 → ℝ) i < z i} from by ext z; simp]
        exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
      dsimp only [μ₁, Function.comp_def]
      rw [map_measureReal_apply hm_smul hm_e]
      have hpre : (fun z : Fin 2 → ℝ ↦ (2 : ℝ) • z) ⁻¹'
            {z | ∃ i : Fin 2, u * (![1, 1] : Fin 2 → ℝ) i < z i} =
          {z | ∃ i : Fin 2, (u / 2) * (![1, 1] : Fin 2 → ℝ) i < z i} := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
        exact exists_congr fun i ↦ by
          rw [← div_lt_iff₀' zero_lt_two, mul_div_right_comm]
      rw [hpre]; ring
    have hae_pos_fre : ∀ᵐ t ∂(frechetMeasure 1), 0 < t := by
      have hle0 : (frechetMeasure 1).real (Set.Iic 0) = 0 := by
        rw [← cdf_eq_real, cdf_frechetMeasure_one, ite_eq_right (lt_irrefl 0)]
      have hIic0 : (frechetMeasure 1) (Set.Iic 0) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hle0).resolve_right (measure_ne_top _ _)
      rw [ae_iff, show {a : ℝ | ¬0 < a} = Set.Iic 0 from by ext t; simp]
      exact hIic0
    have h2_lim : Tendsto (fun u : ℝ ↦ u * ((1 / 2 : ℝ) * μ₂.real
          {z : Fin 2 → ℝ | ∃ i : Fin 2, u * (![1, 1] : Fin 2 → ℝ) i < z i}))
        atTop (𝓝 (1 / 2)) := by
      have hfre : Tendsto (fun u : ℝ ↦ u * (frechetMeasure 1).real (Set.Ioi u)) atTop (𝓝 1) := by
        have hcomp : Tendsto (fun u : ℝ ↦ u * (1 - Real.exp (-u⁻¹))) atTop (𝓝 1) := by
          have hlog : Tendsto (fun y : ℝ ↦ (1 - Real.exp (-y)) / y) (𝓝[>] 0) (𝓝 1) := by
            have hd0 : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) 1 0 := by
              have := (hasDerivAt_neg (0 : ℝ)).exp.const_sub 1
              simpa using this
            have hlim := hd0.tendsto_slope_zero_right
            refine hlim.congr fun y ↦ ?_
            simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
          have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝[>] 0) :=
            tendsto_inv_atTop_nhdsGT_zero
          refine (hlog.comp hinv).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u _ ↦ ?_)
          simp only [Function.comp_def, div_eq_mul_inv, inv_inv, mul_comm]
        refine hcomp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
        dsimp only
        rw [show Set.Ioi u = (Set.Iic u)ᶜ from by ext t; simp,
          measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
          cdf_frechetMeasure_one, ite_eq_left hu]
      simpa only [mul_one] using (hfre.const_mul (1 / 2 : ℝ)).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
          have hm_e : MeasurableSet
              {z : Fin 2 → ℝ | ∃ i : Fin 2, u * (![1, 1] : Fin 2 → ℝ) i < z i} := by
            rw [show {z : Fin 2 → ℝ | ∃ i : Fin 2, u * (![1, 1] : Fin 2 → ℝ) i < z i} =
              ⋃ i : Fin 2, {z : Fin 2 → ℝ | u * (![1, 1] : Fin 2 → ℝ) i < z i} from by ext z; simp]
            exact MeasurableSet.iUnion fun i ↦
              measurableSet_lt measurable_const (measurable_pi_apply i)
          dsimp only [μ₂]
          rw [map_measureReal_apply hfneg hm_e]
          have hae_pre :
              (fneg ⁻¹' {z : Fin 2 → ℝ | ∃ i : Fin 2, u * (![1, 1] : Fin 2 → ℝ) i < z i}) =ᵐ[
                frechetMeasure 1] (Set.Ioi u : Set ℝ) := by
            filter_upwards [hae_pos_fre] with t ht
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.exists_fin_two, fneg,
              Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Set.mem_Ioi]
            exact ⟨fun h ↦ h.elim (fun _ ↦ by linarith) id, Or.inr⟩
          rw [measureReal_congr hae_pre]
          ring)
    have hsum_lim : Tendsto (fun u : ℝ ↦ u * μ.real
          {z : Fin 2 → ℝ | ∃ i : Fin 2, u * (![1, 1] : Fin 2 → ℝ) i < z i})
        atTop (𝓝 (2 + 1 / 2)) := by
      refine (h1_lim.add h2_lim).congr fun u ↦ ?_
      simp only [μ, measureReal_def, add_apply, smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) from by simp]
      ring
    have heq : (2 : ℝ) + 1 / 2 = 2 := tendsto_nhds_unique hsum_lim hbad
    norm_num at heq

end ProbabilityTheory

end
