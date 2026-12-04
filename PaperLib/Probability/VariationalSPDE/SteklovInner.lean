module

public import PaperLib.Probability.VariationalSPDE.CylindricalCalculus
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Steklov Inner-Product Wiener Integral Convergence in Measure

This module proves convergence in measure of the Steklov average of the stochastic inner-product
term against the cylindrical inner integral:
`h_n⁻¹ ∫_0^{t - h_n} ⟪Y_r, I_{r + h_n} - I_r⟫ dr → M_t` in measure as `h_n → 0⁺`.

Main results:
* `ProbabilityTheory.tendsto_leftRiemannSum_Icc_of_ae_continuous`: convergence of uniform
  left-endpoint Riemann sums on `[0, L]` for bounded a.e.-continuous functions into a Banach space.
* `ProbabilityTheory.tendsto_steklov_inner_wiener_inMeasure`: convergence in measure of the
  Steklov stochastic inner-product averages to `M t`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Uniform left-endpoint Riemann sum convergence -/

section LeftRiemannSum

/-- Uniform left-endpoint Riemann sums on `[0, L]` converge to the Bochner integral for any bounded
function that is continuous almost everywhere on `[0, L]`. -/
theorem tendsto_leftRiemannSum_Icc_of_ae_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C) {g : ℝ → E}
    (hg_bd : ∀ r ∈ Set.Icc (0 : ℝ) L, ‖g r‖ ≤ C)
    (hg_ae : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) L)), ContinuousAt g r) :
    Tendsto (fun K : ℕ ↦
        (L / ((K : ℝ) + 1)) •
          ∑ j ∈ Finset.range (K + 1), g ((j : ℝ) * (L / ((K : ℝ) + 1))))
      atTop (𝓝 (∫ r in Set.Icc (0 : ℝ) L, g r)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) L)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_lt_top]
  let Δ (K : ℕ) : ℝ := L / ((K : ℝ) + 1)
  have hΔ_pos (K : ℕ) : 0 < Δ K := div_pos hL (by positivity)
  let x (K j : ℕ) : ℝ := (j : ℝ) * Δ K
  let F (K : ℕ) (r : ℝ) : E :=
    ∑ j ∈ Finset.range (K + 1),
      (Set.Ico (x K j) (x K (j + 1))).indicator (fun _ ↦ g (x K j)) r
  have hF_eval (K : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) L) :
      F K r = g (x K ⌊r / Δ K⌋₊) := by
    set j₀ : ℕ := ⌊r / Δ K⌋₊
    have hdiv_nn : 0 ≤ r / Δ K := div_nonneg hr.1 (hΔ_pos K).le
    have hdiv_lt : r / Δ K < (K : ℝ) + 1 := by
      rw [div_lt_iff₀ (hΔ_pos K)]
      have hmul : ((K : ℝ) + 1) * Δ K = L := mul_div_cancel₀ L (by positivity)
      linarith [hr.2]
    have hj₀_lt : j₀ < K + 1 := by
      have : (j₀ : ℝ) < ((K + 1 : ℕ) : ℝ) := by
        calc (j₀ : ℝ) ≤ r / Δ K := Nat.floor_le hdiv_nn
          _ < (K : ℝ) + 1 := hdiv_lt
          _ = ((K + 1 : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast this
    have hj₀_mem : r ∈ Set.Ico (x K j₀) (x K (j₀ + 1)) := by
      refine ⟨(le_div_iff₀ (hΔ_pos K)).mp (Nat.floor_le hdiv_nn), ?_⟩
      have hlt := (div_lt_iff₀ (hΔ_pos K)).mp (Nat.lt_floor_add_one (r / Δ K))
      simpa only [x, Nat.cast_add, Nat.cast_one] using hlt
    simp only [F]
    rw [Finset.sum_eq_single j₀]
    · exact Set.indicator_of_mem hj₀_mem _
    · intro j _ hne
      apply Set.indicator_of_notMem
      intro hmem
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((j + 1 : ℕ) : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have : x K (j + 1) ≤ x K j₀ := mul_le_mul_of_nonneg_right hle (hΔ_pos K).le
        linarith [hmem.2, hj₀_mem.1]
      · have hle : ((j₀ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have : x K (j₀ + 1) ≤ x K j := mul_le_mul_of_nonneg_right hle (hΔ_pos K).le
        linarith [hj₀_mem.2, hmem.1]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj₀_lt) hnot
  have hF_sm (K : ℕ) : AEStronglyMeasurable (F K) μ := by
    refine (Finset.stronglyMeasurable_fun_sum (Finset.range (K + 1)) fun j _ ↦ ?_)
      |>.aestronglyMeasurable
    exact stronglyMeasurable_const.indicator measurableSet_Ico
  have hF_bd (K : ℕ) : ∀ᵐ r ∂μ, ‖F K r‖ ≤ C := by
    refine Eventually.of_forall fun r ↦ ?_
    by_cases hr : r ∈ Set.Ico (0 : ℝ) L
    · rw [hF_eval K hr]
      have hmem : x K ⌊r / Δ K⌋₊ ∈ Set.Icc (0 : ℝ) L := by
        refine ⟨mul_nonneg (Nat.cast_nonneg _) (hΔ_pos K).le, ?_⟩
        exact ((le_div_iff₀ (hΔ_pos K)).mp (Nat.floor_le (div_nonneg hr.1 (hΔ_pos K).le))).trans
          hr.2.le
      exact hg_bd _ hmem
    · have hzero : F K r = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hmem ↦ hr ?_) _
        have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
          have : j + 1 ≤ K + 1 := Finset.mem_range.mp hj
          exact_mod_cast this
        have hright : x K (j + 1) ≤ L := by
          calc x K (j + 1) = ((j + 1 : ℕ) : ℝ) * Δ K := rfl
            _ ≤ ((K : ℝ) + 1) * Δ K := mul_le_mul_of_nonneg_right hj_le (hΔ_pos K).le
            _ = L := mul_div_cancel₀ L (by positivity)
        exact ⟨(mul_nonneg (Nat.cast_nonneg j) (hΔ_pos K).le).trans hmem.1,
          hmem.2.trans_le hright⟩
      rw [hzero, norm_zero]
      exact hC
  have hF_int (K : ℕ) :
      ∫ r, F K r ∂μ = Δ K • ∑ j ∈ Finset.range (K + 1), g (x K j) := by
    simp only [F]
    rw [integral_finsetSum (Finset.range (K + 1)) fun j _ ↦
      (integrable_const (g (x K j))).indicator measurableSet_Ico, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsub : Set.Ico (x K j) (x K (j + 1)) ⊆ Set.Icc (0 : ℝ) L := by
      intro r hr
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
        have : j + 1 ≤ K + 1 := Finset.mem_range.mp hj
        exact_mod_cast this
      have hright : x K (j + 1) ≤ L := by
        calc x K (j + 1) = ((j + 1 : ℕ) : ℝ) * Δ K := rfl
          _ ≤ ((K : ℝ) + 1) * Δ K := mul_le_mul_of_nonneg_right hj_le (hΔ_pos K).le
          _ = L := mul_div_cancel₀ L (by positivity)
      exact ⟨(mul_nonneg (Nat.cast_nonneg j) (hΔ_pos K).le).trans hr.1,
        hr.2.le.trans hright⟩
    change ∫ r in Set.Icc (0 : ℝ) L,
        (Set.Ico (x K j) (x K (j + 1))).indicator (fun _ ↦ g (x K j)) r = Δ K • g (x K j)
    rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub,
      setIntegral_const, Measure.real_def, Real.volume_Ico]
    have hdiff : x K (j + 1) - x K j = Δ K := by
      simp only [x, Nat.cast_add, Nat.cast_one]; ring
    rw [hdiff, ENNReal.toReal_ofReal (hΔ_pos K).le]
  have hne_L : ∀ᵐ r ∂μ, r ≠ L :=
    ae_iff.mpr (by
      have hnull : μ {L} = 0 :=
        le_antisymm ((Measure.restrict_le_self {L}).trans_eq (by simp)) bot_le
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using hnull)
  have hΔ_lim : Tendsto Δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hF_lim : ∀ᵐ r ∂μ, Tendsto (fun K ↦ F K r) atTop (𝓝 (g r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_L, hg_ae] with r hr hne hcont
    have hr_ico : r ∈ Set.Ico (0 : ℝ) L := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    have hx_lim : Tendsto (fun K ↦ x K ⌊r / Δ K⌋₊) atTop (𝓝 r) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hΔ_lim ε hε
      refine ⟨N, fun K hK ↦ ?_⟩
      have hdiv_nn : 0 ≤ r / Δ K := div_nonneg hr_ico.1 (hΔ_pos K).le
      have hle : x K ⌊r / Δ K⌋₊ ≤ r :=
        (le_div_iff₀ (hΔ_pos K)).mp (Nat.floor_le hdiv_nn)
      have hlt : r < x K ⌊r / Δ K⌋₊ + Δ K := by
        have := (div_lt_iff₀ (hΔ_pos K)).mp (Nat.lt_floor_add_one (r / Δ K))
        simpa only [x, add_mul, one_mul] using this
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
      have hΔK : Δ K < ε := by
        have h := hN K hK
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hΔ_pos K)] at h
      linarith
    exact (hcont.tendsto.comp hx_lim).congr fun K ↦ (hF_eval K hr_ico).symm
  simpa only [hF_int] using
    tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ C) hF_sm (integrable_const C)
      hF_bd hF_lim

end LeftRiemannSum

/-! ### Section 2: Shared helpers for clamped Steklov averages -/

section ClampedHelpers

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable [TopologicalSpace.SeparableSpace U]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [TopologicalSpace.SeparableSpace H]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
variable {e : HilbertBasis κ ℝ U} {T : ℝ≥0}

private lemma norm_le_sSup_Iic {E : Type*} [NormedAddCommGroup E] {X : ℝ≥0 → Ω → E} {p : ℝ≥0∞}
    (hX : HasContinuousSupMoment ℱ P T p X) (ω : Ω) {s : ℝ≥0} (hs : s ≤ T) :
    ‖X s ω‖ ≤ sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Set.Iic T) := by
  have hc : IsCompact (Set.Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
  have hbdd : BddAbove ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Set.Iic T) :=
    (hc.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hX.continuousOn_path ω))).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ hs)

private lemma sSup_Iic_nonneg {E : Type*} [NormedAddCommGroup E] {X : ℝ≥0 → Ω → E} {p : ℝ≥0∞}
    (hX : HasContinuousSupMoment ℱ P T p X) (ω : Ω) :
    0 ≤ sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Set.Iic T) :=
  (norm_nonneg (X 0 ω)).trans (norm_le_sSup_Iic hX ω bot_le)

private lemma ae_not_mem_finset_restrict {s : Set ℝ} (S : Set ℝ) (hS : S.Finite) :
    ∀ᵐ r ∂(volume.restrict s), r ∉ S := by
  have hnull : (volume.restrict s) S = 0 :=
    le_antisymm ((Measure.restrict_le_self S).trans_eq (hS.countable.measure_zero volume)) bot_le
  exact compl_mem_ae_iff.mpr hnull

private lemma isStronglyProgressiveOn_ite_Ioc_const
    {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ≥0} {z : Ω → E} (hz : StronglyMeasurable[ℱ a] z) :
    IsStronglyProgressiveOn ℱ T (fun s ω ↦ if a < s ∧ s ≤ b then z ω else 0) := by
  intro t _
  let m : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  by_cases hta : t ≤ a
  · have hzero : (fun p : Set.Iic t × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ b then z p.2 else 0) = 0 := by
      ext p
      have : ¬(a < p.1.1) := not_lt.mpr (p.1.2.trans hta)
      simp [this]
    rw [hzero]
    exact stronglyMeasurable_zero
  · have hat : a ≤ t := (lt_of_not_ge hta).le
    have hset : MeasurableSet[m] {p : Set.Iic t × Ω | a < p.1.1 ∧ p.1.1 ≤ b} :=
      ((measurableSet_Ioc (a := a) (b := b)).preimage measurable_subtype_coe).preimage
        measurable_fst
    have hz_t : StronglyMeasurable[m] (fun p : Set.Iic t × Ω ↦ z p.2) :=
      (hz.mono (ℱ.mono hat)).comp_measurable measurable_snd
    exact StronglyMeasurable.ite hset hz_t stronglyMeasurable_zero

omit [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private lemma isStronglyProgressiveOn_ite_Ioc_inner_comp
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    {a b : ℝ≥0} {z : Ω → H} (hz : StronglyMeasurable[ℱ a] z) :
    IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ if a < s ∧ s ≤ b then (innerSL ℝ (z ω)).comp (Φ s ω) else 0) := by
  intro t ht
  let m : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have h1 : StronglyMeasurable[m]
      (fun p : Set.Iic t × Ω ↦ innerSL ℝ (if a < p.1.1 ∧ p.1.1 ≤ b then z p.2 else 0)) :=
    (innerSL ℝ).continuous.comp_stronglyMeasurable
      (isStronglyProgressiveOn_ite_Ioc_const (T := T) (b := b) hz t ht)
  have hcomp : StronglyMeasurable[m]
      (fun p : Set.Iic t × Ω ↦
        (innerSL ℝ (if a < p.1.1 ∧ p.1.1 ≤ b then z p.2 else 0)).comp (Φ p.1.1 p.2)) :=
    (ContinuousLinearMap.compL ℝ U H ℝ).isBoundedBilinearMap.continuous.comp_stronglyMeasurable
      (h1.prodMk (hΦ_prog t ht))
  have heq : (fun p : Set.Iic t × Ω ↦
        (innerSL ℝ (if a < p.1.1 ∧ p.1.1 ≤ b then z p.2 else 0)).comp (Φ p.1.1 p.2)) =
      fun p : Set.Iic t × Ω ↦
        if a < p.1.1 ∧ p.1.1 ≤ b then (innerSL ℝ (z p.2)).comp (Φ p.1.1 p.2) else 0 := by
    ext p u
    by_cases hcond : a < p.1.1 ∧ p.1.1 ≤ b <;> simp [hcond]
  rwa [← heq]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private lemma tendsto_steklov_riemann_inner
    {I Y : ℝ≥0 → Ω → H} (hI : HasContinuousSupMoment ℱ P T 2 I)
    (hY : HasContinuousSupMoment ℱ P T 2 Y) (R : ℕ)
    {t : ℝ≥0} (htT : t ≤ T) {h : ℝ} (hh_pos : 0 < h) (hh_lt : h < (t : ℝ)) (ω : Ω) :
    let L : ℝ := (t : ℝ) - h
    Tendsto (fun K : ℕ ↦
        h⁻¹ * ((L / ((K : ℝ) + 1)) * ∑ j ∈ Finset.range (K + 1),
          ⟪clampBall (R : ℝ) (Y ((j : ℝ) * (L / ((K : ℝ) + 1))).toNNReal ω),
            I ((j : ℝ) * (L / ((K : ℝ) + 1)) + h).toNNReal ω -
              I ((j : ℝ) * (L / ((K : ℝ) + 1))).toNNReal ω⟫_ℝ))
      atTop
      (𝓝 (h⁻¹ * ∫ r in Set.Icc (0 : ℝ) L,
        ⟪clampBall (R : ℝ) (Y r.toNNReal ω), I (r + h).toNNReal ω - I r.toNNReal ω⟫_ℝ)) := by
  intro L
  have hL_pos : 0 < L := sub_pos.mpr hh_lt
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  let Z_R (s : ℝ≥0) : H := clampBall (R : ℝ) (Y s ω)
  let g (r : ℝ) : ℝ := ⟪Z_R r.toNNReal, I (r + h).toNNReal ω - I r.toNNReal ω⟫_ℝ
  have hZR_cont : ContinuousOn (fun s : ℝ≥0 ↦ Z_R s) (Set.Iic T) :=
    (continuous_clampBall hR_nn).comp_continuousOn (hY.continuousOn_path ω)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) L) := by
    have h1 : ContinuousOn (fun r : ℝ ↦ Z_R r.toNNReal) (Set.Icc (0 : ℝ) L) :=
      hZR_cont.comp continuous_real_toNNReal.continuousOn fun r hr ↦
        (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos])).trans htT
    have h2 : ContinuousOn (fun r : ℝ ↦ I (r + h).toNNReal ω) (Set.Icc (0 : ℝ) L) :=
      (hI.continuousOn_path ω).comp
        (continuous_real_toNNReal.comp (continuous_id.add continuous_const)).continuousOn
        fun r hr ↦ (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])).trans htT
    have h3 : ContinuousOn (fun r : ℝ ↦ I r.toNNReal ω) (Set.Icc (0 : ℝ) L) :=
      (hI.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn fun r hr ↦
        (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos])).trans htT
    exact h1.inner (h2.sub h3)
  let S_I : ℝ := sSup ((fun s : ℝ≥0 ↦ ‖I s ω‖) '' Set.Iic T)
  have hS_nn : 0 ≤ S_I := sSup_Iic_nonneg hI ω
  have hg_bd (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) L) : ‖g r‖ ≤ (R : ℝ) * (2 * S_I) := by
    rw [Real.norm_eq_abs]
    have hZ_le : ‖Z_R r.toNNReal‖ ≤ R := norm_clampBall_le_radius hR_nn _
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul hZ_le ?_ (norm_nonneg _) hR_nn)
    have h1 : (r + h).toNNReal ≤ T :=
      (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])).trans htT
    have h2 : r.toNNReal ≤ T :=
      (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos])).trans htT
    exact (norm_sub_le _ _).trans
      (by linarith [norm_le_sSup_Iic hI ω h1, norm_le_sSup_Iic hI ω h2])
  have hg_ae : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) L)), ContinuousAt g r := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_not_mem_finset_restrict (s := Set.Icc (0 : ℝ) L) ({0, L} : Set ℝ)
        (Set.toFinite _)] with r hr hne
    have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm fun h0 ↦ hne (by simp [h0]))
    have hrL : r < L := lt_of_le_of_ne hr.2 (fun hL' ↦ hne (by simp [hL']))
    exact hg_cont.continuousAt (Icc_mem_nhds hr0 hrL)
  have hriem := tendsto_leftRiemannSum_Icc_of_ae_continuous hL_pos
    (by positivity : 0 ≤ (R : ℝ) * (2 * S_I)) hg_bd hg_ae
  simpa only [g, Z_R, smul_eq_mul] using hriem.const_mul h⁻¹

omit [TopologicalSpace.SeparableSpace H] in
private lemma steklov_ZK_prog_bd_lim
    {Y : ℝ≥0 → Ω → H} (hY : HasContinuousSupMoment ℱ P T 2 Y) (R : ℕ)
    {t : ℝ≥0} (htT : t ≤ T) {h : ℝ} (hh_pos : 0 < h) (hh_lt : h < (t : ℝ)) :
    let Z_R : ℝ≥0 → Ω → H := fun s ω ↦ clampBall (R : ℝ) (Y s ω)
    let L : ℝ := (t : ℝ) - h
    let Δ : ℕ → ℝ := fun K ↦ L / ((K : ℝ) + 1)
    let rj : ℕ → ℕ → ℝ≥0 := fun K j ↦ ((j : ℝ) * Δ K).toNNReal
    let bj : ℕ → ℕ → ℝ≥0 := fun K j ↦ ((j : ℝ) * Δ K + h).toNNReal
    let Z_K : ℕ → ℝ≥0 → Ω → H := fun K s ω ↦
      (h⁻¹ * Δ K) • ∑ j ∈ Finset.range (K + 1),
        if rj K j < s ∧ s ≤ bj K j then Z_R (rj K j) ω else 0
    (∀ K, IsStronglyProgressiveOn ℱ T (Z_K K)) ∧
    (∀ K s ω, ‖Z_K K s ω‖ ≤ h⁻¹ * L * R) ∧
    (∀ ω, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
      Tendsto (fun K ↦ Z_K K s.toNNReal ω) atTop
        (𝓝 (h⁻¹ • ∫ r in Set.Icc (0 : ℝ) L,
          if r < s ∧ s ≤ r + h then Z_R r.toNNReal ω else 0))) := by
  intro Z_R L Δ rj bj Z_K
  have hL_pos : 0 < L := sub_pos.mpr hh_lt
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hΔ_pos (K : ℕ) : 0 < Δ K := div_pos hL_pos (by positivity)
  have hrj_coe (K j : ℕ) : ((rj K j : ℝ≥0) : ℝ) = (j : ℝ) * Δ K :=
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg j) (hΔ_pos K).le)
  have hbj_coe (K j : ℕ) : ((bj K j : ℝ≥0) : ℝ) = (j : ℝ) * Δ K + h :=
    Real.coe_toNNReal _ (by nlinarith [Nat.cast_nonneg (α := ℝ) j, hΔ_pos K, hh_pos])
  have hZ_R_bd (s : ℝ≥0) (ω : Ω) : ‖Z_R s ω‖ ≤ R := norm_clampBall_le_radius hR_nn _
  have hZ_R_cont (ω : Ω) : ContinuousOn (fun s : ℝ≥0 ↦ Z_R s ω) (Set.Iic T) :=
    (continuous_clampBall hR_nn).comp_continuousOn (hY.continuousOn_path ω)
  refine ⟨fun K ↦ ?_, fun K s ω ↦ ?_, fun ω s hs ↦ ?_⟩
  · intro u hu
    refine StronglyMeasurable.const_smul ?_ _
    refine Finset.stronglyMeasurable_fun_sum (Finset.range (K + 1)) fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ (K : ℝ) + 1 := by
      have : j ≤ K + 1 := (Finset.mem_range.mp hj).le
      exact_mod_cast this
    have hrj_le : rj K j ≤ T := by
      refine (Real.toNNReal_le_iff_le_coe.mpr ?_).trans htT
      have hmul : (j : ℝ) * Δ K ≤ L :=
        (mul_le_mul_of_nonneg_right hj_le (hΔ_pos K).le).trans_eq
          (mul_div_cancel₀ L (by positivity))
      linarith
    have hz_meas : StronglyMeasurable[ℱ (rj K j)] (Z_R (rj K j)) :=
      (continuous_clampBall hR_nn).comp_stronglyMeasurable (hY.stronglyAdapted hrj_le)
    exact isStronglyProgressiveOn_ite_Ioc_const (T := T) (b := bj K j) hz_meas u hu
  · have hc_nn : 0 ≤ h⁻¹ * Δ K := mul_nonneg (inv_nonneg.mpr hh_pos.le) (hΔ_pos K).le
    rw [norm_smul, Real.norm_of_nonneg hc_nn]
    have hsum_le :
        ‖∑ j ∈ Finset.range (K + 1),
          if rj K j < s ∧ s ≤ bj K j then Z_R (rj K j) ω else 0‖ ≤ ((K : ℝ) + 1) * R := by
      refine (norm_sum_le _ _).trans ?_
      have hterm (j : ℕ) :
          ‖if rj K j < s ∧ s ≤ bj K j then Z_R (rj K j) ω else 0‖ ≤ R := by
        split_ifs
        · exact hZ_R_bd _ _
        · rw [norm_zero]; exact hR_nn
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
      simp [Nat.cast_add]
    calc h⁻¹ * Δ K * ‖∑ j ∈ Finset.range (K + 1),
            if rj K j < s ∧ s ≤ bj K j then Z_R (rj K j) ω else 0‖
        ≤ h⁻¹ * Δ K * (((K : ℝ) + 1) * R) := mul_le_mul_of_nonneg_left hsum_le hc_nn
      _ = h⁻¹ * (((K : ℝ) + 1) * Δ K) * R := by ring
      _ = h⁻¹ * L * R := by rw [mul_div_cancel₀ L (by positivity)]
  · let gs (r : ℝ) : H := if r < s ∧ s ≤ r + h then Z_R r.toNNReal ω else 0
    have hgs_bd (r : ℝ) (_ : r ∈ Set.Icc (0 : ℝ) L) : ‖gs r‖ ≤ R := by
      simp only [gs]; split_ifs
      · exact hZ_R_bd _ _
      · rw [norm_zero]; exact hR_nn
    have hgs_ae : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) L)), ContinuousAt gs r := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_not_mem_finset_restrict (s := Set.Icc (0 : ℝ) L) ({0, L, s, s - h} : Set ℝ)
          (Set.toFinite _)] with r hr hne
      have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm fun h0 ↦ hne (by simp [h0]))
      have hrL : r < L := lt_of_le_of_ne hr.2 (fun hL' ↦ hne (by simp [hL']))
      have hrs : r ≠ s := fun h1 ↦ hne (by simp [h1])
      have hrsh : r ≠ s - h := fun h1 ↦ hne (by simp [h1])
      by_cases hlt1 : r < s
      · by_cases hlt2 : s - h < r
        · have hcont_ZR : ContinuousAt (fun u : ℝ ↦ Z_R u.toNNReal ω) r :=
            ((hZ_R_cont ω).comp continuous_real_toNNReal.continuousOn fun u hu ↦
              (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hu.2])).trans htT).continuousAt
              (Icc_mem_nhds hr0 hrL)
          refine hcont_ZR.congr ?_
          filter_upwards [Ioo_mem_nhds hlt2 hlt1] with u hu
          simp only [gs, hu.2, show s ≤ u + h by linarith [hu.1], and_self, ↓reduceIte]
        · have hlt2' : r < s - h := lt_of_le_of_ne (not_lt.mp hlt2) hrsh
          refine (continuousAt_const (y := (0 : H))).congr ?_
          filter_upwards [Iio_mem_nhds hlt2'] with u hu
          have hnot' : ¬(s ≤ u + h) := not_le.mpr (by linarith [Set.mem_Iio.mp hu])
          simp only [gs, hnot', and_false, ↓reduceIte]
      · have hgt1 : s < r := lt_of_le_of_ne (not_lt.mp hlt1) hrs.symm
        refine (continuousAt_const (y := (0 : H))).congr ?_
        filter_upwards [Ioi_mem_nhds hgt1] with u hu
        have hnot' : ¬(u < s) := not_lt.mpr (Set.mem_Ioi.mp hu).le
        simp only [gs, hnot', false_and, ↓reduceIte]
    have hriem := tendsto_leftRiemannSum_Icc_of_ae_continuous hL_pos hR_nn hgs_bd hgs_ae
    have hZK_eq : (fun K : ℕ ↦ Z_K K s.toNNReal ω) = fun K : ℕ ↦
        h⁻¹ • ((L / ((K : ℝ) + 1)) •
          ∑ j ∈ Finset.range (K + 1), gs ((j : ℝ) * (L / ((K : ℝ) + 1)))) := by
      ext K
      simp only [Z_K, Δ, mul_smul]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcond : (rj K j < s.toNNReal ∧ s.toNNReal ≤ bj K j) ↔
          ((j : ℝ) * (L / ((K : ℝ) + 1)) < s ∧ s ≤ (j : ℝ) * (L / ((K : ℝ) + 1)) + h) := by
        rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, hrj_coe, hbj_coe,
          Real.coe_toNNReal s hs.1]
      simp only [gs, hcond, rj, Δ]
    rw [hZK_eq]
    exact hriem.const_smul h⁻¹

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private lemma continuousOn_steklov_Zh
    {Y : ℝ≥0 → Ω → H} (hY : HasContinuousSupMoment ℱ P T 2 Y) (R : ℕ)
    {t : ℝ≥0} (htT : t ≤ T) {h : ℝ} (hh_pos : 0 < h) (hh_lt : h < (t : ℝ)) (ω : Ω) :
    ContinuousOn (fun s : ℝ ↦ h⁻¹ • ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h),
      if r < s ∧ s ≤ r + h then clampBall (R : ℝ) (Y r.toNNReal ω) else 0)
      (Set.Icc (0 : ℝ) (t : ℝ)) := by
  let Z_R (s : ℝ≥0) : H := clampBall (R : ℝ) (Y s ω)
  let L : ℝ := (t : ℝ) - h
  have hZR_cont : ContinuousOn (fun s : ℝ≥0 ↦ Z_R s) (Set.Iic T) :=
    (continuous_clampBall (Nat.cast_nonneg R)).comp_continuousOn (hY.continuousOn_path ω)
  have hZR_int : IntegrableOn (fun r : ℝ ↦ Z_R r.toNNReal) (Set.Icc (0 : ℝ) L) :=
    (hZR_cont.comp continuous_real_toNNReal.continuousOn fun r hr ↦
      (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos])).trans htT).integrableOn_Icc
  have hprim : ContinuousOn (fun x : ℝ ↦ ∫ r in Set.Icc (0 : ℝ) x, Z_R r.toNNReal)
      (Set.Icc (0 : ℝ) L) :=
    intervalIntegral.continuousOn_primitive_Icc hZR_int
  have hrew (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (t : ℝ)) :
      h⁻¹ • (∫ r in Set.Icc (0 : ℝ) L, if r < s ∧ s ≤ r + h then Z_R r.toNNReal else 0) =
      h⁻¹ • ((∫ r in Set.Icc (0 : ℝ) (min s L), Z_R r.toNNReal) -
        (∫ r in Set.Icc (0 : ℝ) (max 0 (s - h)), Z_R r.toNNReal)) := by
    congr 1
    have hab : max 0 (s - h) ≤ min s L := by
      simp only [le_min_iff, max_le_iff]
      exact ⟨⟨hs.1, by linarith⟩, ⟨sub_nonneg.mpr hh_lt.le, by linarith [hs.2]⟩⟩
    have hset_ae : (Set.Icc (0 : ℝ) L ∩ {r : ℝ | r < s ∧ s ≤ r + h}) =ᵐ[volume]
        Set.Icc (max 0 (s - h)) (min s L) := by
      have h1 : (Set.Icc (0 : ℝ) L ∩ {r : ℝ | r < s ∧ s ≤ r + h}) =
          Set.Ico (max 0 (s - h)) (min s L) ∪ (if L < s ∧ s ≤ L + h then {L} else ∅) := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_union,
          Set.mem_Ico, max_le_iff, lt_min_iff]
        constructor
        · rintro ⟨⟨h0, hL'⟩, hrs, hsh⟩
          rcases lt_or_eq_of_le hL' with hlt | rfl
          · exact Or.inl ⟨⟨h0, by linarith⟩, hrs, hlt⟩
          · exact Or.inr (by simp [hrs, hsh])
        · rintro (⟨⟨h0, hsh⟩, hrs, hrL⟩ | h2)
          · exact ⟨⟨h0, hrL.le⟩, hrs, by linarith⟩
          · split_ifs at h2 with hcond
            · simp only [Set.mem_singleton_iff] at h2; subst h2
              exact ⟨⟨sub_nonneg.mpr hh_lt.le, le_rfl⟩, hcond.1, hcond.2⟩
            · exact h2.elim
      rw [h1]
      have hnull_sing : volume (if L < s ∧ s ≤ L + h then ({L} : Set ℝ) else ∅) = 0 := by
        split_ifs <;> simp
      have hunion : (Set.Ico (max 0 (s - h)) (min s L) ∪
          (if L < s ∧ s ≤ L + h then ({L} : Set ℝ) else ∅) : Set ℝ) =ᵐ[volume]
          Set.Ico (max 0 (s - h)) (min s L) :=
        ae_eq_set.mpr ⟨measure_mono_null (fun _ hr ↦ hr.1.resolve_left hr.2) hnull_sing,
          by simp [Set.sdiff_eq_empty.mpr Set.subset_union_left]⟩
      exact hunion.trans Ico_ae_eq_Icc
    have hset : MeasurableSet {r : ℝ | r < s ∧ s ≤ r + h} :=
      measurableSet_Iio.inter (measurableSet_Ici.preimage (measurable_id.add_const h))
    have heq_int : ∫ r in Set.Icc (0 : ℝ) L,
        (if r < s ∧ s ≤ r + h then Z_R r.toNNReal else 0) =
        ∫ r in Set.Icc (max 0 (s - h)) (min s L), Z_R r.toNNReal := by
      have hind : (fun r : ℝ ↦ if r < s ∧ s ≤ r + h then Z_R r.toNNReal else 0) =
          {r : ℝ | r < s ∧ s ≤ r + h}.indicator (fun r ↦ Z_R r.toNNReal) :=
        funext fun r ↦ by simp [Set.indicator]
      rw [hind, setIntegral_indicator hset]
      exact setIntegral_congr_set hset_ae
    rw [heq_int]
    have hint1 : IntervalIntegrable (fun r : ℝ ↦ Z_R r.toNNReal) volume 0 (max 0 (s - h)) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_left _ _)]
      exact hZR_int.mono_set (Set.Icc_subset_Icc_right (hab.trans (min_le_right _ _)))
    have hint2 : IntervalIntegrable (fun r : ℝ ↦ Z_R r.toNNReal) volume
        (max 0 (s - h)) (min s L) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hZR_int.mono_set (Set.Icc_subset_Icc (le_max_left _ _) (min_le_right _ _))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    simp only [intervalIntegral.integral_of_le (le_max_left _ _),
      intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le ((le_max_left _ _).trans hab),
      ← integral_Icc_eq_integral_Ioc] at hadd
    exact eq_sub_of_add_eq' hadd
  refine ContinuousOn.congr (f := fun s : ℝ ↦ h⁻¹ •
      ((∫ r in Set.Icc (0 : ℝ) (min s L), Z_R r.toNNReal) -
        (∫ r in Set.Icc (0 : ℝ) (max 0 (s - h)), Z_R r.toNNReal))) ?_ hrew
  refine ContinuousOn.const_smul (ContinuousOn.sub ?_ ?_) _
  · exact hprim.comp (continuous_id.min continuous_const).continuousOn fun s hs ↦
      ⟨le_min hs.1 (sub_nonneg.mpr hh_lt.le), min_le_right _ _⟩
  · exact hprim.comp (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
      fun s hs ↦ ⟨le_max_left _ _, max_le (sub_nonneg.mpr hh_lt.le) (by linarith [hs.2])⟩

omit [TopologicalSpace.SeparableSpace U] in
private lemma tendsto_steklov_ZK_integral_ae
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {Y : ℝ≥0 → Ω → H} {t : ℝ≥0}
    (hΦ_ae_t : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) (t : ℝ)))
    (hY : HasContinuousSupMoment ℱ P T 2 Y) (R : ℕ)
    (htT : t ≤ T) {h : ℝ} (hh_pos : 0 < h) (hh_lt : h < (t : ℝ)) :
    let Z_R : ℝ≥0 → Ω → H := fun s ω ↦ clampBall (R : ℝ) (Y s ω)
    let L : ℝ := (t : ℝ) - h
    let Δ : ℕ → ℝ := fun K ↦ L / ((K : ℝ) + 1)
    let rj : ℕ → ℕ → ℝ≥0 := fun K j ↦ ((j : ℝ) * Δ K).toNNReal
    let bj : ℕ → ℕ → ℝ≥0 := fun K j ↦ ((j : ℝ) * Δ K + h).toNNReal
    let Z_K : ℕ → ℝ≥0 → Ω → H := fun K s ω ↦
      (h⁻¹ * Δ K) • ∑ j ∈ Finset.range (K + 1),
        if rj K j < s ∧ s ≤ bj K j then Z_R (rj K j) ω else 0
    ∀ᵐ ω ∂P, Tendsto (fun K ↦ ∫ s in Set.Icc (0 : ℝ) (t : ℝ),
        ‖Z_K K s.toNNReal ω - Z_R s.toNNReal ω‖ ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      atTop
      (𝓝 (∫ s in Set.Icc (0 : ℝ) (t : ℝ),
        ‖h⁻¹ • (∫ r in Set.Icc (0 : ℝ) L,
          if r < s ∧ s ≤ r + h then Z_R r.toNNReal ω else 0) - Z_R s.toNNReal ω‖ ^ 2 *
          (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)) := by
  intro Z_R L Δ rj bj Z_K
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  obtain ⟨_, hZK_bd, hZK_lim⟩ := steklov_ZK_prog_bd_lim hY R htT hh_pos hh_lt
  let C₀ : ℝ := (h⁻¹ * L * R + R) ^ 2
  filter_upwards [hΦ_ae_t] with ω hω
  have hsm (K : ℕ) : AEStronglyMeasurable (fun s : ℝ ↦
      ‖Z_K K s.toNNReal ω - Z_R s.toNNReal ω‖ ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (volume.restrict (Set.Icc (0 : ℝ) (t : ℝ))) := by
    have hZK_m : StronglyMeasurable (fun s : ℝ ↦ Z_K K s.toNNReal ω) := by
      refine StronglyMeasurable.const_smul ?_ _
      refine Finset.stronglyMeasurable_fun_sum (Finset.range (K + 1)) fun j _ ↦ ?_
      have hset : MeasurableSet {s : ℝ | rj K j < s.toNNReal ∧ s.toNNReal ≤ bj K j} :=
        (measurableSet_Ioc (a := rj K j) (b := bj K j)).preimage measurable_real_toNNReal
      exact StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_zero
    have hsub : Set.MapsTo Real.toNNReal (Set.Icc (0 : ℝ) (t : ℝ)) (Set.Iic T) := fun _ hs ↦
      (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans htT
    have hZR_m : AEStronglyMeasurable (fun s : ℝ ↦ Z_R s.toNNReal ω)
        (volume.restrict (Set.Icc (0 : ℝ) (t : ℝ))) :=
      (((continuous_clampBall hR_nn).comp_continuousOn (hY.continuousOn_path ω)).comp
        continuous_real_toNNReal.continuousOn hsub).aestronglyMeasurable measurableSet_Icc
    exact (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
      (hZK_m.aestronglyMeasurable.sub hZR_m)).mul hω.aestronglyMeasurable
  have hbd (K : ℕ) : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (t : ℝ))),
      ‖‖Z_K K s.toNNReal ω - Z_R s.toNNReal ω‖ ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2‖ ≤
        C₀ * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    refine Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    exact (norm_sub_le _ _).trans
      (add_le_add (hZK_bd K s.toNNReal ω) (norm_clampBall_le_radius hR_nn _))
  have hlim : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (t : ℝ))),
      Tendsto (fun K ↦ ‖Z_K K s.toNNReal ω - Z_R s.toNNReal ω‖ ^ 2 *
        (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) atTop
      (𝓝 (‖h⁻¹ • (∫ r in Set.Icc (0 : ℝ) L,
        if r < s ∧ s ≤ r + h then Z_R r.toNNReal ω else 0) - Z_R s.toNNReal ω‖ ^ 2 *
        (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ((((hZK_lim ω s hs).sub tendsto_const_nhds).norm).pow 2).mul_const _
  exact tendsto_integral_of_dominated_convergence
    (fun s ↦ C₀ * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) hsm (hω.const_mul C₀) hbd hlim

end ClampedHelpers

/-! ### Section 3: Clamped $L^2$ Steklov inner-product estimate and limit -/

section ClampedSteklovInner

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable [TopologicalSpace.SeparableSpace U]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [TopologicalSpace.SeparableSpace H]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
variable {e : HilbertBasis κ ℝ U} {T : ℝ≥0}

private lemma steklov_inner_clamped_L2_le
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    {Y : ℝ≥0 → Ω → H} {M_R : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hY : HasContinuousSupMoment ℱ P T 2 Y) (R : ℕ)
    (hM_R : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ (innerSL ℝ (clampBall (R : ℝ) (Y s ω))).comp (Φ s ω)) M_R)
    {t : ℝ≥0} (htT : t ≤ T) {h : ℝ} (hh_pos : 0 < h) (hh_lt : h < (t : ℝ)) :
    let Z_R : ℝ≥0 → Ω → H := fun s ω ↦ clampBall (R : ℝ) (Y s ω)
    let L : ℝ := (t : ℝ) - h
    ∫ ω, (h⁻¹ * (∫ r in Set.Icc (0 : ℝ) L,
        ⟪Z_R r.toNNReal ω, I (r + h).toNNReal ω - I r.toNNReal ω⟫_ℝ) - M_R t ω) ^ 2 ∂P ≤
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) (t : ℝ),
        ‖h⁻¹ • (∫ r in Set.Icc (0 : ℝ) L,
          if r < s ∧ s ≤ r + h then Z_R r.toNNReal ω else 0) - Z_R s.toNNReal ω‖ ^ 2 *
          (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  classical
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro Z_R L
  have hL_pos : 0 < L := sub_pos.mpr hh_lt
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hΦ_hs : ∀ s ≤ T, ∀ ω, (Φ s ω).IsHilbertSchmidt := fun _ hs ω ↦ hI.isHilbertSchmidt hs ω
  have hΦ_int_t : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (t : ℝ),
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    integrable_setIntegral_Icc_le htT
      (hs_norm_sq_isStronglyProgressiveOn e hI.isStronglyProgressiveOn hΦ_hs)
      (fun _ _ _ ↦ sq_nonneg _)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  have hΦ_ae_t : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) (t : ℝ)) :=
    hI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun _ hω ↦
      hω.mono_set (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT))
  have hZ_R_prog : IsStronglyProgressiveOn ℱ T Z_R :=
    hY.isStronglyProgressiveOn.comp_continuous (continuous_clampBall hR_nn)
  have hZ_R_bd (s : ℝ≥0) (ω : Ω) : ‖Z_R s ω‖ ≤ R := norm_clampBall_le_radius hR_nn _
  let Δ (K : ℕ) : ℝ := L / ((K : ℝ) + 1)
  have hΔ_pos (K : ℕ) : 0 < Δ K := div_pos hL_pos (by positivity)
  let rj (K j : ℕ) : ℝ≥0 := ((j : ℝ) * Δ K).toNNReal
  let bj (K j : ℕ) : ℝ≥0 := ((j : ℝ) * Δ K + h).toNNReal
  have hrj_coe (K j : ℕ) : ((rj K j : ℝ≥0) : ℝ) = (j : ℝ) * Δ K :=
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg j) (hΔ_pos K).le)
  have hbj_coe (K j : ℕ) : ((bj K j : ℝ≥0) : ℝ) = (j : ℝ) * Δ K + h :=
    Real.coe_toNNReal _ (by nlinarith [Nat.cast_nonneg (α := ℝ) j, hΔ_pos K, hh_pos])
  have hrj_le_bj (K j : ℕ) : rj K j ≤ bj K j := by
    rw [← NNReal.coe_le_coe, hrj_coe, hbj_coe]; linarith
  have hbj_lt_t (K j : ℕ) (hj : j < K + 1) : bj K j < t := by
    rw [← NNReal.coe_lt_coe, hbj_coe]
    have hj_lt_real : (j : ℝ) < (K : ℝ) + 1 := by exact_mod_cast hj
    have hmul : (j : ℝ) * Δ K < L :=
      (mul_lt_mul_of_pos_right hj_lt_real (hΔ_pos K)).trans_eq (mul_div_cancel₀ L (by positivity))
    linarith
  have hbj_le_T (K j : ℕ) (hj : j < K + 1) : bj K j ≤ T := (hbj_lt_t K j hj).le.trans htT
  have hrj_le_T (K j : ℕ) (hj : j < K + 1) : rj K j ≤ T := (hrj_le_bj K j).trans (hbj_le_T K j hj)
  let R_K (K : ℕ) (ω : Ω) : ℝ :=
    h⁻¹ * (Δ K * ∑ j ∈ Finset.range (K + 1),
      ⟪Z_R (rj K j) ω, I (bj K j) ω - I (rj K j) ω⟫_ℝ)
  let Z_K (K : ℕ) (s : ℝ≥0) (ω : Ω) : H :=
    (h⁻¹ * Δ K) • ∑ j ∈ Finset.range (K + 1),
      if rj K j < s ∧ s ≤ bj K j then Z_R (rj K j) ω else 0
  obtain ⟨hZ_K_prog, hZ_K_bd, _⟩ := steklov_ZK_prog_bd_lim hY R htT hh_pos hh_lt
  let C₀ : ℝ := (h⁻¹ * L * R + R) ^ 2
  have hdom_K (K : ℕ) := integrable_setIntegral_Icc_of_isStronglyProgressiveOn (P := P) (T := T) htT
    (show IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ ‖Z_K K s ω - Z_R s ω‖ ^ 2 * (Φ s ω).hilbertSchmidtNorm ^ 2) by
      have h1 := ((hZ_K_prog K).sub hZ_R_prog).norm.comp_continuous (continuous_pow 2)
      have h2 := hs_norm_sq_isStronglyProgressiveOn e hI.isStronglyProgressiveOn hΦ_hs
      intro u hu; exact continuous_mul.comp_stronglyMeasurable ((h1 u hu).prodMk (h2 u hu)))
    (fun _ _ _ ↦ by positivity)
    (g := fun s ω ↦ C₀ * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
    (hΦ_ae_t.mono fun _ hω ↦ hω.const_mul C₀)
    ((hΦ_int_t.const_mul C₀).congr (Eventually.of_forall fun _ ↦ (integral_const_mul _ _).symm))
    (Eventually.of_forall fun ω s _ ↦ by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add (hZ_K_bd K _ ω) (hZ_R_bd _ ω)))
  have hK_ineq (K : ℕ) :
      ∫ ω, (R_K K ω - M_R t ω) ^ 2 ∂P ≤
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) (t : ℝ),
          ‖Z_K K s.toNNReal ω - Z_R s.toNNReal ω‖ ^ 2 *
            (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
    have hex_j (j : ℕ) (hj : j ∈ Finset.range (K + 1)) :
        ∃ J : ℝ≥0 → Ω → ℝ,
          IsCylindricalHSWienerIntegral ℱ P β e T
            (fun s ω ↦ if rj K j < s ∧ s ≤ bj K j then
              (innerSL ℝ (Z_R (rj K j) ω)).comp (Φ s ω) else 0) J := by
      have hj_lt : j < K + 1 := Finset.mem_range.mp hj
      have hz_meas : StronglyMeasurable[ℱ (rj K j)] (Z_R (rj K j)) :=
        (continuous_clampBall hR_nn).comp_stronglyMeasurable
          (hY.stronglyAdapted (hrj_le_T K j hj_lt))
      have hprog := isStronglyProgressiveOn_ite_Ioc_inner_comp hI.isStronglyProgressiveOn
        (b := bj K j) hz_meas
      have hhs : ∀ s ≤ T, ∀ ω,
          (if rj K j < s ∧ s ≤ bj K j then
            (innerSL ℝ (Z_R (rj K j) ω)).comp (Φ s ω) else 0).IsHilbertSchmidt := by
        intro s hs ω; split_ifs
        · exact (hΦ_hs s hs ω).comp_left _
        · exact ContinuousLinearMap.isHilbertSchmidt_zero
      have hpt (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
          (if rj K j < s ∧ s ≤ bj K j then
            (innerSL ℝ (Z_R (rj K j) ω)).comp (Φ s ω) else 0).hilbertSchmidtNorm ^ 2 ≤
            (R : ℝ) ^ 2 * (Φ s ω).hilbertSchmidtNorm ^ 2 := by
        split_ifs
        · rw [← mul_pow]
          refine pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) ?_ 2
          exact (hilbertSchmidtNorm_comp_left_le (hΦ_hs s hs ω) _).trans
            (mul_le_mul_of_nonneg_right ((norm_innerSL_le _).trans (hZ_R_bd _ _))
              (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
        · rw [ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero]; positivity
      have hint := integrable_setIntegral_Icc_of_isStronglyProgressiveOn (P := P) (T := T) le_rfl
        (hs_norm_sq_isStronglyProgressiveOn e hprog hhs) (fun _ _ _ ↦ sq_nonneg _)
        (g := fun s ω ↦ (R : ℝ) ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (hI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun _ hω ↦ hω.const_mul _)
        ((hI.integrable_integral_hilbertSchmidtNorm_sq.const_mul _).congr
          (Eventually.of_forall fun _ ↦ (integral_const_mul _ _).symm))
        (Eventually.of_forall fun ω s hs ↦ hpt s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
      exact exists_isCylindricalHSWienerIntegral hβ e T hprog hhs hint.1 hint.2
    let Jj (j : ℕ) : ℝ≥0 → Ω → ℝ :=
      if hj : j ∈ Finset.range (K + 1) then (hex_j j hj).choose else 0
    have hJj (j : ℕ) (hj : j ∈ Finset.range (K + 1)) :
        IsCylindricalHSWienerIntegral ℱ P β e T
          (fun s ω ↦ if rj K j < s ∧ s ≤ bj K j then
            (innerSL ℝ (Z_R (rj K j) ω)).comp (Φ s ω) else 0) (Jj j) := by
      simp only [Jj, hj, ↓reduceDIte]; exact (hex_j j hj).choose_spec
    let Jsum : ℝ≥0 → Ω → ℝ := fun s ω ↦ (h⁻¹ * Δ K) • ∑ j ∈ Finset.range (K + 1), Jj j s ω
    have hJsum : IsCylindricalHSWienerIntegral ℱ P β e T
        (fun s ω ↦ (innerSL ℝ (Z_K K s ω)).comp (Φ s ω)) Jsum := by
      refine ((IsCylindricalHSWienerIntegral.finset_sum hβ (Finset.range (K + 1)) hJj).smul hβ
        (h⁻¹ * Δ K)).congr_integrand fun s _ ω ↦ ?_
      ext u
      simp only [Z_K, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        map_smul, map_sum, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    have hJsum_T_ae : Jsum T =ᵐ[P] R_K K := by
      have hae_j (j : ℕ) (hj : j ∈ Finset.range (K + 1)) :
          Jj j T =ᵐ[P] fun ω ↦ ⟪Z_R (rj K j) ω, I (bj K j) ω - I (rj K j) ω⟫_ℝ := by
        have hj_lt : j < K + 1 := Finset.mem_range.mp hj
        have hz_meas : StronglyMeasurable[ℱ (rj K j)] (Z_R (rj K j)) :=
          (continuous_clampBall hR_nn).comp_stronglyMeasurable
            (hY.stronglyAdapted (hrj_le_T K j hj_lt))
        exact hI.inner_sub_ae_eq hβ (hrj_le_bj K j) (hbj_le_T K j hj_lt)
          hz_meas hR_nn (hZ_R_bd (rj K j)) (hJj j hj)
      filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hae_j] with ω hω
      simp only [Jsum, R_K, smul_eq_mul, mul_assoc]
      congr 2; exact Finset.sum_congr rfl hω
    have hJsum_t_T : Jsum T =ᵐ[P] Jsum t := by
      have hsq : ∫ ω, ‖Jsum T ω - Jsum t ω‖ ^ 2 ∂P = 0 := by
        rw [hJsum.integral_norm_sub_sq_eq hβ htT le_rfl]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦
          setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_)
        have hZ0 : Z_K K s.toNNReal ω = 0 := by
          simp only [Z_K]
          rw [Finset.sum_eq_zero, smul_zero]
          intro j hj
          have hlt : bj K j < t := hbj_lt_t K j (Finset.mem_range.mp hj)
          have hle : t ≤ s.toNNReal :=
            (Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hs.1)).mpr hs.1
          simp [not_le.mpr (hlt.trans_le hle)]
        simp [hZ0, ContinuousLinearMap.hilbertSchmidtNorm_zero]
      have hsub_int : Integrable (fun ω ↦ ‖Jsum T ω - Jsum t ω‖ ^ 2) P :=
        ((hJsum.hasContinuousSupMoment.memLp_eval le_rfl).sub
          (hJsum.hasContinuousSupMoment.memLp_eval htT)).norm.integrable_sq
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsub_int).mp hsq]
        with ω hω
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
    have hdiff := hJsum.sub hβ hM_R
    have hlin (s : ℝ) (ω : Ω) :
        (innerSL ℝ (Z_K K s.toNNReal ω)).comp (Φ s.toNNReal ω) -
          (innerSL ℝ (clampBall (R : ℝ) (Y s.toNNReal ω))).comp (Φ s.toNNReal ω) =
        (innerSL ℝ (Z_K K s.toNNReal ω - Z_R s.toNNReal ω)).comp (Φ s.toNNReal ω) := by
      ext u; simp [Z_R]
    have heq_L2 : ∫ ω, (R_K K ω - M_R t ω) ^ 2 ∂P =
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) (t : ℝ),
          ((innerSL ℝ (Z_K K s.toNNReal ω - Z_R s.toNNReal ω)).comp
            (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P := by
      have hae_eq : (fun ω ↦ (R_K K ω - M_R t ω) ^ 2) =ᵐ[P]
          fun ω ↦ ‖Jsum t ω - M_R t ω‖ ^ 2 := by
        filter_upwards [hJsum_T_ae, hJsum_t_T] with ω h1 h2
        rw [← h1, h2, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae_eq, hdiff.integral_norm_sq_eq htT]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by rw [hlin])
    rw [heq_L2]
    have hdiff_int_t : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (t : ℝ),
        ((innerSL ℝ (Z_K K s.toNNReal ω - Z_R s.toNNReal ω)).comp
          (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) P :=
      (integrable_setIntegral_Icc_le htT
        (hs_norm_sq_isStronglyProgressiveOn e hdiff.isStronglyProgressiveOn
          (fun _ hs ω ↦ hdiff.isHilbertSchmidt hs ω))
        (fun _ _ _ ↦ sq_nonneg _)
        hdiff.ae_integrableOn_hilbertSchmidtNorm_sq
        hdiff.integrable_integral_hilbertSchmidtNorm_sq).congr
        (Eventually.of_forall fun ω ↦
          setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by rw [hlin])
    refine integral_mono_ae hdiff_int_t (hdom_K K).2 ?_
    filter_upwards [(hdom_K K).1, hdiff.ae_integrableOn_hilbertSchmidtNorm_sq]
      with ω hω_rhs hω_lhs
    have hω_lhs' : IntegrableOn (fun s : ℝ ↦
        ((innerSL ℝ (Z_K K s.toNNReal ω - Z_R s.toNNReal ω)).comp
          (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) (Set.Icc (0 : ℝ) (t : ℝ)) :=
      (hω_lhs.mono_set (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT))).congr_fun
        (fun s _ ↦ by dsimp only; rw [hlin]) measurableSet_Icc
    refine setIntegral_mono_on hω_lhs' hω_rhs measurableSet_Icc fun s hs ↦ ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) ?_ 2
    have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans htT
    exact (hilbertSchmidtNorm_comp_left_le (hΦ_hs s.toNNReal hsT ω) _).trans
      (mul_le_mul_of_nonneg_right (norm_innerSL_le _)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
  have hLHS_lim : Tendsto (fun K ↦ ∫ ω, (R_K K ω - M_R t ω) ^ 2 ∂P) atTop
      (𝓝 (∫ ω, (h⁻¹ * (∫ r in Set.Icc (0 : ℝ) L,
        ⟪Z_R r.toNNReal ω, I (r + h).toNNReal ω - I r.toNNReal ω⟫_ℝ) - M_R t ω) ^ 2 ∂P)) := by
    let S_I (ω : Ω) : ℝ := sSup ((fun s : ℝ≥0 ↦ ‖I s ω‖) '' Set.Iic T)
    let dom (ω : Ω) : ℝ := 2 * (2 * h⁻¹ * L * R) ^ 2 * S_I ω ^ 2 + 2 * (M_R t ω) ^ 2
    have hdom_int : Integrable dom P :=
      (hI.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq.const_mul _).add
        ((hM_R.hasContinuousSupMoment.memLp_eval htT).integrable_sq.const_mul _)
    have hR_sm (K : ℕ) : AEStronglyMeasurable (fun ω ↦ (R_K K ω - M_R t ω) ^ 2) P := by
      have hRK_sm : StronglyMeasurable (R_K K) := by
        refine StronglyMeasurable.const_mul (StronglyMeasurable.const_mul ?_ _) _
        refine Finset.stronglyMeasurable_fun_sum (Finset.range (K + 1)) fun j hj ↦ ?_
        have hj_lt : j < K + 1 := Finset.mem_range.mp hj
        have h1 : StronglyMeasurable (Z_R (rj K j)) :=
          ((continuous_clampBall hR_nn).comp_stronglyMeasurable
            (hY.stronglyAdapted (hrj_le_T K j hj_lt))).mono (ℱ.le _)
        have h2 : StronglyMeasurable (fun ω ↦ I (bj K j) ω - I (rj K j) ω) :=
          ((hI.hasContinuousSupMoment.stronglyAdapted (hbj_le_T K j hj_lt)).mono (ℱ.le _)).sub
            ((hI.hasContinuousSupMoment.stronglyAdapted (hrj_le_T K j hj_lt)).mono (ℱ.le _))
        exact continuous_inner.comp_stronglyMeasurable (h1.prodMk h2)
      exact ((continuous_pow 2).comp_stronglyMeasurable
        (hRK_sm.sub ((hM_R.hasContinuousSupMoment.stronglyAdapted htT).mono (ℱ.le _))))
        |>.aestronglyMeasurable
    have hR_bd (K : ℕ) : ∀ᵐ ω ∂P, ‖(R_K K ω - M_R t ω) ^ 2‖ ≤ dom ω := by
      refine Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hS_nn : 0 ≤ S_I ω := sSup_Iic_nonneg hI.hasContinuousSupMoment ω
      have hRK_le : |R_K K ω| ≤ 2 * h⁻¹ * L * R * S_I ω := by
        simp only [R_K]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hh_pos), abs_mul, abs_of_pos (hΔ_pos K)]
        have hsum_le :
            |∑ j ∈ Finset.range (K + 1),
              ⟪Z_R (rj K j) ω, I (bj K j) ω - I (rj K j) ω⟫_ℝ| ≤
              ((K : ℝ) + 1) * (R * (2 * S_I ω)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm (j : ℕ) (hj : j ∈ Finset.range (K + 1)) :
              |⟪Z_R (rj K j) ω, I (bj K j) ω - I (rj K j) ω⟫_ℝ| ≤ (R : ℝ) * (2 * S_I ω) := by
            have hj_lt : j < K + 1 := Finset.mem_range.mp hj
            refine (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hZ_R_bd _ _) ?_ (norm_nonneg _) hR_nn)
            exact (norm_sub_le _ _).trans
              (by linarith [norm_le_sSup_Iic hI.hasContinuousSupMoment ω (hbj_le_T K j hj_lt),
                norm_le_sSup_Iic hI.hasContinuousSupMoment ω (hrj_le_T K j hj_lt)])
          exact (Finset.sum_le_sum hterm).trans
            (by simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add])
        calc h⁻¹ * (Δ K * |∑ j ∈ Finset.range (K + 1),
              ⟪Z_R (rj K j) ω, I (bj K j) ω - I (rj K j) ω⟫_ℝ|)
            ≤ h⁻¹ * (Δ K * (((K : ℝ) + 1) * (R * (2 * S_I ω)))) := by gcongr
          _ = 2 * h⁻¹ * (((K : ℝ) + 1) * Δ K) * R * S_I ω := by ring
          _ = 2 * h⁻¹ * L * R * S_I ω := by rw [mul_div_cancel₀ L (by positivity)]
      have hsq_le : (R_K K ω) ^ 2 ≤ (2 * h⁻¹ * L * R) ^ 2 * S_I ω ^ 2 := by
        rw [← sq_abs (R_K K ω), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hRK_le 2
      dsimp only [dom]
      nlinarith [sq_nonneg (R_K K ω + M_R t ω)]
    have hR_lim : ∀ᵐ ω ∂P, Tendsto (fun K ↦ (R_K K ω - M_R t ω) ^ 2) atTop
        (𝓝 ((h⁻¹ * (∫ r in Set.Icc (0 : ℝ) L,
          ⟪Z_R r.toNNReal ω, I (r + h).toNNReal ω - I r.toNNReal ω⟫_ℝ) - M_R t ω) ^ 2)) :=
      Eventually.of_forall fun ω ↦
        ((tendsto_steklov_riemann_inner hI.hasContinuousSupMoment hY R htT hh_pos hh_lt ω).sub
          tendsto_const_nhds).pow 2
    exact tendsto_integral_of_dominated_convergence dom hR_sm hdom_int hR_bd hR_lim
  have hRHS_lim : Tendsto (fun K ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) (t : ℝ),
        ‖Z_K K s.toNNReal ω - Z_R s.toNNReal ω‖ ^ 2 *
          (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) atTop
      (𝓝 (∫ ω, (∫ s in Set.Icc (0 : ℝ) (t : ℝ),
        ‖h⁻¹ • (∫ r in Set.Icc (0 : ℝ) L,
          if r < s ∧ s ≤ r + h then Z_R r.toNNReal ω else 0) - Z_R s.toNNReal ω‖ ^ 2 *
          (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)) := by
    have hbd_outer (K : ℕ) : ∀ᵐ ω ∂P,
        ‖∫ s in Set.Icc (0 : ℝ) (t : ℝ),
          ‖Z_K K s.toNNReal ω - Z_R s.toNNReal ω‖ ^ 2 *
            (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2‖ ≤
          C₀ * ∫ s in Set.Icc (0 : ℝ) (t : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
      filter_upwards [hΦ_ae_t, (hdom_K K).1] with ω hω hωK
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity),
        ← integral_const_mul]
      refine setIntegral_mono_on hωK (hω.const_mul C₀) measurableSet_Icc fun s _ ↦ ?_
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add (hZ_K_bd K _ ω) (hZ_R_bd _ ω))
    exact tendsto_integral_of_dominated_convergence
      (fun ω ↦ C₀ * ∫ s in Set.Icc (0 : ℝ) (t : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (fun K ↦ (hdom_K K).2.aestronglyMeasurable) (hΦ_int_t.const_mul C₀) hbd_outer
      (tendsto_steklov_ZK_integral_ae hΦ_ae_t hY R htT hh_pos hh_lt)
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hK_ineq)

private lemma tendsto_steklov_inner_clamped_L2
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    {Y : ℝ≥0 → Ω → H} {M_R : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hY : HasContinuousSupMoment ℱ P T 2 Y) (R : ℕ)
    (hM_R : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ (innerSL ℝ (clampBall (R : ℝ) (Y s ω))).comp (Φ s ω)) M_R)
    {t : ℝ≥0} (htT : t ≤ T)
    {h : ℕ → ℝ} (hh_pos : ∀ n, 0 < h n) (hh_lt : ∀ n, h n < (t : ℝ))
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω,
        ((h n)⁻¹ * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
          ⟪clampBall (R : ℝ) (Y r.toNNReal ω),
            I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ) - M_R t ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Z_R : ℝ≥0 → Ω → H := fun s ω ↦ clampBall (R : ℝ) (Y s ω)
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hZ_R_bd (s : ℝ≥0) (ω : Ω) : ‖Z_R s ω‖ ≤ R := norm_clampBall_le_radius hR_nn _
  have hZ_R_cont (ω : Ω) : ContinuousOn (fun s : ℝ≥0 ↦ Z_R s ω) (Set.Iic T) :=
    (continuous_clampBall hR_nn).comp_continuousOn (hY.continuousOn_path ω)
  have hΦ_hs : ∀ s ≤ T, ∀ ω, (Φ s ω).IsHilbertSchmidt := fun _ hs ω ↦ hI.isHilbertSchmidt hs ω
  have hΦ_int_t : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (t : ℝ),
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    integrable_setIntegral_Icc_le htT
      (hs_norm_sq_isStronglyProgressiveOn e hI.isStronglyProgressiveOn hΦ_hs)
      (fun _ _ _ ↦ sq_nonneg _)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  have hΦ_ae_t : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) (t : ℝ)) :=
    hI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun _ hω ↦
      hω.mono_set (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT))
  let Zh (n : ℕ) (s : ℝ) (ω : Ω) : H :=
    (h n)⁻¹ • ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
      if r < s ∧ s ≤ r + h n then Z_R r.toNNReal ω else 0
  have hZh_bd (n : ℕ) (s : ℝ) (ω : Ω) : ‖Zh n s ω‖ ≤ R := by
    simp only [Zh]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hh_pos n).le)]
    have hsub : {r : ℝ | r < s ∧ s ≤ r + h n} ⊆ Set.Icc (s - h n) s := fun r hr ↦
      ⟨by linarith [hr.2], hr.1.le⟩
    have hnorm_le :
        ‖∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
          if r < s ∧ s ≤ r + h n then Z_R r.toNNReal ω else 0‖ ≤ h n * R := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hind_int : IntegrableOn (fun r : ℝ ↦ (Set.Icc (s - h n) s).indicator (fun _ ↦ (R : ℝ)) r)
          (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :=
        (integrable_const (R : ℝ)).indicator measurableSet_Icc
      have hite_int : IntegrableOn (fun r : ℝ ↦
            ‖if r < s ∧ s ≤ r + h n then Z_R r.toNNReal ω else 0‖)
          (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) := by
        have hZR_m : AEStronglyMeasurable (fun r : ℝ ↦ Z_R r.toNNReal ω)
            (volume.restrict (Set.Icc (0 : ℝ) ((t : ℝ) - h n))) :=
          ((hZ_R_cont ω).comp continuous_real_toNNReal.continuousOn fun r hr ↦
            (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT)
            |>.aestronglyMeasurable measurableSet_Icc
        have hset : MeasurableSet {r : ℝ | r < s ∧ s ≤ r + h n} :=
          measurableSet_Iio.inter (measurableSet_Ici.preimage (measurable_id.add_const (h n)))
        have heq : (fun r : ℝ ↦ ‖if r < s ∧ s ≤ r + h n then Z_R r.toNNReal ω else 0‖) =
            fun r ↦ ‖{r : ℝ | r < s ∧ s ≤ r + h n}.indicator (fun r ↦ Z_R r.toNNReal ω) r‖ :=
          funext fun r ↦ by simp [Set.indicator]
        refine (integrable_const (R : ℝ)).mono' (by rw [heq]; exact (hZR_m.indicator hset).norm)
          (Eventually.of_forall fun r ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        split_ifs
        · exact hZ_R_bd _ _
        · rw [norm_zero]; exact hR_nn
      refine (setIntegral_mono_on hite_int hind_int measurableSet_Icc fun r _ ↦ ?_).trans ?_
      · split_ifs with hc
        · rw [Set.indicator_of_mem (hsub hc)]; exact hZ_R_bd _ _
        · rw [norm_zero]; exact Set.indicator_apply_nonneg fun _ ↦ hR_nn
      · rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real_def]
        refine mul_le_mul_of_nonneg_right ?_ hR_nn
        have hvol_le : volume (Set.Icc (0 : ℝ) ((t : ℝ) - h n) ∩ Set.Icc (s - h n) s) ≤
            volume (Set.Icc (s - h n) s) := measure_mono Set.inter_subset_right
        have hvol_eq : volume (Set.Icc (s - h n) s) = ENNReal.ofReal (h n) := by
          rw [Real.volume_Icc]; congr 1; ring
        have hne_top : volume (Set.Icc (s - h n) s) ≠ ⊤ := by
          rw [hvol_eq]; exact ENNReal.ofReal_ne_top
        exact (ENNReal.toReal_mono hne_top hvol_le).trans_eq
          (by rw [hvol_eq, ENNReal.toReal_ofReal (hh_pos n).le])
    calc (h n)⁻¹ * ‖∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            if r < s ∧ s ≤ r + h n then Z_R r.toNNReal ω else 0‖
        ≤ (h n)⁻¹ * (h n * R) :=
          mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (hh_pos n).le)
      _ = R := by field_simp [(hh_pos n).ne']
  let C₁ : ℝ := (2 * (R : ℝ)) ^ 2
  have hsm_in (n : ℕ) (ω : Ω)
      (hω : IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (t : ℝ))) :
      AEStronglyMeasurable (fun s : ℝ ↦
        ‖Zh n s ω - Z_R s.toNNReal ω‖ ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (volume.restrict (Set.Icc (0 : ℝ) (t : ℝ))) := by
    have hZh_c := continuousOn_steklov_Zh hY R htT (hh_pos n) (hh_lt n) ω
    have hsub_t : Set.MapsTo Real.toNNReal (Set.Icc (0 : ℝ) (t : ℝ)) (Set.Iic T) := fun _ hs ↦
      (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans htT
    have hZR_m : AEStronglyMeasurable (fun s : ℝ ↦ Z_R s.toNNReal ω)
        (volume.restrict (Set.Icc (0 : ℝ) (t : ℝ))) :=
      ((hZ_R_cont ω).comp continuous_real_toNNReal.continuousOn hsub_t).aestronglyMeasurable
        measurableSet_Icc
    exact (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
      ((hZh_c.aestronglyMeasurable measurableSet_Icc).sub hZR_m)).mul hω.aestronglyMeasurable
  have hpt_bd (n : ℕ) (s : ℝ) (ω : Ω) :
      ‖Zh n s ω - Z_R s.toNNReal ω‖ ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
        C₁ * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    have := (norm_sub_le (Zh n s ω) (Z_R s.toNNReal ω)).trans
      (add_le_add (hZh_bd n s ω) (hZ_R_bd _ ω))
    linarith
  have hsm_outer (n : ℕ) : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (t : ℝ),
      ‖Zh n s ω - Z_R s.toNNReal ω‖ ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    let L := (t : ℝ) - h n
    let Δ (K : ℕ) : ℝ := L / ((K : ℝ) + 1)
    let rj (K j : ℕ) : ℝ≥0 := ((j : ℝ) * Δ K).toNNReal
    let bj (K j : ℕ) : ℝ≥0 := ((j : ℝ) * Δ K + h n).toNNReal
    let ZK (K : ℕ) (s : ℝ≥0) (ω : Ω) : H :=
      ((h n)⁻¹ * Δ K) • ∑ j ∈ Finset.range (K + 1),
        if rj K j < s ∧ s ≤ bj K j then Z_R (rj K j) ω else 0
    obtain ⟨hZK_prog, hZK_bd, _⟩ := steklov_ZK_prog_bd_lim hY R htT (hh_pos n) (hh_lt n)
    have hZ_R_prog : IsStronglyProgressiveOn ℱ T Z_R :=
      hY.isStronglyProgressiveOn.comp_continuous (continuous_clampBall hR_nn)
    have hZK_sm (K : ℕ) : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (t : ℝ),
        ‖ZK K s.toNNReal ω - Z_R s.toNNReal ω‖ ^ 2 *
          (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
      have hprog : IsStronglyProgressiveOn ℱ T
          (fun s ω ↦ ‖ZK K s ω - Z_R s ω‖ ^ 2 * (Φ s ω).hilbertSchmidtNorm ^ 2) := by
        have h1 := ((hZK_prog K).sub hZ_R_prog).norm.comp_continuous (continuous_pow 2)
        have h2 := hs_norm_sq_isStronglyProgressiveOn e hI.isStronglyProgressiveOn hΦ_hs
        intro u hu; exact continuous_mul.comp_stronglyMeasurable ((h1 u hu).prodMk (h2 u hu))
      exact (integrable_setIntegral_Icc_of_isStronglyProgressiveOn (P := P) (T := T) htT hprog
        (fun _ _ _ ↦ by positivity)
        (g := fun s ω ↦ ((h n)⁻¹ * L * R + R) ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (hΦ_ae_t.mono fun _ hω ↦ hω.const_mul _)
        ((hΦ_int_t.const_mul _).congr
          (Eventually.of_forall fun _ ↦ (integral_const_mul _ _).symm))
        (Eventually.of_forall fun ω s _ ↦ by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
          exact (norm_sub_le _ _).trans (add_le_add (hZK_bd K _ ω) (hZ_R_bd _ ω)))).2
        |>.aestronglyMeasurable
    exact aestronglyMeasurable_of_tendsto_ae atTop hZK_sm
      (tendsto_steklov_ZK_integral_ae hΦ_ae_t hY R htT (hh_pos n) (hh_lt n))
  have hbd_outer (n : ℕ) : ∀ᵐ ω ∂P,
      ‖∫ s in Set.Icc (0 : ℝ) (t : ℝ),
        ‖Zh n s ω - Z_R s.toNNReal ω‖ ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2‖ ≤
        C₁ * ∫ s in Set.Icc (0 : ℝ) (t : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    filter_upwards [hΦ_ae_t] with ω hω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity),
      ← integral_const_mul]
    have hite_int : IntegrableOn (fun s : ℝ ↦
        ‖Zh n s ω - Z_R s.toNNReal ω‖ ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (t : ℝ)) :=
      (hω.const_mul C₁).mono' (hsm_in n ω hω)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact hpt_bd n s ω)
    exact setIntegral_mono_on hite_int (hω.const_mul C₁) measurableSet_Icc
      fun s _ ↦ hpt_bd n s ω
  have hlim_outer : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫ s in Set.Icc (0 : ℝ) (t : ℝ),
      ‖Zh n s ω - Z_R s.toNNReal ω‖ ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      atTop (𝓝 0) := by
    filter_upwards [hΦ_ae_t] with ω hω
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence
        (bound := fun s ↦ C₁ * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (F := fun n s ↦ ‖Zh n s ω - Z_R s.toNNReal ω‖ ^ 2 *
          (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (f := fun _ ↦ (0 : ℝ))
        (fun n ↦ hsm_in n ω hω) (hω.const_mul C₁)
        (fun n ↦ Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact hpt_bd n s ω) <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_not_mem_finset_restrict (s := Set.Icc (0 : ℝ) (t : ℝ)) ({0, (t : ℝ)} : Set ℝ)
          (Set.toFinite _)] with s hs hne
      have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm fun h0 ↦ hne (by simp [h0]))
      have hst : s < (t : ℝ) := lt_of_le_of_ne hs.2 (fun ht' ↦ hne (by simp [ht']))
      have hZh_lim : Tendsto (fun n ↦ Zh n s ω) atTop (𝓝 (Z_R s.toNNReal ω)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hsub_t : Set.MapsTo Real.toNNReal (Set.Icc (0 : ℝ) (t : ℝ)) (Set.Iic T) :=
          fun _ hr ↦ (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans htT
        have hcont_s : ContinuousAt (fun r : ℝ ↦ Z_R r.toNNReal ω) s :=
          ((hZ_R_cont ω).comp continuous_real_toNNReal.continuousOn hsub_t).continuousAt
            (Icc_mem_nhds hs0 hst)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_s (ε / 2) (by positivity)
        set η : ℝ := min δ (min s ((t : ℝ) - s))
        have hη_pos : 0 < η := lt_min hδ_pos (lt_min hs0 (sub_pos.mpr hst))
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh_lim η hη_pos
        refine ⟨N, fun n hn ↦ ?_⟩
        have hhn : h n < η := by
          have := hN n hn
          rwa [Real.dist_eq, sub_zero, abs_of_pos (hh_pos n)] at this
        have hhn_δ : h n < δ := hhn.trans_le (min_le_left _ _)
        have hhn_s : h n < s := hhn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hhn_ts : h n < (t : ℝ) - s :=
          hhn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have heq_Zh : Zh n s ω = (h n)⁻¹ • ∫ r in (s - h n)..s, Z_R r.toNNReal ω := by
          simp only [Zh]; congr 1
          have hset : MeasurableSet {r : ℝ | r < s ∧ s ≤ r + h n} :=
            measurableSet_Iio.inter (measurableSet_Ici.preimage (measurable_id.add_const (h n)))
          have hind : (fun r : ℝ ↦ if r < s ∧ s ≤ r + h n then Z_R r.toNNReal ω else 0) =
              {r : ℝ | r < s ∧ s ≤ r + h n}.indicator (fun r ↦ Z_R r.toNNReal ω) :=
            funext fun r ↦ by simp [Set.indicator]
          rw [hind, setIntegral_indicator hset,
            intervalIntegral.integral_of_le (by linarith [hh_pos n])]
          have hsub : Set.Icc (0 : ℝ) ((t : ℝ) - h n) ∩ {r : ℝ | r < s ∧ s ≤ r + h n} =
              Set.Ico (s - h n) s := by
            ext r; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_Ico]
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨by linarith, h1⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h2, by linarith⟩
          rw [hsub]
          exact setIntegral_congr_set Ico_ae_eq_Ioc
        rw [dist_eq_norm, heq_Zh]
        have hsub_eq :
            (h n)⁻¹ • (∫ r in (s - h n)..s, Z_R r.toNNReal ω) - Z_R s.toNNReal ω =
            (h n)⁻¹ • ∫ r in (s - h n)..s, (Z_R r.toNNReal ω - Z_R s.toNNReal ω) := by
          have hint_s :
              IntervalIntegrable (fun r : ℝ ↦ Z_R r.toNNReal ω) volume (s - h n) s := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hh_pos n])]
            exact ((hZ_R_cont ω).comp continuous_real_toNNReal.continuousOn fun r hr ↦
              (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hst])).trans htT)
              |>.integrableOn_Icc
          rw [intervalIntegral.integral_sub hint_s intervalIntegrable_const,
            intervalIntegral.integral_const, smul_sub, smul_smul,
            show s - (s - h n) = h n by ring, inv_mul_cancel₀ (hh_pos n).ne', one_smul]
        rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hh_pos n).le)]
        have hbd_int : ‖∫ r in (s - h n)..s, (Z_R r.toNNReal ω - Z_R s.toNNReal ω)‖ ≤
            (ε / 2) * |s - (s - h n)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
          rw [Set.uIoc_of_le (by linarith [hh_pos n])] at hr
          have hdist_r : dist r s < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]; linarith [hr.1]
          exact le_of_lt (by simpa only [dist_eq_norm] using hδ hdist_r)
        rw [show s - (s - h n) = h n by ring, abs_of_pos (hh_pos n)] at hbd_int
        calc (h n)⁻¹ * ‖∫ r in (s - h n)..s, (Z_R r.toNNReal ω - Z_R s.toNNReal ω)‖
            ≤ (h n)⁻¹ * (ε / 2 * h n) :=
              mul_le_mul_of_nonneg_left hbd_int (inv_nonneg.mpr (hh_pos n).le)
          _ = ε / 2 := by field_simp [(hh_pos n).ne']
          _ < ε := half_lt_self hε
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero, zero_mul] using
        ((((hZh_lim.sub (tendsto_const_nhds (x := Z_R s.toNNReal ω))).norm).pow 2).mul_const
          ((Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2))
  have hRHS_lim : Tendsto (fun n ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) (t : ℝ),
        ‖Zh n s ω - Z_R s.toNNReal ω‖ ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)
      atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence
        (fun ω ↦ C₁ * ∫ s in Set.Icc (0 : ℝ) (t : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        hsm_outer (hΦ_int_t.const_mul C₁) hbd_outer hlim_outer
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hRHS_lim
  exact steklov_inner_clamped_L2_le hβ hI hY R hM_R htT (hh_pos n) (hh_lt n)

end ClampedSteklovInner

/-! ### Section 4: Main Steklov stochastic inner-product limit in measure -/

section SteklovInnerInMeasure

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable [TopologicalSpace.SeparableSpace U]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [TopologicalSpace.SeparableSpace H]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
variable {e : HilbertBasis κ ℝ U} {T : ℝ≥0}

/-- Convergence in measure of the Steklov stochastic inner-product averages to the cylindrical
inner integral `M t`. -/
theorem tendsto_steklov_inner_wiener_inMeasure
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    {Y : ℝ≥0 → Ω → H} {M : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hY : HasContinuousSupMoment ℱ P T 2 Y)
    (hM : IsCylindricalInnerIntegral ℱ P β e T Y Φ M)
    {t : ℝ≥0} (htT : t ≤ T)
    {h : ℕ → ℝ} (hh_pos : ∀ n, 0 < h n) (hh_lt : ∀ n, h n < (t : ℝ))
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
        ⟪Y r.toNNReal ω, I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ)
      atTop (M t) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨Mn, hMn, hMn_lim⟩ := hM.exists_approx
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let S_Y (ω : Ω) : ℝ := sSup ((fun s : ℝ≥0 ↦ ‖Y s ω‖) '' Set.Iic T)
  have hSY_int : Integrable S_Y P := hY.memLp_sSup_norm.integrable one_le_two
  have hSY_nn : 0 ≤ᵐ[P] S_Y := Eventually.of_forall (sSup_Iic_nonneg hY)
  have hR_tail : Tendsto (fun R : ℕ ↦ (∫ ω, S_Y ω ∂P) / ((R : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hR_tail (δ / 3) (by positivity)
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp hMn_lim ((ε / 2) * (δ / 3)) (by positivity)
  set R : ℕ := max (R₁ + 1) R₂
  have hR_pos : (0 : ℝ) < R := by
    have : 1 ≤ R := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
    exact_mod_cast this
  have hbad1 : P.real {ω | (R : ℝ) < S_Y ω} < δ / 3 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hSY_nn hSY_int (R : ℝ)
    have hsub : P.real {ω | (R : ℝ) < S_Y ω} ≤ P.real {ω | (R : ℝ) ≤ S_Y ω} :=
      measureReal_mono (μ := P) fun _ (h : (R : ℝ) < S_Y _) ↦ le_of_lt h
    have hdiv : P.real {ω | (R : ℝ) ≤ S_Y ω} ≤ (∫ ω, S_Y ω ∂P) / (R : ℝ) :=
      (le_div_iff₀' hR_pos).mpr hmarkov
    have hR1_le : (R₁ : ℝ) + 1 ≤ (R : ℝ) := by
      have : R₁ + 1 ≤ R := le_max_left _ _
      exact_mod_cast this
    have hint_nn : 0 ≤ ∫ ω, S_Y ω ∂P := integral_nonneg_of_ae hSY_nn
    have hle1 : (∫ ω, S_Y ω ∂P) / (R : ℝ) ≤ (∫ ω, S_Y ω ∂P) / ((R₁ : ℝ) + 1) :=
      div_le_div_of_nonneg_left hint_nn (by positivity) hR1_le
    have hlt1 : (∫ ω, S_Y ω ∂P) / ((R₁ : ℝ) + 1) < δ / 3 := by
      have h := hR₁ R₁ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hint_nn (by positivity))] at h
    exact (hsub.trans (hdiv.trans hle1)).trans_lt hlt1
  have hbad2 : P.real {ω | ε / 2 ≤ |Mn R t ω - M t ω|} < δ / 3 := by
    let D_R (ω : Ω) : ℝ := sSup ((fun s : ℝ≥0 ↦ |Mn R s ω - M s ω|) '' Set.Iic T)
    have hMn_sup1 : HasContinuousSupMoment ℱ P T 1 (Mn R) :=
      ⟨fun _ hs ↦ (hMn R).hasContinuousSupMoment.stronglyAdapted hs,
        (hMn R).hasContinuousSupMoment.continuousOn_path,
        (hMn R).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent one_le_two⟩
    have hsub_sup := hMn_sup1.sub hM.hasContinuousSupMoment
    have hDR_int : Integrable D_R P :=
      (hsub_sup.memLp_sSup_norm.integrable le_rfl).congr
        (Eventually.of_forall fun ω ↦ by simp only [D_R, Real.norm_eq_abs])
    have hDR_nn : 0 ≤ᵐ[P] D_R := Eventually.of_forall fun ω ↦ by
      simpa only [D_R, Pi.zero_apply, Real.norm_eq_abs] using sSup_Iic_nonneg hsub_sup ω
    have hsub : {ω | ε / 2 ≤ |Mn R t ω - M t ω|} ⊆ {ω | ε / 2 ≤ D_R ω} :=
      fun ω (hω : ε / 2 ≤ |Mn R t ω - M t ω|) ↦
        hω.trans (by simpa only [D_R, Real.norm_eq_abs] using norm_le_sSup_Iic hsub_sup ω htT)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hDR_nn hDR_int (ε / 2)
    have hlt2 : ∫ ω, D_R ω ∂P < (ε / 2) * (δ / 3) := by
      have h := hR₂ R (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg_of_ae hDR_nn)] at h
    have hle2 : (ε / 2) * P.real {ω | ε / 2 ≤ |Mn R t ω - M t ω|} < (ε / 2) * (δ / 3) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hsub) (half_pos hε).le).trans_lt
        (hmarkov.trans_lt hlt2)
    exact lt_of_mul_lt_mul_left hle2 (by positivity)
  have hL2 := tendsto_steklov_inner_clamped_L2 hβ hI hY R (hMn R) htT hh_pos hh_lt hh_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL2 ((ε / 2) ^ 2 * (δ / 3)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let A (ω : Ω) : ℝ := (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
    ⟪Y r.toNNReal ω, I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ
  let A_R (ω : Ω) : ℝ := (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
    ⟪clampBall (R : ℝ) (Y r.toNNReal ω), I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ
  have hAR_sq_int : Integrable (fun ω ↦ (A_R ω - Mn R t ω) ^ 2) P := by
    have hL_pos : 0 < (t : ℝ) - h n := sub_pos.mpr (hh_lt n)
    have hAR_sm : AEStronglyMeasurable A_R P := by
      let L := (t : ℝ) - h n
      let Δ (K : ℕ) : ℝ := L / ((K : ℝ) + 1)
      let RK (K : ℕ) (ω : Ω) : ℝ :=
        (h n)⁻¹ * (Δ K * ∑ j ∈ Finset.range (K + 1),
          ⟪clampBall (R : ℝ) (Y ((j : ℝ) * Δ K).toNNReal ω),
            I ((j : ℝ) * Δ K + h n).toNNReal ω - I ((j : ℝ) * Δ K).toNNReal ω⟫_ℝ)
      have hRK_sm (K : ℕ) : AEStronglyMeasurable (RK K) P := by
        refine (StronglyMeasurable.const_mul (StronglyMeasurable.const_mul ?_ _) _)
          |>.aestronglyMeasurable
        refine Finset.stronglyMeasurable_fun_sum (Finset.range (K + 1)) fun j hj ↦ ?_
        have h1_le : ((j : ℝ) * Δ K + h n).toNNReal ≤ T := by
          refine (Real.toNNReal_le_iff_le_coe.mpr ?_).trans htT
          have hj_le : (j : ℝ) ≤ (K : ℝ) + 1 := by
            have : j ≤ K + 1 := (Finset.mem_range.mp hj).le
            exact_mod_cast this
          have hmul : (j : ℝ) * Δ K ≤ L :=
            (mul_le_mul_of_nonneg_right hj_le (div_nonneg hL_pos.le (by positivity))).trans_eq
              (mul_div_cancel₀ L (by positivity))
          linarith
        have h2_le : ((j : ℝ) * Δ K).toNNReal ≤ T :=
          (Real.toNNReal_le_toNNReal (by linarith [hh_pos n])).trans h1_le
        have ha :
            StronglyMeasurable (fun ω ↦ clampBall (R : ℝ) (Y ((j : ℝ) * Δ K).toNNReal ω)) :=
          ((continuous_clampBall (Nat.cast_nonneg R)).comp_stronglyMeasurable
            (hY.stronglyAdapted h2_le)).mono (ℱ.le _)
        have hb : StronglyMeasurable (fun ω ↦
            I ((j : ℝ) * Δ K + h n).toNNReal ω - I ((j : ℝ) * Δ K).toNNReal ω) :=
          ((hI.hasContinuousSupMoment.stronglyAdapted h1_le).mono (ℱ.le _)).sub
            ((hI.hasContinuousSupMoment.stronglyAdapted h2_le).mono (ℱ.le _))
        exact continuous_inner.comp_stronglyMeasurable (ha.prodMk hb)
      exact aestronglyMeasurable_of_tendsto_ae atTop hRK_sm (Eventually.of_forall fun ω ↦
        tendsto_steklov_riemann_inner hI.hasContinuousSupMoment hY R htT (hh_pos n) (hh_lt n) ω)
    have hSI_sq := hI.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq
    have hM_sq := ((hMn R).hasContinuousSupMoment.memLp_eval htT).integrable_sq
    refine ((hSI_sq.const_mul (2 * (2 * (h n)⁻¹ * ((t : ℝ) - h n) * R) ^ 2)).add
      (hM_sq.const_mul 2)).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable
        (hAR_sm.sub (StronglyMeasurable.aestronglyMeasurable
          (((hMn R).hasContinuousSupMoment.stronglyAdapted htT).mono (ℱ.le _)))))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    let S_I := sSup ((fun s : ℝ≥0 ↦ ‖I s ω‖) '' Set.Iic T)
    have hS_nn : 0 ≤ S_I := sSup_Iic_nonneg hI.hasContinuousSupMoment ω
    have hAR_le : |A_R ω| ≤ 2 * (h n)⁻¹ * ((t : ℝ) - h n) * R * S_I := by
      simp only [A_R]
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hh_pos n))]
      have hint_le : |∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
          ⟪clampBall (R : ℝ) (Y r.toNNReal ω), I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ| ≤
          ((R : ℝ) * (2 * S_I)) * ((t : ℝ) - h n) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL_pos.le,
          ← Real.norm_eq_abs]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := (t : ℝ) - h n) (C := (R : ℝ) * (2 * S_I))
          (f := fun r ↦ ⟪clampBall (R : ℝ) (Y r.toNNReal ω),
            I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ) fun r hr ↦ by
            rw [Set.uIoc_of_le hL_pos.le] at hr
            rw [Real.norm_eq_abs]
            refine (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (norm_clampBall_le_radius (Nat.cast_nonneg R) _) ?_
                (norm_nonneg _) (Nat.cast_nonneg R))
            have h1 : (r + h n).toNNReal ≤ T :=
              (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])).trans htT
            have h2 : r.toNNReal ≤ T :=
              (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT
            exact (norm_sub_le _ _).trans
              (by linarith [norm_le_sSup_Iic hI.hasContinuousSupMoment ω h1,
                norm_le_sSup_Iic hI.hasContinuousSupMoment ω h2])
        rwa [sub_zero, abs_of_pos hL_pos] at hbd
      calc (h n)⁻¹ * |∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            ⟪clampBall (R : ℝ) (Y r.toNNReal ω), I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ|
          ≤ (h n)⁻¹ * (((R : ℝ) * (2 * S_I)) * ((t : ℝ) - h n)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (hh_pos n).le)
        _ = 2 * (h n)⁻¹ * ((t : ℝ) - h n) * R * S_I := by ring
    have hsq : (A_R ω) ^ 2 ≤ (2 * (h n)⁻¹ * ((t : ℝ) - h n) * R) ^ 2 * S_I ^ 2 := by
      rw [← sq_abs (A_R ω), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hAR_le 2
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (A_R ω + Mn R t ω)]
  have hbad3 : P.real {ω | ε / 2 ≤ |A_R ω - Mn R t ω|} < δ / 3 := by
    have hsub : {ω | ε / 2 ≤ |A_R ω - Mn R t ω|} ⊆ {ω | (ε / 2) ^ 2 ≤ (A_R ω - Mn R t ω) ^ 2} :=
      fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [← sq_abs (A_R ω - Mn R t ω)]
        exact pow_le_pow_left₀ (by positivity) hω 2
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hAR_sq_int ((ε / 2) ^ 2)
    have hlt3 : ∫ ω, (A_R ω - Mn R t ω) ^ 2 ∂P < (ε / 2) ^ 2 * (δ / 3) := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
    have hle3 : (ε / 2) ^ 2 * P.real {ω | ε / 2 ≤ |A_R ω - Mn R t ω|} <
        (ε / 2) ^ 2 * (δ / 3) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hsub) (sq_nonneg (ε / 2))).trans_lt
        (hmarkov.trans_lt hlt3)
    exact lt_of_mul_lt_mul_left hle3 (by positivity)
  have hcover : {ω | ε ≤ ‖A ω - M t ω‖} ⊆
      {ω | (R : ℝ) < S_Y ω} ∪
        ({ω | ε / 2 ≤ |A_R ω - Mn R t ω|} ∪ {ω | ε / 2 ≤ |Mn R t ω - M t ω|}) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
    have hA_eq : A ω = A_R ω := by
      simp only [A, A_R]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
      have hrT : r.toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT
      rw [clampBall_eq_self_of_norm_le ((norm_le_sSup_Iic hY ω hrT).trans hnot.1)]
    have htri : |A ω - M t ω| ≤ |A_R ω - Mn R t ω| + |Mn R t ω - M t ω| := by
      rw [hA_eq, show A_R ω - M t ω = (A_R ω - Mn R t ω) + (Mn R t ω - M t ω) by ring]
      exact abs_add_le _ _
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    linarith [hnot.2.1, hnot.2.2]
  have h1 := measureReal_mono (μ := P) hcover
  have h2 := measureReal_union_le (μ := P) {ω | (R : ℝ) < S_Y ω}
    ({ω | ε / 2 ≤ |A_R ω - Mn R t ω|} ∪ {ω | ε / 2 ≤ |Mn R t ω - M t ω|})
  have h3 := measureReal_union_le (μ := P) {ω | ε / 2 ≤ |A_R ω - Mn R t ω|}
    {ω | ε / 2 ≤ |Mn R t ω - M t ω|}
  linarith

end SteklovInnerInMeasure

end ProbabilityTheory
