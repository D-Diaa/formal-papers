/-
Copyright (c) 2026 Formal-Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal-Papers Contributors
-/
module

public import PaperLib.Probability.SPDE.CylindricalGirsanovBrownian
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovExp
import PaperLib.Probability.VariationalSPDE.CylindricalElem
import PaperLib.Probability.VariationalSPDE.CylindricalQuadVar

/-!
# Girsanov Drift-Shift Formula for Cylindrical Wiener Integrals

This file proves the cylindrical Girsanov drift-shift formula for Hilbert–Schmidt stochastic
integrals: if `v` is a uniformly Hilbert–Schmidt bounded strongly progressive integrand on `[0, T]`
with tilted measure `Q = E_T · P` and Girsanov-shifted cylindrical Brownian motion
`W k t = β k t - ∫₀^{t ∧ T} v_s(e_k) ds`, then for any strongly progressive Hilbert–Schmidt
integrand `A` on `[0, u]` whose `L²([0, u])` Hilbert–Schmidt energy is both `P`- and
`Q`-integrable, the cylindrical Wiener integral `J_W` of `A` against `W` under `Q` satisfies
`Q`-almost surely:
`J_W u ω = J_β u ω - ∫ s in Icc 0 (min u T), (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω)`.

## Main results

* `PaperLib.ProbabilityTheory.exists_isCylindricalHSWienerIntegral_girsanov_shift`:
  Girsanov drift-shift identity for general Hilbert–Schmidt cylindrical Wiener integrals.

## References

* G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed.,
  Cambridge University Press, 2014, Theorem 10.14. DOI: `10.1017/CBO9781107295513`.
-/

open MeasureTheory ProbabilityTheory Filter Topology TauCeti
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

public section

private lemma integral_Ioc_nnvolume_eq_Icc_volume_shift (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, g s ∂nnvolume =
      ∫ s in Set.Icc (0 : ℝ) (t : ℝ), g s.toNNReal := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hmap : nnvolume.map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ici 0) := map_coe_nnvolume
  have heq_f : (Set.Ioc 0 t).indicator g =
      fun s : ℝ≥0 ↦ (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun x : ℝ ↦ g x.toNNReal) (s : ℝ) := by
    ext s
    by_cases hs : s ∈ Set.Ioc 0 t
    · have hs' : (s : ℝ) ∈ Set.Ioc (0 : ℝ) (t : ℝ) :=
        ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩
      simp [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
    · have hs' : (s : ℝ) ∉ Set.Ioc (0 : ℝ) (t : ℝ) := fun h ↦
        hs ⟨NNReal.coe_pos.mp h.1, NNReal.coe_le_coe.mp h.2⟩
      simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
  have hsub_Ici : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
  rw [← integral_indicator measurableSet_Ioc, heq_f, ← he.integral_map, hmap,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub_Ici, ← integral_Icc_eq_integral_Ioc]

private lemma integrable_finset_sum_shift {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hf_a.add hf_s

private lemma integral_finset_sum_shift {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_shift s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hf_a hf_s, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma isHilbertSchmidt_finset_sum_shift {U ι : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (s : Finset ι) {f : ι → (U →L[ℝ] ℝ)}
    (hf : ∀ i ∈ s, (f i).IsHilbertSchmidt) :
    (∑ i ∈ s, f i).IsHilbertSchmidt := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_ae_of_tendsto_integral_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf_nn : ∀ n ω, 0 ≤ f n ω)
    (hf_int : ∀ n, Integrable (f n) μ)
    (hlim : Tendsto (fun n ↦ ∫ ω, f n ω ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f (ns k) ω) atTop (𝓝 0) := by
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∫ ω, f n ω ∂μ < (1 / 2 : ℝ) ^ k := fun k ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ((1 / 2 : ℝ) ^ k) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hf_nn n))] at hdist
    exact hdist
  choose N hN using hex
  let ns : ℕ → ℕ := Nat.rec (N 0) (fun k prev ↦ max (prev + 1) (N (k + 1)))
  have hmono : StrictMono ns := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hbd : ∀ k, ∫ ω, f (ns k) ω ∂μ < (1 / 2 : ℝ) ^ k := fun k ↦ by
    cases k with
    | zero => exact hN 0 (N 0) le_rfl
    | succ k => exact hN (k + 1) (ns (k + 1)) (le_max_right _ _)
  have hae_m : ∀ k, AEMeasurable (fun ω ↦ ENNReal.ofReal (f (ns k) ω)) μ := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hf_int (ns k)).aestronglyMeasurable.aemeasurable
  have hlint_lt : ∫⁻ ω, (∑' k, ENNReal.ofReal (f (ns k) ω)) ∂μ < ⊤ := by
    rw [lintegral_tsum hae_m]
    calc
      ∑' k, ∫⁻ ω, ENNReal.ofReal (f (ns k) ω) ∂μ
          = ∑' k, ENNReal.ofReal (∫ ω, f (ns k) ω ∂μ) := by
            refine tsum_congr fun k ↦ ?_
            exact (ofReal_integral_eq_lintegral_ofReal (hf_int (ns k))
              (Eventually.of_forall (hf_nn (ns k)))).symm
      _ ≤ ∑' k, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
            tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hbd k).le
      _ = ENNReal.ofReal (∑' k, (1 / 2 : ℝ) ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geometric_two).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ω ∂μ, (∑' k, ENNReal.ofReal (f (ns k) ω)) ≠ ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hae_m) hlint_lt.ne |>.mono fun _ h ↦ h.ne
  refine ⟨ns, hmono, hae_fin.mono fun ω hfin ↦ ?_⟩
  have hsum : Summable (fun k ↦ f (ns k) ω) := by
    refine summable_of_sum_le (fun k ↦ hf_nn (ns k) ω)
      (c := (∑' k, ENNReal.ofReal (f (ns k) ω)).toReal) fun s ↦ ?_
    have hle : ENNReal.ofReal (∑ k ∈ s, f (ns k) ω) ≤ ∑' k, ENNReal.ofReal (f (ns k) ω) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hf_nn (ns k) ω]
      exact sum_le_tsum s
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  exact hsum.tendsto_atTop_zero

private lemma hilbertSchmidtInner_finset_sum_smulRight
    {κ U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (e : HilbertBasis κ ℝ U) (F : Finset κ) (c : κ → ℝ) {B : U →L[ℝ] ℝ}
    (hB : B.IsHilbertSchmidt) :
    (∑ k ∈ F, (innerSL ℝ (e k)).smulRight (c k)).hilbertSchmidtInner B =
      ∑ k ∈ F, c k * B (e k) := by
  classical
  have hterm (k : κ) : (innerSL ℝ (e k)).smulRight (c k) = c k • innerSL ℝ (e k) := by
    ext u
    simp [innerSL_apply_apply, mul_comm]
  have hsingle (k : κ) : (innerSL ℝ (e k)).hilbertSchmidtInner B = B (e k) := by
    rw [ContinuousLinearMap.hilbertSchmidtInner_eq_tsum (isHilbertSchmidt_innerSL (e k)) hB e]
    rw [tsum_eq_single k]
    · simp [innerSL_apply_apply, e.orthonormal.1 k]
    · intro j hj
      simp [innerSL_apply_apply, e.orthonormal.2 hj.symm]
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ContinuousLinearMap.hilbertSchmidtInner_add_left
        (by rw [hterm]; exact (isHilbertSchmidt_innerSL (e a)).smul (c a))
        (isHilbertSchmidt_finset_sum_shift s fun k _ ↦ by
          rw [hterm]; exact (isHilbertSchmidt_innerSL (e k)).smul (c k)) hB,
      hterm a, ContinuousLinearMap.hilbertSchmidtInner_smul_left, hsingle a, ih]
    simp only [conj_trivial]

private lemma cylindricalElemIntegral_girsanov_shift
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ}
    (e : HilbertBasis κ ℝ U) (T u : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)}
    {R : ℝ} (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hv_hs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt)
    (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (M : ℕ) (F : Finset κ) (σ : ℕ → ℝ≥0) (aΨ : ℕ → Ω → (U →L[ℝ] ℝ))
    (hσ_mono : StrictMonoOn σ (Set.Iic M)) (hσ_le : ∀ j ≤ M, σ j ≤ u) (ω : Ω) :
    let W : κ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
      β k t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume
    cylindricalElemIntegral e W (fun i ↦ min (σ i) u) aΨ F M ω =
      cylindricalElemIntegral e β (fun i ↦ min (σ i) u) aΨ F M ω -
        ∫ s in Set.Icc (0 : ℝ) (min u T : ℝ≥0),
          (hsStepApprox e F σ aΨ M s ω).hilbertSchmidtInner (v s.toNNReal ω) := by
  classical
  intro W
  have hint_v (k : κ) : IntegrableOn (fun s : ℝ ↦ v s.toNNReal ω (e k))
      (Set.Icc (0 : ℝ) (T : ℝ)) volume := by
    have hprog_k : IsStronglyProgressiveOn ℱ T (fun s ω ↦ v s ω (e k)) :=
      hv_prog.comp_continuous (ContinuousLinearMap.apply ℝ ℝ (e k)).continuous
    have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦ v s.toNNReal ω (e k))
        (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) :=
      (hprog_k.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by simp [hs])
    refine (integrableOn_const (C := R) (hs := measure_Icc_lt_top.ne)).mono' hsm_s
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hsq : ‖v s.toNNReal ω (e k)‖ ^ 2 ≤ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
      rw [← (hv_hs _ hsT ω).tsum_norm_sq_apply e]
      exact ((hv_hs _ hsT ω).summable_norm_sq_apply e).le_tsum k fun _ _ ↦ sq_nonneg _
    have h1 : ‖v s.toNNReal ω (e k)‖ ≤ (v s.toNNReal ω).hilbertSchmidtNorm := by
      nlinarith [norm_nonneg (v s.toNNReal ω (e k)),
        ContinuousLinearMap.hilbertSchmidtNorm_nonneg (v s.toNNReal ω)]
    exact h1.trans (hv_bd _ hsT ω)
  have hint_v_min (k : κ) : IntegrableOn (fun s : ℝ ↦ v s.toNNReal ω (e k))
      (Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ)) volume :=
    (hint_v k).mono_set (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_right u T)))
  have hpoint (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ)) :
      (hsStepApprox e F σ aΨ M s ω).hilbertSchmidtInner (v s.toNNReal ω) =
        ∑ i ∈ Finset.range M,
          (Set.Ioc (σ i : ℝ) (σ (i + 1) : ℝ)).indicator
            (fun t ↦ ∑ k ∈ F, aΨ i ω (e k) * v t.toNNReal ω (e k)) s := by
    have hsT : s.toNNReal ≤ T :=
      (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans (min_le_right u T)
    have hv_s : (v s.toNNReal ω).IsHilbertSchmidt := hv_hs _ hsT ω
    have hterm_hs (i : ℕ) : ((Set.Ioc (σ i : ℝ) (σ (i + 1) : ℝ)).indicator
        (fun _ ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (aΨ i ω (e k))) s).IsHilbertSchmidt := by
      by_cases hi : s ∈ Set.Ioc (σ i : ℝ) (σ (i + 1) : ℝ)
      · rw [Set.indicator_of_mem hi]
        refine isHilbertSchmidt_finset_sum_shift F fun k _ ↦ ?_
        have heq : (innerSL ℝ (e k)).smulRight (aΨ i ω (e k)) =
            aΨ i ω (e k) • innerSL ℝ (e k) := by
          ext x; simp [innerSL_apply_apply, mul_comm]
        rw [heq]; exact (isHilbertSchmidt_innerSL (e k)).smul _
      · rw [Set.indicator_of_notMem hi]; simp
    have hsum_inner : ∀ S : Finset ℕ,
        (∑ i ∈ S, (Set.Ioc (σ i : ℝ) (σ (i + 1) : ℝ)).indicator
          (fun _ ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (aΨ i ω (e k))) s).hilbertSchmidtInner
            (v s.toNNReal ω) =
        ∑ i ∈ S, ((Set.Ioc (σ i : ℝ) (σ (i + 1) : ℝ)).indicator
          (fun _ ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (aΨ i ω (e k))) s).hilbertSchmidtInner
            (v s.toNNReal ω) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          ContinuousLinearMap.hilbertSchmidtInner_add_left (hterm_hs a)
            (isHilbertSchmidt_finset_sum_shift S fun i _ ↦ hterm_hs i) hv_s, ih]
    rw [hsStepApprox_def, hsum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : s ∈ Set.Ioc (σ i : ℝ) (σ (i + 1) : ℝ)
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]
      exact hilbertSchmidtInner_finset_sum_smulRight e F (fun k ↦ aΨ i ω (e k)) hv_s
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi,
        ContinuousLinearMap.hilbertSchmidtInner_zero_left]
  rw [setIntegral_congr_fun measurableSet_Icc hpoint]
  have hint_term (i : ℕ) : IntegrableOn (fun s : ℝ ↦
      (Set.Ioc (σ i : ℝ) (σ (i + 1) : ℝ)).indicator
        (fun t ↦ ∑ k ∈ F, aΨ i ω (e k) * v t.toNNReal ω (e k)) s)
      (Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ)) volume := by
    refine Integrable.indicator ?_ measurableSet_Ioc
    exact integrable_finset_sum_shift F fun k _ ↦ (hint_v_min k).const_mul _
  rw [integral_finset_sum_shift (Finset.range M) fun i _ ↦ hint_term i]
  simp only [cylindricalElemIntegral_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiM : i < M := Finset.mem_range.mp hi
  have hσ_lt : σ i ≤ σ (i + 1) :=
    (hσ_mono (Nat.le_of_lt hiM) (Nat.succ_le_of_lt hiM) (Nat.lt_succ_self i)).le
  have hσi_u : σ i ≤ u := hσ_le i (Nat.le_of_lt hiM)
  have hσi1_u : σ (i + 1) ≤ u := hσ_le (i + 1) (Nat.succ_le_of_lt hiM)
  have hinter_eq : Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ) ∩ Set.Ioc (σ i : ℝ) (σ (i + 1) : ℝ) =
      Set.Ioc ((min (σ i) T : ℝ≥0) : ℝ) ((min (σ (i + 1)) T : ℝ≥0) : ℝ) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc, NNReal.coe_min, le_min_iff,
      min_lt_iff]
    constructor
    · rintro ⟨⟨_, hsu, hsT⟩, h1, h2⟩
      exact ⟨Or.inl h1, h2, hsT⟩
    · rintro ⟨h1 | h1, h2, hsT⟩
      · exact ⟨⟨(σ i).coe_nonneg.trans h1.le, h2.trans (NNReal.coe_le_coe.mpr hσi1_u), hsT⟩,
          h1, h2⟩
      · exact absurd (h1.trans_le hsT) (lt_irrefl _)
  rw [setIntegral_indicator measurableSet_Ioc, hinter_eq,
    integral_finset_sum_shift F fun k _ ↦ ((hint_v_min k).mono_set
      (hinter_eq ▸ Set.inter_subset_left)).const_mul _]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, min_eq_left hσi1_u, min_eq_left hσi_u]
  dsimp only [W]
  have hsub_int :
      (∫ s in Set.Ioc 0 (min (σ (i + 1)) T), v s ω (e k) ∂nnvolume) -
        (∫ s in Set.Ioc 0 (min (σ i) T), v s ω (e k) ∂nnvolume) =
      ∫ s in Set.Ioc ((min (σ i) T : ℝ≥0) : ℝ) ((min (σ (i + 1)) T : ℝ≥0) : ℝ),
        v s.toNNReal ω (e k) := by
    rw [integral_Ioc_nnvolume_eq_Icc_volume_shift, integral_Ioc_nnvolume_eq_Icc_volume_shift,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hle_m : ((min (σ i) T : ℝ≥0) : ℝ) ≤ ((min (σ (i + 1)) T : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr (min_le_min_right T hσ_lt)
    have hunion : Set.Ioc (0 : ℝ) ((min (σ (i + 1)) T : ℝ≥0) : ℝ) =
        Set.Ioc (0 : ℝ) ((min (σ i) T : ℝ≥0) : ℝ) ∪
        Set.Ioc ((min (σ i) T : ℝ≥0) : ℝ) ((min (σ (i + 1)) T : ℝ≥0) : ℝ) :=
      (Set.Ioc_union_Ioc_eq_Ioc (min (σ i) T).coe_nonneg hle_m).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) ((min (σ i) T : ℝ≥0) : ℝ))
        (Set.Ioc ((min (σ i) T : ℝ≥0) : ℝ) ((min (σ (i + 1)) T : ℝ≥0) : ℝ)) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hsub1 : Set.Ioc (0 : ℝ) ((min (σ i) T : ℝ≥0) : ℝ) ⊆ Set.Icc (0 : ℝ) (T : ℝ) :=
      fun _ hs ↦ ⟨hs.1.le, hs.2.trans (NNReal.coe_le_coe.mpr (min_le_right _ _))⟩
    have hsub2 : Set.Ioc ((min (σ i) T : ℝ≥0) : ℝ) ((min (σ (i + 1)) T : ℝ≥0) : ℝ) ⊆
        Set.Icc (0 : ℝ) (T : ℝ) :=
      fun _ hs ↦ ⟨(min (σ i) T).coe_nonneg.trans hs.1.le,
        hs.2.trans (NNReal.coe_le_coe.mpr (min_le_right _ _))⟩
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc ((hint_v k).mono_set hsub1)
      ((hint_v k).mono_set hsub2)]
    ring
  rw [← hsub_int]
  simp only [smul_eq_mul]
  ring

private lemma tendsto_drift_of_tendsto_hsNorm_sq
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {T u : ℝ≥0} {R : ℝ}
    {A : ℝ≥0 → (U →L[ℝ] ℝ)} {Am : ℕ → ℝ → (U →L[ℝ] ℝ)} {v : ℝ≥0 → (U →L[ℝ] ℝ)}
    (hA_hs : ∀ s ≤ u, (A s).IsHilbertSchmidt)
    (hAm_hs : ∀ m, ∀ s ∈ Set.Icc (0 : ℝ) (min u T : ℝ≥0), (Am m s).IsHilbertSchmidt)
    (hv_hs : ∀ s ≤ T, (v s).IsHilbertSchmidt)
    (hv_bd : ∀ s ≤ T, (v s).hilbertSchmidtNorm ≤ R)
    (hA_int : IntegrableOn (fun s : ℝ ↦ (A s.toNNReal).hilbertSchmidtInner (v s.toNNReal))
      (Set.Icc (0 : ℝ) (min u T : ℝ≥0)) volume)
    (hAm_int : ∀ m, IntegrableOn (fun s : ℝ ↦ (Am m s).hilbertSchmidtInner (v s.toNNReal))
      (Set.Icc (0 : ℝ) (min u T : ℝ≥0)) volume)
    (hdiff_int : ∀ m, IntegrableOn (fun s : ℝ ↦ (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) (u : ℝ)) volume)
    (hlim : Tendsto (fun m ↦ ∫ s in Set.Icc (0 : ℝ) (u : ℝ),
      (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ s in Set.Icc (0 : ℝ) (min u T : ℝ≥0),
        (Am m s).hilbertSchmidtInner (v s.toNNReal))
      atTop (𝓝 (∫ s in Set.Icc (0 : ℝ) (min u T : ℝ≥0),
        (A s.toNNReal).hilbertSchmidtInner (v s.toNNReal))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsub : Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ) ⊆ Set.Icc (0 : ℝ) (u : ℝ) :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_left u T))
  let δ : ℝ := ε / (2 * ((min u T : ℝ≥0) : ℝ) + 2)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hC_pos : 0 < R ^ 2 / (4 * δ) + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / (2 * (R ^ 2 / (4 * δ) + 1))) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm, ← integral_sub (hA_int) (hAm_int m)]
  have hbound : ‖∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
      ((A s.toNNReal).hilbertSchmidtInner (v s.toNNReal) -
        (Am m s).hilbertSchmidtInner (v s.toNNReal))‖ ≤
      ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (δ + (R ^ 2 / (4 * δ)) * (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (hA_int.sub (hAm_int m)).norm
      ((integrableOn_const (C := δ) (hs := measure_Icc_lt_top.ne)).add
        (((hdiff_int m).mono_set hsub).const_mul _)) measurableSet_Icc fun s hs ↦ ?_
    have hsu : s.toNNReal ≤ u :=
      (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans (min_le_left u T)
    have hsT : s.toNNReal ≤ T :=
      (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans (min_le_right u T)
    rw [← ContinuousLinearMap.hilbertSchmidtInner_sub_left (hA_hs _ hsu) (hAm_hs m s hs)
      (hv_hs _ hsT)]
    have hcs : ‖(A s.toNNReal - Am m s).hilbertSchmidtInner (v s.toNNReal)‖ ≤
        (A s.toNNReal - Am m s).hilbertSchmidtNorm * R :=
      (ContinuousLinearMap.norm_hilbertSchmidtInner_le
        ((hA_hs _ hsu).sub (hAm_hs m s hs)) (hv_hs _ hsT)).trans
        (mul_le_mul_of_nonneg_left (hv_bd _ hsT) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
    have hyoung : (A s.toNNReal - Am m s).hilbertSchmidtNorm * R ≤
        δ + (R ^ 2 / (4 * δ)) * (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2 := by
      have hsq : 0 ≤ (R / (2 * Real.sqrt δ) * (A s.toNNReal - Am m s).hilbertSchmidtNorm -
          Real.sqrt δ) ^ 2 := sq_nonneg _
      have hsd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ_pos.le
      have hsd_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
      have hexp : (R / (2 * Real.sqrt δ) * (A s.toNNReal - Am m s).hilbertSchmidtNorm -
          Real.sqrt δ) ^ 2 =
          (R ^ 2 / (4 * δ)) * (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2 -
          (A s.toNNReal - Am m s).hilbertSchmidtNorm * R + δ := by
        field_simp [hsd_ne, hδ_pos.ne']
        rw [hsd]; ring
      linarith
    exact hcs.trans hyoung
  have hrhs : ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (δ + (R ^ 2 / (4 * δ)) * (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2) =
      δ * ((min u T : ℝ≥0) : ℝ) +
        (R ^ 2 / (4 * δ)) * ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
          (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2 := by
    rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (((hdiff_int m).mono_set hsub).const_mul _),
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (min u T).coe_nonneg, mul_comm, integral_const_mul]
  have hmono_int : ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2 ≤
      ∫ s in Set.Icc (0 : ℝ) (u : ℝ), (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2 :=
    setIntegral_mono_set (hdiff_int m) (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub)
  have hm_lt : ∫ s in Set.Icc (0 : ℝ) (u : ℝ), (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2 <
      ε / (2 * (R ^ 2 / (4 * δ) + 1)) := by
    have hd := hN m hm
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)] at hd
    exact hd
  have h1 : δ * ((min u T : ℝ≥0) : ℝ) < ε / 2 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(min u T).coe_nonneg]
  have h2 : (R ^ 2 / (4 * δ)) *
      ∫ s in Set.Icc (0 : ℝ) (u : ℝ), (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2 ≤ ε / 2 := by
    have hcoeff : R ^ 2 / (4 * δ) ≤ R ^ 2 / (4 * δ) + 1 := le_add_of_nonneg_right zero_le_one
    have hnn : 0 ≤ ∫ s in Set.Icc (0 : ℝ) (u : ℝ),
        (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hle1 := mul_le_mul_of_nonneg_right hcoeff hnn
    have hle2 : (R ^ 2 / (4 * δ) + 1) *
        ∫ s in Set.Icc (0 : ℝ) (u : ℝ), (A s.toNNReal - Am m s).hilbertSchmidtNorm ^ 2 ≤
        (R ^ 2 / (4 * δ) + 1) * (ε / (2 * (R ^ 2 / (4 * δ) + 1))) :=
      mul_le_mul_of_nonneg_left hm_lt.le hC_pos.le
    have hsimp : (R ^ 2 / (4 * δ) + 1) * (ε / (2 * (R ^ 2 / (4 * δ) + 1))) = ε / 2 := by
      field_simp [hC_pos.ne']
    linarith
  have hnorm_eq : ‖∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
      ((A s.toNNReal).hilbertSchmidtInner (v s.toNNReal) -
        (Am m s).hilbertSchmidtInner (v s.toNNReal))‖ =
      |∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        ((A s.toNNReal).hilbertSchmidtInner (v s.toNNReal) -
          (Am m s).hilbertSchmidtInner (v s.toNNReal))| := Real.norm_eq_abs _
  rw [← hnorm_eq]
  have hmul_le := mul_le_mul_of_nonneg_left hmono_int (by positivity : 0 ≤ R ^ 2 / (4 * δ))
  linarith

private lemma integrableOn_hsInner_of_hsNorm_sq
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} (e : HilbertBasis κ ℝ U) {T u : ℝ≥0}
    {A v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hA_prog : IsStronglyProgressiveOn ℱ u A)
    (hA_hs : ∀ s ≤ u, ∀ ω, (A s ω).IsHilbertSchmidt)
    (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hv_hs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt)
    (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    {ω : Ω}
    (hA_int : IntegrableOn (fun s : ℝ ↦ (A s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) (u : ℝ)) volume) :
    IntegrableOn (fun s : ℝ ↦ (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω))
      (Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ)) volume := by
  let m : ℝ≥0 := min u T
  have hmu : m ≤ u := min_le_left u T
  have hmT : m ≤ T := min_le_right u T
  have hA_prog_m : IsStronglyProgressiveOn ℱ m A :=
    fun t ht ↦ hA_prog t (ht.trans hmu)
  have hv_prog_m : IsStronglyProgressiveOn ℱ m v :=
    fun t ht ↦ hv_prog t (ht.trans hmT)
  have hA_hs_m : ∀ s ≤ m, ∀ ω', (A s ω').IsHilbertSchmidt := fun s hs ↦ hA_hs s (hs.trans hmu)
  have hv_hs_m : ∀ s ≤ m, ∀ ω', (v s ω').IsHilbertSchmidt := fun s hs ↦ hv_hs s (hs.trans hmT)
  have hadd_prog : IsStronglyProgressiveOn ℱ m (fun s ω' ↦ A s ω' + v s ω') :=
    fun t ht ↦ (hA_prog_m t ht).add (hv_prog_m t ht)
  have hsub_prog : IsStronglyProgressiveOn ℱ m (fun s ω' ↦ A s ω' - v s ω') :=
    fun t ht ↦ (hA_prog_m t ht).sub (hv_prog_m t ht)
  have h1 := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hadd_prog
    (fun s hs ω' ↦ (hA_hs_m s hs ω').add (hv_hs_m s hs ω'))
  have h2 := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hsub_prog
    (fun s hs ω' ↦ (hA_hs_m s hs ω').sub (hv_hs_m s hs ω'))
  have hpol_prog : IsStronglyProgressiveOn ℱ m
      (fun s ω' ↦ (1 / 4 : ℝ) * ((A s ω' + v s ω').hilbertSchmidtNorm ^ 2 -
        (A s ω' - v s ω').hilbertSchmidtNorm ^ 2)) :=
    fun t ht ↦ ((h1 t ht).sub (h2 t ht)).const_mul (1 / 4 : ℝ)
  have hpol_eq : ∀ s ∈ Set.Icc (0 : ℝ) (m : ℝ),
      (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω) =
        (1 / 4 : ℝ) * ((A s.toNNReal ω + v s.toNNReal ω).hilbertSchmidtNorm ^ 2 -
          (A s.toNNReal ω - v s.toNNReal ω).hilbertSchmidtNorm ^ 2) := fun s hs ↦ by
    have hsm : s.toNNReal ≤ m := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hA' := hA_hs_m _ hsm ω
    have hv' := hv_hs_m _ hsm ω
    have hsym : (v s.toNNReal ω).hilbertSchmidtInner (A s.toNNReal ω) =
        (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω) := by
      simpa using ContinuousLinearMap.hilbertSchmidtInner_conj_symm
        (A s.toNNReal ω) (v s.toNNReal ω)
    have hadd_sq : (A s.toNNReal ω + v s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
        (A s.toNNReal ω + v s.toNNReal ω).hilbertSchmidtInner
          (A s.toNNReal ω + v s.toNNReal ω) := by
      simpa using (ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm
        (A s.toNNReal ω + v s.toNNReal ω)).symm
    have hsub_sq : (A s.toNNReal ω - v s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
        (A s.toNNReal ω - v s.toNNReal ω).hilbertSchmidtInner
          (A s.toNNReal ω - v s.toNNReal ω) := by
      simpa using (ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm
        (A s.toNNReal ω - v s.toNNReal ω)).symm
    rw [hadd_sq, hsub_sq,
      ContinuousLinearMap.hilbertSchmidtInner_add_left hA' hv' (hA'.add hv'),
      ContinuousLinearMap.hilbertSchmidtInner_add_right hA' hA' hv',
      ContinuousLinearMap.hilbertSchmidtInner_add_right hv' hA' hv',
      ContinuousLinearMap.hilbertSchmidtInner_sub_left hA' hv' (hA'.sub hv'),
      ContinuousLinearMap.hilbertSchmidtInner_sub_right hA' hA' hv',
      ContinuousLinearMap.hilbertSchmidtInner_sub_right hv' hA' hv', hsym]
    ring
  have hsm_pol : AEStronglyMeasurable
      (fun s : ℝ ↦ (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω))
      (volume.restrict (Set.Icc (0 : ℝ) (m : ℝ))) := by
    have hsm0 := (hpol_prog.stronglyMeasurable_indicator_Icc.comp_measurable
      (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable (μ := volume)
    exact hsm0.restrict.congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by simp [hs, hpol_eq s hs])
  have hdom : IntegrableOn (fun s : ℝ ↦ R * (1 + (A s.toNNReal ω).hilbertSchmidtNorm ^ 2))
      (Set.Icc (0 : ℝ) (m : ℝ)) volume :=
    ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add
      (hA_int.mono_set (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hmu)))).const_mul R
  refine hdom.mono' hsm_pol (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
  have hsm : s.toNNReal ≤ m := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hcs := (ContinuousLinearMap.norm_hilbertSchmidtInner_le
    (hA_hs_m _ hsm ω) (hv_hs_m _ hsm ω)).trans
    (mul_le_mul_of_nonneg_left (hv_bd _ (hsm.trans hmT) ω)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
  have hle1 : (A s.toNNReal ω).hilbertSchmidtNorm ≤
      1 + (A s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    nlinarith [sq_nonneg ((A s.toNNReal ω).hilbertSchmidtNorm - 1)]
  exact hcs.trans (by nlinarith)

private lemma girsanov_shift_of_bounded
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T u : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω)
    {A : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {Jβ JW : ℝ≥0 → Ω → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hA_bd : ∀ s ≤ u, ∀ ω, (A s ω).hilbertSchmidtNorm ≤ K)
    (hJβ : IsCylindricalHSWienerIntegral ℱ P β e u A Jβ)
    (hJW : IsCylindricalHSWienerIntegral ℱ
      (P.withDensity (fun ω ↦ ENNReal.ofReal (cylindricalStochasticExp M_v v T T ω)))
      (fun k t ω ↦ β k t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume) e u A JW) :
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (cylindricalStochasticExp M_v v T T ω))
    ∀ᵐ ω ∂Q, JW u ω = Jβ u ω -
      ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro Q
  let W : κ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
    β k t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume
  obtain ⟨hW, hQP, _⟩ := isNormalCylindricalBrownian_girsanovDrift_of_hsNorm_le
    hβ e T hR hv_bd hMv hMv_stop
  let _ : IsProbabilityMeasure Q := hW.isProbabilityMeasure
  obtain ⟨M, F, σ, aΨ, _, hσ_mono, hσ_le, haΨ_m, _, haΨ_2P, _, haΨ_bd, _, hA_lim, _⟩ :=
    exists_clamped_joint_hsStepApprox hβ e u hK hK hA_bd hA_bd hJβ hJβ
  let Am : ℕ → ℝ → Ω → (U →L[ℝ] ℝ) := fun m s ω ↦ hsStepApprox e (F m) (σ m) (aΨ m) (M m) s ω
  let Jβm : ℕ → ℝ≥0 → Ω → ℝ := fun m t ω ↦
    cylindricalElemIntegral e β (fun i ↦ min (σ m i) t) (aΨ m) (F m) (M m) ω
  let JWm : ℕ → ℝ≥0 → Ω → ℝ := fun m t ω ↦
    cylindricalElemIntegral e W (fun i ↦ min (σ m i) t) (aΨ m) (F m) (M m) ω
  have haΨ_2Q (m : ℕ) (j : ℕ) (hj : j < M m) (k : κ) (hk : k ∈ F m) :
      MemLp (fun ω ↦ aΨ m j ω (e k)) 2 Q := by
    refine MemLp.of_bound
      (((haΨ_m m j hj k hk).mono (ℱ.le _)).aestronglyMeasurable) K (Eventually.of_forall fun ω ↦ ?_)
    have hsq : (aΨ m j ω (e k)) ^ 2 ≤ K ^ 2 :=
      (Finset.single_le_sum (fun l _ ↦ sq_nonneg (aΨ m j ω (e l))) hk).trans (haΨ_bd m j hj ω)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (aΨ m j ω (e k)), sq_abs (aΨ m j ω (e k))]
  have hJβm (m : ℕ) : IsCylindricalHSWienerIntegral ℱ P β e u (fun r ↦ Am m r) (Jβm m) :=
    isCylindricalHSWienerIntegral_hsStepApprox hβ e u (hσ_mono m).monotoneOn (haΨ_m m) (haΨ_2P m)
  have hJWm (m : ℕ) : IsCylindricalHSWienerIntegral ℱ Q W e u (fun r ↦ Am m r) (JWm m) :=
    isCylindricalHSWienerIntegral_hsStepApprox hW e u (hσ_mono m).monotoneOn (haΨ_m m) (haΨ_2Q m)
  have hAm_bd (m : ℕ) (s : ℝ) (ω : Ω) : (Am m s ω).hilbertSchmidtNorm ≤ K := by
    have hsq : (Am m s ω).hilbertSchmidtNorm ^ 2 ≤ K ^ 2 := by
      have heq : (Am m s ω).hilbertSchmidtNorm ^ 2 =
          ∑ k ∈ F m, ‖Am m s ω (e k)‖ ^ 2 := by
        rw [← (hsStepApprox_isHilbertSchmidt e (F m) (σ m) (aΨ m) (M m) s ω).tsum_norm_sq_apply e,
          tsum_eq_sum (s := F m) fun j hj ↦ by
            simp [hsStepApprox_apply_of_notMem e (F m) (σ m) (aΨ m) (M m) s ω hj]]
      rw [heq]
      by_cases hmem : ∃ i ∈ Finset.range (M m),
          s ∈ Set.Ioc ((σ m i : ℝ≥0) : ℝ) ((σ m (i + 1) : ℝ≥0) : ℝ)
      · obtain ⟨i, hi, hsi⟩ := hmem
        have hi_lt : i < M m := Finset.mem_range.mp hi
        have hval (k : κ) (hk : k ∈ F m) : Am m s ω (e k) = aΨ m i ω (e k) := by
          dsimp only [Am]
          rw [hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply,
            Finset.sum_eq_single i]
          · rw [Set.indicator_of_mem hsi, finiteRank_apply_of_mem e _ hk]
          · intro j hj hji
            have hj_lt : j < M m := Finset.mem_range.mp hj
            rw [Set.indicator_of_notMem]
            · simp
            · intro hsj
              rcases lt_or_gt_of_ne hji with hlt | hgt
              · have hle : σ m (j + 1) ≤ σ m i :=
                  (hσ_mono m).monotoneOn (by simp; omega) (by simp; omega) hlt
                exact not_lt_of_ge (hsj.2.trans (NNReal.coe_le_coe.mpr hle)) hsi.1
              · have hle : σ m (i + 1) ≤ σ m j :=
                  (hσ_mono m).monotoneOn (by simp; omega) (by simp; omega) hgt
                exact not_lt_of_ge (hsi.2.trans (NNReal.coe_le_coe.mpr hle)) hsj.1
          · intro hi'; exact absurd hi hi'
        have hsum_eq : ∑ k ∈ F m, ‖Am m s ω (e k)‖ ^ 2 = ∑ k ∈ F m, (aΨ m i ω (e k)) ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hval k hk, Real.norm_eq_abs, sq_abs]
        rw [hsum_eq]
        exact haΨ_bd m i hi_lt ω
      · push Not at hmem
        have hzero (k : κ) : Am m s ω (e k) = 0 := by
          dsimp only [Am]
          rw [hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply]
          exact Finset.sum_eq_zero fun i hi ↦ by
            rw [Set.indicator_of_notMem (hmem i hi)]; simp
        simp_rw [hzero, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
        exact sq_nonneg K
    nlinarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Am m s ω)]
  let f : ℕ → Ω → ℝ := fun m ω ↦
    ∫ s in Set.Icc (0 : ℝ) (u : ℝ), (A s.toNNReal ω - Am m s ω).hilbertSchmidtNorm ^ 2
  have hf_nn (m : ℕ) (ω : Ω) : 0 ≤ f m ω :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hdiff_sub_P (m : ℕ) :
      IsCylindricalHSWienerIntegral ℱ P β e u (fun r ω ↦ A r ω - Am m r ω) (Jβ - Jβm m) :=
    hJβ.wSub hβ (hJβm m)
  have hdiff_sub_Q (m : ℕ) :
      IsCylindricalHSWienerIntegral ℱ Q W e u (fun r ω ↦ A r ω - Am m r ω) (JW - JWm m) :=
    hJW.wSub hW (hJWm m)
  have hf_eq (m : ℕ) (ω : Ω) : f m ω =
      ∫ s in Set.Icc (0 : ℝ) (u : ℝ),
        (A s.toNNReal ω - Am m s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    rw [Real.coe_toNNReal s hs.1]
  have hf_int_P (m : ℕ) : Integrable (f m) P :=
    (hdiff_sub_P m).integrable_integral_hilbertSchmidtNorm_sq.congr
      (Eventually.of_forall fun ω ↦ (hf_eq m ω).symm)
  have hf_int_Q (m : ℕ) : Integrable (f m) Q :=
    (hdiff_sub_Q m).integrable_integral_hilbertSchmidtNorm_sq.congr
      (Eventually.of_forall fun ω ↦ (hf_eq m ω).symm)
  have hf_le (m : ℕ) (ω : Ω) : f m ω ≤ (2 * K) ^ 2 * (u : ℝ) := by
    have hsub_prog : IsStronglyProgressiveOn ℱ u (fun r ω' ↦ A r ω' - Am m r ω') :=
      (hdiff_sub_P m).isStronglyProgressiveOn
    have hsq_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hsub_prog
      (fun s hs ↦ (hdiff_sub_P m).isHilbertSchmidt hs)
    have hsm : AEStronglyMeasurable
        (fun s : ℝ ↦ (A s.toNNReal ω - Am m s ω).hilbertSchmidtNorm ^ 2)
        (volume.restrict (Set.Icc (0 : ℝ) (u : ℝ))) :=
      ((hsq_prog.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable
        (μ := volume)).restrict.congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          simp [hs, max_eq_left hs.1])
    have hpt (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (u : ℝ)) :
        (A s.toNNReal ω - Am m s ω).hilbertSchmidtNorm ^ 2 ≤ (2 * K) ^ 2 := by
      have hsu : s.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have htri := hilbertSchmidtNorm_sub_sq_le e
        (hJβ.isHilbertSchmidt hsu ω)
        (hsStepApprox_isHilbertSchmidt e (F m) (σ m) (aΨ m) (M m) s ω)
      have hA_sq : (A s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (hA_bd _ hsu ω) 2
      have hAm_sq : (Am m s ω).hilbertSchmidtNorm ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (hAm_bd m s ω) 2
      nlinarith
    have hint_f : IntegrableOn
        (fun s : ℝ ↦ (A s.toNNReal ω - Am m s ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (u : ℝ)) volume :=
      (integrableOn_const (C := (2 * K) ^ 2) (hs := measure_Icc_lt_top.ne)).mono' hsm
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt s hs)
    have hmono := setIntegral_mono_on hint_f (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal u.coe_nonneg, mul_comm] at hmono
    exact hmono
  -- Step 1: Subsequence ns1 along which f (ns1 k) → 0 P-a.e. (hence Q-a.e.)
  obtain ⟨ns1, hns1_mono, hns1_aeP⟩ :=
    tendsto_ae_of_tendsto_integral_nonneg hf_nn hf_int_P hA_lim
  have hns1_aeQ : ∀ᵐ ω ∂Q, Tendsto (fun k ↦ f (ns1 k) ω) atTop (𝓝 0) := hQP hns1_aeP
  -- By DCT under Q, ∫ f (ns1 k) ∂Q → 0
  have hQ_f_lim : Tendsto (fun k ↦ ∫ ω, f (ns1 k) ω ∂Q) atTop (𝓝 0) := by
    have h0 : ∫ _ : Ω, (0 : ℝ) ∂Q = 0 := by simp
    rw [← h0]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * K) ^ 2 * (u : ℝ))
      (fun k ↦ (hf_int_Q (ns1 k)).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hf_nn (ns1 k) ω)]; exact hf_le (ns1 k) ω) hns1_aeQ
  -- Step 2: Subsequence ns2 of ns1 along which (Jβ u - Jβm (ns1 (ns2 k)) u)^2 → 0 P-a.e.
  have hJβ_L2 : Tendsto (fun k ↦ ∫ ω, (Jβ u ω - Jβm (ns1 k) u ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have heq (k : ℕ) : ∫ ω, (Jβ u ω - Jβm (ns1 k) u ω) ^ 2 ∂P = ∫ ω, f (ns1 k) ω ∂P := by
      have hiso := (hdiff_sub_P (ns1 k)).integral_norm_sq_eq le_rfl
      simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] at hiso
      rw [hiso]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ (hf_eq (ns1 k) ω).symm)
    simp_rw [heq]
    exact hA_lim.comp hns1_mono.tendsto_atTop
  have hJβ_int_sq (k : ℕ) : Integrable (fun ω ↦ (Jβ u ω - Jβm (ns1 k) u ω) ^ 2) P := by
    have hmem : MemLp (fun ω ↦ Jβ u ω - Jβm (ns1 k) u ω) 2 P :=
      (hdiff_sub_P (ns1 k)).hasContinuousSupMoment.memLp_eval le_rfl
    exact hmem.integrable_sq
  obtain ⟨ns2, hns2_mono, hns2_aeP⟩ :=
    tendsto_ae_of_tendsto_integral_nonneg (fun _ _ ↦ sq_nonneg _) hJβ_int_sq hJβ_L2
  -- Step 3: Subsequence ns3 of (ns1 ∘ ns2) along which (JW u - JWm (...) u)^2 → 0 Q-a.e.
  have hJW_L2 : Tendsto (fun k ↦ ∫ ω, (JW u ω - JWm (ns1 (ns2 k)) u ω) ^ 2 ∂Q) atTop (𝓝 0) := by
    have heq (k : ℕ) : ∫ ω, (JW u ω - JWm (ns1 (ns2 k)) u ω) ^ 2 ∂Q =
        ∫ ω, f (ns1 (ns2 k)) ω ∂Q := by
      have hiso := (hdiff_sub_Q (ns1 (ns2 k))).integral_norm_sq_eq le_rfl
      simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] at hiso
      rw [hiso]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ (hf_eq (ns1 (ns2 k)) ω).symm)
    simp_rw [heq]
    exact hQ_f_lim.comp hns2_mono.tendsto_atTop
  have hJW_int_sq (k : ℕ) : Integrable (fun ω ↦ (JW u ω - JWm (ns1 (ns2 k)) u ω) ^ 2) Q := by
    have hmem : MemLp (fun ω ↦ JW u ω - JWm (ns1 (ns2 k)) u ω) 2 Q :=
      (hdiff_sub_Q (ns1 (ns2 k))).hasContinuousSupMoment.memLp_eval le_rfl
    exact hmem.integrable_sq
  obtain ⟨ns3, hns3_mono, hns3_aeQ⟩ :=
    tendsto_ae_of_tendsto_integral_nonneg (fun _ _ ↦ sq_nonneg _) hJW_int_sq hJW_L2
  -- Combine Q-a.e. events
  have hA_ae_intQ : ∀ᵐ ω ∂Q, IntegrableOn (fun s : ℝ ↦ (A s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) (u : ℝ)) volume := hJW.ae_integrableOn_hilbertSchmidtNorm_sq
  have hAm_ae_intQ : ∀ᵐ ω ∂Q, ∀ k : ℕ,
      IntegrableOn (fun s : ℝ ↦ (Am (ns1 (ns2 (ns3 k))) s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (u : ℝ)) volume :=
    ae_all_iff.mpr fun k ↦ (hJWm (ns1 (ns2 (ns3 k)))).ae_integrableOn_hilbertSchmidtNorm_sq
  have hdiff_ae_intQ : ∀ᵐ ω ∂Q, ∀ k : ℕ,
      IntegrableOn (fun s : ℝ ↦ (A s.toNNReal ω -
        Am (ns1 (ns2 (ns3 k))) s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (u : ℝ)) volume :=
    ae_all_iff.mpr fun k ↦ (hdiff_sub_Q (ns1 (ns2 (ns3 k)))).ae_integrableOn_hilbertSchmidtNorm_sq
  filter_upwards [hns1_aeQ, hQP hns2_aeP, hns3_aeQ, hA_ae_intQ, hAm_ae_intQ, hdiff_ae_intQ]
    with ω hf_ω hJβ_ω hJW_ω hA_ω hAm_ω hdiff_ω
  let sub : ℕ → ℕ := fun k ↦ ns1 (ns2 (ns3 k))
  have hsub_Jβ : Tendsto (fun k ↦ Jβm (sub k) u ω) atTop (𝓝 (Jβ u ω)) := by
    have hsq : Tendsto (fun k ↦ (Jβ u ω - Jβm (sub k) u ω) ^ 2) atTop (𝓝 0) :=
      hJβ_ω.comp hns3_mono.tendsto_atTop
    rw [Metric.tendsto_atTop] at hsq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, abs_sub_comm]
    nlinarith [abs_nonneg (Jβ u ω - Jβm (sub k) u ω), sq_abs (Jβ u ω - Jβm (sub k) u ω)]
  have hsub_JW : Tendsto (fun k ↦ JWm (sub k) u ω) atTop (𝓝 (JW u ω)) := by
    rw [Metric.tendsto_atTop] at hJW_ω ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hJW_ω (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, abs_sub_comm]
    nlinarith [abs_nonneg (JW u ω - JWm (sub k) u ω), sq_abs (JW u ω - JWm (sub k) u ω)]
  have hsub_drift : Tendsto (fun k ↦ ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (Am (sub k) s ω).hilbertSchmidtInner (v s.toNNReal ω))
      atTop (𝓝 (∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω))) := by
    refine tendsto_drift_of_tendsto_hsNorm_sq (T := T) (u := u)
      (fun s hs ↦ hJβ.isHilbertSchmidt hs ω)
      (fun k s hs ↦ by
        have hsu : s.toNNReal ≤ u := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans (min_le_left u T)
        have h := (hJβm (sub k)).isHilbertSchmidt hsu ω
        rwa [Real.coe_toNNReal s hs.1] at h)
      (fun s hs ↦ hMv.isHilbertSchmidt hs ω)
      (fun s hs ↦ hv_bd s hs ω)
      (integrableOn_hsInner_of_hsNorm_sq e hR hJβ.isStronglyProgressiveOn
        (fun _ hs ↦ hJβ.isHilbertSchmidt hs) hMv.isStronglyProgressiveOn
        (fun _ hs ↦ hMv.isHilbertSchmidt hs) hv_bd hA_ω)
      (fun k ↦ (integrableOn_hsInner_of_hsNorm_sq e hR (hJβm (sub k)).isStronglyProgressiveOn
        (fun _ hs ↦ (hJβm (sub k)).isHilbertSchmidt hs) hMv.isStronglyProgressiveOn
        (fun _ hs ↦ hMv.isHilbertSchmidt hs) hv_bd (hAm_ω k)).congr_fun
        (fun s hs ↦ by dsimp only; rw [Real.coe_toNNReal s hs.1]) measurableSet_Icc)
      (fun k ↦ (hdiff_ω k).congr_fun
        (fun s hs ↦ by dsimp only; rw [Real.coe_toNNReal s hs.1]) measurableSet_Icc)
      ((hf_ω.comp hns2_mono.tendsto_atTop).comp hns3_mono.tendsto_atTop)
  have halg (k : ℕ) : JWm (sub k) u ω = Jβm (sub k) u ω -
      ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (Am (sub k) s ω).hilbertSchmidtInner (v s.toNNReal ω) :=
    cylindricalElemIntegral_girsanov_shift e T u hMv.isStronglyProgressiveOn
      (fun _ hs ↦ hMv.isHilbertSchmidt hs) hv_bd
      (M (sub k)) (F (sub k)) (σ (sub k)) (aΨ (sub k)) (hσ_mono (sub k)) (hσ_le (sub k)) ω
  have hrhs_lim : Tendsto (fun k ↦ JWm (sub k) u ω) atTop
      (𝓝 (Jβ u ω - ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω))) := by
    simp_rw [halg]
    exact hsub_Jβ.sub hsub_drift
  exact tendsto_nhds_unique hsub_JW hrhs_lim

/-- **Girsanov Drift-Shift Formula for Cylindrical Wiener Integrals**: under the tilted measure
`Q = E_T · P` associated to a uniformly HS-bounded drift `v` on `[0, T]` with Girsanov-shifted
cylindrical Brownian motion `W k t ω = β k t ω - ∫₀^{t ∧ T} v_s(ω)(e_k) ds`, any strongly
progressive Hilbert–Schmidt integrand `A` on `[0, u]` whose `L²([0, u])` HS energy is both
`P`- and `Q`-integrable admits a cylindrical Wiener integral `J_W` under `(ℱ, Q, W, e)` satisfying
`Q`-a.s. `J_W u ω = J_β u ω - ∫ s in Icc 0 (min u T), ⟨A_s(ω), v_s(ω)⟩_HS`. -/
theorem exists_isCylindricalHSWienerIntegral_girsanov_shift
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T u : ℝ≥0)
    {v : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M_v : ℝ≥0 → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hv_bd : ∀ s ≤ T, ∀ ω, (v s ω).hilbertSchmidtNorm ≤ R)
    (hMv : IsCylindricalHSWienerIntegral ℱ P β e T v M_v)
    (hMv_stop : ∀ t ω, M_v t ω = M_v (min t T) ω)
    {A : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {Jβ : ℝ≥0 → Ω → ℝ}
    (hJβ : IsCylindricalHSWienerIntegral ℱ P β e u A Jβ)
    (hA_intQ : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (u : ℝ),
      (A s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (P.withDensity (fun ω ↦ ENNReal.ofReal (cylindricalStochasticExp M_v v T T ω)))) :
    let W : κ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
      β k t ω - ∫ s in Set.Ioc 0 (min t T), v s ω (e k) ∂nnvolume
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (cylindricalStochasticExp M_v v T T ω))
    ∃ JW : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ Q W e u A JW ∧
      (∀ᵐ ω ∂Q, JW u ω = Jβ u ω -
        ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
          (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω)) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro W Q
  obtain ⟨hW, hQP, _⟩ := isNormalCylindricalBrownian_girsanovDrift_of_hsNorm_le
    hβ e T hR hv_bd hMv hMv_stop
  let _ : IsProbabilityMeasure Q := hW.isProbabilityMeasure
  have hA_ae_intQ : ∀ᵐ ω ∂Q, IntegrableOn (fun s : ℝ ↦ (A s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) (u : ℝ)) volume :=
    hQP hJβ.ae_integrableOn_hilbertSchmidtNorm_sq
  obtain ⟨JW, hJW, _, _, _⟩ := hW.exists_isCylindricalHSWienerIntegral e u
    hJβ.isStronglyProgressiveOn (fun _ ht ↦ hJβ.isHilbertSchmidt ht) hA_ae_intQ hA_intQ
  refine ⟨JW, hJW, ?_⟩
  -- Truncate A to A_K with HS norm ≤ K
  let AK : ℕ → ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun K s ω ↦
    if (A s ω).hilbertSchmidtNorm ≤ (K : ℝ) then A s ω else 0
  have hsq_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hJβ.isStronglyProgressiveOn
    (fun _ ht ↦ hJβ.isHilbertSchmidt ht)
  have hAK_prog (K : ℕ) : IsStronglyProgressiveOn ℱ u (AK K) := fun t ht ↦ by
    have hset : MeasurableSet[(inferInstance : MeasurableSpace (Set.Iic t)).prod (ℱ t)]
        {p : Set.Iic t × Ω | (A p.1.1 p.2).hilbertSchmidtNorm ≤ (K : ℝ)} := by
      have heq : {p : Set.Iic t × Ω | (A p.1.1 p.2).hilbertSchmidtNorm ≤ (K : ℝ)} =
          (fun p : Set.Iic t × Ω ↦ (A p.1.1 p.2).hilbertSchmidtNorm ^ 2) ⁻¹'
            Set.Iic ((K : ℝ) ^ 2) := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
        constructor
        · intro h; exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h 2
        · intro h; nlinarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg (A p.1.1 p.2),
            Nat.cast_nonneg (α := ℝ) K]
      rw [heq]
      exact measurableSet_Iic.preimage (hsq_prog t ht).measurable
    exact StronglyMeasurable.ite hset (hJβ.isStronglyProgressiveOn t ht) stronglyMeasurable_const
  have hAK_hs (K : ℕ) : ∀ s ≤ u, ∀ ω, (AK K s ω).IsHilbertSchmidt := fun s hs ω ↦ by
    dsimp only [AK]
    split_ifs
    · exact hJβ.isHilbertSchmidt hs ω
    · simp
  have hAK_bd (K : ℕ) : ∀ s ≤ u, ∀ ω, (AK K s ω).hilbertSchmidtNorm ≤ (K : ℝ) := fun s _ ω ↦ by
    dsimp only [AK]
    split_ifs with h
    · exact h
    · simp [Nat.cast_nonneg]
  have hAK_ae_int (K : ℕ) (ω : Ω) :
      IntegrableOn (fun s : ℝ ↦ (AK K s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (u : ℝ)) volume := by
    have hKsq_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e (hAK_prog K) (hAK_hs K)
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ (AK K s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (volume.restrict (Set.Icc (0 : ℝ) (u : ℝ))) := by
      have hsm0 := (hKsq_prog.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable (μ := volume)
      exact hsm0.restrict.congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by simp [hs])
    exact (integrableOn_const (C := (K : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono' hsm
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
          (hAK_bd K _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω) 2)
  have hAK_int_mu (K : ℕ) {μ : Measure Ω} [IsProbabilityMeasure μ] :
      Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (u : ℝ),
        (AK K s.toNNReal ω).hilbertSchmidtNorm ^ 2) μ := by
    have hsm : StronglyMeasurable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (u : ℝ),
        (AK K s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
      have hqv_eq : (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (u : ℝ),
          (AK K s.toNNReal ω).hilbertSchmidtNorm ^ 2) = cylindricalQuadVar (AK K) u u := by
        ext ω
        rw [cylindricalQuadVar_apply, min_self, Measure.restrict_congr_set Ioo_ae_eq_Icc]
      rw [hqv_eq]
      exact (stronglyAdapted_cylindricalQuadVar e (hAK_prog K) (hAK_hs K) u).mono (ℱ.le u)
    refine Integrable.of_bound hsm.aestronglyMeasurable ((K : ℝ) ^ 2 * (u : ℝ))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    have hmono := setIntegral_mono_on (hAK_ae_int K ω)
      (integrableOn_const (C := (K : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
      fun s hs ↦ pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (hAK_bd K _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω) 2
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal u.coe_nonneg, mul_comm] at hmono
    exact hmono
  choose JβK hJβK _ _ _ using fun K : ℕ ↦ hβ.exists_isCylindricalHSWienerIntegral e u
    (hAK_prog K) (hAK_hs K) (Eventually.of_forall (hAK_ae_int K)) (hAK_int_mu K)
  choose JWK hJWK _ _ _ using fun K : ℕ ↦ hW.exists_isCylindricalHSWienerIntegral e u
    (hAK_prog K) (hAK_hs K) (Eventually.of_forall (hAK_ae_int K)) (hAK_int_mu K)
  have hshift_K (K : ℕ) : ∀ᵐ ω ∂Q, JWK K u ω = JβK K u ω -
      ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (AK K s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω) :=
    girsanov_shift_of_bounded hβ e T u hR hv_bd hMv hMv_stop (Nat.cast_nonneg K)
      (hAK_bd K) (hJβK K) (hJWK K)
  let g : ℕ → Ω → ℝ := fun K ω ↦
    ∫ s in Set.Icc (0 : ℝ) (u : ℝ), (A s.toNNReal ω - AK K s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hg_nn (K : ℕ) (ω : Ω) : 0 ≤ g K ω :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hdiff_P (K : ℕ) := hJβ.wSub hβ (hJβK K)
  have hdiff_Q (K : ℕ) := hJW.wSub hW (hJWK K)
  have hg_pt_le (K : ℕ) (s : ℝ≥0) (ω : Ω) :
      (A s ω - AK K s ω).hilbertSchmidtNorm ^ 2 ≤ (A s ω).hilbertSchmidtNorm ^ 2 := by
    dsimp only [AK]
    split_ifs
    · simp [sq_nonneg]
    · simp
  have hg_le (K : ℕ) {ω : Ω}
      (hω : IntegrableOn (fun s : ℝ ↦ (A s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (u : ℝ)) volume)
      (hdiff_ω : IntegrableOn
        (fun s : ℝ ↦ (A s.toNNReal ω - AK K s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (u : ℝ)) volume) :
      g K ω ≤ ∫ s in Set.Icc (0 : ℝ) (u : ℝ), (A s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
    setIntegral_mono_on hdiff_ω hω measurableSet_Icc fun s _ ↦ hg_pt_le K s.toNNReal ω
  have hg_tendsto_ω {ω : Ω}
      (hω : IntegrableOn (fun s : ℝ ↦ (A s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (u : ℝ)) volume)
      (hdiff_ω : ∀ K, IntegrableOn
        (fun s : ℝ ↦ (A s.toNNReal ω - AK K s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (u : ℝ)) volume) :
      Tendsto (fun K ↦ g K ω) atTop (𝓝 0) := by
    have h0 : ∫ _ in Set.Icc (0 : ℝ) (u : ℝ), (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence
      (fun s : ℝ ↦ (A s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (fun K ↦ (hdiff_ω K).aestronglyMeasurable) hω
      (fun K ↦ Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg_pt_le K s.toNNReal ω)
      (Eventually.of_forall fun s ↦ ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (A s.toNNReal ω).hilbertSchmidtNorm)
      fun K hK ↦ ?_
    have hle : (A s.toNNReal ω).hilbertSchmidtNorm ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hK)
    simp [AK, hle]
  have hP_lim : Tendsto (fun K ↦ ∫ ω, g K ω ∂P) atTop (𝓝 0) := by
    have h0 : ∫ _ : Ω, (0 : ℝ) ∂P = 0 := by simp
    rw [← h0]
    have hall : ∀ᵐ ω ∂P, ∀ K, IntegrableOn
        (fun s : ℝ ↦ (A s.toNNReal ω - AK K s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (u : ℝ)) volume :=
      ae_all_iff.mpr fun K ↦ (hdiff_P K).ae_integrableOn_hilbertSchmidtNorm_sq
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (u : ℝ), (A s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (fun K ↦ (hdiff_P K).integrable_integral_hilbertSchmidtNorm_sq.aestronglyMeasurable)
      hJβ.integrable_integral_hilbertSchmidtNorm_sq
      (fun K ↦ by
        filter_upwards [hJβ.ae_integrableOn_hilbertSchmidtNorm_sq,
          (hdiff_P K).ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω hd
        rw [Real.norm_of_nonneg (hg_nn K ω)]
        exact hg_le K hω hd)
      (by
        filter_upwards [hJβ.ae_integrableOn_hilbertSchmidtNorm_sq, hall] with ω hω hd
        exact hg_tendsto_ω hω hd)
  have hQ_lim : Tendsto (fun K ↦ ∫ ω, g K ω ∂Q) atTop (𝓝 0) := by
    have h0 : ∫ _ : Ω, (0 : ℝ) ∂Q = 0 := by simp
    rw [← h0]
    have hall : ∀ᵐ ω ∂Q, ∀ K, IntegrableOn
        (fun s : ℝ ↦ (A s.toNNReal ω - AK K s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc (0 : ℝ) (u : ℝ)) volume :=
      ae_all_iff.mpr fun K ↦ (hdiff_Q K).ae_integrableOn_hilbertSchmidtNorm_sq
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) (u : ℝ), (A s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (fun K ↦ (hdiff_Q K).integrable_integral_hilbertSchmidtNorm_sq.aestronglyMeasurable)
      hA_intQ
      (fun K ↦ by
        filter_upwards [hA_ae_intQ,
          (hdiff_Q K).ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω hd
        rw [Real.norm_of_nonneg (hg_nn K ω)]
        exact hg_le K hω hd)
      (by
        filter_upwards [hA_ae_intQ, hall] with ω hω hd
        exact hg_tendsto_ω hω hd)
  -- Subsequence along which JβK u → Jβ u P-a.e. (hence Q-a.e.)
  have hJβK_L2 : Tendsto (fun K ↦ ∫ ω, (Jβ u ω - JβK K u ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have heq (K : ℕ) : ∫ ω, (Jβ u ω - JβK K u ω) ^ 2 ∂P = ∫ ω, g K ω ∂P := by
      have hiso := (hdiff_P K).integral_norm_sq_eq le_rfl
      simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hiso
    simp_rw [heq]; exact hP_lim
  obtain ⟨ns1, hns1_mono, hns1_aeP⟩ := tendsto_ae_of_tendsto_integral_nonneg
    (fun _ _ ↦ sq_nonneg _)
    (fun K ↦ ((hdiff_P K).hasContinuousSupMoment.memLp_eval le_rfl).integrable_sq) hJβK_L2
  -- Subsequence of ns1 along which JWK u → JW u Q-a.e.
  have hJWK_L2 : Tendsto (fun k ↦ ∫ ω, (JW u ω - JWK (ns1 k) u ω) ^ 2 ∂Q) atTop (𝓝 0) := by
    have heq (k : ℕ) : ∫ ω, (JW u ω - JWK (ns1 k) u ω) ^ 2 ∂Q = ∫ ω, g (ns1 k) ω ∂Q := by
      have hiso := (hdiff_Q (ns1 k)).integral_norm_sq_eq le_rfl
      simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hiso
    simp_rw [heq]; exact hQ_lim.comp hns1_mono.tendsto_atTop
  obtain ⟨ns2, hns2_mono, hns2_aeQ⟩ := tendsto_ae_of_tendsto_integral_nonneg
    (fun _ _ ↦ sq_nonneg _)
    (fun k ↦ ((hdiff_Q (ns1 k)).hasContinuousSupMoment.memLp_eval le_rfl).integrable_sq) hJWK_L2
  have hshift_all : ∀ᵐ ω ∂Q, ∀ k, JWK (ns1 (ns2 k)) u ω = JβK (ns1 (ns2 k)) u ω -
      ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (AK (ns1 (ns2 k)) s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω) :=
    ae_all_iff.mpr fun k ↦ hshift_K (ns1 (ns2 k))
  have hdiff_allQ : ∀ᵐ ω ∂Q, ∀ K, IntegrableOn
      (fun s : ℝ ↦ (A s.toNNReal ω - AK K s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) (u : ℝ)) volume :=
    ae_all_iff.mpr fun K ↦ (hdiff_Q K).ae_integrableOn_hilbertSchmidtNorm_sq
  filter_upwards [hQP hns1_aeP, hns2_aeQ, hshift_all, hA_ae_intQ, hdiff_allQ]
    with ω hJβ_ω hJW_ω hsh_ω hA_ω hdiff_ω
  let sub : ℕ → ℕ := fun k ↦ ns1 (ns2 k)
  have hsub_Jβ : Tendsto (fun k ↦ JβK (sub k) u ω) atTop (𝓝 (Jβ u ω)) := by
    have hsq : Tendsto (fun k ↦ (Jβ u ω - JβK (sub k) u ω) ^ 2) atTop (𝓝 0) :=
      hJβ_ω.comp hns2_mono.tendsto_atTop
    rw [Metric.tendsto_atTop] at hsq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, abs_sub_comm]
    nlinarith [abs_nonneg (Jβ u ω - JβK (sub k) u ω), sq_abs (Jβ u ω - JβK (sub k) u ω)]
  have hsub_JW : Tendsto (fun k ↦ JWK (sub k) u ω) atTop (𝓝 (JW u ω)) := by
    rw [Metric.tendsto_atTop] at hJW_ω ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hJW_ω (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, abs_sub_comm]
    nlinarith [abs_nonneg (JW u ω - JWK (sub k) u ω), sq_abs (JW u ω - JWK (sub k) u ω)]
  have hsub_drift : Tendsto (fun k ↦ ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (AK (sub k) s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω))
      atTop (𝓝 (∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω))) := by
    refine tendsto_drift_of_tendsto_hsNorm_sq (T := T) (u := u)
      (fun s hs ↦ hJβ.isHilbertSchmidt hs ω)
      (fun k s hs ↦ hAK_hs (sub k) s.toNNReal
        ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans (min_le_left u T)) ω)
      (fun s hs ↦ hMv.isHilbertSchmidt hs ω)
      (fun s hs ↦ hv_bd s hs ω)
      (integrableOn_hsInner_of_hsNorm_sq e hR hJβ.isStronglyProgressiveOn
        (fun _ hs ↦ hJβ.isHilbertSchmidt hs) hMv.isStronglyProgressiveOn
        (fun _ hs ↦ hMv.isHilbertSchmidt hs) hv_bd hA_ω)
      (fun k ↦ integrableOn_hsInner_of_hsNorm_sq e hR (hAK_prog (sub k)) (hAK_hs (sub k))
        hMv.isStronglyProgressiveOn (fun _ hs ↦ hMv.isHilbertSchmidt hs) hv_bd
        (hAK_ae_int (sub k) ω))
      (fun k ↦ hdiff_ω (sub k))
      ((hg_tendsto_ω hA_ω hdiff_ω).comp (hns1_mono.comp hns2_mono).tendsto_atTop)
  have hrhs_eq : (fun k ↦ JWK (sub k) u ω) = fun k ↦ JβK (sub k) u ω -
      ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (AK (sub k) s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω) :=
    funext hsh_ω
  have hrhs_lim : Tendsto (fun k ↦ JWK (sub k) u ω) atTop
      (𝓝 (Jβ u ω - ∫ s in Set.Icc (0 : ℝ) ((min u T : ℝ≥0) : ℝ),
        (A s.toNNReal ω).hilbertSchmidtInner (v s.toNNReal ω))) := by
    rw [hrhs_eq]
    exact hsub_Jβ.sub hsub_drift
  exact tendsto_nhds_unique hsub_JW hrhs_lim

end

end PaperLib.ProbabilityTheory
