module

public import PaperLib.NumberTheory.Discrepancy.WeightedLp

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weighted Lev $L_p$-Shift Identity and Periodic--Extreme Domination

Measurability, integrability, extreme-versus-periodic domination
$L_{p, N}^{\mathrm{ex}}(\mathcal{P}, \mathcal{A}) \le
L_{p, N}^{\mathrm{per}}(\mathcal{P}, \mathcal{A})$, and the weighted $L_p$ version of Lev's
geometric-shift identity for $p \in [1, \infty)$ together with the shift-selection domination
theorem for all $p \in [1, \infty]$.

## Main declarations

* `NumberTheory.Discrepancy.weightedLpExtremeDiscrepancy_le_periodic`:
  $L_{p, N}^{\mathrm{ex}}(\mathcal{P}, \mathcal{A}) \le
  L_{p, N}^{\mathrm{per}}(\mathcal{P}, \mathcal{A})$ for all $p \in [1, \infty]$ (including
  $p = 0, \infty$).
* `NumberTheory.Discrepancy.weightedLpPeriodicDiscrepancy_rpow_eq_integral_geomShift`:
  weighted Lev $L_p$-shift identity $(L_{p, N}^{\mathrm{per}}(\mathcal{P}, \mathcal{A}))^p =
  \int_{[0, 1)^d} (L_{p, N}^*(\mathcal{P} + \boldsymbol{\delta} \bmod 1, \mathcal{A}))^p\,
  d\boldsymbol{\delta}$ for $p \in [1, \infty)$.
* `NumberTheory.Discrepancy.exists_geomShift_weightedLpStarDiscrepancy_le_periodic`:
  existence of a torus shift $\boldsymbol{\delta} \in [0, 1)^d$ satisfying
  $L_{p, N}^*(\mathcal{P} + \boldsymbol{\delta} \bmod 1, \mathcal{A}) \le
  L_{p, N}^{\mathrm{per}}(\mathcal{P}, \mathcal{A})$ for every $p \in [1, \infty]$.
-/

public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Topology

namespace NumberTheory.Discrepancy

/-! ### 1. Measurability and Auxiliary Periodic Box Lemmas -/

private lemma unitCube_subset_closedUnitCube (d : ℕ) :
    unitCube d ⊆ BracketingCover.closedUnitCube d := fun _ hx ↦
  BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
    ⟨(mem_unitCube.mp hx i).1, (mem_unitCube.mp hx i).2.le⟩

private lemma measurable_indicator_axisBox_zero {d : ℕ} (p : Fin d → ℝ) :
    Measurable fun t : Fin d → ℝ ↦ (axisBox 0 t).indicator (1 : (Fin d → ℝ) → ℝ) p := by
  let U : Set (Fin d → ℝ) := {t : Fin d → ℝ | p ∈ axisBox 0 t}
  have hmeas : MeasurableSet U := by
    have hEq : U = ⋂ i : Fin d, {t : Fin d → ℝ | (0 : ℝ) ≤ p i ∧ p i < t i} := by
      ext t; simp [U, mem_axisBox]
    rw [hEq]
    refine MeasurableSet.iInter fun i ↦ ?_
    by_cases h0 : (0 : ℝ) ≤ p i
    · have hs : {t : Fin d → ℝ | (0 : ℝ) ≤ p i ∧ p i < t i} =
          {t : Fin d → ℝ | p i < t i} := by ext t; simp [h0]
      rw [hs]; exact measurableSet_lt measurable_const (measurable_pi_apply i)
    · have hs : {t : Fin d → ℝ | (0 : ℝ) ≤ p i ∧ p i < t i} = ∅ := by ext t; simp [h0]
      rw [hs]; exact MeasurableSet.empty
  have hfun : (fun t : Fin d → ℝ ↦ (axisBox 0 t).indicator (1 : (Fin d → ℝ) → ℝ) p) =
      Set.indicator U (fun _ ↦ (1 : ℝ)) := by
    ext t; by_cases h : p ∈ axisBox 0 t
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (s := U) h]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (s := U) h]
  rw [hfun]; exact measurable_const.indicator hmeas

private lemma measurable_weightedLocalDiscrepancy_star {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    Measurable fun t : Fin d → ℝ ↦ weightedLocalDiscrepancy P A (axisBox 0 t) := by
  have hvol : Measurable fun t : Fin d → ℝ ↦ volume.real (axisBox 0 t) := by
    let S : Set (Fin d → ℝ) := {t | ∀ i, 0 ≤ t i}
    have hS : MeasurableSet S := by
      rw [show S = ⋂ i : Fin d, {t : Fin d → ℝ | 0 ≤ t i} by ext; simp [S]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
    have hEq : (fun t : Fin d → ℝ ↦ volume.real (axisBox 0 t)) =
        fun t ↦ if t ∈ S then ∏ i : Fin d, t i else 0 := by
      ext t; split_ifs with ht
      · exact volume_real_axisBox_zero ht
      · have hnot : ∃ i, t i < 0 := by
          by_contra! hall; exact ht hall
        obtain ⟨i, hi⟩ := hnot
        rw [BracketingCover.axisBox_eq_empty_iff.mpr ⟨i, hi.le⟩, measureReal_empty]
    rw [hEq]
    exact Measurable.ite hS (Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i)
      measurable_const
  simp_rw [weightedLocalDiscrepancy_def]
  exact (Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_indicator_axisBox_zero (P k))).sub hvol

private lemma measurable_weightedPeriodicIco_indicator (p : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ (weightedPeriodicIco q.1 q.2).indicator (1 : ℝ → ℝ) p := by
  have hmeas : MeasurableSet {q : ℝ × ℝ | p ∈ weightedPeriodicIco q.1 q.2} := by
    have hEq : {q : ℝ × ℝ | p ∈ weightedPeriodicIco q.1 q.2} =
        ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ ({q | q.1 ≤ p} ∩ {q | p < q.2})) ∪
        ({q : ℝ × ℝ | q.1 ≤ q.2}ᶜ ∩ (({q | 0 ≤ p} ∩ {q | p < q.2}) ∪
          ({q | q.1 ≤ p} ∩ {q | p < 1}))) := by
      ext ⟨u, v⟩; by_cases huv : u ≤ v <;> simp [huv, Set.mem_Ico]
    rw [hEq]
    have hle : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} :=
      measurableSet_le measurable_fst measurable_snd
    exact (hle.inter ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd))).union
      (hle.compl.inter (((measurableSet_le measurable_const measurable_const).inter
          (measurableSet_lt measurable_const measurable_snd)).union
        ((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const measurable_const))))
  have hfun : (fun q : ℝ × ℝ ↦ (weightedPeriodicIco q.1 q.2).indicator (1 : ℝ → ℝ) p) =
      Set.indicator {q : ℝ × ℝ | p ∈ weightedPeriodicIco q.1 q.2} (fun _ ↦ (1 : ℝ)) := by
    ext q; by_cases h : p ∈ weightedPeriodicIco q.1 q.2
    · rw [Set.indicator_of_mem h,
        Set.indicator_of_mem (s := {q : ℝ × ℝ | p ∈ weightedPeriodicIco q.1 q.2}) h]; rfl
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (s := {q : ℝ × ℝ | p ∈ weightedPeriodicIco q.1 q.2}) h]
  rw [hfun]; exact measurable_const.indicator hmeas

private lemma indicator_pi_eq_prod {d : ℕ} (s : Fin d → Set ℝ) (p : Fin d → ℝ) :
    (Set.pi Set.univ s).indicator (1 : (Fin d → ℝ) → ℝ) p =
      ∏ i : Fin d, (s i).indicator (1 : ℝ → ℝ) (p i) := by
  by_cases h : p ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Set.indicator_of_mem (h i (Set.mem_univ i)), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem h]
    obtain ⟨i, hi⟩ : ∃ i, p i ∉ s i := by simpa [Set.mem_pi] using h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm

private lemma measurable_coord_pair {d : ℕ} (i : Fin d) :
    Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (q.1 i, q.2 i) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_weightedPeriodicBox_indicator {d : ℕ} (p : Fin d → ℝ) :
    Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (weightedPeriodicBox q.1 q.2).indicator (1 : (Fin d → ℝ) → ℝ) p := by
  simp_rw [weightedPeriodicBox_def, indicator_pi_eq_prod]
  exact Finset.measurable_prod _ fun i _ ↦
    (measurable_weightedPeriodicIco_indicator (p i)).comp (measurable_coord_pair i)

private noncomputable def periodicWeightedProxy {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (A : Fin N → ℝ) (q : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (∑ k : Fin N, A k * (weightedPeriodicBox q.1 q.2).indicator (1 : (Fin d → ℝ) → ℝ) (P k)) -
    ∏ i : Fin d, if q.1 i ≤ q.2 i then q.2 i - q.1 i else 1 - (q.1 i - q.2 i)

private lemma measurable_periodicWeightedProxy {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    Measurable (periodicWeightedProxy P A) := by
  have hlen : Measurable fun q : ℝ × ℝ ↦ if q.1 ≤ q.2 then q.2 - q.1 else 1 - (q.1 - q.2) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (measurable_snd.sub measurable_fst) (measurable_const.sub (measurable_fst.sub measurable_snd))
  exact (Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_weightedPeriodicBox_indicator (P k))).sub
    (Finset.measurable_prod _ fun i _ ↦ hlen.comp (measurable_coord_pair i))

private lemma periodicWeightedProxy_eq {d N : ℕ} (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    periodicWeightedProxy P A (x, y) = weightedLocalDiscrepancy P A (weightedPeriodicBox x y) := by
  dsimp only [periodicWeightedProxy]
  rw [weightedLocalDiscrepancy_def, volume_real_weightedPeriodicBox
    (unitCube_subset_closedUnitCube d hx) (unitCube_subset_closedUnitCube d hy)]

private lemma unitCube_eval_singleton_zero (d : ℕ) (i : Fin d) (c : ℝ) :
    (volume.restrict (unitCube d)) {y : Fin d → ℝ | y i = c} = 0 := by
  have hmeas : MeasurableSet {y : Fin d → ℝ | y i = c} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  rw [Measure.restrict_apply hmeas]
  have hinter : {y : Fin d → ℝ | y i = c} ∩ unitCube d =
      Set.pi Set.univ fun j : Fin d ↦ if j = i then {c} ∩ Set.Ico 0 1 else Set.Ico 0 1 := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_unitCube, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · rintro ⟨hyi, hy⟩ j; split_ifs with hj
      · subst hj; exact ⟨hyi, hy j⟩
      · exact hy j
    · intro h; refine ⟨?_, fun j ↦ ?_⟩
      · have hi := h i; simp only [↓reduceIte] at hi; exact hi.1
      · have hj := h j; split_ifs at hj <;> [exact hj.2; exact hj]
  rw [hinter, volume_pi_pi, Finset.prod_eq_zero (Finset.mem_univ i)]
  simp only [↓reduceIte]
  exact le_antisymm ((measure_mono Set.inter_subset_left).trans Real.volume_singleton.le)
    zero_le

private lemma ae_prod_mem_unitCube (d : ℕ) :
    let μ := volume.restrict (unitCube d)
    ∀ᵐ q ∂(μ.prod μ), q.1 ∈ unitCube d ∧ q.2 ∈ unitCube d := by
  intro μ
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  exact (Measure.ae_prod_iff_ae_ae
    (((measurableSet_unitCube d).preimage measurable_fst).inter
      ((measurableSet_unitCube d).preimage measurable_snd))).mpr
    ((ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hx ↦
      (ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hy ↦ ⟨hx, hy⟩)

private lemma volume_real_weightedPeriodicBox_le_one {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    volume.real (weightedPeriodicBox x y) ≤ 1 := by
  rw [volume_real_weightedPeriodicBox (unitCube_subset_closedUnitCube d hx)
    (unitCube_subset_closedUnitCube d hy)]
  refine Finset.prod_le_one₀ ?_ ?_ <;> intro i _ <;>
    [have h1 := mem_unitCube.mp hx i; have h1 := mem_unitCube.mp hx i] <;>
    [have h2 := mem_unitCube.mp hy i; have h2 := mem_unitCube.mp hy i] <;>
    split_ifs <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma volume_real_periodicBox_le_one {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    volume.real (periodicBox x y) ≤ 1 := by
  rw [volume_real_periodicBox hx hy]
  refine Finset.prod_le_one₀ ?_ ?_ <;> intro i _ <;>
    [have h1 := mem_unitCube.mp hx i; have h1 := mem_unitCube.mp hx i] <;>
    [have h2 := mem_unitCube.mp hy i; have h2 := mem_unitCube.mp hy i] <;>
    split_ifs <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma aestronglyMeasurable_weightedLocalDiscrepancy_periodic {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    let μ := volume.restrict (unitCube d)
    AEStronglyMeasurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      weightedLocalDiscrepancy P A (weightedPeriodicBox q.1 q.2)) (μ.prod μ) := by
  intro μ
  exact (measurable_periodicWeightedProxy P A).aestronglyMeasurable.congr
    ((ae_prod_mem_unitCube d).mono fun q ⟨hx, hy⟩ ↦ periodicWeightedProxy_eq P A hx hy)

private lemma aestronglyMeasurable_weightedLocalDiscrepancy_periodic_ae_eq {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    let μ := volume.restrict (unitCube d)
    (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      weightedLocalDiscrepancy P A (weightedPeriodicBox q.1 q.2)) =ᵐ[μ.prod μ]
    fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      weightedLocalDiscrepancy P A (periodicBox q.1 q.2) := by
  intro μ
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  have hdiag (i : Fin d) :
      (μ.prod μ) {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 i = q.2 i} = 0 := by
    have hmeas : MeasurableSet {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 i = q.2 i} :=
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_snd)
    rw [Measure.prod_apply hmeas]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
    have hset : Prod.mk x ⁻¹' {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 i = q.2 i} =
        {y : Fin d → ℝ | y i = x i} := by ext y; simp [eq_comm]
    dsimp only
    rw [hset, unitCube_eval_singleton_zero d i (x i)]
    rfl
  have hne : ∀ᵐ q ∂(μ.prod μ), ∀ i : Fin d, q.1 i ≠ q.2 i := by
    rw [ae_all_iff]
    intro i
    filter_upwards [compl_mem_ae_iff.mpr (hdiag i)] with q hq
    exact hq
  filter_upwards [hne] with q hq
  have hbox : weightedPeriodicBox q.1 q.2 = periodicBox q.1 q.2 := by
    ext z; simp only [mem_weightedPeriodicBox, mem_periodicBox]
    exact forall_congr' fun i ↦ by rw [weightedPeriodicIco_eq_periodicIco_of_ne (hq i)]
  rw [hbox]

private lemma aestronglyMeasurable_periodicBox_left {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (A : Fin N → ℝ) {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    AEStronglyMeasurable (fun y : Fin d → ℝ ↦ weightedLocalDiscrepancy P A (periodicBox x y))
      (volume.restrict (unitCube d)) := by
  let μ := volume.restrict (unitCube d)
  have hne : ∀ᵐ y ∂μ, ∀ i : Fin d, x i ≠ y i := by
    rw [ae_all_iff]; intro i
    have hpi := unitCube_eval_singleton_zero d i (x i)
    filter_upwards [compl_mem_ae_iff.mpr hpi] with y hy heq; exact hy heq.symm
  have hm : AEStronglyMeasurable (fun y : Fin d → ℝ ↦ periodicWeightedProxy P A (x, y)) μ :=
    ((measurable_periodicWeightedProxy P A).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  refine hm.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d), hne] with y hy hyne
  rw [periodicWeightedProxy_eq P A hx hy]
  congr 1; ext z; simp only [mem_weightedPeriodicBox, mem_periodicBox]
  exact forall_congr' fun i ↦ by rw [weightedPeriodicIco_eq_periodicIco_of_ne (hyne i)]

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hf)]

/-! ### 2. Extreme-versus-Periodic Domination -/

/-- For every point configuration $\mathcal{P}$, arbitrary real weights $\mathcal{A}$, and every
$p \in [0, \infty]$, $L_{p, N}^{\mathrm{ex}}(\mathcal{P}, \mathcal{A}) \le
L_{p, N}^{\mathrm{per}}(\mathcal{P}, \mathcal{A})$. -/
theorem weightedLpExtremeDiscrepancy_le_periodic {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) (p : ℝ≥0∞) :
    weightedLpExtremeDiscrepancy p P A ≤ weightedLpPeriodicDiscrepancy p P A := by
  let μ : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := volume.restrict (orderedBoxDomain d)
  let ν : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
    (volume.restrict (unitCube d)).prod (volume.restrict (unitCube d))
  have hcube :
      volume.restrict (unitCube d) = volume.restrict (BracketingCover.closedUnitCube d) := by
    have hclosed : BracketingCover.closedUnitCube d =
        Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
      ext x; simp only [BracketingCover.mem_closedUnitCube_iff, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, forall_true_left]
    rw [unitCube_def, hclosed, volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    congr 1; funext _; exact Measure.restrict_congr_set Ico_ae_eq_Icc
  have hν_eq :
      ν = volume.restrict
        (BracketingCover.closedUnitCube d ×ˢ BracketingCover.closedUnitCube d) := by
    dsimp only [ν]; rw [hcube, Measure.prod_restrict]; rfl
  have hμ_le_ν : μ ≤ ν := by
    rw [hν_eq]
    have hsub : orderedBoxDomain d ⊆
        BracketingCover.closedUnitCube d ×ˢ BracketingCover.closedUnitCube d := fun q hq ↦
      ⟨(mem_orderedBoxDomain_iff.mp hq).1, (mem_orderedBoxDomain_iff.mp hq).2.1⟩
    exact Measure.restrict_mono hsub le_rfl
  have hae : (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      weightedLocalDiscrepancy P A (axisBox q.1 q.2)) =ᵐ[μ]
      fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        weightedLocalDiscrepancy P A (weightedPeriodicBox q.1 q.2) := by
    filter_upwards [ae_restrict_mem (measurableSet_orderedBoxDomain d)] with q hq
    have hle := (mem_orderedBoxDomain_iff.mp hq).2.2
    congr 1; ext z; simp only [mem_axisBox, mem_weightedPeriodicBox, mem_weightedPeriodicIco]
    exact forall_congr' fun i ↦ by simp [hle i]
  have he_le : eLpNorm (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        weightedLocalDiscrepancy P A (axisBox q.1 q.2)) p μ ≤
      eLpNorm (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        weightedLocalDiscrepancy P A (weightedPeriodicBox q.1 q.2)) p ν := by
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ hμ_le_ν
  have hfin_per : eLpNorm (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      weightedLocalDiscrepancy P A (weightedPeriodicBox q.1 q.2)) p ν ≠ ⊤ := by
    let B : ℝ := (∑ k : Fin N, |A k|) + 1
    have hfin1 : IsFiniteMeasure (volume.restrict (unitCube d)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
    have hν_univ : ν Set.univ = 1 := by
      dsimp only [ν]; rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        volume_unitCube, mul_one]
    have hle := eLpNorm_le_of_ae_bound (p := p)
      (aestronglyMeasurable_weightedLocalDiscrepancy_periodic P A) (C := B) <| by
      filter_upwards [ae_prod_mem_unitCube d] with q ⟨hx, hy⟩
      have hvol := volume_real_weightedPeriodicBox_le_one hx hy
      exact (abs_weightedLocalDiscrepancy_le P A _).trans (by linarith)
    exact ne_top_of_le_ne_top (by
      rw [hν_univ, ENNReal.one_rpow, one_mul]; exact ENNReal.ofReal_ne_top) hle
  rw [weightedLpExtremeDiscrepancy_def, weightedLpDiscrepancy_def,
    weightedLpPeriodicDiscrepancy_def, weightedLpDiscrepancy_def]
  exact ENNReal.toReal_mono hfin_per he_le

/-! ### 3. Weighted Lev $L_p$-Shift Identity -/

private lemma fract_sub_one_eq {x : ℝ} (h1 : 1 ≤ x) (h2 : x < 2) : Int.fract x = x - 1 := by
  conv_lhs => rw [show x = (x - 1) + 1 by ring]
  rw [Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

private lemma fract_add_one_eq {x : ℝ} (h1 : -1 ≤ x) (h2 : x < 0) : Int.fract x = x + 1 := by
  rw [← Int.fract_add_one x, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

private lemma measurePreserving_Ico_fract_add {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (t + c))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hf : Measurable (fun t : ℝ ↦ Int.fract (t + c)) :=
    measurable_fract.comp (measurable_id.add measurable_const)
  refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), Measure.restrict_apply hs]
  have hA : ((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (0 : ℝ) (1 - c) =
      (· + c) ⁻¹' (s ∩ Set.Ico c 1) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨hts, h1, h2⟩ ↦
        ⟨by rwa [Int.fract_eq_self.mpr ⟨by linarith [hc.1], by linarith⟩] at hts,
          by linarith, by linarith⟩,
      fun ⟨hts, h1, h2⟩ ↦
        ⟨by rwa [Int.fract_eq_self.mpr ⟨by linarith [hc.1], by linarith⟩],
          by linarith [hc.1], by linarith⟩⟩
  have hB : ((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (1 - c) 1 =
      (· + (c - 1)) ⁻¹' (s ∩ Set.Ico 0 c) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor <;> rintro ⟨hts, h1, h2⟩
    · rw [fract_sub_one_eq (by linarith) (by linarith [hc.2])] at hts
      exact ⟨by convert hts using 1; ring, by linarith, by linarith [hc.2]⟩
    · rw [fract_sub_one_eq (by linarith) (by linarith [hc.2])]
      exact ⟨by convert hts using 1; ring, by linarith, by linarith [hc.2]⟩
  have hdisj1 : Disjoint (((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (0 : ℝ) (1 - c))
      (((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (1 - c) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2.2 h2.2.1
  have hdisj2 : Disjoint (s ∩ Set.Ico 0 c) (s ∩ Set.Ico c 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2.2 h2.2.1
  conv_lhs => rw [← Set.Ico_union_Ico_eq_Ico (sub_nonneg.mpr hc.2.le) (by linarith [hc.1])]
  rw [Set.inter_union_distrib_left, measure_union hdisj1 ((hf hs).inter measurableSet_Ico), hA, hB,
    measure_preimage_add_right, measure_preimage_add_right, add_comm,
    ← measure_union hdisj2 (hs.inter measurableSet_Ico), ← Set.inter_union_distrib_left,
    Set.Ico_union_Ico_eq_Ico hc.1 hc.2.le]

private lemma measurePreserving_Ico_fract_sub {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (t - c))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  rcases eq_or_lt_of_le hc.1 with rfl | hc0
  · simpa using measurePreserving_Ico_fract_add (c := 0) ⟨le_rfl, zero_lt_one⟩
  · have hEq : (fun t : ℝ ↦ Int.fract (t - c)) = fun t ↦ Int.fract (t + (1 - c)) := by
      ext t; rw [show t + (1 - c) = (t - c) + 1 by ring, Int.fract_add_one]
    rw [hEq]; exact measurePreserving_Ico_fract_add ⟨by linarith [hc.2], by linarith⟩

private lemma measurePreserving_Ico_fract_neg :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (-t))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hf : Measurable (fun t : ℝ ↦ Int.fract (-t)) := measurable_fract.comp measurable_neg
  refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm,
    Measure.restrict_apply (hf hs), Measure.restrict_apply hs]
  have hEq : ((fun t : ℝ ↦ Int.fract (-t)) ⁻¹' s) ∩ Set.Ioo (0 : ℝ) 1 =
      ((-1 : ℝ) * ·) ⁻¹' ((· + (1 : ℝ)) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1)) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨hts, h1, h2⟩
    · rw [fract_add_one_eq (by linarith) (by linarith)] at hts
      exact ⟨by convert hts using 1; ring, by linarith, by linarith⟩
    · rw [fract_add_one_eq (by linarith) (by linarith)]
      exact ⟨by convert hts using 1; ring, by linarith, by linarith⟩
  rw [hEq, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0), measure_preimage_add_right]
  norm_num

private lemma mem_Ico_fract_add_iff_periodicIco {p δ t : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Int.fract (p + δ) ∈ Set.Ico 0 t ↔
      p ∈ periodicIco (Int.fract (-δ)) (Int.fract (t - δ)) := by
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
  · simp [periodicIco_def, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩,
      Int.fract_eq_self.mpr hp, ht.1]
  · have hu : Int.fract (-δ) = 1 - δ := by
      rw [fract_add_one_eq (by linarith [hδ.2]) (by linarith)]; ring
    by_cases hδt : δ ≤ t
    · have hv : Int.fract (t - δ) = t - δ :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith [ht.2]⟩
      rw [hu, hv, periodicIco_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [ht.2])]
      by_cases hpδ : p + δ < 1
      · rw [Int.fract_eq_self.mpr ⟨by linarith [hp.1], hpδ⟩]
        simp only [Set.mem_Ico, Set.mem_union]
        exact ⟨fun h ↦ Or.inr ⟨hp.1, by linarith [h.2]⟩, fun h ↦ h.elim (fun h ↦ by linarith [h.1])
          (fun h ↦ ⟨by linarith [hp.1, hδ0], by linarith [h.2]⟩)⟩
      · rw [fract_sub_one_eq (by linarith) (by linarith [hp.2, hδ.2])]
        simp only [Set.mem_Ico, Set.mem_union]
        exact ⟨fun _ ↦ Or.inl ⟨by linarith, hp.2⟩, fun _ ↦ ⟨by linarith, by linarith [hp.2]⟩⟩
    · have hv : Int.fract (t - δ) = 1 + t - δ := by
        rw [fract_add_one_eq (by linarith [ht.1, hδ.2]) (by linarith)]; ring
      rw [hu, hv, periodicIco_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.1]) h)]
      by_cases hpδ : p + δ < 1
      · rw [Int.fract_eq_self.mpr ⟨by linarith [hp.1], hpδ⟩]; simp only [Set.mem_Ico]
        exact ⟨fun h ↦ by linarith [h.2, hp.1], fun h ↦ by linarith [h.1]⟩
      · rw [fract_sub_one_eq (by linarith) (by linarith [hp.2, hδ.2])]; simp only [Set.mem_Ico]
        exact ⟨fun h ↦ ⟨by linarith, by linarith [h.2]⟩, fun h ↦ ⟨by linarith, by linarith [h.2]⟩⟩

private lemma volume_real_periodicIco_fract {δ t : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    volume.real (periodicIco (Int.fract (-δ)) (Int.fract (t - δ))) = t := by
  rw [volume_real_periodicIco ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
  · simp [Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩, ht.1]
  · have hu : Int.fract (-δ) = 1 - δ := by
      rw [fract_add_one_eq (by linarith [hδ.2]) (by linarith)]; ring
    by_cases hδt : δ ≤ t
    · rw [hu, Int.fract_eq_self.mpr ⟨by linarith, by linarith [ht.2]⟩,
        ite_eq_right_iff.mpr (fun h ↦ by linarith [ht.2])]; ring
    · rw [hu, fract_add_one_eq (by linarith [ht.1, hδ.2]) (by linarith),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.1]) h)]; ring

private lemma eLpNorm_weightedStar_geomShift_eq {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) (A : Fin N → ℝ) (p : ℝ≥0∞)
    {δ : Fin d → ℝ} (hδ : δ ∈ unitCube d) :
    eLpNorm (fun t : Fin d → ℝ ↦ weightedLocalDiscrepancy (geomShift P δ) A (axisBox 0 t))
      p (volume.restrict (unitCube d)) =
    eLpNorm (fun y : Fin d → ℝ ↦
      weightedLocalDiscrepancy P A (periodicBox (fun i ↦ Int.fract (-δ i)) y))
      p (volume.restrict (unitCube d)) := by
  let μ := volume.restrict (unitCube d)
  let ψδ : Fin d → ℝ := fun i ↦ Int.fract (-δ i)
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun t i ↦ Int.fract (t i - δ i)
  have hμ_eq : μ = Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [show μ = volume.restrict (unitCube d) from rfl, unitCube_def, volume_pi,
      Measure.restrict_pi_pi]
  have hφ_mp : MeasurePreserving φ μ μ := by
    rw [hμ_eq]
    exact measurePreserving_pi _ _ fun i ↦ measurePreserving_Ico_fract_sub (mem_unitCube.mp hδ i)
  have hcube_Ioo : μ = volume.restrict (Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1)) := by
    rw [hμ_eq, volume_pi, Measure.restrict_pi_pi]
    exact congrArg Measure.pi <| funext fun _ ↦
      Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := (0 : ℝ)) (b := 1)).symm
  have hae : (fun t : Fin d → ℝ ↦ weightedLocalDiscrepancy (geomShift P δ) A (axisBox 0 t)) =ᵐ[μ]
      fun t : Fin d → ℝ ↦ weightedLocalDiscrepancy P A (periodicBox ψδ (φ t)) := by
    rw [hcube_Ioo]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)] with t ht
    rw [weightedLocalDiscrepancy_def, weightedLocalDiscrepancy_def,
      volume_real_axisBox_zero fun i ↦ (ht i (Set.mem_univ i)).1.le]
    have hsum :
        (∑ k : Fin N, A k * (axisBox 0 t).indicator (1 : (Fin d → ℝ) → ℝ) (geomShift P δ k)) =
        ∑ k : Fin N, A k * (periodicBox ψδ (φ t)).indicator (1 : (Fin d → ℝ) → ℝ) (P k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hiff : geomShift P δ k ∈ axisBox 0 t ↔ P k ∈ periodicBox ψδ (φ t) := by
        simp only [mem_axisBox, mem_periodicBox, geomShift_apply, Pi.zero_apply, ψδ, φ]
        exact forall_congr' fun i ↦ mem_Ico_fract_add_iff_periodicIco
          (mem_unitCube.mp (hP k) i) (mem_unitCube.mp hδ i) (ht i (Set.mem_univ i))
      by_cases hk : P k ∈ periodicBox ψδ (φ t) <;>
        [simp [hiff.mpr hk, hk]; simp [hiff.not.mpr hk, hk]]
    have hvol : volume.real (periodicBox ψδ (φ t)) = ∏ i : Fin d, t i := by
      rw [measureReal_def, periodicBox_def, volume_pi_pi, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← measureReal_def]; exact volume_real_periodicIco_fract
          (mem_unitCube.mp hδ i) (ht i (Set.mem_univ i))
    rw [hsum, hvol]
  have hmeas_y := aestronglyMeasurable_periodicBox_left P A (x := ψδ)
    (mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_comp_measurePreserving hmeas_y hφ_mp

private lemma weightedLpPeriodicDiscrepancy_geomShift_helper {d N : ℕ}
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) (A : Fin N → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    let μ := volume.restrict (unitCube d)
    let f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
      fun q ↦ |weightedLocalDiscrepancy P A (periodicBox q.1 q.2)| ^ p
    AEStronglyMeasurable f (μ.prod μ) ∧ Integrable f (μ.prod μ) ∧
      (weightedLpPeriodicDiscrepancy (ENNReal.ofReal p) P A) ^ p = ∫ q, f q ∂(μ.prod μ) ∧
      (∀ δ ∈ unitCube d,
        (weightedLpStarDiscrepancy (ENNReal.ofReal p) (geomShift P δ) A) ^ p =
          ∫ y, f (fun i ↦ Int.fract (-δ i), y) ∂μ) := by
  intro μ f
  have hp_pos : 0 < p := by linarith
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  let M : ℝ := (∑ k : Fin N, |A k|) + 1
  have hf_meas : AEStronglyMeasurable f (μ.prod μ) := by
    have hm0 := (aestronglyMeasurable_weightedLocalDiscrepancy_periodic P A).congr
      (aestronglyMeasurable_weightedLocalDiscrepancy_periodic_ae_eq P A)
    exact (continuous_abs.rpow_const (fun _ ↦ Or.inr hp_pos.le)).comp_aestronglyMeasurable hm0
  have hf_int : Integrable f (μ.prod μ) := by
    refine Integrable.of_bound hf_meas (M ^ p) ?_
    filter_upwards [ae_prod_mem_unitCube d] with q ⟨hx, hy⟩
    have hvol := volume_real_periodicBox_le_one hx hy
    have hbd : |weightedLocalDiscrepancy P A (periodicBox q.1 q.2)| ≤ M :=
      (abs_weightedLocalDiscrepancy_le P A _).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _) hbd hp_pos.le
  refine ⟨hf_meas, hf_int, ?_, ?_⟩
  · have hwp_int : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        |weightedLocalDiscrepancy P A (weightedPeriodicBox q.1 q.2)| ^ p) (μ.prod μ) := by
      refine hf_int.congr ?_
      filter_upwards [(aestronglyMeasurable_weightedLocalDiscrepancy_periodic_ae_eq P A).symm]
        with q hq
      dsimp only [f]; rw [hq]
    rw [weightedLpPeriodicDiscrepancy_def, weightedLpDiscrepancy_rpow_eq_integral hp_pos P A
      (aestronglyMeasurable_weightedLocalDiscrepancy_periodic P A) hwp_int]
    refine integral_congr_ae ?_
    filter_upwards [aestronglyMeasurable_weightedLocalDiscrepancy_periodic_ae_eq P A] with q hq
    dsimp only [f]; rw [hq]
  · intro δ hδ
    have hm_star : AEStronglyMeasurable
        (fun t : Fin d → ℝ ↦ weightedLocalDiscrepancy (geomShift P δ) A (axisBox 0 t)) μ :=
      (measurable_weightedLocalDiscrepancy_star (geomShift P δ) A).aestronglyMeasurable
    have hint_star : Integrable (fun t : Fin d → ℝ ↦
        |weightedLocalDiscrepancy (geomShift P δ) A (axisBox 0 t)| ^ p) μ := by
      refine Integrable.of_bound ((continuous_abs.rpow_const
        (fun _ ↦ Or.inr hp_pos.le)).comp_aestronglyMeasurable hm_star) (M ^ p) ?_
      filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with t ht
      have hvol : volume.real (axisBox 0 t) ≤ 1 := by
        rw [volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp ht i).1]
        exact Finset.prod_le_one₀ (fun i _ ↦ (mem_unitCube.mp ht i).1)
          fun i _ ↦ (mem_unitCube.mp ht i).2.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (abs_nonneg _)
        ((abs_weightedLocalDiscrepancy_le _ _ _).trans (by linarith)) hp_pos.le
    have hm_y := aestronglyMeasurable_periodicBox_left P A (x := fun i ↦ Int.fract (-δ i))
      (mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    have hint_y : Integrable (fun y : Fin d → ℝ ↦ f (fun i ↦ Int.fract (-δ i), y)) μ := by
      refine Integrable.of_bound ((continuous_abs.rpow_const
        (fun _ ↦ Or.inr hp_pos.le)).comp_aestronglyMeasurable hm_y) (M ^ p) ?_
      filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with y hy
      have hψ : (fun i ↦ Int.fract (-δ i)) ∈ unitCube d :=
        mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hvol := volume_real_periodicBox_le_one hψ hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (abs_nonneg _)
        ((abs_weightedLocalDiscrepancy_le _ _ _).trans (by linarith)) hp_pos.le
    have hlhs_eq : (weightedLpStarDiscrepancy (ENNReal.ofReal p) (geomShift P δ) A) ^ p =
        (eLpNorm (fun t : Fin d → ℝ ↦
          weightedLocalDiscrepancy (geomShift P δ) A (axisBox 0 t))
          (ENNReal.ofReal p) μ).toReal ^ p := by
      rw [weightedLpStarDiscrepancy_def, weightedLpDiscrepancy_def]
    have hlhs_int : (eLpNorm (fun t : Fin d → ℝ ↦
        weightedLocalDiscrepancy (geomShift P δ) A (axisBox 0 t)) (ENNReal.ofReal p) μ).toReal ^ p =
        ∫ t : Fin d → ℝ, |weightedLocalDiscrepancy (geomShift P δ) A (axisBox 0 t)| ^ p ∂μ := by
      have := weightedLpDiscrepancy_rpow_eq_integral hp_pos (geomShift P δ) A hm_star hint_star
      simpa [weightedLpDiscrepancy_def] using this
    have hrhs_eq : (eLpNorm (fun y : Fin d → ℝ ↦
        weightedLocalDiscrepancy P A (periodicBox (fun i ↦ Int.fract (-δ i)) y))
        (ENNReal.ofReal p) μ).toReal ^ p =
        ∫ y : Fin d → ℝ, f (fun i ↦ Int.fract (-δ i), y) ∂μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top hm_y]
      simp only [ENNReal.toReal_ofReal hp_pos.le, Real.eNorm_eq_ofReal_abs, one_div]
      have hlint : ∫⁻ y : Fin d → ℝ, ENNReal.ofReal
          (|weightedLocalDiscrepancy P A (periodicBox (fun i ↦ Int.fract (-δ i)) y)|) ^ p ∂μ =
          ENNReal.ofReal (∫ y : Fin d → ℝ, f (fun i ↦ Int.fract (-δ i), y) ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ by positivity)]
        refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only [f]; exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le
      rw [hlint, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    rw [hlhs_eq, eLpNorm_weightedStar_geomShift_eq hP A (ENNReal.ofReal p) hδ, hrhs_eq]

/-- **Weighted Lev $L_p$-shift identity ($p \in [1, \infty)$)**: for every point set
$\mathcal{P}$ in $[0, 1)^d$ and arbitrary real weights $\mathcal{A}$,
$(L_{p, N}^{\mathrm{per}}(\mathcal{P}, \mathcal{A}))^p =
\int_{[0, 1)^d} (L_{p, N}^*(\mathcal{P} + \boldsymbol{\delta} \bmod 1, \mathcal{A}))^p\,
d\boldsymbol{\delta}$. -/
theorem weightedLpPeriodicDiscrepancy_rpow_eq_integral_geomShift {d N : ℕ}
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) (A : Fin N → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    (weightedLpPeriodicDiscrepancy (ENNReal.ofReal p) P A) ^ p =
      ∫ δ in unitCube d,
        (weightedLpStarDiscrepancy (ENNReal.ofReal p) (geomShift P δ) A) ^ p := by
  let μ := volume.restrict (unitCube d)
  let ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun δ i ↦ Int.fract (-δ i)
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  obtain ⟨hf_meas, hf_int, hLHS, hstar⟩ :=
    weightedLpPeriodicDiscrepancy_geomShift_helper hP A hp
  have hμ_eq : μ = Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [show μ = volume.restrict (unitCube d) from rfl, unitCube_def, volume_pi,
      Measure.restrict_pi_pi]
  have hψ_mp : MeasurePreserving ψ μ μ := by
    rw [hμ_eq]; exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_Ico_fract_neg
  have hint_prod : ∫ δ in unitCube d,
      (weightedLpStarDiscrepancy (ENNReal.ofReal p) (geomShift P δ) A) ^ p =
      ∫ δ, (∫ y, |weightedLocalDiscrepancy P A (periodicBox (ψ δ) y)| ^ p ∂μ) ∂μ :=
    setIntegral_congr_fun (measurableSet_unitCube d) hstar
  rw [hLHS, hint_prod, integral_prod _ hf_int]
  exact (integral_comp_measurePreserving hψ_mp hf_meas.integral_prod_right').symm

/-- For every point configuration $\mathcal{P}$ in $[0, 1)^d$, arbitrary real weights
$\mathcal{A}$, and every $p \in [1, \infty]$, there exists a torus shift
$\boldsymbol{\delta} \in [0, 1)^d$ such that
$L_{p, N}^*(\mathcal{P} + \boldsymbol{\delta} \bmod 1, \mathcal{A}) \le
L_{p, N}^{\mathrm{per}}(\mathcal{P}, \mathcal{A})$. -/
theorem exists_geomShift_weightedLpStarDiscrepancy_le_periodic {d N : ℕ}
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) (A : Fin N → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ δ ∈ unitCube d,
      weightedLpStarDiscrepancy p (geomShift P δ) A ≤ weightedLpPeriodicDiscrepancy p P A := by
  let μ := volume.restrict (unitCube d)
  have hvol_pos : μ Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, volume_unitCube]; exact one_ne_zero
  have : (ae μ).NeBot := ae_neBot.mpr fun h ↦ hvol_pos (by simp [h])
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  by_cases hptop : p = ⊤
  · subst hptop
    let M : ℝ := weightedLpPeriodicDiscrepancy ⊤ P A
    let B : ℝ := (∑ k : Fin N, |A k|) + 1
    have hprod_univ : (μ.prod μ) Set.univ = 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, volume_unitCube,
        mul_one]
    have hm_wp := aestronglyMeasurable_weightedLocalDiscrepancy_periodic P A
    have hfin_per : eLpNorm (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        weightedLocalDiscrepancy P A (weightedPeriodicBox q.1 q.2)) ⊤ (μ.prod μ) ≠ ⊤ := by
      have he_le : eLpNorm (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
          weightedLocalDiscrepancy P A (weightedPeriodicBox q.1 q.2)) ⊤ (μ.prod μ) ≤
          (μ.prod μ) Set.univ ^ (⊤ : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal B := by
        refine eLpNorm_le_of_ae_bound hm_wp (C := B) ?_
        filter_upwards [ae_prod_mem_unitCube d] with q ⟨hx, hy⟩
        have hvol := volume_real_weightedPeriodicBox_le_one hx hy
        exact (abs_weightedLocalDiscrepancy_le P A _).trans (by linarith)
      exact ne_top_of_le_ne_top (by simp [hprod_univ]) he_le
    have hbd_per : eLpNorm (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        weightedLocalDiscrepancy P A (periodicBox q.1 q.2)) ⊤ (μ.prod μ) ≤
        ENNReal.ofReal M := by
      have heq_e := eLpNorm_congr_ae (p := ⊤)
        (aestronglyMeasurable_weightedLocalDiscrepancy_periodic_ae_eq P A)
      dsimp only [M]
      rw [← heq_e, weightedLpPeriodicDiscrepancy_def, weightedLpDiscrepancy_def,
        ENNReal.ofReal_toReal hfin_per]
    have hm_per : AEStronglyMeasurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        weightedLocalDiscrepancy P A (periodicBox q.1 q.2)) (μ.prod μ) :=
      hm_wp.congr (aestronglyMeasurable_weightedLocalDiscrepancy_periodic_ae_eq P A)
    have hae_per : ∀ᵐ q ∂(μ.prod μ),
        ‖weightedLocalDiscrepancy P A (periodicBox q.1 q.2)‖ₑ ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top hm_per] at hbd_per
      exact ae_le_eLpNormEssSup.mono fun q hq ↦ hq.trans hbd_per
    have hprod : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
        ‖weightedLocalDiscrepancy P A (periodicBox x y)‖ₑ ≤ ENNReal.ofReal M :=
      Measure.ae_ae_of_ae_prod hae_per
    have hμ_eq : μ = Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      rw [show μ = volume.restrict (unitCube d) from rfl, unitCube_def, volume_pi,
        Measure.restrict_pi_pi]
    have hψ_mp : MeasurePreserving (fun δ i ↦ Int.fract (-δ i)) μ μ := by
      rw [hμ_eq]; exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_Ico_fract_neg
    have hδ_ae : ∀ᵐ δ ∂μ, ∀ᵐ y ∂μ,
        ‖weightedLocalDiscrepancy P A (periodicBox (fun i ↦ Int.fract (-δ i)) y)‖ₑ ≤
          ENNReal.ofReal M :=
      hψ_mp.quasiMeasurePreserving.tendsto_ae.eventually hprod
    have hboth : ∀ᵐ δ ∂μ, δ ∈ unitCube d ∧ ∀ᵐ y ∂μ,
        ‖weightedLocalDiscrepancy P A (periodicBox (fun i ↦ Int.fract (-δ i)) y)‖ₑ ≤
          ENNReal.ofReal M :=
      (ae_restrict_mem (measurableSet_unitCube d)).and hδ_ae
    obtain ⟨δ, hδ, hδ_bd⟩ := hboth.exists
    refine ⟨δ, hδ, ?_⟩
    rw [weightedLpStarDiscrepancy_def, weightedLpDiscrepancy_def,
      eLpNorm_weightedStar_geomShift_eq hP A ⊤ hδ]
    have hμ1 : μ Set.univ = 1 := by rw [Measure.restrict_apply_univ, volume_unitCube]
    have hm_y := aestronglyMeasurable_periodicBox_left P A (x := fun i ↦ Int.fract (-δ i))
      (mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    have he_le : eLpNorm (fun y : Fin d → ℝ ↦
        weightedLocalDiscrepancy P A (periodicBox (fun i ↦ Int.fract (-δ i)) y)) ⊤ μ ≤
        ENNReal.ofReal M := by
      have hb := eLpNorm_le_of_ae_bound (μ := μ) (p := ⊤) (C := M) hm_y
        (hδ_bd.mono fun y hy ↦ by
          rw [Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff
            (weightedLpPeriodicDiscrepancy_nonneg ⊤ P A)]
          simpa [Real.eNorm_eq_ofReal_abs] using hy)
      simpa [hμ1] using hb
    exact ENNReal.toReal_le_of_le_ofReal (weightedLpPeriodicDiscrepancy_nonneg ⊤ P A) he_le
  · let r : ℝ := p.toReal
    have hr1 : 1 ≤ r := by
      rw [show (1 : ℝ) = (1 : ℝ≥0∞).toReal by simp]
      exact ENNReal.toReal_mono hptop hp
    have hr0 : 0 < r := by linarith
    have hp_eq : ENNReal.ofReal r = p := ENNReal.ofReal_toReal hptop
    rw [← hp_eq]
    by_contra! hgt
    obtain ⟨hf_meas, hf_int, hLHS, hstar⟩ :=
      weightedLpPeriodicDiscrepancy_geomShift_helper hP A hr1
    let ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun δ i ↦ Int.fract (-δ i)
    have hμ_eq : μ = Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      rw [show μ = volume.restrict (unitCube d) from rfl, unitCube_def, volume_pi,
        Measure.restrict_pi_pi]
    have hψ_mp : MeasurePreserving ψ μ μ := by
      rw [hμ_eq]; exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_Ico_fract_neg
    let F : (Fin d → ℝ) → ℝ :=
      fun δ ↦ ∫ y, |weightedLocalDiscrepancy P A (periodicBox (ψ δ) y)| ^ r ∂μ
    have hF_int : Integrable F μ := by
      have h1 : Integrable (fun x : Fin d → ℝ ↦
          ∫ y, |weightedLocalDiscrepancy P A (periodicBox x y)| ^ r ∂μ)
          (Measure.map ψ μ) := by
        rw [hψ_mp.map_eq]
        exact hf_int.integral_prod_left
      exact h1.comp_measurable hψ_mp.measurable
    have hF_eq : ∫ δ, F δ ∂μ =
        (weightedLpPeriodicDiscrepancy (ENNReal.ofReal r) P A) ^ r := by
      rw [hLHS, integral_prod _ hf_int]
      exact integral_comp_measurePreserving hψ_mp hf_meas.integral_prod_right'
    let g : (Fin d → ℝ) → ℝ :=
      fun δ ↦ F δ - (weightedLpPeriodicDiscrepancy (ENNReal.ofReal r) P A) ^ r
    have hg_pos : ∀ δ ∈ unitCube d, 0 < g δ := fun δ hδ ↦ by
      dsimp only [g, F]
      rw [← hstar δ hδ]
      exact sub_pos.mpr
        (Real.rpow_lt_rpow (weightedLpPeriodicDiscrepancy_nonneg _ _ _) (hgt δ hδ) hr0)
    have hc_int : Integrable (fun _ : Fin d → ℝ ↦
        (weightedLpPeriodicDiscrepancy (ENNReal.ofReal r) P A) ^ r) μ := integrable_const _
    have hg_int_zero : ∫ δ, g δ ∂μ = 0 := by
      rw [integral_sub hF_int hc_int, hF_eq, integral_const, measureReal_def,
        Measure.restrict_apply_univ, volume_unitCube]
      simp [smul_eq_mul]
    have hg_ae_zero : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun δ hδ ↦ (hg_pos δ hδ).le)
      (hF_int.sub hc_int)).mp hg_int_zero
    have hfalse : ∀ᵐ δ ∂μ, False := by
      filter_upwards [ae_restrict_mem (measurableSet_unitCube d), hg_ae_zero] with δ hδ h0
      exact (hg_pos δ hδ).ne' h0
    rw [ae_iff] at hfalse
    exact hvol_pos (by simpa using hfalse)

end NumberTheory.Discrepancy
