module

public import PaperLib.Geometry.Euclidean.PeriodicTorus
public import PaperLib.Probability.RandomWalk.IntermittentSearch

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi

/-!
# Hitting-Step Upper Bounds for Additive Random Walks and Torus Projections

This module establishes the general first-visit hitting-step upper bound for additive random walks
on a measurable commutative additive group `G`, together with its specialization to projections
onto the periodic torus `PeriodicTorus ι L`.

## Main declarations

* `ProbabilityTheory.sum_prob_le_hit_mul_sup_return`: first-visit decomposition bounding the
  expected number of visits to a measurable target `A` during steps `[m₀, 2 * m₀]` by the
  epoch hitting probability times the supremum expected return count over `[0, m₀]` starting from
  points in `A`.
* `ProbabilityTheory.prob_detectionStep_gt_mul_le`: geometric epoch decay
  `P {ω | ((2 * k * m₀ : ℕ) : WithTop ℕ) < detectionStep X A ω} ≤ (1 - p) ^ k` when every
  starting point hits `A` within `[m₀, 2 * m₀]` with probability at least `p`.
* `ProbabilityTheory.meanDetectionStep_additivePath_le_mul_div`: sharp upper bound
  `meanDetectionStep P X A ≤ (2 * m₀ : ℝ≥0∞) * (R / q)` in terms of the infimal visit sum `q > 0`
  over `[m₀, 2 * m₀]` and the supremal return sum `R` over `[0, m₀]` from `A`, plus the
  periodic-torus specialization `ProbabilityTheory.meanDetectionStep_periodicTorus_le_mul_div`.
* `ProbabilityTheory.exists_torusHittingBound_witness`: concrete non-vacuity witness under standard
  Lean axioms on `PeriodicTorus (Fin 3) 2`.
-/

public section

noncomputable section

open EuclideanGeometry Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace ProbabilityTheory

section Helpers

private lemma indepFun_prefix_suffix_of_x0_indep
    {Ω : Type*} {α G : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → G} (hx₀ : Measurable x₀)
    {W : ℕ → Ω → α} (hW_meas : ∀ s, Measurable (W s)) (hW_ind : iIndepFun W P)
    (hx₀W : IndepFun x₀ (fun ω s ↦ W s ω) P) (k : ℕ) :
    IndepFun (fun ω ↦ (x₀ ω, fun i : Fin k ↦ W i ω)) (fun ω s ↦ W (k + s) ω) P := by
  let W_all : Ω → (ℕ → α) := fun ω s ↦ W s ω
  let pref : Ω → (Fin k → α) := fun ω i ↦ W i.1 ω
  let suff : Ω → (ℕ → α) := fun ω s ↦ W (k + s) ω
  have hW_all : Measurable W_all := Measurable.of_eval hW_meas
  have hpref : Measurable pref := Measurable.of_eval fun i ↦ hW_meas i.1
  have hsuff : Measurable suff := Measurable.of_eval fun s ↦ hW_meas (k + s)
  have hdisjST : Disjoint (Set.Iio k) (Set.Ici k) := Set.disjoint_left.mpr fun n h1 h2 ↦ by
    simp only [Set.mem_Iio, Set.mem_Ici] at h1 h2; omega
  have hps_ind : IndepFun pref suff P :=
    (hW_ind.indepFun_set (Set.Iio k) (Set.Ici k) hdisjST hW_meas).comp
      (Measurable.of_eval fun (i : Fin k) ↦ measurable_pi_apply (⟨i.1, i.2⟩ : Set.Iio k))
      (Measurable.of_eval fun (s : ℕ) ↦
        measurable_pi_apply (⟨k + s, Nat.le_add_right k s⟩ : Set.Ici k))
  let split : (ℕ → α) → (Fin k → α) × (ℕ → α) := fun w ↦ (fun i : Fin k ↦ w i.1, fun s ↦ w (k + s))
  have hsplit : Measurable split :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.1).prodMk
      (Measurable.of_eval fun s ↦ measurable_pi_apply (k + s))
  let proj : (ℕ → α) → (Fin k → α) := fun w i ↦ w i.1
  have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have : IsProbabilityMeasure (P.map W_all) :=
    (Measure.isProbabilityMeasure_map_iff hW_all.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map pref) :=
    (Measure.isProbabilityMeasure_map_iff hpref.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map suff) :=
    (Measure.isProbabilityMeasure_map_iff hsuff.aemeasurable).mpr inferInstance
  have hmap_W_split : (P.map W_all).map split = (P.map pref).prod (P.map suff) := by
    rw [Measure.map_map hsplit hW_all]
    exact (indepFun_iff_map_prod_eq_prod_map_map hpref.aemeasurable hsuff.aemeasurable).mp
      hps_ind
  have hmap_W_proj : (P.map W_all).map proj = P.map pref := by
    rw [Measure.map_map hproj hW_all]; rfl
  have hmap_x0_W : P.map (fun ω ↦ (x₀ ω, W_all ω)) = (P.map x₀).prod (P.map W_all) :=
    (indepFun_iff_map_prod_eq_prod_map_map hx₀.aemeasurable hW_all.aemeasurable).mp hx₀W
  have hmap_triple :
      P.map (fun ω ↦ (x₀ ω, (pref ω, suff ω))) =
        (P.map x₀).prod ((P.map pref).prod (P.map suff)) := by
    have hcomp : (fun ω ↦ (x₀ ω, (pref ω, suff ω))) =
        Prod.map id split ∘ fun ω ↦ (x₀ ω, W_all ω) := rfl
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap hsplit) (hx₀.prodMk hW_all),
      hmap_x0_W, ← Measure.map_prod_map (P.map x₀) (P.map W_all) measurable_id hsplit,
      Measure.map_id, hmap_W_split]
  have hmap_pair : P.map (fun ω ↦ (x₀ ω, pref ω)) = (P.map x₀).prod (P.map pref) := by
    have hcomp : (fun ω ↦ (x₀ ω, pref ω)) =
        Prod.map id proj ∘ fun ω ↦ (x₀ ω, W_all ω) := rfl
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap hproj) (hx₀.prodMk hW_all),
      hmap_x0_W, ← Measure.map_prod_map (P.map x₀) (P.map W_all) measurable_id hproj,
      Measure.map_id, hmap_W_proj]
  have hmap_all :
      P.map (fun ω ↦ ((x₀ ω, pref ω), suff ω)) =
        (P.map (fun ω ↦ (x₀ ω, pref ω))).prod (P.map suff) := by
    have hcomp : (fun ω ↦ ((x₀ ω, pref ω), suff ω)) =
        (MeasurableEquiv.prodAssoc :
          (G × (Fin k → α)) × (ℕ → α) ≃ᵐ G × (Fin k → α) × (ℕ → α)).symm ∘
          fun ω ↦ (x₀ ω, (pref ω, suff ω)) := rfl
    rw [hcomp,
      ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        (hx₀.prodMk (hpref.prodMk hsuff)),
      hmap_triple, ← Measure.prodAssoc_prod,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id, hmap_pair]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hx₀.prodMk hpref).aemeasurable
    hsuff.aemeasurable).mpr hmap_all

private lemma lintegral_finset_sum_aemeas {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_fin_filter_range {G : Type*} [AddCommMonoid G] {k j : ℕ} (w : ℕ → G)
    (hjk : j ≤ k) :
    (∑ i : Fin k, if i.1 < j then w i.1 else 0) = ∑ i ∈ Finset.range j, w i := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    simp
  · rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun i ↦ i.1)
      (fun i ↦ if hi : i < k then ⟨i, hi⟩ else ⟨0, Nat.pos_of_ne_zero hk0⟩)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hij : i < j := Finset.mem_range.mp hi
        have hik : i < k := lt_of_lt_of_le hij hjk
        simp [hik, hij]⟩)
      (fun i _ ↦ by ext; simp)
      (fun i hi ↦ by
        have hij : i < j := Finset.mem_range.mp hi
        have hik : i < k := lt_of_lt_of_le hij hjk
        simp [hik])
      (fun _ _ ↦ rfl)

private lemma map_shift_eq_map_W {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → α} (hW_meas : ∀ s, Measurable (W s))
    {ν : Measure α} (hW_law : ∀ s, HasLaw (W s) ν P) (hW_ind : iIndepFun W P) (N : ℕ) :
    P.map (fun ω s ↦ W (N + s) ω) = P.map (fun ω s ↦ W s ω) := by
  have hmap0 : P.map (fun ω s ↦ W s ω) = Measure.infinitePi (fun _ : ℕ ↦ ν) := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hW_meas).mp hW_ind]
    congr 1; funext s; exact (hW_law s).map_eq
  have hmapN : P.map (fun ω s ↦ W (N + s) ω) = Measure.infinitePi (fun _ : ℕ ↦ ν) := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun s ↦ hW_meas (N + s))).mp
      (hW_ind.precomp (add_right_injective N))]
    congr 1; funext s; exact (hW_law (N + s)).map_eq
  rw [hmapN, hmap0]

private lemma measurable_prob_additivePath
    {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → G} (hW_meas : ∀ s, Measurable (W s))
    {A : Set G} (hA : MeasurableSet A) (r : ℕ) {Y : Ω → G} (hY : Measurable Y) :
    Measurable (fun ω ↦ P {ω' | additivePath (Y ω) (fun s ↦ W s ω') r ∈ A}) := by
  let W_all : Ω → (ℕ → G) := fun ω s ↦ W s ω
  have hW_all : Measurable W_all := Measurable.of_eval hW_meas
  have : IsProbabilityMeasure (P.map W_all) :=
    (Measure.isProbabilityMeasure_map_iff hW_all.aemeasurable).mpr inferInstance
  let E : Set (G × (ℕ → G)) := {p | p.1 + ∑ s ∈ Finset.range r, p.2 s ∈ A}
  have hE : MeasurableSet E := hA.preimage <|
    measurable_fst.add
      (Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply s).comp measurable_snd)
  have hmeas_fn : Measurable (fun z : G ↦ (P.map W_all) (Prod.mk z ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  have heq : (fun ω ↦ P {ω' | additivePath (Y ω) (fun s ↦ W s ω') r ∈ A}) =
      (fun z ↦ (P.map W_all) (Prod.mk z ⁻¹' E)) ∘ Y := by
    funext ω
    have hpre : W_all ⁻¹' (Prod.mk (Y ω) ⁻¹' E) =
        {ω' | additivePath (Y ω) (fun s ↦ W s ω') r ∈ A} := by
      ext ω'; simp [E, W_all, additivePath_def]
    rw [Function.comp_apply, Measure.map_apply hW_all (hE.preimage measurable_prodMk_left), hpre]
  rw [heq]
  exact hmeas_fn.comp hY

private lemma tsum_le_mul_tsum_block {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ≥0∞) (hf : Antitone f) :
    ∑' n : ℕ, f n ≤ (M : ℝ≥0∞) * ∑' k : ℕ, f (k * M) := by
  let e : ℕ × Fin M ≃ ℕ :=
    { toFun := fun p ↦ p.1 * M + p.2.1
      invFun := fun n ↦ (n / M, ⟨n % M, Nat.mod_lt n hM⟩)
      left_inv := fun p ↦ Prod.ext
        (by
          dsimp
          rw [add_comm (p.1 * M) _, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt p.2.2,
            zero_add])
        (Fin.ext (by
          dsimp
          rw [add_comm (p.1 * M) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]))
      right_inv := fun n ↦ by simpa [mul_comm] using Nat.div_add_mod' n M }
  calc ∑' n : ℕ, f n
      = ∑' p : ℕ × Fin M, f (e p) := (e.tsum_eq f).symm
    _ = ∑' k : ℕ, ∑ r : Fin M, f (k * M + r.1) := by
        rw [tsum_prod']
        exact tsum_congr fun k ↦ tsum_fintype _
    _ ≤ ∑' k : ℕ, ∑ _r : Fin M, f (k * M) :=
        tsum_le_tsum fun k ↦ Finset.sum_le_sum fun r _ ↦ hf (Nat.le_add_right _ _)
    _ = (M : ℝ≥0∞) * ∑' k : ℕ, f (k * M) := by
        simp [Finset.sum_const, nsmul_eq_mul, ENNReal.tsum_mul_left]

end Helpers

section HittingUpperBound

/-- **First-visit upper bound on expected visits.** For an additive random walk with i.i.d.
increments `W : ℕ → Ω → G` (with common law `ν` on a measurable commutative additive group `G`)
started at `z₀ : G`, the expected number of visits to a measurable set `A` during steps
`m ∈ [m₀, 2 * m₀]` is at most the probability of hitting `A` during `[m₀, 2 * m₀]` multiplied by
the supremum over `z ∈ A` of the expected number of visits to `A` during `[0, m₀]` starting from
`z`. -/
theorem sum_prob_le_hit_mul_sup_return
    {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → G} (hW_meas : ∀ s, Measurable (W s))
    {ν : Measure G} (hW_law : ∀ s, HasLaw (W s) ν P) (hW_ind : iIndepFun W P)
    {A : Set G} (hA : MeasurableSet A) (m₀ : ℕ) (z₀ : G) :
    ∑ m ∈ Finset.Icc m₀ (2 * m₀),
        P {ω | additivePath z₀ (fun s ↦ W s ω) m ∈ A} ≤
      P {ω | ∃ m ∈ Finset.Icc m₀ (2 * m₀),
          additivePath z₀ (fun s ↦ W s ω) m ∈ A} *
        (⨆ z ∈ A, ∑ r ∈ Finset.range (m₀ + 1),
          P {ω | additivePath z (fun s ↦ W s ω) r ∈ A}) := by
  classical
  let X : ℕ → Ω → G := fun m ω ↦ additivePath z₀ (fun s ↦ W s ω) m
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ by
    simp only [X, additivePath_def]
    exact measurable_const.add (Finset.measurable_sum _ fun s _ ↦ hW_meas s)
  let R : ℝ≥0∞ := ⨆ z ∈ A, ∑ r ∈ Finset.range (m₀ + 1),
    P {ω | additivePath z (fun s ↦ W s ω) r ∈ A}
  let F : ℕ → Set Ω := fun k ↦
    {ω | (∀ j ∈ Finset.Ico m₀ k, X j ω ∉ A) ∧ X k ω ∈ A}
  have hF_meas : ∀ k, MeasurableSet (F k) := fun k ↦ by
    have hF_eq : F k =
        (⋂ j ∈ Finset.Ico m₀ k, X j ⁻¹' Aᶜ) ∩ (X k ⁻¹' A) := by
      ext ω
      simp [F]
    rw [hF_eq]
    exact (Finset.measurableSet_biInter _ fun j _ ↦ hA.compl.preimage (hX_meas j)).inter
      (hA.preimage (hX_meas k))
  have hF_disj : (Finset.Icc m₀ (2 * m₀) : Set ℕ).PairwiseDisjoint F := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h₂.1 k₁ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hk₁).1, hlt⟩) h₁.2
    · exact h₁.1 k₂ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hk₂).1, hgt⟩) h₂.2
  have hF_union : (⋃ k ∈ Finset.Icc m₀ (2 * m₀), F k) =
      {ω | ∃ m ∈ Finset.Icc m₀ (2 * m₀), X m ω ∈ A} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, F, exists_prop]
    constructor
    · rintro ⟨k, hk, _, hkA⟩
      exact ⟨k, hk, hkA⟩
    · rintro ⟨m, hm, hmA⟩
      let S : Finset ℕ := (Finset.Icc m₀ (2 * m₀)).filter (fun k ↦ X k ω ∈ A)
      have hS_ne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hmA⟩⟩
      let k₀ : ℕ := S.min' hS_ne
      have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_ne
      have hk₀_Icc : k₀ ∈ Finset.Icc m₀ (2 * m₀) := (Finset.mem_filter.mp hk₀_mem).1
      refine ⟨k₀, hk₀_Icc, ⟨fun j hj hjA ↦ ?_, (Finset.mem_filter.mp hk₀_mem).2⟩⟩
      have hj_Icc : j ∈ Finset.Icc m₀ (2 * m₀) := by
        rw [Finset.mem_Icc] at hk₀_Icc ⊢
        rw [Finset.mem_Ico] at hj
        exact ⟨hj.1, hj.2.le.trans hk₀_Icc.2⟩
      exact not_lt.mpr (Finset.min'_le S j (Finset.mem_filter.mpr ⟨hj_Icc, hjA⟩))
        (Finset.mem_Ico.mp hj).2
  have hhit_eq : P {ω | ∃ m ∈ Finset.Icc m₀ (2 * m₀), X m ω ∈ A} =
      ∑ k ∈ Finset.Icc m₀ (2 * m₀), P (F k) := by
    rw [← hF_union]
    exact measure_biUnion_finset hF_disj fun k _ ↦ hF_meas k
  have hdecomp : ∀ m ∈ Finset.Icc m₀ (2 * m₀),
      P {ω | X m ω ∈ A} =
        ∑ k ∈ Finset.Icc m₀ m, P (F k ∩ {ω | X m ω ∈ A}) := by
    intro m hm
    have hm₀ : m₀ ≤ m := (Finset.mem_Icc.mp hm).1
    have hdisj_m : (Finset.Icc m₀ m : Set ℕ).PairwiseDisjoint
        (fun k ↦ F k ∩ {ω | X m ω ∈ A}) := by
      intro k₁ hk₁ k₂ hk₂ hne
      have h12 := hF_disj
        (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hm).2 hk₁)
        (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hm).2 hk₂) hne
      exact (h12 : Disjoint (F k₁) (F k₂)).mono inf_le_left inf_le_left
    have hunion_m : (⋃ k ∈ Finset.Icc m₀ m, F k ∩ {ω | X m ω ∈ A}) = {ω | X m ω ∈ A} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, F, exists_prop]
      constructor
      · rintro ⟨_, _, _, hmA⟩
        exact hmA
      · intro hmA
        let S : Finset ℕ := (Finset.Icc m₀ m).filter (fun k ↦ X k ω ∈ A)
        have hS_ne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.right_mem_Icc.mpr hm₀, hmA⟩⟩
        let k₀ : ℕ := S.min' hS_ne
        have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_ne
        have hk₀_Icc : k₀ ∈ Finset.Icc m₀ m := (Finset.mem_filter.mp hk₀_mem).1
        refine ⟨k₀, hk₀_Icc, ⟨fun j hj hjA ↦ ?_, (Finset.mem_filter.mp hk₀_mem).2⟩, hmA⟩
        have hj_Icc : j ∈ Finset.Icc m₀ m := by
          rw [Finset.mem_Icc] at hk₀_Icc ⊢
          rw [Finset.mem_Ico] at hj
          exact ⟨hj.1, hj.2.le.trans hk₀_Icc.2⟩
        exact not_lt.mpr (Finset.min'_le S j (Finset.mem_filter.mpr ⟨hj_Icc, hjA⟩))
          (Finset.mem_Ico.mp hj).2
    conv_lhs => rw [← hunion_m]
    exact measure_biUnion_finset hdisj_m fun k _ ↦ (hF_meas k).inter (hA.preimage (hX_meas m))
  have hshift_prob : ∀ k m : ℕ, k ≤ m →
      P (F k ∩ {ω | X m ω ∈ A}) =
        ∫⁻ ω in F k, P {ω' | additivePath (X k ω) (fun s ↦ W s ω') (m - k) ∈ A} ∂P := by
    intro k m hkm
    let r : ℕ := m - k
    let pref : Ω → (Fin k → G) := fun ω i ↦ W i ω
    let suff : Ω → (ℕ → G) := fun ω s ↦ W (k + s) ω
    have hpref_meas : Measurable pref := Measurable.of_eval fun i ↦ hW_meas i.1
    have hsuff_meas : Measurable suff := Measurable.of_eval fun s ↦ hW_meas (k + s)
    have hdisjST : Disjoint (Set.Iio k) (Set.Ici k) :=
      Set.disjoint_left.mpr fun n h1 h2 ↦ by
        simp only [Set.mem_Iio, Set.mem_Ici] at h1 h2
        omega
    have hps_ind : IndepFun pref suff P :=
      (hW_ind.indepFun_set (Set.Iio k) (Set.Ici k) hdisjST hW_meas).comp
        (Measurable.of_eval fun (i : Fin k) ↦ measurable_pi_apply (⟨i.1, i.2⟩ : Set.Iio k))
        (Measurable.of_eval fun (s : ℕ) ↦
          measurable_pi_apply (⟨k + s, Nat.le_add_right k s⟩ : Set.Ici k))
    have hν_prob : IsProbabilityMeasure ν :=
      (hW_law 0).map_eq ▸ (Measure.isProbabilityMeasure_map_iff (hW_meas 0).aemeasurable).mpr
        inferInstance
    have hmap_suff : P.map suff = Measure.infinitePi (fun _ : ℕ ↦ ν) := by
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun s ↦ hW_meas (k + s))).mp
        (hW_ind.precomp (add_right_injective k))]
      congr 1
      funext s
      exact (hW_law (k + s)).map_eq
    have hmap_W : P.map (fun ω s ↦ W s ω) = Measure.infinitePi (fun _ : ℕ ↦ ν) := by
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hW_meas).mp hW_ind]
      congr 1
      funext s
      exact (hW_law s).map_eq
    let xPref : (Fin k → G) → G := fun u ↦ z₀ + ∑ i : Fin k, u i
    have hxPref_meas : Measurable xPref :=
      measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    have hxPref_eq : ∀ ω, xPref (pref ω) = X k ω := fun ω ↦ by
      simp only [xPref, pref, X, additivePath_def]
      congr 1
      rw [← sum_fin_filter_range (fun s ↦ W s ω) le_rfl]
      exact Finset.sum_congr rfl fun i _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd i.2 h).symm
    let pSum : ℕ → (Fin k → G) → G := fun j u ↦
      z₀ + ∑ i : Fin k, if i.1 < j then u i else 0
    have hpSum_meas : ∀ j, Measurable (pSum j) := fun j ↦
      measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦ by
        by_cases hij : i.1 < j
        · simp only [hij, ↓reduceIte]
          exact measurable_pi_apply i
        · simp only [hij, ↓reduceIte]
          exact measurable_const)
    have hpSum_eq : ∀ (ω : Ω) (j : ℕ), j ≤ k → pSum j (pref ω) = X j ω := by
      intro ω j hjk
      simp only [pSum, pref, X, additivePath_def]
      congr 1
      exact sum_fin_filter_range (fun s ↦ W s ω) hjk
    let B : Set (Fin k → G) :=
      (⋂ j ∈ Finset.Ico m₀ k, pSum j ⁻¹' Aᶜ) ∩ (pSum k ⁻¹' A)
    have hB_meas : MeasurableSet B :=
      (Finset.measurableSet_biInter _ fun j _ ↦
        hA.compl.preimage (hpSum_meas j)).inter (hA.preimage (hpSum_meas k))
    have hB_pre : pref ⁻¹' B = F k := by
      ext ω
      simp only [Set.mem_preimage, B, F, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      refine and_congr ?_ (by rw [hpSum_eq ω k le_rfl])
      refine forall₂_congr fun j hj ↦ ?_
      rw [hpSum_eq ω j hj.2.le]
    let E : Set ((Fin k → G) × (ℕ → G)) :=
      {p | xPref p.1 + ∑ s ∈ Finset.range r, p.2 s ∈ A}
    have hE_meas : MeasurableSet E := by
      have hfn : Measurable (fun p : (Fin k → G) × (ℕ → G) ↦
          xPref p.1 + ∑ s ∈ Finset.range r, p.2 s) :=
        (hxPref_meas.comp measurable_fst).add
          (Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply s).comp measurable_snd)
      exact hA.preimage hfn
    have hX_split : ∀ ω, X m ω = xPref (pref ω) + ∑ s ∈ Finset.range r, suff ω s := fun ω ↦ by
      rw [hxPref_eq ω]
      simp only [X, additivePath_def, suff, add_assoc]
      congr 1
      have hmk : k + r = m := Nat.add_sub_of_le hkm
      conv_lhs => rw [← hmk]
      rw [Finset.sum_range_add]
    have hinter_pre : F k ∩ {ω | X m ω ∈ A} =
        (fun ω ↦ (pref ω, suff ω)) ⁻¹' ((B ×ˢ Set.univ) ∩ E) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_ofPred_eq, E, hX_split ω]
      have hmem : pref ω ∈ B ↔ ω ∈ F k := by rw [← Set.mem_preimage, hB_pre]
      exact and_congr_left fun _ ↦ hmem.symm
    have hmap_prod : P.map (fun ω ↦ (pref ω, suff ω)) =
        (P.map pref).prod (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
      rw [← hmap_suff]
      exact (indepFun_iff_map_prod_eq_prod_map_map hpref_meas.aemeasurable
        hsuff_meas.aemeasurable).mp hps_ind
    have hslice_eq : ∀ u : Fin k → G,
        Measure.infinitePi (fun _ : ℕ ↦ ν) {w : ℕ → G | (u, w) ∈ E} =
          P {ω' | additivePath (xPref u) (fun s ↦ W s ω') r ∈ A} := fun u ↦ by
      let S_u : Set (ℕ → G) := {w : ℕ → G | xPref u + ∑ s ∈ Finset.range r, w s ∈ A}
      have hS_u_meas : MeasurableSet S_u :=
        hA.preimage (measurable_const.add
          (Finset.measurable_sum _ fun s _ ↦ measurable_pi_apply s))
      have h1 : {w : ℕ → G | (u, w) ∈ E} = S_u := rfl
      have h2 : {ω' | additivePath (xPref u) (fun s ↦ W s ω') r ∈ A} =
          (fun ω' s ↦ W s ω') ⁻¹' S_u := by
        ext ω'
        simp [S_u, additivePath_def]
      rw [h1, h2, ← hmap_W, Measure.map_apply (Measurable.of_eval hW_meas) hS_u_meas]
    let g : (Fin k → G) → ℝ≥0∞ := fun u ↦
      Measure.infinitePi (fun _ : ℕ ↦ ν) (Prod.mk u ⁻¹' E)
    have hg_meas : Measurable g := measurable_measure_prodMk_left hE_meas
    calc P (F k ∩ {ω | X m ω ∈ A})
        = P ((fun ω ↦ (pref ω, suff ω)) ⁻¹' ((B ×ˢ Set.univ) ∩ E)) := by rw [hinter_pre]
      _ = P.map (fun ω ↦ (pref ω, suff ω)) ((B ×ˢ Set.univ) ∩ E) :=
          (Measure.map_apply (hpref_meas.prodMk hsuff_meas)
            ((hB_meas.prod MeasurableSet.univ).inter hE_meas)).symm
      _ = ((P.map pref).prod (Measure.infinitePi (fun _ : ℕ ↦ ν)))
            ((B ×ˢ Set.univ) ∩ E) := by rw [hmap_prod]
      _ = ∫⁻ u, Measure.infinitePi (fun _ : ℕ ↦ ν)
            (Prod.mk u ⁻¹' ((B ×ˢ Set.univ) ∩ E)) ∂(P.map pref) :=
          Measure.prod_apply ((hB_meas.prod MeasurableSet.univ).inter hE_meas)
      _ = ∫⁻ u in B, g u ∂(P.map pref) := by
          rw [← lintegral_indicator hB_meas]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ B
          · simp [g, hu, Set.preimage_inter]
          · simp [g, hu, Set.preimage_inter]
      _ = ∫⁻ ω in pref ⁻¹' B, g (pref ω) ∂P :=
          setLIntegral_map hB_meas hg_meas hpref_meas
      _ = ∫⁻ ω in F k, P {ω' | additivePath (X k ω) (fun s ↦ W s ω') r ∈ A} ∂P := by
          rw [hB_pre]
          refine setLIntegral_congr_fun (hF_meas k) fun ω _ ↦ ?_
          have hslice := hslice_eq (pref ω)
          rw [hxPref_eq ω] at hslice
          exact hslice
  have hsum_le : ∑ m ∈ Finset.Icc m₀ (2 * m₀), P {ω | X m ω ∈ A} ≤
      ∑ k ∈ Finset.Icc m₀ (2 * m₀), P (F k) * R := by
    calc ∑ m ∈ Finset.Icc m₀ (2 * m₀), P {ω | X m ω ∈ A}
        = ∑ m ∈ Finset.Icc m₀ (2 * m₀),
            ∑ k ∈ Finset.Icc m₀ m, P (F k ∩ {ω | X m ω ∈ A}) :=
          Finset.sum_congr rfl hdecomp
      _ = ∑ m ∈ Finset.Icc m₀ (2 * m₀), ∑ k ∈ Finset.Icc m₀ (2 * m₀),
            if k ≤ m then P (F k ∩ {ω | X m ω ∈ A}) else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp only [Finset.mem_Icc, Finset.mem_filter]
          have hm2 : m ≤ 2 * m₀ := (Finset.mem_Icc.mp hm).2
          omega
      _ = ∑ k ∈ Finset.Icc m₀ (2 * m₀), ∑ m ∈ Finset.Icc m₀ (2 * m₀),
            if k ≤ m then P (F k ∩ {ω | X m ω ∈ A}) else 0 :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc m₀ (2 * m₀),
            ∑ m ∈ Finset.Icc k (2 * m₀), P (F k ∩ {ω | X m ω ∈ A}) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext m
          simp only [Finset.mem_Icc, Finset.mem_filter]
          have hk1 : m₀ ≤ k := (Finset.mem_Icc.mp hk).1
          omega
      _ = ∑ k ∈ Finset.Icc m₀ (2 * m₀), ∑ m ∈ Finset.Icc k (2 * m₀),
            ∫⁻ ω in F k, P {ω' | additivePath (X k ω) (fun s ↦ W s ω') (m - k) ∈ A} ∂P := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
          exact hshift_prob k m (Finset.mem_Icc.mp hm).1
      _ = ∑ k ∈ Finset.Icc m₀ (2 * m₀), ∫⁻ ω in F k,
            (∑ m ∈ Finset.Icc k (2 * m₀),
              P {ω' | additivePath (X k ω) (fun s ↦ W s ω') (m - k) ∈ A}) ∂P := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          refine (lintegral_finset_sum_aemeas _ fun m _ ↦ ?_).symm
          exact (measurable_prob_additivePath hW_meas hA (m - k) (hX_meas k)).aemeasurable
      _ ≤ ∑ k ∈ Finset.Icc m₀ (2 * m₀), ∫⁻ _ in F k, R ∂P := by
          refine Finset.sum_le_sum fun k hk ↦ setLIntegral_mono' (hF_meas k) fun ω hω ↦ ?_
          have hkA : X k ω ∈ A := hω.2
          have hk1 : m₀ ≤ k := (Finset.mem_Icc.mp hk).1
          have hk2 : k ≤ 2 * m₀ := (Finset.mem_Icc.mp hk).2
          have hsub_le : (∑ m ∈ Finset.Icc k (2 * m₀),
              P {ω' | additivePath (X k ω) (fun s ↦ W s ω') (m - k) ∈ A}) ≤
              ∑ r ∈ Finset.range (m₀ + 1),
                P {ω' | additivePath (X k ω) (fun s ↦ W s ω') r ∈ A} := by
            calc ∑ m ∈ Finset.Icc k (2 * m₀),
                  P {ω' | additivePath (X k ω) (fun s ↦ W s ω') (m - k) ∈ A}
                = ∑ r ∈ Finset.range (2 * m₀ - k + 1),
                    P {ω' | additivePath (X k ω) (fun s ↦ W s ω') r ∈ A} := by
                  refine Finset.sum_nbij' (fun m ↦ m - k) (fun r ↦ k + r) ?_ ?_ ?_ ?_ ?_
                  · intro m hm
                    rw [Finset.mem_Icc] at hm
                    rw [Finset.mem_range]
                    omega
                  · intro r hr
                    rw [Finset.mem_range] at hr
                    rw [Finset.mem_Icc]
                    omega
                  · intro m hm
                    rw [Finset.mem_Icc] at hm
                    omega
                  · intro _ _
                    omega
                  · intro _ _
                    rfl
              _ ≤ ∑ r ∈ Finset.range (m₀ + 1),
                    P {ω' | additivePath (X k ω) (fun s ↦ W s ω') r ∈ A} :=
                  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          exact hsub_le.trans (le_biSup (fun z ↦ ∑ r ∈ Finset.range (m₀ + 1),
            P {ω' | additivePath z (fun s ↦ W s ω') r ∈ A}) hkA)
      _ = ∑ k ∈ Finset.Icc m₀ (2 * m₀), P (F k) * R := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [setLIntegral_const, mul_comm]
  rw [hhit_eq, Finset.sum_mul]
  exact hsum_le

/-- **Geometric epoch decay for additive random walks.** If from every starting point `z₀ : G`
the walk hits `A` during steps `[m₀, 2 * m₀]` with probability at least `p`, then the probability
that the first detection time exceeds `2 * k * m₀` is at most `(1 - p) ^ k`. -/
theorem prob_detectionStep_gt_mul_le
    {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → G} (hx₀ : Measurable x₀)
    {W : ℕ → Ω → G} (hW_meas : ∀ s, Measurable (W s))
    {ν : Measure G} (hW_law : ∀ s, HasLaw (W s) ν P) (hW_ind : iIndepFun W P)
    (hx₀W : IndepFun x₀ (fun ω s ↦ W s ω) P)
    {A : Set G} (hA : MeasurableSet A) (m₀ : ℕ) {p : ℝ≥0∞}
    (hp : ∀ z₀ : G, p ≤ P {ω | ∃ m ∈ Finset.Icc m₀ (2 * m₀),
      additivePath z₀ (fun s ↦ W s ω) m ∈ A}) (k : ℕ) :
    P {ω | ((2 * k * m₀ : ℕ) : WithTop ℕ) <
      detectionStep (fun m ω ↦ additivePath (x₀ ω) (fun s ↦ W s ω) m) A ω} ≤
      (1 - p) ^ k := by
  classical
  let X : ℕ → Ω → G := fun m ω ↦ additivePath (x₀ ω) (fun s ↦ W s ω) m
  induction k with
  | zero =>
    simp only [mul_zero, zero_mul, pow_zero]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  | succ k ih =>
    let N : ℕ := 2 * k * m₀
    have hN_eq : 2 * (k + 1) * m₀ = N + 2 * m₀ := by dsimp [N]; ring
    let pref : Ω → G × (Fin N → G) := fun ω ↦ (x₀ ω, fun i : Fin N ↦ W i.1 ω)
    let suff : Ω → (ℕ → G) := fun ω s ↦ W (N + s) ω
    have hpref_meas : Measurable pref :=
      hx₀.prodMk (Measurable.of_eval fun i ↦ hW_meas i.1)
    have hsuff_meas : Measurable suff :=
      Measurable.of_eval fun s ↦ hW_meas (N + s)
    have hps_ind : IndepFun pref suff P :=
      indepFun_prefix_suffix_of_x0_indep hx₀ hW_meas hW_ind hx₀W N
    have hmap_suff : P.map suff = P.map (fun ω s ↦ W s ω) :=
      map_shift_eq_map_W hW_meas hW_law hW_ind N
    let pSum : ℕ → G × (Fin N → G) → G := fun j u ↦
      u.1 + ∑ i : Fin N, if i.1 < j then u.2 i else 0
    have hpSum_meas : ∀ j, Measurable (pSum j) := fun j ↦
      measurable_fst.add (Finset.measurable_sum Finset.univ fun i _ ↦ by
        by_cases hij : i.1 < j
        · simp only [hij, ↓reduceIte]
          exact (measurable_pi_apply i).comp measurable_snd
        · simp only [hij, ↓reduceIte]
          exact measurable_const)
    have hpSum_eq : ∀ (ω : Ω) (j : ℕ), j ≤ N → pSum j (pref ω) = X j ω := by
      intro ω j hjN
      simp only [pSum, pref, X, additivePath_def]
      congr 1
      exact sum_fin_filter_range (fun s ↦ W s ω) hjN
    let B : Set (G × (Fin N → G)) := ⋂ j ∈ Finset.range (N + 1), pSum j ⁻¹' Aᶜ
    have hB_meas : MeasurableSet B :=
      Finset.measurableSet_biInter _ fun j _ ↦ hA.compl.preimage (hpSum_meas j)
    have hB_pre : pref ⁻¹' B = {ω | (N : WithTop ℕ) < detectionStep X A ω} := by
      ext ω
      simp only [Set.mem_preimage, B, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      rw [← not_le, detectionStep_le_iff]
      push Not
      constructor
      · intro h j hj
        have h' := h j (Nat.lt_succ_of_le hj)
        rwa [hpSum_eq ω j hj] at h'
      · intro h j hj
        have hle : j ≤ N := Nat.lt_succ_iff.mp hj
        rw [hpSum_eq ω j hle]
        exact h j hle
    let E : Set ((G × (Fin N → G)) × (ℕ → G)) :=
      ⋂ m ∈ Finset.Icc m₀ (2 * m₀),
        {q : (G × (Fin N → G)) × (ℕ → G) |
          pSum N q.1 + ∑ s ∈ Finset.range m, q.2 s ∈ Aᶜ}
    have hE_meas : MeasurableSet E :=
      Finset.measurableSet_biInter _ fun m _ ↦
        hA.compl.preimage <| (hpSum_meas N).comp measurable_fst |>.add
          (Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply s).comp measurable_snd)
    have hX_split : ∀ ω m, X (N + m) ω = pSum N (pref ω) + ∑ s ∈ Finset.range m, suff ω s :=
        fun ω m ↦ by
      rw [hpSum_eq ω N le_rfl]
      simp only [X, additivePath_def, suff, add_assoc]
      congr 1
      exact Finset.sum_range_add (fun s ↦ W s ω) N m
    have hsub : {ω | ((2 * (k + 1) * m₀ : ℕ) : WithTop ℕ) < detectionStep X A ω} ⊆
        (fun ω ↦ (pref ω, suff ω)) ⁻¹' ((B ×ˢ Set.univ) ∩ E) := by
      intro ω hω
      rw [hN_eq] at hω
      have hωN : (N : WithTop ℕ) < detectionStep X A ω :=
        lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right N (2 * m₀))) hω
      refine ⟨⟨?_, Set.mem_univ _⟩, ?_⟩
      · change pref ω ∈ B
        rw [← Set.mem_preimage, hB_pre]
        exact hωN
      · simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff]
        intro m hm
        rw [← hX_split ω m]
        have hm_le : N + m ≤ N + 2 * m₀ := Nat.add_le_add_left (Finset.mem_Icc.mp hm).2 N
        exact notMem_of_lt_detectionStep (lt_of_le_of_lt (Nat.cast_le.mpr hm_le) hω)
    have hmap_prod : P.map (fun ω ↦ (pref ω, suff ω)) = (P.map pref).prod (P.map suff) :=
      (indepFun_iff_map_prod_eq_prod_map_map hpref_meas.aemeasurable
        hsuff_meas.aemeasurable).mp hps_ind
    have : IsProbabilityMeasure (P.map suff) :=
      (Measure.isProbabilityMeasure_map_iff hsuff_meas.aemeasurable).mpr inferInstance
    have hslice_le : ∀ u : G × (Fin N → G), (P.map suff) (Prod.mk u ⁻¹' E) ≤ 1 - p := fun u ↦ by
      let H : Set Ω := {ω' | ∃ m ∈ Finset.Icc m₀ (2 * m₀),
        additivePath (pSum N u) (fun s ↦ W s ω') m ∈ A}
      have hH_meas : MeasurableSet H := by
        have hH_eq : H = ⋃ m ∈ Finset.Icc m₀ (2 * m₀),
            (fun ω' ↦ additivePath (pSum N u) (fun s ↦ W s ω') m) ⁻¹' A := by
          ext ω'; simp [H]
        rw [hH_eq]
        refine Finset.measurableSet_biUnion _ fun m _ ↦ hA.preimage ?_
        simp only [additivePath_def]
        exact measurable_const.add (Finset.measurable_sum _ fun s _ ↦ hW_meas s)
      let S_u : Set (ℕ → G) := ⋂ m ∈ Finset.Icc m₀ (2 * m₀),
        {w : ℕ → G | pSum N u + ∑ s ∈ Finset.range m, w s ∈ Aᶜ}
      have hS_u_meas : MeasurableSet S_u :=
        Finset.measurableSet_biInter _ fun m _ ↦
          hA.compl.preimage (measurable_const.add
            (Finset.measurable_sum _ fun s _ ↦ measurable_pi_apply s))
      have h1 : Prod.mk u ⁻¹' E = S_u := by
        ext w; simp [E, S_u]
      have h2 : (fun ω' s ↦ W s ω') ⁻¹' S_u = Hᶜ := by
        ext ω'; simp [S_u, H, additivePath_def]
      rw [h1, hmap_suff, Measure.map_apply (Measurable.of_eval hW_meas) hS_u_meas, h2,
        prob_compl_eq_one_sub hH_meas]
      exact tsub_le_tsub_left (hp (pSum N u)) 1
    calc P {ω | ((2 * (k + 1) * m₀ : ℕ) : WithTop ℕ) < detectionStep X A ω}
        ≤ P ((fun ω ↦ (pref ω, suff ω)) ⁻¹' ((B ×ˢ Set.univ) ∩ E)) := measure_mono hsub
      _ = P.map (fun ω ↦ (pref ω, suff ω)) ((B ×ˢ Set.univ) ∩ E) :=
          (Measure.map_apply (hpref_meas.prodMk hsuff_meas)
            ((hB_meas.prod MeasurableSet.univ).inter hE_meas)).symm
      _ = ((P.map pref).prod (P.map suff)) ((B ×ˢ Set.univ) ∩ E) := by rw [hmap_prod]
      _ = ∫⁻ u, (P.map suff) (Prod.mk u ⁻¹' ((B ×ˢ Set.univ) ∩ E)) ∂(P.map pref) :=
          Measure.prod_apply ((hB_meas.prod MeasurableSet.univ).inter hE_meas)
      _ = ∫⁻ u in B, (P.map suff) (Prod.mk u ⁻¹' E) ∂(P.map pref) := by
          rw [← lintegral_indicator hB_meas]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ B
          · simp [hu, Set.preimage_inter]
          · simp [hu, Set.preimage_inter]
      _ ≤ ∫⁻ _ in B, (1 - p) ∂(P.map pref) :=
          setLIntegral_mono' hB_meas fun u _ ↦ hslice_le u
      _ = (1 - p) * (P.map pref) B := by rw [setLIntegral_const, mul_comm]
      _ = (1 - p) * P {ω | (N : WithTop ℕ) < detectionStep X A ω} := by
          rw [Measure.map_apply hpref_meas hB_meas, hB_pre]
      _ ≤ (1 - p) * (1 - p) ^ k := mul_le_mul_of_nonneg_left ih bot_le
      _ = (1 - p) ^ (k + 1) := (pow_succ' (1 - p) k).symm

/-- **Mean hitting-step upper bound for additive random walks.** For an additive walk
`X m ω = additivePath (x₀ ω) (fun s ↦ W s ω) m` with i.i.d. increments `W` independent of `x₀`,
measurable target `A`, and `0 < m₀`, let
`q := ⨅ z : G, ∑ m ∈ Finset.Icc m₀ (2 * m₀), P {ω | additivePath z (fun s ↦ W s ω) m ∈ A}` and
`R := ⨆ z ∈ A, ∑ r ∈ Finset.range (m₀ + 1), P {ω | additivePath z (fun s ↦ W s ω) r ∈ A}`.
If `0 < q`, then `meanDetectionStep P X A ≤ (2 * m₀ : ℝ≥0∞) * (R / q)`. -/
theorem meanDetectionStep_additivePath_le_mul_div
    {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → G} (hx₀ : Measurable x₀)
    {W : ℕ → Ω → G} (hW_meas : ∀ s, Measurable (W s))
    {ν : Measure G} (hW_law : ∀ s, HasLaw (W s) ν P) (hW_ind : iIndepFun W P)
    (hx₀W : IndepFun x₀ (fun ω s ↦ W s ω) P)
    {A : Set G} (hA : MeasurableSet A) {m₀ : ℕ} (hm₀ : 0 < m₀)
    (hq : 0 < ⨅ z : G, ∑ m ∈ Finset.Icc m₀ (2 * m₀),
      P {ω | additivePath z (fun s ↦ W s ω) m ∈ A}) :
    meanDetectionStep P (fun m ω ↦ additivePath (x₀ ω) (fun s ↦ W s ω) m) A ≤
      (2 * m₀ : ℝ≥0∞) *
        ((⨆ z ∈ A, ∑ r ∈ Finset.range (m₀ + 1),
            P {ω | additivePath z (fun s ↦ W s ω) r ∈ A}) /
          (⨅ z : G, ∑ m ∈ Finset.Icc m₀ (2 * m₀),
            P {ω | additivePath z (fun s ↦ W s ω) m ∈ A})) := by
  let X : ℕ → Ω → G := fun m ω ↦ additivePath (x₀ ω) (fun s ↦ W s ω) m
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ by
    simp only [X, additivePath_def]
    exact hx₀.add (Finset.measurable_sum _ fun s _ ↦ hW_meas s)
  let q : ℝ≥0∞ := ⨅ z : G, ∑ m ∈ Finset.Icc m₀ (2 * m₀),
    P {ω | additivePath z (fun s ↦ W s ω) m ∈ A}
  let R : ℝ≥0∞ := ⨆ z ∈ A, ∑ r ∈ Finset.range (m₀ + 1),
    P {ω | additivePath z (fun s ↦ W s ω) r ∈ A}
  have hR_le : R ≤ ((m₀ + 1 : ℕ) : ℝ≥0∞) := iSup₂_le fun z _ ↦
    (Finset.sum_le_sum fun _ _ ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans
      (by simp)
  have hR_ne_top : R ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top (m₀ + 1)) hR_le
  let p : ℝ≥0∞ := q / R
  have hhit_lb : ∀ z₀ : G, p ≤ P {ω | ∃ m ∈ Finset.Icc m₀ (2 * m₀),
      additivePath z₀ (fun s ↦ W s ω) m ∈ A} := fun z₀ ↦ by
    have hq_le : q ≤ P {ω | ∃ m ∈ Finset.Icc m₀ (2 * m₀),
        additivePath z₀ (fun s ↦ W s ω) m ∈ A} * R :=
      (iInf_le _ z₀).trans (sum_prob_le_hit_mul_sup_return hW_meas hW_law hW_ind hA m₀ z₀)
    exact ENNReal.div_le_of_le_mul hq_le
  have hp_le_one : p ≤ 1 :=
    (hhit_lb 0).trans ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  calc meanDetectionStep P X A
      = ∑' n : ℕ, P {ω | (n : WithTop ℕ) < detectionStep X A ω} :=
        meanDetectionStep_eq_tsum_measure_gt P hX_meas hA
    _ ≤ ((2 * m₀ : ℕ) : ℝ≥0∞) *
          ∑' k : ℕ, P {ω | ((k * (2 * m₀) : ℕ) : WithTop ℕ) < detectionStep X A ω} :=
        tsum_le_mul_tsum_block (by omega) _ fun a b hab ↦
          measure_mono fun ω (hω : (b : WithTop ℕ) < detectionStep X A ω) ↦
            lt_of_le_of_lt (Nat.cast_le.mpr hab) hω
    _ ≤ (2 * m₀ : ℝ≥0∞) * ∑' k : ℕ, (1 - p) ^ k := by
        rw [show ((2 * m₀ : ℕ) : ℝ≥0∞) = (2 * m₀ : ℝ≥0∞) by push_cast; rfl]
        refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun k ↦ ?_) bot_le
        simpa [Nat.mul_left_comm k 2 m₀, mul_assoc] using
          prob_detectionStep_gt_mul_le hx₀ hW_meas hW_law hW_ind hx₀W hA m₀ hhit_lb k
    _ = (2 * m₀ : ℝ≥0∞) * p⁻¹ := by
        rw [ENNReal.tsum_geometric (1 - p), ENNReal.sub_sub_cancel ENNReal.one_ne_top hp_le_one]
    _ = (2 * m₀ : ℝ≥0∞) * (R / q) := by
        rw [ENNReal.inv_div (Or.inl hR_ne_top) (Or.inr hq.ne')]

/-- **Periodic-torus hitting-step upper bound.** Specialization of
`ProbabilityTheory.meanDetectionStep_additivePath_le_mul_div` to a torus walk
`X m ω = x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)` with i.i.d. Euclidean
increments `V` independent of `x₀`. -/
theorem meanDetectionStep_periodicTorus_le_mul_div
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℝ}
    {x₀ : Ω → PeriodicTorus ι L} (hx₀ : Measurable x₀)
    {V : ℕ → Ω → EuclideanSpace ℝ ι} (hV_meas : ∀ s, Measurable (V s))
    {ν : Measure (EuclideanSpace ℝ ι)} (hV_law : ∀ s, HasLaw (V s) ν P)
    (hV_ind : iIndepFun V P) (hx₀V : IndepFun x₀ (fun ω s ↦ V s ω) P)
    {A : Set (PeriodicTorus ι L)} (hA : MeasurableSet A) {m₀ : ℕ} (hm₀ : 0 < m₀)
    (hq : 0 < ⨅ z : PeriodicTorus ι L, ∑ m ∈ Finset.Icc m₀ (2 * m₀),
      P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) ∈ A}) :
    meanDetectionStep P (fun m ω ↦
      x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)) A ≤
      (2 * m₀ : ℝ≥0∞) *
        ((⨆ z ∈ A, ∑ r ∈ Finset.range (m₀ + 1),
            P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈ A}) /
          (⨅ z : PeriodicTorus ι L, ∑ m ∈ Finset.Icc m₀ (2 * m₀),
            P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) ∈ A})) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let W : ℕ → Ω → PeriodicTorus ι L := fun s ω ↦ periodicTorusMk L (V s ω)
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (measurable_periodicTorusMk L).comp (hV_meas s)
  have hW_law : ∀ s, HasLaw (W s) (ν.map (periodicTorusMk L)) P := fun s ↦
    (⟨(measurable_periodicTorusMk L).aemeasurable, rfl⟩ :
      HasLaw (periodicTorusMk L) (ν.map (periodicTorusMk L)) ν).comp (hV_law s)
  have hW_ind : iIndepFun W P :=
    Kernel.iIndepFun.comp hV_ind (fun _ ↦ periodicTorusMk L) fun _ ↦ measurable_periodicTorusMk L
  have hx₀W : IndepFun x₀ (fun ω s ↦ W s ω) P :=
    hx₀V.comp measurable_id
      (Measurable.of_eval fun s ↦ (measurable_periodicTorusMk L).comp (measurable_pi_apply s))
  have hpath : ∀ (z : PeriodicTorus ι L) (m : ℕ) (ω : Ω),
      z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) =
        additivePath z (fun s ↦ W s ω) m := fun z m ω ↦ by
    simp only [W, additivePath_def, zero_add]
    rw [← periodicTorusMkAddHom_apply, map_sum]
    simp only [periodicTorusMkAddHom_apply]
  simp_rw [hpath] at hq ⊢
  exact meanDetectionStep_additivePath_le_mul_div hx₀ hW_meas hW_law hW_ind hx₀W hA hm₀ hq

end HittingUpperBound

section Witnesses

/-- Concrete non-vacuity witness under standard Lean axioms instantiating the periodic-torus
hitting-step upper bound on `PeriodicTorus (Fin 3) 2` with uniform initial state, i.i.d.
two-point Euclidean steps, and a proper measurable half-torus target. -/
theorem exists_torusHittingBound_witness :
    let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → PeriodicTorus (Fin 3) 2) (V : ℕ → Ω → EuclideanSpace ℝ (Fin 3))
      (A : Set (PeriodicTorus (Fin 3) 2)),
      Measurable x₀ ∧ (∀ s, Measurable (V s)) ∧
      HasLaw x₀ (periodicTorusUniform (Fin 3) 2) P ∧
      (∃ ν : Measure (EuclideanSpace ℝ (Fin 3)),
        (∀ s, HasLaw (V s) ν P) ∧ iIndepFun V P) ∧
      IndepFun x₀ (fun ω s ↦ V s ω) P ∧
      MeasurableSet A ∧ A.Nonempty ∧ A ≠ Set.univ ∧
      0 < (⨅ z : PeriodicTorus (Fin 3) 2, ∑ m ∈ Finset.Icc 1 (2 * 1),
        P {ω | z + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) m) ∈ A}) ∧
      meanDetectionStep P (fun m ω ↦
        x₀ ω + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) m)) A ≤ 8 := by
  let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let step₁ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac step₁
  have hhalves : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by simpa [one_div] using ENNReal.add_halves 1
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, hhalves]⟩
  let Ω : Type := PeriodicTorus (Fin 3) 2 × (ℕ → EuclideanSpace ℝ (Fin 3))
  let P : Measure Ω := (periodicTorusUniform (Fin 3) 2).prod (Measure.infinitePi fun _ : ℕ ↦ μ₀)
  let x₀ : Ω → PeriodicTorus (Fin 3) 2 := Prod.fst
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin 3) := fun s ω ↦ ω.2 s
  have hx₀_meas : Measurable x₀ := measurable_fst
  have hV_meas : ∀ s, Measurable (V s) := fun s ↦ (measurable_pi_apply s).comp measurable_snd
  have hx₀_law : HasLaw x₀ (periodicTorusUniform (Fin 3) 2) P :=
    ⟨hx₀_meas.aemeasurable, measurePreserving_fst.map_eq⟩
  have hV_law : ∀ s, HasLaw (V s) μ₀ P := fun s ↦
    ⟨(hV_meas s).aemeasurable, by
      rw [show V s = (fun w : ℕ → EuclideanSpace ℝ (Fin 3) ↦ w s) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply s) measurable_snd,
        measurePreserving_snd.map_eq, Measure.infinitePi_map_eval]⟩
  have hV_ind : iIndepFun V P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hV_law (Measurable.of_eval hV_meas).aemeasurable).mpr
      ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hx₀V : IndepFun x₀ (fun ω s ↦ V s ω) P :=
    indepFun_prod measurable_id measurable_id
  let A : Set (PeriodicTorus (Fin 3) 2) := {p | periodicTorusLift 2 p 0 ≤ 0}
  have hA_meas : MeasurableSet A :=
    measurableSet_Iic.preimage
      ((measurable_pi_apply 0).comp
        ((WithLp.measurable_ofLp 2 _).comp (measurable_periodicTorusLift 2)))
  have h0_mem : (0 : PeriodicTorus (Fin 3) 2) ∈ A := by
    have hlift0 : periodicTorusLift 2 (0 : PeriodicTorus (Fin 3) 2) = 0 := by
      rw [← periodicTorusMk_zero (ι := Fin 3) 2]
      exact periodicTorusLift_periodicTorusMk fun _ ↦ by norm_num
    change periodicTorusLift 2 (0 : PeriodicTorus (Fin 3) 2) 0 ≤ 0
    rw [hlift0]; norm_num
  have h1_notMem : periodicTorusMk 2 step₁ ∉ A := by
    have hlift1 : periodicTorusLift 2 (periodicTorusMk 2 step₁) = step₁ :=
      periodicTorusLift_periodicTorusMk fun i ↦ by
        fin_cases i <;> simp [step₁]
    change ¬ periodicTorusLift 2 (periodicTorusMk 2 step₁) 0 ≤ 0
    rw [hlift1]
    simp [step₁]
  have hA_ne_univ : A ≠ Set.univ := fun h ↦ h1_notMem (h ▸ Set.mem_univ _)
  have hV0_prob : ∀ v : EuclideanSpace ℝ (Fin 3),
      P {ω | V 0 ω = v} = μ₀ {v} := fun v ↦ by
    rw [show {ω | V 0 ω = v} = V 0 ⁻¹' {v} from rfl,
      ← Measure.map_apply (hV_meas 0) (measurableSet_singleton v), (hV_law 0).map_eq]
  have hstep1_neg : -periodicTorusMk 2 step₁ = periodicTorusMk 2 step₁ := by
    rw [← periodicTorusMk_neg]
    ext i
    rw [periodicTorusMk_apply, periodicTorusMk_apply, PiLp.neg_apply]
    fin_cases i
    · change ((-1 : ℝ) : AddCircle (2 : ℝ)) = ((1 : ℝ) : AddCircle (2 : ℝ))
      rw [QuotientAddGroup.eq]; exact ⟨1, by simp; norm_num⟩
    · change ((-0 : ℝ) : AddCircle (2 : ℝ)) = ((0 : ℝ) : AddCircle (2 : ℝ)); simp
    · change ((-0 : ℝ) : AddCircle (2 : ℝ)) = ((0 : ℝ) : AddCircle (2 : ℝ)); simp
  have hq_ge : (2⁻¹ : ℝ≥0∞) ≤
      ⨅ z : PeriodicTorus (Fin 3) 2, ∑ m ∈ Finset.Icc 1 (2 * 1),
        P {ω | z + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) m) ∈ A} := by
    refine le_iInf fun z ↦ ?_
    have h1_le : P {ω | z + periodicTorusMk 2 (V 0 ω) ∈ A} ≤
        ∑ m ∈ Finset.Icc 1 (2 * 1),
          P {ω | z + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) m) ∈ A} := by
      have hterm := Finset.single_le_sum
        (f := fun m ↦ P {ω | z + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) m) ∈ A})
        (fun _ _ ↦ bot_le) (show (1 : ℕ) ∈ Finset.Icc 1 (2 * 1) by simp)
      simpa [additivePath_def] using hterm
    refine le_trans ?_ h1_le
    by_cases hz : z ∈ A
    · have hsub : {ω | V 0 ω = 0} ⊆ {ω | z + periodicTorusMk 2 (V 0 ω) ∈ A} := by
        intro ω (hω : V 0 ω = 0)
        change z + periodicTorusMk 2 (V 0 ω) ∈ A
        rw [hω, periodicTorusMk_zero, add_zero]
        exact hz
      calc (2⁻¹ : ℝ≥0∞) ≤ μ₀ {0} := by simp [μ₀]
        _ = P {ω | V 0 ω = 0} := (hV0_prob 0).symm
        _ ≤ P {ω | z + periodicTorusMk 2 (V 0 ω) ∈ A} := measure_mono hsub
    · have hz0 : 0 < periodicTorusLift 2 z 0 := by
        by_contra hle; push Not at hle; exact hz hle
      have hz_mem : ∀ i, (periodicTorusLift 2 z - step₁) i ∈ Set.Ioc (-2 / 2 : ℝ) (2 / 2) :=
          fun i ↦ by
        have hI := periodicTorusLift_mem_Ioc (L := 2) z i
        rw [PiLp.sub_apply]
        fin_cases i
        · change periodicTorusLift 2 z 0 - 1 ∈ Set.Ioc (-2 / 2 : ℝ) (2 / 2)
          have hI0 : periodicTorusLift 2 z 0 ≤ 2 / 2 := by simpa using hI.2
          exact ⟨by linarith, by linarith⟩
        · change periodicTorusLift 2 z 1 - 0 ∈ Set.Ioc (-2 / 2 : ℝ) (2 / 2)
          simpa using hI
        · change periodicTorusLift 2 z 2 - 0 ∈ Set.Ioc (-2 / 2 : ℝ) (2 / 2)
          simpa using hI
      have hmk_eq : periodicTorusMk 2 (periodicTorusLift 2 z - step₁) =
          z + periodicTorusMk 2 step₁ := by
        rw [periodicTorusMk_sub, periodicTorusMk_periodicTorusLift, sub_eq_add_neg, hstep1_neg]
      have hz_shift : z + periodicTorusMk 2 step₁ ∈ A := by
        change periodicTorusLift 2 (z + periodicTorusMk 2 step₁) 0 ≤ 0
        rw [← hmk_eq, periodicTorusLift_periodicTorusMk hz_mem]
        have hI := periodicTorusLift_mem_Ioc (L := 2) z 0
        rw [PiLp.sub_apply]
        change periodicTorusLift 2 z 0 - 1 ≤ 0
        linarith [hI.2]
      have hsub : {ω | V 0 ω = step₁} ⊆ {ω | z + periodicTorusMk 2 (V 0 ω) ∈ A} := by
        intro ω (hω : V 0 ω = step₁)
        change z + periodicTorusMk 2 (V 0 ω) ∈ A
        rw [hω]
        exact hz_shift
      calc (2⁻¹ : ℝ≥0∞) ≤ μ₀ {step₁} := by simp [μ₀]
        _ = P {ω | V 0 ω = step₁} := (hV0_prob step₁).symm
        _ ≤ P {ω | z + periodicTorusMk 2 (V 0 ω) ∈ A} := measure_mono hsub
  have hq_pos : 0 < ⨅ z : PeriodicTorus (Fin 3) 2, ∑ m ∈ Finset.Icc 1 (2 * 1),
      P {ω | z + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) m) ∈ A} :=
    lt_of_lt_of_le (by simp) hq_ge
  have hbound := meanDetectionStep_periodicTorus_le_mul_div hx₀_meas hV_meas hV_law hV_ind hx₀V
    hA_meas (by norm_num : 0 < 1) hq_pos
  have hR_le : (⨆ z ∈ A, ∑ r ∈ Finset.range (1 + 1),
      P {ω | z + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) r) ∈ A}) ≤ 2 := by
    refine iSup₂_le fun z _ ↦ ?_
    calc ∑ r ∈ Finset.range (1 + 1),
          P {ω | z + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) r) ∈ A}
        ≤ ∑ _r ∈ Finset.range (1 + 1), (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun _ _ ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      _ = 2 := by norm_num
  have hnum : (2 * ((1 : ℕ) : ℝ≥0∞)) *
      ((⨆ z ∈ A, ∑ r ∈ Finset.range (1 + 1),
          P {ω | z + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) r) ∈ A}) /
        (⨅ z : PeriodicTorus (Fin 3) 2, ∑ m ∈ Finset.Icc 1 (2 * 1),
          P {ω | z + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) m) ∈ A})) ≤ 8 := by
    have hdiv_le : (⨆ z ∈ A, ∑ r ∈ Finset.range (1 + 1),
        P {ω | z + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) r) ∈ A}) /
        (⨅ z : PeriodicTorus (Fin 3) 2, ∑ m ∈ Finset.Icc 1 (2 * 1),
          P {ω | z + periodicTorusMk 2 (additivePath 0 (fun s ↦ V s ω) m) ∈ A}) ≤
        (2 : ℝ≥0∞) / 2⁻¹ :=
      ENNReal.div_le_div hR_le hq_ge
    calc (2 * ((1 : ℕ) : ℝ≥0∞)) * _
        ≤ (2 * ((1 : ℕ) : ℝ≥0∞)) * ((2 : ℝ≥0∞) / 2⁻¹) := by gcongr
      _ = 8 := by rw [ENNReal.div_eq_inv_mul, inv_inv]; norm_num
  exact ⟨Ω, inferInstance, P, inferInstance, x₀, V, A, hx₀_meas, hV_meas, hx₀_law,
    ⟨μ₀, hV_law, hV_ind⟩, hx₀V, hA_meas, ⟨0, h0_mem⟩, hA_ne_univ, hq_pos, hbound.trans hnum⟩

end Witnesses

end ProbabilityTheory

end
