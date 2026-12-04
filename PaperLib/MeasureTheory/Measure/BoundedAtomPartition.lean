/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Measure.Real
import PaperLib.MeasureTheory.Measure.Atomless
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

/-!
# Measurable Partitions of Probability Spaces under Bounded Point Masses

This module develops quantitative measurable subset attainment in `[γ / 2, γ]` and multi-way
measurable partitioning of probability spaces on countably separated measurable spaces under
uniform upper bounds on singleton masses, together with a mixed atomic–diffuse witness and the
Dirac sharpness counterexample at the threshold `γ = 1 / (M - 1)`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `MeasureTheory.exists_measurableSet_measureReal_mem_Icc_of_le`: given a probability measure `P`
  on a countably separated measurable space with `P.real {z} ≤ γ ≤ 1` for all `z`, there exists a
  measurable set `C` with `γ / 2 ≤ P.real C ≤ γ`.
* `MeasureTheory.exists_measurable_partition_measureReal_ge_of_le`: under
  `P.real {z} ≤ γ < 1 / (M - 1)` for `M ≥ 2`, the space admits a measurable `M`-way partition whose
  pieces each have `P`-mass at least `min (1 / (2 * M - 1)) (1 - (M - 1) * γ)`.
* `MeasureTheory.exists_lebesgue_dirac_mixture_partition_witness`: concrete mixed atomic–diffuse
  3-way partition witness on `ℝ` with piece masses at least `1 / 5`.
* `MeasureTheory.exists_dirac_not_partitionable_witness`: Dirac sharpness counterexample at
  `γ = 1 = 1 / (2 - 1)` showing the strict bound `γ < 1 / (M - 1)` cannot be relaxed.

## References

* W. Sierpiński (1922), *Sur les fonctions d'ensemble additives et continues*, Fundamenta
  Mathematicae **3**, 240–246, `doi:10.4064/fm-3-1-240-246`.
* D. H. Fremlin (2010), *Measure Theory, Vol. 2: Broad Foundations*, Torres Fremlin, Colchester,
  ISBN `0-9538129-2-8`.
* V. I. Bogachev (2007), *Measure Theory*, Springer-Verlag, Berlin,
  `doi:10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.
* P. R. Halmos (1950), *Measure Theory*, Springer-Verlag New York,
  `doi:10.1007/978-1-4684-9440-2`, ISBN `978-1-4684-9440-2`.

## Tags

measure theory, probability measure, atomic decomposition, Sierpinski theorem, measurable partition
-/

public section

noncomputable section

open Function MeasurableSpace Set
open scoped ENNReal

namespace MeasureTheory

section BoundedAtomPartition

private lemma isAtomless_diffusePart {Z : Type*} [MeasurableSpace Z] [CountablySeparated Z]
    (P : Measure Z) [IsFiniteMeasure P] : IsAtomless P.diffusePart := by
  have : MeasurableSingletonClass Z :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  rw [isAtomless_iff_forall_not_isAtom]
  intro A hA_atom
  have hApos := hA_atom.pos
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Z
  obtain ⟨y, hy⟩ := hf_meas.aemeasurable.exists_ae_eq_const_restrict_of_atom
    (measure_ne_top P.diffusePart A) hA_atom
  have hdiff : P.diffusePart (A \ (f ⁻¹' {y})) = 0 := by
    rw [Set.sdiff_eq, Set.inter_comm,
      ← Measure.restrict_apply (hf_meas (measurableSet_singleton y)).compl]
    exact ae_iff.mp hy
  have hinter : P.diffusePart (A ∩ (f ⁻¹' {y})) = 0 :=
    Set.Subsingleton.measure_zero
      (fun _ ha _ hb ↦ hf_inj (ha.2.trans hb.2.symm) : (A ∩ (f ⁻¹' {y})).Subsingleton)
      P.diffusePart
  have hle : P.diffusePart A ≤
      P.diffusePart (A \ (f ⁻¹' {y})) + P.diffusePart (A ∩ (f ⁻¹' {y})) := by
    refine (measure_mono fun z hz ↦ ?_).trans (measure_union_le _ _)
    by_cases hzy : f z = y
    · exact Or.inr ⟨hz, hzy⟩
    · exact Or.inl ⟨hz, hzy⟩
  rw [hdiff, hinter, add_zero] at hle
  exact hApos.not_ge hle

private lemma exists_sublist_sum_mem_Icc {α : Type*} (w : α → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ l : List α, (∀ z ∈ l, 0 ≤ w z ∧ w z ≤ γ / 2) → γ / 2 ≤ (l.map w).sum →
      ∃ p : List α, p.Sublist l ∧ γ / 2 ≤ (p.map w).sum ∧ (p.map w).sum ≤ γ
  | [], _, hsum => by
      simp only [List.map_nil, List.sum_nil] at hsum
      linarith
  | z :: zs, hw, hsum => by
      by_cases hzs : γ / 2 ≤ (zs.map w).sum
      · obtain ⟨p, hp, hp1, hp2⟩ := exists_sublist_sum_mem_Icc w hγ zs
          (fun u hu ↦ hw u (List.mem_cons_of_mem z hu)) hzs
        exact ⟨p, hp.trans ((List.Sublist.refl zs).cons z), hp1, hp2⟩
      · push Not at hzs
        have hz_le := (hw z (List.mem_cons_self ..)).2
        refine ⟨z :: zs, List.Sublist.refl _, hsum, ?_⟩
        simp only [List.map_cons, List.sum_cons] at hsum ⊢
        linarith

/-- **Bounded-atom subset attainment**: for a probability measure $P$ on a countably separated
measurable space with $P(\{z\}) \le \gamma \le 1$ for every $z$, there exists a measurable set $C$
satisfying $\gamma / 2 \le P(C) \le \gamma$. -/
theorem exists_measurableSet_measureReal_mem_Icc_of_le
    {Z : Type*} [MeasurableSpace Z] [CountablySeparated Z]
    (P : Measure Z) [IsProbabilityMeasure P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hP : ∀ z : Z, P.real {z} ≤ γ) :
    ∃ C : Set Z, MeasurableSet C ∧ γ / 2 ≤ P.real C ∧ P.real C ≤ γ := by
  classical
  -- Step 1: Handle `γ = 0` and decompose `P` into atomic and diffuse parts.
  have : MeasurableSingletonClass Z :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  have : IsAtomless P.diffusePart := isAtomless_diffusePart P
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · exact ⟨∅, MeasurableSet.empty, by simp, by simp⟩
  have hreal_add (s : Set Z) : P.real s = P.atomicPart.real s + P.diffusePart.real s := by
    conv_lhs => rw [← Measure.atomicPart_add_diffusePart P]
    exact measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)
  have huniv_sum : P.atomicPart.real Set.univ + P.diffusePart.real Set.univ = 1 := by
    rw [← hreal_add Set.univ, probReal_univ]
  rcases le_or_gt (1 - γ / 2) (P.diffusePart.real Set.univ) with hdiff_ge | hdiff_lt
  · -- Step 2: Large diffuse mass; choose a subset of mass `1 - γ / 2` and take its complement
    -- together with the positive singletons to attain `P(C) = γ / 2`.
    have hle_univ : ENNReal.ofReal (1 - γ / 2) ≤ P.diffusePart Set.univ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P.diffusePart Set.univ)]
      exact ENNReal.ofReal_le_ofReal hdiff_ge
    obtain ⟨C', hC'_meas, -, hC'_eq⟩ :=
      IsAtomless.exists_subset_measure_eq MeasurableSet.univ hle_univ
    let C : Set Z := C'ᶜ ∪ P.positiveSingletons
    have hC_meas : MeasurableSet C :=
      hC'_meas.compl.union (Measure.measurableSet_positiveSingletons P)
    have hdiff_C_enn : P.diffusePart C = P.diffusePart C'ᶜ := by
      refine le_antisymm ?_ (measure_mono subset_union_left)
      calc
        P.diffusePart C ≤ P.diffusePart C'ᶜ + P.diffusePart P.positiveSingletons :=
          measure_union_le _ _
        _ = P.diffusePart C'ᶜ := by simp [TauCeti.diffusePart_apply_positiveSingletons]
    have hdiff_C : P.diffusePart.real C = P.diffusePart.real C'ᶜ := by
      simp only [Measure.real_def, hdiff_C_enn]
    have hdiff_compl : P.diffusePart.real C'ᶜ = P.diffusePart.real Set.univ - (1 - γ / 2) := by
      rw [measureReal_compl hC'_meas]
      simp only [Measure.real_def, hC'_eq, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - γ / 2)]
    have hatom_C : P.atomicPart.real C = P.atomicPart.real Set.univ := by
      have hcompl0 : P.atomicPart Cᶜ = 0 :=
        measure_mono_null (compl_subset_compl.mpr subset_union_right)
          (Measure.atomicPart_apply_compl P)
      have heq : P.atomicPart C = P.atomicPart Set.univ := by
        rw [← measure_add_measure_compl hC_meas, hcompl0, add_zero]
      simp [Measure.real_def, heq]
    have hPC : P.real C = γ / 2 := by
      rw [hreal_add C, hatom_C, hdiff_C, hdiff_compl]
      linarith
    exact ⟨C, hC_meas, by linarith, by linarith⟩
  · -- Step 3: Large atomic mass; extract a finite set of atoms summing above `γ / 2` and sort
    -- descending to either pick one heavy singleton or take a prefix in `[γ / 2, γ]`.
    have hatom_gt : γ / 2 < P.atomicPart.real Set.univ := by linarith
    have hatom_enn : ENNReal.ofReal (γ / 2) < P.atomicPart Set.univ :=
      (ENNReal.ofReal_lt_iff_lt_toReal (half_pos hγ_pos).le
        (measure_ne_top P.atomicPart Set.univ)).mpr hatom_gt
    rw [Measure.atomicPart_eq_sum_dirac P, Measure.sum_apply _ MeasurableSet.univ] at hatom_enn
    have hsum_dirac : (∑' x : P.positiveSingletons,
        (P {(x : Z)} • Measure.dirac (x : Z)) Set.univ) =
        ∑' x : P.positiveSingletons, P {(x : Z)} :=
      tsum_congr fun x ↦ by simp [Measure.dirac_apply' _ MeasurableSet.univ]
    rw [hsum_dirac, tsum_eq_iSup_sum, lt_iSup_iff] at hatom_enn
    obtain ⟨s, hs_gt⟩ := hatom_enn
    let F : Finset Z := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF_sum : γ / 2 < ∑ z ∈ F, P.real {z} := by
      have hF_enn : ENNReal.ofReal (γ / 2) < ∑ z ∈ F, P {z} := by
        simpa [F, Finset.sum_map] using hs_gt
      have hF_eq : ∑ z ∈ F, P {z} = ENNReal.ofReal (∑ z ∈ F, P.real {z}) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P {z})]
      rw [hF_eq] at hF_enn
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hγ_pos).le).mp hF_enn
    let l : List Z := F.toList.mergeSort (fun x y ↦ decide (P.real {y} ≤ P.real {x}))
    have hl_perm : l.Perm F.toList := List.mergeSort_perm _ _
    have hl_nodup : l.Nodup := hl_perm.nodup_iff.mpr F.nodup_toList
    have hl_sum : γ / 2 < (l.map (fun z ↦ P.real {z})).sum := by
      rw [(hl_perm.map _).sum_eq, ← List.sum_toFinset _ F.nodup_toList, Finset.toList_toFinset]
      exact hF_sum
    have hl_pair : l.Pairwise (fun x y ↦ P.real {y} ≤ P.real {x}) := by
      have h := List.pairwise_mergeSort
        (le := fun x y : Z ↦ decide (P.real {y} ≤ P.real {x}))
        (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
        (fun a b ↦ by
          rcases le_total (P.real {b}) (P.real {a}) with h | h <;> simp [h])
        F.toList
      exact h.imp fun hab ↦ of_decide_eq_true hab
    cases h_eq : l with
    | nil =>
        rw [h_eq] at hl_sum
        simp only [List.map_nil, List.sum_nil] at hl_sum
        linarith
    | cons x₀ xs =>
        by_cases hx₀ : γ / 2 ≤ P.real {x₀}
        · exact ⟨{x₀}, measurableSet_singleton x₀, hx₀, hP x₀⟩
        · push Not at hx₀
          rw [h_eq] at hl_pair hl_sum hl_nodup
          have hw_le : ∀ z ∈ x₀ :: xs, 0 ≤ P.real {z} ∧ P.real {z} ≤ γ / 2 := by
            intro z hz
            refine ⟨measureReal_nonneg, ?_⟩
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact hx₀.le
            · exact ((List.pairwise_cons.mp hl_pair).1 z hmem).trans hx₀.le
          obtain ⟨p, hp_sub, hp_ge, hp_le⟩ :=
            exists_sublist_sum_mem_Icc (fun z ↦ P.real {z}) hγ_pos (x₀ :: xs) hw_le hl_sum.le
          have hp_nodup : p.Nodup := hl_nodup.sublist hp_sub
          refine ⟨(p.toFinset : Set Z), p.toFinset.measurableSet, ?_, ?_⟩
          · rw [← sum_measureReal_singleton (μ := P) p.toFinset, List.sum_toFinset _ hp_nodup]
            exact hp_ge
          · rw [← sum_measureReal_singleton (μ := P) p.toFinset, List.sum_toFinset _ hp_nodup]
            exact hp_le

private lemma partition_step_algebra {M' : ℕ} (hM' : 2 ≤ M') {γ t r : ℝ}
    (hγ : γ < 1 / (((M' + 1 : ℕ) : ℝ) - 1))
    (ht_def : t = max γ (2 / (2 * ((M' + 1 : ℕ) : ℝ) - 1)))
    (hr_ge : 1 - t ≤ r) :
    let M : ℕ := M' + 1
    0 < r ∧
    t / r < 1 / ((M' : ℝ) - 1) ∧
    min (1 / (2 * (M : ℝ) - 1)) (1 - ((M : ℝ) - 1) * γ) ≤
      r * min (1 / (2 * (M' : ℝ) - 1)) (1 - ((M' : ℝ) - 1) * (t / r)) := by
  intro M
  have hM'_ge : (2 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'
  have hM_cast : (M : ℝ) = (M' : ℝ) + 1 := by simp [M]
  have hM_sub : (M : ℝ) - 1 = (M' : ℝ) := by linarith
  have h2M_pos : 0 < 2 * (M : ℝ) - 1 := by linarith
  have h2M'_pos : 0 < 2 * (M' : ℝ) - 1 := by linarith
  have hM'_sub_pos : 0 < (M' : ℝ) - 1 := by linarith
  -- Step 1: Bound `t < 1 / (M - 1) ≤ 1`, giving `0 < r` and `t / r < 1 / (M' - 1)`.
  have ht_lt : t < 1 / ((M : ℝ) - 1) := by
    rw [ht_def, max_lt_iff]
    refine ⟨hγ, ?_⟩
    rw [div_lt_div_iff₀ h2M_pos (by linarith)]
    linarith
  have ht_lt_one : t < 1 :=
    ht_lt.trans_le (div_le_one_of_le₀ (by linarith) (by linarith))
  have hr_pos : 0 < r := by linarith
  refine ⟨hr_pos, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hr_pos hM'_sub_pos]
    have ht_mul : t * ((M : ℝ) - 1) < 1 := (lt_div_iff₀ (by linarith)).mp ht_lt
    nlinarith
  · -- Step 2: Pull `r > 0` inside `min` and compare against the two branches of `t`.
    have hcancel : r * (1 - ((M' : ℝ) - 1) * (t / r)) = r - ((M' : ℝ) - 1) * t := by
      field_simp [hr_pos.ne']
    rw [mul_min_of_nonneg _ _ hr_pos.le, hcancel]
    rcases le_total γ (2 / (2 * (M : ℝ) - 1)) with hγ_le | hγ_ge
    · have ht_val : t = 2 / (2 * (M : ℝ) - 1) := ht_def.trans (max_eq_right hγ_le)
      refine le_min ?_ ?_
      · have h1 : 1 / (2 * (M : ℝ) - 1) ≤ (1 - t) * (1 / (2 * (M' : ℝ) - 1)) := by
          rw [ht_val]
          field_simp [h2M_pos.ne', h2M'_pos.ne']
          linarith
        exact (min_le_left _ _).trans
          (h1.trans (mul_le_mul_of_nonneg_right hr_ge (by positivity)))
      · have h2 : 1 / (2 * (M : ℝ) - 1) ≤ (1 - t) - ((M' : ℝ) - 1) * t := by
          rw [ht_val]
          dsimp only [M] at h2M_pos ⊢
          push_cast at h2M_pos ⊢
          field_simp [h2M_pos.ne']
          linarith
        exact (min_le_left _ _).trans (by linarith)
    · have ht_val : t = γ := ht_def.trans (max_eq_left hγ_ge)
      have h2γ : 2 ≤ γ * (2 * (M : ℝ) - 1) := (div_le_iff₀ h2M_pos).mp hγ_ge
      refine le_min ?_ ?_
      · have h1 : 1 - ((M : ℝ) - 1) * γ ≤ (1 - t) * (1 / (2 * (M' : ℝ) - 1)) := by
          rw [ht_val, mul_one_div, le_div_iff₀ h2M'_pos]
          have hid : (1 - γ) - (1 - ((M : ℝ) - 1) * γ) * (2 * (M' : ℝ) - 1) =
              ((M' : ℝ) - 1) * (γ * (2 * (M : ℝ) - 1) - 2) := by
            rw [hM_sub, hM_cast]
            ring
          nlinarith
        exact (min_le_right _ _).trans
          (h1.trans (mul_le_mul_of_nonneg_right hr_ge (by positivity)))
      · have h2 : 1 - ((M : ℝ) - 1) * γ ≤ (1 - t) - ((M' : ℝ) - 1) * t := by
          rw [ht_val, hM_sub]
          linarith
        exact (min_le_right _ _).trans (by linarith)

private lemma exists_partition_head
    {Z : Type*} [MeasurableSpace Z] [CountablySeparated Z]
    (P : Measure Z) [IsProbabilityMeasure P]
    {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1 / ((M : ℝ) - 1))
    (hP : ∀ z : Z, P.real {z} ≤ γ) :
    let t : ℝ := max γ (2 / (2 * (M : ℝ) - 1))
    ∃ C₀ : Set Z,
      MeasurableSet C₀ ∧
      1 / (2 * (M : ℝ) - 1) ≤ P.real C₀ ∧
      P.real C₀ ≤ t ∧
      P.real C₀ᶜ = 1 - P.real C₀ := by
  intro t
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have ht0 : 0 ≤ t := le_max_of_le_left hγ0
  have ht1 : t ≤ 1 := by
    refine max_le ?_ ?_
    · exact hγ.le.trans (div_le_one_of_le₀ (by linarith) (by linarith))
    · exact div_le_one_of_le₀ (by linarith) (by linarith)
  obtain ⟨C₀, hC₀_meas, hC₀_ge, hC₀_le⟩ :=
    exists_measurableSet_measureReal_mem_Icc_of_le P ht0 ht1
      (fun z ↦ (hP z).trans (le_max_left _ _))
  have hcompl_real : P.real C₀ᶜ = 1 - P.real C₀ := by
    rw [measureReal_compl hC₀_meas, probReal_univ]
  have hC₀_lb : 1 / (2 * (M : ℝ) - 1) ≤ P.real C₀ := by
    have hle : 2 / (2 * (M : ℝ) - 1) ≤ t := le_max_right _ _
    have hdiv : 1 / (2 * (M : ℝ) - 1) = (2 / (2 * (M : ℝ) - 1)) / 2 := by ring
    linarith
  exact ⟨C₀, hC₀_meas, hC₀_lb, hC₀_le, hcompl_real⟩

/-- **Multi-way measurable partition under bounded point masses**: for $M \ge 2$ and a
probability measure $P$ on a countably separated measurable space satisfying
$P(\{z\}) \le \gamma < 1 / (M - 1)$ for all $z$, there exists a measurable $M$-way partition
$(C_m)_{m < M}$ of the space with $P(C_m) \ge \min(1 / (2M - 1),\, 1 - (M - 1)\gamma)$ for each
$m$. -/
theorem exists_measurable_partition_measureReal_ge_of_le
    {Z : Type*} [MeasurableSpace Z] [CountablySeparated Z]
    (P : Measure Z) [IsProbabilityMeasure P]
    {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1 / ((M : ℝ) - 1))
    (hP : ∀ z : Z, P.real {z} ≤ γ) :
    ∃ C : Fin M → Set Z,
      (∀ m, MeasurableSet (C m)) ∧
      Pairwise (Disjoint on C) ∧
      (⋃ m, C m) = Set.univ ∧
      ∀ m, min (1 / (2 * (M : ℝ) - 1)) (1 - ((M : ℝ) - 1) * γ) ≤ P.real (C m) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
  clear hM
  induction k generalizing P γ with
  | zero =>
      obtain ⟨C₀, hC₀_meas, hC₀_lb, hC₀_le, hcompl_real⟩ :=
        exists_partition_head P (by decide : 2 ≤ 0 + 2) hγ0 hγ hP
      let C : Fin (0 + 2) → Set Z := fun m ↦ if m = 0 then C₀ else C₀ᶜ
      refine ⟨C, ?_, ?_, ?_, ?_⟩
      · intro m
        fin_cases m <;> simp [C, hC₀_meas, hC₀_meas.compl]
      · intro i j hij
        simp only [Function.onFun]
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · simpa [C] using disjoint_compl_right
        · simpa [C] using disjoint_compl_left
        · exact (hij rfl).elim
      · ext x
        simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hx : x ∈ C₀
        · exact ⟨0, by simp [C, hx]⟩
        · exact ⟨1, by simp [C, hx]⟩
      · intro m
        fin_cases m
        · exact (min_le_left _ _).trans hC₀_lb
        · simp only [C, Fin.mk_one, one_ne_zero, ↓reduceIte]
          rw [hcompl_real]
          rcases le_total γ (2 / (2 * ((0 + 2 : ℕ) : ℝ) - 1)) with hle | hge
          · rw [max_eq_right hle] at hC₀_le
            refine (min_le_left _ _).trans ?_
            norm_num at hC₀_le ⊢
            linarith
          · rw [max_eq_left hge] at hC₀_le
            refine (min_le_right _ _).trans ?_
            norm_num at hC₀_le ⊢
            linarith
  | succ k ih =>
      -- Step 1: Extract the first piece `C₀` of mass in `[1 / (2M - 1), t]`.
      let M' : ℕ := k + 2
      have hM' : 2 ≤ M' := by omega
      let t : ℝ := max γ (2 / (2 * ((M' + 1 : ℕ) : ℝ) - 1))
      obtain ⟨C₀, hC₀_meas, hC₀_lb, hC₀_le, hcompl_real⟩ :=
        exists_partition_head P (by omega : 2 ≤ k + 2 + 1) hγ0 hγ hP
      have ht0 : 0 ≤ t := le_max_of_le_left hγ0
      obtain ⟨hcompl_pos, hγ'_lt, h_step_lb⟩ :=
        partition_step_algebra hM' hγ rfl (by linarith : 1 - t ≤ P.real C₀ᶜ)
      -- Step 2: Condition `P` on `C₀ᶜ` with rescaled bound `γ' = t / P(C₀ᶜ) < 1 / (M' - 1)`.
      have hcompl_ne0 : P C₀ᶜ ≠ 0 := by
        intro h0
        simp [Measure.real_def, h0] at hcompl_pos
      let P' : Measure Z := (P C₀ᶜ)⁻¹ • P.restrict C₀ᶜ
      have hP'_prob : IsProbabilityMeasure P' :=
        ⟨by simp [P', ENNReal.inv_mul_cancel hcompl_ne0 (measure_ne_top P C₀ᶜ)]⟩
      have hP'_real (s : Set Z) : P'.real s = P.real (s ∩ C₀ᶜ) / P.real C₀ᶜ := by
        simp only [Measure.real_def, P', smul_apply, smul_eq_mul,
          Measure.restrict_apply' hC₀_meas.compl, ENNReal.toReal_mul, ENNReal.toReal_inv,
          div_eq_inv_mul]
      let γ' : ℝ := t / P.real C₀ᶜ
      have hγ'0 : 0 ≤ γ' := div_nonneg ht0 hcompl_pos.le
      have hP' : ∀ z : Z, P'.real {z} ≤ γ' := fun z ↦ by
        rw [hP'_real]
        refine div_le_div_of_nonneg_right ?_ hcompl_pos.le
        exact (measureReal_mono inter_subset_left (measure_ne_top P {z})).trans
          ((hP z).trans (le_max_left _ _))
      obtain ⟨C', hC'_meas, hC'_disj, hC'_univ, hC'_ge⟩ := ih P' hγ'0 hP' hγ'_lt
      -- Step 3: Prepend `C₀` to the restricted `M'`-way partition of `C₀ᶜ`.
      refine ⟨Fin.cons C₀ (fun j ↦ C' j ∩ C₀ᶜ), ?_, ?_, ?_, ?_⟩
      · intro m
        refine Fin.cases hC₀_meas (fun j ↦ (hC'_meas j).inter hC₀_meas.compl) m
      · intro i j hij
        simp only [Function.onFun]
        revert hij
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · intro hij
          exact (hij rfl).elim
        · intro _
          simpa using disjoint_compl_right.mono_right inter_subset_right
        · intro _
          simpa using disjoint_compl_left.mono_left inter_subset_right
        · intro hij
          have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
          simpa using (hC'_disj hij').mono inter_subset_left inter_subset_left
      · ext x
        simp only [mem_iUnion, mem_univ, iff_true]
        rw [Fin.exists_fin_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        by_cases hx : x ∈ C₀
        · exact Or.inl hx
        · obtain ⟨j, hj⟩ := mem_iUnion.mp (hC'_univ.symm ▸ mem_univ x)
          exact Or.inr ⟨j, hj, hx⟩
      · intro m
        refine Fin.cases ?_ (fun j ↦ ?_) m
        · exact (min_le_left _ _).trans hC₀_lb
        · simp only [Fin.cons_succ]
          have heq : P.real (C' j ∩ C₀ᶜ) = P.real C₀ᶜ * P'.real (C' j) := by
            rw [hP'_real (C' j), mul_div_cancel₀ _ hcompl_pos.ne']
          rw [heq]
          exact h_step_lb.trans (mul_le_mul_of_nonneg_left (hC'_ge j) hcompl_pos.le)

end BoundedAtomPartition

section Witnesses

/-- Concrete mixed atomic–diffuse partition witness on $\mathbb{R}$: the probability mixture
$P = \frac{1}{2}\,\mathrm{vol}|_{[0,1]} + \frac{1}{2}\,\mathrm{uniformOn}\{0, 1\}$ has
point masses at most $1 / 4 < 1 / (3 - 1)$ and admits a measurable $3$-way partition of $\mathbb{R}$
whose pieces each have $P$-measure at least $1 / 5$. -/
theorem exists_lebesgue_dirac_mixture_partition_witness :
    ∃ C : Fin 3 → Set ℝ,
      (∀ m, MeasurableSet (C m)) ∧
      Pairwise (Disjoint on C) ∧
      (⋃ m, C m) = Set.univ ∧
      ∀ m, (1 / 5 : ℝ) ≤
        ((1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1) +
          (1 / 2 : ℝ≥0∞) • ProbabilityTheory.uniformOn ({0, 1} : Set ℝ)).real (C m) := by
  let S₀ : Finset ℝ := {0, 1}
  have hS₀_coe : (S₀ : Set ℝ) = ({0, 1} : Set ℝ) := by simp [S₀]
  have hS₀_card : S₀.card = 2 := by
    rw [Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)]
  let P : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1) +
      (1 / 2 : ℝ≥0∞) • ProbabilityTheory.uniformOn ({0, 1} : Set ℝ)
  have hvol_univ : volume.restrict (Set.Icc (0 : ℝ) 1) Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hunif_univ : ProbabilityTheory.uniformOn ({0, 1} : Set ℝ) Set.univ = 1 :=
    ProbabilityTheory.uniformOn_eq_one_of (by simp) (by simp) (subset_univ _)
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, smul_eq_mul, hvol_univ, hunif_univ, mul_one,
      ENNReal.add_halves]
  have hP_le : ∀ z : ℝ, P.real {z} ≤ (1 / 4 : ℝ) := by
    intro z
    have hunif_z : ProbabilityTheory.uniformOn ({0, 1} : Set ℝ) {z} ≤ 1 / 2 := by
      rw [← hS₀_coe]
      have hsing : ({z} : Set ℝ) = (({z} : Finset ℝ) : Set ℝ) := by simp
      rw [hsing, ProbabilityTheory.uniformOn_apply_finset, hS₀_card]
      have hcard_le : (S₀ ∩ {z}).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton z)
      have hcast : ((S₀ ∩ {z}).card : ℝ≥0∞) ≤ 1 := by exact_mod_cast hcard_le
      calc
        ((S₀ ∩ {z}).card : ℝ≥0∞) / (2 : ℝ≥0∞) ≤ 1 / (2 : ℝ≥0∞) := by gcongr
        _ = 1 / 2 := by norm_num
    have hPz : P {z} ≤ (1 / 4 : ℝ≥0∞) := by
      simp only [P, add_apply, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_singleton z),
        measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero, zero_add]
      calc
        (1 / 2 : ℝ≥0∞) * ProbabilityTheory.uniformOn ({0, 1} : Set ℝ) {z}
          ≤ (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by gcongr
        _ = (1 / 4 : ℝ≥0∞) := by
          rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
    simpa [Measure.real_def] using ENNReal.toReal_mono (by norm_num) hPz
  obtain ⟨C, hC_meas, hC_disj, hC_union, hC_ge⟩ :=
    exists_measurable_partition_measureReal_ge_of_le P (by omega : 2 ≤ 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / ((3 : ℝ) - 1)) hP_le
  refine ⟨C, hC_meas, hC_disj, hC_union, fun m ↦ ?_⟩
  have hmin : min (1 / (2 * ((3 : ℕ) : ℝ) - 1)) (1 - (((3 : ℕ) : ℝ) - 1) * (1 / 4)) =
      (1 / 5 : ℝ) := by norm_num
  exact hmin ▸ hC_ge m

/-- Sharpness witness for the point-mass threshold $\gamma < 1 / (M - 1)$: the Dirac probability
measure $\delta_0$ on $\mathbb{R}$ satisfies $\delta_0(\{z\}) \le 1 = 1 / (2 - 1)$ for all $z$,
yet admits no measurable $2$-way partition of $\mathbb{R}$ in which both pieces have positive
$\delta_0$-measure (and in particular no $2$-way partition with mass at least $1 / (2 \cdot 2 - 1)$
on both pieces). -/
theorem exists_dirac_not_partitionable_witness :
    (∀ z : ℝ, (Measure.dirac (0 : ℝ)).real {z} ≤ 1) ∧
    ∀ c : ℝ, 0 < c →
      ¬ ∃ C : Fin 2 → Set ℝ,
        (∀ m, MeasurableSet (C m)) ∧
        Pairwise (Disjoint on C) ∧
        (⋃ m, C m) = Set.univ ∧
        ∀ m, c ≤ (Measure.dirac (0 : ℝ)).real (C m) := by
  refine ⟨fun z ↦ ?_, fun c hc ⟨C, _, hdisj, hunion, hge⟩ ↦ ?_⟩
  · by_cases hz : (0 : ℝ) ∈ ({z} : Set ℝ)
    · simp [Measure.real_def, Measure.dirac_apply_of_mem hz]
    · simp [Measure.real_def, Measure.dirac_apply', Set.indicator_of_notMem hz]
  · obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (hunion.symm ▸ mem_univ (0 : ℝ))
    let m₁ : Fin 2 := if m₀ = 0 then 1 else 0
    have hne : m₀ ≠ m₁ := by
      fin_cases m₀ <;> simp [m₁]
    have hnot : (0 : ℝ) ∉ C m₁ := Set.disjoint_left.mp (hdisj hne) hm₀
    have hzero : (Measure.dirac (0 : ℝ)).real (C m₁) = 0 := by
      simp [Measure.real_def, Set.indicator_of_notMem hnot]
    linarith [hge m₁]

end Witnesses

end MeasureTheory

end
