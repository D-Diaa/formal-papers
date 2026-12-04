module

public import PaperLib.Probability.Coupling.BooleFrechet.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp Classical Boole–Fréchet Union and Intersection Bounds

This module establishes the four classical sharp Boole–Fréchet union and intersection identities on
the marginal polytope `PaperLib.ProbabilityTheory.booleFrechetPolytope` and on arbitrary
probability spaces:

1. **Boolean compound representations**:
   `PaperLib.ProbabilityTheory.booleanCompound_filter_exists_true` ($E_\cup \mapsto \bigcup_i A_i$)
   and `PaperLib.ProbabilityTheory.booleanCompound_singleton_const_true`
   ($\{\mathbf{1}\} \mapsto \bigcap_i A_i$).
2. **Exact polytope LP equalities**:
   `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal_union_eq`,
   `PaperLib.ProbabilityTheory.booleFrechetLPVal_union_eq`,
   `PaperLib.ProbabilityTheory.booleFrechetLPVal_inter_eq`,
   `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal_inter_eq` (with empty-index specializations
   and sum-minus-cardinality form), plus one-sided bounds
   `PaperLib.ProbabilityTheory.frechet_union_upper_bound` and
   `PaperLib.ProbabilityTheory.frechet_inter_lower_bound`.
3. **Sharp feasible-set and measure-level Fréchet bounds**:
   `PaperLib.ProbabilityTheory.isLeast_feasibleProbSet_union`,
   `PaperLib.ProbabilityTheory.isGreatest_feasibleProbSet_union`,
   `PaperLib.ProbabilityTheory.isGreatest_feasibleProbSet_inter`,
   `PaperLib.ProbabilityTheory.isLeast_feasibleProbSet_inter`, and their `Measure.real` corollaries
   `PaperLib.ProbabilityTheory.measureReal_iUnion_ge_sup`,
   `PaperLib.ProbabilityTheory.measureReal_iUnion_le_min_sum`,
   `PaperLib.ProbabilityTheory.measureReal_iInter_le_inf`, and
   `PaperLib.ProbabilityTheory.measureReal_iInter_ge_max`, along with a `Fin 2` sharpness witness.

## Main declarations

- `PaperLib.ProbabilityTheory.booleanCompound_filter_exists_true`,
  `PaperLib.ProbabilityTheory.booleanCompound_singleton_const_true`.
- `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal_union_eq`,
  `PaperLib.ProbabilityTheory.booleFrechetLPVal_union_eq`,
  `PaperLib.ProbabilityTheory.booleFrechetLPVal_inter_eq`,
  `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal_inter_eq`,
  `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal_inter_eq_sum_sub`,
  `PaperLib.ProbabilityTheory.frechet_union_upper_bound`,
  `PaperLib.ProbabilityTheory.frechet_inter_lower_bound`.
- `PaperLib.ProbabilityTheory.isLeast_feasibleProbSet_union`,
  `PaperLib.ProbabilityTheory.isGreatest_feasibleProbSet_union`,
  `PaperLib.ProbabilityTheory.isGreatest_feasibleProbSet_inter`,
  `PaperLib.ProbabilityTheory.isLeast_feasibleProbSet_inter`.
- `PaperLib.ProbabilityTheory.measureReal_iUnion_ge_sup`,
  `PaperLib.ProbabilityTheory.measureReal_iUnion_le_min_sum`,
  `PaperLib.ProbabilityTheory.measureReal_iInter_le_inf`,
  `PaperLib.ProbabilityTheory.measureReal_iInter_ge_max`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

section ClassicalFrechetBounds

/-- The Boolean compound of assignments with at least one `true` bit equals $\bigcup_i A_i$. -/
lemma booleanCompound_filter_exists_true {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Set Ω) :
    booleanCompound A
        ((Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true) : Finset (ι → Bool)) :
          Set (ι → Bool)) = ⋃ i, A i := by
  ext ω
  simp only [mem_booleanCompound_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
    true_and, Set.mem_iUnion]
  refine ⟨fun ⟨I, ⟨i, hi⟩, hI⟩ ↦ ⟨i, (hI i).mpr hi⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  classical
  exact ⟨fun j ↦ decide (ω ∈ A j), ⟨i, by simp [hi]⟩, fun j ↦ by simp⟩

/-- The Boolean compound of `{fun _ ↦ true}` equals $\bigcap_{i \in \iota} A_i$. -/
lemma booleanCompound_singleton_const_true {Ω ι : Type*} (A : ι → Set Ω) :
    booleanCompound A ({fun _ : ι ↦ true} : Set (ι → Bool)) = ⋂ i, A i := by
  ext ω; simp [mem_booleanAtom_iff]

private lemma filter_exists_true_eq_erase_false {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true) =
      Finset.univ.erase (fun _ ↦ false) := by
  ext I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨i, hi⟩; refine ⟨fun h0 ↦ ?_, trivial⟩; rw [h0] at hi; simp at hi
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h.1
    exact ⟨i, by cases hIi : I i <;> [exact absurd hIi hi; rfl]⟩

private lemma sum_subset_le_sum_comm_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : (ι → Bool) → ℝ} (h0 : ∀ I, 0 ≤ y I) (s : Finset (ι → Bool))
    (p : (ι → Bool) → ι → Bool) (b : Bool) (hcov : ∀ I ∈ s, ∃ i, p I i = b) :
    ∑ I ∈ s, y I ≤ ∑ i : ι, ∑ I : ι → Bool, if p I i = b then y I else 0 := by
  have hpoint : ∀ I ∈ s, y I ≤ ∑ i : ι, if p I i = b then y I else 0 := by
    intro I hI; obtain ⟨i₀, hi₀⟩ := hcov I hI
    simpa [hi₀] using Finset.single_le_sum (f := fun i ↦ if p I i = b then y I else 0)
      (fun i _ ↦ by by_cases h : p I i = b <;> simp [h, h0 I]) (Finset.mem_univ i₀)
  calc
    ∑ I ∈ s, y I ≤ ∑ I ∈ s, ∑ i : ι, if p I i = b then y I else 0 := Finset.sum_le_sum hpoint
    _ ≤ ∑ I : ι → Bool, ∑ i : ι, if p I i = b then y I else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun I ↦ Finset.sum_nonneg fun i _ ↦ by
          by_cases h : p I i = b <;> simp [h, h0 I]
    _ = ∑ i : ι, ∑ I : ι → Bool, if p I i = b then y I else 0 := Finset.sum_comm

private lemma sum_filter_exists_true_le_of_mem_booleFrechetPolytope {ι : Type*} [Fintype ι]
    [DecidableEq ι] {t : ℝ} {l : ι → ℝ} {y : (ι → Bool) → ℝ}
    (hy : y ∈ booleFrechetPolytope ι t l) :
    ∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true), y I ≤ min t (∑ i, l i) := by
  refine le_min (sum_subset_le_of_mem_booleFrechetPolytope hy _) ?_
  have hmem := mem_booleFrechetPolytope_iff.mp hy
  have hle := sum_subset_le_sum_comm_ite hmem.1
    (Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true)) (fun I i ↦ I i) true
    fun I hI ↦ (Finset.mem_filter.mp hI).2
  refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← Finset.sum_filter, ← marginalIncidence_mulVec_apply]; exact congr_fun hmem.2.2 i

private lemma le_sum_filter_exists_true_of_mem_booleFrechetPolytope {ι : Type*} [Fintype ι]
    [DecidableEq ι] {t : ℝ} {l : ι → ℝ} {y : (ι → Bool) → ℝ}
    (hy : y ∈ booleFrechetPolytope ι t l) (i : ι) :
    l i ≤ ∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ ∃ j, I j = true), y I := by
  have hmem := mem_booleFrechetPolytope_iff.mp hy
  have hi := (congr_fun hmem.2.2 i).symm
  rw [marginalIncidence_mulVec_apply] at hi; rw [hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun I hI ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ I, i, (Finset.mem_filter.mp hI).2⟩)
    (fun I _ _ ↦ hmem.1 I)

private lemma exists_mem_booleFrechetPolytope_of_measure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) {l : ι → ℝ}
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hmarg : ∀ i, t * μ.real (A i) = l i) :
    (fun I ↦ t * booleanAtomDist μ A I) ∈ booleFrechetPolytope ι t l := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  refine mem_booleFrechetPolytope_iff.mpr ⟨fun I ↦ mul_nonneg ht.le (booleanAtomDist_nonneg μ A I),
    ?_, funext fun i ↦ ?_⟩
  · rw [← Finset.mul_sum, (isProbDist_booleanAtomDist μ hA).sum_eq_one, mul_one]
  · rw [marginalIncidence_mulVec_apply, ← Finset.mul_sum, sum_booleanAtomDist_filter_eq μ hA i,
      hmarg i]

private lemma exists_leftAligned_union_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : 0 ≤ t) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ t) (hne : Nonempty ι) :
    ∃ y ∈ booleFrechetPolytope ι t l,
      ∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true), y I =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) l := by
  set M : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) l
  rcases ht.eq_or_lt with rfl | htpos
  · have hM0 : M = 0 := le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hl i).2)
      (by obtain ⟨i₀⟩ := hne; exact (hl i₀).1.trans (Finset.le_sup' l (Finset.mem_univ i₀)))
    refine ⟨0, mem_booleFrechetPolytope_iff.mpr ⟨fun _ ↦ le_rfl,
      Finset.sum_const_zero, funext fun i ↦ by
        rw [marginalIncidence_mulVec_apply]; simp [le_antisymm (hl i).2 (hl i).1]⟩, ?_⟩
    rw [hM0]; exact Finset.sum_const_zero
  · let ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) t)
    let μ : Measure ℝ := (ENNReal.ofReal t)⁻¹ • ν
    have hμ : IsProbabilityMeasure μ := ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
      exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top⟩
    let A : ι → Set ℝ := fun i ↦ Set.Ico 0 (l i)
    have hA : ∀ i, MeasurableSet (A i) := fun _ ↦ measurableSet_Ico
    have hmarg : ∀ i, t * μ.real (A i) = l i := fun i ↦ by
      rw [Measure.real_def, smul_apply, smul_eq_mul, Measure.restrict_apply (hA i),
        Set.inter_eq_left.mpr (Set.Ico_subset_Ico_right (hl i).2), Real.volume_Ico, sub_zero,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal htpos.le,
        ENNReal.toReal_ofReal (hl i).1, ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
    refine ⟨fun I ↦ t * booleanAtomDist μ A I,
      exists_mem_booleFrechetPolytope_of_measure μ htpos hA hmarg, ?_⟩
    rw [← Finset.mul_sum, ← measureReal_booleanCompound_eq_sum μ hA,
      booleanCompound_filter_exists_true]
    have hiUnion : (⋃ i, A i) = Set.Ico 0 M := by
      ext x; simp only [Set.mem_iUnion, A, Set.mem_Ico]
      refine ⟨fun ⟨i, hx0, hxi⟩ ↦ ⟨hx0, hxi.trans_le (Finset.le_sup' l (Finset.mem_univ i))⟩, ?_⟩
      rintro ⟨hx0, hxM⟩
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr hne) l
      exact ⟨i₀, hx0, hi₀.symm ▸ hxM⟩
    have hM_bounds : 0 ≤ M ∧ M ≤ t := by
      obtain ⟨i₀⟩ := hne
      exact ⟨(hl i₀).1.trans (Finset.le_sup' l (Finset.mem_univ i₀)),
        Finset.sup'_le _ _ fun i _ ↦ (hl i).2⟩
    rw [hiUnion, Measure.real_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr (Set.Ico_subset_Ico_right hM_bounds.2), Real.volume_Ico, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal htpos.le,
      ENNReal.toReal_ofReal hM_bounds.1, ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]

private lemma exists_modular_union_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : 0 ≤ t) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ t) :
    ∃ y ∈ booleFrechetPolytope ι t l,
      ∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true), y I = min t (∑ i, l i) := by
  rcases le_or_gt (∑ i, l i) t with hsum_le | hsum_gt
  · let unitW : ι → ι → Bool := fun i j ↦ decide (j = i)
    let y : (ι → Bool) → ℝ := fun I ↦
      if I = (fun _ ↦ false) then t - ∑ i, l i
      else ∑ i : ι, if I = unitW i then l i else 0
    have h0_ne : ∀ i : ι, unitW i ≠ (fun _ : ι ↦ false) := fun i h ↦ by
      have hi := congr_fun h i; simp [unitW] at hi
    have hinj : ∀ i₁ i₂ : ι, unitW i₁ = unitW i₂ → i₁ = i₂ := fun i₁ i₂ h ↦ by
      have h1 := congr_fun h i₁; simpa [unitW] using h1.symm
    have hy_mem : y ∈ booleFrechetPolytope ι t l := by
      refine mem_booleFrechetPolytope_iff.mpr ⟨fun I ↦ ?_, ?_, funext fun i ↦ ?_⟩
      · dsimp [y]; split_ifs
        · linarith
        · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact (hl i).1; exact le_rfl]
      · have hsplit : ∑ I : ι → Bool, y I = y (fun _ ↦ false) +
            ∑ I ∈ Finset.univ.erase (fun _ ↦ false), y I :=
          (Finset.add_sum_erase Finset.univ y (Finset.mem_univ _)).symm
        have herase : ∑ I ∈ Finset.univ.erase (fun _ ↦ false), y I = ∑ i, l i := by
          calc ∑ I ∈ Finset.univ.erase (fun _ ↦ false), y I
              = ∑ I ∈ Finset.univ.erase (fun _ ↦ false),
                  ∑ i : ι, if I = unitW i then l i else 0 :=
                Finset.sum_congr rfl fun I hI ↦ by simp [y, (Finset.mem_erase.mp hI).1]
            _ = ∑ i : ι, ∑ I ∈ Finset.univ.erase (fun _ ↦ false),
                  if I = unitW i then l i else 0 := Finset.sum_comm
            _ = ∑ i : ι, l i := Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.sum_ite_eq',
                  ite_eq_left (Finset.mem_erase.mpr ⟨h0_ne i, Finset.mem_univ _⟩)]
        rw [hsplit, herase]; simp [y]
      · rw [marginalIncidence_mulVec_apply, Finset.sum_filter]
        have hsingle : ∀ I : ι → Bool, (if I i = true then y I else 0) =
            if I = unitW i then l i else 0 := fun I ↦ by
          by_cases hI0 : I = (fun _ ↦ false)
          · subst hI0
            have hne' : (fun _ : ι ↦ false) ≠ unitW i := (h0_ne i).symm
            simp [hne']
          · by_cases hIi : I = unitW i
            · subst hIi
              have htrue : unitW i i = true := by simp [unitW]
              simp only [htrue, ↓reduceIte, y, hI0]
              have hcongr : (∑ x : ι, if unitW i = unitW x then l x else 0) =
                  ∑ x : ι, if x = i then l x else 0 :=
                Finset.sum_congr rfl fun x _ ↦ by
                  by_cases hxi : x = i
                  · subst hxi; simp
                  · have hne : unitW i ≠ unitW x := fun h ↦ hxi (hinj i x h).symm
                    simp [hxi, hne]
              rw [hcongr, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
            · simp only [hIi, ↓reduceIte]; split_ifs with htrue
              · simp only [y, hI0, ↓reduceIte]
                refine Finset.sum_eq_zero fun b _ ↦ ?_
                split_ifs with hIb
                · subst hIb; simp only [unitW, decide_eq_true_eq] at htrue
                  subst htrue; exact absurd rfl hIi
                · rfl
              · rfl
        simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine ⟨y, hy_mem, ?_⟩
    rw [min_eq_right hsum_le, filter_exists_true_eq_erase_false]
    have htot := (mem_booleFrechetPolytope_iff.mp hy_mem).2.1
    have hsplit := (Finset.add_sum_erase Finset.univ y (Finset.mem_univ (fun _ ↦ false))).symm
    simp only [y, ↓reduceIte] at hsplit; linarith
  · have htpos : 0 < t := by
      by_contra hnt; push Not at hnt
      have hsum0 : ∑ i : ι, l i ≤ 0 := Finset.sum_nonpos fun i _ ↦ (hl i).2.trans hnt
      linarith
    let n := Fintype.card ι
    let e := (Fintype.equivFin ι).symm
    let pref : ℕ → ℝ := fun k ↦ ∑ j : Fin n, if j.1 < k then l (e j) else 0
    have hpref_zero : pref 0 = 0 := by simp [pref]
    have hpref_succ : ∀ k (hk : k < n), pref (k + 1) = pref k + l (e ⟨k, hk⟩) := fun k hk ↦ by
      have hdiff : ∀ j : Fin n, (if j.1 < k + 1 then l (e j) else 0) =
          (if j.1 < k then l (e j) else 0) + (if j = ⟨k, hk⟩ then l (e j) else 0) := fun j ↦ by
        by_cases hj : j = ⟨k, hk⟩
        · subst hj; simp
        · have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
          simp [hj, show (j.1 < k + 1 ↔ j.1 < k) by omega]
      calc pref (k + 1)
          = ∑ j : Fin n, ((if j.1 < k then l (e j) else 0) +
              (if j = ⟨k, hk⟩ then l (e j) else 0)) :=
            Finset.sum_congr rfl fun j _ ↦ hdiff j
        _ = pref k + ∑ j : Fin n, if j = ⟨k, hk⟩ then l (e j) else 0 := Finset.sum_add_distrib
        _ = pref k + l (e ⟨k, hk⟩) := by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    have hpref_n : pref n = ∑ i, l i := by
      have h1 : pref n = ∑ j : Fin n, l (e j) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
      rw [h1]; exact Equiv.sum_comp e l
    let ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) t)
    let μ : Measure ℝ := (ENNReal.ofReal t)⁻¹ • ν
    have hμ : IsProbabilityMeasure μ := ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
      exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top⟩
    let a : ι → ℝ := fun i ↦
      let k := (Fintype.equivFin ι i).1
      pref k - t * (⌊pref k / t⌋ : ℝ)
    have ha_bounds : ∀ i, 0 ≤ a i ∧ a i < t := fun i ↦ by
      dsimp [a]
      set x := pref (Fintype.equivFin ι i).1
      have h1 : (⌊x / t⌋ : ℝ) ≤ x / t := Int.floor_le (x / t)
      have h2 : x / t < (⌊x / t⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / t)
      rw [le_div_iff₀ htpos] at h1; rw [div_lt_iff₀ htpos] at h2
      exact ⟨by linarith, by linarith⟩
    let J : ι → Set ℝ := fun i ↦
      if a i + l i ≤ t then Set.Ico (a i) (a i + l i)
      else Set.Ico (a i) t ∪ Set.Ico 0 (a i + l i - t)
    have hJ_meas : ∀ i, MeasurableSet (J i) := fun i ↦ by
      dsimp [J]; split_ifs <;>
        [exact measurableSet_Ico; exact measurableSet_Ico.union measurableSet_Ico]
    have hJ_sub : ∀ i, J i ⊆ Set.Ico 0 t := fun i x hx ↦ by
      have hai := ha_bounds i; have hli := hl i
      dsimp [J] at hx; split_ifs at hx with hle
      · exact ⟨hai.1.trans hx.1, hx.2.trans_le hle⟩
      · rcases hx with hx | hx
        · exact ⟨hai.1.trans hx.1, hx.2⟩
        · exact ⟨hx.1, hx.2.trans_le (by linarith)⟩
    have hmarg : ∀ i, t * μ.real (J i) = l i := fun i ↦ by
      have hai := ha_bounds i; have hli := hl i
      have hvol : ν (J i) = ENNReal.ofReal (l i) := by
        rw [Measure.restrict_apply (hJ_meas i), Set.inter_eq_left.mpr (hJ_sub i)]
        dsimp [J]; split_ifs with hle
        · rw [Real.volume_Ico]; ring_nf
        · have hdisj : Disjoint (Set.Ico (a i) t) (Set.Ico 0 (a i + l i - t)) := by
            rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.1, hx2.2, hli.2]
          rw [measure_union hdisj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico, sub_zero,
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
      rw [Measure.real_def, smul_apply, smul_eq_mul, hvol, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal htpos.le, ENNReal.toReal_ofReal hli.1,
        ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
    refine ⟨fun I ↦ t * booleanAtomDist μ J I,
      exists_mem_booleFrechetPolytope_of_measure μ htpos hJ_meas hmarg, ?_⟩
    rw [min_eq_left hsum_gt.le, ← Finset.mul_sum, ← measureReal_booleanCompound_eq_sum μ hJ_meas,
      booleanCompound_filter_exists_true]
    have hcov : Set.Ico (0 : ℝ) t ⊆ ⋃ i, J i := by
      intro x hx
      have hex : ∃ k ≤ n, x < pref k := ⟨n, le_rfl, hx.2.trans (hpref_n.symm ▸ hsum_gt)⟩
      classical
      set kStar := Nat.find hex
      have hk_spec : kStar ≤ n ∧ x < pref kStar := Nat.find_spec hex
      have hk_pos : 0 < kStar := by
        by_contra hk0; have hk0' : kStar = 0 := by omega
        have hlt := hk_spec.2; rw [hk0', hpref_zero] at hlt; linarith [hx.1]
      let k₀ := kStar - 1
      have hk₀_lt : k₀ < n := by omega
      have hpref_k₀_le : pref k₀ ≤ x := by
        by_contra hgt; push Not at hgt
        exact Nat.find_min hex (show k₀ < kStar by omega) ⟨by omega, hgt⟩
      have hpref_k₀_nonneg : 0 ≤ pref k₀ :=
        Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact (hl _).1; exact le_rfl]
      let i₀ : ι := e ⟨k₀, hk₀_lt⟩
      have he_i₀ : Fintype.equivFin ι i₀ = ⟨k₀, hk₀_lt⟩ := Equiv.apply_symm_apply _ _
      have ha_i₀ : a i₀ = pref k₀ := by
        dsimp [a]; rw [he_i₀]; dsimp
        have hfl0 : ⌊pref k₀ / t⌋ = 0 := Int.floor_eq_iff.mpr
          ⟨by simpa using div_nonneg hpref_k₀_nonneg htpos.le,
            by simpa using (div_lt_one htpos).mpr (hpref_k₀_le.trans_lt hx.2)⟩
        rw [hfl0]; simp
      have hlt_next : x < pref k₀ + l i₀ := by
        have h1 := hk_spec.2
        rwa [show kStar = k₀ + 1 by omega, hpref_succ k₀ hk₀_lt] at h1
      refine Set.mem_iUnion.mpr ⟨i₀, ?_⟩
      dsimp [J]; split_ifs with hle
      · rw [ha_i₀]; exact ⟨hpref_k₀_le, hlt_next⟩
      · exact Or.inl ⟨ha_i₀ ▸ hpref_k₀_le, hx.2⟩
    have hmeas_cov : μ.real (⋃ i, J i) = 1 := by
      have hinter : (⋃ i, J i) ∩ Set.Ico 0 t = Set.Ico 0 t := Set.inter_eq_right.mpr hcov
      rw [Measure.real_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply (MeasurableSet.iUnion hJ_meas), hinter, Real.volume_Ico, sub_zero,
        ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_one]
    rw [hmeas_cov, mul_one]

/-- **Exact Boole–Fréchet union lower LP equality** (nonempty index set): when `0 ≤ t` and
`∀ i, 0 ≤ l i ∧ l i ≤ t`, $\underline{\Phi}(t, l; E_\cup) = \max_{i \in \iota} l_i$. -/
theorem booleFrechetLowerLPVal_union_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : 0 ≤ t) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ t) (hne : Nonempty ι) :
    booleFrechetLowerLPVal t l (Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true)) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) l := by
  let E := Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true)
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := exists_leftAligned_union_eq ht hl hne
  refine le_antisymm ((booleFrechetLowerLPVal_le_sum hy₀ E).trans_eq hy₀_eq) ?_
  rcases isLeast_booleFrechetLowerLPVal ⟨y₀, hy₀⟩ E with ⟨⟨y₁, hy₁, hy₁_eq⟩, -⟩
  dsimp only at hy₁_eq; rw [← hy₁_eq]
  exact Finset.sup'_le _ _ fun i _ ↦ le_sum_filter_exists_true_of_mem_booleFrechetPolytope hy₁ i

/-- **Exact Boole–Fréchet union lower LP equality** (empty index set): `0`. -/
theorem booleFrechetLowerLPVal_union_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (t : ℝ) (l : ι → ℝ) :
    booleFrechetLowerLPVal t l (Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true)) = 0 := by
  have hemp : Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true) = ∅ := by
    ext I; simp [IsEmpty.exists_iff]
  rw [hemp, booleFrechetLowerLPVal_empty]

/-- **Exact Boole–Fréchet union upper LP equality**: when `0 ≤ t` and `∀ i, 0 ≤ l i ∧ l i ≤ t`,
$\Phi(t, l; E_\cup) = \min(t, \sum_{i \in \iota} l_i)$. -/
theorem booleFrechetLPVal_union_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : 0 ≤ t) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ t) :
    booleFrechetLPVal t l (Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true)) =
      min t (∑ i, l i) := by
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := exists_modular_union_eq ht hl
  refine le_antisymm ?_ (hy₀_eq ▸ le_booleFrechetLPVal hy₀ _)
  rw [booleFrechetLPVal_def]
  exact csSup_le ⟨_, y₀, hy₀, rfl⟩ fun _ ⟨y, hy, hEq⟩ ↦
    hEq ▸ sum_filter_exists_true_le_of_mem_booleFrechetPolytope hy

/-- **Exact Boole–Fréchet union upper LP equality** (empty index set): `0`. -/
theorem booleFrechetLPVal_union_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    {t : ℝ} (ht : 0 ≤ t) (l : ι → ℝ) :
    booleFrechetLPVal t l (Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true)) = 0 := by
  rw [booleFrechetLPVal_union_eq ht fun i ↦ isEmptyElim i]; simp [min_eq_right ht]

/-- **Boole–Fréchet union upper bound**: for `0 ≤ t` and `∀ i, 0 ≤ l i`, the LP optimum on
`E = Finset.univ.filter (fun I ↦ ∃ i, I i = true)` is at most `min t (∑ i, l i)`. -/
theorem frechet_union_upper_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : 0 ≤ t) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) :
    booleFrechetLPVal t l (Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true)) ≤
      min t (∑ i, l i) := by
  let E : Finset (ι → Bool) := Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true)
  rcases ((fun y ↦ ∑ I ∈ E, y I) '' booleFrechetPolytope ι t l).eq_empty_or_nonempty
    with hne | hne
  · rw [booleFrechetLPVal_def, hne, Real.sSup_empty]
    exact le_min ht (Finset.sum_nonneg fun i _ ↦ hl i)
  · rw [booleFrechetLPVal_def]; refine csSup_le hne ?_; rintro _ ⟨y, hy, rfl⟩
    exact sum_filter_exists_true_le_of_mem_booleFrechetPolytope hy

private lemma complWord_mem_booleFrechetPolytope_iff {ι : Type*} [Fintype ι]
    {t : ℝ} {l : ι → ℝ} (y : (ι → Bool) → ℝ) :
    (fun I ↦ y (fun i ↦ !I i)) ∈ booleFrechetPolytope ι t (fun i ↦ t - l i) ↔
      y ∈ booleFrechetPolytope ι t l := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun I i ↦ !I i
      invFun := fun I i ↦ !I i
      left_inv := fun I ↦ by ext i; simp
      right_inv := fun I ↦ by ext i; simp }
  have hsum : (∑ I : ι → Bool, y (e I)) = ∑ I : ι → Bool, y I := Equiv.sum_comp e y
  have hrow : ∀ (z : (ι → Bool) → ℝ) (htot : ∑ I, z I = t) (i : ι),
      (∑ I : ι → Bool, if (!I i) = true then z I else 0) =
        t - ∑ I : ι → Bool, if I i = true then z I else 0 := fun z htot i ↦ by
    have hpart : (∑ I : ι → Bool, if I i = true then z I else 0) +
        (∑ I : ι → Bool, if (!I i) = true then z I else 0) = t := by
      rw [← Finset.sum_add_distrib, ← htot]
      exact Finset.sum_congr rfl fun I _ ↦ by cases I i <;> simp
    linarith
  have hbij : ∀ i : ι, (∑ I : ι → Bool, if I i = true then y (fun j ↦ !I j) else 0) =
      ∑ J : ι → Bool, if (!J i) = true then y J else 0 := fun i ↦ by
    have h1 := Equiv.sum_comp e fun J ↦ if (!J i) = true then y J else 0
    exact (Finset.sum_congr rfl fun I _ ↦ by simp [e]).trans h1
  simp only [mem_booleFrechetPolytope_iff]
  constructor
  · rintro ⟨h0, htot, hmul⟩
    have htot' : ∑ I, y I = t := hsum ▸ htot
    refine ⟨fun I ↦ by simpa [e] using h0 (e I), htot', funext fun i ↦ ?_⟩
    have hi := congr_fun hmul i
    rw [marginalIncidence_mulVec_apply, Finset.sum_filter] at hi ⊢
    rw [hbij i, hrow y htot' i] at hi; linarith
  · rintro ⟨h0, htot, hmul⟩
    refine ⟨fun I ↦ h0 _, hsum.trans htot, funext fun i ↦ ?_⟩
    have hi := congr_fun hmul i
    rw [marginalIncidence_mulVec_apply, Finset.sum_filter] at hi ⊢
    rw [hbij i, hrow y htot i, hi]

private lemma inter_eq_sub_union_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} {l : ι → ℝ} {y : (ι → Bool) → ℝ} (hy : y ∈ booleFrechetPolytope ι t l) :
    y (fun _ ↦ true) = t - ∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true),
      y (fun i ↦ !I i) := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun I i ↦ !I i
      invFun := fun I i ↦ !I i
      left_inv := fun I ↦ by ext i; simp
      right_inv := fun I ↦ by ext i; simp }
  have htot : ∑ I, y (e I) = t :=
    (Equiv.sum_comp e y).trans (mem_booleFrechetPolytope_iff.mp hy).2.1
  have hsplit := (Finset.add_sum_erase Finset.univ (fun I ↦ y (e I))
    (Finset.mem_univ (fun _ ↦ false))).symm
  have he0 : y (e (fun _ ↦ false)) = y (fun _ ↦ true) := by congr 1
  rw [filter_exists_true_eq_erase_false]
  change y (fun _ ↦ true) = t - ∑ I ∈ Finset.univ.erase (fun _ ↦ false), y (e I)
  linarith

/-- **Exact Boole–Fréchet intersection upper LP equality** (nonempty index set): when `0 ≤ t` and
`∀ i, 0 ≤ l i ∧ l i ≤ t`, $\Phi(t, l; \{\mathbf{1}\}) = \min_{i \in \iota} l_i$. -/
theorem booleFrechetLPVal_inter_eq {ι : Type*} [Fintype ι]
    {t : ℝ} (ht : 0 ≤ t) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ t) (hne : Nonempty ι) :
    booleFrechetLPVal t l {fun _ ↦ true} =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) l := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  have hl_bar : ∀ i, 0 ≤ t - l i ∧ t - l i ≤ t :=
    fun i ↦ ⟨by linarith [(hl i).2], by linarith [(hl i).1]⟩
  obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_leftAligned_union_eq ht hl_bar hne
  let y₀ : (ι → Bool) → ℝ := fun I ↦ z₀ (fun i ↦ !I i)
  have hy₀ : y₀ ∈ booleFrechetPolytope ι t l := by
    have hz₀' : (fun I ↦ y₀ (fun i ↦ !I i)) ∈ booleFrechetPolytope ι t (fun i ↦ t - l i) := by
      simpa [y₀] using hz₀
    exact (complWord_mem_booleFrechetPolytope_iff y₀).mp hz₀'
  have hsup_inf : t - Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) (fun i ↦ t - l i) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) l := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have h := Finset.le_sup' (fun j ↦ t - l j) (Finset.mem_univ i); linarith
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr hne)
        (fun j ↦ t - l j)
      have h := Finset.inf'_le l (Finset.mem_univ i₀); linarith
  refine le_antisymm ?_ ?_
  · rw [booleFrechetLPVal_def]; refine csSup_le ⟨_, y₀, hy₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; simp only [Finset.sum_singleton]
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    have hi := (congr_fun (mem_booleFrechetPolytope_iff.mp hy).2.2 i).symm
    rw [marginalIncidence_mulVec_apply] at hi; rw [hi]
    exact Finset.single_le_sum (fun I _ ↦ (mem_booleFrechetPolytope_iff.mp hy).1 I)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  · have hy₀_val : ∑ I ∈ ({fun _ ↦ true} : Finset (ι → Bool)), y₀ I =
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) l := by
      rw [Finset.sum_singleton, inter_eq_sub_union_compl hy₀]
      have hz₀_sum : (∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true),
          y₀ (fun i ↦ !I i)) =
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) (fun i ↦ t - l i) := by
        simpa [y₀] using hz₀_eq
      rw [hz₀_sum, hsup_inf]
    exact hy₀_val ▸ le_booleFrechetLPVal hy₀ _

/-- **Exact Boole–Fréchet intersection upper LP equality** (empty index set): `t`. -/
theorem booleFrechetLPVal_inter_eq_t {ι : Type*} [Fintype ι] [IsEmpty ι]
    {t : ℝ} (ht : 0 ≤ t) (l : ι → ℝ) :
    booleFrechetLPVal t l {fun _ ↦ true} = t := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  have huniv : ({fun _ : ι ↦ true} : Finset (ι → Bool)) = Finset.univ := by
    ext I
    simp only [Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact funext fun i ↦ isEmptyElim i
  rw [huniv]
  exact booleFrechetLPVal_univ (nonempty_booleFrechetPolytope_of_le ht fun i ↦ isEmptyElim i)

/-- **Exact Boole–Fréchet intersection lower LP equality**: when `0 ≤ t` and
`∀ i, 0 ≤ l i ∧ l i ≤ t`,
$\underline{\Phi}(t, l; \{\mathbf{1}\}) = \max(0, t - \sum_i (t - l_i))$. -/
theorem booleFrechetLowerLPVal_inter_eq {ι : Type*} [Fintype ι]
    {t : ℝ} (ht : 0 ≤ t) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ t) :
    booleFrechetLowerLPVal t l {fun _ ↦ true} = max 0 (t - ∑ i, (t - l i)) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  have hl_bar : ∀ i, 0 ≤ t - l i ∧ t - l i ≤ t :=
    fun i ↦ ⟨by linarith [(hl i).2], by linarith [(hl i).1]⟩
  obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_modular_union_eq ht hl_bar
  let y₀ : (ι → Bool) → ℝ := fun I ↦ z₀ (fun i ↦ !I i)
  have hy₀ : y₀ ∈ booleFrechetPolytope ι t l := by
    have hz₀' : (fun I ↦ y₀ (fun i ↦ !I i)) ∈ booleFrechetPolytope ι t (fun i ↦ t - l i) := by
      simpa [y₀] using hz₀
    exact (complWord_mem_booleFrechetPolytope_iff y₀).mp hz₀'
  have hy₀_val : ∑ I ∈ ({fun _ ↦ true} : Finset (ι → Bool)), y₀ I =
      max 0 (t - ∑ i, (t - l i)) := by
    rw [Finset.sum_singleton, inter_eq_sub_union_compl hy₀]
    have hz₀_sum : (∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true),
        y₀ (fun i ↦ !I i)) = min t (∑ i, (t - l i)) := by simpa [y₀] using hz₀_eq
    rw [hz₀_sum]
    rcases le_total t (∑ i, (t - l i)) with hle | hle
    · rw [min_eq_left hle, sub_self, max_eq_left (by linarith)]
    · rw [min_eq_right hle, max_eq_right (by linarith)]
  refine le_antisymm ((booleFrechetLowerLPVal_le_sum hy₀ _).trans_eq hy₀_val) ?_
  rcases isLeast_booleFrechetLowerLPVal ⟨y₀, hy₀⟩ {fun _ ↦ true} with ⟨⟨y₁, hy₁, hy₁_eq⟩, -⟩
  dsimp only at hy₁_eq; rw [← hy₁_eq, Finset.sum_singleton]
  have hmem := mem_booleFrechetPolytope_iff.mp hy₁
  refine max_le (hmem.1 _) ?_
  have h1 := inter_eq_sub_union_compl hy₁
  have hy₁_bar : (fun I ↦ y₁ (fun i ↦ !I i)) ∈ booleFrechetPolytope ι t (fun i ↦ t - l i) :=
    (complWord_mem_booleFrechetPolytope_iff y₁).mpr hy₁
  have h2 := (sum_filter_exists_true_le_of_mem_booleFrechetPolytope hy₁_bar).trans
    (min_le_right t _)
  linarith

/-- Equivalent `∑ l_i - (|ι| - 1) t` form of `booleFrechetLowerLPVal_inter_eq`. -/
theorem booleFrechetLowerLPVal_inter_eq_sum_sub {ι : Type*} [Fintype ι]
    {t : ℝ} (ht : 0 ≤ t) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ t) :
    booleFrechetLowerLPVal t l {fun _ ↦ true} =
      max 0 ((∑ i, l i) - ((Fintype.card ι : ℝ) - 1) * t) := by
  rw [booleFrechetLowerLPVal_inter_eq ht hl]
  congr 1; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Exact Boole–Fréchet intersection lower LP equality** (empty index set): `t`. -/
theorem booleFrechetLowerLPVal_inter_eq_t {ι : Type*} [Fintype ι] [IsEmpty ι]
    {t : ℝ} (ht : 0 ≤ t) (l : ι → ℝ) :
    booleFrechetLowerLPVal t l {fun _ ↦ true} = t := by
  rw [booleFrechetLowerLPVal_inter_eq ht fun i ↦ isEmptyElim i]; simp [max_eq_right ht]

/-- **Boole–Fréchet intersection lower bound**: for $y \in \mathcal{P}_{\mathrm{BF}}(\iota, t, l)$,
$\max(0, t - \sum_i (t - l_i)) \le y(\mathbf{true})$. -/
theorem frechet_inter_lower_bound {ι : Type*} [Fintype ι] {t : ℝ} {l : ι → ℝ}
    {y : (ι → Bool) → ℝ} (hy : y ∈ booleFrechetPolytope ι t l) :
    max 0 (t - ∑ i, (t - l i)) ≤ y (fun _ ↦ true) := by
  rcases (nonempty_booleFrechetPolytope_iff t l).mp ⟨y, hy⟩ with ⟨ht, hl⟩
  have hle := booleFrechetLowerLPVal_le_sum hy {fun _ ↦ true}
  rw [booleFrechetLowerLPVal_inter_eq ht hl, Finset.sum_singleton] at hle
  exact hle

/-- **Sharp feasible lower union bound**: when `∀ i, p i ∈ [0, 1]` and `Nonempty ι`,
`max_i p_i` is the least element of `feasibleProbSet.{u} ι p E_∪`. -/
theorem isLeast_feasibleProbSet_union.{u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hne : Nonempty ι) :
    IsLeast (feasibleProbSet.{u} ι p
        (Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true)))
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) p) := by
  rw [← booleFrechetLowerLPVal_union_eq zero_le_one hp hne]
  exact isLeast_feasibleProbSet_booleFrechetLowerLPVal hp _

/-- **Sharp feasible upper union bound**: when `∀ i, p i ∈ [0, 1]`, `min 1 (∑ i, p i)` is the
greatest element of `feasibleProbSet.{u} ι p E_∪`. -/
theorem isGreatest_feasibleProbSet_union.{u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    IsGreatest (feasibleProbSet.{u} ι p
        (Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true)))
      (min 1 (∑ i, p i)) := by
  rw [← booleFrechetLPVal_union_eq zero_le_one hp]
  exact isGreatest_feasibleProbSet_booleFrechetLPVal hp _

/-- **Sharp feasible upper intersection bound**: when `∀ i, p i ∈ [0, 1]` and `Nonempty ι`,
`min_i p_i` is the greatest element of `feasibleProbSet.{u} ι p {fun _ ↦ true}`. -/
theorem isGreatest_feasibleProbSet_inter.{u} {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hne : Nonempty ι) :
    IsGreatest (feasibleProbSet.{u} ι p {fun _ ↦ true})
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) p) := by
  rw [← booleFrechetLPVal_inter_eq zero_le_one hp hne]
  exact isGreatest_feasibleProbSet_booleFrechetLPVal hp _

/-- **Sharp feasible lower intersection bound**: when `∀ i, p i ∈ [0, 1]`,
`max 0 (1 - ∑ i, (1 - p i))` is the least element of `feasibleProbSet.{u} ι p {fun _ ↦ true}`. -/
theorem isLeast_feasibleProbSet_inter.{u} {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    IsLeast (feasibleProbSet.{u} ι p {fun _ ↦ true}) (max 0 (1 - ∑ i, (1 - p i))) := by
  rw [← booleFrechetLowerLPVal_inter_eq zero_le_one hp]
  exact isLeast_feasibleProbSet_booleFrechetLowerLPVal hp _

/-- Any feasible probability of the union event lies below `min 1 (∑ i, p i)`. -/
theorem feasibleProbSet_union_upper_bound.{u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} {r : ℝ}
    (hr : r ∈ feasibleProbSet.{u} ι p
      (Finset.univ.filter (fun I : ι → Bool ↦ ∃ i, I i = true))) : r ≤ min 1 (∑ i, p i) := by
  rw [feasibleProbSet_eq_image_booleFrechetPolytope] at hr; rcases hr with ⟨y, hy, rfl⟩
  exact sum_filter_exists_true_le_of_mem_booleFrechetPolytope hy

/-- Any feasible probability of `{fun _ ↦ true}` is at least `max 0 (1 - ∑ i, (1 - p i))`. -/
theorem feasibleProbSet_inter_lower_bound.{u} {ι : Type*} [Fintype ι] {p : ι → ℝ} {r : ℝ}
    (hr : r ∈ feasibleProbSet.{u} ι p {fun _ ↦ true}) : max 0 (1 - ∑ i, (1 - p i)) ≤ r := by
  rw [feasibleProbSet_eq_image_booleFrechetPolytope] at hr; rcases hr with ⟨y, hy, rfl⟩
  simpa using frechet_inter_lower_bound hy

/-- Measure-level Boole–Fréchet union lower bound:
$\max_i \mu_{\mathbb{R}}(A_i) \le \mu_{\mathbb{R}}(\bigcup_i A_i)$. -/
theorem measureReal_iUnion_ge_sup {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hne : Nonempty ι) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) (fun i ↦ μ.real (A i)) ≤
      μ.real (⋃ i, A i) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  rw [← booleanCompound_filter_exists_true A]
  exact (isLeast_feasibleProbSet_union (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) hne).2
    (mem_feasibleProbSet_iff.mpr ⟨Ω, inferInstance, μ, inferInstance, A, hA, fun _ ↦ rfl, rfl⟩)

/-- Measure-level Boole–Fréchet union upper bound:
$\mu_{\mathbb{R}}(\bigcup_i A_i) \le \min(1, \sum_i \mu_{\mathbb{R}}(A_i))$. -/
theorem measureReal_iUnion_le_min_sum {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    μ.real (⋃ i, A i) ≤ min 1 (∑ i, μ.real (A i)) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  rw [← booleanCompound_filter_exists_true A, measureReal_booleanCompound_eq_sum μ hA]
  exact sum_filter_exists_true_le_of_mem_booleFrechetPolytope
    (booleanAtomDist_mem_booleFrechetPolytope μ hA)

/-- Measure-level Boole–Fréchet intersection upper bound:
$\mu_{\mathbb{R}}(\bigcap_i A_i) \le \min_i \mu_{\mathbb{R}}(A_i)$. -/
theorem measureReal_iInter_le_inf {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hne : Nonempty ι) :
    μ.real (⋂ i, A i) ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) (fun i ↦ μ.real (A i)) := by
  rw [← booleanCompound_singleton_const_true A,
    show ({fun _ : ι ↦ true} : Set (ι → Bool)) =
      (({fun _ ↦ true} : Finset (ι → Bool)) : Set (ι → Bool)) by simp]
  exact (isGreatest_feasibleProbSet_inter (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) hne).2
    (mem_feasibleProbSet_iff.mpr ⟨Ω, inferInstance, μ, inferInstance, A, hA, fun _ ↦ rfl, rfl⟩)

/-- Measure-level Boole–Fréchet intersection lower bound:
$\max(0, 1 - \sum_i (1 - \mu_{\mathbb{R}}(A_i))) \le \mu_{\mathbb{R}}(\bigcap_i A_i)$. -/
theorem measureReal_iInter_ge_max {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    max 0 (1 - ∑ i, (1 - μ.real (A i))) ≤ μ.real (⋂ i, A i) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  rw [← booleanCompound_singleton_const_true A,
    show ({fun _ : ι ↦ true} : Set (ι → Bool)) =
      (({fun _ ↦ true} : Finset (ι → Bool)) : Set (ι → Bool)) by simp,
    measureReal_booleanCompound_eq_sum μ hA]
  simpa using frechet_inter_lower_bound (booleanAtomDist_mem_booleFrechetPolytope μ hA)

/-- Concrete `Fin 2` witness on marginals `p = ![2 / 5, 4 / 5]`: all four classical Fréchet union
and intersection bounds take distinct interior values (`4 / 5`, `1`, `1 / 5`, `2 / 5`) and are
attained on `feasibleProbSet.{0}`. -/
private theorem fin_two_frechet_bounds_witness :
    let p : Fin 2 → ℝ := ![2 / 5, 4 / 5]
    IsLeast (feasibleProbSet.{0} (Fin 2) p
      (Finset.univ.filter (fun I : Fin 2 → Bool ↦ ∃ i, I i = true))) (4 / 5) ∧
    IsGreatest (feasibleProbSet.{0} (Fin 2) p
      (Finset.univ.filter (fun I : Fin 2 → Bool ↦ ∃ i, I i = true))) 1 ∧
    IsLeast (feasibleProbSet.{0} (Fin 2) p {fun _ ↦ true}) (1 / 5) ∧
    IsGreatest (feasibleProbSet.{0} (Fin 2) p {fun _ ↦ true}) (2 / 5) := by
  intro p
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [p]
  have hne : Nonempty (Fin 2) := ⟨0⟩
  have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) p = 4 / 5 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [p]) ?_
    exact (by norm_num [p] : (4 / 5 : ℝ) ≤ p 1).trans (Finset.le_sup' p (Finset.mem_univ 1))
  have hmin_sum : min 1 (∑ i, p i) = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  have hmax_inter : max 0 (1 - ∑ i, (1 - p i)) = 1 / 5 := by rw [Fin.sum_univ_two]; norm_num [p]
  have hinf : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) p = 2 / 5 := by
    refine le_antisymm ((Finset.inf'_le p (Finset.mem_univ 0)).trans_eq (by norm_num [p])) ?_
    exact Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [p]
  have h1 := isLeast_feasibleProbSet_union.{0} hp hne
  rw [hsup] at h1
  have h2 := isGreatest_feasibleProbSet_union.{0} hp
  rw [hmin_sum] at h2
  have h3 := isLeast_feasibleProbSet_inter.{0} hp
  rw [hmax_inter] at h3
  have h4 := isGreatest_feasibleProbSet_inter.{0} hp hne
  rw [hinf] at h4
  exact ⟨h1, h2, h3, h4⟩

end ClassicalFrechetBounds

end PaperLib.ProbabilityTheory
