module

public import PaperLib.MeasureTheory.Capacity.BasicProbAssignment
public import PaperLib.MeasureTheory.Capacity.ChoquetComonotone
public import PaperLib.MeasureTheory.Capacity.ChoquetIntegral
public import PaperLib.MeasureTheory.Capacity.SetCapacity
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Integral

import PaperLib.MeasureTheory.Capacity.ChoquetSubmodular.ChoquetCoreSchmeidler
import PaperLib.MeasureTheory.Integral.Choquet.Basic
import PaperLib.MeasureTheory.Integral.Choquet.Subadditivity

/-!
# Two-Alternating Capacities, Asymmetric Choquet Integral, Schmeidler Characterization, and Core

This module develops finite real-valued capacities on measurable spaces (`v : Set Ω → ℝ` with
`v ∅ = 0` and monotonicity on measurable sets), conjugate duality between submodular (2-alternating)
and supermodular (2-monotone) capacities, Schmeidler's representation theorem for monotone
comonotonically additive functionals, the Choquet–Schmeidler subadditivity and superadditivity
equivalences, additive core attainment and supremum/infimum representations over bounded charges,
and Dempster–Shafer belief/plausibility duality under standard Lean axioms.

## Main declarations

All public declarations below live in `PaperLib.MeasureTheory.SetCapacity`:

- `isMonotoneCapacity_of_boundedCharge`, `isMonotoneCapacity_conjugate`,
  `isSubmodularCapacity_conjugate_iff`, `isSupermodular_conjugate_iff`: capacity monotonicity for
  nonnegative bounded charges and conjugate duality between submodularity and supermodularity.
- `choquetIntegral_indicator_add_indicator`: exact Choquet integral of
  `A.indicator 1 + B.indicator 1` as `v (A ∪ B) + v (A ∩ B)`.
- `schmeidler_comonotonicAdditive_representation`: Schmeidler's characterization of monotone
  comonotonically additive functionals on bounded measurable functions.
- `choquetIntegral_subadditive_iff_isSubmodularCapacity`,
  `choquetIntegral_superadditive_iff_isSupermodular`: Choquet–Schmeidler subadditivity and
  superadditivity equivalences.
- `additiveCore`, `mem_additiveCore_iff`, `lowerAdditiveCore`, `mem_lowerAdditiveCore_iff`,
  `mem_lowerAdditiveCore_iff_mem_additiveCore_conjugate`,
  `integral_le_choquetIntegral_of_mem_additiveCore`,
  `choquetIntegral_le_integral_of_mem_lowerAdditiveCore`,
  `exists_mem_additiveCore_integral_eq_choquetIntegral`, `choquetIntegral_eq_sSup_additiveCore`,
  `exists_mem_lowerAdditiveCore_integral_eq_choquetIntegral`,
  `choquetIntegral_eq_sInf_lowerAdditiveCore`: unnormalized upper and lower additive cores,
  core duality, attainment, and envelope representations.
- `isSupermodular_of_isBeliefFunction`, `isSubmodularCapacity_conjugate_of_isBeliefFunction`,
  `choquetIntegral_conjugate_eq_sSup_additiveCore`,
  `choquetIntegral_belief_eq_sInf_lowerAdditiveCore`, `fin3ExampleMass`, `fin3ExampleMass_apply`,
  `isBasicProbAssignment_fin3ExampleMass`, `isBeliefFunction_fin3ExampleBelief`,
  `fin3ExampleBelief_nonadditive_separation`,
  `exists_isSupermodularCapacity_not_isBeliefFunction_fin3`: Dempster–Shafer belief/plausibility
  duality, concrete finite separation witness on `Fin 3`, and strict inclusion sharpness on `Fin 3`.

## References

- D. Schmeidler, *Integral Representation Without Additivity*, Proc. Amer. Math. Soc. **97**
  (1986), 255–261, `doi:10.1090/s0002-9939-1986-0835875-8`.
- D. Schmeidler, *Subjective Probability and Expected Utility without Additivity*, Econometrica
  **57** (1989), 571–587, `doi:10.2307/1911053`.
- L. S. Shapley, *Cores of convex games*, Internat. J. Game Theory **1** (1971), 11–26,
  `doi:10.1007/bf01753431`.
- D. Denneberg, *Non-Additive Measure and Integral*, Kluwer Academic Publishers, 1994,
  `doi:10.1007/978-94-017-2434-0`.
- G. Shafer, *A Mathematical Theory of Evidence*, Princeton University Press, 1976,
  `doi:10.2307/j.ctv10vm1qb`.
- A. Chateauneuf and J.-Y. Jaffray, *Some characterizations of lower probabilities and other
  monotone capacities through the use of Möbius inversion*, Math. Social Sci. **17** (1989),
  263–283, `doi:10.1016/0165-4896(89)90056-5`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace PaperLib.MeasureTheory.SetCapacity

open _root_.MeasureTheory (BoundedBorelMap IsBasicProbAssignment
  IsBeliefFunction IsComonotoneOn IsFinitelyAdditive IsMonotoneCapacity
  IsSubmodularCapacity SimpleFunc abs_choquetIntegral_sub_le beliefOfMass beliefOfMass_def
  choquetIntegral choquetIntegral_add_const choquetIntegral_add_le
  choquetIntegral_add_of_comonotone choquetIntegral_const choquetIntegral_def
  choquetIntegral_eq_integral_of_nonneg choquetIntegral_indicator_one choquetIntegral_mono
  choquetIntegral_neg choquetIntegral_smul_of_nonneg choquetIntegral_zero
  isBasicProbAssignment_iff isChoquetIntegrable_of_bdd isComonotoneOn_iff_mul_nonneg
  integral_add integral_const_mul le_choquetIntegral_add_of_isSupermodular
  setIntegral_congr_fun setIntegral_const setIntegral_indicator volume)

/-! ### 1. Monotone, Submodular, and Supermodular Capacity Helpers -/

section Capacities

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma le_univ_of_isMonotoneCapacity {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {A : Set Ω} (hA : MeasurableSet A) : v A ≤ v Set.univ :=
  hv.mono hA MeasurableSet.univ (Set.subset_univ A)

private lemma univ_nonneg_of_isMonotoneCapacity {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v) :
    0 ≤ v Set.univ :=
  hv.nonneg MeasurableSet.univ

private lemma eq_zero_of_univ_eq_zero {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    (h0 : v Set.univ = 0) {A : Set Ω} (hA : MeasurableSet A) : v A = 0 :=
  le_antisymm (h0 ▸ le_univ_of_isMonotoneCapacity hv hA) (hv.nonneg hA)

/-- Every nonnegative bounded finitely additive charge `μ` induces a monotone capacity `⇑μ`. -/
theorem isMonotoneCapacity_of_boundedCharge {μ : BoundedCharge Ω} (hμ : 0 ≤ μ) :
    IsMonotoneCapacity (⇑μ) :=
  ⟨μ.apply_empty, fun _ _ hA hB hAB ↦ μ.mono_of_nonneg hμ hA hB hAB⟩

/-- The conjugate capacity `SetCapacity.conjugate v` of a monotone capacity `v` is a monotone
capacity. -/
theorem isMonotoneCapacity_conjugate {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v) :
    IsMonotoneCapacity (_root_.MeasureTheory.SetCapacity.conjugate v) :=
  ⟨_root_.MeasureTheory.SetCapacity.conjugate_empty v, fun _ _ hA hB hAB ↦ by
    simp only [_root_.MeasureTheory.SetCapacity.conjugate_apply]
    linarith [hv.mono hB.compl hA.compl (Set.compl_subset_compl.mpr hAB)]⟩

/-- Conjugate duality: for `v : Set Ω → ℝ` with `v ∅ = 0`, `SetCapacity.conjugate v` is a
submodular capacity if and only if `v` is a monotone supermodular capacity. -/
theorem isSubmodularCapacity_conjugate_iff {v : Set Ω → ℝ} (hv : v ∅ = 0) :
    IsSubmodularCapacity (_root_.MeasureTheory.SetCapacity.conjugate v) ↔
      IsMonotoneCapacity v ∧ _root_.MeasureTheory.SetCapacity.IsSupermodular v := by
  constructor
  · intro h
    refine ⟨_root_.MeasureTheory.SetCapacity.conjugate_conjugate hv ▸
        isMonotoneCapacity_conjugate h.isMonotoneCapacity,
      _root_.MeasureTheory.SetCapacity.isSupermodular_iff.mpr fun A B hA hB ↦ ?_⟩
    have hsub := h.submodular hA.compl hB.compl
    simp only [_root_.MeasureTheory.SetCapacity.conjugate_apply, Set.compl_union,
      Set.compl_inter, compl_compl] at hsub
    linarith
  · rintro ⟨hm, hsup⟩
    refine ⟨isMonotoneCapacity_conjugate hm, fun A B hA hB ↦ ?_⟩
    simp only [_root_.MeasureTheory.SetCapacity.conjugate_apply, Set.compl_union, Set.compl_inter]
    linarith [_root_.MeasureTheory.SetCapacity.isSupermodular_iff.mp hsup hA.compl hB.compl]

/-- Dual conjugate duality: for `v : Set Ω → ℝ` with `v ∅ = 0`, `SetCapacity.conjugate v` is a
monotone supermodular capacity if and only if `v` is a submodular capacity. -/
theorem isSupermodular_conjugate_iff {v : Set Ω → ℝ} (hv : v ∅ = 0) :
    IsMonotoneCapacity (_root_.MeasureTheory.SetCapacity.conjugate v) ∧
      _root_.MeasureTheory.SetCapacity.IsSupermodular
        (_root_.MeasureTheory.SetCapacity.conjugate v) ↔ IsSubmodularCapacity v := by
  rw [← isSubmodularCapacity_conjugate_iff (_root_.MeasureTheory.SetCapacity.conjugate_empty v),
    _root_.MeasureTheory.SetCapacity.conjugate_conjugate hv]

end Capacities

/-! ### 2. Choquet Integral Indicator Identity and Schmeidler Characterization -/

section SchmeidlerCharacterization

variable {Ω : Type*}

private lemma indicator_bdd (A : Set Ω) : ∃ M, ∀ ω, |A.indicator (1 : Ω → ℝ) ω| ≤ M :=
  ⟨1, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]⟩

/-- Choquet integral of the sum of two indicator functions `A.indicator 1 + B.indicator 1` equals
`v (A ∪ B) + v (A ∩ B)` whenever `v ∅ = 0`. -/
theorem choquetIntegral_indicator_add_indicator {v : Set Ω → ℝ} (hv : v ∅ = 0) (A B : Set Ω) :
    choquetIntegral v (A.indicator 1 + B.indicator 1) = v (A ∪ B) + v (A ∩ B) := by
  let f : Ω → ℝ := A.indicator 1 + B.indicator 1
  change choquetIntegral v f = v (A ∪ B) + v (A ∩ B)
  have hnn : ∀ ω, 0 ≤ f ω := fun ω ↦ add_nonneg
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  rw [choquetIntegral_eq_integral_of_nonneg hnn]
  let g₁ : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ v (A ∪ B))
  let g₂ : ℝ → ℝ := (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ v (A ∩ B))
  have hfun : EqOn (fun t : ℝ ↦ v {ω | t ≤ f ω}) (fun t ↦ g₁ t + g₂ t) (Set.Ioi 0) := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have hset : {ω : Ω | t ≤ f ω} = A ∪ B := by
        ext ω
        by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;>
          simp [f, hA, hB] <;> linarith [Set.mem_Ioi.mp ht]
      simp [hset, g₁, g₂, Set.mem_Ioc.mpr ⟨ht, ht1⟩,
        show t ∉ Set.Ioc (1 : ℝ) 2 from fun h ↦ not_lt_of_ge ht1 h.1]
    · have hnot1 : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ ht1 h.2
      by_cases ht2 : t ≤ 2
      · have hset : {ω : Ω | t ≤ f ω} = A ∩ B := by
          ext ω; by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [f, hA, hB] <;> linarith
        simp [hset, g₁, g₂, hnot1, Set.mem_Ioc.mpr ⟨lt_of_not_ge ht1, ht2⟩]
      · have hset : {ω : Ω | t ≤ f ω} = ∅ := by
          ext ω; by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [f, hA, hB] <;> linarith
        simp [hset, g₁, g₂, hnot1, show t ∉ Set.Ioc (1 : ℝ) 2 from fun h ↦ ht2 h.2, hv]
  have hint1 : _root_.MeasureTheory.IntegrableOn g₁ (Set.Ioi 0) volume :=
    ((_root_.MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
      (_root_.MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Ioc]))).integrableOn
  have hint2 : _root_.MeasureTheory.IntegrableOn g₂ (Set.Ioi 0) volume :=
    ((_root_.MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
      (_root_.MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Ioc]))).integrableOn
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ lt_trans zero_lt_one hx.1
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_add hint1 hint2,
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one,
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
  ring

private abbrev IsBdd (f : Ω → ℝ) : Prop := ∃ M, ∀ ω, |f ω| ≤ M

private lemma isBdd_const_mul {f : Ω → ℝ} (hfb : IsBdd f) {c : ℝ} (hc : 0 ≤ c) :
    IsBdd (fun ω ↦ c * f ω) := by
  rcases hfb with ⟨M, hM⟩
  exact ⟨c * M, fun ω ↦ by
    rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hM ω) hc⟩

variable [MeasurableSpace Ω]

private abbrev MonoOnBdd (I : (Ω → ℝ) → ℝ) : Prop :=
  ∀ f g : Ω → ℝ, Measurable f → Measurable g → IsBdd f → IsBdd g → f ≤ g → I f ≤ I g

private abbrev ComonAddOnBdd (I : (Ω → ℝ) → ℝ) : Prop :=
  ∀ f g : Ω → ℝ, Measurable f → Measurable g → IsBdd f → IsBdd g →
    IsComonotoneOn Set.univ f g → I (f + g) = I f + I g

private lemma isBdd_simpleFunc (h : SimpleFunc Ω ℝ) : IsBdd h := by
  obtain ⟨M, hM⟩ := (h.map norm).exists_forall_le
  exact ⟨M, hM⟩

private lemma comonotonic_map_zero {I : (Ω → ℝ) → ℝ} (hcom : ComonAddOnBdd I) : I 0 = 0 := by
  have h := hcom 0 0 measurable_zero measurable_zero ⟨0, fun _ ↦ by simp⟩ ⟨0, fun _ ↦ by simp⟩
    (isComonotoneOn_iff_mul_nonneg.mpr fun _ _ _ _ ↦ by simp)
  rw [add_zero] at h; linarith

private lemma comonotonic_nsmul {I : (Ω → ℝ) → ℝ} (hcom : ComonAddOnBdd I)
    {f : Ω → ℝ} (hf : Measurable f) (hfb : IsBdd f) (n : ℕ) :
    I (fun ω ↦ (n : ℝ) * f ω) = (n : ℝ) * I f := by
  induction n with
  | zero =>
    rw [show (fun ω : Ω ↦ ((0 : ℕ) : ℝ) * f ω) = 0 from by ext ω; simp, comonotonic_map_zero hcom]
    simp
  | succ n ih =>
    have hsum : (fun ω ↦ ((n + 1 : ℕ) : ℝ) * f ω) = (fun ω ↦ (n : ℝ) * f ω) + f := by
      ext ω; change ((n + 1 : ℕ) : ℝ) * f ω = (n : ℝ) * f ω + f ω; push_cast; ring
    have hpair : IsComonotoneOn Set.univ (fun ω ↦ (n : ℝ) * f ω) f :=
      isComonotoneOn_iff_mul_nonneg.mpr fun ω₁ ω₂ _ _ ↦ by
        rw [show ((n : ℝ) * f ω₁ - (n : ℝ) * f ω₂) * (f ω₁ - f ω₂) =
          (n : ℝ) * (f ω₁ - f ω₂) ^ 2 by ring]
        positivity
    have hm : Measurable fun ω ↦ (n : ℝ) * f ω := measurable_const.mul hf
    rw [hsum, hcom (fun ω ↦ (n : ℝ) * f ω) f hm hf (isBdd_const_mul hfb (Nat.cast_nonneg n))
      hfb hpair, ih]
    push_cast; ring

private lemma comonotonic_qsmul {I : (Ω → ℝ) → ℝ} (hcom : ComonAddOnBdd I)
    {f : Ω → ℝ} (hf : Measurable f) (hfb : IsBdd f) {q : ℚ} (hq : 0 ≤ q) :
    I (fun ω ↦ (q : ℝ) * f ω) = (q : ℝ) * I f := by
  let a : ℕ := q.num.toNat
  let b : ℕ := q.den
  have ha : (a : ℝ) = (q.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hbq : (b : ℝ) * (q : ℝ) = (a : ℝ) := by
    rw [Rat.cast_def, ← ha, mul_div_cancel₀ _ (ne_of_gt hb_pos)]
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let g : Ω → ℝ := fun ω ↦ (q : ℝ) * f ω
  have hg : Measurable g := measurable_const.mul hf
  have h1 := comonotonic_nsmul hcom hg (isBdd_const_mul hfb hqR) b
  have h2 := comonotonic_nsmul hcom hf hfb a
  rw [show (fun ω ↦ (b : ℝ) * g ω) = fun ω ↦ (a : ℝ) * f ω from
    funext fun ω ↦ by dsimp [g]; rw [← mul_assoc, hbq]] at h1
  exact mul_left_cancel₀ (ne_of_gt hb_pos)
    (by change (b : ℝ) * I g = (b : ℝ) * ((q : ℝ) * I f); rw [h1.symm.trans h2, ← mul_assoc, hbq])

private lemma comonotonic_rsmul_of_nonneg {I : (Ω → ℝ) → ℝ} (hmono : MonoOnBdd I)
    (hcom : ComonAddOnBdd I) {f : Ω → ℝ} (hf : Measurable f) (hfb : IsBdd f)
    (hf0 : ∀ ω, 0 ≤ f ω) {c : ℝ} (hc : 0 ≤ c) :
    I (fun ω ↦ c * f ω) = c * I f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [show (fun ω : Ω ↦ (0 : ℝ) * f ω) = 0 from by ext ω; simp, comonotonic_map_zero hcom,
      zero_mul]
  · have hIf_nn : 0 ≤ I f :=
      comonotonic_map_zero hcom ▸ hmono 0 f measurable_zero hf ⟨0, fun _ ↦ by simp⟩ hfb hf0
    have hcf_b : IsBdd (fun ω ↦ c * f ω) := isBdd_const_mul hfb hc
    have hq_up : ∀ q : ℚ, c ≤ q → I (fun ω ↦ c * f ω) ≤ (q : ℝ) * I f := fun q hcq ↦ by
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hc.trans hcq
      have hle := hmono (fun ω ↦ c * f ω) (fun ω ↦ (q : ℝ) * f ω)
        (measurable_const.mul hf) (measurable_const.mul hf) hcf_b
        (isBdd_const_mul hfb (hc.trans hcq))
        fun ω ↦ mul_le_mul_of_nonneg_right hcq (hf0 ω)
      rwa [comonotonic_qsmul hcom hf hfb hq0] at hle
    have hq_lo : ∀ q : ℚ, (0 : ℚ) ≤ q → (q : ℝ) ≤ c → (q : ℝ) * I f ≤ I (fun ω ↦ c * f ω) :=
      fun q hq0 hqc ↦ by
        have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
        have hle := hmono (fun ω ↦ (q : ℝ) * f ω) (fun ω ↦ c * f ω)
          (measurable_const.mul hf) (measurable_const.mul hf)
          (isBdd_const_mul hfb hqR) hcf_b
          fun ω ↦ mul_le_mul_of_nonneg_right hqc (hf0 ω)
        rwa [comonotonic_qsmul hcom hf hfb hq0] at hle
    rcases eq_or_lt_of_le hIf_nn with hIf0 | hIf_pos
    · have h0le : 0 ≤ I (fun ω ↦ c * f ω) :=
        comonotonic_map_zero hcom ▸ hmono 0 _ measurable_zero (measurable_const.mul hf)
          ⟨0, fun _ ↦ by simp⟩ hcf_b fun ω ↦ mul_nonneg hc (hf0 ω)
      obtain ⟨q, hcq, _⟩ := exists_rat_btwn (lt_add_one c)
      have hle := hq_up q hcq.le
      rw [← hIf0, mul_zero] at hle ⊢
      linarith
    · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      · obtain ⟨q, hcq, hqlt⟩ := exists_rat_btwn (lt_add_of_pos_right c (div_pos hε hIf_pos))
        have hmul := mul_lt_mul_of_pos_right hqlt hIf_pos
        rw [add_mul, div_mul_cancel₀ _ hIf_pos.ne'] at hmul
        linarith [hq_up q hcq.le]
      · obtain ⟨q, hql, hqc⟩ :=
          exists_rat_btwn (max_lt hc_pos (sub_lt_self c (div_pos hε hIf_pos)))
        have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (le_max_left 0 _).trans hql.le
        have hmul := mul_lt_mul_of_pos_right ((le_max_right 0 _).trans_lt hql) hIf_pos
        rw [sub_mul, div_mul_cancel₀ _ hIf_pos.ne'] at hmul
        linarith [hq_lo q hq0 hqc.le]

private lemma comonotonic_const {I : (Ω → ℝ) → ℝ} (hmono : MonoOnBdd I)
    (hcom : ComonAddOnBdd I) (c : ℝ) :
    I (fun _ ↦ c) = c * I ((Set.univ : Set Ω).indicator 1) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → I (fun _ ↦ t) = t * I ((Set.univ : Set Ω).indicator 1) :=
    fun t ht ↦ by
      have h := comonotonic_rsmul_of_nonneg hmono hcom (f := (Set.univ : Set Ω).indicator 1)
        (measurable_const.indicator MeasurableSet.univ) (indicator_bdd _) (fun _ ↦ by simp) ht
      rwa [show (fun ω : Ω ↦ t * (Set.univ : Set Ω).indicator (1 : Ω → ℝ) ω) = fun _ ↦ t from by
        ext ω; simp] at h
  by_cases hc : 0 ≤ c
  · exact hnonneg c hc
  · have hadd := hcom (fun _ ↦ c) (fun _ ↦ -c) measurable_const measurable_const
      ⟨|c|, fun _ ↦ le_rfl⟩ ⟨|-c|, fun _ ↦ le_rfl⟩
      (isComonotoneOn_iff_mul_nonneg.mpr fun _ _ _ _ ↦ by simp)
    rw [show (fun _ : Ω ↦ c) + (fun _ : Ω ↦ -c) = 0 from by ext ω; simp,
      comonotonic_map_zero hcom, hnonneg (-c) (by linarith)] at hadd
    linarith

private lemma comonotonic_add_const {I : (Ω → ℝ) → ℝ} (hmono : MonoOnBdd I)
    (hcom : ComonAddOnBdd I) {f : Ω → ℝ} (hf : Measurable f) (hfb : IsBdd f) (c : ℝ) :
    I (fun ω ↦ f ω + c) = I f + c * I ((Set.univ : Set Ω).indicator 1) := by
  have h := hcom f (fun _ ↦ c) hf measurable_const hfb ⟨|c|, fun _ ↦ le_rfl⟩
    (isComonotoneOn_iff_mul_nonneg.mpr fun _ _ _ _ ↦ by simp)
  rw [comonotonic_const hmono hcom c] at h; exact h

private lemma comonotonic_simpleFunc_nonneg_eq_choquetIntegral {I : (Ω → ℝ) → ℝ}
    (hmono : MonoOnBdd I) (hcom : ComonAddOnBdd I)
    (hv : IsMonotoneCapacity (fun A ↦ I (A.indicator 1))) :
    ∀ n : ℕ, ∀ h : SimpleFunc Ω ℝ, (∀ ω, 0 ≤ h ω) →
      (h.range.filter (0 < ·)).card ≤ n →
      I h = choquetIntegral (fun A ↦ I (A.indicator 1)) h := by
  intro n
  let v : Set Ω → ℝ := fun A ↦ I (A.indicator 1)
  induction n with
  | zero =>
    intro h hh0 hcard
    have hzero : h = 0 := by
      ext ω; by_contra hne
      have hmem : h ω ∈ h.range.filter (0 < ·) :=
        Finset.mem_filter.mpr ⟨h.mem_range_self ω, lt_of_le_of_ne (hh0 ω) (Ne.symm hne)⟩
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    subst hzero; change I 0 = choquetIntegral v 0
    rw [comonotonic_map_zero hcom, choquetIntegral_zero hv]
  | succ n ih =>
    intro h hh0 hcard
    by_cases hne : (h.range.filter (0 < ·)).Nonempty
    · let S := h.range.filter (0 < ·)
      let c : ℝ := S.min' hne
      have hc_mem : c ∈ S := Finset.min'_mem S hne
      have hc_pos : 0 < c := (Finset.mem_filter.mp hc_mem).2
      let A : Set Ω := {ω | c ≤ h ω}
      have hA : MeasurableSet A := measurableSet_le measurable_const h.measurable
      let indA : SimpleFunc Ω ℝ :=
        SimpleFunc.piecewise A hA (SimpleFunc.const Ω 1) (SimpleFunc.const Ω 0)
      let cIndA : SimpleFunc Ω ℝ := c • indA
      let h' : SimpleFunc Ω ℝ := h - cIndA
      have hA_val : ∀ ω, h ω = 0 ∨ ω ∈ A := fun ω ↦ by
        by_cases hω : ω ∈ A
        · exact Or.inr hω
        · refine Or.inl (le_antisymm ?_ (hh0 ω))
          by_contra hlt; push Not at hlt
          exact hω (Finset.min'_le S (h ω) (Finset.mem_filter.mpr ⟨h.mem_range_self ω, hlt⟩))
      have hh'_nn : ∀ ω, 0 ≤ h' ω := fun ω ↦ by
        rcases hA_val ω with h0 | hω
        · simp [h', cIndA, indA, h0, show ω ∉ A from fun hm ↦ by simp [A, h0] at hm; linarith]
        · suffices c ≤ h ω by simpa [h', cIndA, indA, hω] using this
          exact hω
      have hc_val : ∀ ω, cIndA ω = if ω ∈ A then c else 0 :=
        fun ω ↦ by by_cases hω : ω ∈ A <;> simp [cIndA, indA, hω]
      have hz : ∀ ω, ω ∉ A → h' ω = 0 := fun ω hnot ↦ by
        rcases hA_val ω with h0 | hω
        · simp [h', cIndA, indA, h0, hnot]
        · exact absurd hω hnot
      have hpair : IsComonotoneOn Set.univ (⇑cIndA) (⇑h') :=
        isComonotoneOn_iff_mul_nonneg.mpr fun ω₁ ω₂ _ _ ↦ by
          rw [hc_val ω₁, hc_val ω₂]
          by_cases hm1 : ω₁ ∈ A <;> by_cases hm2 : ω₂ ∈ A
          · simp [hm1, hm2]
          · simp only [hm1, hm2, ↓reduceIte, sub_zero, hz ω₂ hm2]
            exact mul_nonneg hc_pos.le (hh'_nn ω₁)
          · simp only [hm1, hm2, ↓reduceIte, zero_sub, hz ω₁ hm1]; nlinarith [hh'_nn ω₂]
          · simp [hm1, hm2]
      have hcard' : (h'.range.filter (0 < ·)).card ≤ n := by
        let S' := h'.range.filter (0 < ·)
        change S'.card ≤ n
        have hmaps : Set.MapsTo (fun x : ℝ ↦ x + c) (S' : Set ℝ)
            ((S.erase c : Finset ℝ) : Set ℝ) := by
          intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          rcases SimpleFunc.mem_range.1 hx.1 with ⟨ω, rfl⟩
          have hω : ω ∈ A := by by_contra hnot; linarith [hz ω hnot, hx.2]
          have hx_eq : h' ω + c = h ω := by simp [h', cIndA, indA, hω]
          dsimp only; rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, hx_eq]
          exact ⟨by linarith [hx.2], h.mem_range_self ω, by linarith [hx.2]⟩
        have hle := Finset.card_le_card_of_injOn _ hmaps (fun _ _ _ _ hxy ↦ by linarith)
        have hlt := Finset.card_erase_lt_of_mem hc_mem
        have hcardS : S.card ≤ n + 1 := hcard
        omega
      have hcIndA_fun : ⇑cIndA = fun ω ↦ c * (A.indicator (1 : Ω → ℝ) ω) := by
        ext ω; by_cases hω : ω ∈ A <;> simp [cIndA, indA, hω]
      have hind_meas : Measurable (A.indicator (1 : Ω → ℝ)) := measurable_const.indicator hA
      have hI_cIndA : I cIndA = c * v A := hcIndA_fun ▸
        comonotonic_rsmul_of_nonneg hmono hcom hind_meas (indicator_bdd A)
          (fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) hc_pos.le
      have hch_cIndA : choquetIntegral v cIndA = c * v A := by
        rw [hcIndA_fun, choquetIntegral_smul_of_nonneg hv hind_meas (indicator_bdd A) hc_pos.le,
          choquetIntegral_indicator_one
            (_root_.MeasureTheory.SetCapacity.isMonotone_iff_isMonotoneCapacity.mpr hv)]
      rw [show (⇑h : Ω → ℝ) = ⇑cIndA + ⇑h' from by ext ω; simp [h'],
        hcom cIndA h' cIndA.measurable h'.measurable (isBdd_simpleFunc cIndA)
          (isBdd_simpleFunc h') hpair,
        choquetIntegral_add_of_comonotone hv cIndA.measurable h'.measurable
          (isBdd_simpleFunc cIndA) (isBdd_simpleFunc h')
          (fun s t ↦ isComonotoneOn_iff_mul_nonneg.mp hpair (Set.mem_univ s) (Set.mem_univ t)),
        hI_cIndA, hch_cIndA, ih h' hh'_nn hcard']
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ih h hh0 (by simp [hne])

/-- **Schmeidler's representation theorem**: any functional `I : (Ω → ℝ) → ℝ` that is monotone and
comonotonically additive (`IsComonotoneOn Set.univ f g`) on bounded measurable functions induces a
monotone capacity `v A := I (A.indicator 1)` such that `I f = choquetIntegral v f` for every
bounded measurable function `f : Ω → ℝ`. -/
theorem schmeidler_comonotonicAdditive_representation
    {I : (Ω → ℝ) → ℝ}
    (hmono : ∀ f g : Ω → ℝ, Measurable f → Measurable g →
      (∃ M, ∀ ω, |f ω| ≤ M) → (∃ M, ∀ ω, |g ω| ≤ M) → f ≤ g → I f ≤ I g)
    (hcom : ∀ f g : Ω → ℝ, Measurable f → Measurable g →
      (∃ M, ∀ ω, |f ω| ≤ M) → (∃ M, ∀ ω, |g ω| ≤ M) →
      IsComonotoneOn Set.univ f g → I (f + g) = I f + I g) :
    let v : Set Ω → ℝ := fun A ↦ I (A.indicator 1)
    IsMonotoneCapacity v ∧
      ∀ f : Ω → ℝ, Measurable f → (∃ M, ∀ ω, |f ω| ≤ M) → I f = choquetIntegral v f := by
  dsimp only
  let v : Set Ω → ℝ := fun A ↦ I (A.indicator 1)
  have hv : IsMonotoneCapacity v :=
    ⟨by dsimp only [v]; rw [show ((∅ : Set Ω).indicator (1 : Ω → ℝ)) = 0 from by ext ω; simp]
        exact comonotonic_map_zero hcom,
      fun A B hA hB hAB ↦ hmono _ _ (measurable_const.indicator hA) (measurable_const.indicator hB)
        (indicator_bdd A) (indicator_bdd B) fun ω ↦ by
          by_cases hω : ω ∈ A
          · simp [hω, hAB hω]
          · by_cases hωB : ω ∈ B <;> simp [hω, hωB]⟩
  have hnonneg : ∀ f : Ω → ℝ, Measurable f → IsBdd f → (∀ ω, 0 ≤ f ω) →
      I f = choquetIntegral v f := by
    intro f hf ⟨M, hM⟩ hf0
    let M' : ℝ := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right M 0
    have hM' : ∀ ω, ‖f ω‖ ≤ M' := fun ω ↦ (Real.norm_eq_abs _ ▸ hM ω).trans (le_max_left M 0)
    let F := BoundedBorelMap.ofFunction f hf ⟨M', hM'_nn, hM'⟩
    have habs : ∀ δ : ℝ, 0 < δ → |I f - choquetIntegral v f| ≤ δ := by
      intro δ hδ
      by_cases hv0 : v Set.univ = 0
      · have hM'_bdd : IsBdd (fun _ : Ω ↦ M') := ⟨M', fun _ ↦ by rw [abs_of_nonneg hM'_nn]⟩
        have hIf_le : I f ≤ 0 := by
          have h1 := hmono f (fun _ ↦ M') hf measurable_const ⟨M, hM⟩ hM'_bdd
            fun ω ↦ (abs_le.mp (hM' ω)).2
          rw [comonotonic_const hmono hcom M'] at h1
          exact h1.trans_eq (by change M' * v Set.univ = 0; rw [hv0, mul_zero])
        have hch_le : choquetIntegral v f ≤ 0 := by
          have h1 := choquetIntegral_mono hv hf measurable_const ⟨M, hM⟩ hM'_bdd
            fun ω ↦ (abs_le.mp (hM' ω)).2
          rw [choquetIntegral_const hv M', hv0, mul_zero] at h1; exact h1
        have hIf0 : I f = 0 := le_antisymm hIf_le (comonotonic_map_zero hcom ▸
          hmono 0 f measurable_zero hf ⟨0, fun _ ↦ by simp⟩ ⟨M, hM⟩ hf0)
        have hch0 : choquetIntegral v f = 0 := le_antisymm hch_le (choquetIntegral_zero hv ▸
          choquetIntegral_mono hv measurable_zero hf ⟨0, fun _ ↦ by simp⟩ ⟨M, hM⟩ hf0)
        rw [hIf0, hch0, sub_self, abs_zero]; exact hδ.le
      · have hv_pos : 0 < v Set.univ :=
          lt_of_le_of_ne (univ_nonneg_of_isMonotoneCapacity hv) (Ne.symm hv0)
        let ε : ℝ := δ / (2 * v Set.univ)
        have hε : 0 < ε := div_pos hδ (by positivity)
        rcases Metric.denseRange_iff.mp
          (PaperLib.MeasureTheory.SimpleFunc.denseRange_toBoundedBorelMapLM (X := Ω)) F ε hε with
          ⟨g, hg_dist⟩
        let gPos : SimpleFunc Ω ℝ := g.map (fun x : ℝ ↦ max x 0)
        have hgPos_close : ∀ ω, |gPos ω - f ω| ≤ ε := fun ω ↦ by
          have h1 : ‖PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap g - F‖ < ε := by
            simpa [dist_eq_norm, norm_sub_rev,
              PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMapLM_apply] using hg_dist
          have h2 :=
            (PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap g - F).norm_coe_le_norm ω
          rw [Real.norm_eq_abs, BoundedBorelMap.sub_apply,
            PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap_apply,
            BoundedBorelMap.ofFunction_apply] at h2
          have hmax : |max (g ω) 0 - f ω| ≤ |g ω - f ω| := by
            rcases le_total (g ω) 0 with hle | hge
            · rw [max_eq_right hle, zero_sub, abs_neg, abs_of_nonneg (hf0 ω),
                abs_of_nonpos (by linarith [hf0 ω])]; linarith
            · rw [max_eq_left hge]
          simpa [gPos] using hmax.trans (h2.trans h1.le)
        rcases isBdd_simpleFunc gPos with ⟨K, hK⟩
        have hadd_bdd : ∀ d : ℝ, IsBdd (fun ω ↦ gPos ω + d) := fun d ↦
          ⟨K + |d|, fun ω ↦ (abs_add_le _ _).trans (add_le_add (hK ω) le_rfl)⟩
        have hI_gPos : I gPos = choquetIntegral v gPos :=
          comonotonic_simpleFunc_nonneg_eq_choquetIntegral hmono hcom hv
            (gPos.range.filter (0 < ·)).card gPos (fun ω ↦ le_max_right (g ω) 0) le_rfl
        have hle_up : I f ≤ I gPos + ε * v Set.univ := by
          have h1 := hmono f (fun ω ↦ gPos ω + ε) hf (gPos.measurable.add measurable_const)
            ⟨M, hM⟩ (hadd_bdd ε) fun ω ↦ by linarith [(abs_le.mp (hgPos_close ω)).1]
          rwa [comonotonic_add_const hmono hcom gPos.measurable ⟨K, hK⟩ ε] at h1
        have hle_lo : I gPos - ε * v Set.univ ≤ I f := by
          have h1 := hmono (fun ω ↦ gPos ω + (-ε)) f (gPos.measurable.add measurable_const) hf
            (hadd_bdd (-ε)) ⟨M, hM⟩ fun ω ↦ by linarith [(abs_le.mp (hgPos_close ω)).2]
          rw [comonotonic_add_const hmono hcom gPos.measurable ⟨K, hK⟩ (-ε)] at h1; linarith
        have hch_diff :=
          abs_choquetIntegral_sub_le hv gPos.measurable hf ⟨K, hK⟩ ⟨M, hM⟩ hgPos_close
        have hI_diff : |I f - choquetIntegral v gPos| ≤ ε * v Set.univ := by
          rw [← hI_gPos, abs_le]; exact ⟨by linarith, by linarith⟩
        have htri := abs_add_le (I f - choquetIntegral v gPos)
          (choquetIntegral v gPos - choquetIntegral v f)
        rw [sub_add_sub_cancel] at htri
        exact (by linarith : |I f - choquetIntegral v f| ≤ 2 * (ε * v Set.univ)).trans_eq
          (by dsimp [ε]; field_simp [hv_pos.ne'])
    have habs0 : |I f - choquetIntegral v f| = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ by simpa using habs δ hδ) (abs_nonneg _)
    linarith [abs_eq_zero.mp habs0]
  refine ⟨hv, fun f hf ⟨M, hM⟩ ↦ ?_⟩
  have heq := hnonneg (fun ω ↦ f ω + M) (hf.add measurable_const)
    ⟨M + |M|, fun ω ↦ (abs_add_le _ _).trans (add_le_add (hM ω) le_rfl)⟩
    fun ω ↦ by linarith [(abs_le.mp (hM ω)).1]
  rw [comonotonic_add_const hmono hcom hf ⟨M, hM⟩ M,
    choquetIntegral_add_const hv hf ⟨M, hM⟩ M] at heq
  linarith

end SchmeidlerCharacterization

/-! ### 3. Subadditivity, Superadditivity, and Additive Core Representation -/

section CoreRepresentation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Choquet–Schmeidler subadditivity equivalence**: a monotone capacity `v` is submodular
(2-alternating) if and only if `choquetIntegral v` is subadditive on bounded measurable functions.
-/
theorem choquetIntegral_subadditive_iff_isSubmodularCapacity {v : Set Ω → ℝ}
    (hv : IsMonotoneCapacity v) :
    IsSubmodularCapacity v ↔
      ∀ f g : Ω → ℝ, Measurable f → Measurable g →
        (∃ M, ∀ ω, |f ω| ≤ M) → (∃ M, ∀ ω, |g ω| ≤ M) →
        choquetIntegral v (f + g) ≤ choquetIntegral v f + choquetIntegral v g := by
  constructor
  · intro h2 f g hf hg hfb hgb
    exact choquetIntegral_add_le h2 hf hg hfb hgb
  · refine fun hsub ↦ ⟨hv, fun A B hA hB ↦ ?_⟩
    have hmon := _root_.MeasureTheory.SetCapacity.isMonotone_iff_isMonotoneCapacity.mpr hv
    have hle := hsub (A.indicator 1) (B.indicator 1) (measurable_const.indicator hA)
      (measurable_const.indicator hB) (indicator_bdd A) (indicator_bdd B)
    rwa [choquetIntegral_indicator_one hmon, choquetIntegral_indicator_one hmon,
      choquetIntegral_indicator_add_indicator hv.map_empty] at hle

/-- **Dual Choquet–Schmeidler superadditivity equivalence**: a monotone capacity `v` is
supermodular (2-monotone) if and only if `choquetIntegral v` is superadditive on bounded measurable
functions. -/
theorem choquetIntegral_superadditive_iff_isSupermodular {v : Set Ω → ℝ}
    (hv : IsMonotoneCapacity v) :
    _root_.MeasureTheory.SetCapacity.IsSupermodular v ↔
      ∀ f g : Ω → ℝ, Measurable f → Measurable g →
        (∃ M, ∀ ω, |f ω| ≤ M) → (∃ M, ∀ ω, |g ω| ≤ M) →
        choquetIntegral v f + choquetIntegral v g ≤ choquetIntegral v (f + g) := by
  have hmon := _root_.MeasureTheory.SetCapacity.isMonotone_iff_isMonotoneCapacity.mpr hv
  constructor
  · intro hsup f g hf hg ⟨Mf, hMf⟩ ⟨Mg, hMg⟩
    have hf_int := isChoquetIntegrable_of_bdd hmon hf hMf
    have hg_int := isChoquetIntegrable_of_bdd hmon hg hMg
    have hfg_int := isChoquetIntegrable_of_bdd hmon (hf.add hg)
      fun ω ↦ (abs_add_le (f ω) (g ω)).trans (add_le_add (hMf ω) (hMg ω))
    exact le_choquetIntegral_add_of_isSupermodular hmon hsup hf_int hg_int hfg_int
  · refine fun hsup ↦ _root_.MeasureTheory.SetCapacity.isSupermodular_iff.mpr fun A B hA hB ↦ ?_
    have hge := hsup (A.indicator 1) (B.indicator 1) (measurable_const.indicator hA)
      (measurable_const.indicator hB) (indicator_bdd A) (indicator_bdd B)
    rwa [choquetIntegral_indicator_one hmon, choquetIntegral_indicator_one hmon,
      choquetIntegral_indicator_add_indicator hv.map_empty] at hge

/-- The upper additive core of `v`: nonnegative bounded charges with total mass `v Set.univ`
dominated by `v` on all measurable sets. -/
def additiveCore (v : Set Ω → ℝ) : Set (BoundedCharge Ω) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = v Set.univ ∧ ∀ A : Set Ω, MeasurableSet A → μ A ≤ v A}

/-- Membership characterization for `additiveCore`. -/
@[grind =]
theorem mem_additiveCore_iff {v : Set Ω → ℝ} {μ : BoundedCharge Ω} :
    μ ∈ additiveCore v ↔
      0 ≤ μ ∧ μ Set.univ = v Set.univ ∧ ∀ A : Set Ω, MeasurableSet A → μ A ≤ v A := Iff.rfl

/-- The lower additive core of `v`: nonnegative bounded charges with total mass `v Set.univ`
dominating `v` on all measurable sets. -/
def lowerAdditiveCore (v : Set Ω → ℝ) : Set (BoundedCharge Ω) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = v Set.univ ∧ ∀ A : Set Ω, MeasurableSet A → v A ≤ μ A}

/-- Membership characterization for `lowerAdditiveCore`. -/
@[grind =]
theorem mem_lowerAdditiveCore_iff {v : Set Ω → ℝ} {μ : BoundedCharge Ω} :
    μ ∈ lowerAdditiveCore v ↔
      0 ≤ μ ∧ μ Set.univ = v Set.univ ∧ ∀ A : Set Ω, MeasurableSet A → v A ≤ μ A := Iff.rfl

/-- Core duality: `μ ∈ lowerAdditiveCore v ↔ μ ∈ additiveCore (SetCapacity.conjugate v)`. -/
theorem mem_lowerAdditiveCore_iff_mem_additiveCore_conjugate {v : Set Ω → ℝ} (hv : v ∅ = 0)
    {μ : BoundedCharge Ω} :
    μ ∈ lowerAdditiveCore v ↔ μ ∈ additiveCore (_root_.MeasureTheory.SetCapacity.conjugate v) := by
  simp only [mem_lowerAdditiveCore_iff, mem_additiveCore_iff,
    _root_.MeasureTheory.SetCapacity.conjugate_univ_of_empty hv,
    _root_.MeasureTheory.SetCapacity.conjugate_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun huniv ↦ ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · have hc := h Aᶜ hA.compl; rw [μ.apply_compl hA, huniv] at hc; linarith
  · have hc := h Aᶜ hA.compl; rw [μ.apply_compl hA, huniv, compl_compl] at hc; linarith

private lemma choquetIntegral_eq_zero_of_univ_eq_zero {v : Set Ω → ℝ}
    (hv : IsMonotoneCapacity v) (h0 : v Set.univ = 0) {f : Ω → ℝ} (hf : Measurable f) :
    choquetIntegral v f = 0 := by
  have h1 : ∀ t : ℝ, v {ω | t ≤ f ω} = 0 :=
    fun _ ↦ eq_zero_of_univ_eq_zero hv h0 (measurableSet_le measurable_const hf)
  simp [choquetIntegral_def, h1, h0]

omit [MeasurableSpace Ω] in
private lemma choquetIntegral_smul_capacity {v : Set Ω → ℝ} (c : ℝ) (f : Ω → ℝ) :
    choquetIntegral (fun A ↦ c * v A) f = c * choquetIntegral v f := by
  rw [choquetIntegral_def, choquetIntegral_def]
  have hsub : (fun t : ℝ ↦ c * v {ω | t ≤ f ω} - c * v Set.univ) =
      fun t ↦ c * (v {ω | t ≤ f ω} - v Set.univ) := funext fun _ ↦ by ring
  rw [hsub, integral_const_mul, integral_const_mul]
  ring

private def normalizedCapacityOfPos {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    (hpos : 0 < v Set.univ) : PaperLib.MeasureTheory.CapacitySelection.ChoquetCapacity Ω where
  toFun A := (v Set.univ)⁻¹ * v A
  map_empty' := by simp [hv.map_empty]
  map_univ' := inv_mul_cancel₀ hpos.ne'
  mono' _ _ hA hB hAB := mul_le_mul_of_nonneg_left (hv.mono hA hB hAB) (inv_nonneg.mpr hpos.le)

private lemma normalizedCapacityOfPos_choquetIntegral {v : Set Ω → ℝ}
    (hv : IsMonotoneCapacity v) (hpos : 0 < v Set.univ) {f : Ω → ℝ} (hf : Measurable f) :
    PaperLib.MeasureTheory.CapacitySelection.choquetIntegral (normalizedCapacityOfPos hv hpos) f =
      (v Set.univ)⁻¹ * choquetIntegral v f := by
  rw [PaperLib.MeasureTheory.CapacitySelection.choquetIntegral_eq_measureTheory _ hf]
  have h1 : (normalizedCapacityOfPos hv hpos : Set Ω → ℝ) = fun A ↦ (v Set.univ)⁻¹ * v A := rfl
  rw [h1, choquetIntegral_smul_capacity]

/-- Any charge `μ` in the upper additive core of a monotone capacity `v` satisfies
`μ.integral f ≤ choquetIntegral v f` for all bounded Borel maps `f`. -/
theorem integral_le_choquetIntegral_of_mem_additiveCore {v : Set Ω → ℝ}
    (hv : IsMonotoneCapacity v) {μ : BoundedCharge Ω}
    (hμ : μ ∈ additiveCore v) (f : BoundedBorelMap Ω ℝ) :
    μ.integral f ≤ choquetIntegral v f := by
  rcases eq_or_lt_of_le (univ_nonneg_of_isMonotoneCapacity hv) with h0 | hpos
  · have hμ0 : μ = 0 := by
      ext A hA
      exact le_antisymm
        ((μ.apply_le_univ_of_nonneg hμ.1 A).trans_eq (hμ.2.1.trans h0.symm)) (hμ.1 A hA)
    rw [hμ0, BoundedCharge.zero_integral,
      choquetIntegral_eq_zero_of_univ_eq_zero hv h0.symm f.measurable]
  · let ν := normalizedCapacityOfPos hv hpos
    have hμ' :
        ((v Set.univ)⁻¹ • μ) ∈ PaperLib.MeasureTheory.CapacitySelection.additiveCore ν := by
      rw [PaperLib.MeasureTheory.CapacitySelection.mem_additiveCore_iff]
      refine ⟨BoundedCharge.nonneg_iff.mpr fun A hA ↦
          mul_nonneg (inv_nonneg.mpr hpos.le) (hμ.1 A hA),
        by change (v Set.univ)⁻¹ * μ Set.univ = 1; rw [hμ.2.1, inv_mul_cancel₀ hpos.ne'],
        fun A hA ↦ mul_le_mul_of_nonneg_left (hμ.2.2 A hA) (inv_nonneg.mpr hpos.le)⟩
    have hle :=
      PaperLib.MeasureTheory.CapacitySelection.integral_le_choquetIntegral_of_mem_additiveCore
        ν hμ' f
    rw [BoundedCharge.smul_integral,
      normalizedCapacityOfPos_choquetIntegral hv hpos f.measurable] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, one_mul] at hmul

private lemma choquetIntegral_conjugate_neg {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    (f : BoundedBorelMap Ω ℝ) :
    choquetIntegral (_root_.MeasureTheory.SetCapacity.conjugate v) (⇑(-f)) =
      -choquetIntegral v f := by
  have hmon : _root_.MeasureTheory.SetCapacity.IsMonotone
      (_root_.MeasureTheory.SetCapacity.conjugate v) :=
    _root_.MeasureTheory.SetCapacity.isMonotone_iff_isMonotoneCapacity.mpr
      (isMonotoneCapacity_conjugate hv)
  rw [BoundedBorelMap.coe_neg, choquetIntegral_neg hmon f.measurable,
    _root_.MeasureTheory.SetCapacity.conjugate_conjugate hv.map_empty]

/-- Dual lower-core bound: any charge `μ ∈ lowerAdditiveCore v` satisfies
`choquetIntegral v f ≤ μ.integral f` for all bounded Borel maps `f`. -/
theorem choquetIntegral_le_integral_of_mem_lowerAdditiveCore {v : Set Ω → ℝ}
    (hv : IsMonotoneCapacity v) {μ : BoundedCharge Ω}
    (hμ : μ ∈ lowerAdditiveCore v) (f : BoundedBorelMap Ω ℝ) :
    choquetIntegral v f ≤ μ.integral f := by
  have hle := integral_le_choquetIntegral_of_mem_additiveCore
    (isMonotoneCapacity_conjugate hv)
    ((mem_lowerAdditiveCore_iff_mem_additiveCore_conjugate hv.map_empty).mp hμ) (-f)
  rw [μ.integral_neg, choquetIntegral_conjugate_neg hv f] at hle; linarith

/-- **Schmeidler's core attainment theorem for submodular capacities** (handling both
`v Set.univ = 0` and `0 < v Set.univ`): if `v` is submodular and `f : BoundedBorelMap Ω ℝ`, then
there exists `μ ∈ additiveCore v` with `μ.integral f = choquetIntegral v f`. -/
theorem exists_mem_additiveCore_integral_eq_choquetIntegral {v : Set Ω → ℝ}
    (hv : IsSubmodularCapacity v) (f : BoundedBorelMap Ω ℝ) :
    ∃ μ ∈ additiveCore v, μ.integral f = choquetIntegral v f := by
  rcases eq_or_lt_of_le (univ_nonneg_of_isMonotoneCapacity hv.isMonotoneCapacity) with h0 | hpos
  · exact ⟨0, ⟨le_rfl, by simp [h0], fun _ hA ↦ by simpa using hv.isMonotoneCapacity.nonneg hA⟩, by
      rw [BoundedCharge.zero_integral,
        choquetIntegral_eq_zero_of_univ_eq_zero hv.isMonotoneCapacity h0.symm f.measurable]⟩
  · let ν := normalizedCapacityOfPos hv.isMonotoneCapacity hpos
    have hν : PaperLib.MeasureTheory.CapacitySelection.IsSubmodularCapacity ν :=
      PaperLib.MeasureTheory.CapacitySelection.isSubmodularCapacity_iff.mpr fun _ _ hA hB ↦ by
        have hsub := mul_le_mul_of_nonneg_left (hv.submodular hA hB) (inv_nonneg.mpr hpos.le)
        change (v Set.univ)⁻¹ * v _ + (v Set.univ)⁻¹ * v _ ≤
          (v Set.univ)⁻¹ * v _ + (v Set.univ)⁻¹ * v _
        linarith
    obtain ⟨μ', hμ', heq'⟩ :=
      PaperLib.MeasureTheory.CapacitySelection.exists_mem_additiveCore_integral_eq_choquetIntegral
        hν f
    have hμ'_mem := PaperLib.MeasureTheory.CapacitySelection.mem_additiveCore_iff.mp hμ'
    refine ⟨v Set.univ • μ', ⟨BoundedCharge.nonneg_iff.mpr fun A hA ↦
        mul_nonneg hpos.le (hμ'_mem.1 A hA),
      by change v Set.univ * μ' Set.univ = v Set.univ; rw [hμ'_mem.2.1, mul_one],
      fun A hA ↦ by
        have hle := mul_le_mul_of_nonneg_left (hμ'_mem.2.2 A hA) hpos.le
        change v Set.univ * μ' A ≤ v A
        have hνA : ν A = (v Set.univ)⁻¹ * v A := rfl
        rwa [hνA, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hle⟩, ?_⟩
    rw [BoundedCharge.smul_integral, heq',
      normalizedCapacityOfPos_choquetIntegral hv.isMonotoneCapacity hpos f.measurable,
      ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- **Core supremum representation** for submodular capacities:
`choquetIntegral v f = sSup ((fun μ ↦ μ.integral f) '' additiveCore v)`. -/
theorem choquetIntegral_eq_sSup_additiveCore {v : Set Ω → ℝ} (hv : IsSubmodularCapacity v)
    (f : BoundedBorelMap Ω ℝ) :
    choquetIntegral v f =
      sSup ((fun μ : BoundedCharge Ω ↦ μ.integral f) '' additiveCore v) := by
  obtain ⟨μ₀, hμ₀, heq⟩ := exists_mem_additiveCore_integral_eq_choquetIntegral hv f
  have hub : ∀ x ∈ (fun μ : BoundedCharge Ω ↦ μ.integral f) ''
      additiveCore v, x ≤ choquetIntegral v f := by
    rintro _ ⟨μ, hμ, rfl⟩
    exact integral_le_choquetIntegral_of_mem_additiveCore hv.isMonotoneCapacity hμ f
  exact le_antisymm (heq ▸ le_csSup ⟨choquetIntegral v f, hub⟩ ⟨μ₀, hμ₀, rfl⟩)
    (csSup_le ⟨μ₀.integral f, μ₀, hμ₀, rfl⟩ hub)

/-- **Dual core attainment theorem for supermodular capacities**: if `v` is a monotone supermodular
capacity and `f : BoundedBorelMap Ω ℝ`, then there exists `μ ∈ lowerAdditiveCore v` attaining
`μ.integral f = choquetIntegral v f`. -/
theorem exists_mem_lowerAdditiveCore_integral_eq_choquetIntegral {v : Set Ω → ℝ}
    (hv : IsMonotoneCapacity v) (hsup : _root_.MeasureTheory.SetCapacity.IsSupermodular v)
    (f : BoundedBorelMap Ω ℝ) :
    ∃ μ ∈ lowerAdditiveCore v, μ.integral f = choquetIntegral v f := by
  have hdual : IsSubmodularCapacity (_root_.MeasureTheory.SetCapacity.conjugate v) :=
    (isSubmodularCapacity_conjugate_iff hv.map_empty).mpr ⟨hv, hsup⟩
  obtain ⟨μ, hμ, heq⟩ := exists_mem_additiveCore_integral_eq_choquetIntegral hdual (-f)
  refine ⟨μ, (mem_lowerAdditiveCore_iff_mem_additiveCore_conjugate hv.map_empty).mpr hμ, ?_⟩
  rw [μ.integral_neg, choquetIntegral_conjugate_neg hv f] at heq; linarith

/-- **Dual core infimum representation** for supermodular capacities:
`choquetIntegral v f = sInf ((fun μ ↦ μ.integral f) '' lowerAdditiveCore v)`. -/
theorem choquetIntegral_eq_sInf_lowerAdditiveCore {v : Set Ω → ℝ}
    (hv : IsMonotoneCapacity v) (hsup : _root_.MeasureTheory.SetCapacity.IsSupermodular v)
    (f : BoundedBorelMap Ω ℝ) :
    choquetIntegral v f =
      sInf ((fun μ : BoundedCharge Ω ↦ μ.integral f) '' lowerAdditiveCore v) := by
  obtain ⟨μ₀, hμ₀, heq⟩ := exists_mem_lowerAdditiveCore_integral_eq_choquetIntegral hv hsup f
  have hlb : ∀ x ∈ (fun μ : BoundedCharge Ω ↦ μ.integral f) ''
      lowerAdditiveCore v, choquetIntegral v f ≤ x := by
    rintro _ ⟨μ, hμ, rfl⟩
    exact choquetIntegral_le_integral_of_mem_lowerAdditiveCore hv hμ f
  exact le_antisymm (le_csInf ⟨μ₀.integral f, μ₀, hμ₀, rfl⟩ hlb)
    (heq ▸ csInf_le ⟨choquetIntegral v f, hlb⟩ ⟨μ₀, hμ₀, rfl⟩)

end CoreRepresentation

/-! ### 4. Dempster–Shafer Belief Functions, Plausibility Duality, and Finite Witnesses -/

section DempsterShafer

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every Dempster–Shafer belief function `b` on `Set Ω` is a normalized monotone supermodular
capacity (`b Set.univ = 1`). -/
theorem isSupermodular_of_isBeliefFunction {b : Set Ω → ℝ} (hb : IsBeliefFunction b) :
    IsMonotoneCapacity b ∧ b Set.univ = 1 ∧
      _root_.MeasureTheory.SetCapacity.IsSupermodular b :=
  ⟨⟨hb.map_bot, fun _ _ _ _ hAB ↦ hb.mono hAB⟩, hb.map_top,
    _root_.MeasureTheory.SetCapacity.isSupermodular_iff.mpr fun A B _ _ ↦ hb.sup_add_inf_ge A B⟩

/-- The plausibility function `SetCapacity.conjugate b` of any Dempster–Shafer belief function `b`
is a normalized submodular capacity. -/
theorem isSubmodularCapacity_conjugate_of_isBeliefFunction {b : Set Ω → ℝ}
    (hb : IsBeliefFunction b) :
    IsSubmodularCapacity (_root_.MeasureTheory.SetCapacity.conjugate b) ∧
      _root_.MeasureTheory.SetCapacity.conjugate b Set.univ = 1 := by
  obtain ⟨hmon, huniv, hsup⟩ := isSupermodular_of_isBeliefFunction hb
  exact ⟨(isSubmodularCapacity_conjugate_iff hb.map_bot).mpr ⟨hmon, hsup⟩, by
    rw [_root_.MeasureTheory.SetCapacity.conjugate_univ_of_empty hb.map_bot, huniv]⟩

/-- Choquet integral of a plausibility function `SetCapacity.conjugate b` equals the supremum over
its upper additive core. -/
theorem choquetIntegral_conjugate_eq_sSup_additiveCore {b : Set Ω → ℝ} (hb : IsBeliefFunction b)
    (f : BoundedBorelMap Ω ℝ) :
    choquetIntegral (_root_.MeasureTheory.SetCapacity.conjugate b) f =
      sSup ((fun μ : BoundedCharge Ω ↦ μ.integral f) ''
        additiveCore (_root_.MeasureTheory.SetCapacity.conjugate b)) :=
  choquetIntegral_eq_sSup_additiveCore (isSubmodularCapacity_conjugate_of_isBeliefFunction hb).1 f

/-- Choquet integral of a belief function equals the infimum over its lower additive core. -/
theorem choquetIntegral_belief_eq_sInf_lowerAdditiveCore {b : Set Ω → ℝ} (hb : IsBeliefFunction b)
    (f : BoundedBorelMap Ω ℝ) :
    choquetIntegral b f =
      sInf ((fun μ : BoundedCharge Ω ↦ μ.integral f) '' lowerAdditiveCore b) := by
  obtain ⟨hmon, _, hsup⟩ := isSupermodular_of_isBeliefFunction hb
  exact choquetIntegral_eq_sInf_lowerAdditiveCore hmon hsup f

/-! #### Concrete Finite Dempster–Shafer Example on `Fin 3` -/

/-- A concrete basic probability assignment on `Fin 3` assigning mass `1/4` to `{0}`, `1/2` to
`{0, 1}`, and `1/4` to `Set.univ`. -/
def fin3ExampleMass (A : Set (Fin 3)) : ℝ :=
  @ite ℝ (A = ({0} : Set (Fin 3))) (Classical.propDecidable _) (1 / 4 : ℝ)
    (@ite ℝ (A = ({0, 1} : Set (Fin 3))) (Classical.propDecidable _) (1 / 2 : ℝ)
      (@ite ℝ (A = Set.univ) (Classical.propDecidable _) (1 / 4 : ℝ) 0))

/-- Pointwise evaluation formula for `fin3ExampleMass`. -/
theorem fin3ExampleMass_apply (A : Set (Fin 3)) :
    fin3ExampleMass A =
      @ite ℝ (A = ({0} : Set (Fin 3))) (Classical.propDecidable _) (1 / 4 : ℝ)
        (@ite ℝ (A = ({0, 1} : Set (Fin 3))) (Classical.propDecidable _) (1 / 2 : ℝ)
          (@ite ℝ (A = Set.univ) (Classical.propDecidable _) (1 / 4 : ℝ) 0)) := by
  rw [fin3ExampleMass]

private lemma fin3_sets_ne :
    ({0} : Set (Fin 3)) ≠ {0, 1} ∧ ({0} : Set (Fin 3)) ≠ Set.univ ∧
      ({0, 1} : Set (Fin 3)) ≠ Set.univ ∧ ({0} : Set (Fin 3)) ≠ ∅ ∧
      ({0, 1} : Set (Fin 3)) ≠ ∅ ∧ (Set.univ : Set (Fin 3)) ≠ ∅ :=
  ⟨fun h ↦ by have := Set.ext_iff.mp h 1; simp at this,
   fun h ↦ by have := Set.ext_iff.mp h 1; simp at this,
   fun h ↦ by have := Set.ext_iff.mp h 2; simp at this, Set.singleton_ne_empty _,
   fun h ↦ by have := Set.ext_iff.mp h 0; simp at this, Set.univ_nonempty.ne_empty⟩

private lemma fin3ExampleMass_of_ne {A : Set (Fin 3)} (h1 : A ≠ {0}) (h2 : A ≠ {0, 1})
    (h3 : A ≠ Set.univ) : fin3ExampleMass A = 0 := by
  rw [fin3ExampleMass_apply]
  split_ifs
  · exact absurd ‹A = ({0} : Set (Fin 3))› h1
  · rfl

private lemma fin3ExampleMass_singleton0 : fin3ExampleMass {0} = 1 / 4 := by
  rw [fin3ExampleMass_apply]
  split_ifs
  · norm_num
  · exact absurd rfl ‹({0} : Set (Fin 3)) ≠ {0}›
  · exact absurd rfl ‹({0} : Set (Fin 3)) ≠ {0}›
  · exact absurd rfl ‹({0} : Set (Fin 3)) ≠ {0}›

private lemma fin3ExampleMass_pair01 : fin3ExampleMass {0, 1} = 1 / 2 := by
  have h01 := fin3_sets_ne.1
  rw [fin3ExampleMass_apply]
  split_ifs with ha
  · exact absurd ha.symm h01
  · norm_num
  · exact absurd rfl ‹_›
  · exact absurd rfl ‹_›

private lemma fin3ExampleMass_univ : fin3ExampleMass Set.univ = 1 / 4 := by
  have h0u := fin3_sets_ne.2.1
  have h1u := fin3_sets_ne.2.2.1
  rw [fin3ExampleMass_apply]
  split_ifs with ha hb
  · exact absurd ha.symm h0u
  · exact absurd hb.symm h1u
  · norm_num
  · exact absurd rfl ‹_›

private lemma tsum_fin3_support (g : Set (Fin 3) → ℝ)
    (hsupp : ∀ A : Set (Fin 3), A ≠ {0} → A ≠ {0, 1} → A ≠ Set.univ → g A = 0) :
    ∑' A : Set (Fin 3), g A = g {0} + g {0, 1} + g Set.univ := by
  classical
  obtain ⟨h01, h0u, h1u, _, _, _⟩ := fin3_sets_ne
  let s : Finset (Set (Fin 3)) := {({0} : Set (Fin 3)), {0, 1}, Set.univ}
  rw [tsum_eq_sum (s := s) fun A hA ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hA
    exact hsupp A hA.1 hA.2.1 hA.2.2]
  have h1 : ({0} : Set (Fin 3)) ∉ ({({0, 1} : Set (Fin 3)), Set.univ} : Finset _) := by
    simp [h01, h0u]
  have h2 : ({0, 1} : Set (Fin 3)) ∉ ({(Set.univ : Set (Fin 3))} : Finset _) := by simp [h1u]
  rw [show s = insert ({0} : Set (Fin 3)) (insert {0, 1} {Set.univ}) from rfl,
    Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; ring

/-- `fin3ExampleMass` is a valid Shafer basic probability assignment on `Fin 3`. -/
theorem isBasicProbAssignment_fin3ExampleMass :
    IsBasicProbAssignment fin3ExampleMass := by
  rw [isBasicProbAssignment_iff]
  obtain ⟨_, _, _, h0e, h1e, hue⟩ := fin3_sets_ne
  refine ⟨fin3ExampleMass_of_ne h0e.symm h1e.symm hue.symm,
    fun A ↦ by rw [fin3ExampleMass_apply]; split_ifs <;> norm_num, ?_⟩
  rw [tsum_fin3_support _ fun A h1 h2 h3 ↦ fin3ExampleMass_of_ne h1 h2 h3,
    fin3ExampleMass_singleton0, fin3ExampleMass_pair01, fin3ExampleMass_univ]
  norm_num

/-- The belief function induced by `fin3ExampleMass` is a Dempster–Shafer belief function. -/
theorem isBeliefFunction_fin3ExampleBelief :
    IsBeliefFunction (beliefOfMass fin3ExampleMass) :=
  isBasicProbAssignment_fin3ExampleMass.isBeliefFunction_beliefOfMass

private lemma fin3_b_eq_sum (X : Set (Fin 3)) :
    beliefOfMass fin3ExampleMass X =
      Set.indicator {B : Set (Fin 3) | B ⊆ X} fin3ExampleMass {0} +
        Set.indicator {B : Set (Fin 3) | B ⊆ X} fin3ExampleMass {0, 1} +
        Set.indicator {B : Set (Fin 3) | B ⊆ X} fin3ExampleMass Set.univ := by
  rw [beliefOfMass_def]
  exact tsum_fin3_support _ fun B h1 h2 h3 ↦ by
    by_cases hBX : B ⊆ X
    · rw [Set.indicator_of_mem hBX, fin3ExampleMass_of_ne h1 h2 h3]
    · exact Set.indicator_of_notMem hBX _

private lemma fin3_b_eq_zero {X : Set (Fin 3)} (h0 : (0 : Fin 3) ∉ X) :
    beliefOfMass fin3ExampleMass X = 0 := by
  have h1 : ¬ ({0} : Set (Fin 3)) ⊆ X := fun h ↦ h0 (h rfl)
  have h2 : ¬ ({0, 1} : Set (Fin 3)) ⊆ X := fun h ↦ h0 (h (Or.inl rfl))
  have h3 : ¬ (Set.univ : Set (Fin 3)) ⊆ X := fun h ↦ h0 (h trivial)
  rw [fin3_b_eq_sum, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
    Set.indicator_of_notMem h3]; norm_num

private lemma fin3_b_singleton0 :
    beliefOfMass fin3ExampleMass ({0} : Set (Fin 3)) = 1 / 4 := by
  have h0 : ({0} : Set (Fin 3)) ⊆ {0} := Subset.rfl
  have h1 : ¬ ({0, 1} : Set (Fin 3)) ⊆ {0} := fun h ↦ by have := h (Or.inr rfl); simp at this
  have h2 : ¬ (Set.univ : Set (Fin 3)) ⊆ {0} := fun h ↦ by
    have := h (Set.mem_univ 1); simp at this
  rw [fin3_b_eq_sum, Set.indicator_of_mem h0, Set.indicator_of_notMem h1,
    Set.indicator_of_notMem h2, fin3ExampleMass_singleton0]; norm_num

private lemma fin3_b_pair01 :
    beliefOfMass fin3ExampleMass ({0, 1} : Set (Fin 3)) = 3 / 4 := by
  have h0 : ({0} : Set (Fin 3)) ⊆ {0, 1} := fun _ hx ↦ Or.inl hx
  have h1 : ({0, 1} : Set (Fin 3)) ⊆ {0, 1} := Subset.rfl
  have h2 : ¬ (Set.univ : Set (Fin 3)) ⊆ {0, 1} := fun h ↦ by
    have := h (Set.mem_univ 2); simp at this
  rw [fin3_b_eq_sum, Set.indicator_of_mem h0, Set.indicator_of_mem h1,
    Set.indicator_of_notMem h2, fin3ExampleMass_singleton0, fin3ExampleMass_pair01]; norm_num

/-- Concrete separation witness on `Fin 3`: `beliefOfMass fin3ExampleMass` is a non-additive
supermodular belief function whose conjugate plausibility `SetCapacity.conjugate b` is a
submodular capacity, and their Choquet integrals on `{1, 2}.indicator 1 + {2}.indicator 1`
take values `0` and `1` respectively. -/
theorem fin3ExampleBelief_nonadditive_separation :
    let b := beliefOfMass fin3ExampleMass
    let pl := _root_.MeasureTheory.SetCapacity.conjugate b
    let f : Fin 3 → ℝ := ({1, 2} : Set (Fin 3)).indicator 1 + ({2} : Set (Fin 3)).indicator 1
    IsBeliefFunction b ∧
      ¬ IsFinitelyAdditive b ∧
      _root_.MeasureTheory.SetCapacity.IsSupermodular b ∧
      IsSubmodularCapacity pl ∧
      choquetIntegral b f = 0 ∧
      choquetIntegral pl f = 1 := by
  dsimp only
  have hb := isBeliefFunction_fin3ExampleBelief
  have hnot_add : ¬ IsFinitelyAdditive (beliefOfMass fin3ExampleMass) := fun hadd ↦ by
    have hsup := hadd.map_sup_disjoint (Set.disjoint_singleton.mpr (by decide : (0 : Fin 3) ≠ 1))
    rw [show ({0} : Set (Fin 3)) ⊔ {1} = {0, 1} from by ext x; simp [or_comm],
      fin3_b_pair01, fin3_b_singleton0,
      fin3_b_eq_zero (by simp : (0 : Fin 3) ∉ ({1} : Set (Fin 3)))] at hsup
    norm_num at hsup
  have hU : ({1, 2} : Set (Fin 3)) ∪ {2} = {1, 2} := by ext x; simp
  have hI : ({1, 2} : Set (Fin 3)) ∩ {2} = {2} := by ext x; simp
  have hcompl12 : ({1, 2} : Set (Fin 3))ᶜ = {0} := by ext x; fin_cases x <;> simp
  have hcompl2 : ({2} : Set (Fin 3))ᶜ = {0, 1} := by ext x; fin_cases x <;> simp
  refine ⟨hb, hnot_add, (isSupermodular_of_isBeliefFunction hb).2.2,
    (isSubmodularCapacity_conjugate_of_isBeliefFunction hb).1, ?_, ?_⟩
  · rw [choquetIntegral_indicator_add_indicator hb.map_bot, hU, hI,
      fin3_b_eq_zero (by simp : (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3))),
      fin3_b_eq_zero (by simp : (0 : Fin 3) ∉ ({2} : Set (Fin 3))), add_zero]
  · have hbu : beliefOfMass fin3ExampleMass Set.univ = 1 := hb.map_top
    rw [choquetIntegral_indicator_add_indicator
      (_root_.MeasureTheory.SetCapacity.conjugate_empty _), hU, hI]
    simp only [_root_.MeasureTheory.SetCapacity.conjugate_apply, hbu, hcompl12, hcompl2,
      fin3_b_singleton0, fin3_b_pair01]
    norm_num

/-! #### Sharpness Witness: A Supermodular Capacity on `Fin 3` Failing 3-Monotonicity -/

private def fin3Card (A : Set (Fin 3)) : ℕ := by
  classical exact (Finset.univ.filter (· ∈ A)).card

private def fin3TwoMonotoneNotBelief (A : Set (Fin 3)) : ℝ :=
  if fin3Card A ≤ 1 then 0 else if fin3Card A = 2 then (1 / 2 : ℝ) else 1

/-- **Sharpness of Dempster–Shafer inclusion**: there exists a normalized monotone supermodular
capacity on `Fin 3` (`v Set.univ = 1`) that is not a Dempster–Shafer belief function (it
violates 3-monotonicity on the three two-element subsets of `Fin 3`), establishing the strict
inclusion of belief functions in 2-monotone capacities. -/
theorem exists_isSupermodularCapacity_not_isBeliefFunction_fin3 :
    ∃ v : Set (Fin 3) → ℝ,
      IsMonotoneCapacity v ∧ v Set.univ = 1 ∧
        _root_.MeasureTheory.SetCapacity.IsSupermodular v ∧ ¬ IsBeliefFunction v := by
  classical
  have hcard_eq : ∀ A : Set (Fin 3), fin3Card A = (Finset.univ.filter (· ∈ A)).card := fun A ↦ by
    simp only [fin3Card]
  have hmon : IsMonotoneCapacity fin3TwoMonotoneNotBelief :=
    ⟨by simp [fin3TwoMonotoneNotBelief, hcard_eq], fun A B _ _ hAB ↦ by
      have hc : fin3Card A ≤ fin3Card B := by
        rw [hcard_eq, hcard_eq]
        exact Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hAB hx
      simp only [fin3TwoMonotoneNotBelief]
      split_ifs <;> first | (norm_num; done) | omega⟩
  have hv_univ : fin3TwoMonotoneNotBelief Set.univ = 1 := by
    simp [fin3TwoMonotoneNotBelief, hcard_eq]
  refine ⟨fin3TwoMonotoneNotBelief, hmon, hv_univ,
    _root_.MeasureTheory.SetCapacity.isSupermodular_iff.mpr fun A B _ _ ↦ ?_, fun hbel ↦ ?_⟩
  · let sA := Finset.univ.filter (· ∈ A)
    let sB := Finset.univ.filter (· ∈ B)
    have hA_eq : fin3Card A = sA.card := hcard_eq A
    have hB_eq : fin3Card B = sB.card := hcard_eq B
    have hU : fin3Card (A ∪ B) = (sA ∪ sB).card := by
      rw [hcard_eq]; congr 1; ext x; simp [sA, sB]
    have hI : fin3Card (A ∩ B) = (sA ∩ sB).card := by
      rw [hcard_eq]; congr 1; ext x; simp [sA, sB]
    have hle : ∀ s : Finset (Fin 3), s.card ≤ 3 := fun s ↦ by simpa using Finset.card_le_univ s
    have := Finset.card_union_add_card_inter sA sB
    have := hle sA; have := hle sB; have := hle (sA ∪ sB)
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := sA) (s₂ := sB))
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := sA) (s₂ := sB))
    have := Finset.card_le_card (Finset.subset_union_left (s₁ := sA) (s₂ := sB))
    have := Finset.card_le_card (Finset.subset_union_right (s₁ := sA) (s₂ := sB))
    simp only [fin3TwoMonotoneNotBelief, hU, hI, hA_eq, hB_eq]
    split_ifs <;> first | (norm_num; done) | omega
  · let A : Fin 3 → Set (Fin 3) := fun i ↦ ({i} : Set (Fin 3))ᶜ
    have hie := hbel.inclusionExclusion_le (s := (Finset.univ : Finset (Fin 3)))
      Finset.univ_nonempty A
    have hsup : (Finset.univ : Finset (Fin 3)).sup A = Set.univ := by
      rw [Finset.sup_set_eq_biUnion]; ext x
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_univ, iff_true, A,
        Set.mem_compl_iff, Set.mem_singleton_iff]
      fin_cases x <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
    have hterm : ∀ J ∈ (Finset.univ : Finset (Fin 3)).powerset.erase ∅,
        (-1 : ℝ) ^ (J.card + 1) * fin3TwoMonotoneNotBelief (J.inf A) =
          if J.card = 1 then (1 / 2 : ℝ) else 0 := by
      intro J hJ
      have hinf : Finset.univ.filter (· ∈ J.inf A) = Finset.univ \ J := by
        rw [Finset.inf_set_eq_iInter]; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Set.mem_iInter, A, Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun hx hxJ ↦ hx x hxJ rfl, fun hx i hi hxi ↦ hx (hxi ▸ hi)⟩
      have hcard_inf : fin3Card (J.inf A) = 3 - J.card := by
        rw [hcard_eq, hinf, Finset.card_sdiff_of_subset (Finset.subset_univ J),
          Finset.card_univ, Fintype.card_fin]
      have hJ_pos : 1 ≤ J.card :=
        Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1)
      simp only [fin3TwoMonotoneNotBelief, hcard_inf]
      by_cases hJ1 : J.card = 1
      · simp [hJ1]
      · simp [hJ1, show 3 - J.card ≤ 1 by omega]
    rw [hsup, hv_univ, Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, show (((Finset.univ : Finset (Fin 3)).powerset.erase ∅).filter
        fun J ↦ J.card = 1).card = 3 by decide] at hie
    norm_num at hie

end DempsterShafer

end PaperLib.MeasureTheory.SetCapacity
