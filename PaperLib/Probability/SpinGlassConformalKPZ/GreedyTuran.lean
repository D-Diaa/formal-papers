module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Greedy Turán Integral Inequality on Probability Spaces

Under standard Lean axioms, measure-theoretic induction proving the Turán-type degree-power
inequality for
measurable symmetric graphs on a probability space `(X, ν)`:

If the `(k + 1)`-vertex independent-set event in `S ⊆ X` has `ν^{⊗(k + 1)}`-measure zero, then
for every `m : ℕ`,
`∫ x in S, (1 - w x) ^ m ∂ν ≤ k / (m + 1)`,
where `w x = ν.real {y | (x, y) ∈ E}` is the normalized degree of `x`.

## Main declarations

* `ProbabilityTheory.graphDegree`
* `ProbabilityTheory.graphIndepSet`
* `ProbabilityTheory.integral_one_sub_graphDegree_pow_le`
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

section GreedyTuran

variable {X : Type*}

/-- The `k`-tuple independent-set event inside `S` for the relation `E ⊆ X × X`:
tuples `x : Fin k → X` in `S` with `(x i, x j) ∉ E` for all `i ≠ j`. -/
def graphIndepSet (k : ℕ) (E : Set (X × X)) (S : Set X) : Set (Fin k → X) :=
  {x | (∀ i : Fin k, x i ∈ S) ∧ ∀ i j : Fin k, i ≠ j → (x i, x j) ∉ E}

/-- Definitional unfolding of `graphIndepSet`. -/
lemma graphIndepSet_def (k : ℕ) (E : Set (X × X)) (S : Set X) :
    graphIndepSet k E S =
      {x | (∀ i : Fin k, x i ∈ S) ∧ ∀ i j : Fin k, i ≠ j → (x i, x j) ∉ E} := by rfl

/-- Membership characterization for `graphIndepSet`. -/
@[simp, grind =] lemma mem_graphIndepSet_iff {k : ℕ} {E : Set (X × X)} {S : Set X}
    {x : Fin k → X} :
    x ∈ graphIndepSet k E S ↔
      (∀ i : Fin k, x i ∈ S) ∧ ∀ i j : Fin k, i ≠ j → (x i, x j) ∉ E := by rfl

variable [MeasurableSpace X]

/-- Normalized degree `w_E(x) = ν.real {y | (x, y) ∈ E}` of `x` in a measurable relation
`E ⊆ X × X` under a measure `ν`. -/
noncomputable def graphDegree (ν : Measure X) (E : Set (X × X)) (x : X) : ℝ :=
  ν.real {y : X | (x, y) ∈ E}

/-- Definitional unfolding of `graphDegree`. -/
lemma graphDegree_def (ν : Measure X) (E : Set (X × X)) (x : X) :
    graphDegree ν E x = ν.real {y : X | (x, y) ∈ E} := by rfl

/-- Pointwise evaluation of `graphDegree`. -/
@[simp, grind =] lemma graphDegree_apply (ν : Measure X) (E : Set (X × X)) (x : X) :
    graphDegree ν E x = ν.real {y : X | (x, y) ∈ E} := by rfl

/-- `graphIndepSet k E S` is measurable whenever `E` and `S` are measurable. -/
lemma measurableSet_graphIndepSet (k : ℕ) {E : Set (X × X)} (hE : MeasurableSet E)
    {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (graphIndepSet k E S) := by
  have h1 : MeasurableSet {x : Fin k → X | ∀ i : Fin k, x i ∈ S} := by
    have heq : {x : Fin k → X | ∀ i : Fin k, x i ∈ S} =
        ⋂ i : Fin k, (fun x : Fin k → X ↦ x i) ⁻¹' S := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ hS.preimage (measurable_pi_apply i)
  have h2 : MeasurableSet {x : Fin k → X | ∀ i j : Fin k, i ≠ j → (x i, x j) ∉ E} := by
    have heq : {x : Fin k → X | ∀ i j : Fin k, i ≠ j → (x i, x j) ∉ E} =
        ⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≠ j),
          (fun x : Fin k → X ↦ (x i, x j)) ⁻¹' Eᶜ := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦
        hE.compl.preimage ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  exact h1.inter h2

/-- `graphDegree ν E` is measurable whenever `ν` is `SFinite` and `E` is measurable. -/
lemma measurable_graphDegree (ν : Measure X) [SFinite ν] {E : Set (X × X)}
    (hE : MeasurableSet E) :
    Measurable (graphDegree ν E) := by
  have heq : graphDegree ν E = fun x ↦ (ν (Prod.mk x ⁻¹' E)).toReal := by
    ext x
    simp [graphDegree_apply, Measure.real, Set.preimage]
  rw [heq]
  exact (measurable_measure_prodMk_left hE).ennreal_toReal

/-- `graphDegree ν E x` lies in `[0, 1]` for a probability measure `ν`. -/
lemma graphDegree_mem_Icc (ν : Measure X) [IsProbabilityMeasure ν] (E : Set (X × X)) (x : X) :
    0 ≤ graphDegree ν E x ∧ graphDegree ν E x ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [graphDegree_apply]
  exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

private lemma mul_one_sub_pow_le_inv_succ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    t * (1 - t) ^ m ≤ 1 / ((m : ℝ) + 1) := by
  have h1 : (t + (1 - t)) ^ (m + 1) = 1 := by ring_nf
  rw [add_pow] at h1
  have hnonneg : ∀ i ∈ Finset.range (m + 2),
      0 ≤ t ^ i * (1 - t) ^ (m + 1 - i) * ((m + 1).choose i : ℝ) := fun i _ ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    positivity
  have hmem : 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum hnonneg hmem
  rw [h1, pow_one, show m + 1 - 1 = m from rfl, Nat.choose_one_right, Nat.cast_add,
    Nat.cast_one] at hle
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos]
  linarith

private lemma exists_essInf_on_set (ν : Measure X)
    {w : X → ℝ} (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1)
    {S : Set X} (hSpos : 0 < ν S) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (∀ᵐ x ∂ν, x ∈ S → t ≤ w x) ∧
      ∀ ε : ℝ, 0 < ε → 0 < ν {x | x ∈ S ∧ w x ≤ t + ε} := by
  let A : Set ℝ := {a : ℝ | ν {x | x ∈ S ∧ w x < a} = 0}
  have h0A : (0 : ℝ) ∈ A := by
    have hempty : {x : X | x ∈ S ∧ w x < 0} = ∅ := by
      ext x; simp [not_lt_of_ge (h0 x)]
    simp [A, hempty]
  have hbdd : ∀ a ∈ A, a ≤ 1 := by
    intro a ha
    by_contra hgt
    have h1lt : 1 < a := lt_of_not_ge hgt
    have heq : {x : X | x ∈ S ∧ w x < a} = S := by
      ext x
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, lt_of_le_of_lt (h1 x) h1lt⟩⟩
    have hzero : ν S = 0 := by simpa [A, heq] using ha
    exact hSpos.ne' hzero
  let t : ℝ := sSup A
  have ht0 : 0 ≤ t := le_csSup ⟨1, hbdd⟩ h0A
  have ht1 : t ≤ 1 := csSup_le ⟨0, h0A⟩ hbdd
  have hnull : ν {x | x ∈ S ∧ w x < t} = 0 := by
    have hsub : {x | x ∈ S ∧ w x < t} ⊆ ⋃ n : ℕ, {x | x ∈ S ∧ w x < t - 1 / ((n : ℝ) + 1)} := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
      refine mem_iUnion.mpr ⟨n, hx.1, ?_⟩
      linarith
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
    have hlt : t - 1 / ((n : ℝ) + 1) < t := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨a, haA, ha_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hlt
    have ha0 : ν {x | x ∈ S ∧ w x < a} = 0 := haA
    have hsub' : {x | x ∈ S ∧ w x < t - 1 / ((n : ℝ) + 1)} ⊆ {x | x ∈ S ∧ w x < a} :=
      fun x hx ↦ ⟨hx.1, lt_trans hx.2 ha_gt⟩
    exact measure_mono_null hsub' ha0
  have hae : ∀ᵐ x ∂ν, x ∈ S → t ≤ w x := by
    rw [ae_iff]
    have heq : {x : X | ¬ (x ∈ S → t ≤ w x)} = {x | x ∈ S ∧ w x < t} := by
      ext x; simp [not_le]
    rw [heq]
    exact hnull
  refine ⟨t, ht0, ht1, hae, fun ε hε ↦ ?_⟩
  have hnotA : t + ε ∉ A := by
    intro hmem
    have hle := le_csSup ⟨1, hbdd⟩ hmem
    linarith
  have hne : ν {x | x ∈ S ∧ w x < t + ε} ≠ 0 := hnotA
  have hpos_lt : 0 < ν {x | x ∈ S ∧ w x < t + ε} := pos_iff_ne_zero.mpr hne
  exact lt_of_lt_of_le hpos_lt (measure_mono fun x hx ↦ ⟨hx.1, hx.2.le⟩)

private lemma graphIndepSet_succ_ae_zero (ν : Measure X) [IsProbabilityMeasure ν]
    {E : Set (X × X)} (hE : MeasurableSet E) (hsym : ∀ x y, (x, y) ∈ E → (y, x) ∈ E)
    {S : Set X} (hS : MeasurableSet S) {k : ℕ}
    (hzero : (Measure.pi fun _ : Fin (k + 1) ↦ ν) (graphIndepSet (k + 1) E S) = 0) :
    ∀ᵐ x₀ ∂ν, x₀ ∈ S →
      (Measure.pi fun _ : Fin k ↦ ν) (graphIndepSet k E (S \ {y | (x₀, y) ∈ E})) = 0 := by
  let μk : Measure (Fin k → X) := Measure.pi fun _ : Fin k ↦ ν
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ X) 0
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) 0
  let T : Set (X × (Fin k → X)) := e '' graphIndepSet (k + 1) E S
  have hT_meas : MeasurableSet T :=
    e.measurableSet_image.mpr (measurableSet_graphIndepSet (k + 1) hE hS)
  have hpre : e ⁻¹' T = graphIndepSet (k + 1) E S := e.preimage_image _
  have hprod_zero : (ν.prod μk) T = 0 := by
    have h1 := hmp.measure_preimage hT_meas.nullMeasurableSet
    rw [hpre] at h1
    exact h1.symm.trans hzero
  rw [Measure.prod_apply hT_meas] at hprod_zero
  have hae : ∀ᵐ x₀ ∂ν, μk (Prod.mk x₀ ⁻¹' T) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hT_meas)).mp hprod_zero
  filter_upwards [hae] with x₀ hx₀ hx₀S
  have hslice : Prod.mk x₀ ⁻¹' T = graphIndepSet k E (S \ {y | (x₀, y) ∈ E}) := by
    ext y
    simp only [mem_preimage, T, mem_image, mem_graphIndepSet_iff, mem_sdiff, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, heq⟩
      have hfst : x 0 = x₀ := by
        simpa [e, MeasurableEquiv.piFinSuccAbove] using congrArg Prod.fst heq
      have hsnd : ∀ i : Fin k, x i.succ = y i := fun i ↦ by
        have h := congrFun (congrArg Prod.snd heq) i
        simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.tail] using h
      refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
      · rw [← hsnd i]; exact hx.1 i.succ
      · rw [← hfst, ← hsnd i]
        exact hx.2 0 i.succ (Fin.succ_ne_zero i).symm
      · rw [← hsnd i, ← hsnd j]
        exact hx.2 i.succ j.succ (Fin.succ_injective k |>.ne hij)
    · rintro ⟨hyS, hyE⟩
      refine ⟨Fin.cons x₀ y, ⟨?_, ?_⟩, ?_⟩
      · intro i
        exact Fin.cases hx₀S (fun j ↦ (hyS j).1) i
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (hij rfl).elim
          | succ j' => simpa using (hyS j').2
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact fun hmem ↦ (hyS i').2 (hsym _ _ hmem)
          | succ j' =>
            exact hyE i' j' (fun heq ↦ hij (congrArg Fin.succ heq))
      · refine Prod.ext ?_ ?_
        · simp [e, MeasurableEquiv.piFinSuccAbove]
        · ext i
          simp [e, MeasurableEquiv.piFinSuccAbove]
  rwa [← hslice]

/-- **Greedy Turán Integral Inequality**: on any probability space `(X, ν)` with measurable
symmetric graph `E ⊆ X × X` and measurable vertex set `S ⊆ X`, if the `(k + 1)`-vertex
independent-set event in `S` has `ν^{⊗(k + 1)}`-measure zero, then for every `m : ℕ`,
`∫ x in S, (1 - graphDegree ν E x) ^ m ∂ν ≤ k / (m + 1)`. -/
theorem integral_one_sub_graphDegree_pow_le (ν : Measure X) [IsProbabilityMeasure ν]
    {E : Set (X × X)} (hE : MeasurableSet E) (hsym : ∀ x y, (x, y) ∈ E → (y, x) ∈ E)
    (k : ℕ) :
    ∀ {S : Set X}, MeasurableSet S →
      (Measure.pi fun _ : Fin (k + 1) ↦ ν) (graphIndepSet (k + 1) E S) = 0 →
      ∀ m : ℕ, ∫ x in S, (1 - graphDegree ν E x) ^ m ∂ν ≤ (k : ℝ) / ((m : ℝ) + 1) := by
  have hw_meas : Measurable (graphDegree ν E) := measurable_graphDegree ν hE
  have hw0 : ∀ x, 0 ≤ graphDegree ν E x := fun x ↦ (graphDegree_mem_Icc ν E x).1
  have hw1 : ∀ x, graphDegree ν E x ≤ 1 := fun x ↦ (graphDegree_mem_Icc ν E x).2
  induction k with
  | zero =>
    intro S hS hzero m
    have hνS : ν S = 0 := by
      have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) X)
          (Measure.pi fun _ : Fin 1 ↦ ν) ν :=
        measurePreserving_funUnique ν (Fin 1)
      have hpre : MeasurableEquiv.funUnique (Fin 1) X ⁻¹' S = graphIndepSet 1 E S := by
        ext x
        simp only [Set.mem_preimage, mem_graphIndepSet_iff]
        constructor
        · intro hx
          have hx0 : x 0 ∈ S := hx
          exact ⟨fun i ↦ by simpa [Fin.eq_zero i] using hx0, fun i j hij ↦
            (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩
        · intro hx
          exact hx.1 0
      have h1 := hmp.measure_preimage hS.nullMeasurableSet
      rw [hpre] at h1
      exact h1.symm.trans hzero
    rw [Nat.cast_zero, zero_div]
    rw [Measure.restrict_eq_zero.mpr hνS, integral_zero_measure]
  | succ k ih =>
    intro S hS hzero m
    by_cases hSzero : ν S = 0
    · rw [Measure.restrict_eq_zero.mpr hSzero, integral_zero_measure]
      positivity
    · have hSpos : 0 < ν S := pos_iff_ne_zero.mpr hSzero
      obtain ⟨t, ht0, ht1, hae_t, hpos_t⟩ := exists_essInf_on_set ν hw0 hw1 hSpos
      have hae_slice := graphIndepSet_succ_ae_zero ν hE hsym hS hzero
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hGpos : 0 < ν {x | x ∈ S ∧ graphDegree ν E x ≤ t + ε} := hpos_t ε hε
      have hexists : ∃ x₀, x₀ ∈ S ∧ graphDegree ν E x₀ ≤ t + ε ∧
          (Measure.pi fun _ : Fin (k + 1) ↦ ν)
            (graphIndepSet (k + 1) E (S \ {y | (x₀, y) ∈ E})) = 0 := by
        by_contra hno
        have hsub : {x | x ∈ S ∧ graphDegree ν E x ≤ t + ε} ⊆
            {x | ¬ (x ∈ S → (Measure.pi fun _ : Fin (k + 1) ↦ ν)
              (graphIndepSet (k + 1) E (S \ {y | (x, y) ∈ E})) = 0)} := by
          intro x hx h_imp
          exact hno ⟨x, hx.1, hx.2, h_imp hx.1⟩
        have hnull : ν {x | x ∈ S ∧ graphDegree ν E x ≤ t + ε} = 0 :=
          measure_mono_null hsub (ae_iff.mp hae_slice)
        exact hGpos.ne' hnull
      obtain ⟨x₀, hx₀S, hx₀_deg, hx₀_zero⟩ := hexists
      let B : Set X := {y | (x₀, y) ∈ E}
      have hB : MeasurableSet B := hE.preimage (measurable_const.prodMk measurable_id)
      have hint_f : Integrable (fun x ↦ (1 - graphDegree ν E x) ^ m) ν := by
        refine Integrable.of_bound ((measurable_const.sub hw_meas).pow_const m).aestronglyMeasurable
          1 (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (hw1 x)) m)]
        exact pow_le_one₀ (sub_nonneg.mpr (hw1 x)) (by linarith [hw0 x])
      have hsplit : S = (S \ B) ∪ (S ∩ B) := by ext x; by_cases hx : x ∈ B <;> simp
      have hdisj : Disjoint (S \ B) (S ∩ B) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
      have hadd : ∫ x in S, (1 - graphDegree ν E x) ^ m ∂ν =
          (∫ x in S \ B, (1 - graphDegree ν E x) ^ m ∂ν) +
            ∫ x in S ∩ B, (1 - graphDegree ν E x) ^ m ∂ν := by
        conv_lhs => rw [hsplit]
        exact setIntegral_union hdisj (hS.inter hB) hint_f.integrableOn hint_f.integrableOn
      have hpart1 : ∫ x in S \ B, (1 - graphDegree ν E x) ^ m ∂ν ≤ (k : ℝ) / ((m : ℝ) + 1) :=
        ih (hS.diff hB) hx₀_zero m
      have hpart2 : ∫ x in S ∩ B, (1 - graphDegree ν E x) ^ m ∂ν ≤
          1 / ((m : ℝ) + 1) + ε := by
        have hae_SB : ∀ᵐ x ∂(ν.restrict (S ∩ B)),
            (1 - graphDegree ν E x) ^ m ≤ (1 - t) ^ m := by
          rw [ae_restrict_iff' (hS.inter hB)]
          filter_upwards [hae_t] with x hx hxSB
          have htx : t ≤ graphDegree ν E x := hx hxSB.1
          exact pow_le_pow_left₀ (sub_nonneg.mpr (hw1 x)) (by linarith) m
        have hle_const : ∫ x in S ∩ B, (1 - graphDegree ν E x) ^ m ∂ν ≤
            ν.real (S ∩ B) * (1 - t) ^ m := by
          calc ∫ x in S ∩ B, (1 - graphDegree ν E x) ^ m ∂ν
              ≤ ∫ _x in S ∩ B, (1 - t) ^ m ∂ν :=
                integral_mono_ae hint_f.integrableOn (integrableOn_const (by simp)) hae_SB
            _ = ν.real (S ∩ B) * (1 - t) ^ m := by
                rw [setIntegral_const, smul_eq_mul]
        have hpow_nonneg : 0 ≤ (1 - t) ^ m := pow_nonneg (sub_nonneg.mpr ht1) m
        have hpow_le_one : (1 - t) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ht1) (by linarith)
        have hvol_le : ν.real (S ∩ B) ≤ graphDegree ν E x₀ :=
          measureReal_mono inter_subset_right
        calc ∫ x in S ∩ B, (1 - graphDegree ν E x) ^ m ∂ν
            ≤ ν.real (S ∩ B) * (1 - t) ^ m := hle_const
          _ ≤ graphDegree ν E x₀ * (1 - t) ^ m := mul_le_mul_of_nonneg_right hvol_le hpow_nonneg
          _ ≤ (t + ε) * (1 - t) ^ m := mul_le_mul_of_nonneg_right hx₀_deg hpow_nonneg
          _ = t * (1 - t) ^ m + ε * (1 - t) ^ m := by ring
          _ ≤ 1 / ((m : ℝ) + 1) + ε * 1 :=
              add_le_add (mul_one_sub_pow_le_inv_succ ht0 ht1 m)
                (mul_le_mul_of_nonneg_left hpow_le_one hε.le)
          _ = 1 / ((m : ℝ) + 1) + ε := by ring
      rw [hadd, Nat.cast_add, Nat.cast_one, add_div]
      linarith

end GreedyTuran

end ProbabilityTheory
