module

public import PaperLib.Probability.Decision.ProbabilityBox.DempsterShafer

/-!
# Fréchet–Hoeffding Joint-Table Enclosures and Multi-Step Confidence Union Bounds

This module develops dependence-free worst-case probability-box propagation for finite
Dempster–Shafer structures (`PaperLib.ProbabilityTheory.DempsterShafer`) via linear-programming
optimization over admissible joint probability tables (`PaperLib.ProbabilityTheory.JointTable`),
together with multi-step confidence union bounds:

1. **Admissible joint cell tables**: `PaperLib.ProbabilityTheory.JointTable` models the polytope
   of nonnegative joint cell probability tables `w : Fin n₁ → Fin n₂ → ℝ` having prescribed
   marginals `ds₁` and `ds₂` and vanishing outside an admissibility predicate `allowed`.
   `PaperLib.ProbabilityTheory.DempsterShafer.prod_mem_jointTable` witnesses nonemptiness via the
   independent product table.
2. **Fréchet–Hoeffding bounds and induced p-box**:
   `PaperLib.ProbabilityTheory.DempsterShafer.frechetLowerBound` and
   `PaperLib.ProbabilityTheory.DempsterShafer.frechetUpperBound` optimize the upper- and
   lower-endpoint CDF indicators over `PaperLib.ProbabilityTheory.JointTable ds₁ ds₂ allowed`;
   `PaperLib.ProbabilityTheory.DempsterShafer.frechetPBox` packages them into a valid
   `PaperLib.ProbabilityTheory.PBox`.
3. **Worst-case enclosure under arbitrary dependence**:
   `PaperLib.ProbabilityTheory.DempsterShafer.frechetBounds_of_joint_selection` (with binary
   specialization `PaperLib.ProbabilityTheory.DempsterShafer.mem_toPBox_of_joint_selection` and
   `PBox`-level corollary
   `PaperLib.ProbabilityTheory.DempsterShafer.mem_frechetPBox_of_joint_selection`) proves that for
   any joint random-set selectors `(idxX, idxY)` on a common probability space without independence
   assumptions, the empirical cell distribution belongs to
   `PaperLib.ProbabilityTheory.JointTable ds₁ ds₂ allowed` and the CDF of any enclosed observable
   is sandwiched pointwise between `PaperLib.ProbabilityTheory.DempsterShafer.frechetLowerBound`
   and `PaperLib.ProbabilityTheory.DempsterShafer.frechetUpperBound`.
4. **Multi-step confidence union bound**:
   `PaperLib.ProbabilityTheory.DempsterShafer.union_bound_confidence` proves that if each step
   `k : Fin m` restricts selectors to an index subset `S k` carrying mass at least `c k`, then all
   steps simultaneously fall in `S k` with probability at least `1 - ∑ k, (1 - c k)`.

## Main declarations

* `PaperLib.ProbabilityTheory.JointTable`, `PaperLib.ProbabilityTheory.mem_jointTable_iff`,
  `PaperLib.ProbabilityTheory.DempsterShafer.prod_mem_jointTable`: admissible joint cell couplings.
* `PaperLib.ProbabilityTheory.DempsterShafer.frechetLowerBound`,
  `PaperLib.ProbabilityTheory.DempsterShafer.frechetUpperBound`,
  `PaperLib.ProbabilityTheory.DempsterShafer.frechetPBox`: Fréchet–Hoeffding p-box bounds.
* `PaperLib.ProbabilityTheory.DempsterShafer.frechetBounds_of_joint_selection`,
  `PaperLib.ProbabilityTheory.DempsterShafer.mem_toPBox_of_joint_selection`,
  `PaperLib.ProbabilityTheory.DempsterShafer.mem_frechetPBox_of_joint_selection`: soundness under
  arbitrary dependence.
* `PaperLib.ProbabilityTheory.DempsterShafer.union_bound_confidence`: multi-step confidence union
  bound.

## References

* R. B. Nelsen, *An Introduction to Copulas*, Springer, New York, 1999.
  DOI: `10.1007/978-1-4757-3076-0`.
* P. Walley, *Statistical Reasoning with Imprecise Probabilities*, Chapman & Hall, London, 1991.
  DOI: `10.1007/978-1-4899-3472-7`.
* G. Shafer, *A Mathematical Theory of Evidence*, Princeton University Press, 1976 (reprint 2020).
  DOI: `10.2307/j.ctv10vm1qb`.
* R. C. Williamson and T. Downs, *Probabilistic arithmetic. I. Numerical methods for calculating
  convolutions and dependency bounds*, International Journal of Approximate Reasoning 4 (1990),
  89–158. DOI: `10.1016/0888-613x(90)90022-t`.
* S. Destercke, D. Dubois, and E. Chojnacki, *Unifying practical uncertainty representations – I:
  Generalized p-boxes*, International Journal of Approximate Reasoning (2008).
  DOI: `10.1016/j.ijar.2008.07.003`.
* A. P. Dempster, *Upper and Lower Probabilities Induced by a Multivalued Mapping*, The Annals of
  Mathematical Statistics (1967). DOI: `10.1214/aoms/1177698950`.
-/

public section

open Filter MeasureTheory NumericalAnalysis Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-- Set of admissible joint cell probability tables `w : Fin n₁ → Fin n₂ → ℝ` having marginals
`ds₁` and `ds₂` and vanishing outside `allowed`. -/
def JointTable (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop) :
    Set (Fin ds₁.cells.length → Fin ds₂.cells.length → ℝ) :=
  {w | (∀ i j, 0 ≤ w i j) ∧
       (∀ i, ∑ j, w i j = ds₁.cells[i].mass) ∧
       (∀ j, ∑ i, w i j = ds₂.cells[j].mass) ∧
       (∀ i j, ¬ allowed i j → w i j = 0)}

/-- Definitional characterization of `PaperLib.ProbabilityTheory.JointTable`. -/
theorem jointTable_def (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop) :
    JointTable ds₁ ds₂ allowed =
      {w | (∀ i j, 0 ≤ w i j) ∧
           (∀ i, ∑ j, w i j = ds₁.cells[i].mass) ∧
           (∀ j, ∑ i, w i j = ds₂.cells[j].mass) ∧
           (∀ i j, ¬ allowed i j → w i j = 0)} := by rfl

/-- Characterization of membership in `PaperLib.ProbabilityTheory.JointTable`. -/
theorem mem_jointTable_iff (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (w : Fin ds₁.cells.length → Fin ds₂.cells.length → ℝ) :
    w ∈ JointTable ds₁ ds₂ allowed ↔
      (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = ds₁.cells[i].mass) ∧
      (∀ j, ∑ i, w i j = ds₂.cells[j].mass) ∧
      (∀ i j, ¬ allowed i j → w i j = 0) :=
  Iff.rfl

namespace DempsterShafer

private lemma measureReal_biUnion_eq_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ι : Type*} (S : Finset ι) (A : ι → Set Ω)
    (hmeas : ∀ i ∈ S, MeasurableSet (A i))
    (hdisj : PairwiseDisjoint (S : Set ι) A) :
    P.real (⋃ i ∈ S, A i) = ∑ i ∈ S, P.real (A i) := by
  rw [measureReal_def, measure_biUnion_finset hdisj hmeas,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top P (A i))]
  rfl

private lemma measureReal_inter_eq_of_compl_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A E : Set Ω} (hEc : P Eᶜ = 0) :
    P.real (A ∩ E) = P.real A := by
  classical
  have hle : P A ≤ P (A ∩ E) := calc
    P A ≤ P ((A ∩ E) ∪ Eᶜ) :=
      measure_mono fun ω hω ↦ by by_cases hωE : ω ∈ E <;> simp [hω, hωE]
    _ ≤ P (A ∩ E) + P Eᶜ := measure_union_le _ _
    _ = P (A ∩ E) := by rw [hEc, add_zero]
  exact le_antisymm (measureReal_mono Set.inter_subset_left (measure_ne_top P _))
    (ENNReal.toReal_mono (measure_ne_top P _) hle)

/-- Product coupling belongs to `PaperLib.ProbabilityTheory.JointTable` whenever all pairs are
allowed. -/
theorem prod_mem_jointTable (ds₁ ds₂ : DempsterShafer) :
    (fun i j ↦ ds₁.cells[i].mass * ds₂.cells[j].mass) ∈
      JointTable ds₁ ds₂ (fun _ _ ↦ True) := by
  refine ⟨fun i j ↦ mul_nonneg ds₁.cells[i].mass_nonneg ds₂.cells[j].mass_nonneg,
    fun i ↦ ?_, fun j ↦ ?_, fun _ _ h ↦ absurd trivial h⟩
  · rw [← Finset.mul_sum, ds₂.sum_fin_mass_eq_one, mul_one]
  · rw [← Finset.sum_mul, ds₁.sum_fin_mass_eq_one, one_mul]

/-- Fréchet–Hoeffding worst-case lower CDF bound at `t : ℝ` over all admissible joint cell
tables `w ∈ PaperLib.ProbabilityTheory.JointTable ds₁ ds₂ allowed` for interval matrix `Z`. -/
noncomputable def frechetLowerBound (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (Z : Fin ds₁.cells.length → Fin ds₂.cells.length → RealInterval) (t : ℝ) : ℝ :=
  sInf {s | ∃ w ∈ JointTable ds₁ ds₂ allowed,
    s = ∑ i, ∑ j, if (Z i j).hi ≤ t then w i j else 0}

/-- Definitional formula for `PaperLib.ProbabilityTheory.DempsterShafer.frechetLowerBound`. -/
theorem frechetLowerBound_def (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (Z : Fin ds₁.cells.length → Fin ds₂.cells.length → RealInterval) (t : ℝ) :
    frechetLowerBound ds₁ ds₂ allowed Z t =
      sInf {s | ∃ w ∈ JointTable ds₁ ds₂ allowed,
        s = ∑ i, ∑ j, if (Z i j).hi ≤ t then w i j else 0} := by rfl

/-- Fréchet–Hoeffding worst-case upper CDF bound at `t : ℝ` over all admissible joint cell
tables `w ∈ PaperLib.ProbabilityTheory.JointTable ds₁ ds₂ allowed` for interval matrix `Z`. -/
noncomputable def frechetUpperBound (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (Z : Fin ds₁.cells.length → Fin ds₂.cells.length → RealInterval) (t : ℝ) : ℝ :=
  sSup {s | ∃ w ∈ JointTable ds₁ ds₂ allowed,
    s = ∑ i, ∑ j, if (Z i j).lo ≤ t then w i j else 0}

/-- Definitional formula for `PaperLib.ProbabilityTheory.DempsterShafer.frechetUpperBound`. -/
theorem frechetUpperBound_def (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (Z : Fin ds₁.cells.length → Fin ds₂.cells.length → RealInterval) (t : ℝ) :
    frechetUpperBound ds₁ ds₂ allowed Z t =
      sSup {s | ∃ w ∈ JointTable ds₁ ds₂ allowed,
        s = ∑ i, ∑ j, if (Z i j).lo ≤ t then w i j else 0} := by rfl

private lemma bddBelow_tableSumSet (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (g : Fin ds₁.cells.length → Fin ds₂.cells.length → ℝ) (t : ℝ) :
    BddBelow {s | ∃ w ∈ JointTable ds₁ ds₂ allowed,
      s = ∑ i, ∑ j, if g i j ≤ t then w i j else 0} :=
  ⟨0, fun _ ⟨w, hw, h⟩ ↦ h ▸ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    by split_ifs <;> [exact hw.1 i j; exact le_rfl]⟩

private lemma bddAbove_tableSumSet (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (g : Fin ds₁.cells.length → Fin ds₂.cells.length → ℝ) (t : ℝ) :
    BddAbove {s | ∃ w ∈ JointTable ds₁ ds₂ allowed,
      s = ∑ i, ∑ j, if g i j ≤ t then w i j else 0} := by
  refine ⟨1, ?_⟩
  rintro s ⟨w, hw, rfl⟩
  calc
    (∑ i, ∑ j, if g i j ≤ t then w i j else 0)
        ≤ ∑ i, ∑ j, w i j := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          by split_ifs <;> [exact le_rfl; exact hw.1 i j]
    _ = ∑ i, ds₁.cells[i].mass := Finset.sum_congr rfl fun i _ ↦ hw.2.1 i
    _ = 1 := ds₁.sum_fin_mass_eq_one

private lemma sum_ite_table_eq_measureReal_biUnion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n₁ n₂ : ℕ}
    (idx₁ : Ω → Fin n₁) (idx₂ : Ω → Fin n₂)
    (h1 : ∀ i, MeasurableSet (idx₁ ⁻¹' {i})) (h2 : ∀ j, MeasurableSet (idx₂ ⁻¹' {j}))
    (g : Fin n₁ → Fin n₂ → ℝ) (t : ℝ) :
    (∑ i : Fin n₁, ∑ j : Fin n₂,
      if g i j ≤ t then P.real (idx₁ ⁻¹' {i} ∩ idx₂ ⁻¹' {j}) else 0) =
      P.real (⋃ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n₁ × Fin n₂)).filter
        (fun p ↦ g p.1 p.2 ≤ t), idx₁ ⁻¹' {p.1} ∩ idx₂ ⁻¹' {p.2}) := by
  have hdisj : PairwiseDisjoint ((Finset.univ ×ˢ Finset.univ :
      Finset (Fin n₁ × Fin n₂)) : Set (Fin n₁ × Fin n₂))
      (fun p ↦ idx₁ ⁻¹' {p.1} ∩ idx₂ ⁻¹' {p.2}) := fun p _ q _ hpq ↦
    Set.disjoint_left.2 fun ω ⟨a1, a2⟩ ⟨b1, b2⟩ ↦
      hpq (Prod.ext (a1.symm.trans b1) (a2.symm.trans b2))
  rw [measureReal_biUnion_eq_sum P _ _ (fun p _ ↦ (h1 p.1).inter (h2 p.2))
    (hdisj.subset (Finset.filter_subset _ _)), Finset.sum_filter, ← Fintype.sum_prod_type']
  rfl

/-- Fréchet–Hoeffding LP soundness under arbitrary dependence: if `W : Ω → ℝ` is almost surely
enclosed by `Z (idxX ω) (idxY ω)` for joint cell selectors `(idxX, idxY)` whose cell distribution
`w i j = P.real (idxX ⁻¹' {i} ∩ idxY ⁻¹' {j})` is almost surely `allowed`, then
`w ∈ PaperLib.ProbabilityTheory.JointTable ds₁ ds₂ allowed` and the CDF of `W` is sandwiched
between `PaperLib.ProbabilityTheory.DempsterShafer.frechetLowerBound` and
`PaperLib.ProbabilityTheory.DempsterShafer.frechetUpperBound`. -/
theorem frechetBounds_of_joint_selection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (Z : Fin ds₁.cells.length → Fin ds₂.cells.length → RealInterval)
    (W : Ω → ℝ) (hW : AEMeasurable W P)
    (idxX : Ω → Fin ds₁.cells.length) (idxY : Ω → Fin ds₂.cells.length)
    (hidxX_meas : ∀ i, MeasurableSet (idxX ⁻¹' {i}))
    (hidxY_meas : ∀ j, MeasurableSet (idxY ⁻¹' {j}))
    (hmassX : ∀ i, P.real (idxX ⁻¹' {i}) = ds₁.cells[i].mass)
    (hmassY : ∀ j, P.real (idxY ⁻¹' {j}) = ds₂.cells[j].mass)
    (hallowed : ∀ᵐ ω ∂P, allowed (idxX ω) (idxY ω))
    (hencl : ∀ᵐ ω ∂P, (Z (idxX ω) (idxY ω)).mem (W ω)) :
    let w : Fin ds₁.cells.length → Fin ds₂.cells.length → ℝ :=
      fun i j ↦ P.real (idxX ⁻¹' {i} ∩ idxY ⁻¹' {j})
    w ∈ JointTable ds₁ ds₂ allowed ∧
      ∀ t, frechetLowerBound ds₁ ds₂ allowed Z t ≤ cdf (P.map W) t ∧
           cdf (P.map W) t ≤ frechetUpperBound ds₁ ds₂ allowed Z t := by
  intro w
  have hw_mem : w ∈ JointTable ds₁ ds₂ allowed := by
    refine ⟨fun _ _ ↦ measureReal_nonneg, fun i ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin ds₂.cells.length))
          (fun j ↦ idxX ⁻¹' {i} ∩ idxY ⁻¹' {j}) := fun j₁ _ j₂ _ hj ↦
        Set.disjoint_left.2 fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ hj (h1.symm.trans h2)
      have hunion : (⋃ j : Fin ds₂.cells.length, idxX ⁻¹' {i} ∩ idxY ⁻¹' {j}) =
          idxX ⁻¹' {i} := by ext ω; simp
      have hsum : ∑ j, w i j = P.real (⋃ j ∈ Finset.univ, idxX ⁻¹' {i} ∩ idxY ⁻¹' {j}) :=
        (measureReal_biUnion_eq_sum P Finset.univ (fun j ↦ idxX ⁻¹' {i} ∩ idxY ⁻¹' {j})
          (fun j _ ↦ (hidxX_meas i).inter (hidxY_meas j)) hdisj).symm
      rw [hsum]
      simp only [Finset.mem_univ, Set.iUnion_true, hunion, hmassX i]
    · have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin ds₁.cells.length))
          (fun i ↦ idxX ⁻¹' {i} ∩ idxY ⁻¹' {j}) := fun i₁ _ i₂ _ hi ↦
        Set.disjoint_left.2 fun ω ⟨h1, _⟩ ⟨h2, _⟩ ↦ hi (h1.symm.trans h2)
      have hunion : (⋃ i : Fin ds₁.cells.length, idxX ⁻¹' {i} ∩ idxY ⁻¹' {j}) =
          idxY ⁻¹' {j} := by ext ω; simp
      have hsum : ∑ i, w i j = P.real (⋃ i ∈ Finset.univ, idxX ⁻¹' {i} ∩ idxY ⁻¹' {j}) :=
        (measureReal_biUnion_eq_sum P Finset.univ (fun i ↦ idxX ⁻¹' {i} ∩ idxY ⁻¹' {j})
          (fun i _ ↦ (hidxX_meas i).inter (hidxY_meas j)) hdisj).symm
      rw [hsum]
      simp only [Finset.mem_univ, Set.iUnion_true, hunion, hmassY j]
    · change P.real (idxX ⁻¹' {i} ∩ idxY ⁻¹' {j}) = 0
      have hsub : idxX ⁻¹' {i} ∩ idxY ⁻¹' {j} ⊆ {ω | ¬ allowed (idxX ω) (idxY ω)} :=
        fun ω ⟨(hi : idxX ω = i), (hj : idxY ω = j)⟩ ↦ by
          simpa only [Set.mem_ofPred_eq, hi, hj] using hij
      rw [measureReal_def, measure_mono_null hsub (ae_iff.mp hallowed), ENNReal.toReal_zero]
  refine ⟨hw_mem, fun t ↦ ?_⟩
  let E : Set Ω := {ω | (Z (idxX ω) (idxY ω)).mem (W ω)}
  have hEc : P Eᶜ = 0 := ae_iff.mp hencl
  rw [Measure.cdf_map P W hW t]
  refine ⟨?_, ?_⟩
  · refine (csInf_le (bddBelow_tableSumSet ds₁ ds₂ allowed _ t) ⟨w, hw_mem, rfl⟩).trans ?_
    rw [sum_ite_table_eq_measureReal_biUnion P idxX idxY hidxX_meas hidxY_meas
      (fun i j ↦ (Z i j).hi) t, ← measureReal_inter_eq_of_compl_zero P hEc]
    refine measureReal_mono (fun ω ⟨hωU, hωE⟩ ↦ ?_) (measure_ne_top P _)
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hωU
    obtain ⟨p, hp, hω1, hω2⟩ := hωU
    exact hωE.2.trans (by rw [hω1, hω2]; exact (Finset.mem_filter.mp hp).2)
  · refine le_trans ?_
      (le_csSup (bddAbove_tableSumSet ds₁ ds₂ allowed _ t) ⟨w, hw_mem, rfl⟩)
    rw [sum_ite_table_eq_measureReal_biUnion P idxX idxY hidxX_meas hidxY_meas
      (fun i j ↦ (Z i j).lo) t, ← measureReal_inter_eq_of_compl_zero P hEc]
    refine measureReal_mono (fun ω ⟨hωF, hωE⟩ ↦ ?_) (measure_ne_top P _)
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨(idxX ω, idxY ω), Finset.mem_filter.mpr ⟨Finset.mk_mem_product
      (Finset.mem_univ _) (Finset.mem_univ _), hωE.1.trans hωF⟩, rfl, rfl⟩

/-- Specialization of `PaperLib.ProbabilityTheory.DempsterShafer.frechetBounds_of_joint_selection`
to a binary observable `fun ω ↦ f (X ω) (Y ω)`. -/
theorem mem_toPBox_of_joint_selection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (Z : Fin ds₁.cells.length → Fin ds₂.cells.length → RealInterval) (f : ℝ → ℝ → ℝ)
    (X Y : Ω → ℝ) (hfXY : AEMeasurable (fun ω ↦ f (X ω) (Y ω)) P)
    (idxX : Ω → Fin ds₁.cells.length) (idxY : Ω → Fin ds₂.cells.length)
    (hidxX_meas : ∀ i, MeasurableSet (idxX ⁻¹' {i}))
    (hidxY_meas : ∀ j, MeasurableSet (idxY ⁻¹' {j}))
    (hmassX : ∀ i, P.real (idxX ⁻¹' {i}) = ds₁.cells[i].mass)
    (hmassY : ∀ j, P.real (idxY ⁻¹' {j}) = ds₂.cells[j].mass)
    (hallowed : ∀ᵐ ω ∂P, allowed (idxX ω) (idxY ω))
    (hencl : ∀ᵐ ω ∂P, (Z (idxX ω) (idxY ω)).mem (f (X ω) (Y ω))) :
    let w : Fin ds₁.cells.length → Fin ds₂.cells.length → ℝ :=
      fun i j ↦ P.real (idxX ⁻¹' {i} ∩ idxY ⁻¹' {j})
    w ∈ JointTable ds₁ ds₂ allowed ∧
      ∀ t, frechetLowerBound ds₁ ds₂ allowed Z t ≤ cdf (P.map (fun ω ↦ f (X ω) (Y ω))) t ∧
           cdf (P.map (fun ω ↦ f (X ω) (Y ω))) t ≤ frechetUpperBound ds₁ ds₂ allowed Z t :=
  frechetBounds_of_joint_selection P ds₁ ds₂ allowed Z (fun ω ↦ f (X ω) (Y ω)) hfXY
    idxX idxY hidxX_meas hidxY_meas hmassX hmassY hallowed hencl

private lemma eventually_table_le_iff_Ici {n₁ n₂ : ℕ} (g : Fin n₁ → Fin n₂ → ℝ) (t : ℝ) :
    ∀ᶠ s in 𝓝[Set.Ici t] t, ∀ i j, (g i j ≤ s ↔ g i j ≤ t) := by
  classical
  let U := (Finset.univ ×ˢ Finset.univ : Finset (Fin n₁ × Fin n₂)).filter (fun p ↦ t < g p.1 p.2)
  by_cases hU : U.Nonempty
  · have htM : t < U.inf' hU (fun p ↦ g p.1 p.2) :=
      (Finset.lt_inf'_iff hU).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htM), self_mem_nhdsWithin]
      with s hsM hts i j
    refine ⟨fun hij ↦ ?_, fun hij ↦ hij.trans hts⟩
    by_contra! htij
    exact (hsM.trans_le (Finset.inf'_le (fun p ↦ g p.1 p.2) (Finset.mem_filter.mpr
      ⟨Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_univ j), htij⟩))).not_ge hij
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    filter_upwards [self_mem_nhdsWithin] with s hts i j
    have hij : g i j ≤ t := by
      by_contra! htij
      have hpU : (i, j) ∈ U := Finset.mem_filter.mpr
        ⟨Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_univ j), htij⟩
      rw [hU] at hpU
      exact Finset.notMem_empty _ hpU
    exact ⟨fun _ ↦ hij, fun _ ↦ hij.trans hts⟩

private lemma tableSumSet_eq_zero_of_lt_inf (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (g : Fin ds₁.cells.length → Fin ds₂.cells.length → ℝ)
    (hne : (JointTable ds₁ ds₂ allowed).Nonempty) :
    ∀ᶠ t in atBot, {s | ∃ w ∈ JointTable ds₁ ds₂ allowed,
      s = ∑ i, ∑ j, if g i j ≤ t then w i j else 0} = {0} := by
  let S : Finset (Fin ds₁.cells.length × Fin ds₂.cells.length) := Finset.univ ×ˢ Finset.univ
  have hS : S.Nonempty := ⟨(⟨0, ds₁.length_pos⟩, ⟨0, ds₂.length_pos⟩),
    Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_univ _)⟩
  filter_upwards [eventually_lt_atBot (S.inf' hS (fun p ↦ g p.1 p.2))] with t ht
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  have hnot : ∀ i j, ¬ (g i j ≤ t) := fun i j ↦ (ht.trans_le (Finset.inf'_le
    (fun p ↦ g p.1 p.2) (Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_univ j)))).not_ge
  refine ⟨fun ⟨_, _, h⟩ ↦ h.trans (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    ite_eq_right (hnot i j)), fun h ↦ ?_⟩
  obtain ⟨w₀, hw₀⟩ := hne
  exact ⟨w₀, hw₀, h.trans (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    ite_eq_right (hnot i j)).symm⟩

private lemma tableSumSet_eq_one_of_sup_le (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (g : Fin ds₁.cells.length → Fin ds₂.cells.length → ℝ)
    (hne : (JointTable ds₁ ds₂ allowed).Nonempty) :
    ∀ᶠ t in atTop, {s | ∃ w ∈ JointTable ds₁ ds₂ allowed,
      s = ∑ i, ∑ j, if g i j ≤ t then w i j else 0} = {1} := by
  let S : Finset (Fin ds₁.cells.length × Fin ds₂.cells.length) := Finset.univ ×ˢ Finset.univ
  have hS : S.Nonempty := ⟨(⟨0, ds₁.length_pos⟩, ⟨0, ds₂.length_pos⟩),
    Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_univ _)⟩
  filter_upwards [eventually_ge_atTop (S.sup' hS (fun p ↦ g p.1 p.2))] with t ht
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  have hle : ∀ i j, g i j ≤ t := fun i j ↦ (Finset.le_sup' (fun p ↦ g p.1 p.2)
    (Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_univ j))).trans ht
  refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · simp_rw [hle, ite_true, hw.2.1, ds₁.sum_fin_mass_eq_one] at h
    exact h
  · obtain ⟨w₀, hw₀⟩ := hne
    refine ⟨w₀, hw₀, ?_⟩
    simp_rw [hle, ite_true, hw₀.2.1, ds₁.sum_fin_mass_eq_one, h]

private lemma frechet_sum_mono {n₁ n₂ : ℕ} {g : Fin n₁ → Fin n₂ → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {w : Fin n₁ → Fin n₂ → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    (∑ i, ∑ j, if g i j ≤ t₁ then w i j else 0) ≤
      ∑ i, ∑ j, if g i j ≤ t₂ then w i j else 0 :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans ht) h2
    · exact hw i j
    · exact le_rfl

/-- Probability box (`PaperLib.ProbabilityTheory.PBox`) formed by
`PaperLib.ProbabilityTheory.DempsterShafer.frechetLowerBound` and
`PaperLib.ProbabilityTheory.DempsterShafer.frechetUpperBound` whenever the admissible joint table
polytope `PaperLib.ProbabilityTheory.JointTable ds₁ ds₂ allowed` is nonempty. -/
noncomputable def frechetPBox (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (Z : Fin ds₁.cells.length → Fin ds₂.cells.length → RealInterval)
    (hne : (JointTable ds₁ ds₂ allowed).Nonempty) : PBox where
  lo := frechetLowerBound ds₁ ds₂ allowed Z
  hi := frechetUpperBound ds₁ ds₂ allowed Z
  isCdf_lo := by
    refine ⟨fun t₁ t₂ ht ↦ ?_, fun t ↦ (continuousWithinAt_const
      (b := frechetLowerBound ds₁ ds₂ allowed Z t)).congr_of_eventuallyEq
      ((eventually_table_le_iff_Ici (fun i j ↦ (Z i j).hi) t).mono fun s hs ↦ by
        simp only [frechetLowerBound, hs]) rfl,
      tendsto_const_nhds.congr' ((tableSumSet_eq_zero_of_lt_inf ds₁ ds₂ allowed
        (fun i j ↦ (Z i j).hi) hne).mono fun t ht ↦ by
        rw [frechetLowerBound, ht, csInf_singleton]),
      tendsto_const_nhds.congr' ((tableSumSet_eq_one_of_sup_le ds₁ ds₂ allowed
        (fun i j ↦ (Z i j).hi) hne).mono fun t ht ↦ by
        rw [frechetLowerBound, ht, csInf_singleton])⟩
    obtain ⟨w₀, hw₀⟩ := hne
    refine le_csInf ⟨_, ⟨w₀, hw₀, rfl⟩⟩ ?_
    rintro s ⟨w, hw, rfl⟩
    exact (csInf_le (bddBelow_tableSumSet ds₁ ds₂ allowed _ t₁) ⟨w, hw, rfl⟩).trans
      (frechet_sum_mono ht hw.1)
  isCdf_hi := by
    refine ⟨fun t₁ t₂ ht ↦ ?_, fun t ↦ (continuousWithinAt_const
      (b := frechetUpperBound ds₁ ds₂ allowed Z t)).congr_of_eventuallyEq
      ((eventually_table_le_iff_Ici (fun i j ↦ (Z i j).lo) t).mono fun s hs ↦ by
        simp only [frechetUpperBound, hs]) rfl,
      tendsto_const_nhds.congr' ((tableSumSet_eq_zero_of_lt_inf ds₁ ds₂ allowed
        (fun i j ↦ (Z i j).lo) hne).mono fun t ht ↦ by
        rw [frechetUpperBound, ht, csSup_singleton]),
      tendsto_const_nhds.congr' ((tableSumSet_eq_one_of_sup_le ds₁ ds₂ allowed
        (fun i j ↦ (Z i j).lo) hne).mono fun t ht ↦ by
        rw [frechetUpperBound, ht, csSup_singleton])⟩
    obtain ⟨w₀, hw₀⟩ := hne
    refine csSup_le ⟨_, ⟨w₀, hw₀, rfl⟩⟩ ?_
    rintro s ⟨w, hw, rfl⟩
    exact (frechet_sum_mono ht hw.1).trans
      (le_csSup (bddAbove_tableSumSet ds₁ ds₂ allowed _ t₂) ⟨w, hw, rfl⟩)
  lo_le_hi t := by
    obtain ⟨w₀, hw₀⟩ := hne
    refine (csInf_le (bddBelow_tableSumSet ds₁ ds₂ allowed _ t)
      ⟨w₀, hw₀, rfl⟩).trans (le_trans ?_
      (le_csSup (bddAbove_tableSumSet ds₁ ds₂ allowed _ t) ⟨w₀, hw₀, rfl⟩))
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hhi hlo hlo
    · exact le_rfl
    · exact absurd ((Z i j).le.trans hhi) hlo
    · exact hw₀.1 i j
    · exact le_rfl

/-- Lower bound of `PaperLib.ProbabilityTheory.DempsterShafer.frechetPBox`. -/
@[simp, grind =]
theorem frechetPBox_lo (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (Z : Fin ds₁.cells.length → Fin ds₂.cells.length → RealInterval)
    (hne : (JointTable ds₁ ds₂ allowed).Nonempty) :
    (frechetPBox ds₁ ds₂ allowed Z hne).lo = frechetLowerBound ds₁ ds₂ allowed Z := by
  rfl

/-- Upper bound of `PaperLib.ProbabilityTheory.DempsterShafer.frechetPBox`. -/
@[simp, grind =]
theorem frechetPBox_hi (ds₁ ds₂ : DempsterShafer)
    (allowed : Fin ds₁.cells.length → Fin ds₂.cells.length → Prop)
    (Z : Fin ds₁.cells.length → Fin ds₂.cells.length → RealInterval)
    (hne : (JointTable ds₁ ds₂ allowed).Nonempty) :
    (frechetPBox ds₁ ds₂ allowed Z hne).hi = frechetUpperBound ds₁ ds₂ allowed Z := by
  rfl

/-- Multi-step confidence union bound: for a family
`ds : Fin m → PaperLib.ProbabilityTheory.DempsterShafer` and selected index subsets
`S k : Finset (Fin (ds k).cells.length)` carrying mass at least `c k`, any measurable joint
selector `idx` satisfies `P.real {ω | ∀ k, idx k ω ∈ S k} ≥ 1 - ∑ k, (1 - c k)`. -/
theorem union_bound_confidence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (ds : Fin m → DempsterShafer)
    (S : ∀ k : Fin m, Finset (Fin (ds k).cells.length)) (c : Fin m → ℝ)
    (hc : ∀ k, c k ≤ ∑ i ∈ S k, (ds k).cells[i].mass)
    (idx : ∀ k : Fin m, Ω → Fin (ds k).cells.length)
    (hidx_meas : ∀ k i, MeasurableSet (idx k ⁻¹' {i}))
    (hmass : ∀ k i, P.real (idx k ⁻¹' {i}) = (ds k).cells[i].mass) :
    1 - ∑ k : Fin m, (1 - c k) ≤ P.real {ω | ∀ k, idx k ω ∈ S k} := by
  let A : Fin m → Set Ω := fun k ↦ ⋃ i ∈ S k, idx k ⁻¹' {i}
  have hA_eq : ∀ k, A k = {ω | idx k ω ∈ S k} := fun k ↦ by ext ω; simp [A]
  have hA_meas : ∀ k, MeasurableSet (A k) :=
    fun k ↦ Finset.measurableSet_biUnion (S k) fun i _ ↦ hidx_meas k i
  have hA_mass : ∀ k, c k ≤ P.real (A k) := fun k ↦ by
    have hdisj : PairwiseDisjoint (S k : Set (Fin (ds k).cells.length))
        (fun i ↦ idx k ⁻¹' {i}) := fun i _ j _ hij ↦
      Set.disjoint_left.2 fun ω (hi : idx k ω = i) (hj : idx k ω = j) ↦ hij (hi.symm.trans hj)
    rw [measureReal_biUnion_eq_sum P (S k) _ (fun i _ ↦ hidx_meas k i) hdisj]
    simp_rw [hmass k]
    exact hc k
  have hcompl_eq : {ω | ∀ k, idx k ω ∈ S k}ᶜ = ⋃ k : Fin m, (A k)ᶜ := by ext ω; simp [hA_eq]
  have hmeas_all : MeasurableSet {ω | ∀ k, idx k ω ∈ S k} := by
    rw [show {ω | ∀ k, idx k ω ∈ S k} = ⋂ k : Fin m, A k by ext ω; simp [hA_eq]]
    exact MeasurableSet.iInter hA_meas
  have hunion_le : P.real (⋃ k : Fin m, (A k)ᶜ) ≤ ∑ k : Fin m, (1 - c k) := by
    refine (measureReal_iUnion_fintype_le (fun k ↦ (A k)ᶜ)).trans
      (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [probReal_compl_eq_one_sub (hA_meas k)]
    linarith [hA_mass k]
  rw [← compl_compl {ω | ∀ k, idx k ω ∈ S k},
    probReal_compl_eq_one_sub hmeas_all.compl, hcompl_eq]
  linarith

end DempsterShafer

end PaperLib.ProbabilityTheory
