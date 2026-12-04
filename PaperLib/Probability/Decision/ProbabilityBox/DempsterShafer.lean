module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import PaperLib.Probability.Decision.ProbabilityBox.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalProbability

/-!
# Dempster–Shafer Structures, Credal Soundness, and Independent Arithmetic

This module develops finite real-interval Dempster–Shafer belief structures
(`PaperLib.ProbabilityTheory.FocalElement` and `PaperLib.ProbabilityTheory.DempsterShafer`) and
connects them to probability boxes (`PaperLib.ProbabilityTheory.PBox`), random-set selection
couplings, and independent binary interval arithmetic:

1. **Focal elements and Dempster–Shafer structures**: `PaperLib.ProbabilityTheory.FocalElement`
   pairs a closed real interval `NumericalAnalysis.RealInterval` with a nonnegative basic
   probability assignment `mass`; `PaperLib.ProbabilityTheory.DempsterShafer` bundles a list of
   focal elements whose masses sum to `1`, proving nonemptiness
   (`PaperLib.ProbabilityTheory.DempsterShafer.cells_nonempty`) and unit upper bounds
   (`PaperLib.ProbabilityTheory.DempsterShafer.mass_le_one`).
2. **Belief, plausibility, and induced `PaperLib.ProbabilityTheory.PBox`**:
   `PaperLib.ProbabilityTheory.DempsterShafer.belief` and
   `PaperLib.ProbabilityTheory.DempsterShafer.plausibility` sum the masses of cells contained in
   or intersecting a target set `A : Set ℝ`, yielding monotonicity, `belief ≤ plausibility`,
   complement duality, and the canonical p-box
   `PaperLib.ProbabilityTheory.DempsterShafer.toPBox` via right-continuous step-CDF sums.
3. **Random-set selection soundness**:
   `PaperLib.ProbabilityTheory.DempsterShafer.mem_toPBox_of_selection` proves that if a measurable
   selector `idx : Ω → Fin ds.cells.length` matches the cell masses of `ds` and encloses `X ω`
   almost surely, then the law `P.map X` belongs to `ds.toPBox`.
4. **Independent binary arithmetic**:
   `PaperLib.ProbabilityTheory.DempsterShafer.mapIndependent` forms the Cartesian product of two
   Dempster–Shafer structures under an interval operation `op`, and
   `PaperLib.ProbabilityTheory.DempsterShafer.mem_toPBox_mapIndependent` proves that whenever `X`
   and `Y` are independent (`IndepFun X Y P`) and `op` soundly encloses a measurable binary map
   `f : ℝ → ℝ → ℝ`, the pushforward law `P.map (fun ω ↦ f (X ω) (Y ω))` belongs to
   `(ds₁.mapIndependent op ds₂).toPBox`.

## Main declarations

* `PaperLib.ProbabilityTheory.FocalElement`, `PaperLib.ProbabilityTheory.DempsterShafer`,
  `PaperLib.ProbabilityTheory.DempsterShafer.cells_nonempty`,
  `PaperLib.ProbabilityTheory.DempsterShafer.mass_le_one`: focal elements and normalized mass
  assignments.
* `PaperLib.ProbabilityTheory.DempsterShafer.belief`,
  `PaperLib.ProbabilityTheory.DempsterShafer.plausibility`,
  `PaperLib.ProbabilityTheory.DempsterShafer.belief_le_plausibility`,
  `PaperLib.ProbabilityTheory.DempsterShafer.belief_Iic_eq`,
  `PaperLib.ProbabilityTheory.DempsterShafer.plausibility_Iic_eq`,
  `PaperLib.ProbabilityTheory.DempsterShafer.toPBox`: belief/plausibility calculus and p-box
  embedding.
* `PaperLib.ProbabilityTheory.DempsterShafer.mem_toPBox_of_selection`: random-set coupling
  soundness.
* `PaperLib.ProbabilityTheory.DempsterShafer.mapIndependent`,
  `PaperLib.ProbabilityTheory.DempsterShafer.mem_toPBox_mapIndependent`: independent binary
  arithmetic.

## References

* G. Shafer, *A Mathematical Theory of Evidence*, Princeton University Press, 1976 (reprint 2020).
  DOI: `10.2307/j.ctv10vm1qb`.
* A. P. Dempster, *Upper and Lower Probabilities Induced by a Multivalued Mapping*, The Annals of
  Mathematical Statistics (1967). DOI: `10.1214/aoms/1177698950`.
* P. Walley, *Statistical Reasoning with Imprecise Probabilities*, Chapman & Hall, London, 1991.
  DOI: `10.1007/978-1-4899-3472-7`.
* D. Dubois and H. Prade, *Possibility Theory*, Plenum Press, New York, 1988.
  DOI: `10.1007/978-1-4684-5287-7`.
* S. Destercke, D. Dubois, and E. Chojnacki, *Unifying practical uncertainty representations – I:
  Generalized p-boxes*, International Journal of Approximate Reasoning (2008).
  DOI: `10.1016/j.ijar.2008.07.003`.
* R. C. Williamson and T. Downs, *Probabilistic arithmetic. I. Numerical methods for calculating
  convolutions and dependency bounds*, International Journal of Approximate Reasoning 4 (1990),
  89–158. DOI: `10.1016/0888-613x(90)90022-t`.
-/

public section

open Filter MeasureTheory NumericalAnalysis Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Focal elements and Dempster–Shafer structures -/

/-- A focal element in a finite real-interval Dempster–Shafer structure, pairing a closed real
interval with a nonnegative probability mass. -/
@[ext]
structure FocalElement where
  /-- Closed real interval carried by the focal element. -/
  interval : RealInterval
  /-- Basic probability assignment mass of the focal element. -/
  mass : ℝ
  /-- Nonnegativity of basic probability mass. -/
  mass_nonneg : 0 ≤ mass

/-- A finite real-interval Dempster–Shafer structure consisting of a list of focal elements whose
masses sum to `1`. -/
@[ext]
structure DempsterShafer where
  /-- List of focal elements. -/
  cells : List FocalElement
  /-- Normalization: total mass equals `1`. -/
  sum_mass_eq_one : (cells.map FocalElement.mass).sum = 1

namespace DempsterShafer

/-- Every `PaperLib.ProbabilityTheory.DempsterShafer` structure has at least one focal element. -/
theorem cells_nonempty (ds : DempsterShafer) : ds.cells ≠ [] := by
  intro h
  have hsum := ds.sum_mass_eq_one
  rw [h, List.map_nil, List.sum_nil] at hsum
  exact zero_ne_one hsum

/-- The cell list of every `PaperLib.ProbabilityTheory.DempsterShafer` structure has positive
length. -/
theorem length_pos (ds : DempsterShafer) : 0 < ds.cells.length :=
  List.length_pos_of_ne_nil ds.cells_nonempty

private lemma sum_fin_map_eq_list_sum {α : Type*} (l : List α) (f : α → ℝ) :
    ∑ i : Fin l.length, f l[i] = (l.map f).sum := by
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
  | cons a t ih =>
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    exact congrArg (_ + ·) ih

/-- Indexed sum of focal masses equals `1`. -/
theorem sum_fin_mass_eq_one (ds : DempsterShafer) :
    ∑ i : Fin ds.cells.length, ds.cells[i].mass = 1 := by
  rw [sum_fin_map_eq_list_sum, ds.sum_mass_eq_one]

/-- Every `PaperLib.ProbabilityTheory.FocalElement` in a
`PaperLib.ProbabilityTheory.DempsterShafer` structure has mass at most `1`. -/
theorem mass_le_one (ds : DempsterShafer) {c : FocalElement} (hc : c ∈ ds.cells) : c.mass ≤ 1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hle : ds.cells[i].mass ≤ ∑ j : Fin ds.cells.length, ds.cells[j].mass :=
    Finset.single_le_sum (f := fun j : Fin ds.cells.length ↦ ds.cells[j].mass)
      (fun j _ ↦ ds.cells[j].mass_nonneg) (Finset.mem_univ ⟨i, hi⟩)
  exact hle.trans_eq ds.sum_fin_mass_eq_one

/-! ### Belief, plausibility, and induced probability box -/

/-- Belief `Bel(A)` of a set `A : Set ℝ` under a `PaperLib.ProbabilityTheory.DempsterShafer`
structure `ds`: the total mass of all focal intervals wholly contained in `A`. -/
noncomputable def belief (ds : DempsterShafer) (A : Set ℝ) : ℝ := by
  classical
  exact ∑ i ∈ (List.finRange ds.cells.length).toFinset.filter
    (fun i : Fin ds.cells.length ↦ ∀ x, ds.cells[i].interval.mem x → x ∈ A),
    ds.cells[i].mass

/-- Plausibility `Pl(A)` of a set `A : Set ℝ` under a `PaperLib.ProbabilityTheory.DempsterShafer`
structure `ds`: the total mass of all focal intervals having nonempty intersection with `A`. -/
noncomputable def plausibility (ds : DempsterShafer) (A : Set ℝ) : ℝ := by
  classical
  exact ∑ i ∈ (List.finRange ds.cells.length).toFinset.filter
    (fun i : Fin ds.cells.length ↦ ∃ x, ds.cells[i].interval.mem x ∧ x ∈ A),
    ds.cells[i].mass

/-- Indicator-sum representation of `PaperLib.ProbabilityTheory.DempsterShafer.belief`. -/
theorem belief_eq_sum_ite (ds : DempsterShafer) (A : Set ℝ) :
    ds.belief A = ∑ i : Fin ds.cells.length,
      @ite ℝ (∀ x, ds.cells[i].interval.mem x → x ∈ A)
        (Classical.propDecidable _) ds.cells[i].mass 0 := by
  classical
  unfold belief
  rw [List.toFinset_finRange, Finset.sum_filter]

/-- Indicator-sum representation of `PaperLib.ProbabilityTheory.DempsterShafer.plausibility`. -/
theorem plausibility_eq_sum_ite (ds : DempsterShafer) (A : Set ℝ) :
    ds.plausibility A = ∑ i : Fin ds.cells.length,
      @ite ℝ (∃ x, ds.cells[i].interval.mem x ∧ x ∈ A)
        (Classical.propDecidable _) ds.cells[i].mass 0 := by
  classical
  unfold plausibility
  rw [List.toFinset_finRange, Finset.sum_filter]

/-- Belief is nonnegative for every set `A : Set ℝ`. -/
theorem belief_nonneg (ds : DempsterShafer) (A : Set ℝ) : 0 ≤ ds.belief A :=
  ds.belief_eq_sum_ite A ▸ Finset.sum_nonneg fun i _ ↦
    by split_ifs <;> [exact ds.cells[i].mass_nonneg; exact le_rfl]

/-- Plausibility is nonnegative for every set `A : Set ℝ`. -/
theorem plausibility_nonneg (ds : DempsterShafer) (A : Set ℝ) : 0 ≤ ds.plausibility A :=
  ds.plausibility_eq_sum_ite A ▸ Finset.sum_nonneg fun i _ ↦
    by split_ifs <;> [exact ds.cells[i].mass_nonneg; exact le_rfl]

/-- Plausibility is at most `1` for every set `A : Set ℝ`. -/
theorem plausibility_le_one (ds : DempsterShafer) (A : Set ℝ) : ds.plausibility A ≤ 1 := by
  rw [plausibility_eq_sum_ite, ← ds.sum_fin_mass_eq_one]
  exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact ds.cells[i].mass_nonneg]

/-- Belief never exceeds plausibility: `ds.belief A ≤ ds.plausibility A`. -/
theorem belief_le_plausibility (ds : DempsterShafer) (A : Set ℝ) :
    ds.belief A ≤ ds.plausibility A := by
  rw [belief_eq_sum_ite, plausibility_eq_sum_ite]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · obtain ⟨x₀, hx₀⟩ := ds.cells[i].interval.nonempty
    exact absurd ⟨x₀, hx₀, h1 x₀ hx₀⟩ h2
  · exact ds.cells[i].mass_nonneg
  · exact le_rfl

/-- Belief is at most `1` for every set `A : Set ℝ`. -/
theorem belief_le_one (ds : DempsterShafer) (A : Set ℝ) : ds.belief A ≤ 1 :=
  (ds.belief_le_plausibility A).trans (ds.plausibility_le_one A)

/-- Monotonicity of belief with respect to set inclusion. -/
theorem belief_mono (ds : DempsterShafer) {A B : Set ℝ} (hAB : A ⊆ B) :
    ds.belief A ≤ ds.belief B := by
  rw [belief_eq_sum_ite, belief_eq_sum_ite]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (fun x hx ↦ hAB (h1 x hx)) h2
  · exact ds.cells[i].mass_nonneg
  · exact le_rfl

/-- Monotonicity of plausibility with respect to set inclusion. -/
theorem plausibility_mono (ds : DempsterShafer) {A B : Set ℝ} (hAB : A ⊆ B) :
    ds.plausibility A ≤ ds.plausibility B := by
  rw [plausibility_eq_sum_ite, plausibility_eq_sum_ite]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · obtain ⟨x, hx, hxA⟩ := h1
    exact absurd ⟨x, hx, hAB hxA⟩ h2
  · exact ds.cells[i].mass_nonneg
  · exact le_rfl

/-- Belief of the empty set is `0`. -/
@[simp]
theorem belief_empty (ds : DempsterShafer) : ds.belief ∅ = 0 := by
  rw [belief_eq_sum_ite]
  exact Finset.sum_eq_zero fun i _ ↦ by
    split_ifs with h
    · obtain ⟨x₀, hx₀⟩ := ds.cells[i].interval.nonempty
      exact absurd (h x₀ hx₀) (Set.notMem_empty x₀)
    · rfl

/-- Plausibility of the empty set is `0`. -/
@[simp]
theorem plausibility_empty (ds : DempsterShafer) : ds.plausibility ∅ = 0 := by
  rw [plausibility_eq_sum_ite]
  exact Finset.sum_eq_zero fun i _ ↦ by
    split_ifs with h
    · obtain ⟨x₀, _, hx₀⟩ := h
      exact absurd hx₀ (Set.notMem_empty x₀)
    · rfl

/-- Belief of `Set.univ` is `1`. -/
@[simp]
theorem belief_univ (ds : DempsterShafer) : ds.belief Set.univ = 1 := by
  rw [belief_eq_sum_ite, ← ds.sum_fin_mass_eq_one]
  exact Finset.sum_congr rfl fun i _ ↦
    by split_ifs with h <;> [rfl; exact absurd (fun x _ ↦ Set.mem_univ x) h]

/-- Plausibility of `Set.univ` is `1`. -/
@[simp]
theorem plausibility_univ (ds : DempsterShafer) : ds.plausibility Set.univ = 1 :=
  le_antisymm (ds.plausibility_le_one Set.univ)
    (ds.belief_univ.symm.trans_le (ds.belief_le_plausibility Set.univ))

/-- Complement duality between belief and plausibility: `Bel(Aᶜ) = 1 - Pl(A)`. -/
theorem belief_compl (ds : DempsterShafer) (A : Set ℝ) :
    ds.belief Aᶜ = 1 - ds.plausibility A := by
  rw [eq_sub_iff_add_eq, belief_eq_sum_ite, plausibility_eq_sum_ite, ← Finset.sum_add_distrib,
    ← ds.sum_fin_mass_eq_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : ∃ x, ds.cells[i].interval.mem x ∧ x ∈ A
  · obtain ⟨x, hx, hxA⟩ := h
    rw [ite_eq_right (fun hall ↦ hall x hx hxA), ite_eq_left ⟨x, hx, hxA⟩, zero_add]
  · have hall : ∀ x, ds.cells[i].interval.mem x → x ∈ Aᶜ := fun x hx hxA ↦ h ⟨x, hx, hxA⟩
    rw [ite_eq_left hall, ite_eq_right h, add_zero]

/-- Complement duality between plausibility and belief: `Pl(Aᶜ) = 1 - Bel(A)`. -/
theorem plausibility_compl (ds : DempsterShafer) (A : Set ℝ) :
    ds.plausibility Aᶜ = 1 - ds.belief A := by
  have h := ds.belief_compl Aᶜ
  rw [compl_compl] at h
  linarith

/-- Belief on a closed left ray `Set.Iic t` equals the mass sum over focal intervals with
`interval.hi ≤ t`. -/
theorem belief_Iic_eq (ds : DempsterShafer) (t : ℝ) :
    ds.belief (Set.Iic t) =
      ∑ i : Fin ds.cells.length,
        if ds.cells[i].interval.hi ≤ t then ds.cells[i].mass else 0 := by
  rw [belief_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : (∀ x, ds.cells[i].interval.mem x → x ∈ Set.Iic t) ↔
      ds.cells[i].interval.hi ≤ t :=
    ⟨fun h ↦ h _ ds.cells[i].interval.mem_hi, fun h x hx ↦ hx.2.trans h⟩
  by_cases h : ds.cells[i].interval.hi ≤ t
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Plausibility on a closed left ray `Set.Iic t` equals the mass sum over focal intervals with
`interval.lo ≤ t`. -/
theorem plausibility_Iic_eq (ds : DempsterShafer) (t : ℝ) :
    ds.plausibility (Set.Iic t) =
      ∑ i : Fin ds.cells.length,
        if ds.cells[i].interval.lo ≤ t then ds.cells[i].mass else 0 := by
  rw [plausibility_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : (∃ x, ds.cells[i].interval.mem x ∧ x ∈ Set.Iic t) ↔
      ds.cells[i].interval.lo ≤ t :=
    ⟨fun ⟨_, hx, hxt⟩ ↦ hx.1.trans hxt, fun h ↦ ⟨_, ds.cells[i].interval.mem_lo, h⟩⟩
  by_cases h : ds.cells[i].interval.lo ≤ t
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private lemma continuousWithinAt_ite_le_Ici (a m t : ℝ) :
    ContinuousWithinAt (fun s : ℝ ↦ if a ≤ s then m else 0) (Set.Ici t) t := by
  by_cases hat : a ≤ t
  · refine (continuousWithinAt_const (b := m)).congr_of_eventuallyEq ?_ (ite_eq_left hat)
    filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
    exact ite_eq_left (hat.trans hs)
  · refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds (not_le.mp hat)] with s (hs : s < a)
    exact (ite_eq_right hs.not_ge).symm

private lemma continuousWithinAt_finset_sum_ite {ι : Type*} (S : Finset ι)
    (a m : ι → ℝ) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ ↦ ∑ i ∈ S, if a i ≤ s then m i else 0) (Set.Ici t) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuousWithinAt_const]
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (continuousWithinAt_ite_le_Ici (a k) (m k) t).add ih

private lemma tendsto_finset_sum_ite_atBot {ι : Type*} (S : Finset ι) (a m : ι → ℝ) :
    Tendsto (fun s : ℝ ↦ ∑ i ∈ S, if a i ≤ s then m i else 0) atBot (nhds 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    have h0 : Tendsto (fun s : ℝ ↦ if a k ≤ s then m k else 0) atBot (nhds 0) :=
      tendsto_const_nhds.congr'
        ((eventually_lt_atBot (a k)).mono fun r hr ↦ (ite_eq_right hr.not_ge).symm)
    simpa only [zero_add] using h0.add ih

private lemma tendsto_finset_sum_ite_atTop {ι : Type*} (S : Finset ι) (a m : ι → ℝ) :
    Tendsto (fun s : ℝ ↦ ∑ i ∈ S, if a i ≤ s then m i else 0) atTop (nhds (∑ i ∈ S, m i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (tendsto_const_nhds.congr'
      ((eventually_ge_atTop (a k)).mono fun r hr ↦ (ite_eq_left hr).symm)).add ih

private lemma isCdf_sum_ite_le {n : ℕ} (a m : Fin n → ℝ) (hm_nonneg : ∀ i, 0 ≤ m i)
    (hm_sum : ∑ i, m i = 1) :
    IsCdf (fun t : ℝ ↦ ∑ i : Fin n, if a i ≤ t then m i else 0) :=
  ⟨fun _ _ ht ↦ Finset.sum_le_sum fun i _ ↦ by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans ht) h2
    · exact hm_nonneg i
    · exact le_rfl,
   continuousWithinAt_finset_sum_ite Finset.univ a m,
   tendsto_finset_sum_ite_atBot Finset.univ a m,
   hm_sum ▸ tendsto_finset_sum_ite_atTop Finset.univ a m⟩

/-- The ray belief function `t ↦ ds.belief (Set.Iic t)` is a cumulative distribution
function. -/
theorem isCdf_belief_Iic (ds : DempsterShafer) :
    IsCdf (fun t ↦ ds.belief (Set.Iic t)) := by
  simp_rw [belief_Iic_eq]
  exact isCdf_sum_ite_le (fun i ↦ ds.cells[i].interval.hi) (fun i ↦ ds.cells[i].mass)
    (fun i ↦ ds.cells[i].mass_nonneg) ds.sum_fin_mass_eq_one

/-- The ray plausibility function `t ↦ ds.plausibility (Set.Iic t)` is a cumulative distribution
function. -/
theorem isCdf_plausibility_Iic (ds : DempsterShafer) :
    IsCdf (fun t ↦ ds.plausibility (Set.Iic t)) := by
  simp_rw [plausibility_Iic_eq]
  exact isCdf_sum_ite_le (fun i ↦ ds.cells[i].interval.lo) (fun i ↦ ds.cells[i].mass)
    (fun i ↦ ds.cells[i].mass_nonneg) ds.sum_fin_mass_eq_one

/-- Probability box `PaperLib.ProbabilityTheory.PBox` induced by a
`PaperLib.ProbabilityTheory.DempsterShafer` structure `ds`, with lower CDF
`t ↦ ds.belief (Set.Iic t)` and upper CDF `t ↦ ds.plausibility (Set.Iic t)`. -/
noncomputable def toPBox (ds : DempsterShafer) : PBox where
  lo := fun t ↦ ds.belief (Set.Iic t)
  hi := fun t ↦ ds.plausibility (Set.Iic t)
  isCdf_lo := ds.isCdf_belief_Iic
  isCdf_hi := ds.isCdf_plausibility_Iic
  lo_le_hi t := ds.belief_le_plausibility (Set.Iic t)

/-- Lower bound evaluation of `PaperLib.ProbabilityTheory.DempsterShafer.toPBox`. -/
@[simp, grind =]
theorem toPBox_lo (ds : DempsterShafer) (t : ℝ) : ds.toPBox.lo t = ds.belief (Set.Iic t) :=
  (rfl)

/-- Upper bound evaluation of `PaperLib.ProbabilityTheory.DempsterShafer.toPBox`. -/
@[simp, grind =]
theorem toPBox_hi (ds : DempsterShafer) (t : ℝ) :
    ds.toPBox.hi t = ds.plausibility (Set.Iic t) :=
  (rfl)

/-! ### Random-set selection soundness -/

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

private lemma sum_ite_cells_eq_measureReal_biUnion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ds : DempsterShafer) (idx : Ω → Fin ds.cells.length)
    (hidx_meas : ∀ i, MeasurableSet (idx ⁻¹' {i}))
    (hmass : ∀ i, P.real (idx ⁻¹' {i}) = ds.cells[i].mass) (p : Fin ds.cells.length → Prop)
    [DecidablePred p] :
    (∑ i : Fin ds.cells.length, if p i then ds.cells[i].mass else 0) =
      P.real (⋃ i ∈ Finset.univ.filter p, idx ⁻¹' {i}) := by
  have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin ds.cells.length))
      (fun i ↦ idx ⁻¹' {i}) := fun i _ j _ hij ↦
    Set.disjoint_left.2 fun ω (hi : idx ω = i) (hj : idx ω = j) ↦ hij (hi.symm.trans hj)
  rw [measureReal_biUnion_eq_sum P _ (fun i ↦ idx ⁻¹' {i})
    (fun i _ ↦ hidx_meas i) (hdisj.subset (Finset.subset_univ _))]
  simp_rw [hmass, ← Finset.sum_filter]

/-- Random-set / selection coupling soundness: if `idx : Ω → Fin ds.cells.length` partitions `Ω`
with cell probabilities `ds.cells[i].mass` and `ds.cells[idx ω].interval.mem (X ω)` holds
`P`-almost surely, then the pushforward law `P.map X` belongs to
`PaperLib.ProbabilityTheory.DempsterShafer.toPBox ds`. -/
theorem mem_toPBox_of_selection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ds : DempsterShafer) (X : Ω → ℝ) (hX : AEMeasurable X P)
    (idx : Ω → Fin ds.cells.length) (hidx_meas : ∀ i, MeasurableSet (idx ⁻¹' {i}))
    (hmass : ∀ i, P.real (idx ⁻¹' {i}) = ds.cells[i].mass)
    (hencl : ∀ᵐ ω ∂P, ds.cells[idx ω].interval.mem (X ω)) :
    ds.toPBox.mem (P.map X) := by
  classical
  let E : Set Ω := {ω | ds.cells[idx ω].interval.mem (X ω)}
  have hEc : P Eᶜ = 0 := ae_iff.mp hencl
  rw [PBox.mem_iff]
  intro t
  rw [Measure.cdf_map P X hX t, toPBox_lo, toPBox_hi, belief_Iic_eq, plausibility_Iic_eq]
  refine ⟨?_, ?_⟩
  · rw [sum_ite_cells_eq_measureReal_biUnion P ds idx hidx_meas hmass
      (fun i ↦ ds.cells[i].interval.hi ≤ t), ← measureReal_inter_eq_of_compl_zero P hEc]
    refine measureReal_mono (fun ω ⟨hωU, hωE⟩ ↦ ?_) (measure_ne_top P _)
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff] at hωU
    obtain ⟨i, hi, rfl⟩ := hωU
    exact hωE.2.trans (Finset.mem_filter.mp hi).2
  · rw [sum_ite_cells_eq_measureReal_biUnion P ds idx hidx_meas hmass
      (fun i ↦ ds.cells[i].interval.lo ≤ t), ← measureReal_inter_eq_of_compl_zero P hEc]
    refine measureReal_mono (fun ω ⟨hωX, hωE⟩ ↦ ?_) (measure_ne_top P _)
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨idx ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωE.1.trans hωX⟩, rfl⟩

/-! ### Independent binary interval arithmetic -/

private lemma sum_map_flatMap_map {α β : Type*} (l₁ : List α) (l₂ : List β)
    (g : α → β → FocalElement) (φ : FocalElement → ℝ) :
    ((l₁.flatMap fun a ↦ l₂.map fun b ↦ g a b).map φ).sum =
      (l₁.map fun a ↦ (l₂.map fun b ↦ φ (g a b)).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, ih, List.map_cons, List.sum_cons]

/-- Independent binary combination of two `PaperLib.ProbabilityTheory.DempsterShafer` structures
`ds₁` and `ds₂` under an interval operation `op : RealInterval → RealInterval → RealInterval`. -/
def mapIndependent (op : RealInterval → RealInterval → RealInterval)
    (ds₁ ds₂ : DempsterShafer) : DempsterShafer where
  cells := ds₁.cells.flatMap fun c₁ ↦ ds₂.cells.map fun c₂ ↦
    ⟨op c₁.interval c₂.interval, c₁.mass * c₂.mass, mul_nonneg c₁.mass_nonneg c₂.mass_nonneg⟩
  sum_mass_eq_one := by
    rw [sum_map_flatMap_map]
    have h1 : (ds₁.cells.map fun c₁ ↦
        (ds₂.cells.map fun c₂ ↦ c₁.mass * c₂.mass).sum).sum =
        (ds₁.cells.map fun c₁ ↦ c₁.mass * (ds₂.cells.map FocalElement.mass).sum).sum := by
      congr 1
      refine List.map_congr_left fun c₁ _ ↦ ?_
      rw [← List.sum_map_mul_left]
    rw [h1, ds₂.sum_mass_eq_one]
    simpa only [mul_one] using ds₁.sum_mass_eq_one

/-- Cells list of `PaperLib.ProbabilityTheory.DempsterShafer.mapIndependent`. -/
@[simp, grind =]
theorem mapIndependent_cells (op : RealInterval → RealInterval → RealInterval)
    (ds₁ ds₂ : DempsterShafer) :
    (ds₁.mapIndependent op ds₂).cells =
      ds₁.cells.flatMap fun c₁ ↦ ds₂.cells.map fun c₂ ↦
        ⟨op c₁.interval c₂.interval, c₁.mass * c₂.mass,
          mul_nonneg c₁.mass_nonneg c₂.mass_nonneg⟩ := by
  rfl

private lemma sum_mapIndependent_ite_le (op : RealInterval → RealInterval → RealInterval)
    (ds₁ ds₂ : DempsterShafer) (g : RealInterval → ℝ) (t : ℝ) :
    (∑ i : Fin (mapIndependent op ds₁ ds₂).cells.length,
      if g (mapIndependent op ds₁ ds₂).cells[i].interval ≤ t then
        (mapIndependent op ds₁ ds₂).cells[i].mass else 0) =
      ∑ i : Fin ds₁.cells.length, ∑ j : Fin ds₂.cells.length,
        if g (op ds₁.cells[i].interval ds₂.cells[j].interval) ≤ t then
          ds₁.cells[i].mass * ds₂.cells[j].mass else 0 := by
  rw [sum_fin_map_eq_list_sum (mapIndependent op ds₁ ds₂).cells
    (fun c ↦ if g c.interval ≤ t then c.mass else 0)]
  change ((ds₁.cells.flatMap fun c₁ ↦ ds₂.cells.map fun c₂ ↦
      ({ interval := op c₁.interval c₂.interval, mass := c₁.mass * c₂.mass,
         mass_nonneg := mul_nonneg c₁.mass_nonneg c₂.mass_nonneg } : FocalElement)).map
      fun c ↦ if g c.interval ≤ t then c.mass else 0).sum = _
  rw [sum_map_flatMap_map, ← sum_fin_map_eq_list_sum ds₁.cells]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sum_fin_map_eq_list_sum ds₂.cells]

/-- Ray belief formula for `PaperLib.ProbabilityTheory.DempsterShafer.mapIndependent`. -/
theorem belief_mapIndependent_Iic (op : RealInterval → RealInterval → RealInterval)
    (ds₁ ds₂ : DempsterShafer) (t : ℝ) :
    (mapIndependent op ds₁ ds₂).belief (Set.Iic t) =
      ∑ i : Fin ds₁.cells.length, ∑ j : Fin ds₂.cells.length,
        if (op ds₁.cells[i].interval ds₂.cells[j].interval).hi ≤ t then
          ds₁.cells[i].mass * ds₂.cells[j].mass else 0 :=
  (belief_Iic_eq _ t).trans (sum_mapIndependent_ite_le op ds₁ ds₂ RealInterval.hi t)

/-- Ray plausibility formula for `PaperLib.ProbabilityTheory.DempsterShafer.mapIndependent`. -/
theorem plausibility_mapIndependent_Iic (op : RealInterval → RealInterval → RealInterval)
    (ds₁ ds₂ : DempsterShafer) (t : ℝ) :
    (mapIndependent op ds₁ ds₂).plausibility (Set.Iic t) =
      ∑ i : Fin ds₁.cells.length, ∑ j : Fin ds₂.cells.length,
        if (op ds₁.cells[i].interval ds₂.cells[j].interval).lo ≤ t then
          ds₁.cells[i].mass * ds₂.cells[j].mass else 0 :=
  (plausibility_Iic_eq _ t).trans (sum_mapIndependent_ite_le op ds₁ ds₂ RealInterval.lo t)

private noncomputable def condCellLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ds : DempsterShafer) (X : Ω → ℝ) (idx : Ω → Fin ds.cells.length)
    (i : Fin ds.cells.length) : Measure ℝ :=
  if P (idx ⁻¹' {i}) = 0 then Measure.dirac ds.cells[i].interval.lo
  else (P[|idx ⁻¹' {i}]).map X

private lemma isProbabilityMeasure_condCellLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ds : DempsterShafer) (X : Ω → ℝ) (hX : AEMeasurable X P)
    (idx : Ω → Fin ds.cells.length) (i : Fin ds.cells.length) :
    IsProbabilityMeasure (condCellLaw P ds X idx i) := by
  unfold condCellLaw
  split_ifs with h0
  · exact Measure.dirac.isProbabilityMeasure
  · have hprob : IsProbabilityMeasure (P[|idx ⁻¹' {i}]) := cond_isProbabilityMeasure h0
    have hX' : AEMeasurable X (P[|idx ⁻¹' {i}]) := hX.mono_ac cond_absolutelyContinuous
    exact ⟨by rw [Measure.map_apply_of_aemeasurable hX' MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma ae_mem_condCellLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ds : DempsterShafer) (X : Ω → ℝ) (hX : AEMeasurable X P)
    (idx : Ω → Fin ds.cells.length) (hidx_meas : ∀ i, MeasurableSet (idx ⁻¹' {i}))
    (hencl : ∀ᵐ ω ∂P, ds.cells[idx ω].interval.mem (X ω)) (i : Fin ds.cells.length) :
    ∀ᵐ x ∂(condCellLaw P ds X idx i), ds.cells[i].interval.mem x := by
  unfold condCellLaw
  split_ifs with h0
  · rw [ae_dirac_iff (measurableSet_Icc : MeasurableSet {x | ds.cells[i].interval.mem x})]
    exact ds.cells[i].interval.mem_lo
  · have hX' : AEMeasurable X (P[|idx ⁻¹' {i}]) := hX.mono_ac cond_absolutelyContinuous
    rw [ae_map_iff hX' (measurableSet_Icc : MeasurableSet {x | ds.cells[i].interval.mem x})]
    filter_upwards [cond_absolutelyContinuous hencl, ae_cond_mem (hidx_meas i)]
      with ω h1 (h2 : idx ω = i)
    rwa [← h2]

private lemma lintegral_map_eq_sum_condCellLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ds : DempsterShafer) (X : Ω → ℝ) (hX : AEMeasurable X P)
    (idx : Ω → Fin ds.cells.length) (hidx_meas : ∀ i, MeasurableSet (idx ⁻¹' {i}))
    (hmass : ∀ i, P.real (idx ⁻¹' {i}) = ds.cells[i].mass)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(P.map X) =
      ∑ i : Fin ds.cells.length,
        ENNReal.ofReal ds.cells[i].mass * ∫⁻ x, g x ∂(condCellLaw P ds X idx i) := by
  rw [lintegral_map' hg.aemeasurable hX]
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin ds.cells.length)), idx ⁻¹' {i}) = Set.univ := by
    ext ω; simp
  have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin ds.cells.length))
      (fun i ↦ idx ⁻¹' {i}) := fun i _ j _ hij ↦
    Set.disjoint_left.2 fun ω (hi : idx ω = i) (hj : idx ω = j) ↦ hij (hi.symm.trans hj)
  have hpart : ∫⁻ ω, g (X ω) ∂P =
      ∑ i : Fin ds.cells.length, ∫⁻ ω in idx ⁻¹' {i}, g (X ω) ∂P := by
    rw [← setLIntegral_univ, ← huniv,
      lintegral_biUnion_finset hdisj (fun i _ ↦ hidx_meas i) (fun ω ↦ g (X ω))]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hmass i, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  unfold condCellLaw
  split_ifs with h0
  · rw [h0, zero_mul, setLIntegral_measure_zero _ _ h0]
  · have hX' : AEMeasurable X (P[|idx ⁻¹' {i}]) := hX.mono_ac cond_absolutelyContinuous
    rw [lintegral_map' hg.aemeasurable hX']
    unfold ProbabilityTheory.cond
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 (measure_ne_top P _), one_mul]

private lemma lintegral_prod_cell_eq_one {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {I J : RealInterval}
    (hμ : ∀ᵐ x ∂μ, I.mem x) (hν : ∀ᵐ y ∂ν, J.mem y)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hIJ : ∀ x y, I.mem x → J.mem y → (x, y) ∈ E) :
    (μ.prod ν) E = 1 := by
  rw [Measure.prod_apply hE]
  have hae : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' E) = 1 := by
    filter_upwards [hμ] with x hx
    have hsub : ∀ᵐ y ∂ν, y ∈ Prod.mk x ⁻¹' E := by
      filter_upwards [hν] with y hy
      exact hIJ x y hx hy
    have hcompl := measure_compl
      (measurable_prodMk_left hE : MeasurableSet (Prod.mk x ⁻¹' E)) (measure_ne_top ν _)
    change ν {a | a ∉ Prod.mk x ⁻¹' E} = ν univ - ν (Prod.mk x ⁻¹' E) at hcompl
    rw [ae_iff.mp hsub, measure_univ] at hcompl
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hcompl.symm)
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

private lemma lintegral_prod_cell_eq_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure ν] {I J : RealInterval}
    (hμ : ∀ᵐ x ∂μ, I.mem x) (hν : ∀ᵐ y ∂ν, J.mem y)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hIJ : ∀ x y, I.mem x → J.mem y → (x, y) ∉ E) :
    (μ.prod ν) E = 0 := by
  rw [Measure.prod_apply hE]
  have hae : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' E) = 0 := by
    filter_upwards [hμ] with x hx
    have hsub : ∀ᵐ y ∂ν, y ∉ Prod.mk x ⁻¹' E := by
      filter_upwards [hν] with y hy
      exact hIJ x y hx hy
    exact measure_eq_zero_iff_ae_notMem.2 hsub
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- Soundness of independent binary interval arithmetic
`PaperLib.ProbabilityTheory.DempsterShafer.mapIndependent`: if `X` and `Y` are independent
(`IndepFun X Y P`), `idx₁` and `idx₂` are valid cell selectors for `ds₁` and `ds₂`, and `op`
soundly encloses a Borel measurable binary operation `f : ℝ → ℝ → ℝ`, then the pushforward law
`P.map (fun ω ↦ f (X ω) (Y ω))` belongs to `(ds₁.mapIndependent op ds₂).toPBox`. -/
theorem mem_toPBox_mapIndependent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ds₁ ds₂ : DempsterShafer)
    (op : RealInterval → RealInterval → RealInterval) (f : ℝ → ℝ → ℝ)
    (hf : Measurable (Function.uncurry f))
    (hop : ∀ I J x y, I.mem x → J.mem y → (op I J).mem (f x y))
    (X Y : Ω → ℝ) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : IndepFun X Y P)
    (idx₁ : Ω → Fin ds₁.cells.length) (idx₂ : Ω → Fin ds₂.cells.length)
    (hidx₁_meas : ∀ i, MeasurableSet (idx₁ ⁻¹' {i}))
    (hidx₂_meas : ∀ j, MeasurableSet (idx₂ ⁻¹' {j}))
    (hmass₁ : ∀ i, P.real (idx₁ ⁻¹' {i}) = ds₁.cells[i].mass)
    (hmass₂ : ∀ j, P.real (idx₂ ⁻¹' {j}) = ds₂.cells[j].mass)
    (hencl₁ : ∀ᵐ ω ∂P, ds₁.cells[idx₁ ω].interval.mem (X ω))
    (hencl₂ : ∀ᵐ ω ∂P, ds₂.cells[idx₂ ω].interval.mem (Y ω)) :
    (ds₁.mapIndependent op ds₂).toPBox.mem (P.map (fun ω ↦ f (X ω) (Y ω))) := by
  let μ := fun i ↦ condCellLaw P ds₁ X idx₁ i
  let ν := fun j ↦ condCellLaw P ds₂ Y idx₂ j
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := isProbabilityMeasure_condCellLaw P ds₁ X hX idx₁
  have hν_prob : ∀ j, IsProbabilityMeasure (ν j) := isProbabilityMeasure_condCellLaw P ds₂ Y hY idx₂
  have hμ_ae : ∀ i, ∀ᵐ x ∂(μ i), ds₁.cells[i].interval.mem x :=
    ae_mem_condCellLaw P ds₁ X hX idx₁ hidx₁_meas hencl₁
  have hν_ae : ∀ j, ∀ᵐ y ∂(ν j), ds₂.cells[j].interval.mem y :=
    ae_mem_condCellLaw P ds₂ Y hY idx₂ hidx₂_meas hencl₂
  have hfXY : AEMeasurable (fun ω ↦ f (X ω) (Y ω)) P := hf.comp_aemeasurable (hX.prodMk hY)
  rw [PBox.mem_iff]
  intro t
  let E : Set (ℝ × ℝ) := (Function.uncurry f) ⁻¹' Set.Iic t
  have hE_meas : MeasurableSet E := hf measurableSet_Iic
  have hprod_meas : ((P.map X).prod (P.map Y)) E =
      ∑ i : Fin ds₁.cells.length, ∑ j : Fin ds₂.cells.length,
        ENNReal.ofReal (ds₁.cells[i].mass * ds₂.cells[j].mass) * ((μ i).prod (ν j)) E := by
    rw [Measure.prod_apply hE_meas, lintegral_map_eq_sum_condCellLaw P ds₁ X hX idx₁ hidx₁_meas
      hmass₁ (measurable_measure_prodMk_left hE_meas)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hswap : (∫⁻ x, (P.map Y) (Prod.mk x ⁻¹' E) ∂(μ i)) =
        ∫⁻ y, (μ i) (Prod.mk y ⁻¹' (Prod.swap ⁻¹' E)) ∂(P.map Y) := by
      rw [← Measure.prod_apply hE_meas, ← (Measure.prod_swap (μ := P.map Y) (ν := μ i)),
        Measure.map_apply measurable_swap hE_meas, Measure.prod_apply (measurable_swap hE_meas)]
    rw [hswap, lintegral_map_eq_sum_condCellLaw P ds₂ Y hY idx₂ hidx₂_meas hmass₂
      (measurable_measure_prodMk_left (measurable_swap hE_meas)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod_ij : (∫⁻ y, (μ i) (Prod.mk y ⁻¹' (Prod.swap ⁻¹' E)) ∂(ν j)) =
        ((μ i).prod (ν j)) E := by
      rw [← Measure.prod_apply (measurable_swap hE_meas),
        ← Measure.map_apply measurable_swap hE_meas, Measure.prod_swap]
    rw [hprod_ij, ← mul_assoc, ENNReal.ofReal_mul ds₁.cells[i].mass_nonneg]
  have hcdf_eq : cdf (P.map (fun ω ↦ f (X ω) (Y ω))) t =
      ∑ i : Fin ds₁.cells.length, ∑ j : Fin ds₂.cells.length,
        ds₁.cells[i].mass * ds₂.cells[j].mass * ((μ i).prod (ν j)).real E := by
    have hpre : (fun ω ↦ f (X ω) (Y ω)) ⁻¹' Set.Iic t = (fun ω ↦ (X ω, Y ω)) ⁻¹' E := by rfl
    rw [Measure.cdf_map P _ hfXY t, measureReal_def, hpre,
      ← Measure.map_apply_of_aemeasurable (hX.prodMk hY) hE_meas,
      (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hXY, hprod_meas,
      ENNReal.toReal_sum (fun i _ ↦ ENNReal.sum_ne_top.2 fun j _ ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_sum (fun j _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg ds₁.cells[i].mass_nonneg ds₂.cells[j].mass_nonneg),
      measureReal_def]
  rw [toPBox_lo, toPBox_hi, belief_mapIndependent_Iic, plausibility_mapIndependent_Iic, hcdf_eq]
  refine ⟨Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_,
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_⟩
  · split_ifs with hhi
    · rw [measureReal_def, lintegral_prod_cell_eq_one (hμ_ae i) (hν_ae j) hE_meas
        fun x y hx hy ↦ (hop _ _ x y hx hy).2.trans hhi, ENNReal.toReal_one, mul_one]
    · exact mul_nonneg (mul_nonneg ds₁.cells[i].mass_nonneg ds₂.cells[j].mass_nonneg)
        measureReal_nonneg
  · split_ifs with hlo
    · exact mul_le_of_le_one_right
        (mul_nonneg ds₁.cells[i].mass_nonneg ds₂.cells[j].mass_nonneg) measureReal_le_one
    · rw [measureReal_def, lintegral_prod_cell_eq_zero (hμ_ae i) (hν_ae j) hE_meas
        fun x y hx hy hpE ↦ hlo ((hop _ _ x y hx hy).1.trans hpE), ENNReal.toReal_zero, mul_zero]

/-- Non-vacuity and nontriviality witness for `PaperLib.ProbabilityTheory.DempsterShafer`. -/
noncomputable instance instNontrivialDempsterShafer : Nontrivial DempsterShafer := by
  refine ⟨⟨⟨[⟨RealInterval.singleton 0, 1, zero_le_one⟩], by simp⟩,
    ⟨[⟨RealInterval.singleton 1, 1, zero_le_one⟩], by simp⟩, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun ds : DempsterShafer ↦ ds.belief {0}) h
  simp [belief_eq_sum_ite] at h0

end DempsterShafer

end PaperLib.ProbabilityTheory
