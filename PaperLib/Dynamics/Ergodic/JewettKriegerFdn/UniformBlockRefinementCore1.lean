module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

/-!
# Inductive Uniform Block Coding and Minimal Subshift Construction

This module formalizes the symbolic dynamics of minimal strictly ergodic subshifts,
combinatorial block-averaging bounds for spacer-tiled Rokhlin towers, and the inductive
uniform block-refinement construction on ergodic aperiodic standard Borel probability systems.

## Main Definitions
* `shiftMap`, `shiftMapInv`: the two-sided left and right shift maps on `ℤ → α`.
* `shiftWord`, `shiftCylinder`, `shiftWordFreq`: finite-word extraction, cylinder sets,
  and empirical word frequencies in the symbolic shift space `ℤ → α`.
* `IsSubshift`, `HasUniformWordFreq`, `IsMinimalSubshift`: closed shift-invariant subsets,
  uniform convergence of cylinder word frequencies, and topological minimality.
* `itinerary`, `itineraryMeasure`, `symbolicSupport`: the two-sided symbolic coding map,
  its pushforward shift-invariant measure, and its essential symbolic support.
* `spacerTilingCode`: measurable recoding of a finite partition outside a Rokhlin tower
  by tiling spacer excursions with a fixed uniform block.
* `recurrentSet`: the invariant full-measure set of points returning to a base set
  infinitely often in both past and future.

## Main Results
* `isMinimalSubshift_of_hasUniformWordFreq`: a subshift with uniform word frequencies that
  are strictly positive on all occurring words is minimal.
* `unique_measure_of_hasUniformWordFreq`: a subshift with uniform word frequencies admits
  at most one shift-invariant Borel probability measure supported on it (unique ergodicity).
* `strictly_ergodic_minimal_of_uniform_partition`: a partition with a.e. uniform word
  frequencies yields a minimal, uniquely ergodic symbolic support.
* `abs_shiftWordFreq_sub_le_of_block_decomp`: combinatorial frequency bound for any
  two-sided sequence decomposed into uniform `H`-blocks, uniform `N`-spacer blocks,
  and short tails.
* `exists_uniform_block_approx` and `exists_uniform_block_approx_le`: single-step uniform
  block recoding of any finite measurable partition on an ergodic aperiodic system.
* `exists_inductive_uniform_block_seq`: inductive sequence of uniform block refinements
  with summable modifications and an a.e. stabilizing measurable limit partition.
-/

@[expose] public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.UniformBlockRefinement

open MeasureTheory Filter Set Topology
open scoped ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions

/-! ### Section 1: Symbolic Shift Space, Cylinders, Uniform Frequencies, and Minimality -/

section SymbolicSubshift

variable {α : Type*}

/-- The left shift map on the two-sided sequence space `ℤ → α`. -/
def shiftMap (α : Type*) : (ℤ → α) → (ℤ → α) :=
  fun ω n => ω (n + 1)

/-- The right shift map (inverse of `shiftMap`) on `ℤ → α`. -/
def shiftMapInv (α : Type*) : (ℤ → α) → (ℤ → α) :=
  fun ω n => ω (n - 1)

lemma shiftMap_iterate (k : ℕ) (ω : ℤ → α) (n : ℤ) :
    (shiftMap α)^[k] ω n = ω (n + (k : ℤ)) := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [shiftMap, add_assoc]

lemma shiftMap_comp_shiftMapInv (ω : ℤ → α) :
    shiftMap α (shiftMapInv α ω) = ω := by
  ext n
  simp [shiftMap, shiftMapInv]

lemma shiftMapInv_comp_shiftMap (ω : ℤ → α) :
    shiftMapInv α (shiftMap α ω) = ω := by
  ext n
  simp [shiftMap, shiftMapInv]

lemma continuous_shiftMap [TopologicalSpace α] : Continuous (shiftMap α) :=
  continuous_pi fun n => continuous_apply (n + 1)

lemma continuous_shiftMapInv [TopologicalSpace α] : Continuous (shiftMapInv α) :=
  continuous_pi fun n => continuous_apply (n - 1)

lemma measurable_shiftMap [MeasurableSpace α] : Measurable (shiftMap α) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)

/-- The finite word of length `L` starting at index `0` in `ω : ℤ → α`. -/
def shiftWord (ω : ℤ → α) (L : ℕ) : Fin L → α :=
  fun i => ω (i.1 : ℤ)

/-- The cylinder set in `ℤ → α` fixing the word `w : Fin L → α` starting at index `a : ℤ`. -/
def shiftCylinder (a : ℤ) {L : ℕ} (w : Fin L → α) : Set (ℤ → α) :=
  {ω | ∀ i : Fin L, ω (a + (i.1 : ℤ)) = w i}

lemma shiftCylinder_zero {L : ℕ} (w : Fin L → α) :
    shiftCylinder (0 : ℤ) w = {ω | shiftWord ω L = w} := by
  ext ω
  simp [shiftCylinder, shiftWord, funext_iff]

lemma shiftMap_preimage_shiftCylinder (a : ℤ) {L : ℕ} (w : Fin L → α) :
    shiftMap α ⁻¹' shiftCylinder a w = shiftCylinder (a + 1) w := by
  ext ω
  simp only [Set.mem_preimage, shiftCylinder, Set.mem_ofPred_eq, shiftMap]
  constructor <;> intro h i <;> convert h i using 2 <;> omega

lemma isClopen_shiftCylinder [TopologicalSpace α] [DiscreteTopology α]
    (a : ℤ) {L : ℕ} (w : Fin L → α) :
    IsClopen (shiftCylinder a w) := by
  have h : shiftCylinder a w = ⋂ i : Fin L, (fun ω : ℤ → α => ω (a + (i.1 : ℤ))) ⁻¹' {w i} := by
    ext ω
    simp [shiftCylinder]
  rw [h]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete {w i}).preimage (continuous_apply (a + (i.1 : ℤ)))

lemma measurableSet_shiftCylinder [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : ℤ) {L : ℕ} (w : Fin L → α) :
    MeasurableSet (shiftCylinder a w) := by
  have h : shiftCylinder a w = ⋂ i : Fin L, (fun ω : ℤ → α => ω (a + (i.1 : ℤ))) ⁻¹' {w i} := by
    ext ω
    simp [shiftCylinder]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_singleton (w i)).preimage (measurable_pi_apply (a + (i.1 : ℤ)))

/-- Every open neighborhood of `ω` in `ℤ → α` contains a cylinder around `ω`. -/
lemma exists_shiftCylinder_subset_of_mem_open [TopologicalSpace α]
    (U : Set (ℤ → α)) (hU : IsOpen U) (ω : ℤ → α) (hω : ω ∈ U) :
    ∃ (a : ℤ) (L : ℕ) (w : Fin L → α), ω ∈ shiftCylinder a w ∧ shiftCylinder a w ⊆ U := by
  rcases isOpen_pi_iff.mp hU ω hω with ⟨I, u, hu, hIU⟩
  rcases I.eq_empty_or_nonempty with rfl | hI
  · refine ⟨0, 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun ω' _ => hIU ?_⟩
    simp
  · let a : ℤ := I.min' hI
    let b : ℤ := I.max' hI
    let L : ℕ := (b - a + 1).toNat
    refine ⟨a, L, fun i => ω (a + (i.1 : ℤ)), fun _ => rfl, fun ω' hω' => hIU fun k hk => ?_⟩
    have hak : a ≤ k := I.min'_le k hk
    have hkb : k ≤ b := I.le_max' k hk
    have hlt : (k - a).toNat < L := by omega
    have h1 : ω' (a + ((k - a).toNat : ℤ)) = ω (a + ((k - a).toNat : ℤ)) :=
      hω' ⟨(k - a).toNat, hlt⟩
    have hka : a + ((k - a).toNat : ℤ) = k := by omega
    rw [hka] at h1
    rw [h1]
    exact (hu k hk).2

/-- The empirical frequency of occurrences of `w : Fin L → α` among the first `N` shifts of `ω`. -/
noncomputable def shiftWordFreq [DecidableEq α] (ω : ℤ → α) (L : ℕ) (w : Fin L → α) (N : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin N)).filter fun k =>
    shiftWord ((shiftMap α)^[k.1] ω) L = w).card : ℝ) / (N : ℝ)

lemma shiftWordFreq_nonneg [DecidableEq α] (ω : ℤ → α) (L : ℕ) (w : Fin L → α) (N : ℕ) :
    0 ≤ shiftWordFreq ω L w N := by
  unfold shiftWordFreq
  positivity

lemma shiftWordFreq_le_one [DecidableEq α] (ω : ℤ → α) (L : ℕ) (w : Fin L → α) (N : ℕ) :
    shiftWordFreq ω L w N ≤ 1 := by
  unfold shiftWordFreq
  by_cases hN : N = 0
  · subst hN; simp
  · rw [div_le_one (by positivity)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- A nonempty closed two-sided shift-invariant subset of `ℤ → α`. -/
def IsSubshift [TopologicalSpace α] (K : Set (ℤ → α)) : Prop :=
  K.Nonempty ∧ IsClosed K ∧ MapsTo (shiftMap α) K K ∧ MapsTo (shiftMapInv α) K K

/-- Uniform convergence of all cylinder word frequencies on `K` to a limit function `c`. -/
def HasUniformWordFreq [DecidableEq α] (K : Set (ℤ → α))
    (c : ∀ L : ℕ, (Fin L → α) → ℝ) : Prop :=
  ∀ (L : ℕ) (w : Fin L → α) (ε : ℝ), 0 < ε →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ω ∈ K, |shiftWordFreq ω L w N - c L w| < ε

/-- A subshift in which every forward orbit is dense. -/
def IsMinimalSubshift [TopologicalSpace α] (K : Set (ℤ → α)) : Prop :=
  IsSubshift K ∧ ∀ ω ∈ K, K ⊆ closure (Set.range fun n : ℕ => (shiftMap α)^[n] ω)

/-- If a word has strictly positive uniform frequency on `K`, it occurs with bounded gaps
in every point of `K`. -/
lemma exists_shift_mem_shiftCylinder_of_pos_freq [DecidableEq α]
    (K : Set (ℤ → α)) {c : ∀ L : ℕ, (Fin L → α) → ℝ}
    (hunif : HasUniformWordFreq K c) (L : ℕ) (w : Fin L → α) (hpos : 0 < c L w) :
    ∃ N : ℕ, ∀ ω ∈ K, ∃ k < N, shiftWord ((shiftMap α)^[k] ω) L = w := by
  obtain ⟨N₀, hN₀⟩ := hunif L w (c L w / 2) (half_pos hpos)
  refine ⟨max N₀ 1, fun ω hω => ?_⟩
  have h := hN₀ (max N₀ 1) (le_max_left _ _) ω hω
  have hpos_freq : 0 < shiftWordFreq ω L w (max N₀ 1) := by
    linarith [(abs_lt.mp h).1]
  unfold shiftWordFreq at hpos_freq
  have hNpos : (0 : ℝ) < ((max N₀ 1 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
  have hcard_pos : 0 < ((Finset.univ : Finset (Fin (max N₀ 1))).filter fun k =>
      shiftWord ((shiftMap α)^[k.1] ω) L = w).card := by
    exact_mod_cast (div_pos_iff_of_pos_right hNpos).mp hpos_freq
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨k.1, k.2, (Finset.mem_filter.mp hk).2⟩

/-- A subshift with uniform word frequencies that are strictly positive on every occurring
word is minimal. -/
theorem isMinimalSubshift_of_hasUniformWordFreq [TopologicalSpace α]
    [DecidableEq α] (K : Set (ℤ → α)) {c : ∀ L : ℕ, (Fin L → α) → ℝ}
    (hK : IsSubshift K) (hunif : HasUniformWordFreq K c)
    (hpos : ∀ (L : ℕ) (w : Fin L → α), (∃ ω ∈ K, shiftWord ω L = w) → 0 < c L w) :
    IsMinimalSubshift K := by
  have hinv_iter : ∀ (k : ℕ) (x : ℤ → α) (n : ℤ),
      (shiftMapInv α)^[k] x n = x (n - (k : ℤ)) := by
    intro k
    induction k with
    | zero => intro x n; simp
    | succ k ih =>
      intro x n
      rw [Function.iterate_succ_apply, ih]
      simp [shiftMapInv, sub_sub]
  have hshift : ∀ (z : ℤ) (x : ℤ → α), x ∈ K → (fun n => x (n + z)) ∈ K := by
    intro z x hx
    cases z with
    | ofNat m =>
      have h : (fun n => x (n + Int.ofNat m)) = (shiftMap α)^[m] x := by
        ext n
        exact (shiftMap_iterate m x n).symm
      rw [h]
      exact hK.2.2.1.iterate m hx
    | negSucc m =>
      have h : (fun n => x (n + Int.negSucc m)) = (shiftMapInv α)^[m + 1] x := by
        ext n
        rw [hinv_iter]
        have hn : n + Int.negSucc m = n - ((m + 1 : ℕ) : ℤ) := by omega
        rw [hn]
      rw [h]
      exact hK.2.2.2.iterate (m + 1) hx
  refine ⟨hK, fun ω hω ω' hω' => ?_⟩
  rw [mem_closure_iff]
  intro U hU hω'U
  rcases exists_shiftCylinder_subset_of_mem_open U hU ω' hω'U with ⟨a, L, w, hω'cyl, hcylU⟩
  have hcw : 0 < c L w := by
    apply hpos L w
    refine ⟨fun n => ω' (n + a), hshift a ω' hω', ?_⟩
    ext i
    simpa [shiftWord, add_comm] using hω'cyl i
  rcases exists_shift_mem_shiftCylinder_of_pos_freq K hunif L w hcw with ⟨N, hN⟩
  rcases hN (fun n => ω (n + a)) (hshift a ω hω) with ⟨k, _, hk⟩
  refine ⟨(shiftMap α)^[k] ω, hcylU ?_, ⟨k, rfl⟩⟩
  intro i
  have hi := congrFun hk i
  simp only [shiftWord, shiftMap_iterate] at hi ⊢
  convert hi using 2
  omega

/-- For any shift-invariant probability measure `ν`, the integral of `shiftWordFreq` equals
the measure of the corresponding cylinder set. -/
lemma integral_shiftWordFreq [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
    (ν : Measure (ℤ → α)) [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving (shiftMap α) ν ν) (L : ℕ) (w : Fin L → α) (N : ℕ) (hN : 0 < N) :
    ∫ ω, shiftWordFreq ω L w N ∂ν = ν.real (shiftCylinder 0 w) := by
  have hmeas : MeasurableSet (shiftCylinder 0 w) := measurableSet_shiftCylinder 0 w
  have hmeas_k : ∀ k : Fin N, MeasurableSet ((shiftMap α)^[k.1] ⁻¹' shiftCylinder 0 w) := fun k =>
    hmeas.preimage (measurable_shiftMap.iterate k.1)
  have hrew : ∀ ω, shiftWordFreq ω L w N =
      (∑ k : Fin N, ((shiftMap α)^[k.1] ⁻¹' shiftCylinder 0 w).indicator (1 : (ℤ → α) → ℝ) ω) /
        (N : ℝ) := by
    intro ω
    unfold shiftWordFreq
    rw [Finset.card_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : shiftWord ((shiftMap α)^[k.1] ω) L = w <;>
      simp [shiftCylinder_zero, h]
  have hint_k : ∀ k : Fin N,
      Integrable (((shiftMap α)^[k.1] ⁻¹' shiftCylinder 0 w).indicator (1 : (ℤ → α) → ℝ)) ν :=
    fun k => (integrable_const (1 : ℝ)).indicator (hmeas_k k)
  have hint_sum : ∀ (s : Finset (Fin N)),
      Integrable
        (fun ω => ∑ k ∈ s, ((shiftMap α)^[k.1] ⁻¹' shiftCylinder 0 w).indicator (1 : (ℤ → α) → ℝ) ω)
        ν ∧
      ∫ ω, (∑ k ∈ s, ((shiftMap α)^[k.1] ⁻¹' shiftCylinder 0 w).indicator (1 : (ℤ → α) → ℝ) ω) ∂ν =
        ∑ k ∈ s, ∫ ω, ((shiftMap α)^[k.1] ⁻¹' shiftCylinder 0 w).indicator (1 : (ℤ → α)
            → ℝ) ω ∂ν := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_k a).add ih.1, by rw [integral_add (hint_k a) ih.1, ih.2]⟩
  simp_rw [hrew]
  rw [integral_div, (hint_sum Finset.univ).2]
  have hterm : ∀ k : Fin N,
      ∫ ω, ((shiftMap α)^[k.1] ⁻¹' shiftCylinder 0 w).indicator (1 : (ℤ → α) → ℝ) ω ∂ν =
        ν.real (shiftCylinder 0 w) := by
    intro k
    rw [integral_indicator_one (hmeas_k k)]
    simp only [Measure.real, (hmp.iterate k.1).measure_preimage hmeas.nullMeasurableSet]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

/-- On a subshift with uniform word frequencies `c`, every shift-invariant probability measure
supported on `K` assigns measure `c L w` to every cylinder `shiftCylinder 0 w`. -/
lemma measureReal_shiftCylinder_of_hasUniformWordFreq
    [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
    (K : Set (ℤ → α)) (c : ∀ L : ℕ, (Fin L → α) → ℝ)
    (hunif : HasUniformWordFreq K c)
    (ν : Measure (ℤ → α)) [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving (shiftMap α) ν ν) (hsupp : ν Kᶜ = 0)
    (L : ℕ) (w : Fin L → α) :
    ν.real (shiftCylinder 0 w) = c L w := by
  have hle : ∀ ε > 0, |ν.real (shiftCylinder 0 w) - c L w| ≤ ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hunif L w ε hε
    set N := max N₀ 1
    have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hmeas : Measurable (fun ω => shiftWordFreq ω L w N) := by
      have heq : (fun ω => shiftWordFreq ω L w N) =
          fun ω => (∑ k : Fin N,
            (((shiftMap α)^[k.1]) ⁻¹' shiftCylinder 0 w).indicator
              (fun _ => (1 : ℝ)) ω) / (N : ℝ) := by
        ext ω
        simp [shiftWordFreq, Set.indicator_apply, shiftCylinder_zero, Finset.sum_boole]
      rw [heq]
      exact (Finset.measurable_sum Finset.univ fun k _ =>
        measurable_const.indicator
          ((measurableSet_shiftCylinder 0 w).preimage
            (measurable_shiftMap.iterate k.1))).div_const _
    have hint_freq : Integrable (fun ω => shiftWordFreq ω L w N) ν :=
      Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (shiftWordFreq_nonneg _ _ _ _)]
        exact shiftWordFreq_le_one _ _ _ _)
    have hsub : ν.real (shiftCylinder 0 w) - c L w =
        ∫ ω, (shiftWordFreq ω L w N - c L w) ∂ν := by
      rw [← integral_shiftWordFreq ν hmp L w N hNpos,
        integral_sub hint_freq (integrable_const _)]
      simp
    calc |ν.real (shiftCylinder 0 w) - c L w|
        = |∫ ω, (shiftWordFreq ω L w N - c L w) ∂ν| := by rw [hsub]
      _ ≤ ∫ ω, |shiftWordFreq ω L w N - c L w| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, ε ∂ν := by
          refine integral_mono_ae
            (hint_freq.sub (integrable_const _)).abs (integrable_const ε) ?_
          filter_upwards [ae_iff.mpr hsupp] with ω hω
          exact le_of_lt (hN₀ N (le_max_left _ _) ω hω)
      _ = ε := by simp
  have h0 : |ν.real (shiftCylinder 0 w) - c L w| ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε => by simpa using hle ε hε
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))

/-- Two shift-invariant probability measures on `ℤ → α` (with finite `α`) that agree on all
`0`-anchored cylinder sets are equal. -/
lemma eq_measure_of_shiftCylinder_zero_eq
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ν₁ ν₂ : Measure (ℤ → α)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hmp₁ : MeasurePreserving (shiftMap α) ν₁ ν₁)
    (hmp₂ : MeasurePreserving (shiftMap α) ν₂ ν₂)
    (heq : ∀ (L : ℕ) (w : Fin L → α), ν₁ (shiftCylinder 0 w) = ν₂ (shiftCylinder 0 w)) :
    ν₁ = ν₂ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hshift : ∀ (ν : Measure (ℤ → α)), MeasurePreserving (shiftMap α) ν ν →
      ∀ (a : ℤ) (L : ℕ) (w : Fin L → α), ν (shiftCylinder a w) = ν (shiftCylinder 0 w) := by
    intro ν hmp a L w
    induction a using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [← shiftMap_preimage_shiftCylinder (n : ℤ) w,
        hmp.measure_preimage (measurableSet_shiftCylinder (n : ℤ) w).nullMeasurableSet, ih]
    | pred n ih =>
      have hpre : shiftMap α ⁻¹' shiftCylinder (-(n : ℤ) - 1) w = shiftCylinder (-(n : ℤ)) w := by
        rw [shiftMap_preimage_shiftCylinder]
        congr 1
        omega
      rw [← ih, ← hpre,
        hmp.measure_preimage (measurableSet_shiftCylinder (-(n : ℤ) - 1) w).nullMeasurableSet]
  have heq_all : ∀ (a : ℤ) (L : ℕ) (w : Fin L → α),
      ν₁ (shiftCylinder a w) = ν₂ (shiftCylinder a w) := by
    intro a L w
    rw [hshift ν₁ hmp₁ a L w, hshift ν₂ hmp₂ a L w, heq L w]
  let C : Set (Set (ℤ → α)) :=
    {S | ∃ (I : Finset ℤ) (t : ℤ → Set α), S = Set.pi (I : Set ℤ) t}
  have hgen : (inferInstance : MeasurableSpace (ℤ → α)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rintro s ⟨u, _, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{i}, fun _ => u, ?_⟩
      ext ω
      simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨I, t, rfl⟩
      exact MeasurableSet.pi I.countable_toSet fun i _ => MeasurableSet.of_discrete
  have hpi : IsPiSystem C := by
    rintro _ ⟨I₁, t₁, rfl⟩ _ ⟨I₂, t₂, rfl⟩ _
    refine ⟨I₁ ∪ I₂, fun i => (if i ∈ I₁ then t₁ i else Set.univ) ∩
      (if i ∈ I₂ then t₂ i else Set.univ), ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨h₁, h₂⟩ i _
      constructor
      · split_ifs with hi <;> [exact h₁ i hi; trivial]
      · split_ifs with hi <;> [exact h₂ i hi; trivial]
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h' := (h i (Or.inl hi)).1
        simpa [hi] using h'
      · have h' := (h i (Or.inr hi)).2
        simpa [hi] using h'
  refine ext_of_generate_finite C hgen hpi (fun S hS => ?_) (by simp)
  rcases hS with ⟨I, t, rfl⟩
  by_cases hI : I.Nonempty
  · let a : ℤ := I.min' hI
    let b : ℤ := I.max' hI
    let L : ℕ := (b - a + 1).toNat
    let W : Finset (Fin L → α) :=
      Finset.univ.filter fun w => ∀ k : Fin L, a + (k.1 : ℤ) ∈ I → w k ∈ t (a + (k.1 : ℤ))
    have hEq : Set.pi (I : Set ℤ) t = ⋃ w ∈ W, shiftCylinder a w := by
      ext ω
      simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, exists_prop]
      constructor
      · intro hω
        refine ⟨fun k => ω (a + (k.1 : ℤ)), ?_, fun k => rfl⟩
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
        intro k hk
        exact hω (a + (k.1 : ℤ)) hk
      · rintro ⟨w, hw, hωw⟩ i hi
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have ha : a ≤ i := Finset.min'_le I i hi
        have hb : i ≤ b := Finset.le_max' I i hi
        have hk : (i - a).toNat < L := by omega
        let k : Fin L := ⟨(i - a).toNat, hk⟩
        have hik : a + (k.1 : ℤ) = i := by simp only [k]; omega
        have hmem := hw k (hik.symm ▸ hi)
        have heqω := hωw k
        rw [hik] at heqω hmem
        rwa [heqω]
    have hdisj : Set.PairwiseDisjoint (W : Set (Fin L → α)) (fun w => shiftCylinder a w) := by
      intro w₁ _ w₂ _ hne
      refine Set.disjoint_left.2 fun ω h₁ h₂ => hne ?_
      funext k
      exact (h₁ k).symm.trans (h₂ k)
    rw [hEq, measure_biUnion_finset hdisj (fun w _ => measurableSet_shiftCylinder a w),
      measure_biUnion_finset hdisj (fun w _ => measurableSet_shiftCylinder a w)]
    exact Finset.sum_congr rfl fun w _ => heq_all a L w
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp

/-- Unique ergodicity: a subshift with uniform word frequencies supports at most one
shift-invariant probability measure. -/
theorem unique_measure_of_hasUniformWordFreq
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α]
    {K : Set (ℤ → α)} {c : ∀ L : ℕ, (Fin L → α) → ℝ}
    (hunif : HasUniformWordFreq K c)
    (ν₁ ν₂ : Measure (ℤ → α)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hmp₁ : MeasurePreserving (shiftMap α) ν₁ ν₁)
    (hmp₂ : MeasurePreserving (shiftMap α) ν₂ ν₂)
    (hsupp₁ : ν₁ Kᶜ = 0) (hsupp₂ : ν₂ Kᶜ = 0) :
    ν₁ = ν₂ := by
  refine eq_measure_of_shiftCylinder_zero_eq ν₁ ν₂ hmp₁ hmp₂ fun L w => ?_
  have h1 := measureReal_shiftCylinder_of_hasUniformWordFreq K c hunif ν₁ hmp₁ hsupp₁ L w
  have h2 := measureReal_shiftCylinder_of_hasUniformWordFreq K c hunif ν₂ hmp₂ hsupp₂ L w
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν₁ _), ← ENNReal.ofReal_toReal (measure_ne_top ν₂ _)]
  change ENNReal.ofReal (ν₁.real (shiftCylinder 0 w)) = ENNReal.ofReal (ν₂.real (shiftCylinder 0 w))
  rw [h1, h2]

end SymbolicSubshift

/-! ### Section 2: Itinerary Coding Map and Essential Symbolic Support -/

section ItineraryCoding

variable {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]

/-- The two-sided symbolic itinerary of `x : X` under an invertible transformation `e`
and partition `π : X → α`. -/
def itinerary (e : X ≃ᵐ X) (π : X → α) (x : X) : ℤ → α :=
  fun n => π ((e.toEquiv ^ n) x)

omit [MeasurableSpace α] in
lemma itinerary_equivariant (e : X ≃ᵐ X) (π : X → α) (x : X) :
    itinerary e π (e x) = shiftMap α (itinerary e π x) := by
  ext n
  simp only [itinerary, shiftMap]
  congr 1
  rw [zpow_add_one]
  rfl

omit [MeasurableSpace α] in
lemma itinerary_symm_equivariant (e : X ≃ᵐ X) (π : X → α) (x : X) :
    itinerary e π (e.symm x) = shiftMapInv α (itinerary e π x) := by
  ext n
  simp only [itinerary, shiftMapInv]
  congr 1
  rw [zpow_sub_one]
  rfl

lemma pow_toEquiv_apply (e : X ≃ᵐ X) (k : ℕ) (x : X) :
    (e.toEquiv ^ k) x = e^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]
    rfl

lemma zpow_negSucc_toEquiv_apply (e : X ≃ᵐ X) (k : ℕ) (x : X) :
    (e.toEquiv ^ Int.negSucc k) x = (e.symm)^[k + 1] x := by
  rw [zpow_negSucc, ← inv_pow]
  exact pow_toEquiv_apply e.symm (k + 1) x

lemma measurable_zpow_toEquiv (e : X ≃ᵐ X) (n : ℤ) :
    Measurable (fun x : X => (e.toEquiv ^ n) x) := by
  cases n with
  | ofNat k =>
    have h : (fun x : X => (e.toEquiv ^ Int.ofNat k) x) = e^[k] := by
      ext x; exact pow_toEquiv_apply e k x
    rw [h]
    exact e.measurable.iterate k
  | negSucc k =>
    have h : (fun x : X => (e.toEquiv ^ Int.negSucc k) x) = (e.symm)^[k + 1] := by
      ext x; exact zpow_negSucc_toEquiv_apply e k x
    rw [h]
    exact e.symm.measurable.iterate (k + 1)

lemma measurable_itinerary (e : X ≃ᵐ X) {π : X → α} (hπ : Measurable π) :
    Measurable (itinerary e π) :=
  measurable_pi_iff.mpr fun n => hπ.comp (measurable_zpow_toEquiv e n)

omit [MeasurableSpace α] in
lemma shiftWord_itinerary (e : X ≃ᵐ X) (π : X → α) (L : ℕ) (x : X) :
    shiftWord (itinerary e π x) L = itineraryWord e π L x := by
  ext i
  simp only [shiftWord, itinerary, itineraryWord, zpow_natCast]
  rw [pow_toEquiv_apply]

omit [MeasurableSpace α] in
lemma shiftWordFreq_itinerary [DecidableEq α] (e : X ≃ᵐ X) (π : X → α)
    (L : ℕ) (w : Fin L → α) (N : ℕ) (x : X) :
    shiftWordFreq (itinerary e π x) L w N = wordFreq e π L w N x := by
  have hiter : ∀ k : ℕ, (shiftMap α)^[k] (itinerary e π x) = itinerary e π (e^[k] x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ← itinerary_equivariant]
  rw [shiftWordFreq, wordFreq_eq_card_div]
  simp only [hiter, shiftWord_itinerary]

/-- The pushforward measure of `μ` along the two-sided itinerary map `itinerary e π`. -/
noncomputable def itineraryMeasure (e : X ≃ᵐ X) (μ : Measure X) (π : X → α) :
    Measure (ℤ → α) :=
  μ.map (itinerary e π)

lemma measurePreserving_itinerary (e : X ≃ᵐ X) (μ : Measure X) (π : X → α) (hπ : Measurable π) :
    MeasurePreserving (itinerary e π) μ (itineraryMeasure e μ π) :=
  ⟨measurable_itinerary e hπ, rfl⟩

lemma measurePreserving_shiftMap_itineraryMeasure (e : X ≃ᵐ X) (μ : Measure X)
    (hmp : MeasurePreserving e μ μ) (π : X → α) (hπ : Measurable π) :
    MeasurePreserving (shiftMap α) (itineraryMeasure e μ π) (itineraryMeasure e μ π) := by
  refine ⟨measurable_shiftMap, ?_⟩
  unfold itineraryMeasure
  rw [Measure.map_map measurable_shiftMap (measurable_itinerary e hπ)]
  have hcomp : shiftMap α ∘ itinerary e π = itinerary e π ∘ e :=
    funext fun x => (itinerary_equivariant e π x).symm
  rw [hcomp, ← Measure.map_map (measurable_itinerary e hπ) e.measurable, hmp.map_eq]

lemma itineraryMeasure_shiftCylinder_zero [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) (π : X → α) (hπ : Measurable π)
    (L : ℕ) (w : Fin L → α) :
    itineraryMeasure e μ π (shiftCylinder 0 w) = μ (wordCylinder e π L w) := by
  rw [itineraryMeasure,
      Measure.map_apply (measurable_itinerary e hπ) (measurableSet_shiftCylinder 0 w)]
  congr 1
  ext x
  simp only [Set.mem_preimage, shiftCylinder_zero, Set.mem_ofPred_eq, shiftWord_itinerary,
    wordCylinder_eq_iInter, Set.mem_iInter, Set.mem_singleton_iff, funext_iff, itineraryWord]

/-- The essential symbolic support of `(e, μ, π)`: all sequences `ω : ℤ → α` every finite
cylinder around which has positive `μ`-measure. -/
def symbolicSupport (e : X ≃ᵐ X) (μ : Measure X) (π : X → α) : Set (ℤ → α) :=
  {ω | ∀ (a : ℤ) (L : ℕ),
    0 < μ (itinerary e π ⁻¹' shiftCylinder a (fun i : Fin L => ω (a + (i.1 : ℤ))))}

lemma isSubshift_symbolicSupport [Finite α] [TopologicalSpace α] [DiscreteTopology α]
    [MeasurableSingletonClass α]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (π : X → α) (hπ : Measurable π) :
    IsSubshift (symbolicSupport e μ π) ∧
      itineraryMeasure e μ π (symbolicSupport e μ π)ᶜ = 0 := by
  have hcompl : (symbolicSupport e μ π)ᶜ =
      ⋃ (a : ℤ) (L : ℕ) (w : Fin L → α)
        (_ : μ (itinerary e π ⁻¹' shiftCylinder a w) = 0), shiftCylinder a w := by
    ext ω
    simp only [Set.mem_compl_iff, symbolicSupport, Set.mem_ofPred_eq, not_forall,
      not_lt, nonpos_iff_eq_zero, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, L, h0⟩
      exact ⟨a, L, fun i => ω (a + (i.1 : ℤ)), h0, fun _ => rfl⟩
    · rintro ⟨a, L, w, h0, hmem⟩
      refine ⟨a, L, ?_⟩
      have hw : (fun i : Fin L => ω (a + (i.1 : ℤ))) = w := funext hmem
      rwa [hw]
  have hclosed : IsClosed (symbolicSupport e μ π) := by
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_iUnion fun a => isOpen_iUnion fun L =>
      isOpen_iUnion fun w => isOpen_iUnion fun _ => (isClopen_shiftCylinder a w).isOpen
  have hnull : itineraryMeasure e μ π (symbolicSupport e μ π)ᶜ = 0 := by
    rw [hcompl]
    refine measure_iUnion_null fun a => measure_iUnion_null fun L =>
      measure_iUnion_null fun w => measure_iUnion_null fun h0 => ?_
    rw [itineraryMeasure,
        Measure.map_apply (measurable_itinerary e hπ) (measurableSet_shiftCylinder a w)]
    exact h0
  have hne : (symbolicSupport e μ π).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 : itineraryMeasure e μ π Set.univ = 1 := by
      rw [itineraryMeasure, Measure.map_apply (measurable_itinerary e hπ) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    rw [h, Set.compl_empty] at hnull
    exact zero_ne_one (hnull.symm.trans h1)
  have hshift_meas : ∀ (a : ℤ) (L : ℕ) (w : Fin L → α),
      μ (itinerary e π ⁻¹' shiftCylinder (a + 1) w) = μ (itinerary e π ⁻¹' shiftCylinder a w) := by
    intro a L w
    have hpre : itinerary e π ⁻¹' shiftCylinder (a + 1) w =
        e ⁻¹' (itinerary e π ⁻¹' shiftCylinder a w) := by
      rw [← shiftMap_preimage_shiftCylinder]
      ext x
      simp only [Set.mem_preimage, itinerary_equivariant]
    rw [hpre, hmp.measure_preimage_emb e.measurableEmbedding]
  have hmaps : MapsTo (shiftMap α) (symbolicSupport e μ π) (symbolicSupport e μ π) := by
    intro ω hω a L
    have hw : (fun i : Fin L => shiftMap α ω (a + (i.1 : ℤ))) =
        (fun i : Fin L => ω ((a + 1) + (i.1 : ℤ))) := by
      ext i
      simp only [shiftMap]
      congr 1
      omega
    rw [hw, ← hshift_meas a L]
    exact hω (a + 1) L
  have hmapsInv : MapsTo (shiftMapInv α) (symbolicSupport e μ π) (symbolicSupport e μ π) := by
    intro ω hω a L
    have hw : (fun i : Fin L => shiftMapInv α ω (a + (i.1 : ℤ))) =
        (fun i : Fin L => ω ((a - 1) + (i.1 : ℤ))) := by
      ext i
      simp only [shiftMapInv]
      congr 1
      omega
    rw [hw]
    have h1 := hshift_meas (a - 1) L (fun i : Fin L => ω ((a - 1) + (i.1 : ℤ)))
    rw [sub_add_cancel] at h1
    rw [h1]
    exact hω (a - 1) L
  exact ⟨⟨hne, hclosed, hmaps, hmapsInv⟩, hnull⟩

/-- If `π` has uniform empirical word frequencies on a full-measure set `X₀`, then the
essential symbolic support `symbolicSupport e μ π` has uniform word frequencies everywhere. -/
lemma hasUniformWordFreq_symbolicSupport_of_ae [DecidableEq α]
    (e : X ≃ᵐ X) (μ : Measure X)
    (π : X → α) (_hπ : Measurable π)
    {X₀ : Set X} (hX₀ : μ X₀ᶜ = 0)
    (hunif : ∀ (L : ℕ) (w : Fin L → α) (ε : ℝ), 0 < ε →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ X₀,
        |wordFreq e π L w N x - μ.real (wordCylinder e π L w)| < ε) :
    HasUniformWordFreq (symbolicSupport e μ π) (fun L w => μ.real (wordCylinder e π L w)) := by
  intro L w ε hε
  obtain ⟨N₀, hN₀⟩ := hunif L w ε hε
  refine ⟨N₀, fun N hN ω hω => ?_⟩
  let S := itinerary e π ⁻¹' shiftCylinder (0 : ℤ) (fun i : Fin (N + L) => ω (0 + (i.1 : ℤ)))
  have hpos : 0 < μ S := hω 0 (N + L)
  have hne : (S ∩ X₀).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hsub : S ⊆ X₀ᶜ := (Set.disjoint_iff_inter_eq_empty.mpr h).subset_compl_right
    exact hpos.not_ge ((measure_mono hsub).trans hX₀.le)
  obtain ⟨x, hxS, hx₀⟩ := hne
  have hfreq : shiftWordFreq ω L w N = wordFreq e π L w N x := by
    rw [← shiftWordFreq_itinerary e π L w N x]
    unfold shiftWordFreq
    have hcard : ((Finset.univ : Finset (Fin N)).filter fun k =>
        shiftWord ((shiftMap α)^[k.1] ω) L = w) =
      ((Finset.univ : Finset (Fin N)).filter fun k =>
        shiftWord ((shiftMap α)^[k.1] (itinerary e π x)) L = w) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hw : shiftWord ((shiftMap α)^[k.1] ω) L =
          shiftWord ((shiftMap α)^[k.1] (itinerary e π x)) L := by
        ext i
        simp only [shiftWord, shiftMap_iterate]
        have hi := hxS ⟨i.1 + k.1, by omega⟩
        simp only [zero_add, Nat.cast_add] at hi
        exact hi.symm
      rw [hw]
    rw [hcard]
  rw [hfreq]
  exact hN₀ N hN x hx₀

/-- A finite measurable partition with a.e. uniform word frequencies yields a minimal,
uniquely ergodic subshift `K = symbolicSupport e μ π` whose unique shift-invariant
probability measure is `itineraryMeasure e μ π`. -/
theorem strictly_ergodic_minimal_of_uniform_partition
    [Finite α] [TopologicalSpace α] [DiscreteTopology α]
    [DiscreteMeasurableSpace α] [DecidableEq α]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (π : X → α) (hπ : Measurable π)
    {X₀ : Set X} (hX₀ : μ X₀ᶜ = 0)
    (hunif : ∀ (L : ℕ) (w : Fin L → α) (ε : ℝ), 0 < ε →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ X₀,
        |wordFreq e π L w N x - μ.real (wordCylinder e π L w)| < ε) :
    IsMinimalSubshift (symbolicSupport e μ π) ∧
      HasUniformWordFreq (symbolicSupport e μ π) (fun L w => μ.real (wordCylinder e π L w)) ∧
      ∀ (ν : Measure (ℤ → α)) [IsProbabilityMeasure ν],
        MeasurePreserving (shiftMap α) ν ν → ν (symbolicSupport e μ π)ᶜ = 0 →
        ν = itineraryMeasure e μ π := by
  obtain ⟨hsub, hsupp⟩ := isSubshift_symbolicSupport e μ hmp π hπ
  have hunifK := hasUniformWordFreq_symbolicSupport_of_ae e μ π hπ hX₀ hunif
  have hpos : ∀ (L : ℕ) (w : Fin L → α),
      (∃ ω ∈ symbolicSupport e μ π, shiftWord ω L = w) →
      0 < μ.real (wordCylinder e π L w) := by
    rintro L w ⟨ω, hω, rfl⟩
    have hω0 := hω 0 L
    have hfun : (fun i : Fin L => ω (0 + (i.1 : ℤ))) = shiftWord ω L := by
      ext i; simp [shiftWord]
    rw [hfun] at hω0
    have hmeas : μ (itinerary e π ⁻¹' shiftCylinder 0 (shiftWord ω L)) =
        μ (wordCylinder e π L (shiftWord ω L)) := by
      rw [← Measure.map_apply (measurable_itinerary e hπ) (measurableSet_shiftCylinder 0 _)]
      exact itineraryMeasure_shiftCylinder_zero e μ π hπ L (shiftWord ω L)
    rw [hmeas] at hω0
    exact ENNReal.toReal_pos (ne_of_gt hω0) (measure_ne_top μ _)
  refine ⟨isMinimalSubshift_of_hasUniformWordFreq _ hsub hunifK hpos, hunifK, ?_⟩
  intro ν hν hmpν hsuppν
  have : IsProbabilityMeasure (itineraryMeasure e μ π) :=
    ⟨by rw [itineraryMeasure,
        Measure.map_apply (measurable_itinerary e hπ) MeasurableSet.univ]; simp⟩
  exact unique_measure_of_hasUniformWordFreq hunifK ν (itineraryMeasure e μ π)
    hmpν (measurePreserving_shiftMap_itineraryMeasure e μ hmp π hπ) hsuppν hsupp

end ItineraryCoding

/-! ### Section 3: Combinatorial Block-Averaging and Spacer-Tiling Uniform Block Coding -/

section SpacerTiling

variable {α : Type*}

private lemma shiftWordFreq_eq_ico_card_div [DecidableEq α]
    (f : ℤ → α) (L W : ℕ) (w : Fin L → α) :
    shiftWordFreq f L w W =
      (((Finset.Ico (0 : ℤ) (W : ℤ)).filter
        (fun m => ∀ i : Fin L, f (m + (i.1 : ℤ)) = w i)).card : ℝ) / (W : ℝ) := by
  unfold shiftWordFreq
  congr 2
  refine Finset.card_bij (fun (k : Fin W) _ => (k.1 : ℤ)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hk ⊢
    refine ⟨⟨Nat.cast_nonneg k.1, Int.ofNat_lt.mpr k.2⟩, ?_⟩
    intro i
    have h := congr_fun hk i
    simpa [shiftWord, shiftMap_iterate, add_comm] using h
  · intro k₁ _ k₂ _ h
    exact Fin.ext (Int.ofNat.inj h)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    refine ⟨⟨m.toNat, by omega⟩, ?_, by dsimp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext i
    simp only [shiftWord, shiftMap_iterate]
    have hm' : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm.1.1
    rw [add_comm, hm']
    exact hm.2 i

private lemma abs_ico_filter_sub_le_of_subwordFreq [DecidableEq α]
    (f : ℤ → α) (L N M : ℕ) (w : Fin L → α) (c η : ℝ) (a : ℤ)
    (hN : 0 < N) (hNM : N ≤ M)
    (hgood : |subwordFreq (fun i : Fin M => f (a + (i.1 : ℤ))) w - c| ≤ η) :
    |(((Finset.Ico a (a + (M : ℤ))).filter
        (fun m => ∀ i : Fin L, f (m + (i.1 : ℤ)) = w i)).card : ℝ) - c * (M : ℝ)| ≤
      (η + (L : ℝ) / (N : ℝ)) * (M : ℝ) := by
  have hM : 0 < M := lt_of_lt_of_le hN hNM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set S_full := (Finset.Ico a (a + (M : ℤ))).filter
    (fun m => ∀ i : Fin L, f (m + (i.1 : ℤ)) = w i)
  set S_in := (Finset.univ : Finset (Fin M)).filter
    (fun x => ∃ _ : x.1 + L ≤ M, ∀ i : Fin L, f (a + ((x.1 + i.1 : ℕ) : ℤ)) = w i)
  have hsub : subwordFreq (fun i : Fin M => f (a + (i.1 : ℤ))) w = (S_in.card : ℝ) / (M : ℝ) := rfl
  rw [hsub] at hgood
  have h1 : S_in.card ≤ S_full.card := by
    refine Finset.card_le_card_of_injOn (fun x => a + (x.1 : ℤ)) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, S_in, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_coe, S_full, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro i
      have h := hx.2 i
      simpa [add_assoc, Nat.cast_add] using h
    · intro x₁ _ x₂ _ h
      exact Fin.ext (Int.ofNat.inj (add_left_cancel h))
  have h2 : S_full.card ≤ S_in.card + L := by
    set S_bdry := Finset.Ico (a + (M : ℤ) - (L : ℤ)) (a + (M : ℤ))
    have hbdry_card : S_bdry.card = L := by
      simp [S_bdry, Int.card_Ico]
    rw [← hbdry_card]
    have hsub_union : S_full ⊆ S_in.image (fun x : Fin M => a + (x.1 : ℤ)) ∪ S_bdry := by
      intro m hm
      simp only [S_full, Finset.mem_filter, Finset.mem_Ico] at hm
      simp only [Finset.mem_union, Finset.mem_image, S_in, Finset.mem_filter, Finset.mem_univ,
        true_and, S_bdry, Finset.mem_Ico]
      by_cases hle : (m - a).toNat + L ≤ M
      · left
        refine ⟨⟨(m - a).toNat, by omega⟩, ⟨hle, ?_⟩, by dsimp; omega⟩
        intro i
        have h := hm.2 i
        have hma : a + ((m - a).toNat : ℤ) = m := by omega
        dsimp
        rw [← add_assoc, hma]
        exact h
      · right
        omega
    calc S_full.card
        ≤ (S_in.image (fun x : Fin M => a + (x.1 : ℤ)) ∪ S_bdry).card :=
          Finset.card_le_card hsub_union
      _ ≤ (S_in.image (fun x : Fin M => a + (x.1 : ℤ))).card + S_bdry.card :=
          Finset.card_union_le _ _
      _ ≤ S_in.card + S_bdry.card := by gcongr; exact Finset.card_image_le
  have hgoodM : |(S_in.card : ℝ) - c * (M : ℝ)| ≤ η * (M : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hgood hMpos.le
    calc |(S_in.card : ℝ) - c * (M : ℝ)|
        = |((S_in.card : ℝ) / (M : ℝ) - c) * (M : ℝ)| := by
          rw [sub_mul, div_mul_cancel₀ _ hMpos.ne']
      _ = |(S_in.card : ℝ) / (M : ℝ) - c| * (M : ℝ) := by
          rw [abs_mul, abs_of_pos hMpos]
      _ ≤ η * (M : ℝ) := h
  have h1' : (S_in.card : ℝ) ≤ (S_full.card : ℝ) := Nat.cast_le.mpr h1
  have h2' : (S_full.card : ℝ) ≤ (S_in.card : ℝ) + (L : ℝ) := by exact_mod_cast h2
  have hL_le : (L : ℝ) ≤ (L : ℝ) / (N : ℝ) * (M : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNM) (Nat.cast_nonneg L)
  rw [abs_le] at hgoodM ⊢
  constructor
  · have hLN : 0 ≤ (L : ℝ) / (N : ℝ) * (M : ℝ) := by positivity
    linarith
  · linarith

private lemma abs_ico_div_sub_le_of_block_cover
    (P : ℤ → Prop) [DecidablePred P] (W : ℕ) (c δ : ℝ)
    (hW : 0 < W) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hδ : 0 ≤ δ)
    (ℬ : Finset (Finset ℤ))
    (hdisj : (ℬ : Set (Finset ℤ)).PairwiseDisjoint id)
    (hsub : ∀ I ∈ ℬ, I ⊆ Finset.Ico (0 : ℤ) (W : ℤ))
    (hgood : ∀ I ∈ ℬ, |((I.filter P).card : ℝ) - c * (I.card : ℝ)| ≤ δ * (I.card : ℝ)) :
    |(((Finset.Ico (0 : ℤ) (W : ℤ)).filter P).card : ℝ) / (W : ℝ) - c| ≤
      δ + (((Finset.Ico (0 : ℤ) (W : ℤ)) \ ℬ.biUnion id).card : ℝ) / (W : ℝ) := by
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  set J := Finset.Ico (0 : ℤ) (W : ℤ)
  set G := ℬ.biUnion id
  set R := J \ G
  have hGJ : G ⊆ J := Finset.biUnion_subset.mpr hsub
  have hJ_eq : J = G ∪ R := (Finset.union_sdiff_of_subset hGJ).symm
  have hdisjGR : Disjoint G R := disjoint_sdiff_self_right
  have hJ_card : J.card = W := by simp [J]
  have hcard_eq : W = ∑ I ∈ ℬ, I.card + R.card := by
    rw [← hJ_card, hJ_eq, Finset.card_union_of_disjoint hdisjGR, Finset.card_biUnion hdisj]
    rfl
  have hfilter_eq : (J.filter P).card = ∑ I ∈ ℬ, (I.filter P).card + (R.filter P).card := by
    rw [hJ_eq, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisjGR.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · rfl
    · intro I₁ hI₁ I₂ hI₂ hne
      exact (hdisj hI₁ hI₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdiff : ((J.filter P).card : ℝ) - c * (W : ℝ) =
      ∑ I ∈ ℬ, (((I.filter P).card : ℝ) - c * (I.card : ℝ)) +
        (((R.filter P).card : ℝ) - c * (R.card : ℝ)) := by
    rw [hfilter_eq, hcard_eq]
    push_cast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hR_bound : |((R.filter P).card : ℝ) - c * (R.card : ℝ)| ≤ (R.card : ℝ) := by
    have h1 : (0 : ℝ) ≤ ((R.filter P).card : ℝ) := Nat.cast_nonneg _
    have h2 : ((R.filter P).card : ℝ) ≤ (R.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    rw [abs_le]
    constructor <;> nlinarith
  have hsum_le : (∑ I ∈ ℬ, (I.card : ℝ)) ≤ (W : ℝ) := by
    have : ∑ I ∈ ℬ, I.card ≤ W := by omega
    exact_mod_cast this
  have htotal : |((J.filter P).card : ℝ) - c * (W : ℝ)| ≤ δ * (W : ℝ) + (R.card : ℝ) := by
    rw [hdiff]
    calc |∑ I ∈ ℬ, (((I.filter P).card : ℝ) - c * (I.card : ℝ)) +
            (((R.filter P).card : ℝ) - c * (R.card : ℝ))|
        ≤ |∑ I ∈ ℬ, (((I.filter P).card : ℝ) - c * (I.card : ℝ))| +
            |((R.filter P).card : ℝ) - c * (R.card : ℝ)| := abs_add_le _ _
      _ ≤ ∑ I ∈ ℬ, |((I.filter P).card : ℝ) - c * (I.card : ℝ)| + (R.card : ℝ) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ I ∈ ℬ, δ * (I.card : ℝ) + (R.card : ℝ) := by
          gcongr with I hI
          exact hgood I hI
      _ = δ * (∑ I ∈ ℬ, (I.card : ℝ)) + (R.card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ δ * (W : ℝ) + (R.card : ℝ) := by gcongr
  calc |((J.filter P).card : ℝ) / (W : ℝ) - c|
      = |(((J.filter P).card : ℝ) - c * (W : ℝ)) / (W : ℝ)| := by
        rw [sub_div, mul_div_cancel_right₀ _ hWpos.ne']
    _ = |((J.filter P).card : ℝ) - c * (W : ℝ)| / (W : ℝ) := by
        rw [abs_div, abs_of_pos hWpos]
    _ ≤ (δ * (W : ℝ) + (R.card : ℝ)) / (W : ℝ) := div_le_div_of_nonneg_right htotal hWpos.le
    _ = δ + (R.card : ℝ) / (W : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hWpos.ne']

/-- Purely combinatorial block-averaging bound: if a two-sided sequence `f : ℤ → α` is
partitioned by an `H`-separated doubly-unbounded set `B ⊆ ℤ` into tower `H`-blocks,
spacer `N`-blocks, and short remainder tails of length `< N`, and every tower `H`-block
and spacer `N`-block has `subwordFreq` within `η` of `c ∈ [0, 1]`, then every window of
length `W > 0` has `shiftWordFreq` within `η + L/N + N/H + 2H/W + 2N/W` of `c`. -/
theorem abs_shiftWordFreq_sub_le_of_block_decomp [DecidableEq α]
    (f : ℤ → α) (B : Set ℤ) (L N H W : ℕ) (w : Fin L → α) (c η : ℝ)
    (hN : 0 < N) (hNH : N ≤ H) (hW : 0 < W) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hη : 0 ≤ η)
    (hsep : ∀ s ∈ B, ∀ t ∈ B, s < t → s + (H : ℤ) ≤ t)
    (hbelow : ∀ z : ℤ, ∃ s ∈ B, s ≤ z)
    (habove : ∀ z : ℤ, ∃ t ∈ B, z ≤ t)
    (hHgood : ∀ s ∈ B,
      |subwordFreq (fun i : Fin H => f (s + (i.1 : ℤ))) w - c| ≤ η)
    (hNgood : ∀ s ∈ B, ∀ t ∈ B, s < t → (∀ r ∈ B, s < r → t ≤ r) →
      ∀ j : ℕ, s + (H : ℤ) + ((j + 1) * N : ℕ) ≤ t →
      |subwordFreq (fun i : Fin N => f (s + (H : ℤ) + (j * N : ℕ) + (i.1 : ℤ))) w - c| ≤ η) :
    |shiftWordFreq f L w W - c| ≤
      η + (L : ℝ) / (N : ℝ) + (N : ℝ) / (H : ℝ) +
        2 * (H : ℝ) / (W : ℝ) + 2 * (N : ℝ) / (W : ℝ) := by
  classical
  have hH : 0 < H := lt_of_lt_of_le hN hNH
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  rw [shiftWordFreq_eq_ico_card_div]
  let P : ℤ → Prop := fun m => ∀ i : Fin L, f (m + (i.1 : ℤ)) = w i
  -- Step 1: Construct the maximal element `s₀ ∈ B` with `s₀ ≤ 0` and successor `nextB`.
  have hs0_ex : ∃ n : ℕ, -(n : ℤ) ∈ B := by
    obtain ⟨s, hsB, hs0⟩ := hbelow 0
    refine ⟨(-s).toNat, ?_⟩
    convert hsB using 1
    omega
  let n₀ : ℕ := Nat.find hs0_ex
  let s₀ : ℤ := -(n₀ : ℤ)
  have hs₀B : s₀ ∈ B := Nat.find_spec hs0_ex
  have hs₀le : s₀ ≤ 0 := by dsimp [s₀]; omega
  have hs₀max : ∀ r ∈ B, s₀ < r → 0 < r := by
    intro r hrB hsr
    by_contra hle
    push Not at hle
    have hlt : (-r).toNat < n₀ := by dsimp [s₀] at hsr; omega
    have hmem : -((-r).toNat : ℤ) ∈ B := by convert hrB using 1; omega
    exact Nat.find_min hs0_ex hlt hmem
  have hnext_ex : ∀ z : ℤ, ∃ n : ℕ, z + 1 + (n : ℤ) ∈ B := fun z => by
    obtain ⟨t, htB, hzt⟩ := habove (z + 1)
    refine ⟨(t - (z + 1)).toNat, ?_⟩
    convert htB using 1
    omega
  let nextB : ℤ → ℤ := fun z => z + 1 + (Nat.find (hnext_ex z) : ℤ)
  have hnextB_mem : ∀ z, nextB z ∈ B := fun z => Nat.find_spec (hnext_ex z)
  have hnextB_gt : ∀ z, z < nextB z := fun z => by dsimp [nextB]; omega
  have hnextB_min : ∀ z r, r ∈ B → z < r → nextB z ≤ r := by
    intro z r hrB hzr
    by_contra hlt
    push Not at hlt
    have h1 : (r - (z + 1)).toNat < Nat.find (hnext_ex z) := by dsimp [nextB] at hlt; omega
    have h2 : z + 1 + ((r - (z + 1)).toNat : ℤ) ∈ B := by convert hrB using 1; omega
    exact Nat.find_min (hnext_ex z) h1 h2
  -- Step 2: Sequence of consecutive elements of `B` covering `[0, W)`.
  let seq : ℕ → ℤ := fun i => nextB^[i] s₀
  have hseq_zero : seq 0 = s₀ := rfl
  have hseq_succ : ∀ i, seq (i + 1) = nextB (seq i) := fun i =>
    Function.iterate_succ_apply' nextB i s₀
  have hseq_mem : ∀ i, seq i ∈ B := by
    intro i
    cases i with
    | zero => exact hs₀B
    | succ i => rw [hseq_succ]; exact hnextB_mem (seq i)
  have hseq_lt : ∀ i, seq i < seq (i + 1) := fun i => by rw [hseq_succ]; exact hnextB_gt (seq i)
  have hseq_consec : ∀ i r, r ∈ B → seq i < r → seq (i + 1) ≤ r := fun i r hr h => by
    rw [hseq_succ]; exact hnextB_min (seq i) r hr h
  have hseq_step : ∀ i, seq i + (H : ℤ) ≤ seq (i + 1) := fun i =>
    hsep (seq i) (hseq_mem i) (seq (i + 1)) (hseq_mem (i + 1)) (hseq_lt i)
  have hseq_add : ∀ (i d : ℕ), seq i + (d : ℤ) * (H : ℤ) ≤ seq (i + d) := by
    intro i d
    induction d with
    | zero => simp
    | succ d ih =>
      have hst := hseq_step (i + d)
      rw [← add_assoc]
      push_cast
      linarith
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ hseq_lt
  have hk_ex : ∃ m : ℕ, (W : ℤ) ≤ seq m := by
    refine ⟨((W : ℤ) - s₀).toNat, ?_⟩
    have h1 := hseq_add 0 ((W : ℤ) - s₀).toNat
    rw [zero_add, hseq_zero] at h1
    have h2 : (W : ℤ) - s₀ ≤ (((W : ℤ) - s₀).toNat : ℤ) * (H : ℤ) := by
      have hH1 : (1 : ℤ) ≤ (H : ℤ) := by omega
      have hnonneg : (0 : ℤ) ≤ (W : ℤ) - s₀ := by omega
      nlinarith [Int.toNat_of_nonneg hnonneg]
    linarith
  let k : ℕ := Nat.find hk_ex
  have hk_ge : (W : ℤ) ≤ seq k := Nat.find_spec hk_ex
  have hk_lt : ∀ i < k, seq i < (W : ℤ) := fun i hi => not_le.mp (Nat.find_min hk_ex hi)
  have hk_bound : k * H ≤ W + 2 * H := by
    by_cases hk2 : k ≤ 2
    · calc k * H ≤ 2 * H := Nat.mul_le_mul_right H hk2
        _ ≤ W + 2 * H := Nat.le_add_left _ _
    · have h1 : 0 < seq 1 := hs₀max (seq 1) (hseq_mem 1) (by rw [← hseq_zero]; exact hseq_lt 0)
      have h2 : seq (k - 1) < (W : ℤ) := hk_lt (k - 1) (by omega)
      have h3 := hseq_add 1 (k - 2)
      have hidx : 1 + (k - 2) = k - 1 := by omega
      rw [hidx] at h3
      have h4 : ((k - 2 : ℕ) : ℤ) * (H : ℤ) < (W : ℤ) := by linarith
      have h5 : (k - 2) * H ≤ W := by exact_mod_cast h4.le
      have h6 : k * H = (k - 2) * H + 2 * H := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega
  -- Step 3: Build the family of all good blocks and filter to those inside `[0, W)`.
  let q : ℕ → ℕ := fun i => (seq (i + 1) - (seq i + (H : ℤ))).toNat / N
  let hBlock : ℕ → Finset ℤ := fun i => Finset.Ico (seq i) (seq i + (H : ℤ))
  let nBlock : ℕ → ℕ → Finset ℤ := fun i j =>
    Finset.Ico (seq i + (H : ℤ) + ((j * N : ℕ) : ℤ)) (seq i + (H : ℤ) + (((j + 1) * N : ℕ) : ℤ))
  let blocksOf : ℕ → Finset (Finset ℤ) := fun i =>
    insert (hBlock i) ((Finset.range (q i)).image (nBlock i))
  let ℬ_all : Finset (Finset ℤ) := (Finset.range k).biUnion blocksOf
  let ℬ : Finset (Finset ℤ) := ℬ_all.filter (fun I => I ⊆ Finset.Ico (0 : ℤ) (W : ℤ))
  have hblocksOf_sub : ∀ i, ∀ I ∈ blocksOf i, I ⊆ Finset.Ico (seq i) (seq (i + 1)) := by
    intro i I hI
    have hstep := hseq_step i
    simp only [blocksOf, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hI
    rcases hI with rfl | ⟨j, hj, rfl⟩
    · intro m hm
      simp only [hBlock, Finset.mem_Ico] at hm ⊢
      omega
    · intro m hm
      simp only [nBlock, Finset.mem_Ico] at hm ⊢
      have hq : (j + 1) * N ≤ (seq (i + 1) - (seq i + (H : ℤ))).toNat := by
        calc (j + 1) * N ≤ q i * N := Nat.mul_le_mul_right N hj
          _ ≤ (seq (i + 1) - (seq i + (H : ℤ))).toNat := Nat.div_mul_le_self _ N
      omega
  have hdisj_all : (ℬ_all : Set (Finset ℤ)).PairwiseDisjoint id := by
    intro I₁ hI₁ I₂ hI₂ hne
    dsimp only [Function.onFun, id_eq]
    simp only [Finset.mem_coe, ℬ_all, Finset.mem_biUnion, Finset.mem_range] at hI₁ hI₂
    obtain ⟨i₁, _, hI₁⟩ := hI₁
    obtain ⟨i₂, _, hI₂⟩ := hI₂
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [blocksOf, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hI₁ hI₂
      rcases hI₁ with rfl | ⟨j₁, _, rfl⟩ <;> rcases hI₂ with rfl | ⟨j₂, _, rfl⟩
      · exact absurd rfl hne
      · refine Finset.disjoint_left.mpr fun m hm₁ hm₂ => ?_
        simp only [hBlock, nBlock, Finset.mem_Ico] at hm₁ hm₂
        omega
      · refine Finset.disjoint_left.mpr fun m hm₁ hm₂ => ?_
        simp only [hBlock, nBlock, Finset.mem_Ico] at hm₁ hm₂
        omega
      · have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
        refine Finset.disjoint_left.mpr fun m hm₁ hm₂ => ?_
        simp only [nBlock, Finset.mem_Ico] at hm₁ hm₂
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have : (j₁ + 1) * N ≤ j₂ * N := Nat.mul_le_mul_right N hlt
          omega
        · have : (j₂ + 1) * N ≤ j₁ * N := Nat.mul_le_mul_right N hgt
          omega
    · refine Disjoint.mono (hblocksOf_sub i₁ I₁ hI₁) (hblocksOf_sub i₂ I₂ hI₂) ?_
      refine Finset.disjoint_left.mpr fun m hm₁ hm₂ => ?_
      simp only [Finset.mem_Ico] at hm₁ hm₂
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have : seq (i₁ + 1) ≤ seq i₂ := hseq_mono.monotone hlt
        omega
      · have : seq (i₂ + 1) ≤ seq i₁ := hseq_mono.monotone hgt
        omega
  have hdisj : (ℬ : Set (Finset ℤ)).PairwiseDisjoint id :=
    hdisj_all.subset (by intro I hI; exact (Finset.mem_filter.mp hI).1)
  have hgood_ℬ : ∀ I ∈ ℬ,
      |((I.filter P).card : ℝ) - c * (I.card : ℝ)| ≤ (η + (L : ℝ) / (N : ℝ)) * (I.card : ℝ) := by
    intro I hI
    have hI' := (Finset.mem_filter.mp hI).1
    simp only [ℬ_all, Finset.mem_biUnion, Finset.mem_range] at hI'
    obtain ⟨i, _, hI''⟩ := hI'
    simp only [blocksOf, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hI''
    rcases hI'' with rfl | ⟨j, hj, rfl⟩
    · have hcard : (hBlock i).card = H := by simp [hBlock]
      rw [hcard]
      exact abs_ico_filter_sub_le_of_subwordFreq f L N H w c η (seq i) hN hNH
        (hHgood (seq i) (hseq_mem i))
    · have hstep := hseq_step i
      have hq : (j + 1) * N ≤ (seq (i + 1) - (seq i + (H : ℤ))).toNat := by
        calc (j + 1) * N ≤ q i * N := Nat.mul_le_mul_right N hj
          _ ≤ (seq (i + 1) - (seq i + (H : ℤ))).toNat := Nat.div_mul_le_self _ N
      have hle : seq i + (H : ℤ) + (((j + 1) * N : ℕ) : ℤ) ≤ seq (i + 1) := by omega
      have hcard : (nBlock i j).card = N := by
        simp only [nBlock, Int.card_Ico]
        have : seq i + (H : ℤ) + (((j + 1) * N : ℕ) : ℤ) -
            (seq i + (H : ℤ) + ((j * N : ℕ) : ℤ)) = (N : ℤ) := by
          push_cast; ring
        rw [this]; simp
      have hnBlock_eq : nBlock i j =
          Finset.Ico (seq i + (H : ℤ) + ((j * N : ℕ) : ℤ))
            ((seq i + (H : ℤ) + ((j * N : ℕ) : ℤ)) + (N : ℤ)) := by
        dsimp only [nBlock]
        congr 1; push_cast; ring
      rw [hcard, hnBlock_eq]
      exact abs_ico_filter_sub_le_of_subwordFreq f L N N w c η
        (seq i + (H : ℤ) + ((j * N : ℕ) : ℤ)) hN le_rfl
        (hNgood (seq i) (hseq_mem i) (seq (i + 1)) (hseq_mem (i + 1))
          (hseq_lt i) (hseq_consec i) j hle)
  -- Step 4: Apply general block-averaging bound.
  have hδ : 0 ≤ η + (L : ℝ) / (N : ℝ) := by positivity
  have hmain := abs_ico_div_sub_le_of_block_cover P W c (η + (L : ℝ) / (N : ℝ))
    hW hc0 hc1 hδ ℬ hdisj (fun I hI => (Finset.mem_filter.mp hI).2) hgood_ℬ
  -- Step 5: Bound the uncovered remainder `R = Ico 0 W \ ℬ.biUnion id`.
  let tail : ℕ → Finset ℤ := fun i =>
    Finset.Ico (seq i + (H : ℤ) + ((q i * N : ℕ) : ℤ)) (seq (i + 1))
  have hR_sub : Finset.Ico (0 : ℤ) (W : ℤ) \ ℬ.biUnion id ⊆
      Finset.Ico (0 : ℤ) (H : ℤ) ∪ Finset.Ico ((W : ℤ) - (H : ℤ)) (W : ℤ) ∪
        (Finset.range k).biUnion tail := by
    intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_biUnion, id_eq, not_exists,
      not_and] at hm
    obtain ⟨⟨hm0, hmW⟩, hmnot⟩ := hm
    -- Find `i < k` such that `seq i ≤ m < seq (i + 1)`.
    have hex_i : ∃ i < k, seq i ≤ m ∧ m < seq (i + 1) := by
      have hex_gt : ∃ r, m < seq r := ⟨k, lt_of_lt_of_le hmW hk_ge⟩
      let r := Nat.find hex_gt
      have hr_gt : m < seq r := Nat.find_spec hex_gt
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, hseq_zero] at hr_gt
        omega
      refine ⟨r - 1, ?_, ?_, ?_⟩
      · by_contra hge
        have : k ≤ r - 1 := by omega
        have : (W : ℤ) ≤ seq (r - 1) := le_trans hk_ge (hseq_mono.monotone this)
        have hmin : ¬ (m < seq (r - 1)) := Nat.find_min hex_gt (by omega)
        omega
      · exact not_lt.mp (Nat.find_min hex_gt (by omega))
      · rwa [Nat.sub_add_cancel hr_pos]
    obtain ⟨i, hik, hsi, hsi1⟩ := hex_i
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
    by_cases hH_case : m < seq i + (H : ℤ)
    · -- `m ∈ hBlock i`, so `¬ (hBlock i ⊆ Ico 0 W)`
      have hnotSub : ¬ (hBlock i ⊆ Finset.Ico (0 : ℤ) (W : ℤ)) := by
        intro hsub
        have hmem_ℬ : hBlock i ∈ ℬ := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hik,
            Finset.mem_insert_self _ _⟩, hsub⟩
        exact hmnot (hBlock i) hmem_ℬ (Finset.mem_Ico.mpr ⟨hsi, hH_case⟩)
      have hbad : seq i < 0 ∨ (W : ℤ) < seq i + (H : ℤ) := by
        by_contra hgood'
        push Not at hgood'
        apply hnotSub
        intro z hz
        simp only [hBlock, Finset.mem_Ico] at hz ⊢
        omega
      rcases hbad with hlt0 | hgtW
      · left; left; omega
      · left; right; omega
    · by_cases htail : seq i + (H : ℤ) + ((q i * N : ℕ) : ℤ) ≤ m
      · right
        exact ⟨i, hik, Finset.mem_Ico.mpr ⟨htail, hsi1⟩⟩
      · -- `m` is in `nBlock i j` for `j = (m - (seq i + H)).toNat / N < q i`
        push Not at hH_case htail
        set d : ℕ := (m - (seq i + (H : ℤ))).toNat
        let j : ℕ := d / N
        have hj_lt : j < q i := by
          have h1 : d < q i * N := by omega
          exact (Nat.div_lt_iff_lt_mul hN).mpr h1
        have hm_nBlock : m ∈ nBlock i j := by
          simp only [nBlock, Finset.mem_Ico]
          have hdiv : j * N ≤ d := Nat.div_mul_le_self d N
          have hmod : d < j * N + N := Nat.lt_div_mul_add hN
          have hmul : (j + 1) * N = j * N + N := by ring
          have hd : (d : ℤ) = m - (seq i + (H : ℤ)) := Int.toNat_of_nonneg (by omega)
          omega
        have hnotSub : ¬ (nBlock i j ⊆ Finset.Ico (0 : ℤ) (W : ℤ)) := by
          intro hsub
          have hmem_ℬ : nBlock i j ∈ ℬ := Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hik,
              Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩)⟩, hsub⟩
          exact hmnot (nBlock i j) hmem_ℬ hm_nBlock
        have hbad : seq i + (H : ℤ) + ((j * N : ℕ) : ℤ) < 0 ∨
            (W : ℤ) < seq i + (H : ℤ) + (((j + 1) * N : ℕ) : ℤ) := by
          by_contra hgood'
          push Not at hgood'
          apply hnotSub
          intro z hz
          simp only [nBlock, Finset.mem_Ico] at hz ⊢
          omega
        simp only [nBlock, Finset.mem_Ico] at hm_nBlock
        have hlen : (((j + 1) * N : ℕ) : ℤ) - ((j * N : ℕ) : ℤ) = (N : ℤ) := by
          push_cast; ring
        rcases hbad with hlt0 | hgtW
        · left; left; omega
        · left; right; omega
  have htail_card : ∀ i, (tail i).card ≤ N := by
    intro i
    simp only [tail, Int.card_Ico]
    have hstep := hseq_step i
    set d : ℕ := (seq (i + 1) - (seq i + (H : ℤ))).toNat
    have hlt : d < q i * N + N := Nat.lt_div_mul_add hN
    have hd : (d : ℤ) = seq (i + 1) - (seq i + (H : ℤ)) := Int.toNat_of_nonneg (by omega)
    omega
  have hR_card : (Finset.Ico (0 : ℤ) (W : ℤ) \ ℬ.biUnion id).card ≤ 2 * H + k * N := by
    calc (Finset.Ico (0 : ℤ) (W : ℤ) \ ℬ.biUnion id).card
        ≤ (Finset.Ico (0 : ℤ) (H : ℤ) ∪ Finset.Ico ((W : ℤ) - (H : ℤ)) (W : ℤ) ∪
            (Finset.range k).biUnion tail).card := Finset.card_le_card hR_sub
      _ ≤ (Finset.Ico (0 : ℤ) (H : ℤ) ∪ Finset.Ico ((W : ℤ) - (H : ℤ)) (W : ℤ)).card +
            ((Finset.range k).biUnion tail).card := Finset.card_union_le _ _
      _ ≤ (Finset.Ico (0 : ℤ) (H : ℤ)).card + (Finset.Ico ((W : ℤ) - (H : ℤ)) (W : ℤ)).card +
            ∑ i ∈ Finset.range k, (tail i).card := by
          gcongr
          · exact Finset.card_union_le _ _
          · exact Finset.card_biUnion_le
      _ ≤ H + H + ∑ _i ∈ Finset.range k, N := by
          gcongr
          · simp
          · simp [Int.card_Ico]
          · exact htail_card _
      _ = 2 * H + k * N := by simp; ring
  have hk_real : (k : ℝ) ≤ (W : ℝ) / (H : ℝ) + 2 := by
    rw [← mul_le_mul_iff_left₀ hHpos]
    have hk' : (k : ℝ) * (H : ℝ) ≤ (W : ℝ) + 2 * (H : ℝ) := by exact_mod_cast hk_bound
    calc (k : ℝ) * (H : ℝ) ≤ (W : ℝ) + 2 * (H : ℝ) := hk'
      _ = ((W : ℝ) / (H : ℝ) + 2) * (H : ℝ) := by
          rw [add_mul, div_mul_cancel₀ _ hHpos.ne']
  have hR_real : ((Finset.Ico (0 : ℤ) (W : ℤ) \ ℬ.biUnion id).card : ℝ) / (W : ℝ) ≤
      (N : ℝ) / (H : ℝ) + 2 * (H : ℝ) / (W : ℝ) + 2 * (N : ℝ) / (W : ℝ) := by
    have h1 : ((Finset.Ico (0 : ℤ) (W : ℤ) \ ℬ.biUnion id).card : ℝ) ≤
        2 * (H : ℝ) + (k : ℝ) * (N : ℝ) := by exact_mod_cast hR_card
    have h2 : (k : ℝ) * (N : ℝ) ≤ ((W : ℝ) / (H : ℝ) + 2) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hk_real (Nat.cast_nonneg N)
    calc ((Finset.Ico (0 : ℤ) (W : ℤ) \ ℬ.biUnion id).card : ℝ) / (W : ℝ)
        ≤ (2 * (H : ℝ) + ((W : ℝ) / (H : ℝ) + 2) * (N : ℝ)) / (W : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hWpos.le
      _ = (N : ℝ) / (H : ℝ) + 2 * (H : ℝ) / (W : ℝ) + 2 * (N : ℝ) / (W : ℝ) := by
          field_simp [hHpos.ne', hWpos.ne']
          ring
  linarith

end SpacerTiling

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.UniformBlockRefinement
