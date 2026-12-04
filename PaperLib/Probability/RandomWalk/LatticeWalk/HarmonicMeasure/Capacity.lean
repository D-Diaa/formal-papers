module

public import PaperLib.Probability.RandomWalk.KilledGreen.Basic
public import PaperLib.Probability.RandomWalk.KilledGreen.LastExit
public import PaperLib.Probability.RandomWalk.LatticeWalk.PotentialKernel

import PaperLib.Probability.RandomWalk.PolyaDimension

/-!
# Hitting Distributions, Escape Probabilities, and Newtonian Capacity on `ℤᵈ`

We develop the discrete hitting-distribution, escape-probability, and Newtonian capacity theory
for the simple symmetric random walk `PaperLib.ProbabilityTheory.latticeWalk d` on `Fin d → ℤ`:

1. **Hitting distributions, escape probabilities, and Newtonian capacity**:
   - `latticeHitProb`, `latticeHitAtProb`, `latticeEscapeProb`, and `latticeCapacity` on `ℤᵈ`.
   - Fundamental API: nonnegativity, unit bounds, vanishing off `A`, finite-sum normalization,
     translation and reflection invariance, monotonicity / antitonicity, recurrence identity
     `latticeHitProb = 1` for nonempty `A` in `d ≤ 2`, exact Green-flux representation of
     `latticeHitAtProb`, and one-step neighbor expansion of `latticeEscapeProb`.
2. **Transient (`3 ≤ d`) Green ratios, asymptotic hitting limits, and capacity laws**:
   - Asymptotic ratio `latticeGreen d (x - u) / latticeGreen d x → 1` along `Filter.cofinite`
     from Uchiyama's asymptotic expansion.
   - Killed Green ratio limit `G_A(z, x) / G(0, x) → 1 - latticeHitProb d A z`, hitting-at-`y`
     asymptotic `latticeHitAtProb d A x y / G(0, x) → latticeEscapeProb d A y`, and total
     hitting asymptotic `latticeHitProb d A x / G(0, x) → latticeCapacity d A`.
   - Capacity properties for `3 ≤ d`: strict positivity on nonempty sets, strong subadditivity
     `cap(A₁ ∪ A₂) + cap(A₁ ∩ A₂) ≤ cap(A₁) + cap(A₂)`, monotonicity, subadditivity, and
     cardinality bound `cap(A) ≤ |A| * cap({0})`.

## Main declarations

- `ProbabilityTheory.latticeHitProb`, `ProbabilityTheory.latticeHitAtProb`,
  `ProbabilityTheory.latticeEscapeProb`, `ProbabilityTheory.latticeCapacity`.
- `ProbabilityTheory.latticeHitAtProb_eq_inv_mul_sum_killedGreen`,
  `ProbabilityTheory.latticeEscapeProb_eq_inv_mul_sum_one_sub_hitProb`,
  `ProbabilityTheory.latticeHitProb_eq_one_of_le_two`.
- `ProbabilityTheory.tendsto_latticeGreen_sub_div_cofinite`,
  `ProbabilityTheory.tendsto_killedGreen_empty_div_cofinite`,
  `ProbabilityTheory.tendsto_killedGreen_div_cofinite`,
  `ProbabilityTheory.tendsto_latticeHitAtProb_div_green_cofinite`,
  `ProbabilityTheory.tendsto_latticeHitProb_div_green_cofinite`.
- `ProbabilityTheory.latticeCapacity_pos_of_nonempty`,
  `ProbabilityTheory.latticeCapacity_union_add_inter_le`,
  `ProbabilityTheory.latticeCapacity_mono`,
  `ProbabilityTheory.latticeCapacity_le_card_mul_singleton`,
  `ProbabilityTheory.latticeCapacity_union_le_add`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Finset Topology

namespace ProbabilityTheory

/-! ### Section 1: Hitting Probabilities, Escape Probability, and Capacity on `ℤᵈ` -/

section BasicDefsAndAPI

private lemma latticeWalk_markovChainLaw_map_add_right (d : ℕ) [NeZero d] (x v : Fin d → ℤ) :
    (markovChainLaw (Measure.dirac x) (latticeWalk d)).map (fun ω n ↦ ω n + v) =
      markovChainLaw (Measure.dirac (x + v)) (latticeWalk d) := by
  have h := Measure.markovChainLaw_map_comp (Measure.dirac x) (latticeWalk d) (latticeWalk d)
    (f := fun y : Fin d → ℤ ↦ y + v) Measurable.of_discrete fun s ↦ by
      rw [latticeWalk_apply, latticeWalk_apply,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1; ext z; simp [Function.comp_apply, add_right_comm]
  simpa [Measure.map_dirac' (Measurable.of_discrete (f := fun y : Fin d → ℤ ↦ y + v))] using h

private lemma latticeWalk_markovChainLaw_map_neg (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    (markovChainLaw (Measure.dirac x) (latticeWalk d)).map (fun ω n ↦ -ω n) =
      markovChainLaw (Measure.dirac (-x)) (latticeWalk d) := by
  have h := Measure.markovChainLaw_map_comp (Measure.dirac x) (latticeWalk d) (latticeWalk d)
    (f := fun y : Fin d → ℤ ↦ -y) Measurable.of_discrete fun s ↦ by
      rw [latticeWalk_apply, latticeWalk_apply,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      conv_rhs => rw [← latticeStepMeasure_map_neg d,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1; ext z; simp [Function.comp_apply, add_comm]
  simpa [Measure.map_dirac' (Measurable.of_discrete (f := fun y : Fin d → ℤ ↦ -y))] using h

/-- One-step singleton mass of `latticeWalk d` expressed via adjacency in `latticeGraph d`. -/
theorem latticeWalk_apply_singleton_eq_ite (d : ℕ) [NeZero d] (x y : Fin d → ℤ)
    [Decidable ((SimpleGraph.latticeGraph d).Adj x y)] :
    latticeWalk d x {y} =
      if (SimpleGraph.latticeGraph d).Adj x y then (2 * (d : ℝ≥0∞))⁻¹ else 0 := by
  rw [← SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph d,
    ProbabilityTheory.Kernel.transitionKernelOfMatrix_apply_singleton]
  by_cases hadj : (SimpleGraph.latticeGraph d).Adj x y
  · rw [ite_eq_left hadj, (SimpleGraph.latticeGraph d).srwMatrix_of_adj hadj,
      SimpleGraph.degree_latticeGraph]
    have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
      positivity
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.ofReal_inv_of_pos hd_pos,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  · rw [ite_eq_right hadj, (SimpleGraph.latticeGraph d).srwMatrix_of_not_adj hadj,
      ENNReal.ofReal_zero]

/-- One-step shift expansion of `markovChainLaw` for `latticeWalk d` in `ℝ≥0∞`. -/
theorem latticeWalk_markovChainLaw_shift_one (d : ℕ) [NeZero d]
    {E : Set (ℕ → Fin d → ℤ)} (hE : MeasurableSet E) (x : Fin d → ℤ) :
    markovChainLaw (Measure.dirac x) (latticeWalk d) ((shift (Fin d → ℤ))^[1] ⁻¹' E) =
      (2 * (d : ℝ≥0∞))⁻¹ * ∑ z ∈ (SimpleGraph.latticeGraph d).neighborFinset x,
        markovChainLaw (Measure.dirac z) (latticeWalk d) E := by
  classical
  rw [← Measure.map_apply (measurable_shift_iterate 1) hE,
    Measure.markovChainLaw_map_shift_iterate, pow_one,
    Measure.dirac_bind (latticeWalk d).measurable, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE (latticeWalk d).markovChainKernel.measurable.aemeasurable,
    show (∫⁻ z, (latticeWalk d).markovChainKernel z E ∂latticeWalk d x) =
      ∑' z : Fin d → ℤ, (latticeWalk d).markovChainKernel z E * latticeWalk d x {z} from
      lintegral_countable' _]
  rw [tsum_eq_sum (s := (SimpleGraph.latticeGraph d).neighborFinset x)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Kernel.markovChainKernel_apply, latticeWalk_apply_singleton_eq_ite,
      ite_eq_left ((SimpleGraph.mem_neighborFinset _ _ _).mp hz), mul_comm]
  · intro z hz
    have hnot : ¬ (SimpleGraph.latticeGraph d).Adj x z := by
      rwa [← SimpleGraph.mem_neighborFinset]
    rw [latticeWalk_apply_singleton_eq_ite, ite_eq_right hnot, mul_zero]

/-- One-step shift expansion of `markovChainLaw` for `latticeWalk d` in `ℝ`. -/
theorem latticeWalk_markovChainLaw_real_shift_one (d : ℕ) [NeZero d]
    {E : Set (ℕ → Fin d → ℤ)} (hE : MeasurableSet E) (x : Fin d → ℤ) :
    (markovChainLaw (Measure.dirac x) (latticeWalk d)).real ((shift (Fin d → ℤ))^[1] ⁻¹' E) =
      (2 * (d : ℝ))⁻¹ * ∑ z ∈ (SimpleGraph.latticeGraph d).neighborFinset x,
        (markovChainLaw (Measure.dirac z) (latticeWalk d)).real E := by
  rw [measureReal_def, latticeWalk_markovChainLaw_shift_one d hE x, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rfl

private lemma hittingAfter_add_right {d : ℕ} (A : Set (Fin d → ℤ)) (v : Fin d → ℤ) (n : ℕ)
    (ω : ℕ → Fin d → ℤ) :
    hittingAfter (fun k z ↦ z k) ((· + v) '' A) n (fun k ↦ ω k + v) =
      hittingAfter (fun k z ↦ z k) A n ω := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  rw [hittingAfter_le_iff, hittingAfter_le_iff]
  simp only [Set.mem_image, add_left_inj, exists_eq_right]

private lemma hittingAfter_neg {d : ℕ} (A : Set (Fin d → ℤ)) (n : ℕ) (ω : ℕ → Fin d → ℤ) :
    hittingAfter (fun k z ↦ z k) (Neg.neg '' A) n (fun k ↦ -ω k) =
      hittingAfter (fun k z ↦ z k) A n ω := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  rw [hittingAfter_le_iff, hittingAfter_le_iff]
  simp only [Set.mem_image, neg_inj, exists_eq_right]

private lemma hittingAfter_one_eq_top_iff_shift {V : Type*} (A : Set V) (ω : ℕ → V) :
    hittingAfter (fun k z ↦ z k) A 1 ω = ⊤ ↔
      hittingAfter (fun k z ↦ z k) A 0 ((shift V)^[1] ω) = ⊤ := by
  rw [← not_iff_not]
  change hittingAfter (fun k z ↦ z k) A 1 ω ≠ ⊤ ↔
    hittingAfter (fun k z ↦ z k) A 0 ((shift V)^[1] ω) ≠ ⊤
  rw [WithTop.ne_top_iff_exists, WithTop.ne_top_iff_exists]
  constructor
  · rintro ⟨m, hm⟩
    have hm' : hittingAfter (fun k z ↦ z k) A 1 ω ≤ WithTop.some m := hm.symm.le
    rw [hittingAfter_le_iff] at hm'
    obtain ⟨j, ⟨hj1, _⟩, hjA⟩ := hm'
    have hle : hittingAfter (fun k z ↦ z k) A 0 ((shift V)^[1] ω) ≤ WithTop.some (j - 1) :=
      hittingAfter_le_of_mem (Nat.zero_le (j - 1)) (by
        change ω ((j - 1) + 1) ∈ A
        rwa [Nat.sub_add_cancel hj1])
    exact WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  · rintro ⟨m, hm⟩
    have hm' : hittingAfter (fun k z ↦ z k) A 0 ((shift V)^[1] ω) ≤ WithTop.some m := hm.symm.le
    rw [hittingAfter_le_iff] at hm'
    obtain ⟨j, ⟨_, _⟩, hjA⟩ := hm'
    change ω (j + 1) ∈ A at hjA
    have hle : hittingAfter (fun k z ↦ z k) A 1 ω ≤ WithTop.some (j + 1) :=
      hittingAfter_le_of_mem (Nat.le_add_left 1 j) hjA
    exact WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)

/-- Measurability of the event of hitting `A` in finite time at a specific point `y`. -/
theorem measurableSet_hitAt_lattice {d : ℕ} (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) :
    MeasurableSet {ω : ℕ → Fin d → ℤ | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
      stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = y} := by
  have hτ := (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
    A.to_countable.measurableSet).measurable'
  have hst : Measurable (stoppedValue (fun k (z : ℕ → Fin d → ℤ) ↦ z k)
      (hittingAfter (fun k z ↦ z k) A 0)) :=
    measurable_stoppedValue_of_countable (fun k ↦ measurable_pi_apply k) hτ
  exact (measurableSet_hittingAfter_coord_ne_top A.to_countable.measurableSet 0).inter
    ((measurableSet_singleton y).preimage hst)

/-- The probability that `latticeWalk d` started at `x` ever hits `A` (from time `0`). -/
def latticeHitProb (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) : ℝ :=
  (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
    {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤}

/-- Definitional expansion of `ProbabilityTheory.latticeHitProb`. -/
theorem latticeHitProb_def (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) :
    latticeHitProb d A x = (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤} := (rfl)

/-- The probability that `latticeWalk d` started at `x` hits `A` in finite time and first enters
`A` at `y`. -/
def latticeHitAtProb (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) : ℝ :=
  (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
    {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
      stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = y}

/-- Definitional expansion of `ProbabilityTheory.latticeHitAtProb`. -/
theorem latticeHitAtProb_def (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    latticeHitAtProb d A x y = (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
        stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = y} := (rfl)

/-- The escape probability from `y` avoiding `A` at all positive times `k ≥ 1`. -/
def latticeEscapeProb (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) : ℝ :=
  (markovChainLaw (Measure.dirac y) (latticeWalk d)).real
    {ω | hittingAfter (fun k z ↦ z k) A 1 ω = ⊤}

/-- Definitional expansion of `ProbabilityTheory.latticeEscapeProb`. -/
theorem latticeEscapeProb_def (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) :
    latticeEscapeProb d A y = (markovChainLaw (Measure.dirac y) (latticeWalk d)).real
      {ω | hittingAfter (fun k z ↦ z k) A 1 ω = ⊤} := (rfl)

/-- The discrete Newtonian capacity of a finite subset `A ⊆ ℤᵈ`, defined as the sum of escape
probabilities `∑ y ∈ A, latticeEscapeProb d A y`. -/
def latticeCapacity (d : ℕ) [NeZero d] (A : Finset (Fin d → ℤ)) : ℝ :=
  ∑ y ∈ A, latticeEscapeProb d (A : Set (Fin d → ℤ)) y

/-- Definitional expansion of `ProbabilityTheory.latticeCapacity`. -/
theorem latticeCapacity_def (d : ℕ) [NeZero d] (A : Finset (Fin d → ℤ)) :
    latticeCapacity d A = ∑ y ∈ A, latticeEscapeProb d (A : Set (Fin d → ℤ)) y := (rfl)

/-- Nonnegativity of `latticeHitProb`. -/
theorem latticeHitProb_nonneg (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) :
    0 ≤ latticeHitProb d A x := measureReal_nonneg

/-- Upper bound `latticeHitProb d A x ≤ 1`. -/
theorem latticeHitProb_le_one (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) :
    latticeHitProb d A x ≤ 1 := measureReal_le_one

/-- Hitting the empty set has probability `0`. -/
@[simp, grind =]
theorem latticeHitProb_empty (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    latticeHitProb d ∅ x = 0 := by
  simp [latticeHitProb_def]

/-- Starting inside `A` gives hitting probability `1`. -/
@[simp, grind =]
theorem latticeHitProb_of_mem (d : ℕ) [NeZero d] {A : Set (Fin d → ℤ)} {x : Fin d → ℤ}
    (hx : x ∈ A) : latticeHitProb d A x = 1 := by
  rw [latticeHitProb_def, measureReal_def]
  have h1 : markovChainLaw (Measure.dirac x) (latticeWalk d)
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤} = 1 := by
    rw [← prob_compl_eq_zero_iff
      (measurableSet_hittingAfter_coord_ne_top A.to_countable.measurableSet 0)]
    refine ae_iff.mp ?_
    filter_upwards [(latticeWalk d).ae_eval_zero_mem_of_mem A.to_countable.measurableSet hx]
      with ω h0
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hittingAfter_le_of_mem le_rfl h0)
  rw [h1, ENNReal.toReal_one]

/-- Monotonicity of `latticeHitProb` in the target set `A`. -/
theorem latticeHitProb_mono (d : ℕ) [NeZero d] {A₁ A₂ : Set (Fin d → ℤ)} (hsub : A₁ ⊆ A₂)
    (x : Fin d → ℤ) : latticeHitProb d A₁ x ≤ latticeHitProb d A₂ x := by
  rw [latticeHitProb_def, latticeHitProb_def]
  exact measureReal_mono fun ω hne ↦
    ne_top_of_le_ne_top hne (hittingAfter_apply_anti _ 0 ω hsub)

/-- Translation invariance of `latticeHitProb`. -/
theorem latticeHitProb_image_add (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x v : Fin d → ℤ) :
    latticeHitProb d ((· + v) '' A) (x + v) = latticeHitProb d A x := by
  rw [latticeHitProb_def, latticeHitProb_def, measureReal_def, measureReal_def,
    ← latticeWalk_markovChainLaw_map_add_right d x v,
    Measure.map_apply (by fun_prop)
      (measurableSet_hittingAfter_coord_ne_top ((· + v) '' A).to_countable.measurableSet 0)]
  congr 2; ext ω
  simp only [mem_preimage, mem_ofPred_eq, hittingAfter_add_right]

/-- Reflection invariance of `latticeHitProb`. -/
theorem latticeHitProb_image_neg (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) :
    latticeHitProb d (Neg.neg '' A) (-x) = latticeHitProb d A x := by
  rw [latticeHitProb_def, latticeHitProb_def, measureReal_def, measureReal_def,
    ← latticeWalk_markovChainLaw_map_neg d x,
    Measure.map_apply (by fun_prop)
      (measurableSet_hittingAfter_coord_ne_top (Neg.neg '' A).to_countable.measurableSet 0)]
  congr 2; ext ω
  simp only [mem_preimage, mem_ofPred_eq, hittingAfter_neg]

/-- In recurrent dimensions `d ≤ 2`, every nonempty subset `A ⊆ ℤᵈ` is hit almost surely. -/
theorem latticeHitProb_eq_one_of_le_two {d : ℕ} [NeZero d] (hd : d ≤ 2)
    {A : Set (Fin d → ℤ)} (hA : A.Nonempty) (x : Fin d → ℤ) :
    latticeHitProb d A x = 1 := by
  obtain ⟨a, ha⟩ := hA
  rw [latticeHitProb_def, measureReal_def]
  have h1 : markovChainLaw (Measure.dirac x) (latticeWalk d)
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤} = 1 := by
    rw [← prob_compl_eq_zero_iff
      (measurableSet_hittingAfter_coord_ne_top A.to_countable.measurableSet 0)]
    refine ae_iff.mp ((latticeWalk_ae_forall_infinite_visits hd (Measure.dirac x)).mono
      fun ω hinf ↦ ?_)
    obtain ⟨m, hm⟩ := (hinf a).nonempty
    exact ne_top_of_le_ne_top WithTop.coe_ne_top
      (hittingAfter_le_of_mem (Nat.zero_le m) (hm ▸ ha))
  rw [h1, ENNReal.toReal_one]

/-- Nonnegativity of `latticeHitAtProb`. -/
theorem latticeHitAtProb_nonneg (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    0 ≤ latticeHitAtProb d A x y := measureReal_nonneg

/-- Upper bound `latticeHitAtProb d A x y ≤ 1`. -/
theorem latticeHitAtProb_le_one (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    latticeHitAtProb d A x y ≤ 1 := measureReal_le_one

/-- `latticeHitAtProb d A x y` vanishes whenever `y ∉ A`. -/
@[simp, grind =]
theorem latticeHitAtProb_eq_zero_of_notMem (d : ℕ) [NeZero d] {A : Set (Fin d → ℤ)}
    (x : Fin d → ℤ) {y : Fin d → ℤ} (hy : y ∉ A) :
    latticeHitAtProb d A x y = 0 := by
  rw [latticeHitAtProb_def]
  have hempty : {ω : ℕ → Fin d → ℤ | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
      stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = y} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hne hval
    exact hy (hval ▸ hittingAfter_mem_set_of_ne_top hne)
  rw [hempty, measureReal_empty]

/-- Starting at `x ∈ A`, `latticeHitAtProb d A x y` equals `1` if `x = y` and `0` otherwise. -/
theorem latticeHitAtProb_of_mem (d : ℕ) [NeZero d] {A : Set (Fin d → ℤ)} {x : Fin d → ℤ}
    (hx : x ∈ A) (y : Fin d → ℤ) :
    latticeHitAtProb d A x y = if x = y then 1 else 0 := by
  rw [latticeHitAtProb_def]
  have hae : ({ω : ℕ → Fin d → ℤ | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
      stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = y} :
      Set (ℕ → Fin d → ℤ)) =ᵐ[markovChainLaw (Measure.dirac x) (latticeWalk d)]
      if x = y then Set.univ else ∅ := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk d) x] with ω h0
    have hτ0 : hittingAfter (fun k z ↦ z k) A 0 ω = (0 : WithTop ℕ) :=
      le_bot_iff.mp (hittingAfter_le_of_mem le_rfl (h0.symm ▸ hx))
    have hsv : stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = x := by
      simp only [stoppedValue, hτ0]; exact h0
    by_cases hxy : x = y <;> simp [hxy, hτ0, hsv]
  rw [measureReal_congr hae]
  split_ifs <;> simp

/-- `latticeHitAtProb d A x y ≤ latticeHitProb d A x`. -/
theorem latticeHitAtProb_le_latticeHitProb (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ))
    (x y : Fin d → ℤ) : latticeHitAtProb d A x y ≤ latticeHitProb d A x := by
  rw [latticeHitAtProb_def, latticeHitProb_def]
  exact measureReal_mono fun _ h ↦ h.1

/-- Antitonicity of `latticeHitAtProb` in `A` for a fixed target `y ∈ A₁ ⊆ A₂`. -/
theorem latticeHitAtProb_anti (d : ℕ) [NeZero d] {A₁ A₂ : Set (Fin d → ℤ)} (hsub : A₁ ⊆ A₂)
    (x : Fin d → ℤ) {y : Fin d → ℤ} (hy : y ∈ A₁) :
    latticeHitAtProb d A₂ x y ≤ latticeHitAtProb d A₁ x y := by
  rw [latticeHitAtProb_def, latticeHitAtProb_def]
  refine measureReal_mono fun ω ⟨hne₂, hval₂⟩ ↦ ?_
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne₂
  have hnot₂ : ∀ i < m, ω i ∉ A₂ := (Kernel.hittingAfter_zero_eq_coe_iff.mp hm.symm).1
  have hmy : ω m = y := by
    have : stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A₂ 0) ω = ω m := by
      simp only [stoppedValue, ← hm]; rfl
    exact this.symm.trans hval₂
  have hm₁ : hittingAfter (fun k z ↦ z k) A₁ 0 ω = (m : WithTop ℕ) :=
    Kernel.hittingAfter_zero_eq_coe_iff.mpr ⟨fun i hi h1 ↦ hnot₂ i hi (hsub h1), hmy.symm ▸ hy⟩
  refine ⟨by simp [hm₁], ?_⟩
  simp only [stoppedValue, hm₁]; exact hmy

/-- Translation invariance of `latticeHitAtProb`. -/
theorem latticeHitAtProb_image_add (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x y v : Fin d → ℤ) :
    latticeHitAtProb d ((· + v) '' A) (x + v) (y + v) = latticeHitAtProb d A x y := by
  rw [latticeHitAtProb_def, latticeHitAtProb_def, measureReal_def, measureReal_def,
    ← latticeWalk_markovChainLaw_map_add_right d x v,
    Measure.map_apply (by fun_prop) (measurableSet_hitAt_lattice _ _)]
  congr 2; ext ω
  simp only [mem_preimage, mem_ofPred_eq, stoppedValue, hittingAfter_add_right, add_left_inj]

/-- Reflection invariance of `latticeHitAtProb`. -/
theorem latticeHitAtProb_image_neg (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    latticeHitAtProb d (Neg.neg '' A) (-x) (-y) = latticeHitAtProb d A x y := by
  rw [latticeHitAtProb_def, latticeHitAtProb_def, measureReal_def, measureReal_def,
    ← latticeWalk_markovChainLaw_map_neg d x,
    Measure.map_apply (by fun_prop) (measurableSet_hitAt_lattice _ _)]
  congr 2; ext ω
  simp only [mem_preimage, mem_ofPred_eq, stoppedValue, hittingAfter_neg, neg_inj]

/-- Finite-sum decomposition: for any finite `A : Finset (Fin d → ℤ)`,
`∑ y ∈ A, latticeHitAtProb d A x y = latticeHitProb d A x`. -/
theorem sum_latticeHitAtProb_eq_latticeHitProb (d : ℕ) [NeZero d] (A : Finset (Fin d → ℤ))
    (x : Fin d → ℤ) :
    ∑ y ∈ A, latticeHitAtProb d (A : Set (Fin d → ℤ)) x y =
      latticeHitProb d (A : Set (Fin d → ℤ)) x := by
  let E (y : Fin d → ℤ) : Set (ℕ → Fin d → ℤ) :=
    {ω | hittingAfter (fun k z ↦ z k) (A : Set (Fin d → ℤ)) 0 ω ≠ ⊤ ∧
      stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) (A : Set (Fin d → ℤ)) 0) ω = y}
  have hdisj : Set.PairwiseDisjoint (A : Set (Fin d → ℤ)) E := fun y₁ _ y₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hunion : (⋃ y ∈ A, E y) =
      {ω | hittingAfter (fun k z ↦ z k) (A : Set (Fin d → ℤ)) 0 ω ≠ ⊤} := by
    ext ω; simp only [E, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨_, _, hne, _⟩ ↦ hne,
      fun hne ↦ ⟨_, hittingAfter_mem_set_of_ne_top hne, hne, rfl⟩⟩
  rw [latticeHitProb_def, ← hunion,
    measureReal_biUnion_finset hdisj fun y _ ↦ measurableSet_hitAt_lattice _ y]
  rfl

/-- **Exact Green-flux identity for `latticeHitAtProb`**: for `x ∉ A` and `y ∈ A`,
`latticeHitAtProb d A x y = (2d)⁻¹ * ∑ z ∈ neighborFinset y, if z ∈ A then 0 else G_A(z, x)`. -/
theorem latticeHitAtProb_eq_inv_mul_sum_killedGreen (d : ℕ) [NeZero d] {A : Set (Fin d → ℤ)}
    [DecidablePred (· ∈ A)] {x y : Fin d → ℤ} (hx : x ∉ A) (hy : y ∈ A) :
    latticeHitAtProb d A x y =
      (2 * (d : ℝ))⁻¹ * ∑ z ∈ (SimpleGraph.latticeGraph d).neighborFinset y,
        if z ∈ A then 0 else (latticeWalk d).killedGreen A z x := by
  classical
  have hflux := (latticeWalk d).hitting_eq_tsum_killedGreenENNReal_mul_step hx hy
  have hfin_ne (z : Fin d → ℤ) : (latticeWalk d).killedGreenENNReal A z x ≠ ⊤ :=
    latticeWalk_killedGreenENNReal_ne_top_of_nonempty d ⟨y, hy⟩ z x
  have htsum : (∑' z : Fin d → ℤ, (latticeWalk d).killedGreenENNReal A x z *
        latticeWalk d z {y}) =
      ∑ z ∈ (SimpleGraph.latticeGraph d).neighborFinset y,
        (latticeWalk d).killedGreenENNReal A x z * (2 * (d : ℝ≥0∞))⁻¹ := by
    rw [tsum_eq_sum (s := (SimpleGraph.latticeGraph d).neighborFinset y)]
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [latticeWalk_apply_singleton_eq_ite,
        ite_eq_left (((SimpleGraph.mem_neighborFinset _ _ _).mp hz).symm)]
    · intro z hz
      have hnot : ¬ (SimpleGraph.latticeGraph d).Adj z y := fun h ↦
        hz ((SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm)
      rw [latticeWalk_apply_singleton_eq_ite, ite_eq_right hnot, mul_zero]
  rw [latticeHitAtProb_def, measureReal_def, hflux, htsum,
    ENNReal.toReal_sum fun z _ ↦ ENNReal.mul_ne_top (by
      rw [latticeWalk_killedGreenENNReal_symm]; exact hfin_ne z)
      (ENNReal.inv_ne_top.mpr (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d)))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, mul_comm, ← ProbabilityTheory.Kernel.killedGreen_def,
    latticeWalk_killedGreen_symm]
  split_ifs with hzA
  · rw [(latticeWalk d).killedGreen_of_mem_left A.to_countable.measurableSet hzA x, mul_zero]
  · rfl

/-- Nonnegativity of `latticeEscapeProb`. -/
theorem latticeEscapeProb_nonneg (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) :
    0 ≤ latticeEscapeProb d A y := measureReal_nonneg

/-- Upper bound `latticeEscapeProb d A y ≤ 1`. -/
theorem latticeEscapeProb_le_one (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) :
    latticeEscapeProb d A y ≤ 1 := measureReal_le_one

/-- Antitonicity of `latticeEscapeProb` in `A`. -/
theorem latticeEscapeProb_anti (d : ℕ) [NeZero d] {A₁ A₂ : Set (Fin d → ℤ)} (hsub : A₁ ⊆ A₂)
    (y : Fin d → ℤ) : latticeEscapeProb d A₂ y ≤ latticeEscapeProb d A₁ y := by
  rw [latticeEscapeProb_def, latticeEscapeProb_def]
  exact measureReal_mono fun ω htop ↦
    top_unique (htop ▸ hittingAfter_apply_anti _ 1 ω hsub)

/-- Translation invariance of `latticeEscapeProb`. -/
theorem latticeEscapeProb_image_add (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (y v : Fin d → ℤ) :
    latticeEscapeProb d ((· + v) '' A) (y + v) = latticeEscapeProb d A y := by
  have hm : MeasurableSet
      {ω : ℕ → Fin d → ℤ | hittingAfter (fun k z ↦ z k) ((· + v) '' A) 1 ω = ⊤} := by
    rw [show {ω : ℕ → Fin d → ℤ | hittingAfter (fun k z ↦ z k) ((· + v) '' A) 1 ω = ⊤} =
      {ω | hittingAfter (fun k z ↦ z k) ((· + v) '' A) 1 ω ≠ ⊤}ᶜ by ext ω; simp]
    exact (measurableSet_hittingAfter_coord_ne_top
      ((· + v) '' A).to_countable.measurableSet 1).compl
  rw [latticeEscapeProb_def, latticeEscapeProb_def, measureReal_def, measureReal_def,
    ← latticeWalk_markovChainLaw_map_add_right d y v, Measure.map_apply (by fun_prop) hm]
  congr 2; ext ω
  simp only [mem_preimage, mem_ofPred_eq, hittingAfter_add_right]

/-- Reflection invariance of `latticeEscapeProb`. -/
theorem latticeEscapeProb_image_neg (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) :
    latticeEscapeProb d (Neg.neg '' A) (-y) = latticeEscapeProb d A y := by
  have hm : MeasurableSet
      {ω : ℕ → Fin d → ℤ | hittingAfter (fun k z ↦ z k) (Neg.neg '' A) 1 ω = ⊤} := by
    rw [show {ω : ℕ → Fin d → ℤ | hittingAfter (fun k z ↦ z k) (Neg.neg '' A) 1 ω = ⊤} =
      {ω | hittingAfter (fun k z ↦ z k) (Neg.neg '' A) 1 ω ≠ ⊤}ᶜ by ext ω; simp]
    exact (measurableSet_hittingAfter_coord_ne_top
      (Neg.neg '' A).to_countable.measurableSet 1).compl
  rw [latticeEscapeProb_def, latticeEscapeProb_def, measureReal_def, measureReal_def,
    ← latticeWalk_markovChainLaw_map_neg d y, Measure.map_apply (by fun_prop) hm]
  congr 2; ext ω
  simp only [mem_preimage, mem_ofPred_eq, hittingAfter_neg]

/-- **One-step neighbor decomposition of `latticeEscapeProb`**:
`latticeEscapeProb d A y = (2d)⁻¹ * ∑ z ∈ neighborFinset y, (1 - latticeHitProb d A z)`. -/
theorem latticeEscapeProb_eq_inv_mul_sum_one_sub_hitProb (d : ℕ) [NeZero d]
    (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) :
    latticeEscapeProb d A y =
      (2 * (d : ℝ))⁻¹ * ∑ z ∈ (SimpleGraph.latticeGraph d).neighborFinset y,
        (1 - latticeHitProb d A z) := by
  let E : Set (ℕ → Fin d → ℤ) := {ω | hittingAfter (fun k z ↦ z k) A 0 ω = ⊤}
  have hEm : MeasurableSet E := by
    rw [show E = {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤}ᶜ by ext ω; simp [E]]
    exact (measurableSet_hittingAfter_coord_ne_top A.to_countable.measurableSet 0).compl
  have hpre : {ω : ℕ → Fin d → ℤ | hittingAfter (fun k z ↦ z k) A 1 ω = ⊤} =
      (shift (Fin d → ℤ))^[1] ⁻¹' E := by
    ext ω; exact hittingAfter_one_eq_top_iff_shift A ω
  rw [latticeEscapeProb_def, hpre, latticeWalk_markovChainLaw_real_shift_one d hEm y]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hcompl : E = {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤}ᶜ := by ext ω; simp [E]
  rw [hcompl, probReal_compl_eq_one_sub
    (measurableSet_hittingAfter_coord_ne_top A.to_countable.measurableSet 0), ← latticeHitProb_def]

/-- Nonnegativity of `latticeCapacity`. -/
theorem latticeCapacity_nonneg (d : ℕ) [NeZero d] (A : Finset (Fin d → ℤ)) :
    0 ≤ latticeCapacity d A := Finset.sum_nonneg fun _ _ ↦ latticeEscapeProb_nonneg d _ _

/-- Capacity of the empty set is `0`. -/
@[simp, grind =]
theorem latticeCapacity_empty (d : ℕ) [NeZero d] :
    latticeCapacity d ∅ = 0 := by simp [latticeCapacity_def]

/-- Capacity of a singleton `{a}` equals `latticeEscapeProb d {a} a`. -/
@[simp, grind =]
theorem latticeCapacity_singleton (d : ℕ) [NeZero d] (a : Fin d → ℤ) :
    latticeCapacity d {a} = latticeEscapeProb d {a} a := by
  simp [latticeCapacity_def]

/-- Translation invariance of `latticeCapacity`. -/
theorem latticeCapacity_image_add (d : ℕ) [NeZero d] (A : Finset (Fin d → ℤ)) (v : Fin d → ℤ) :
    latticeCapacity d (A.image (· + v)) = latticeCapacity d A := by
  rw [latticeCapacity_def, latticeCapacity_def,
    Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.coe_image, latticeEscapeProb_image_add]

end BasicDefsAndAPI

/-! ### Section 2: Transient (`3 ≤ d`) Green Ratios, Hitting Limits, and Capacity Laws -/

section TransientLimitsAndCapacity

private lemma latticeNorm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    latticeNorm (x + y) ≤ latticeNorm x + latticeNorm y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin d ↦ (x j : ℝ)) (fun j : Fin d ↦ (y j : ℝ))
  have hprod : ∑ j : Fin d, (x j : ℝ) * (y j : ℝ) ≤ latticeNorm x * latticeNorm y := by
    have h1 : (∑ j : Fin d, (x j : ℝ) * (y j : ℝ)) ^ 2 ≤ (latticeNorm x * latticeNorm y) ^ 2 := by
      rw [mul_pow, latticeNorm_sq, latticeNorm_sq, latticeNormSq_def, latticeNormSq_def]
      exact hcs
    exact le_of_abs_le ((sq_le_sq.mp h1).trans_eq
      (abs_of_nonneg (mul_nonneg (latticeNorm_nonneg x) (latticeNorm_nonneg y))))
  have hsq : latticeNorm (x + y) ^ 2 ≤ (latticeNorm x + latticeNorm y) ^ 2 := by
    rw [latticeNorm_sq, latticeNormSq_def]
    calc ∑ j : Fin d, ((x + y) j : ℝ) ^ 2
        = (∑ j : Fin d, (x j : ℝ) ^ 2) + (∑ j : Fin d, (y j : ℝ) ^ 2) +
            2 * ∑ j : Fin d, (x j : ℝ) * (y j : ℝ) := by
          simp_rw [Pi.add_apply, Int.cast_add, add_sq, mul_assoc, Finset.sum_add_distrib,
            ← Finset.mul_sum]; ring
      _ ≤ latticeNorm x ^ 2 + latticeNorm y ^ 2 + 2 * (latticeNorm x * latticeNorm y) := by
          rw [latticeNorm_sq, latticeNorm_sq, latticeNormSq_def, latticeNormSq_def]; linarith
      _ = (latticeNorm x + latticeNorm y) ^ 2 := by ring
  nlinarith [latticeNorm_nonneg (x + y), latticeNorm_nonneg x, latticeNorm_nonneg y]

/-- Identification of `(latticeWalk d).killedGreen ∅ u x` with `latticeGreen d (x - u)` for
`3 ≤ d`. -/
theorem latticeWalk_killedGreen_empty_eq_latticeGreen {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (u x : Fin d → ℤ) :
    (latticeWalk d).killedGreen ∅ u x = latticeGreen d (x - u) := by
  have htr := latticeWalk_killedGreen_image_add d ∅ u x (-u)
  simp only [Set.image_empty, add_neg_cancel] at htr
  rw [← htr, latticeWalk_killedGreen_symm, latticeWalk_killedGreen_empty_eq_greenFun,
    SimpleGraph.greenFun_srwMatrix_latticeGraph_eq_tsum hd, ← latticeGreen_def, sub_eq_add_neg]

/-- Strict positivity of `(latticeWalk d).killedGreen ∅ x y` in transient dimensions `3 ≤ d`. -/
theorem latticeWalk_killedGreen_empty_pos {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (x y : Fin d → ℤ) : 0 < (latticeWalk d).killedGreen ∅ x y := by
  rw [latticeWalk_killedGreen_empty_eq_greenFun]
  exact (SimpleGraph.latticeGraph d).greenFun_srwMatrix_pos (SimpleGraph.connected_latticeGraph d)
    ((SimpleGraph.isTransientChain_srwMatrix_latticeGraph_iff d).mpr hd) x y

private lemma tendsto_latticeGreen_mul_norm_pow_cofinite {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun x : Fin d → ℤ ↦ latticeGreen d x * (latticeNorm x) ^ (d - 2))
      Filter.cofinite (𝓝 (latticeGreenLeadingConst d)) := by
  obtain ⟨C, hC, R, _, hbound⟩ := latticeGreen_asymptotic_uchiyama hd
  have hc2 := latticeGreenSecondConst_pos hd
  set K : ℝ := 2 * latticeGreenSecondConst d + C
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_le_latticeNorm_cofinite d
    (max (max R 1) (Real.sqrt (K / ε) + 1))] with x hx
  have hRx : R ≤ latticeNorm x := (le_trans (le_max_left R 1) (le_max_left _ _)).trans hx
  have h1x : 1 ≤ latticeNorm x := (le_trans (le_max_right R 1) (le_max_left _ _)).trans hx
  have hεx : Real.sqrt (K / ε) + 1 ≤ latticeNorm x := (le_max_right _ _).trans hx
  have hpos : 0 < latticeNorm x := by linarith
  have hpow_d : (latticeNorm x) ^ d = (latticeNorm x) ^ (d - 2) * (latticeNorm x) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hpow_d2 : (latticeNorm x) ^ (d + 2) = (latticeNorm x) ^ (d - 2) * (latticeNorm x) ^ 4 := by
    rw [← pow_add, show d - 2 + 4 = d + 2 by omega]
  have h4le : ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4 ≤ 1 := by
    calc ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4
        ≤ ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hsq : ((x j : ℝ) / latticeNorm x) ^ 2 ≤ 1 := by
            rw [div_pow, latticeNorm_sq, div_le_one (pow_pos hpos 2 |>.trans_eq (latticeNorm_sq x)),
              latticeNormSq_def]
            exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i : ℝ)) (Finset.mem_univ j)
          nlinarith [sq_nonneg ((x j : ℝ) / latticeNorm x)]
      _ = 1 := by
          simp only [div_pow, ← Finset.sum_div, ← latticeNormSq_def, latticeNorm_sq]
          exact div_self (by rw [← latticeNorm_sq]; positivity)
  have haniso : |(∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2)| ≤ 2 := by
    have hnn : 0 ≤ ∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have h3 : 3 / ((d : ℝ) + 2) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 3 ≤ d + 2)) (by positivity)
    have h3nn : 0 ≤ 3 / ((d : ℝ) + 2) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : |latticeGreen d x - latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2)| ≤
      K / ((latticeNorm x) ^ (d - 2) * (latticeNorm x) ^ 2) := by
    set S := latticeGreenSecondConst d *
      ((∑ j : Fin d, ((x j : ℝ) / latticeNorm x) ^ 4) - 3 / ((d : ℝ) + 2)) / (latticeNorm x) ^ d
    have hS : |S| ≤
        2 * latticeGreenSecondConst d / ((latticeNorm x) ^ (d - 2) * (latticeNorm x) ^ 2) := by
      dsimp [S]
      have hden_pos : 0 < (latticeNorm x) ^ (d - 2) * (latticeNorm x) ^ 2 := by positivity
      rw [hpow_d, abs_div, abs_mul, abs_of_pos hc2, abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left haniso hc2.le).trans_eq (mul_comm _ _)) hden_pos.le
    have hC' : C / (latticeNorm x) ^ (d + 2) ≤
        C / ((latticeNorm x) ^ (d - 2) * (latticeNorm x) ^ 2) := by
      rw [hpow_d2]
      refine div_le_div_of_nonneg_left hC.le (by positivity) ?_
      have hsq : (latticeNorm x) ^ 2 ≤ (latticeNorm x) ^ 4 :=
        pow_le_pow_right₀ h1x (by norm_num)
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have htri := abs_add_le (latticeGreen d x -
      (latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) + S)) S
    rw [show latticeGreen d x - (latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) + S) + S =
      latticeGreen d x - latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2) by ring] at htri
    dsimp [K]; rw [add_div]
    linarith [htri, hbound x hRx, hS, hC']
  rw [Real.dist_eq, show latticeGreen d x * (latticeNorm x) ^ (d - 2) - latticeGreenLeadingConst d =
      (latticeGreen d x - latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2)) *
        (latticeNorm x) ^ (d - 2) by field_simp [hpos.ne'],
    abs_mul, abs_of_pos (pow_pos hpos (d - 2))]
  have hbound' : |latticeGreen d x - latticeGreenLeadingConst d / (latticeNorm x) ^ (d - 2)| *
      (latticeNorm x) ^ (d - 2) ≤ K / (latticeNorm x) ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hdiff (pow_nonneg hpos.le (d - 2))).trans_eq ?_
    field_simp [hpos.ne']
  have hKε : K / ε < (latticeNorm x) ^ 2 := by
    have hsq_lt : Real.sqrt (K / ε) < latticeNorm x := by linarith
    calc K / ε = (Real.sqrt (K / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < (latticeNorm x) ^ 2 := by nlinarith [Real.sqrt_nonneg (K / ε)]
  exact hbound'.trans_lt ((div_lt_iff₀ (pow_pos hpos 2)).mpr (by
    have := (div_lt_iff₀ hε).mp hKε; linarith))

/-- For `3 ≤ d` and any shift `u : Fin d → ℤ`, the Green function ratio
`latticeGreen d (x - u) / latticeGreen d x` converges to `1` along `Filter.cofinite`. -/
theorem tendsto_latticeGreen_sub_div_cofinite {d : ℕ} (hd : 3 ≤ d) (u : Fin d → ℤ) :
    Tendsto (fun x : Fin d → ℤ ↦ latticeGreen d (x - u) / latticeGreen d x)
      Filter.cofinite (𝓝 1) := by
  have hc1 := latticeGreenLeadingConst_pos hd
  have hshift : Tendsto (fun x : Fin d → ℤ ↦ x - u) Filter.cofinite Filter.cofinite :=
    (sub_left_injective (b := u)).tendsto_cofinite
  have h1 := (tendsto_latticeGreen_mul_norm_pow_cofinite hd).comp hshift
  have h2 := tendsto_latticeGreen_mul_norm_pow_cofinite hd
  have hnorm : Tendsto (fun x : Fin d → ℤ ↦ latticeNorm (x - u) / latticeNorm x)
      Filter.cofinite (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_le_latticeNorm_cofinite d (max 1 (latticeNorm u / ε + 1))] with x hx
    have hpos : 0 < latticeNorm x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
    have hεx : latticeNorm u / ε + 1 ≤ latticeNorm x := (le_max_right _ _).trans hx
    have hup : latticeNorm (x - u) ≤ latticeNorm x + latticeNorm u := by
      simpa only [sub_eq_add_neg, latticeNorm_neg] using latticeNorm_add_le x (-u)
    have hlo : latticeNorm x - latticeNorm u ≤ latticeNorm (x - u) := by
      have := latticeNorm_add_le (x - u) u; rw [sub_add_cancel] at this; linarith
    rw [Real.dist_eq, show latticeNorm (x - u) / latticeNorm x - 1 =
      (latticeNorm (x - u) - latticeNorm x) / latticeNorm x by field_simp [hpos.ne'],
      abs_div, abs_of_pos hpos]
    have habs : |latticeNorm (x - u) - latticeNorm x| ≤ latticeNorm u :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact (div_le_div_of_nonneg_right habs hpos.le).trans_lt ((div_lt_iff₀ hpos).mpr
      (by linarith [(div_lt_iff₀ hε).mp (by linarith : latticeNorm u / ε < latticeNorm x)]))
  have hpow : Tendsto (fun x : Fin d → ℤ ↦ (latticeNorm (x - u) / latticeNorm x) ^ (d - 2))
      Filter.cofinite (𝓝 1) := by
    simpa only [one_pow] using hnorm.pow (d - 2)
  have hquot : Tendsto (fun x : Fin d → ℤ ↦
        (latticeGreen d (x - u) * (latticeNorm (x - u)) ^ (d - 2)) /
          (latticeGreen d x * (latticeNorm x) ^ (d - 2)) /
          (latticeNorm (x - u) / latticeNorm x) ^ (d - 2))
      Filter.cofinite (𝓝 1) := by
    have hq := (h1.div h2 hc1.ne').div hpow one_ne_zero
    rw [div_self hc1.ne', div_one] at hq
    exact hq
  refine hquot.congr' ?_
  filter_upwards [eventually_le_latticeNorm_cofinite d (latticeNorm u + 1)] with x hx
  have hpos : 0 < latticeNorm x := by linarith [latticeNorm_nonneg u]
  have hpos_xu : 0 < latticeNorm (x - u) := by
    have := latticeNorm_add_le (x - u) u; rw [sub_add_cancel] at this; linarith
  have hp1 : (latticeNorm x) ^ (d - 2) ≠ 0 := pow_ne_zero _ hpos.ne'
  have hp2 : (latticeNorm (x - u)) ^ (d - 2) ≠ 0 := pow_ne_zero _ hpos_xu.ne'
  rw [div_pow]; field_simp [hp1, hp2]

/-- Equivalent killed-Green form of the unkilled Green ratio limit for `3 ≤ d`:
`(latticeWalk d).killedGreen ∅ u x / (latticeWalk d).killedGreen ∅ 0 x → 1` along `cofinite`. -/
theorem tendsto_killedGreen_empty_div_cofinite {d : ℕ} [NeZero d] (hd : 3 ≤ d) (u : Fin d → ℤ) :
    Tendsto (fun x : Fin d → ℤ ↦
        (latticeWalk d).killedGreen ∅ u x / (latticeWalk d).killedGreen ∅ 0 x)
      Filter.cofinite (𝓝 1) := by
  refine (tendsto_latticeGreen_sub_div_cofinite hd u).congr fun x ↦ ?_
  have h1 := latticeWalk_killedGreen_empty_eq_latticeGreen hd u x
  have h2 := latticeWalk_killedGreen_empty_eq_latticeGreen hd 0 x
  simp only [sub_zero] at h2
  rw [h1, h2]

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For `3 ≤ d`, any finite `A : Finset (Fin d → ℤ)`, and any `z : Fin d → ℤ`, the killed Green
ratio `(latticeWalk d).killedGreen A z x / (latticeWalk d).killedGreen ∅ 0 x` converges to
`1 - latticeHitProb d A z` along `Filter.cofinite`. -/
theorem tendsto_killedGreen_div_cofinite {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (A : Finset (Fin d → ℤ)) (z : Fin d → ℤ) :
    Tendsto (fun x : Fin d → ℤ ↦
        (latticeWalk d).killedGreen (A : Set (Fin d → ℤ)) z x /
          (latticeWalk d).killedGreen ∅ 0 x)
      Filter.cofinite (𝓝 (1 - latticeHitProb d (A : Set (Fin d → ℤ)) z)) := by
  have hlim_sum : Tendsto (fun x : Fin d → ℤ ↦
        ∑ w ∈ A, latticeHitAtProb d (A : Set (Fin d → ℤ)) z w *
          ((latticeWalk d).killedGreen ∅ w x / (latticeWalk d).killedGreen ∅ 0 x))
      Filter.cofinite (𝓝 (latticeHitProb d (A : Set (Fin d → ℤ)) z)) := by
    rw [← sum_latticeHitAtProb_eq_latticeHitProb d A z]
    refine tendsto_finset_sum_real A fun w _ ↦ ?_
    simpa only [mul_one] using
      (tendsto_killedGreen_empty_div_cofinite hd w).const_mul
        (latticeHitAtProb d (A : Set (Fin d → ℤ)) z w)
  refine ((tendsto_killedGreen_empty_div_cofinite hd z).sub hlim_sum).congr fun x ↦ ?_
  have hexp := (latticeWalk d).killedGreen_eq_add_tsum_of_subset
    (Set.empty_subset (A : Set (Fin d → ℤ)))
    (latticeWalk_killedGreenENNReal_ne_top_of_three_le hd ∅ z x)
  rw [Set.sdiff_empty, tsum_eq_sum (s := A) fun w hw ↦ by
      rw [Set.indicator_of_notMem (by simpa using hw)]] at hexp
  have hsum_eq : (∑ w ∈ A, (A : Set (Fin d → ℤ)).indicator (fun w ↦
      (markovChainLaw (Measure.dirac z) (latticeWalk d)).real
        {ω | hittingAfter (fun k z ↦ z k) (A : Set (Fin d → ℤ)) 0 ω ≠ ⊤ ∧
          stoppedValue (fun k z ↦ z k)
            (hittingAfter (fun k z ↦ z k) (A : Set (Fin d → ℤ)) 0) ω = w} *
        (latticeWalk d).killedGreen ∅ w x) w) =
      ∑ w ∈ A, latticeHitAtProb d (A : Set (Fin d → ℤ)) z w *
        (latticeWalk d).killedGreen ∅ w x :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hw), ← latticeHitAtProb_def]
  rw [hsum_eq] at hexp
  have hG : (latticeWalk d).killedGreen (A : Set (Fin d → ℤ)) z x =
      (latticeWalk d).killedGreen ∅ z x -
        ∑ w ∈ A, latticeHitAtProb d (A : Set (Fin d → ℤ)) z w *
          (latticeWalk d).killedGreen ∅ w x := by linarith
  rw [hG, sub_div, Finset.sum_div]
  congr 1
  exact (Finset.sum_congr rfl fun w _ ↦ by rw [mul_div_assoc]).symm

/-- **Transient hitting-at-`y` asymptotic**: for `3 ≤ d`, finite `A`, and `y ∈ A`,
`latticeHitAtProb d A x y / G(0, x) → latticeEscapeProb d A y` along `Filter.cofinite`. -/
theorem tendsto_latticeHitAtProb_div_green_cofinite {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (A : Finset (Fin d → ℤ)) {y : Fin d → ℤ} (hy : y ∈ A) :
    Tendsto (fun x : Fin d → ℤ ↦
        latticeHitAtProb d (A : Set (Fin d → ℤ)) x y / (latticeWalk d).killedGreen ∅ 0 x)
      Filter.cofinite (𝓝 (latticeEscapeProb d (A : Set (Fin d → ℤ)) y)) := by
  classical
  have hlim : Tendsto (fun x : Fin d → ℤ ↦
        (2 * (d : ℝ))⁻¹ * ∑ z ∈ (SimpleGraph.latticeGraph d).neighborFinset y,
          (if z ∈ (A : Set (Fin d → ℤ)) then 0 else
            (latticeWalk d).killedGreen (A : Set (Fin d → ℤ)) z x /
              (latticeWalk d).killedGreen ∅ 0 x))
      Filter.cofinite (𝓝 (latticeEscapeProb d (A : Set (Fin d → ℤ)) y)) := by
    rw [latticeEscapeProb_eq_inv_mul_sum_one_sub_hitProb]
    refine (tendsto_finset_sum_real _ fun z _ ↦ ?_).const_mul _
    by_cases hzA : z ∈ (A : Set (Fin d → ℤ))
    · simp only [hzA, ↓reduceIte, latticeHitProb_of_mem d hzA, sub_self]
      exact tendsto_const_nhds
    · simp only [hzA, ↓reduceIte]
      exact tendsto_killedGreen_div_cofinite hd A z
  refine hlim.congr' ?_
  have hev : ∀ᶠ x : Fin d → ℤ in Filter.cofinite, x ∉ (A : Set (Fin d → ℤ)) := by
    rw [Filter.eventually_cofinite]; simp
  filter_upwards [hev] with x hx
  rw [latticeHitAtProb_eq_inv_mul_sum_killedGreen d hx (Finset.mem_coe.mpr hy),
    mul_div_assoc, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> simp

/-- **Transient total hitting asymptotic**: for `3 ≤ d` and finite `A`,
`latticeHitProb d A x / G(0, x) → latticeCapacity d A` along `Filter.cofinite`. -/
theorem tendsto_latticeHitProb_div_green_cofinite {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (A : Finset (Fin d → ℤ)) :
    Tendsto (fun x : Fin d → ℤ ↦
        latticeHitProb d (A : Set (Fin d → ℤ)) x / (latticeWalk d).killedGreen ∅ 0 x)
      Filter.cofinite (𝓝 (latticeCapacity d A)) := by
  rw [latticeCapacity_def]
  have hsum : Tendsto (fun x : Fin d → ℤ ↦
        ∑ y ∈ A, latticeHitAtProb d (A : Set (Fin d → ℤ)) x y /
          (latticeWalk d).killedGreen ∅ 0 x)
      Filter.cofinite (𝓝 (∑ y ∈ A, latticeEscapeProb d (A : Set (Fin d → ℤ)) y)) :=
    tendsto_finset_sum_real A fun y hy ↦ tendsto_latticeHitAtProb_div_green_cofinite hd A hy
  refine hsum.congr fun x ↦ ?_
  rw [← Finset.sum_div, sum_latticeHitAtProb_eq_latticeHitProb]

/-- **Strong subadditivity of Newtonian capacity (`3 ≤ d`)**:
`cap(A₁ ∪ A₂) + cap(A₁ ∩ A₂) ≤ cap(A₁) + cap(A₂)`. -/
theorem latticeCapacity_union_add_inter_le {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (A₁ A₂ : Finset (Fin d → ℤ)) :
    latticeCapacity d (A₁ ∪ A₂) + latticeCapacity d (A₁ ∩ A₂) ≤
      latticeCapacity d A₁ + latticeCapacity d A₂ := by
  have h1 := (tendsto_latticeHitProb_div_green_cofinite hd (A₁ ∪ A₂)).add
    (tendsto_latticeHitProb_div_green_cofinite hd (A₁ ∩ A₂))
  have h2 := (tendsto_latticeHitProb_div_green_cofinite hd A₁).add
    (tendsto_latticeHitProb_div_green_cofinite hd A₂)
  refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hG : 0 < (latticeWalk d).killedGreen ∅ 0 x := latticeWalk_killedGreen_empty_pos hd 0 x
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hG.le
  let E (B : Set (Fin d → ℤ)) : Set (ℕ → Fin d → ℤ) :=
    {ω | hittingAfter (fun k z ↦ z k) B 0 ω ≠ ⊤}
  have hEm (B : Set (Fin d → ℤ)) : MeasurableSet (E B) :=
    measurableSet_hittingAfter_coord_ne_top B.to_countable.measurableSet 0
  have hunion : E ((A₁ ∪ A₂ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) =
      E (A₁ : Set (Fin d → ℤ)) ∪ E (A₂ : Set (Fin d → ℤ)) := by
    ext ω; simp only [E, Finset.coe_union, mem_ofPred_eq, mem_union]
    refine ⟨fun hne ↦ ?_, fun h ↦ h.elim
      (fun h1 ↦ ne_top_of_le_ne_top h1 (hittingAfter_apply_anti _ 0 ω Set.subset_union_left))
      (fun h2 ↦ ne_top_of_le_ne_top h2 (hittingAfter_apply_anti _ 0 ω Set.subset_union_right))⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    have hmem := (Kernel.hittingAfter_zero_eq_coe_iff.mp hm.symm).2
    rcases hmem with h1 | h2
    · exact Or.inl (ne_top_of_le_ne_top WithTop.coe_ne_top
        (hittingAfter_le_of_mem (Nat.zero_le m) h1))
    · exact Or.inr (ne_top_of_le_ne_top WithTop.coe_ne_top
        (hittingAfter_le_of_mem (Nat.zero_le m) h2))
  have hinter : E ((A₁ ∩ A₂ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ⊆
      E (A₁ : Set (Fin d → ℤ)) ∩ E (A₂ : Set (Fin d → ℤ)) := fun ω h ↦
    ⟨ne_top_of_le_ne_top h (hittingAfter_apply_anti _ 0 ω (by simp)),
      ne_top_of_le_ne_top h (hittingAfter_apply_anti _ 0 ω (by simp))⟩
  simp only [latticeHitProb_def]
  have hadd := measureReal_union_add_inter (μ := markovChainLaw (Measure.dirac x) (latticeWalk d))
    (s := E (A₁ : Set (Fin d → ℤ))) (hEm (A₂ : Set (Fin d → ℤ)))
  have hmono : (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
        (E ((A₁ ∩ A₂ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) ≤
      (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
        (E (A₁ : Set (Fin d → ℤ)) ∩ E (A₂ : Set (Fin d → ℤ))) :=
    measureReal_mono hinter
  change (markovChainLaw (Measure.dirac x) (latticeWalk d)).real (E ↑(A₁ ∪ A₂)) +
      (markovChainLaw (Measure.dirac x) (latticeWalk d)).real (E ↑(A₁ ∩ A₂)) ≤
    (markovChainLaw (Measure.dirac x) (latticeWalk d)).real (E ↑A₁) +
      (markovChainLaw (Measure.dirac x) (latticeWalk d)).real (E ↑A₂)
  rw [hunion]; linarith

/-- **Monotonicity of Newtonian capacity (`3 ≤ d`)**: `A₁ ⊆ A₂ → cap(A₁) ≤ cap(A₂)`. -/
theorem latticeCapacity_mono {d : ℕ} [NeZero d] (hd : 3 ≤ d) {A₁ A₂ : Finset (Fin d → ℤ)}
    (hsub : A₁ ⊆ A₂) : latticeCapacity d A₁ ≤ latticeCapacity d A₂ := by
  refine le_of_tendsto_of_tendsto (tendsto_latticeHitProb_div_green_cofinite hd A₁)
    (tendsto_latticeHitProb_div_green_cofinite hd A₂) (Eventually.of_forall fun x ↦ ?_)
  exact div_le_div_of_nonneg_right
    (latticeHitProb_mono d (Finset.coe_subset.mpr hsub) x)
    (latticeWalk_killedGreen_empty_pos hd 0 x).le

/-- **Subadditivity of Newtonian capacity (`3 ≤ d`)**: `cap(A₁ ∪ A₂) ≤ cap(A₁) + cap(A₂)`. -/
theorem latticeCapacity_union_le_add {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (A₁ A₂ : Finset (Fin d → ℤ)) :
    latticeCapacity d (A₁ ∪ A₂) ≤ latticeCapacity d A₁ + latticeCapacity d A₂ := by
  linarith [latticeCapacity_union_add_inter_le hd A₁ A₂, latticeCapacity_nonneg d (A₁ ∩ A₂)]

/-- **Cardinality upper bound**: `cap(A) ≤ |A| * cap({0})` in every dimension `d ≥ 1`. -/
theorem latticeCapacity_le_card_mul_singleton (d : ℕ) [NeZero d]
    (A : Finset (Fin d → ℤ)) :
    latticeCapacity d A ≤ (A.card : ℝ) * latticeCapacity d {0} := by
  rw [latticeCapacity_def]
  calc ∑ y ∈ A, latticeEscapeProb d (A : Set (Fin d → ℤ)) y
      ≤ ∑ y ∈ A, latticeEscapeProb d ({y} : Set (Fin d → ℤ)) y :=
        Finset.sum_le_sum fun y hy ↦
          latticeEscapeProb_anti d (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hy)) y
    _ = ∑ _y ∈ A, latticeCapacity d {0} := Finset.sum_congr rfl fun y _ ↦ by
        rw [latticeCapacity_singleton]
        simpa using (latticeEscapeProb_image_add d ({y} : Set (Fin d → ℤ)) y (-y)).symm
    _ = (A.card : ℝ) * latticeCapacity d {0} := by rw [Finset.sum_const, nsmul_eq_mul]

/-- In transient dimensions `3 ≤ d`, the singleton escape probability `latticeEscapeProb d {a} a`
is strictly positive. -/
theorem latticeEscapeProb_singleton_pos {d : ℕ} [NeZero d] (hd : 3 ≤ d) (a : Fin d → ℤ) :
    0 < latticeEscapeProb d {a} a := by
  have htr : (latticeWalk d).IsTransient a := (latticeWalk_isTransient_iff d a).mpr hd
  have hlt : markovChainLaw (Measure.dirac a) (latticeWalk d)
      {ω | hittingAfter (fun k z ↦ z k) {a} 1 ω ≠ ⊤} < 1 :=
    Kernel.isTransient_iff_return_probability_lt_one.mp htr
  have hm := measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton a) 1
  rw [latticeEscapeProb_def,
    show {ω : ℕ → Fin d → ℤ | hittingAfter (fun k z ↦ z k) {a} 1 ω = ⊤} =
      {ω | hittingAfter (fun k z ↦ z k) {a} 1 ω ≠ ⊤}ᶜ by ext ω; simp,
    probReal_compl_eq_one_sub hm, measureReal_def]
  have hlt' : (markovChainLaw (Measure.dirac a) (latticeWalk d)
      {ω | hittingAfter (fun k z ↦ z k) {a} 1 ω ≠ ⊤}).toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
  linarith

/-- **Positivity of Newtonian capacity (`3 ≤ d`)**: every nonempty finite set has strictly
positive capacity. -/
theorem latticeCapacity_pos_of_nonempty {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) : 0 < latticeCapacity d A := by
  obtain ⟨a, ha⟩ := hA
  exact lt_of_lt_of_le (by simpa using latticeEscapeProb_singleton_pos hd a)
    (latticeCapacity_mono hd (Finset.singleton_subset_iff.mpr ha))

end TransientLimitsAndCapacity

end ProbabilityTheory
