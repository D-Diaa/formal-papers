module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli

import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Non-Autonomous Dynamical Partition Refinements and Lower/Metric Entropies

Forward compositions `Dynamics.forwardComp` for discrete-time non-autonomous map sequences
`T : ℕ → X → X`, non-autonomous dynamical partition refinements `Finpartition.nonautDynRefinement`,
partition-level and system-level non-autonomous lower and metric Kolmogorov–Sinai entropies
(`MeasureTheory.nonautPartitionLowerEntropy`, `MeasureTheory.nonautPartitionMetricEntropy`,
`MeasureTheory.nonautLowerEntropy`, `MeasureTheory.nonautMetricEntropy`), structural bounds,
semiconjugacy and conjugacy invariance, autonomous reduction to `kolmogorovSinaiEntropy`,
vanishing on finite spaces and identity sequences, Bernoulli shift computations, and concrete
non-autonomous witnesses separating lower and metric entropies.

## Main declarations

- `Dynamics.forwardComp`, `Dynamics.forwardComp_def`, `Dynamics.forwardComp_zero`,
  `Dynamics.forwardComp_succ`, `Dynamics.forwardComp_one`, `Dynamics.forwardComp_const`,
  `Dynamics.forwardComp_add`, `Dynamics.measurable_forwardComp`,
  `MeasureTheory.MeasurePreserving.forwardComp`: `n`-step forward composition of a sequence of
  maps.
- `Finpartition.nonautDynRefinement`, `Finpartition.nonautDynRefinement_def`,
  `Finpartition.nonautDynRefinement_zero`, `Finpartition.nonautDynRefinement_succ`,
  `Finpartition.nonautDynRefinement_one`, `Finpartition.nonautDynRefinement_const`,
  `Finpartition.nonautDynRefinement_antitone`, `Finpartition.nonautDynRefinement_le_preimage`,
  `Finpartition.measurableSet_of_mem_nonautDynRefinement`, `Finpartition.nonautDynRefinement_id`:
  `n`-step non-autonomous dynamical refinement of a finite partition of `Set.univ`.
- `MeasureTheory.nonautPartitionLowerEntropy`, `MeasureTheory.nonautPartitionMetricEntropy`,
  `MeasureTheory.nonautLowerEntropy`, `MeasureTheory.nonautMetricEntropy`: non-autonomous lower
  and metric Kolmogorov–Sinai entropies in `ℝ≥0∞`.
- `MeasureTheory.nonautPartitionLowerEntropy_le_nonautPartitionMetricEntropy`,
  `MeasureTheory.nonautLowerEntropy_le_nonautMetricEntropy`,
  `MeasureTheory.le_nonautLowerEntropy`, `MeasureTheory.le_nonautMetricEntropy`,
  `MeasureTheory.nonautPartitionLowerEntropy_le_log_card`,
  `MeasureTheory.nonautPartitionMetricEntropy_le_log_card`,
  `MeasureTheory.nonautLowerEntropy_le_of_semiconj`,
  `MeasureTheory.nonautMetricEntropy_le_of_semiconj`,
  `MeasureTheory.nonautLowerEntropy_congr_equiv`,
  `MeasureTheory.nonautMetricEntropy_congr_equiv`,
  `MeasureTheory.nonautLowerEntropy_const`, `MeasureTheory.nonautMetricEntropy_const`,
  `MeasureTheory.nonautLowerEntropy_id`, `MeasureTheory.nonautMetricEntropy_id`: structural laws,
  cardinality bounds, factor monotonicity, conjugacy invariance, and autonomous reduction.
- `MeasureTheory.nonautLowerEntropy_shift_bool_uniform`,
  `MeasureTheory.nonautMetricEntropy_shift_bool_uniform`,
  `MeasureTheory.exists_nontrivial_nonautLowerEntropy_eq_zero`,
  `MeasureTheory.exists_nontrivial_nonautLowerEntropy_pos`,
  `MeasureTheory.exists_nontrivial_nonautLowerEntropy_lt_nonautMetricEntropy`: concrete nontrivial
  zero, positive, and lower-vs-metric separation witnesses.
-/

@[expose] public section

open Filter Finset Function
open scoped ENNReal MeasureTheory Topology

namespace Dynamics

section ForwardComp

variable {X Y : Type*}

/-- Non-autonomous `n`-step forward composition `T_{n-1} ∘ ⋯ ∘ T_0` of `T : ℕ → X → X`. -/
def forwardComp (T : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | n + 1 => T n ∘ forwardComp T n

/-- Definitional recursion expansion of `Dynamics.forwardComp`. -/
lemma forwardComp_def (T : ℕ → X → X) (n : ℕ) :
    forwardComp T n = Nat.rec (motive := fun _ ↦ X → X) id (fun k ih ↦ T k ∘ ih) n := by
  induction n with | zero => rfl | succ k ih => rw [forwardComp, ih]

/-- The `0`-step forward composition of any sequence is `id`. -/
@[simp, grind =] lemma forwardComp_zero (T : ℕ → X → X) : forwardComp T 0 = id := rfl

/-- Recursive step for `Dynamics.forwardComp`:
`forwardComp T (n + 1) = T n ∘ forwardComp T n`. -/
@[simp, grind =] lemma forwardComp_succ (T : ℕ → X → X) (n : ℕ) :
    forwardComp T (n + 1) = T n ∘ forwardComp T n := rfl

/-- The `1`-step forward composition of `T` equals `T 0`. -/
lemma forwardComp_one (T : ℕ → X → X) : forwardComp T 1 = T 0 := rfl

/-- For a constant sequence `fun _ ↦ f`, `forwardComp` coincides with iteration `f^[n]`. -/
theorem forwardComp_const (f : X → X) (n : ℕ) : forwardComp (fun _ ↦ f) n = f^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forwardComp_succ, ih, Function.iterate_succ']

/-- For the constant identity sequence, `forwardComp` equals `id`. -/
theorem forwardComp_id (n : ℕ) : forwardComp (fun _ ↦ (id : X → X)) n = id := by
  rw [forwardComp_const, Function.iterate_id]

/-- Cocycle addition law for forward compositions:
`forwardComp T (m + n) = forwardComp (fun k ↦ T (m + k)) n ∘ forwardComp T m`. -/
theorem forwardComp_add (T : ℕ → X → X) (m n : ℕ) :
    forwardComp T (m + n) = forwardComp (fun k ↦ T (m + k)) n ∘ forwardComp T m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, forwardComp_succ, ih, forwardComp_succ, Function.comp_assoc]

/-- Semiconjugacy transfers from each step `T n` and `S n` to `forwardComp T n` and
`forwardComp S n`. -/
theorem forwardComp_semiconj {π : X → Y} {T : ℕ → X → X} {S : ℕ → Y → Y}
    (hconj : ∀ n, Function.Semiconj π (T n) (S n)) (n : ℕ) :
    Function.Semiconj π (forwardComp T n) (forwardComp S n) := by
  induction n with
  | zero => exact Function.Semiconj.id_right
  | succ n ih =>
    rw [forwardComp_succ, forwardComp_succ]
    exact (hconj n).comp_right ih

/-- Every `forwardComp T n` is measurable when every `T k` is measurable. -/
theorem measurable_forwardComp [MeasurableSpace X] {T : ℕ → X → X}
    (hT : ∀ n, Measurable (T n)) (n : ℕ) : Measurable (forwardComp T n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => rw [forwardComp_succ]; exact (hT n).comp ih

/-- Every `forwardComp T n` preserves `μ` when every `T k` preserves `μ`. -/
theorem _root_.MeasureTheory.MeasurePreserving.forwardComp [MeasurableSpace X]
    {T : ℕ → X → X} {μ : MeasureTheory.Measure X}
    (hT : ∀ n, MeasureTheory.MeasurePreserving (T n) μ μ) (n : ℕ) :
    MeasureTheory.MeasurePreserving (forwardComp T n) μ μ := by
  induction n with
  | zero => exact MeasureTheory.MeasurePreserving.id μ
  | succ n ih => rw [forwardComp_succ]; exact (hT n).comp ih

end ForwardComp

end Dynamics

namespace Finpartition

section NonautDynRefinement

variable {X Y : Type*} (P : Finpartition (Set.univ : Set X)) (T : ℕ → X → X)

/-- The `n`-step non-autonomous forward dynamical refinement
`⨅_{j < n} (Dynamics.forwardComp T j)⁻¹ P` of a finite partition `P` of `Set.univ`. -/
noncomputable def nonautDynRefinement : ℕ → Finpartition (Set.univ : Set X)
  | 0 => ⊤
  | n + 1 => nonautDynRefinement n ⊓ P.preimage (Dynamics.forwardComp T n)

/-- Definitional recursion expansion of `Finpartition.nonautDynRefinement`. -/
lemma nonautDynRefinement_def (n : ℕ) :
    P.nonautDynRefinement T n = Nat.rec (motive := fun _ ↦ Finpartition (Set.univ : Set X)) ⊤
      (fun k ih ↦ ih ⊓ P.preimage (Dynamics.forwardComp T k)) n := by
  induction n with | zero => rfl | succ k ih => rw [nonautDynRefinement, ih]

/-- The `0`-step non-autonomous dynamical refinement of any partition is the top partition `⊤`. -/
@[simp, grind =] lemma nonautDynRefinement_zero : P.nonautDynRefinement T 0 = ⊤ := rfl

/-- Recursive step for `Finpartition.nonautDynRefinement`:
`P.nonautDynRefinement T (n + 1) = P.nonautDynRefinement T n ⊓ P.preimage (forwardComp T n)`. -/
@[simp, grind =] lemma nonautDynRefinement_succ (n : ℕ) :
    P.nonautDynRefinement T (n + 1) =
      P.nonautDynRefinement T n ⊓ P.preimage (Dynamics.forwardComp T n) := rfl

/-- The `1`-step non-autonomous dynamical refinement of `P` equals `P` itself. -/
lemma nonautDynRefinement_one : P.nonautDynRefinement T 1 = P := by
  rw [nonautDynRefinement_succ, nonautDynRefinement_zero, Dynamics.forwardComp_zero, preimage_id,
    top_inf_eq]

/-- For a constant sequence `fun _ ↦ f`, `nonautDynRefinement` coincides with
`Finpartition.dynamicalRefinement`. -/
theorem nonautDynRefinement_const (f : X → X) (n : ℕ) :
    P.nonautDynRefinement (fun _ ↦ f) n = P.dynamicalRefinement f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nonautDynRefinement_succ, ih, Dynamics.forwardComp_const, dynamicalRefinement_add,
      dynamicalRefinement_one]

/-- Non-autonomous dynamical refinements become finer (antitone) as `n` increases. -/
theorem nonautDynRefinement_antitone : Antitone (P.nonautDynRefinement T) :=
  antitone_nat_of_succ_le fun n ↦ by rw [nonautDynRefinement_succ]; exact inf_le_left

/-- For `j < n`, the `n`-step non-autonomous dynamical refinement refines the pullback of `P` along
`Dynamics.forwardComp T j`. -/
theorem nonautDynRefinement_le_preimage {j n : ℕ} (hjn : j < n) :
    P.nonautDynRefinement T n ≤ P.preimage (Dynamics.forwardComp T j) :=
  (P.nonautDynRefinement_antitone T (Nat.succ_le_of_lt hjn)).trans
    (by rw [nonautDynRefinement_succ]; exact inf_le_right)

/-- Refinement monotonicity of `nonautDynRefinement` in the base partition `P`. -/
@[gcongr] theorem nonautDynRefinement_mono_left {Q : Finpartition (Set.univ : Set X)} (hQP : Q ≤ P)
    (n : ℕ) : Q.nonautDynRefinement T n ≤ P.nonautDynRefinement T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nonautDynRefinement_succ, nonautDynRefinement_succ]
    exact inf_le_inf ih (preimage_mono hQP (Dynamics.forwardComp T n))

/-- Every part of `P.nonautDynRefinement T n` is measurable when `P` and every `T k` are
measurable. -/
theorem measurableSet_of_mem_nonautDynRefinement [MeasurableSpace X]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {T : ℕ → X → X} (hT : ∀ n, Measurable (T n)) (n : ℕ) {B : Set X}
    (hB : B ∈ (P.nonautDynRefinement T n).parts) : MeasurableSet B := by
  induction n generalizing B with
  | zero =>
    rw [nonautDynRefinement_zero] at hB
    exact (Finset.mem_singleton.mp (parts_top_subset Set.univ hB)) ▸ .univ
  | succ n ih =>
    rw [nonautDynRefinement_succ] at hB
    exact measurableSet_of_mem_inf (fun _ ↦ ih)
      (fun _ ↦ measurableSet_of_mem_preimage hP (Dynamics.measurable_forwardComp hT n)) hB

/-- Under the constant identity sequence, every positive-step non-autonomous refinement equals
`P`. -/
theorem nonautDynRefinement_id {n : ℕ} (hn : 1 ≤ n) :
    P.nonautDynRefinement (fun _ ↦ id) n = P := by
  rw [nonautDynRefinement_const, dynamicalRefinement_id P hn]

/-- Pulling back a non-autonomous dynamical refinement along a semiconjugating map equals the
non-autonomous dynamical refinement of the pullback partition. -/
theorem preimage_nonautDynRefinement_of_semiconj {π : X → Y} {T : ℕ → X → X} {S : ℕ → Y → Y}
    (hconj : ∀ n, Function.Semiconj π (T n) (S n)) (Q : Finpartition (Set.univ : Set Y))
    (n : ℕ) :
    (Q.preimage π).nonautDynRefinement T n = (Q.nonautDynRefinement S n).preimage π := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nonautDynRefinement_succ, nonautDynRefinement_succ, ih, preimage_inf, ← preimage_comp,
      (Dynamics.forwardComp_semiconj hconj n).comp_eq, preimage_comp]

/-- The number of parts in `P.nonautDynRefinement T n` is at most `P.parts.card ^ n`. -/
theorem card_parts_nonautDynRefinement_le (n : ℕ) :
    (P.nonautDynRefinement T n).parts.card ≤ P.parts.card ^ n := by
  classical
  induction n with
  | zero =>
    rw [nonautDynRefinement_zero, pow_zero]
    exact (Finset.card_le_card (parts_top_subset (Set.univ : Set X))).trans_eq
      (Finset.card_singleton _)
  | succ n ih =>
    rw [nonautDynRefinement_succ, pow_succ]
    refine (card_parts_inf_le_mul _ _).trans (Nat.mul_le_mul ih ?_)
    rw [parts_preimage]
    exact Finset.card_erase_le.trans Finset.card_image_le

/-- The indiscrete top partition `⊤` is invariant under `nonautDynRefinement`. -/
@[simp] theorem nonautDynRefinement_top (n : ℕ) :
    (⊤ : Finpartition (Set.univ : Set X)).nonautDynRefinement T n = ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nonautDynRefinement_succ, ih, preimage_top, inf_idem]

end NonautDynRefinement

end Finpartition

namespace MeasureTheory

section Defs

variable {X : Type*} [MeasurableSpace X] (T : ℕ → X → X) (μ : Measure X)
  (P : Finpartition (Set.univ : Set X))

/-- Lower non-autonomous dynamical partition entropy
`liminf_{n → ∞} H_μ(P.nonautDynRefinement T (n + 1)) / (n + 1)` in `ℝ≥0∞`. -/
noncomputable def nonautPartitionLowerEntropy : ℝ≥0∞ :=
  Filter.liminf (fun n : ℕ ↦
    ENNReal.ofReal (partitionEntropy μ (P.nonautDynRefinement T (n + 1)) / ((n : ℝ) + 1)))
    Filter.atTop

/-- Definitional equality unfolding `MeasureTheory.nonautPartitionLowerEntropy`. -/
lemma nonautPartitionLowerEntropy_def :
    nonautPartitionLowerEntropy T μ P = Filter.liminf (fun n : ℕ ↦
      ENNReal.ofReal (partitionEntropy μ (P.nonautDynRefinement T (n + 1)) / ((n : ℝ) + 1)))
      Filter.atTop := rfl

/-- Upper (metric) non-autonomous dynamical partition entropy
`limsup_{n → ∞} H_μ(P.nonautDynRefinement T (n + 1)) / (n + 1)` in `ℝ≥0∞`. -/
noncomputable def nonautPartitionMetricEntropy : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦
    ENNReal.ofReal (partitionEntropy μ (P.nonautDynRefinement T (n + 1)) / ((n : ℝ) + 1)))
    Filter.atTop

/-- Definitional equality unfolding `MeasureTheory.nonautPartitionMetricEntropy`. -/
lemma nonautPartitionMetricEntropy_def :
    nonautPartitionMetricEntropy T μ P = Filter.limsup (fun n : ℕ ↦
      ENNReal.ofReal (partitionEntropy μ (P.nonautDynRefinement T (n + 1)) / ((n : ℝ) + 1)))
      Filter.atTop := rfl

/-- Non-autonomous lower Kolmogorov–Sinai entropy `h̲_μ(T)` in `ℝ≥0∞`, obtained as the supremum
of `nonautPartitionLowerEntropy T μ P` over all finite measurable partitions `P` of `Set.univ`. -/
noncomputable def nonautLowerEntropy (T : ℕ → X → X) (μ : Measure X := by volume_tac) : ℝ≥0∞ :=
  ⨆ (P : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ P.parts, MeasurableSet A),
    nonautPartitionLowerEntropy T μ P

/-- Definitional equality unfolding `MeasureTheory.nonautLowerEntropy`. -/
lemma nonautLowerEntropy_def (T : ℕ → X → X) (μ : Measure X) :
    nonautLowerEntropy T μ =
      ⨆ (P : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ P.parts, MeasurableSet A),
        nonautPartitionLowerEntropy T μ P := rfl

/-- Non-autonomous metric Kolmogorov–Sinai entropy `h̄_μ(T)` in `ℝ≥0∞`, obtained as the supremum
of `nonautPartitionMetricEntropy T μ P` over all finite measurable partitions `P` of `Set.univ`. -/
noncomputable def nonautMetricEntropy (T : ℕ → X → X) (μ : Measure X := by volume_tac) : ℝ≥0∞ :=
  ⨆ (P : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ P.parts, MeasurableSet A),
    nonautPartitionMetricEntropy T μ P

/-- Definitional equality unfolding `MeasureTheory.nonautMetricEntropy`. -/
lemma nonautMetricEntropy_def (T : ℕ → X → X) (μ : Measure X) :
    nonautMetricEntropy T μ =
      ⨆ (P : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ P.parts, MeasurableSet A),
        nonautPartitionMetricEntropy T μ P := rfl

end Defs

section Laws

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {P Q : Finpartition (Set.univ : Set X)}

/-- For any `P`, `nonautPartitionLowerEntropy T μ P ≤ nonautPartitionMetricEntropy T μ P`. -/
theorem nonautPartitionLowerEntropy_le_nonautPartitionMetricEntropy (T : ℕ → X → X)
    (μ : Measure X) (P : Finpartition (Set.univ : Set X)) :
    nonautPartitionLowerEntropy T μ P ≤ nonautPartitionMetricEntropy T μ P :=
  Filter.liminf_le_limsup

/-- System-level inequality `nonautLowerEntropy T μ ≤ nonautMetricEntropy T μ`. -/
theorem nonautLowerEntropy_le_nonautMetricEntropy (T : ℕ → X → X) (μ : Measure X) :
    nonautLowerEntropy T μ ≤ nonautMetricEntropy T μ :=
  iSup₂_mono fun P _ ↦ nonautPartitionLowerEntropy_le_nonautPartitionMetricEntropy T μ P

/-- Any finite measurable partition `P` bounds `nonautLowerEntropy T μ` from below. -/
theorem le_nonautLowerEntropy (T : ℕ → X → X) (μ : Measure X)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    nonautPartitionLowerEntropy T μ P ≤ nonautLowerEntropy T μ :=
  le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set X))
    (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦ nonautPartitionLowerEntropy T μ P₁) P hP

/-- Any finite measurable partition `P` bounds `nonautMetricEntropy T μ` from below. -/
theorem le_nonautMetricEntropy (T : ℕ → X → X) (μ : Measure X)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    nonautPartitionMetricEntropy T μ P ≤ nonautMetricEntropy T μ :=
  le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set X))
    (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦ nonautPartitionMetricEntropy T μ P₁) P hP

private lemma univ_ne_bot_of_prob (μ : Measure X) [IsProbabilityMeasure μ] :
    (Set.univ : Set X) ≠ ⊥ := fun h ↦
  one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))

/-- On a probability space, the indiscrete top partition `⊤` has zero lower non-autonomous
entropy. -/
@[simp] theorem nonautPartitionLowerEntropy_top [IsProbabilityMeasure μ] (T : ℕ → X → X) :
    nonautPartitionLowerEntropy T μ ⊤ = 0 := by
  simp [nonautPartitionLowerEntropy_def]

/-- On a probability space, the indiscrete top partition `⊤` has zero metric non-autonomous
entropy. -/
@[simp] theorem nonautPartitionMetricEntropy_top [IsProbabilityMeasure μ] (T : ℕ → X → X) :
    nonautPartitionMetricEntropy T μ ⊤ = 0 := by
  simp [nonautPartitionMetricEntropy_def]

/-- Refinement monotonicity for `nonautPartitionLowerEntropy`: if `Q ≤ P` with `Q` measurable and
every `T n` measurable on a finite measure space, then
`nonautPartitionLowerEntropy T μ P ≤ nonautPartitionLowerEntropy T μ Q`. -/
theorem nonautPartitionLowerEntropy_anti [IsFiniteMeasure μ] {T : ℕ → X → X}
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) (hT : ∀ n, Measurable (T n)) (hQP : Q ≤ P) :
    nonautPartitionLowerEntropy T μ P ≤ nonautPartitionLowerEntropy T μ Q := by
  refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right (partitionEntropy_anti (fun _ ↦
    Q.measurableSet_of_mem_nonautDynRefinement hQ hT (n + 1))
    (Finpartition.nonautDynRefinement_mono_left P T hQP (n + 1))) (by positivity)

/-- Refinement monotonicity for `nonautPartitionMetricEntropy`: if `Q ≤ P` with `Q` measurable and
every `T n` measurable on a finite measure space, then
`nonautPartitionMetricEntropy T μ P ≤ nonautPartitionMetricEntropy T μ Q`. -/
theorem nonautPartitionMetricEntropy_anti [IsFiniteMeasure μ] {T : ℕ → X → X}
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) (hT : ∀ n, Measurable (T n)) (hQP : Q ≤ P) :
    nonautPartitionMetricEntropy T μ P ≤ nonautPartitionMetricEntropy T μ Q := by
  refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right (partitionEntropy_anti (fun _ ↦
    Q.measurableSet_of_mem_nonautDynRefinement hQ hT (n + 1))
    (Finpartition.nonautDynRefinement_mono_left P T hQP (n + 1))) (by positivity)

/-- Cardinality upper bound for `nonautPartitionMetricEntropy`: for a measurable partition `P`
and a sequence of measurable maps `T : ℕ → X → X` on a probability space,
`nonautPartitionMetricEntropy T μ P ≤ ENNReal.ofReal (Real.log P.parts.card)`. -/
theorem nonautPartitionMetricEntropy_le_log_card [IsProbabilityMeasure μ] {T : ℕ → X → X}
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hT : ∀ n, Measurable (T n)) :
    nonautPartitionMetricEntropy T μ P ≤ ENNReal.ofReal (Real.log P.parts.card) := by
  rw [nonautPartitionMetricEntropy_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
    ENNReal.ofReal_le_ofReal ?_)
  have hcard_pos : 0 < (P.parts.card : ℝ) :=
    Nat.cast_pos.mpr (P.parts_nonempty (univ_ne_bot_of_prob μ)).card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have href_card_pos : 0 < ((P.nonautDynRefinement T (n + 1)).parts.card : ℝ) :=
    Nat.cast_pos.mpr
      ((P.nonautDynRefinement T (n + 1)).parts_nonempty (univ_ne_bot_of_prob μ)).card_pos
  have hle_pow : ((P.nonautDynRefinement T (n + 1)).parts.card : ℝ) ≤
      (P.parts.card : ℝ) ^ (n + 1) := by
    exact_mod_cast P.card_parts_nonautDynRefinement_le T (n + 1)
  have hlog : Real.log ((P.nonautDynRefinement T (n + 1)).parts.card) ≤
      ((n : ℝ) + 1) * Real.log P.parts.card := by
    refine (Real.log_le_log href_card_pos hle_pow).trans_eq ?_
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  refine (div_le_div_of_nonneg_right ((partitionEntropy_le_log_card fun _ ↦
    P.measurableSet_of_mem_nonautDynRefinement hP hT (n + 1)).trans hlog) hn_pos.le).trans_eq ?_
  rw [mul_div_cancel_left₀ _ hn_pos.ne']

/-- Cardinality upper bound for `nonautPartitionLowerEntropy`: for a finite measurable partition `P`
and a sequence of measurable maps `T : ℕ → X → X` on a probability space,
`nonautPartitionLowerEntropy T μ P ≤ ENNReal.ofReal (Real.log P.parts.card)`. -/
theorem nonautPartitionLowerEntropy_le_log_card [IsProbabilityMeasure μ] {T : ℕ → X → X}
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hT : ∀ n, Measurable (T n)) :
    nonautPartitionLowerEntropy T μ P ≤ ENNReal.ofReal (Real.log P.parts.card) :=
  (nonautPartitionLowerEntropy_le_nonautPartitionMetricEntropy T μ P).trans
    (nonautPartitionMetricEntropy_le_log_card hP hT)

/-- Semiconjugacy partition identity for `nonautPartitionLowerEntropy`. -/
theorem nonautPartitionLowerEntropy_semiconj {T : ℕ → X → X} {S : ℕ → Y → Y} {π : X → Y}
    (hπ : MeasurePreserving π μ ν) (hconj : ∀ n, Function.Semiconj π (T n) (S n))
    (hS : ∀ n, Measurable (S n)) {Q : Finpartition (Set.univ : Set Y)}
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    nonautPartitionLowerEntropy S ν Q = nonautPartitionLowerEntropy T μ (Q.preimage π) := by
  rw [nonautPartitionLowerEntropy_def, nonautPartitionLowerEntropy_def]
  congr 1; ext n; congr 2
  rw [Finpartition.preimage_nonautDynRefinement_of_semiconj hconj, hπ.partitionEntropy_preimage
    fun _ ↦ Q.measurableSet_of_mem_nonautDynRefinement hQ hS (n + 1)]

/-- Semiconjugacy partition identity for `nonautPartitionMetricEntropy`. -/
theorem nonautPartitionMetricEntropy_semiconj {T : ℕ → X → X} {S : ℕ → Y → Y} {π : X → Y}
    (hπ : MeasurePreserving π μ ν) (hconj : ∀ n, Function.Semiconj π (T n) (S n))
    (hS : ∀ n, Measurable (S n)) {Q : Finpartition (Set.univ : Set Y)}
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    nonautPartitionMetricEntropy S ν Q = nonautPartitionMetricEntropy T μ (Q.preimage π) := by
  rw [nonautPartitionMetricEntropy_def, nonautPartitionMetricEntropy_def]
  congr 1; ext n; congr 2
  rw [Finpartition.preimage_nonautDynRefinement_of_semiconj hconj, hπ.partitionEntropy_preimage
    fun _ ↦ Q.measurableSet_of_mem_nonautDynRefinement hQ hS (n + 1)]

/-- Factor monotonicity of `nonautLowerEntropy`: a measure-preserving factor map `π` intertwining
`T n` and `S n` for all `n` satisfies `nonautLowerEntropy S ν ≤ nonautLowerEntropy T μ`. -/
theorem nonautLowerEntropy_le_of_semiconj {T : ℕ → X → X} {S : ℕ → Y → Y} {π : X → Y}
    (hπ : MeasurePreserving π μ ν) (hconj : ∀ n, Function.Semiconj π (T n) (S n))
    (hS : ∀ n, Measurable (S n)) :
    nonautLowerEntropy S ν ≤ nonautLowerEntropy T μ :=
  iSup₂_le fun _ hQ ↦ (nonautPartitionLowerEntropy_semiconj hπ hconj hS hQ) ▸
    le_nonautLowerEntropy T μ fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ hπ.measurable

/-- Factor monotonicity of `nonautMetricEntropy`: a measure-preserving factor map `π` intertwining
`T n` and `S n` for all `n` satisfies `nonautMetricEntropy S ν ≤ nonautMetricEntropy T μ`. -/
theorem nonautMetricEntropy_le_of_semiconj {T : ℕ → X → X} {S : ℕ → Y → Y} {π : X → Y}
    (hπ : MeasurePreserving π μ ν) (hconj : ∀ n, Function.Semiconj π (T n) (S n))
    (hS : ∀ n, Measurable (S n)) :
    nonautMetricEntropy S ν ≤ nonautMetricEntropy T μ :=
  iSup₂_le fun _ hQ ↦ (nonautPartitionMetricEntropy_semiconj hπ hconj hS hQ) ▸
    le_nonautMetricEntropy T μ fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ hπ.measurable

/-- Measurable-conjugacy invariance of `nonautLowerEntropy`. -/
theorem nonautLowerEntropy_congr_equiv {T : ℕ → X → X} {S : ℕ → Y → Y}
    (hT : ∀ n, Measurable (T n)) (hS : ∀ n, Measurable (S n)) {e : X ≃ᵐ Y}
    (he : MeasurePreserving e μ ν) (hconj : ∀ n, Function.Semiconj e (T n) (S n)) :
    nonautLowerEntropy T μ = nonautLowerEntropy S ν :=
  le_antisymm
    (nonautLowerEntropy_le_of_semiconj (he.symm e)
      (fun n _ ↦ e.injective (by rw [e.apply_symm_apply, hconj n, e.apply_symm_apply])) hT)
    (nonautLowerEntropy_le_of_semiconj he hconj hS)

/-- Measurable-conjugacy invariance of `nonautMetricEntropy`. -/
theorem nonautMetricEntropy_congr_equiv {T : ℕ → X → X} {S : ℕ → Y → Y}
    (hT : ∀ n, Measurable (T n)) (hS : ∀ n, Measurable (S n)) {e : X ≃ᵐ Y}
    (he : MeasurePreserving e μ ν) (hconj : ∀ n, Function.Semiconj e (T n) (S n)) :
    nonautMetricEntropy T μ = nonautMetricEntropy S ν :=
  le_antisymm
    (nonautMetricEntropy_le_of_semiconj (he.symm e)
      (fun n _ ↦ e.injective (by rw [e.apply_symm_apply, hconj n, e.apply_symm_apply])) hT)
    (nonautMetricEntropy_le_of_semiconj he hconj hS)

private lemma tendsto_ennreal_const_partition {f : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (partitionEntropy μ (P.nonautDynRefinement (fun _ ↦ f) (n + 1)) / ((n : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal (dynamicalPartitionEntropy f μ P))) := by
  have ht : Tendsto (fun n : ℕ ↦
      partitionEntropy μ (P.dynamicalRefinement f (n + 1)) / ((n : ℝ) + 1))
      atTop (𝓝 (dynamicalPartitionEntropy f μ P)) :=
    ((hf.tendsto_partitionEntropy_div hP).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_apply]; push_cast; rfl
  exact (ENNReal.continuous_ofReal.tendsto _).comp <| ht.congr fun n ↦ by
    rw [P.nonautDynRefinement_const f (n + 1)]

/-- Autonomous reduction for `nonautPartitionLowerEntropy`: for a constant measure-preserving map
`f` on a probability space, `nonautPartitionLowerEntropy (fun _ ↦ f) μ P` equals
`ENNReal.ofReal (dynamicalPartitionEntropy f μ P)`. -/
theorem nonautPartitionLowerEntropy_const {f : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    nonautPartitionLowerEntropy (fun _ ↦ f) μ P =
      ENNReal.ofReal (dynamicalPartitionEntropy f μ P) :=
  (tendsto_ennreal_const_partition hf hP).liminf_eq

/-- Autonomous reduction for `nonautPartitionMetricEntropy`: for a constant measure-preserving map
`f` on a probability space, `nonautPartitionMetricEntropy (fun _ ↦ f) μ P` equals
`ENNReal.ofReal (dynamicalPartitionEntropy f μ P)`. -/
theorem nonautPartitionMetricEntropy_const {f : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    nonautPartitionMetricEntropy (fun _ ↦ f) μ P =
      ENNReal.ofReal (dynamicalPartitionEntropy f μ P) :=
  (tendsto_ennreal_const_partition hf hP).limsup_eq

/-- Autonomous reduction for `nonautLowerEntropy`: for a constant measure-preserving map `f` on
a probability space, `nonautLowerEntropy (fun _ ↦ f) μ = kolmogorovSinaiEntropy f μ`. -/
theorem nonautLowerEntropy_const {f : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) :
    nonautLowerEntropy (fun _ ↦ f) μ = kolmogorovSinaiEntropy f μ := by
  rw [nonautLowerEntropy_def, kolmogorovSinaiEntropy_def]
  exact iSup_congr fun P ↦ iSup_congr fun hP ↦ nonautPartitionLowerEntropy_const hf hP

/-- Autonomous reduction for `nonautMetricEntropy`: for a constant measure-preserving map `f` on
a probability space, `nonautMetricEntropy (fun _ ↦ f) μ = kolmogorovSinaiEntropy f μ`. -/
theorem nonautMetricEntropy_const {f : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) :
    nonautMetricEntropy (fun _ ↦ f) μ = kolmogorovSinaiEntropy f μ := by
  rw [nonautMetricEntropy_def, kolmogorovSinaiEntropy_def]
  exact iSup_congr fun P ↦ iSup_congr fun hP ↦ nonautPartitionMetricEntropy_const hf hP

private lemma tendsto_ennreal_id_partition (P : Finpartition (Set.univ : Set X)) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (partitionEntropy μ (P.nonautDynRefinement (fun _ ↦ (id : X → X)) (n + 1)) /
        ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ partitionEntropy μ P / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := partitionEntropy μ P)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1) |>.congr fun n ↦ by
        dsimp only [Function.comp_apply]; push_cast; rfl
  have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (partitionEntropy μ P / ((n : ℝ) + 1)))
      atTop (𝓝 0) := ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp ht
  exact h0.congr fun n ↦ by rw [P.nonautDynRefinement_id (Nat.le_add_left 1 n)]

/-- Every partition has zero `nonautPartitionLowerEntropy` under the constant identity sequence. -/
@[simp] lemma nonautPartitionLowerEntropy_id (P : Finpartition (Set.univ : Set X)) :
    nonautPartitionLowerEntropy (fun _ ↦ (id : X → X)) μ P = 0 :=
  (tendsto_ennreal_id_partition P).liminf_eq

/-- Every partition has zero `nonautPartitionMetricEntropy` under the constant identity sequence. -/
@[simp] lemma nonautPartitionMetricEntropy_id (P : Finpartition (Set.univ : Set X)) :
    nonautPartitionMetricEntropy (fun _ ↦ (id : X → X)) μ P = 0 :=
  (tendsto_ennreal_id_partition P).limsup_eq

/-- The constant identity sequence on any measure space has zero `nonautLowerEntropy`. -/
@[simp] theorem nonautLowerEntropy_id :
    nonautLowerEntropy (fun _ ↦ (id : X → X)) μ = 0 := by
  simp [nonautLowerEntropy_def]

/-- The constant identity sequence on any measure space has zero `nonautMetricEntropy`. -/
@[simp] theorem nonautMetricEntropy_id :
    nonautMetricEntropy (fun _ ↦ (id : X → X)) μ = 0 := by
  simp [nonautMetricEntropy_def]

/-- On any finite measurable probability space, every sequence of measurable maps has zero
`nonautMetricEntropy`. -/
theorem nonautMetricEntropy_eq_zero_of_finite [Finite X] [IsProbabilityMeasure μ]
    {T : ℕ → X → X} (hT : ∀ n, Measurable (T n)) :
    nonautMetricEntropy T μ = 0 := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [nonautMetricEntropy_def]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) bot_le
  have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log (Fintype.card X) / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (Fintype.card X) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := Real.log (Fintype.card X))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1) |>.congr fun n ↦ by
          dsimp only [Function.comp_apply]; push_cast; rfl
    exact ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp h1
  refine (Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal ?_)).trans
    ht.limsup_eq.le
  refine div_le_div_of_nonneg_right ((partitionEntropy_le_log_card fun _ ↦
    P.measurableSet_of_mem_nonautDynRefinement hP hT (n + 1)).trans ?_) (by positivity)
  have href_pos : 0 < ((P.nonautDynRefinement T (n + 1)).parts.card : ℝ) :=
    Nat.cast_pos.mpr
      ((P.nonautDynRefinement T (n + 1)).parts_nonempty (univ_ne_bot_of_prob μ)).card_pos
  have hle_card : ((P.nonautDynRefinement T (n + 1)).parts.card : ℝ) ≤ Fintype.card X := by
    classical
    let Q := P.nonautDynRefinement T (n + 1)
    have hinj : Function.Injective (fun A : Q.parts ↦
        (Set.nonempty_iff_ne_empty.mpr (Q.ne_bot A.2)).some) := fun A₁ A₂ hA ↦ by
      dsimp only at hA
      by_contra hne
      have hx₁ := (Set.nonempty_iff_ne_empty.mpr (Q.ne_bot A₁.2)).some_mem
      have hx₂ := (Set.nonempty_iff_ne_empty.mpr (Q.ne_bot A₂.2)).some_mem
      exact Set.disjoint_left.mp (Q.disjoint A₁.2 A₂.2 (Subtype.coe_injective.ne hne))
        hx₁ (hA ▸ hx₂)
    exact_mod_cast (Fintype.card_le_of_injective _ hinj).trans_eq' (Fintype.card_coe _)
  exact Real.log_le_log href_pos hle_card

/-- On any finite measurable probability space, every sequence of measurable maps has zero
`nonautLowerEntropy`. -/
theorem nonautLowerEntropy_eq_zero_of_finite [Finite X] [IsProbabilityMeasure μ]
    {T : ℕ → X → X} (hT : ∀ n, Measurable (T n)) :
    nonautLowerEntropy T μ = 0 :=
  nonpos_iff_eq_zero.mp <|
    (nonautLowerEntropy_le_nonautMetricEntropy T μ).trans_eq
      (nonautMetricEntropy_eq_zero_of_finite hT)

end Laws

section Witnesses

open ProbabilityTheory TauCeti.Probability

/-- Non-autonomous lower entropy of the constant one-sided Bernoulli shift on `ℕ → A` with law
`p`. -/
theorem nonautLowerEntropy_shift_infinitePi {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (p : Measure A) [IsProbabilityMeasure p] :
    nonautLowerEntropy (fun _ ↦ shift A) (Measure.infinitePi fun _ : ℕ ↦ p) =
      ENNReal.ofReal (∑ a : A, Real.negMulLog (p.real {a})) := by
  rw [nonautLowerEntropy_const (measurePreserving_shift_infinitePi p),
    kolmogorovSinaiEntropy_shift_infinitePi]

/-- Non-autonomous metric entropy of the constant one-sided Bernoulli shift on `ℕ → A` with law
`p`. -/
theorem nonautMetricEntropy_shift_infinitePi {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (p : Measure A) [IsProbabilityMeasure p] :
    nonautMetricEntropy (fun _ ↦ shift A) (Measure.infinitePi fun _ : ℕ ↦ p) =
      ENNReal.ofReal (∑ a : A, Real.negMulLog (p.real {a})) := by
  rw [nonautMetricEntropy_const (measurePreserving_shift_infinitePi p),
    kolmogorovSinaiEntropy_shift_infinitePi]

/-- Non-autonomous lower entropy of the constant uniform coin-flip Bernoulli shift equals
`ENNReal.ofReal (Real.log 2)`. -/
theorem nonautLowerEntropy_shift_bool_uniform :
    nonautLowerEntropy (fun _ ↦ shift Bool)
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) =
      ENNReal.ofReal (Real.log 2) := by
  rw [nonautLowerEntropy_const (measurePreserving_shift_infinitePi _),
    kolmogorovSinaiEntropy_shift_bool_uniform]

/-- Non-autonomous metric entropy of the constant uniform coin-flip Bernoulli shift equals
`ENNReal.ofReal (Real.log 2)`. -/
theorem nonautMetricEntropy_shift_bool_uniform :
    nonautMetricEntropy (fun _ ↦ shift Bool)
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) =
      ENNReal.ofReal (Real.log 2) := by
  rw [nonautMetricEntropy_const (measurePreserving_shift_infinitePi _),
    kolmogorovSinaiEntropy_shift_bool_uniform]

/-- Non-vacuity witness: a nontrivial probability space with a time-varying measure-preserving
sequence whose non-autonomous lower and metric entropies are both zero. -/
theorem exists_nontrivial_nonautLowerEntropy_eq_zero : ∃ (X : Type) (_ : MeasurableSpace X)
    (_ : Nontrivial X) (μ : Measure X) (_ : IsProbabilityMeasure μ) (T : ℕ → X → X),
    T 0 ≠ T 1 ∧ (∀ n, MeasurePreserving (T n) μ μ) ∧
      nonautLowerEntropy T μ = 0 ∧ nonautMetricEntropy T μ = 0 := by
  let μB : Measure Bool := uniformOn (Set.univ : Set Bool)
  let T : ℕ → Bool → Bool := fun n ↦ if Even n then Bool.not else id
  have hnot : MeasurePreserving Bool.not μB μB :=
    { measurable := measurable_of_finite Bool.not
      map_eq := Measure.ext_of_singleton fun b ↦ by
        rw [Measure.map_apply (measurable_of_finite Bool.not) MeasurableSet.of_discrete,
          show Bool.not ⁻¹' {b} = {!b} by ext x; cases x <;> cases b <;> simp,
          uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton] }
  have hmp : ∀ n, MeasurePreserving (T n) μB μB := fun n ↦ by
    by_cases hn : Even n
    · simp only [T, hn, ↓reduceIte]; exact hnot
    · simp only [T, hn, ↓reduceIte]; exact MeasurePreserving.id μB
  exact ⟨Bool, inferInstance, inferInstance, μB, inferInstance, T,
    fun h ↦ Bool.false_ne_true.symm (congrFun h false), hmp,
    nonautLowerEntropy_eq_zero_of_finite fun n ↦ (hmp n).measurable,
    nonautMetricEntropy_eq_zero_of_finite fun n ↦ (hmp n).measurable⟩

/-- Non-vacuity witness: a nontrivial probability space with strictly positive finite
non-autonomous lower and metric entropies. -/
theorem exists_nontrivial_nonautLowerEntropy_pos : ∃ (X : Type) (_ : MeasurableSpace X)
    (_ : Nontrivial X) (μ : Measure X) (_ : IsProbabilityMeasure μ) (T : ℕ → X → X),
    (∀ n, MeasurePreserving (T n) μ μ) ∧
      0 < nonautLowerEntropy T μ ∧ nonautMetricEntropy T μ < ⊤ := by
  let μ₂ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)
  refine ⟨ℕ → Bool, inferInstance, ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦
    Bool.false_ne_true (congrFun h 0)⟩, μ₂, inferInstance, fun _ ↦ shift Bool,
    fun _ ↦ measurePreserving_shift_infinitePi _, ?_, ?_⟩
  · rw [nonautLowerEntropy_shift_bool_uniform]
    exact ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
  · rw [nonautMetricEntropy_shift_bool_uniform]
    exact ENNReal.ofReal_lt_top

private def toggleCount (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if p n then toggleCount p n + 1 else toggleCount p n

private lemma toggleCount_mono (p : ℕ → Bool) : Monotone (toggleCount p) :=
  monotone_nat_of_le_succ fun n ↦ by
    dsimp only [toggleCount]; split_ifs <;> omega

private lemma toggleCount_le (p : ℕ → Bool) (n : ℕ) : toggleCount p n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => dsimp only [toggleCount]; split_ifs <;> omega

private lemma toggleCount_eq_card_filter (p : ℕ → Bool) (n : ℕ) :
    toggleCount p n = ((Finset.range n).filter (fun k ↦ p k = true)).card := by
  induction n with
  | zero => simp [toggleCount]
  | succ n ih =>
    rw [toggleCount, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), add_comm]
    · rfl

private lemma forwardComp_toggle {X : Type*} (p : ℕ → Bool) (f : X → X) (n : ℕ) :
    Dynamics.forwardComp (fun k ↦ if p k then f else id) n = f^[toggleCount p n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Dynamics.forwardComp_succ, ih, toggleCount]
    cases p n
    · simp only [Bool.false_eq_true, ↓reduceIte, Function.id_comp]
    · simp only [↓reduceIte]; exact (Function.iterate_succ' f _).symm

private lemma nonautDynRefinement_toggle {X : Type*} (P : Finpartition (Set.univ : Set X))
    (p : ℕ → Bool) (f : X → X) (n : ℕ) :
    P.nonautDynRefinement (fun k ↦ if p k then f else id) (n + 1) =
      P.dynamicalRefinement f (toggleCount p n + 1) := by
  induction n with
  | zero =>
    rw [Finpartition.nonautDynRefinement_one, toggleCount, zero_add,
      Finpartition.dynamicalRefinement_one]
  | succ n ih =>
    rw [Finpartition.nonautDynRefinement_succ, ih, forwardComp_toggle, toggleCount]
    cases hp : p n
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle : P.dynamicalRefinement f (toggleCount p n + 1) ≤
          P.preimage (f^[toggleCount p n]) := by
        rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
        exact inf_le_right
      exact inf_of_le_left hle
    · simp only [↓reduceIte]
      have hadd := P.dynamicalRefinement_add f (toggleCount p n + 1) 1
      rw [Finpartition.dynamicalRefinement_one] at hadd
      exact hadd.symm

private lemma partitionEntropy_dynamicalRefinement_le_mul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) (m : ℕ) :
    partitionEntropy μ (P.dynamicalRefinement f m) ≤ (m : ℝ) * partitionEntropy μ P := by
  induction m with
  | zero => simp [Finpartition.dynamicalRefinement_zero]
  | succ m ih =>
    have hsub := hf.subadditive_partitionEntropy hP m 1
    dsimp only at hsub
    rw [Finpartition.dynamicalRefinement_one] at hsub
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact hsub.trans (add_le_add ih le_rfl)

private lemma dynamicalPartitionEntropy_le_div {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (f : X → X)
    (P : Finpartition (Set.univ : Set X)) {m : ℕ} (hm : 1 ≤ m) :
    dynamicalPartitionEntropy f μ P ≤
      partitionEntropy μ (P.dynamicalRefinement f m) / (m : ℝ) := by
  rw [dynamicalPartitionEntropy_def]
  exact csInf_le ⟨0, fun _ ⟨k, _, h⟩ ↦ h ▸ div_nonneg (partitionEntropy_nonneg _)
    (Nat.cast_nonneg k)⟩ ⟨m, hm, rfl⟩

private def gapPred (k : ℕ) : Bool :=
  decide (Nat.log 2 (k + 1) = 2 ^ Nat.log 2 (Nat.log 2 (k + 1)))

private lemma toggleCount_gapPred_upper (m : ℕ) :
    toggleCount gapPred (2 ^ (2 ^ (m + 1)) - 2) ≤ 2 ^ (2 ^ m + 1) := by
  rw [toggleCount_eq_card_filter]
  refine (Finset.card_le_card (t := Finset.range (2 ^ (2 ^ m + 1))) fun k hk ↦ ?_).trans
    (by simp)
  rw [Finset.mem_filter, Finset.mem_range] at hk
  rw [Finset.mem_range]
  have hlt_pow : k + 1 < 2 ^ (2 ^ (m + 1)) := by
    have h1 : 1 ≤ 2 ^ (2 ^ (m + 1)) := Nat.one_le_pow _ _ (by omega)
    omega
  have hlog_lt : Nat.log 2 (k + 1) < 2 ^ (m + 1) :=
    (Nat.log_lt_iff_lt_pow (by omega) (Nat.succ_ne_zero k)).mpr hlt_pow
  have hpow_eq : Nat.log 2 (k + 1) = 2 ^ Nat.log 2 (Nat.log 2 (k + 1)) :=
    of_decide_eq_true hk.2
  have hj_lt : Nat.log 2 (Nat.log 2 (k + 1)) < m + 1 := by
    rw [hpow_eq] at hlog_lt
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlog_lt
  have hlog_le : Nat.log 2 (k + 1) ≤ 2 ^ m := by
    rw [hpow_eq]
    exact Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp hj_lt)
  have hk1_lt : k + 1 < 2 ^ (2 ^ m + 1) :=
    (Nat.lt_pow_succ_log_self (by omega) (k + 1)).trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hlog_le))
  omega

private lemma toggleCount_gapPred_lower (m : ℕ) :
    2 ^ (2 ^ m) ≤ toggleCount gapPred (2 ^ (2 ^ m + 1) - 1) := by
  rw [toggleCount_eq_card_filter]
  have hsub : Finset.Ico (2 ^ (2 ^ m) - 1) (2 ^ (2 ^ m + 1) - 1) ⊆
      (Finset.range (2 ^ (2 ^ m + 1) - 1)).filter (fun k ↦ gapPred k = true) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hk.2, decide_eq_true ?_⟩
    have hlo : 2 ^ (2 ^ m) ≤ k + 1 := by
      have h1 : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_pow _ _ (by omega)
      omega
    have hhi : k + 1 < 2 ^ (2 ^ m + 1) := by
      have h1 : 1 ≤ 2 ^ (2 ^ m + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hlog : Nat.log 2 (k + 1) = 2 ^ m := Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
    rw [hlog, Nat.log_pow (by omega)]
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Nat.card_Ico, pow_succ]
  have h1 : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_pow _ _ (by omega)
  omega

private lemma tendsto_toggleCount_gapPred : Tendsto (toggleCount gapPred) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨2 ^ (2 ^ N + 1) - 1, fun n hn ↦ ?_⟩
  have hN : N ≤ 2 ^ (2 ^ N) :=
    (Nat.lt_pow_self (by omega : 1 < 2)).le.trans (Nat.lt_pow_self (by omega : 1 < 2)).le
  exact hN.trans ((toggleCount_gapPred_lower N).trans (toggleCount_mono gapPred hn))

private lemma tendsto_gapSeq_atTop : Tendsto (fun m : ℕ ↦ 2 ^ (2 ^ (m + 1)) - 2) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ ?_⟩
  have h1 : m + 2 ≤ 2 ^ (m + 1) := by
    have hlt := Nat.lt_pow_self (n := m + 1) (by omega : 1 < 2)
    omega
  have h2 : N + 2 ≤ 2 ^ (2 ^ (m + 1)) :=
    (Nat.add_le_add_right hm 2).trans (h1.trans (Nat.lt_pow_self (by omega : 1 < 2)).le)
  omega

private lemma tendsto_gapLowSeq_atTop : Tendsto (fun m : ℕ ↦ 2 ^ (2 ^ m + 1) - 2) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ ?_⟩
  have h1 : m + 2 ≤ 2 ^ m + 1 := by
    have hlt := Nat.lt_pow_self (n := m) (by omega : 1 < 2)
    omega
  have h2 : N + 2 ≤ 2 ^ (2 ^ m + 1) :=
    (Nat.add_le_add_right hm 2).trans (h1.trans (Nat.lt_pow_self (by omega : 1 < 2)).le)
  omega

private lemma gapPred_upper_ratio_le (m : ℕ) :
    ((toggleCount gapPred (2 ^ (2 ^ (m + 1)) - 2) : ℝ) + 1) /
      (((2 ^ (2 ^ (m + 1)) - 2 : ℕ) : ℝ) + 1) ≤ 8 / (2 : ℝ) ^ (2 ^ m) := by
  have h2m : 4 ≤ 2 ^ (2 ^ (m + 1)) := by
    calc 4 = 2 ^ (2 ^ 1) := by norm_num
      _ ≤ 2 ^ (2 ^ (m + 1)) := Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 1 m))
  have hseq_ge : (2 : ℝ) ^ (2 ^ (m + 1)) / 2 ≤ ((2 ^ (2 ^ (m + 1)) - 2 : ℕ) : ℝ) + 1 := by
    have hsub_cast : ((2 ^ (2 ^ (m + 1)) - 2 : ℕ) : ℝ) + 1 = (2 ^ (2 ^ (m + 1)) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hsub_cast]
    have h2r : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (m + 1)) := by exact_mod_cast h2m
    linarith
  have hnum_le : (toggleCount gapPred (2 ^ (2 ^ (m + 1)) - 2) : ℝ) + 1 ≤
      2 * ((2 : ℝ) ^ (2 ^ m) + 1) := by
    have hup : (toggleCount gapPred (2 ^ (2 ^ (m + 1)) - 2) : ℝ) ≤ (2 : ℝ) ^ (2 ^ m) * 2 := by
      exact_mod_cast (toggleCount_gapPred_upper m).trans_eq (pow_succ _ _)
    linarith
  have hpow_sq : (2 : ℝ) ^ (2 ^ (m + 1)) = (2 : ℝ) ^ (2 ^ m) * (2 : ℝ) ^ (2 ^ m) := by
    rw [← pow_add, ← two_mul, pow_succ']
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ m) := by
    exact_mod_cast Nat.one_le_pow (2 ^ m) 2 (by omega)
  have hhalf_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (m + 1)) / 2 := by positivity
  calc ((toggleCount gapPred (2 ^ (2 ^ (m + 1)) - 2) : ℝ) + 1) /
        (((2 ^ (2 ^ (m + 1)) - 2 : ℕ) : ℝ) + 1)
      ≤ (2 * ((2 : ℝ) ^ (2 ^ m) + 1)) / ((2 : ℝ) ^ (2 ^ (m + 1)) / 2) :=
        div_le_div₀ (by positivity) hnum_le hhalf_pos hseq_ge
    _ = 4 * (((2 : ℝ) ^ (2 ^ m) + 1) / ((2 : ℝ) ^ (2 ^ m) * (2 : ℝ) ^ (2 ^ m))) := by
        rw [hpow_sq]; ring
    _ ≤ 4 * ((2 * (2 : ℝ) ^ (2 ^ m)) / ((2 : ℝ) ^ (2 ^ m) * (2 : ℝ) ^ (2 ^ m))) := by
        gcongr; linarith
    _ = 8 / (2 : ℝ) ^ (2 ^ m) := by
        have hne : (2 : ℝ) ^ (2 ^ m) ≠ 0 := by positivity
        field_simp; norm_num

private lemma tendsto_gapPred_upper_ratio :
    Tendsto (fun m : ℕ ↦ ((toggleCount gapPred (2 ^ (2 ^ (m + 1)) - 2) : ℝ) + 1) /
      (((2 ^ (2 ^ (m + 1)) - 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
  have ht8 : Tendsto (fun m : ℕ ↦ (8 : ℝ) / (2 : ℝ) ^ (2 ^ m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < 2)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht8
    (fun _ ↦ by positivity) gapPred_upper_ratio_le

private lemma gapPred_lower_ratio_ge (m : ℕ) :
    (1 / 2 : ℝ) ≤ ((toggleCount gapPred (2 ^ (2 ^ m + 1) - 2) : ℝ) + 1) /
      (((2 ^ (2 ^ m + 1) - 2 : ℕ) : ℝ) + 1) := by
  have h4 : 4 ≤ 2 ^ (2 ^ m + 1) := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    calc 4 = 2 ^ (1 + 1) := by norm_num
      _ ≤ 2 ^ (2 ^ m + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ h1)
  have hsucc : 2 ^ (2 ^ m + 1) - 2 + 1 = 2 ^ (2 ^ m + 1) - 1 := by omega
  have htc : 2 ^ (2 ^ m) ≤ toggleCount gapPred (2 ^ (2 ^ m + 1) - 2) + 1 := by
    have hstep : toggleCount gapPred (2 ^ (2 ^ m + 1) - 2 + 1) ≤
        toggleCount gapPred (2 ^ (2 ^ m + 1) - 2) + 1 := by
      dsimp only [toggleCount]; split_ifs <;> omega
    rw [hsucc] at hstep
    exact (toggleCount_gapPred_lower m).trans hstep
  have hnum : (2 : ℝ) ^ (2 ^ m) ≤ (toggleCount gapPred (2 ^ (2 ^ m + 1) - 2) : ℝ) + 1 := by
    exact_mod_cast htc
  have hden : ((2 ^ (2 ^ m + 1) - 2 : ℕ) : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ (2 ^ m) := by
    have hcast : ((2 ^ (2 ^ m + 1) - 2 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (2 ^ m + 1) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hcast, pow_succ']
    linarith
  have hden_pos : (0 : ℝ) < ((2 ^ (2 ^ m + 1) - 2 : ℕ) : ℝ) + 1 := by positivity
  calc (1 / 2 : ℝ) = (2 : ℝ) ^ (2 ^ m) / (2 * (2 : ℝ) ^ (2 ^ m)) := by
        have hne : (2 : ℝ) ^ (2 ^ m) ≠ 0 := by positivity
        field_simp
    _ ≤ ((toggleCount gapPred (2 ^ (2 ^ m + 1) - 2) : ℝ) + 1) /
          (((2 ^ (2 ^ m + 1) - 2 : ℕ) : ℝ) + 1) :=
        div_le_div₀ (by positivity) hnum hden_pos hden

/-- Separation witness: on `ℕ → Bool` with the fair Bernoulli product measure, there exists a
non-constant measure-preserving sequence `T : ℕ → (ℕ → Bool) → (ℕ → Bool)` whose non-autonomous
lower entropy vanishes while its non-autonomous metric entropy is strictly positive and finite. -/
theorem exists_nontrivial_nonautLowerEntropy_lt_nonautMetricEntropy :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (T : ℕ → X → X),
      (∀ n, MeasurePreserving (T n) μ μ) ∧
      nonautLowerEntropy T μ = 0 ∧
      nonautLowerEntropy T μ < nonautMetricEntropy T μ ∧
      nonautMetricEntropy T μ < ⊤ := by
  let μ₂ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)
  let T : ℕ → (ℕ → Bool) → (ℕ → Bool) := fun n ↦ if gapPred n then shift Bool else id
  have hshift : MeasurePreserving (shift Bool) μ₂ μ₂ :=
    measurePreserving_shift_infinitePi (uniformOn (Set.univ : Set Bool))
  have hmp : ∀ n, MeasurePreserving (T n) μ₂ μ₂ := fun n ↦ by
    dsimp only [T]; cases gapPred n <;> [exact MeasurePreserving.id μ₂; exact hshift]
  have hlow : nonautLowerEntropy T μ₂ = 0 := by
    rw [nonautLowerEntropy_def]
    refine le_antisymm (iSup₂_le fun Q hQ ↦ ?_) bot_le
    let seq : ℕ → ℕ := fun m ↦ 2 ^ (2 ^ (m + 1)) - 2
    let u : ℕ → ℝ≥0∞ := fun n ↦
      ENNReal.ofReal (partitionEntropy μ₂ (Q.nonautDynRefinement T (n + 1)) / ((n : ℝ) + 1))
    have hu_seq : Tendsto (fun m ↦ u (seq m)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal
          (((toggleCount gapPred (seq m) : ℝ) + 1) / ((seq m : ℝ) + 1) * partitionEntropy μ₂ Q))
          atTop (𝓝 0) := by
        have ht := tendsto_gapPred_upper_ratio.mul_const (partitionEntropy μ₂ Q)
        rw [zero_mul] at ht
        exact ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le)
        fun m ↦ ENNReal.ofReal_le_ofReal ?_
      rw [show Q.nonautDynRefinement T (seq m + 1) =
          Q.dynamicalRefinement (shift Bool) (toggleCount gapPred (seq m) + 1) from
        nonautDynRefinement_toggle Q gapPred (shift Bool) (seq m)]
      refine (div_le_div_of_nonneg_right
        (partitionEntropy_dynamicalRefinement_le_mul hshift hQ _) (by positivity)).trans_eq ?_
      push_cast; ring
    change Filter.liminf u atTop ≤ 0
    by_contra hlt
    push Not at hlt
    let ε : ℝ≥0∞ := min 1 (Filter.liminf u atTop / 2)
    have hε_pos : 0 < ε := lt_min one_pos (ENNReal.half_pos hlt.ne')
    have hε_lt : ε < Filter.liminf u atTop := by
      rcases eq_or_ne (Filter.liminf u atTop) ⊤ with htop | hntop
      · rw [htop]; exact (min_le_left _ _).trans_lt ENNReal.one_lt_top
      · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self hlt.ne' hntop)
    have hev : ∀ᶠ m in atTop, u (seq m) ≤ ε :=
      (hu_seq.eventually (Iio_mem_nhds hε_pos)).mono fun _ hm ↦ hm.le
    have hfreq : ∃ᶠ n in atTop, u n ≤ ε := Filter.frequently_atTop.mpr fun N ↦ by
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp (tendsto_gapSeq_atTop.eventually_ge_atTop N)
      exact ⟨seq (max M₁ M₂), hM₂ _ (le_max_right _ _), hM₁ _ (le_max_left _ _)⟩
    exact absurd (Filter.liminf_le_of_frequently_le' hfreq) (not_le_of_gt hε_lt)
  have hhigh_lt : nonautMetricEntropy T μ₂ < ⊤ := by
    have hle_ks : nonautMetricEntropy T μ₂ ≤ kolmogorovSinaiEntropy (shift Bool) μ₂ := by
      rw [nonautMetricEntropy_def, kolmogorovSinaiEntropy_def]
      refine iSup₂_mono fun Q hQ ↦ ?_
      let v : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal
        (partitionEntropy μ₂ (Q.dynamicalRefinement (shift Bool) (toggleCount gapPred n + 1)) /
          ((toggleCount gapPred n : ℝ) + 1))
      have hv_lim :
          Tendsto v atTop (𝓝 (ENNReal.ofReal (dynamicalPartitionEntropy (shift Bool) μ₂ Q))) := by
        have ht1 : Tendsto (fun m : ℕ ↦
            partitionEntropy μ₂ (Q.dynamicalRefinement (shift Bool) m) / (m : ℝ))
            atTop (𝓝 (dynamicalPartitionEntropy (shift Bool) μ₂ Q)) :=
          hshift.tendsto_partitionEntropy_div hQ
        have ht2 : Tendsto (fun n : ℕ ↦ toggleCount gapPred n + 1) atTop atTop :=
          tendsto_atTop_mono (fun n ↦ Nat.le_succ _) tendsto_toggleCount_gapPred
        exact (ENNReal.continuous_ofReal.tendsto _).comp ((ht1.comp ht2).congr fun n ↦ by
          dsimp only [Function.comp_apply]; push_cast; rfl)
      have hle_v (n : ℕ) : ENNReal.ofReal
          (partitionEntropy μ₂ (Q.nonautDynRefinement T (n + 1)) / ((n : ℝ) + 1)) ≤ v n := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [nonautDynRefinement_toggle]
        exact div_le_div_of_nonneg_left (partitionEntropy_nonneg _) (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (toggleCount_le gapPred n))
      exact (Filter.limsup_le_limsup (Eventually.of_forall hle_v)).trans_eq hv_lim.limsup_eq
    refine hle_ks.trans_lt ?_
    rw [kolmogorovSinaiEntropy_shift_bool_uniform]
    exact ENNReal.ofReal_lt_top
  have hhigh_pos : 0 < nonautMetricEntropy T μ₂ := by
    have hks_pos := kolmogorovSinaiEntropy_shift_bool_uniform_pos
    rw [kolmogorovSinaiEntropy_def] at hks_pos
    have hex : ∃ P : Finpartition (Set.univ : Set (ℕ → Bool)),
        (∀ A ∈ P.parts, MeasurableSet A) ∧
        0 < ENNReal.ofReal (dynamicalPartitionEntropy (shift Bool) μ₂ P) := by
      by_contra hnone
      push Not at hnone
      have h0 : (⨆ (P : Finpartition (Set.univ : Set (ℕ → Bool)))
          (_ : ∀ A ∈ P.parts, MeasurableSet A),
          ENNReal.ofReal (dynamicalPartitionEntropy (shift Bool) μ₂ P)) ≤ 0 :=
        iSup₂_le fun P hP ↦ hnone P hP
      exact absurd hks_pos (not_lt_of_ge h0)
    obtain ⟨P, hP, hP_pos⟩ := hex
    have hP_real_pos : 0 < dynamicalPartitionEntropy (shift Bool) μ₂ P :=
      ENNReal.ofReal_pos.mp hP_pos
    let seq' : ℕ → ℕ := fun m ↦ 2 ^ (2 ^ m + 1) - 2
    let u : ℕ → ℝ≥0∞ := fun n ↦
      ENNReal.ofReal (partitionEntropy μ₂ (P.nonautDynRefinement T (n + 1)) / ((n : ℝ) + 1))
    have hfreq : ∃ᶠ n in atTop,
        ENNReal.ofReal ((1 / 2 : ℝ) * dynamicalPartitionEntropy (shift Bool) μ₂ P) ≤ u n :=
      Filter.frequently_atTop.mpr fun N ↦ by
        obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (tendsto_gapLowSeq_atTop.eventually_ge_atTop N)
        refine ⟨seq' m, hm m le_rfl, ENNReal.ofReal_le_ofReal ?_⟩
        rw [nonautDynRefinement_toggle]
        have hdyn := dynamicalPartitionEntropy_le_div (μ := μ₂) (shift Bool) P
          (Nat.le_add_left 1 (toggleCount gapPred (seq' m)))
        have hmul := mul_le_mul_of_nonneg_left hdyn
          (show (0 : ℝ) ≤ ((toggleCount gapPred (seq' m) : ℝ) + 1) / ((seq' m : ℝ) + 1) by
            positivity)
        have hrhs : (((toggleCount gapPred (seq' m) : ℝ) + 1) / ((seq' m : ℝ) + 1)) *
            (partitionEntropy μ₂ (P.dynamicalRefinement (shift Bool)
              (toggleCount gapPred (seq' m) + 1)) /
              ((toggleCount gapPred (seq' m) + 1 : ℕ) : ℝ)) =
            partitionEntropy μ₂ (P.dynamicalRefinement (shift Bool)
              (toggleCount gapPred (seq' m) + 1)) / ((seq' m : ℝ) + 1) := by
          push_cast; field_simp
        rw [hrhs] at hmul
        refine le_trans ?_ hmul
        exact mul_le_mul_of_nonneg_right (gapPred_lower_ratio_ge m) hP_real_pos.le
    have hle_part :
        ENNReal.ofReal ((1 / 2 : ℝ) * dynamicalPartitionEntropy (shift Bool) μ₂ P) ≤
          nonautPartitionMetricEntropy T μ₂ P := by
      rw [nonautPartitionMetricEntropy_def]
      exact Filter.le_limsup_of_frequently_le hfreq
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hP_real_pos))
      (hle_part.trans (le_nonautMetricEntropy T μ₂ hP))
  refine ⟨ℕ → Bool, inferInstance, ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦
    Bool.false_ne_true (congrFun h 0)⟩, μ₂, inferInstance, T, hmp, hlow, hlow ▸ hhigh_pos, hhigh_lt⟩

end Witnesses

end MeasureTheory
