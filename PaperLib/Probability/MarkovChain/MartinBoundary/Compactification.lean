module

public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Martin Compactification and Martin Boundary of Countable Markov Chains

Construction of the **Martin compactification** $\overline{V}^M$ and **Martin boundary**
$\partial_M V$ of a countable Markov chain `(P : V → V → ℝ)` with reference state `o : V`, via
closure of the clamped Martin embedding inside the compact metrizable product space
`OnePoint (DiscreteState V) × ∀ u : V, Set.Icc (0 : ℝ) (martinBound P o u)`.

Because `martinKernel P o u v` is clamped into `[0, martinBound P o u]`, `MartinCompactification`
and `MartinBoundary` take **no** proof arguments (`IsStochasticMatrix`, `IsTransientChain`,
`IsReachableFrom`) and **no** `[TopologicalSpace V]` on `V`. Under `IsStochasticMatrix P`,
`IsTransientChain P`, and `IsReachableFrom P o` (or `0 < visitProb P o u`),
`martinKernel_le_martinBound` ensures the clamp is the identity.

## Main declarations

* `DiscreteState`, `martinEmbed`, `injective_martinEmbed`: discrete copy of `V` giving a
  second-countable compact Hausdorff `OnePoint (DiscreteState V)` and clamped product embedding.
* `MartinCompactification`, `toMartinCompactification`: closure of `Set.range (martinEmbed P o)`
  with `CompactSpace`, `T2Space`, `SecondCountableTopology`, `MetrizableSpace`, `PolishSpace`,
  Borel `MeasurableSpace`, `BorelSpace` (plus automatic `FirstCountableTopology`,
  `SeqCompactSpace`); `toMartinCompactification` is injective, measurable, open-range, isolated at
  every point, and dense (`injective_toMartinCompactification`,
  `denseRange_toMartinCompactification`, `isOpen_singleton_toMartinCompactification`,
  `isOpen_range_toMartinCompactification`, `nhds_toMartinCompactification`,
  `measurable_toMartinCompactification`).
* `martinBoundarySet`, `MartinBoundary`, `MartinBoundary.toCompactification`: closed complement
  `(Set.range (toMartinCompactification P o))ᶜ` (`{z | z.toOnePoint = .infty}`), with matching
  compact Polish Borel instances, `isClosedEmbedding_toCompactification`,
  `continuous_toCompactification`, and `measurable_toCompactification`.
* `martinKernelCompact`, `martinKernelBoundary`: continuous, measurable extensions of `martinKernel`
  with `_nonneg`, `_le_martinBound`, `_toMartinCompactification`, and `_root` (`= 1`).
* Extensionality & convergence: `MartinBoundary.ext_martinKernel`,
  `MartinBoundary.eq_iff_forall_martinKernelBoundary`, `tendsto_martinCompactification_iff`,
  `tendsto_martinBoundary_iff`, `tendsto_toMartinCompactification_iff`,
  `tendsto_toMartinCompactification_interior_iff`,
  `tendsto_toMartinCompactification_toCompactification_iff`,
  `exists_seq_tendsto_martinCompactification`, `exists_seq_tendsto_toCompactification`,
  `exists_subseq_tendsto_martinBoundary`, `isEmpty_martinBoundary_of_finite`,
  `nonempty_martinBoundary_of_infinite`, `nonempty_martinBoundary_iff_infinite`.
* Superharmonicity & harmonicity: `summable_mul_martinKernelBoundary`,
  `tsum_mul_martinKernelBoundary_le`, `isMatrixHarmonic_martinKernelBoundary`,
  `isHarmonic_ofReal_martinKernelBoundary`.
* Witnesses: `martinKernelBoundary_rightShiftMatrix`, `nonempty_martinBoundary_rightShiftMatrix`,
  `subsingleton_martinBoundary_rightShiftMatrix`, `existsUnique_martinBoundary_rightShiftMatrix`,
  `isEmpty_martinBoundary_boolFlipMatrix`, `martinKernelCompact_rightShiftMatrix_one_zero`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace ProbabilityTheory.Kernel

private lemma polishSpace_of_compact_t2_secondCountable (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] : PolishSpace X := by
  let _ := TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  let m : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hc : @CompleteSpace X m.toUniformSpace := by let _ := m; exact inferInstance
  have _ : TopologicalSpace.IsCompletelyMetrizableSpace X := ⟨⟨m, rfl, hc⟩⟩
  exact ⟨⟩

private lemma eventually_ne_of_tendsto_cofinite {V : Type*} {v : ℕ → V}
    (hv : Tendsto v atTop cofinite) (u : V) : ∀ᶠ n in atTop, u ≠ v n := by
  have hfin : ({u}ᶜ : Set V) ∈ cofinite := by
    rw [mem_cofinite, compl_compl]; exact Set.finite_singleton u
  exact (hv.eventually hfin).mono fun n hn h ↦ hn h.symm

/-! ### 1. Discrete copy and one-point compactification -/

section DiscreteCopy

variable (V : Type*)

/-- Discrete copy of a type `V`, equipped unconditionally with the discrete topology (`⊥`) so
that `OnePoint (DiscreteState V)` requires no `[TopologicalSpace V]` typeclass on `V`. -/
@[ext]
structure DiscreteState where
  /-- Underlying element of `V`. -/
  val : V

variable {V}

@[simp, grind =] theorem DiscreteState.mk_val (x : DiscreteState V) :
    DiscreteState.mk x.val = x := rfl

/-- Equivalence between `DiscreteState V` and `V`. -/
def DiscreteState.equiv (V : Type*) : DiscreteState V ≃ V where
  toFun := DiscreteState.val
  invFun := DiscreteState.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem DiscreteState.equiv_apply (x : DiscreteState V) :
    DiscreteState.equiv V x = x.val := rfl

@[simp, grind =] theorem DiscreteState.equiv_symm_apply (v : V) :
    (DiscreteState.equiv V).symm v = ⟨v⟩ := rfl

/-- Discrete topology `⊥` on `DiscreteState V`. -/
instance instTopologicalSpaceDiscreteState : TopologicalSpace (DiscreteState V) := ⊥

/-- `DiscreteState V` always carries the discrete topology. -/
instance instDiscreteTopologyDiscreteState : DiscreteTopology (DiscreteState V) := ⟨rfl⟩

/-- `DiscreteState V` is countable whenever `V` is countable. -/
instance instCountableDiscreteState [Countable V] : Countable (DiscreteState V) :=
  (DiscreteState.equiv V).injective.countable

/-- `DiscreteState V` is finite whenever `V` is finite. -/
instance instFiniteDiscreteState [Finite V] : Finite (DiscreteState V) :=
  Finite.of_equiv V (DiscreteState.equiv V).symm

/-- For a countable type `V`, `OnePoint (DiscreteState V)` is second-countable: singletons
`{some x}` and complements of finite images `(some '' s)ᶜ` form a countable topological basis. -/
instance instSecondCountableTopologyOnePointDiscreteState [Countable V] :
    SecondCountableTopology (OnePoint (DiscreteState V)) := by
  classical
  let B : Set (Set (OnePoint (DiscreteState V))) :=
    (Set.range fun x : DiscreteState V ↦ ({(x : OnePoint (DiscreteState V))} : Set _)) ∪
    (Set.range fun s : Finset (DiscreteState V) ↦
      (((↑) : DiscreteState V → OnePoint (DiscreteState V)) '' (s : Set _))ᶜ)
  have hB_count : B.Countable := (Set.countable_range _).union (Set.countable_range _)
  have hB_open : ∀ U ∈ B, IsOpen U := by
    rintro U (⟨x, rfl⟩ | ⟨s, rfl⟩)
    · dsimp only; rw [← Set.image_singleton]
      exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)
    · exact OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_discrete _, s.finite_toSet.isCompact⟩
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hB_open fun p U hp hU ↦ ?_
    induction p using OnePoint.rec with
    | infty =>
      have hfin : ((((↑) : DiscreteState V → OnePoint (DiscreteState V)) ⁻¹' U)ᶜ).Finite :=
        ((OnePoint.isOpen_iff_of_mem hp).mp hU).2.finite_of_discrete
      refine ⟨(((↑) : DiscreteState V → OnePoint (DiscreteState V)) '' (hfin.toFinset : Set _))ᶜ,
        Or.inr ⟨hfin.toFinset, rfl⟩, by simp, fun q hq ↦ ?_⟩
      induction q using OnePoint.rec with
      | infty => exact hp
      | coe x => by_contra hxU; exact hq ⟨x, (hfin.mem_toFinset).mpr hxU, rfl⟩
    | coe x =>
      exact ⟨{(x : OnePoint (DiscreteState V))}, Or.inl ⟨x, rfl⟩, rfl,
        Set.singleton_subset_iff.mpr hp⟩
  exact ⟨⟨B, hB_count, hB_basis.eq_generateFrom⟩⟩

private lemma tendsto_onePoint_infty_iff_cofinite {α : Type*} {l : Filter α} {v : α → V} :
    Tendsto (fun a ↦ (OnePoint.some ⟨v a⟩ : OnePoint (DiscreteState V))) l (𝓝 OnePoint.infty) ↔
      Tendsto v l cofinite := by
  have hcomp : coclosedCompact (DiscreteState V) = cofinite := by
    ext s; rw [mem_coclosedCompact_iff, mem_cofinite, (isClosed_discrete _).closure_eq]
    exact ⟨fun h ↦ h.finite_of_discrete, fun h ↦ h.isCompact⟩
  have heq : Tendsto (fun a ↦ (OnePoint.some ⟨v a⟩ : OnePoint (DiscreteState V))) l
      (𝓝 OnePoint.infty) ↔
      Tendsto (fun a ↦ (⟨v a⟩ : DiscreteState V)) l (coclosedCompact (DiscreteState V)) := by
    rw [← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]; rfl
  rw [heq, hcomp]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · have hfin : (DiscreteState.val ⁻¹' s : Set (DiscreteState V))ᶜ.Finite := by
      rw [← Set.preimage_compl]; exact hs.preimage (DiscreteState.equiv V).injective.injOn
    simpa [Set.preimage_preimage] using h hfin
  · have hfin : (DiscreteState.mk ⁻¹' s : Set V)ᶜ.Finite := by
      rw [← Set.preimage_compl]; exact hs.preimage (DiscreteState.equiv V).symm.injective.injOn
    exact h hfin

private lemma isOpen_singleton_onePoint_some (v : V) :
    IsOpen ({(OnePoint.some ⟨v⟩ : OnePoint (DiscreteState V))} : Set _) := by
  rw [← Set.image_singleton]; exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)

end DiscreteCopy

/-! ### 2. Ambient embedding and Martin compactification -/

section MartinTheory

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Clamped Martin embedding of a state `v : V` into the compact metrizable product space
`OnePoint (DiscreteState V) × ∀ u : V, Set.Icc (0 : ℝ) (martinBound P o u)`. -/
noncomputable def martinEmbed (P : V → V → ℝ) (o : V) (v : V) :
    OnePoint (DiscreteState V) × ∀ u : V, Set.Icc (0 : ℝ) (martinBound P o u) :=
  (OnePoint.some ⟨v⟩, fun u ↦
    ⟨min (martinKernel P o u v) (martinBound P o u),
      le_min (martinKernel_nonneg P o u v) (martinBound_nonneg P o u), min_le_right _ _⟩)

theorem martinEmbed_def (P : V → V → ℝ) (o : V) (v : V) :
    martinEmbed P o v = (OnePoint.some ⟨v⟩, fun u ↦
      ⟨min (martinKernel P o u v) (martinBound P o u),
        le_min (martinKernel_nonneg P o u v) (martinBound_nonneg P o u),
        min_le_right _ _⟩) := rfl

@[simp, grind =] theorem martinEmbed_fst (P : V → V → ℝ) (o : V) (v : V) :
    (martinEmbed P o v).1 = OnePoint.some ⟨v⟩ := rfl

@[simp, grind =] theorem martinEmbed_snd_val (P : V → V → ℝ) (o u v : V) :
    ((martinEmbed P o v).2 u : ℝ) = min (martinKernel P o u v) (martinBound P o u) := rfl

/-- `martinEmbed P o` is injective because its first coordinate records `v`. -/
theorem injective_martinEmbed (P : V → V → ℝ) (o : V) : Function.Injective (martinEmbed P o) :=
  fun _ _ huv ↦ congrArg DiscreteState.val (OnePoint.coe_injective (congrArg Prod.fst huv))

/-- The **Martin compactification** of a countable state space `V` with respect to `P : V → V → ℝ`
and reference state `o : V`, defined as the closure of `Set.range (martinEmbed P o)` inside
`OnePoint (DiscreteState V) × ∀ u : V, Set.Icc (0 : ℝ) (martinBound P o u)`. -/
def MartinCompactification (P : V → V → ℝ) (o : V) : Type _ :=
  ↥(closure (Set.range (martinEmbed P o)))

namespace MartinCompactification

/-- Underlying ambient point of `z : MartinCompactification P o`. -/
def val {P : V → V → ℝ} {o : V} (z : MartinCompactification P o) :
    OnePoint (DiscreteState V) × ∀ u : V, Set.Icc (0 : ℝ) (martinBound P o u) := Subtype.val z

/-- First coordinate of `z : MartinCompactification P o` in `OnePoint (DiscreteState V)`. -/
def toOnePoint {P : V → V → ℝ} {o : V} (z : MartinCompactification P o) :
    OnePoint (DiscreteState V) := z.val.1

theorem val_mem_closure {P : V → V → ℝ} {o : V} (z : MartinCompactification P o) :
    z.val ∈ closure (Set.range (martinEmbed P o)) := Subtype.property z

theorem val_injective {P : V → V → ℝ} {o : V} :
    Function.Injective (MartinCompactification.val (P := P) (o := o)) := Subtype.val_injective

/-- Induced subspace topology on `MartinCompactification P o`. -/
instance instTopologicalSpace (P : V → V → ℝ) (o : V) :
    TopologicalSpace (MartinCompactification P o) :=
  inferInstanceAs (TopologicalSpace ↥(closure (Set.range (martinEmbed P o))))

/-- `MartinCompactification P o` is compact (closed subset of a compact Tychonoff product). -/
instance instCompactSpace (P : V → V → ℝ) (o : V) : CompactSpace (MartinCompactification P o) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- `MartinCompactification P o` is Hausdorff (`T2Space`). -/
instance instT2Space (P : V → V → ℝ) (o : V) : T2Space (MartinCompactification P o) :=
  inferInstanceAs (T2Space ↥(closure (Set.range (martinEmbed P o))))

/-- `MartinCompactification P o` is second-countable (hence first-countable and separable). -/
instance instSecondCountableTopology (P : V → V → ℝ) (o : V) :
    SecondCountableTopology (MartinCompactification P o) :=
  inferInstanceAs (SecondCountableTopology ↥(closure (Set.range (martinEmbed P o))))

/-- `MartinCompactification P o` is Polish (compact Hausdorff second-countable). -/
instance instPolishSpace (P : V → V → ℝ) (o : V) : PolishSpace (MartinCompactification P o) :=
  polishSpace_of_compact_t2_secondCountable (MartinCompactification P o)

/-- `MartinCompactification P o` is metrizable (by Urysohn metrization). -/
instance instMetrizableSpace (P : V → V → ℝ) (o : V) :
    TopologicalSpace.MetrizableSpace (MartinCompactification P o) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable (MartinCompactification P o)

/-- Borel `σ`-algebra on `MartinCompactification P o`. -/
instance instMeasurableSpace (P : V → V → ℝ) (o : V) :
    MeasurableSpace (MartinCompactification P o) := borel (MartinCompactification P o)

/-- `MartinCompactification P o` is a `BorelSpace`. -/
instance instBorelSpace (P : V → V → ℝ) (o : V) : BorelSpace (MartinCompactification P o) := ⟨rfl⟩

/-- `MartinCompactification.val` is a closed embedding into the ambient product space. -/
theorem isClosedEmbedding_val (P : V → V → ℝ) (o : V) :
    IsClosedEmbedding (MartinCompactification.val (P := P) (o := o)) :=
  isClosed_closure.isClosedEmbedding_subtypeVal

/-- `MartinCompactification.val` is continuous. -/
theorem continuous_val (P : V → V → ℝ) (o : V) :
    Continuous (MartinCompactification.val (P := P) (o := o)) :=
  (isClosedEmbedding_val P o).continuous

/-- `MartinCompactification.toOnePoint` is continuous. -/
theorem continuous_toOnePoint (P : V → V → ℝ) (o : V) :
    Continuous (MartinCompactification.toOnePoint (P := P) (o := o)) :=
  continuous_fst.comp (continuous_val P o)

end MartinCompactification

/-- Canonical embedding of the state space `V` into `MartinCompactification P o`. -/
noncomputable def toMartinCompactification (P : V → V → ℝ) (o : V) (v : V) :
    MartinCompactification P o :=
  ⟨martinEmbed P o v, subset_closure ⟨v, rfl⟩⟩

theorem toMartinCompactification_def (P : V → V → ℝ) (o : V) (v : V) :
    toMartinCompactification P o v = ⟨martinEmbed P o v, subset_closure ⟨v, rfl⟩⟩ := rfl

@[simp, grind =] theorem toMartinCompactification_val (P : V → V → ℝ) (o : V) (v : V) :
    (toMartinCompactification P o v).val = martinEmbed P o v := rfl

@[simp, grind =] theorem toOnePoint_toMartinCompactification (P : V → V → ℝ) (o : V) (v : V) :
    (toMartinCompactification P o v).toOnePoint = OnePoint.some ⟨v⟩ := rfl

/-- `toMartinCompactification P o` is injective. -/
theorem injective_toMartinCompactification (P : V → V → ℝ) (o : V) :
    Function.Injective (toMartinCompactification P o) := fun _ _ h ↦
  injective_martinEmbed P o (congrArg MartinCompactification.val h)

@[simp, grind =] theorem toMartinCompactification_eq_iff {P : V → V → ℝ} {o : V} {u v : V} :
    toMartinCompactification P o u = toMartinCompactification P o v ↔ u = v :=
  (injective_toMartinCompactification P o).eq_iff

/-- `toMartinCompactification P o` is measurable on the countable measurable space `V`. -/
theorem measurable_toMartinCompactification (P : V → V → ℝ) (o : V) :
    Measurable (toMartinCompactification P o) :=
  measurable_of_countable _

/-- `toMartinCompactification P o` has dense range in `MartinCompactification P o`. -/
theorem denseRange_toMartinCompactification (P : V → V → ℝ) (o : V) :
    DenseRange (toMartinCompactification P o) := by
  intro z; rw [mem_closure_iff]; intro U hU hzU
  rw [(MartinCompactification.isClosedEmbedding_val P o).isInducing.isOpen_iff] at hU
  obtain ⟨W, hW_open, rfl⟩ := hU
  obtain ⟨_, hwW, v, rfl⟩ := mem_closure_iff.mp z.val_mem_closure W hW_open hzU
  exact ⟨toMartinCompactification P o v, hwW, v, rfl⟩

/-- Every point of `MartinCompactification P o` whose first coordinate is `OnePoint.some ⟨v⟩`
must coincide with `toMartinCompactification P o v`. -/
theorem toOnePoint_eq_some_iff {P : V → V → ℝ} {o : V} {z : MartinCompactification P o} {v : V} :
    z.toOnePoint = OnePoint.some ⟨v⟩ ↔ z = toMartinCompactification P o v := by
  refine ⟨fun hz ↦ ?_, by rintro rfl; rfl⟩
  apply MartinCompactification.val_injective
  have hU_open : IsOpen ((Prod.fst ⁻¹' {OnePoint.some ⟨v⟩}) :
      Set (OnePoint (DiscreteState V) × ∀ u : V, Set.Icc (0 : ℝ) (martinBound P o u))) :=
    (isOpen_singleton_onePoint_some v).preimage continuous_fst
  by_contra hne
  obtain ⟨W, V', hW_open, _, hzW, hvV', hdisj⟩ := t2_separation hne
  obtain ⟨_, ⟨hyW, hy1⟩, w, rfl⟩ :=
    mem_closure_iff.mp z.val_mem_closure _ (hW_open.inter hU_open) ⟨hzW, hz⟩
  have hvw : w = v := congrArg DiscreteState.val (OnePoint.coe_injective hy1)
  subst hvw; exact Set.disjoint_left.mp hdisj hyW hvV'

/-- A point `z : MartinCompactification P o` lies in `Set.range (toMartinCompactification P o)`
if and only if its first coordinate is not `OnePoint.infty`. -/
theorem mem_range_toMartinCompactification_iff {P : V → V → ℝ} {o : V}
    {z : MartinCompactification P o} :
    z ∈ Set.range (toMartinCompactification P o) ↔ z.toOnePoint ≠ OnePoint.infty := by
  refine ⟨by rintro ⟨v, rfl⟩; exact OnePoint.coe_ne_infty (⟨v⟩ : DiscreteState V), fun hne ↦ ?_⟩
  obtain ⟨⟨v⟩, hv⟩ := OnePoint.ne_infty_iff_exists.mp hne
  exact ⟨v, (toOnePoint_eq_some_iff.mp hv.symm).symm⟩

/-- Every singleton `{toMartinCompactification P o v}` is open (isolated) in
`MartinCompactification P o`. -/
theorem isOpen_singleton_toMartinCompactification (P : V → V → ℝ) (o v : V) :
    IsOpen ({toMartinCompactification P o v} : Set (MartinCompactification P o)) := by
  have hpre : ({toMartinCompactification P o v} : Set (MartinCompactification P o)) =
      MartinCompactification.toOnePoint ⁻¹' {OnePoint.some ⟨v⟩} := by
    ext z; simp only [Set.mem_singleton_iff, Set.mem_preimage]; exact toOnePoint_eq_some_iff.symm
  rw [hpre]
  exact (isOpen_singleton_onePoint_some v).preimage
    (MartinCompactification.continuous_toOnePoint P o)

/-- The image `Set.range (toMartinCompactification P o)` of `V` is open in
`MartinCompactification P o`. -/
theorem isOpen_range_toMartinCompactification (P : V → V → ℝ) (o : V) :
    IsOpen (Set.range (toMartinCompactification P o)) := by
  have hpre : Set.range (toMartinCompactification P o) =
      ⋃ v : V, {toMartinCompactification P o v} := by ext z; simp [eq_comm]
  rw [hpre]; exact isOpen_iUnion fun v ↦ isOpen_singleton_toMartinCompactification P o v

/-- Neighborhood filter of an embedded state `toMartinCompactification P o v` is `pure`. -/
theorem nhds_toMartinCompactification (P : V → V → ℝ) (o v : V) :
    𝓝 (toMartinCompactification P o v) = pure (toMartinCompactification P o v) :=
  (isOpen_singleton_iff_nhds_eq_pure _).mp (isOpen_singleton_toMartinCompactification P o v)

/-! ### 3. Martin boundary -/

/-- The **Martin boundary** as a subset of `MartinCompactification P o`:
`martinBoundarySet P o = (Set.range (toMartinCompactification P o))ᶜ`. -/
noncomputable def martinBoundarySet (P : V → V → ℝ) (o : V) : Set (MartinCompactification P o) :=
  (Set.range (toMartinCompactification P o))ᶜ

theorem martinBoundarySet_def (P : V → V → ℝ) (o : V) :
    martinBoundarySet P o = (Set.range (toMartinCompactification P o))ᶜ := rfl

@[simp, grind =] theorem mem_martinBoundarySet_iff {P : V → V → ℝ} {o : V}
    {z : MartinCompactification P o} :
    z ∈ martinBoundarySet P o ↔ z ∉ Set.range (toMartinCompactification P o) := Iff.rfl

/-- A point lies in `martinBoundarySet P o` iff its `OnePoint` coordinate equals
`OnePoint.infty`. -/
theorem mem_martinBoundarySet_iff_toOnePoint_eq_infty {P : V → V → ℝ} {o : V}
    {z : MartinCompactification P o} :
    z ∈ martinBoundarySet P o ↔ z.toOnePoint = OnePoint.infty := by
  rw [mem_martinBoundarySet_iff, mem_range_toMartinCompactification_iff, not_not]

/-- `martinBoundarySet P o` is closed in `MartinCompactification P o`. -/
theorem isClosed_martinBoundarySet (P : V → V → ℝ) (o : V) : IsClosed (martinBoundarySet P o) :=
  (isOpen_range_toMartinCompactification P o).isClosed_compl

/-- `martinBoundarySet P o` is Borel measurable in `MartinCompactification P o`. -/
theorem measurableSet_martinBoundarySet (P : V → V → ℝ) (o : V) :
    MeasurableSet (martinBoundarySet P o) := (isClosed_martinBoundarySet P o).measurableSet

/-- The **Martin boundary** `∂_M V` of `(P, o)`, realized as `↥(martinBoundarySet P o)`. -/
def MartinBoundary (P : V → V → ℝ) (o : V) : Type _ := ↥(martinBoundarySet P o)

namespace MartinBoundary

/-- Canonical inclusion of the Martin boundary into the Martin compactification. -/
def toCompactification {P : V → V → ℝ} {o : V} (ξ : MartinBoundary P o) :
    MartinCompactification P o := Subtype.val ξ

theorem toCompactification_injective {P : V → V → ℝ} {o : V} :
    Function.Injective (MartinBoundary.toCompactification (P := P) (o := o)) :=
  Subtype.val_injective

@[simp, grind =] theorem toCompactification_eq_iff {P : V → V → ℝ} {o : V}
    {ξ₁ ξ₂ : MartinBoundary P o} :
    ξ₁.toCompactification = ξ₂.toCompactification ↔ ξ₁ = ξ₂ :=
  toCompactification_injective.eq_iff

theorem toCompactification_mem_martinBoundarySet {P : V → V → ℝ} {o : V}
    (ξ : MartinBoundary P o) :
    ξ.toCompactification ∈ martinBoundarySet P o := Subtype.property ξ

/-- No boundary point equals an embedded state `toMartinCompactification P o v`. -/
theorem toCompactification_ne_toMartinCompactification {P : V → V → ℝ} {o : V}
    (ξ : MartinBoundary P o) (v : V) :
    ξ.toCompactification ≠ toMartinCompactification P o v := fun h ↦
  ξ.toCompactification_mem_martinBoundarySet ⟨v, h.symm⟩

@[simp, grind =] theorem toOnePoint_toCompactification {P : V → V → ℝ} {o : V}
    (ξ : MartinBoundary P o) :
    ξ.toCompactification.toOnePoint = OnePoint.infty :=
  mem_martinBoundarySet_iff_toOnePoint_eq_infty.mp ξ.toCompactification_mem_martinBoundarySet

/-- Range of `MartinBoundary.toCompactification` is `martinBoundarySet P o`. -/
theorem range_toCompactification (P : V → V → ℝ) (o : V) :
    Set.range (MartinBoundary.toCompactification (P := P) (o := o)) = martinBoundarySet P o :=
  Subtype.range_coe

/-- Induced subspace topology on `MartinBoundary P o`. -/
instance instTopologicalSpace (P : V → V → ℝ) (o : V) : TopologicalSpace (MartinBoundary P o) :=
  inferInstanceAs (TopologicalSpace ↥(martinBoundarySet P o))

/-- `MartinBoundary P o` is compact (closed subset of compact `MartinCompactification P o`). -/
instance instCompactSpace (P : V → V → ℝ) (o : V) : CompactSpace (MartinBoundary P o) :=
  isCompact_iff_compactSpace.mp (isClosed_martinBoundarySet P o).isCompact

/-- `MartinBoundary P o` is Hausdorff (`T2Space`). -/
instance instT2Space (P : V → V → ℝ) (o : V) : T2Space (MartinBoundary P o) :=
  inferInstanceAs (T2Space ↥(martinBoundarySet P o))

/-- `MartinBoundary P o` is second-countable. -/
instance instSecondCountableTopology (P : V → V → ℝ) (o : V) :
    SecondCountableTopology (MartinBoundary P o) :=
  inferInstanceAs (SecondCountableTopology ↥(martinBoundarySet P o))

/-- `MartinBoundary P o` is Polish (compact Hausdorff second-countable). -/
instance instPolishSpace (P : V → V → ℝ) (o : V) : PolishSpace (MartinBoundary P o) :=
  polishSpace_of_compact_t2_secondCountable (MartinBoundary P o)

/-- `MartinBoundary P o` is metrizable. -/
instance instMetrizableSpace (P : V → V → ℝ) (o : V) :
    TopologicalSpace.MetrizableSpace (MartinBoundary P o) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable (MartinBoundary P o)

/-- Borel `σ`-algebra on `MartinBoundary P o`. -/
instance instMeasurableSpace (P : V → V → ℝ) (o : V) :
    MeasurableSpace (MartinBoundary P o) := borel (MartinBoundary P o)

/-- `MartinBoundary P o` is a `BorelSpace`. -/
instance instBorelSpace (P : V → V → ℝ) (o : V) : BorelSpace (MartinBoundary P o) := ⟨rfl⟩

end MartinBoundary

/-- `MartinBoundary.toCompactification` is a closed topological embedding. -/
theorem isClosedEmbedding_toCompactification (P : V → V → ℝ) (o : V) :
    IsClosedEmbedding (MartinBoundary.toCompactification (P := P) (o := o)) :=
  (isClosed_martinBoundarySet P o).isClosedEmbedding_subtypeVal

/-- `MartinBoundary.toCompactification` is continuous. -/
theorem continuous_toCompactification (P : V → V → ℝ) (o : V) :
    Continuous (MartinBoundary.toCompactification (P := P) (o := o)) :=
  (isClosedEmbedding_toCompactification P o).continuous

/-- `MartinBoundary.toCompactification` is Borel measurable. -/
theorem measurable_toCompactification (P : V → V → ℝ) (o : V) :
    Measurable (MartinBoundary.toCompactification (P := P) (o := o)) :=
  (continuous_toCompactification P o).measurable

/-- Every point of `MartinCompactification P o` is either an embedded state
`toMartinCompactification P o v` or a boundary point `ξ.toCompactification`. -/
theorem MartinCompactification.eq_toMartinCompactification_or_toCompactification
    {P : V → V → ℝ} {o : V} (z : MartinCompactification P o) :
    (∃ v : V, z = toMartinCompactification P o v) ∨
      ∃ ξ : MartinBoundary P o, z = ξ.toCompactification := by
  by_cases hz : z ∈ Set.range (toMartinCompactification P o)
  · obtain ⟨v, rfl⟩ := hz; exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨⟨z, hz⟩, rfl⟩

/-! ### 4. Extended Martin kernels and extensionality -/

/-- Continuous extension of `v ↦ K(u, v)` to `MartinCompactification P o` (`u`-th coordinate). -/
noncomputable def martinKernelCompact (P : V → V → ℝ) (o : V) (u : V)
    (z : MartinCompactification P o) : ℝ := (z.val.2 u : ℝ)

theorem martinKernelCompact_def (P : V → V → ℝ) (o u : V) (z : MartinCompactification P o) :
    martinKernelCompact P o u z = (z.val.2 u : ℝ) := rfl

@[simp, grind =] theorem martinKernelCompact_toMartinCompactification_eq_min
    (P : V → V → ℝ) (o u v : V) :
    martinKernelCompact P o u (toMartinCompactification P o v) =
      min (martinKernel P o u v) (martinBound P o u) := rfl

/-- On an embedded state `v`, `martinKernelCompact` recovers `martinKernel` if `0 < visitProb`. -/
theorem martinKernelCompact_toMartinCompactification_of_visitProb_pos {P : V → V → ℝ}
    (hP : IsStochasticMatrix P) (ht : IsTransientChain P) {o u : V}
    (hu : 0 < visitProb P o u) (v : V) :
    martinKernelCompact P o u (toMartinCompactification P o v) = martinKernel P o u v :=
  min_eq_left (martinKernel_le_martinBound hP ht hu v)

/-- For transient reachable `P`, `martinKernelCompact` extends `martinKernel` faithfully. -/
theorem martinKernelCompact_toMartinCompactification {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u v : V) :
    martinKernelCompact P o u (toMartinCompactification P o v) = martinKernel P o u v :=
  martinKernelCompact_toMartinCompactification_of_visitProb_pos hP ht
    ((isReachableFrom_iff_forall_visitProb_pos hP ht o).mp hr u) v

/-- `z ↦ martinKernelCompact P o u z` is continuous on `MartinCompactification P o`. -/
theorem continuous_martinKernelCompact (P : V → V → ℝ) (o u : V) :
    Continuous (martinKernelCompact P o u) :=
  continuous_subtype_val.comp ((continuous_apply u).comp
    (continuous_snd.comp (MartinCompactification.continuous_val P o)))

/-- `z ↦ martinKernelCompact P o u z` is Borel measurable on `MartinCompactification P o`. -/
theorem measurable_martinKernelCompact (P : V → V → ℝ) (o u : V) :
    Measurable (martinKernelCompact P o u) := (continuous_martinKernelCompact P o u).measurable

theorem martinKernelCompact_nonneg (P : V → V → ℝ) (o u : V) (z : MartinCompactification P o) :
    0 ≤ martinKernelCompact P o u z := (z.val.2 u).2.1

theorem martinKernelCompact_le_martinBound (P : V → V → ℝ) (o u : V)
    (z : MartinCompactification P o) : martinKernelCompact P o u z ≤ martinBound P o u :=
  (z.val.2 u).2.2

/-- Normalization at the root: `martinKernelCompact P o o z = 1` for transient reachable `P`. -/
theorem martinKernelCompact_root {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o)
    (z : MartinCompactification P o) : martinKernelCompact P o o z = 1 := by
  have heq : martinKernelCompact P o o = fun _ ↦ (1 : ℝ) := by
    refine (denseRange_toMartinCompactification P o).equalizer
      (continuous_martinKernelCompact P o o) continuous_const ?_
    ext v
    rw [Function.comp_apply, Function.comp_apply,
      martinKernelCompact_toMartinCompactification hP ht hr o v,
      martinKernel_root ((isReachableFrom_iff_forall_greenFun_pos hP ht o).mp hr v)]
  exact congrFun heq z

/-- Extensionality for `MartinCompactification P o` via `toOnePoint` and `martinKernelCompact`. -/
theorem MartinCompactification.ext_toOnePoint_martinKernelCompact {P : V → V → ℝ} {o : V}
    {z₁ z₂ : MartinCompactification P o} (h1 : z₁.toOnePoint = z₂.toOnePoint)
    (h2 : ∀ u : V, martinKernelCompact P o u z₁ = martinKernelCompact P o u z₂) : z₁ = z₂ :=
  MartinCompactification.val_injective (Prod.ext h1 (funext fun u ↦ Subtype.ext (h2 u)))

/-- Restriction of the extended Martin kernel to the Martin boundary `∂_M V`. -/
noncomputable def martinKernelBoundary (P : V → V → ℝ) (o u : V) (ξ : MartinBoundary P o) : ℝ :=
  martinKernelCompact P o u ξ.toCompactification

theorem martinKernelBoundary_def (P : V → V → ℝ) (o u : V) (ξ : MartinBoundary P o) :
    martinKernelBoundary P o u ξ = martinKernelCompact P o u ξ.toCompactification := rfl

/-- `ξ ↦ martinKernelBoundary P o u ξ` is continuous on `MartinBoundary P o`. -/
theorem continuous_martinKernelBoundary (P : V → V → ℝ) (o u : V) :
    Continuous (martinKernelBoundary P o u) :=
  (continuous_martinKernelCompact P o u).comp (continuous_toCompactification P o)

/-- `ξ ↦ martinKernelBoundary P o u ξ` is Borel measurable on `MartinBoundary P o`. -/
theorem measurable_martinKernelBoundary (P : V → V → ℝ) (o u : V) :
    Measurable (martinKernelBoundary P o u) := (continuous_martinKernelBoundary P o u).measurable

theorem martinKernelBoundary_nonneg (P : V → V → ℝ) (o u : V) (ξ : MartinBoundary P o) :
    0 ≤ martinKernelBoundary P o u ξ := martinKernelCompact_nonneg P o u ξ.toCompactification

theorem martinKernelBoundary_le_martinBound (P : V → V → ℝ) (o u : V) (ξ : MartinBoundary P o) :
    martinKernelBoundary P o u ξ ≤ martinBound P o u :=
  martinKernelCompact_le_martinBound P o u ξ.toCompactification

/-- Normalization at the root on the Martin boundary: `martinKernelBoundary P o o ξ = 1`. -/
theorem martinKernelBoundary_root {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (ξ : MartinBoundary P o) :
    martinKernelBoundary P o o ξ = 1 := martinKernelCompact_root hP ht hr ξ.toCompactification

/-- **Extensionality on the Martin boundary**: equal boundary Martin kernels imply equal points. -/
theorem MartinBoundary.ext_martinKernel {P : V → V → ℝ} {o : V} {ξ₁ ξ₂ : MartinBoundary P o}
    (h : ∀ u : V, martinKernelBoundary P o u ξ₁ = martinKernelBoundary P o u ξ₂) : ξ₁ = ξ₂ :=
  MartinBoundary.toCompactification_injective <|
    MartinCompactification.ext_toOnePoint_martinKernelCompact
      (by rw [ξ₁.toOnePoint_toCompactification, ξ₂.toOnePoint_toCompactification]) h

/-- Equality on `MartinBoundary P o` iff pointwise boundary Martin kernels agree. -/
theorem MartinBoundary.eq_iff_forall_martinKernelBoundary {P : V → V → ℝ} {o : V}
    {ξ₁ ξ₂ : MartinBoundary P o} :
    ξ₁ = ξ₂ ↔ ∀ u : V, martinKernelBoundary P o u ξ₁ = martinKernelBoundary P o u ξ₂ :=
  ⟨fun h _ ↦ h ▸ rfl, MartinBoundary.ext_martinKernel⟩

/-! ### 5. Convergence characterizations and boundary cardinality -/

/-- Convergence in `MartinCompactification P o` via `toOnePoint` and `martinKernelCompact`. -/
theorem tendsto_martinCompactification_iff {α : Type*} {P : V → V → ℝ} {o : V}
    {f : α → MartinCompactification P o} {l : Filter α} {z : MartinCompactification P o} :
    Tendsto f l (𝓝 z) ↔
      Tendsto (fun a ↦ (f a).toOnePoint) l (𝓝 z.toOnePoint) ∧
        ∀ u : V, Tendsto (fun a ↦ martinKernelCompact P o u (f a)) l
          (𝓝 (martinKernelCompact P o u z)) := by
  rw [(MartinCompactification.isClosedEmbedding_val P o).isInducing.tendsto_nhds_iff,
    nhds_prod_eq, tendsto_prod_iff', tendsto_pi_nhds]
  exact and_congr Iff.rfl (forall_congr' fun _ ↦ by rw [tendsto_subtype_rng]; rfl)

/-- Convergence on `MartinBoundary P o` is pointwise convergence of `martinKernelBoundary`. -/
theorem tendsto_martinBoundary_iff {α : Type*} {P : V → V → ℝ} {o : V}
    {f : α → MartinBoundary P o} {l : Filter α} {ξ : MartinBoundary P o} :
    Tendsto f l (𝓝 ξ) ↔
      ∀ u : V, Tendsto (fun a ↦ martinKernelBoundary P o u (f a)) l
        (𝓝 (martinKernelBoundary P o u ξ)) := by
  rw [(isClosedEmbedding_toCompactification P o).isInducing.tendsto_nhds_iff]
  change Tendsto (fun a ↦ (f a).toCompactification) l (𝓝 ξ.toCompactification) ↔ _
  rw [tendsto_martinCompactification_iff]
  have h1 : Tendsto (fun a ↦ (f a).toCompactification.toOnePoint) l
      (𝓝 ξ.toCompactification.toOnePoint) := by
    simp only [MartinBoundary.toOnePoint_toCompactification]; exact tendsto_const_nhds
  exact and_iff_right h1

/-- Filter-convergence characterization for embedded states `toMartinCompactification P o ∘ v`. -/
theorem tendsto_toMartinCompactification_iff {α : Type*} {P : V → V → ℝ} {o : V}
    {v : α → V} {l : Filter α} {z : MartinCompactification P o} :
    Tendsto (toMartinCompactification P o ∘ v) l (𝓝 z) ↔
      Tendsto (fun a ↦ (OnePoint.some ⟨v a⟩ : OnePoint (DiscreteState V))) l (𝓝 z.toOnePoint) ∧
        ∀ u : V, Tendsto (fun a ↦ min (martinKernel P o u (v a)) (martinBound P o u)) l
          (𝓝 (martinKernelCompact P o u z)) :=
  tendsto_martinCompactification_iff

/-- Convergence to an interior point `toMartinCompactification P o w` holds iff `∀ᶠ a, v a = w`. -/
theorem tendsto_toMartinCompactification_interior_iff {α : Type*} {P : V → V → ℝ} {o : V}
    {v : α → V} {l : Filter α} {w : V} :
    Tendsto (toMartinCompactification P o ∘ v) l (𝓝 (toMartinCompactification P o w)) ↔
      ∀ᶠ a in l, v a = w := by
  rw [nhds_toMartinCompactification, tendsto_pure]
  exact Filter.eventually_congr (Eventually.of_forall fun _ ↦ toMartinCompactification_eq_iff)

/-- Unconditional boundary convergence: `v` tends to `cofinite` and clamped kernels converge. -/
theorem tendsto_toMartinCompactification_toCompactification_iff_min {α : Type*}
    {P : V → V → ℝ} {o : V} {v : α → V} {l : Filter α} {ξ : MartinBoundary P o} :
    Tendsto (toMartinCompactification P o ∘ v) l (𝓝 ξ.toCompactification) ↔
      Tendsto v l cofinite ∧
        ∀ u : V, Tendsto (fun a ↦ min (martinKernel P o u (v a)) (martinBound P o u)) l
          (𝓝 (martinKernelBoundary P o u ξ)) := by
  rw [tendsto_toMartinCompactification_iff, ξ.toOnePoint_toCompactification,
    tendsto_onePoint_infty_iff_cofinite]; rfl

/-- Boundary convergence for transient reachable stochastic `P`: `v` escapes finite sets and
`martinKernel P o u (v a) → martinKernelBoundary P o u ξ` for every `u : V`. -/
theorem tendsto_toMartinCompactification_toCompactification_iff {α : Type*}
    {P : V → V → ℝ} (hP : IsStochasticMatrix P) (ht : IsTransientChain P) {o : V}
    (hr : IsReachableFrom P o) {v : α → V} {l : Filter α} {ξ : MartinBoundary P o} :
    Tendsto (toMartinCompactification P o ∘ v) l (𝓝 ξ.toCompactification) ↔
      Tendsto v l cofinite ∧
        ∀ u : V, Tendsto (fun a ↦ martinKernel P o u (v a)) l
          (𝓝 (martinKernelBoundary P o u ξ)) := by
  rw [tendsto_toMartinCompactification_toCompactification_iff_min]
  refine and_congr Iff.rfl (forall_congr' fun u ↦ ?_)
  have hu : 0 < visitProb P o u := (isReachableFrom_iff_forall_visitProb_pos hP ht o).mp hr u
  have hfun : (fun a ↦ min (martinKernel P o u (v a)) (martinBound P o u)) =
      fun a ↦ martinKernel P o u (v a) :=
    funext fun a ↦ min_eq_left (martinKernel_le_martinBound hP ht hu (v a))
  rw [hfun]

/-- Every point `z : MartinCompactification P o` is the limit of a sequence of embedded states. -/
theorem exists_seq_tendsto_martinCompactification {P : V → V → ℝ} {o : V}
    (z : MartinCompactification P o) :
    ∃ v : ℕ → V, Tendsto (toMartinCompactification P o ∘ v) atTop (𝓝 z) := by
  obtain ⟨x, hx_mem, hx_lim⟩ :=
    mem_closure_iff_seq_limit.mp (denseRange_toMartinCompactification P o z)
  choose v hv using hx_mem
  exact ⟨v, (funext hv : toMartinCompactification P o ∘ v = x) ▸ hx_lim⟩

/-- Every `ξ : MartinBoundary P o` is the limit of a sequence `v : ℕ → V` tending to `cofinite`. -/
theorem exists_seq_tendsto_toCompactification {P : V → V → ℝ} {o : V} (ξ : MartinBoundary P o) :
    ∃ v : ℕ → V, Tendsto v atTop cofinite ∧
      Tendsto (toMartinCompactification P o ∘ v) atTop (𝓝 ξ.toCompactification) := by
  obtain ⟨v, hv⟩ := exists_seq_tendsto_martinCompactification ξ.toCompactification
  exact ⟨v, (tendsto_toMartinCompactification_toCompactification_iff_min.mp hv).1, hv⟩

/-- Every sequence `v : ℕ → V` escaping finite sets has a subsequence converging to a boundary
point `ξ : MartinBoundary P o`. -/
theorem exists_subseq_tendsto_martinBoundary {P : V → V → ℝ} {o : V} {v : ℕ → V}
    (hv : Tendsto v atTop cofinite) :
    ∃ (ξ : MartinBoundary P o) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (toMartinCompactification P o ∘ v ∘ φ) atTop (𝓝 ξ.toCompactification) := by
  obtain ⟨z, _, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := toMartinCompactification P o ∘ v) fun _ ↦ Set.mem_univ _
  have hz_mem : z ∈ martinBoundarySet P o := by
    rintro ⟨w, rfl⟩
    have hev := tendsto_toMartinCompactification_interior_iff.mp hlim
    have hneq := eventually_ne_of_tendsto_cofinite (hv.comp hφ.tendsto_atTop) w
    obtain ⟨_, hn1, hn2⟩ := (hev.and hneq).exists
    exact hn2 hn1.symm
  exact ⟨⟨z, hz_mem⟩, φ, hφ, hlim⟩

/-- On any finite state space `V`, the Martin boundary is empty. -/
theorem isEmpty_martinBoundary_of_finite [Finite V] (P : V → V → ℝ) (o : V) :
    IsEmpty (MartinBoundary P o) := by
  refine ⟨fun ξ ↦ ?_⟩
  obtain ⟨v, hv, _⟩ := exists_seq_tendsto_toCompactification ξ
  have hempty : (∅ : Set V) ∈ cofinite := by rw [mem_cofinite, compl_empty]; exact Set.finite_univ
  exact (hv.eventually hempty).exists.choose_spec

/-- On any infinite countable state space `V`, the Martin boundary is nonempty. -/
theorem nonempty_martinBoundary_of_infinite [Infinite V] (P : V → V → ℝ) (o : V) :
    Nonempty (MartinBoundary P o) := by
  have hvcof : Tendsto (Infinite.natEmbedding V) atTop cofinite :=
    (Infinite.natEmbedding V).injective.tendsto_cofinite.comp Nat.cofinite_eq_atTop.symm.le
  obtain ⟨ξ, _, _, _⟩ := exists_subseq_tendsto_martinBoundary (P := P) (o := o) hvcof
  exact ⟨ξ⟩

/-- `MartinBoundary P o` is nonempty if and only if the state space `V` is infinite. -/
theorem nonempty_martinBoundary_iff_infinite (P : V → V → ℝ) (o : V) :
    Nonempty (MartinBoundary P o) ↔ Infinite V := by
  refine ⟨fun hne ↦ ?_, fun _ ↦ nonempty_martinBoundary_of_infinite P o⟩
  by_contra hnot
  have _ : Finite V := not_infinite_iff_finite.mp hnot
  exact (isEmpty_martinBoundary_of_finite P o).false hne.some

/-! ### 6. Superharmonicity and harmonicity of boundary Martin kernels -/

private lemma sum_mul_martinKernelBoundary_le {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o)
    (ξ : MartinBoundary P o) (u : V) (s : Finset V) :
    ∑ w ∈ s, P u w * martinKernelBoundary P o w ξ ≤ martinKernelBoundary P o u ξ := by
  obtain ⟨v, hvcof, hvlim⟩ := exists_seq_tendsto_toCompactification ξ
  have hK := (tendsto_toMartinCompactification_toCompactification_iff hP ht hr).mp hvlim |>.2
  have hlhs : Tendsto (fun n ↦ ∑ w ∈ s, P u w * martinKernel P o w (v n)) atTop
      (𝓝 (∑ w ∈ s, P u w * martinKernelBoundary P o w ξ)) :=
    tendsto_finsetSum s fun w _ ↦ (hK w).const_mul (P u w)
  have hle : ∀ᶠ n in atTop,
      ∑ w ∈ s, P u w * martinKernel P o w (v n) ≤ martinKernel P o u (v n) := by
    refine (eventually_ne_of_tendsto_cofinite hvcof u).mono fun n huv ↦ ?_
    obtain ⟨hsum, htsum⟩ := tsum_mul_martinKernel_of_ne hP ht huv
    rw [← htsum]
    exact hsum.sum_le_tsum s fun w _ ↦ mul_nonneg (hP.nonneg u w) (martinKernel_nonneg P o w (v n))
  exact le_of_tendsto_of_tendsto hlhs (hK u) hle

/-- Summability of `w ↦ P u w * martinKernelBoundary P o w ξ` for transient reachable `P`. -/
theorem summable_mul_martinKernelBoundary {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (ξ : MartinBoundary P o) (u : V) :
    Summable (fun w : V ↦ P u w * martinKernelBoundary P o w ξ) :=
  summable_of_sum_le
    (fun w ↦ mul_nonneg (hP.nonneg u w) (martinKernelBoundary_nonneg P o w ξ))
    (fun s ↦ sum_mul_martinKernelBoundary_le hP ht hr ξ u s)

/-- **Superharmonicity of boundary Martin kernels**:
`∑' w, P u w * martinKernelBoundary P o w ξ ≤ martinKernelBoundary P o u ξ` (no row-finiteness
assumed). -/
theorem tsum_mul_martinKernelBoundary_le {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (ξ : MartinBoundary P o) (u : V) :
    ∑' w : V, P u w * martinKernelBoundary P o w ξ ≤ martinKernelBoundary P o u ξ :=
  Real.tsum_le_of_sum_le
    (fun w ↦ mul_nonneg (hP.nonneg u w) (martinKernelBoundary_nonneg P o w ξ))
    (fun s ↦ sum_mul_martinKernelBoundary_le hP ht hr ξ u s)

/-- **Harmonicity of boundary Martin kernels for row-finite chains**: under `IsRowFiniteMatrix P`,
`u ↦ martinKernelBoundary P o u ξ` is `P`-harmonic for every `ξ : MartinBoundary P o`. -/
theorem isMatrixHarmonic_martinKernelBoundary {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (hfin : IsRowFiniteMatrix P)
    (ξ : MartinBoundary P o) : IsMatrixHarmonic P (fun u ↦ martinKernelBoundary P o u ξ) := by
  classical
  intro u
  refine ⟨summable_mul_of_isRowFiniteMatrix hfin _ u, ?_⟩
  let s : Finset V := (hfin u).toFinset
  have hzero : ∀ w ∉ s, P u w = 0 := fun w hw ↦ by
    by_contra hne; exact hw ((hfin u).mem_toFinset.mpr hne)
  obtain ⟨v, hvcof, hvlim⟩ := exists_seq_tendsto_toCompactification ξ
  have hK := (tendsto_toMartinCompactification_toCompactification_iff hP ht hr).mp hvlim |>.2
  have hlhs : Tendsto (fun n ↦ ∑ w ∈ s, P u w * martinKernel P o w (v n)) atTop
      (𝓝 (∑ w ∈ s, P u w * martinKernelBoundary P o w ξ)) :=
    tendsto_finsetSum s fun w _ ↦ (hK w).const_mul (P u w)
  have heq_ev : (fun n ↦ ∑ w ∈ s, P u w * martinKernel P o w (v n)) =ᶠ[atTop]
      fun n ↦ martinKernel P o u (v n) := by
    refine (eventually_ne_of_tendsto_cofinite hvcof u).mono fun n huv ↦ ?_
    dsimp only
    calc ∑ w ∈ s, P u w * martinKernel P o w (v n)
        = ∑' w : V, P u w * martinKernel P o w (v n) :=
          (tsum_eq_sum fun w hw ↦ by rw [hzero w hw, zero_mul]).symm
      _ = martinKernel P o u (v n) := (tsum_mul_martinKernel_of_ne hP ht huv).2
  rw [tsum_eq_sum fun w hw ↦ by rw [hzero w hw, zero_mul]]
  exact tendsto_nhds_unique (hlhs.congr' heq_ev) (hK u)

/-- Kernel-level harmonicity bridge: `u ↦ ENNReal.ofReal (martinKernelBoundary P o u ξ)` is
`(transitionKernelOfMatrix P)`-harmonic for transient reachable row-finite stochastic `P`. -/
theorem isHarmonic_ofReal_martinKernelBoundary {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (hfin : IsRowFiniteMatrix P)
    (ξ : MartinBoundary P o) :
    (transitionKernelOfMatrix P).IsHarmonic
      (fun u ↦ ENNReal.ofReal (martinKernelBoundary P o u ξ)) :=
  (isMatrixHarmonic_iff_isHarmonic_ofReal hP.nonneg
    (fun u ↦ martinKernelBoundary_nonneg P o u ξ)).mp
    (isMatrixHarmonic_martinKernelBoundary hP ht hr hfin ξ)

end MartinTheory

/-! ### 7. Nontrivial and sharpness witnesses -/

section Witnesses

/-- For the deterministic right shift on `ℕ` rooted at `0`, every boundary Martin kernel is `1`. -/
theorem martinKernelBoundary_rightShiftMatrix (ξ : MartinBoundary rightShiftMatrix 0) (u : ℕ) :
    martinKernelBoundary rightShiftMatrix 0 u ξ = 1 := by
  obtain ⟨v, hvcof, hvlim⟩ := exists_seq_tendsto_toCompactification ξ
  have hK := (tendsto_toMartinCompactification_toCompactification_iff
    isStochasticMatrix_rightShiftMatrix isTransientChain_rightShiftMatrix
    isReachableFrom_rightShiftMatrix_zero).mp hvlim |>.2 u
  have hev : ∀ᶠ n in atTop, u ≤ v n := by
    have hfin : ({k : ℕ | k < u}ᶜ : Set ℕ) ∈ cofinite := by
      rw [mem_cofinite, compl_compl]; exact Set.finite_lt_nat u
    exact (hvcof.eventually hfin).mono fun n hn ↦ by
      simp only [Set.mem_ofPred_eq, not_lt] at hn; exact hn
  have hconst : (fun n ↦ martinKernel rightShiftMatrix 0 u (v n)) =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
    hev.mono fun n hn ↦ by dsimp only; rw [martinKernel_rightShiftMatrix, ite_eq_left hn]
  exact tendsto_nhds_unique (hK.congr' hconst) tendsto_const_nhds

/-- The Martin boundary of `rightShiftMatrix` on `ℕ` rooted at `0` is nonempty. -/
theorem nonempty_martinBoundary_rightShiftMatrix : Nonempty (MartinBoundary rightShiftMatrix 0) :=
  nonempty_martinBoundary_of_infinite rightShiftMatrix 0

/-- The Martin boundary of `rightShiftMatrix` on `ℕ` rooted at `0` is a subsingleton. -/
theorem subsingleton_martinBoundary_rightShiftMatrix :
    Subsingleton (MartinBoundary rightShiftMatrix 0) :=
  ⟨fun _ _ ↦ MartinBoundary.ext_martinKernel fun u ↦ by
    rw [martinKernelBoundary_rightShiftMatrix, martinKernelBoundary_rightShiftMatrix]⟩

/-- The Martin boundary of `rightShiftMatrix` rooted at `0` is a singleton with kernel `1`. -/
theorem existsUnique_martinBoundary_rightShiftMatrix :
    ∃! ξ : MartinBoundary rightShiftMatrix 0,
      ∀ u : ℕ, martinKernelBoundary rightShiftMatrix 0 u ξ = 1 := by
  obtain ⟨ξ⟩ := nonempty_martinBoundary_rightShiftMatrix
  exact ⟨ξ, fun u ↦ martinKernelBoundary_rightShiftMatrix ξ u,
    fun η _ ↦ subsingleton_martinBoundary_rightShiftMatrix.elim η ξ⟩

/-- Concrete finite-state witness on `Bool`: the Martin boundary of `boolFlipMatrix` is empty. -/
theorem isEmpty_martinBoundary_boolFlipMatrix : IsEmpty (MartinBoundary boolFlipMatrix false) :=
  isEmpty_martinBoundary_of_finite boolFlipMatrix false

/-- Sharpness witness for `IsReachableFrom` in `martinKernelCompact_root`: at `o = 1`, state `0` is
unreachable and `martinKernelCompact rightShiftMatrix 1 1 (toMartinCompactification _ 1 0) = 0`. -/
theorem martinKernelCompact_rightShiftMatrix_one_zero :
    martinKernelCompact rightShiftMatrix 1 1
      (toMartinCompactification rightShiftMatrix 1 0) = 0 := by
  rw [martinKernelCompact_toMartinCompactification_of_visitProb_pos
    isStochasticMatrix_rightShiftMatrix isTransientChain_rightShiftMatrix
    (by rw [visitProb_self isStochasticMatrix_rightShiftMatrix 1]; norm_num),
    martinKernel_def, greenFun_rightShiftMatrix]
  simp

end Witnesses

end ProbabilityTheory.Kernel
