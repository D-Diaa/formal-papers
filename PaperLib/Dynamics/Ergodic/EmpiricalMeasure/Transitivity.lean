module

public import PaperLib.Dynamics.Ergodic.EmpiricalMeasure.Defs
public import PaperLib.Dynamics.LinearDynamics.Defs

import PaperLib.Dynamics.Topological.AlmostWeakSpecification
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Topological Transitivity, Measure Center Realization, and Full-Support Invariant Measures

This module develops the topological and ergodic-theoretic genericity theory linking topological
transitivity, full-support ergodic and invariant Borel probability measures, the measure center,
and $G_\delta$ / residual loci in both the phase space $X$ and the space of invariant probability
measures $\mathcal{M}(X, T)$:

1. **Full-support invariant probability measures**:
   `PaperLib.Dynamics.fullSupportInvariantProbMeasures` and its open-positive measure
   characterization
   `PaperLib.Dynamics.mem_fullSupportInvariantProbMeasures_iff_isOpenPosMeasure`.
2. **Topological transitivity and transitive points**: $G_\delta$, residuality, density,
   nonemptiness, strict $T$-invariance (`preimage_setOf_isTransitivePoint`,
   `image_setOf_isTransitivePoint`), and surjectivity (`range_eq_univ_of_isTopologicallyTransitive`)
   of `{x : X | IsTransitivePoint T x}` for topologically transitive continuous maps, covering both
   isolated-point (single finite periodic orbit) and no-isolated-point spaces.
3. **Full-support ergodic measures imply full-measure transitivity**: Borel measurability of
   transitive points, full measure `1` under any full-support ergodic invariant probability measure
   via Birkhoff's pointwise ergodic theorem on a countable basis, and topological transitivity.
4. **Measure center realization**: existence of an invariant probability measure
   `ν ∈ invariantProbMeasures T` whose topological support equals `measureCenter T`.
5. **$G_\delta$-ness of ergodic and full-support invariant measures**: $G_\delta$ property of
   `ergodicProbMeasures T` in both `ProbabilityMeasure X` and `invariantProbMeasures T`, Baire
   property of `invariantProbMeasures T`, the empty-or-residual dichotomy for
   `fullSupportInvariantProbMeasures T`, and nonemptiness/residuality when
   `measureCenter T = Set.univ`.
6. **`[Nontrivial]` witnesses**: positive and sharpness witnesses on `Bool` comparing `Bool.not`,
   `id`, and the constant map `fun _ ↦ false`.

## Main declarations

* `PaperLib.Dynamics.fullSupportInvariantProbMeasures`,
  `PaperLib.Dynamics.fullSupportInvariantProbMeasures_def`,
  `PaperLib.Dynamics.mem_fullSupportInvariantProbMeasures_iff`,
  `PaperLib.Dynamics.fullSupportInvariantProbMeasures_subset_invariantProbMeasures`,
  `PaperLib.Dynamics.support_eq_univ_iff_isOpenPosMeasure`,
  `PaperLib.Dynamics.mem_fullSupportInvariantProbMeasures_iff_isOpenPosMeasure`.
* `PaperLib.Dynamics.isGδ_setOf_isTransitivePoint`,
  `PaperLib.Dynamics.residual_setOf_isTransitivePoint`,
  `PaperLib.Dynamics.dense_setOf_isTransitivePoint`,
  `PaperLib.Dynamics.nonempty_setOf_isTransitivePoint`,
  `PaperLib.Dynamics.exists_periodic_orbit_eq_univ_of_exists_isOpen_singleton`,
  `PaperLib.Dynamics.preimage_setOf_isTransitivePoint`,
  `PaperLib.Dynamics.range_eq_univ_of_isTopologicallyTransitive`,
  `PaperLib.Dynamics.surjective_of_isTopologicallyTransitive`,
  `PaperLib.Dynamics.image_setOf_isTransitivePoint`.
* `PaperLib.Dynamics.measurableSet_setOf_isTransitivePoint`,
  `PaperLib.Dynamics.measure_setOf_isTransitivePoint_of_ergodic_support_eq_univ`,
  `PaperLib.Dynamics.isTopologicallyTransitive_of_ergodic_support_eq_univ`.
* `PaperLib.Dynamics.exists_invariantProbMeasure_support_eq_measureCenter`.
* `PaperLib.Dynamics.baireSpace_invariantProbMeasures`,
  `PaperLib.Dynamics.isGδ_subtype_ergodicProbMeasures`,
  `PaperLib.Dynamics.isGδ_ergodicProbMeasures`.
* `PaperLib.Dynamics.isGδ_subtype_fullSupportInvariantProbMeasures`,
  `PaperLib.Dynamics.isGδ_fullSupportInvariantProbMeasures`,
  `PaperLib.Dynamics.empty_or_residual_fullSupportInvariantProbMeasures`,
  `PaperLib.Dynamics.nonempty_fullSupportInvariantProbMeasures_of_measureCenter_eq_univ`,
  `PaperLib.Dynamics.residual_fullSupportInvariantProbMeasures_of_measureCenter_eq_univ`.
-/

public section

open Filter MeasureTheory Set Topology Dynamics
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Full-Support Invariant Probability Measures -/
section FullSupport
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The set $\mathcal{M}_{\mathrm{full}}(X, T)$ of `T`-invariant Borel probability measures on `X`
having full topological support `Set.univ`. -/
@[expose] def fullSupportInvariantProbMeasures (T : X → X) : Set (ProbabilityMeasure X) :=
  {μ ∈ invariantProbMeasures T | (μ : Measure X).support = Set.univ}

lemma fullSupportInvariantProbMeasures_def (T : X → X) :
    fullSupportInvariantProbMeasures T =
      {μ ∈ invariantProbMeasures T | (μ : Measure X).support = Set.univ} := rfl

@[simp, grind =]
lemma mem_fullSupportInvariantProbMeasures_iff {T : X → X} {μ : ProbabilityMeasure X} :
    μ ∈ fullSupportInvariantProbMeasures T ↔
      μ ∈ invariantProbMeasures T ∧ (μ : Measure X).support = Set.univ := Iff.rfl

/-- Every full-support `T`-invariant probability measure belongs to `invariantProbMeasures T`. -/
lemma fullSupportInvariantProbMeasures_subset_invariantProbMeasures (T : X → X) :
    fullSupportInvariantProbMeasures T ⊆ invariantProbMeasures T := fun _ hμ ↦ hμ.1

/-- A Borel measure `μ` has full topological support `Set.univ` if and only if it assigns strictly
positive measure to every nonempty open set (`MeasureTheory.Measure.IsOpenPosMeasure`). -/
theorem support_eq_univ_iff_isOpenPosMeasure (μ : Measure X) :
    μ.support = Set.univ ↔ μ.IsOpenPosMeasure := by
  refine ⟨fun h ↦ ⟨fun U hU ⟨x, hxU⟩ ↦ ?_⟩, fun _ ↦ Measure.support_eq_univ⟩
  exact ((Measure.mem_support_iff_forall x).mp (h ▸ Set.mem_univ x) U (hU.mem_nhds hxU)).ne'

/-- Membership in `PaperLib.Dynamics.fullSupportInvariantProbMeasures T` holds if and only if `μ`
is `T`-invariant and assigns strictly positive measure to every nonempty open subset of `X`. -/
theorem mem_fullSupportInvariantProbMeasures_iff_isOpenPosMeasure {T : X → X}
    {μ : ProbabilityMeasure X} :
    μ ∈ fullSupportInvariantProbMeasures T ↔
      μ ∈ invariantProbMeasures T ∧ (μ : Measure X).IsOpenPosMeasure := by
  rw [mem_fullSupportInvariantProbMeasures_iff, support_eq_univ_iff_isOpenPosMeasure]
end FullSupport

/-! ### 2. Topological Transitivity, Residuality, and Strict Invariance -/
section TransitivePoints

private lemma setOf_isTransitivePoint_eq_iInter_countableBasis {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (T : X → X) :
    {x : X | IsTransitivePoint T x} =
      ⋂ b : TopologicalSpace.countableBasis X, ⋃ n : ℕ, T^[n] ⁻¹' b.1 := by
  ext x; rw [Set.mem_ofPred_eq, isTransitivePoint_iff,
    (TopologicalSpace.isBasis_countableBasis X).dense_iff, Set.mem_iInter]
  refine ⟨fun hx b ↦ ?_, fun hx U hU _ ↦ ?_⟩
  · obtain ⟨_, hnU, n, rfl⟩ := hx b.1 b.2 (TopologicalSpace.nonempty_of_mem_countableBasis b.2)
    exact Set.mem_iUnion.mpr ⟨n, hnU⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hx ⟨U, hU⟩); exact ⟨T^[n] x, hn, n, rfl⟩

/-- On a second-countable space, for any continuous map `T : X → X`, the set of transitive points
`{x : X | IsTransitivePoint T x}` is a $G_\delta$ subset of `X`. -/
theorem isGδ_setOf_isTransitivePoint {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {T : X → X} (hT : Continuous T) : IsGδ {x : X | IsTransitivePoint T x} := by
  have : Countable (TopologicalSpace.countableBasis X) :=
    (TopologicalSpace.countable_countableBasis X).to_subtype
  rw [setOf_isTransitivePoint_eq_iInter_countableBasis T]
  exact IsGδ.iInter_of_isOpen fun b ↦ isOpen_iUnion fun n ↦
    (TopologicalSpace.isOpen_of_mem_countableBasis b.2).preimage (hT.iterate n)

/-- On a second-countable space, if `T : X → X` is continuous and topologically transitive, then
`{x : X | IsTransitivePoint T x}` is residual (comeager) in `X`. -/
theorem residual_setOf_isTransitivePoint {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {T : X → X} (hT : Continuous T)
    (hTrans : IsTopologicallyTransitive T) :
    {x : X | IsTransitivePoint T x} ∈ residual X := by
  have : Countable (TopologicalSpace.countableBasis X) :=
    (TopologicalSpace.countable_countableBasis X).to_subtype
  rw [setOf_isTransitivePoint_eq_iInter_countableBasis T]
  refine countable_iInter_mem.mpr fun b ↦ residual_of_dense_open
    (isOpen_iUnion fun n ↦
      (TopologicalSpace.isOpen_of_mem_countableBasis b.2).preimage (hT.iterate n))
    ((TopologicalSpace.isBasis_countableBasis X).dense_iff.mpr fun V hV hVne ↦ ?_)
  obtain ⟨n, y, hyV, hyb⟩ := isTopologicallyTransitive_iff_preimage.mp hTrans V b.1
    (TopologicalSpace.isOpen_of_mem_countableBasis hV) hVne
    (TopologicalSpace.isOpen_of_mem_countableBasis b.2)
    (TopologicalSpace.nonempty_of_mem_countableBasis b.2)
  exact ⟨y, hyV, Set.mem_iUnion.mpr ⟨n, hyb⟩⟩

/-- On a second-countable Baire space, if `T : X → X` is continuous and topologically transitive,
then `{x : X | IsTransitivePoint T x}` is dense in `X`. -/
theorem dense_setOf_isTransitivePoint {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [BaireSpace X] {T : X → X} (hT : Continuous T)
    (hTrans : IsTopologicallyTransitive T) : Dense {x : X | IsTransitivePoint T x} :=
  dense_of_mem_residual (residual_setOf_isTransitivePoint hT hTrans)

/-- On a nonempty second-countable Baire space, if `T : X → X` is continuous and topologically
transitive, then `T` admits at least one transitive point. -/
theorem nonempty_setOf_isTransitivePoint {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [BaireSpace X] [Nonempty X] {T : X → X} (hT : Continuous T)
    (hTrans : IsTopologicallyTransitive T) : {x : X | IsTransitivePoint T x}.Nonempty :=
  (dense_setOf_isTransitivePoint hT hTrans).nonempty

private lemma iterate_add_mul_period {X : Type*} {T : X → X} {x₀ : X} {p : ℕ}
    (hp : T^[p] x₀ = x₀) (q r : ℕ) : T^[q * p + r] x₀ = T^[r] x₀ := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, add_right_comm, Function.iterate_add_apply, hp, ih]

private lemma iterate_mod_eq_iterate {X : Type*} {T : X → X} {x₀ : X} {p : ℕ}
    (hp : T^[p] x₀ = x₀) (j : ℕ) : T^[j] x₀ = T^[j % p] x₀ := by
  conv_lhs => rw [← Nat.div_add_mod j p, mul_comm p (j / p)]
  exact iterate_add_mul_period hp (j / p) (j % p)

/-- If a continuous topologically transitive map `T : X → X` on a $T_1$ space acts on a space
possessing at least one isolated point `x₀`, then `X` is a single finite periodic orbit of `x₀`,
every point of `X` is transitive, and `T` is surjective. -/
theorem exists_periodic_orbit_eq_univ_of_exists_isOpen_singleton {X : Type*} [TopologicalSpace X]
    [T1Space X] {T : X → X} (hT : Continuous T) (hTrans : IsTopologicallyTransitive T)
    (hiso : ∃ x₀ : X, IsOpen ({x₀} : Set X)) :
    ∃ (x₀ : X) (p : ℕ), 0 < p ∧ T^[p] x₀ = x₀ ∧
      (Set.range fun j : ℕ ↦ T^[j] x₀) = Set.univ ∧
      {x : X | IsTransitivePoint T x} = Set.univ ∧ Function.Surjective T := by
  obtain ⟨x₀, hx₀_open⟩ := hiso
  by_cases hsub : Subsingleton X
  · have : Subsingleton X := hsub
    have hrange : (Set.range fun j : ℕ ↦ T^[j] x₀) = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
    have htrans_univ : {x : X | IsTransitivePoint T x} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by
        rw [Set.mem_ofPred_eq, isTransitivePoint_iff,
          show (Set.range fun n : ℕ ↦ T^[n] x) = Set.univ from
            Set.eq_univ_of_forall fun _ ↦ ⟨0, Subsingleton.elim _ _⟩]
        exact dense_univ
    exact ⟨x₀, 1, Nat.one_pos, Subsingleton.elim _ _, hrange, htrans_univ,
      fun _ ↦ ⟨x₀, Subsingleton.elim _ _⟩⟩
  · have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨y₀, hy₀⟩ := exists_ne x₀
    obtain ⟨n, w, hw_ne, hwn⟩ := isTopologicallyTransitive_iff_preimage.mp hTrans ({x₀}ᶜ) {x₀}
      isOpen_compl_singleton ⟨y₀, Set.mem_compl_singleton_iff.mpr hy₀⟩ hx₀_open
      (Set.singleton_nonempty x₀)
    have hwn_eq : T^[n] w = x₀ := Set.mem_singleton_iff.mp hwn
    have hn_pos : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp only [Function.iterate_zero, id_eq] at hwn_eq; exact absurd hwn_eq hw_ne
      · exact hpos
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos)
    have hpre_ne : (T ⁻¹' {x₀}).Nonempty :=
      ⟨T^[m] w, by simpa [Function.iterate_succ_apply'] using hwn_eq⟩
    obtain ⟨k, z, hz, hzk⟩ := isTopologicallyTransitive_iff_preimage.mp hTrans {x₀} (T ⁻¹' {x₀})
      hx₀_open (Set.singleton_nonempty x₀) (hx₀_open.preimage hT) hpre_ne
    rw [Set.mem_singleton_iff.mp hz, Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff,
      ← Function.iterate_succ_apply' T k x₀] at hzk
    let p := k + 1
    have hp_pos : 0 < p := Nat.succ_pos k
    have horbit_eq : (Set.range fun j : ℕ ↦ T^[j] x₀) =
        (fun j : ℕ ↦ T^[j] x₀) '' (Finset.range p : Set ℕ) :=
      Subset.antisymm (fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨j % p,
        Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt j hp_pos)),
        (iterate_mod_eq_iterate hzk j).symm⟩) (Set.image_subset_range _ _)
    have horbit_closed : IsClosed (Set.range fun j : ℕ ↦ T^[j] x₀) :=
      horbit_eq ▸ ((Finset.finite_toSet _).image _).isClosed
    have horbit_dense : Dense (Set.range fun j : ℕ ↦ T^[j] x₀) :=
      dense_iff_inter_open.mpr fun U hU hUne ↦ by
        obtain ⟨r, u, hu, hur⟩ := isTopologicallyTransitive_iff_preimage.mp hTrans {x₀} U hx₀_open
          (Set.singleton_nonempty x₀) hU hUne
        exact ⟨T^[r] x₀, Set.mem_singleton_iff.mp hu ▸ hur, r, rfl⟩
    have hrange_univ : (Set.range fun j : ℕ ↦ T^[j] x₀) = Set.univ := by
      rw [← horbit_closed.closure_eq, horbit_dense.closure_eq]
    have htrans_univ : {x : X | IsTransitivePoint T x} = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      have hx_mem : x ∈ Set.range fun j : ℕ ↦ T^[j] x₀ := hrange_univ ▸ Set.mem_univ x
      obtain ⟨j, rfl⟩ := hx_mem
      have hsub_range : (Set.range fun n : ℕ ↦ T^[n] (T^[j] x₀)) = Set.univ := by
        refine Set.eq_univ_of_forall fun y ↦ ?_
        obtain ⟨r, rfl⟩ := hrange_univ ▸ Set.mem_univ y
        have hj_mod : j % p < p := Nat.mod_lt j hp_pos
        refine ⟨r + (p - j % p), ?_⟩
        dsimp only
        rw [iterate_mod_eq_iterate hzk j, ← Function.iterate_add_apply, add_assoc,
          Nat.sub_add_cancel hj_mod.le, add_comm r p, ← one_mul p,
          iterate_add_mul_period hzk 1 r]
      rw [Set.mem_ofPred_eq, isTransitivePoint_iff, hsub_range]
      exact dense_univ
    have hsurj : Function.Surjective T := fun y ↦ by
      obtain ⟨r, rfl⟩ := hrange_univ ▸ Set.mem_univ y
      dsimp only
      rw [iterate_mod_eq_iterate hzk r]
      rcases Nat.eq_zero_or_pos (r % p) with hr0 | hr_pos
      · rw [hr0, Function.iterate_zero_apply]
        exact ⟨T^[k] x₀, by simpa [p, Function.iterate_succ_apply'] using hzk⟩
      · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr_pos)
        exact ⟨T^[r'] x₀, by rw [hr', Function.iterate_succ_apply']⟩
    exact ⟨x₀, p, hp_pos, hzk, hrange_univ, htrans_univ, hsurj⟩

private lemma preimage_setOf_isTransitivePoint_of_forall_not_isOpen_singleton {X : Type*}
    [TopologicalSpace X] [T1Space X] (T : X → X) (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    T ⁻¹' {x : X | IsTransitivePoint T x} = {x : X | IsTransitivePoint T x} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, isTransitivePoint_iff]
  refine ⟨fun hx ↦ hx.mono ?_, fun hx ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, (Function.iterate_succ_apply T n x).symm⟩
  · rw [dense_iff_inter_open]
    intro V hV ⟨v, hv⟩
    have hV_ne_sing : V ≠ {x} := fun heq ↦ hno x (heq ▸ hV)
    have hVs_ne : (V \ {x}).Nonempty := by
      by_cases hvx : v = x
      · by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hV_ne_sing (Subset.antisymm hemp (Set.singleton_subset_iff.mpr (hvx ▸ hv)))
      · exact ⟨v, hv, hvx⟩
    obtain ⟨_, ⟨hyV, hy_ne⟩, n, rfl⟩ :=
      hx.inter_open_nonempty (V \ {x}) (hV.sdiff isClosed_singleton) hVs_ne
    have hn_ne : n ≠ 0 := by rintro rfl; exact hy_ne rfl
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    exact ⟨T^[m] (T x), by simpa [Function.iterate_succ_apply] using hyV, m, rfl⟩

/-- For a continuous topologically transitive map `T : X → X` on a $T_1$ space `X`, the set of
transitive points is strictly backward `T`-invariant:
$T^{-1}(\mathrm{Trans}(X, T)) = \mathrm{Trans}(X, T)$. -/
theorem preimage_setOf_isTransitivePoint {X : Type*} [TopologicalSpace X] [T1Space X]
    {T : X → X} (hT : Continuous T) (hTrans : IsTopologicallyTransitive T) :
    T ⁻¹' {x : X | IsTransitivePoint T x} = {x : X | IsTransitivePoint T x} := by
  by_cases hiso : ∃ x₀ : X, IsOpen ({x₀} : Set X)
  · obtain ⟨_, _, _, _, _, htrans_univ, _⟩ :=
      exists_periodic_orbit_eq_univ_of_exists_isOpen_singleton hT hTrans hiso
    rw [htrans_univ, Set.preimage_univ]
  · push Not at hiso
    exact preimage_setOf_isTransitivePoint_of_forall_not_isOpen_singleton T hiso

/-- For a continuous topologically transitive map `T : X → X` on a second-countable compact
Hausdorff space `X`, `T` has full range (`Set.range T = Set.univ`, equivalently
`T '' Set.univ = Set.univ`). -/
theorem range_eq_univ_of_isTopologicallyTransitive {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] {T : X → X}
    (hT : Continuous T) (hTrans : IsTopologicallyTransitive T) :
    Set.range T = Set.univ := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · exact Set.eq_univ_of_forall fun x ↦ hemp.elim x
  · obtain ⟨x₀, hx₀⟩ := nonempty_setOf_isTransitivePoint hT hTrans
    have hTx₀ : IsTransitivePoint T (T x₀) := by
      change x₀ ∈ T ⁻¹' {x : X | IsTransitivePoint T x}
      rw [preimage_setOf_isTransitivePoint hT hTrans]; exact hx₀
    have hdense_range : Dense (Set.range T) := (isTransitivePoint_iff.mp hTx₀).mono <| by
      rintro _ ⟨n, rfl⟩; exact ⟨T^[n] x₀, (Function.iterate_succ_apply' T n x₀).symm⟩
    have hcl_eq : IsClosed (Set.range T) := by
      simpa only [Set.image_univ] using (isCompact_univ.image hT).isClosed
    rw [← hcl_eq.closure_eq, hdense_range.closure_eq]

/-- Every continuous topologically transitive self-map of a second-countable compact Hausdorff
space is surjective. -/
theorem surjective_of_isTopologicallyTransitive {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] {T : X → X} (hT : Continuous T)
    (hTrans : IsTopologicallyTransitive T) : Function.Surjective T :=
  Set.range_eq_univ.mp (range_eq_univ_of_isTopologicallyTransitive hT hTrans)

/-- For a continuous topologically transitive map `T : X → X` on a second-countable compact
Hausdorff space `X`, the set of transitive points is strictly forward `T`-invariant:
$T(\mathrm{Trans}(X, T)) = \mathrm{Trans}(X, T)$. -/
theorem image_setOf_isTransitivePoint {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] {T : X → X} (hT : Continuous T)
    (hTrans : IsTopologicallyTransitive T) :
    T '' {x : X | IsTransitivePoint T x} = {x : X | IsTransitivePoint T x} := by
  conv_lhs => rw [← preimage_setOf_isTransitivePoint hT hTrans]
  exact Set.image_preimage_eq _ (surjective_of_isTopologicallyTransitive hT hTrans)
end TransitivePoints

/-! ### 3. Full-Support Ergodic Measures and Full-Measure Transitivity -/
section ErgodicFullSupport

/-- On a second-countable space with measurable open sets, `{x : X | IsTransitivePoint T x}` is
measurable for every continuous map `T : X → X`. -/
theorem measurableSet_setOf_isTransitivePoint {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {T : X → X} (hT : Continuous T) :
    MeasurableSet {x : X | IsTransitivePoint T x} :=
  (isGδ_setOf_isTransitivePoint hT).measurableSet

private lemma ae_isTransitivePoint_of_ergodic_support_eq_univ {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {T : X → X} {μ : ProbabilityMeasure X} (hμ : μ ∈ ergodicProbMeasures T)
    (hsupp : (μ : Measure X).support = Set.univ) :
    ∀ᵐ x ∂(μ : Measure X), x ∈ {x : X | IsTransitivePoint T x} := by
  have hErg : Ergodic T (μ : Measure X) := mem_ergodicProbMeasures_iff.mp hμ
  have : (μ : Measure X).IsOpenPosMeasure :=
    (support_eq_univ_iff_isOpenPosMeasure (μ : Measure X)).mp hsupp
  have : Countable (TopologicalSpace.countableBasis X) :=
    (TopologicalSpace.countable_countableBasis X).to_subtype
  have hbasis_ae : ∀ b : TopologicalSpace.countableBasis X,
      ∀ᵐ x ∂(μ : Measure X),
        Tendsto (fun n ↦ birkhoffAverage ℝ T (b.1.indicator (1 : X → ℝ)) n x) atTop
          (𝓝 ((μ : Measure X).real b.1)) := fun b ↦
    hErg.ae_tendsto_birkhoffAverage_indicator_prob
      (TopologicalSpace.isOpen_of_mem_countableBasis b.2).measurableSet
  filter_upwards [ae_all_iff.mpr hbasis_ae] with x hx
  change x ∈ {x : X | IsTransitivePoint T x}
  rw [setOf_isTransitivePoint_eq_iInter_countableBasis T, Set.mem_iInter]; intro b
  have hb_pos : 0 < (μ : Measure X) b.1 :=
    (TopologicalSpace.isOpen_of_mem_countableBasis b.2).measure_pos (μ : Measure X)
      (TopologicalSpace.nonempty_of_mem_countableBasis b.2)
  have hb_real_pos : 0 < (μ : Measure X).real b.1 :=
    ENNReal.toReal_pos hb_pos.ne' (measure_ne_top _ _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hx b) (Ioi_mem_nhds hb_real_pos))
  have havg_pos : 0 < birkhoffAverage ℝ T (b.1.indicator (1 : X → ℝ)) (max N 1) x :=
    Set.mem_Ioi.mp (hN (max N 1) (le_max_left N 1))
  have hsum_pos : 0 < ∑ k ∈ Finset.range (max N 1), b.1.indicator (1 : X → ℝ) (T^[k] x) := by
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul] at havg_pos
    exact pos_of_mul_pos_right havg_pos (by positivity)
  have hex : ∃ k ∈ Finset.range (max N 1), b.1.indicator (1 : X → ℝ) (T^[k] x) ≠ 0 := by
    by_contra hnone; push Not at hnone
    rw [Finset.sum_eq_zero hnone] at hsum_pos; exact lt_irrefl 0 hsum_pos
  obtain ⟨k, _, hk_ne⟩ := hex
  exact Set.mem_iUnion.mpr ⟨k, by
    rw [Set.mem_preimage]; by_contra hnot; exact hk_ne (Set.indicator_of_notMem hnot _)⟩

/-- If `μ ∈ ergodicProbMeasures T` has full support `(μ : Measure X).support = Set.univ` on a
second-countable space with measurable open sets, then
`(μ : Measure X) {x | IsTransitivePoint T x} = 1`. -/
theorem measure_setOf_isTransitivePoint_of_ergodic_support_eq_univ {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ ergodicProbMeasures T) (hsupp : (μ : Measure X).support = Set.univ) :
    (μ : Measure X) {x : X | IsTransitivePoint T x} = 1 := by
  have hnull : (μ : Measure X) ({x : X | IsTransitivePoint T x}ᶜ) = 0 :=
    ae_iff.mp (ae_isTransitivePoint_of_ergodic_support_eq_univ hμ hsupp)
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = (μ : Measure X) Set.univ := measure_univ.symm
    _ = (μ : Measure X) ({x : X | IsTransitivePoint T x} ∪
          {x : X | IsTransitivePoint T x}ᶜ) := by rw [Set.union_compl_self]
    _ ≤ (μ : Measure X) {x : X | IsTransitivePoint T x} +
          (μ : Measure X) ({x : X | IsTransitivePoint T x}ᶜ) := measure_union_le _ _
    _ = (μ : Measure X) {x : X | IsTransitivePoint T x} := by rw [hnull, add_zero]

/-- If `T` admits an ergodic invariant probability measure with full support, then `T` is
topologically transitive. -/
theorem isTopologicallyTransitive_of_ergodic_support_eq_univ {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ ergodicProbMeasures T) (hsupp : (μ : Measure X).support = Set.univ) :
    IsTopologicallyTransitive T := by
  have : (μ : Measure X).IsOpenPosMeasure :=
    (support_eq_univ_iff_isOpenPosMeasure (μ : Measure X)).mp hsupp
  have hnull : (μ : Measure X) ({x : X | IsTransitivePoint T x}ᶜ) = 0 :=
    ae_iff.mp (ae_isTransitivePoint_of_ergodic_support_eq_univ hμ hsupp)
  rw [isTopologicallyTransitive_iff]; intro U V hU hUne hV hVne
  have hU_pos : 0 < (μ : Measure X) U := hU.measure_pos (μ : Measure X) hUne
  have hUx : (U ∩ {x : X | IsTransitivePoint T x}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.inter_comm] at hemp
    exact hU_pos.ne' (measure_mono_null (Set.subset_compl_iff_disjoint_left.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hemp)) hnull)
  obtain ⟨x, hxU, hxTrans⟩ := hUx
  obtain ⟨_, hyV, n, rfl⟩ := (isTransitivePoint_iff.mp hxTrans).inter_open_nonempty V hV hVne
  exact ⟨n, T^[n] x, ⟨x, hxU, rfl⟩, hyV⟩
end ErgodicFullSupport

/-! ### 4. Invariant Measure Realizing the Measure Center -/
section MeasureCenterRealization

/-- On a nonempty second-countable compact Hausdorff Borel space, every continuous map
`T : X → X` admits an invariant probability measure `ν ∈ invariantProbMeasures T` whose
topological support equals `PaperLib.Dynamics.measureCenter T`. -/
theorem exists_invariantProbMeasure_support_eq_measureCenter {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) :
    ∃ ν ∈ invariantProbMeasures T, (ν : Measure X).support = measureCenter T := by
  classical
  obtain ⟨μ₀, hμ₀⟩ := nonempty_invariantProbMeasures hT
  let μSub : TopologicalSpace.countableBasis X → ProbabilityMeasure X := fun b ↦
    if h : (b.1 ∩ measureCenter T).Nonempty then
      ((mem_measureCenter_iff_forall_isOpen.mp h.some_mem.2) b.1
        (TopologicalSpace.isOpen_of_mem_countableBasis b.2) h.some_mem.1).choose
    else μ₀
  let μSeq : ℕ → ProbabilityMeasure X := fun k ↦
    match Encodable.decode (α := TopologicalSpace.countableBasis X) k with
    | some b => μSub b
    | none => μ₀
  have hμSub_inv : ∀ b : TopologicalSpace.countableBasis X, μSub b ∈ invariantProbMeasures T :=
    fun b ↦ by
      dsimp only [μSub]
      split_ifs with hne
      · exact ((mem_measureCenter_iff_forall_isOpen.mp hne.some_mem.2) b.1
          (TopologicalSpace.isOpen_of_mem_countableBasis b.2) hne.some_mem.1).choose_spec.1
      · exact hμ₀
  have hμSeq_inv : ∀ k : ℕ, μSeq k ∈ invariantProbMeasures T := fun k ↦ by
    dsimp only [μSeq]
    cases Encodable.decode (α := TopologicalSpace.countableBasis X) k with
    | none => exact hμ₀
    | some b => exact hμSub_inv b
  let w : ℕ → ℝ≥0∞ := fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1)
  have hw_sum : ∑' k : ℕ, w k = 1 := by
    have hgeom : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k = 2 := by
      rw [ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
        rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by norm_num)]
      rw [hsub, inv_inv]
    calc ∑' k : ℕ, w k
        = ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k := tsum_congr fun k ↦ pow_succ' _ k
      _ = (2 : ℝ≥0∞)⁻¹ * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.tsum_mul_left
      _ = (2 : ℝ≥0∞)⁻¹ * 2 := by rw [hgeom]
      _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let νMeas : Measure X := Measure.sum fun k : ℕ ↦ w k • (μSeq k : Measure X)
  have hν_prob : IsProbabilityMeasure νMeas := ⟨by
    simp only [νMeas, Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
      measure_univ, mul_one, hw_sum]⟩
  let ν : ProbabilityMeasure X := ⟨νMeas, hν_prob⟩
  have hν_inv : ν ∈ invariantProbMeasures T := by
    refine ⟨hT.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hT.measurable hs]
    simp only [ν, ProbabilityMeasure.coe_mk, νMeas,
      Measure.sum_apply _ (hs.preimage hT.measurable), Measure.sum_apply _ hs,
      smul_apply, smul_eq_mul]
    exact tsum_congr fun k ↦ by rw [(hμSeq_inv k).measure_preimage hs.nullMeasurableSet]
  refine ⟨ν, hν_inv, Subset.antisymm (measure_support_subset_measureCenter hν_inv) ?_⟩
  rw [Measure.support_eq_forall_isOpen]
  intro x hxC U hxU hUo
  obtain ⟨b, hb_mem, hxb, hbU⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).isOpen_iff.mp hUo x hxU
  let k := Encodable.encode (⟨b, hb_mem⟩ : TopologicalSpace.countableBasis X)
  have hne_b : (b ∩ measureCenter T).Nonempty := ⟨x, hxb, hxC⟩
  have hμk_pos : 0 < (μSeq k : Measure X) b := by
    have hseq_eq : μSeq k = μSub ⟨b, hb_mem⟩ := by dsimp only [μSeq, k]; rw [Encodable.encodek]
    rw [hseq_eq]; dsimp only [μSub]; rw [dite_eq_left hne_b]
    exact ((mem_measureCenter_iff_forall_isOpen.mp hne_b.some_mem.2) b
      (TopologicalSpace.isOpen_of_mem_countableBasis hb_mem) hne_b.some_mem.1).choose_spec.2
  have hw_pos : 0 < w k := ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _
  have hterm_pos : 0 < (w k • (μSeq k : Measure X)) b := ENNReal.mul_pos hw_pos.ne' hμk_pos.ne'
  exact hterm_pos.trans_le
    ((Measure.le_sum (fun j ↦ w j • (μSeq j : Measure X)) k b).trans (measure_mono hbU))
end MeasureCenterRealization

/-! ### 5. $G_\delta$-ness of Ergodic Measures and Full-Support Dichotomy -/
section ErgodicAndFullSupportGDelta
private noncomputable def convexCombProbMeasure {X : Type*} [MeasurableSpace X]
    {a b : ℝ≥0} (hab : a + b = 1) (μ₁ μ₂ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨a • (μ₁ : Measure X) + b • (μ₂ : Measure X), ⟨by
    simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩⟩

private lemma integral_convexCombProbMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {a b : ℝ≥0} (hab : a + b = 1) (μ₁ μ₂ : ProbabilityMeasure X)
    (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(convexCombProbMeasure hab μ₁ μ₂ : Measure X) =
      (a : ℝ) * ∫ x, f x ∂(μ₁ : Measure X) + (b : ℝ) * ∫ x, f x ∂(μ₂ : Measure X) := by
  change ∫ x, f x ∂(a • (μ₁ : Measure X) + b • (μ₂ : Measure X)) = _
  have h1 : Integrable f (a • (μ₁ : Measure X)) :=
    (BoundedContinuousFunction.integrable (μ₁ : Measure X) f).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable f (b • (μ₂ : Measure X)) :=
    (BoundedContinuousFunction.integrable (μ₂ : Measure X) f).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure h1 h2, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  simp [NNReal.smul_def]

private lemma toWeakDualBCF_convexCombProbMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {a b : ℝ≥0} (hab : a + b = 1)
    (μ₁ μ₂ : ProbabilityMeasure X) :
    (convexCombProbMeasure hab μ₁ μ₂).toWeakDualBCF =
      (a : ℝ) • μ₁.toWeakDualBCF + (b : ℝ) • μ₂.toWeakDualBCF := by
  refine WeakDual.toStrongDual.injective (DFunLike.ext _ _ fun f ↦ ?_)
  simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
    ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul]
  exact integral_convexCombProbMeasure hab μ₁ μ₂ f

private lemma convexCombProbMeasure_mem_invariantProbMeasures {X : Type*} [MeasurableSpace X]
    {T : X → X} {a b : ℝ≥0} (hab : a + b = 1) {μ₁ μ₂ : ProbabilityMeasure X}
    (hμ₁ : μ₁ ∈ invariantProbMeasures T) (hμ₂ : μ₂ ∈ invariantProbMeasures T) :
    convexCombProbMeasure hab μ₁ μ₂ ∈ invariantProbMeasures T := by
  obtain ⟨ν, hν, hνeq⟩ := convex_toMeasure_image_invariantProbMeasures T
    ⟨μ₁, hμ₁, rfl⟩ ⟨μ₂, hμ₂, rfl⟩ a.coe_nonneg b.coe_nonneg hab
  have hmeq : (ν : Measure X) = (convexCombProbMeasure hab μ₁ μ₂ : Measure X) := hνeq
  exact ProbabilityMeasure.toMeasure_injective hmeq ▸ hν

private noncomputable def midProbMeasure {X : Type*} [MeasurableSpace X]
    (μ₁ μ₂ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  convexCombProbMeasure (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1) μ₁ μ₂

private lemma continuous_midProbMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] :
    Continuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦ midProbMeasure p.1 p.2) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]; intro f
  have heq : (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      ∫ x, f x ∂(midProbMeasure p.1 p.2 : Measure X)) =
      fun p ↦ (2⁻¹ : ℝ) * ∫ x, f x ∂(p.1 : Measure X) +
        (2⁻¹ : ℝ) * ∫ x, f x ∂(p.2 : Measure X) := funext fun p ↦ by
    simpa [midProbMeasure] using
      integral_convexCombProbMeasure (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1) p.1 p.2 f
  rw [heq]
  exact ((continuous_const.mul
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_fst)).add
    (continuous_const.mul
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_snd)))

/-- On a compact Hausdorff Borel space with `HasOuterApproxClosed`, the subtype
`Dynamics.invariantProbMeasures T` is a Baire space for every continuous map `T : X → X`. -/
theorem baireSpace_invariantProbMeasures {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) : BaireSpace (invariantProbMeasures T) := by
  have : CompactSpace (invariantProbMeasures T) :=
    isCompact_iff_compactSpace.mp (isCompact_invariantProbMeasures hT)
  exact BaireSpace.of_t2Space_locallyCompactSpace

private lemma ergodicProbMeasures_eq_inter_closed_compl {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) :
    ∃ F : ℕ → Set (ProbabilityMeasure X),
      (∀ n, IsClosed (F n)) ∧
      ergodicProbMeasures T = invariantProbMeasures T ∩ ⋂ n : ℕ, (F n)ᶜ := by
  obtain ⟨γ, -, hd⟩ := isWeakStarMetric_weakStarSeqDist (X := X)
  let d := weakStarSeqDist γ
  let K : ℕ → Set (ProbabilityMeasure X × ProbabilityMeasure X) := fun n ↦
    (invariantProbMeasures T ×ˢ invariantProbMeasures T) ∩
      {p : ProbabilityMeasure X × ProbabilityMeasure X | 1 / ((n : ℝ) + 1) ≤ d p.1 p.2}
  let F : ℕ → Set (ProbabilityMeasure X) := fun n ↦
    (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦ midProbMeasure p.1 p.2) '' K n
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦ by
    have hK_cpt : IsCompact (K n) :=
      ((isCompact_invariantProbMeasures hT).prod (isCompact_invariantProbMeasures hT)).inter_right
        (isClosed_le continuous_const hd.continuous)
    exact (hK_cpt.image continuous_midProbMeasure).isClosed
  have hUnion : (⋃ n : ℕ, F n) = invariantProbMeasures T \ ergodicProbMeasures T := by
    ext μ; simp only [Set.mem_iUnion, Set.mem_sdiff, mem_ergodicProbMeasures_iff_mem_extremePoints]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, ⟨μ₁, μ₂⟩, ⟨⟨hμ₁, hμ₂⟩, hdist⟩, rfl⟩
      refine ⟨convexCombProbMeasure_mem_invariantProbMeasures _ hμ₁ hμ₂, fun hext ↦ ?_⟩
      have hne12 : μ₁ ≠ μ₂ := fun heq ↦ by
        change 1 / ((n : ℝ) + 1) ≤ weakStarSeqDist γ μ₁ μ₂ at hdist
        rw [heq, hd.self] at hdist; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hdual : (midProbMeasure μ₁ μ₂).toWeakDualBCF =
          ((2⁻¹ : ℝ) • μ₁.toWeakDualBCF + (2⁻¹ : ℝ) • μ₂.toWeakDualBCF) := by
        simpa [midProbMeasure] using toWeakDualBCF_convexCombProbMeasure
          (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1) μ₁ μ₂
      have hleft := (mem_extremePoints_iff_left.mp hext).2 μ₁.toWeakDualBCF ⟨μ₁, hμ₁, rfl⟩
        μ₂.toWeakDualBCF ⟨μ₂, hμ₂, rfl⟩
        ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, hdual.symm⟩
      have h1 : (2 : ℝ)⁻¹ • μ₁.toWeakDualBCF + (2 : ℝ)⁻¹ • μ₂.toWeakDualBCF =
          μ₁.toWeakDualBCF := hdual.symm.trans hleft.symm
      have hsub : (2 : ℝ)⁻¹ • (μ₁.toWeakDualBCF - μ₂.toWeakDualBCF) = 0 := by
        have h2 : (2 : ℝ)⁻¹ • μ₁.toWeakDualBCF - (2 : ℝ)⁻¹ • μ₂.toWeakDualBCF =
            ((2 : ℝ)⁻¹ + 2⁻¹) • μ₁.toWeakDualBCF -
              ((2 : ℝ)⁻¹ • μ₁.toWeakDualBCF + (2 : ℝ)⁻¹ • μ₂.toWeakDualBCF) := by
          rw [add_smul]; abel
        rw [smul_sub, h2, show (2 : ℝ)⁻¹ + 2⁻¹ = (1 : ℝ) by norm_num, one_smul, h1, sub_self]
      exact hne12 (injective_toWeakDualBCF
        (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))))
    · rintro ⟨hμ, hnot_ext⟩
      rw [mem_extremePoints_iff_left] at hnot_ext; push Not at hnot_ext
      obtain ⟨_, ⟨μ₁, hμ₁, rfl⟩, _, ⟨μ₂, hμ₂, rfl⟩, ⟨a, b, ha, hb, hab, hcomb⟩, hne_x⟩ :=
        hnot_ext ⟨μ, hμ, rfl⟩
      have hne12 : μ₁ ≠ μ₂ := by rintro rfl; apply hne_x; rw [← hcomb, ← add_smul, hab, one_smul]
      obtain ⟨ν₁, ν₂, c, hν₁, hν₂, hne_ν, hc_pos, hc_le, hcomb_c⟩ :
          ∃ (ν₁ ν₂ : ProbabilityMeasure X) (c : ℝ),
            ν₁ ∈ invariantProbMeasures T ∧ ν₂ ∈ invariantProbMeasures T ∧ ν₁ ≠ ν₂ ∧
            0 < c ∧ c ≤ 1 / 2 ∧ c • ν₁.toWeakDualBCF + (1 - c) • ν₂.toWeakDualBCF =
              μ.toWeakDualBCF := by
        by_cases ha_le : a ≤ 1 / 2
        · exact ⟨μ₁, μ₂, a, hμ₁, hμ₂, hne12, ha, ha_le, by rwa [show 1 - a = b by linarith]⟩
        · exact ⟨μ₂, μ₁, b, hμ₂, hμ₁, hne12.symm, hb, by linarith,
            by rw [show 1 - b = a by linarith, add_comm]; exact hcomb⟩
      let t₁ : ℝ≥0 := ⟨2 * c, by linarith⟩
      let t₂ : ℝ≥0 := ⟨1 - 2 * c, by linarith⟩
      have ht_sum : t₁ + t₂ = 1 := Subtype.ext (by change 2 * c + (1 - 2 * c) = 1; ring)
      let η := convexCombProbMeasure ht_sum ν₁ ν₂
      have hη_inv : η ∈ invariantProbMeasures T :=
        convexCombProbMeasure_mem_invariantProbMeasures ht_sum hν₁ hν₂
      have hη_ne : η ≠ ν₂ := fun heq ↦ by
        have h1 := toWeakDualBCF_convexCombProbMeasure ht_sum ν₁ ν₂
        change η.toWeakDualBCF = (2 * c) • ν₁.toWeakDualBCF + (1 - 2 * c) • ν₂.toWeakDualBCF at h1
        rw [heq] at h1
        have hsub : (2 * c) • (ν₁.toWeakDualBCF - ν₂.toWeakDualBCF) = 0 := by
          have h2 : (2 * c) • ν₁.toWeakDualBCF - (2 * c) • ν₂.toWeakDualBCF =
              ((2 * c) • ν₁.toWeakDualBCF + (1 - 2 * c) • ν₂.toWeakDualBCF) -
                ν₂.toWeakDualBCF := by rw [sub_smul, one_smul]; abel
          rw [smul_sub, h2, h1.symm, sub_self]
        exact hne_ν (injective_toWeakDualBCF
          (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by linarith))))
      have hmid_eq : midProbMeasure η ν₂ = μ := by
        apply injective_toWeakDualBCF
        have h1 := toWeakDualBCF_convexCombProbMeasure
          (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1) η ν₂
        have h2 := toWeakDualBCF_convexCombProbMeasure ht_sum ν₁ ν₂
        change (midProbMeasure η ν₂).toWeakDualBCF = _ at h1
        have ht1 : (t₁ : ℝ) = 2 * c := rfl
        have ht2 : (t₂ : ℝ) = 1 - 2 * c := rfl
        rw [h1, h2, ht1, ht2]; simp only [NNReal.coe_inv, NNReal.coe_ofNat]
        rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, ← hcomb_c]
        congr 1 <;> (congr 1; ring)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hd.pos_of_ne hη_ne)
      exact ⟨n, ⟨η, ν₂⟩, ⟨⟨hη_inv, hν₂⟩, hn.le⟩, hmid_eq⟩
  refine ⟨F, hF_closed, ?_⟩
  ext μ
  have hsub := ergodicProbMeasures_subset_invariantProbMeasures T
  have hnot : μ ∈ ergodicProbMeasures T ↔ μ ∈ invariantProbMeasures T ∧ μ ∉ (⋃ n : ℕ, F n) := by
    rw [hUnion, Set.mem_sdiff]
    exact ⟨fun h ↦ ⟨hsub h, fun hmem ↦ hmem.2 h⟩, fun ⟨h1, h2⟩ ↦ by
      by_contra hnot; exact h2 ⟨h1, hnot⟩⟩
  simpa only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    using hnot

/-- On a compact metric Borel space, the ergodic locus is a $G_\delta$ subset of the subtype
`Dynamics.invariantProbMeasures T` for every continuous map `T : X → X`. -/
theorem isGδ_subtype_ergodicProbMeasures {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) :
    IsGδ (((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹' ergodicProbMeasures T) := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · have : IsEmpty (invariantProbMeasures T) := ⟨fun μ ↦ hemp.elim μ.1.nonempty.some⟩
    rw [Set.eq_empty_of_isEmpty (((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹'
      ergodicProbMeasures T)]; exact IsGδ.empty
  · obtain ⟨F, hF_closed, hF_eq⟩ := ergodicProbMeasures_eq_inter_closed_compl hT
    have heq : ((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹' ergodicProbMeasures T =
        ⋂ n : ℕ, ((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹' (F n)ᶜ := by
      rw [hF_eq]; ext ⟨μ, hμ⟩; simp
    rw [heq]
    exact IsGδ.iInter_of_isOpen fun n ↦ (hF_closed n).isOpen_compl.preimage continuous_subtype_val

/-- On a compact metric Borel space, `Dynamics.ergodicProbMeasures T` is a $G_\delta$ subset of
`MeasureTheory.ProbabilityMeasure X` for every continuous map `T : X → X`. -/
theorem isGδ_ergodicProbMeasures {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) :
    IsGδ (ergodicProbMeasures T) := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · have : IsEmpty (ProbabilityMeasure X) := ⟨fun μ ↦ hemp.elim μ.nonempty.some⟩
    rw [Set.eq_empty_of_isEmpty (ergodicProbMeasures T)]; exact IsGδ.empty
  · obtain ⟨F, hF_closed, hF_eq⟩ := ergodicProbMeasures_eq_inter_closed_compl hT
    rw [hF_eq]
    exact (isClosed_invariantProbMeasures hT).isGδ.inter
      (IsGδ.iInter_of_isOpen fun n ↦ (hF_closed n).isOpen_compl)

private lemma isOpen_setOf_measure_pos_of_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {U : Set X} (hU : IsOpen U) :
    IsOpen {μ : ProbabilityMeasure X | 0 < (μ : Measure X) U} := by
  rw [← isClosed_compl_iff]
  have heq : ({μ : ProbabilityMeasure X | 0 < (μ : Measure X) U})ᶜ =
      {μ : ProbabilityMeasure X | (μ : Measure X) U = 0} := by ext μ; simp [pos_iff_ne_zero]
  rw [heq, ← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun μ hμ ↦ ?_) subset_closure
  have : (𝓝[{ν : ProbabilityMeasure X | (ν : Measure X) U = 0}] μ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hμ
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (L := 𝓝[{ν : ProbabilityMeasure X | (ν : Measure X) U = 0}] μ)
    (μs := id) continuousWithinAt_id.tendsto hU
  have hzero : (𝓝[{ν : ProbabilityMeasure X | (ν : Measure X) U = 0}] μ).liminf
      (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) U) = 0 := by
    rw [Filter.liminf_congr (self_mem_nhdsWithin :
        (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) U) =ᶠ[_] fun _ ↦ 0), Filter.liminf_const]
  change (μ : Measure X) U ≤ (𝓝[{ν : ProbabilityMeasure X | (ν : Measure X) U = 0}] μ).liminf
    (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) U) at hle
  exact le_zero_iff.mp (hzero ▸ hle)

private lemma fullSupportInvariantProbMeasures_eq_inter_countableBasis {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] (T : X → X) :
    fullSupportInvariantProbMeasures T = invariantProbMeasures T ∩
      ⋂ b : TopologicalSpace.countableBasis X,
        {μ : ProbabilityMeasure X | 0 < (μ : Measure X) b.1} := by
  ext μ; simp only [mem_fullSupportInvariantProbMeasures_iff, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq, support_eq_univ_iff_isOpenPosMeasure]
  refine and_congr_right fun _ ↦ ⟨fun hpos b ↦ ?_, fun hb ↦ ⟨fun U hU ⟨x, hxU⟩ ↦ ?_⟩⟩
  · exact (TopologicalSpace.isOpen_of_mem_countableBasis b.2).measure_pos _
      (TopologicalSpace.nonempty_of_mem_countableBasis b.2)
  · obtain ⟨b, hb_mem, _, hbU⟩ := (TopologicalSpace.isBasis_countableBasis X).isOpen_iff.mp hU x hxU
    exact ((hb ⟨b, hb_mem⟩).trans_le (measure_mono hbU)).ne'

/-- On a second-countable space with `HasOuterApproxClosed` and measurable open sets, the
full-support locus `PaperLib.Dynamics.fullSupportInvariantProbMeasures T` is a $G_\delta$ subset
of `Dynamics.invariantProbMeasures T`. -/
theorem isGδ_subtype_fullSupportInvariantProbMeasures {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [HasOuterApproxClosed X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) :
    IsGδ (((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹'
      fullSupportInvariantProbMeasures T) := by
  have heq : ((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹'
      fullSupportInvariantProbMeasures T = ⋂ b : TopologicalSpace.countableBasis X,
        ((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹'
          {μ : ProbabilityMeasure X | 0 < (μ : Measure X) b.1} := by
    rw [fullSupportInvariantProbMeasures_eq_inter_countableBasis T]; ext ⟨μ, hμ⟩; simp
  have : Countable (TopologicalSpace.countableBasis X) :=
    (TopologicalSpace.countable_countableBasis X).to_subtype
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun b ↦
    (isOpen_setOf_measure_pos_of_isOpen
      (TopologicalSpace.isOpen_of_mem_countableBasis b.2)).preimage continuous_subtype_val

/-- On a second-countable pseudometrizable Borel space, for any continuous map `T : X → X`,
`PaperLib.Dynamics.fullSupportInvariantProbMeasures T` is a $G_\delta$ subset of
`MeasureTheory.ProbabilityMeasure X`. -/
theorem isGδ_fullSupportInvariantProbMeasures {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} (hT : Continuous T) :
    IsGδ (fullSupportInvariantProbMeasures T) := by
  rw [fullSupportInvariantProbMeasures_eq_inter_countableBasis T]
  have : Countable (TopologicalSpace.countableBasis X) :=
    (TopologicalSpace.countable_countableBasis X).to_subtype
  exact (isClosed_invariantProbMeasures hT).isGδ.inter <| IsGδ.iInter_of_isOpen fun b ↦
    isOpen_setOf_measure_pos_of_isOpen (TopologicalSpace.isOpen_of_mem_countableBasis b.2)

/-- Dichotomy for full-support invariant probability measures:
`PaperLib.Dynamics.fullSupportInvariantProbMeasures T` is either empty or residual in
`Dynamics.invariantProbMeasures T`. -/
theorem empty_or_residual_fullSupportInvariantProbMeasures {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [HasOuterApproxClosed X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) :
    fullSupportInvariantProbMeasures T = ∅ ∨
      (((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹'
        fullSupportInvariantProbMeasures T) ∈ residual (invariantProbMeasures T) := by
  rcases (fullSupportInvariantProbMeasures T).eq_empty_or_nonempty with hemp | hne
  · exact Or.inl hemp
  · refine Or.inr ?_
    rcases hne with ⟨ν, hν_inv, hν_supp⟩
    have hν_pos : (ν : Measure X).IsOpenPosMeasure :=
      (support_eq_univ_iff_isOpenPosMeasure (ν : Measure X)).mp hν_supp
    refine residual_of_dense_Gδ (isGδ_subtype_fullSupportInvariantProbMeasures T) ?_
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; rintro ⟨μ, hμ_inv⟩
    let t : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 2)⁻¹
    let s : ℕ → ℝ≥0 := fun n ↦ 1 - t n
    have ht_le : ∀ n : ℕ, t n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀
      (le_trans (by norm_num : (1 : ℝ≥0) ≤ 2) le_add_self)
    have hst : ∀ n : ℕ, s n + t n = 1 := fun n ↦ tsub_add_cancel_of_le (ht_le n)
    let μSeq : ℕ → invariantProbMeasures T := fun n ↦ ⟨convexCombProbMeasure (hst n) μ ν,
      convexCombProbMeasure_mem_invariantProbMeasures (hst n) hμ_inv hν_inv⟩
    have hmem : ∀ n : ℕ, μSeq n ∈ (((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹'
        fullSupportInvariantProbMeasures T) := fun n ↦ by
      refine ⟨(μSeq n).2, (support_eq_univ_iff_isOpenPosMeasure _).mpr ⟨fun U hUo hUne ↦ ?_⟩⟩
      have hνU : 0 < (ν : Measure X) U := hUo.measure_pos (ν : Measure X) hUne
      have ht_pos : (0 : ℝ≥0∞) < (t n : ℝ≥0∞) := by simp only [t, ENNReal.coe_pos]; positivity
      have hle : (t n : ℝ≥0∞) * (ν : Measure X) U ≤
          ((μSeq n : ProbabilityMeasure X) : Measure X) U := by
        change (t n : ℝ≥0∞) * (ν : Measure X) U ≤ (s n • (μ : Measure X) + t n • (ν : Measure X)) U
        simp only [add_apply, Measure.coe_nnreal_smul_apply]; exact le_add_self
      exact (ENNReal.mul_pos ht_pos.ne' hνU.ne').trans_le hle |>.ne'
    have htend_val : Tendsto (fun n ↦ (μSeq n : ProbabilityMeasure X)) atTop (𝓝 μ) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
      have ht_tend : Tendsto (fun n : ℕ ↦ ((t n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
        rw [show (fun n : ℕ ↦ ((t n : ℝ≥0) : ℝ)) = fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ from
          funext fun n ↦ by simp [t]]
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hint_tend : Tendsto (fun n : ℕ ↦ (1 - (t n : ℝ)) * ∫ x, f x ∂(μ : Measure X) +
          (t n : ℝ) * ∫ x, f x ∂(ν : Measure X)) atTop
          (𝓝 ((1 - 0) * ∫ x, f x ∂(μ : Measure X) + 0 * ∫ x, f x ∂(ν : Measure X))) :=
        ((tendsto_const_nhds.sub ht_tend).mul_const _).add (ht_tend.mul_const _)
      rw [sub_zero, one_mul, zero_mul, add_zero] at hint_tend
      refine hint_tend.congr fun n ↦ ?_
      change _ = ∫ x, f x ∂(convexCombProbMeasure (hst n) μ ν : Measure X)
      rw [integral_convexCombProbMeasure (hst n) μ ν f]
      simp only [s, NNReal.coe_sub (ht_le n), NNReal.coe_one]
    exact mem_closure_of_tendsto (tendsto_subtype_rng.mpr htend_val) (Eventually.of_forall hmem)

/-- On a nonempty second-countable compact Hausdorff Borel space, if `measureCenter T = Set.univ`,
then `PaperLib.Dynamics.fullSupportInvariantProbMeasures T` is nonempty. -/
theorem nonempty_fullSupportInvariantProbMeasures_of_measureCenter_eq_univ {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (hC : measureCenter T = Set.univ) :
    (fullSupportInvariantProbMeasures T).Nonempty := by
  obtain ⟨ν, hν_inv, hν_supp⟩ := exists_invariantProbMeasure_support_eq_measureCenter hT
  exact ⟨ν, hν_inv, hν_supp.trans hC⟩

/-- On a nonempty second-countable compact Hausdorff Borel space, if `measureCenter T = Set.univ`,
then the full-support invariant measures form a residual subset of
`Dynamics.invariantProbMeasures T`. -/
theorem residual_fullSupportInvariantProbMeasures_of_measureCenter_eq_univ {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (hC : measureCenter T = Set.univ) :
    (((↑) : invariantProbMeasures T → ProbabilityMeasure X) ⁻¹'
      fullSupportInvariantProbMeasures T) ∈ residual (invariantProbMeasures T) := by
  have hne := nonempty_fullSupportInvariantProbMeasures_of_measureCenter_eq_univ hT hC
  exact (empty_or_residual_fullSupportInvariantProbMeasures T).resolve_left hne.ne_empty
end ErgodicAndFullSupportGDelta

/-! ### 6. `[Nontrivial]` Concrete Positive and Sharpness Witnesses -/
section Witnesses
private noncomputable def boolUniformMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure := ⟨by
  simp only [boolUniformMeasure, smul_apply, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

private noncomputable def boolUniformProb : ProbabilityMeasure Bool :=
  ⟨boolUniformMeasure, isProbabilityMeasure_boolUniformMeasure⟩

private noncomputable def boolDiracProb (b : Bool) : ProbabilityMeasure Bool :=
  ⟨Measure.dirac b, Measure.dirac.isProbabilityMeasure⟩

private lemma boolUniformProb_mem_invariant_not :
    boolUniformProb ∈ invariantProbMeasures Bool.not := by
  rw [mem_invariantProbMeasures_iff_map_eq (measurable_of_countable _)]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map (ν := boolUniformProb)]
  change boolUniformMeasure.map Bool.not = boolUniformMeasure
  rw [boolUniformMeasure, Measure.map_smul, Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_dirac' (measurable_of_countable _), Measure.map_dirac' (measurable_of_countable _),
    Bool.not_false, Bool.not_true, add_comm]
  exact (measurable_of_countable _).aemeasurable

private lemma boolUniformProb_mem_ergodic_not :
    boolUniformProb ∈ ergodicProbMeasures Bool.not := by
  rw [mem_ergodicProbMeasures_iff]
  refine Ergodic.of_preimage_eq boolUniformProb_mem_invariant_not fun s _ hs_pre ↦ ?_
  have hmem : ∀ b : Bool, b ∈ s ↔ (!b) ∈ s := fun b ↦ by
    change b ∈ s ↔ b ∈ Bool.not ⁻¹' s; rw [hs_pre]
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hf : false ∈ s
  · have ht : true ∈ s := (hmem false).mp hf
    have huniv : s = Set.univ := by ext b; cases b <;> simp [hf, ht]
    exact Or.inr (by simp [boolUniformProb, huniv])
  · have ht : true ∉ s := fun h ↦ hf ((hmem true).mp h)
    have hemp : s = ∅ := by ext b; cases b <;> simp [hf, ht]
    exact Or.inl (by simp [boolUniformProb, hemp])

private lemma isOpenPosMeasure_boolUniformMeasure :
    Measure.IsOpenPosMeasure boolUniformMeasure where
  open_pos U _ := fun ⟨b, hb⟩ ↦ by
    have hpos : (0 : ℝ≥0∞) < boolUniformMeasure {b} := by
      cases b <;> simp [boolUniformMeasure, Measure.dirac_apply']
    exact (hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hb))).ne'

private lemma measureCenter_bool_not_eq_univ : measureCenter Bool.not = Set.univ :=
  Set.eq_univ_of_forall fun b ↦
    measure_support_subset_measureCenter boolUniformProb_mem_invariant_not
      ((Measure.mem_support_iff_forall b).mpr fun U hU ↦ by
        change 0 < boolUniformMeasure U
        have hpos : (0 : ℝ≥0∞) < boolUniformMeasure {b} := by
          cases b <;> simp [boolUniformMeasure, Measure.dirac_apply']
        exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU))))

private lemma measureCenter_bool_id_eq_univ : measureCenter (id : Bool → Bool) = Set.univ :=
  Set.eq_univ_of_forall fun b ↦
    measure_support_subset_measureCenter (MeasurePreserving.id (boolDiracProb b : Measure Bool))
      ((Measure.mem_support_iff_forall b).mpr fun U hU ↦ by
        simp [boolDiracProb, Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)])

private lemma measureCenter_bool_const_ne_univ :
    measureCenter (fun _ : Bool ↦ false) ≠ Set.univ := by
  have hconst : measureCenter (fun _ : Bool ↦ false) ⊆ ({false} : Set Bool) :=
    isClosed_singleton.closure_subset_iff.mpr (Set.iUnion₂_subset fun μ hμ ↦
      Measure.support_subset_of_isClosed isClosed_singleton (by
        rw [mem_ae_iff]
        have hpre : ((fun _ : Bool ↦ false) ⁻¹' ({false}ᶜ : Set Bool)) = ∅ := by ext b; simp
        rw [← hμ.map_eq, Measure.map_apply (measurable_of_countable _)
          (measurableSet_singleton false).compl, hpre, measure_empty]))
  intro h
  have hmem : true ∈ ({false} : Set Bool) := hconst (h ▸ Set.mem_univ true)
  simp at hmem

/-- `[Nontrivial]` positive witness on `Bool` equipped with `Dynamics.boolDiscreteMetricSpace`:
`Bool.not` is topologically transitive, every point is transitive (with full residual locus
`Set.univ`), `boolUniformProb` is a full-support ergodic invariant measure, `measureCenter Bool.not
= Set.univ`, and `fullSupportInvariantProbMeasures Bool.not` is nonempty and residual in
`invariantProbMeasures Bool.not`. -/
private theorem transitivity_bool_not_witness :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    Nontrivial Bool ∧ IsTopologicallyTransitive Bool.not ∧
      {b : Bool | IsTransitivePoint Bool.not b} = Set.univ ∧
      {b : Bool | IsTransitivePoint Bool.not b} ∈ residual Bool ∧
      Set.range Bool.not = Set.univ ∧
      ∃ μ ∈ ergodicProbMeasures Bool.not ∩ fullSupportInvariantProbMeasures Bool.not,
        (μ : Measure Bool) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) ∧
        (μ : Measure Bool) {b : Bool | IsTransitivePoint Bool.not b} = 1 ∧
        measureCenter Bool.not = Set.univ ∧
        (fullSupportInvariantProbMeasures Bool.not).Nonempty ∧
        (((↑) : invariantProbMeasures Bool.not → ProbabilityMeasure Bool) ⁻¹'
          fullSupportInvariantProbMeasures Bool.not) ∈
          residual (invariantProbMeasures Bool.not) := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  have hpos : (boolUniformProb : Measure Bool).IsOpenPosMeasure :=
    isOpenPosMeasure_boolUniformMeasure
  have hsupp : (boolUniformProb : Measure Bool).support = Set.univ := Measure.support_eq_univ
  have hfull : boolUniformProb ∈ fullSupportInvariantProbMeasures Bool.not :=
    ⟨boolUniformProb_mem_invariant_not, hsupp⟩
  have htrans : IsTopologicallyTransitive Bool.not :=
    isTopologicallyTransitive_of_ergodic_support_eq_univ boolUniformProb_mem_ergodic_not hsupp
  have hmeas_one :=
    measure_setOf_isTransitivePoint_of_ergodic_support_eq_univ boolUniformProb_mem_ergodic_not hsupp
  have hC : measureCenter Bool.not = Set.univ := measureCenter_bool_not_eq_univ
  have hset_univ : {b : Bool | IsTransitivePoint Bool.not b} = Set.univ := by
    refine Set.eq_univ_of_forall fun b ↦ ?_
    rw [Set.mem_ofPred_eq, isTransitivePoint_iff,
      show (Set.range fun n : ℕ ↦ Bool.not^[n] b) = Set.univ from Set.eq_univ_of_forall fun c ↦ by
        cases b <;> cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]]
    exact dense_univ
  exact ⟨inferInstance, htrans, hset_univ,
    residual_setOf_isTransitivePoint continuous_of_discreteTopology htrans,
    range_eq_univ_of_isTopologicallyTransitive continuous_of_discreteTopology htrans,
    boolUniformProb, ⟨boolUniformProb_mem_ergodic_not, hfull⟩, rfl, hmeas_one, hC,
    nonempty_fullSupportInvariantProbMeasures_of_measureCenter_eq_univ
      continuous_of_discreteTopology hC,
    residual_fullSupportInvariantProbMeasures_of_measureCenter_eq_univ
      continuous_of_discreteTopology hC⟩

/-- `[Nontrivial]` sharpness witness on `Bool` equipped with `Dynamics.boolDiscreteMetricSpace`:
1. Under `id : Bool → Bool`, `measureCenter id = Set.univ` and `boolUniformProb` lies in
   `fullSupportInvariantProbMeasures id` (so full-support invariant measures are nonempty and
   residual), yet `boolUniformProb ∉ ergodicProbMeasures id`, `id` has no transitive points, and
   `¬ IsTopologicallyTransitive id` (sharpness of ergodicity for transitivity from full support).
2. Under the constant map `fun _ : Bool ↦ false`, `measureCenter ≠ Set.univ` and
   `fullSupportInvariantProbMeasures = ∅` (realizing the empty branch of the dichotomy). -/
private theorem transitivity_sharpness_bool_witness :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    Nontrivial Bool ∧
      measureCenter (id : Bool → Bool) = Set.univ ∧
      (fullSupportInvariantProbMeasures (id : Bool → Bool)).Nonempty ∧
      (∃ μ ∈ fullSupportInvariantProbMeasures (id : Bool → Bool),
        μ ∉ ergodicProbMeasures (id : Bool → Bool)) ∧
      {b : Bool | IsTransitivePoint (id : Bool → Bool) b} = ∅ ∧
      ¬ IsTopologicallyTransitive (id : Bool → Bool) ∧
      measureCenter (fun _ : Bool ↦ false) ≠ Set.univ ∧
      fullSupportInvariantProbMeasures (fun _ : Bool ↦ false) = ∅ ∧
      Set.range (fun _ : Bool ↦ false) ≠ Set.univ := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  have hpos : (boolUniformProb : Measure Bool).IsOpenPosMeasure :=
    isOpenPosMeasure_boolUniformMeasure
  have hsupp : (boolUniformProb : Measure Bool).support = Set.univ := Measure.support_eq_univ
  have hid_full : boolUniformProb ∈ fullSupportInvariantProbMeasures (id : Bool → Bool) :=
    ⟨MeasurePreserving.id (boolUniformProb : Measure Bool), hsupp⟩
  have hid_not_erg : boolUniformProb ∉ ergodicProbMeasures (id : Bool → Bool) := fun hE ↦ by
    have hval : (boolUniformProb : Measure Bool) {false} = (2 : ℝ≥0∞)⁻¹ := by
      change boolUniformMeasure {false} = _; simp [boolUniformMeasure, Measure.dirac_apply']
    rcases (mem_ergodicProbMeasures_iff.mp hE).prob_eq_zero_or_one (s := {false})
        (measurableSet_singleton false).nullMeasurableSet EventuallyEqSet.rfl with h0 | h1
    · exact ENNReal.inv_ne_zero.mpr (by norm_num) (hval ▸ h0)
    · have h2 : (2 : ℝ≥0∞)⁻¹ * 2 = 1 * 2 := congrArg (· * 2) (hval ▸ h1)
      rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at h2; norm_num at h2
  have hid_no_trans : {b : Bool | IsTransitivePoint (id : Bool → Bool) b} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
      obtain ⟨_, hmem, n, hn⟩ := (isTransitivePoint_iff.mp hb).inter_open_nonempty
        {(!b)} (isOpen_discrete _) (Set.singleton_nonempty (!b))
      dsimp only at hn; rw [Function.iterate_id, id_eq] at hn
      rw [← hn, Set.mem_singleton_iff] at hmem; cases b <;> simp at hmem
  have hid_not_trans : ¬ IsTopologicallyTransitive (id : Bool → Bool) := fun htr ↦ by
    obtain ⟨n, _, ⟨x, hx, rfl⟩, hy⟩ := (isTopologicallyTransitive_iff.mp htr)
      {false} {true} (isOpen_discrete _) (Set.singleton_nonempty false)
      (isOpen_discrete _) (Set.singleton_nonempty true)
    rw [Function.iterate_id, id_eq, Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff] at hy
    simp at hy
  have hconst_full : fullSupportInvariantProbMeasures (fun _ : Bool ↦ false) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ by
      have hopen : (μ : Measure Bool).IsOpenPosMeasure :=
        (mem_fullSupportInvariantProbMeasures_iff_isOpenPosMeasure.mp hμ).2
      have hpos_t : 0 < (μ : Measure Bool) {true} :=
        (isOpen_discrete _).measure_pos _ (Set.singleton_nonempty true)
      have hpre : (fun _ : Bool ↦ false) ⁻¹' {true} = ∅ := by ext b; simp
      have hzero : (μ : Measure Bool) {true} = 0 := by
        rw [← hμ.1.measure_preimage (measurableSet_singleton true).nullMeasurableSet, hpre,
          measure_empty]
      exact hpos_t.ne' hzero
  have hconst_range : Set.range (fun _ : Bool ↦ false) ≠ Set.univ := fun heq ↦ by
    obtain ⟨_, h⟩ : true ∈ Set.range (fun _ : Bool ↦ false) := heq ▸ Set.mem_univ true; simp at h
  exact ⟨inferInstance, measureCenter_bool_id_eq_univ, ⟨boolUniformProb, hid_full⟩,
    ⟨boolUniformProb, hid_full, hid_not_erg⟩, hid_no_trans, hid_not_trans,
    measureCenter_bool_const_ne_univ, hconst_full, hconst_range⟩

end Witnesses

end PaperLib.Dynamics
