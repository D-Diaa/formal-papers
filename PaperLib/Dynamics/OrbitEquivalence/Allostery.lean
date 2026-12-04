module

public import PaperLib.Dynamics.OrbitEquivalence.Profinite
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import PaperLib.Topology.Instances.BrouwerCantor
public import Mathlib.Dynamics.Ergodic.Action.Basic

import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Profinite Inverse Limits and Allosteric Actions
We develop inverse diagrams of finite group actions (`MulAction.InverseDiagram`), their profinite
inverse limits (`Limit`) and Kolmogorov projective limit probability measures (`limitMeasure`),
equivalences between levelwise transitivity with uniform marginals, minimality, unique
ergodicity, and (under full support) ergodicity (plus a sharpness counterexample), allosteric
actions (`MulAction.IsAllosteric`) and groups (`Group.IsAllosteric`,
`Group.IsAllostericProfinite`), non-allostery obstructions, and Joseph's profinite allosteric
criterion (`MulAction.cosetInverseDiagram_isAllosteric`, `Group.isAllostericProfinite_of_criterion`)
with Brouwer Cantor homeomorphisms.

## Main declarations
- `MulAction.InverseDiagram`, `MulAction.InverseDiagram.Limit`, `MulAction.InverseDiagram.proj`,
  `MulAction.InverseDiagram.isProfiniteAction`, `MulAction.InverseDiagram.limitMeasure`.
- `MulAction.InverseDiagram.profinite_minimality_unique_ergodicity_iff`,
  `MulAction.InverseDiagram.tfae_profinite_of_forall_measure_singleton_pos`,
  `MulAction.InverseDiagram.exists_ergodic_not_isMinimal_of_measure_singleton_eq_zero`.
- `MulAction.IsAllosteric`, `MulAction.IsAllosteric.not_isAlmostFinite`,
  `MulAction.not_isAllosteric_of_commGroup`, `MulAction.not_isAllosteric_of_finite`,
  `Group.IsAllosteric`, `Group.IsAllostericProfinite`.
- `MulAction.cosetInverseDiagram`, `MulAction.cosetLimitMeasure`,
  `MulAction.index_cosetSubgroup_eq_prod_of_pairwise_coprime`,
  `MulAction.cosetQuotientEquivPiOfPairwiseCoprime`,
  `MulAction.multipliable_and_tprod_le_prod_one_sub`,
  `MulAction.cosetInverseDiagram_isAllosteric_of_prod_ge`,
  `MulAction.cosetInverseDiagram_isAllosteric`,
  `MulAction.cosetInverseDiagram_homeomorph_cantor_of_infinite`,
  `Group.isAllostericProfinite_of_criterion`.
-/

@[expose] public section

open CategoryTheory Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology symmDiff

namespace MulAction

/-- An inverse diagram of nonempty finite `G`-spaces indexed by a preorder `I`, equipped with
surjective `G`-equivariant transition maps satisfying reflexivity and contravariant composition. -/
structure InverseDiagram (G : Type*) (I : Type*) [Group G] [Preorder I] where
  /-- The finite `G`-space at level `i : I`. -/
  space : I → Type*
  /-- Finiteness of each level `space i`. -/
  [fintype : ∀ i, Fintype (space i)]
  /-- Nonemptiness of each level `space i`. -/
  [nonempty : ∀ i, Nonempty (space i)]
  /-- Group action of `G` on each level `space i`. -/
  [action : ∀ i, MulAction G (space i)]
  /-- Surjective `G`-equivariant transition map from level `j` to level `i` for `i ≤ j`. -/
  transition : ∀ ⦃i j : I⦄, i ≤ j → space j → space i
  /-- Every transition map is surjective. -/
  transition_surjective : ∀ ⦃i j : I⦄ (h : i ≤ j), Surjective (transition h)
  /-- Every transition map is `G`-equivariant. -/
  transition_smul : ∀ ⦃i j : I⦄ (h : i ≤ j) (g : G) (x : space j),
    transition h (g • x) = g • transition h x
  /-- Transition along `i ≤ i` is the identity map. -/
  transition_refl : ∀ (i : I) (x : space i), transition (le_refl i) x = x
  /-- Transition maps compose contravariantly along `i ≤ j ≤ k`. -/
  transition_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : space k),
    transition hij (transition hjk x) = transition (hij.trans hjk) x
attribute [instance] InverseDiagram.fintype InverseDiagram.nonempty InverseDiagram.action

namespace InverseDiagram

section Basic
variable {G I : Type*} [Group G] [Preorder I] (S : InverseDiagram G I)
/-- Discrete topology on each finite level `S.space i`. -/
instance instTopologicalSpaceSpace (i : I) : TopologicalSpace (S.space i) := ⊥
/-- Each finite level `S.space i` carries the discrete topology. -/
instance instDiscreteTopologySpace (i : I) : DiscreteTopology (S.space i) := ⟨rfl⟩
/-- Discrete measurable space (`⊤`) on each finite level `S.space i`. -/
instance instMeasurableSpaceSpace (i : I) : MeasurableSpace (S.space i) := ⊤
/-- Discrete measurable structure on each finite level `S.space i`. -/
instance instDiscreteMeasurableSpaceSpace (i : I) : DiscreteMeasurableSpace (S.space i) :=
  ⟨fun _ ↦ trivial⟩
/-- Each finite level `S.space i` is a Borel space with respect to its discrete topology. -/
instance instBorelSpaceSpace (i : I) : BorelSpace (S.space i) := Countable.instBorelSpace
/-- Each finite level `S.space i` is a standard Borel space. -/
instance instStandardBorelSpaceSpace (i : I) : StandardBorelSpace (S.space i) := inferInstance
/-- The inverse limit `{x : ∀ i, S.space i // ∀ i ≤ j, S.transition h (x j) = x i}` of `S`. -/
def Limit : Type _ :=
  {x : ∀ i, S.space i // ∀ ⦃i j : I⦄ (h : i ≤ j), S.transition h (x j) = x i}
/-- Definitional unfolding of `MulAction.InverseDiagram.Limit`. -/
theorem Limit_def : S.Limit =
    {x : ∀ i, S.space i // ∀ ⦃i j : I⦄ (h : i ≤ j), S.transition h (x j) = x i} := rfl
/-- Coordinatewise extensionality for `S.Limit`. -/
@[ext]
theorem Limit.ext {S : InverseDiagram G I} {x y : S.Limit} (h : ∀ i, x.1 i = y.1 i) : x = y :=
  Subtype.ext (funext h)
/-- Canonical ambient product inclusion `S.Limit → ∀ i, S.space i`. -/
def toPi (x : S.Limit) : ∀ i, S.space i := x.1
/-- Definitional formula for `S.toPi`. -/
theorem toPi_def (x : S.Limit) : S.toPi x = x.1 := rfl
/-- Coordinate evaluation of `S.toPi`. -/
@[simp, grind =]
theorem toPi_apply (x : S.Limit) (i : I) : S.toPi x i = x.1 i := rfl
/-- Canonical projection `S.Limit → S.space i` onto the `i`-th coordinate. -/
def proj (i : I) (x : S.Limit) : S.space i := x.1 i
/-- Definitional formula for `S.proj`. -/
theorem proj_def (i : I) (x : S.Limit) : S.proj i x = x.1 i := rfl
/-- Evaluation of `S.proj i` on a thread `x : S.Limit`. -/
@[simp, grind =]
theorem proj_apply (i : I) (x : S.Limit) : S.proj i x = x.1 i := rfl
/-- Compatibility of canonical projections with transition maps. -/
@[grind =]
theorem transition_proj {i j : I} (h : i ≤ j) (x : S.Limit) :
    S.transition h (S.proj j x) = S.proj i x := x.2 h
/-- Subspace product topology on `S.Limit`. -/
instance instTopologicalSpaceLimit : TopologicalSpace S.Limit := instTopologicalSpaceSubtype
/-- The set of compatible threads in `∀ i, S.space i` is closed in the product topology. -/
theorem isClosed_threads : IsClosed
    {x : ∀ i, S.space i | ∀ ⦃i j : I⦄ (h : i ≤ j), S.transition h (x j) = x i} := by
  have heq : {x : ∀ i, S.space i | ∀ ⦃i j : I⦄ (h : i ≤ j), S.transition h (x j) = x i} =
      ⋂ (i : I) (j : I) (h : i ≤ j), {x : ∀ k, S.space k | S.transition h (x j) = x i} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply i)
/-- The canonical inclusion `S.toPi : S.Limit → ∀ i, S.space i` is a closed embedding. -/
theorem isClosedEmbedding_toPi : Topology.IsClosedEmbedding S.toPi :=
  Topology.IsClosedEmbedding.subtypeVal S.isClosed_threads
/-- `S.Limit` is compact by Tychonoff's theorem and closedness in `∀ i, S.space i`. -/
instance instCompactSpaceLimit : CompactSpace S.Limit :=
  isCompact_iff_compactSpace.mp S.isClosed_threads.isCompact
/-- `S.Limit` is Hausdorff. -/
instance instT2SpaceLimit : T2Space S.Limit := S.isClosedEmbedding_toPi.isEmbedding.t2Space
/-- `S.Limit` is totally disconnected. -/
instance instTotallyDisconnectedSpaceLimit : TotallyDisconnectedSpace S.Limit :=
  Subtype.totallyDisconnectedSpace
/-- `S.Limit` is zero-dimensional. -/
instance instZeroDimensionalSpaceLimit : ZeroDimensionalSpace S.Limit := inferInstance
/-- `S.Limit` is a Baire space (being compact and Hausdorff). -/
instance instBaireSpaceLimit : BaireSpace S.Limit := inferInstance
/-- When `I` is countable, `S.Limit` is second-countable. -/
instance instSecondCountableTopologyLimit [Countable I] : SecondCountableTopology S.Limit :=
  S.isClosedEmbedding_toPi.isEmbedding.secondCountableTopology
/-- When `I` is countable, `S.Limit` is metrizable. -/
instance instMetrizableSpaceLimit [Countable I] : MetrizableSpace S.Limit :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable S.Limit
/-- Subspace product measurable structure on `S.Limit`. -/
instance instMeasurableSpaceLimit : MeasurableSpace S.Limit := Subtype.instMeasurableSpace
/-- When `I` is countable, `S.Limit` is a Borel space. -/
instance instBorelSpaceLimit [Countable I] : BorelSpace S.Limit := Subtype.borelSpace _
/-- When `I` is countable, `S.Limit` is a standard Borel space. -/
instance instStandardBorelSpaceLimit [Countable I] : StandardBorelSpace S.Limit := by
  let inst : MetricSpace S.Limit := TopologicalSpace.metrizableSpaceMetric S.Limit
  exact inferInstance
private lemma continuous_toPi : Continuous S.toPi := continuous_subtype_val
private lemma measurable_toPi : Measurable S.toPi := measurable_subtype_coe
/-- Coordinate projection `S.proj i` is continuous. -/
theorem continuous_proj (i : I) : Continuous (S.proj i) :=
  (continuous_apply i).comp S.continuous_toPi
/-- Coordinate projection `S.proj i` is measurable. -/
theorem measurable_proj (i : I) : Measurable (S.proj i) :=
  (measurable_pi_apply i).comp S.measurable_toPi
/-- When `I` is countable, `S.toPi : S.Limit → ∀ i, S.space i` is a measurable embedding. -/
theorem measurableEmbedding_toPi [Countable I] : MeasurableEmbedding S.toPi :=
  S.isClosedEmbedding_toPi.measurableEmbedding
/-- Diagonal `G`-action on `S.Limit`. -/
instance instMulActionLimit : MulAction G S.Limit where
  smul g x := ⟨fun i ↦ g • x.1 i, fun _ _ h ↦ by rw [S.transition_smul h, x.2 h]⟩
  one_smul x := Limit.ext fun i ↦ one_smul G (x.1 i)
  mul_smul g₁ g₂ x := Limit.ext fun i ↦ mul_smul g₁ g₂ (x.1 i)
/-- Projection `S.proj i` is `G`-equivariant. -/
@[simp, grind =]
theorem proj_smul (i : I) (g : G) (x : S.Limit) : S.proj i (g • x) = g • S.proj i x := rfl
/-- Underlying coordinate evaluation of `g • x` in `S.Limit`. -/
@[simp, grind =]
theorem val_smul (g : G) (x : S.Limit) (i : I) : (g • x).1 i = g • x.1 i := rfl
/-- The diagonal `G`-action on `S.Limit` is continuous. -/
instance instContinuousConstSMulLimit : ContinuousConstSMul G S.Limit where
  continuous_const_smul g := Continuous.subtype_mk (continuous_pi fun i ↦
    (continuous_of_discreteTopology (f := (g • ·))).comp (S.continuous_proj i)) _
/-- Compatibility of a levelwise probability measure family `μ` along transitions of `S`. -/
def IsCompatibleMarginal (μ : ∀ i, ProbabilityMeasure (S.space i)) : Prop :=
  ∀ ⦃i j : I⦄ (h : i ≤ j), (μ j : Measure (S.space j)).map (S.transition h) = μ i
/-- Definitional unfolding of `S.IsCompatibleMarginal`. -/
theorem isCompatibleMarginal_def (μ : ∀ i, ProbabilityMeasure (S.space i)) :
    S.IsCompatibleMarginal μ = ∀ ⦃i j : I⦄ (h : i ≤ j),
      (μ j : Measure (S.space j)).map (S.transition h) = μ i := rfl
/-- Equivalence characterization of `S.IsCompatibleMarginal`. -/
theorem isCompatibleMarginal_iff (μ : ∀ i, ProbabilityMeasure (S.space i)) :
    S.IsCompatibleMarginal μ ↔ ∀ ⦃i j : I⦄ (h : i ≤ j),
      (μ j : Measure (S.space j)).map (S.transition h) = μ i := Iff.rfl
end Basic

section Directed
variable {G I : Type*} [Group G] [Preorder I] (S : InverseDiagram G I)
private def toFunctor : Iᵒᵖ ⥤ Type _ where
  obj i := S.space (Opposite.unop i)
  map f := TypeCat.ofHom (S.transition (leOfHom f.unop))
  map_id i := by ext x; exact S.transition_refl (Opposite.unop i) x
  map_comp f g := by ext x; exact (S.transition_comp (leOfHom g.unop) (leOfHom f.unop) x).symm
/-- When `I` is directed, the inverse limit `S.Limit` of nonempty finite spaces is nonempty. -/
instance instNonemptyLimit [IsDirected I (· ≤ ·)] : Nonempty S.Limit := by
  have : IsDirectedOrder I := ⟨fun i j ↦ directed_of (· ≤ ·) i j⟩
  have : ∀ j : Iᵒᵖ, Finite (S.toFunctor.obj j) :=
    fun j ↦ Finite.of_fintype (S.space (Opposite.unop j))
  have : ∀ j : Iᵒᵖ, Nonempty (S.toFunctor.obj j) := fun j ↦ S.nonempty (Opposite.unop j)
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system S.toFunctor
  exact ⟨⟨fun i ↦ u (Opposite.op i), fun _ _ hij ↦ hu (Quiver.Hom.op (homOfLE hij))⟩⟩
/-- Every canonical projection `S.proj i : S.Limit → S.space i` is surjective when `I` is
directed. -/
theorem proj_surjective [IsDirected I (· ≤ ·)] (i : I) : Surjective (S.proj i) := by
  have : IsDirectedOrder I := ⟨fun a b ↦ directed_of (· ≤ ·) a b⟩
  have : IsCofilteredOrEmpty Iᵒᵖ := inferInstance
  have : ∀ j : Iᵒᵖ, Finite (S.toFunctor.obj j) :=
    fun j ↦ Finite.of_fintype (S.space (Opposite.unop j))
  have : ∀ j : Iᵒᵖ, Nonempty (S.toFunctor.obj j) := fun j ↦ S.nonempty (Opposite.unop j)
  have hsur : ∀ ⦃a b : Iᵒᵖ⦄ (f : a ⟶ b), Surjective (S.toFunctor.map f) :=
    fun _ _ f ↦ S.transition_surjective (leOfHom f.unop)
  intro x
  obtain ⟨sec, hsec⟩ := S.toFunctor.eval_section_surjective_of_surjective hsur (Opposite.op i) x
  exact ⟨⟨fun j ↦ sec.val (Opposite.op j),
    fun _ _ hab ↦ sec.prop (Quiver.Hom.op (homOfLE hab))⟩, hsec⟩
/-- Every clopen subset of `S.Limit` over a nonempty directed preorder `I` is the preimage of a
subset of `S.space i` along `S.proj i` for some level `i : I`. -/
theorem exists_preimage_proj_of_isClopen [IsDirected I (· ≤ ·)] [Nonempty I]
    {U : Set S.Limit} (hU : IsClopen U) : ∃ (i : I) (A : Set (S.space i)), U = S.proj i ⁻¹' A := by
  classical
  obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.mp hU.isOpen
  have hex : ∀ x : U, ∃ (J : Finset I) (u : ∀ i, Set (S.space i)),
      (J : Set I).pi u ⊆ W ∧ x.1.1 ∈ (J : Set I).pi u := fun x ↦ by
    obtain ⟨J, u, hu, hxJu⟩ := isOpen_pi_iff.mp hWo x.1.1 (hWU.symm.subset x.2)
    exact ⟨J, u, hxJu, fun i hi ↦ (hu i (Finset.mem_coe.mp hi)).2⟩
  choose J u hJW hxu using hex
  let V : U → Set S.Limit := fun x ↦ Subtype.val ⁻¹' ((J x : Set I).pi (u x))
  have hVo : ∀ x : U, IsOpen (V x) := fun x ↦
    (isOpen_set_pi (J x).finite_toSet fun _ _ ↦ isOpen_discrete _).preimage continuous_subtype_val
  obtain ⟨F, hFcov⟩ := hU.isClosed.isCompact.elim_finite_subcover V hVo
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hxu ⟨y, hy⟩⟩
  have hUeq : U = ⋃ x ∈ F, V x := Subset.antisymm hFcov
    (iUnion₂_subset fun x _ _ hz ↦ hWU ▸ hJW x hz)
  obtain ⟨i₀, hi₀⟩ := Finset.exists_le (F.biUnion J)
  refine ⟨i₀, S.proj i₀ '' U, Subset.antisymm (fun z hz ↦ ⟨z, hz, rfl⟩) ?_⟩
  rintro z ⟨w, hwU, hwz⟩; obtain ⟨x, hxF, hwV⟩ := mem_iUnion₂.mp (hUeq ▸ hwU)
  rw [hUeq]; refine mem_iUnion₂.mpr ⟨x, hxF, fun j hj ↦ ?_⟩
  have hj_le : j ≤ i₀ := hi₀ j (Finset.mem_biUnion.mpr ⟨x, hxF, Finset.mem_coe.mp hj⟩)
  have hzj : z.1 j = w.1 j := by
    rw [← z.2 hj_le, ← w.2 hj_le, show z.1 i₀ = w.1 i₀ from hwz.symm]
  exact hzj ▸ hwV j hj
/-- Every inverse limit of finite `G`-actions over a nonempty directed preorder `I` is profinite. -/
instance instIsProfiniteActionLimit [IsDirected I (· ≤ ·)] [Nonempty I] :
    IsProfiniteAction G S.Limit where
  finite_range_smulClopen U := by
    obtain ⟨i, A, hUA⟩ := S.exists_preimage_proj_of_isClopen U.isClopen
    let φ : Set (S.space i) → Clopens S.Limit := fun B ↦
      ⟨S.proj i ⁻¹' B, (isClopen_discrete B).preimage (S.continuous_proj i)⟩
    refine (Set.finite_range φ).subset ?_
    rintro _ ⟨g, rfl⟩; refine ⟨g • A, Clopens.ext ?_⟩; ext z; rw [coe_smulClopen, hUA]
    change z ∈ S.proj i ⁻¹' (g • A) ↔ z ∈ g • (S.proj i ⁻¹' A)
    rw [mem_smul_set_iff_inv_smul_mem, mem_preimage, mem_preimage,
      mem_smul_set_iff_inv_smul_mem, S.proj_smul]
/-- Canonical theorem naming `instIsProfiniteActionLimit` as `S.isProfiniteAction`. -/
theorem isProfiniteAction [IsDirected I (· ≤ ·)] [Nonempty I] : IsProfiniteAction G S.Limit :=
  inferInstance
end Directed

section FinsetMarginal
variable {G I : Type*} [Group G] [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
  (S : InverseDiagram G I)
/-- Finite-dimensional marginal measure on `∀ j : J, S.space j` obtained by pushing forward `μ u`
from a chosen upper bound `u` of `J : Finset I`. -/
noncomputable def finsetMarginal (μ : ∀ i, ProbabilityMeasure (S.space i)) (J : Finset I) :
    Measure (∀ j : J, S.space j) :=
  (μ (Finset.exists_le J).choose : Measure (S.space (Finset.exists_le J).choose)).map
    fun x (j : J) ↦ S.transition ((Finset.exists_le J).choose_spec j.1 j.2) x
/-- Definitional formula for `S.finsetMarginal`. -/
theorem finsetMarginal_def (μ : ∀ i, ProbabilityMeasure (S.space i)) (J : Finset I) :
    S.finsetMarginal μ J =
      (μ (Finset.exists_le J).choose : Measure (S.space (Finset.exists_le J).choose)).map
        fun x (j : J) ↦ S.transition ((Finset.exists_le J).choose_spec j.1 j.2) x := rfl
private lemma finsetMarginal_eq_of_le (μ : ∀ i, ProbabilityMeasure (S.space i))
    (hμ : S.IsCompatibleMarginal μ) (J : Finset I) {v : I} (hv : ∀ j ∈ J, j ≤ v) :
    S.finsetMarginal μ J =
      (μ v : Measure (S.space v)).map fun x (j : J) ↦ S.transition (hv j.1 j.2) x := by
  let u := (Finset.exists_le J).choose
  have hu : ∀ j ∈ J, j ≤ u := (Finset.exists_le J).choose_spec
  obtain ⟨w, huw, hvw⟩ := directed_of (· ≤ ·) u v
  rw [S.finsetMarginal_def, ← hμ huw, ← hμ hvw,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1; ext x j
  exact (S.transition_comp (hu j.1 j.2) huw x).trans (S.transition_comp (hv j.1 j.2) hvw x).symm
/-- Each `S.finsetMarginal μ J` is a probability measure. -/
instance instIsProbabilityMeasureFinsetMarginal
    (μ : ∀ i, ProbabilityMeasure (S.space i)) (J : Finset I) :
    IsProbabilityMeasure (S.finsetMarginal μ J) := by rw [S.finsetMarginal_def]; infer_instance
/-- The finite-dimensional marginals `S.finsetMarginal μ` form a projective measure family. -/
theorem isProjectiveMeasureFamily_finsetMarginal
    (μ : ∀ i, ProbabilityMeasure (S.space i)) (hμ : S.IsCompatibleMarginal μ) :
    IsProjectiveMeasureFamily (S.finsetMarginal μ) := fun J K hKJ ↦ by
  have hu : ∀ j ∈ J, j ≤ (Finset.exists_le J).choose := (Finset.exists_le J).choose_spec
  rw [S.finsetMarginal_eq_of_le μ hμ J hu,
    S.finsetMarginal_eq_of_le μ hμ K (fun k hk ↦ hu k (hKJ hk)),
    Measure.map_map (Finset.measurable_restrict₂ hKJ) (measurable_of_countable _)]
  rfl
end FinsetMarginal
section LimitMeasure
variable {G I : Type*} [Group G] [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] [Countable I]
  (S : InverseDiagram G I)
/-- Under `projectiveLimitExtension (S.finsetMarginal μ)`, the complement of `Set.range S.toPi`
is null. -/
theorem projectiveLimit_compl_threads_eq_zero
    (μ : ∀ i, ProbabilityMeasure (S.space i)) (hμ : S.IsCompatibleMarginal μ) :
    projectiveLimitExtension (S.finsetMarginal μ) (S.isProjectiveMeasureFamily_finsetMarginal μ hμ)
      (Set.range S.toPi)ᶜ = 0 := by
  classical
  have hcompl : (Set.range S.toPi)ᶜ = ⋃ (p : I × I) (h : p.1 ≤ p.2),
      {x : ∀ k, S.space k | S.transition h (x p.2) ≠ x p.1} := by
    ext x; simp only [mem_compl_iff, mem_range, mem_iUnion, mem_ofPred_eq, Prod.exists]
    exact ⟨fun hnot ↦ by
      by_contra hall; push Not at hall; exact hnot ⟨⟨x, fun _ _ hij ↦ hall _ _ hij⟩, rfl⟩,
      fun ⟨_, _, hij, hne⟩ ⟨y, hyx⟩ ↦ by subst hyx; exact hne (y.2 hij)⟩
  rw [hcompl]
  refine measure_iUnion_null_iff.mpr fun ⟨i, j⟩ ↦ measure_iUnion_null_iff.mpr fun hij ↦ ?_
  let J : Finset I := {i, j}
  have hiJ : i ∈ J := Finset.mem_insert_self i {j}
  have hjJ : j ∈ J := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  let E : Set (∀ k : J, S.space k) := {y | S.transition hij (y ⟨j, hjJ⟩) ≠ y ⟨i, hiJ⟩}
  have hJle : ∀ k ∈ J, k ≤ j := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hij
    · rw [Finset.mem_singleton.mp hk']
  rw [show {x : ∀ k, S.space k | S.transition hij (x j) ≠ x i} = cylinder J E from rfl,
    projectiveLimit_cylinder _ _ J .of_discrete, S.finsetMarginal_eq_of_le μ hμ J hJle,
    Measure.map_apply (measurable_of_countable _) .of_discrete]
  have hempty : ((fun x (k : J) ↦ S.transition (hJle k.1 k.2) x) ⁻¹' E) = ∅ := by
    ext x; simp only [mem_preimage, E, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    rw [show S.transition (hJle j hjJ) x = x from S.transition_refl j x]
  rw [hempty, measure_empty]
/-- The projective limit Borel probability measure on `S.Limit` induced by `μ`. -/
noncomputable def limitMeasure (μ : ∀ i, ProbabilityMeasure (S.space i))
    (hμ : S.IsCompatibleMarginal μ) : ProbabilityMeasure S.Limit :=
  ⟨(projectiveLimitExtension (S.finsetMarginal μ)
      (S.isProjectiveMeasureFamily_finsetMarginal μ hμ)).comap S.toPi,
    S.measurableEmbedding_toPi.isProbabilityMeasure_comap <|
      ae_iff.mpr (S.projectiveLimit_compl_threads_eq_zero μ hμ)⟩
/-- Definitional formula for the underlying `Measure S.Limit` of `S.limitMeasure`. -/
theorem coe_limitMeasure_def (μ : ∀ i, ProbabilityMeasure (S.space i))
    (hμ : S.IsCompatibleMarginal μ) : (S.limitMeasure μ hμ : Measure S.Limit) =
      (projectiveLimitExtension (S.finsetMarginal μ)
        (S.isProjectiveMeasureFamily_finsetMarginal μ hμ)).comap S.toPi := rfl
private lemma map_toPi_limitMeasure (μ : ∀ i, ProbabilityMeasure (S.space i))
    (hμ : S.IsCompatibleMarginal μ) : (S.limitMeasure μ hμ : Measure S.Limit).map S.toPi =
      projectiveLimitExtension (S.finsetMarginal μ)
        (S.isProjectiveMeasureFamily_finsetMarginal μ hμ) := by
  rw [S.coe_limitMeasure_def, S.measurableEmbedding_toPi.map_comap]
  exact Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (S.projectiveLimit_compl_threads_eq_zero μ hμ))
/-- Pushing `S.limitMeasure μ hμ` forward along `S.proj i` recovers `μ i`. -/
@[simp, grind =]
theorem map_proj_limitMeasure (μ : ∀ i, ProbabilityMeasure (S.space i))
    (hμ : S.IsCompatibleMarginal μ) (i : I) :
    (S.limitMeasure μ hμ : Measure S.Limit).map (S.proj i) = (μ i : Measure (S.space i)) := by
  rw [show S.proj i = (fun x : ∀ k, S.space k ↦ x i) ∘ S.toPi from rfl,
    ← Measure.map_map (measurable_pi_apply i) S.measurable_toPi, S.map_toPi_limitMeasure μ hμ]
  ext A _
  rw [Measure.map_apply (measurable_pi_apply i) .of_discrete,
    show (fun x : ∀ k, S.space k ↦ x i) ⁻¹' A =
      cylinder ({i} : Finset I) {y : ∀ k : ({i} : Finset I), S.space k | y ⟨i, by simp⟩ ∈ A}
      from rfl,
    projectiveLimit_cylinder _ _ {i} .of_discrete,
    S.finsetMarginal_eq_of_le μ hμ {i} (fun k hk ↦ by rw [Finset.mem_singleton.mp hk]),
    Measure.map_apply (measurable_of_countable _) .of_discrete]
  congr 1; ext x; simp [S.transition_refl i x]
/-- Measure of a preimage `S.proj i ⁻¹' A` under `S.limitMeasure μ hμ`. -/
@[simp, grind =]
theorem limitMeasure_preimage_proj (μ : ∀ i, ProbabilityMeasure (S.space i))
    (hμ : S.IsCompatibleMarginal μ) (i : I) (A : Set (S.space i)) :
    (S.limitMeasure μ hμ : Measure S.Limit) (S.proj i ⁻¹' A) =
      (μ i : Measure (S.space i)) A := by
  rw [← Measure.map_apply (S.measurable_proj i) .of_discrete, S.map_proj_limitMeasure]
/-- Uniqueness of the Borel probability measure on `S.Limit` with given marginals `μ i`. -/
theorem eq_limitMeasure_of_forall_map_proj_eq (μ : ∀ i, ProbabilityMeasure (S.space i))
    (hμ : S.IsCompatibleMarginal μ) {ν : Measure S.Limit}
    (hν : ∀ i, ν.map (S.proj i) = (μ i : Measure (S.space i))) :
    ν = (S.limitMeasure μ hμ : Measure S.Limit) := by
  suffices hmap : ν.map S.toPi = (S.limitMeasure μ hμ : Measure S.Limit).map S.toPi by
    rw [← S.measurableEmbedding_toPi.comap_map ν, hmap, S.measurableEmbedding_toPi.comap_map]
  rw [S.map_toPi_limitMeasure μ hμ]
  refine projectiveLimit_eq_of_isProjectiveLimit
    (S.isProjectiveMeasureFamily_finsetMarginal μ hμ) fun J ↦ ?_
  let u := (Finset.exists_le J).choose
  have hu : ∀ j ∈ J, j ≤ u := (Finset.exists_le J).choose_spec
  rw [S.finsetMarginal_eq_of_le μ hμ J hu, ← hν u,
    Measure.map_map (measurable_of_countable _) (S.measurable_proj u),
    Measure.map_map (Finset.measurable_restrict J) S.measurable_toPi]
  congr 1; ext x j; exact (x.2 (hu j.1 j.2)).symm
/-- If every marginal `μ i` is `G`-invariant, then `S.limitMeasure μ hμ` is `G`-invariant. -/
theorem smulInvariantMeasure_limitMeasure (μ : ∀ i, ProbabilityMeasure (S.space i))
    (hμ : S.IsCompatibleMarginal μ)
    (hμ_inv : ∀ i, SMulInvariantMeasure G (S.space i) (μ i : Measure (S.space i))) :
    SMulInvariantMeasure G S.Limit (S.limitMeasure μ hμ : Measure S.Limit) := by
  refine ⟨fun g A hA ↦ ?_⟩
  have hmeas_g : Measurable (fun x : S.Limit ↦ g • x) := (continuous_const_smul g).measurable
  have hmap_g : (S.limitMeasure μ hμ : Measure S.Limit).map (g • ·) =
      (S.limitMeasure μ hμ : Measure S.Limit) := by
    refine S.eq_limitMeasure_of_forall_map_proj_eq μ hμ fun i ↦ ?_
    rw [Measure.map_map (S.measurable_proj i) hmeas_g,
      show S.proj i ∘ (fun x : S.Limit ↦ g • x) = (fun y : S.space i ↦ g • y) ∘ S.proj i
        from funext (S.proj_smul i g),
      ← Measure.map_map (measurable_of_countable _) (S.measurable_proj i),
      S.map_proj_limitMeasure]
    ext B _
    rw [Measure.map_apply (measurable_of_countable _) .of_discrete,
      (hμ_inv i).measure_preimage_smul g .of_discrete]
  have h := congrArg (fun m : Measure S.Limit ↦ m A) hmap_g
  rwa [Measure.map_apply hmeas_g hA] at h
end LimitMeasure

section LemmaProfinite
variable {G I : Type*} [Group G] [Preorder I] (S : InverseDiagram G I)
/-- Over a directed index preorder `I`, the inverse limit action `G ↷ S.Limit` is minimal iff `G`
acts transitively on every finite level `S.space i`. -/
theorem isMinimal_limit_iff_forall_isPretransitive [IsDirected I (· ≤ ·)] :
    IsMinimal G S.Limit ↔ ∀ i, IsPretransitive G (S.space i) := by
  constructor
  · intro hmin i; refine ⟨fun x y ↦ ?_⟩
    obtain ⟨x₀, rfl⟩ := S.proj_surjective i x; obtain ⟨y₀, rfl⟩ := S.proj_surjective i y
    have hopen : IsOpen (S.proj i ⁻¹' {S.proj i y₀}) :=
      (isOpen_discrete _).preimage (S.continuous_proj i)
    obtain ⟨g, hg⟩ := hopen.exists_smul_mem G x₀ ⟨y₀, rfl⟩
    exact ⟨g, (S.proj_smul i g x₀).symm.trans hg⟩
  · intro htrans; by_cases hI : Nonempty I
    · refine ⟨fun x y ↦ mem_closure_iff.mpr fun U hUo hyU ↦ ?_⟩
      obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.mp hUo
      obtain ⟨J, u, hu, hJW⟩ := isOpen_pi_iff.mp hWo y.1 (hWU.symm.subset hyU)
      obtain ⟨u₀, hu₀⟩ := Finset.exists_le J
      obtain ⟨g, hg⟩ := (htrans u₀).exists_smul_eq (S.proj u₀ x) (S.proj u₀ y)
      refine ⟨g • x, hWU ▸ hJW fun j hj ↦ ?_, mem_orbit x g⟩
      have hj_le : j ≤ u₀ := hu₀ j (Finset.mem_coe.mp hj); change S.proj j (g • x) ∈ u j
      rw [← S.transition_proj hj_le (g • x), S.proj_smul, hg, S.transition_proj hj_le y]
      exact (hu j (Finset.mem_coe.mp hj)).2
    · have hsub : Subsingleton S.Limit := ⟨fun a b ↦ Limit.ext fun i ↦ False.elim (hI ⟨i⟩)⟩
      exact ⟨fun x y ↦ mem_closure_iff.mpr fun _ _ hyU ↦
        ⟨x, hsub.elim y x ▸ hyU, mem_orbit_self x⟩⟩
private theorem measure_singleton_eq_inv_card_of_isPretransitive {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MulAction G X] [IsPretransitive G X]
    (ν : Measure X) [IsProbabilityMeasure ν] [SMulInvariantMeasure G X ν] (x : X) :
    ν {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have hconst : ∀ y : X, ν {y} = ν {x} := fun y ↦ by
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    rw [show ({g • x} : Set X) = g • ({x} : Set X) from smul_set_singleton.symm, measure_smul]
  have huniv : (Fintype.card X : ℝ≥0∞) * ν {x} = 1 := by
    calc
      (Fintype.card X : ℝ≥0∞) * ν {x} = ∑ y : X, ν {y} := by
        rw [Finset.sum_congr rfl fun y _ ↦ hconst y]; simp [nsmul_eq_mul]
      _ = ν (⋃ y ∈ (Finset.univ : Finset X), ({y} : Set X)) :=
        (measure_biUnion_finset (fun _ _ _ _ hab ↦ disjoint_singleton.mpr hab)
          fun _ _ ↦ .of_discrete).symm
      _ = ν Set.univ := by congr 1; ext y; simp
      _ = 1 := measure_univ
  rw [← mul_one (Fintype.card X : ℝ≥0∞)⁻¹, ← huniv, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x⟩).ne')
      (ENNReal.natCast_ne_top _), one_mul]
private noncomputable def preimageOrbitDiagram (i₀ : I) (x₀ : S.space i₀) :
    InverseDiagram G {i : I // i₀ ≤ i} where
  space j := {y : S.space j.1 // S.transition j.2 y ∈ orbit G x₀}
  fintype _ := by classical exact Subtype.fintype _
  nonempty j :=
    let ⟨y, hy⟩ := S.transition_surjective j.2 x₀; ⟨⟨y, hy.symm ▸ mem_orbit_self x₀⟩⟩
  action j :=
    { smul g y := ⟨g • y.1, by
        rw [S.transition_smul j.2]; rcases mem_orbit_iff.mp y.2 with ⟨h, hh⟩
        exact mem_orbit_iff.mpr ⟨g * h, by rw [mul_smul, hh]⟩⟩
      one_smul y := Subtype.ext (one_smul G y.1)
      mul_smul g₁ g₂ y := Subtype.ext (mul_smul g₁ g₂ y.1) }
  transition {_ _} hjk y := ⟨S.transition hjk y.1, by rw [S.transition_comp _ hjk]; exact y.2⟩
  transition_surjective {_ _} hjk y :=
    let ⟨z, hz⟩ := S.transition_surjective hjk y.1
    ⟨⟨z, by rw [← S.transition_comp _ hjk, hz]; exact y.2⟩, Subtype.ext hz⟩
  transition_smul {_ _} hjk g y := Subtype.ext (S.transition_smul hjk g y.1)
  transition_refl j y := Subtype.ext (S.transition_refl j.1 y.1)
  transition_comp {_ _ _} hjk hkl y := Subtype.ext (S.transition_comp hjk hkl y.1)
private theorem exists_invariantMeasure_on_orbit [IsDirected I (· ≤ ·)] [Countable I]
    (i₀ : I) (x₀ : S.space i₀) :
    ∃ ν : ProbabilityMeasure S.Limit, SMulInvariantMeasure G S.Limit (ν : Measure S.Limit) ∧
      (ν : Measure S.Limit) (S.proj i₀ ⁻¹' orbit G x₀) = 1 := by
  let S' := S.preimageOrbitDiagram i₀ x₀
  have : IsDirected {i : I // i₀ ≤ i} (· ≤ ·) :=
    ⟨fun a b ↦
      let ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.1 b.1; ⟨⟨c, a.2.trans hac⟩, hac, hbc⟩⟩
  have : Nonempty {i : I // i₀ ≤ i} := ⟨⟨i₀, le_rfl⟩⟩
  have : Countable {i : I // i₀ ≤ i} := Subtype.countable
  obtain ⟨μ', hprob', hinv'⟩ :=
    IsProfiniteAction.exists_isProbabilityMeasure_smulInvariantMeasure (G := G) (X := S'.Limit)
  let up : ∀ i : I, {k : I // i₀ ≤ k} := fun i ↦
    ⟨(directed_of (· ≤ ·) i₀ i).choose, (directed_of (· ≤ ·) i₀ i).choose_spec.1⟩
  let liftVal : S'.Limit → ∀ i, S.space i := fun y i ↦
    S.transition (directed_of (· ≤ ·) i₀ i).choose_spec.2 (S'.proj (up i) y).1
  have hliftVal : ∀ (y : S'.Limit) ⦃i j : I⦄ (hij : i ≤ j),
      S.transition hij (liftVal y j) = liftVal y i := fun y i j hij ↦ by
    have hiui : i ≤ (up i).1 := (directed_of (· ≤ ·) i₀ i).choose_spec.2
    have hjuj : j ≤ (up j).1 := (directed_of (· ≤ ·) i₀ j).choose_spec.2
    obtain ⟨w, huiw, hujw⟩ := directed_of (· ≤ ·) (up i).1 (up j).1
    let uw : {k : I // i₀ ≤ k} := ⟨w, (up i).2.trans huiw⟩
    have h1 : (S'.proj (up i) y).1 = S.transition huiw (S'.proj uw y).1 :=
      (congrArg Subtype.val (S'.transition_proj (show up i ≤ uw from huiw) y)).symm
    have h2 : (S'.proj (up j) y).1 = S.transition hujw (S'.proj uw y).1 :=
      (congrArg Subtype.val (S'.transition_proj (show up j ≤ uw from hujw) y)).symm
    change S.transition hij (S.transition hjuj (S'.proj (up j) y).1) =
      S.transition hiui (S'.proj (up i) y).1
    rw [h1, h2, S.transition_comp hjuj hujw, S.transition_comp hij, S.transition_comp hiui huiw]
  let liftPt : S'.Limit → S.Limit := fun y ↦ ⟨liftVal y, hliftVal y⟩
  have hlift_cont : Continuous liftPt := Continuous.subtype_mk (continuous_pi fun _ ↦
    continuous_of_discreteTopology.comp (continuous_of_discreteTopology.comp
      (S'.continuous_proj _))) _
  have : IsProbabilityMeasure μ' := hprob'
  refine ⟨⟨μ'.map liftPt, inferInstance⟩, ⟨fun g A hA ↦ ?_⟩, ?_⟩
  · change (μ'.map liftPt) ((g • ·) ⁻¹' A) = (μ'.map liftPt) A
    rw [Measure.map_apply hlift_cont.measurable (measurable_const_smul g hA),
      Measure.map_apply hlift_cont.measurable hA]
    have hpre : liftPt ⁻¹' ((g • ·) ⁻¹' A) = (g • ·) ⁻¹' (liftPt ⁻¹' A) := by
      ext y; simp only [mem_preimage]
      rw [show liftPt (g • y) = g • liftPt y from Limit.ext fun _ ↦ S.transition_smul _ g _]
    rw [hpre]; exact hinv'.measure_preimage_smul g (hlift_cont.measurable hA)
  · change (μ'.map liftPt) (S.proj i₀ ⁻¹' orbit G x₀) = 1
    rw [Measure.map_apply hlift_cont.measurable ((S.measurable_proj i₀) .of_discrete)]
    have huniv : liftPt ⁻¹' (S.proj i₀ ⁻¹' orbit G x₀) = Set.univ := by
      ext y; simp only [mem_preimage, mem_univ, iff_true]
      have hv : (⟨i₀, le_rfl⟩ : {k : I // i₀ ≤ k}) ≤ up i₀ :=
        (directed_of (· ≤ ·) i₀ i₀).choose_spec.2
      rw [show S.proj i₀ (liftPt y) = (S'.proj ⟨i₀, le_rfl⟩ y).1 from
        congrArg Subtype.val (S'.transition_proj hv y)]
      simpa [S.transition_refl i₀] using (S'.proj ⟨i₀, le_rfl⟩ y).2
    rw [huniv]; exact hprob'.measure_univ
/-- Over a countable nonempty directed preorder `I`, minimality of `G ↷ S.Limit` is equivalent to
unique ergodicity of `G ↷ S.Limit`. -/
theorem isMinimal_limit_iff_existsUnique_invariant [IsDirected I (· ≤ ·)] [Nonempty I]
    [Countable I] : IsMinimal G S.Limit ↔
      ∃! ν : ProbabilityMeasure S.Limit,
        SMulInvariantMeasure G S.Limit (ν : Measure S.Limit) := by
  constructor
  · intro _; exact IsProfiniteAction.existsUnique_isProbabilityMeasure_smulInvariantMeasure
  · intro huniq; rw [S.isMinimal_limit_iff_forall_isPretransitive]
    intro i; refine ⟨fun x y ↦ ?_⟩; by_contra hnot
    obtain ⟨ν₁, hν₁_inv, hν₁_supp⟩ := S.exists_invariantMeasure_on_orbit i x
    obtain ⟨ν₂, hν₂_inv, hν₂_supp⟩ := S.exists_invariantMeasure_on_orbit i y
    have heq : ν₁ = ν₂ := huniq.unique hν₁_inv hν₂_inv
    have hdisj : Disjoint (S.proj i ⁻¹' orbit G x) (S.proj i ⁻¹' orbit G y) := by
      refine Disjoint.preimage (S.proj i) (Set.disjoint_left.mpr fun _ hzx hzy ↦ ?_)
      rcases mem_orbit_iff.mp hzx with ⟨g₁, rfl⟩
      rcases mem_orbit_iff.mp hzy with ⟨g₂, hg₂⟩
      exact hnot ⟨g₂⁻¹ * g₁, by rw [mul_smul, inv_smul_eq_iff, hg₂]⟩
    have hle : (ν₁ : Measure S.Limit) (S.proj i ⁻¹' orbit G x) +
        (ν₁ : Measure S.Limit) (S.proj i ⁻¹' orbit G y) ≤ 1 :=
      (measure_union hdisj ((S.measurable_proj i) .of_discrete)).symm.trans_le
        ((measure_mono (subset_univ _)).trans_eq measure_univ)
    rw [hν₁_supp, heq, hν₂_supp] at hle; exact absurd hle (by norm_num)
/-- Over a countable nonempty directed preorder `I`, unique ergodicity of `G ↷ S.Limit` holds iff
`G` acts transitively on every `S.space i` and each `μ i` is uniform. -/
theorem forall_isPretransitive_and_uniform_iff_existsUnique_invariant [IsDirected I (· ≤ ·)]
    [Nonempty I] [Countable I] (μ : ∀ i, ProbabilityMeasure (S.space i))
    (hμ_inv : ∀ i, SMulInvariantMeasure G (S.space i) (μ i : Measure (S.space i))) :
    (∀ i, IsPretransitive G (S.space i) ∧ ∀ x : S.space i,
        (μ i : Measure (S.space i)) {x} = (Fintype.card (S.space i) : ℝ≥0∞)⁻¹) ↔
      ∃! ν : ProbabilityMeasure S.Limit,
        SMulInvariantMeasure G S.Limit (ν : Measure S.Limit) := by
  rw [← S.isMinimal_limit_iff_existsUnique_invariant,
    S.isMinimal_limit_iff_forall_isPretransitive]
  refine ⟨fun h i ↦ (h i).1, fun h i ↦ ?_⟩
  have : IsPretransitive G (S.space i) := h i
  have : SMulInvariantMeasure G (S.space i) (μ i : Measure (S.space i)) := hμ_inv i
  exact ⟨h i, measure_singleton_eq_inv_card_of_isPretransitive (G := G)
    (μ i : Measure (S.space i))⟩
private lemma exists_clopen_measure_symmDiff_lt [Countable I]
    (ν : Measure S.Limit) [IsFiniteMeasure ν] {B : Set S.Limit}
    (hB : MeasurableSet B) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U : Set S.Limit, IsClopen U ∧ ν (U ∆ B) < ε := by
  let C : Set (Set S.Limit) := {U : Set S.Limit | IsClopen U}
  have hC_ring : IsSetRing C := ⟨isClopen_empty, fun _ _ h₁ h₂ ↦ h₁.union h₂,
    fun _ _ h₁ h₂ ↦ h₁.diff h₂⟩
  have hC_cov : ∃ D : Set (Set S.Limit), D.Countable ∧ D ⊆ C ∧ ν (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, countable_singleton _, singleton_subset_iff.mpr isClopen_univ, by simp⟩
  obtain ⟨b, hbc, _, hbb⟩ := (isTopologicalBasis_isClopen (X := S.Limit)).exists_countable
  have hgen : (inferInstance : MeasurableSpace S.Limit) = MeasurableSpace.generateFrom C := by
    rw [BorelSpace.measurable_eq (α := S.Limit), borel]
    refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU ↦ ?_)
      (MeasurableSpace.generateFrom_le fun _ hU ↦
        MeasurableSpace.measurableSet_generateFrom hU.isOpen)
    obtain ⟨b', hb'b, hb'cnt, hUb'⟩ := hbb.exists_countable_biUnion_of_isOpen hU
    rw [hUb']
    exact MeasurableSet.biUnion hb'cnt fun _ hV ↦
      MeasurableSpace.measurableSet_generateFrom (hbc (hb'b hV))
  exact exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC_ring hC_cov hgen hB hε
/-- If `G` acts transitively on every `S.space i` over a countable nonempty directed preorder `I`
(without requiring countability of `G`), then `S.limitMeasure μ hμ` is `G`-ergodic. -/
theorem ergodicSMul_limitMeasure_of_forall_isPretransitive [IsDirected I (· ≤ ·)] [Nonempty I]
    [Countable I] (μ : ∀ i, ProbabilityMeasure (S.space i)) (hμ : S.IsCompatibleMarginal μ)
    (hμ_inv : ∀ i, SMulInvariantMeasure G (S.space i) (μ i : Measure (S.space i)))
    (htrans : ∀ i, IsPretransitive G (S.space i)) :
    ErgodicSMul G S.Limit (S.limitMeasure μ hμ : Measure S.Limit) := by
  let ν : Measure S.Limit := (S.limitMeasure μ hμ : Measure S.Limit)
  have hν_inv : SMulInvariantMeasure G S.Limit ν :=
    S.smulInvariantMeasure_limitMeasure μ hμ hμ_inv
  refine { toSMulInvariantMeasure := hν_inv, aeconst_of_forall_preimage_smul_ae_eq := ?_ }
  intro B hB hBinv; by_contra hnot
  rw [eventuallyEmptyOrUniv_iff, not_or] at hnot
  have hBc0 : ν Bᶜ ≠ 0 := fun h0 ↦ hnot.1 (mem_ae_iff.mpr h0)
  have hB0 : ν B ≠ 0 := fun h0 ↦ hnot.2 (ae_iff.mpr (by simpa using h0))
  let δ : ℝ≥0∞ := min (ν B) (ν Bᶜ) / 3
  have hδpos : 0 < δ :=
    ENNReal.div_pos (lt_min (pos_iff_ne_zero.mpr hB0) (pos_iff_ne_zero.mpr hBc0)).ne' (by norm_num)
  obtain ⟨U, hUcl, hUB⟩ := S.exists_clopen_measure_symmDiff_lt ν hB hδpos
  obtain ⟨i, A, hUA⟩ := S.exists_preimage_proj_of_isClopen hUcl
  let N : ℕ := Fintype.card (S.space i)
  have : IsPretransitive G (S.space i) := htrans i
  let x₀ : S.space i := Classical.arbitrary (S.space i)
  choose gy hgy using fun y : S.space i ↦ exists_smul_eq G x₀ y
  let F : S.space i → Set S.Limit := fun y ↦ S.proj i ⁻¹' {y}
  have hF_meas : ∀ y, MeasurableSet (F y) := fun _ ↦ (S.measurable_proj i) .of_discrete
  have hF_smul : ∀ y, (gy y)⁻¹ • F y = F x₀ := fun y ↦ by
    ext z; simp only [F, mem_smul_set_iff_inv_smul_mem, inv_inv, mem_preimage, mem_singleton_iff,
      S.proj_smul]
    exact ⟨fun h ↦ smul_left_cancel (gy y) (h.trans (hgy y).symm), fun h ↦ by rw [h, hgy y]⟩
  have hconst_inter : ∀ {E : Set S.Limit}, MeasurableSet E →
      (∀ g : G, (g • ·) ⁻¹' E =ᵐ[ν] E) → ∀ y, ν (E ∩ F y) = ν (E ∩ F x₀) :=
    fun {E} hEm hEinv y ↦ by
      have hpre : ((gy y) • ·) ⁻¹' (E ∩ F y) = (((gy y) • ·) ⁻¹' E) ∩ F x₀ := by
        ext z; simp only [mem_preimage, mem_inter_iff]
        exact and_congr_right' (by rw [← hF_smul y, mem_smul_set_iff_inv_smul_mem, inv_inv])
      calc
        ν (E ∩ F y) = ν (((gy y) • ·) ⁻¹' (E ∩ F y)) :=
          (hν_inv.measure_preimage_smul (gy y) (hEm.inter (hF_meas y))).symm
        _ = ν ((((gy y) • ·) ⁻¹' E) ∩ F x₀) := by rw [hpre]
        _ = ν (E ∩ F x₀) := measure_congr ((hEinv (gy y)).inter EventuallyEqSet.rfl)
  have hsum_inter : ∀ {E : Set S.Limit}, MeasurableSet E →
      (∀ y, ν (E ∩ F y) = ν (E ∩ F x₀)) → ν E = (N : ℝ≥0∞) * ν (E ∩ F x₀) :=
    fun {E} hEm hEc ↦ by
      have hunion : E = ⋃ y ∈ (Finset.univ : Finset (S.space i)), E ∩ F y := by ext z; simp [F]
      calc
        ν E = ν (⋃ y ∈ (Finset.univ : Finset (S.space i)), E ∩ F y) := by rw [← hunion]
        _ = ∑ y : S.space i, ν (E ∩ F y) :=
          measure_biUnion_finset
            (fun _ _ _ _ hy ↦ Disjoint.mono inf_le_right inf_le_right
              (Disjoint.preimage _ (disjoint_singleton.mpr hy)))
            fun y _ ↦ hEm.inter (hF_meas y)
        _ = ∑ _y : S.space i, ν (E ∩ F x₀) := Finset.sum_congr rfl fun y _ ↦ hEc y
        _ = (N : ℝ≥0∞) * ν (E ∩ F x₀) := by simp [N, nsmul_eq_mul]
  have hBF_const := hconst_inter hB hBinv
  have hBcF_const := hconst_inter hB.compl fun g ↦ (hBinv g).compl
  have hB_sum := hsum_inter hB hBF_const; have hBc_sum := hsum_inter hB.compl hBcF_const
  have hsd_ge : min (ν B) (ν Bᶜ) ≤ ν (U ∆ B) := by
    have hdisj_y : ((Finset.univ : Finset (S.space i)) : Set (S.space i)).PairwiseDisjoint
        (fun y ↦ (U ∆ B) ∩ F y) :=
      fun _ _ _ _ hy ↦ Disjoint.mono inf_le_right inf_le_right
        (Disjoint.preimage _ (disjoint_singleton.mpr hy))
    have hunion_sd : U ∆ B = ⋃ y ∈ (Finset.univ : Finset (S.space i)), (U ∆ B) ∩ F y := by
      ext z; simp [F]
    have hmeas_sd : MeasurableSet (U ∆ B) := hUcl.isOpen.measurableSet.symmDiff hB
    let m₀ : ℝ≥0∞ := min (ν (B ∩ F x₀)) (ν (Bᶜ ∩ F x₀))
    have hpiece : ∀ y : S.space i, m₀ ≤ ν ((U ∆ B) ∩ F y) := fun y ↦ by
      by_cases hyA : y ∈ A
      · have hsub : Bᶜ ∩ F y ⊆ (U ∆ B) ∩ F y := fun z ⟨hzBc, hzFy⟩ ↦
          ⟨Or.inl ⟨by rw [hUA, mem_preimage, show S.proj i z = y from hzFy]; exact hyA,
            hzBc⟩, hzFy⟩
        exact (min_le_right _ _).trans ((hBcF_const y).symm.trans_le (measure_mono hsub))
      · have hsub : B ∩ F y ⊆ (U ∆ B) ∩ F y := fun z ⟨hzB, hzFy⟩ ↦
          ⟨Or.inr ⟨hzB,
            by rw [hUA, mem_preimage, show S.proj i z = y from hzFy]; exact hyA⟩, hzFy⟩
        exact (min_le_left _ _).trans ((hBF_const y).symm.trans_le (measure_mono hsub))
    have hsum_le : (N : ℝ≥0∞) * m₀ ≤ ν (U ∆ B) := by
      rw [hunion_sd, measure_biUnion_finset hdisj_y fun y _ ↦ hmeas_sd.inter (hF_meas y)]
      have hcs : (N : ℝ≥0∞) * m₀ = ∑ _y : S.space i, m₀ := by simp [N, nsmul_eq_mul]
      exact hcs.trans_le (Finset.sum_le_sum fun y _ ↦ hpiece y)
    have hmul_min : (N : ℝ≥0∞) * m₀ = min (ν B) (ν Bᶜ) := by
      rcases le_total (ν (B ∩ F x₀)) (ν (Bᶜ ∩ F x₀)) with hle | hle
      · rw [show m₀ = ν (B ∩ F x₀) from min_eq_left hle, ← hB_sum,
          min_eq_left (by rw [hB_sum, hBc_sum]; gcongr)]
      · rw [show m₀ = ν (Bᶜ ∩ F x₀) from min_eq_right hle, ← hBc_sum,
          min_eq_right (by rw [hB_sum, hBc_sum]; gcongr)]
    rwa [hmul_min] at hsum_le
  have hδ_le : δ ≤ min (ν B) (ν Bᶜ) :=
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by norm_num : (1 : ℝ≥0∞) ≤ 3))
  exact lt_irrefl _ (hsd_ge.trans_lt (hUB.trans_le hδ_le))
/-- Unconditional equivalences between levelwise transitivity with uniform marginals, minimality,
and unique ergodicity (plus implication to ergodicity) for any inverse diagram `S` over a
countable nonempty directed preorder `I` with compatible `G`-invariant `μ`. -/
theorem profinite_minimality_unique_ergodicity_iff [IsDirected I (· ≤ ·)] [Nonempty I]
    [Countable I] (μ : ∀ i, ProbabilityMeasure (S.space i)) (hμ : S.IsCompatibleMarginal μ)
    (hμ_inv : ∀ i, SMulInvariantMeasure G (S.space i) (μ i : Measure (S.space i))) :
    ((∀ i, IsPretransitive G (S.space i) ∧ ∀ x : S.space i,
        (μ i : Measure (S.space i)) {x} = (Fintype.card (S.space i) : ℝ≥0∞)⁻¹) ↔
      IsMinimal G S.Limit) ∧
    (IsMinimal G S.Limit ↔
      ∃! ν : ProbabilityMeasure S.Limit,
        SMulInvariantMeasure G S.Limit (ν : Measure S.Limit)) ∧
    ((∀ i, IsPretransitive G (S.space i) ∧ ∀ x : S.space i,
        (μ i : Measure (S.space i)) {x} = (Fintype.card (S.space i) : ℝ≥0∞)⁻¹) →
      ErgodicSMul G S.Limit (S.limitMeasure μ hμ : Measure S.Limit)) := by
  refine ⟨?_, S.isMinimal_limit_iff_existsUnique_invariant, fun h1 ↦
    S.ergodicSMul_limitMeasure_of_forall_isPretransitive μ hμ hμ_inv fun i ↦ (h1 i).1⟩
  rw [S.forall_isPretransitive_and_uniform_iff_existsUnique_invariant μ hμ_inv,
    ← S.isMinimal_limit_iff_existsUnique_invariant]
/-- Full-support 4-way `List.TFAE` equivalence between levelwise transitivity with uniform
marginals, minimality, ergodicity of `S.limitMeasure`, and unique ergodicity when
`∀ i x, 0 < μ i {x}`. -/
theorem tfae_profinite_of_forall_measure_singleton_pos [IsDirected I (· ≤ ·)] [Nonempty I]
    [Countable I] (μ : ∀ i, ProbabilityMeasure (S.space i)) (hμ : S.IsCompatibleMarginal μ)
    (hμ_inv : ∀ i, SMulInvariantMeasure G (S.space i) (μ i : Measure (S.space i)))
    (hμ_pos : ∀ (i : I) (x : S.space i), 0 < (μ i : Measure (S.space i)) {x}) :
    List.TFAE
      [∀ i, IsPretransitive G (S.space i) ∧ ∀ x : S.space i,
          (μ i : Measure (S.space i)) {x} = (Fintype.card (S.space i) : ℝ≥0∞)⁻¹,
        IsMinimal G S.Limit,
        ErgodicSMul G S.Limit (S.limitMeasure μ hμ : Measure S.Limit),
        ∃! ν : ProbabilityMeasure S.Limit,
          SMulInvariantMeasure G S.Limit (ν : Measure S.Limit)] := by
  have h124 := S.profinite_minimality_unique_ergodicity_iff μ hμ hμ_inv
  tfae_have 1 ↔ 2 := h124.1
  tfae_have 2 ↔ 4 := h124.2.1
  tfae_have 1 → 3 := h124.2.2
  tfae_have 3 → 1
  | herg => by
    intro i; have hpre : IsPretransitive G (S.space i) := by
      refine ⟨fun x y ↦ ?_⟩; by_contra hnot
      let O : Set (S.space i) := orbit G x; let B : Set S.Limit := S.proj i ⁻¹' O
      have hB_meas : MeasurableSet B := (S.measurable_proj i) .of_discrete
      let ν : Measure S.Limit := (S.limitMeasure μ hμ : Measure S.Limit)
      have hB_inv : ∀ g : G, (g • ·) ⁻¹' B =ᵐ[ν] B := fun g ↦ EventuallyEqSet.of_eq <| by
        ext z; simp only [B, O, mem_preimage, S.proj_smul, mem_orbit_iff]
        exact ⟨fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, by rw [mul_smul, inv_smul_eq_iff, hh]⟩,
          fun ⟨h, hh⟩ ↦ ⟨g * h, by rw [mul_smul, hh]⟩⟩
      rcases eventuallyEmptyOrUniv_iff.mp
          (herg.aeconst_of_forall_preimage_smul_ae_eq hB_meas hB_inv) with hB_univ | hB_emp
      · have hBc0 : ν Bᶜ = 0 := mem_ae_iff.mp hB_univ
        rw [show Bᶜ = S.proj i ⁻¹' Oᶜ from rfl, S.limitMeasure_preimage_proj] at hBc0
        have hyO : y ∈ Oᶜ := fun hy ↦ hnot (mem_orbit_iff.mp hy)
        exact ((hμ_pos i y).trans_le (measure_mono (singleton_subset_iff.mpr hyO))).ne' hBc0
      · have hB0 : ν B = 0 := by
          have h := mem_ae_iff.mp (show Bᶜ ∈ ae ν from hB_emp); rwa [compl_compl] at h
        rw [S.limitMeasure_preimage_proj] at hB0
        exact ((hμ_pos i x).trans_le
          (measure_mono (singleton_subset_iff.mpr (mem_orbit_self x)))).ne' hB0
    have : IsPretransitive G (S.space i) := hpre
    have : SMulInvariantMeasure G (S.space i) (μ i : Measure (S.space i)) := hμ_inv i
    exact ⟨hpre, measure_singleton_eq_inv_card_of_isPretransitive (G := G)
      (μ i : Measure (S.space i))⟩
  tfae_finish
end LemmaProfinite
section Counterexample
/-- Counterexample diagram without full support: `Equiv.Perm Bool` acting on `Option Bool` via
`Option.map σ` (fixing `none` and swapping `some false` and `some true`). -/
def nonFullSupportDiagram : InverseDiagram (Equiv.Perm Bool) Unit where
  space _ := Option Bool
  action _ :=
    { smul σ x := Option.map σ x
      one_smul x := by cases x <;> rfl
      mul_smul σ τ x := by cases x <;> rfl }
  transition _ _ _ := id
  transition_surjective _ _ _ := surjective_id
  transition_smul _ _ _ _ _ := rfl
  transition_refl _ _ := rfl
  transition_comp _ _ _ _ _ _ := rfl
/-- **Sharpness counterexample**: without full support `∀ i x, 0 < μ i {x}`, ergodicity of
`S.limitMeasure` does **not** imply levelwise transitivity, minimality, or unique ergodicity. -/
theorem exists_ergodic_not_isMinimal_of_measure_singleton_eq_zero :
    ∃ (μ : ∀ i, ProbabilityMeasure (nonFullSupportDiagram.space i))
      (hμ : nonFullSupportDiagram.IsCompatibleMarginal μ),
      (∀ i, SMulInvariantMeasure (Equiv.Perm Bool) (nonFullSupportDiagram.space i)
        (μ i : Measure (nonFullSupportDiagram.space i))) ∧
      ErgodicSMul (Equiv.Perm Bool) nonFullSupportDiagram.Limit
        (nonFullSupportDiagram.limitMeasure μ hμ : Measure nonFullSupportDiagram.Limit) ∧
      ¬ IsPretransitive (Equiv.Perm Bool) (nonFullSupportDiagram.space ()) ∧
      ¬ IsMinimal (Equiv.Perm Bool) nonFullSupportDiagram.Limit ∧
      ¬ (∃! ν : ProbabilityMeasure nonFullSupportDiagram.Limit,
          SMulInvariantMeasure (Equiv.Perm Bool) nonFullSupportDiagram.Limit
            (ν : Measure nonFullSupportDiagram.Limit)) := by
  let S := nonFullSupportDiagram
  let p₁ : S.space () := some false; let p₂ : S.space () := some true
  let p₀ : S.space () := (none : Option Bool)
  let m₀ : Measure (S.space ()) := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac p₁ + Measure.dirac p₂)
  have hm₀ : ∀ A : Set (S.space ()), m₀ A =
      (2 : ℝ≥0∞)⁻¹ * (Set.indicator A 1 p₁ + Set.indicator A 1 p₂) := fun A ↦ by
    rw [smul_apply, add_apply, Measure.dirac_apply' p₁ .of_discrete,
      Measure.dirac_apply' p₂ .of_discrete, smul_eq_mul]
  have hm₀_prob : IsProbabilityMeasure m₀ := ⟨by
    rw [hm₀, indicator_univ, Pi.one_apply, Pi.one_apply, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  let μ : ∀ i : Unit, ProbabilityMeasure (S.space i) := fun _ ↦ ⟨m₀, hm₀_prob⟩
  have hμ : S.IsCompatibleMarginal μ := fun _ _ _ ↦ Measure.map_id
  have hμ_inv : ∀ i, SMulInvariantMeasure (Equiv.Perm Bool) (S.space i) (μ i : Measure _) := by
    intro ⟨⟩; refine ⟨fun σ A _ ↦ ?_⟩
    change m₀ ((fun x : S.space () ↦ σ • x) ⁻¹' A) = m₀ A; rw [hm₀, hm₀]; congr 1
    change Set.indicator A 1 (σ • p₁) + Set.indicator A 1 (σ • p₂) = _
    rcases Bool.dichotomy (σ false) with hsf | hsf <;>
      rcases Bool.dichotomy (σ true) with hst | hst
    · exact False.elim (σ.injective.ne (by decide : true ≠ false) (hst.trans hsf.symm))
    · rw [show σ • p₁ = p₁ from congrArg some hsf,
        show σ • p₂ = p₂ from congrArg some hst]
    · rw [show σ • p₁ = p₂ from congrArg some hsf,
        show σ • p₂ = p₁ from congrArg some hst, add_comm]
    · exact False.elim (σ.injective.ne (by decide : true ≠ false) (hst.trans hsf.symm))
  have herg : ErgodicSMul (Equiv.Perm Bool) S.Limit (S.limitMeasure μ hμ : Measure _) := by
    refine { toSMulInvariantMeasure := S.smulInvariantMeasure_limitMeasure μ hμ hμ_inv
             aeconst_of_forall_preimage_smul_ae_eq := ?_ }
    intro B _ hBinv
    let z₁ : S.Limit := ⟨fun _ ↦ p₁, fun _ _ _ ↦ rfl⟩
    let z₂ : S.Limit := ⟨fun _ ↦ p₂, fun _ _ _ ↦ rfl⟩
    have hlim_eq : ∀ E : Set S.Limit, (S.limitMeasure μ hμ : Measure S.Limit) E =
        (2 : ℝ≥0∞)⁻¹ * (Set.indicator E 1 z₁ + Set.indicator E 1 z₂) := fun E ↦ by
      have hEA : E = S.proj () ⁻¹' (S.proj () '' E) := by
        ext z; refine ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ ?_⟩
        exact (Limit.ext fun ⟨⟩ ↦ hwz.symm : z = w) ▸ hw
      conv_lhs => rw [hEA]
      rw [S.limitMeasure_preimage_proj]; change m₀ (S.proj () '' E) = _; rw [hm₀]; congr 1
      have hmem : ∀ (p : S.space ()) (z : S.Limit), z.1 () = p →
          Set.indicator (S.proj () '' E) (1 : S.space () → ℝ≥0∞) p =
            Set.indicator E (1 : S.Limit → ℝ≥0∞) z := fun p z hzp ↦ by
        have hpz : p ∈ S.proj () '' E ↔ z ∈ E :=
          ⟨fun ⟨w, hw, hwp⟩ ↦
              (Limit.ext fun ⟨⟩ ↦ hzp.trans hwp.symm : z = w).symm ▸ hw,
            fun hz ↦ ⟨z, hz, hzp⟩⟩
        by_cases hz : z ∈ E
        · rw [indicator_of_mem (hpz.mpr hz), indicator_of_mem hz]; rfl
        · rw [indicator_of_notMem (mt hpz.mp hz), indicator_of_notMem hz]
      rw [hmem p₁ z₁ rfl, hmem p₂ z₂ rfl]
    have hsdiff := ae_eq_set.mp (hBinv (Equiv.swap false true))
    have hiff12 : z₁ ∈ B ↔ z₂ ∈ B := by
      have hz_smul : Equiv.swap false true • z₁ = z₂ :=
        Limit.ext fun ⟨⟩ ↦ congrArg some (by decide : Equiv.swap false true false = true)
      have hnull : ∀ {E : Set S.Limit},
          (S.limitMeasure μ hμ : Measure _) E = 0 → z₁ ∉ E := fun {E} h0 hz1 ↦ by
        rw [hlim_eq, indicator_of_mem hz1, Pi.one_apply] at h0
        exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
          (by positivity)).ne' h0
      exact ⟨fun hz1 ↦ by_contra fun hz2 ↦
          hnull hsdiff.2 ⟨hz1, fun hp ↦ hz2 (hz_smul ▸ hp)⟩,
        fun hz2 ↦ by_contra fun hz1 ↦
          hnull hsdiff.1 ⟨by change Equiv.swap false true • z₁ ∈ B; rwa [hz_smul], hz1⟩⟩
    rw [eventuallyEmptyOrUniv_iff]; by_cases hz1 : z₁ ∈ B
    · left; change B ∈ ae _; rw [mem_ae_iff, hlim_eq]; simp [hz1, hiff12.mp hz1]
    · right; change Bᶜ ∈ ae _; rw [mem_ae_iff, compl_compl, hlim_eq]; simp [hz1, mt hiff12.mpr hz1]
  have hnot_pre : ¬ IsPretransitive (Equiv.Perm Bool) (S.space ()) := fun hpre ↦ by
    obtain ⟨σ, hσ⟩ := hpre.exists_smul_eq p₀ p₁
    exact Bool.false_ne_true (congrArg Option.isSome (hσ : Option.map σ none = some false))
  have hnot_min : ¬ IsMinimal (Equiv.Perm Bool) S.Limit := fun hmin ↦
    hnot_pre (S.isMinimal_limit_iff_forall_isPretransitive.mp hmin ())
  exact ⟨μ, hμ, hμ_inv, herg, hnot_pre, hnot_min,
    fun huniq ↦ hnot_min (S.isMinimal_limit_iff_existsUnique_invariant.mpr huniq)⟩
end Counterexample

end InverseDiagram

section AllosteryDefs

/-- An action of a group `G` on a topological measurable space `(X, μ)` is **allosteric** if
`G ↷ X` is minimal and topologically free, while `μ` is a `G`-invariant ergodic probability
measure with respect to which `G ↷ (X, μ)` is **not** essentially free. -/
@[mk_iff]
class IsAllosteric (G X : Type*) [Group G] [TopologicalSpace X] [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) : Prop where
  /-- Every `G`-orbit is dense in `X`. -/
  isMinimal : IsMinimal G X
  /-- `μ` is a probability measure on `X`. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- `μ` is `G`-invariant. -/
  smulInvariantMeasure : SMulInvariantMeasure G X μ
  /-- `μ` is `G`-ergodic. -/
  ergodicSMul : ErgodicSMul G X μ
  /-- `G ↷ X` is topologically free (`interior (fixedBy X g) = ∅` for all `g ≠ 1`). -/
  isTopologicallyFree : IsTopologicallyFree G X
  /-- `G ↷ (X, μ)` is not essentially free (`μ {x | stabilizer G x = ⊥}ᶜ ≠ 0`). -/
  not_isEssentiallyFree : ¬ IsEssentiallyFree G X μ
attribute [simp, grind =] isAllosteric_iff
/-- Definitional unfolding of `MulAction.IsAllosteric`. -/
theorem isAllosteric_def (G X : Type*) [Group G] [TopologicalSpace X] [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) : IsAllosteric G X μ =
      (IsMinimal G X ∧ IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧
        ErgodicSMul G X μ ∧ IsTopologicallyFree G X ∧ ¬ IsEssentiallyFree G X μ) :=
  propext (isAllosteric_iff G X μ)
/-- Every continuous allosteric action of a countable group on an `[OpensMeasurableSpace X]` fails
exact clopen almost finiteness (`MulAction.IsAlmostFinite`). -/
theorem IsAllosteric.not_isAlmostFinite {G X : Type*} [Group G] [Countable G] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {μ : Measure X} (h : IsAllosteric G X μ) : ¬ IsAlmostFinite G X := by
  intro _; have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have : SMulInvariantMeasure G X μ := h.smulInvariantMeasure
  exact h.not_isEssentiallyFree IsAlmostFinite.isEssentiallyFree
private theorem not_isAllosteric_of_forall_stabilizer_eq_bot {G X : Type*} [Group G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X] {μ : Measure X}
    (h : IsAllosteric G X μ → ∀ x : X, stabilizer G x = ⊥) :
    ¬ IsAllosteric G X μ := fun hA ↦ by
  have : IsProbabilityMeasure μ := hA.isProbabilityMeasure
  refine hA.not_isEssentiallyFree ⟨?_⟩
  have hempty : ({x : X | stabilizer G x = ⊥}ᶜ : Set X) = ∅ := by ext x; simp [h hA x]
  rw [hempty, measure_empty]
/-- No continuous action of a commutative group `G` on a Hausdorff space `X` is allosteric. -/
theorem not_isAllosteric_of_commGroup {G X : Type*} [CommGroup G] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X] (μ : Measure X) :
    ¬ IsAllosteric G X μ :=
  not_isAllosteric_of_forall_stabilizer_eq_bot fun hA x ↦ by
    have : IsMinimal G X := hA.isMinimal; rw [Subgroup.eq_bot_iff_forall]; intro g hg; by_contra hg1
    have horb_sub : orbit G x ⊆ fixedBy X g := by
      rintro _ ⟨h, rfl⟩; change g • (h • x) = h • x
      rw [← mul_smul, mul_comm, mul_smul, mem_stabilizer_iff.mp hg]
    have huniv : fixedBy X g = Set.univ :=
      eq_univ_of_subset (closure_minimal horb_sub (isClosed_eq (continuous_const_smul g)
        continuous_id)) (dense_iff_closure_eq.mp (MulAction.dense_orbit G x))
    have htf := (isTopologicallyFree_iff.mp hA.isTopologicallyFree) g hg1
    rw [huniv, interior_univ] at htf; exact Set.notMem_empty x (htf ▸ mem_univ x)
/-- No action of a finite group `G` on a `T₁` topological space `X` is allosteric. -/
theorem not_isAllosteric_of_finite {G X : Type*} [Group G] [Finite G] [TopologicalSpace X]
    [T1Space X] [MeasurableSpace X] [MulAction G X] (μ : Measure X) :
    ¬ IsAllosteric G X μ :=
  not_isAllosteric_of_forall_stabilizer_eq_bot fun hA x ↦ by
    have : IsMinimal G X := hA.isMinimal; rw [Subgroup.eq_bot_iff_forall]; intro g hg; by_contra hg1
    have horb_fin : (orbit G x).Finite := Set.finite_range (fun h : G ↦ h • x)
    have horb_eq : orbit G x = Set.univ := by
      rw [← horb_fin.isClosed.closure_eq]
      exact dense_iff_closure_eq.mp (MulAction.dense_orbit G x)
    have hopen : IsOpen ({x} : Set X) :=
      isClosed_compl_iff.mp (((horb_eq ▸ horb_fin).subset (subset_univ _)).isClosed)
    have hx_int : x ∈ interior (fixedBy X g) :=
      mem_interior.mpr ⟨{x}, singleton_subset_iff.mpr (mem_stabilizer_iff.mp hg), hopen, rfl⟩
    exact Set.notMem_empty x
      (((isTopologicallyFree_iff.mp hA.isTopologicallyFree) g hg1) ▸ hx_int)
end AllosteryDefs

section CosetInverseDiagram

/-- Finite intersection `⨅ i ∈ F, Γ i` of a family of subgroups `Γ : ι → Subgroup G`. -/
def cosetSubgroup {G ι : Type*} [Group G] (Γ : ι → Subgroup G) (F : Finset ι) : Subgroup G :=
  ⨅ i ∈ F, Γ i
/-- Definitional formula for `MulAction.cosetSubgroup`. -/
theorem cosetSubgroup_def {G ι : Type*} [Group G] (Γ : ι → Subgroup G) (F : Finset ι) :
    cosetSubgroup Γ F = ⨅ i ∈ F, Γ i := rfl
/-- Evaluation of `MulAction.cosetSubgroup` on `∅`. -/
@[simp, grind =]
theorem cosetSubgroup_empty {G ι : Type*} [Group G] (Γ : ι → Subgroup G) :
    cosetSubgroup Γ (∅ : Finset ι) = ⊤ := by simp [cosetSubgroup]
/-- Inclusion monotonicity of `cosetSubgroup`: larger finite sets give smaller intersections. -/
theorem cosetSubgroup_antitone {G ι : Type*} [Group G] (Γ : ι → Subgroup G)
    {F₁ F₂ : Finset ι} (h : F₁ ⊆ F₂) : cosetSubgroup Γ F₂ ≤ cosetSubgroup Γ F₁ := biInf_mono h
/-- Each `cosetSubgroup Γ F` has finite index whenever every `Γ i` has finite index. -/
instance instFiniteIndexCosetSubgroup {G ι : Type*} [Group G] (Γ : ι → Subgroup G)
    [∀ i, (Γ i).FiniteIndex] (F : Finset ι) : (cosetSubgroup Γ F).FiniteIndex :=
  Subgroup.finiteIndex_iInf' Γ fun _ _ ↦ inferInstance
/-- Inverse diagram of finite left-coset spaces `G ⧸ (⨅ i ∈ F, Γ i)` over `F : Finset ι`. -/
noncomputable def cosetInverseDiagram {G ι : Type*} [Group G] (Γ : ι → Subgroup G)
    [∀ i, (Γ i).FiniteIndex] : InverseDiagram G (Finset ι) where
  space F := G ⧸ cosetSubgroup Γ F
  fintype _ := Subgroup.fintypeQuotientOfFiniteIndex
  nonempty _ := ⟨(1 : G)⟩
  action _ := inferInstance
  transition {_ _} h := Subgroup.quotientMapOfLE (cosetSubgroup_antitone Γ h)
  transition_surjective {_ _} _ q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨(g : G ⧸ _), rfl⟩
  transition_smul {_ _} _ _ x := by obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective x; rfl
  transition_refl _ x := by obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective x; rfl
  transition_comp {_ _ _} _ _ x := by obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective x; rfl
/-- Left multiplication of `G` on `(cosetInverseDiagram Γ).space F` is transitive. -/
instance instIsPretransitiveCosetInverseDiagram {G ι : Type*} [Group G] (Γ : ι → Subgroup G)
    [∀ i, (Γ i).FiniteIndex] (F : Finset ι) :
    IsPretransitive G ((cosetInverseDiagram Γ).space F) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨b * a⁻¹, by
    change ((b * a⁻¹ * a : G) : G ⧸ cosetSubgroup Γ F) = (b : G ⧸ cosetSubgroup Γ F)
    rw [inv_mul_cancel_right]⟩
/-- Uniform probability measure family on `(cosetInverseDiagram Γ).space F`. -/
noncomputable def cosetUniformMeasure {G ι : Type*} [Group G] (Γ : ι → Subgroup G)
    [∀ i, (Γ i).FiniteIndex] (F : Finset ι) :
    ProbabilityMeasure ((cosetInverseDiagram Γ).space F) := by
  let S := cosetInverseDiagram Γ
  refine ⟨(Fintype.card (S.space F) : ℝ≥0∞)⁻¹ • Measure.count, ⟨?_⟩⟩
  rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card,
    smul_eq_mul]; norm_cast
  exact ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr (S.nonempty F)).ne')
    (ENNReal.natCast_ne_top _)
/-- Singleton evaluation of `cosetUniformMeasure`. -/
@[simp, grind =]
theorem cosetUniformMeasure_singleton {G ι : Type*} [Group G] (Γ : ι → Subgroup G)
    [∀ i, (Γ i).FiniteIndex] (F : Finset ι) (q : (cosetInverseDiagram Γ).space F) :
    (cosetUniformMeasure Γ F : Measure ((cosetInverseDiagram Γ).space F)) {q} =
      (Fintype.card ((cosetInverseDiagram Γ).space F) : ℝ≥0∞)⁻¹ := by
  let S := cosetInverseDiagram Γ
  change ((Fintype.card (S.space F) : ℝ≥0∞)⁻¹ • Measure.count) {q} = _
  rw [smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
/-- `G`-invariance of `cosetUniformMeasure Γ F`. -/
theorem smulInvariantMeasure_cosetUniformMeasure {G ι : Type*} [Group G] (Γ : ι → Subgroup G)
    [∀ i, (Γ i).FiniteIndex] (F : Finset ι) :
    SMulInvariantMeasure G ((cosetInverseDiagram Γ).space F)
      (cosetUniformMeasure Γ F : Measure ((cosetInverseDiagram Γ).space F)) := by
  let S := cosetInverseDiagram Γ; refine ⟨fun g A _ ↦ ?_⟩
  change ((Fintype.card (S.space F) : ℝ≥0∞)⁻¹ • Measure.count) ((g • ·) ⁻¹' A) =
    ((Fintype.card (S.space F) : ℝ≥0∞)⁻¹ • Measure.count) A
  rw [smul_apply, smul_apply]; congr 1
  have hpre : ((g • ·) ⁻¹' A : Set (S.space F)) = (g⁻¹ • ·) '' A := by
    ext q; simp only [mem_preimage, mem_image]
    exact ⟨fun h ↦ ⟨g • q, h, inv_smul_smul g q⟩,
      fun ⟨r, hr, hrq⟩ ↦ by rw [← hrq, smul_inv_smul]; exact hr⟩
  rw [hpre, Measure.count_apply .of_discrete, Measure.count_apply .of_discrete,
    (MulAction.injective g⁻¹).encard_image]
/-- Compatibility of `cosetUniformMeasure Γ` along `cosetInverseDiagram Γ` transitions. -/
theorem isCompatibleMarginal_cosetUniformMeasure {G ι : Type*} [Group G] (Γ : ι → Subgroup G)
    [∀ i, (Γ i).FiniteIndex] :
    (cosetInverseDiagram Γ).IsCompatibleMarginal (cosetUniformMeasure Γ) := fun F₁ F₂ h ↦ by
  classical
  let S := cosetInverseDiagram Γ
  let ν : Measure (S.space F₁) :=
    (cosetUniformMeasure Γ F₂ : Measure (S.space F₂)).map (S.transition h)
  have : SMulInvariantMeasure G (S.space F₁) ν := ⟨fun g A _ ↦ by
    rw [Measure.map_apply (measurable_of_countable _) .of_discrete,
      Measure.map_apply (measurable_of_countable _) .of_discrete]
    have hpre : S.transition h ⁻¹' ((g • ·) ⁻¹' A) =
        (g • ·) ⁻¹' (S.transition h ⁻¹' A) := by ext q; simp [S.transition_smul h]
    rw [hpre]
    exact (smulInvariantMeasure_cosetUniformMeasure Γ F₂).measure_preimage_smul g .of_discrete⟩
  ext A _
  let FA : Finset (S.space F₁) := (Finset.univ : Finset (S.space F₁)).filter (· ∈ A)
  have hunion : A = ⋃ q ∈ FA, ({q} : Set (S.space F₁)) := by ext q; simp [FA]
  have hdisj : (FA : Set (S.space F₁)).PairwiseDisjoint (fun q ↦ ({q} : Set (S.space F₁))) :=
    fun _ _ _ _ hne ↦ disjoint_singleton.mpr hne
  rw [hunion, measure_biUnion_finset hdisj fun _ _ ↦ .of_discrete,
    measure_biUnion_finset hdisj fun _ _ ↦ .of_discrete]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [cosetUniformMeasure_singleton]
  exact InverseDiagram.measure_singleton_eq_inv_card_of_isPretransitive (G := G) ν q
/-- Canonical projective limit uniform probability measure on `(cosetInverseDiagram Γ).Limit`. -/
noncomputable def cosetLimitMeasure {G ι : Type*} [Group G] [Countable ι] (Γ : ι → Subgroup G)
    [∀ i, (Γ i).FiniteIndex] : ProbabilityMeasure (cosetInverseDiagram Γ).Limit :=
  (cosetInverseDiagram Γ).limitMeasure (cosetUniformMeasure Γ)
    (isCompatibleMarginal_cosetUniformMeasure Γ)
/-- When the finite indices `(Γ i).index` are pairwise coprime on `F : Finset ι`, the
intersection `cosetSubgroup Γ F` has index `∏ i ∈ F, (Γ i).index` (without normality). -/
theorem index_cosetSubgroup_eq_prod_of_pairwise_coprime {G ι : Type*} [Group G]
    (Γ : ι → Subgroup G) [∀ i, (Γ i).FiniteIndex] {F : Finset ι}
    (hcop : (F : Set ι).Pairwise fun i j ↦ Nat.Coprime (Γ i).index (Γ j).index) :
    (cosetSubgroup Γ F).index = ∏ i ∈ F, (Γ i).index := by
  classical
  have hdvd : (∏ i ∈ F, (Γ i).index) ∣ (cosetSubgroup Γ F).index := by
    revert hcop; refine Finset.induction_on F (by simp) fun a s has ih hcop ↦ ?_
    rw [Finset.prod_insert has]
    have hcop_s : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (Γ i).index (Γ j).index :=
      hcop.mono (Finset.subset_insert a s)
    have hcop_prod : Nat.Coprime (Γ a).index (∏ i ∈ s, (Γ i).index) :=
      Nat.coprime_prod_right_iff.mpr fun b hb ↦ hcop (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hb) (fun hab ↦ has (hab ▸ hb))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd
      (Subgroup.index_dvd_of_le (iInf₂_le a (Finset.mem_insert_self a s)))
      ((ih hcop_s).trans
        (Subgroup.index_dvd_of_le (cosetSubgroup_antitone Γ (Finset.subset_insert a s))))
  have hle : (cosetSubgroup Γ F).index ≤ ∏ i ∈ F, (Γ i).index := by
    rw [cosetSubgroup_def, iInf_subtype']
    exact (Subgroup.index_iInf_le (fun i : F ↦ Γ i.1)).trans_eq
      (Finset.prod_coe_sort F fun i ↦ (Γ i).index)
  exact le_antisymm hle (Nat.le_of_dvd Subgroup.index_pos hdvd)
/-- `G`-equivariant equivalence `(G ⧸ cosetSubgroup Γ F) ≃ ∀ i : F, G ⧸ Γ i` when the
indices `(Γ i).index` are pairwise coprime on `F`. -/
noncomputable def cosetQuotientEquivPiOfPairwiseCoprime {G ι : Type*} [Group G]
    (Γ : ι → Subgroup G) [∀ i, (Γ i).FiniteIndex] {F : Finset ι}
    (hcop : (F : Set ι).Pairwise fun i j ↦ Nat.Coprime (Γ i).index (Γ j).index) :
    (G ⧸ cosetSubgroup Γ F) ≃ ∀ i : F, G ⧸ Γ i.1 := by
  classical
  let instF : Fintype (G ⧸ cosetSubgroup Γ F) := Subgroup.fintypeQuotientOfFiniteIndex
  let instFi : ∀ i, Fintype (G ⧸ Γ i) := fun _ ↦ Subgroup.fintypeQuotientOfFiniteIndex
  let φ : G ⧸ cosetSubgroup Γ F → ∀ i : F, G ⧸ Γ i.1 :=
    fun q i ↦ Subgroup.quotientMapOfLE (iInf₂_le i.1 i.2) q
  have hφ_inj : Injective φ := by
    intro q₁ q₂ hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
    rw [QuotientGroup.eq, cosetSubgroup, Subgroup.mem_iInf]
    intro i; rw [Subgroup.mem_iInf]; intro hi
    exact QuotientGroup.eq.mp (congrFun hab ⟨i, hi⟩)
  have hcard :
      Fintype.card (G ⧸ cosetSubgroup Γ F) = Fintype.card (∀ i : F, G ⧸ Γ i.1) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card,
      index_cosetSubgroup_eq_prod_of_pairwise_coprime Γ hcop, Fintype.card_pi,
      ← Finset.prod_coe_sort F]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact Equiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩)
@[simp]
private lemma cosetQuotientEquivPiOfPairwiseCoprime_smul {G ι : Type*} [Group G]
    (Γ : ι → Subgroup G) [∀ i, (Γ i).FiniteIndex] {F : Finset ι}
    (hcop : (F : Set ι).Pairwise fun i j ↦ Nat.Coprime (Γ i).index (Γ j).index)
    (g : G) (q : G ⧸ cosetSubgroup Γ F) (i : F) :
    cosetQuotientEquivPiOfPairwiseCoprime Γ hcop (g • q) i =
      g • cosetQuotientEquivPiOfPairwiseCoprime Γ hcop q i := by
  obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective q; rfl
/-- Real infinite product `∏' i, (1 - ε i)` for `ε i ∈ (0, 1)` is always `Multipliable`,
preventing Mathlib's junk-value fallback `tprod_eq_one_of_not_multipliable`, and satisfies
`∏' i, (1 - ε i) ≤ ∏ i ∈ F, (1 - ε i)` for every `F : Finset ι`. -/
theorem multipliable_and_tprod_le_prod_one_sub {ι : Type*} {ε : ι → ℝ}
    (hε0 : ∀ i, 0 < ε i) (hε1 : ∀ i, ε i < 1) :
    Multipliable (fun i ↦ 1 - ε i) ∧
      ∀ F : Finset ι, (∏' i, (1 - ε i)) ≤ ∏ i ∈ F, (1 - ε i) := by
  have h0 : ∀ i, 0 ≤ 1 - ε i := fun i ↦ sub_nonneg.mpr (hε1 i).le
  have h1 : ∀ i, 1 - ε i ≤ 1 := fun i ↦ sub_le_self 1 (hε0 i).le
  have hanti : Antitone (fun F : Finset ι ↦ ∏ i ∈ F, (1 - ε i)) :=
    Finset.prod_anti_set_of_le_one₀ h0 h1
  have hbdd : BddBelow (Set.range fun F : Finset ι ↦ ∏ i ∈ F, (1 - ε i)) :=
    ⟨0, by rintro _ ⟨F, rfl⟩; exact Finset.prod_nonneg fun i _ ↦ h0 i⟩
  have hhas : HasProd (fun i ↦ 1 - ε i) (⨅ F : Finset ι, ∏ i ∈ F, (1 - ε i)) :=
    tendsto_atTop_ciInf hanti hbdd
  exact ⟨hhas.multipliable, fun F ↦ hhas.tprod_eq ▸ ciInf_le hbdd F⟩
private noncomputable def identityCoset {G ι : Type*} [Group G] (Γ : ι → Subgroup G)
    [∀ i, (Γ i).FiniteIndex] : (cosetInverseDiagram Γ).Limit :=
  ⟨fun F ↦ ((1 : G) : G ⧸ cosetSubgroup Γ F), fun _ _ _ ↦ rfl⟩
private theorem stabilizer_identityCoset_eq_bot {G : Type*} [Group G]
    (Γ : {g : G // g ≠ 1} → Subgroup G) [∀ γ, (Γ γ).FiniteIndex]
    (hnotMem : ∀ γ : {g : G // g ≠ 1}, γ.1 ∉ Γ γ) :
    stabilizer G (identityCoset Γ) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro g hg; by_contra hg1
  let γ : {g : G // g ≠ 1} := ⟨g, hg1⟩
  have hfix : (cosetInverseDiagram Γ).proj {γ} (g • identityCoset Γ) =
      (cosetInverseDiagram Γ).proj {γ} (identityCoset Γ) :=
    congrArg ((cosetInverseDiagram Γ).proj {γ}) (mem_stabilizer_iff.mp hg)
  rw [InverseDiagram.proj_smul] at hfix
  change ((g * 1 : G) : G ⧸ cosetSubgroup Γ {γ}) =
    ((1 : G) : G ⧸ cosetSubgroup Γ {γ}) at hfix
  rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff] at hfix
  exact hnotMem γ
    ((iInf₂_le γ (Finset.mem_singleton_self γ) : cosetSubgroup Γ {γ} ≤ Γ γ) hfix)
/-- **Profinite Allosteric Criterion (uniform lower-bound form)**: if `S ≠ ⊥`, `Γ` has pairwise
coprime finite indices, `γ.1 ∉ Γ γ`, and `(1 - ε γ) * (Γ γ).index` cosets in `G ⧸ Γ γ` fixed
by `S` with `ε γ < 1` and `0 < c ≤ ∏ γ ∈ F, (1 - ε γ)`, then `G ↷ (cosetInverseDiagram Γ).Limit`
with `cosetLimitMeasure Γ` is allosteric, profinite, has comparison, fails almost finiteness,
and `ENNReal.ofReal c ≤ μ {x | ∀ s ∈ S, s • x = x}`. -/
theorem cosetInverseDiagram_isAllosteric_of_prod_ge {G : Type*} [Group G] [Countable G]
    (S : Subgroup G) (hS : S ≠ ⊥)
    (Γ : {g : G // g ≠ 1} → Subgroup G) [∀ γ, (Γ γ).FiniteIndex]
    (hcop : Pairwise fun γ₁ γ₂ : {g : G // g ≠ 1} ↦
      Nat.Coprime (Γ γ₁).index (Γ γ₂).index)
    (hnotMem : ∀ γ : {g : G // g ≠ 1}, γ.1 ∉ Γ γ)
    (ε : {g : G // g ≠ 1} → ℝ) (hε1 : ∀ γ, ε γ < 1)
    {c : ℝ} (hc : 0 < c)
    (hprod : ∀ F : Finset {g : G // g ≠ 1}, c ≤ ∏ γ ∈ F, (1 - ε γ))
    (hfix : ∀ γ : {g : G // g ≠ 1},
      (1 - ε γ) * ((Γ γ).index : ℝ) ≤
        ({q : G ⧸ Γ γ | ∀ s ∈ S, s • q = q}.ncard : ℝ)) :
    let Sys := cosetInverseDiagram Γ
    let μ := (cosetLimitMeasure Γ : Measure Sys.Limit)
    IsAllosteric G Sys.Limit μ ∧ IsProfiniteAction G Sys.Limit ∧ HasComparison G Sys.Limit ∧
      ¬ IsAlmostFinite G Sys.Limit ∧
      ENNReal.ofReal c ≤ μ {x : Sys.Limit | ∀ s ∈ S, s • x = x} := by
  classical
  let ι := {g : G // g ≠ 1}; let Sys := cosetInverseDiagram Γ
  let μP := cosetLimitMeasure Γ; let μ : Measure Sys.Limit := (μP : Measure Sys.Limit)
  have htrans : ∀ F : Finset ι, IsPretransitive G (Sys.space F) := fun _ ↦ inferInstance
  have hmin : IsMinimal G Sys.Limit := Sys.isMinimal_limit_iff_forall_isPretransitive.mpr htrans
  have : IsMinimal G Sys.Limit := hmin
  have hinv : SMulInvariantMeasure G Sys.Limit μ :=
    Sys.smulInvariantMeasure_limitMeasure (cosetUniformMeasure Γ)
      (isCompatibleMarginal_cosetUniformMeasure Γ) (smulInvariantMeasure_cosetUniformMeasure Γ)
  have herg : ErgodicSMul G Sys.Limit μ :=
    Sys.ergodicSMul_limitMeasure_of_forall_isPretransitive (cosetUniformMeasure Γ)
      (isCompatibleMarginal_cosetUniformMeasure Γ) (smulInvariantMeasure_cosetUniformMeasure Γ)
      htrans
  have hstab_y₀ : stabilizer G (identityCoset Γ) = ⊥ :=
    stabilizer_identityCoset_eq_bot Γ hnotMem
  have hTF : IsTopologicallyFree G Sys.Limit := by
    rw [isTopologicallyFree_iff_dense_trivialStabilizer]
    refine (MulAction.dense_orbit G (identityCoset Γ)).mono ?_
    rintro _ ⟨g, rfl⟩; change stabilizer G (g • identityCoset Γ) = ⊥
    rw [stabilizer_smul_eq_stabilizer_map_conj, hstab_y₀, Subgroup.map_bot]
  let FixLevel : ∀ F : Finset ι, Set (Sys.space F) :=
    fun F ↦ {q : Sys.space F | ∀ s ∈ S, s • q = q}
  have hFix_ge : ∀ F : Finset ι,
      ENNReal.ofReal c ≤ μ (Sys.proj F ⁻¹' FixLevel F) := fun F ↦ by
    rw [show μ (Sys.proj F ⁻¹' FixLevel F) =
        (cosetUniformMeasure Γ F : Measure _) (FixLevel F) from
      Sys.limitMeasure_preimage_proj _ _ F (FixLevel F)]
    let instF : Fintype (G ⧸ cosetSubgroup Γ F) := Subgroup.fintypeQuotientOfFiniteIndex
    let instFi : ∀ γ : ι, Fintype (G ⧸ Γ γ) :=
      fun _ ↦ Subgroup.fintypeQuotientOfFiniteIndex
    let e := cosetQuotientEquivPiOfPairwiseCoprime Γ (hcop.set_pairwise ↑F)
    let FixF : Finset (Sys.space F) :=
      Finset.univ.filter fun q : Sys.space F ↦ ∀ s ∈ S, s • q = q
    let FixComp : ∀ γ : ι, Finset (G ⧸ Γ γ) :=
      fun γ ↦ Finset.univ.filter fun q ↦ ∀ s ∈ S, s • q = q
    have hcard_eq : FixF.card = ∏ γ : F, (FixComp γ.1).card := by
      have hbij : ↥FixF ≃ ∀ γ : F, ↥(FixComp γ.1) :=
        { toFun := fun q γ ↦
            let q' : G ⧸ cosetSubgroup Γ F := q.1
            ⟨e q' γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs ↦ by
              have hq : s • q' = q' := (Finset.mem_filter.mp q.2).2 s hs
              rw [← cosetQuotientEquivPiOfPairwiseCoprime_smul, hq]⟩⟩
          invFun := fun f ↦
            let x : G ⧸ cosetSubgroup Γ F := e.symm (fun γ ↦ (f γ).1)
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs ↦
              show s • x = x from e.injective <| funext fun γ ↦ by
                rw [cosetQuotientEquivPiOfPairwiseCoprime_smul, e.apply_symm_apply,
                  (Finset.mem_filter.mp (f γ).2).2 s hs]⟩⟩
          left_inv := fun q ↦ Subtype.ext (e.symm_apply_apply (q.1 : G ⧸ cosetSubgroup Γ F))
          right_inv := fun f ↦ funext fun γ ↦
            Subtype.ext (congrFun (e.apply_symm_apply _) γ) }
      calc
        FixF.card = Fintype.card ↥FixF := (Fintype.card_coe FixF).symm
        _ = Fintype.card (∀ γ : F, ↥(FixComp γ.1)) := Fintype.card_congr hbij
        _ = ∏ γ : F, Fintype.card ↥(FixComp γ.1) := Fintype.card_pi
        _ = ∏ γ : F, (FixComp γ.1).card :=
          Finset.prod_congr rfl fun γ _ ↦ Fintype.card_coe (FixComp γ.1)
    have hmeas_eq : (cosetUniformMeasure Γ F : Measure _) (FixLevel F) =
        (FixF.card : ℝ≥0∞) * (Fintype.card (Sys.space F) : ℝ≥0∞)⁻¹ := by
      have hcoe : (FixF : Set (Sys.space F)) = FixLevel F := by ext q; simp [FixF, FixLevel]
      change (Fintype.card (Sys.space F) : ℝ≥0∞)⁻¹ * Measure.count (FixLevel F) = _
      rw [← hcoe, Measure.count_apply_finset, mul_comm]
    have hindex_F : Fintype.card (Sys.space F) = ∏ γ ∈ F, (Γ γ).index := by
      rw [← Nat.card_eq_fintype_card]; change (cosetSubgroup Γ F).index = _
      exact index_cosetSubgroup_eq_prod_of_pairwise_coprime Γ (hcop.set_pairwise ↑F)
    have hprod_fix : (∏ γ ∈ F, (1 - ε γ) * ((Γ γ).index : ℝ)) ≤
        ∏ γ ∈ F, ((FixComp γ).card : ℝ) := by
      refine Finset.prod_le_prod₀
        (fun γ _ ↦ mul_nonneg (sub_nonneg.mpr (hε1 γ).le) (Nat.cast_nonneg _)) fun γ _ ↦ ?_
      have hcset : ((FixComp γ : Finset (G ⧸ Γ γ)) : Set (G ⧸ Γ γ)) =
          {q : G ⧸ Γ γ | ∀ s ∈ S, s • q = q} := by ext q; simp [FixComp]
      rw [← Set.ncard_coe_finset, hcset]; exact hfix γ
    have hreal_ge : c * (Fintype.card (Sys.space F) : ℝ) ≤ (FixF.card : ℝ) := by
      rw [hindex_F, hcard_eq, Finset.prod_coe_sort F (fun γ ↦ (FixComp γ).card)]; push_cast
      calc
        c * ∏ γ ∈ F, ((Γ γ).index : ℝ)
            ≤ (∏ γ ∈ F, (1 - ε γ)) * (∏ γ ∈ F, ((Γ γ).index : ℝ)) :=
              mul_le_mul_of_nonneg_right (hprod F)
                (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        _ = ∏ γ ∈ F, (1 - ε γ) * ((Γ γ).index : ℝ) := Finset.prod_mul_distrib.symm
        _ ≤ ∏ γ ∈ F, ((FixComp γ).card : ℝ) := hprod_fix
    have hcard_pos : (0 : ℝ) < (Fintype.card (Sys.space F) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (Sys.nonempty F))
    have hdiv_ge : ENNReal.ofReal c ≤
        ENNReal.ofReal ((FixF.card : ℝ) / (Fintype.card (Sys.space F) : ℝ)) :=
      ENNReal.ofReal_le_ofReal ((le_div_iff₀ hcard_pos).mpr hreal_ge)
    rw [ENNReal.ofReal_div_of_pos hcard_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv] at hdiv_ge
    rwa [hmeas_eq]
  have hFix_inter : {x : Sys.Limit | ∀ s ∈ S, s • x = x} =
      ⋂ F : Finset ι, Sys.proj F ⁻¹' FixLevel F := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, mem_preimage, FixLevel]
    exact ⟨fun hx F s hs ↦ by rw [← Sys.proj_smul, hx s hs],
      fun hx s hs ↦ InverseDiagram.Limit.ext fun F ↦ hx F s hs⟩
  have hmono_fix : ∀ ⦃A B : Finset ι⦄, A ⊆ B →
      Sys.proj B ⁻¹' FixLevel B ⊆ Sys.proj A ⁻¹' FixLevel A := fun A B hAB x hx s hs ↦ by
    rw [← Sys.transition_proj hAB x, ← Sys.transition_smul, hx s hs]
  have hdir : Directed (· ⊇ ·) (fun F : Finset ι ↦ Sys.proj F ⁻¹' FixLevel F) :=
    fun F₁ F₂ ↦ ⟨F₁ ∪ F₂, hmono_fix Finset.subset_union_left,
      hmono_fix Finset.subset_union_right⟩
  have hFix_meas : ENNReal.ofReal c ≤ μ {x : Sys.Limit | ∀ s ∈ S, s • x = x} := by
    rw [hFix_inter, hdir.measure_iInter
      (fun F ↦ ((Sys.measurable_proj F) .of_discrete).nullMeasurableSet)
      ⟨∅, measure_ne_top μ _⟩]
    exact le_iInf hFix_ge
  have hnot_EF : ¬ IsEssentiallyFree G Sys.Limit μ := fun hEF ↦ by
    obtain ⟨s₀, hs₀S, hs₀1⟩ : ∃ s₀ ∈ S, s₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact hS ((Subgroup.eq_bot_iff_forall S).mpr hall)
    have hsub :
        {x : Sys.Limit | ∀ s ∈ S, s • x = x} ⊆ {x : Sys.Limit | stabilizer G x = ⊥}ᶜ :=
      fun x hx ↦ by
        simp only [mem_compl_iff, mem_ofPred_eq, Subgroup.eq_bot_iff_forall, not_forall,
          mem_stabilizer_iff]
        exact ⟨s₀, hx s₀ hs₀S, hs₀1⟩
    have h0 : μ {x : Sys.Limit | ∀ s ∈ S, s • x = x} = 0 :=
      measure_mono_null hsub hEF.measure_compl_stabilizer_eq_zero
    exact (ENNReal.ofReal_pos.mpr hc).ne' (nonpos_iff_eq_zero.mp (hFix_meas.trans_eq h0))
  have hall : IsAllosteric G Sys.Limit μ :=
    { isMinimal := hmin, isProbabilityMeasure := μP.prop, smulInvariantMeasure := hinv,
      ergodicSMul := herg, isTopologicallyFree := hTF, not_isEssentiallyFree := hnot_EF }
  exact ⟨hall, inferInstance, IsProfiniteAction.hasComparison_of_isMinimal,
    hall.not_isAlmostFinite, hFix_meas⟩
/-- **Profinite Allosteric Criterion (infinite-product form)**: infinite-product form of the
profinite allosteric criterion with `0 < ∏' γ, (1 - ε γ)` and subgroup indices
`(n γ) ^ (k γ)`. -/
theorem cosetInverseDiagram_isAllosteric {G : Type*} [Group G] [Countable G]
    (S : Subgroup G) (hS : S ≠ ⊥)
    (n : {g : G // g ≠ 1} → ℕ)
    (hn_cop : Pairwise fun γ₁ γ₂ ↦ Nat.Coprime (n γ₁) (n γ₂))
    (k : {g : G // g ≠ 1} → ℕ)
    (Γ : {g : G // g ≠ 1} → Subgroup G) [∀ γ, (Γ γ).FiniteIndex]
    (hind : ∀ γ, (Γ γ).index = (n γ) ^ (k γ))
    (hnotMem : ∀ γ : {g : G // g ≠ 1}, γ.1 ∉ Γ γ)
    (ε : {g : G // g ≠ 1} → ℝ) (hε0 : ∀ γ, 0 < ε γ) (hε1 : ∀ γ, ε γ < 1)
    (htprod : 0 < ∏' γ, (1 - ε γ))
    (hfix : ∀ γ : {g : G // g ≠ 1},
      (1 - ε γ) * ((Γ γ).index : ℝ) ≤
        ({q : G ⧸ Γ γ | ∀ s ∈ S, s • q = q}.ncard : ℝ)) :
    let Sys := cosetInverseDiagram Γ
    let μ := (cosetLimitMeasure Γ : Measure Sys.Limit)
    IsAllosteric G Sys.Limit μ ∧ IsProfiniteAction G Sys.Limit ∧ HasComparison G Sys.Limit ∧
      ¬ IsAlmostFinite G Sys.Limit ∧
      ENNReal.ofReal (∏' γ, (1 - ε γ)) ≤ μ {x : Sys.Limit | ∀ s ∈ S, s • x = x} := by
  have hcop : Pairwise fun γ₁ γ₂ : {g : G // g ≠ 1} ↦
      Nat.Coprime (Γ γ₁).index (Γ γ₂).index := fun γ₁ γ₂ hne ↦ by
    change Nat.Coprime (Γ γ₁).index (Γ γ₂).index
    rw [hind γ₁, hind γ₂]; exact (hn_cop hne).pow (k γ₁) (k γ₂)
  exact cosetInverseDiagram_isAllosteric_of_prod_ge S hS Γ hcop hnotMem ε hε1 htprod
    (multipliable_and_tprod_le_prod_one_sub hε0 hε1).2 hfix
/-- **Cantor-space realization via Brouwer's theorem**: when `G` is countably infinite and every
`g ≠ 1` is separated by `Γ ⟨g, hg⟩`, `(cosetInverseDiagram Γ).Limit` has no isolated points
and is homeomorphic to both `ℕ → Bool` and the ternary Cantor set `cantorSet`. -/
theorem cosetInverseDiagram_homeomorph_cantor_of_infinite {G : Type*} [Group G] [Infinite G]
    [Countable G] (Γ : {g : G // g ≠ 1} → Subgroup G) [∀ γ, (Γ γ).FiniteIndex]
    (hnotMem : ∀ γ : {g : G // g ≠ 1}, γ.1 ∉ Γ γ) :
    let Sys := cosetInverseDiagram Γ
    (∀ x : Sys.Limit, ¬ IsOpen ({x} : Set Sys.Limit)) ∧
      Nonempty (Sys.Limit ≃ₜ (ℕ → Bool)) ∧ Nonempty (Sys.Limit ≃ₜ cantorSet) := by
  let Sys := cosetInverseDiagram Γ
  have : IsMinimal G Sys.Limit :=
    Sys.isMinimal_limit_iff_forall_isPretransitive.mpr fun _ ↦ inferInstance
  have hinj : Injective (fun g : G ↦ g • identityCoset Γ) := by
    intro g₁ g₂ h; by_contra hne
    have hg : g₁⁻¹ * g₂ ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1)
    have hmem : g₁⁻¹ * g₂ ∈ stabilizer G (identityCoset Γ) := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; exact h.symm
    rw [stabilizer_identityCoset_eq_bot Γ hnotMem, Subgroup.mem_bot] at hmem
    exact hg hmem
  have : Infinite Sys.Limit := Infinite.of_injective _ hinj
  have hno_iso : ∀ x : Sys.Limit, ¬ IsOpen ({x} : Set Sys.Limit) := fun x hopen ↦ by
    have hcov : (Set.univ : Set Sys.Limit) ⊆
        ⋃ g : G, g • ({x} : Set Sys.Limit) := fun z _ ↦ by
      obtain ⟨g, hg⟩ := hopen.exists_smul_mem G z ⟨x, rfl⟩
      exact mem_iUnion.mpr ⟨g⁻¹, x, rfl, by
        change g⁻¹ • x = z; rw [← mem_singleton_iff.mp hg, inv_smul_smul]⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
      (fun g : G ↦ g • ({x} : Set Sys.Limit)) (fun g ↦ hopen.smul g) hcov
    exact Set.infinite_univ ((F.finite_toSet.biUnion fun g _ ↦ by
      rw [smul_set_singleton]; exact finite_singleton _).subset hF)
  exact ⟨hno_iso,
    TopologicalSpace.nonempty_homeomorph_nat_bool_of_metrizable_no_isolated Sys.Limit hno_iso,
    TopologicalSpace.nonempty_homeomorph_cantorSet_of_metrizable_no_isolated Sys.Limit hno_iso⟩
end CosetInverseDiagram

end MulAction

namespace Group
universe u
/-- A group `G` is **allosteric** if it admits a continuous allosteric action on a compact
metrizable Borel space `(X, μ)`. -/
def IsAllosteric (G : Type u) [Group G] : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
    (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : MulAction G X) (_ : ContinuousConstSMul G X)
    (μ : Measure X), MulAction.IsAllosteric G X μ
/-- Definitional unfolding of `Group.IsAllosteric`. -/
theorem isAllosteric_def (G : Type u) [Group G] : IsAllosteric G =
    (∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X) (μ : Measure X), MulAction.IsAllosteric G X μ) := rfl
/-- Equivalence characterization of `Group.IsAllosteric`. -/
@[simp, grind =]
theorem isAllosteric_iff (G : Type u) [Group G] : IsAllosteric G ↔
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X) (μ : Measure X), MulAction.IsAllosteric G X μ := Iff.rfl
/-- A group `G` admits a **profinite allosteric action** if it admits a continuous allosteric
profinite action on a zero-dimensional compact metrizable Borel space `(X, μ)`. -/
def IsAllostericProfinite (G : Type u) [Group G] : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
    (_ : ZeroDimensionalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : MulAction G X)
    (_ : ContinuousConstSMul G X) (_ : MulAction.IsProfiniteAction G X) (μ : Measure X),
    MulAction.IsAllosteric G X μ
/-- Definitional unfolding of `Group.IsAllostericProfinite`. -/
theorem isAllostericProfinite_def (G : Type u) [Group G] : IsAllostericProfinite G =
    (∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (_ : ZeroDimensionalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X) (_ : MulAction.IsProfiniteAction G X)
      (μ : Measure X), MulAction.IsAllosteric G X μ) := rfl
/-- Equivalence characterization of `Group.IsAllostericProfinite`. -/
@[simp, grind =]
theorem isAllostericProfinite_iff (G : Type u) [Group G] : IsAllostericProfinite G ↔
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (_ : ZeroDimensionalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X) (_ : MulAction.IsProfiniteAction G X)
      (μ : Measure X), MulAction.IsAllosteric G X μ := Iff.rfl
/-- Every group admitting a profinite allosteric action is allosteric. -/
theorem IsAllostericProfinite.isAllosteric {G : Type u} [Group G]
    (h : IsAllostericProfinite G) : IsAllosteric G := by
  obtain ⟨X, htop, hcomp, hmet, _, hmeas, hbor, hact, hcont, _, μ, hall⟩ := h
  exact ⟨X, htop, hcomp, hmet, hmeas, hbor, hact, hcont, μ, hall⟩
/-- No commutative group is allosteric. -/
theorem not_isAllosteric_of_commGroup (G : Type u) [CommGroup G] : ¬ IsAllosteric G := by
  rintro ⟨X, _, _, _, _, _, _, _, μ, hall⟩
  let inst : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact MulAction.not_isAllosteric_of_commGroup μ hall
/-- No finite group is allosteric. -/
theorem not_isAllosteric_of_finite (G : Type u) [Group G] [Finite G] : ¬ IsAllosteric G := by
  rintro ⟨X, _, _, _, _, _, _, _, μ, hall⟩
  let inst : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact MulAction.not_isAllosteric_of_finite μ hall
/-- **Group-level Profinite Allosteric Criterion**: any countable group `G` satisfying the
profinite allosteric criterion hypotheses admits a profinite allosteric action
(`Group.IsAllostericProfinite G`), and in particular is allosteric (`Group.IsAllosteric G`). -/
theorem isAllostericProfinite_of_criterion {G : Type u} [Group G] [Countable G]
    (S : Subgroup G) (hS : S ≠ ⊥)
    (n : {g : G // g ≠ 1} → ℕ)
    (hn_cop : Pairwise fun γ₁ γ₂ ↦ Nat.Coprime (n γ₁) (n γ₂))
    (k : {g : G // g ≠ 1} → ℕ)
    (Γ : {g : G // g ≠ 1} → Subgroup G) [∀ γ, (Γ γ).FiniteIndex]
    (hind : ∀ γ, (Γ γ).index = (n γ) ^ (k γ))
    (hnotMem : ∀ γ : {g : G // g ≠ 1}, γ.1 ∉ Γ γ)
    (ε : {g : G // g ≠ 1} → ℝ) (hε0 : ∀ γ, 0 < ε γ) (hε1 : ∀ γ, ε γ < 1)
    (htprod : 0 < ∏' γ, (1 - ε γ))
    (hfix : ∀ γ : {g : G // g ≠ 1},
      (1 - ε γ) * ((Γ γ).index : ℝ) ≤
        ({q : G ⧸ Γ γ | ∀ s ∈ S, s • q = q}.ncard : ℝ)) :
    IsAllostericProfinite G := by
  let Sys := MulAction.cosetInverseDiagram Γ
  have hmain := MulAction.cosetInverseDiagram_isAllosteric S hS n hn_cop k Γ hind hnotMem
    ε hε0 hε1 htprod hfix
  exact ⟨Sys.Limit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hmain.2.1,
    (MulAction.cosetLimitMeasure Γ : Measure Sys.Limit), hmain.1⟩
end Group
namespace MulAction
section Witnesses
/-- Negative `[Nontrivial]` witness: `Multiplicative ℤ` is not allosteric. -/
theorem not_isAllosteric_multiplicative_int : ¬ Group.IsAllosteric (Multiplicative ℤ) :=
  Group.not_isAllosteric_of_commGroup (Multiplicative ℤ)
/-- Negative `[Nontrivial]` witness: `Equiv.Perm (Fin 3)` is not allosteric. -/
theorem not_isAllosteric_perm_fin_three : ¬ Group.IsAllosteric (Equiv.Perm (Fin 3)) :=
  Group.not_isAllosteric_of_finite (Equiv.Perm (Fin 3))
/-- Active `[Nontrivial]` witness for `MulAction.cosetInverseDiagram` on `Equiv.Perm (Fin 3)`
modulo the index-3 stabilizer of `0 : Fin 3`. -/
theorem cosetInverseDiagram_perm_fin_three_minimal_ergodic_not_allosteric :
    let Γ : Unit → Subgroup (Equiv.Perm (Fin 3)) :=
      fun _ ↦ stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
    let Sys := cosetInverseDiagram Γ
    let μ := (cosetLimitMeasure Γ : Measure Sys.Limit)
    IsMinimal (Equiv.Perm (Fin 3)) Sys.Limit ∧ ErgodicSMul (Equiv.Perm (Fin 3)) Sys.Limit μ ∧
      (∃! ν : ProbabilityMeasure Sys.Limit,
        SMulInvariantMeasure (Equiv.Perm (Fin 3)) Sys.Limit (ν : Measure Sys.Limit)) ∧
      HasComparison (Equiv.Perm (Fin 3)) Sys.Limit ∧
      ¬ IsAllosteric (Equiv.Perm (Fin 3)) Sys.Limit μ := by
  let Γ : Unit → Subgroup (Equiv.Perm (Fin 3)) :=
    fun _ ↦ stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
  let Sys := cosetInverseDiagram Γ; let μ := (cosetLimitMeasure Γ : Measure Sys.Limit)
  have h1 : ∀ F : Finset Unit, IsPretransitive (Equiv.Perm (Fin 3)) (Sys.space F) ∧
      ∀ q : Sys.space F, (cosetUniformMeasure Γ F : Measure (Sys.space F)) {q} =
        (Fintype.card (Sys.space F) : ℝ≥0∞)⁻¹ :=
    fun F ↦ ⟨inferInstance, cosetUniformMeasure_singleton Γ F⟩
  have hpos : ∀ (F : Finset Unit) (q : Sys.space F),
      0 < (cosetUniformMeasure Γ F : Measure (Sys.space F)) {q} := fun F q ↦ by
    rw [cosetUniformMeasure_singleton]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have htfae := Sys.tfae_profinite_of_forall_measure_singleton_pos (cosetUniformMeasure Γ)
    (isCompatibleMarginal_cosetUniformMeasure Γ) (smulInvariantMeasure_cosetUniformMeasure Γ) hpos
  have hmin : IsMinimal (Equiv.Perm (Fin 3)) Sys.Limit :=
    (htfae _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)).mp h1
  have herg : ErgodicSMul (Equiv.Perm (Fin 3)) Sys.Limit μ :=
    (htfae _ List.mem_cons_self _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).mp h1
  have huniq : ∃! ν : ProbabilityMeasure Sys.Limit,
      SMulInvariantMeasure (Equiv.Perm (Fin 3)) Sys.Limit (ν : Measure Sys.Limit) :=
    (htfae _ List.mem_cons_self _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mp h1
  have : IsMinimal (Equiv.Perm (Fin 3)) Sys.Limit := hmin
  exact ⟨hmin, herg, huniq, IsProfiniteAction.hasComparison_of_isMinimal,
    not_isAllosteric_of_finite μ⟩
end Witnesses
end MulAction
end
