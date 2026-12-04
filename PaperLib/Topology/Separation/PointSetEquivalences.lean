module

public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.TFAE
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Sequences
public import Mathlib.Topology.Separation.Regular

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Point-Set Topology Equivalences and Separating Examples

This module collects classical characterizations and separating counterexamples in point-set
topology, formulated on canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms:

1. **Normal spaces**: the closed-open closure-sandwich characterization of normality for
   topological spaces (in particular, $T_1$ and $T_2$ spaces).
2. **Closed graphs**: the predicate `TopologicalSpace.HasClosedGraph`, the theorem that continuous
   maps into Hausdorff spaces have closed graphs, and a discontinuous real function with closed
   graph.
3. **Connectedness**: separated sets (`TopologicalSpace.AreSeparatedSets`) and a five-way
   equivalence (`TopologicalSpace.connectedSpace_tfae`) characterizing connected spaces.
4. **Sequential continuity**: convergence in the cocountable topology
   (`TopologicalSpace.cocountableTopology`, from `PaperLib.Topology.Cardinal.Tightness`),
   a sequentially continuous non-continuous map, and equivalence with continuity on first-countable
   spaces.
5. **Compactness vs. sequential compactness**: the product space `Set ℕ → Bool` is compact
   Hausdorff yet not sequentially compact.
6. **Cofinite topology**: compactness and local compactness for every type, failure of the
   Hausdorff property for infinite types, failure of the Baire property for countable infinite
   types, and the bundled corollary on `ℚ`.
7. **Topologist's sine curve**: closedness, compactness, connectedness, failure of
   path-connectedness, and failure of local connectedness.
8. **Disjoint sum (`Sigma`) topology**: open-set characterization, open and closed embeddings of
   summands, universal property for continuous maps, and optimality as the finest topology making
   the inclusions continuous.

## Main declarations

* `TopologicalSpace.normalSpace_iff_exists_open_closure_subset`
* `TopologicalSpace.HasClosedGraph`, `TopologicalSpace.Continuous.hasClosedGraph`,
  `TopologicalSpace.exists_hasClosedGraph_not_continuous`
* `TopologicalSpace.AreSeparatedSets`, `TopologicalSpace.connectedSpace_tfae`
* `TopologicalSpace.tendsto_atTop_cocountableTopology_iff`,
  `TopologicalSpace.exists_seqContinuous_not_continuous`,
  `TopologicalSpace.continuous_iff_seqContinuous_of_firstCountable`
* `TopologicalSpace.compactSpace_and_t2Space_setNat_to_bool`,
  `TopologicalSpace.not_seqCompactSpace_setNat_to_bool`,
  `TopologicalSpace.exists_compact_t2_not_seqCompact`
* `TopologicalSpace.isCompact_of_cofiniteTopology`,
  `TopologicalSpace.compactSpace_cofiniteTopology`,
  `TopologicalSpace.locallyCompactSpace_cofiniteTopology`,
  `TopologicalSpace.not_t2Space_cofiniteTopology`,
  `TopologicalSpace.not_baireSpace_cofiniteTopology`,
  `TopologicalSpace.cofiniteRat_compact_locallyCompact_t1_not_t2_not_baire`
* `TopologicalSpace.topologistSineSet`, `TopologicalSpace.TopologistSineCurve`,
  `TopologicalSpace.isClosed_topologistSineSet`, `TopologicalSpace.isCompact_topologistSineSet`,
  `TopologicalSpace.isConnected_topologistSineSet`,
  `TopologicalSpace.connectedSpace_topologistSineCurve`,
  `TopologicalSpace.not_pathConnectedSpace_topologistSineCurve`,
  `TopologicalSpace.not_locallyConnectedSpace_topologistSineCurve`
* `TopologicalSpace.isOpen_sigma_iff_forall_preimage`,
  `TopologicalSpace.sigmaMk_isOpenEmbedding_and_isClosedEmbedding`,
  `TopologicalSpace.continuous_sigma_iff_forall_comp`,
  `TopologicalSpace.sigma_topology_isFinest_continuous_mk`
-/

public section

open Filter Set Topology

namespace TopologicalSpace

/-! ### 1. Normal space closed-open sandwich characterization -/

section NormalSandwich

/-- A topological space is normal if and only if for every closed set $F$ contained in an
open set $U$, there exists an open set $V$ with $F \subseteq V$ and $\overline{V} \subseteq U$. -/
theorem normalSpace_iff_exists_open_closure_subset {X : Type*} [TopologicalSpace X] :
    NormalSpace X ↔
      ∀ F U : Set X, IsClosed F → IsOpen U → F ⊆ U →
        ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ U := by
  constructor
  · intro hNorm F U hF hU hFU
    have hdisj : Disjoint F Uᶜ := Set.disjoint_compl_right_iff_subset.mpr hFU
    obtain ⟨V, W, hV, hW, hFV, hUW, hVW⟩ := normal_separation hF hU.isClosed_compl hdisj
    refine ⟨V, hV, hFV, ?_⟩
    have hVWc : V ⊆ Wᶜ := hVW.subset_compl_right
    exact (closure_minimal hVWc hW.isClosed_compl).trans
      (Set.compl_subset_comm.mp hUW)
  · intro h
    refine ⟨fun A B hA hB hAB ↦ ?_⟩
    have hABc : A ⊆ Bᶜ := hAB.subset_compl_right
    obtain ⟨V, hV, hAV, hclV⟩ := h A Bᶜ hA hB.isOpen_compl hABc
    refine ⟨V, (closure V)ᶜ, hV, isClosed_closure.isOpen_compl, hAV, ?_, ?_⟩
    · exact Set.subset_compl_comm.mp hclV
    · exact Set.disjoint_compl_right_iff_subset.mpr subset_closure

end NormalSandwich

/-! ### 2. Closed-graph maps -/

section ClosedGraph

/-- A map $f \colon X \to Y$ between topological spaces has a *closed graph* if
$\{(x, y) \in X \times Y \mid y = f(x)\}$ is closed in $X \times Y$. -/
def HasClosedGraph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  IsClosed {p : X × Y | p.2 = f p.1}

lemma hasClosedGraph_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    HasClosedGraph f = IsClosed {p : X × Y | p.2 = f p.1} := by
  rfl

@[simp, grind =]
lemma hasClosedGraph_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    HasClosedGraph f ↔ IsClosed {p : X × Y | p.2 = f p.1} :=
  Iff.rfl

/-- Every continuous map into a Hausdorff space has a closed graph. -/
theorem Continuous.hasClosedGraph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} (hf : Continuous f) : HasClosedGraph f := by
  rw [hasClosedGraph_iff]
  exact isClosed_eq continuous_snd (hf.comp continuous_fst)

/-- There exists a function $f \colon \mathbb{R} \to \mathbb{R}$ that has a closed graph but is
not continuous (witnessed by $f(0) = 0$ and $f(x) = x^{-1}$ for $x \neq 0$). -/
theorem exists_hasClosedGraph_not_continuous :
    ∃ f : ℝ → ℝ, HasClosedGraph f ∧ ¬ Continuous f := by
  classical
  refine ⟨fun x ↦ if x = 0 then 0 else x⁻¹, ?_, ?_⟩
  · rw [hasClosedGraph_iff]
    have hEq :
        {p : ℝ × ℝ | p.2 = if p.1 = 0 then 0 else p.1⁻¹} =
          ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ∪ {p : ℝ × ℝ | p.1 * p.2 = 1} := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq]
      by_cases hx : x = 0
      · subst hx
        simp
      · simp only [hx, ite_false, false_and, false_or]
        constructor
        · intro hy
          rw [hy, mul_inv_cancel₀ hx]
        · intro hmul
          exact (inv_eq_of_mul_eq_one_right hmul).symm
    rw [hEq]
    exact isClosed_singleton.union
      (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const)
  · intro hcont
    have h0 : ContinuousAt (fun x : ℝ ↦ if x = 0 then 0 else x⁻¹) 0 := hcont.continuousAt
    rw [Metric.continuousAt_iff] at h0
    obtain ⟨δ, hδpos, hδ⟩ := h0 1 zero_lt_one
    set x : ℝ := min (δ / 2) (1 / 2) with hx_def
    have hxpos : 0 < x := lt_min (half_pos hδpos) (by norm_num)
    have hxne : x ≠ 0 := hxpos.ne'
    have hxlt : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδpos)
    have hfx : dist (if x = 0 then 0 else x⁻¹) (if (0 : ℝ) = 0 then 0 else (0 : ℝ)⁻¹) < 1 :=
      hδ hxlt
    simp only [hxne, ite_false, ite_true, Real.dist_eq, sub_zero,
      abs_of_pos (inv_pos.mpr hxpos)] at hfx
    have hxle : x ≤ 1 / 2 := min_le_right _ _
    have hinv : (2 : ℝ) ≤ x⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hxpos]
      linarith
    linarith

end ClosedGraph

/-! ### 3. Separated sets and five-way connectedness equivalence -/

section ConnectednessTFAE

/-- Two subsets $A, B$ of a topological space $X$ are *separated* if
$\overline{A} \cap B = \emptyset$ and $A \cap \overline{B} = \emptyset$. -/
def AreSeparatedSets {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  Disjoint (closure A) B ∧ Disjoint A (closure B)

lemma areSeparatedSets_def {X : Type*} [TopologicalSpace X] (A B : Set X) :
    AreSeparatedSets A B = (Disjoint (closure A) B ∧ Disjoint A (closure B)) := by
  rfl

@[simp, grind =]
lemma areSeparatedSets_iff {X : Type*} [TopologicalSpace X] {A B : Set X} :
    AreSeparatedSets A B ↔ Disjoint (closure A) B ∧ Disjoint A (closure B) :=
  Iff.rfl

/-- Symmetry of the separated-sets relation. -/
lemma AreSeparatedSets.symm {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : AreSeparatedSets A B) : AreSeparatedSets B A :=
  ⟨h.2.symm, h.1.symm⟩

/-- Separated sets are in particular disjoint. -/
lemma AreSeparatedSets.disjoint {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : AreSeparatedSets A B) : Disjoint A B :=
  h.1.mono_left subset_closure

/-- Five-way characterization of connectedness for a nonempty topological space $X$:
1. $X$ is connected;
2. $X$ is not the union of two disjoint nonempty closed sets;
3. the only clopen subsets of $X$ are $\emptyset$ and $X$;
4. $X$ is not the union of two nonempty separated sets;
5. every continuous function $X \to \mathrm{Bool}$ is constant. -/
theorem connectedSpace_tfae (X : Type*) [TopologicalSpace X] [Nonempty X] :
    List.TFAE
      [ ConnectedSpace X,
        ¬ ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ A.Nonempty ∧ B.Nonempty ∧
          Disjoint A B ∧ A ∪ B = Set.univ,
        ∀ s : Set X, IsClopen s → s = ∅ ∨ s = Set.univ,
        ¬ ∃ A B : Set X, A.Nonempty ∧ B.Nonempty ∧ AreSeparatedSets A B ∧ A ∪ B = Set.univ,
        ∀ f : X → Bool, Continuous f → ∀ x y : X, f x = f y ] := by
  tfae_have 1 → 3 := fun h s hs ↦ (@isClopen_iff X _ h.toPreconnectedSpace s).mp hs
  tfae_have 3 → 2 := by
    intro h3 ⟨A, B, hA, hB, hAne, hBne, hdisj, hunion⟩
    have hAc : A = Bᶜ := Set.Subset.antisymm hdisj.subset_compl_right fun x hx ↦
      (Set.mem_union _ _ _ |>.mp (hunion.symm ▸ Set.mem_univ x)).resolve_right hx
    have hAclopen : IsClopen A := ⟨hA, hAc ▸ hB.isOpen_compl⟩
    rcases h3 A hAclopen with rfl | rfl
    · exact hAne.ne_empty rfl
    · obtain ⟨b, hb⟩ := hBne
      exact Set.disjoint_left.mp hdisj (Set.mem_univ b) hb
  tfae_have 2 → 4 := by
    intro h2 ⟨A, B, hAne, hBne, hsep, hunion⟩
    apply h2
    have hA_cl : IsClosed A := by
      rw [← closure_eq_iff_isClosed]
      refine Set.Subset.antisymm ?_ subset_closure
      intro x hx
      rcases Set.mem_union _ _ _ |>.mp (hunion.symm ▸ Set.mem_univ x) with hxA | hxB
      · exact hxA
      · exact (Set.disjoint_left.mp hsep.1 hx hxB).elim
    have hB_cl : IsClosed B := by
      rw [← closure_eq_iff_isClosed]
      refine Set.Subset.antisymm ?_ subset_closure
      intro x hx
      rcases Set.mem_union _ _ _ |>.mp (hunion.symm ▸ Set.mem_univ x) with hxA | hxB
      · exact (Set.disjoint_left.mp hsep.2 hxA hx).elim
      · exact hxB
    exact ⟨A, B, hA_cl, hB_cl, hAne, hBne, hsep.disjoint, hunion⟩
  tfae_have 4 → 5 := by
    intro h4 f hf x y
    by_contra hxy
    let A : Set X := f ⁻¹' {true}
    let B : Set X := f ⁻¹' {false}
    have hA_cl : IsClosed A := (isClosed_discrete ({true} : Set Bool)).preimage hf
    have hB_cl : IsClosed B := (isClosed_discrete ({false} : Set Bool)).preimage hf
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro z hzA hzB
      simp only [A, B, Set.mem_preimage, Set.mem_singleton_iff] at hzA hzB
      rw [hzA] at hzB
      cases hzB
    have hsep : AreSeparatedSets A B := by
      rw [areSeparatedSets_iff, hA_cl.closure_eq, hB_cl.closure_eq]
      exact ⟨hdisj, hdisj⟩
    have hunion : A ∪ B = Set.univ := by
      ext z
      simp only [A, B, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      cases f z <;> simp
    have hAne : A.Nonempty := by
      cases hfx : f x
      · cases hfy : f y
        · exact (hxy (hfx.trans hfy.symm)).elim
        · exact ⟨y, hfy⟩
      · exact ⟨x, hfx⟩
    have hBne : B.Nonempty := by
      cases hfx : f x
      · exact ⟨x, hfx⟩
      · cases hfy : f y
        · exact ⟨y, hfy⟩
        · exact (hxy (hfx.trans hfy.symm)).elim
    exact h4 ⟨A, B, hAne, hBne, hsep, hunion⟩
  tfae_have 5 → 1 := by
    classical
    intro h5
    rw [connectedSpace_iff_clopen]
    refine ⟨inferInstance, fun s hs ↦ ?_⟩
    let f : X → Bool := fun x ↦ decide (x ∈ s)
    have hf : Continuous f := by
      rw [continuous_discrete_rng]
      intro b
      cases b
      · have : f ⁻¹' {false} = sᶜ := by ext x; simp [f]
        rw [this]
        exact hs.isClosed.isOpen_compl
      · have : f ⁻¹' {true} = s := by ext x; simp [f]
        rw [this]
        exact hs.isOpen
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    by_cases hx₀ : x₀ ∈ s
    · right
      ext y
      simp only [Set.mem_univ, iff_true]
      have hfy : f y = f x₀ := h5 f hf y x₀
      simpa [f, hx₀] using hfy
    · left
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      have hfy : f y = f x₀ := h5 f hf y x₀
      simpa [f, hx₀] using hfy
  tfae_finish

end ConnectednessTFAE

/-! ### 4. Sequential continuity vs. continuity (cocountable topology) -/

section CocountableSequential

/-- A sequence $u \colon \mathbb{N} \to X$ converges to $x$ in the cocountable topology on $X$ if
and only if $u$ is eventually constant with value $x$. -/
theorem tendsto_atTop_cocountableTopology_iff {X : Type*} {u : ℕ → X} {x : X} :
    @Filter.Tendsto ℕ X u Filter.atTop (@nhds X (cocountableTopology X) x) ↔
      ∀ᶠ n in Filter.atTop, u n = x := by
  let : TopologicalSpace X := cocountableTopology X
  constructor
  · intro h
    let S : Set X := Set.range u \ {x}
    have hS_count : S.Countable := (Set.countable_range u).mono Set.sdiff_subset
    have hU_open : @IsOpen X (cocountableTopology X) Sᶜ := by
      rw [isOpen_cocountableTopology_iff, compl_compl]
      exact Or.inr hS_count
    have hxU : x ∈ Sᶜ := fun hx ↦ hx.2 (Set.mem_singleton x)
    have hU_nhds : Sᶜ ∈ @nhds X (cocountableTopology X) x := hU_open.mem_nhds hxU
    filter_upwards [h hU_nhds] with n hn
    by_contra hne
    exact hn ⟨⟨n, rfl⟩, hne⟩
  · intro h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with n hn
    exact hn.symm

/-- There exist topological spaces $X, Y$ and a map $f \colon X \to Y$ that is sequentially
continuous but not continuous (witnessed by $\mathrm{id} \colon \mathbb{R} \to \mathbb{R}$ from the
cocountable topology to the discrete topology). -/
theorem exists_seqContinuous_not_continuous :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      SeqContinuous f ∧ ¬ Continuous f := by
  refine ⟨ℝ, ℝ, cocountableTopology ℝ, ⊥, id, ?_, ?_⟩
  · intro u x hu
    have hev : ∀ᶠ n in Filter.atTop, u n = x :=
      (tendsto_atTop_cocountableTopology_iff (X := ℝ)).mp hu
    let : TopologicalSpace ℝ := ⊥
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    exact hn.symm
  · intro hcont
    have hopen_bot : @IsOpen ℝ ⊥ ({0} : Set ℝ) := trivial
    have hopen_cocount : @IsOpen ℝ (cocountableTopology ℝ) ({0} : Set ℝ) :=
      @Continuous.isOpen_preimage ℝ ℝ (cocountableTopology ℝ) ⊥ id hcont {0} hopen_bot
    rw [isOpen_cocountableTopology_iff] at hopen_cocount
    rcases hopen_cocount with hemp | hcount
    · exact Set.singleton_ne_empty (0 : ℝ) hemp
    · have huniv : (Set.univ : Set ℝ).Countable := by
        have : (Set.univ : Set ℝ) = {0} ∪ ({0} : Set ℝ)ᶜ := (Set.union_compl_self {0}).symm
        rw [this]
        exact (Set.countable_singleton (0 : ℝ)).union hcount
      exact not_countable_univ huniv

/-- On a first-countable topological space, continuity is equivalent to sequential continuity. -/
theorem continuous_iff_seqContinuous_of_firstCountable {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [TopologicalSpace Y] {f : X → Y} :
    Continuous f ↔ SeqContinuous f :=
  continuous_iff_seqContinuous

end CocountableSequential

/-! ### 5. Compact Hausdorff vs. sequential compactness -/

section CompactNotSeqCompact

/-- The product space `Set ℕ → Bool` is compact and Hausdorff. -/
theorem compactSpace_and_t2Space_setNat_to_bool :
    CompactSpace (Set ℕ → Bool) ∧ T2Space (Set ℕ → Bool) :=
  ⟨inferInstance, inferInstance⟩

/-- The product space `Set ℕ → Bool` is not sequentially compact. -/
theorem not_seqCompactSpace_setNat_to_bool : ¬ SeqCompactSpace (Set ℕ → Bool) := by
  classical
  intro hseq
  let f : ℕ → (Set ℕ → Bool) := fun n S ↦ decide (n ∈ S)
  obtain ⟨g, -, φ, hφ_mono, hφ_tendsto⟩ :=
    hseq.isSeqCompact_univ (x := f) (fun _ ↦ Set.mem_univ _)
  let S : Set ℕ := Set.range (fun k : ℕ ↦ φ (2 * k))
  have hS_tendsto : Filter.Tendsto (fun n ↦ f (φ n) S) Filter.atTop (nhds (g S)) :=
    ((continuous_apply S).tendsto g).comp hφ_tendsto
  rw [nhds_discrete, Filter.tendsto_pure] at hS_tendsto
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hS_tendsto
  have heven : f (φ (2 * N)) S = true := by
    simp only [f, decide_eq_true_eq]
    exact ⟨N, rfl⟩
  have hodd : f (φ (2 * N + 1)) S = false := by
    simp only [f, decide_eq_false_iff_not]
    rintro ⟨k, hk⟩
    have hEq : 2 * k = 2 * N + 1 := hφ_mono.injective hk
    omega
  have h1 : f (φ (2 * N)) S = g S := hN (2 * N) (by omega)
  have h2 : f (φ (2 * N + 1)) S = g S := hN (2 * N + 1) (by omega)
  rw [heven] at h1
  rw [hodd] at h2
  have htf : true = false := h1.trans h2.symm
  cases htf

/-- There exists a compact Hausdorff space that is not sequentially compact. -/
theorem exists_compact_t2_not_seqCompact :
    ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧ T2Space X ∧ ¬ SeqCompactSpace X :=
  ⟨Set ℕ → Bool, inferInstance, inferInstance, inferInstance,
    not_seqCompactSpace_setNat_to_bool⟩

end CompactNotSeqCompact

/-! ### 6. Cofinite topology on `ℚ` -/

section CofiniteRat

private lemma isCompact_of_cofiniteTopology {X : Type*} (K : Set (CofiniteTopology X)) :
    IsCompact K := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hKU
  by_cases hK : K.Nonempty
  · obtain ⟨x, hxK⟩ := hK
    obtain ⟨i₀, hxi₀⟩ := Set.mem_iUnion.mp (hKU hxK)
    have hFin : (U i₀)ᶜ.Finite := CofiniteTopology.isOpen_iff.mp (hU i₀) ⟨x, hxi₀⟩
    have hRemFin : (K \ U i₀).Finite := hFin.subset fun y hy ↦ hy.2
    have hcov : ∀ y : ↥(K \ U i₀), ∃ i : ι, (y : CofiniteTopology X) ∈ U i :=
      fun y ↦ Set.mem_iUnion.mp (hKU y.2.1)
    choose g hg using hcov
    have : Fintype ↥(K \ U i₀) := hRemFin.fintype
    refine ⟨insert i₀ (Finset.univ.image g), ?_⟩
    intro y hyK
    by_cases hy0 : y ∈ U i₀
    · exact Set.mem_biUnion (Finset.mem_insert_self i₀ _) hy0
    · have hyRem : y ∈ K \ U i₀ := ⟨hyK, hy0⟩
      refine Set.mem_biUnion
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ ⟨y, hyRem⟩))) ?_
      exact hg ⟨y, hyRem⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    subst hK
    exact ⟨∅, by simp⟩

/-- The rational numbers with the cofinite topology form a compact, locally compact, $T_1$ space
that is neither Hausdorff nor a Baire space. -/
theorem cofiniteRat_compact_locallyCompact_t1_not_t2_not_baire :
    CompactSpace (CofiniteTopology ℚ) ∧
      LocallyCompactSpace (CofiniteTopology ℚ) ∧
      T1Space (CofiniteTopology ℚ) ∧
      ¬ T2Space (CofiniteTopology ℚ) ∧
      ¬ BaireSpace (CofiniteTopology ℚ) := by
  have hCompact : CompactSpace (CofiniteTopology ℚ) :=
    ⟨isCompact_of_cofiniteTopology Set.univ⟩
  have hLocallyCompact : LocallyCompactSpace (CofiniteTopology ℚ) :=
    ⟨fun _ s hs ↦ ⟨s, hs, Set.Subset.rfl, isCompact_of_cofiniteTopology s⟩⟩
  have hT1 : T1Space (CofiniteTopology ℚ) := inferInstance
  have hInf : Infinite (CofiniteTopology ℚ) :=
    Infinite.of_injective (fun n : ℕ ↦ CofiniteTopology.of (n : ℚ))
      (CofiniteTopology.of.injective.comp Nat.cast_injective)
  have hNotT2 : ¬ T2Space (CofiniteTopology ℚ) := by
    intro hT2
    have hne : CofiniteTopology.of (0 : ℚ) ≠ CofiniteTopology.of (1 : ℚ) := by
      intro h
      have h01 : (0 : ℚ) = 1 := CofiniteTopology.of.injective h
      norm_num at h01
    obtain ⟨U, V, hU, hV, h0U, h1V, hdisj⟩ := t2_separation hne
    have hUfin : Uᶜ.Finite := CofiniteTopology.isOpen_iff.mp hU ⟨_, h0U⟩
    have hVfin : Vᶜ.Finite := CofiniteTopology.isOpen_iff.mp hV ⟨_, h1V⟩
    have hUnivFin : (Set.univ : Set (CofiniteTopology ℚ)).Finite := by
      have hsub : (Set.univ : Set (CofiniteTopology ℚ)) ⊆ Uᶜ ∪ Vᶜ := by
        intro x _
        rw [← Set.compl_inter]
        intro hx
        exact Set.disjoint_left.mp hdisj hx.1 hx.2
      exact (hUfin.union hVfin).subset hsub
    exact Set.infinite_univ hUnivFin
  have hNotBaire : ¬ BaireSpace (CofiniteTopology ℚ) := by
    intro hBaire
    let U : ℚ → Set (CofiniteTopology ℚ) := fun q ↦ {CofiniteTopology.of q}ᶜ
    have hUopen : ∀ q : ℚ, IsOpen (U q) := fun q ↦ by
      rw [CofiniteTopology.isOpen_iff]
      intro _
      simp [U]
    have hUdense : ∀ q : ℚ, Dense (U q) := fun q ↦ by
      rw [dense_iff_inter_open]
      intro W hW hWne
      have hWfin : Wᶜ.Finite := CofiniteTopology.isOpen_iff.mp hW hWne
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hWsub : W ⊆ {CofiniteTopology.of q} := by
        intro x hx
        by_contra hxq
        have : x ∈ W ∩ U q := ⟨hx, hxq⟩
        rw [hemp] at this
        exact this
      have hUnivFin : (Set.univ : Set (CofiniteTopology ℚ)).Finite := by
        have : (Set.univ : Set (CofiniteTopology ℚ)) = W ∪ Wᶜ := (Set.union_compl_self W).symm
        rw [this]
        exact ((Set.finite_singleton _).subset hWsub).union hWfin
      exact Set.infinite_univ hUnivFin
    have hInterDense : Dense (⋂ q : ℚ, U q) := dense_iInter_of_isOpen hUopen hUdense
    have hInterEmpty : (⋂ q : ℚ, U q) = ∅ := by
      ext x
      simp only [Set.mem_iInter, U, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_forall, not_not]
      exact ⟨CofiniteTopology.of.symm x, by simp⟩
    rw [hInterEmpty] at hInterDense
    exact hInterDense.nonempty.ne_empty rfl
  exact ⟨hCompact, hLocallyCompact, hT1, hNotT2, hNotBaire⟩

end CofiniteRat

/-! ### 7. Topologist's sine curve -/

section TopologistSineCurve

/-- The topologist's sine curve as a subset of $\mathbb{R}^2$: the graph of $x \mapsto \sin(1/x)$
for $x \in (0, 1]$ together with the vertical segment $\{0\} \times [-1, 1]$. -/
def topologistSineSet : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ x ∈ Set.Ioc (0 : ℝ) 1, p = (x, Real.sin (1 / x))} ∪
    ({0} ×ˢ Set.Icc (-1 : ℝ) 1)

lemma topologistSineSet_def :
    topologistSineSet =
      {p : ℝ × ℝ | ∃ x ∈ Set.Ioc (0 : ℝ) 1, p = (x, Real.sin (1 / x))} ∪
        ({0} ×ˢ Set.Icc (-1 : ℝ) 1) := by
  rfl

@[simp, grind =]
lemma mem_topologistSineSet_iff {p : ℝ × ℝ} :
    p ∈ topologistSineSet ↔
      (p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (1 / p.1)) ∨
        (p.1 = 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1) := by
  rw [topologistSineSet_def]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨hx, rfl⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      exact ⟨p.1, h1, Prod.ext rfl h2⟩
    · right
      exact ⟨h1, h2⟩

/-- The topologist's sine curve equipped with the subspace topology from $\mathbb{R}^2$. -/
abbrev TopologistSineCurve : Type := topologistSineSet

private noncomputable def topologistSineGraph : Set (ℝ × ℝ) :=
  (fun x : ℝ ↦ (x, Real.sin (1 / x))) '' Set.Ioc (0 : ℝ) 1

private lemma closure_topologistSineGraph : closure topologistSineGraph = topologistSineSet := by
  apply Set.Subset.antisymm
  · intro p hp
    rw [mem_closure_iff_seq_limit] at hp
    obtain ⟨u, huG, huTendsto⟩ := hp
    have hu_fst : Filter.Tendsto (fun n ↦ (u n).1) Filter.atTop (nhds p.1) :=
      (continuous_fst.tendsto p).comp huTendsto
    have hu_snd : Filter.Tendsto (fun n ↦ (u n).2) Filter.atTop (nhds p.2) :=
      (continuous_snd.tendsto p).comp huTendsto
    have hx_mem : ∀ n, (u n).1 ∈ Set.Ioc (0 : ℝ) 1 := by
      intro n
      rcases huG n with ⟨x, hx, hEq⟩
      rw [← hEq]
      exact hx
    have hy_eq : ∀ n, (u n).2 = Real.sin (1 / (u n).1) := by
      intro n
      rcases huG n with ⟨x, _, hEq⟩
      rw [← hEq]
    have hp1_Icc : p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hu_fst (Filter.Eventually.of_forall fun n ↦
        Set.Ioc_subset_Icc_self (hx_mem n))
    have hp2_Icc : p.2 ∈ Set.Icc (-1 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hu_snd (Filter.Eventually.of_forall fun n ↦ by
        rw [hy_eq n]
        exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
    rw [mem_topologistSineSet_iff]
    by_cases hp1 : p.1 = 0
    · exact Or.inr ⟨hp1, hp2_Icc⟩
    · left
      have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp1_Icc.1 (Ne.symm hp1)
      refine ⟨⟨hp1_pos, hp1_Icc.2⟩, ?_⟩
      have hcont : ContinuousAt (fun x : ℝ ↦ Real.sin (1 / x)) p.1 :=
        Real.continuous_sin.continuousAt.comp
          (continuousAt_const.div continuousAt_id hp1)
      have hsin_tendsto :
          Filter.Tendsto (fun n ↦ (u n).2) Filter.atTop (nhds (Real.sin (1 / p.1))) := by
        convert hcont.tendsto.comp hu_fst using 1
        ext n
        exact hy_eq n
      exact tendsto_nhds_unique hu_snd hsin_tendsto
  · intro p hp
    rw [mem_topologistSineSet_iff] at hp
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exact subset_closure ⟨p.1, hp1, Prod.ext rfl hp2.symm⟩
    · rw [mem_closure_iff_seq_limit]
      let θ : ℝ := Real.arcsin p.2
      have hθ_sin : Real.sin θ = p.2 := Real.sin_arcsin hp2.1 hp2.2
      have hθ_ge : -(Real.pi / 2) ≤ θ := Real.neg_pi_div_two_le_arcsin p.2
      let t : ℕ → ℝ := fun n ↦ θ + 2 * Real.pi * ((n : ℝ) + 1)
      have ht_ge : ∀ n : ℕ, 1 ≤ t n := fun n ↦ by
        have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        dsimp only [t]
        nlinarith
      let u : ℕ → ℝ × ℝ := fun n ↦ (1 / t n, p.2)
      refine ⟨u, ?_, ?_⟩
      · intro n
        refine ⟨1 / t n, ?_, ?_⟩
        · have htpos : 0 < t n := lt_of_lt_of_le zero_lt_one (ht_ge n)
          exact ⟨one_div_pos.mpr htpos, div_le_one_of_le₀ (ht_ge n) htpos.le⟩
        · refine Prod.ext rfl ?_
          simp only [one_div_one_div, t]
          rw [show θ + 2 * Real.pi * ((n : ℝ) + 1) = θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
            push_cast; ring, Real.sin_add_nat_mul_two_pi, hθ_sin]
      · have hp_eq : p = (0, p.2) := Prod.ext hp1 rfl
        rw [hp_eq]
        refine Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds
        have ht_atTop : Filter.Tendsto t Filter.atTop Filter.atTop := by
          have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have h2 : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.pi * ((n : ℝ) + 1)) Filter.atTop
              Filter.atTop :=
            Filter.Tendsto.const_mul_atTop (by positivity) h1
          have h3 : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.pi * ((n : ℝ) + 1) + θ) Filter.atTop
              Filter.atTop :=
            h2.atTop_add tendsto_const_nhds
          exact h3.congr fun n ↦ add_comm _ _
        exact tendsto_const_nhds.div_atTop ht_atTop

/-- The topologist's sine set is closed in $\mathbb{R}^2$. -/
theorem isClosed_topologistSineSet : IsClosed topologistSineSet := by
  rw [← closure_topologistSineGraph]
  exact isClosed_closure

/-- The topologist's sine set is compact in $\mathbb{R}^2$. -/
theorem isCompact_topologistSineSet : IsCompact topologistSineSet := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset isClosed_topologistSineSet ?_
  intro p hp
  rw [mem_topologistSineSet_iff] at hp
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · exact ⟨Set.Ioc_subset_Icc_self hp1, hp2 ▸ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩⟩
  · exact ⟨⟨hp1.ge, by linarith⟩, hp2⟩

/-- The topologist's sine set is connected in $\mathbb{R}^2$. -/
theorem isConnected_topologistSineSet : IsConnected topologistSineSet := by
  rw [← closure_topologistSineGraph]
  have hIoc : IsConnected (Set.Ioc (0 : ℝ) 1) := isConnected_Ioc zero_lt_one
  have hcont : ContinuousOn (fun x : ℝ ↦ (x, Real.sin (1 / x))) (Set.Ioc (0 : ℝ) 1) :=
    continuousOn_id.prodMk
      (Real.continuous_sin.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun x hx ↦ hx.1.ne'))
  exact (hIoc.image _ hcont).closure

/-- The topologist's sine curve is a connected topological space. -/
theorem connectedSpace_topologistSineCurve : ConnectedSpace TopologistSineCurve :=
  isConnected_iff_connectedSpace.mp isConnected_topologistSineSet

/-- The topologist's sine curve is not path-connected. -/
theorem not_pathConnectedSpace_topologistSineCurve : ¬ PathConnectedSpace TopologistSineCurve := by
  intro hpc
  let a : TopologistSineCurve := ⟨(0, 0), by simp⟩
  let b : TopologistSineCurve := ⟨(1, Real.sin 1), by simp⟩
  obtain ⟨γ⟩ := hpc.joined a b
  let x : unitInterval → ℝ := fun t ↦ (γ t).1.1
  let y : unitInterval → ℝ := fun t ↦ (γ t).1.2
  have hx_cont : Continuous x := continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
  have hy_cont : Continuous y := continuous_snd.comp (continuous_subtype_val.comp γ.continuous)
  let S : Set ℝ := {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, x ⟨t, ht⟩ = 0}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    change (γ 0).1.1 = 0
    simp [a]
  have hS_bdd : BddAbove S := ⟨1, fun t ⟨ht, _⟩ ↦ ht.2⟩
  have hS_closed : IsClosed S := by
    have hEq : S = Subtype.val '' (x ⁻¹' {0}) := by
      ext t
      simp only [S, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ht, hxt⟩
        exact ⟨⟨t, ht⟩, hxt, rfl⟩
      · rintro ⟨⟨s, hs⟩, hxs, rfl⟩
        exact ⟨hs, hxs⟩
    rw [hEq]
    exact ((isClosed_singleton.preimage hx_cont).isCompact.image continuous_subtype_val).isClosed
  let t₀ : ℝ := sSup S
  have ht₀S : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  obtain ⟨ht₀_mem, hxt₀⟩ := ht₀S
  have ht₀_lt_one : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀_mem.2 ?_
    intro h1
    have hx1 : x 1 = 1 := by simp [x, b]
    have hEq : (⟨t₀, ht₀_mem⟩ : unitInterval) = 1 := Subtype.ext h1
    rw [hEq, hx1] at hxt₀
    norm_num at hxt₀
  have hy_contAt : ContinuousAt y ⟨t₀, ht₀_mem⟩ := hy_cont.continuousAt
  rw [Metric.continuousAt_iff] at hy_contAt
  obtain ⟨δ, hδpos, hδ⟩ := hy_contAt (1 / 2) (by norm_num)
  let t₁ : ℝ := min 1 (t₀ + δ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt_one (by linarith)
  have ht₁_le_one : t₁ ≤ 1 := min_le_left _ _
  have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.trans ht₀_lt_t₁.le, ht₁_le_one⟩
  have hxt₁_pos : 0 < x ⟨t₁, ht₁_mem⟩ := by
    have hmem := (γ ⟨t₁, ht₁_mem⟩).2
    rw [mem_topologistSineSet_iff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1.1
    · exfalso
      have ht₁S : t₁ ∈ S := ⟨ht₁_mem, h1⟩
      exact ht₀_lt_t₁.not_ge (le_csSup hS_bdd ht₁S)
  let proj : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hproj_eq : ∀ t ∈ Set.Icc t₀ t₁, (proj t : ℝ) = t := fun t ht ↦
    congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one ⟨ht₀_mem.1.trans ht.1, ht.2.trans ht₁_le_one⟩)
  have hxproj_cont : ContinuousOn (fun t ↦ x (proj t)) (Set.Icc t₀ t₁) :=
    (hx_cont.comp continuous_projIcc).continuousOn
  have hxt₀_proj : x (proj t₀) = 0 := by
    have : proj t₀ = ⟨t₀, ht₀_mem⟩ := Subtype.ext (hproj_eq t₀ ⟨le_rfl, ht₀_lt_t₁.le⟩)
    rw [this, hxt₀]
  have hxt₁_proj : x (proj t₁) = x ⟨t₁, ht₁_mem⟩ := by
    have : proj t₁ = ⟨t₁, ht₁_mem⟩ := Subtype.ext (hproj_eq t₁ ⟨ht₀_lt_t₁.le, le_rfl⟩)
    rw [this]
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / x ⟨t₁, ht₁_mem⟩)
  let x₁ : ℝ := 1 / (Real.pi / 2 + 2 * Real.pi * (n : ℝ))
  let x₂ : ℝ := 1 / (3 * Real.pi / 2 + 2 * Real.pi * (n : ℝ))
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hden1_gt : 1 / x ⟨t₁, ht₁_mem⟩ < Real.pi / 2 + 2 * Real.pi * (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hden2_gt : 1 / x ⟨t₁, ht₁_mem⟩ < 3 * Real.pi / 2 + 2 * Real.pi * (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hx₁_pos : 0 < x₁ := by
    have : (0 : ℝ) < Real.pi / 2 + 2 * Real.pi * (n : ℝ) := by positivity
    exact one_div_pos.mpr this
  have hx₂_pos : 0 < x₂ := by
    have : (0 : ℝ) < 3 * Real.pi / 2 + 2 * Real.pi * (n : ℝ) := by positivity
    exact one_div_pos.mpr this
  have hx₁_le : x₁ ≤ x ⟨t₁, ht₁_mem⟩ := by
    dsimp only [x₁]
    have hdenpos : 0 < Real.pi / 2 + 2 * Real.pi * (n : ℝ) := by positivity
    rw [div_le_iff₀ hdenpos]
    have h1 : 1 < (Real.pi / 2 + 2 * Real.pi * (n : ℝ)) * x ⟨t₁, ht₁_mem⟩ := by
      have := (div_lt_iff₀ hxt₁_pos).mp hden1_gt
      linarith
    linarith
  have hx₂_le : x₂ ≤ x ⟨t₁, ht₁_mem⟩ := by
    dsimp only [x₂]
    have hdenpos : 0 < 3 * Real.pi / 2 + 2 * Real.pi * (n : ℝ) := by positivity
    rw [div_le_iff₀ hdenpos]
    have h1 : 1 < (3 * Real.pi / 2 + 2 * Real.pi * (n : ℝ)) * x ⟨t₁, ht₁_mem⟩ := by
      have := (div_lt_iff₀ hxt₁_pos).mp hden2_gt
      linarith
    linarith
  have hIVT := intermediate_value_Icc ht₀_lt_t₁.le hxproj_cont
  rw [hxt₀_proj, hxt₁_proj] at hIVT
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := hIVT ⟨hx₁_pos.le, hx₁_le⟩
  obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := hIVT ⟨hx₂_pos.le, hx₂_le⟩
  dsimp only at hs₁_eq hs₂_eq
  have hy_s₁ : y (proj s₁) = 1 := by
    have hmem := (γ (proj s₁)).2
    rw [mem_topologistSineSet_iff] at hmem
    rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
    · change y (proj s₁) = Real.sin (1 / x (proj s₁)) at h2
      rw [h2, hs₁_eq]
      simp only [x₁, one_div_one_div]
      rw [show Real.pi / 2 + 2 * Real.pi * (n : ℝ) = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by
        ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    · change x (proj s₁) = 0 at h1
      linarith
  have hy_s₂ : y (proj s₂) = -1 := by
    have hmem := (γ (proj s₂)).2
    rw [mem_topologistSineSet_iff] at hmem
    rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
    · change y (proj s₂) = Real.sin (1 / x (proj s₂)) at h2
      rw [h2, hs₂_eq]
      simp only [x₂, one_div_one_div]
      rw [show 3 * Real.pi / 2 + 2 * Real.pi * (n : ℝ) =
        3 * Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi]
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    · change x (proj s₂) = 0 at h1
      linarith
  have hd₁ : dist (proj s₁) ⟨t₀, ht₀_mem⟩ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, hproj_eq s₁ hs₁_mem,
      abs_of_nonneg (sub_nonneg.mpr hs₁_mem.1)]
    have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
    linarith [hs₁_mem.2]
  have hd₂ : dist (proj s₂) ⟨t₀, ht₀_mem⟩ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, hproj_eq s₂ hs₂_mem,
      abs_of_nonneg (sub_nonneg.mpr hs₂_mem.1)]
    have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
    linarith [hs₂_mem.2]
  have h1 := hδ hd₁
  have h2 := hδ hd₂
  rw [hy_s₁, Real.dist_eq] at h1
  rw [hy_s₂, Real.dist_eq] at h2
  have htri : |(1 : ℝ) - (-1)| ≤ |1 - y ⟨t₀, ht₀_mem⟩| + |(-1) - y ⟨t₀, ht₀_mem⟩| := by
    have : (1 : ℝ) - (-1) = (1 - y ⟨t₀, ht₀_mem⟩) - ((-1) - y ⟨t₀, ht₀_mem⟩) := by ring
    rw [this]
    exact abs_sub _ _
  norm_num at htri
  linarith

/-- The topologist's sine curve is not locally connected. -/
theorem not_locallyConnectedSpace_topologistSineCurve :
    ¬ LocallyConnectedSpace TopologistSineCurve := by
  intro hlc
  let p₀ : TopologistSineCurve := ⟨(0, 0), by simp⟩
  let U : Set TopologistSineCurve := {q | |q.1.2| < 1 / 2}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
  have hp₀U : p₀ ∈ U := by simp [U, p₀]
  obtain ⟨W, hW_nhds, hW_conn, hW_sub⟩ :=
    locallyConnectedSpace_iff_connected_subsets.mp hlc p₀ U (hU_open.mem_nhds hp₀U)
  have hp₀W : p₀ ∈ W := mem_of_mem_nhds hW_nhds
  rw [Metric.mem_nhds_iff] at hW_nhds
  obtain ⟨ε, hεpos, hε⟩ := hW_nhds
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  let x₁ : ℝ := 1 / (2 * Real.pi * ((n : ℝ) + 1))
  let x₂ : ℝ := 1 / (Real.pi / 2 + 2 * Real.pi * ((n : ℝ) + 1))
  have hx₁_pos : 0 < x₁ := by
    have : (0 : ℝ) < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
    exact one_div_pos.mpr this
  have hx₁_le_one : x₁ ≤ 1 := by
    have hge : (1 : ℝ) ≤ 2 * Real.pi * ((n : ℝ) + 1) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact div_le_one_of_le₀ hge (by linarith)
  have hx₁_lt_ε : x₁ < ε := by
    dsimp only [x₁]
    have hdenpos : 0 < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
    rw [div_lt_iff₀ hdenpos]
    have h1 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hεpos).mp hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hx₂_pos : 0 < x₂ := by
    have : (0 : ℝ) < Real.pi / 2 + 2 * Real.pi * ((n : ℝ) + 1) := by positivity
    exact one_div_pos.mpr this
  have hx₂_lt_x₁ : x₂ < x₁ := by
    dsimp only [x₁, x₂]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hq₁_mem : (x₁, (0 : ℝ)) ∈ topologistSineSet := by
    rw [mem_topologistSineSet_iff]
    left
    refine ⟨⟨hx₁_pos, hx₁_le_one⟩, ?_⟩
    simp only [x₁, one_div_one_div]
    rw [show 2 * Real.pi * ((n : ℝ) + 1) = 0 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  let q₁ : TopologistSineCurve := ⟨(x₁, 0), hq₁_mem⟩
  have hq₁W : q₁ ∈ W := by
    apply hε
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    simp only [q₁, p₀, Real.dist_eq, sub_zero, abs_zero, abs_of_pos hx₁_pos,
      max_eq_left hx₁_pos.le]
    exact hx₁_lt_ε
  let A : Set TopologistSineCurve := {q | q.1.1 < x₂}
  let B : Set TopologistSineCurve := {q | x₂ < q.1.1}
  have hA_open : IsOpen A :=
    isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
  have hB_open : IsOpen B :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  have hW_sub_AB : W ⊆ A ∪ B := by
    intro q hqW
    by_cases hlt : q.1.1 < x₂
    · exact Or.inl hlt
    · by_cases hgt : x₂ < q.1.1
      · exact Or.inr hgt
      · exfalso
        have hEq : q.1.1 = x₂ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hq_mem := q.2
        rw [mem_topologistSineSet_iff] at hq_mem
        rcases hq_mem with ⟨_, hy⟩ | ⟨hx0, _⟩
        · rw [hEq] at hy
          have hsin : Real.sin (1 / x₂) = 1 := by
            simp only [x₂, one_div_one_div]
            rw [show Real.pi / 2 + 2 * Real.pi * ((n : ℝ) + 1) =
              Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
              Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
          have hqU : |q.1.2| < 1 / 2 := hW_sub hqW
          rw [hy, hsin, abs_one] at hqU
          norm_num at hqU
        · linarith
  have hWA : (W ∩ A).Nonempty := ⟨p₀, hp₀W, hx₂_pos⟩
  have hWB : (W ∩ B).Nonempty := ⟨q₁, hq₁W, hx₂_lt_x₁⟩
  obtain ⟨q, -, hqA, hqB⟩ := hW_conn A B hA_open hB_open hW_sub_AB hWA hWB
  exact (lt_asymm (show q.1.1 < x₂ from hqA) (show x₂ < q.1.1 from hqB)).elim

end TopologistSineCurve

/-! ### 8. Disjoint sum (`Sigma`) topology fundamental properties -/

section SigmaTopology

/-- A subset $U$ of a disjoint sum $\coprod_i E_i$ is open if and only if its preimage under every
canonical inclusion $\Sigma.\mathrm{mk}\ i$ is open. -/
theorem isOpen_sigma_iff_forall_preimage {ι : Type*} {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] (U : Set (Σ i, E i)) :
    IsOpen U ↔ ∀ i, IsOpen (Sigma.mk i ⁻¹' U) :=
  isOpen_sigma_iff

/-- Each canonical inclusion $E_i \to \coprod_j E_j$ into a disjoint sum of topological spaces is
both an open embedding and a closed embedding. -/
theorem sigmaMk_isOpenEmbedding_and_isClosedEmbedding {ι : Type*} {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] (i : ι) :
    Topology.IsOpenEmbedding (Sigma.mk i : E i → Σ j, E j) ∧
      Topology.IsClosedEmbedding (Sigma.mk i : E i → Σ j, E j) :=
  ⟨Topology.IsOpenEmbedding.sigmaMk, Topology.IsClosedEmbedding.sigmaMk⟩

/-- Universal property of the disjoint sum topology: a map $f \colon \coprod_i E_i \to Y$ is
continuous if and only if every composition $f \circ \Sigma.\mathrm{mk}\ i$ is continuous. -/
theorem continuous_sigma_iff_forall_comp {ι : Type*} {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] {Y : Type*} [TopologicalSpace Y] {f : (Σ i, E i) → Y} :
    Continuous f ↔ ∀ i, Continuous (f ∘ Sigma.mk i) :=
  continuous_sigma_iff

/-- The disjoint sum topology on $\coprod_i E_i$ is the finest topology (least in the order on
`TopologicalSpace`) for which every canonical inclusion $\Sigma.\mathrm{mk}\ i$ is continuous. -/
theorem sigma_topology_isFinest_continuous_mk {ι : Type*} {E : ι → Type*}
    [t : ∀ i, TopologicalSpace (E i)] (t' : TopologicalSpace (Σ i, E i))
    (hcont : ∀ i, @Continuous (E i) (Σ j, E j) (t i) t' (Sigma.mk i)) :
    instTopologicalSpaceSigma ≤ t' := by
  intro U hU
  exact isOpen_sigma_iff.mpr fun i ↦
    @Continuous.isOpen_preimage (E i) (Σ j, E j) (t i) t' (Sigma.mk i) (hcont i) U hU

end SigmaTopology

end TopologicalSpace
