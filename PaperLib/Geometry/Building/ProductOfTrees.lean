module

public import PaperLib.Geometry.Building.PadicTreeAction
public import PaperLib.Probability.Independence.DependencyGraph
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import Mathlib.Topology.Compactness.CompactlyCoherentSpace

/-!
# Finite Products of Locally Finite Trees and Surface Group Actions

Building on `PaperLib.Geometry.Building.PadicTreeAction`, this module develops proper group
actions on finite products of locally finite graph and tree realizations, formulates the canonical
open existence question for closed hyperbolic surface groups ($g \ge 2$) acting properly on finite
products of locally finite trees, and proves unconditional properness in genera $g = 0$ and
$g = 1$ showing sharpness of the genus bound $g \ge 2$, all under standard Lean axioms:

1. **Finite products of locally finite graph realizations** (`SimpleGraph`): proves
   `LocallyCompactSpace` on `∀ i : ι, Realization (PaperLib.SimpleGraph.graphComplex (G i))`
   for finite `ι` and locally finite `G i`, and characterizes `ProperlyDiscontinuousSMul` and
   discrete `ProperSMul` via finiteness of a single vertex-tuple stabilizer
   `H ⊓ MulAction.stabilizer Γ v`.
2. **Surface group tree-product open question** (`SimpleGraph.SurfaceGroupTreeProductConjecture`):
   states the open question of Fisher–Larsen–Spatzier–Stover (*Israel J. Math.* 225 (2018),
   889–907) and Brody–Fisher–Mj–van Limbeek (*Expo. Math.* (2025)) for closed orientable surface
   groups `TauCeti.SurfaceGroup.Orientable g 0` ($g \ge 2$) acting properly on finite products of
   locally finite tree realizations, together with its finite-stabilizer reformulation.
3. **Sharpness in genera `g = 0` and `g = 1`**: proves triviality of `Orientable 0 0` and its
   proper action on `(⊥ : SimpleGraph Unit)`, proves `intLineGraph.IsRegularOfDegree 2` and
   `intLineGraph.IsTree`, establishes `Orientable 1 0 ≃* Multiplicative ℤ × Multiplicative ℤ`, and
   proves properness of `Orientable 1 0` on two copies of
   `Realization (PaperLib.SimpleGraph.graphComplex intLineGraph)`.

## Main declarations

* `SimpleGraph.locallyCompactSpace_pi_realization_graphComplex`,
  `SimpleGraph.properlyDiscontinuousSMul_pi_graphComplex_iff_finite_stabilizer`,
  `SimpleGraph.properSMul_pi_graphComplex_iff_finite_stabilizer`,
  `SimpleGraph.properSMul_group_pi_graphComplex_iff_finite_stabilizer`: local compactness and
  vertex-tuple stabilizer criteria for proper actions on finite products of graph realizations.
* `SimpleGraph.SurfaceGroupTreeProductConjecture`,
  `SimpleGraph.surfaceGroupTreeProductConjecture_def`,
  `SimpleGraph.surfaceGroupTreeProductConjecture_iff`,
  `SimpleGraph.surfaceGroupTreeProductConjecture_iff_exists_finite_stabilizer`: open question on
  proper surface group ($g \ge 2$) actions on finite tree products and stabilizer equivalence.
* `SimpleGraph.botUnitLocallyFinite`, `SimpleGraph.bot_unit_isTree`,
  `SimpleGraph.neighborFinset_intLineGraph`, `SimpleGraph.intLineGraphLocallyFinite`,
  `SimpleGraph.intLineGraph_isRegularOfDegree`, `SimpleGraph.intLineGraph_isTree`: locally finite
  tree properties of `(⊥ : SimpleGraph Unit)` and `SimpleGraph.intLineGraph`.
* `TauCeti.SurfaceGroup.Orientable.subsingleton_zero_zero`,
  `TauCeti.SurfaceGroup.Orientable.commute_a_b_one_zero`,
  `TauCeti.SurfaceGroup.Orientable.genusOneMulEquiv`: low-genus group structure for `g = 0, 1`.
* `SimpleGraph.properSMul_orientable_zero_bot_unit`,
  `SimpleGraph.properSMul_orientable_one_intLineGraph_prod`,
  `SimpleGraph.exists_properSMul_treeProduct_of_lt_two`: unconditional proper tree-product actions
  for `g = 0` and `g = 1`, demonstrating sharpness of `2 ≤ g`.
-/

open scoped Pointwise

/-! ### 1. Finite products of locally finite graph realizations -/

namespace SimpleGraph

open AbstractSimplicialComplex PaperLib.SimpleGraph

section FiniteProductRealizations

private lemma finite_transporter_of_finite_stabilizer
    {Γ α : Type*} [Group Γ] [MulAction Γ α] {H : Subgroup Γ} {u : α}
    (hfin : ((H ⊓ MulAction.stabilizer Γ u : Subgroup Γ) : Set Γ).Finite) (t : α) :
    {γ : Γ | γ ∈ H ∧ γ • u = t}.Finite := by
  by_cases hne : ({γ : Γ | γ ∈ H ∧ γ • u = t} : Set Γ).Nonempty
  · rcases hne with ⟨γ₀, hγ₀H, hγ₀u⟩
    refine Set.Finite.of_finite_image (f := fun γ ↦ γ₀⁻¹ * γ) (hfin.subset ?_)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
    rintro _ ⟨γ, ⟨hγH, hγu⟩, rfl⟩
    refine ⟨H.mul_mem (H.inv_mem hγ₀H) hγH, ?_⟩
    change γ₀⁻¹ * γ ∈ MulAction.stabilizer Γ u
    rw [MulAction.mem_stabilizer_iff, mul_smul, hγu, ← hγ₀u, inv_smul_smul]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact Set.finite_empty

private lemma smul_mem_insert_neighborSet_of_openStarRealization
    {Γ V : Type*} [Group Γ] [MulAction Γ V] (G : SimpleGraph V) [IsGraphAction Γ G]
    {u w : V} {x : Realization (graphComplex G)} {γ : Γ}
    (hx : x ∈ (graphComplex G).openStarRealization u)
    (hγx : γ • x ∈ (graphComplex G).openStarRealization w) :
    γ • u ∈ insert w (G.neighborSet w) := by
  classical
  have hu : u ∈ x.1.support := (graphComplex G).mem_openStarRealization_iff_mem_support.1 hx
  have hγu : γ • u ∈ (γ • x).1.support := by
    rw [support_smul_realization_graphComplex]
    exact Finset.mem_image_of_mem _ hu
  have hw : w ∈ (γ • x).1.support :=
    (graphComplex G).mem_openStarRealization_iff_mem_support.1 hγx
  rcases mem_graphComplex_iff.1 (support_mem (graphComplex G) (γ • x)) with ⟨_, hcliq, _⟩
  by_cases heq : γ • u = w
  · rw [heq]; exact Set.mem_insert w _
  · exact Set.mem_insert_of_mem w (hcliq hw hγu (Ne.symm heq))

private lemma finite_stabilizer_pi_of_reachable
    {Γ ι : Type*} [Group Γ] [Finite ι] {V : ι → Type*} [∀ i, MulAction Γ (V i)]
    (G : ∀ i, SimpleGraph (V i)) (hG : ∀ i, (G i).LocallyFinite)
    [∀ i, IsGraphAction Γ (G i)] (H : Subgroup Γ) {u v : ∀ i, V i}
    (hr : ∀ i, (G i).Reachable (u i) (v i)) :
    ((H ⊓ MulAction.stabilizer Γ u : Subgroup Γ) : Set Γ).Finite ↔
      ((H ⊓ MulAction.stabilizer Γ v : Subgroup Γ) : Set Γ).Finite := by
  classical
  cases nonempty_fintype ι
  have hfinset : ∀ (s : Finset ι) (K : Subgroup Γ),
      ((K ⊓ ⨅ i ∈ s, MulAction.stabilizer Γ (u i) : Subgroup Γ) : Set Γ).Finite ↔
        ((K ⊓ ⨅ i ∈ s, MulAction.stabilizer Γ (v i) : Subgroup Γ) : Set Γ).Finite := by
    intro s
    induction s using Finset.induction with
    | empty => intro K; simp
    | @insert a s _ ih =>
      intro K
      have hleft (w : ∀ i, V i) : K ⊓ ⨅ i ∈ insert a s, MulAction.stabilizer Γ (w i) =
          (K ⊓ ⨅ i ∈ s, MulAction.stabilizer Γ (w i)) ⊓ MulAction.stabilizer Γ (w a) := by
        rw [Finset.iInf_insert, inf_comm (MulAction.stabilizer Γ (w a)), inf_assoc]
      have hswap (w : ∀ i, V i) :
          (K ⊓ ⨅ i ∈ s, MulAction.stabilizer Γ (w i)) ⊓ MulAction.stabilizer Γ (v a) =
            (K ⊓ MulAction.stabilizer Γ (v a)) ⊓ ⨅ i ∈ s, MulAction.stabilizer Γ (w i) := by
        rw [inf_assoc, inf_comm (⨅ i ∈ s, MulAction.stabilizer Γ (w i)), ← inf_assoc]
      rw [hleft u, hleft v]
      exact (finite_stabilizer_of_reachable_of_graphAction (G a) (hG a)
        (K ⊓ ⨅ i ∈ s, MulAction.stabilizer Γ (u i)) (hr a)).trans
        (by rw [hswap u, hswap v]; exact ih (K ⊓ MulAction.stabilizer Γ (v a)))
  have hstab_univ (w : ∀ i, V i) :
      (⨅ i ∈ (Finset.univ : Finset ι), MulAction.stabilizer Γ (w i)) =
        MulAction.stabilizer Γ w := by
    ext γ; simp [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, funext_iff]
  simpa only [hstab_univ] using hfinset Finset.univ H

/-- For any finite index type `ι` and family of locally finite simple graphs `G i`, the product
geometric realization `∀ i : ι, Realization (graphComplex (G i))` is locally compact. -/
public theorem locallyCompactSpace_pi_realization_graphComplex
    {ι : Type*} [Finite ι] {V : ι → Type*} (G : ∀ i : ι, SimpleGraph (V i))
    (hG : ∀ i, (G i).LocallyFinite) :
    LocallyCompactSpace (∀ i : ι, Realization (graphComplex (G i))) := by
  have _ : ∀ i, LocallyCompactSpace (Realization (graphComplex (G i))) :=
    fun i ↦ locallyCompactSpace_realization_graphComplex (G i) (hG i)
  infer_instance

/-- A subgroup `H ≤ Γ` acts properly discontinuously on
`∀ i : ι, Realization (graphComplex (G i))` for preconnected locally finite graphs `G i` with
graph actions iff a single vertex-tuple stabilizer `H ⊓ MulAction.stabilizer Γ v` is finite. -/
public theorem properlyDiscontinuousSMul_pi_graphComplex_iff_finite_stabilizer
    {Γ ι : Type*} [Group Γ] [Finite ι] {V : ι → Type*} [∀ i, MulAction Γ (V i)]
    (G : ∀ i, SimpleGraph (V i)) (hG : ∀ i, (G i).LocallyFinite)
    (hc : ∀ i, (G i).Preconnected) [∀ i, IsGraphAction Γ (G i)]
    (H : Subgroup Γ) (v : ∀ i, V i) :
    ProperlyDiscontinuousSMul H (∀ i : ι, Realization (graphComplex (G i))) ↔
      ((H ⊓ MulAction.stabilizer Γ v : Subgroup Γ) : Set Γ).Finite := by
  rw [Subgroup.properlyDiscontinuousSMul_iff H]
  constructor
  · intro hpd
    let x₀ : ∀ i : ι, Realization (graphComplex (G i)) :=
      fun i ↦ vertex (graphComplex (G i)) (v i)
    refine (hpd isCompact_singleton isCompact_singleton (K := {x₀}) (L := {x₀})).subset
      fun γ ⟨hγH, hγstab⟩ ↦ ⟨hγH, x₀, ⟨x₀, Set.mem_singleton x₀, funext fun i ↦ ?_⟩,
        Set.mem_singleton x₀⟩
    have hi : γ • v i = v i := congrFun (MulAction.mem_stabilizer_iff.1 hγstab) i
    change γ • vertex (graphComplex (G i)) (v i) = vertex (graphComplex (G i)) (v i)
    rw [smul_vertex_graphComplex, hi]
  · intro hfin K L hK hL
    have hfin_u : ∀ u : ∀ i, V i,
        ((H ⊓ MulAction.stabilizer Γ u : Subgroup Γ) : Set Γ).Finite := fun u ↦
      (finite_stabilizer_pi_of_reachable G hG H fun i ↦ hc i (u i) (v i)).2 hfin
    let U : (∀ i, V i) → Set (∀ i, Realization (graphComplex (G i))) :=
      fun p ↦ Set.pi Set.univ fun i ↦ (graphComplex (G i)).openStarRealization (p i)
    have hU_open : ∀ p, IsOpen (U p) := fun p ↦
      isOpen_set_pi Set.finite_univ fun i _ ↦
        (graphComplex (G i)).isOpen_openStarRealization (p i)
    have hU_cov : ∀ x : ∀ i, Realization (graphComplex (G i)),
        x ∈ ⋃ p : ∀ i, V i, U p := fun x ↦ by
      choose p hp using fun i ↦ (graphComplex (G i)).exists_mem_openStarRealization (x i)
      exact Set.mem_iUnion.2 ⟨p, fun i _ ↦ hp i⟩
    obtain ⟨I, hKI⟩ := hK.elim_finite_subcover U hU_open fun x _ ↦ hU_cov x
    obtain ⟨J, hLJ⟩ := hL.elim_finite_subcover U hU_open fun y _ ↦ hU_cov y
    let N : (∀ i, V i) → Set (∀ i, V i) :=
      fun w ↦ Set.pi Set.univ fun i ↦ insert (w i) ((G i).neighborSet (w i))
    have hcover : {γ : Γ | γ ∈ H ∧ (γ • K ∩ L).Nonempty} ⊆
        ⋃ u ∈ I, ⋃ w ∈ J, ⋃ t ∈ N w, {γ : Γ | γ ∈ H ∧ γ • u = t} := by
      rintro γ ⟨hγH, y, ⟨x, hxK, hxy⟩, hyL⟩
      rcases Set.mem_iUnion₂.1 (hKI hxK) with ⟨u, huI, hxu⟩
      rcases Set.mem_iUnion₂.1 (hLJ hyL) with ⟨w, hwJ, hyw⟩
      have hmem : γ • u ∈ N w := fun i _ ↦ by
        have hxy_i : γ • x i = y i := congrFun hxy i
        exact smul_mem_insert_neighborSet_of_openStarRealization (G i)
          (hxu i trivial) (hxy_i ▸ hyw i trivial)
      exact Set.mem_iUnion₂.2 ⟨u, huI, Set.mem_iUnion₂.2 ⟨w, hwJ,
        Set.mem_iUnion₂.2 ⟨γ • u, hmem, hγH, rfl⟩⟩⟩
    refine ((I.finite_toSet).biUnion fun u _ ↦ (J.finite_toSet).biUnion fun w _ ↦ ?_).subset
      hcover
    have hNw : (N w).Finite :=
      (Set.Finite.pi' fun i ↦ Set.Finite.insert (w i) (Fintype.finite (hG i (w i)))).subset
        fun _ hf i ↦ hf i trivial
    exact hNw.biUnion fun t _ ↦ finite_transporter_of_finite_stabilizer (hfin_u u) t

/-- Under the discrete topology on `H ≤ Γ`, `H` acts properly (`ProperSMul`) on
`∀ i : ι, Realization (graphComplex (G i))` for preconnected locally finite graphs `G i`
with graph actions iff a single vertex-tuple stabilizer `H ⊓ MulAction.stabilizer Γ v` is
finite. -/
public theorem properSMul_pi_graphComplex_iff_finite_stabilizer
    {Γ ι : Type*} [Group Γ] [Finite ι] {V : ι → Type*} [∀ i, MulAction Γ (V i)]
    (G : ∀ i, SimpleGraph (V i)) (hG : ∀ i, (G i).LocallyFinite)
    (hc : ∀ i, (G i).Preconnected) [∀ i, IsGraphAction Γ (G i)]
    (H : Subgroup Γ) [TopologicalSpace H] [DiscreteTopology H] (v : ∀ i, V i) :
    ProperSMul H (∀ i : ι, Realization (graphComplex (G i))) ↔
      ((H ⊓ MulAction.stabilizer Γ v : Subgroup Γ) : Set Γ).Finite := by
  let X := ∀ i : ι, Realization (graphComplex (G i))
  have _ : LocallyCompactSpace X := locallyCompactSpace_pi_realization_graphComplex G hG
  have _ : ContinuousConstSMul H X := ⟨fun γ ↦ continuous_const_smul (γ : Γ)⟩
  have _ : CompactlyCoherentSpace (X × X) :=
    CompactlyCoherentSpace.of_weaklyLocallyCompactSpace (X := X × X)
  exact (properlyDiscontinuousSMul_iff_properSMul (G := H) (X := X)).symm.trans
    (properlyDiscontinuousSMul_pi_graphComplex_iff_finite_stabilizer G hG hc H v)

/-- Whole-group discrete properness criterion on finite products of graph realizations: under the
discrete topology on `Γ`, `ProperSMul Γ (∀ i : ι, Realization (graphComplex (G i)))` holds iff
a single vertex-tuple stabilizer `MulAction.stabilizer Γ v` is finite. -/
public theorem properSMul_group_pi_graphComplex_iff_finite_stabilizer
    {Γ ι : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite ι]
    {V : ι → Type*} [∀ i, MulAction Γ (V i)]
    (G : ∀ i, SimpleGraph (V i)) (hG : ∀ i, (G i).LocallyFinite)
    (hc : ∀ i, (G i).Preconnected) [∀ i, IsGraphAction Γ (G i)] (v : ∀ i, V i) :
    ProperSMul Γ (∀ i : ι, Realization (graphComplex (G i))) ↔
      (MulAction.stabilizer Γ v : Set Γ).Finite := by
  let X := ∀ i : ι, Realization (graphComplex (G i))
  have _ : LocallyCompactSpace X := locallyCompactSpace_pi_realization_graphComplex G hG
  have _ : CompactlyCoherentSpace (X × X) :=
    CompactlyCoherentSpace.of_weaklyLocallyCompactSpace (X := X × X)
  have htop_pd :
      ProperlyDiscontinuousSMul Γ X ↔ ProperlyDiscontinuousSMul (⊤ : Subgroup Γ) X := by
    rw [Subgroup.properlyDiscontinuousSMul_iff (⊤ : Subgroup Γ)]
    exact ⟨fun hpd _ _ hK hL ↦ (hpd.finite_disjoint_inter_image hK hL).subset fun _ h ↦ h.2,
      fun hpd ↦ ⟨fun hK hL ↦ (hpd hK hL).subset fun _ h ↦ ⟨trivial, h⟩⟩⟩
  have htop_stab : (((⊤ : Subgroup Γ) ⊓ MulAction.stabilizer Γ v : Subgroup Γ) : Set Γ) =
      (MulAction.stabilizer Γ v : Set Γ) := by rw [top_inf_eq]
  exact (properlyDiscontinuousSMul_iff_properSMul (G := Γ) (X := X)).symm.trans <|
    htop_pd.trans <|
      (properlyDiscontinuousSMul_pi_graphComplex_iff_finite_stabilizer G hG hc ⊤ v).trans
        (by rw [htop_stab])

end FiniteProductRealizations

/-! ### 2. Canonical open question on surface group actions on finite products of trees -/

section SurfaceGroupConjecture

/-- Open question in geometric group theory (Fisher–Larsen–Spatzier–Stover, *Israel J. Math.*
225 (2018), 889–907; Brody–Fisher–Mj–van Limbeek, *Expo. Math.* (2025)): does there exist a
closed orientable hyperbolic surface group `TauCeti.SurfaceGroup.Orientable g 0` of genus
`g ≥ 2` acting properly on the locally compact geometric realization of a finite product of
locally finite trees? -/
public def SurfaceGroupTreeProductConjecture : Prop :=
  ∃ (g k : ℕ) (_ : 2 ≤ g) (V : Fin k → Type) (T : ∀ i, SimpleGraph (V i))
    (_ : ∀ i, (T i).IsTree) (_ : ∀ i, (T i).LocallyFinite)
    (instAct : ∀ i, MulAction (TauCeti.SurfaceGroup.Orientable g 0) (V i))
    (instGraph : ∀ i, @IsGraphAction (TauCeti.SurfaceGroup.Orientable g 0) (V i) _ (instAct i)
      (T i)),
    let _ : ∀ i, MulAction (TauCeti.SurfaceGroup.Orientable g 0) (V i) := instAct
    let _ : ∀ i, IsGraphAction (TauCeti.SurfaceGroup.Orientable g 0) (T i) := instGraph
    let _ : TopologicalSpace (TauCeti.SurfaceGroup.Orientable g 0) := ⊥
    let _ : DiscreteTopology (TauCeti.SurfaceGroup.Orientable g 0) := ⟨rfl⟩
    ProperSMul (TauCeti.SurfaceGroup.Orientable g 0)
      (∀ i : Fin k, AbstractSimplicialComplex.Realization (graphComplex (T i)))

/-- Definitional equality for `SimpleGraph.SurfaceGroupTreeProductConjecture`. -/
public theorem surfaceGroupTreeProductConjecture_def :
    SurfaceGroupTreeProductConjecture =
      ∃ (g k : ℕ) (_ : 2 ≤ g) (V : Fin k → Type) (T : ∀ i, SimpleGraph (V i))
        (_ : ∀ i, (T i).IsTree) (_ : ∀ i, (T i).LocallyFinite)
        (instAct : ∀ i, MulAction (TauCeti.SurfaceGroup.Orientable g 0) (V i))
        (instGraph : ∀ i, @IsGraphAction (TauCeti.SurfaceGroup.Orientable g 0) (V i) _ (instAct i)
          (T i)),
        let _ : ∀ i, MulAction (TauCeti.SurfaceGroup.Orientable g 0) (V i) := instAct
        let _ : ∀ i, IsGraphAction (TauCeti.SurfaceGroup.Orientable g 0) (T i) := instGraph
        let _ : TopologicalSpace (TauCeti.SurfaceGroup.Orientable g 0) := ⊥
        let _ : DiscreteTopology (TauCeti.SurfaceGroup.Orientable g 0) := ⟨rfl⟩
        ProperSMul (TauCeti.SurfaceGroup.Orientable g 0)
          (∀ i : Fin k, AbstractSimplicialComplex.Realization (graphComplex (T i))) := by
  rfl

/-- Equivalence characterization of `SimpleGraph.SurfaceGroupTreeProductConjecture`. -/
public theorem surfaceGroupTreeProductConjecture_iff :
    SurfaceGroupTreeProductConjecture ↔
      ∃ (g k : ℕ) (_ : 2 ≤ g) (V : Fin k → Type) (T : ∀ i, SimpleGraph (V i))
        (_ : ∀ i, (T i).IsTree) (_ : ∀ i, (T i).LocallyFinite)
        (instAct : ∀ i, MulAction (TauCeti.SurfaceGroup.Orientable g 0) (V i))
        (instGraph : ∀ i, @IsGraphAction (TauCeti.SurfaceGroup.Orientable g 0) (V i) _ (instAct i)
          (T i)),
        let _ : ∀ i, MulAction (TauCeti.SurfaceGroup.Orientable g 0) (V i) := instAct
        let _ : ∀ i, IsGraphAction (TauCeti.SurfaceGroup.Orientable g 0) (T i) := instGraph
        let _ : TopologicalSpace (TauCeti.SurfaceGroup.Orientable g 0) := ⊥
        let _ : DiscreteTopology (TauCeti.SurfaceGroup.Orientable g 0) := ⟨rfl⟩
        ProperSMul (TauCeti.SurfaceGroup.Orientable g 0)
          (∀ i : Fin k, AbstractSimplicialComplex.Realization (graphComplex (T i))) := by
  rfl

/-- Combinatorial reformulation of `SimpleGraph.SurfaceGroupTreeProductConjecture`: topological
properness on the finite product of tree realizations is equivalent to finiteness of the
stabilizer of a vertex tuple `v : ∀ i, V i`. -/
public theorem surfaceGroupTreeProductConjecture_iff_exists_finite_stabilizer :
    SurfaceGroupTreeProductConjecture ↔
      ∃ (g k : ℕ) (_ : 2 ≤ g) (V : Fin k → Type) (T : ∀ i, SimpleGraph (V i))
        (_ : ∀ i, (T i).IsTree) (_ : ∀ i, (T i).LocallyFinite)
        (instAct : ∀ i, MulAction (TauCeti.SurfaceGroup.Orientable g 0) (V i))
        (_ : ∀ i, @IsGraphAction (TauCeti.SurfaceGroup.Orientable g 0) (V i) _ (instAct i) (T i))
        (v : ∀ i, V i),
        let _ : ∀ i, MulAction (TauCeti.SurfaceGroup.Orientable g 0) (V i) := instAct
        (MulAction.stabilizer (TauCeti.SurfaceGroup.Orientable g 0) v :
          Set (TauCeti.SurfaceGroup.Orientable g 0)).Finite := by
  constructor
  · rintro ⟨g, k, hg, V, T, hT, hLF, instAct, instGraph, hprop⟩
    let _ : ∀ i, MulAction (TauCeti.SurfaceGroup.Orientable g 0) (V i) := instAct
    let _ : ∀ i, IsGraphAction (TauCeti.SurfaceGroup.Orientable g 0) (T i) := instGraph
    let _ : TopologicalSpace (TauCeti.SurfaceGroup.Orientable g 0) := ⊥
    let _ : DiscreteTopology (TauCeti.SurfaceGroup.Orientable g 0) := ⟨rfl⟩
    let v : ∀ i, V i := fun i ↦ Classical.choice (hT i).1.nonempty
    exact ⟨g, k, hg, V, T, hT, hLF, instAct, instGraph, v,
      (properSMul_group_pi_graphComplex_iff_finite_stabilizer T hLF
        (fun i ↦ (hT i).1.preconnected) v).1 hprop⟩
  · rintro ⟨g, k, hg, V, T, hT, hLF, instAct, instGraph, v, hfin⟩
    refine ⟨g, k, hg, V, T, hT, hLF, instAct, instGraph, ?_⟩
    let _ : ∀ i, MulAction (TauCeti.SurfaceGroup.Orientable g 0) (V i) := instAct
    let _ : ∀ i, IsGraphAction (TauCeti.SurfaceGroup.Orientable g 0) (T i) := instGraph
    let _ : TopologicalSpace (TauCeti.SurfaceGroup.Orientable g 0) := ⊥
    let _ : DiscreteTopology (TauCeti.SurfaceGroup.Orientable g 0) := ⟨rfl⟩
    exact (properSMul_group_pi_graphComplex_iff_finite_stabilizer T hLF
      (fun i ↦ (hT i).1.preconnected) v).2 hfin

end SurfaceGroupConjecture

/-! ### 3. Locally finite tree properties of `(⊥ : SimpleGraph Unit)` and `intLineGraph` -/

section BaseTrees

/-- The edgeless graph on `Unit` is locally finite. -/
@[instance_reducible]
public def botUnitLocallyFinite : (⊥ : SimpleGraph Unit).LocallyFinite := inferInstance

/-- The edgeless graph on `Unit` is a one-vertex tree. -/
public theorem bot_unit_isTree : (⊥ : SimpleGraph Unit).IsTree :=
  ⟨⟨fun _ _ ↦ Reachable.refl _⟩, fun _ c hc ↦ by
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | cons h _ => exact False.elim h⟩

/-- In `SimpleGraph.intLineGraph`, the finite neighbor set of `v : ℤ` is `{v - 1, v + 1}`. -/
public theorem neighborFinset_intLineGraph (v : ℤ) :
    intLineGraph.neighborFinset v = {v - 1, v + 1} := by
  ext w
  simp only [mem_neighborFinset, intLineGraph_adj, Finset.mem_insert, Finset.mem_singleton]
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
  omega

/-- The nearest-neighbor integer line graph `SimpleGraph.intLineGraph` is locally finite. -/
@[instance_reducible]
public def intLineGraphLocallyFinite : intLineGraph.LocallyFinite := inferInstance

/-- The nearest-neighbor integer line graph `SimpleGraph.intLineGraph` is `2`-regular. -/
public theorem intLineGraph_isRegularOfDegree : intLineGraph.IsRegularOfDegree 2 := fun v ↦ by
  rw [degree, neighborFinset_intLineGraph, Finset.card_pair (by omega)]

private lemma intLineGraph_reachable_add_nat (u : ℤ) :
    ∀ d : ℕ, intLineGraph.Reachable u (u + d)
  | 0 => by simp
  | d + 1 => by
    have hadj : intLineGraph.Adj (u + d) (u + ((d + 1 : ℕ) : ℤ)) := by
      rw [intLineGraph_adj]
      have hsub : (u + d) - (u + ((d + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
      rw [hsub]; norm_num
    exact (intLineGraph_reachable_add_nat u d).trans hadj.reachable

private lemma intLineGraph_trail_step {c s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∀ {a b : ℤ} (w : intLineGraph.Walk b c) (hab : intLineGraph.Adj a b),
      (Walk.cons hab w).IsTrail → b = a + s → 0 ≤ s * (c - b)
  | _, _, .nil, _, _, _ => by simp
  | a, b, .cons (v := b') hbb' w', hab, htrail, hba => by
    have hedge_ne : s(a, b) ≠ s(b, b') := by
      rw [Walk.isTrail_cons] at htrail
      exact fun heq ↦ htrail.2 (heq ▸ List.Mem.head _)
    have hb'_ne : b' ≠ a := fun heq ↦ hedge_ne (heq ▸ Sym2.eq_swap)
    have hstep := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 (intLineGraph_adj.1 hbb')
    have hb'_eq : b' = b + s := by rcases hs with rfl | rfl <;> omega
    have hle := intLineGraph_trail_step hs w' hbb' htrail.of_cons hb'_eq
    rcases hs with rfl | rfl <;> omega

/-- The nearest-neighbor integer line graph `SimpleGraph.intLineGraph` is a tree. -/
public theorem intLineGraph_isTree : intLineGraph.IsTree := by
  refine ⟨⟨fun u v ↦ ?_⟩, fun v c hc ↦ ?_⟩
  · rcases le_total u v with huv | hvu
    · have hv : v = u + (v - u).natAbs := by omega
      rw [hv]
      exact intLineGraph_reachable_add_nat u (v - u).natAbs
    · have hu : u = v + (u - v).natAbs := by omega
      rw [hu]
      exact (intLineGraph_reachable_add_nat v (u - v).natAbs).symm
  · cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ b _ hvb w =>
      have hstep := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 (intLineGraph_adj.1 hvb)
      rcases hstep with hpos | hneg
      · have hle := intLineGraph_trail_step (s := -1) (Or.inr rfl) w hvb hc.isTrail (by omega)
        omega
      · have hle := intLineGraph_trail_step (s := 1) (Or.inl rfl) w hvb hc.isTrail (by omega)
        omega

end BaseTrees

end SimpleGraph

/-! ### 4. Low-genus surface groups (`g = 0` and `g = 1`) and proper tree-product actions -/

namespace TauCeti.SurfaceGroup.Orientable

/-- The closed orientable surface group `Orientable 0 0` of genus `0` is trivial. -/
public theorem subsingleton_zero_zero : Subsingleton (Orientable 0 0) := by
  have hid : MonoidHom.id (Orientable 0 0) = 1 :=
    hom_ext (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)
  exact ⟨fun x y ↦ (DFunLike.congr_fun hid x).trans (DFunLike.congr_fun hid y).symm⟩

/-- In the closed torus group `Orientable 1 0`, the generators `a 1 0 0` and `b 1 0 0` commute. -/
public theorem commute_a_b_one_zero : Commute (a 1 0 0) (b 1 0 0) := by
  have hrel := orientableWord_a_b_peripheral 1 0
  rw [orientableWord_def] at hrel
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hrel
  change a 1 0 0 * b 1 0 0 = b 1 0 0 * a 1 0 0
  calc
    a 1 0 0 * b 1 0 0 = b 1 0 0 * a 1 0 0 * ((a 1 0 0)⁻¹ * (b 1 0 0)⁻¹ * a 1 0 0 * b 1 0 0) := by
      simp [mul_assoc]
    _ = b 1 0 0 * a 1 0 0 := by rw [hrel, mul_one]

private def genusOneToZ2 : Orientable 1 0 →* Multiplicative ℤ × Multiplicative ℤ :=
  lift (fun _ ↦ (Multiplicative.ofAdd 1, 1)) (fun _ ↦ (1, Multiplicative.ofAdd 1)) Fin.elim0
    (by simp [orientableWord_def])

private def genusOneFromZ2 : Multiplicative ℤ × Multiplicative ℤ →* Orientable 1 0 where
  toFun p := a 1 0 0 ^ p.1.toAdd * b 1 0 0 ^ p.2.toAdd
  map_one' := by simp
  map_mul' p q := by
    change a 1 0 0 ^ (p.1.toAdd + q.1.toAdd) * b 1 0 0 ^ (p.2.toAdd + q.2.toAdd) =
      a 1 0 0 ^ p.1.toAdd * b 1 0 0 ^ p.2.toAdd * (a 1 0 0 ^ q.1.toAdd * b 1 0 0 ^ q.2.toAdd)
    rw [zpow_add, zpow_add]
    have hcomm : a 1 0 0 ^ q.1.toAdd * b 1 0 0 ^ p.2.toAdd =
        b 1 0 0 ^ p.2.toAdd * a 1 0 0 ^ q.1.toAdd :=
      (commute_a_b_one_zero.zpow_left q.1.toAdd).zpow_right p.2.toAdd
    calc
      a 1 0 0 ^ p.1.toAdd * a 1 0 0 ^ q.1.toAdd *
          (b 1 0 0 ^ p.2.toAdd * b 1 0 0 ^ q.2.toAdd) =
        a 1 0 0 ^ p.1.toAdd * (a 1 0 0 ^ q.1.toAdd * b 1 0 0 ^ p.2.toAdd) *
          b 1 0 0 ^ q.2.toAdd := by simp [mul_assoc]
      _ = a 1 0 0 ^ p.1.toAdd * b 1 0 0 ^ p.2.toAdd *
          (a 1 0 0 ^ q.1.toAdd * b 1 0 0 ^ q.2.toAdd) := by rw [hcomm]; simp [mul_assoc]

/-- Explicit group isomorphism `Orientable 1 0 ≃* Multiplicative ℤ × Multiplicative ℤ` sending
`a 1 0 0 ↦ (ofAdd 1, 1)` and `b 1 0 0 ↦ (1, ofAdd 1)`. -/
public def genusOneMulEquiv : Orientable 1 0 ≃* Multiplicative ℤ × Multiplicative ℤ :=
  MonoidHom.toMulEquiv genusOneToZ2 genusOneFromZ2
    (hom_ext
      (fun i ↦ by rw [Subsingleton.elim i 0]; simp [genusOneToZ2, genusOneFromZ2])
      (fun i ↦ by rw [Subsingleton.elim i 0]; simp [genusOneToZ2, genusOneFromZ2])
      (fun j ↦ Fin.elim0 j))
    (by ext ⟨m, n⟩ <;> simp [genusOneToZ2, genusOneFromZ2])

@[simp, grind =]
public theorem genusOneMulEquiv_a :
    genusOneMulEquiv (a 1 0 0) = (Multiplicative.ofAdd 1, 1) := by
  simp [genusOneMulEquiv, genusOneToZ2]

@[simp, grind =]
public theorem genusOneMulEquiv_b :
    genusOneMulEquiv (b 1 0 0) = (1, Multiplicative.ofAdd 1) := by
  simp [genusOneMulEquiv, genusOneToZ2]

@[simp, grind =]
public theorem genusOneMulEquiv_symm_apply (p : Multiplicative ℤ × Multiplicative ℤ) :
    genusOneMulEquiv.symm p = a 1 0 0 ^ p.1.toAdd * b 1 0 0 ^ p.2.toAdd := by
  rfl

end TauCeti.SurfaceGroup.Orientable

namespace SimpleGraph

open PaperLib.SimpleGraph

section LowGenusSharpness

open TauCeti.SurfaceGroup

/-- Trivial action of the genus-`0` closed surface group `Orientable 0 0` on `Unit`. -/
@[instance_reducible]
public def orientableZeroUnitAction : MulAction (Orientable 0 0) Unit where
  smul _ u := u
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The trivial `Orientable 0 0`-action on `Unit` is a graph action on
`(⊥ : SimpleGraph Unit)`. -/
public theorem orientableZeroBot_isGraphAction :
    @IsGraphAction (Orientable 0 0) Unit _ orientableZeroUnitAction (⊥ : SimpleGraph Unit) :=
  @IsGraphAction.mk _ _ _ orientableZeroUnitAction (⊥ : SimpleGraph Unit) fun _ _ _ h ↦ h

/-- Unconditional genus-`0` properness: `Orientable 0 0` acts topologically properly on the
geometric realization of `(⊥ : SimpleGraph Unit)`. -/
public theorem properSMul_orientable_zero_bot_unit :
    let _ : ∀ _ : Fin 1, MulAction (Orientable 0 0) Unit := fun _ ↦ orientableZeroUnitAction
    let _ : ∀ _ : Fin 1, IsGraphAction (Orientable 0 0) (⊥ : SimpleGraph Unit) :=
      fun _ ↦ orientableZeroBot_isGraphAction
    let _ : TopologicalSpace (Orientable 0 0) := ⊥
    let _ : DiscreteTopology (Orientable 0 0) := ⟨rfl⟩
    ProperSMul (Orientable 0 0)
      (∀ _ : Fin 1,
        AbstractSimplicialComplex.Realization (graphComplex (⊥ : SimpleGraph Unit))) := by
  have _ : Subsingleton (Orientable 0 0) := Orientable.subsingleton_zero_zero
  exact (@properSMul_group_pi_graphComplex_iff_finite_stabilizer
    (Orientable 0 0) (Fin 1) _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl) _ (fun _ ↦ Unit)
    (fun _ ↦ orientableZeroUnitAction) (fun _ ↦ (⊥ : SimpleGraph Unit))
    (fun _ ↦ botUnitLocallyFinite) (fun _ ↦ bot_unit_isTree.1.preconnected)
    (fun _ ↦ orientableZeroBot_isGraphAction) (fun _ ↦ ())).2 (Set.toFinite _)

/-- Coordinate projection homomorphism `Orientable 1 0 →* Multiplicative ℤ` for `i : Fin 2` along
`Orientable.genusOneMulEquiv`. -/
public def orientableOneShiftHom (i : Fin 2) : Orientable 1 0 →* Multiplicative ℤ :=
  Fin.cases
    ((MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)).comp
      Orientable.genusOneMulEquiv.toMonoidHom)
    (fun _ ↦ (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ)).comp
      Orientable.genusOneMulEquiv.toMonoidHom)
    i

@[simp, grind =]
public theorem orientableOneShiftHom_zero (γ : Orientable 1 0) :
    orientableOneShiftHom 0 γ = (Orientable.genusOneMulEquiv γ).1 := by
  rfl

@[simp, grind =]
public theorem orientableOneShiftHom_one (γ : Orientable 1 0) :
    orientableOneShiftHom 1 γ = (Orientable.genusOneMulEquiv γ).2 := by
  rfl

/-- Translation action of `Orientable 1 0` on `ℤ` via the `i`-th coordinate of
`Orientable.genusOneMulEquiv`, sending `(a 0, b 0)` to `(+1, +0)` on factor `0` and `(+0, +1)` on
factor `1`. -/
@[instance_reducible]
public def orientableOneCoordAction (i : Fin 2) : MulAction (Orientable 1 0) ℤ where
  smul γ m := (orientableOneShiftHom i γ).toAdd + m
  one_smul m := by
    change (orientableOneShiftHom i 1).toAdd + m = m
    rw [map_one, toAdd_one, zero_add]
  mul_smul γ₁ γ₂ m := by
    change (orientableOneShiftHom i (γ₁ * γ₂)).toAdd + m =
      (orientableOneShiftHom i γ₁).toAdd + ((orientableOneShiftHom i γ₂).toAdd + m)
    rw [map_mul, toAdd_mul, add_assoc]

/-- Each coordinate translation action of `Orientable 1 0` on `ℤ` preserves adjacency in
`SimpleGraph.intLineGraph`. -/
public theorem orientableOneCoord_isGraphAction (i : Fin 2) :
    @IsGraphAction (Orientable 1 0) ℤ _ (orientableOneCoordAction i) intLineGraph := by
  let _ : MulAction (Orientable 1 0) ℤ := orientableOneCoordAction i
  refine ⟨fun γ u v huv ↦ ?_⟩
  rw [intLineGraph_adj] at huv ⊢
  change |(orientableOneShiftHom i γ).toAdd + u - ((orientableOneShiftHom i γ).toAdd + v)| = 1
  simpa [add_sub_add_left_eq_sub] using huv

/-- Under the coordinatewise `Orientable 1 0`-action on `Fin 2 → ℤ`, the stabilizer of `(0, 0)` is
the trivial subgroup `⊥`. -/
public theorem stabilizer_orientable_one_zero_vec :
    let _ : ∀ _ : Fin 2, MulAction (Orientable 1 0) ℤ := orientableOneCoordAction
    MulAction.stabilizer (Orientable 1 0) (0 : Fin 2 → ℤ) = ⊥ := by
  intro _
  ext γ
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · intro hγ
    have h0 : (orientableOneShiftHom 0 γ).toAdd + 0 = 0 := congrFun hγ 0
    have h1 : (orientableOneShiftHom 1 γ).toAdd + 0 = 0 := congrFun hγ 1
    apply Orientable.genusOneMulEquiv.injective
    rw [map_one]
    ext
    · simpa using h0
    · simpa using h1
  · rintro rfl
    funext i
    change (orientableOneShiftHom i 1).toAdd + 0 = 0
    simp

/-- Unconditional genus-`1` properness: `Orientable 1 0` acts topologically properly on the binary
product `∀ _ : Fin 2, Realization (graphComplex intLineGraph)` of bi-infinite integer line tree
realizations. -/
public theorem properSMul_orientable_one_intLineGraph_prod :
    let _ : ∀ _ : Fin 2, MulAction (Orientable 1 0) ℤ := orientableOneCoordAction
    let _ : ∀ i : Fin 2, @IsGraphAction (Orientable 1 0) ℤ _ (orientableOneCoordAction i)
        intLineGraph := orientableOneCoord_isGraphAction
    let _ : TopologicalSpace (Orientable 1 0) := ⊥
    let _ : DiscreteTopology (Orientable 1 0) := ⟨rfl⟩
    ProperSMul (Orientable 1 0)
      (∀ _ : Fin 2, AbstractSimplicialComplex.Realization (graphComplex intLineGraph)) := by
  exact (@properSMul_group_pi_graphComplex_iff_finite_stabilizer
    (Orientable 1 0) (Fin 2) _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl) _ (fun _ ↦ ℤ)
    orientableOneCoordAction (fun _ ↦ intLineGraph) (fun _ ↦ intLineGraphLocallyFinite)
    (fun _ ↦ intLineGraph_isTree.1.preconnected) orientableOneCoord_isGraphAction
    (0 : Fin 2 → ℤ)).2 (stabilizer_orientable_one_zero_vec ▸ Set.finite_singleton 1)

/-- Sharpness of the threshold `2 ≤ g` in `SimpleGraph.SurfaceGroupTreeProductConjecture`: for
every genus `g < 2` (`g = 0` and `g = 1`), `TauCeti.SurfaceGroup.Orientable g 0` acts
topologically properly by graph automorphisms on the geometric realization of a finite product of
locally finite trees. -/
public theorem exists_properSMul_treeProduct_of_lt_two {g : ℕ} (hg : g < 2) :
    ∃ (k : ℕ) (V : Fin k → Type) (T : ∀ i, SimpleGraph (V i))
      (_ : ∀ i, (T i).IsTree) (_ : ∀ i, (T i).LocallyFinite)
      (instAct : ∀ i, MulAction (Orientable g 0) (V i))
      (instGraph : ∀ i, @IsGraphAction (Orientable g 0) (V i) _ (instAct i) (T i)),
      let _ : ∀ i, MulAction (Orientable g 0) (V i) := instAct
      let _ : ∀ i, IsGraphAction (Orientable g 0) (T i) := instGraph
      let _ : TopologicalSpace (Orientable g 0) := ⊥
      let _ : DiscreteTopology (Orientable g 0) := ⟨rfl⟩
      ProperSMul (Orientable g 0)
        (∀ i : Fin k, AbstractSimplicialComplex.Realization (graphComplex (T i))) := by
  match g with
  | 0 =>
    exact ⟨1, fun _ ↦ Unit, fun _ ↦ ⊥, fun _ ↦ bot_unit_isTree,
      fun _ ↦ botUnitLocallyFinite, fun _ ↦ orientableZeroUnitAction,
      fun _ ↦ orientableZeroBot_isGraphAction, properSMul_orientable_zero_bot_unit⟩
  | 1 =>
    exact ⟨2, fun _ ↦ ℤ, fun _ ↦ intLineGraph, fun _ ↦ intLineGraph_isTree,
      fun _ ↦ intLineGraphLocallyFinite, orientableOneCoordAction,
      orientableOneCoord_isGraphAction, properSMul_orientable_one_intLineGraph_prod⟩
  | g + 2 => omega

end LowGenusSharpness

end SimpleGraph
