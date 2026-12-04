module

public import PaperLib.Combinatorics.SimpleGraph.NormalFactorGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.NormalFactorGraph.Holographic

import Mathlib.Tactic.FinCases

/-!
# Holographic Orientation-to-Subgraph Reduction and Eulerian Counts

This module proves the holographic orientation-to-subgraph reduction
`SimpleGraph.sum_orientation_prod_eq_sum_subgraph` by encoding orientation outdegree weights as
a normal factor graph `SimpleGraph.orientationNFG` on `SimpleGraph.subdivisionGraph G` and
applying the complex gauge `SimpleGraph.subdivisionGauge`, yielding the exact even-subgraph
expansion `SimpleGraph.card_eulerianOrientations_eq_sum_evenSubgraphs` for Eulerian
orientations of even-degree finite simple graphs and a concrete witness on `cycleGraph 3`.

## Main declarations

- `SimpleGraph.orientationNFG`, `SimpleGraph.orientationNFG_partitionFun_eq`
- `SimpleGraph.subdivisionGauge`, `SimpleGraph.subdivisionGauge_orth`
- `SimpleGraph.sum_orientation_prod_eq_sum_subgraph`
- `SimpleGraph.card_eulerianOrientations_eq_zero_of_odd_degree`,
  `SimpleGraph.card_eulerianOrientations_eq_sum_evenSubgraphs`,
  `SimpleGraph.eulerianSubgraphWeight_two_mul_eq_choose`,
  `SimpleGraph.card_eulerianOrientations_cycleGraph_three`
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph

open scoped NormalFactorGraph

private lemma edgeSet_out_adj {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    G.Adj e.1.out.1 e.1.out.2 := by
  have he := e.2
  rw [← Sym2.mk_fst_out_snd_out e.1, mem_edgeSet] at he
  exact he

private lemma edgeSet_out_ne {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    e.1.out.1 ≠ e.1.out.2 :=
  (edgeSet_out_adj e).ne

/-! ### 5. Holographic Orientation-to-Subgraph Reduction -/

section EulerianReduction

/-- The normal factor graph on `subdivisionGraph G` over `Fin 2` and `ℂ` encoding vertex
outdegree weights `y : V → ℕ → ℂ` at `.inl v` and edge-orientation swap consistency `swapMat`
at `.inr e`. -/
noncomputable def orientationNFG {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (y : V → ℕ → ℂ) : NormalFactorGraph (subdivisionGraph G) (Fin 2) ℂ where
  weight x σ := match x with
    | .inl v => y v (∑ u : (subdivisionGraph G).neighborSet (.inl v), (σ u).val)
    | .inr e => swapMat
        (σ ((subdivisionNeighborInrEquiv G e).symm 0))
        (σ ((subdivisionNeighborInrEquiv G e).symm 1))

@[simp]
theorem orientationNFG_weight_inl {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (y : V → ℕ → ℂ) (v : V) (σ : (subdivisionGraph G).neighborSet (.inl v) → Fin 2) :
    (orientationNFG G y).weight (.inl v) σ =
      y v (∑ u : (subdivisionGraph G).neighborSet (.inl v), (σ u).val) := rfl

@[simp]
theorem orientationNFG_weight_inr {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (y : V → ℕ → ℂ) (e : G.edgeSet)
    (σ : (subdivisionGraph G).neighborSet (.inr e) → Fin 2) :
    (orientationNFG G y).weight (.inr e) σ =
      swapMat
        (σ ((subdivisionNeighborInrEquiv G e).symm 0))
        (σ ((subdivisionNeighborInrEquiv G e).symm 1)) := rfl

private noncomputable def halfEdgeEquivEdgeFinTwo {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] : {p : V × G.edgeSet // p.1 ∈ p.2.1} ≃ G.edgeSet × Fin 2 where
  toFun p := (p.1.2, if p.1.1 = p.1.2.1.out.1 then 0 else 1)
  invFun q := match q.2 with
    | 0 => ⟨(q.1.1.out.1, q.1), Sym2.out_fst_mem q.1.1⟩
    | 1 => ⟨(q.1.1.out.2, q.1), Sym2.out_snd_mem q.1.1⟩
  left_inv p := by
    rcases p with ⟨⟨v, e⟩, hv⟩
    have hv' : v ∈ s(e.1.out.1, e.1.out.2) := by
      rwa [Sym2.mk_fst_out_snd_out]
    rw [Sym2.mem_iff] at hv'
    rcases hv' with rfl | rfl
    · simp
    · simp [(edgeSet_out_ne e).symm]
  right_inv q := by
    rcases q with ⟨e, i⟩
    fin_cases i
    · simp
    · simp [(edgeSet_out_ne e).symm]

private noncomputable def subdivisionEdgeEquivEdgeFinTwo {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] : (subdivisionGraph G).edgeSet ≃ G.edgeSet × Fin 2 :=
  (subdivisionGraphEdgeSetEquiv G).trans (halfEdgeEquivEdgeFinTwo G)

private lemma subdivisionEdgeEquivEdgeFinTwo_symm_zero {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] (e : G.edgeSet) :
    (subdivisionEdgeEquivEdgeFinTwo G).symm (e, 0) =
      ⟨s(.inl e.1.out.1, .inr e), Sym2.out_fst_mem e.1⟩ := rfl

private lemma subdivisionEdgeEquivEdgeFinTwo_symm_one {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] (e : G.edgeSet) :
    (subdivisionEdgeEquivEdgeFinTwo G).symm (e, 1) =
      ⟨s(.inl e.1.out.2, .inr e), Sym2.out_snd_mem e.1⟩ := rfl

private lemma subdivisionEdgeEquivEdgeFinTwo_mk {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] (v : V) (e : G.edgeSet) (hv : v ∈ e.1) :
    subdivisionEdgeEquivEdgeFinTwo G ⟨s(.inl v, .inr e), hv⟩ =
      (e, if v = e.1.out.1 then 0 else 1) := by
  dsimp only [subdivisionEdgeEquivEdgeFinTwo, Equiv.trans_apply, halfEdgeEquivEdgeFinTwo,
    Equiv.coe_fn_mk]
  rw [subdivisionGraphEdgeSetEquiv_mk G v e hv]

private lemma edgeRestrict_inr_symm_zero {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    {𝒳 : Type*} (σ : (subdivisionGraph G).edgeSet → 𝒳) (e : G.edgeSet) :
    edgeRestrict σ (.inr e) ((subdivisionNeighborInrEquiv G e).symm 0) =
      σ ((subdivisionEdgeEquivEdgeFinTwo G).symm (e, 0)) := by
  rw [edgeRestrict_apply]
  congr 1
  apply Subtype.ext
  dsimp only
  rw [subdivisionEdgeEquivEdgeFinTwo_symm_zero]
  exact (congrArg (Sym2.mk (.inr e)) (subdivisionNeighborInrEquiv_symm_zero G e)).trans
    Sym2.eq_swap

private lemma edgeRestrict_inr_symm_one {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    {𝒳 : Type*} (σ : (subdivisionGraph G).edgeSet → 𝒳) (e : G.edgeSet) :
    edgeRestrict σ (.inr e) ((subdivisionNeighborInrEquiv G e).symm 1) =
      σ ((subdivisionEdgeEquivEdgeFinTwo G).symm (e, 1)) := by
  rw [edgeRestrict_apply]
  congr 1
  apply Subtype.ext
  dsimp only
  rw [subdivisionEdgeEquivEdgeFinTwo_symm_one]
  exact (congrArg (Sym2.mk (.inr e)) (subdivisionNeighborInrEquiv_symm_one G e)).trans
    Sym2.eq_swap

private def boolEquivNeqPair : Bool ≃ {p : Fin 2 → Fin 2 // p 0 ≠ p 1} where
  toFun b := match b with
    | true => ⟨![1, 0], by decide⟩
    | false => ⟨![0, 1], by decide⟩
  invFun p := decide (p.1 0 = 1)
  left_inv b := by
    cases b <;> decide
  right_inv p := by
    apply Subtype.ext
    ext i
    have h0 : p.1 0 = 0 ∨ p.1 0 = 1 := by
      have := (p.1 0).isLt; omega
    have h1 : p.1 1 = 0 ∨ p.1 1 = 1 := by
      have := (p.1 1).isLt; omega
    have hne := p.2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact (hne (h0.trans h1.symm)).elim
    · fin_cases i <;> simp [h0, h1]
    · fin_cases i <;> simp [h0, h1]
    · exact (hne (h0.trans h1.symm)).elim

private noncomputable def orientationEquivEdgePair {V : Type*} (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).Orientation ≃ {f : G.edgeSet → Fin 2 → Fin 2 // ∀ e, f e 0 ≠ f e 1} :=
  (orientationEquivEdgeBool G).trans
    { toFun := fun b ↦ ⟨fun e ↦ (boolEquivNeqPair (b e)).1, fun e ↦ (boolEquivNeqPair (b e)).2⟩
      invFun := fun f e ↦ boolEquivNeqPair.symm ⟨f.1 e, f.2 e⟩
      left_inv := fun b ↦ by ext e; simp
      right_inv := fun f ↦ by
        apply Subtype.ext
        funext e i
        exact congrArg (fun p : {p : Fin 2 → Fin 2 // p 0 ≠ p 1} ↦ p.1 i)
          (boolEquivNeqPair.apply_symm_apply ⟨f.1 e, f.2 e⟩) }

private lemma orientationEquivEdgePair_outdegree {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (o : (Graph.ofSimpleGraph G).Orientation) (v : V) :
    (∑ u : (subdivisionGraph G).neighborSet (.inl v),
      (edgeRestrict
        (fun x : (subdivisionGraph G).edgeSet ↦
          let q := subdivisionEdgeEquivEdgeFinTwo G x
          (orientationEquivEdgePair G o).1 q.1 q.2)
        (.inl v) u).val) =
      o.outdegree ⟨v, Set.mem_univ v⟩ := by
  classical
  let σ : (subdivisionGraph G).edgeSet → Fin 2 := fun x ↦
    let q := subdivisionEdgeEquivEdgeFinTwo G x
    (orientationEquivEdgePair G o).1 q.1 q.2
  have hsum :
      (∑ u : (subdivisionGraph G).neighborSet (.inl v), (edgeRestrict σ (.inl v) u).val) =
        ∑ e : {e : G.edgeSet // v ∈ e.1},
          if o.tail ⟨e.1.1, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.1.1).mpr e.1.2⟩ =
              ⟨v, Set.mem_univ v⟩
            then 1 else 0 := by
    refine Fintype.sum_equiv (subdivisionNeighborInlEdgeEquiv G v) _ _ fun u ↦ ?_
    rcases u with ⟨x | e, hw⟩
    · exact False.elim hw
    · have hv : v ∈ e.1 := by simpa using hw
      change (σ ⟨s(.inl v, .inr e), hv⟩).val = _
      dsimp only [σ]
      rw [subdivisionEdgeEquivEdgeFinTwo_mk G v e hv, subdivisionNeighborInlEdgeEquiv_apply]
      simp only [orientationEquivEdgePair, Equiv.trans_apply, Equiv.coe_fn_mk]
      let e' : (Graph.ofSimpleGraph G).edgeSet :=
        ⟨e.1, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.1).mpr e.2⟩
      have hlink := o.isLink e'
      rw [Graph.ofSimpleGraph_isLink] at hlink
      have hmk : s(e.1.out.1, e.1.out.2) = s((o.tail e').1, (o.head e').1) := by
        rw [← hlink.1, Sym2.mk_fst_out_snd_out]
      rw [Sym2.eq_iff] at hmk
      have hv_cases : v = e.1.out.1 ∨ v = e.1.out.2 := by
        have hv' : v ∈ s(e.1.out.1, e.1.out.2) := by rwa [Sym2.mk_fst_out_snd_out]
        exact Sym2.mem_iff.mp hv'
      cases hb : orientationEquivEdgeBool G o e
      · have hne : (o.tail e').1 ≠ e.1.out.1 := by
          intro h
          have hb1 : orientationEquivEdgeBool G o e = true :=
            (orientationEquivEdgeBool_eq_true_iff G o e).mpr h
          rw [hb] at hb1
          cases hb1
        have htail : (o.tail e').1 = e.1.out.2 := by
          rcases hmk with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hne h1.symm).elim
          · exact h2.symm
        rcases hv_cases with rfl | rfl
        · have hne_sub :
              o.tail ⟨e.1, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.1).mpr e.2⟩ ≠
                ⟨e.1.out.1, Set.mem_univ _⟩ :=
            fun h ↦ hne (congrArg Subtype.val h)
          rw [ite_eq_left (rfl : e.1.out.1 = e.1.out.1)]
          change (0 : ℕ) = if o.tail ⟨e.1, _⟩ = ⟨e.1.out.1, Set.mem_univ _⟩ then 1 else 0
          rw [ite_eq_right hne_sub]
        · have hne2 : e.1.out.2 ≠ e.1.out.1 := (edgeSet_out_ne e).symm
          have heq_sub :
              o.tail ⟨e.1, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.1).mpr e.2⟩ =
                ⟨e.1.out.2, Set.mem_univ _⟩ := Subtype.ext htail
          rw [ite_eq_right hne2]
          change (1 : ℕ) = if o.tail ⟨e.1, _⟩ = ⟨e.1.out.2, Set.mem_univ _⟩ then 1 else 0
          rw [ite_eq_left heq_sub]
      · have heq : (o.tail e').1 = e.1.out.1 :=
          (orientationEquivEdgeBool_eq_true_iff G o e).mp hb
        rcases hv_cases with rfl | rfl
        · have heq_sub :
              o.tail ⟨e.1, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.1).mpr e.2⟩ =
                ⟨e.1.out.1, Set.mem_univ _⟩ := Subtype.ext heq
          rw [ite_eq_left (rfl : e.1.out.1 = e.1.out.1)]
          change (1 : ℕ) = if o.tail ⟨e.1, _⟩ = ⟨e.1.out.1, Set.mem_univ _⟩ then 1 else 0
          rw [ite_eq_left heq_sub]
        · have hne2 : e.1.out.2 ≠ e.1.out.1 := (edgeSet_out_ne e).symm
          have hne_sub :
              o.tail ⟨e.1, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.1).mpr e.2⟩ ≠
                ⟨e.1.out.2, Set.mem_univ _⟩ :=
            fun h ↦ hne2 ((congrArg Subtype.val h).symm.trans heq)
          rw [ite_eq_right hne2]
          change (0 : ℕ) = if o.tail ⟨e.1, _⟩ = ⟨e.1.out.2, Set.mem_univ _⟩ then 1 else 0
          rw [ite_eq_right hne_sub]
  rw [hsum, Finset.sum_boole, Nat.cast_id, Graph.Orientation.outdegree_def,
    ← Fintype.card_coe, ← Fintype.card_coe]
  simp_rw [Finset.mem_filter, Finset.mem_univ, true_and]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun e ↦
        ⟨⟨e.1.1.1, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.1.1.1).mpr e.1.1.2⟩, e.2⟩
      invFun := fun e ↦
        ⟨⟨⟨e.1.1, (Set.ext_iff.mp (Graph.edgeSet_ofSimpleGraph G) e.1.1).mp e.1.2⟩, by
            have hlink := o.isLink e.1
            rw [Graph.ofSimpleGraph_isLink] at hlink
            rw [hlink.1, e.2]
            exact Sym2.mem_mk_left _ _⟩,
          by simpa using e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The partition function of `orientationNFG G y` equals the sum over all orientations of
`Graph.ofSimpleGraph G` of the vertex weight product `∏ v, y v (o.outdegree ⟨v, Set.mem_univ v⟩)`.
-/
theorem orientationNFG_partitionFun_eq {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (y : V → ℕ → ℂ) :
    (orientationNFG G y).partitionFun =
      ∑ o : (Graph.ofSimpleGraph G).Orientation,
        ∏ v : V, y v (o.outdegree ⟨v, Set.mem_univ v⟩) := by
  classical
  rw [NormalFactorGraph.partitionFun_def]
  let heq : ((subdivisionGraph G).edgeSet → Fin 2) ≃ (G.edgeSet → Fin 2 → Fin 2) :=
    (Equiv.arrowCongr (subdivisionEdgeEquivEdgeFinTwo G) (Equiv.refl (Fin 2))).trans
      (Equiv.curry G.edgeSet (Fin 2) (Fin 2))
  rw [Fintype.sum_equiv heq _
    (fun f : G.edgeSet → Fin 2 → Fin 2 ↦
      (∏ v : V, y v (∑ u : (subdivisionGraph G).neighborSet (.inl v),
        (edgeRestrict (heq.symm f) (.inl v) u).val)) *
      (if ∀ e : G.edgeSet, f e 0 ≠ f e 1 then (1 : ℂ) else 0))]
  · simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    let P : (G.edgeSet → Fin 2 → Fin 2) → Prop := fun f ↦ ∀ e : G.edgeSet, f e 0 ≠ f e 1
    let eSub : ↥(Finset.univ.filter P) ≃ {f : G.edgeSet → Fin 2 → Fin 2 // P f} :=
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub :
        (∑ f ∈ Finset.univ.filter P,
          ∏ v : V, y v (∑ u : (subdivisionGraph G).neighborSet (.inl v),
            (edgeRestrict (heq.symm f) (.inl v) u).val)) =
          ∑ f : {f : G.edgeSet → Fin 2 → Fin 2 // P f},
            ∏ v : V, y v (∑ u : (subdivisionGraph G).neighborSet (.inl v),
              (edgeRestrict (heq.symm f.1) (.inl v) u).val) := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter P)
        (fun f ↦ ∏ v : V, y v (∑ u : (subdivisionGraph G).neighborSet (.inl v),
          (edgeRestrict (heq.symm f) (.inl v) u).val))]
      exact Fintype.sum_equiv eSub _ _ (fun _ ↦ rfl)
    change (∑ f ∈ Finset.univ.filter P, _) = _
    rw [hsub]
    symm
    refine Fintype.sum_equiv (orientationEquivEdgePair G) _ _ fun o ↦ ?_
    refine Finset.prod_congr rfl fun v _ ↦ congrArg (y v) ?_
    exact (orientationEquivEdgePair_outdegree G o v).symm
  · intro σ
    rw [Fintype.prod_sum_type]
    simp only [orientationNFG_weight_inl, orientationNFG_weight_inr]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ congrArg (y v) ?_
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [edgeRestrict_apply]
    · have hinr : ∀ e : G.edgeSet,
          swapMat (edgeRestrict σ (.inr e) ((subdivisionNeighborInrEquiv G e).symm 0))
            (edgeRestrict σ (.inr e) ((subdivisionNeighborInrEquiv G e).symm 1)) =
          if (heq σ) e 0 ≠ (heq σ) e 1 then (1 : ℂ) else 0 := fun e ↦ by
        rw [edgeRestrict_inr_symm_zero, edgeRestrict_inr_symm_one, swapMat_apply]
        congr 1
      simp_rw [hinr, Fintype.prod_boole]

/-- The holographic edge-end gauge on `subdivisionGraph G`: `gaugeG2` from `.inl v` to `.inr e`,
and `gaugeG1` from `.inr e` to `.inl v`. -/
noncomputable def subdivisionGauge {V : Type*} (G : SimpleGraph V) :
    ∀ u v : V ⊕ G.edgeSet, (subdivisionGraph G).Adj u v → Matrix (Fin 2) (Fin 2) ℂ
  | .inl _, .inr _, _ => gaugeG2
  | .inr _, .inl _, _ => gaugeG1
  | .inl _, .inl _, h => False.elim h
  | .inr _, .inr _, h => False.elim h

/-- Orthogonality of `subdivisionGauge G` along every oriented edge of `subdivisionGraph G`. -/
@[simp]
theorem subdivisionGauge_orth {V : Type*} (G : SimpleGraph V)
    (u v : V ⊕ G.edgeSet) (h : (subdivisionGraph G).Adj u v) :
    (subdivisionGauge G u v h)ᵀ * subdivisionGauge G v u h.symm = 1 := by
  rcases u with _ | _ <;> rcases v with _ | _
  · exact False.elim h
  · exact gaugeG2_transpose_mul_gaugeG1
  · exact gaugeG1_transpose_mul_gaugeG2
  · exact False.elim h

private def finTwoArrowEquivProd (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p i := match i with | 0 => p.1 | 1 => p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma gaugeTransform_orientationNFG_inr {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (y : V → ℕ → ℂ) (e : G.edgeSet)
    (τ : (subdivisionGraph G).neighborSet (.inr e) → Fin 2) :
    ((orientationNFG G y).gaugeTransform (subdivisionGauge G)).weight (.inr e) τ =
      if τ ((subdivisionNeighborInrEquiv G e).symm 0) =
          τ ((subdivisionNeighborInrEquiv G e).symm 1)
        then 1 else 0 := by
  rw [NormalFactorGraph.gaugeTransform_weight]
  let b₀ := τ ((subdivisionNeighborInrEquiv G e).symm 0)
  let b₁ := τ ((subdivisionNeighborInrEquiv G e).symm 1)
  let he := (Equiv.arrowCongr (subdivisionNeighborInrEquiv G e) (Equiv.refl (Fin 2))).trans
    (finTwoArrowEquivProd (Fin 2))
  rw [Fintype.sum_equiv he _
    (fun p : Fin 2 × Fin 2 ↦ gaugeG1 b₀ p.1 * gaugeG1 b₁ p.2 * swapMat p.1 p.2)]
  · rw [Fintype.sum_prod_type]
    have hmat :
        (∑ x : Fin 2, ∑ z : Fin 2, gaugeG1 b₀ x * gaugeG1 b₁ z * swapMat x z) =
          (gaugeG1 * swapMat * gaugeG1ᵀ) b₀ b₁ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      ring
    rw [hmat, gaugeG1_swap_mul_gaugeG1_transpose, Matrix.one_apply]
  · intro σ
    rw [orientationNFG_weight_inr]
    have hprod :
        (∏ u : (subdivisionGraph G).neighborSet (.inr e),
          subdivisionGauge G (.inr e) u.1 u.2 (τ u) (σ u)) =
          gaugeG1 b₀ ((he σ).1) * gaugeG1 b₁ ((he σ).2) := by
      rw [Fintype.prod_equiv (subdivisionNeighborInrEquiv G e) _
        (fun i : Fin 2 ↦ gaugeG1 (τ ((subdivisionNeighborInrEquiv G e).symm i))
          (σ ((subdivisionNeighborInrEquiv G e).symm i)))]
      · rw [Fin.prod_univ_two]
        rfl
      · intro u
        rcases u with ⟨v | f, hu⟩
        · have hv : v = e.1.out.1 ∨ v = e.1.out.2 := by
            have hv' : v ∈ s(e.1.out.1, e.1.out.2) := by
              rw [Sym2.mk_fst_out_snd_out]
              exact hu
            exact Sym2.mem_iff.mp hv'
          rcases hv with rfl | rfl
          · rw [subdivisionNeighborInrEquiv_inl_fst G e hu]
            rfl
          · rw [subdivisionNeighborInrEquiv_inl_snd G e hu]
            rfl
        · exact False.elim hu
    rw [hprod]
    rfl

private lemma gaugeTransform_orientationNFG_inl {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (y : V → ℕ → ℂ) (v : V)
    (τ : (subdivisionGraph G).neighborSet (.inl v) → Fin 2) :
    ((orientationNFG G y).gaugeTransform (subdivisionGauge G)).weight (.inl v) τ =
      eulerGaugeWeight (G.degree v) #{u : (subdivisionGraph G).neighborSet (.inl v) | τ u = 1}
        (y v) := by
  rw [NormalFactorGraph.gaugeTransform_weight]
  have hprod : ∀ σ : (subdivisionGraph G).neighborSet (.inl v) → Fin 2,
      (∏ u : (subdivisionGraph G).neighborSet (.inl v),
        subdivisionGauge G (.inl v) u.1 u.2 (τ u) (σ u)) =
        ∏ u : (subdivisionGraph G).neighborSet (.inl v), gaugeG2 (τ u) (σ u) := by
    intro σ
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rcases u with ⟨x | e, hu⟩
    · exact False.elim hu
    · rfl
  simp_rw [hprod, orientationNFG_weight_inl]
  rw [sum_prod_gaugeG2_mul_eq_eulerGaugeWeight_of_fintype, card_neighborSet_eq_degree,
    degree_subdivisionGraph_inl]

private def edgeFinsetEquivPowerset {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (G.edgeSet → Fin 2) ≃ ↥G.edgeFinset.powerset where
  toFun α :=
    ⟨(Finset.univ.filter fun e : G.edgeSet ↦ α e = 1).map
        ⟨Subtype.val, Subtype.val_injective⟩,
      Finset.mem_powerset.mpr fun x hx ↦ by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hx
        rcases hx with ⟨e, _, rfl⟩
        exact mem_edgeFinset.mpr e.2⟩
  invFun A e := if e.1 ∈ A.1 then 1 else 0
  left_inv α := by
    funext e
    dsimp only
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
    split_ifs with hmem
    · rcases hmem with ⟨_, h1⟩
      exact h1.symm
    · have hne : α e ≠ 1 := fun h ↦ hmem ⟨e.2, h⟩
      have hlt := (α e).isLt
      exact Fin.ext (by omega)
  right_inv A := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨_, hif⟩
      split_ifs at hif with hx
      · exact hx
      · exact False.elim (by cases hif)
    · intro hx
      have hxg : x ∈ G.edgeSet := mem_edgeFinset.mp (Finset.mem_powerset.mp A.2 hx)
      exact ⟨hxg, by simp [hx]⟩

/-- **Holographic orientation-to-subgraph reduction**: for any finite simple graph `G` and
vertex outdegree weights `y : V → ℕ → ℂ`, the weighted sum over orientations of
`Graph.ofSimpleGraph G` equals the weighted sum over edge subsets `A ⊆ G.edgeFinset` with
local Krawtchouk-type weights `eulerGaugeWeight (G.degree v) #{e ∈ A | v ∈ e} (y v)`. -/
theorem sum_orientation_prod_eq_sum_subgraph {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (y : V → ℕ → ℂ) :
    ∑ o : (Graph.ofSimpleGraph G).Orientation,
        ∏ v : V, y v (o.outdegree ⟨v, Set.mem_univ v⟩) =
      ∑ A ∈ G.edgeFinset.powerset,
        ∏ v : V, eulerGaugeWeight (G.degree v) #{e ∈ A | v ∈ e} (y v) := by
  classical
  rw [← orientationNFG_partitionFun_eq G y]
  rw [← NormalFactorGraph.partitionFun_gaugeTransform (orientationNFG G y)
    (subdivisionGauge G) (subdivisionGauge_orth G)]
  rw [NormalFactorGraph.partitionFun_def]
  let heq : ((subdivisionGraph G).edgeSet → Fin 2) ≃ (G.edgeSet → Fin 2 → Fin 2) :=
    (Equiv.arrowCongr (subdivisionEdgeEquivEdgeFinTwo G) (Equiv.refl (Fin 2))).trans
      (Equiv.curry G.edgeSet (Fin 2) (Fin 2))
  rw [Fintype.sum_equiv heq _
    (fun f : G.edgeSet → Fin 2 → Fin 2 ↦
      (∏ v : V, eulerGaugeWeight (G.degree v)
        #{u : (subdivisionGraph G).neighborSet (.inl v) |
          edgeRestrict (heq.symm f) (.inl v) u = 1} (y v)) *
      (if ∀ e : G.edgeSet, f e 0 = f e 1 then (1 : ℂ) else 0))]
  · simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    let P : (G.edgeSet → Fin 2 → Fin 2) → Prop := fun f ↦ ∀ e : G.edgeSet, f e 0 = f e 1
    let eSub : ↥(Finset.univ.filter P) ≃ {f : G.edgeSet → Fin 2 → Fin 2 // P f} :=
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub :
        (∑ f ∈ Finset.univ.filter P,
          ∏ v : V, eulerGaugeWeight (G.degree v)
            #{u : (subdivisionGraph G).neighborSet (.inl v) |
              edgeRestrict (heq.symm f) (.inl v) u = 1} (y v)) =
          ∑ f : {f : G.edgeSet → Fin 2 → Fin 2 // P f},
            ∏ v : V, eulerGaugeWeight (G.degree v)
              #{u : (subdivisionGraph G).neighborSet (.inl v) |
                edgeRestrict (heq.symm f.1) (.inl v) u = 1} (y v) := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter P)
        (fun f ↦ ∏ v : V, eulerGaugeWeight (G.degree v)
          #{u : (subdivisionGraph G).neighborSet (.inl v) |
            edgeRestrict (heq.symm f) (.inl v) u = 1} (y v))]
      exact Fintype.sum_equiv eSub _ _ (fun _ ↦ rfl)
    change (∑ f ∈ Finset.univ.filter P, _) = _
    rw [hsub]
    let ePair : {f : G.edgeSet → Fin 2 → Fin 2 // P f} ≃ (G.edgeSet → Fin 2) :=
      { toFun := fun f e ↦ f.1 e 0
        invFun := fun α ↦ ⟨fun e _ ↦ α e, fun _ ↦ rfl⟩
        left_inv := fun f ↦ by
          apply Subtype.ext
          funext e i
          change f.1 e 0 = f.1 e i
          fin_cases i
          · rfl
          · exact f.2 e
        right_inv := fun _ ↦ rfl }
    let ePow := ePair.trans (edgeFinsetEquivPowerset G)
    rw [Fintype.sum_equiv ePow _
      (fun A : ↥G.edgeFinset.powerset ↦
        ∏ v : V, eulerGaugeWeight (G.degree v) #{e ∈ A.1 | v ∈ e} (y v))]
    · exact Finset.sum_coe_sort G.edgeFinset.powerset
        (fun A ↦ ∏ v : V, eulerGaugeWeight (G.degree v) #{e ∈ A | v ∈ e} (y v))
    · intro f
      refine Finset.prod_congr rfl fun v _ ↦
        congrArg (fun m ↦ eulerGaugeWeight (G.degree v) m (y v)) ?_
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      let A := (ePow f).1
      have hA : A ⊆ G.edgeFinset := Finset.mem_powerset.mp (ePow f).2
      have hcard_eq : ∀ u : (subdivisionGraph G).neighborSet (.inl v),
          (edgeRestrict (heq.symm f.1) (.inl v) u = 1) ↔
            ((subdivisionNeighborInlEdgeEquiv G v u).1.1 ∈ A) := fun u ↦ by
        rcases u with ⟨x | e, hw⟩
        · exact False.elim hw
        · have hv : v ∈ e.1 := by simpa using hw
          change (heq.symm f.1) ⟨s(.inl v, .inr e), hv⟩ = 1 ↔ e.1 ∈ A
          have hval : (heq.symm f.1) ⟨s(.inl v, .inr e), hv⟩ = f.1 e 0 := by
            dsimp only [heq]
            simp only [Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.curry_symm_apply,
              Equiv.refl_symm, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply,
              Equiv.symm_symm, Function.uncurry_apply_pair,
              subdivisionEdgeEquivEdgeFinTwo_mk G v e hv]
            split_ifs
            · rfl
            · exact (f.2 e).symm
          rw [hval]
          simp only [A, ePow, Equiv.trans_apply, ePair, edgeFinsetEquivPowerset,
            Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · intro h1; exact ⟨e, h1, rfl⟩
          · rintro ⟨e', he1, heeq⟩
            have : e' = e := Subtype.ext heeq
            subst this
            exact he1
      exact
        { toFun := fun u ↦
            ⟨(subdivisionNeighborInlEdgeEquiv G v u.1).1.1,
              Finset.mem_filter.mpr
                ⟨(hcard_eq u.1).mp (Finset.mem_filter.mp u.2).2,
                  (subdivisionNeighborInlEdgeEquiv G v u.1).2⟩⟩
          invFun := fun x ↦
            let e : G.edgeSet :=
              ⟨x.1, mem_edgeFinset.mp (hA (Finset.mem_filter.mp x.2).1)⟩
            ⟨(subdivisionNeighborInlEdgeEquiv G v).symm ⟨e, (Finset.mem_filter.mp x.2).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hcard_eq _).mpr (by simpa using (Finset.mem_filter.mp x.2).1)⟩⟩
          left_inv := fun u ↦ by
            apply Subtype.ext
            simp
          right_inv := fun x ↦ by
            apply Subtype.ext
            simp }
  · intro τ
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [gaugeTransform_orientationNFG_inl]
      refine congrArg (fun m ↦ eulerGaugeWeight (G.degree v) m (y v)) ?_
      refine congrArg Finset.card (Finset.filter_congr fun u _ ↦ ?_)
      simp [edgeRestrict_apply]
    · have hinr : ∀ e : G.edgeSet,
          ((orientationNFG G y).gaugeTransform (subdivisionGauge G)).weight (.inr e)
              (edgeRestrict τ (.inr e)) =
            if (heq τ) e 0 = (heq τ) e 1 then (1 : ℂ) else 0 := fun e ↦ by
        rw [gaugeTransform_orientationNFG_inr, edgeRestrict_inr_symm_zero,
          edgeRestrict_inr_symm_one]
        congr 1
      simp_rw [hinr, Fintype.prod_boole]

private lemma card_filter_edgeFinset_mem_eq_degree {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    #{e ∈ G.edgeFinset | v ∈ e} = G.degree v := by
  classical
  rw [← card_neighborSet_eq_degree, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine ((Equiv.subtypeEquivRight (fun e ↦ by
    simp only [Finset.mem_filter, mem_edgeFinset]
    exact Iff.rfl)).trans ?_).trans ((subdivisionNeighborInlEdgeEquiv G v).symm.trans
      (subdivisionNeighborInlEquiv G v))
  exact
    { toFun := fun e ↦ ⟨⟨e.1, e.2.1⟩, e.2.2⟩
      invFun := fun e ↦ ⟨e.1.1, e.1.2, e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A graph having at least one odd-degree vertex admits no Eulerian orientation. -/
theorem card_eulerianOrientations_eq_zero_of_odd_degree {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hodd : ∃ v : V, Odd (G.degree v)) :
    Fintype.card {o : (Graph.ofSimpleGraph G).Orientation //
      ∀ v, o.outdegree v = o.indegree v} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨o, ho⟩ ↦ ?_⟩
  rcases hodd with ⟨v, hv⟩
  have hsum := outdegree_add_indegree_eq_degree G o ⟨v, Set.mem_univ v⟩
  rw [ho ⟨v, Set.mem_univ v⟩, ← two_mul] at hsum
  exact Nat.not_even_iff_odd.mpr hv ⟨o.indegree ⟨v, Set.mem_univ v⟩, by rw [← hsum, two_mul]⟩

/-- **Eulerian orientation count via even-subgraph expansion**: for any finite simple graph `G`
all of whose vertices have even degree, the number of Eulerian orientations (`outdegree = indegree`
at every vertex) equals the weighted subgraph sum
`∑ A ∈ G.edgeFinset.powerset, ∏ v, eulerianSubgraphWeight (G.degree v / 2) #{e ∈ A | v ∈ e}`. -/
theorem card_eulerianOrientations_eq_sum_evenSubgraphs {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : ∀ v : V, Even (G.degree v)) :
    (Fintype.card {o : (Graph.ofSimpleGraph G).Orientation //
        ∀ v, o.outdegree v = o.indegree v} : ℂ) =
      ∑ A ∈ G.edgeFinset.powerset,
        ∏ v : V, eulerianSubgraphWeight (G.degree v / 2) #{e ∈ A | v ∈ e} := by
  classical
  let y : V → ℕ → ℂ := fun v k ↦ if 2 * k = G.degree v then 1 else 0
  have heuler_iff : ∀ o : (Graph.ofSimpleGraph G).Orientation,
      (∀ v : (Graph.ofSimpleGraph G).vertexSet, o.outdegree v = o.indegree v) ↔
        ∀ v : V, 2 * o.outdegree ⟨v, Set.mem_univ v⟩ = G.degree v := fun o ↦ by
    constructor
    · intro h v
      have hs := outdegree_add_indegree_eq_degree G o ⟨v, Set.mem_univ v⟩
      have hv := h ⟨v, Set.mem_univ v⟩
      dsimp only at hs
      omega
    · intro h v
      have hs := outdegree_add_indegree_eq_degree G o v
      have hv := h v.1
      have hveq : (⟨v.1, Set.mem_univ v.1⟩ : (Graph.ofSimpleGraph G).vertexSet) = v :=
        Subtype.ext rfl
      rw [hveq] at hv
      omega
  have hcard :
      (Fintype.card {o : (Graph.ofSimpleGraph G).Orientation //
          ∀ v, o.outdegree v = o.indegree v} : ℂ) =
        ∑ o : (Graph.ofSimpleGraph G).Orientation,
          ∏ v : V, y v (o.outdegree ⟨v, Set.mem_univ v⟩) := by
    rw [Fintype.card_subtype]
    simp_rw [heuler_iff]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    simp only [y, Fintype.prod_boole]
    split_ifs <;> simp
  rw [hcard, sum_orientation_prod_eq_sum_subgraph G y]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hdeg : 2 * (G.degree v / 2) = G.degree v := by
    rcases hG v with ⟨k, hk⟩
    omega
  have hle : #{e ∈ A | v ∈ e} ≤ 2 * (G.degree v / 2) := by
    rw [hdeg, ← card_filter_edgeFinset_mem_eq_degree G v]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.mem_powerset.mp hA))
  have hy : y v = fun k ↦ if 2 * k = 2 * (G.degree v / 2) then 1 else 0 := by
    ext k
    simp only [y, hdeg]
  rw [← hdeg, hy, eulerGaugeWeight_eulerian_even hle, Nat.mul_div_right _ (by omega)]

/-- Alternative binomial identity equating the two standard forms of
`eulerianSubgraphWeight n (2 * l)` for `l ≤ n`. -/
theorem eulerianSubgraphWeight_two_mul_eq_choose {n l : ℕ} (hl : l ≤ n) :
    (((2 * l).choose l * (2 * (n - l)).choose (n - l) : ℕ) : ℂ) /
        ((2 ^ n * n.choose l : ℕ) : ℂ) =
      (((2 * n).choose n * n.choose l : ℕ) : ℂ) /
        ((2 ^ n * (2 * n).choose (2 * l) : ℕ) : ℂ) := by
  have hc1 : (2 * l).choose l * l.factorial * l.factorial = (2 * l).factorial := by
    simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l by omega)
  have hc2 : (2 * (n - l)).choose (n - l) * (n - l).factorial * (n - l).factorial =
      (2 * (n - l)).factorial := by
    simpa [two_mul] using
      Nat.choose_mul_factorial_mul_factorial (show n - l ≤ 2 * (n - l) by omega)
  have hc3 : n.choose l * l.factorial * (n - l).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hl
  have hc4 : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
    simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hc5 : (2 * n).choose (2 * l) * (2 * l).factorial * (2 * (n - l)).factorial =
      (2 * n).factorial := by
    have h2l : 2 * l ≤ 2 * n := by omega
    simpa [show 2 * n - 2 * l = 2 * (n - l) by omega] using
      Nat.choose_mul_factorial_mul_factorial h2l
  have hd1 : ((2 ^ n * n.choose l : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (pow_ne_zero n (by norm_num))
      (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hl))
  have hd2 : ((2 ^ n * (2 * n).choose (2 * l) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (pow_ne_zero n (by norm_num))
      (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  rw [div_eq_div_iff hd1 hd2]
  have hfac_nz : ((l.factorial * (n - l).factorial * n.factorial) ^ 2 : ℕ) ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero l)
      (Nat.factorial_ne_zero (n - l))) (Nat.factorial_ne_zero n))
  have hnat :
      ((2 * l).choose l * (2 * (n - l)).choose (n - l)) * (2 ^ n * (2 * n).choose (2 * l)) =
        ((2 * n).choose n * n.choose l) * (2 ^ n * n.choose l) := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac_nz) ?_
    calc
      ((2 * l).choose l * (2 * (n - l)).choose (n - l)) * (2 ^ n * (2 * n).choose (2 * l)) *
          (l.factorial * (n - l).factorial * n.factorial) ^ 2
        = 2 ^ n * ((2 * n).choose (2 * l) * ((2 * l).choose l * l.factorial * l.factorial) *
            ((2 * (n - l)).choose (n - l) * (n - l).factorial * (n - l).factorial)) *
            n.factorial ^ 2 := by ring
      _ = 2 ^ n * ((2 * n).choose (2 * l) * (2 * l).factorial * (2 * (n - l)).factorial) *
            n.factorial ^ 2 := by rw [hc1, hc2]
      _ = 2 ^ n * (2 * n).factorial * n.factorial ^ 2 := by rw [hc5]
      _ = 2 ^ n * ((2 * n).choose n * n.factorial * n.factorial) *
            (n.choose l * l.factorial * (n - l).factorial) ^ 2 := by rw [hc4, hc3]
      _ = ((2 * n).choose n * n.choose l) * (2 ^ n * n.choose l) *
            (l.factorial * (n - l).factorial * n.factorial) ^ 2 := by ring
  exact_mod_cast hnat

/-- Concrete witness: `cycleGraph 3` (`K₃`) has exactly `2` Eulerian orientations. -/
theorem card_eulerianOrientations_cycleGraph_three :
    Fintype.card {o : (Graph.ofSimpleGraph (cycleGraph 3)).Orientation //
      ∀ v, o.outdegree v = o.indegree v} = 2 := by
  have hev : ∀ v : Fin 3, Even ((cycleGraph 3).degree v) := fun v ↦ by
    fin_cases v <;> decide
  have hdeg : ∀ v : Fin 3, (cycleGraph 3).degree v / 2 = 1 := fun v ↦ by
    fin_cases v <;> decide
  suffices h : (Fintype.card {o : (Graph.ofSimpleGraph (cycleGraph 3)).Orientation //
      ∀ v, o.outdegree v = o.indegree v} : ℂ) = 2 by
    exact_mod_cast h
  rw [card_eulerianOrientations_eq_sum_evenSubgraphs (cycleGraph 3) hev]
  have hedge : (cycleGraph 3).edgeFinset = {s(0, 1), s(1, 2), s(2, 0)} := by decide
  have hpow : ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))).powerset =
      {∅, {s(0, 1)}, {s(1, 2)}, {s(2, 0)},
        {s(0, 1), s(1, 2)}, {s(0, 1), s(2, 0)}, {s(1, 2), s(2, 0)},
        {s(0, 1), s(1, 2), s(2, 0)}} := by decide
  have hw0 : eulerianSubgraphWeight 1 0 = 1 := by
    rw [eulerianSubgraphWeight_def, ite_eq_left ⟨Even.zero, by decide⟩]
    norm_num [Nat.factorial]
  have hw1 : eulerianSubgraphWeight 1 1 = 0 :=
    eulerianSubgraphWeight_of_odd (by decide)
  have hw2 : eulerianSubgraphWeight 1 2 = 1 := by
    rw [eulerianSubgraphWeight_def, ite_eq_left ⟨⟨1, rfl⟩, by decide⟩]
    norm_num [Nat.factorial]
  simp_rw [hdeg, hedge, hpow]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three]
  have hc :
      (#{e ∈ (∅ : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 0) ∧
      (#{e ∈ (∅ : Finset (Sym2 (Fin 3))) | (1 : Fin 3) ∈ e} = 0) ∧
      (#{e ∈ (∅ : Finset (Sym2 (Fin 3))) | (2 : Fin 3) ∈ e} = 0) ∧
      (#{e ∈ ({s(0, 1)} : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(1, 2)} : Finset (Sym2 (Fin 3))) | (1 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(2, 0)} : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(0, 1), s(2, 0)} : Finset (Sym2 (Fin 3))) | (1 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 2) ∧
      (#{e ∈ ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))) | (1 : Fin 3) ∈ e} = 2) ∧
      (#{e ∈ ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))) | (2 : Fin 3) ∈ e} = 2) := by
    decide
  rcases hc with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  simp only [hw0, hw1, hw2]
  norm_num

end EulerianReduction


end SimpleGraph
