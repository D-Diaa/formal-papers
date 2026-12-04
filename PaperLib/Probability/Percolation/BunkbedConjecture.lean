/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Percolation.BunkbedPercolation

/-!
# Inhomogeneous Bond-Percolation Bridge and the Bunkbed Inequality

Building on `PaperLib.Probability.Percolation.BunkbedPercolation`, this module establishes the
inhomogeneous bond-percolation representation of bunkbed percolation, defines the bunkbed
inequality and Kasteleyn's former bunkbed conjecture, proves the boundary cases $p \in \{0, 1\}$,
and constructs finite complete-graph non-vacuity witnesses under standard Lean axioms.

## Main definitions

- `SimpleGraph.bunkbedEdgeProb`: inhomogeneous retention profile assigning probability $p$ to
  horizontal edges and $1$ to vertical rungs of `G.bunkbedGraph H`.
- `SimpleGraph.HasBunkbedInequality`: the bunkbed inequality predicate for a simple graph $G$.
- `SimpleGraph.FormerBunkbedConjecture`: Kasteleyn's former bunkbed conjecture over finite simple
  graphs `Fin n` and $p \in (0, 1)$.

## Main results

- `SimpleGraph.bunkbedProb_eq_inhomBondMeasure`: equality between `G.bunkbedProb H p u v b₁ b₂`
  and the two-point inhomogeneous bond-percolation probability on `G.bunkbedGraph H`.
- `SimpleGraph.bunkbedProb_zero_le`, `SimpleGraph.bunkbedProb_one_le`: boundary cases $p = 0$ (for
  countable $V$) and $p = 1$ of the bunkbed inequality.
- `SimpleGraph.formerBunkbedConjecture_iff_forall_finite`: equivalence between
  `SimpleGraph.FormerBunkbedConjecture` and `G.HasBunkbedInequality` for all finite simple graphs.
- `SimpleGraph.exists_bunkbedProb_nontrivial`,
  `SimpleGraph.exists_bunkbedProb_nontrivial_distinct`: non-vacuity witnesses on `K₂` and `K₃`.

## References

- J. van den Berg and J. Kahn, *A correlation inequality for connection events in percolation*,
  Ann. Probab. **29** (2001), no. 1, 123--126 (discussing P. W. Kasteleyn's 1985 bunkbed
  conjecture).
- N. Gladkov, I. Pak, and A. Zimin, *The bunkbed conjecture is false*, Proc. Natl. Acad. Sci.
  U.S.A. **122** (2025), no. 24, e2420725122.
-/

public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Inhomogeneous bond-percolation bridge -/

section InhomogeneousBondBridge

/-- Inhomogeneous bond-percolation parameter profile on `(G.bunkbedGraph H).edgeSet` assigning
probability $p$ to horizontal edges and probability $1$ to vertical rungs. -/
@[expose]
def bunkbedEdgeProb {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    (e : (G.bunkbedGraph H).edgeSet) : unitInterval :=
  Sym2.lift ⟨fun x y : V × Bool ↦ if x.2 = y.2 then p else 1,
    fun _ _ ↦ by simp only [eq_comm]⟩ e.1

/-- Definitional expansion of `bunkbedEdgeProb`. -/
theorem bunkbedEdgeProb_def {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    (e : (G.bunkbedGraph H).edgeSet) :
    G.bunkbedEdgeProb H p e =
      Sym2.lift ⟨fun x y : V × Bool ↦ if x.2 = y.2 then p else 1,
        fun _ _ ↦ by simp only [eq_comm]⟩ e.1 := rfl

/-- Evaluation of `bunkbedEdgeProb` on an explicit edge `⟨s(x, y), he⟩`. -/
@[simp]
theorem bunkbedEdgeProb_mk {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    {x y : V × Bool} (he : s(x, y) ∈ (G.bunkbedGraph H).edgeSet) :
    G.bunkbedEdgeProb H p ⟨s(x, y), he⟩ = if x.2 = y.2 then p else 1 := rfl

/-- On horizontal edges within layer $b$, `bunkbedEdgeProb` equals $p$. -/
theorem bunkbedEdgeProb_horiz {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    {u v : V} (b : Bool) (h : G.Adj u v) :
    G.bunkbedEdgeProb H p
      ⟨s((u, b), (v, b)), (G.bunkbedGraph H).mem_edgeSet.mpr
        ((bunkbedGraph_adj G H (u, b) (v, b)).mpr (Or.inl ⟨h, rfl⟩))⟩ = p := by
  simp

/-- On vertical rungs at $u \in H$, `bunkbedEdgeProb` equals $1$. -/
theorem bunkbedEdgeProb_vert {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    {u : V} (hu : u ∈ H) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    G.bunkbedEdgeProb H p
      ⟨s((u, b₁), (u, b₂)), (G.bunkbedGraph H).mem_edgeSet.mpr
        ((bunkbedGraph_adj G H (u, b₁) (u, b₂)).mpr (Or.inr ⟨rfl, hb, hu⟩))⟩ = 1 := by
  simp [hb]

private def isHorizSym2 {V : Type*} : Sym2 (V × Bool) → Prop :=
  Sym2.lift ⟨fun x y : V × Bool ↦ x.2 = y.2, fun _ _ ↦ by simp only [eq_comm]⟩

private lemma sym2_map_prod_mk_mem_bunkbedGraph {V : Type*} (G : SimpleGraph V) (H : Set V)
    (b : Bool) {s : Sym2 V} (hs : s ∈ G.edgeSet) :
    Sym2.map (fun u : V ↦ (u, b)) s ∈ (G.bunkbedGraph H).edgeSet := by
  refine Sym2.ind (fun u v huv ↦ ?_) s hs
  exact (G.bunkbedGraph H).mem_edgeSet.mpr
    ((bunkbedGraph_adj G H (u, b) (v, b)).mpr (Or.inl ⟨huv, rfl⟩))

private lemma isHorizSym2_sym2_map_prod_mk {V : Type*} (b : Bool) (s : Sym2 V) :
    isHorizSym2 (Sym2.map (fun u : V ↦ (u, b)) s) := by
  refine Sym2.ind (fun _ _ ↦ ?_) s
  exact rfl

private lemma sym2_map_fst_mem_of_mem_bunkbedGraph {V : Type*} (G : SimpleGraph V) (H : Set V)
    {s : Sym2 (V × Bool)} (hs : s ∈ (G.bunkbedGraph H).edgeSet) (hh : isHorizSym2 s) :
    Sym2.map Prod.fst s ∈ G.edgeSet := by
  refine Sym2.ind (fun x y hxy hhxy ↦ ?_) s hs hh
  rw [mem_edgeSet, bunkbedGraph_adj] at hxy
  rcases hxy with ⟨hadj, _⟩ | ⟨_, hne, _⟩
  · exact G.mem_edgeSet.mpr hadj
  · exact False.elim (hne hhxy)

private lemma sym2_out_fst_snd_eq {V : Type*} (u v : V) (b : Bool) :
    (s((u, b), (v, b))).out.1.2 = b := by
  have hout : Quot.mk (Sym2.Rel (V × Bool)) (s((u, b), (v, b))).out = s((u, b), (v, b)) :=
    Quot.out_eq s((u, b), (v, b))
  change s((s((u, b), (v, b))).out.1, (s((u, b), (v, b))).out.2) = s((u, b), (v, b)) at hout
  rw [Sym2.eq_iff] at hout
  rcases hout with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]

private lemma measure_eq_of_retract_upper {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Preorder β] (μ : Measure α) (ν : Measure β) (lift : α → β) (proj : β → α)
    (hlift : Measurable lift) (hproj : Measurable proj) (hmap_lift : μ.map lift = ν)
    (hmap_proj : ν.map proj = μ) (hle : ∀ η : β, η ≤ lift (proj η))
    {A : Set β} (hA : IsUpperSet A) :
    ν A = μ (lift ⁻¹' A) := by
  refine le_antisymm ?_ (hmap_lift ▸ Measure.le_map_apply hlift.aemeasurable A)
  rw [measure_eq_iInf (μ := μ)]
  refine le_iInf fun C ↦ le_iInf fun hsub ↦ le_iInf fun _ ↦ ?_
  have hA_sub : A ⊆ proj ⁻¹' C := fun η hη ↦ hsub (hA (hle η) hη)
  exact (measure_mono hA_sub).trans (hmap_proj ▸ Measure.le_map_apply hproj.aemeasurable C)

/-- **Inhomogeneous bond-percolation bridge**: bunkbed percolation at density $p$ on $(G, H)$
coincides in distribution with inhomogeneous bond percolation on `G.bunkbedGraph H` with
parameter profile `G.bunkbedEdgeProb H p`. -/
theorem bunkbedProb_eq_inhomBondMeasure {V : Type*} (G : SimpleGraph V) (H : Set V)
    (p : unitInterval) (u v : V) (b₁ b₂ : Bool) :
    G.bunkbedProb H p u v b₁ b₂ =
      (bernoulliProdMeasure (G.bunkbedEdgeProb H p)).real
        ((G.bunkbedGraph H).bondConnEvent (u, b₁) (v, b₂)) := by
  -- Step 1: Identify horizontal edges of `G.bunkbedGraph H` with `Bool × G.edgeSet`.
  let E := (G.bunkbedGraph H).edgeSet
  let S : Set E := {e : E | isHorizSym2 e.1}
  let q : E → unitInterval := G.bunkbedEdgeProb H p
  let horizEquiv : (Bool × G.edgeSet) ≃ S :=
    { toFun := fun ⟨b, ⟨s, hs⟩⟩ ↦
        ⟨⟨Sym2.map (fun u : V ↦ (u, b)) s, sym2_map_prod_mk_mem_bunkbedGraph G H b hs⟩,
          isHorizSym2_sym2_map_prod_mk b s⟩
      invFun := fun ⟨⟨s, hs⟩, hh⟩ ↦
        (s.out.1.2, ⟨Sym2.map Prod.fst s, sym2_map_fst_mem_of_mem_bunkbedGraph G H hs hh⟩)
      left_inv := fun ⟨b, ⟨s, hs⟩⟩ ↦ by
        refine Sym2.ind (fun x y _ ↦ ?_) s hs
        ext
        · exact sym2_out_fst_snd_eq x y b
        · rfl
      right_inv := fun ⟨⟨s, hs⟩, hh⟩ ↦ by
        refine Sym2.ind (fun x y _ hhxy ↦ ?_) s hs hh
        rcases x with ⟨x₁, bx⟩; rcases y with ⟨y₁, by_⟩
        have hb : bx = by_ := hhxy
        subst hb
        ext
        · simp [sym2_out_fst_snd_eq x₁ y₁ bx] }
  let emH : (Bool × G.edgeSet → Bool) ≃ᵐ (S → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) horizEquiv
  let liftCfg : (Bool × G.edgeSet → Bool) → (E → Bool) :=
    fun ω ↦ (splitSetMeasurableEquiv S).symm (emH ω, fun _ ↦ true)
  let projCfg : (E → Bool) → (Bool × G.edgeSet → Bool) :=
    fun η ↦ emH.symm (S.domRestrict η)
  -- Step 2: Verify pushforward identities for `liftCfg` and `projCfg`.
  have hqS : (fun i : S ↦ q i) = fun _ : S ↦ p := by
    ext ⟨⟨s, hs⟩, hh⟩
    refine Sym2.ind (fun x y _ hhxy ↦ ?_) s hs hh
    simp [q, bunkbedEdgeProb_def, show x.2 = y.2 from hhxy]
  have hqSc : (fun i : (Sᶜ : Set E) ↦ q i) = 1 := by
    ext ⟨⟨s, hs⟩, hnh⟩
    refine Sym2.ind (fun x y _ hnhxy ↦ ?_) s hs hnh
    simp [q, bunkbedEdgeProb_def, show x.2 ≠ y.2 from hnhxy]
  have hlift_meas : Measurable liftCfg :=
    (splitSetMeasurableEquiv S).symm.measurable.comp (emH.measurable.prodMk measurable_const)
  have hproj_meas : Measurable projCfg :=
    emH.symm.measurable.comp (Measurable.of_eval fun x : S ↦ measurable_pi_apply x.1)
  have hmap_lift : (G.bunkbedMeasure p).map liftCfg = bernoulliProdMeasure q := by
    have hm_pair : Measurable (fun ω : Bool × G.edgeSet → Bool ↦
        (emH ω, fun _ : (Sᶜ : Set E) ↦ true)) :=
      emH.measurable.prodMk measurable_const
    have h1 : (G.bunkbedMeasure p).map (fun ω ↦ (emH ω, fun _ : (Sᶜ : Set E) ↦ true)) =
        (bernoulliProdMeasure (fun i : S ↦ q i)).prod
          (bernoulliProdMeasure (fun i : (Sᶜ : Set E) ↦ q i)) := by
      rw [hqS, hqSc, bernoulliProdMeasure_one, Measure.prod_dirac,
        ← map_piCongrLeft_bernoulliProdMeasure (fun _ : S ↦ p) horizEquiv,
        ← bernoulliHomMeasure_def, ← bunkbedMeasure_def]
      exact (Measure.map_map (measurable_id.prodMk measurable_const) emH.measurable).symm
    rw [show liftCfg = (splitSetMeasurableEquiv S).symm ∘
        (fun ω ↦ (emH ω, fun _ ↦ true)) from rfl,
      ← Measure.map_map (splitSetMeasurableEquiv S).symm.measurable hm_pair, h1,
      (measurePreserving_splitSetMeasurableEquiv q S).symm.map_eq]
  have hmap_proj : (bernoulliProdMeasure q).map projCfg = G.bunkbedMeasure p := by
    have hcomp : projCfg = emH.symm ∘ S.domRestrict := rfl
    have hemH_symm : (emH.symm : (S → Bool) → (Bool × G.edgeSet → Bool)) =
        MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) horizEquiv.symm := by
      ext η k
      change (Equiv.piCongrLeft (fun _ ↦ Bool) horizEquiv).symm η k =
        (Equiv.piCongrLeft (fun _ ↦ Bool) horizEquiv.symm) η k
      rw [Equiv.piCongrLeft_symm_apply, Equiv.piCongrLeft_apply]
      simp
    rw [hcomp, ← Measure.map_map emH.symm.measurable
      (Measurable.of_eval fun x : S ↦ measurable_pi_apply x.1),
      map_domRestrict_bernoulliProdMeasure, hqS, hemH_symm, bunkbedMeasure_def,
      bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ : Bool × G.edgeSet ↦ p) horizEquiv.symm
  have hle : ∀ η : E → Bool, η ≤ liftCfg (projCfg η) := by
    intro η e
    by_cases he : e ∈ S
    · simp [liftCfg, projCfg, he]
    · simp [liftCfg, he]
  -- Step 3: Match open subgraphs and connectivity events under `liftCfg`.
  have hevent : liftCfg ⁻¹' ((G.bunkbedGraph H).bondConnEvent (u, b₁) (v, b₂)) =
      G.bunkbedConnEvent H u v b₁ b₂ := by
    ext ω
    have hopen_eq : ∀ {x y : V × Bool} (hb : x.2 = y.2) (hG : G.Adj x.1 y.1),
        liftCfg ω ⟨s(x, y), (G.bunkbedGraph H).mem_edgeSet.mpr
            ((bunkbedGraph_adj G H x y).mpr (Or.inl ⟨hG, hb⟩))⟩ =
          ω (x.2, ⟨s(x.1, y.1), G.mem_edgeSet.mpr hG⟩) := by
      intro x y hb hG
      have heS : (⟨s(x, y), (G.bunkbedGraph H).mem_edgeSet.mpr
          ((bunkbedGraph_adj G H x y).mpr (Or.inl ⟨hG, hb⟩))⟩ : E) ∈ S := hb
      have hidx : horizEquiv (x.2, ⟨s(x.1, y.1), G.mem_edgeSet.mpr hG⟩) =
          ⟨⟨s(x, y), (G.bunkbedGraph H).mem_edgeSet.mpr
            ((bunkbedGraph_adj G H x y).mpr (Or.inl ⟨hG, hb⟩))⟩, heS⟩ := by
        ext
        simp [horizEquiv, Prod.ext_iff, hb]
      dsimp only [liftCfg]
      rw [splitSetMeasurableEquiv_symm_apply_of_mem S _ heS, ← hidx]
      simp only [emH, MeasurableEquiv.coe_piCongrLeft]
      exact Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool) horizEquiv ω _
    have hgraph : (G.bunkbedGraph H).bondOpenGraph (liftCfg ω) = G.bunkbedOpenGraph H ω := by
      ext x y
      simp only [bondOpenGraph_adj, bunkbedOpenGraph_adj]
      refine ⟨fun ⟨h, hω⟩ ↦ ?_, ?_⟩
      · rw [bunkbedGraph_adj] at h
        rcases h with ⟨hG, hb⟩ | ⟨hv, hne, hvH⟩
        · rw [hopen_eq hb hG] at hω
          exact Or.inl ⟨hb, hG, hω⟩
        · exact Or.inr ⟨hv, hne, hvH⟩
      · rintro (⟨hb, hG, hω⟩ | ⟨hv, hne, hvH⟩)
        · refine ⟨(bunkbedGraph_adj G H x y).mpr (Or.inl ⟨hG, hb⟩), ?_⟩
          rw [hopen_eq hb hG]
          exact hω
        · refine ⟨(bunkbedGraph_adj G H x y).mpr (Or.inr ⟨hv, hne, hvH⟩), ?_⟩
          have heSc : (⟨s(x, y), (G.bunkbedGraph H).mem_edgeSet.mpr
              ((bunkbedGraph_adj G H x y).mpr (Or.inr ⟨hv, hne, hvH⟩))⟩ : E) ∉ S := hne
          dsimp only [liftCfg]
          rw [splitSetMeasurableEquiv_symm_apply_of_notMem S _ heSc]
    simp only [Set.mem_preimage, mem_bunkbedConnEvent]
    rw [mem_bondConnEvent, hgraph]
  -- Step 4: Conclude by monotonicity of upper events under `η ≤ liftCfg (projCfg η)`.
  rw [bunkbedProb_def, measureReal_def, measureReal_def,
    measure_eq_of_retract_upper (G.bunkbedMeasure p) (bernoulliProdMeasure q) liftCfg projCfg
      hlift_meas hproj_meas hmap_lift hmap_proj hle
      ((G.bunkbedGraph H).isUpperSet_bondConnEvent (u, b₁) (v, b₂)),
    hevent]

end InhomogeneousBondBridge

/-! ### Bunkbed inequality, former conjecture, and non-vacuity witnesses -/

section BunkbedConjectureAndWitnesses

private lemma bunkbedOpenGraph_zero_fst_eq {V : Type*} {G : SimpleGraph V} {H : Set V} :
    ∀ {x y : V × Bool}, (G.bunkbedOpenGraph H (fun _ ↦ false)).Walk x y → x.1 = y.1
  | _, _, .nil => rfl
  | _, _, .cons h q => by
    rw [bunkbedOpenGraph_adj] at h
    rcases h with ⟨_, _, hω⟩ | ⟨hv, _, _⟩
    · exact False.elim (Bool.false_ne_true hω)
    · exact hv.trans (bunkbedOpenGraph_zero_fst_eq q)

/-- Boundary case $p = 0$ of the bunkbed inequality on any countable graph. -/
theorem bunkbedProb_zero_le {V : Type*} [Countable V] (G : SimpleGraph V) (H : Set V)
    (u v : V) :
    G.bunkbedProb H 0 u v true false ≤ G.bunkbedProb H 0 u v true true := by
  by_cases huv : u = v
  · subst huv
    rw [G.bunkbedProb_self_same H 0 u true]
    exact G.bunkbedProb_le_one H 0 u u true false
  · have hnot : (fun _ : Bool × G.edgeSet ↦ false) ∉ G.bunkbedConnEvent H u v true false := by
      rintro ⟨w⟩
      exact huv (bunkbedOpenGraph_zero_fst_eq (G := G) (H := H) w)
    rw [bunkbedProb_def, bunkbedMeasure_def, bernoulliHomMeasure_zero, measureReal_def,
      Measure.dirac_apply' _ (G.measurableSet_bunkbedConnEvent H u v true false),
      Set.indicator_of_notMem hnot]
    simp only [ENNReal.toReal_zero]
    exact G.bunkbedProb_nonneg H 0 u v true true

private lemma reachable_same_snd_of_bunkbedGraph {V : Type*} {G : SimpleGraph V} {H : Set V} :
    ∀ {x y : V × Bool}, (G.bunkbedGraph H).Walk x y →
      (G.bunkbedGraph H).Reachable x (y.1, x.2)
  | _, _, .nil => Reachable.refl _
  | x, y, .cons (v := z) h q => by
    have ih := reachable_same_snd_of_bunkbedGraph q
    rcases (bunkbedGraph_adj G H x z).mp h with ⟨_, hb⟩ | ⟨hv, _, _⟩
    · rw [hb]
      exact h.reachable.trans ih
    · have hfx : (G.bunkbedGraphFlipIso H).toHom z = x := by
        cases hx : x.2 <;> cases hz : z.2 <;> simp_all [Prod.ext_iff]
      have hfy : (G.bunkbedGraphFlipIso H).toHom (y.1, z.2) = (y.1, x.2) := by
        cases hx : x.2 <;> cases hz : z.2 <;> simp_all [Prod.ext_iff]
      nth_rw 1 [← hfx]
      rw [← hfy]
      exact ih.map (G.bunkbedGraphFlipIso H).toHom

/-- Boundary case $p = 1$ of the bunkbed inequality on any graph. -/
theorem bunkbedProb_one_le {V : Type*} (G : SimpleGraph V) (H : Set V) (u v : V) :
    G.bunkbedProb H 1 u v true false ≤ G.bunkbedProb H 1 u v true true := by
  by_cases hmem : (fun _ : Bool × G.edgeSet ↦ true) ∈ G.bunkbedConnEvent H u v true false
  · have hmem2 : (fun _ : Bool × G.edgeSet ↦ true) ∈ G.bunkbedConnEvent H u v true true := by
      simp only [mem_bunkbedConnEvent, bunkbedOpenGraph_true] at hmem ⊢
      obtain ⟨w⟩ := hmem
      exact reachable_same_snd_of_bunkbedGraph w
    have h1 : G.bunkbedProb H 1 u v true true = 1 := by
      rw [bunkbedProb_def, bunkbedMeasure_def, bernoulliHomMeasure_one,
        Measure.dirac_real_apply_of_mem hmem2]
    rw [h1]
    exact G.bunkbedProb_le_one H 1 u v true false
  · have hemp : G.bunkbedConnEvent H u v true false = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦
        hmem (G.isUpperSet_bunkbedConnEvent H u v true false (fun _ ↦ Bool.le_true _) hω)
    rw [bunkbedProb_def, hemp, measureReal_empty]
    exact G.bunkbedProb_nonneg H 1 u v true true

/-- A simple graph $G = (V, E)$ satisfies the **bunkbed inequality** if for every vertical rung
set $H \subseteq V$, every edge probability $p \in [0, 1]$, and all vertices $u, v \in V$,
$\mathbb{P}_{G, H, p}((u, \mathrm{true}) \leftrightarrow (v, \mathrm{false})) \le
\mathbb{P}_{G, H, p}((u, \mathrm{true}) \leftrightarrow (v, \mathrm{true}))$. -/
@[expose]
def HasBunkbedInequality {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (H : Set V) (p : unitInterval) (u v : V),
    G.bunkbedProb H p u v true false ≤ G.bunkbedProb H p u v true true

/-- Definitional expansion of `HasBunkbedInequality`. -/
theorem hasBunkbedInequality_def {V : Type*} (G : SimpleGraph V) :
    G.HasBunkbedInequality =
      (∀ (H : Set V) (p : unitInterval) (u v : V),
        G.bunkbedProb H p u v true false ≤ G.bunkbedProb H p u v true true) := rfl

/-- Characterization of `HasBunkbedInequality`. -/
@[simp]
theorem hasBunkbedInequality_iff {V : Type*} (G : SimpleGraph V) :
    G.HasBunkbedInequality ↔
      ∀ (H : Set V) (p : unitInterval) (u v : V),
        G.bunkbedProb H p u v true false ≤ G.bunkbedProb H p u v true true := Iff.rfl

/-- The **former bunkbed conjecture** (Kasteleyn, 1985; disproved in general by Gladkov, Pak, and
Zimin, 2025): every finite simple graph satisfies the bunkbed inequality for every rung subset $H$
and every open-edge parameter $p \in (0, 1)$. -/
@[expose]
def FormerBunkbedConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (H : Set (Fin n)) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (u v : Fin n),
    G.bunkbedProb H ⟨p, Set.Ioo_subset_Icc_self hp⟩ u v true false ≤
      G.bunkbedProb H ⟨p, Set.Ioo_subset_Icc_self hp⟩ u v true true

/-- Definitional expansion of `FormerBunkbedConjecture`. -/
theorem formerBunkbedConjecture_def :
    FormerBunkbedConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (H : Set (Fin n)) {p : ℝ}
        (hp : p ∈ Set.Ioo (0 : ℝ) 1) (u v : Fin n),
        G.bunkbedProb H ⟨p, Set.Ioo_subset_Icc_self hp⟩ u v true false ≤
          G.bunkbedProb H ⟨p, Set.Ioo_subset_Icc_self hp⟩ u v true true) := rfl

/-- Equivalence between `FormerBunkbedConjecture` (stated over `Fin n` and $p \in (0, 1)$) and
the universal bunkbed inequality `G.HasBunkbedInequality` across all finite simple graphs and all
$p \in [0, 1]$. -/
theorem formerBunkbedConjecture_iff_forall_finite :
    FormerBunkbedConjecture ↔
      ∀ {V : Type*} [Finite V] (G : SimpleGraph V), G.HasBunkbedInequality := by
  refine ⟨fun h V _ G H p u v ↦ ?_, fun h n G H p hp u v ↦ ?_⟩
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    let iso : G ≃g G.comap e.symm := (Iso.comap e.symm G).symm
    rw [← iso.bunkbedProb_eq H p u v true false, ← iso.bunkbedProb_eq H p u v true true]
    by_cases hp0 : (p : ℝ) = 0
    · have hp_eq : p = 0 := Subtype.ext hp0
      rw [hp_eq]
      exact (G.comap e.symm).bunkbedProb_zero_le (iso '' H) (iso u) (iso v)
    · by_cases hp1 : (p : ℝ) = 1
      · have hp_eq : p = 1 := Subtype.ext hp1
        rw [hp_eq]
        exact (G.comap e.symm).bunkbedProb_one_le (iso '' H) (iso u) (iso v)
      · have hp_ioo : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne p.2.1 (Ne.symm hp0), lt_of_le_of_ne p.2.2 hp1⟩
        exact h n (G.comap e.symm) (iso '' H) hp_ioo (iso u) (iso v)
  · let e : ULift (Fin n) ≃ Fin n := Equiv.ulift
    let iso : G.comap e ≃g G := Iso.comap e G
    let q : unitInterval := ⟨p, Set.Ioo_subset_Icc_self hp⟩
    have hG := h (G.comap e) (e ⁻¹' H) q (e.symm u) (e.symm v)
    have himg : iso '' (e ⁻¹' H) = H := by
      ext x
      simp [iso, e]
    rw [← iso.bunkbedProb_eq (e ⁻¹' H) q (e.symm u) (e.symm v) true false,
      ← iso.bunkbedProb_eq (e ⁻¹' H) q (e.symm u) (e.symm v) true true, himg] at hG
    simpa [iso, e] using hG

private lemma exists_adj_of_walk_ne {V : Type*} {H : SimpleGraph V} {x y : V} (hne : x ≠ y) :
    H.Walk x y → ∃ z, H.Adj x z
  | .nil => False.elim (hne rfl)
  | .cons h _ => ⟨_, h⟩

private lemma bunkbedMeasure_real_singleton_pos {V : Type*} [Finite V] (G : SimpleGraph V)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ω : Bool × G.edgeSet → Bool) :
    0 < (G.bunkbedMeasure p).real {ω} := by
  have : Fintype (Bool × G.edgeSet) := Fintype.ofFinite _
  rw [bunkbedMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  exact Finset.prod_pos fun x _ ↦ by cases ω x <;> [exact sub_pos.mpr hp1; exact hp0]

/-- Non-vacuity witness on `⊤ : SimpleGraph (Fin 2)` with rung set $H = \{0\}$ and $p = 1/2$:
same-layer self-connectivity has probability $1 > 0$, while cross-layer self-connectivity at
vertex $1 \notin H$ requires traversing the open edge on both layers and has probability
$< 1$. -/
theorem exists_bunkbedProb_nontrivial :
    ∃ (G : SimpleGraph (Fin 2)) (H : Set (Fin 2)) (p : unitInterval) (u v : Fin 2),
      0 < G.bunkbedProb H p u v true true ∧
      G.bunkbedProb H p u v true false < G.bunkbedProb H p u v true true := by
  let G : SimpleGraph (Fin 2) := ⊤
  let H : Set (Fin 2) := {0}
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨G, H, p, 1, 1, ?_, ?_⟩
  · rw [G.bunkbedProb_self_same H p 1 true]
    exact zero_lt_one
  · rw [G.bunkbedProb_self_same H p 1 true]
    let e₀ : G.edgeSet := ⟨s(0, 1), by decide⟩
    have hsub : G.bunkbedConnEvent H 1 1 true false ⊆ {ω | ω (true, e₀) = true} := by
      intro ω ⟨w⟩
      have hne : ((1 : Fin 2), true) ≠ ((1 : Fin 2), false) := by decide
      obtain ⟨y, hadj⟩ := exists_adj_of_walk_ne hne w
      rw [bunkbedOpenGraph_adj] at hadj
      rcases hadj with ⟨_, hG, hω⟩ | ⟨_, _, h1H⟩
      · have hy0 : y.1 = 0 := by
          have hne1 : (1 : Fin 2) ≠ y.1 := hG
          omega
        rcases y with ⟨y₁, y₂⟩
        dsimp at hy0
        subst hy0
        simpa [e₀, Sym2.eq_swap] using hω
      · exact False.elim (by simp [H] at h1H)
    have hle : G.bunkbedProb H p 1 1 true false ≤
        (G.bunkbedMeasure p).real {ω : Bool × G.edgeSet → Bool | ω (true, e₀) = true} :=
      measureReal_mono hsub
    have heval : (G.bunkbedMeasure p).real
        {ω : Bool × G.edgeSet → Bool | ω (true, e₀) = true} = 1 / 2 := by
      rw [bunkbedMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
    linarith

private lemma reachable_of_invariant {V : Type*} {H : SimpleGraph V} (P : V → Prop)
    (hclosed : ∀ ⦃x y : V⦄, H.Adj x y → P x → P y) :
    ∀ {x y : V}, H.Walk x y → P x → P y
  | _, _, .nil, hx => hx
  | _, _, .cons h q, hx => reachable_of_invariant P hclosed q (hclosed h hx)

/-- Distinct-vertex non-vacuity witness on `⊤ : SimpleGraph (Fin 3)` with rung set $H = \{0\}$
and $p = 1/2$: for distinct vertices $u = 1 \ne 2 = v$, both connectivity probabilities lie
strictly between $0$ and $1$ and satisfy
$0 < \mathbb{P}_{G, H, p}((1, \mathrm{true}) \leftrightarrow (2, \mathrm{false})) <
\mathbb{P}_{G, H, p}((1, \mathrm{true}) \leftrightarrow (2, \mathrm{true}))$. -/
theorem exists_bunkbedProb_nontrivial_distinct :
    ∃ (G : SimpleGraph (Fin 3)) (H : Set (Fin 3)) (p : unitInterval) (u v : Fin 3),
      u ≠ v ∧ H.Nonempty ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      0 < G.bunkbedProb H p u v true false ∧
      G.bunkbedProb H p u v true false < G.bunkbedProb H p u v true true := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  let H : Set (Fin 3) := {0}
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let e₀₁ : G.edgeSet := ⟨s(0, 1), by decide⟩
  let e₀₂ : G.edgeSet := ⟨s(0, 2), by decide⟩
  let e₁₂ : G.edgeSet := ⟨s(1, 2), by decide⟩
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  refine ⟨G, H, p, 1, 2, by decide, ⟨0, rfl⟩, hp0, hp1, ?_, ?_⟩
  · -- Step 1: Show cross-layer connectivity is strictly positive via a two-edge configuration.
    let ω₀ : Bool × G.edgeSet → Bool := fun x ↦ decide (x = (true, e₀₁) ∨ x = (false, e₀₂))
    have hmem : ω₀ ∈ G.bunkbedConnEvent H 1 2 true false := by
      have h10 : (G.bunkbedOpenGraph H ω₀).Adj (1, true) (0, true) :=
        (bunkbedOpenGraph_adj G H ω₀ (1, true) (0, true)).mpr
          (Or.inl ⟨rfl, by decide, by simp [ω₀, e₀₁, Sym2.eq_swap]⟩)
      have h00 : (G.bunkbedOpenGraph H ω₀).Adj (0, true) (0, false) :=
        (bunkbedOpenGraph_adj G H ω₀ (0, true) (0, false)).mpr
          (Or.inr ⟨rfl, by decide, rfl⟩)
      have h02 : (G.bunkbedOpenGraph H ω₀).Adj (0, false) (2, false) :=
        (bunkbedOpenGraph_adj G H ω₀ (0, false) (2, false)).mpr
          (Or.inl ⟨rfl, by decide, by simp [ω₀, e₀₂]⟩)
      exact h10.reachable.trans (h00.reachable.trans h02.reachable)
    have hpos : 0 < (G.bunkbedMeasure p).real {ω₀} :=
      bunkbedMeasure_real_singleton_pos G hp0 hp1 ω₀
    exact hpos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hmem))
  · -- Step 2: Bound the cross-layer connectivity event strictly inside `T₀`.
    let T₀ : Set (Bool × G.edgeSet → Bool) :=
      {ω | ω (true, e₀₁) = true ∨ (ω (true, e₁₂) = true ∧ ω (true, e₀₂) = true)}
    let T₁ : Set (Bool × G.edgeSet → Bool) :=
      {ω | ω (true, e₁₂) = true ∨ (ω (true, e₀₁) = true ∧ ω (true, e₀₂) = true)}
    have hsubT₀ : G.bunkbedConnEvent H 1 2 true false ⊆ T₀ := by
      intro ω ⟨w⟩
      by_contra hnot
      simp only [T₀, Set.mem_ofPred_eq, not_or, not_and, Bool.not_eq_true] at hnot
      let Q : Fin 3 × Bool → Prop :=
        fun x ↦ x = (1, true) ∨ (ω (true, e₁₂) = true ∧ x = (2, true))
      have hclosed : ∀ ⦃x y : Fin 3 × Bool⦄,
          (G.bunkbedOpenGraph H ω).Adj x y → Q x → Q y := by
        intro x y hadj hx
        rw [bunkbedOpenGraph_adj] at hadj
        rcases hx with rfl | ⟨h12, rfl⟩
        · rcases hadj with ⟨hb, hG, hω⟩ | ⟨_, _, hH⟩
          · have hy : y.1 = 0 ∨ y.1 = 2 := by
              have hne : (1 : Fin 3) ≠ y.1 := hG
              omega
            rcases y with ⟨y₁, y₂⟩
            dsimp at hb hy
            subst hb
            rcases hy with rfl | rfl
            · exact False.elim (Bool.false_ne_true (by
                simp [e₀₁, Sym2.eq_swap, hnot.1] at hω))
            · exact Or.inr ⟨by simpa [e₁₂] using hω, rfl⟩
          · exact False.elim (by simp [H] at hH)
        · have h02 : ω (true, e₀₂) = false := hnot.2 h12
          rcases hadj with ⟨hb, hG, hω⟩ | ⟨_, _, hH⟩
          · have hy : y.1 = 0 ∨ y.1 = 1 := by
              have hne : (2 : Fin 3) ≠ y.1 := hG
              omega
            rcases y with ⟨y₁, y₂⟩
            dsimp at hb hy
            subst hb
            rcases hy with rfl | rfl
            · exact False.elim (Bool.false_ne_true (by
                simp [e₀₂, Sym2.eq_swap, h02] at hω))
            · exact Or.inl rfl
          · exact False.elim (by simp [H] at hH)
      have hQ2 : Q (2, false) := reachable_of_invariant Q hclosed w (Or.inl rfl)
      simp [Q] at hQ2
    let ω₁ : Bool × G.edgeSet → Bool := fun x ↦ decide (x = (true, e₀₁))
    have hω₁_mem : ω₁ ∈ T₀ := Or.inl (by simp [ω₁])
    have hω₁_notMem : ω₁ ∉ G.bunkbedConnEvent H 1 2 true false := by
      rintro ⟨w⟩
      obtain ⟨y, hadj⟩ := exists_adj_of_walk_ne
        (by decide : ((2 : Fin 3), false) ≠ ((1 : Fin 3), true)) w.reverse
      rw [bunkbedOpenGraph_adj] at hadj
      rcases hadj with ⟨_, _, hω⟩ | ⟨_, _, hH⟩
      · simp [ω₁] at hω
      · simp [H] at hH
    have hins : {ω₁} ∪ G.bunkbedConnEvent H 1 2 true false ⊆ T₀ := by
      rw [Set.singleton_union]
      exact Set.insert_subset_iff.mpr ⟨hω₁_mem, hsubT₀⟩
    have hconn_meas : MeasurableSet (G.bunkbedConnEvent H 1 2 true false) := by
      rw [measurableSpace_pi_bool_eq_top]; trivial
    have hprob_lt : G.bunkbedProb H p 1 2 true false < (G.bunkbedMeasure p).real T₀ := by
      have hpos1 : 0 < (G.bunkbedMeasure p).real {ω₁} :=
        bunkbedMeasure_real_singleton_pos G hp0 hp1 ω₁
      have hle1 : (G.bunkbedMeasure p).real ({ω₁} ∪ G.bunkbedConnEvent H 1 2 true false) ≤
          (G.bunkbedMeasure p).real T₀ :=
        measureReal_mono hins
      rw [measureReal_union (Set.disjoint_singleton_left.mpr hω₁_notMem) hconn_meas] at hle1
      rw [bunkbedProb_def]
      linarith
    -- Step 3: Swap `(true, e₀₁)` and `(true, e₁₂)` to identify the masses of `T₀` and `T₁`.
    have hT_eq : (G.bunkbedMeasure p).real T₀ = (G.bunkbedMeasure p).real T₁ := by
      let sIdx : (Bool × G.edgeSet) ≃ (Bool × G.edgeSet) :=
        Equiv.swap (true, e₀₁) (true, e₁₂)
      let em : (Bool × G.edgeSet → Bool) ≃ᵐ (Bool × G.edgeSet → Bool) :=
        MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) sIdx
      have hmap : (G.bunkbedMeasure p).map em = G.bunkbedMeasure p := by
        rw [bunkbedMeasure_def, bernoulliHomMeasure_def]
        exact map_piCongrLeft_bernoulliProdMeasure (fun _ : Bool × G.edgeSet ↦ p) sIdx
      have hpre : em ⁻¹' T₁ = T₀ := by
        ext ω
        have h12 : em ω (true, e₁₂) = ω (true, e₀₁) := by
          change (Equiv.piCongrLeft (fun _ ↦ Bool) sIdx) ω (sIdx (true, e₀₁)) = ω (true, e₀₁)
          exact Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool) sIdx ω (true, e₀₁)
        have h01 : em ω (true, e₀₁) = ω (true, e₁₂) := by
          change (Equiv.piCongrLeft (fun _ ↦ Bool) sIdx) ω (sIdx (true, e₁₂)) = ω (true, e₁₂)
          exact Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool) sIdx ω (true, e₁₂)
        have h02 : em ω (true, e₀₂) = ω (true, e₀₂) := by
          have hs02 : sIdx (true, e₀₂) = (true, e₀₂) := by
            have hne1 : (true, e₀₂) ≠ (true, e₀₁) := by decide
            have hne2 : (true, e₀₂) ≠ (true, e₁₂) := by decide
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          change (Equiv.piCongrLeft (fun _ ↦ Bool) sIdx) ω (true, e₀₂) = ω (true, e₀₂)
          rw [← hs02]
          exact Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool) sIdx ω (true, e₀₂)
        simp only [Set.mem_preimage, T₁, T₀, Set.mem_ofPred_eq, h12, h01, h02]
      nth_rw 2 [← hmap]
      rw [measureReal_def, measureReal_def, MeasurableEquiv.map_apply em T₁, hpre]
    -- Step 4: Conclude via `T₁ ⊆ G.bunkbedConnEvent H 1 2 true true`.
    have hT₁_sub : T₁ ⊆ G.bunkbedConnEvent H 1 2 true true := by
      intro ω hω
      rcases hω with h12 | ⟨h01, h02⟩
      · exact ((bunkbedOpenGraph_adj G H ω (1, true) (2, true)).mpr
          (Or.inl ⟨rfl, by decide, h12⟩)).reachable
      · have h10 : (G.bunkbedOpenGraph H ω).Adj (1, true) (0, true) :=
          (bunkbedOpenGraph_adj G H ω (1, true) (0, true)).mpr
            (Or.inl ⟨rfl, by decide, by simpa [e₀₁, Sym2.eq_swap] using h01⟩)
        have h02' : (G.bunkbedOpenGraph H ω).Adj (0, true) (2, true) :=
          (bunkbedOpenGraph_adj G H ω (0, true) (2, true)).mpr
            (Or.inl ⟨rfl, by decide, h02⟩)
        exact h10.reachable.trans h02'.reachable
    exact hprob_lt.trans_le (hT_eq ▸ measureReal_mono hT₁_sub)

end BunkbedConjectureAndWitnesses

end SimpleGraph
