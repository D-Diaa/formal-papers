/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Matroid.Rank

/-!
# Reachable-Arc Width and the Matroid–DAG Sink-Injection Lemma

This module introduces the reachable-arc set `PaperLib.Digraph.reachArcSet` and reachable-arc
width `PaperLib.Digraph.reachWidth` of a finite vertex subset `S : Finset V` in a finite digraph
`D`, and proves the Matroid–DAG Sink-Injection Lemma
(`PaperLib.Digraph.IsAcyclic.exists_inj_isSink_reachable_of_closure`), proved under standard Lean
axioms: in any finite directed acyclic graph `D` whose non-sink vertices `u` are spanned in a
matroid `M` by their out-neighborhoods `D.outNeighborSet u`, every `M`-independent finite vertex
set `S` admits an injection `ψ : S → V` sending each `u ∈ S` to a reachable sink of `D`.

## Main definitions

- `PaperLib.Digraph.reachArcSet`: finite set of arcs reachable from a vertex subset `S`.
- `PaperLib.Digraph.reachWidth`: cardinality of `PaperLib.Digraph.reachArcSet`.

## Main results

- `PaperLib.Digraph.reachArcSet_def`, `PaperLib.Digraph.mem_reachArcSet_iff`,
  `PaperLib.Digraph.reachArcSet_empty`, `PaperLib.Digraph.reachArcSet_bot`,
  `PaperLib.Digraph.reachArcSet_mono`, `PaperLib.Digraph.reachArcSet_mono_digraph`,
  `PaperLib.Digraph.reachArcSet_union`
- `PaperLib.Digraph.reachWidth_eq_card`,
  `PaperLib.Digraph.reachWidth_empty`, `PaperLib.Digraph.reachWidth_bot`,
  `PaperLib.Digraph.reachWidth_mono`,
  `PaperLib.Digraph.reachWidth_eq_zero_iff_forall_isSink`,
  `PaperLib.Digraph.reachWidth_pos_iff_exists_not_isSink`
- `PaperLib.Digraph.IsAcyclic.exists_inj_isSink_reachable_of_closure`

## References

- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
- A. W. Ingleton and M. J. Piff, *Gammoids and transversal matroids*, J. Combin. Theory Ser. B
  **15** (1973), 51–68, doi:10.1016/0095-8956(73)90031-2.
- W. T. Tutte, *Menger's theorem for matroids*, J. Res. Nat. Bur. Standards Sect. B **69B**
  (1965), 49–53, doi:10.6028/jres.069b.002.

## Tags

matroid, directed acyclic graph, gammoid, sink injection, reachable-arc width
-/

public section

open Function Relation

namespace PaperLib.Digraph

open _root_.Digraph

section ReachableArcs
variable {V : Type*}

/-- The finite set of directed arcs `(a, b)` of `D` whose tail `a` is reachable from some vertex
`s ∈ S`, using `Classical.decPred` to avoid `[DecidableRel D.Adj]` in signatures. -/
@[expose] noncomputable def reachArcSet [Fintype V] (D : _root_.Digraph V) (S : Finset V) :
    Finset (V × V) :=
  @Finset.filter (V × V)
    (fun e ↦ D.Adj e.1 e.2 ∧ ∃ s ∈ S, ReflTransGen D.Adj s e.1)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `PaperLib.Digraph.reachArcSet`. -/
lemma reachArcSet_def [Fintype V] (D : _root_.Digraph V) (S : Finset V) :
    reachArcSet D S =
      @Finset.filter (V × V)
        (fun e ↦ D.Adj e.1 e.2 ∧ ∃ s ∈ S, ReflTransGen D.Adj s e.1)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `PaperLib.Digraph.reachArcSet`. -/
@[grind =] theorem mem_reachArcSet_iff [Fintype V] {D : _root_.Digraph V}
    {S : Finset V} {e : V × V} :
    e ∈ reachArcSet D S ↔ D.Adj e.1 e.2 ∧ ∃ s ∈ S, ReflTransGen D.Adj s e.1 := by
  simp [reachArcSet_def]

/-- No arcs are reachable from the empty vertex set. -/
@[simp] theorem reachArcSet_empty [Fintype V] (D : _root_.Digraph V) :
    reachArcSet D ∅ = ∅ := by
  ext e
  simp [mem_reachArcSet_iff]

/-- The empty digraph `⊥` has no reachable arcs from any vertex set. -/
@[simp] theorem reachArcSet_bot [Fintype V] (S : Finset V) :
    reachArcSet (⊥ : _root_.Digraph V) S = ∅ := by
  ext e
  simp [mem_reachArcSet_iff]

/-- `PaperLib.Digraph.reachArcSet` is monotone with respect to subset inclusion of the starting
set `S`. -/
@[gcongr, mono] theorem reachArcSet_mono [Fintype V] (D : _root_.Digraph V) :
    Monotone (reachArcSet D) := by
  intro S₁ S₂ hS e he
  obtain ⟨hadj, s, hs, hreach⟩ := mem_reachArcSet_iff.mp he
  exact mem_reachArcSet_iff.mpr ⟨hadj, s, hS hs, hreach⟩

/-- `PaperLib.Digraph.reachArcSet` is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem reachArcSet_mono_digraph [Fintype V] {D₁ D₂ : _root_.Digraph V}
    (hD : D₁ ≤ D₂) (S : Finset V) : reachArcSet D₁ S ⊆ reachArcSet D₂ S := by
  intro e he
  obtain ⟨hadj, s, hs, hreach⟩ := mem_reachArcSet_iff.mp he
  exact mem_reachArcSet_iff.mpr ⟨hD hadj, s, hs, ReflTransGen.mono hD s e.1 hreach⟩

/-- Reachable arcs from `S₁ ∪ S₂` are the union of the reachable arcs from `S₁` and `S₂`. -/
theorem reachArcSet_union [Fintype V] [DecidableEq V] (D : _root_.Digraph V)
    (S₁ S₂ : Finset V) :
    reachArcSet D (S₁ ∪ S₂) = reachArcSet D S₁ ∪ reachArcSet D S₂ := by
  ext e
  simp only [mem_reachArcSet_iff, Finset.mem_union]
  constructor
  · rintro ⟨hadj, s, hs | hs, hreach⟩
    · exact .inl ⟨hadj, s, hs, hreach⟩
    · exact .inr ⟨hadj, s, hs, hreach⟩
  · rintro (⟨hadj, s, hs, hreach⟩ | ⟨hadj, s, hs, hreach⟩)
    · exact ⟨hadj, s, .inl hs, hreach⟩
    · exact ⟨hadj, s, .inr hs, hreach⟩

/-- The reachable-arc width of `S` in `D`: the number of directed arcs `(a, b)` of `D` whose tail
`a` is reachable from some vertex in `S`. -/
@[expose] noncomputable def reachWidth [Fintype V] (D : _root_.Digraph V) (S : Finset V) : ℕ :=
  (reachArcSet D S).card

/-- Evaluation of `PaperLib.Digraph.reachWidth` as `(reachArcSet D S).card`. -/
theorem reachWidth_eq_card [Fintype V] (D : _root_.Digraph V) (S : Finset V) :
    reachWidth D S = (reachArcSet D S).card := rfl

/-- The reachable-arc width of the empty vertex set is `0`. -/
@[simp] theorem reachWidth_empty [Fintype V] (D : _root_.Digraph V) : reachWidth D ∅ = 0 := by
  rw [reachWidth_eq_card, reachArcSet_empty, Finset.card_empty]

/-- Every vertex set in the empty digraph `⊥` has reachable-arc width `0`. -/
@[simp] theorem reachWidth_bot [Fintype V] (S : Finset V) :
    reachWidth (⊥ : _root_.Digraph V) S = 0 := by
  rw [reachWidth_eq_card, reachArcSet_bot, Finset.card_empty]

/-- `PaperLib.Digraph.reachWidth` is monotone with respect to subset inclusion of `S`. -/
@[gcongr, mono] theorem reachWidth_mono [Fintype V] (D : _root_.Digraph V) :
    Monotone (reachWidth D) := by
  classical
  intro S₁ S₂ hS
  rw [reachWidth_eq_card, reachWidth_eq_card]
  exact Finset.card_le_card (reachArcSet_mono D hS)

/-- A finite vertex set `S` has reachable-arc width `0` in `D` if and only if every vertex in `S`
is a sink of `D`. -/
theorem reachWidth_eq_zero_iff_forall_isSink [Fintype V] {D : _root_.Digraph V} {S : Finset V} :
    reachWidth D S = 0 ↔ ∀ u ∈ S, D.IsSink u := by
  classical
  rw [reachWidth_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h u hu w huw
    exact h (u, w) (mem_reachArcSet_iff.mpr ⟨huw, u, hu, .refl⟩)
  · intro h e he
    obtain ⟨hadj, s, hs, hsa⟩ := mem_reachArcSet_iff.mp he
    obtain rfl : e.1 = s := (h s hs).eq_of_reflTransGen hsa
    exact (h e.1 hs).not_adj e.2 hadj

/-- A finite vertex set `S` has positive reachable-arc width in `D` if and only if `S` contains
at least one non-sink vertex of `D`. -/
theorem reachWidth_pos_iff_exists_not_isSink [Fintype V] {D : _root_.Digraph V} {S : Finset V} :
    0 < reachWidth D S ↔ ∃ u ∈ S, ¬ D.IsSink u := by
  rw [Nat.pos_iff_ne_zero, ne_eq, reachWidth_eq_zero_iff_forall_isSink]
  push Not
  rfl

end ReachableArcs

section SinkInjection
variable {V : Type*}

private lemma IsAcyclic.exists_minimal_not_isSink_mem [Finite V] {D : _root_.Digraph V}
    (hacyc : D.IsAcyclic) {S : Finset V} (hne : ∃ u ∈ S, ¬ D.IsSink u) :
    ∃ u ∈ S, ¬ D.IsSink u ∧ ∀ x ∈ S, ReflTransGen D.Adj x u → x = u := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨l, hl⟩ := isAcyclic_iff_exists_linearOrder.mp hacyc
  let T : Finset V := S.filter fun v ↦ ¬ D.IsSink v
  obtain ⟨u₀, hu₀S, hu₀ns⟩ := hne
  have hTne : T.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀S, hu₀ns⟩⟩
  let u : V := @Finset.min' V l T hTne
  have huT : u ∈ T := @Finset.min'_mem V l T hTne
  refine ⟨u, (Finset.mem_filter.mp huT).1, (Finset.mem_filter.mp huT).2, fun x hxS hxu ↦ ?_⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hxu with rfl | htr
  · rfl
  · obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp htr
    have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, fun hs ↦ hs.not_adj y hxy⟩
    have hle : @LE.le V l.toLE u x := @Finset.min'_le V l T x hxT
    have hlt_of_transGen : ∀ {a b : V}, TransGen D.Adj a b → @LT.lt V l.toLT a b := by
      intro a b hab
      induction hab with
      | single hadj => exact hl hadj
      | tail _ hadj ih => exact @lt_trans V l.toPreorder _ _ _ ih (hl hadj)
    exact absurd (hlt_of_transGen htr) (@not_lt_of_ge V l.toPreorder u x hle)

private lemma exists_outNeighbor_indep_insert_erase [DecidableEq V] {D : _root_.Digraph V}
    {M : Matroid V} (hacyc : D.IsAcyclic) {S : Finset V} (hS : M.Indep (S : Set V)) {u : V}
    (huS : u ∈ S) (hucl : u ∈ M.closure (D.outNeighborSet u)) :
    ∃ v : V, D.Adj u v ∧ v ∉ S ∧ M.Indep ((insert v (S.erase u) : Finset V) : Set V) := by
  let I : Set V := (S : Set V) \ {u}
  have hI : M.Indep I := hS.subset Set.sdiff_subset
  have hu_not_cl : u ∉ M.closure I := hS.notMem_closure_sdiff_of_mem (Finset.mem_coe.mpr huS)
  have hex : ∃ v ∈ D.outNeighborSet u ∩ M.E, v ∉ M.closure I := by
    by_contra hcon
    push Not at hcon
    have hsub : D.outNeighborSet u ∩ M.E ⊆ M.closure I := fun v hv ↦ hcon v hv
    have hcl_sub : M.closure (D.outNeighborSet u) ⊆ M.closure I := by
      rw [← M.closure_inter_ground]
      exact M.closure_subset_closure_of_subset_closure hsub
    exact hu_not_cl (hcl_sub hucl)
  obtain ⟨v, ⟨hv_out, hvE⟩, hv_not_cl⟩ := hex
  have huv : D.Adj u v := mem_outNeighborSet_iff.mp hv_out
  have huv_ne : u ≠ v := hacyc.isLoopless.ne_of_adj huv
  have hv_not_I : v ∉ I := fun hvI ↦ hv_not_cl (M.subset_closure I hI.subset_ground hvI)
  have hv_not_S : v ∉ S := fun hvS ↦ hv_not_I ⟨Finset.mem_coe.mpr hvS, huv_ne.symm⟩
  have hind : M.Indep (insert v I) := hI.insert_indep_iff.mpr (.inl ⟨hvE, hv_not_cl⟩)
  refine ⟨v, huv, hv_not_S, ?_⟩
  simpa only [I, Finset.coe_insert, Finset.coe_erase] using hind

private lemma IsAcyclic.reachWidth_insert_erase_lt [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} (hacyc : D.IsAcyclic) {S : Finset V} {u v : V} (huS : u ∈ S)
    (huv : D.Adj u v) (hmin : ∀ x ∈ S, ReflTransGen D.Adj x u → x = u) :
    reachWidth D (insert v (S.erase u)) < reachWidth D S := by
  rw [reachWidth_eq_card, reachWidth_eq_card]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro e he
    obtain ⟨hadj, s', hs', hreach⟩ := mem_reachArcSet_iff.mp he
    rcases Finset.mem_insert.mp hs' with rfl | hs'_erase
    · exact mem_reachArcSet_iff.mpr ⟨hadj, u, huS, .head huv hreach⟩
    · exact mem_reachArcSet_iff.mpr ⟨hadj, s', (Finset.mem_erase.mp hs'_erase).2, hreach⟩
  · intro heq
    have huv_in : (u, v) ∈ reachArcSet D S :=
      mem_reachArcSet_iff.mpr ⟨huv, u, huS, .refl⟩
    rw [← heq] at huv_in
    obtain ⟨-, s', hs', hreach⟩ := mem_reachArcSet_iff.mp huv_in
    rcases Finset.mem_insert.mp hs' with rfl | hs'_erase
    · exact hacyc.not_transGen_self u (TransGen.head' huv hreach)
    · obtain ⟨hne, hs'S⟩ := Finset.mem_erase.mp hs'_erase
      exact hne (hmin s' hs'S hreach)

/-- **Matroid–DAG Sink-Injection Lemma**: let `D` be an acyclic digraph on a finite vertex type
`V` and `M` a matroid on `V` such that every non-sink vertex `u` belongs to `M.closure
(D.outNeighborSet u)`. Then for every finite `M`-independent set `S : Finset V`, there exists an
injective map `ψ : S → V` sending each `u ∈ S` to a sink of `D` reachable from `u`. -/
theorem IsAcyclic.exists_inj_isSink_reachable_of_closure
    {V : Type*} [Finite V] {D : _root_.Digraph V} {M : Matroid V}
    (hacyc : D.IsAcyclic)
    (hspan : ∀ u : V, ¬ D.IsSink u → u ∈ M.closure (D.outNeighborSet u))
    {S : Finset V} (hS : M.Indep (S : Set V)) :
    ∃ ψ : S → V, Function.Injective ψ ∧
      ∀ u : S, D.IsSink (ψ u) ∧ ReflTransGen D.Adj u.1 (ψ u) := by
  classical
  let _ := Fintype.ofFinite V
  suffices h : ∀ (w : ℕ) (S : Finset V), reachWidth D S = w → M.Indep (S : Set V) →
      ∃ ψ : S → V, Function.Injective ψ ∧
        ∀ u : S, D.IsSink (ψ u) ∧ ReflTransGen D.Adj u.1 (ψ u) from
    h (reachWidth D S) S rfl hS
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro S hw hS
    rcases Nat.eq_zero_or_pos w with rfl | hwpos
    · have hsinks := reachWidth_eq_zero_iff_forall_isSink.mp hw
      exact ⟨Subtype.val, Subtype.val_injective, fun u ↦ ⟨hsinks u.1 u.2, .refl⟩⟩
    · have hne : ∃ u ∈ S, ¬ D.IsSink u :=
        reachWidth_pos_iff_exists_not_isSink.mp (hw ▸ hwpos)
      obtain ⟨u, huS, huns, hmin⟩ :=
        IsAcyclic.exists_minimal_not_isSink_mem hacyc hne
      obtain ⟨v, huv, hv_not_S, hS'_ind⟩ :=
        exists_outNeighbor_indep_insert_erase hacyc hS huS (hspan u huns)
      let S' : Finset V := insert v (S.erase u)
      have hlt : reachWidth D S' < w :=
        hw ▸ IsAcyclic.reachWidth_insert_erase_lt hacyc huS huv hmin
      obtain ⟨ψ', hψ'_inj, hψ'_prop⟩ := ih (reachWidth D S') hlt S' rfl hS'_ind
      let ψ : S → V := fun x ↦
        if hx : x.1 = u then ψ' ⟨v, Finset.mem_insert_self v (S.erase u)⟩
        else ψ' ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx, x.2⟩)⟩
      refine ⟨ψ, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
      · dsimp only [ψ] at hxy
        split_ifs at hxy with hx hy hy
        · exact Subtype.ext (hx.trans hy.symm)
        · have hvy : v = y.1 := congrArg (Subtype.val : S' → V) (hψ'_inj hxy)
          exact absurd (hvy ▸ y.2) hv_not_S
        · have hxv : x.1 = v := congrArg (Subtype.val : S' → V) (hψ'_inj hxy)
          exact absurd (hxv.symm ▸ x.2) hv_not_S
        · exact Subtype.ext (congrArg (Subtype.val : S' → V) (hψ'_inj hxy))
      · dsimp only [ψ]
        split_ifs with hx
        · obtain ⟨hsink, hreach⟩ := hψ'_prop ⟨v, Finset.mem_insert_self v (S.erase u)⟩
          exact ⟨hsink, by rw [hx]; exact ReflTransGen.head huv hreach⟩
        · exact hψ'_prop ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx, x.2⟩)⟩

end SinkInjection

section Witnesses

/-- Positive non-vacuity check on `Fin 3`: in the uniform matroid `Matroid.unif 2 3` and the
acyclic out-star `0 → 1, 0 → 2`, the independent set `S = {0, 1}` has positive reachable-arc
width, satisfies the closure hypothesis at every non-sink, and admits the explicit injective
reachable-sink assignment `0 ↦ 2, 1 ↦ 1`. -/
example :
    ∃ (D : _root_.Digraph (Fin 3)) (S : Finset (Fin 3)) (ψ : S → Fin 3),
      D.IsAcyclic ∧
      (∀ u : Fin 3, ¬ D.IsSink u →
        u ∈ (Matroid.unif 2 3).closure (D.outNeighborSet u)) ∧
      (Matroid.unif 2 3).Indep (S : Set (Fin 3)) ∧
      0 < reachWidth D S ∧
      Function.Injective ψ ∧
      ∀ u : S, D.IsSink (ψ u) ∧ ReflTransGen D.Adj u.1 (ψ u) := by
  let D : _root_.Digraph (Fin 3) := ⟨fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2)⟩
  let S : Finset (Fin 3) := {0, 1}
  let ψ : S → Fin 3 := fun x ↦ if x.1 = 0 then 2 else 1
  have hacyc : D.IsAcyclic :=
    isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, by
      intro u v huv
      rcases huv with ⟨rfl, rfl | rfl⟩ <;> decide⟩
  have hsink1 : D.IsSink 1 := fun _ h ↦ Fin.zero_ne_one h.1.symm
  have hsink2 : D.IsSink 2 := fun _ h ↦ by cases h.1
  have hspan : ∀ u : Fin 3, ¬ D.IsSink u →
      u ∈ (Matroid.unif 2 3).closure (D.outNeighborSet u) := by
    intro u hu
    have hu0 : u = 0 := by
      fin_cases u
      · rfl
      · exact (hu hsink1).elim
      · exact (hu hsink2).elim
    subst hu0
    have hout : D.outNeighborSet 0 = ({1, 2} : Set (Fin 3)) := by
      ext w
      simp [mem_outNeighborSet_iff, D]
    have hbase : (Matroid.unif 2 3).IsBase ({1, 2} : Set (Fin 3)) :=
      (Matroid.unif_isBase_iff (by decide)).mpr (Set.encard_pair (by decide))
    rw [hout, hbase.closure_eq, Matroid.unif_ground]
    exact Set.mem_univ 0
  have hS : (Matroid.unif 2 3).Indep (S : Set (Fin 3)) := by
    rw [Matroid.unif_indep_iff]
    simpa [S] using (Set.encard_pair (by decide : (0 : Fin 3) ≠ 1)).le
  have hwpos : 0 < reachWidth D S := by
    rw [reachWidth_pos_iff_exists_not_isSink]
    exact ⟨0, by simp [S], fun hs ↦ hs.not_adj 1 ⟨rfl, .inl rfl⟩⟩
  refine ⟨D, S, ψ, hacyc, hspan, hS, hwpos, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
    · exact Subtype.ext (hx.trans hy.symm)
    · simp only [ψ, hx, hy, ite_true, ite_false] at hxy
      exact absurd hxy (by decide)
    · simp only [ψ, hx, hy, ite_true, ite_false] at hxy
      exact absurd hxy (by decide)
    · simp only [ψ, hx, hy, ite_false] at hxy
      have hxmem : x.1 ∈ ({0, 1} : Finset (Fin 3)) := x.2
      have hymem : y.1 ∈ ({0, 1} : Finset (Fin 3)) := y.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem hymem
      exact Subtype.ext ((hxmem.resolve_left hx).trans (hymem.resolve_left hy).symm)
  · by_cases hx : x.1 = 0
    · simp only [ψ, hx, ite_true]
      exact ⟨hsink2, ReflTransGen.single ⟨rfl, .inr rfl⟩⟩
    · simp only [ψ, hx, ite_false]
      have hxmem : x.1 ∈ ({0, 1} : Finset (Fin 3)) := x.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
      exact ⟨hsink1, (hxmem.resolve_left hx) ▸ .refl⟩

/-- Negative sharpness check on `Fin 3` showing that acyclicity (`hacyc`) is indispensable:
on the directed 3-cycle `0 → 1 → 2 → 0` with `Matroid.unif 1 3`, every vertex satisfies the
out-neighborhood closure condition and `{0}` is independent, yet the digraph is not acyclic, has
no sinks, and admits no sink-valued map from `{0}`. -/
example :
    ∃ (D : _root_.Digraph (Fin 3)) (S : Finset (Fin 3)),
      ¬ D.IsAcyclic ∧
      (∀ u : Fin 3, ¬ D.IsSink u →
        u ∈ (Matroid.unif 1 3).closure (D.outNeighborSet u)) ∧
      (Matroid.unif 1 3).Indep (S : Set (Fin 3)) ∧
      S.Nonempty ∧
      (∀ v : Fin 3, ¬ D.IsSink v) ∧
      ¬ ∃ ψ : S → Fin 3, Function.Injective ψ ∧
        ∀ u : S, D.IsSink (ψ u) ∧ ReflTransGen D.Adj u.1 (ψ u) := by
  let D : _root_.Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  let S : Finset (Fin 3) := {0}
  have hnot_acyc : ¬ D.IsAcyclic := by
    intro h
    have h01 : D.Adj 0 1 := rfl
    have h12 : D.Adj 1 2 := rfl
    have h20 : D.Adj 2 0 := rfl
    exact h.not_transGen_self 0 (((TransGen.single h01).tail h12).tail h20)
  have hspan : ∀ u : Fin 3, ¬ D.IsSink u →
      u ∈ (Matroid.unif 1 3).closure (D.outNeighborSet u) := by
    intro u _
    have hout : D.outNeighborSet u = ({u + 1} : Set (Fin 3)) := by
      ext w
      simp [mem_outNeighborSet_iff, D]
    have hbase : (Matroid.unif 1 3).IsBase ({u + 1} : Set (Fin 3)) :=
      (Matroid.unif_isBase_iff (by decide)).mpr (Set.encard_singleton (u + 1))
    rw [hout, hbase.closure_eq, Matroid.unif_ground]
    exact Set.mem_univ u
  have hS : (Matroid.unif 1 3).Indep (S : Set (Fin 3)) := by
    rw [Matroid.unif_indep_iff]
    simp [S]
  have hno_sink : ∀ v : Fin 3, ¬ D.IsSink v := fun v hv ↦ hv.not_adj (v + 1) rfl
  refine ⟨D, S, hnot_acyc, hspan, hS, ⟨0, Finset.mem_singleton_self 0⟩, hno_sink, ?_⟩
  rintro ⟨ψ, -, hψ⟩
  exact hno_sink (ψ ⟨0, Finset.mem_singleton_self 0⟩)
    (hψ ⟨0, Finset.mem_singleton_self 0⟩).1

/-- Negative sharpness check on `Fin 3` showing that the out-neighborhood closure hypothesis
(`hspan`) is indispensable: on the acyclic path `0 → 1 → 2` with `Matroid.unif 2 3`, the set
`S = {0, 1}` is independent, yet `0 ∉ (Matroid.unif 2 3).closure (D.outNeighborSet 0)` and no
injective sink-valued map from `S` exists since `2` is the unique sink. -/
example :
    ∃ (D : _root_.Digraph (Fin 3)) (S : Finset (Fin 3)),
      D.IsAcyclic ∧
      ¬ (∀ u : Fin 3, ¬ D.IsSink u →
        u ∈ (Matroid.unif 2 3).closure (D.outNeighborSet u)) ∧
      (Matroid.unif 2 3).Indep (S : Set (Fin 3)) ∧
      ¬ ∃ ψ : S → Fin 3, Function.Injective ψ ∧
        ∀ u : S, D.IsSink (ψ u) ∧ ReflTransGen D.Adj u.1 (ψ u) := by
  let D : _root_.Digraph (Fin 3) := ⟨fun u v ↦ u.1 + 1 = v.1⟩
  let S : Finset (Fin 3) := {0, 1}
  have hacyc : D.IsAcyclic :=
    isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun _ _ h ↦ Fin.lt_def.mpr (by omega)⟩
  have hnot_span : ¬ ∀ u : Fin 3, ¬ D.IsSink u →
      u ∈ (Matroid.unif 2 3).closure (D.outNeighborSet u) := by
    intro h
    have hns0 : ¬ D.IsSink 0 := fun hs ↦ hs.not_adj 1 rfl
    have h0cl := h 0 hns0
    have hout0 : D.outNeighborSet 0 = ({1} : Set (Fin 3)) := by
      ext w
      simp only [mem_outNeighborSet_iff, Set.mem_singleton_iff, D]
      fin_cases w <;> decide
    rw [hout0] at h0cl
    have hI1 : (Matroid.unif 2 3).Indep ({1} : Set (Fin 3)) := by
      rw [Matroid.unif_indep_iff, Set.encard_singleton]
      exact one_le_two
    have hI01 : (Matroid.unif 2 3).Indep (insert 0 ({1} : Set (Fin 3))) := by
      rw [Matroid.unif_indep_iff]
      exact (Set.encard_pair (by decide : (0 : Fin 3) ≠ 1)).le
    exact ((hI1.notMem_closure_iff_of_notMem (by simp) (by simp)).mpr hI01) h0cl
  have hS : (Matroid.unif 2 3).Indep (S : Set (Fin 3)) := by
    rw [Matroid.unif_indep_iff]
    simpa [S] using (Set.encard_pair (by decide : (0 : Fin 3) ≠ 1)).le
  refine ⟨D, S, hacyc, hnot_span, hS, ?_⟩
  rintro ⟨ψ, hψ_inj, hψ⟩
  have hsink_eq_two : ∀ v : Fin 3, D.IsSink v → v = 2 := by
    intro v hv
    fin_cases v
    · exact absurd (hv.not_adj 1 rfl) not_false
    · exact absurd (hv.not_adj 2 rfl) not_false
    · rfl
  have h0_eq : ψ ⟨0, by simp [S]⟩ = 2 := hsink_eq_two _ (hψ ⟨0, by simp [S]⟩).1
  have h1_eq : ψ ⟨1, by simp [S]⟩ = 2 := hsink_eq_two _ (hψ ⟨1, by simp [S]⟩).1
  have heq := hψ_inj (h0_eq.trans h1_eq.symm)
  exact absurd (congrArg Subtype.val heq) (by decide)

end Witnesses

end PaperLib.Digraph
