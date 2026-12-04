module

public import PaperLib.Geometry.Polygon.EarClipping
public import PaperLib.Probability.StatisticalMechanics.KacWard.Basic

/-!
# Planar Cycle Turning-Angle Sum and Simple-Cycle Kac–Ward Sign Identity

Planar polygon geometry and simple-cycle sign calculus for the Kac–Ward determinant formula. Given
a straight-line planar embedding `z : V → ℂ` of a finite simple graph `G`, we define canonical
edge-paired and vertex-grouped angle-sorted dart enumerations (`SimpleGraph.kacWardEdgeEquiv` and
`SimpleGraph.kacWardVertexEquiv`) and the reordering permutation `SimpleGraph.kacWardReorderPerm`,
associate to any simple cycle `c` in `G` its embedded simple polygon `SimpleGraph.Walk.toPolygon`,
prove that the total turning angle along `c` equals `± 2π` via
`Polygon.IsPositivelyOriented.sum_interiorAngle_eq`, and deduce that `kacWardSign` equals `1` on
every simple cycle.

## Main declarations

* `SimpleGraph.SubgraphDart`, `SimpleGraph.negHalfDart`, `SimpleGraph.subgraphDartProdEquiv`,
  `SimpleGraph.subgraphDartProdEquiv_apply_val`, `SimpleGraph.kacWardEdgeEquiv`,
  `SimpleGraph.kacWardEdgeEquiv_def`, `SimpleGraph.kacWardEdgeEquiv_pair_symm`,
  `SimpleGraph.not_pos_dartAngle_kacWardEdgeEquiv_even`,
  `SimpleGraph.kacWardEdgeEquiv_eq_symm_iff`: canonical edge-paired enumeration
  `Fin (2 * |ω|) ≃ {d : G.Dart // d.edge ∈ ω}` for any edge subset `ω ⊆ G.edgeFinset`.
* `SimpleGraph.kacWardDartKey`, `SimpleGraph.kacWardDartKey_def`,
  `SimpleGraph.kacWardDartKey_lt_iff`, `SimpleGraph.kacWardVertexEquiv`,
  `SimpleGraph.kacWardVertexEquiv_strictMono`, `SimpleGraph.kacWardVertexEquiv_lt_iff_dartAngle_lt`,
  `SimpleGraph.kacWardReorderPerm`, `SimpleGraph.kacWardReorderPerm_def`: canonical vertex-grouped
  angle-sorted enumeration and the reordering permutation from vertex order to edge order.
* `SimpleGraph.Walk.toPolygon`, `SimpleGraph.Walk.toPolygon_def`, `SimpleGraph.Walk.IsCycle.dartAt`,
  `SimpleGraph.Walk.IsCycle.isSimple_toPolygon`, `SimpleGraph.Walk.IsCycle.sum_turningAngle_eq`:
  embedded simple polygon of a simple cycle and total turning angle `± 2π`.
* `SimpleGraph.kacWardSign`, `SimpleGraph.kacWardSign_def`, `SimpleGraph.kacWardSign_empty`,
  `SimpleGraph.kacWardSign_cycle_eq_one`:
  `Equiv.Perm.sign (kacWardReorderPerm G hz hω) * (-1) ^ ω.card = 1` for every simple cycle.
-/

@[expose] public section

open scoped Real

namespace SimpleGraph

/-! ### Section 1: Edge-paired and vertex-sorted dart enumerations -/

section NegHalfDart

variable {V : Type*}

/-- Given a straight-line planar embedding `z` and an edge `e ∈ G.edgeSet`, the unique dart of `e`
with `dartAngle z d ≤ 0` (so that `kacWardSkewMatrix G z x d d.symm = 1`). -/
noncomputable def negHalfDart {G : SimpleGraph V} (z : V → ℂ) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : G.Dart :=
  let d : G.Dart := Classical.choose (show ∃ d : G.Dart, d.edge = e by
    induction e using Sym2.ind with | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩)
  if 0 < dartAngle z d then d.symm else d

/-- `negHalfDart` has underlying edge `e`. -/
theorem negHalfDart_edge {G : SimpleGraph V} (z : V → ℂ) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (negHalfDart z he).edge = e := by
  dsimp only [negHalfDart]
  have hspec := Classical.choose_spec (show ∃ d : G.Dart, d.edge = e by
    induction e using Sym2.ind with | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩)
  split_ifs <;> simp [hspec]

/-- `negHalfDart` satisfies `¬ 0 < dartAngle z (negHalfDart z he)`. -/
theorem not_pos_dartAngle_negHalfDart {G : SimpleGraph V} {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ¬ 0 < dartAngle z (negHalfDart z he) := by
  dsimp only [negHalfDart]
  set d := Classical.choose (show ∃ d : G.Dart, d.edge = e by
    induction e using Sym2.ind with | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩)
  split_ifs with h
  · exact (dartAngle_symm_pos_iff (hz.dart_snd_ne_fst d)).not.mpr (not_not.mpr h)
  · exact h

/-- `negHalfDart` is the unique dart of `e` with nonpositive `dartAngle`. -/
theorem eq_negHalfDart_of_not_pos {G : SimpleGraph V} {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {e : Sym2 V} (he : e ∈ G.edgeSet)
    {d : G.Dart} (hde : d.edge = e) (hd : ¬ 0 < dartAngle z d) :
    d = negHalfDart z he := by
  have hiff := dartAngle_symm_pos_iff (hz.dart_snd_ne_fst (negHalfDart z he))
  have hnot := not_pos_dartAngle_negHalfDart hz he
  rcases (dart_edge_eq_iff d (negHalfDart z he)).mp (hde.trans (negHalfDart_edge z he).symm) with
    rfl | rfl
  · rfl
  · exact absurd (hiff.mpr hnot) hd

end NegHalfDart

section DartEnumerations

variable {V : Type*} [Fintype V]

/-- The subtype of darts of `G` whose underlying edge lies in `ω`. -/
abbrev SubgraphDart (G : SimpleGraph V) (ω : Finset (Sym2 V)) : Type _ :=
  {d : G.Dart // d.edge ∈ ω}

/-- Product bijection `Fin ω.card × Fin 2 ≃ SubgraphDart G ω` pairing each edge `e ∈ ω` with
`(negHalfDart, (negHalfDart).symm)`. -/
noncomputable def subgraphDartProdEquiv (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : V → ℂ} (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)}
    (hω : ω ⊆ G.edgeFinset) : Fin ω.card × Fin 2 ≃ SubgraphDart G ω :=
  let eEdge : Fin ω.card ≃ {e : Sym2 V // e ∈ ω} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe ω)).symm
  { toFun := fun p ↦
      let e := eEdge p.1
      let he : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp (hω e.2)
      if p.2 = 0 then ⟨negHalfDart z he, (negHalfDart_edge z he).symm ▸ e.2⟩
      else ⟨(negHalfDart z he).symm, by simp [negHalfDart_edge, e.2]⟩
    invFun := fun d ↦
      (eEdge.symm ⟨d.1.edge, d.2⟩, if 0 < dartAngle z d.1 then 1 else 0)
    left_inv := fun ⟨k, b⟩ ↦ by
      dsimp only
      set e := eEdge k
      have he : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp (hω e.2)
      have hnot := not_pos_dartAngle_negHalfDart hz he
      have hpos := (dartAngle_symm_pos_iff (hz.dart_snd_ne_fst (negHalfDart z he))).mpr hnot
      fin_cases b
      · have hsub : (⟨(negHalfDart z he).edge, (negHalfDart_edge z he).symm ▸ e.2⟩ :
            {x : Sym2 V // x ∈ ω}) = e := Subtype.ext (negHalfDart_edge z he)
        simp only [Fin.zero_eta, ↓reduceIte, hsub, hnot]
        exact Prod.ext (eEdge.symm_apply_apply k) rfl
      · have hsub : (⟨(negHalfDart z he).symm.edge, by simp [negHalfDart_edge, e.2]⟩ :
            {x : Sym2 V // x ∈ ω}) = e :=
          Subtype.ext ((Dart.edge_symm _).trans (negHalfDart_edge z he))
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.mk_one, h10, ↓reduceIte, hsub, hpos]
        exact Prod.ext (eEdge.symm_apply_apply k) rfl
    right_inv := fun ⟨d, hd⟩ ↦ by
      dsimp only
      set e' := eEdge (eEdge.symm ⟨d.edge, hd⟩)
      have he' : e'.1 = d.edge := congrArg Subtype.val (eEdge.apply_symm_apply ⟨d.edge, hd⟩)
      apply Subtype.ext
      by_cases hpos : 0 < dartAngle z d
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [hpos, ↓reduceIte, h10]
        have hsym_not : ¬ 0 < dartAngle z d.symm :=
          fun h ↦ (dartAngle_symm_pos_iff (hz.dart_snd_ne_fst d)).mp h hpos
        have hEq : d.symm = negHalfDart z (G.mem_edgeFinset.mp (hω e'.2)) :=
          eq_negHalfDart_of_not_pos hz (G.mem_edgeFinset.mp (hω e'.2))
            (by rw [Dart.edge_symm, he']) hsym_not
        rw [← hEq, Dart.symm_symm]
      · simp only [hpos, ↓reduceIte]
        exact (eq_negHalfDart_of_not_pos hz (G.mem_edgeFinset.mp (hω e'.2)) he'.symm hpos).symm }

/-- Explicit dart value of `SimpleGraph.subgraphDartProdEquiv`. -/
theorem subgraphDartProdEquiv_apply_val (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : V → ℂ} (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)}
    (hω : ω ⊆ G.edgeFinset) (k : Fin ω.card) (b : Fin 2) :
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe ω)).symm k
    let he : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp (hω e.2)
    (subgraphDartProdEquiv G hz hω (k, b)).1 =
      if b = 0 then negHalfDart z he else (negHalfDart z he).symm := by
  dsimp only [subgraphDartProdEquiv, Equiv.coe_fn_mk]
  split_ifs <;> rfl

private lemma finProdFinEquiv_symm_pair {m : ℕ} (k : Fin m) (b : Fin 2) :
    finProdFinEquiv.symm (finCongr (Nat.mul_comm 2 m) ⟨2 * k.1 + b.1, by omega⟩) = (k, b) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have h1 : (finProdFinEquiv (k, b)).1 = 2 * k.1 + b.1 := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]; omega
  exact h1.symm

/-- Canonical edge-paired enumeration `Fin (2 * ω.card) ≃ SubgraphDart G ω`, sending `(2k, 2k+1)`
to opposite darts `(d, d.symm)` of the `k`-th edge of `ω` with `¬ 0 < dartAngle z d`. -/
noncomputable def kacWardEdgeEquiv (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset) :
    Fin (2 * ω.card) ≃ SubgraphDart G ω :=
  ((finCongr (Nat.mul_comm 2 ω.card)).trans finProdFinEquiv.symm).trans
    (subgraphDartProdEquiv G hz hω)

/-- Definitional expansion of `SimpleGraph.kacWardEdgeEquiv`. -/
theorem kacWardEdgeEquiv_def (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset) :
    kacWardEdgeEquiv G hz hω =
      ((finCongr (Nat.mul_comm 2 ω.card)).trans finProdFinEquiv.symm).trans
        (subgraphDartProdEquiv G hz hω) := rfl

/-- The `(2k)`-th and `(2k+1)`-th darts under `kacWardEdgeEquiv` are reversals of each other. -/
theorem kacWardEdgeEquiv_pair_symm (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset)
    (k : Fin ω.card) :
    (kacWardEdgeEquiv G hz hω ⟨2 * k.1 + 1, by omega⟩).1 =
      (kacWardEdgeEquiv G hz hω ⟨2 * k.1, by omega⟩).1.symm := by
  have h0 := finProdFinEquiv_symm_pair k 0
  have h1 := finProdFinEquiv_symm_pair k 1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [kacWardEdgeEquiv_def, Equiv.trans_apply]
  have e0 : (⟨2 * k.1, by omega⟩ : Fin (2 * ω.card)) = ⟨2 * k.1 + (0 : Fin 2).1, by omega⟩ := rfl
  have e1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * ω.card)) = ⟨2 * k.1 + (1 : Fin 2).1, by omega⟩ :=
    rfl
  rw [e0, e1, h0, h1]
  simp [subgraphDartProdEquiv, h10]

/-- At each edge pair `(2k, 2k+1)`, the even-indexed dart has nonpositive `dartAngle`. -/
theorem not_pos_dartAngle_kacWardEdgeEquiv_even (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : V → ℂ} (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)}
    (hω : ω ⊆ G.edgeFinset) (k : Fin ω.card) :
    ¬ 0 < dartAngle z (kacWardEdgeEquiv G hz hω ⟨2 * k.1, by omega⟩).1 := by
  have h0 := finProdFinEquiv_symm_pair k 0
  simp only [kacWardEdgeEquiv_def, Equiv.trans_apply]
  rw [show (⟨2 * k.1, by omega⟩ : Fin (2 * ω.card)) = ⟨2 * k.1 + (0 : Fin 2).1, by omega⟩ from rfl,
    h0]
  simp only [subgraphDartProdEquiv, Equiv.coe_fn_mk, ↓reduceIte]
  exact not_pos_dartAngle_negHalfDart hz _

/-- For any `i, j : Fin (2 * ω.card)`, `e j = (e i).symm` iff `i` and `j` are the two halves of
the same edge pair `i / 2 = j / 2 ∧ i ≠ j`. -/
theorem kacWardEdgeEquiv_eq_symm_iff (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset)
    (i j : Fin (2 * ω.card)) :
    (kacWardEdgeEquiv G hz hω j).1 = (kacWardEdgeEquiv G hz hω i).1.symm ↔
      i.1 / 2 = j.1 / 2 ∧ i ≠ j := by
  set k : Fin ω.card := ⟨i.1 / 2, by omega⟩
  have hpair := kacWardEdgeEquiv_pair_symm G hz hω k
  have hi : i = ⟨2 * k.1, by omega⟩ ∨ i = ⟨2 * k.1 + 1, by omega⟩ := by
    by_cases hev : i.1 % 2 = 0
    · left; exact Fin.ext (show i.1 = 2 * (i.1 / 2) by omega)
    · right; exact Fin.ext (show i.1 = 2 * (i.1 / 2) + 1 by omega)
  constructor
  · intro h
    rcases hi with hi0 | hi1
    · have hjeq : (kacWardEdgeEquiv G hz hω j).1 =
          (kacWardEdgeEquiv G hz hω ⟨2 * k.1 + 1, by omega⟩).1 :=
        h.trans ((congrArg (fun idx ↦ (kacWardEdgeEquiv G hz hω idx).1.symm) hi0).trans hpair.symm)
      have hj : j = ⟨2 * k.1 + 1, by omega⟩ :=
        (kacWardEdgeEquiv G hz hω).injective (Subtype.ext hjeq)
      refine ⟨by rw [hj]; change i.1 / 2 = (2 * (i.1 / 2) + 1) / 2; omega, fun heq ↦ ?_⟩
      have h1 := congrArg Fin.val hi0; have h2 := congrArg Fin.val (heq.trans hj)
      dsimp only [k] at h1 h2; omega
    · have hjeq : (kacWardEdgeEquiv G hz hω j).1 =
          (kacWardEdgeEquiv G hz hω ⟨2 * k.1, by omega⟩).1 :=
        h.trans ((congrArg (fun idx ↦ (kacWardEdgeEquiv G hz hω idx).1.symm) hi1).trans
          (by rw [hpair, Dart.symm_symm]))
      have hj : j = ⟨2 * k.1, by omega⟩ :=
        (kacWardEdgeEquiv G hz hω).injective (Subtype.ext hjeq)
      refine ⟨by rw [hj]; change i.1 / 2 = (2 * (i.1 / 2)) / 2; omega, fun heq ↦ ?_⟩
      have h1 := congrArg Fin.val hi1; have h2 := congrArg Fin.val (heq.trans hj)
      dsimp only [k] at h1 h2; omega
  · rintro ⟨hdiv, hne⟩
    have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    rcases hi with hi0 | hi1
    · have hival := congrArg Fin.val hi0; dsimp only [k] at hival
      have hj : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (show j.1 = 2 * (i.1 / 2) + 1 by omega)
      rw [hi0, hj]; exact hpair
    · have hival := congrArg Fin.val hi1; dsimp only [k] at hival
      have hj : j = ⟨2 * k.1, by omega⟩ := Fin.ext (show j.1 = 2 * (i.1 / 2) by omega)
      rw [hi1, hj, hpair, Dart.symm_symm]

/-- For a fixed linear order on `V` (chosen via `Fintype.equivFin V`), the vertex-grouped linear
order on `G.Dart` compares `d.fst` first and then `dartAngle z d`. -/
noncomputable def kacWardDartKey (G : SimpleGraph V) (z : V → ℂ) (d : G.Dart) :
    Fin (Fintype.card V) ×ₗ ℝ :=
  toLex (Fintype.equivFin V d.fst, dartAngle z d)

/-- Definitional expansion of `SimpleGraph.kacWardDartKey`. -/
theorem kacWardDartKey_def (G : SimpleGraph V) (z : V → ℂ) (d : G.Dart) :
    kacWardDartKey G z d = toLex (Fintype.equivFin V d.fst, dartAngle z d) := rfl

/-- Lexicographic comparison criterion for `SimpleGraph.kacWardDartKey`. -/
theorem kacWardDartKey_lt_iff (G : SimpleGraph V) (z : V → ℂ) (d₁ d₂ : G.Dart) :
    kacWardDartKey G z d₁ < kacWardDartKey G z d₂ ↔
      Fintype.equivFin V d₁.fst < Fintype.equivFin V d₂.fst ∨
      d₁.fst = d₂.fst ∧ dartAngle z d₁ < dartAngle z d₂ := by
  rw [kacWardDartKey_def, kacWardDartKey_def, Prod.Lex.lt_iff]
  simp [(Fintype.equivFin V).injective.eq_iff]

/-- `kacWardDartKey` is injective on `G.Dart` for any straight-line planar embedding. -/
theorem kacWardDartKey_injective (G : SimpleGraph V) {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) :
    Function.Injective (kacWardDartKey G z) := by
  intro d₁ d₂ h
  have h1 : Fintype.equivFin V d₁.fst = Fintype.equivFin V d₂.fst := congrArg (Prod.fst ∘ ofLex) h
  have h2 : dartAngle z d₁ = dartAngle z d₂ := congrArg (Prod.snd ∘ ofLex) h
  have hfst : d₁.fst = d₂.fst := (Fintype.equivFin V).injective h1
  by_contra hne
  exact hz.dartAngle_ne hfst hne h2

variable [DecidableEq V]

/-- The cardinality of `SubgraphDart G ω` equals `2 * ω.card`. -/
theorem card_subgraphDart (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset) :
    Fintype.card (SubgraphDart G ω) = 2 * ω.card :=
  (Fintype.card_congr (kacWardEdgeEquiv G hz hω)).symm.trans (Fintype.card_fin _)

/-- Canonical vertex-grouped angle-sorted enumeration `Fin (2 * ω.card) ≃ SubgraphDart G ω`,
uniquely characterized by strictly increasing `kacWardDartKey G z`. -/
noncomputable def kacWardVertexEquiv (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset) :
    Fin (2 * ω.card) ≃ SubgraphDart G ω :=
  let key : SubgraphDart G ω → Fin (Fintype.card V) ×ₗ ℝ := fun d ↦ kacWardDartKey G z d.1
  let S : Finset (Fin (Fintype.card V) ×ₗ ℝ) := Finset.univ.image key
  have hinj : Function.Injective key := fun _ _ h ↦ Subtype.ext (kacWardDartKey_injective G hz h)
  have hcard : S.card = 2 * ω.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_subgraphDart G hz hω]
  let e1 : Fin (2 * ω.card) ≃ S := (S.orderIsoOfFin hcard).toEquiv
  let e2 : SubgraphDart G ω ≃ S :=
    Equiv.ofBijective (fun d ↦ ⟨key d, Finset.mem_image_of_mem _ (Finset.mem_univ d)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨d, rfl⟩⟩
  e1.trans e2.symm

/-- `kacWardVertexEquiv` is strictly increasing with respect to `kacWardDartKey`. -/
theorem kacWardVertexEquiv_strictMono (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset) :
    StrictMono (fun i : Fin (2 * ω.card) ↦
      kacWardDartKey G z (kacWardVertexEquiv G hz hω i).1) := by
  intro i j hij
  dsimp only [kacWardVertexEquiv, Equiv.trans_apply]
  set key : SubgraphDart G ω → Fin (Fintype.card V) ×ₗ ℝ := fun d ↦ kacWardDartKey G z d.1
  set S : Finset (Fin (Fintype.card V) ×ₗ ℝ) := Finset.univ.image key
  have hinj : Function.Injective key := fun _ _ h ↦ Subtype.ext (kacWardDartKey_injective G hz h)
  have hcard : S.card = 2 * ω.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_subgraphDart G hz hω]
  let e2 : SubgraphDart G ω ≃ S :=
    Equiv.ofBijective (fun d ↦ ⟨key d, Finset.mem_image_of_mem _ (Finset.mem_univ d)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨d, rfl⟩⟩
  have heval : ∀ x : S, key (e2.symm x) = x.1 := fun x ↦
    congrArg Subtype.val (e2.apply_symm_apply x)
  change key (e2.symm _) < key (e2.symm _)
  rw [heval, heval]
  exact (S.orderIsoOfFin hcard).strictMono hij

/-- For two indices under `kacWardVertexEquiv` with the same initial vertex, `i < j` iff
`dartAngle z d_i < dartAngle z d_j`. -/
theorem kacWardVertexEquiv_lt_iff_dartAngle_lt (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset)
    {i j : Fin (2 * ω.card)}
    (hfst : (kacWardVertexEquiv G hz hω i).1.fst = (kacWardVertexEquiv G hz hω j).1.fst) :
    i < j ↔ dartAngle z (kacWardVertexEquiv G hz hω i).1 <
      dartAngle z (kacWardVertexEquiv G hz hω j).1 := by
  rw [← (kacWardVertexEquiv_strictMono G hz hω).lt_iff_lt, kacWardDartKey, kacWardDartKey,
    Prod.Lex.lt_iff]
  simp [hfst]

/-- The canonical reordering permutation of `Fin (2 * ω.card)` mapping vertex-grouped angle-sorted
order to edge-paired order: `e_edge (σ i) = e_vert i`. -/
noncomputable def kacWardReorderPerm (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset) :
    Equiv.Perm (Fin (2 * ω.card)) :=
  (kacWardVertexEquiv G hz hω).trans (kacWardEdgeEquiv G hz hω).symm

/-- Definitional expansion of `SimpleGraph.kacWardReorderPerm`. -/
theorem kacWardReorderPerm_def (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset) :
    kacWardReorderPerm G hz hω =
      (kacWardVertexEquiv G hz hω).trans (kacWardEdgeEquiv G hz hω).symm := rfl

@[simp]
theorem kacWardEdgeEquiv_kacWardReorderPerm (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset)
    (i : Fin (2 * ω.card)) :
    kacWardEdgeEquiv G hz hω (kacWardReorderPerm G hz hω i) = kacWardVertexEquiv G hz hω i := by
  simp [kacWardReorderPerm_def]

end DartEnumerations

/-! ### Section 2: Simple-cycle polygons and turning-angle sum -/

section CyclePolygon

variable {V : Type*}

/-- The embedded planar polygon `Polygon ℂ c.length` traced by the vertices of a closed walk `c`
under `z : V → ℂ`. -/
def Walk.toPolygon {G : SimpleGraph V} {u : V} (c : G.Walk u u) (z : V → ℂ) :
    Polygon ℂ c.length :=
  ⟨fun i ↦ z (c.getVert i.1)⟩

/-- Definitional expansion of `SimpleGraph.Walk.toPolygon`. -/
theorem Walk.toPolygon_def {G : SimpleGraph V} {u : V} (c : G.Walk u u) (z : V → ℂ) :
    c.toPolygon z = ⟨fun i ↦ z (c.getVert i.1)⟩ := rfl

@[simp, grind =]
theorem Walk.toPolygon_apply {G : SimpleGraph V} {u : V} (c : G.Walk u u) (z : V → ℂ)
    (i : Fin c.length) :
    c.toPolygon z i = z (c.getVert i.1) := rfl

private lemma finRotate_val_mod {n : ℕ} (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  by_cases h : i.1 + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hi : i = Fin.last m := Fin.ext (by have := i.2; simp; omega)
      rw [hi, finRotate_last]; simp

private lemma finRotate_getVert {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (i : Fin c.length) :
    c.getVert (finRotate c.length i).1 = c.getVert (i.1 + 1) := by
  rw [finRotate_val_mod]
  by_cases h : i.1 + 1 < c.length
  · rw [Nat.mod_eq_of_lt h]
  · have hi : i.1 + 1 = c.length := by omega
    rw [hi, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]

/-- The dart traversed at step `i : Fin c.length` of a closed walk `c`. -/
def Walk.IsCycle.dartAt {G : SimpleGraph V} {u : V} {c : G.Walk u u} (_hc : c.IsCycle)
    (i : Fin c.length) : G.Dart :=
  ⟨(c.getVert i.1, c.getVert (finRotate c.length i).1), by
    rw [finRotate_getVert i]; exact c.adj_getVert_succ i.2⟩

@[simp, grind =]
theorem Walk.IsCycle.dartAt_fst {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (i : Fin c.length) : (hc.dartAt i).fst = c.getVert i.1 := rfl

@[simp, grind =]
theorem Walk.IsCycle.dartAt_snd {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (i : Fin c.length) : (hc.dartAt i).snd = c.getVert (finRotate c.length i).1 := rfl

/-- The underlying edge of `hc.dartAt i` belongs to `c.edges`. -/
theorem Walk.IsCycle.dartAt_edge_mem_edges {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (i : Fin c.length) : (hc.dartAt i).edge ∈ c.edges := by
  have hmem : s(c.getVert i.1, c.getVert (i.1 + 1)) ∈ c.edges :=
    (Walk.mk_mem_edges_iff_exists c).mpr ⟨i.1, i.2, rfl⟩
  simpa only [← Dart.sym2Mk_fst_snd, Walk.IsCycle.dartAt_fst, Walk.IsCycle.dartAt_snd,
    finRotate_getVert i] using hmem

/-- The `i`-th edge of `c.toPolygon z` is the closed segment of `hc.dartAt i`. -/
theorem Walk.IsCycle.edgeSet_toPolygon_eq_segment {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (z : V → ℂ) (i : Fin c.length) :
    (c.toPolygon z).edgeSet ℝ i = segment ℝ (z (hc.dartAt i).fst) (z (hc.dartAt i).snd) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment]; rfl

/-- The vertices of a simple cycle are injective on `Fin c.length`. -/
theorem Walk.IsCycle.getVert_fin_injective {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : Function.Injective (fun i : Fin c.length ↦ c.getVert i.1) := by
  intro i j hij
  exact Fin.ext (hc.getVert_injOn' (show i.1 ≤ c.length - 1 by omega)
    (show j.1 ≤ c.length - 1 by omega) hij)

/-- The edges of `c` at distinct steps `i ≠ j` of a simple cycle are distinct. -/
theorem Walk.IsCycle.dartAt_edge_ne {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {i j : Fin c.length} (hij : i ≠ j) :
    (hc.dartAt i).edge ≠ (hc.dartAt j).edge := by
  intro h
  have h3 := hc.three_le_length
  have hinj := hc.getVert_fin_injective
  simp only [Walk.IsCycle.dartAt, Dart.edge_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hij (hinj h1)
  · have hfix : finRotate c.length (finRotate c.length j) = j := by
      rw [← hinj h1, hinj h2]
    have hval := congrArg Fin.val hfix
    rw [finRotate_val_mod, finRotate_val_mod, Nat.mod_add_mod, add_assoc] at hval
    have hjlt := j.2
    by_cases hlt : j.1 + 2 < c.length
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- The embedded polygon of a simple cycle in a straight-line planar embedding is a simple
polygon (`Polygon.IsSimple ℝ`). -/
theorem Walk.IsCycle.isSimple_toPolygon {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {z : V → ℂ} (hz : G.IsStraightLinePlanarEmbedding z) :
    (c.toPolygon z).IsSimple ℝ := by
  have hinj : Function.Injective (c.toPolygon z) := hz.1.comp hc.getVert_fin_injective
  refine ⟨fun i h ↦ (hc.dartAt i).adj.ne (congrArg (fun k : Fin c.length ↦ c.getVert k.1) (hinj h)),
    fun i j p hij hpi hpj ↦ ?_⟩
  rw [hc.edgeSet_toPolygon_eq_segment z i] at hpi
  rw [hc.edgeSet_toPolygon_eq_segment z j] at hpj
  have hseg : ∀ (a b x : ℂ), x ∈ segment ℝ a b → x ∈ openSegment ℝ a b ∨ x = a ∨ x = b := by
    rintro a b x ⟨s, t, hs, ht, hst, rfl⟩
    rcases hs.eq_or_lt with rfl | hs'
    · exact Or.inr (Or.inr (by simp [show t = 1 by linarith]))
    · rcases ht.eq_or_lt with rfl | ht'
      · exact Or.inr (Or.inl (by simp [show s = 1 by linarith]))
      · exact Or.inl ⟨s, t, hs', ht', hst, rfl⟩
  have hnot_end : ∀ (a b : ℂ), a ≠ b → a ∉ openSegment ℝ a b ∧ b ∉ openSegment ℝ a b := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · rintro ⟨s, t, _, ht, hst, heq⟩
      have : (t : ℂ) * (b - a) = 0 := by
        have hs : s = 1 - t := by linarith
        subst hs; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at heq
        linear_combination heq
      exact (mul_eq_zero.mp this).elim
        (Complex.ofReal_ne_zero.mpr ht.ne') (sub_ne_zero.mpr hab.symm)
    · rintro ⟨s, t, hs, _, hst, heq⟩
      have : (s : ℂ) * (a - b) = 0 := by
        have ht : t = 1 - s := by linarith
        subst ht; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at heq
        linear_combination heq
      exact (mul_eq_zero.mp this).elim
        (Complex.ofReal_ne_zero.mpr hs.ne') (sub_ne_zero.mpr hab)
  have hno_open : ∀ {k l : Fin c.length}, k ≠ l →
      ∀ {q : ℂ}, q ∈ openSegment ℝ (z (hc.dartAt k).fst) (z (hc.dartAt k).snd) →
        q ≠ z (hc.dartAt l).fst ∧ q ≠ z (hc.dartAt l).snd := by
    intro k l hkl q hq
    have hdk := (hc.dartAt k).adj
    have hne_end := (hz.dart_snd_ne_fst (hc.dartAt k)).symm
    constructor
    · intro hqf
      have h1 : (hc.dartAt l).fst ≠ (hc.dartAt k).fst := fun heq ↦
        hkl (hc.getVert_fin_injective heq).symm
      by_cases h2 : (hc.dartAt l).fst = (hc.dartAt k).snd
      · have hqend : q = z (hc.dartAt k).snd := hqf.trans (congrArg z h2)
        exact (hnot_end _ _ hne_end).2 (hqend ▸ hq)
      · exact hz.2.2 hdk h1 h2 (hqf ▸ hq)
    · intro hqs
      have h2 : (hc.dartAt l).snd ≠ (hc.dartAt k).snd := fun heq ↦
        hkl ((finRotate c.length).injective (hc.getVert_fin_injective heq)).symm
      by_cases h1 : (hc.dartAt l).snd = (hc.dartAt k).fst
      · have hqend : q = z (hc.dartAt k).fst := hqs.trans (congrArg z h1)
        exact (hnot_end _ _ hne_end).1 (hqend ▸ hq)
      · exact hz.2.2 hdk h1 h2 (hqs ▸ hq)
  rcases hseg _ _ _ hpi with hpi_o | hpi_a | hpi_b
  · rcases hseg _ _ _ hpj with hpj_o | hpj_a | hpj_b
    · exact (Set.disjoint_left.mp
        (hz.2.1 (hc.dartAt i).adj (hc.dartAt j).adj (hc.dartAt_edge_ne hij)) hpi_o hpj_o).elim
    · exact ((hno_open hij hpi_o).1 hpj_a).elim
    · exact ((hno_open hij hpi_o).2 hpj_b).elim
  · rcases hseg _ _ _ hpj with hpj_o | hpj_a | hpj_b
    · exact ((hno_open hij.symm hpj_o).1 hpi_a).elim
    · exact (hij (hinj (hpi_a.symm.trans hpj_a))).elim
    · exact Or.inr ⟨hinj (hpi_a.symm.trans hpj_b), hpi_a⟩
  · rcases hseg _ _ _ hpj with hpj_o | hpj_a | hpj_b
    · exact ((hno_open hij.symm hpj_o).2 hpi_b).elim
    · exact Or.inl ⟨(hinj (hpi_b.symm.trans hpj_a)).symm, hpj_a⟩
    · exact (hij ((finRotate c.length).injective (hinj (hpi_b.symm.trans hpj_b)))).elim

private lemma turningAngle_eq_pi_sub_interiorAngle {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {z : V → ℂ} (hz : G.IsStraightLinePlanarEmbedding z) (i : Fin c.length) :
    turningAngle z (hc.dartAt ((finRotate c.length).symm i)) (hc.dartAt i) =
      π - (c.toPolygon z).interiorAngle i := by
  set poly := c.toPolygon z
  have hsim := hc.isSimple_toPolygon hz
  have hout : z (hc.dartAt i).snd - z (hc.dartAt i).fst = poly.outVec i := by
    rw [Polygon.outVec_def]; rfl
  have hin : z (hc.dartAt ((finRotate c.length).symm i)).snd -
      z (hc.dartAt ((finRotate c.length).symm i)).fst = -poly.inVec i := by
    simp only [Walk.IsCycle.dartAt, Equiv.apply_symm_apply, Polygon.inVec_def, poly,
      Walk.toPolygon_apply]
    ring
  rw [turningAngle_def, hout, hin, Polygon.interiorAngle_def]
  set u₀ := poly.outVec i; set v₀ := poly.inVec i
  have hu₀ : u₀ ≠ 0 := hsim.outVec_ne_zero i
  have hv₀ : v₀ ≠ 0 := hsim.inVec_ne_zero i
  have hpos_ccw : 0 < Polygon.ccwAngle u₀ v₀ := hsim.ccwAngle_outVec_inVec_pos i
  have hlt_2pi : Polygon.ccwAngle u₀ v₀ < 2 * π := Polygon.ccwAngle_lt_two_pi u₀ v₀
  have hcoe : (Complex.arg (u₀ / -v₀) : Real.Angle) =
      ((π - Polygon.ccwAngle u₀ v₀ : ℝ) : Real.Angle) := by
    have h1 : (Complex.arg (u₀ / -v₀) : Real.Angle) = Complex.arg u₀ - (Complex.arg v₀ + π) := by
      rw [Complex.arg_div_coe_angle hu₀ (neg_ne_zero.mpr hv₀), Complex.arg_neg_coe_angle hv₀]
    have h2 : (Polygon.ccwAngle u₀ v₀ : Real.Angle) = Complex.arg v₀ - Complex.arg u₀ := by
      rw [Polygon.ccwAngle_def]
      split_ifs
      · exact Complex.arg_div_coe_angle hv₀ hu₀
      · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
        exact Complex.arg_div_coe_angle hv₀ hu₀
    rw [h1, Real.Angle.coe_sub, h2, sub_add_eq_sub_sub, Real.Angle.sub_coe_pi_eq_add_coe_pi]
    abel
  have htoReal : (Complex.arg (u₀ / -v₀) : Real.Angle).toReal = Complex.arg (u₀ / -v₀) :=
    Complex.arg_coe_angle_toReal_eq_arg _
  rw [← htoReal, hcoe]
  exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩

/-- **Total turning angle of a simple cycle**: in any straight-line planar embedding `z`, the sum
of turning angles along the consecutive darts of a simple cycle `c` equals `2π` or `-2π`. -/
theorem Walk.IsCycle.sum_turningAngle_eq {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {z : V → ℂ} (hz : G.IsStraightLinePlanarEmbedding z) :
    (∑ i : Fin c.length, turningAngle z (hc.dartAt i) (hc.dartAt (finRotate c.length i))) =
      2 * π ∨
    (∑ i : Fin c.length, turningAngle z (hc.dartAt i) (hc.dartAt (finRotate c.length i))) =
      -(2 * π) := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  have hsim := hc.isSimple_toPolygon hz
  have hreindex :
      (∑ i : Fin c.length, turningAngle z (hc.dartAt i) (hc.dartAt (finRotate c.length i))) =
        ∑ i : Fin c.length, (π - (c.toPolygon z).interiorAngle i) := by
    rw [← Equiv.sum_comp (finRotate c.length).symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [Equiv.apply_symm_apply] using turningAngle_eq_pi_sub_interiorAngle hc hz i
  rw [hreindex, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rcases hsim.isPositivelyOriented_or_reverse with hpos | hrev_pos
  · left; rw [hpos.sum_interiorAngle_eq]; ring
  · right
    have hsum_rev := hrev_pos.sum_interiorAngle_eq
    have hcomp : ∀ i : Fin c.length,
        (c.toPolygon z).interiorAngle i + (c.toPolygon z).reverse.interiorAngle (-i) = 2 * π := by
      intro i
      rw [Polygon.interiorAngle_def, Polygon.interiorAngle_def, Polygon.outVec_reverse,
        Polygon.inVec_reverse, neg_neg]
      exact Polygon.ccwAngle_add_symm (hsim.outVec_ne_zero i) (hsim.inVec_ne_zero i)
        (hsim.ccwAngle_outVec_inVec_pos i).ne'
    have hsum_add :
        (∑ i : Fin c.length, (c.toPolygon z).interiorAngle i) +
          (∑ i : Fin c.length, (c.toPolygon z).reverse.interiorAngle i) =
          (c.length : ℝ) * (2 * π) := by
      have hneg_sum :
          (∑ i : Fin c.length, (c.toPolygon z).reverse.interiorAngle i) =
            ∑ i : Fin c.length, (c.toPolygon z).reverse.interiorAngle (-i) :=
        (Equiv.sum_comp (Equiv.neg (Fin c.length)) _).symm
      rw [hneg_sum, ← Finset.sum_add_distrib]
      simp [hcomp]
    linarith

end CyclePolygon

/-! ### Section 3: Permutation sign helpers and Kac–Ward sign identity -/

section KacWardSign

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Kac–Ward sign of an edge subset `ω ⊆ G.edgeFinset`:
`sign(kacWardReorderPerm G hz hω) * (-1)^|ω|`. -/
noncomputable def kacWardSign (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset) : ℤˣ :=
  Equiv.Perm.sign (kacWardReorderPerm G hz hω) * (-1 : ℤˣ) ^ ω.card

/-- Definitional expansion of `SimpleGraph.kacWardSign`. -/
theorem kacWardSign_def (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset) :
    kacWardSign G hz hω =
      Equiv.Perm.sign (kacWardReorderPerm G hz hω) * (-1 : ℤˣ) ^ ω.card := rfl

/-- The Kac–Ward sign of the empty edge set is `1`. -/
theorem kacWardSign_empty (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) :
    kacWardSign G hz (Finset.empty_subset G.edgeFinset) = 1 := by
  rw [kacWardSign_def]
  have hperm : kacWardReorderPerm G hz (Finset.empty_subset G.edgeFinset) = 1 := by
    ext i; exact Fin.elim0 i
  rw [hperm, Equiv.Perm.sign_one, Finset.card_empty, pow_zero, mul_one]

/-- Permuting the blocks of an `m × 2` product is always an even permutation. -/
private lemma sign_prodCongr_left_fin2 {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (Equiv.prodCongr τ (Equiv.refl (Fin 2))) = 1 := by
  change Equiv.Perm.sign (Equiv.prodCongrLeft fun _ : Fin 2 ↦ τ) = 1
  rw [Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two, ← sq, Int.units_sq]

/-- The sign of any permutation `σ : Equiv.Perm (Fin n)` equals `(-1)` raised to its number of
inversions `{(i, j) | i < j ∧ σ j < σ i}`. -/
private lemma sign_eq_neg_one_pow_inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  have haux : Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul τ x y hxy ih =>
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, ih, Equiv.Perm.signAux_mul,
        Equiv.Perm.signAux_swap hxy]
  rw [haux, Equiv.Perm.signAux]
  have hprod :
      (∏ x ∈ Equiv.Perm.finPairsLT n, if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1) =
        ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          if σ p.2 < σ p.1 then (-1 : ℤˣ) else 1 := by
    refine Finset.prod_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Equiv.Perm.mem_finPairsLT.mp hx⟩
    · intro x₁ _ x₂ _ h
      exact Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h))
    · intro ⟨a, b⟩ hab
      rw [Finset.mem_filter] at hab
      exact ⟨⟨b, a⟩, Equiv.Perm.mem_finPairsLT.mpr hab.2, rfl⟩
    · intro ⟨a, b⟩ hab
      have hlt : b < a := Equiv.Perm.mem_finPairsLT.mp hab
      have hne : σ a ≠ σ b := fun h ↦ hlt.ne' (σ.injective h)
      have hiff : σ a ≤ σ b ↔ σ a < σ b := ⟨fun h ↦ lt_of_le_of_ne h hne, le_of_lt⟩
      exact if_congr hiff rfl rfl
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not _ (fun p : Fin n × Fin n ↦ σ p.2 < σ p.1)]
  have h1 : (∏ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).filter
      (fun p ↦ σ p.2 < σ p.1), if σ p.2 < σ p.1 then (-1 : ℤˣ) else 1) =
      (-1 : ℤˣ) ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
    rw [Finset.filter_filter]
    calc
      _ = ∏ _p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1),
            (-1 : ℤˣ) := Finset.prod_congr rfl fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).2.2
      _ = _ := by rw [Finset.prod_const]
  have h2 : (∏ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).filter
      (fun p ↦ ¬ σ p.2 < σ p.1), if σ p.2 < σ p.1 then (-1 : ℤˣ) else 1) = 1 :=
    Finset.prod_eq_one fun p hp ↦ ite_eq_right (Finset.mem_filter.mp hp).2
  rw [h1, h2, mul_one]

/-- The Kac–Ward sign of a simple cycle `c` equals `1`:
`kacWardSign G hz c.edges.toFinset = 1`. -/
theorem kacWardSign_cycle_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    kacWardSign G hz (show c.edges.toFinset ⊆ G.edgeFinset from fun _ he ↦
      G.mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he))) = 1 := by
  set ω : Finset (Sym2 V) := c.edges.toFinset
  have hω : ω ⊆ G.edgeFinset := fun _ he ↦
    G.mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hcard : ω.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  have hmem_dart : ∀ k : Fin c.length, (hc.dartAt k).edge ∈ ω := by
    intro k
    rw [List.mem_toFinset]
    have hmem : s(c.getVert k.1, c.getVert (k.1 + 1)) ∈ c.edges :=
      (Walk.mk_mem_edges_iff_exists c).mpr ⟨k.1, k.2, rfl⟩
    simpa only [Walk.IsCycle.dartAt, Dart.edge_mk, finRotate_getVert k] using hmem
  let eCycFun : Fin c.length × Fin 2 → SubgraphDart G ω := fun p ↦
    if p.2 = 0 then ⟨hc.dartAt p.1, hmem_dart p.1⟩
    else ⟨(hc.dartAt p.1).symm, by simpa using hmem_dart p.1⟩
  have heCycInj : Function.Injective eCycFun := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h
    have hval := congrArg Subtype.val h
    have hedge : (hc.dartAt k₁).edge = (hc.dartAt k₂).edge := by
      have h1 : (eCycFun (k₁, b₁)).1.edge = (hc.dartAt k₁).edge := by
        fin_cases b₁ <;> simp [eCycFun]
      have h2 : (eCycFun (k₂, b₂)).1.edge = (hc.dartAt k₂).edge := by
        fin_cases b₂ <;> simp [eCycFun]
      rw [← h1, ← h2, hval]
    have hk : k₁ = k₂ := by_contra fun hne ↦ hc.dartAt_edge_ne hne hedge
    subst hk
    fin_cases b₁ <;> fin_cases b₂
    · rfl
    · exact absurd hval (hc.dartAt k₁).symm_ne.symm
    · exact absurd hval (hc.dartAt k₁).symm_ne
    · rfl
  have hcard_eq : Fintype.card (Fin c.length × Fin 2) = Fintype.card (SubgraphDart G ω) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_subgraphDart G hz hω, hcard]
    ring
  let eCyc : Fin c.length × Fin 2 ≃ SubgraphDart G ω :=
    Equiv.ofBijective eCycFun ((Fintype.bijective_iff_injective_and_card eCycFun).mpr
      ⟨heCycInj, hcard_eq⟩)
  let dPrev : Fin c.length → G.Dart := fun k ↦ (hc.dartAt ((finRotate c.length).symm k)).symm
  have hdPrev_fst : ∀ k : Fin c.length, (dPrev k).fst = (hc.dartAt k).fst := fun k ↦ by
    simp [dPrev, Walk.IsCycle.dartAt]
  have hdPrev_ne : ∀ k : Fin c.length, dPrev k ≠ hc.dartAt k := fun k h ↦ by
    have hrot := congrArg Dart.edge h
    simp only [dPrev, Dart.edge_symm] at hrot
    have hk : (finRotate c.length).symm k ≠ k := fun heq ↦
      (hc.dartAt k).fst_ne_snd (by
        simp [Walk.IsCycle.dartAt, ((finRotate c.length).symm_apply_eq.mp heq).symm])
    exact hc.dartAt_edge_ne hk hrot
  let shiftPerm : Equiv.Perm (Fin c.length × Fin 2) :=
    { toFun := fun p ↦ if p.2 = 0 then ((finRotate c.length).symm p.1, 1) else (p.1, 0)
      invFun := fun p ↦ if p.2 = 0 then (p.1, 1) else (finRotate c.length p.1, 0)
      left_inv := fun ⟨k, b⟩ ↦ by fin_cases b <;> simp
      right_inv := fun ⟨k, b⟩ ↦ by fin_cases b <;> simp }
  have hshift_sign : Equiv.Perm.sign shiftPerm = (-1 : ℤˣ) := by
    let sw : Equiv.Perm (Fin c.length × Fin 2) :=
      Equiv.prodCongrRight fun _ : Fin c.length ↦ Equiv.swap (0 : Fin 2) 1
    let rot : Equiv.Perm (Fin c.length × Fin 2) :=
      Equiv.prodCongrLeft fun b : Fin 2 ↦ if b = 1 then (finRotate c.length).symm else 1
    have hfac : shiftPerm = sw.trans rot := by
      ext ⟨k, b⟩ <;> fin_cases b <;> simp [shiftPerm, sw, rot]
    rw [hfac]
    change Equiv.Perm.sign (rot * sw) = (-1 : ℤˣ)
    rw [map_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h01, ↓reduceIte, Equiv.Perm.sign_one, one_mul, Equiv.Perm.sign_symm,
      sign_finRotate, Equiv.Perm.sign_swap h01, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← pow_add, show c.length - 1 + c.length = 2 * (c.length - 1) + 1 by omega,
      pow_succ, pow_mul, Int.units_sq, one_pow, one_mul]
  let swapV : Fin c.length → Bool := fun k ↦
    decide (dartAngle z (hc.dartAt k) < dartAngle z (dPrev k))
  let vtxFlip : Equiv.Perm (Fin c.length × Fin 2) :=
    Equiv.prodCongrRight fun k ↦ if swapV k then Equiv.swap (0 : Fin 2) 1 else Equiv.refl _
  let eVtxSorted : Fin c.length × Fin 2 ≃ SubgraphDart G ω :=
    (vtxFlip.trans shiftPerm).trans eCyc
  let swapE : Fin c.length → Bool := fun k ↦ decide (0 < dartAngle z (hc.dartAt k))
  let edgeFlip : Equiv.Perm (Fin c.length × Fin 2) :=
    Equiv.prodCongrRight fun k ↦ if swapE k then Equiv.swap (0 : Fin 2) 1 else Equiv.refl _
  let φ : Fin (2 * ω.card) ≃ Fin c.length × Fin 2 :=
    (finCongr (show 2 * ω.card = c.length * 2 by rw [hcard]; ring)).trans finProdFinEquiv.symm
  let vKey : Fin c.length → Fin (Fintype.card V) := fun k ↦ Fintype.equivFin V (c.getVert k.1)
  have hvKey_inj : Function.Injective vKey :=
    (Fintype.equivFin V).injective.comp hc.getVert_fin_injective
  let Sv : Finset (Fin (Fintype.card V)) := Finset.univ.image vKey
  have hSv_card : Sv.card = c.length := by
    rw [Finset.card_image_of_injective _ hvKey_inj, Finset.card_univ, Fintype.card_fin]
  let πV : Equiv.Perm (Fin c.length) :=
    (Sv.orderIsoOfFin hSv_card).toEquiv.trans
      (Equiv.ofBijective (fun k ↦ ⟨vKey k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
        ⟨fun _ _ h ↦ hvKey_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨k, rfl⟩⟩).symm
  have hπV_mono : StrictMono (fun k : Fin c.length ↦ vKey (πV k)) := by
    intro a b hab
    set e2 : Fin c.length ≃ Sv :=
      Equiv.ofBijective (fun k ↦ ⟨vKey k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
        ⟨fun _ _ h ↦ hvKey_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨k, rfl⟩⟩
    have hev : ∀ x : Sv, vKey (e2.symm x) = x.1 := fun x ↦
      congrArg Subtype.val (e2.apply_symm_apply x)
    change vKey (e2.symm _) < vKey (e2.symm _)
    rw [hev, hev]
    exact (Sv.orderIsoOfFin hSv_card).strictMono hab
  have hVtx_eq :
      φ.trans ((Equiv.prodCongr πV (Equiv.refl (Fin 2))).trans eVtxSorted) =
        kacWardVertexEquiv G hz hω := by
    have hsm1 : StrictMono (fun i : Fin (2 * ω.card) ↦
        kacWardDartKey G z
          ((φ.trans ((Equiv.prodCongr πV (Equiv.refl (Fin 2))).trans eVtxSorted)) i).1) := by
      have hpair_sm : StrictMono (fun p : Fin c.length ×ₗ Fin 2 ↦
          kacWardDartKey G z (eVtxSorted (πV (ofLex p).1, (ofLex p).2)).1) := by
        intro p₁ p₂ hp
        have hp' : (ofLex p₁).1 < (ofLex p₂).1 ∨
            (ofLex p₁).1 = (ofLex p₂).1 ∧ (ofLex p₁).2 < (ofLex p₂).2 :=
          Prod.Lex.lt_iff.mp hp
        set k₁ := (ofLex p₁).1; set b₁ := (ofLex p₁).2
        set k₂ := (ofLex p₂).1; set b₂ := (ofLex p₂).2
        have hfst_at : ∀ (k : Fin c.length) (b : Fin 2),
            (eVtxSorted (k, b)).1.fst = c.getVert k.1 := fun k b ↦ by
          dsimp only [eVtxSorted, Equiv.trans_apply, vtxFlip, Equiv.prodCongrRight_apply,
            shiftPerm, Equiv.coe_fn_mk, eCyc, Equiv.ofBijective_apply, eCycFun]
          cases swapV k <;> fin_cases b <;> simp [Walk.IsCycle.dartAt]
        change toLex (Fintype.equivFin V (eVtxSorted (πV k₁, b₁)).1.fst,
            dartAngle z (eVtxSorted (πV k₁, b₁)).1) <
          toLex (Fintype.equivFin V (eVtxSorted (πV k₂, b₂)).1.fst,
            dartAngle z (eVtxSorted (πV k₂, b₂)).1)
        rw [Prod.Lex.lt_iff, hfst_at, hfst_at]
        rcases hp' with hk | ⟨hk, hb⟩
        · exact Or.inl (hπV_mono hk)
        · right; refine ⟨congrArg (fun t ↦ Fintype.equivFin V (c.getVert (πV t).1)) hk, ?_⟩
          have hb01 : b₁ = 0 ∧ b₂ = 1 :=
            ⟨Fin.ext (by have := b₁.2; have := b₂.2; have : b₁.1 < b₂.1 := hb; omega),
             Fin.ext (by have := b₁.2; have := b₂.2; have : b₁.1 < b₂.1 := hb; omega)⟩
          rcases hb01 with ⟨hb1, hb2⟩
          rw [hk, hb1, hb2]
          set k := πV k₂
          have hne := hz.dartAngle_ne (hdPrev_fst k) (hdPrev_ne k)
          dsimp only [eVtxSorted, Equiv.trans_apply, vtxFlip, Equiv.prodCongrRight_apply,
            shiftPerm, Equiv.coe_fn_mk, eCyc, Equiv.ofBijective_apply, eCycFun]
          by_cases hlt : dartAngle z (hc.dartAt k) < dartAngle z (dPrev k)
          · have hsw : swapV k = true := decide_eq_true hlt
            simpa [hsw, dPrev] using hlt
          · have hsw : swapV k = false := decide_eq_false hlt
            have hgt : dartAngle z (dPrev k) < dartAngle z (hc.dartAt k) :=
              lt_of_le_of_ne (not_lt.mp hlt) hne
            simpa [hsw, dPrev] using hgt
      intro i j hij
      have hφ_lt : toLex (φ i) < toLex (φ j) := by
        rw [Prod.Lex.lt_iff]
        have hval : (finProdFinEquiv (φ i)).1 < (finProdFinEquiv (φ j)).1 := by
          have hi' : (finProdFinEquiv (φ i)).1 = i.1 := by
            simp only [φ, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast]
          have hj' : (finProdFinEquiv (φ j)).1 = j.1 := by
            simp only [φ, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast]
          rw [hi', hj']; exact hij
        have h1 : (finProdFinEquiv (φ i)).1 = 2 * (φ i).1.1 + (φ i).2.1 := by
          simp only [finProdFinEquiv, Equiv.coe_fn_mk]; omega
        have h2 : (finProdFinEquiv (φ j)).1 = 2 * (φ j).1.1 + (φ j).2.1 := by
          simp only [finProdFinEquiv, Equiv.coe_fn_mk]; omega
        rw [h1, h2] at hval
        have hi2 := (φ i).2.2; have hj2 := (φ j).2.2
        rcases lt_trichotomy (φ i).1 (φ j).1 with hlt | heq | hgt
        · exact Or.inl hlt
        · right; refine ⟨heq, ?_⟩
          change (φ i).2 < (φ j).2
          rw [Fin.lt_def]
          have : (φ i).1.1 = (φ j).1.1 := congrArg Fin.val heq; omega
        · have : (φ j).1.1 < (φ i).1.1 := hgt; omega
      exact hpair_sm hφ_lt
    have hsm2 := kacWardVertexEquiv_strictMono G hz hω
    let key : SubgraphDart G ω → Fin (Fintype.card V) ×ₗ ℝ := fun d ↦ kacWardDartKey G z d.1
    have hkey_inj : Function.Injective key :=
      fun _ _ h ↦ Subtype.ext (kacWardDartKey_injective G hz h)
    have hrange :
        Set.range (key ∘ (φ.trans ((Equiv.prodCongr πV (Equiv.refl (Fin 2))).trans eVtxSorted))) =
        Set.range (key ∘ kacWardVertexEquiv G hz hω) := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.range_comp, Equiv.range_eq_univ]
    have hfun := (StrictMono.range_inj_of_wellFoundedLT hsm1 hsm2).mp hrange
    exact Equiv.ext fun i ↦ hkey_inj (congrFun hfun i)
  let eEdge : Fin ω.card ≃ {e : Sym2 V // e ∈ ω} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe ω)).symm
  let τFun : Fin c.length → Fin ω.card := fun k ↦ eEdge.symm ⟨(hc.dartAt k).edge, hmem_dart k⟩
  have hτInj : Function.Injective τFun := fun k₁ k₂ h ↦ by
    have := congrArg Subtype.val (eEdge.symm.injective h)
    exact by_contra fun hne ↦ hc.dartAt_edge_ne hne this
  let τ : Fin c.length ≃ Fin ω.card :=
    Equiv.ofBijective τFun ((Fintype.bijective_iff_injective_and_card τFun).mpr
      ⟨hτInj, by simp [hcard]⟩)
  have hEdge_eq :
      (edgeFlip.trans (Equiv.prodCongr τ (Equiv.refl (Fin 2)))).trans
        (subgraphDartProdEquiv G hz hω) = eCyc := by
    apply Equiv.ext; rintro ⟨k, b⟩
    apply Subtype.ext
    set e' := eEdge (τ k)
    have he' : e'.1 = (hc.dartAt k).edge := by
      change (eEdge (eEdge.symm ⟨(hc.dartAt k).edge, hmem_dart k⟩)).1 = (hc.dartAt k).edge
      exact congrArg Subtype.val (eEdge.apply_symm_apply _)
    have heG : e'.1 ∈ G.edgeSet := G.mem_edgeFinset.mp (hω e'.2)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    by_cases hpos : 0 < dartAngle z (hc.dartAt k)
    · have hsw : swapE k = true := decide_eq_true hpos
      have hsym_not : ¬ 0 < dartAngle z (hc.dartAt k).symm :=
        fun h ↦ (dartAngle_symm_pos_iff (hz.dart_snd_ne_fst (hc.dartAt k))).mp h hpos
      have hnhd : (hc.dartAt k).symm = negHalfDart z heG :=
        eq_negHalfDart_of_not_pos hz heG (by rw [Dart.edge_symm, he']) hsym_not
      fin_cases b
      · change (subgraphDartProdEquiv G hz hω
            (τ k, (if swapE k then Equiv.swap 0 1 else Equiv.refl _) 0)).1 = (eCyc (k, 0)).1
        rw [ite_eq_left hsw, Equiv.swap_apply_left]
        simp only [subgraphDartProdEquiv, Equiv.coe_fn_mk, h10, ↓reduceIte, eCyc,
          Equiv.ofBijective_apply, eCycFun]
        rw [← hnhd, Dart.symm_symm]
      · change (subgraphDartProdEquiv G hz hω
            (τ k, (if swapE k then Equiv.swap 0 1 else Equiv.refl _) 1)).1 = (eCyc (k, 1)).1
        rw [ite_eq_left hsw, Equiv.swap_apply_right]
        simp only [subgraphDartProdEquiv, Equiv.coe_fn_mk, ↓reduceIte, eCyc,
          Equiv.ofBijective_apply, eCycFun, h10]
        exact hnhd.symm
    · have hsw : swapE k = false := decide_eq_false hpos
      have hnhd : hc.dartAt k = negHalfDart z heG :=
        eq_negHalfDart_of_not_pos hz heG he'.symm hpos
      fin_cases b
      · change (subgraphDartProdEquiv G hz hω
            (τ k, (if swapE k then Equiv.swap 0 1 else Equiv.refl _) 0)).1 = (eCyc (k, 0)).1
        rw [ite_eq_right (by simp [hsw]), Equiv.refl_apply]
        simp only [subgraphDartProdEquiv, Equiv.coe_fn_mk, ↓reduceIte, eCyc,
          Equiv.ofBijective_apply, eCycFun]
        exact hnhd.symm
      · change (subgraphDartProdEquiv G hz hω
            (τ k, (if swapE k then Equiv.swap 0 1 else Equiv.refl _) 1)).1 = (eCyc (k, 1)).1
        rw [ite_eq_right (by simp [hsw]), Equiv.refl_apply]
        simp only [subgraphDartProdEquiv, Equiv.coe_fn_mk, h10, ↓reduceIte, eCyc,
          Equiv.ofBijective_apply, eCycFun]
        rw [← hnhd]
  let ψ : Fin (2 * ω.card) ≃ Fin ω.card × Fin 2 :=
    (finCongr (Nat.mul_comm 2 ω.card)).trans finProdFinEquiv.symm
  let τ' : Equiv.Perm (Fin c.length) := τ.trans (finCongr hcard)
  have hψ_eq : (Equiv.prodCongr τ (Equiv.refl (Fin 2))).trans ψ.symm =
      (Equiv.prodCongr τ' (Equiv.refl (Fin 2))).trans φ.symm := by
    apply Equiv.ext; rintro ⟨k, b⟩
    apply Fin.ext
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, τ', φ, ψ,
      Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply, Fin.val_cast]
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]
    rfl
  have hperm_eq :
      kacWardReorderPerm G hz hω =
        (φ.trans ((Equiv.prodCongr πV (Equiv.refl (Fin 2))).trans
          (vtxFlip.trans (shiftPerm.trans (edgeFlip.trans
            (Equiv.prodCongr τ' (Equiv.refl (Fin 2)))))))).trans φ.symm := by
    rw [kacWardReorderPerm_def, ← hVtx_eq, kacWardEdgeEquiv_def]
    apply Equiv.ext; intro i
    have hstep :
        (ψ.trans (subgraphDartProdEquiv G hz hω)).symm (eCyc (shiftPerm (vtxFlip
          ((Equiv.prodCongr πV (Equiv.refl (Fin 2))) (φ i))))) =
        ((Equiv.prodCongr τ (Equiv.refl (Fin 2))).trans ψ.symm)
          (edgeFlip (shiftPerm (vtxFlip ((Equiv.prodCongr πV (Equiv.refl (Fin 2))) (φ i))))) := by
      rw [← hEdge_eq]
      simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    have hstep' :
        ((Equiv.prodCongr τ (Equiv.refl (Fin 2))).trans ψ.symm)
          (edgeFlip (shiftPerm (vtxFlip ((Equiv.prodCongr πV (Equiv.refl (Fin 2))) (φ i))))) =
        ((Equiv.prodCongr τ' (Equiv.refl (Fin 2))).trans φ.symm)
          (edgeFlip (shiftPerm (vtxFlip ((Equiv.prodCongr πV (Equiv.refl (Fin 2))) (φ i))))) := by
      rw [hψ_eq]
    exact hstep.trans hstep'
  rw [kacWardSign_def, hperm_eq, Equiv.Perm.sign_trans_trans_symm, Equiv.Perm.sign_trans,
    Equiv.Perm.sign_trans, Equiv.Perm.sign_trans, Equiv.Perm.sign_trans, sign_prodCongr_left_fin2,
    sign_prodCongr_left_fin2, hshift_sign, one_mul, mul_one]
  have hsign_vtx : Equiv.Perm.sign vtxFlip =
      ∏ k : Fin c.length, if swapV k then (-1 : ℤˣ) else 1 := by
    rw [Equiv.Perm.sign_prodCongrRight]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases swapV k <;> simp [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]
  have hsign_edge : Equiv.Perm.sign edgeFlip =
      ∏ k : Fin c.length, if swapE k then (-1 : ℤˣ) else 1 := by
    rw [Equiv.Perm.sign_prodCongrRight]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases swapE k <;> simp [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]
  rw [hsign_edge, hsign_vtx, hcard]
  suffices hC : (((∏ k : Fin c.length, if swapE k then (-1 : ℤˣ) else 1) * (-1 : ℤˣ) *
      (∏ k : Fin c.length, if swapV k then (-1 : ℤˣ) else 1) *
      (-1 : ℤˣ) ^ c.length : ℤˣ) : ℂ) = 1 by
    have hinjC : Function.Injective (fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) :=
      Int.cast_injective.comp Units.val_injective
    exact hinjC (by simpa using hC)
  push_cast
  have h1 : (∏ k : Fin c.length, ((if swapE k then (-1 : ℤˣ) else 1 : ℤˣ) : ℂ)) =
      ∏ k : Fin c.length,
        (Complex.I * Complex.exp (Complex.I / 2 *
          (dartAngle z (hc.dartAt k) - dartAngle z (hc.dartAt k).symm))) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [I_mul_exp_half_dartAngle_sub_symm (hz.dart_snd_ne_fst (hc.dartAt k))]
    dsimp only [swapE]; by_cases h : 0 < dartAngle z (hc.dartAt k) <;> simp [h]
  have h2 : (∏ k : Fin c.length, ((if swapV k then (-1 : ℤˣ) else 1 : ℤˣ) : ℂ)) =
      ∏ k : Fin c.length,
        (Complex.I * Complex.exp (Complex.I / 2 *
          (turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k) -
            (dartAngle z (hc.dartAt k) - dartAngle z (dPrev k))))) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hturn := exp_half_turningAngle_symm_left
      (hz.dart_snd_ne_fst (dPrev k)) (hz.dart_snd_ne_fst (hc.dartAt k))
      (hz.dartAngle_ne (hdPrev_fst k) (hdPrev_ne k))
    have hsym : (dPrev k).symm = hc.dartAt ((finRotate c.length).symm k) := Dart.symm_symm _
    rw [hsym] at hturn
    have hexp_sub :
        Complex.exp (Complex.I / 2 *
          (turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k) -
            (dartAngle z (hc.dartAt k) - dartAngle z (dPrev k)))) =
        if dartAngle z (dPrev k) < dartAngle z (hc.dartAt k) then -Complex.I else Complex.I := by
      have harg : Complex.I / 2 *
            ((turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k) : ℂ) -
              ((dartAngle z (hc.dartAt k) : ℂ) - dartAngle z (dPrev k))) =
          Complex.I / 2 * turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k) -
            Complex.I / 2 * (dartAngle z (hc.dartAt k) - dartAngle z (dPrev k)) := by ring
      rw [harg, Complex.exp_sub, hturn, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
    rw [hexp_sub]
    have hne := hz.dartAngle_ne (hdPrev_fst k) (hdPrev_ne k)
    dsimp only [swapV]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_left hlt]; simp [hlt.not_gt, Complex.I_mul_I]
    · rw [ite_eq_right hgt.not_gt]; simp [hgt, Complex.I_mul_I]
  rw [h1, h2]
  have hprod_mul :
      (∏ k : Fin c.length,
        (Complex.I * Complex.exp (Complex.I / 2 *
          (dartAngle z (hc.dartAt k) - dartAngle z (hc.dartAt k).symm)))) *
      (∏ k : Fin c.length,
        (Complex.I * Complex.exp (Complex.I / 2 *
          (turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k) -
            (dartAngle z (hc.dartAt k) - dartAngle z (dPrev k)))))) =
      (-1 : ℂ) ^ c.length *
        Complex.exp (Complex.I / 2 *
          (∑ k : Fin c.length,
            turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k))) := by
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ k : Fin c.length,
        (Complex.I * Complex.exp (Complex.I / 2 *
          (dartAngle z (hc.dartAt k) - dartAngle z (hc.dartAt k).symm))) *
        (Complex.I * Complex.exp (Complex.I / 2 *
          (turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k) -
            (dartAngle z (hc.dartAt k) - dartAngle z (dPrev k))))) =
        (-1 : ℂ) * Complex.exp (Complex.I / 2 *
          ((turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k) : ℂ) +
            dartAngle z (dPrev k) - dartAngle z (hc.dartAt k).symm)) := fun k ↦ by
      have hm : ∀ a b : ℂ, (Complex.I * Complex.exp a) * (Complex.I * Complex.exp b) =
          (-1 : ℂ) * Complex.exp (a + b) := fun a b ↦ by
        rw [show (Complex.I * Complex.exp a) * (Complex.I * Complex.exp b) =
            (Complex.I * Complex.I) * (Complex.exp a * Complex.exp b) by ring,
          Complex.I_mul_I, ← Complex.exp_add]
      rw [hm]
      congr 2; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_sum]
    congr 2
    rw [← Finset.mul_sum]
    congr 1
    have hre : (∑ k : Fin c.length, (dartAngle z (dPrev k) : ℂ)) =
        ∑ k : Fin c.length, (dartAngle z (hc.dartAt k).symm : ℂ) :=
      Equiv.sum_comp (finRotate c.length).symm (fun k ↦ (dartAngle z (hc.dartAt k).symm : ℂ))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hre, add_sub_cancel_right,
      Complex.ofReal_sum]
  have hsum_rot :
      (∑ k : Fin c.length,
        turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k)) =
      ∑ k : Fin c.length, turningAngle z (hc.dartAt k) (hc.dartAt (finRotate c.length k)) := by
    rw [← Equiv.sum_comp (finRotate c.length)]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have hexp_turn :
      Complex.exp (Complex.I / 2 *
        (∑ k : Fin c.length,
          turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k))) = -1 := by
    rw [hsum_rot]
    rcases hc.sum_turningAngle_eq hz with h2pi | hm2pi
    · rw [h2pi, show Complex.I / 2 * ((2 * π : ℝ) : ℂ) = (π : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    · rw [hm2pi, show Complex.I / 2 * ((-(2 * π) : ℝ) : ℂ) = -((π : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  calc
    (∏ k : Fin c.length,
        (Complex.I * Complex.exp (Complex.I / 2 *
          (dartAngle z (hc.dartAt k) - dartAngle z (hc.dartAt k).symm)))) *
      (-1 : ℂ) *
      (∏ k : Fin c.length,
        (Complex.I * Complex.exp (Complex.I / 2 *
          (turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k) -
            (dartAngle z (hc.dartAt k) - dartAngle z (dPrev k)))))) *
      (-1 : ℂ) ^ c.length
        = ((∏ k : Fin c.length,
            (Complex.I * Complex.exp (Complex.I / 2 *
              (dartAngle z (hc.dartAt k) - dartAngle z (hc.dartAt k).symm)))) *
          (∏ k : Fin c.length,
            (Complex.I * Complex.exp (Complex.I / 2 *
              (turningAngle z (hc.dartAt ((finRotate c.length).symm k)) (hc.dartAt k) -
                (dartAngle z (hc.dartAt k) - dartAngle z (dPrev k))))))) *
          (-1 : ℂ) * (-1 : ℂ) ^ c.length := by ring
    _ = ((-1 : ℂ) ^ c.length * (-1 : ℂ)) * (-1 : ℂ) * (-1 : ℂ) ^ c.length := by
          rw [hprod_mul, hexp_turn]
    _ = ((-1 : ℂ) * (-1 : ℂ)) ^ c.length * ((-1 : ℂ) * (-1 : ℂ)) := by rw [mul_pow]; ring
    _ = 1 := by norm_num

end KacWardSign

end SimpleGraph
