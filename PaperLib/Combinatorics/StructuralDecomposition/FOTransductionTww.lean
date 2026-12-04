module

public import PaperLib.Combinatorics.StructuralDecomposition.FirstOrderTransduction
public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth
public import CslibFrontier.Logics.FirstOrder.QuantifierRank
public import Mathlib.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.Hintikka
import Mathlib.Tactic.FinCases

/-!
# Preservation of Bounded Twin-Width Under First-Order Transductions

This module proves the Bonnet–Kim–Thomassé–Watrigant preservation theorem for bounded twin-width
under first-order graph transductions (`J. ACM` 2022, Theorem 8.1) unconditionally under standard
Lean axioms:

1. **Equivalence-homogeneous twin-width and blowup invariance**
   (`PaperLib.SimpleGraph.HasEqvTwinWidthLe`,
   `PaperLib.SimpleGraph.hasEqvTwinWidthLe_of_hasTwinWidthLe`,
   `PaperLib.SimpleGraph.hasEqvTwinWidthLe_blowupGraph`,
   `PaperLib.SimpleGraph.hasTwinWidthLe_blowupGraph`): replacing each vertex by `m` false-twin
   copies preserves twin-width `≤ d` together with homogeneity across distinct parts for the
   clone-equivalence relation `fun p q ↦ p.1 = q.1`.
2. **Red-ball Ehrenfeucht–Fraïssé lemma**
   (`PaperLib.SimpleGraph.exists_redBall_tuple_formula_iff_eqv`,
   `PaperLib.SimpleGraph.exists_redBall_tuple_formula_iff`): in a colored graph `(G, eqv, col)`
   with an `eqv`-homogeneous partition `P` of mixed-degree width at most `d`, `m`-tuples within
   red-distance `A` of `X ∈ P` sharing the same quantifier-rank-`q` type inside the radius-`R` red
   ball around `X` are `q`-round EF-equivalent together with identical outside elements at
   red-distance `> B` from `X` whenever `A + 2 ^ (q + 1) ≤ B ≤ R`.
3. **Monotone coarsening and interpolation**
   (`PaperLib.SimpleGraph.hasTwinWidthLe_interpret_of_hasEqvTwinWidthLe`,
   `PaperLib.SimpleGraph.hasTwinWidthLe_interpret_of_hasTwinWidthLe`,
   `PaperLib.SimpleGraph.foTransduction_preserves_bounded_twinWidth`): refining each partition
   `P_s` of an `eqv`-homogeneous width-`d` contraction sequence of `G` by far-red-distance
   `H`-neighborhood equivalence yields a monotone sequence of partitions of bounded refinement index
   and bounded `H`-width; interpolating single-merge steps produces a bounded-width contraction
   sequence of `H`.

## Main definitions

* `PaperLib.SimpleGraph.HasEqvTwinWidthLe`: twin-width upper bound with homogeneity for an
  auxiliary binary relation `eqv` across every pair of distinct parts.
* `PaperLib.SimpleGraph.redGraph`, `PaperLib.SimpleGraph.redBall`, `PaperLib.SimpleGraph.partOf`,
  `PaperLib.SimpleGraph.redBallTypeBound`, `PaperLib.SimpleGraph.foInterpretTwinWidthBound`: red
  graph, red balls, part projection, and explicit first-order type bounds.

## Main results

* `PaperLib.SimpleGraph.hasEqvTwinWidthLe_of_hasTwinWidthLe`: `HasTwinWidthLe G d` implies
  `HasEqvTwinWidthLe G (· = ·) d`.
* `PaperLib.SimpleGraph.hasEqvTwinWidthLe_blowupGraph`,
  `PaperLib.SimpleGraph.hasTwinWidthLe_blowupGraph`: `m`-copy blowups preserve equivalence-annotated
  and ordinary bounded twin-width.
* `PaperLib.SimpleGraph.exists_redBall_tuple_formula_iff_eqv`,
  `PaperLib.SimpleGraph.exists_redBall_tuple_formula_iff`: multi-tuple 2-group red-ball first-order
  equivalence with and without clone equivalence.
* `PaperLib.SimpleGraph.hasTwinWidthLe_interpret_of_hasEqvTwinWidthLe`,
  `PaperLib.SimpleGraph.hasTwinWidthLe_interpret_of_hasTwinWidthLe`: symmetric irreflexive binary
  first-order interpretations over `graphWithColors t` preserve bounded twin-width.
* `PaperLib.SimpleGraph.foTransduction_preserves_bounded_twinWidth`: every first-order transduction
  of a graph family of bounded twin-width has bounded twin-width.

## References

* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, Theorem 8.1, `doi:10.1145/3486655`.
-/

public section

namespace PaperLib.SimpleGraph

open FirstOrder Language Cslib.Logic.FO

/-! ### 1. Equivalence-Homogeneous Twin-Width and Blowup Invariance -/

/-- Twin-width upper bound with respect to an auxiliary binary relation `eqv`: `G` admits a
contraction sequence of `G`-width at most `d` in which every pair of distinct parts at every step
is homogeneous (either all pairs satisfy `eqv` or no pair satisfies `eqv`). -/
@[expose]
def HasEqvTwinWidthLe {V : Type*} (G : SimpleGraph V) (eqv : V → V → Prop) (d : ℕ) : Prop :=
  ∃ (_ : Fintype V) (_ : DecidableEq V) (seq : List (Finset (Finset V))),
    _root_.SimpleGraph.IsContractionSeq seq ∧
    G.contractionSeqWidth seq ≤ d ∧
    ∀ P ∈ seq, ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
      (∀ x ∈ X, ∀ y ∈ Y, eqv x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬eqv x y)

/-- Every graph satisfying `HasTwinWidthLe G d` also satisfies `HasEqvTwinWidthLe G (· = ·) d`,
since distinct parts of any partition are disjoint. -/
theorem hasEqvTwinWidthLe_of_hasTwinWidthLe {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : _root_.SimpleGraph.HasTwinWidthLe G d) :
    HasEqvTwinWidthLe G (· = ·) d := by
  obtain ⟨instF, instD, seq, hseq, hw⟩ := hG
  have hseq' : _root_.SimpleGraph.IsContractionSeq seq := by convert hseq
  refine ⟨instF, instD, seq, hseq', hw, fun P hP X hX Y hY hne ↦ Or.inr fun x hx y hy heq ↦ ?_⟩
  obtain ⟨_, _, hparts, _, _⟩ := hseq'
  exact Finset.disjoint_left.mp ((hparts P hP).2.1 hX hY hne) hx (heq ▸ hy)

private lemma isContractionChain_append_tail {V : Type*} [DecidableEq V]
    {c₁ c₂ : List (Finset (Finset V))} (h1 : c₁ ≠ []) (h2 : c₂ ≠ [])
    (hlink : c₁.getLast? = some (c₂.head h2))
    (hc1 : _root_.SimpleGraph.IsContractionChain c₁)
    (hc2 : _root_.SimpleGraph.IsContractionChain c₂) :
    _root_.SimpleGraph.IsContractionChain (c₁ ++ c₂.tail) := by
  induction c₁ with
  | nil => exact absurd rfl h1
  | cons A r₁ ih =>
    cases r₁ with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlink
      cases c₂ with
      | nil => exact absurd rfl h2
      | cons A' r₂ =>
        simp only [List.head_cons] at hlink; subst hlink; exact hc2
    | cons B r₁' =>
      have hlink' : (B :: r₁').getLast? = some (c₂.head h2) := by
        rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hlink
      exact ⟨hc1.1, ih (List.cons_ne_nil _ _) hlink' hc1.2⟩

private lemma getLast?_append_tail {α : Type*} {c₁ c₂ : List α} (h2 : c₂ ≠ [])
    (hlink : c₁.getLast? = some (c₂.head h2)) :
    (c₁ ++ c₂.tail).getLast? = c₂.getLast? := by
  cases c₂ with
  | nil => exact absurd rfl h2
  | cons hd tl =>
    cases tl with
    | nil => simpa using hlink
    | cons hd2 tl' =>
      simp only [List.tail_cons]
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl

private lemma exists_contractionChain_of_coarsen {V : Type*} [Fintype V] [DecidableEq V]
    {Q Q' : Finset (Finset V)} (Inv : Finset (Finset V) → Prop)
    (hQ : _root_.SimpleGraph.IsFinsetPartition Q)
    (hQ' : _root_.SimpleGraph.IsFinsetPartition Q')
    (hcoarsen : ∀ A ∈ Q, ∃ B ∈ Q', A ⊆ B)
    (hInvQ : Inv Q)
    (hInv_step : ∀ {R : Finset (Finset V)}, _root_.SimpleGraph.IsFinsetPartition R →
      (∀ A ∈ R, ∃ B ∈ Q', A ⊆ B) → Inv R →
      ∀ B ∈ Q', ∀ A₁ ∈ R, ∀ A₂ ∈ R, A₁ ≠ A₂ → A₁ ⊆ B → A₂ ⊆ B →
        Inv (insert (A₁ ∪ A₂) ((R.erase A₁).erase A₂))) :
    ∃ (chain : List (Finset (Finset V))) (h0 : chain ≠ []),
      chain.head h0 = Q ∧
      chain.getLast? = some Q' ∧
      (∀ T ∈ chain, _root_.SimpleGraph.IsFinsetPartition T ∧
        (∀ A ∈ T, ∃ B ∈ Q', A ⊆ B) ∧ Inv T) ∧
      _root_.SimpleGraph.IsContractionChain chain := by
  suffices hrec : ∀ (n : ℕ) (R : Finset (Finset V)), R.card = n →
      _root_.SimpleGraph.IsFinsetPartition R →
      (∀ A ∈ R, ∃ B ∈ Q', A ⊆ B) → Inv R →
      ∃ (chain : List (Finset (Finset V))) (h0 : chain ≠ []),
        chain.head h0 = R ∧ chain.getLast? = some Q' ∧
        (∀ T ∈ chain, _root_.SimpleGraph.IsFinsetPartition T ∧
          (∀ A ∈ T, ∃ B ∈ Q', A ⊆ B) ∧ Inv T) ∧
        _root_.SimpleGraph.IsContractionChain chain from
    hrec Q.card Q rfl hQ hcoarsen hInvQ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hRcard hR hRc hRI
    by_cases hEq : R = Q'
    · subst hEq
      refine ⟨[R], List.cons_ne_nil _ _, rfl, rfl, fun T hT ↦ ?_, trivial⟩
      simp only [List.mem_singleton] at hT
      subst T; exact ⟨hR, hRc, hRI⟩
    · have hex : ∃ B ∈ Q', ∃ A₁ ∈ R, ∃ A₂ ∈ R, A₁ ≠ A₂ ∧ A₁ ⊆ B ∧ A₂ ⊆ B := by
        by_contra hnone
        push Not at hnone
        have huniq : ∀ B ∈ Q', ∀ A₀ ∈ R, A₀ ⊆ B → B ⊆ A₀ := by
          intro B hBQ' A₀ hA₀R hA₀B v hvB
          obtain ⟨A', hA'R, hvA'⟩ := Finset.mem_biUnion.mp (hR.2.2 ▸ Finset.mem_univ v)
          obtain ⟨B', hB'Q', hA'B'⟩ := hRc A' hA'R
          have hBB' : B = B' := by
            by_contra hne
            exact Finset.disjoint_left.mp (hQ'.2.1 hBQ' hB'Q' hne) hvB (hA'B' hvA')
          have hAA' : A₀ = A' := by
            by_contra hne
            exact hnone B hBQ' A₀ hA₀R A' hA'R hne hA₀B (hBB' ▸ hA'B')
          exact hAA' ▸ hvA'
        apply hEq; ext A
        constructor
        · intro hAR
          obtain ⟨B, hBQ', hAB⟩ := hRc A hAR
          exact (Finset.Subset.antisymm hAB (huniq B hBQ' A hAR hAB)) ▸ hBQ'
        · intro hAQ'
          obtain ⟨v, hv⟩ := hQ'.1 A hAQ'
          obtain ⟨A', hA'R, hvA'⟩ := Finset.mem_biUnion.mp (hR.2.2 ▸ Finset.mem_univ v)
          obtain ⟨B', hB'Q', hA'B'⟩ := hRc A' hA'R
          have hAB' : A = B' := by
            by_contra hne
            exact Finset.disjoint_left.mp (hQ'.2.1 hAQ' hB'Q' hne) hv (hA'B' hvA')
          subst hAB'
          exact (Finset.Subset.antisymm (huniq A hAQ' A' hA'R hA'B') hA'B') ▸ hA'R
      obtain ⟨B₀, hB₀Q', A₁, hA₁R, A₂, hA₂R, hne, hA₁B₀, hA₂B₀⟩ := hex
      let R₁ : Finset (Finset V) := insert (A₁ ∪ A₂) ((R.erase A₁).erase A₂)
      have hstep : _root_.SimpleGraph.IsContractionStep R R₁ :=
        _root_.SimpleGraph.isContractionStep_insert_erase hA₁R hA₂R hne
      obtain ⟨hR₁, hR₁card⟩ := hR.of_isContractionStep hstep
      have hR₁c : ∀ A ∈ R₁, ∃ B ∈ Q', A ⊆ B := by
        intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hA'
        · exact ⟨B₀, hB₀Q', Finset.union_subset hA₁B₀ hA₂B₀⟩
        · exact hRc A (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA'))
      have hR₁I : Inv R₁ := hInv_step hR hRc hRI B₀ hB₀Q' A₁ hA₁R A₂ hA₂R hne hA₁B₀ hA₂B₀
      obtain ⟨rest, hrest0, hrest_hd, hrest_last, hrest_props, hrest_ch⟩ :=
        ih R₁.card (by omega) R₁ rfl hR₁ hR₁c hR₁I
      refine ⟨R :: rest, List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
      · rw [List.getLast?_cons_of_ne_nil hrest0]; exact hrest_last
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact ⟨hR, hRc, hRI⟩
        · exact hrest_props T hT'
      · cases rest with
        | nil => exact absurd rfl hrest0
        | cons T tl =>
          simp only [List.head_cons] at hrest_hd
          subst hrest_hd
          exact ⟨hstep, hrest_ch⟩

/-- Equivalence-annotated twin-width upper bounds are preserved by `m`-copy false-twin blowups
`blowupGraph G m` with respect to origin equivalence `fun p q ↦ p.1 = q.1`. -/
theorem hasEqvTwinWidthLe_blowupGraph {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : _root_.SimpleGraph.HasTwinWidthLe G d) (m : ℕ) :
    HasEqvTwinWidthLe (blowupGraph G m) (fun p q ↦ p.1 = q.1) d := by
  classical
  obtain ⟨instFV, instDV, seq, hseq, hw⟩ := hG
  have hseq' : _root_.SimpleGraph.IsContractionSeq seq := by convert hseq
  obtain ⟨h0, hhead, hparts, hchain, hlast⟩ := hseq'
  cases m with
  | zero =>
    refine ⟨inferInstance, inferInstance, [∅], ⟨List.cons_ne_nil _ _, ?_, ?_, trivial, ?_⟩,
      ?_, ?_⟩
    · ext A; simp
    · intro P hP; simp only [List.mem_singleton] at hP; subst hP
      refine ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), ?_⟩
      ext ⟨_, i⟩; exact i.elim0
    · intro P hP; simp only [List.getLast?_singleton, Option.mem_some_iff] at hP; subst hP; simp
    · rw [_root_.SimpleGraph.contractionSeqWidth_le_iff]
      intro P hP; simp only [List.mem_singleton] at hP; subst hP
      rw [_root_.SimpleGraph.partitionWidth_le_iff]; intro _ h; cases h
    · intro P hP X hX; simp only [List.mem_singleton] at hP; subst hP; cases hX
  | succ m' =>
    let liftPart : Finset V → Finset (V × Fin (m' + 1)) := fun A ↦ A ×ˢ Finset.univ
    have hlift_inj : Function.Injective liftPart := fun A₁ A₂ h ↦ by
      ext x; simpa [liftPart] using Finset.ext_iff.mp h (x, 0)
    have hlift_union (A₁ A₂ : Finset V) : liftPart (A₁ ∪ A₂) = liftPart A₁ ∪ liftPart A₂ :=
      Finset.union_product
    let Q₀ : Finset (Finset (V × Fin (m' + 1))) :=
      Finset.univ.image (fun p : V × Fin (m' + 1) ↦ ({p} : Finset (V × Fin (m' + 1))))
    let Q₁ : Finset (Finset (V × Fin (m' + 1))) :=
      (Finset.univ.image (fun u : V ↦ ({u} : Finset V))).image liftPart
    have hQ₀ := _root_.SimpleGraph.isFinsetPartition_singletons (V × Fin (m' + 1))
    have hlift_part : ∀ {P : Finset (Finset V)}, _root_.SimpleGraph.IsFinsetPartition P →
        _root_.SimpleGraph.IsFinsetPartition (P.image liftPart) := by
      intro P hP
      refine ⟨?_, ?_, ?_⟩
      · intro B hB; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨u, hu⟩ := hP.1 A hA
        exact ⟨(u, 0), Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩⟩
      · intro B₁ hB₁ B₂ hB₂ hne
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
        obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
        change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp₁ hp₂
        exact Finset.disjoint_left.mp (hP.2.1 hA₁ hA₂ (fun h ↦ hne (congrArg liftPart h)))
          (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1
      · ext p
        simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
        obtain ⟨A, hA, hpA⟩ := Finset.mem_biUnion.mp (hP.2.2 ▸ Finset.mem_univ p.1)
        exact ⟨liftPart A, ⟨A, hA, rfl⟩, Finset.mem_product.mpr ⟨hpA, Finset.mem_univ _⟩⟩
    have hQ₁ := hlift_part (_root_.SimpleGraph.isFinsetPartition_singletons V)
    have hcoarsen : ∀ A ∈ Q₀, ∃ B ∈ Q₁, A ⊆ B := by
      intro A hA; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨liftPart {p.1},
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        Finset.singleton_subset_iff.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩)⟩
    obtain ⟨chain₁, hc1_0, hc1_hd, hc1_last, hc1_props, hc1_ch⟩ :=
      exists_contractionChain_of_coarsen (fun _ ↦ True) hQ₀ hQ₁ hcoarsen trivial
        (by intros; trivial)
    have hc1_fiber : ∀ T ∈ chain₁, ∀ A ∈ T, ∃ u : V, ∀ p ∈ A, p.1 = u := by
      intro T hT A hA
      obtain ⟨B, hBQ₁, hAB⟩ := (hc1_props T hT).2.1 A hA
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hBQ₁
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨u, fun p hp ↦ Finset.mem_singleton.mp (Finset.mem_product.mp (hAB hp)).1⟩
    let seq₂ : List (Finset (Finset (V × Fin (m' + 1)))) := seq.map (Finset.image liftPart)
    have hc2_0 : seq₂ ≠ [] := by simpa [seq₂] using h0
    have hc2_hd : seq₂.head hc2_0 = Q₁ := by rw [List.head_map, hhead]
    have hstep_lift : ∀ {P P' : Finset (Finset V)},
        _root_.SimpleGraph.IsContractionStep P P' →
        _root_.SimpleGraph.IsContractionStep (P.image liftPart) (P'.image liftPart) := by
      intro P P' ⟨X, hX, Y, hY, hne, hmem⟩
      refine ⟨liftPart X, Finset.mem_image_of_mem _ hX, liftPart Y,
        Finset.mem_image_of_mem _ hY, fun h ↦ hne (hlift_inj h), fun Z ↦ ?_⟩
      constructor
      · intro hZ; obtain ⟨W, hWP', rfl⟩ := Finset.mem_image.mp hZ
        rcases (hmem W).mp hWP' with rfl | ⟨hWP, hWX, hWY⟩
        · exact Or.inl (hlift_union X Y)
        · exact Or.inr ⟨Finset.mem_image_of_mem _ hWP,
            fun h ↦ hWX (hlift_inj h), fun h ↦ hWY (hlift_inj h)⟩
      · rintro (rfl | ⟨hZP, hZX, hZY⟩)
        · rw [← hlift_union]
          exact Finset.mem_image_of_mem _ ((hmem (X ∪ Y)).mpr (Or.inl rfl))
        · obtain ⟨W, hWP, rfl⟩ := Finset.mem_image.mp hZP
          exact Finset.mem_image_of_mem _ ((hmem W).mpr (Or.inr ⟨hWP,
            fun h ↦ hZX (congrArg liftPart h), fun h ↦ hZY (congrArg liftPart h)⟩))
    have hchain_lift : ∀ l : List (Finset (Finset V)),
        _root_.SimpleGraph.IsContractionChain l →
        _root_.SimpleGraph.IsContractionChain (l.map (Finset.image liftPart)) := by
      intro l hl
      induction l with
      | nil => simp
      | cons P rest ih =>
        rcases rest with _ | ⟨Q, tl⟩
        · simp
        · exact ⟨hstep_lift hl.1, ih hl.2⟩
    have hwidth_lift : ∀ P : Finset (Finset V),
        (blowupGraph G (m' + 1)).partitionWidth (P.image liftPart) ≤ G.partitionWidth P := by
      intro P
      rw [_root_.SimpleGraph.partitionWidth_le_iff]
      intro X' hX'; obtain ⟨X, hXP, rfl⟩ := Finset.mem_image.mp hX'
      have hsub : (blowupGraph G (m' + 1)).partitionMixedNeighbors
          (P.image liftPart) (liftPart X) ⊆ (G.partitionMixedNeighbors P X).image liftPart := by
        intro Y' hY'; rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hY'
        obtain ⟨hYP, hne, hmix⟩ := hY'; obtain ⟨Y, hYP', rfl⟩ := Finset.mem_image.mp hYP
        refine Finset.mem_image_of_mem _ (G.mem_partitionMixedNeighbors.mpr
          ⟨hYP', fun h ↦ hne (congrArg liftPart h), ?_⟩)
        simp only [_root_.SimpleGraph.isMixedPair_iff, Finset.mem_coe, liftPart,
          Finset.mem_product, Finset.mem_univ, and_true, blowupGraph_adj] at hmix ⊢
        obtain ⟨⟨x₁, hx₁, y₁, hy₁, h1⟩, ⟨x₂, hx₂, y₂, hy₂, h2⟩⟩ := hmix
        exact ⟨⟨x₁.1, hx₁, y₁.1, hy₁, h1⟩, ⟨x₂.1, hx₂, y₂.1, hy₂, h2⟩⟩
      rw [_root_.SimpleGraph.partitionMixedDegree_def]
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      rw [← _root_.SimpleGraph.partitionMixedDegree_def]
      exact (_root_.SimpleGraph.partitionWidth_le_iff G).mp le_rfl X hXP
    have hlink : chain₁.getLast? = some (seq₂.head hc2_0) :=
      hc1_last.trans (congrArg some hc2_hd.symm)
    refine ⟨inferInstance, inferInstance, chain₁ ++ seq₂.tail,
      ⟨List.append_ne_nil_of_left_ne_nil hc1_0 _, ?_, ?_,
        isContractionChain_append_tail hc1_0 hc2_0 hlink hc1_ch (hchain_lift seq hchain), ?_⟩,
      ?_, ?_⟩
    · rw [List.head_append_of_ne_nil hc1_0, hc1_hd]
    · intro T hT; rcases List.mem_append.mp hT with hT1 | hT2
      · exact (hc1_props T hT1).1
      · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail hT2)
        exact hlift_part (hparts P hP)
    · intro T hT; rw [getLast?_append_tail hc2_0 hlink] at hT
      simp only [seq₂, List.getLast?_map, Option.mem_map] at hT
      obtain ⟨P, hP, rfl⟩ := hT
      exact Finset.card_image_le.trans (hlast P hP)
    · rw [_root_.SimpleGraph.contractionSeqWidth_le_iff]
      intro T hT; rcases List.mem_append.mp hT with hT1 | hT2
      · rw [_root_.SimpleGraph.partitionWidth_le_iff]; intro X hX
        have hempty : (blowupGraph G (m' + 1)).partitionMixedNeighbors T X = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro Y hY
          rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hY
          obtain ⟨hYT, _, ⟨⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnot⟩⟩⟩ := hY
          obtain ⟨u, hu⟩ := hc1_fiber T hT1 X hX
          obtain ⟨v, hv⟩ := hc1_fiber T hT1 Y hYT
          rw [blowupGraph_adj, hu x₁ hx₁, hv y₁ hy₁] at hadj
          rw [blowupGraph_adj, hu x₂ hx₂, hv y₂ hy₂] at hnot
          exact hnot hadj
        rw [_root_.SimpleGraph.partitionMixedDegree_def, hempty, Finset.card_empty]
        exact Nat.zero_le d
      · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail hT2)
        exact (hwidth_lift P).trans ((_root_.SimpleGraph.contractionSeqWidth_le_iff).mp hw P hP)
    · intro T hT X hX Y hY hne; rcases List.mem_append.mp hT with hT1 | hT2
      · obtain ⟨u, hu⟩ := hc1_fiber T hT1 X hX
        obtain ⟨v, hv⟩ := hc1_fiber T hT1 Y hY
        by_cases huv : u = v
        · exact Or.inl fun p hp q hq ↦ (hu p hp).trans (huv.trans (hv q hq).symm)
        · exact Or.inr fun p hp q hq heq ↦ huv ((hu p hp).symm.trans (heq.trans (hv q hq)))
      · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail hT2)
        obtain ⟨X₀, hX₀, rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨Y₀, hY₀, rfl⟩ := Finset.mem_image.mp hY
        exact Or.inr fun p hp q hq heq ↦ Finset.disjoint_left.mp
          ((hparts P hP).2.1 hX₀ hY₀ (fun h ↦ hne (congrArg liftPart h)))
          (Finset.mem_product.mp hp).1 (heq ▸ (Finset.mem_product.mp hq).1)

/-- Twin-width upper bounds are preserved by `m`-copy false-twin blowups `blowupGraph G m`. -/
theorem hasTwinWidthLe_blowupGraph {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : _root_.SimpleGraph.HasTwinWidthLe G d) (m : ℕ) :
    _root_.SimpleGraph.HasTwinWidthLe (blowupGraph G m) d :=
  let ⟨instF, instD, seq, hseq, hw, _⟩ := hasEqvTwinWidthLe_blowupGraph hG m
  ⟨instF, instD, seq, hseq, hw⟩

/-! ### 2. Relational & Finiteness Infrastructure for `graphWithColors` -/

private lemma graphWithColors_isRelational (t : ℕ) : (graphWithColors t).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

private lemma graphWithColors_finite_relations (t : ℕ) :
    Finite (Σ l, (graphWithColors t).Relations l) := by
  let f : (Σ l, (graphWithColors t).Relations l) → Sum (Fin t) Bool := fun
    | ⟨_, .color i⟩ => .inl i
    | ⟨_, .adj⟩ => .inr false
    | ⟨_, .sameOrigin⟩ => .inr true
  have hf : Function.Injective f := by
    rintro ⟨_, r₁⟩ ⟨_, r₂⟩ h
    cases r₁ <;> cases r₂ <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq,
      Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq] at h
    · subst h; rfl
    · rfl
    · rfl
  exact Finite.of_injective f hf

/-! ### 3. Red Graph, Ball Cardinality, and the 2-Group Red-Ball EF Lemma -/

section RedBallBasic

variable {V : Type*}

/-- The red graph on the parts of a partition `P` of `V`: two distinct parts are adjacent iff they
form a mixed pair in `G`. -/
def redGraph (G : SimpleGraph V) (P : Finset (Finset V)) : SimpleGraph P where
  Adj X Y := X ≠ Y ∧ G.IsMixedPair (X.1 : Set V) (Y.1 : Set V)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The closed ball of radius `r` around `X : P` in `redGraph G P`. -/
noncomputable def redBall (G : SimpleGraph V) (P : Finset (Finset V)) (X : P) (r : ℕ) :
    Finset P := by
  classical
  exact Finset.univ.filter fun Y : P ↦ (redGraph G P).edist X Y ≤ r

/-- Membership in `redBall G P X r` is equivalent to red-graph distance at most `r`. -/
@[simp]
theorem mem_redBall {G : SimpleGraph V} {P : Finset (Finset V)} {X Y : P} {r : ℕ} :
    Y ∈ redBall G P X r ↔ (redGraph G P).edist X Y ≤ r := by
  classical
  simp [redBall]

private lemma card_redNeighbors_le {G : SimpleGraph V} {P : Finset (Finset V)} {d : ℕ}
    (hw : G.partitionWidth P ≤ d) (X : P) :
    (by classical exact (Finset.univ.filter fun Y : P ↦ (redGraph G P).Adj X Y).card) ≤ d := by
  classical
  have hle : (Finset.univ.filter fun Y : P ↦ (redGraph G P).Adj X Y).card ≤
      (G.partitionMixedNeighbors P X.1).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun Y hY ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h)
    obtain ⟨_, hne, hmix⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hY)
    exact Finset.mem_coe.mpr
      (G.mem_partitionMixedNeighbors.mpr ⟨Y.2, Subtype.ext_iff.not.mp hne.symm, hmix⟩)
  exact hle.trans ((_root_.SimpleGraph.partitionWidth_le_iff G).mp hw X.1 X.2)

/-- In a partition `P` of `G`-width at most `d`, every closed radius-`r` red ball contains at most
`(d + 1) ^ r` parts. -/
theorem card_redBall_le {G : SimpleGraph V} {P : Finset (Finset V)} {d : ℕ}
    (hw : G.partitionWidth P ≤ d) (X : P) (r : ℕ) :
    (redBall G P X r).card ≤ (d + 1) ^ r := by
  classical
  induction r with
  | zero =>
    have hsub : redBall G P X 0 ⊆ {X} := by
      intro Y hY
      rw [mem_redBall, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hY
      exact Finset.mem_singleton.mpr hY.symm
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ r ih =>
    have hsub : redBall G P X (r + 1) ⊆
        redBall G P X r ∪ (redBall G P X r).biUnion fun Z ↦
          Finset.univ.filter fun Y : P ↦ (redGraph G P).Adj Z Y := by
      intro Y hY
      rw [mem_redBall] at hY
      have hne : (redGraph G P).edist X Y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hY
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      rw [← hp, Nat.cast_le] at hY
      by_cases hlen : p.length ≤ r
      · exact Finset.mem_union_left _
          (mem_redBall.mpr ((SimpleGraph.edist_le p).trans (by exact_mod_cast hlen)))
      · have hpos : 0 < p.length := by omega
        -- Reverse `p` to peel off the last edge `Z ~ Y`.
        cases hr : p.reverse with
        | nil =>
          have := SimpleGraph.Walk.length_reverse p
          rw [hr, SimpleGraph.Walk.length_nil] at this; omega
        | @cons _ Z _ hYZ q =>
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Z, ?_, ?_⟩)
          · rw [mem_redBall]
            have hqlen : q.reverse.length ≤ r := by
              have h1 := SimpleGraph.Walk.length_reverse p
              rw [hr, SimpleGraph.Walk.length_cons] at h1
              rw [SimpleGraph.Walk.length_reverse]; omega
            exact (SimpleGraph.edist_le q.reverse).trans (by exact_mod_cast hqlen)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYZ.symm⟩
    calc (redBall G P X (r + 1)).card
        ≤ (redBall G P X r ∪ (redBall G P X r).biUnion fun Z ↦
            Finset.univ.filter fun Y : P ↦ (redGraph G P).Adj Z Y).card :=
          Finset.card_le_card hsub
      _ ≤ (redBall G P X r).card + ((redBall G P X r).biUnion fun Z ↦
            Finset.univ.filter fun Y : P ↦ (redGraph G P).Adj Z Y).card :=
          Finset.card_union_le _ _
      _ ≤ (redBall G P X r).card + ∑ Z ∈ redBall G P X r,
            (Finset.univ.filter fun Y : P ↦ (redGraph G P).Adj Z Y).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (redBall G P X r).card + ∑ _Z ∈ redBall G P X r, d :=
          Nat.add_le_add_left (Finset.sum_le_sum fun Z _ ↦ card_redNeighbors_le hw Z) _
      _ = (redBall G P X r).card * (d + 1) := by simp [Nat.mul_add, mul_one, add_comm]
      _ ≤ (d + 1) ^ r * (d + 1) := Nat.mul_le_mul_right _ ih
      _ = (d + 1) ^ (r + 1) := by rw [pow_succ]

end RedBallBasic

section RedBallEF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unique part of a partition `P` containing a vertex `v : V`. -/
noncomputable def partOf {P : Finset (Finset V)}
    (hP : _root_.SimpleGraph.IsFinsetPartition P) (v : V) : P := by
  classical
  have hv : ∃ Z ∈ P, v ∈ Z := by
    have hmem : v ∈ P.biUnion id := hP.2.2 ▸ Finset.mem_univ v
    simpa only [Finset.mem_biUnion, id_eq] using hmem
  exact ⟨Classical.choose hv, (Classical.choose_spec hv).1⟩

/-- Every vertex `v : V` belongs to its assigned part `partOf hP v`. -/
@[simp]
theorem mem_partOf {P : Finset (Finset V)} (hP : _root_.SimpleGraph.IsFinsetPartition P)
    (v : V) : v ∈ (partOf hP v).1 := by
  classical
  exact (Classical.choose_spec (show ∃ Z ∈ P, v ∈ Z by
    have hmem : v ∈ P.biUnion id := hP.2.2 ▸ Finset.mem_univ v
    simpa only [Finset.mem_biUnion, id_eq] using hmem)).2

/-- If `v ∈ Z.1` for a part `Z : P`, then `partOf hP v = Z`. -/
theorem partOf_eq_of_mem {P : Finset (Finset V)}
    (hP : _root_.SimpleGraph.IsFinsetPartition P) {v : V} {Z : P} (hv : v ∈ Z.1) :
    partOf hP v = Z := by
  by_contra hne
  exact Finset.disjoint_left.mp
    (hP.2.1 (partOf hP v).2 Z.2 (Subtype.ext_iff.not.mp hne)) (mem_partOf hP v) hv

/-- Number of quantifier-rank-`q` Ehrenfeucht–Fraïssé types of `m`-tuples inside a radius-`R`
red ball of width at most `d` over `t`-colored graphs. -/
noncomputable def redBallTypeBound (t d R q m : ℕ) : ℕ :=
  Nat.card (RankType (graphWithColors (t + (d + 1) ^ R)) q m)

private def snocIdx (m k : ℕ) (idx : Fin m ↪ Fin k) : Fin (m + 1) ↪ Fin (k + 1) where
  toFun := Fin.snoc (Fin.castSucc ∘ idx) (Fin.last k)
  inj' := by
    intro j₁ j₂ heq
    refine Fin.lastCases (fun heq ↦ ?_) (fun i₁ heq ↦ ?_) j₁ heq
    · refine Fin.lastCases (fun _ ↦ rfl) (fun i₂ heq ↦ ?_) j₂ heq
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at heq
      exact False.elim (Fin.castSucc_ne_last _ heq.symm)
    · refine Fin.lastCases (fun heq ↦ ?_) (fun i₂ heq ↦ ?_) j₂ heq
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at heq
        exact False.elim (Fin.castSucc_ne_last _ heq)
      · simp only [Fin.snoc_castSucc, Function.comp_apply] at heq
        exact congrArg Fin.castSucc (idx.injective (Fin.castSucc_injective k heq))

private lemma snocIdx_last {m k : ℕ} (idx : Fin m ↪ Fin k) :
    snocIdx m k idx (Fin.last m) = Fin.last k :=
  @Fin.snoc_last m (fun _ ↦ Fin (k + 1)) (Fin.last k) (Fin.castSucc ∘ idx)

private lemma snocIdx_castSucc {m k : ℕ} (idx : Fin m ↪ Fin k) (i : Fin m) :
    snocIdx m k idx i.castSucc = (idx i).castSucc :=
  @Fin.snoc_castSucc m (fun _ ↦ Fin (k + 1)) (Fin.last k) (Fin.castSucc ∘ idx) i

/-- Generalized multi-tuple 2-group Red-Ball Ehrenfeucht–Fraïssé lemma: for a partition `P` of
`G`-width at most `d` that is homogeneous across distinct parts for `eqv`, radius `R`, inner/outer
radii `A + 2 ^ (q + 1) ≤ B ≤ R`, and arity `m`, there is a rank-`q` type map on `m`-tuples within
red-distance `A` of `X` such that matching inside-tuples together with identical outside-tuples at
red-distance `> B` from `X` yield a `q`-round Duplicator winning strategy on `(G, eqv, col)`. -/
private lemma exists_redBall_tuple_duplicatorWins_eqv {G : SimpleGraph V} {t : ℕ}
    (eqv : V → V → Prop) (col : Fin t → Set V)
    {P : Finset (Finset V)} (hP : _root_.SimpleGraph.IsFinsetPartition P)
    (heqvP : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
      (∀ x ∈ X, ∀ y ∈ Y, eqv x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬eqv x y))
    {d : ℕ} (hw : G.partitionWidth P ≤ d) (q R A B m : ℕ)
    (hAB : A + 2 ^ (q + 1) ≤ B) (hBR : B ≤ R) (X : P) :
    ∃ κ : (Fin m → {w : V // (redGraph G P).edist X (partOf hP w) ≤ A}) →
        RankType (graphWithColors (t + (d + 1) ^ R)) q m,
      ∀ {k : ℕ} (idx : Fin m ↪ Fin k) (a b : Fin k → V)
        (ha : ∀ j : Fin m, (redGraph G P).edist X (partOf hP (a (idx j))) ≤ A)
        (hb : ∀ j : Fin m, (redGraph G P).edist X (partOf hP (b (idx j))) ≤ A),
        κ (fun j ↦ ⟨a (idx j), ha j⟩) = κ (fun j ↦ ⟨b (idx j), hb j⟩) →
        (∀ i : Fin k, i ∉ Set.range idx →
          a i = b i ∧ (B : ℕ∞) < (redGraph G P).edist X (partOf hP (a i))) →
        @DuplicatorWins (graphWithColors t) V V
          (coloredEqvGraphStructure G eqv col)
          (coloredEqvGraphStructure G eqv col) q k a b := by
  classical
  let D : ℕ := (d + 1) ^ R
  let BX : Finset P := redBall G P X R
  have hBX_card : BX.card ≤ D := card_redBall_le hw X R
  let ιX : BX ↪ Fin D := BX.equivFin.toEmbedding.trans (Fin.castLEEmb hBX_card)
  let SX : Set V := {w : V | partOf hP w ∈ BX}
  let colX : Fin (t + D) → Set SX := fun j ↦
    if h : j.1 < t then {w : SX | w.1 ∈ col ⟨j.1, h⟩}
    else {w : SX | ∃ Z : BX, ιX Z = ⟨j.1 - t, by omega⟩ ∧ partOf hP w.1 = Z.1}
  let MX : (graphWithColors (t + D)).Structure SX :=
    coloredEqvGraphStructure (G.induce SX) (fun x y : SX ↦ eqv x.1 y.1) colX
  let MG : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
  -- Equal parts from `PartialIso` in `MX`.
  have hpart_eq : ∀ {m : ℕ} {a' b' : Fin m → SX},
      @PartialIso (graphWithColors (t + D)) SX SX MX MX m a' b' →
      ∀ j : Fin m, partOf hP (a' j).1 = partOf hP (b' j).1 := by
    intro m a' b' hpi j
    let Z : BX := ⟨partOf hP (a' j).1, (a' j).2⟩
    let idxC : Fin (t + D) := ⟨t + (ιX Z).1, by have := (ιX Z).2; omega⟩
    have hrel := hpi.relMap_iff (.color idxC) (fun _ ↦ j)
    have hL : @Structure.RelMap (graphWithColors (t + D)) SX MX 1 (.color idxC)
        (a' ∘ fun _ ↦ j) := by
      change a' j ∈ colX idxC
      simp only [colX, idxC, show ¬(t + (ιX Z).1 < t) by omega, ↓reduceDIte,
        Set.mem_ofPred_eq]
      exact ⟨Z, Fin.ext (by simp), rfl⟩
    have hR := hrel.mp hL
    change b' j ∈ colX idxC at hR
    simp only [colX, idxC, show ¬(t + (ιX Z).1 < t) by omega, ↓reduceDIte,
      Set.mem_ofPred_eq] at hR
    obtain ⟨Z', hιeq, hpb⟩ := hR
    have hZeq : Z' = Z := ιX.injective (hιeq.trans (Fin.ext (by simp)))
    exact (hpb.trans (congrArg Subtype.val hZeq)).symm
  -- 2-group EF invariant.
  let Inv (n A B : ℕ) {k : ℕ} (a b : Fin k → V) : Prop :=
    A + 2 ^ (n + 1) ≤ B ∧ B ≤ R ∧
    ∃ (m : ℕ) (idx : Fin m ↪ Fin k)
      (haS : ∀ j : Fin m, a (idx j) ∈ SX) (hbS : ∀ j : Fin m, b (idx j) ∈ SX),
      (∀ j : Fin m, (redGraph G P).edist X (partOf hP (a (idx j))) ≤ A ∧
        (redGraph G P).edist X (partOf hP (b (idx j))) ≤ A) ∧
      @DuplicatorWins (graphWithColors (t + D)) SX SX MX MX n m
        (fun j ↦ ⟨a (idx j), haS j⟩) (fun j ↦ ⟨b (idx j), hbS j⟩) ∧
      (∀ i : Fin k, i ∉ Set.range idx →
        a i = b i ∧ (B : ℕ∞) < (redGraph G P).edist X (partOf hP (a i)))
  have hInv_piso : ∀ {n A B k : ℕ} {a b : Fin k → V},
      Inv n A B a b → @PartialIso (graphWithColors t) V V MG MG k a b := by
    intro n A B k a b ⟨hAB, _, m, idx, haS, hbS, hdist, hdw, hout⟩
    have hpi := hdw.partialIso
    have hAB2 : A + 2 ≤ B := by
      have : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hcross_far : ∀ (j : Fin m) (i : Fin k), i ∉ Set.range idx →
        partOf hP (a (idx j)) ≠ partOf hP (a i) ∧
        ¬(redGraph G P).Adj (partOf hP (a (idx j))) (partOf hP (a i)) := by
      intro j i hi
      have hfar : 1 < (redGraph G P).edist (partOf hP (a (idx j))) (partOf hP (a i)) := by
        by_contra hle
        rw [not_lt] at hle
        have htri : (redGraph G P).edist X (partOf hP (a i)) ≤ ((A + 1 : ℕ) : ℕ∞) :=
          calc (redGraph G P).edist X (partOf hP (a i))
              ≤ (redGraph G P).edist X (partOf hP (a (idx j))) +
                  (redGraph G P).edist (partOf hP (a (idx j))) (partOf hP (a i)) :=
                SimpleGraph.edist_triangle
            _ ≤ (A : ℕ∞) + 1 := add_le_add (hdist j).1 hle
            _ = ((A + 1 : ℕ) : ℕ∞) := by push_cast; rfl
        have hleB : ((A + 1 : ℕ) : ℕ∞) ≤ (B : ℕ∞) := by exact_mod_cast (by omega : A + 1 ≤ B)
        exact absurd (htri.trans hleB) (not_le.mpr (hout i hi).2)
      exact ⟨fun h ↦ by rw [h, SimpleGraph.edist_self] at hfar; exact not_lt_zero hfar,
        fun h ↦ (not_le.mpr hfar) (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl h))⟩
    have hcross_rel : ∀ (j : Fin m) (i : Fin k), i ∉ Set.range idx →
        (a (idx j) ≠ a i ∧ b (idx j) ≠ b i) ∧
        (G.Adj (a (idx j)) (a i) ↔ G.Adj (b (idx j)) (b i)) ∧
        (eqv (a (idx j)) (a i) ↔ eqv (b (idx j)) (b i)) ∧
        (eqv (a i) (a (idx j)) ↔ eqv (b i) (b (idx j))) := by
      intro j i hi
      obtain ⟨hpne, hnot_adj⟩ := hcross_far j i hi
      have hpeq : partOf hP (a (idx j)) = partOf hP (b (idx j)) := hpart_eq hpi j
      have habi : a i = b i := (hout i hi).1
      have hnot_mix : ¬G.IsMixedPair ((partOf hP (a (idx j))).1 : Set V)
          ((partOf hP (a i)).1 : Set V) := fun hmix ↦ hnot_adj ⟨hpne, hmix⟩
      have ha_mem : a (idx j) ∈ (partOf hP (a (idx j))).1 := mem_partOf hP _
      have hb_mem : b (idx j) ∈ (partOf hP (a (idx j))).1 := hpeq ▸ mem_partOf hP _
      have hi_mem : a i ∈ (partOf hP (a i)).1 := mem_partOf hP _
      have hpne_set : (partOf hP (a (idx j))).1 ≠ (partOf hP (a i)).1 :=
        Subtype.ext_iff.not.mp hpne
      refine ⟨⟨fun h ↦ hpne (congrArg (partOf hP) h),
          fun h ↦ hpne (by rw [hpeq, habi, h])⟩, ?_, ?_, ?_⟩
      · rw [← habi]
        constructor
        · intro h1; by_contra h2
          exact hnot_mix ⟨⟨a (idx j), ha_mem, a i, hi_mem, h1⟩,
            ⟨b (idx j), hb_mem, a i, hi_mem, h2⟩⟩
        · intro h2; by_contra h1
          exact hnot_mix ⟨⟨b (idx j), hb_mem, a i, hi_mem, h2⟩,
            ⟨a (idx j), ha_mem, a i, hi_mem, h1⟩⟩
      · rw [← habi]
        rcases heqvP _ (partOf hP _).2 _ (partOf hP _).2 hpne_set with hall | hnone
        · exact iff_of_true (hall _ ha_mem _ hi_mem) (hall _ hb_mem _ hi_mem)
        · exact iff_of_false (hnone _ ha_mem _ hi_mem) (hnone _ hb_mem _ hi_mem)
      · rw [← habi]
        rcases heqvP _ (partOf hP _).2 _ (partOf hP _).2 hpne_set.symm with hall | hnone
        · exact iff_of_true (hall _ hi_mem _ ha_mem) (hall _ hi_mem _ hb_mem)
        · exact iff_of_false (hnone _ hi_mem _ ha_mem) (hnone _ hi_mem _ hb_mem)
    refine ⟨fun i₁ i₂ ↦ ?_, fun {l} rel f ↦ ?_⟩
    · by_cases h1 : i₁ ∈ Set.range idx <;> by_cases h2 : i₂ ∈ Set.range idx
      · obtain ⟨j₁, rfl⟩ := h1; obtain ⟨j₂, rfl⟩ := h2
        simpa [Subtype.ext_iff] using hpi.eq_iff j₁ j₂
      · obtain ⟨j₁, rfl⟩ := h1
        exact iff_of_false (hcross_rel j₁ i₂ h2).1.1 (hcross_rel j₁ i₂ h2).1.2
      · obtain ⟨j₂, rfl⟩ := h2
        exact iff_of_false (hcross_rel j₂ i₁ h1).1.1.symm (hcross_rel j₂ i₁ h1).1.2.symm
      · rw [(hout i₁ h1).1, (hout i₂ h2).1]
    · cases rel with
      | color c =>
        change a (f 0) ∈ col c ↔ b (f 0) ∈ col c
        by_cases h0 : f 0 ∈ Set.range idx
        · obtain ⟨j, hj⟩ := h0
          let c' : Fin (t + D) := ⟨c.1, by have := c.2; omega⟩
          have hrel := hpi.relMap_iff (.color c') (fun _ ↦ j)
          change ⟨a (idx j), haS j⟩ ∈ colX c' ↔ ⟨b (idx j), hbS j⟩ ∈ colX c' at hrel
          simp only [colX, c', c.2, ↓reduceDIte, Set.mem_ofPred_eq, Fin.eta] at hrel
          rwa [← hj]
        · rw [(hout (f 0) h0).1]
      | adj =>
        change G.Adj (a (f 0)) (a (f 1)) ↔ G.Adj (b (f 0)) (b (f 1))
        by_cases h0 : f 0 ∈ Set.range idx <;> by_cases h1 : f 1 ∈ Set.range idx
        · obtain ⟨j₀, hj₀⟩ := h0; obtain ⟨j₁, hj₁⟩ := h1
          have hrel := hpi.relMap_iff .adj ![j₀, j₁]
          change G.Adj (a (idx j₀)) (a (idx j₁)) ↔ G.Adj (b (idx j₀)) (b (idx j₁)) at hrel
          rwa [← hj₀, ← hj₁]
        · obtain ⟨j₀, hj₀⟩ := h0
          rw [← hj₀]; exact (hcross_rel j₀ (f 1) h1).2.1
        · obtain ⟨j₁, hj₁⟩ := h1
          rw [← hj₁, G.adj_comm, G.adj_comm (u := b (f 0))]
          exact (hcross_rel j₁ (f 0) h0).2.1
        · rw [(hout (f 0) h0).1, (hout (f 1) h1).1]
      | sameOrigin =>
        change eqv (a (f 0)) (a (f 1)) ↔ eqv (b (f 0)) (b (f 1))
        by_cases h0 : f 0 ∈ Set.range idx <;> by_cases h1 : f 1 ∈ Set.range idx
        · obtain ⟨j₀, hj₀⟩ := h0; obtain ⟨j₁, hj₁⟩ := h1
          have hrel := hpi.relMap_iff .sameOrigin ![j₀, j₁]
          change eqv (a (idx j₀)) (a (idx j₁)) ↔ eqv (b (idx j₀)) (b (idx j₁)) at hrel
          rwa [← hj₀, ← hj₁]
        · obtain ⟨j₀, hj₀⟩ := h0
          rw [← hj₀]; exact (hcross_rel j₀ (f 1) h1).2.2.1
        · obtain ⟨j₁, hj₁⟩ := h1
          rw [← hj₁]; exact (hcross_rel j₁ (f 0) h0).2.2.2
        · rw [(hout (f 0) h0).1, (hout (f 1) h1).1]
  -- Induction on rounds `n`.
  have hInv_wins : ∀ (n : ℕ) {A B k : ℕ} {a b : Fin k → V},
      Inv n A B a b →
      @DuplicatorWins (graphWithColors t) V V MG MG n k a b := by
    intro n
    induction n with
    | zero =>
      intro A B k a b hInv
      exact duplicatorWins_zero.mpr (hInv_piso hInv)
    | succ n ih =>
      intro A B k a b hInv
      rw [duplicatorWins_succ]
      have hpiso := hInv_piso hInv
      obtain ⟨hAB, hBR, m, idx, haS, hbS, hdist, hdw, hout⟩ := hInv
      set M : ℕ := A + 2 ^ (n + 1)
      have hAM : M + 2 ^ (n + 1) ≤ B := by
        have : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
        omega
      have hM_le_B : M ≤ B := Nat.le_trans (Nat.le_add_right M _) hAM
      have hM_le_R : M ≤ R := hM_le_B.trans hBR
      have hA_le_M : A ≤ M := Nat.le_add_right A _
      have hstep_in : ∀ (x y : SX),
          @DuplicatorWins (graphWithColors (t + D)) SX SX MX MX n (m + 1)
            (Fin.snoc (fun j ↦ ⟨a (idx j), haS j⟩) x)
            (Fin.snoc (fun j ↦ ⟨b (idx j), hbS j⟩) y) →
          ((redGraph G P).edist X (partOf hP x.1) ≤ M ∨
            (redGraph G P).edist X (partOf hP y.1) ≤ M) →
          Inv n M B (Fin.snoc a x.1) (Fin.snoc b y.1) := by
        intro x y hxy hdist_xy
        have hpeq : partOf hP x.1 = partOf hP y.1 := by
          have := hpart_eq hxy.partialIso (Fin.last m)
          simpa using this
        have hxy_d : (redGraph G P).edist X (partOf hP x.1) ≤ M ∧
            (redGraph G P).edist X (partOf hP y.1) ≤ M := by
          rcases hdist_xy with hx | hy
          · exact ⟨hx, hpeq ▸ hx⟩
          · exact ⟨hpeq.symm ▸ hy, hy⟩
        refine ⟨hAM, hBR, m + 1, snocIdx m k idx, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · rw [snocIdx_last, Fin.snoc_last]; exact x.2
          · rw [snocIdx_castSucc, Fin.snoc_castSucc]; exact haS i
        · intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · rw [snocIdx_last, Fin.snoc_last]; exact y.2
          · rw [snocIdx_castSucc, Fin.snoc_castSucc]; exact hbS i
        · intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · rw [snocIdx_last, Fin.snoc_last, Fin.snoc_last]; exact hxy_d
          · have hle : (A : ℕ∞) ≤ M := by exact_mod_cast hA_le_M
            rw [snocIdx_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact ⟨(hdist i).1.trans hle, (hdist i).2.trans hle⟩
        · convert hxy using 1
          · funext j; apply Subtype.ext
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · dsimp only; rw [snocIdx_last, Fin.snoc_last, Fin.snoc_last]
            · dsimp only; rw [snocIdx_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          · funext j; apply Subtype.ext
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · dsimp only; rw [snocIdx_last, Fin.snoc_last, Fin.snoc_last]
            · dsimp only; rw [snocIdx_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        · intro i hi
          refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i hi
          · intro hnot; exact False.elim (hnot ⟨Fin.last m, snocIdx_last idx⟩)
          · intro hnot
            have hi₀ : i₀ ∉ Set.range idx := fun ⟨j, hj⟩ ↦
              hnot ⟨j.castSucc, (snocIdx_castSucc idx j).trans (congrArg Fin.castSucc hj)⟩
            simpa using hout i₀ hi₀
      have hstep_out : ∀ z : V, (M : ℕ∞) < (redGraph G P).edist X (partOf hP z) →
          Inv n A M (Fin.snoc a z) (Fin.snoc b z) := by
        intro z hz
        refine ⟨le_rfl, hM_le_R, m, idx.trans Fin.castSuccEmb,
          fun j ↦ by simpa using haS j, fun j ↦ by simpa using hbS j,
          fun j ↦ by simpa using hdist j, ?_, ?_⟩
        · convert hdw.mono (Nat.le_succ n) using 1
          · funext j; apply Subtype.ext; simp
          · funext j; apply Subtype.ext; simp
        · intro i hi
          refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i hi
          · intro _; simpa using And.intro (rfl : z = z) hz
          · intro hnot
            have hi₀ : i₀ ∉ Set.range idx := fun ⟨j, hj⟩ ↦ hnot ⟨j, by simp [hj]⟩
            have ho := hout i₀ hi₀
            have hMB : (M : ℕ∞) ≤ B := by exact_mod_cast hM_le_B
            simpa using And.intro ho.1 (lt_of_le_of_lt hMB ho.2)
      refine ⟨hpiso, ?_, ?_⟩
      · intro x
        by_cases hx : (redGraph G P).edist X (partOf hP x) ≤ M
        · have hxS : x ∈ SX := mem_redBall.mpr (hx.trans (by exact_mod_cast hM_le_R))
          obtain ⟨y, hy⟩ := hdw.forth ⟨x, hxS⟩
          exact ⟨y.1, ih (hstep_in ⟨x, hxS⟩ y hy (Or.inl hx))⟩
        · exact ⟨x, ih (hstep_out x (lt_of_not_ge hx))⟩
      · intro y
        by_cases hy : (redGraph G P).edist X (partOf hP y) ≤ M
        · have hyS : y ∈ SX := mem_redBall.mpr (hy.trans (by exact_mod_cast hM_le_R))
          obtain ⟨x, hx⟩ := hdw.back ⟨y, hyS⟩
          exact ⟨x.1, ih (hstep_in x ⟨y, hyS⟩ hx (Or.inr hy))⟩
        · exact ⟨y, ih (hstep_out y (lt_of_not_ge hy))⟩
  -- Define `κ` as the rank-`q` type in `MX` of an `m`-tuple within red-distance `A` of `X`.
  have hA_in_SX : ∀ w : {w : V // (redGraph G P).edist X (partOf hP w) ≤ A}, w.1 ∈ SX := fun w ↦ by
    rw [show w.1 ∈ SX ↔ partOf hP w.1 ∈ BX from Iff.rfl, mem_redBall]
    exact w.2.trans (by exact_mod_cast ((Nat.le_add_right A _).trans hAB).trans hBR)
  refine ⟨fun u ↦ @rankType (graphWithColors (t + D)) SX MX q m (fun j ↦ ⟨(u j).1, hA_in_SX (u j)⟩),
    fun {k} idx a b ha hb hκ hout ↦ ?_⟩
  have hdw0 : @DuplicatorWins (graphWithColors (t + D)) SX SX MX MX q m
      (fun j ↦ ⟨a (idx j), hA_in_SX ⟨a (idx j), ha j⟩⟩)
      (fun j ↦ ⟨b (idx j), hA_in_SX ⟨b (idx j), hb j⟩⟩) :=
    (@rankType_eq_iff (graphWithColors (t + D)) SX SX MX MX q m _ _).mp hκ
  exact hInv_wins q (A := A) (B := B) ⟨hAB, hBR, m, idx,
    fun j ↦ hA_in_SX ⟨a (idx j), ha j⟩, fun j ↦ hA_in_SX ⟨b (idx j), hb j⟩,
    fun j ↦ ⟨ha j, hb j⟩, hdw0, hout⟩

/-- Multi-tuple 2-group Red-Ball First-Order Equivalence with clone equivalence: in a `t`-colored
graph `(G, eqv, col)` with an `eqv`-homogeneous partition `P` of `G`-width at most `d`, if
`A + 2 ^ (q + 1) ≤ B ≤ R`, then `m`-tuples within red-distance `A` of a part `X : P` admit a
coloring into `Fin (redBallTypeBound t d R q m)` such that two `k`-tuples agreeing outside `idx`
(at red-distance `> B` from `X`) and sharing the same inside-color realize the exact same
first-order formulas of quantifier rank at most `q`. -/
theorem exists_redBall_tuple_formula_iff_eqv {G : SimpleGraph V} {t : ℕ}
    (eqv : V → V → Prop) (col : Fin t → Set V)
    {P : Finset (Finset V)} (hP : _root_.SimpleGraph.IsFinsetPartition P)
    (heqvP : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
      (∀ x ∈ X, ∀ y ∈ Y, eqv x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬eqv x y))
    {d : ℕ} (hw : G.partitionWidth P ≤ d) (q R A B m : ℕ)
    (hAB : A + 2 ^ (q + 1) ≤ B) (hBR : B ≤ R) (X : P) :
    ∃ κ : (Fin m → {w : V // (redGraph G P).edist X (partOf hP w) ≤ A}) →
        Fin (redBallTypeBound t d R q m),
      ∀ {k : ℕ} (φ : (graphWithColors t).Formula (Fin k)),
        Cslib.Logic.FO.quantifierRank φ ≤ q →
        ∀ (idx : Fin m ↪ Fin k) (a b : Fin k → V)
          (ha : ∀ j : Fin m, (redGraph G P).edist X (partOf hP (a (idx j))) ≤ A)
          (hb : ∀ j : Fin m, (redGraph G P).edist X (partOf hP (b (idx j))) ≤ A),
          κ (fun j ↦ ⟨a (idx j), ha j⟩) = κ (fun j ↦ ⟨b (idx j), hb j⟩) →
          (∀ i : Fin k, i ∉ Set.range idx →
            a i = b i ∧ (B : ℕ∞) < (redGraph G P).edist X (partOf hP (a i))) →
          (@FirstOrder.Language.Formula.Realize _ V
              (coloredEqvGraphStructure G eqv col) _ φ a ↔
            @FirstOrder.Language.Formula.Realize _ V
              (coloredEqvGraphStructure G eqv col) _ φ b) := by
  classical
  obtain ⟨κ₀, hκ₀⟩ :=
    exists_redBall_tuple_duplicatorWins_eqv eqv col hP heqvP hw q R A B m hAB hBR X
  have := graphWithColors_isRelational (t + (d + 1) ^ R)
  have := graphWithColors_finite_relations (t + (d + 1) ^ R)
  have : Finite (RankType (graphWithColors (t + (d + 1) ^ R)) q m) :=
    RankType.finite (L := graphWithColors (t + (d + 1) ^ R)) q m
  let e : RankType (graphWithColors (t + (d + 1) ^ R)) q m ≃ Fin (redBallTypeBound t d R q m) :=
    Finite.equivFin (RankType (graphWithColors (t + (d + 1) ^ R)) q m)
  refine ⟨fun u ↦ e (κ₀ u), fun {k} φ hq idx a b ha hb hκ hout ↦ ?_⟩
  let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
  have := graphWithColors_isRelational t
  have hdw := hκ₀ idx a b ha hb (e.injective hκ) hout
  exact hdw.formula_realize_iff hq

/-- Multi-tuple 2-group Red-Ball First-Order Equivalence: in a `t`-colored graph `(G, col)` with a
partition `P` of `G`-width at most `d`, if `A + 2 ^ (q + 1) ≤ B ≤ R`, then `m`-tuples within
red-distance `A` of a part `X : P` admit a coloring into `Fin (redBallTypeBound t d R q m)` such
that two `k`-tuples agreeing outside `idx` (at red-distance `> B` from `X`) and sharing the same
inside-color realize the exact same first-order formulas of quantifier rank at most `q`. -/
theorem exists_redBall_tuple_formula_iff {G : SimpleGraph V} {t : ℕ} (col : Fin t → Set V)
    {P : Finset (Finset V)} (hP : _root_.SimpleGraph.IsFinsetPartition P)
    {d : ℕ} (hw : G.partitionWidth P ≤ d) (q R A B m : ℕ)
    (hAB : A + 2 ^ (q + 1) ≤ B) (hBR : B ≤ R) (X : P) :
    ∃ κ : (Fin m → {w : V // (redGraph G P).edist X (partOf hP w) ≤ A}) →
        Fin (redBallTypeBound t d R q m),
      ∀ {k : ℕ} (φ : (graphWithColors t).Formula (Fin k)),
        Cslib.Logic.FO.quantifierRank φ ≤ q →
        ∀ (idx : Fin m ↪ Fin k) (a b : Fin k → V)
          (ha : ∀ j : Fin m, (redGraph G P).edist X (partOf hP (a (idx j))) ≤ A)
          (hb : ∀ j : Fin m, (redGraph G P).edist X (partOf hP (b (idx j))) ≤ A),
          κ (fun j ↦ ⟨a (idx j), ha j⟩) = κ (fun j ↦ ⟨b (idx j), hb j⟩) →
          (∀ i : Fin k, i ∉ Set.range idx →
            a i = b i ∧ (B : ℕ∞) < (redGraph G P).edist X (partOf hP (a i))) →
          (@FirstOrder.Language.Formula.Realize _ V (coloredGraphStructure G col) _ φ a ↔
            @FirstOrder.Language.Formula.Realize _ V (coloredGraphStructure G col) _ φ b) :=
  exists_redBall_tuple_formula_iff_eqv (· = ·) col hP
    (fun _ hX _ hY hne ↦ Or.inr fun _ hx _ hy heq ↦
      Finset.disjoint_left.mp (hP.2.1 hX hY hne) hx (heq ▸ hy))
    hw q R A B m hAB hBR X

/-- Single-vertex specialization of `exists_redBall_tuple_duplicatorWins_eqv` for `u₁, u₂ ∈ X` and
`v` at red-distance strictly greater than `2 ^ (q + 1)` from `X`. -/
private lemma exists_redBall_rankLabel_eqv {G : SimpleGraph V} {t : ℕ}
    (eqv : V → V → Prop) (col : Fin t → Set V)
    {P : Finset (Finset V)} (hP : _root_.SimpleGraph.IsFinsetPartition P)
    (heqvP : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
      (∀ x ∈ X, ∀ y ∈ Y, eqv x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬eqv x y))
    {d : ℕ} (hw : G.partitionWidth P ≤ d) (q : ℕ) (X : P) :
    ∃ κ : X.1 → RankType (graphWithColors (t + (d + 1) ^ (2 ^ (q + 1)))) q 1,
      ∀ (u₁ u₂ : X.1) (v : V),
        κ u₁ = κ u₂ →
        ((2 ^ (q + 1) : ℕ) : ℕ∞) < (redGraph G P).edist X (partOf hP v) →
        @DuplicatorWins (graphWithColors t) V V
          (coloredEqvGraphStructure G eqv col)
          (coloredEqvGraphStructure G eqv col) q 2
          ![u₁.1, v] ![u₂.1, v] := by
  obtain ⟨κ₀, hκ₀⟩ := exists_redBall_tuple_duplicatorWins_eqv eqv col hP heqvP hw q (2 ^ (q + 1)) 0
    (2 ^ (q + 1)) 1 (by simp) le_rfl X
  have hX0 : ∀ u : X.1, (redGraph G P).edist X (partOf hP u.1) ≤ (0 : ℕ) := fun u ↦ by
    rw [partOf_eq_of_mem hP u.2]; simp
  refine ⟨fun u ↦ κ₀ (fun _ ↦ ⟨u.1, hX0 u⟩), fun u₁ u₂ v hκ hfar ↦ ?_⟩
  refine hκ₀ ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩ ![u₁.1, v] ![u₂.1, v]
    (fun j ↦ by fin_cases j; exact hX0 u₁) (fun j ↦ by fin_cases j; exact hX0 u₂)
    (by convert hκ using 2 <;> (funext j; fin_cases j; rfl)) fun i hi ↦ ?_
  fin_cases i
  · exact False.elim (hi ⟨0, rfl⟩)
  · exact ⟨rfl, hfar⟩

/-! ### 4. Monotone Coarsening and Single-Step Interpolation -/

/-- Contracting one coarsening step `Q → Q'` (where `Q'` coarsens `Q` and each part of `Q'` splits
into at most `M` parts of `Q`) by single merges preserves the width bound
`M * (H.partitionWidth Q' + 1)`. -/
private lemma exists_contractionChain_between (H : SimpleGraph V)
    {Q Q' : Finset (Finset V)} {M : ℕ}
    (hQ : _root_.SimpleGraph.IsFinsetPartition Q)
    (hQ' : _root_.SimpleGraph.IsFinsetPartition Q')
    (hcoarsen : ∀ A ∈ Q, ∃ B ∈ Q', A ⊆ B)
    (hsplit : ∀ B ∈ Q', (Q.filter fun A ↦ A ⊆ B).card ≤ M) :
    ∃ (chain : List (Finset (Finset V))) (h0 : chain ≠ []),
      chain.head h0 = Q ∧
      chain.getLast? = some Q' ∧
      (∀ R ∈ chain, _root_.SimpleGraph.IsFinsetPartition R) ∧
      _root_.SimpleGraph.IsContractionChain chain ∧
      H.contractionSeqWidth chain ≤ M * (H.partitionWidth Q' + 1) := by
  classical
  have hwidth : ∀ (R : Finset (Finset V)),
      _root_.SimpleGraph.IsFinsetPartition R →
      (∀ A ∈ R, ∃ B ∈ Q', A ⊆ B) →
      (∀ B ∈ Q', (R.filter fun A ↦ A ⊆ B).card ≤ M) →
      H.partitionWidth R ≤ M * (H.partitionWidth Q' + 1) := by
    intro R hR hR_c hR_s
    rw [_root_.SimpleGraph.partitionWidth_le_iff]
    intro A hA; obtain ⟨B, hBQ', hAB⟩ := hR_c A hA
    have hsub : H.partitionMixedNeighbors R A ⊆
        (insert B (H.partitionMixedNeighbors Q' B)).biUnion fun B' ↦
          R.filter fun A' ↦ A' ⊆ B' := by
      intro A' hA'; rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hA'
      obtain ⟨hA'R, _, hmix⟩ := hA'; obtain ⟨B', hB'Q', hA'B'⟩ := hR_c A' hA'R
      refine Finset.mem_biUnion.mpr ⟨B', ?_, Finset.mem_filter.mpr ⟨hA'R, hA'B'⟩⟩
      by_cases hBB' : B' = B
      · exact Finset.mem_insert.mpr (Or.inl hBB')
      · refine Finset.mem_insert.mpr (Or.inr (H.mem_partitionMixedNeighbors.mpr ⟨hB'Q', hBB', ?_⟩))
        obtain ⟨⟨x₁, hx₁, y₁, hy₁, h1⟩, ⟨x₂, hx₂, y₂, hy₂, h2⟩⟩ := hmix
        exact ⟨⟨x₁, hAB hx₁, y₁, hA'B' hy₁, h1⟩, ⟨x₂, hAB hx₂, y₂, hA'B' hy₂, h2⟩⟩
    calc H.partitionMixedDegree R A
        ≤ ((insert B (H.partitionMixedNeighbors Q' B)).biUnion fun B' ↦
            R.filter fun A' ↦ A' ⊆ B').card := Finset.card_le_card hsub
      _ ≤ ∑ B' ∈ insert B (H.partitionMixedNeighbors Q' B),
            (R.filter fun A' ↦ A' ⊆ B').card := Finset.card_biUnion_le
      _ ≤ ∑ _B' ∈ insert B (H.partitionMixedNeighbors Q' B), M :=
          Finset.sum_le_sum fun B' hB' ↦ by
            rcases Finset.mem_insert.mp hB' with rfl | hB'm
            · exact hR_s B' hBQ'
            · exact hR_s B' (H.mem_partitionMixedNeighbors.mp hB'm).1
      _ = (insert B (H.partitionMixedNeighbors Q' B)).card * M := by simp
      _ ≤ (H.partitionMixedDegree Q' B + 1) * M :=
          Nat.mul_le_mul_right M (Finset.card_insert_le _ _)
      _ ≤ (H.partitionWidth Q' + 1) * M :=
          Nat.mul_le_mul_right M (Nat.add_le_add_right (Finset.le_sup hBQ') 1)
      _ = M * (H.partitionWidth Q' + 1) := Nat.mul_comm _ _
  let Inv : Finset (Finset V) → Prop := fun R ↦ ∀ B ∈ Q', (R.filter fun A ↦ A ⊆ B).card ≤ M
  have hInv_step : ∀ {R : Finset (Finset V)}, _root_.SimpleGraph.IsFinsetPartition R →
      (∀ A ∈ R, ∃ B ∈ Q', A ⊆ B) → Inv R →
      ∀ B₀ ∈ Q', ∀ A₁ ∈ R, ∀ A₂ ∈ R, A₁ ≠ A₂ → A₁ ⊆ B₀ → A₂ ⊆ B₀ →
        Inv (insert (A₁ ∪ A₂) ((R.erase A₁).erase A₂)) := by
    intro R hR _ hRs B₀ hB₀Q' A₁ hA₁R A₂ hA₂R _ hA₁B₀ hA₂B₀ B hBQ'
    let R₁ : Finset (Finset V) := insert (A₁ ∪ A₂) ((R.erase A₁).erase A₂)
    by_cases hBB₀ : B = B₀
    · subst hBB₀
      let f : Finset V → Finset V := fun A ↦ if A = A₁ ∪ A₂ then A₁ else A
      refine (Finset.card_le_card_of_injOn f (fun A hA ↦ ?_) (fun X₁ hX₁ X₂ hX₂ heq ↦ ?_)).trans
        (hRs B hBQ')
      · obtain ⟨hAR₁, hAB⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
        rw [Finset.mem_coe]; dsimp only [f]
        split_ifs with hU
        · exact Finset.mem_filter.mpr ⟨hA₁R, hA₁B₀⟩
        · rcases Finset.mem_insert.mp hAR₁ with hEqU | hAer
          · exact False.elim (hU hEqU)
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hAer), hAB⟩
      · obtain ⟨h1R₁, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hX₁)
        obtain ⟨h2R₁, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hX₂)
        dsimp only [f] at heq
        split_ifs at heq with h1 h2
        · exact h1.trans h2.symm
        · rcases Finset.mem_insert.mp h2R₁ with rfl | hAer
          · exact False.elim (h2 rfl)
          · exact False.elim (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hAer) heq.symm)
        · rcases Finset.mem_insert.mp h1R₁ with rfl | hAer
          · exact False.elim (h1 rfl)
          · exact False.elim (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hAer) heq)
        · exact heq
    · have hsub : (R₁.filter fun A ↦ A ⊆ B) ⊆ R.filter fun A ↦ A ⊆ B := by
        intro A hA; obtain ⟨hAR₁, hAB⟩ := Finset.mem_filter.mp hA
        rcases Finset.mem_insert.mp hAR₁ with rfl | hAer
        · obtain ⟨x, hx⟩ := hR.1 A₁ hA₁R
          exact False.elim (Finset.disjoint_left.mp (hQ'.2.1 hBQ' hB₀Q' hBB₀)
            (hAB (Finset.mem_union_left _ hx)) (hA₁B₀ hx))
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hAer), hAB⟩
      exact (Finset.card_le_card hsub).trans (hRs B hBQ')
  obtain ⟨chain, h0, hhd, hlast, hprops, hch⟩ :=
    exists_contractionChain_of_coarsen Inv hQ hQ' hcoarsen hsplit hInv_step
  refine ⟨chain, h0, hhd, hlast, fun R hR ↦ (hprops R hR).1, hch, ?_⟩
  rw [_root_.SimpleGraph.contractionSeqWidth_le_iff]
  intro R hR; obtain ⟨hRp, hRc, hRI⟩ := hprops R hR; exact hwidth R hRp hRc hRI

end RedBallEF

/-- Explicit twin-width upper bound for a binary first-order interpretation of quantifier rank `q`
over a `t`-colored graph of twin-width at most `d`. -/
noncomputable def foInterpretTwinWidthBound (d t q : ℕ) : ℕ :=
  let D := (d + 1) ^ (2 ^ (q + 1))
  let _ : Finite (Σ l, (graphWithColors (t + D)).Relations l) :=
    graphWithColors_finite_relations (t + D)
  let K := Nat.card (RankType (graphWithColors (t + D)) q 1)
  max (2 * K * (K * D + 1)) K

/-- Any symmetric irreflexive binary first-order formula `φ` over `graphWithColors t` interprets a
graph of bounded twin-width `foInterpretTwinWidthBound d t (quantifierRank φ)` on every finite
colored graph `(G, eqv, col)` satisfying `HasEqvTwinWidthLe G eqv d`. -/
theorem hasTwinWidthLe_interpret_of_hasEqvTwinWidthLe {V : Type*} {G : SimpleGraph V} {d t : ℕ}
    (eqv : V → V → Prop) (hG : HasEqvTwinWidthLe G eqv d) (col : Fin t → Set V)
    (φ : (graphWithColors t).Formula (Fin 2))
    (H : SimpleGraph V)
    (hH : ∀ u v : V, H.Adj u v ↔
      @FirstOrder.Language.Formula.Realize _ V
        (coloredEqvGraphStructure G eqv col) _ φ ![u, v]) :
    _root_.SimpleGraph.HasTwinWidthLe H (foInterpretTwinWidthBound d t (quantifierRank φ)) := by
  classical
  obtain ⟨instFV, instDV, seq, hseq, hw, heqv_seq⟩ := hG
  have hseq' : _root_.SimpleGraph.IsContractionSeq seq := by convert hseq
  obtain ⟨h0, hhead, hparts, hchain, hlast⟩ := hseq'
  let q : ℕ := quantifierRank φ
  let R : ℕ := 2 ^ (q + 1)
  let D : ℕ := (d + 1) ^ R
  have : (graphWithColors t).IsRelational := graphWithColors_isRelational t
  have : Finite (Σ l, (graphWithColors (t + D)).Relations l) :=
    graphWithColors_finite_relations (t + D)
  have : Finite (RankType (graphWithColors (t + D)) q 1) := inferInstance
  let K : ℕ := Nat.card (RankType (graphWithColors (t + D)) q 1)
  let B : ℕ := foInterpretTwinWidthBound d t q
  have hB_ge1 : 2 * K * (K * D + 1) ≤ B := le_max_left _ _
  have hB_ge2 : K ≤ B := le_max_right _ _
  let eqAt (P : Finset (Finset V)) (hP : _root_.SimpleGraph.IsFinsetPartition P) (u v : V) : Prop :=
    partOf hP u = partOf hP v ∧
      ∀ Y : P, (R : ℕ∞) < (redGraph G P).edist (partOf hP u) Y →
        ∀ w ∈ Y.1, H.Adj u w ↔ H.Adj v w
  let refineP (P : Finset (Finset V)) (hP : _root_.SimpleGraph.IsFinsetPartition P) :
      Finset (Finset V) :=
    Finset.univ.image fun u : V ↦ Finset.univ.filter fun v : V ↦ eqAt P hP u v
  have heqAt_refl : ∀ P hP u, eqAt P hP u u := fun _ _ _ ↦ ⟨rfl, fun _ _ _ _ ↦ Iff.rfl⟩
  have heqAt_symm : ∀ P hP u v, eqAt P hP u v → eqAt P hP v u := fun P hP u v ⟨hp, h⟩ ↦
    ⟨hp.symm, fun Y hfar w hw ↦ (h Y (hp ▸ hfar) w hw).symm⟩
  have heqAt_trans : ∀ P hP u v w, eqAt P hP u v → eqAt P hP v w → eqAt P hP u w :=
    fun P hP u v w ⟨hp1, h1⟩ ⟨hp2, h2⟩ ↦
      ⟨hp1.trans hp2, fun Y hfar z hz ↦ (h1 Y hfar z hz).trans (h2 Y (hp1 ▸ hfar) z hz)⟩
  have hrefine_part : ∀ P hP, _root_.SimpleGraph.IsFinsetPartition (refineP P hP) := by
    intro P hP; refine ⟨?_, ?_, ?_⟩
    · intro A hA; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqAt_refl P hP u⟩⟩
    · intro A hA A' hA' hne
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA'
      change Disjoint _ _; rw [Finset.disjoint_left]; intro w hwu hwv
      have huv := heqAt_trans P hP u w v (Finset.mem_filter.mp hwu).2
        (heqAt_symm P hP v w (Finset.mem_filter.mp hwv).2)
      apply hne; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ heqAt_trans P hP v u z (heqAt_symm P hP u v huv) h,
        fun h ↦ heqAt_trans P hP u v z huv h⟩
    · ext u; simp only [refineP, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
        id_eq, iff_true]
      exact ⟨Finset.univ.filter fun v ↦ eqAt P hP u v, ⟨u, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqAt_refl P hP u⟩⟩
  have hrefine_sub : ∀ P hP A, A ∈ refineP P hP → ∃ X ∈ P, A ⊆ X := by
    intro P hP A hA; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨(partOf hP u).1, (partOf hP u).2, fun v hv ↦
      (Finset.mem_filter.mp hv).2.1 ▸ mem_partOf hP v⟩
  have hrefine_split : ∀ P hP,
      (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
        (∀ x ∈ X, ∀ y ∈ Y, eqv x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬eqv x y)) →
      G.partitionWidth P ≤ d →
      ∀ X ∈ P, ((refineP P hP).filter fun A ↦ A ⊆ X).card ≤ K := by
    intro P hP heqvP hwP X hXP
    obtain ⟨κ, hκ⟩ := exists_redBall_rankLabel_eqv eqv col hP heqvP hwP q ⟨X, hXP⟩
    let _ : Fintype (RankType (graphWithColors (t + D)) q 1) := Fintype.ofFinite _
    have hK_eq : K = (Finset.univ : Finset (RankType (graphWithColors (t + D)) q 1)).card := by
      simp [K, Nat.card_eq_fintype_card]
    rw [hK_eq]
    have hpick : ∀ A ∈ (refineP P hP).filter fun A ↦ A ⊆ X, ∃ u : X, u.1 ∈ A := by
      intro A hA; obtain ⟨hAref, hAX⟩ := Finset.mem_filter.mp hA
      obtain ⟨u, hu⟩ := (hrefine_part P hP).1 A hAref; exact ⟨⟨u, hAX hu⟩, hu⟩
    choose fU hfU using hpick
    let g : Finset V → RankType (graphWithColors (t + D)) q 1 := fun A ↦
      if hA : A ∈ (refineP P hP).filter fun A ↦ A ⊆ X then κ (fU A hA)
      else κ ⟨Classical.choose (hP.1 X hXP), Classical.choose_spec (hP.1 X hXP)⟩
    refine Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
    have hA₁' : A₁ ∈ (refineP P hP).filter fun A ↦ A ⊆ X := Finset.mem_coe.mp hA₁
    have hA₂' : A₂ ∈ (refineP P hP).filter fun A ↦ A ⊆ X := Finset.mem_coe.mp hA₂
    dsimp only [g] at heq; rw [dite_eq_left hA₁', dite_eq_left hA₂'] at heq
    have hpe1 : partOf hP (fU A₁ hA₁').1 = ⟨X, hXP⟩ := partOf_eq_of_mem hP (fU A₁ hA₁').2
    have hpe2 : partOf hP (fU A₂ hA₂').1 = ⟨X, hXP⟩ := partOf_eq_of_mem hP (fU A₂ hA₂').2
    have heq12 : eqAt P hP (fU A₁ hA₁').1 (fU A₂ hA₂').1 := by
      refine ⟨hpe1.trans hpe2.symm, fun Y hfar w hw ↦ ?_⟩
      have hpw : partOf hP w = Y := partOf_eq_of_mem hP hw
      have hdw := hκ (fU A₁ hA₁') (fU A₂ hA₂') w heq (by rwa [hpw, ← hpe1])
      rw [hH, hH]
      exact @DuplicatorWins.formula_realize_iff (graphWithColors t) V V
        (coloredEqvGraphStructure G eqv col) (coloredEqvGraphStructure G eqv col)
        _ q 2 _ _ hdw φ le_rfl
    obtain ⟨u₁, _, hA₁eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA₁').1
    obtain ⟨u₂, _, hA₂eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA₂').1
    have h1 := (Finset.mem_filter.mp (hA₁eq.symm ▸ hfU A₁ hA₁' :
      (fU A₁ hA₁').1 ∈ Finset.univ.filter fun v ↦ eqAt P hP u₁ v)).2
    have h2 := (Finset.mem_filter.mp (hA₂eq.symm ▸ hfU A₂ hA₂' :
      (fU A₂ hA₂').1 ∈ Finset.univ.filter fun v ↦ eqAt P hP u₂ v)).2
    have hu12 := heqAt_trans P hP u₁ (fU A₁ hA₁').1 u₂ h1
      (heqAt_trans P hP _ (fU A₂ hA₂').1 u₂ heq12 (heqAt_symm P hP _ _ h2))
    rw [← hA₁eq, ← hA₂eq]
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ heqAt_trans P hP u₂ u₁ z (heqAt_symm P hP _ _ hu12) h,
      fun h ↦ heqAt_trans P hP u₁ u₂ z hu12 h⟩
  have hrefine_width : ∀ P hP,
      (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
        (∀ x ∈ X, ∀ y ∈ Y, eqv x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬eqv x y)) →
      G.partitionWidth P ≤ d → H.partitionWidth (refineP P hP) ≤ K * D := by
    intro P hP heqvP hwP
    rw [_root_.SimpleGraph.partitionWidth_le_iff]; intro A hA
    obtain ⟨X, hXP, hAX⟩ := hrefine_sub P hP A hA
    have heq_mem : ∀ {B : Finset V} {u x₁ x₂ : V},
        B = Finset.univ.filter (eqAt P hP u) → x₁ ∈ B → x₂ ∈ B → eqAt P hP x₁ x₂ :=
      fun h hx1 hx2 ↦ heqAt_trans P hP _ _ _
        (heqAt_symm P hP _ _ (Finset.mem_filter.mp (h ▸ hx1)).2)
        (Finset.mem_filter.mp (h ▸ hx2)).2
    have hsub : H.partitionMixedNeighbors (refineP P hP) A ⊆
        (redBall G P ⟨X, hXP⟩ R).biUnion fun Y ↦ (refineP P hP).filter fun A' ↦ A' ⊆ Y.1 := by
      intro A' hA'; rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hA'
      obtain ⟨hA'ref, _, hmix⟩ := hA'; obtain ⟨Y, hYP, hA'Y⟩ := hrefine_sub P hP A' hA'ref
      refine Finset.mem_biUnion.mpr ⟨⟨Y, hYP⟩, ?_, Finset.mem_filter.mpr ⟨hA'ref, hA'Y⟩⟩
      rw [mem_redBall]; by_contra hfar; rw [not_le] at hfar
      obtain ⟨u₀, _, hAeq⟩ := Finset.mem_image.mp hA
      obtain ⟨v₀, _, hA'eq⟩ := Finset.mem_image.mp hA'ref
      obtain ⟨⟨x₁, hx₁, y₁, hy₁, hadj1⟩, ⟨x₂, hx₂, y₂, hy₂, hnot2⟩⟩ := hmix
      have h1 : H.Adj x₂ y₁ := ((heq_mem hAeq.symm hx₁ hx₂).2 ⟨Y, hYP⟩
        (partOf_eq_of_mem hP (Z := ⟨X, hXP⟩) (hAX hx₁) ▸ hfar) y₁ (hA'Y hy₁)).mp hadj1
      exact hnot2 ((heq_mem hA'eq.symm hy₁ hy₂).2 ⟨X, hXP⟩
        (by rw [partOf_eq_of_mem hP (Z := ⟨Y, hYP⟩) (hA'Y hy₁), SimpleGraph.edist_comm]; exact hfar)
        x₂ (hAX hx₂) |>.mp h1.symm).symm
    calc H.partitionMixedDegree (refineP P hP) A
        ≤ ((redBall G P ⟨X, hXP⟩ R).biUnion fun Y ↦
            (refineP P hP).filter fun A' ↦ A' ⊆ Y.1).card := Finset.card_le_card hsub
      _ ≤ ∑ Y ∈ redBall G P ⟨X, hXP⟩ R,
            ((refineP P hP).filter fun A' ↦ A' ⊆ Y.1).card := Finset.card_biUnion_le
      _ ≤ ∑ _Y ∈ redBall G P ⟨X, hXP⟩ R, K :=
          Finset.sum_le_sum fun Y _ ↦ hrefine_split P hP heqvP hwP Y.1 Y.2
      _ = (redBall G P ⟨X, hXP⟩ R).card * K := by simp
      _ ≤ D * K := Nat.mul_le_mul_right K (card_redBall_le hwP ⟨X, hXP⟩ R)
      _ = K * D := Nat.mul_comm _ _
  have hrefine_step : ∀ {P P' : Finset (Finset V)}
      (hP : _root_.SimpleGraph.IsFinsetPartition P)
      (hP' : _root_.SimpleGraph.IsFinsetPartition P'),
      (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
        (∀ x ∈ X, ∀ y ∈ Y, eqv x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬eqv x y)) →
      G.partitionWidth P ≤ d → _root_.SimpleGraph.IsContractionStep P P' →
      (∀ A ∈ refineP P hP, ∃ A' ∈ refineP P' hP', A ⊆ A') ∧
      (∀ A' ∈ refineP P' hP', ((refineP P hP).filter fun A ↦ A ⊆ A').card ≤ 2 * K) := by
    intro P P' hP hP' heqvP hwP ⟨X₁, hX₁, X₂, hX₂, hne12, hmemP'⟩
    have hsubP : ∀ Z ∈ P, ∃ W ∈ P', Z ⊆ W := fun Z hZ ↦
      if h1 : Z = X₁ then ⟨X₁ ∪ X₂, (hmemP' _).mpr (Or.inl rfl), h1 ▸ Finset.subset_union_left⟩
      else if h2 : Z = X₂ then
        ⟨X₁ ∪ X₂, (hmemP' _).mpr (Or.inl rfl), h2 ▸ Finset.subset_union_right⟩
      else ⟨Z, (hmemP' Z).mpr (Or.inr ⟨hZ, h1, h2⟩), Finset.Subset.rfl⟩
    choose π hπmem hπsub using hsubP
    let π' (Z : P) : P' := ⟨π Z.1 Z.2, hπmem Z.1 Z.2⟩
    have hπ_partOf (v : V) : π' (partOf hP v) = partOf hP' v :=
      (partOf_eq_of_mem hP' (hπsub _ _ (mem_partOf hP v))).symm
    have hπ_edist : ∀ Z₁ Z₂ : P,
        (redGraph G P').edist (π' Z₁) (π' Z₂) ≤ (redGraph G P).edist Z₁ Z₂ := by
      intro Z₁ Z₂
      by_cases htop : (redGraph G P).edist Z₁ Z₂ = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop; rw [← hp]; clear hp htop
        induction p with
        | nil => simp
        | @cons A B C hAB q ih =>
          have hstep_e : (redGraph G P').edist (π' A) (π' B) ≤ 1 := by
            rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
            by_cases heq : π' A = π' B
            · exact Or.inr heq
            · obtain ⟨⟨x₁, hx₁, y₁, hy₁, h1⟩, ⟨x₂, hx₂, y₂, hy₂, h2⟩⟩ := hAB.2
              exact Or.inl ⟨heq, ⟨x₁, hπsub _ _ hx₁, y₁, hπsub _ _ hy₁, h1⟩,
                ⟨x₂, hπsub _ _ hx₂, y₂, hπsub _ _ hy₂, h2⟩⟩
          calc (redGraph G P').edist (π' A) (π' C)
              ≤ (redGraph G P').edist (π' A) (π' B) + (redGraph G P').edist (π' B) (π' C) :=
                SimpleGraph.edist_triangle
            _ ≤ 1 + q.length := add_le_add hstep_e ih
            _ = ((q.length + 1 : ℕ) : ℕ∞) := by push_cast; ring
    have heq_mono : ∀ u v : V, eqAt P hP u v → eqAt P' hP' u v := by
      intro u v ⟨hpu, hfar⟩
      refine ⟨by rw [← hπ_partOf u, ← hπ_partOf v, hpu], fun Y' hfar' w hw ↦ ?_⟩
      have hdist_le := hπ_edist (partOf hP u) (partOf hP w)
      rw [hπ_partOf u, hπ_partOf w, partOf_eq_of_mem hP' hw] at hdist_le
      exact hfar (partOf hP w) (lt_of_lt_of_le hfar' hdist_le) w (mem_partOf hP w)
    constructor
    · intro A hA; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨Finset.univ.filter fun v ↦ eqAt P' hP' u v,
        Finset.mem_image_of_mem _ (Finset.mem_univ u), fun v hv ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_mono u v (Finset.mem_filter.mp hv).2⟩⟩
    · intro A' hA'; obtain ⟨W, hWP', hA'W⟩ := hrefine_sub P' hP' A' hA'
      rcases (hmemP' W).mp hWP' with rfl | ⟨hWP, _, _⟩
      · have hsub : ((refineP P hP).filter fun A ↦ A ⊆ A') ⊆
            ((refineP P hP).filter fun A ↦ A ⊆ X₁) ∪
            ((refineP P hP).filter fun A ↦ A ⊆ X₂) := by
          intro A hA; obtain ⟨hAref, hAA'⟩ := Finset.mem_filter.mp hA
          obtain ⟨Z, hZP, hAZ⟩ := hrefine_sub P hP A hAref
          obtain ⟨z, hz⟩ := (hrefine_part P hP).1 A hAref
          have hmem_sub {X : Finset V} (hXP : X ∈ P) (hzX : z ∈ X) :
              A ∈ (refineP P hP).filter fun A ↦ A ⊆ X := by
            have hZX : Z = X :=
              by_contra fun hne ↦ Finset.disjoint_left.mp (hP.2.1 hZP hXP hne) (hAZ hz) hzX
            exact Finset.mem_filter.mpr ⟨hAref, hZX ▸ hAZ⟩
          rcases Finset.mem_union.mp (hA'W (hAA' hz)) with h1 | h2
          · exact Finset.mem_union_left _ (hmem_sub hX₁ h1)
          · exact Finset.mem_union_right _ (hmem_sub hX₂ h2)
        calc ((refineP P hP).filter fun A ↦ A ⊆ A').card
            ≤ (((refineP P hP).filter fun A ↦ A ⊆ X₁) ∪
                ((refineP P hP).filter fun A ↦ A ⊆ X₂)).card := Finset.card_le_card hsub
          _ ≤ ((refineP P hP).filter fun A ↦ A ⊆ X₁).card +
                ((refineP P hP).filter fun A ↦ A ⊆ X₂).card := Finset.card_union_le _ _
          _ ≤ K + K := Nat.add_le_add (hrefine_split P hP heqvP hwP X₁ hX₁)
              (hrefine_split P hP heqvP hwP X₂ hX₂)
          _ = 2 * K := by omega
      · have hsub : ((refineP P hP).filter fun A ↦ A ⊆ A') ⊆
            (refineP P hP).filter fun A ↦ A ⊆ W := fun A hA ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1,
            (Finset.mem_filter.mp hA).2.trans hA'W⟩
        exact (Finset.card_le_card hsub).trans
          ((hrefine_split P hP heqvP hwP W hWP).trans (by omega))
  have hstitch : ∀ (l : List (Finset (Finset V))) (hl0 : l ≠ [])
      (hlp : ∀ P ∈ l, _root_.SimpleGraph.IsFinsetPartition P)
      (hlw : ∀ P ∈ l, G.partitionWidth P ≤ d)
      (hle : ∀ P ∈ l, ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
        (∀ x ∈ X, ∀ y ∈ Y, eqv x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬eqv x y))
      (hlc : _root_.SimpleGraph.IsContractionChain l),
      ∃ (out : List (Finset (Finset V))) (ho0 : out ≠ []),
        out.head ho0 = refineP (l.head hl0) (hlp _ (List.head_mem hl0)) ∧
        (∀ Pl, l.getLast? = some Pl → ∃ hPl, out.getLast? = some (refineP Pl hPl)) ∧
        (∀ T ∈ out, _root_.SimpleGraph.IsFinsetPartition T) ∧
        _root_.SimpleGraph.IsContractionChain out ∧ H.contractionSeqWidth out ≤ B := by
    intro l; induction l with
    | nil => exact fun h ↦ absurd rfl h
    | cons P rest ih =>
      intro _ hlp hlw hle hlc
      have hP := hlp P (List.mem_cons_self ..)
      have hwP := hlw P (List.mem_cons_self ..)
      have heP := hle P (List.mem_cons_self ..)
      cases rest with
      | nil =>
        refine ⟨[refineP P hP], List.cons_ne_nil _ _, rfl, ?_, ?_, trivial, ?_⟩
        · intro Pl hPl; simp only [List.getLast?_singleton, Option.some.injEq] at hPl
          subst hPl; exact ⟨hP, rfl⟩
        · intro T hT; simp only [List.mem_singleton] at hT; exact hT ▸ hrefine_part P hP
        · rw [_root_.SimpleGraph.contractionSeqWidth_le_iff]
          intro T hT; simp only [List.mem_singleton] at hT; subst hT
          have hKD : K * D ≤ B := by
            by_cases hK0 : K = 0
            · simp [hK0]
            · have : 1 ≤ K := Nat.pos_of_ne_zero hK0
              calc K * D ≤ 1 * (K * D + 1) := by omega
                _ ≤ 2 * K * (K * D + 1) := Nat.mul_le_mul_right _ (by omega)
                _ ≤ B := hB_ge1
          exact (hrefine_width P hP heP hwP).trans hKD
      | cons Q tl =>
        have hQ := hlp Q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hwQ := hlw Q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have heQ := hle Q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        obtain ⟨hcoars, hspl⟩ := hrefine_step hP hQ heP hwP hlc.1
        obtain ⟨mid, hmid0, hmid_hd, hmid_last, hmid_parts, hmid_ch, hmid_w⟩ :=
          exists_contractionChain_between H (hrefine_part P hP) (hrefine_part Q hQ) hcoars hspl
        obtain ⟨tail, htail0, htail_hd, htail_last, htail_parts, htail_ch, htail_w⟩ :=
          ih (List.cons_ne_nil _ _)
            (fun X hX ↦ hlp X (List.mem_cons_of_mem _ hX))
            (fun X hX ↦ hlw X (List.mem_cons_of_mem _ hX))
            (fun X hX ↦ hle X (List.mem_cons_of_mem _ hX)) hlc.2
        have hmid_wB : H.contractionSeqWidth mid ≤ B :=
          hmid_w.trans ((Nat.mul_le_mul_left _
            (Nat.add_le_add_right (hrefine_width Q hQ heQ hwQ) 1)).trans hB_ge1)
        have hlink : mid.getLast? = some (tail.head htail0) := by rw [hmid_last, htail_hd]; rfl
        refine ⟨mid ++ tail.tail, List.append_ne_nil_of_left_ne_nil hmid0 _, ?_, ?_, ?_,
          isContractionChain_append_tail hmid0 htail0 hlink hmid_ch htail_ch, ?_⟩
        · rw [List.head_append_of_ne_nil hmid0, hmid_hd]; rfl
        · intro Pl hPl; rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hPl
          obtain ⟨hPl', htl⟩ := htail_last Pl hPl
          exact ⟨hPl', (getLast?_append_tail htail0 hlink).trans htl⟩
        · intro T hT; rcases List.mem_append.mp hT with h1 | h2
          · exact hmid_parts T h1
          · exact htail_parts T (List.mem_of_mem_tail h2)
        · rw [_root_.SimpleGraph.contractionSeqWidth_le_iff] at hmid_wB htail_w ⊢
          intro T hT; rcases List.mem_append.mp hT with h1 | h2
          · exact hmid_wB T h1
          · exact htail_w T (List.mem_of_mem_tail h2)
  have hlw : ∀ P ∈ seq, G.partitionWidth P ≤ d :=
    (_root_.SimpleGraph.contractionSeqWidth_le_iff).mp hw
  obtain ⟨out, hout0, hout_hd, hout_last, hout_parts, hout_ch, hout_w⟩ :=
    hstitch seq h0 hparts hlw heqv_seq hchain
  have hlast_ex : ∃ Pl, seq.getLast? = some Pl := by
    cases hgl : seq.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) h0
    | some Pl => exact ⟨Pl, rfl⟩
  obtain ⟨Pl, hPl_last⟩ := hlast_ex
  obtain ⟨hPl_part, hout_Pl⟩ := hout_last Pl hPl_last
  have hPl_card : Pl.card ≤ 1 := hlast Pl (by rw [hPl_last]; rfl)
  have hrefPl_card : (refineP Pl hPl_part).card ≤ K := by
    have hPl_w := hlw Pl (List.mem_of_getLast? hPl_last)
    have hPl_eqv := heqv_seq Pl (List.mem_of_getLast? hPl_last)
    rcases Finset.eq_empty_or_nonempty Pl with rfl | ⟨X₀, hX₀⟩
    · have : refineP ∅ hPl_part = ∅ := Finset.eq_empty_of_forall_notMem fun A hA ↦ by
        obtain ⟨X, hX, _⟩ := hrefine_sub _ hPl_part A hA; cases hX
      rw [this]; simp
    · have hPl_eq : Pl = {X₀} := (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr hX₀) (by simpa using hPl_card)).symm
      have hsub : refineP Pl hPl_part ⊆ (refineP Pl hPl_part).filter fun A ↦ A ⊆ X₀ := by
        intro A hA; obtain ⟨X, hX, hAX⟩ := hrefine_sub Pl hPl_part A hA
        rw [hPl_eq, Finset.mem_singleton] at hX; exact Finset.mem_filter.mpr ⟨hA, hX ▸ hAX⟩
      exact (Finset.card_le_card hsub).trans (hrefine_split Pl hPl_part hPl_eqv hPl_w X₀ hX₀)
  obtain ⟨fin, hfin0, hfin_hd, hfin_parts, hfin_ch, hfin_last⟩ :=
    (hrefine_part Pl hPl_part).exists_contractionChain
  have hcard_chain : ∀ (c : List (Finset (Finset V))) (hc0 : c ≠ []),
      (∀ T ∈ c, _root_.SimpleGraph.IsFinsetPartition T) →
      _root_.SimpleGraph.IsContractionChain c → ∀ T ∈ c, T.card ≤ (c.head hc0).card := by
    intro c; induction c with
    | nil => exact fun h ↦ absurd rfl h
    | cons A r ih =>
      intro _ hp hc T hT; rcases List.mem_cons.mp hT with rfl | hTr
      · exact le_rfl
      · rcases r with _ | ⟨B, r'⟩
        · cases hTr
        · have h1 := ih (List.cons_ne_nil _ _)
            (fun X hX ↦ hp X (List.mem_cons_of_mem _ hX)) hc.2 T hTr
          have h2 := (hp A (List.mem_cons_self ..)).of_isContractionStep hc.1
          simp only [List.head_cons] at h1 ⊢; omega
  have hfin_w : H.contractionSeqWidth fin ≤ B := by
    rw [_root_.SimpleGraph.contractionSeqWidth_le_iff]; intro T hT
    rw [_root_.SimpleGraph.partitionWidth_le_iff]; intro A _
    have hdeg : H.partitionMixedDegree T A ≤ T.card :=
      Finset.card_le_card fun _ hY ↦ (H.mem_partitionMixedNeighbors.mp hY).1
    have hTle : T.card ≤ K := by
      have := hcard_chain fin hfin0 hfin_parts hfin_ch T hT
      rw [hfin_hd] at this; exact this.trans hrefPl_card
    exact (hdeg.trans hTle).trans hB_ge2
  have hlink2 : out.getLast? = some (fin.head hfin0) := hout_Pl.trans (congrArg some hfin_hd.symm)
  have hsing : refineP (seq.head h0) (hparts _ (List.head_mem h0)) =
      Finset.univ.image (fun v : V ↦ ({v} : Finset V)) := by
    have hiff (u v : V) : eqAt (seq.head h0) (hparts _ (List.head_mem h0)) u v ↔ v = u := by
      refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ heqAt_refl _ _ u⟩
      have hm (w : V) : ({w} : Finset V) ∈ seq.head h0 :=
        hhead ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w)
      have h1 := partOf_eq_of_mem (hparts _ (List.head_mem h0)) (Finset.mem_singleton_self u)
        (Z := ⟨{u}, hm u⟩)
      have h2 := partOf_eq_of_mem (hparts _ (List.head_mem h0)) (Finset.mem_singleton_self v)
        (Z := ⟨{v}, hm v⟩)
      have hpu : (⟨{u}, hm u⟩ : seq.head h0) = ⟨{v}, hm v⟩ := h1.symm.trans (heq.1.trans h2)
      exact (Finset.singleton_inj.mp (congrArg Subtype.val hpu)).symm
    ext A; simp only [refineP, Finset.mem_image, Finset.mem_univ, true_and]
    have hfilt (u : V) : (Finset.univ.filter fun v ↦ eqAt (seq.head h0)
        (hparts _ (List.head_mem h0)) u v) = {u} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiff]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, (hfilt u).symm.trans hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, (hfilt u).trans hu⟩⟩
  refine (_root_.SimpleGraph.hasTwinWidthLe_iff_of_fintype instFV instDV).mpr
    ⟨out ++ fin.tail, ⟨List.append_ne_nil_of_left_ne_nil hout0 _, ?_, ?_,
      isContractionChain_append_tail hout0 hfin0 hlink2 hout_ch hfin_ch, ?_⟩, ?_⟩
  · rw [List.head_append_of_ne_nil hout0, hout_hd, hsing]
  · intro T hT; rcases List.mem_append.mp hT with h1 | h2
    · exact hout_parts T h1
    · exact hfin_parts T (List.mem_of_mem_tail h2)
  · intro T hT; rw [getLast?_append_tail hfin0 hlink2] at hT; exact hfin_last T hT
  · rw [_root_.SimpleGraph.contractionSeqWidth_le_iff] at hout_w hfin_w ⊢
    intro T hT; rcases List.mem_append.mp hT with h1 | h2
    · exact hout_w T h1
    · exact hfin_w T (List.mem_of_mem_tail h2)

/-- Any symmetric irreflexive binary first-order formula `φ` over `graphWithColors t` interprets a
graph of bounded twin-width `foInterpretTwinWidthBound d t (quantifierRank φ)` on every finite
colored graph `(G, col)` with `G.HasTwinWidthLe d`. -/
theorem hasTwinWidthLe_interpret_of_hasTwinWidthLe {V : Type*} {G : SimpleGraph V} {d t : ℕ}
    (hG : _root_.SimpleGraph.HasTwinWidthLe G d) (col : Fin t → Set V)
    (φ : (graphWithColors t).Formula (Fin 2))
    (H : SimpleGraph V)
    (hH : ∀ u v : V, H.Adj u v ↔
      @FirstOrder.Language.Formula.Realize _ V (coloredGraphStructure G col) _ φ ![u, v]) :
    _root_.SimpleGraph.HasTwinWidthLe H (foInterpretTwinWidthBound d t (quantifierRank φ)) :=
  hasTwinWidthLe_interpret_of_hasEqvTwinWidthLe (· = ·) (hasEqvTwinWidthLe_of_hasTwinWidthLe hG)
    col φ H hH

/-- **Bonnet–Kim–Thomassé–Watrigant preservation of bounded twin-width under first-order
transductions** (`J. ACM` 2022, Theorem 8.1): if `𝒞` has bounded twin-width and `𝒟` is a
first-order transduction of `𝒞`, then `𝒟` also has bounded twin-width. -/
theorem foTransduction_preserves_bounded_twinWidth {𝒞 𝒟 : GraphFamily}
    (htrans : IsFOTransductionOf 𝒟 𝒞)
    (htww : ∃ d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G ∈ 𝒞.slice n → _root_.SimpleGraph.HasTwinWidthLe G d) :
    ∃ d' : ℕ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      H ∈ 𝒟.slice n → _root_.SimpleGraph.HasTwinWidthLe H d' := by
  obtain ⟨T, hT, hle⟩ := htrans
  obtain ⟨d, hd⟩ := htww
  refine ⟨foInterpretTwinWidthBound d T.numColors (quantifierRank T.formula), fun n H hH ↦ ?_⟩
  obtain ⟨m, G, hG, c, S, ⟨e⟩⟩ := hle n hH
  have hblow : HasEqvTwinWidthLe (blowupGraph G T.blowup) (fun p q ↦ p.1 = q.1) d :=
    hasEqvTwinWidthLe_blowupGraph (hd m G hG) T.blowup
  have hinterp : _root_.SimpleGraph.HasTwinWidthLe (T.interpret hT G c)
      (foInterpretTwinWidthBound d T.numColors (quantifierRank T.formula)) :=
    hasTwinWidthLe_interpret_of_hasEqvTwinWidthLe (fun p q ↦ p.1 = q.1) hblow c T.formula
      (T.interpret hT G c) (fun _ _ ↦ Iff.rfl)
  exact (e.hasTwinWidthLe_iff _).mpr (hinterp.induce S)

end PaperLib.SimpleGraph
