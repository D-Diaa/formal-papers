module

public import PaperLib.Combinatorics.ImpartialGame.Grundy

/-!
# Game-Digraph Conway Pre-Game Move API, Bisimulations, and Sum Relabellings

This module extends `PaperLib.Combinatorics.ImpartialGame.Grundy` with structural move-option
equivalences, relational game bisimulations, and Conway pre-game relabellings for well-founded
normal-play game digraphs (`Digraph V`).

## Main definitions

- `PaperLib.Digraph.IsGameBisimulation`: zig-zag relational game bisimulation between digraphs
  across arbitrary universes.
- `PaperLib.Digraph.cartSumMoveEquiv`: canonical bijection decomposing outgoing moves from
  `(s₁, s₂)` in `G₁.cartSum G₂` into moves from `s₁` in `G₁` and moves from `s₂` in `G₂`.
- `PaperLib.Digraph.toPGameCartSumRelabelling`: canonical structural Conway pre-game relabelling
  identifying `(G₁.cartSum G₂).toPGame hwf (s₁, s₂)` with
  `G₁.toPGame hwf₁ s₁ + G₂.toPGame hwf₂ s₂`.

## Main results

- `PaperLib.Digraph.leftMoves_toPGame`, `PaperLib.Digraph.rightMoves_toPGame`,
  `PaperLib.Digraph.moveLeft_toPGame`, `PaperLib.Digraph.moveRight_toPGame`,
  `PaperLib.Digraph.moveLeft_toPGame_symm`, `PaperLib.Digraph.moveRight_toPGame_symm`:
  exact move-index identifications and option projections for `Digraph.toPGame`.
- `PaperLib.Digraph.isGameBisimulation_def`, `PaperLib.Digraph.isGameBisimulation_iff`,
  `PaperLib.Digraph.IsGameBisimulation.symm`, `PaperLib.Digraph.IsGameBisimulation.comp`,
  `PaperLib.Digraph.Iso.isGameBisimulation`:
  characterization, symmetry, relational composition, and digraph isomorphism bridge for game
  bisimulations.
- `PaperLib.Digraph.IsGameBisimulation.isPPosition_iff`,
  `PaperLib.Digraph.IsGameBisimulation.isNPosition_iff`,
  `PaperLib.Digraph.IsGameBisimulation.grundy_eq`,
  `PaperLib.Digraph.IsGameBisimulation.toPGame_equiv`:
  invariance of P/N-outcomes, Sprague–Grundy values, and Conway pre-game equivalence under game
  bisimulations.
- `PaperLib.Digraph.cartSumMoveEquiv_symm_inl`, `PaperLib.Digraph.cartSumMoveEquiv_symm_inr`,
  `PaperLib.Digraph.toPGame_cartSum_equiv`:
  summand evaluations and Conway pre-game equivalence for disjunctive digraph sums.

## References

- John H. Conway, *On Numbers and Games*, 2nd ed., A K Peters/CRC Press (2000),
  DOI: `10.1201/9781439864159`.
- Elwyn R. Berlekamp, John H. Conway, and Richard K. Guy, *Winning Ways for Your Mathematical
  Plays*, A K Peters/CRC Press (2018), DOI: `10.1201/9780429487330`.
- Mark Copper, *Graph Theory and the Game of Sprouts*, The American Mathematical Monthly **100**
  (1993), DOI: `10.1080/00029890.1993.11990436`.
- Julien Lemoine and Simon Viennot, *Computer analysis of Sprouts with nimbers*, in *Games of No
  Chance 4*, Cambridge University Press (2015), DOI: `10.1017/9780511820809.013`.
-/

public section

open Function Relation Set

namespace PaperLib.Digraph

open _root_.Digraph

universe u v w

/-! ### 1. Move-index and option projections for `Digraph.toPGame` -/

section ToPGameMoves

/-- The Left move index type of `G.toPGame hwf s` is `{t : V // G.Adj s t}`. -/
@[simp, grind =]
theorem leftMoves_toPGame {V : Type u} (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (s : V) : (G.toPGame hwf s).LeftMoves = {t : V // G.Adj s t} := by
  rw [toPGame_def, SetTheory.PGame.leftMoves_mk]

/-- The Right move index type of `G.toPGame hwf s` is `{t : V // G.Adj s t}`. -/
@[simp, grind =]
theorem rightMoves_toPGame {V : Type u} (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (s : V) : (G.toPGame hwf s).RightMoves = {t : V // G.Adj s t} := by
  rw [toPGame_def, SetTheory.PGame.rightMoves_mk]

/-- Left option projection of `G.toPGame hwf s` along the canonical move-type cast. -/
@[grind =]
theorem moveLeft_toPGame {V : Type u} (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (s : V) (i : (G.toPGame hwf s).LeftMoves) :
    (G.toPGame hwf s).moveLeft i =
      G.toPGame hwf (Equiv.cast (leftMoves_toPGame G hwf s) i).1 :=
  SetTheory.PGame.moveLeft_of_eq_mk (G.toPGame_def hwf s) (leftMoves_toPGame G hwf s) i

/-- Right option projection of `G.toPGame hwf s` along the canonical move-type cast. -/
@[grind =]
theorem moveRight_toPGame {V : Type u} (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (s : V) (j : (G.toPGame hwf s).RightMoves) :
    (G.toPGame hwf s).moveRight j =
      G.toPGame hwf (Equiv.cast (rightMoves_toPGame G hwf s) j).1 :=
  SetTheory.PGame.moveRight_of_eq_mk (G.toPGame_def hwf s) (rightMoves_toPGame G hwf s) j

/-- Left option projection of `G.toPGame hwf s` at a subtype witness `t : {t : V // G.Adj s t}`. -/
@[simp, grind =]
theorem moveLeft_toPGame_symm {V : Type u} (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (s : V) (t : {t : V // G.Adj s t}) :
    (G.toPGame hwf s).moveLeft ((Equiv.cast (leftMoves_toPGame G hwf s)).symm t) =
      G.toPGame hwf t.1 := by
  rw [moveLeft_toPGame, Equiv.apply_symm_apply]

/-- Right option projection of `G.toPGame hwf s` at a subtype witness
`t : {t : V // G.Adj s t}`. -/
@[simp, grind =]
theorem moveRight_toPGame_symm {V : Type u} (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (s : V) (t : {t : V // G.Adj s t}) :
    (G.toPGame hwf s).moveRight ((Equiv.cast (rightMoves_toPGame G hwf s)).symm t) =
      G.toPGame hwf t.1 := by
  rw [moveRight_toPGame, Equiv.apply_symm_apply]

end ToPGameMoves

/-! ### 2. Relational game bisimulations and invariance of outcomes, Grundy values, and pre-games -/

section Bisimulation

/-- A binary relation `R : V₁ → V₂ → Prop` is a **game bisimulation** between game digraphs `G₁`
and `G₂` if every move from a related pair `(s₁, s₂)` in either digraph lifts to a move in the
other digraph preserving `R`. -/
def IsGameBisimulation {V₁ : Type u} {V₂ : Type v} (G₁ : Digraph V₁) (G₂ : Digraph V₂)
    (R : V₁ → V₂ → Prop) : Prop :=
  ∀ (s₁ : V₁) (s₂ : V₂), R s₁ s₂ →
    (∀ t₁ : V₁, G₁.Adj s₁ t₁ → ∃ t₂ : V₂, G₂.Adj s₂ t₂ ∧ R t₁ t₂) ∧
    (∀ t₂ : V₂, G₂.Adj s₂ t₂ → ∃ t₁ : V₁, G₁.Adj s₁ t₁ ∧ R t₁ t₂)

/-- Definitional unfolding of `PaperLib.Digraph.IsGameBisimulation`. -/
theorem isGameBisimulation_def {V₁ : Type u} {V₂ : Type v} (G₁ : Digraph V₁) (G₂ : Digraph V₂)
    (R : V₁ → V₂ → Prop) :
    IsGameBisimulation G₁ G₂ R =
      (∀ (s₁ : V₁) (s₂ : V₂), R s₁ s₂ →
        (∀ t₁ : V₁, G₁.Adj s₁ t₁ → ∃ t₂ : V₂, G₂.Adj s₂ t₂ ∧ R t₁ t₂) ∧
        (∀ t₂ : V₂, G₂.Adj s₂ t₂ → ∃ t₁ : V₁, G₁.Adj s₁ t₁ ∧ R t₁ t₂)) :=
  (rfl)

/-- Characterization of `PaperLib.Digraph.IsGameBisimulation`. -/
theorem isGameBisimulation_iff {V₁ : Type u} {V₂ : Type v} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {R : V₁ → V₂ → Prop} :
    IsGameBisimulation G₁ G₂ R ↔
      ∀ (s₁ : V₁) (s₂ : V₂), R s₁ s₂ →
        (∀ t₁ : V₁, G₁.Adj s₁ t₁ → ∃ t₂ : V₂, G₂.Adj s₂ t₂ ∧ R t₁ t₂) ∧
        (∀ t₂ : V₂, G₂.Adj s₂ t₂ → ∃ t₁ : V₁, G₁.Adj s₁ t₁ ∧ R t₁ t₂) := by
  rw [isGameBisimulation_def]

/-- Symmetry of game bisimulations: reversing `R` to `flip R` yields a game bisimulation from `G₂`
to `G₁`. -/
theorem IsGameBisimulation.symm {V₁ : Type u} {V₂ : Type v} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {R : V₁ → V₂ → Prop} (hR : IsGameBisimulation G₁ G₂ R) :
    IsGameBisimulation G₂ G₁ (flip R) :=
  fun s₂ s₁ hs ↦ ⟨(hR s₁ s₂ hs).2, (hR s₁ s₂ hs).1⟩

/-- Relational composition of game bisimulations is a game bisimulation. -/
theorem IsGameBisimulation.comp {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {G₃ : Digraph V₃}
    {R₁₂ : V₁ → V₂ → Prop} {R₂₃ : V₂ → V₃ → Prop}
    (h₁₂ : IsGameBisimulation G₁ G₂ R₁₂) (h₂₃ : IsGameBisimulation G₂ G₃ R₂₃) :
    IsGameBisimulation G₁ G₃ (fun s₁ s₃ ↦ ∃ s₂ : V₂, R₁₂ s₁ s₂ ∧ R₂₃ s₂ s₃) := by
  rintro s₁ s₃ ⟨s₂, h12, h23⟩
  refine ⟨fun t₁ ht₁ ↦ ?_, fun t₃ ht₃ ↦ ?_⟩
  · obtain ⟨t₂, ht₂, hr12⟩ := (h₁₂ s₁ s₂ h12).1 t₁ ht₁
    obtain ⟨t₃, ht₃, hr23⟩ := (h₂₃ s₂ s₃ h23).1 t₂ ht₂
    exact ⟨t₃, ht₃, t₂, hr12, hr23⟩
  · obtain ⟨t₂, ht₂, hr23⟩ := (h₂₃ s₂ s₃ h23).2 t₃ ht₃
    obtain ⟨t₁, ht₁, hr12⟩ := (h₁₂ s₁ s₂ h12).2 t₂ ht₂
    exact ⟨t₁, ht₁, t₂, hr12, hr23⟩

/-- The graph of any digraph isomorphism `φ : G₁.Iso G₂` is a game bisimulation. -/
theorem Iso.isGameBisimulation {V₁ : Type u} {V₂ : Type v} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    (φ : G₁.Iso G₂) : IsGameBisimulation G₁ G₂ (fun s₁ s₂ ↦ φ s₁ = s₂) := by
  rintro s₁ _ rfl
  refine ⟨fun t₁ ht₁ ↦ ⟨φ t₁, φ.map_rel_iff.mpr ht₁, rfl⟩, fun t₂ ht₂ ↦ ?_⟩
  obtain ⟨t₁, rfl⟩ := φ.surjective t₂
  exact ⟨t₁, φ.map_rel_iff.mp ht₂, rfl⟩

/-- Game bisimulations preserve and reflect P-positions across arbitrary universes. -/
theorem IsGameBisimulation.isPPosition_iff {V₁ : Type u} {V₂ : Type v}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {R : V₁ → V₂ → Prop}
    (hR : IsGameBisimulation G₁ G₂ R)
    (hwf₁ : WellFounded (flip G₁.Adj)) (hwf₂ : WellFounded (flip G₂.Adj))
    {s₁ : V₁} {s₂ : V₂} (hs : R s₁ s₂) :
    G₁.IsPPosition hwf₁ s₁ ↔ G₂.IsPPosition hwf₂ s₂ := by
  induction s₁ using hwf₁.induction generalizing s₂ with
  | h s₁ ih =>
    rw [_root_.Digraph.isPPosition_iff, _root_.Digraph.isPPosition_iff]
    constructor
    · intro hP₁ t₂ ht₂
      obtain ⟨t₁, ht₁, hRt⟩ := (hR s₁ s₂ hs).2 t₂ ht₂
      exact (ih t₁ ht₁ hRt).not.mp (hP₁ t₁ ht₁)
    · intro hP₂ t₁ ht₁
      obtain ⟨t₂, ht₂, hRt⟩ := (hR s₁ s₂ hs).1 t₁ ht₁
      exact (ih t₁ ht₁ hRt).not.mpr (hP₂ t₂ ht₂)

/-- Game bisimulations preserve and reflect N-positions across arbitrary universes. -/
theorem IsGameBisimulation.isNPosition_iff {V₁ : Type u} {V₂ : Type v}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {R : V₁ → V₂ → Prop}
    (hR : IsGameBisimulation G₁ G₂ R)
    (hwf₁ : WellFounded (flip G₁.Adj)) (hwf₂ : WellFounded (flip G₂.Adj))
    {s₁ : V₁} {s₂ : V₂} (hs : R s₁ s₂) :
    G₁.IsNPosition hwf₁ s₁ ↔ G₂.IsNPosition hwf₂ s₂ := by
  rw [_root_.Digraph.isNPosition_iff_not_isPPosition,
    _root_.Digraph.isNPosition_iff_not_isPPosition, hR.isPPosition_iff hwf₁ hwf₂ hs]

/-- Game bisimulations preserve natural-number Sprague–Grundy values across arbitrary
universes. -/
theorem IsGameBisimulation.grundy_eq {V₁ : Type u} {V₂ : Type v}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {R : V₁ → V₂ → Prop}
    (hR : IsGameBisimulation G₁ G₂ R)
    (hwf₁ : WellFounded (flip G₁.Adj)) (hfin₁ : G₁.IsOutLocallyFinite)
    (hwf₂ : WellFounded (flip G₂.Adj)) (hfin₂ : G₂.IsOutLocallyFinite)
    {s₁ : V₁} {s₂ : V₂} (hs : R s₁ s₂) :
    G₁.grundy hwf₁ hfin₁ s₁ = G₂.grundy hwf₂ hfin₂ s₂ := by
  induction s₁ using hwf₁.induction generalizing s₂ with
  | h s₁ ih =>
    symm
    refine G₂.grundy_eq_iff.mpr ⟨fun t₂ ht₂ ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨t₁, ht₁, hRt⟩ := (hR s₁ s₂ hs).2 t₂ ht₂
      rw [← ih t₁ ht₁ hRt]
      exact G₁.grundy_ne_of_adj ht₁
    · obtain ⟨t₁, ht₁, hbnim⟩ := G₁.exists_adj_grundy_eq hb
      obtain ⟨t₂, ht₂, hRt⟩ := (hR s₁ s₂ hs).1 t₁ ht₁
      exact ⟨t₂, ht₂, (ih t₁ ht₁ hRt).symm.trans hbnim⟩

private theorem toPGame_le_of_isGameBisimulation {V₁ V₂ : Type u}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {R : V₁ → V₂ → Prop}
    (hR : IsGameBisimulation G₁ G₂ R)
    (hwf₁ : WellFounded (flip G₁.Adj)) (hwf₂ : WellFounded (flip G₂.Adj))
    {s₁ : V₁} {s₂ : V₂} (hs : R s₁ s₂) :
    G₁.toPGame hwf₁ s₁ ≤ G₂.toPGame hwf₂ s₂ := by
  induction s₁ using hwf₁.induction generalizing s₂ with
  | h s₁ ih =>
    refine SetTheory.PGame.le_of_forall_lf (fun i ↦ ?_) (fun j ↦ ?_)
    · rw [moveLeft_toPGame G₁ hwf₁ s₁ i]
      let t₁ := Equiv.cast (leftMoves_toPGame G₁ hwf₁ s₁) i
      obtain ⟨t₂, ht₂, hRt⟩ := (hR s₁ s₂ hs).1 t₁.1 t₁.2
      have hle : G₁.toPGame hwf₁ t₁.1 ≤
          (G₂.toPGame hwf₂ s₂).moveLeft
            ((Equiv.cast (leftMoves_toPGame G₂ hwf₂ s₂)).symm ⟨t₂, ht₂⟩) := by
        rw [moveLeft_toPGame_symm G₂ hwf₂ s₂ ⟨t₂, ht₂⟩]
        exact ih t₁.1 t₁.2 hRt
      exact SetTheory.PGame.lf_of_le_moveLeft hle
    · rw [moveRight_toPGame G₂ hwf₂ s₂ j]
      let t₂ := Equiv.cast (rightMoves_toPGame G₂ hwf₂ s₂) j
      obtain ⟨t₁, ht₁, hRt⟩ := (hR s₁ s₂ hs).2 t₂.1 t₂.2
      have hle : (G₁.toPGame hwf₁ s₁).moveRight
          ((Equiv.cast (rightMoves_toPGame G₁ hwf₁ s₁)).symm ⟨t₁, ht₁⟩) ≤
          G₂.toPGame hwf₂ t₂.1 := by
        rw [moveRight_toPGame_symm G₁ hwf₁ s₁ ⟨t₁, ht₁⟩]
        exact ih t₁ ht₁ hRt
      exact SetTheory.PGame.lf_of_moveRight_le hle

/-- Game bisimulations between well-founded game digraphs in a common universe preserve Conway
pre-game equivalence. -/
theorem IsGameBisimulation.toPGame_equiv {V₁ V₂ : Type u}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {R : V₁ → V₂ → Prop}
    (hR : IsGameBisimulation G₁ G₂ R)
    (hwf₁ : WellFounded (flip G₁.Adj)) (hwf₂ : WellFounded (flip G₂.Adj))
    {s₁ : V₁} {s₂ : V₂} (hs : R s₁ s₂) :
    (G₁.toPGame hwf₁ s₁).Equiv (G₂.toPGame hwf₂ s₂) :=
  SetTheory.PGame.equiv_iff_le_and_ge.mpr
    ⟨toPGame_le_of_isGameBisimulation hR hwf₁ hwf₂ hs,
      toPGame_le_of_isGameBisimulation hR.symm hwf₂ hwf₁ hs⟩

end Bisimulation

/-! ### 3. Disjunctive sum move decomposition and Conway pre-game structural relabelling -/

section CartSumRelabelling

/-- Canonical move-option equivalence decomposing outgoing arcs from `(s₁, s₂)` in `G₁.cartSum G₂`
into outgoing arcs from `s₁` in `G₁` and outgoing arcs from `s₂` in `G₂`. -/
noncomputable def cartSumMoveEquiv {V₁ : Type u} {V₂ : Type v}
    (G₁ : Digraph V₁) (G₂ : Digraph V₂) (hwf₁ : WellFounded (flip G₁.Adj))
    (s₁ : V₁) (s₂ : V₂) :
    {q : V₁ × V₂ // (G₁.cartSum G₂).Adj (s₁, s₂) q} ≃
      {t₁ : V₁ // G₁.Adj s₁ t₁} ⊕ {t₂ : V₂ // G₂.Adj s₂ t₂} := by
  classical
  let fwd : {q : V₁ × V₂ // (G₁.cartSum G₂).Adj (s₁, s₂) q} →
      {t₁ : V₁ // G₁.Adj s₁ t₁} ⊕ {t₂ : V₂ // G₂.Adj s₂ t₂} :=
    fun q ↦
      if h₁ : G₁.Adj s₁ q.1.1 ∧ s₂ = q.1.2 then Sum.inl ⟨q.1.1, h₁.1⟩
      else Sum.inr ⟨q.1.2, ((cartSum_adj_iff (G := G₁) (H := G₂)).mp q.2 |>.resolve_left h₁).2⟩
  let bwd : {t₁ : V₁ // G₁.Adj s₁ t₁} ⊕ {t₂ : V₂ // G₂.Adj s₂ t₂} →
      {q : V₁ × V₂ // (G₁.cartSum G₂).Adj (s₁, s₂) q} :=
    fun
      | Sum.inl t₁ =>
        ⟨(t₁.1, s₂), (cartSum_adj_iff (G := G₁) (H := G₂)).mpr (Or.inl ⟨t₁.2, rfl⟩)⟩
      | Sum.inr t₂ =>
        ⟨(s₁, t₂.1), (cartSum_adj_iff (G := G₁) (H := G₂)).mpr (Or.inr ⟨rfl, t₂.2⟩)⟩
  refine ⟨fwd, bwd, ?_, ?_⟩
  · rintro ⟨⟨t₁, t₂⟩, h⟩
    dsimp only [fwd]
    by_cases h₁ : G₁.Adj s₁ t₁ ∧ s₂ = t₂
    · rw [dite_eq_left h₁]
      exact Subtype.ext (Prod.ext rfl h₁.2)
    · rw [dite_eq_right h₁]
      have h₂ := (cartSum_adj_iff (G := G₁) (H := G₂)).mp h |>.resolve_left h₁
      exact Subtype.ext (Prod.ext h₂.1 rfl)
  · rintro (⟨t₁, ht₁⟩ | ⟨t₂, ht₂⟩)
    · dsimp only [fwd, bwd]
      exact dite_eq_left ⟨ht₁, rfl⟩
    · dsimp only [fwd, bwd]
      have hnot : ¬ (G₁.Adj s₁ s₁ ∧ s₂ = t₂) :=
        fun ⟨hloop, _⟩ ↦ (isAcyclic_of_wellFounded_flip hwf₁).isLoopless.not_adj_self s₁ hloop
      exact dite_eq_right hnot

/-- Left-summand inverse evaluation for `PaperLib.Digraph.cartSumMoveEquiv`. -/
@[simp]
theorem cartSumMoveEquiv_symm_inl {V₁ : Type u} {V₂ : Type v}
    (G₁ : Digraph V₁) (G₂ : Digraph V₂) (hwf₁ : WellFounded (flip G₁.Adj))
    (s₁ : V₁) (s₂ : V₂) (t₁ : {t₁ : V₁ // G₁.Adj s₁ t₁}) :
    (cartSumMoveEquiv G₁ G₂ hwf₁ s₁ s₂).symm (Sum.inl t₁) =
      ⟨(t₁.1, s₂), (cartSum_adj_iff (G := G₁) (H := G₂)).mpr (Or.inl ⟨t₁.2, rfl⟩)⟩ := by
  classical
  rfl

/-- Right-summand inverse evaluation for `PaperLib.Digraph.cartSumMoveEquiv`. -/
@[simp]
theorem cartSumMoveEquiv_symm_inr {V₁ : Type u} {V₂ : Type v}
    (G₁ : Digraph V₁) (G₂ : Digraph V₂) (hwf₁ : WellFounded (flip G₁.Adj))
    (s₁ : V₁) (s₂ : V₂) (t₂ : {t₂ : V₂ // G₂.Adj s₂ t₂}) :
    (cartSumMoveEquiv G₁ G₂ hwf₁ s₁ s₂).symm (Sum.inr t₂) =
      ⟨(s₁, t₂.1), (cartSum_adj_iff (G := G₁) (H := G₂)).mpr (Or.inr ⟨rfl, t₂.2⟩)⟩ := by
  classical
  rfl

/-- Canonical structural relabelling identifying the Conway pre-game of `(s₁, s₂)` in
`G₁.cartSum G₂` with the disjunctive sum `G₁.toPGame hwf₁ s₁ + G₂.toPGame hwf₂ s₂`. -/
noncomputable def toPGameCartSumRelabelling {V₁ V₂ : Type u}
    (G₁ : Digraph V₁) (G₂ : Digraph V₂)
    (hwf₁ : WellFounded (flip G₁.Adj)) (hwf₂ : WellFounded (flip G₂.Adj))
    (hwf : WellFounded (flip (G₁.cartSum G₂).Adj)) (s₁ : V₁) (s₂ : V₂) :
    SetTheory.PGame.Relabelling
      ((G₁.cartSum G₂).toPGame hwf (s₁, s₂))
      (G₁.toPGame hwf₁ s₁ + G₂.toPGame hwf₂ s₂) :=
  hwf.fix
    (C := fun p : V₁ × V₂ ↦
      SetTheory.PGame.Relabelling
        ((G₁.cartSum G₂).toPGame hwf p)
        (G₁.toPGame hwf₁ p.1 + G₂.toPGame hwf₂ p.2))
    (fun ⟨u₁, u₂⟩ ih ↦ by
      let φxL := (cartSumMoveEquiv G₁ G₂ hwf₁ u₁ u₂).symm.trans
        (Equiv.cast (leftMoves_toPGame (G₁.cartSum G₂) hwf (u₁, u₂))).symm
      let φyL := (Equiv.sumCongr
        (Equiv.cast (leftMoves_toPGame G₁ hwf₁ u₁)).symm
        (Equiv.cast (leftMoves_toPGame G₂ hwf₂ u₂)).symm).trans
        SetTheory.PGame.toLeftMovesAdd.symm
      let φxR := (cartSumMoveEquiv G₁ G₂ hwf₁ u₁ u₂).symm.trans
        (Equiv.cast (rightMoves_toPGame (G₁.cartSum G₂) hwf (u₁, u₂))).symm
      let φyR := (Equiv.sumCongr
        (Equiv.cast (rightMoves_toPGame G₁ hwf₁ u₁)).symm
        (Equiv.cast (rightMoves_toPGame G₂ hwf₂ u₂)).symm).trans
        SetTheory.PGame.toRightMovesAdd.symm
      refine SetTheory.PGame.Relabelling.mk (φxL.symm.trans φyL) (φxR.symm.trans φyR)
        (fun i ↦ ?_) (fun j ↦ ?_)
      · rw [← φxL.apply_symm_apply i]
        generalize φxL.symm i = a
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        cases a with
        | inl t₁ =>
          simpa only [φxL, φyL, Equiv.trans_apply, cartSumMoveEquiv_symm_inl,
            moveLeft_toPGame_symm, Equiv.sumCongr_apply, Sum.map_inl,
            SetTheory.PGame.add_moveLeft_inl] using
            ih (t₁.1, u₂) (Or.inl ⟨t₁.2, rfl⟩)
        | inr t₂ =>
          simpa only [φxL, φyL, Equiv.trans_apply, cartSumMoveEquiv_symm_inr,
            moveLeft_toPGame_symm, Equiv.sumCongr_apply, Sum.map_inr,
            SetTheory.PGame.add_moveLeft_inr] using
            ih (u₁, t₂.1) (Or.inr ⟨rfl, t₂.2⟩)
      · rw [← φyR.apply_symm_apply j]
        generalize φyR.symm j = a
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
        cases a with
        | inl t₁ =>
          simpa only [φxR, φyR, Equiv.trans_apply, cartSumMoveEquiv_symm_inl,
            moveRight_toPGame_symm, Equiv.sumCongr_apply, Sum.map_inl,
            SetTheory.PGame.add_moveRight_inl] using ih (t₁.1, u₂) (Or.inl ⟨t₁.2, rfl⟩)
        | inr t₂ =>
          simpa only [φxR, φyR, Equiv.trans_apply, cartSumMoveEquiv_symm_inr,
            moveRight_toPGame_symm, Equiv.sumCongr_apply, Sum.map_inr,
            SetTheory.PGame.add_moveRight_inr] using ih (u₁, t₂.1) (Or.inr ⟨rfl, t₂.2⟩))
    (s₁, s₂)

/-- Conway equivalence between `(G₁.cartSum G₂).toPGame hwf (s₁, s₂)` and the disjunctive sum
`G₁.toPGame hwf₁ s₁ + G₂.toPGame hwf₂ s₂`. -/
theorem toPGame_cartSum_equiv {V₁ V₂ : Type u}
    (G₁ : Digraph V₁) (G₂ : Digraph V₂)
    (hwf₁ : WellFounded (flip G₁.Adj)) (hwf₂ : WellFounded (flip G₂.Adj))
    (hwf : WellFounded (flip (G₁.cartSum G₂).Adj)) (s₁ : V₁) (s₂ : V₂) :
    ((G₁.cartSum G₂).toPGame hwf (s₁, s₂)).Equiv
      (G₁.toPGame hwf₁ s₁ + G₂.toPGame hwf₂ s₂) :=
  (toPGameCartSumRelabelling G₁ G₂ hwf₁ hwf₂ hwf s₁ s₂).equiv

end CartSumRelabelling

/-! ### 4. Concrete examples on `Fin 3` -/

section Benchmarks

private theorem fin_three_tournament_grundy :
    let G : Digraph (Fin 3) := ⟨fun u v ↦ v < u⟩
    have hwfG : WellFounded (flip G.Adj) := wellFounded_flip_of_measure (f := Fin.val) fun h ↦ h
    have hfinG : G.IsOutLocallyFinite := IsOutLocallyFinite.of_finite G
    G.grundy hwfG hfinG 0 = 0 ∧ G.grundy hwfG hfinG 1 = 1 ∧ G.grundy hwfG hfinG 2 = 2 := by
  let G : Digraph (Fin 3) := ⟨fun u v ↦ v < u⟩
  have hwfG : WellFounded (flip G.Adj) := wellFounded_flip_of_measure (f := Fin.val) fun h ↦ h
  have hfinG : G.IsOutLocallyFinite := IsOutLocallyFinite.of_finite G
  have hG0 : G.grundy hwfG hfinG 0 = 0 :=
    grundy_eq_zero_of_isSink (isSink_iff.mpr fun w hw ↦ Nat.not_lt_zero w.1 hw)
  have hG1 : G.grundy hwfG hfinG 1 = 1 := by
    refine grundy_eq_iff.mpr ⟨fun t hst ↦ ?_, fun b hb ↦ ?_⟩
    · have ht0 : t = 0 := Fin.ext (Nat.lt_one_iff.mp hst)
      rw [ht0, hG0]
      exact zero_ne_one
    · obtain rfl : b = 0 := Nat.lt_one_iff.mp hb
      exact ⟨0, by decide, hG0⟩
  have hG2 : G.grundy hwfG hfinG 2 = 2 := by
    refine grundy_eq_iff.mpr ⟨fun t hst ↦ ?_, fun b hb ↦ ?_⟩
    · fin_cases t
      · change G.grundy hwfG hfinG 0 ≠ 2
        rw [hG0]; decide
      · change G.grundy hwfG hfinG 1 ≠ 2
        rw [hG1]; decide
      · exact (Nat.lt_irrefl 2 hst).elim
    · interval_cases b
      · exact ⟨0, by decide, hG0⟩
      · exact ⟨1, by decide, hG1⟩
  exact ⟨hG0, hG1, hG2⟩

/- Positive example on `Fin 3`:
1. On the transitive tournament `G` (`2 → 1 → 0`, `2 → 0`), Grundy values are `0, 1, 2`, position
   `0` is Conway-equivalent to `0`, positions `1, 2` are fuzzy with `0`, `(1, 2)` in `G.cartSum G`
   has Grundy value `3` (an N-position), and `(2, 2)` has Grundy value `0` (a P-position).
2. On `H` (`1 → 0`, `2 → 0`), the equivalence relation identifying distinct vertices `1 ≠ 2` is a
   non-bijective game bisimulation witnessing `(H.toPGame hwfH 1).Equiv (H.toPGame hwfH 2)` and
   `H.grundy hwfH hfinH 1 = H.grundy hwfH hfinH 2 = 1`. -/
example :
    ∃ (G H : Digraph (Fin 3)) (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
      (hwfBox : WellFounded (flip (G.cartSum G).Adj)) (hfinBox : (G.cartSum G).IsOutLocallyFinite)
      (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite)
      (R : Fin 3 → Fin 3 → Prop),
      G.grundy hwfG hfinG 0 = 0 ∧ G.grundy hwfG hfinG 1 = 1 ∧ G.grundy hwfG hfinG 2 = 2 ∧
      (G.toPGame hwfG 0).Equiv 0 ∧ (G.toPGame hwfG 1).Fuzzy 0 ∧ (G.toPGame hwfG 2).Fuzzy 0 ∧
      (G.cartSum G).grundy hwfBox hfinBox (1, 2) = 3 ∧
      (G.cartSum G).grundy hwfBox hfinBox (2, 2) = 0 ∧
      (G.cartSum G).IsNPosition hwfBox (1, 2) ∧ (G.cartSum G).IsPPosition hwfBox (2, 2) ∧
      IsGameBisimulation H H R ∧ R 1 2 ∧ (1 : Fin 3) ≠ 2 ∧
      (H.toPGame hwfH 1).Equiv (H.toPGame hwfH 2) ∧
      H.grundy hwfH hfinH 1 = 1 ∧ H.grundy hwfH hfinH 2 = 1 := by
  let G : Digraph (Fin 3) := ⟨fun u v ↦ v < u⟩
  let H : Digraph (Fin 3) := ⟨fun u v ↦ u ≠ 0 ∧ v = 0⟩
  have hwfG : WellFounded (flip G.Adj) := wellFounded_flip_of_measure (f := Fin.val) fun h ↦ h
  have hfinG : G.IsOutLocallyFinite := IsOutLocallyFinite.of_finite G
  have hwfBox : WellFounded (flip (G.cartSum G).Adj) := cartSum_wellFounded_flip hwfG hwfG
  have hfinBox : (G.cartSum G).IsOutLocallyFinite := hfinG.cartSum hfinG
  have hwfH : WellFounded (flip H.Adj) :=
    wellFounded_flip_of_measure (f := Fin.val) fun ⟨hu, hv⟩ ↦ by
      subst hv; exact Fin.pos_iff_ne_zero.mpr hu
  have hfinH : H.IsOutLocallyFinite := IsOutLocallyFinite.of_finite H
  obtain ⟨hG0, hG1, hG2⟩ := fin_three_tournament_grundy
  have hBox12 : (G.cartSum G).grundy hwfBox hfinBox (1, 2) = 3 := by
    rw [grundy_cartSum (hwfG := hwfG) (hfinG := hfinG) (hwfH := hwfG) (hfinH := hfinG) 1 2,
      hG1, hG2]
    rfl
  have hBox22 : (G.cartSum G).grundy hwfBox hfinBox (2, 2) = 0 := by
    rw [grundy_cartSum (hwfG := hwfG) (hfinG := hfinG) (hwfH := hwfG) (hfinH := hfinG) 2 2, hG2]
    rfl
  let R : Fin 3 → Fin 3 → Prop := fun u v ↦ (u = 0 ∧ v = 0) ∨ (u ≠ 0 ∧ v ≠ 0)
  have hBisim : IsGameBisimulation H H R := by
    rintro s₁ s₂ (⟨rfl, rfl⟩ | ⟨hs₁, hs₂⟩)
    · exact ⟨fun _ ⟨h, _⟩ ↦ (h rfl).elim, fun _ ⟨h, _⟩ ↦ (h rfl).elim⟩
    · refine ⟨fun t₁ ⟨_, ht₁⟩ ↦ ⟨0, ⟨hs₂, rfl⟩, Or.inl ⟨ht₁, rfl⟩⟩,
        fun t₂ ⟨_, ht₂⟩ ↦ ⟨0, ⟨hs₁, rfl⟩, Or.inl ⟨rfl, ht₂⟩⟩⟩
  have hH0 : H.grundy hwfH hfinH 0 = 0 :=
    grundy_eq_zero_of_isSink (isSink_iff.mpr fun _ ⟨h, _⟩ ↦ h rfl)
  have hH1 : H.grundy hwfH hfinH 1 = 1 := by
    refine grundy_eq_iff.mpr ⟨fun t ⟨_, ht0⟩ ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ht0, hH0]; exact zero_ne_one
    · obtain rfl : b = 0 := Nat.lt_one_iff.mp hb
      exact ⟨0, ⟨by decide, rfl⟩, hH0⟩
  have hR12 : R 1 2 := Or.inr ⟨by decide, by decide⟩
  have hH2 : H.grundy hwfH hfinH 2 = 1 :=
    (hBisim.grundy_eq hwfH hfinH hwfH hfinH hR12).symm.trans hH1
  refine ⟨G, H, hwfG, hfinG, hwfBox, hfinBox, hwfH, hfinH, R, hG0, hG1, hG2,
    (toPGame_equiv_zero_iff_isPPosition hwfG 0).mpr
      (grundy_eq_zero_iff_isPPosition.mp hG0),
    (toPGame_fuzzy_zero_iff_isNPosition hwfG 1).mpr
      (grundy_pos_iff_isNPosition.mp (by rw [hG1]; exact Nat.zero_lt_one)),
    (toPGame_fuzzy_zero_iff_isNPosition hwfG 2).mpr
      (grundy_pos_iff_isNPosition.mp (by rw [hG2]; exact Nat.zero_lt_succ 1)),
    hBox12, hBox22,
    grundy_pos_iff_isNPosition.mp (by rw [hBox12]; exact Nat.zero_lt_succ 2),
    grundy_eq_zero_iff_isPPosition.mp hBox22,
    hBisim, hR12, by decide,
    hBisim.toPGame_equiv hwfH hwfH hR12, hH1, hH2⟩

/- Negative example on `Fin 3`:
comparing the transitive tournament `G` (`2 → 1 → 0`, `2 → 0`) with `H` (`1 → 0`, `2 → 0`), both
have N-positions at vertex `2`, yet the identity relation `Eq` is **not** a game bisimulation
between `G` and `H`, `G.grundy 2 ≠ H.grundy 2`, and `G.toPGame 2` is not Conway-equivalent to
`H.toPGame 2`. -/
example :
    ∃ (G H : Digraph (Fin 3)) (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
      (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite),
      G.IsNPosition hwfG 2 ∧ H.IsNPosition hwfH 2 ∧
      ¬ IsGameBisimulation G H Eq ∧
      G.grundy hwfG hfinG 2 ≠ H.grundy hwfH hfinH 2 ∧
      ¬ (G.toPGame hwfG 2).Equiv (H.toPGame hwfH 2) := by
  let G : Digraph (Fin 3) := ⟨fun u v ↦ v < u⟩
  let H : Digraph (Fin 3) := ⟨fun u v ↦ u ≠ 0 ∧ v = 0⟩
  have hwfG : WellFounded (flip G.Adj) := wellFounded_flip_of_measure (f := Fin.val) fun h ↦ h
  have hfinG : G.IsOutLocallyFinite := IsOutLocallyFinite.of_finite G
  have hwfH : WellFounded (flip H.Adj) :=
    wellFounded_flip_of_measure (f := Fin.val) fun ⟨hu, hv⟩ ↦ by
      subst hv; exact Fin.pos_iff_ne_zero.mpr hu
  have hfinH : H.IsOutLocallyFinite := IsOutLocallyFinite.of_finite H
  have hG2 : G.grundy hwfG hfinG 2 = 2 := fin_three_tournament_grundy.2.2
  have hH0 : H.grundy hwfH hfinH 0 = 0 :=
    grundy_eq_zero_of_isSink (isSink_iff.mpr fun _ ⟨h, _⟩ ↦ h rfl)
  have hH2 : H.grundy hwfH hfinH 2 = 1 := by
    refine grundy_eq_iff.mpr ⟨fun t ⟨_, ht0⟩ ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ht0, hH0]; exact zero_ne_one
    · obtain rfl : b = 0 := Nat.lt_one_iff.mp hb
      exact ⟨0, ⟨by decide, rfl⟩, hH0⟩
  have hne : G.grundy hwfG hfinG 2 ≠ H.grundy hwfH hfinH 2 := by rw [hG2, hH2]; decide
  have hnotBisim : ¬ IsGameBisimulation G H Eq :=
    fun hB ↦ hne (hB.grundy_eq hwfG hfinG hwfH hfinH rfl)
  have hnotEquiv : ¬ (G.toPGame hwfG 2).Equiv (H.toPGame hwfH 2) := by
    intro heq
    have hg := SetTheory.PGame.IsImpartial.equiv_iff_grundy_eq.mp heq
    rw [grundy_toPGame hwfG hfinG 2, grundy_toPGame hwfH hfinH 2, Nat.cast_inj] at hg
    exact hne hg
  exact ⟨G, H, hwfG, hfinG, hwfH, hfinH,
    grundy_pos_iff_isNPosition.mp (by rw [hG2]; exact Nat.zero_lt_succ 1),
    grundy_pos_iff_isNPosition.mp (by rw [hH2]; exact Nat.zero_lt_one),
    hnotBisim, hne, hnotEquiv⟩

end Benchmarks

end PaperLib.Digraph
