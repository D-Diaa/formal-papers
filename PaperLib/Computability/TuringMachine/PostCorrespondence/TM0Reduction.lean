module

public import PaperLib.Computability.TuringMachine.PostCorrespondence.Defs
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Reduction from Finitary `TM0` Non-Halting to $\omega$PCP

This module constructs an explicit, computable reduction
`PaperLib.PostCorrespondence.tm0ToOmegaPCP` from the halting problem for deterministic single-tape
Turing machines (`Turing.TM0.Machine`) over finite alphabets $\Gamma$ and finite state spaces
$\Lambda$ to the $\omega$-Post Correspondence Problem
(`PaperLib.PostCorrespondence.Instance.HasOmegaSolution`), proving that the constructed instance
admits an $\omega$-solution if and only if the Turing machine diverges on the given input.

## Main declarations

- `PaperLib.PostCorrespondence.TM0PCPSym`: finite encoding alphabet with initialization marker,
  parity-tagged left/right tape boundary markers, tape cell symbols, and head-state symbols,
  equipped with `DecidableEq`, `Nontrivial`, `Fintype`, and `Primcodable` instances.
- `PaperLib.PostCorrespondence.tm0ToOmegaPCP`: construction of the $\omega$PCP instance
  $\mathcal{P}(M, w)$ simulating a finitary `Turing.TM0.Machine` $M$ on input $w$.
- `PaperLib.PostCorrespondence.not_tm0_eval_dom_iff_exists_run`: characterization of
  `Turing.TM0.eval` non-halting via infinite step-by-step execution traces.
- `PaperLib.PostCorrespondence.hasOmegaSolution_tm0ToOmegaPCP_iff`: exact equivalence
  `(tm0ToOmegaPCP M input).HasOmegaSolution ↔ ¬ (Turing.TM0.eval M input).Dom`.
-/

public section

namespace PaperLib.PostCorrespondence

open Turing

/-- Alphabet used to encode configurations of a `Turing.TM0.Machine` with tape alphabet $\Gamma$
and state space $\Lambda$ as an $\omega$PCP instance, using a Boolean parity bit to separate
consecutive computation steps. -/
inductive TM0PCPSym (Γ Λ : Type*)
  | init
  | leftMarker (parity : Bool)
  | rightMarker (parity : Bool)
  | cell (parity : Bool) (sym : Γ)
  | head (parity : Bool) (state : Λ) (sym : Γ)
deriving DecidableEq, Repr

namespace TM0PCPSym

/-- Canonical equivalence between `PaperLib.PostCorrespondence.TM0PCPSym` and a nested
sum/product type. -/
@[expose] def equivSum (Γ Λ : Type*) :
    TM0PCPSym Γ Λ ≃ Unit ⊕ Bool ⊕ Bool ⊕ (Bool × Γ) ⊕ (Bool × Λ × Γ) where
  toFun
    | .init => Sum.inl ()
    | .leftMarker p => Sum.inr (Sum.inl p)
    | .rightMarker p => Sum.inr (Sum.inr (Sum.inl p))
    | .cell p a => Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, a))))
    | .head p q a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, q, a))))
  invFun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl p) => .leftMarker p
    | Sum.inr (Sum.inr (Sum.inl p)) => .rightMarker p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, a)))) => .cell p a
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, q, a)))) => .head p q a
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | p | p | ⟨p, a⟩ | ⟨p, q, a⟩ <;> rfl

instance instNontrivial (Γ Λ : Type*) : Nontrivial (TM0PCPSym Γ Λ) :=
  ⟨⟨.init, .leftMarker false, fun h ↦ by cases h⟩⟩

instance instFintype (Γ Λ : Type*) [Fintype Γ] [Fintype Λ] : Fintype (TM0PCPSym Γ Λ) :=
  Fintype.ofEquiv _ (equivSum Γ Λ).symm

instance instPrimcodable (Γ Λ : Type*) [Primcodable Γ] [Primcodable Λ] :
    Primcodable (TM0PCPSym Γ Λ) :=
  Primcodable.ofEquiv _ (equivSum Γ Λ)

end TM0PCPSym

section Reduction

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Configuration word encoding state `q`, head symbol `a`, left cells `L` (ordered from head
outward, so reversed in left-to-right tape order), and right cells `R`, with step parity `p`. -/
@[expose] def tm0CfgWord (p : Bool) (q : Λ) (a : Γ) (L R : List Γ) : List (TM0PCPSym Γ Λ) :=
  [.leftMarker p] ++ L.reverse.map (.cell p) ++ [.head p q a] ++
    R.map (.cell p) ++ [.rightMarker p]

/-- Initial tile introducing the starting configuration word on the upper track against `[.init]`
on the lower track. -/
@[expose] def tm0StartTile (input : List Γ) : Tile (TM0PCPSym Γ Λ) where
  top := [.init] ++ tm0CfgWord false default input.headI [default] (input.tail ++ [default])
  bot := [.init]
  top_ne_nil := List.cons_ne_nil _ _
  bot_ne_nil := List.cons_ne_nil _ _

@[simp]
lemma tm0StartTile_top (input : List Γ) :
    (tm0StartTile (Λ := Λ) input).top =
      [.init] ++ tm0CfgWord false default input.headI [default] (input.tail ++ [default]) :=
  rfl

@[simp]
lemma tm0StartTile_bot (input : List Γ) :
    (tm0StartTile (Λ := Λ) input).bot = [.init] :=
  rfl

/-- Left boundary tile adding one blank cell at parity `!p`. -/
def tm0LeftPad1 (p : Bool) : Tile (TM0PCPSym Γ Λ) :=
  ⟨[.leftMarker (!p), .cell (!p) default], [.leftMarker p],
    List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

/-- Left boundary tile adding two blank cells at parity `!p`. -/
def tm0LeftPad2 (p : Bool) : Tile (TM0PCPSym Γ Λ) :=
  ⟨[.leftMarker (!p), .cell (!p) default, .cell (!p) default], [.leftMarker p],
    List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

/-- Right boundary tile adding one blank cell at parity `!p`. -/
def tm0RightPad1 (p : Bool) : Tile (TM0PCPSym Γ Λ) :=
  ⟨[.cell (!p) default, .rightMarker (!p)], [.rightMarker p],
    List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

/-- Right boundary tile adding two blank cells at parity `!p`. -/
def tm0RightPad2 (p : Bool) : Tile (TM0PCPSym Γ Λ) :=
  ⟨[.cell (!p) default, .cell (!p) default, .rightMarker (!p)], [.rightMarker p],
    List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

/-- Tape cell copy tile advancing parity from `p` to `!p`. -/
def tm0CopyTile (p : Bool) (a : Γ) : Tile (TM0PCPSym Γ Λ) :=
  ⟨[.cell (!p) a], [.cell p a], List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

/-- Head write tile for a transition `M q a = some (q', .write b)`. -/
def tm0WriteTile (p : Bool) (q q' : Λ) (a b : Γ) : Tile (TM0PCPSym Γ Λ) :=
  ⟨[.head (!p) q' b], [.head p q a], List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

/-- Head left-move tile for `M q a = some (q', .move .left)` with left neighbor `c`. -/
def tm0MoveLeftTile (p : Bool) (q q' : Λ) (a c : Γ) : Tile (TM0PCPSym Γ Λ) :=
  ⟨[.head (!p) q' c, .cell (!p) a], [.cell p c, .head p q a],
    List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

/-- Head right-move tile for `M q a = some (q', .move .right)` with right neighbor `c`. -/
def tm0MoveRightTile (p : Bool) (q q' : Λ) (a c : Γ) : Tile (TM0PCPSym Γ Λ) :=
  ⟨[.cell (!p) a, .head (!p) q' c], [.head p q a, .cell p c],
    List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

/-- Finite list of all step-transition, boundary-padding, and cell-copy tiles for `M`. -/
noncomputable def tm0StepTiles [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) : List (Tile (TM0PCPSym Γ Λ)) :=
  ([false, true].flatMap fun p ↦
    [tm0LeftPad1 p, tm0LeftPad2 p, tm0RightPad1 p, tm0RightPad2 p]) ++
  (((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Γ)).toList.map
    fun ⟨p, a⟩ ↦ tm0CopyTile p a) ++
  (((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Λ) ×ˢ
    (Finset.univ : Finset Γ)).toList.flatMap
    fun ⟨p, q, a⟩ ↦
      match M q a with
      | none => []
      | some (q', .write b) => [tm0WriteTile p q q' a b]
      | some (q', .move .left) =>
        (Finset.univ : Finset Γ).toList.map fun c ↦ tm0MoveLeftTile p q q' a c
      | some (q', .move .right) =>
        (Finset.univ : Finset Γ).toList.map fun c ↦ tm0MoveRightTile p q q' a c)

/-- The $\omega$PCP instance $\mathcal{P}(M, \mathrm{input})$ associated to a finitary `TM0`
machine $M$ and input word $\mathrm{input}$. -/
@[expose] noncomputable def tm0ToOmegaPCP [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (input : List Γ) : Instance (TM0PCPSym Γ Λ) :=
  ⟨tm0StartTile input :: tm0StepTiles M⟩

private lemma mem_tm0StepTiles_leftPad1 [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (p : Bool) :
    tm0LeftPad1 p ∈ tm0StepTiles M := by
  simp only [tm0StepTiles, List.mem_append]
  left; left
  rw [List.mem_flatMap]
  exact ⟨p, by cases p <;> simp, by simp⟩

private lemma mem_tm0StepTiles_leftPad2 [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (p : Bool) :
    tm0LeftPad2 p ∈ tm0StepTiles M := by
  simp only [tm0StepTiles, List.mem_append]
  left; left
  rw [List.mem_flatMap]
  exact ⟨p, by cases p <;> simp, by simp⟩

private lemma mem_tm0StepTiles_rightPad1 [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (p : Bool) :
    tm0RightPad1 p ∈ tm0StepTiles M := by
  simp only [tm0StepTiles, List.mem_append]
  left; left
  rw [List.mem_flatMap]
  exact ⟨p, by cases p <;> simp, by simp⟩

private lemma mem_tm0StepTiles_rightPad2 [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (p : Bool) :
    tm0RightPad2 p ∈ tm0StepTiles M := by
  simp only [tm0StepTiles, List.mem_append]
  left; left
  rw [List.mem_flatMap]
  exact ⟨p, by cases p <;> simp, by simp⟩

private lemma mem_tm0StepTiles_copy [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (p : Bool) (a : Γ) :
    tm0CopyTile p a ∈ tm0StepTiles M := by
  simp only [tm0StepTiles, List.mem_append]
  left; right
  rw [List.mem_map]
  refine ⟨(p, a), ?_, rfl⟩
  rw [Finset.mem_toList, Finset.mem_product]
  exact ⟨Finset.mem_univ p, Finset.mem_univ a⟩

private lemma mem_tm0StepTiles_write [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (p : Bool) (q q' : Λ) (a b : Γ)
    (h : M q a = some (q', .write b)) :
    tm0WriteTile p q q' a b ∈ tm0StepTiles M := by
  simp only [tm0StepTiles, List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨(p, q, a), ?_, ?_⟩
  · rw [Finset.mem_toList, Finset.mem_product, Finset.mem_product]
    exact ⟨Finset.mem_univ p, Finset.mem_univ q, Finset.mem_univ a⟩
  · simp [h]

private lemma mem_tm0StepTiles_moveLeft [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (p : Bool) (q q' : Λ) (a c : Γ)
    (h : M q a = some (q', .move .left)) :
    tm0MoveLeftTile p q q' a c ∈ tm0StepTiles M := by
  simp only [tm0StepTiles, List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨(p, q, a), ?_, ?_⟩
  · rw [Finset.mem_toList, Finset.mem_product, Finset.mem_product]
    exact ⟨Finset.mem_univ p, Finset.mem_univ q, Finset.mem_univ a⟩
  · simp only [h, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨c, rfl⟩

private lemma mem_tm0StepTiles_moveRight [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (p : Bool) (q q' : Λ) (a c : Γ)
    (h : M q a = some (q', .move .right)) :
    tm0MoveRightTile p q q' a c ∈ tm0StepTiles M := by
  simp only [tm0StepTiles, List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨(p, q, a), ?_, ?_⟩
  · rw [Finset.mem_toList, Finset.mem_product, Finset.mem_product]
    exact ⟨Finset.mem_univ p, Finset.mem_univ q, Finset.mem_univ a⟩
  · simp only [h, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨c, rfl⟩

private inductive IsTM0Tile
    (M : TM0.Machine Γ Λ) (input : List Γ) : Tile (TM0PCPSym Γ Λ) → Prop
  | start : IsTM0Tile M input (tm0StartTile input)
  | leftPad1 (p : Bool) : IsTM0Tile M input (tm0LeftPad1 p)
  | leftPad2 (p : Bool) : IsTM0Tile M input (tm0LeftPad2 p)
  | rightPad1 (p : Bool) : IsTM0Tile M input (tm0RightPad1 p)
  | rightPad2 (p : Bool) : IsTM0Tile M input (tm0RightPad2 p)
  | copy (p : Bool) (a : Γ) : IsTM0Tile M input (tm0CopyTile p a)
  | write (p : Bool) (q q' : Λ) (a b : Γ) (h : M q a = some (q', .write b)) :
      IsTM0Tile M input (tm0WriteTile p q q' a b)
  | moveLeft (p : Bool) (q q' : Λ) (a c : Γ) (h : M q a = some (q', .move .left)) :
      IsTM0Tile M input (tm0MoveLeftTile p q q' a c)
  | moveRight (p : Bool) (q q' : Λ) (a c : Γ) (h : M q a = some (q', .move .right)) :
      IsTM0Tile M input (tm0MoveRightTile p q q' a c)

private lemma isTM0Tile_of_mem [Fintype Γ] [Fintype Λ]
    {M : TM0.Machine Γ Λ} {input : List Γ}
    {t : Tile (TM0PCPSym Γ Λ)} (ht : t ∈ (tm0ToOmegaPCP M input).tiles) :
    IsTM0Tile M input t := by
  simp only [tm0ToOmegaPCP, List.mem_cons] at ht
  rcases ht with rfl | ht
  · exact .start
  · simp only [tm0StepTiles, List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · rw [List.mem_flatMap] at ht
      rcases ht with ⟨p, -, ht⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact .leftPad1 p
      · exact .leftPad2 p
      · exact .rightPad1 p
      · exact .rightPad2 p
    · rw [List.mem_map] at ht
      rcases ht with ⟨⟨p, a⟩, -, rfl⟩
      exact .copy p a
    · rw [List.mem_flatMap] at ht
      rcases ht with ⟨⟨p, q, a⟩, -, ht⟩
      rcases hM : M q a with - | ⟨q', stmt⟩
      · simp [hM] at ht
      · cases stmt with
        | write b =>
          simp only [hM, List.mem_singleton] at ht
          subst ht
          exact .write p q q' a b hM
        | move d =>
          cases d with
          | left =>
            simp only [hM, List.mem_map] at ht
            rcases ht with ⟨c, -, rfl⟩
            exact .moveLeft p q q' a c hM
          | right =>
            simp only [hM, List.mem_map] at ht
            rcases ht with ⟨c, -, rfl⟩
            exact .moveRight p q q' a c hM

/-- Divergence of a deterministic `TM0` machine on `input` is equivalent to the existence of an
infinite step-by-step execution trace starting from `TM0.init input`. -/
theorem not_tm0_eval_dom_iff_exists_run
    (M : TM0.Machine Γ Λ) (input : List Γ) :
    ¬ (TM0.eval M input).Dom ↔
      ∃ c : ℕ → TM0.Cfg Γ Λ,
        c 0 = TM0.init input ∧ ∀ t : ℕ, TM0.step M (c t) = some (c (t + 1)) := by
  constructor
  · intro hndom
    let stepOrSelf : TM0.Cfg Γ Λ → TM0.Cfg Γ Λ := fun cfg ↦ (TM0.step M cfg).getD cfg
    let c : ℕ → TM0.Cfg Γ Λ := fun t ↦ stepOrSelf^[t] (TM0.init input)
    have hinv : ∀ t : ℕ,
        StateTransition.Reaches (TM0.step M) (TM0.init input) (c t) ∧
          TM0.step M (c t) = some (c (t + 1)) := by
      intro t
      induction t with
      | zero =>
        have hne : TM0.step M (c 0) ≠ none := by
          intro hnone
          have hev : c 0 ∈ StateTransition.eval (TM0.step M) (TM0.init input) :=
            StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl, hnone⟩
          exact hndom (Part.dom_iff_mem.mpr ⟨(c 0).Tape.right₀,
            (Part.mem_map_iff (fun cfg : TM0.Cfg Γ Λ ↦ cfg.Tape.right₀)).mpr ⟨c 0, hev, rfl⟩⟩)
        rcases Option.ne_none_iff_exists'.mp hne with ⟨nxt, hnxt⟩
        have hnxt' : TM0.step M (TM0.init input) = some nxt := hnxt
        have hc1 : c 1 = nxt := by simp [c, stepOrSelf, hnxt']
        exact ⟨Relation.ReflTransGen.refl, by rw [hc1, hnxt]⟩
      | succ t ih =>
        have hreach : StateTransition.Reaches (TM0.step M) (TM0.init input) (c (t + 1)) :=
          Relation.ReflTransGen.tail ih.1 ih.2
        have hne : TM0.step M (c (t + 1)) ≠ none := by
          intro hnone
          have hev : c (t + 1) ∈ StateTransition.eval (TM0.step M) (TM0.init input) :=
            StateTransition.mem_eval.mpr ⟨hreach, hnone⟩
          exact hndom (Part.dom_iff_mem.mpr ⟨(c (t + 1)).Tape.right₀,
            (Part.mem_map_iff (fun cfg : TM0.Cfg Γ Λ ↦ cfg.Tape.right₀)).mpr
              ⟨c (t + 1), hev, rfl⟩⟩)
        rcases Option.ne_none_iff_exists'.mp hne with ⟨nxt, hnxt⟩
        have hc2 : c (t + 2) = nxt := by
          have hiter : c (t + 2) = stepOrSelf (c (t + 1)) :=
            Function.iterate_succ_apply' stepOrSelf (t + 1) (TM0.init input)
          rw [hiter]
          simp only [stepOrSelf, hnxt, Option.getD_some]
        exact ⟨hreach, by rw [hc2, hnxt]⟩
    exact ⟨c, rfl, fun t ↦ (hinv t).2⟩
  · rintro ⟨c, hc0, hstep⟩ hdom
    rcases Part.dom_iff_mem.mp hdom with ⟨out, hout⟩
    rcases (Part.mem_map_iff (fun cfg : TM0.Cfg Γ Λ ↦ cfg.Tape.right₀)).mp hout with ⟨b, hb, -⟩
    rcases StateTransition.mem_eval.mp hb with ⟨hreach, hnone⟩
    have hb_eq : ∀ cfg, StateTransition.Reaches (TM0.step M) (TM0.init input) cfg →
        ∃ t, cfg = c t := by
      intro cfg hr
      induction hr with
      | refl => exact ⟨0, hc0.symm⟩
      | @tail y z _ hyz ih =>
        rcases ih with ⟨t, rfl⟩
        have h1 : some z = some (c (t + 1)) := hyz.symm.trans (hstep t)
        exact ⟨t + 1, Option.some.inj h1⟩
    rcases hb_eq b hreach with ⟨t, rfl⟩
    rw [hstep t] at hnone
    cases hnone

omit [Inhabited Λ] in
private lemma listBlank_mk_append_default (l : List Γ) :
    ListBlank.mk (l ++ [default]) = ListBlank.mk l :=
  Quotient.sound' (Or.inr ⟨1, rfl⟩)

private lemma init_tape_left (input : List Γ) :
    (TM0.init (Λ := Λ) input).Tape.left = ListBlank.mk [default] := by
  simp only [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk']
  change ListBlank.mk [] = ListBlank.mk ([] ++ [default])
  exact (listBlank_mk_append_default []).symm

private lemma init_tape_head (input : List Γ) :
    (TM0.init (Λ := Λ) input).Tape.head = input.headI := by
  simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk']

private lemma init_tape_right (input : List Γ) :
    (TM0.init (Λ := Λ) input).Tape.right = ListBlank.mk (input.tail ++ [default]) := by
  simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', listBlank_mk_append_default]

private structure RunWindow [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (c : ℕ → TM0.Cfg Γ Λ) (t : ℕ) where
  L : List Γ
  R : List Γ
  L_ne : L ≠ []
  R_ne : R ≠ []
  L_eq : ListBlank.mk L = (c t).Tape.left
  R_eq : ListBlank.mk R = (c t).Tape.right
  block : List (Tile (TM0PCPSym Γ Λ))
  block_ne : block ≠ []
  block_mem : ∀ tile ∈ block, tile ∈ tm0StepTiles M
  block_bot : block.flatMap Tile.bot =
    tm0CfgWord (t % 2 == 1) (c t).q (c t).Tape.head L R
  next_L : List Γ
  next_R : List Γ
  next_L_ne : next_L ≠ []
  next_R_ne : next_R ≠ []
  next_L_eq : ListBlank.mk next_L = (c (t + 1)).Tape.left
  next_R_eq : ListBlank.mk next_R = (c (t + 1)).Tape.right
  block_top : block.flatMap Tile.top =
    tm0CfgWord ((t + 1) % 2 == 1) (c (t + 1)).q (c (t + 1)).Tape.head next_L next_R

private lemma bool_parity_succ (t : ℕ) : ((t + 1) % 2 == 1) = !(t % 2 == 1) := by
  have h : t % 2 = 0 ∨ t % 2 = 1 := Nat.mod_two_eq_zero_or_one t
  rcases h with h0 | h1
  · have h' : (t + 1) % 2 = 1 := by omega
    simp [h0, h']
  · have h' : (t + 1) % 2 = 0 := by omega
    simp [h1, h']

private lemma flatMap_bot_map_tm0CopyTile {Γ Λ : Type*} (p : Bool) (l : List Γ) :
    (l.map (tm0CopyTile (Λ := Λ) p)).flatMap Tile.bot = l.map (.cell p) := by
  induction l <;> simp [tm0CopyTile, *]

private lemma flatMap_top_map_tm0CopyTile {Γ Λ : Type*} (p : Bool) (l : List Γ) :
    (l.map (tm0CopyTile (Λ := Λ) p)).flatMap Tile.top = l.map (.cell (!p)) := by
  induction l <;> simp [tm0CopyTile, *]

private noncomputable def buildRunWindow [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (c : ℕ → TM0.Cfg Γ Λ)
    (hstep : ∀ t, TM0.step M (c t) = some (c (t + 1))) (t : ℕ)
    (L R : List Γ) (hL_ne : L ≠ []) (hR_ne : R ≠ [])
    (hL_eq : ListBlank.mk L = (c t).Tape.left)
    (hR_eq : ListBlank.mk R = (c t).Tape.right) :
    RunWindow M c t :=
  have hex : ∃ (blk : List (Tile (TM0PCPSym Γ Λ))) (L' R' : List Γ),
      blk ≠ [] ∧ (∀ tile ∈ blk, tile ∈ tm0StepTiles M) ∧
      blk.flatMap Tile.bot = tm0CfgWord (t % 2 == 1) (c t).q (c t).Tape.head L R ∧
      L' ≠ [] ∧ R' ≠ [] ∧
      ListBlank.mk L' = (c (t + 1)).Tape.left ∧
      ListBlank.mk R' = (c (t + 1)).Tape.right ∧
      blk.flatMap Tile.top =
        tm0CfgWord ((t + 1) % 2 == 1) (c (t + 1)).q (c (t + 1)).Tape.head L' R' := by
    let p : Bool := (t % 2 == 1)
    have hp_succ : ((t + 1) % 2 == 1) = !p := bool_parity_succ t
    have hst := hstep t
    rcases hcfg : c t with ⟨q, T⟩
    rw [hcfg] at hL_eq hR_eq hst
    simp only at hL_eq hR_eq ⊢
    have hst_map : Option.map
        (fun val : Λ × TM0.Stmt Γ ↦ (⟨val.1, match val.2 with
          | .move d => T.move d
          | .write b => T.write b⟩ : TM0.Cfg Γ Λ)) (M q T.1) = some (c (t + 1)) := hst
    rcases hM : M q T.1 with - | ⟨q', stmt⟩
    · simp [hM] at hst_map
    · have hc_next : c (t + 1) = ⟨q', TM0.Stmt.rec (motive := fun _ ↦ Tape Γ)
          (fun d ↦ T.move d) (fun b ↦ T.write b) stmt⟩ := by
        rw [hM] at hst_map
        dsimp only [Option.map] at hst_map
        cases stmt <;> exact Option.some.inj hst_map.symm
      cases stmt with
      | write b =>
        let L' := L ++ [default]
        let R' := R ++ [default]
        let blk : List (Tile (TM0PCPSym Γ Λ)) :=
          [tm0LeftPad1 p] ++ L.reverse.map (tm0CopyTile p) ++
            [tm0WriteTile p q q' T.1 b] ++ R.map (tm0CopyTile p) ++ [tm0RightPad1 p]
        refine ⟨blk, L', R', ?_, ?_, ?_,
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_, ?_⟩
        · simp [blk]
        · intro tile htile
          simp only [blk, List.mem_append, List.mem_singleton, List.mem_map] at htile
          rcases htile with (((rfl | ⟨a, -, rfl⟩) | rfl) | ⟨a, -, rfl⟩) | rfl
          · exact mem_tm0StepTiles_leftPad1 M p
          · exact mem_tm0StepTiles_copy M p a
          · exact mem_tm0StepTiles_write M p q q' T.1 b hM
          · exact mem_tm0StepTiles_copy M p a
          · exact mem_tm0StepTiles_rightPad1 M p
        · have hmapL := flatMap_bot_map_tm0CopyTile (Λ := Λ) p L.reverse
          have hmapR := flatMap_bot_map_tm0CopyTile (Λ := Λ) p R
          change blk.flatMap Tile.bot = tm0CfgWord p q T.1 L R
          simp [-List.map_reverse, blk, tm0CfgWord, tm0LeftPad1, tm0WriteTile, tm0RightPad1,
            hmapL, hmapR]
        · simp [L', listBlank_mk_append_default, hL_eq, hc_next, Tape.write]
        · simp [R', listBlank_mk_append_default, hR_eq, hc_next, Tape.write]
        · have hmapL := flatMap_top_map_tm0CopyTile (Λ := Λ) p L.reverse
          have hmapR := flatMap_top_map_tm0CopyTile (Λ := Λ) p R
          have hhead : (c (t + 1)).Tape.head = b := by simp [hc_next, Tape.write]
          have hq : (c (t + 1)).q = q' := by simp [hc_next]
          rw [hp_succ, hq, hhead]
          simp [-List.map_reverse, blk, L', R', tm0CfgWord, tm0LeftPad1, tm0WriteTile,
            tm0RightPad1, hmapL, hmapR]
      | move d =>
        cases d with
        | left =>
          match hL : L with
          | [] => exact False.elim (hL_ne rfl)
          | l₀ :: ls =>
            let L' := ls ++ [default, default]
            let R' := T.1 :: (R ++ [default])
            let blk : List (Tile (TM0PCPSym Γ Λ)) :=
              [tm0LeftPad2 p] ++ ls.reverse.map (tm0CopyTile p) ++
                [tm0MoveLeftTile p q q' T.1 l₀] ++ R.map (tm0CopyTile p) ++ [tm0RightPad1 p]
            refine ⟨blk, L', R', ?_, ?_, ?_,
              List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
              List.cons_ne_nil _ _, ?_, ?_, ?_⟩
            · simp [blk]
            · intro tile htile
              simp only [blk, List.mem_append, List.mem_singleton, List.mem_map] at htile
              rcases htile with (((rfl | ⟨a, -, rfl⟩) | rfl) | ⟨a, -, rfl⟩) | rfl
              · exact mem_tm0StepTiles_leftPad2 M p
              · exact mem_tm0StepTiles_copy M p a
              · exact mem_tm0StepTiles_moveLeft M p q q' T.1 l₀ hM
              · exact mem_tm0StepTiles_copy M p a
              · exact mem_tm0StepTiles_rightPad1 M p
            · have hmapL := flatMap_bot_map_tm0CopyTile (Λ := Λ) p ls.reverse
              have hmapR := flatMap_bot_map_tm0CopyTile (Λ := Λ) p R
              change blk.flatMap Tile.bot = tm0CfgWord p q T.1 (l₀ :: ls) R
              simp [-List.map_reverse, blk, tm0CfgWord, tm0LeftPad2, tm0MoveLeftTile,
                tm0RightPad1, hmapL, hmapR]
            · have htail : T.left.tail = ListBlank.mk ls := by
                rw [← hL_eq, ListBlank.tail_mk, List.tail_cons]
              have hL'_eq : ListBlank.mk L' = ListBlank.mk ls := by
                have h2 : ls ++ [default, default] = (ls ++ [default]) ++ [default] := by simp
                dsimp only [L']
                rw [h2, listBlank_mk_append_default, listBlank_mk_append_default]
              simp [hc_next, Tape.move, htail, hL'_eq]
            · have hcons : T.right.cons T.1 = ListBlank.mk (T.1 :: R) := by
                rw [← hR_eq, ListBlank.cons_mk]
              have hR'_eq : ListBlank.mk R' = ListBlank.mk (T.1 :: R) := by
                dsimp only [R']
                rw [← ListBlank.cons_mk, listBlank_mk_append_default, ListBlank.cons_mk]
              simp [hc_next, Tape.move, hcons, hR'_eq]
            · have hmapL := flatMap_top_map_tm0CopyTile (Λ := Λ) p ls.reverse
              have hmapR := flatMap_top_map_tm0CopyTile (Λ := Λ) p R
              have hhead : (c (t + 1)).Tape.head = l₀ := by
                have hh : T.left.head = l₀ := by rw [← hL_eq, ListBlank.head_mk]; simp
                simp [hc_next, Tape.move, hh]
              have hq : (c (t + 1)).q = q' := by simp [hc_next]
              rw [hp_succ, hq, hhead]
              simp [-List.map_reverse, blk, L', R', tm0CfgWord, tm0LeftPad2, tm0MoveLeftTile,
                tm0RightPad1, hmapL, hmapR]
        | right =>
          match hR : R with
          | [] => exact False.elim (hR_ne rfl)
          | r₀ :: rs =>
            let L' := T.1 :: (L ++ [default])
            let R' := rs ++ [default, default]
            let blk : List (Tile (TM0PCPSym Γ Λ)) :=
              [tm0LeftPad1 p] ++ L.reverse.map (tm0CopyTile p) ++
                [tm0MoveRightTile p q q' T.1 r₀] ++ rs.map (tm0CopyTile p) ++ [tm0RightPad2 p]
            refine ⟨blk, L', R', ?_, ?_, ?_,
              List.cons_ne_nil _ _,
              List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_, ?_⟩
            · simp [blk]
            · intro tile htile
              simp only [blk, List.mem_append, List.mem_singleton, List.mem_map] at htile
              rcases htile with (((rfl | ⟨a, -, rfl⟩) | rfl) | ⟨a, -, rfl⟩) | rfl
              · exact mem_tm0StepTiles_leftPad1 M p
              · exact mem_tm0StepTiles_copy M p a
              · exact mem_tm0StepTiles_moveRight M p q q' T.1 r₀ hM
              · exact mem_tm0StepTiles_copy M p a
              · exact mem_tm0StepTiles_rightPad2 M p
            · have hmapL := flatMap_bot_map_tm0CopyTile (Λ := Λ) p L.reverse
              have hmapR := flatMap_bot_map_tm0CopyTile (Λ := Λ) p rs
              change blk.flatMap Tile.bot = tm0CfgWord p q T.1 L (r₀ :: rs)
              simp [-List.map_reverse, blk, tm0CfgWord, tm0LeftPad1, tm0MoveRightTile,
                tm0RightPad2, hmapL, hmapR]
            · have hcons : T.left.cons T.1 = ListBlank.mk (T.1 :: L) := by
                rw [← hL_eq, ListBlank.cons_mk]
              have hL'_eq : ListBlank.mk L' = ListBlank.mk (T.1 :: L) := by
                dsimp only [L']
                rw [← ListBlank.cons_mk, listBlank_mk_append_default, ListBlank.cons_mk]
              simp [hc_next, Tape.move, hcons, hL'_eq]
            · have htail : T.right.tail = ListBlank.mk rs := by
                rw [← hR_eq, ListBlank.tail_mk, List.tail_cons]
              have hR'_eq : ListBlank.mk R' = ListBlank.mk rs := by
                have h2 : rs ++ [default, default] = (rs ++ [default]) ++ [default] := by simp
                dsimp only [R']
                rw [h2, listBlank_mk_append_default, listBlank_mk_append_default]
              simp [hc_next, Tape.move, htail, hR'_eq]
            · have hmapL := flatMap_top_map_tm0CopyTile (Λ := Λ) p L.reverse
              have hmapR := flatMap_top_map_tm0CopyTile (Λ := Λ) p rs
              have hhead : (c (t + 1)).Tape.head = r₀ := by
                have hh : T.right.head = r₀ := by rw [← hR_eq, ListBlank.head_mk]; simp
                simp [hc_next, Tape.move, hh]
              have hq : (c (t + 1)).q = q' := by simp [hc_next]
              rw [hp_succ, hq, hhead]
              simp [-List.map_reverse, blk, L', R', tm0CfgWord, tm0LeftPad1, tm0MoveRightTile,
                tm0RightPad2, hmapL, hmapR]
  let blk := hex.choose
  let L' := hex.choose_spec.choose
  let R' := hex.choose_spec.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec
  ⟨L, R, hL_ne, hR_ne, hL_eq, hR_eq, blk, hspec.1, hspec.2.1, hspec.2.2.1,
    L', R', hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1,
    hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2⟩

private noncomputable def runWindowSeq [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (input : List Γ) (c : ℕ → TM0.Cfg Γ Λ)
    (hc0 : c 0 = TM0.init input) (hstep : ∀ t, TM0.step M (c t) = some (c (t + 1))) :
    ∀ t : ℕ, RunWindow M c t
  | 0 =>
    buildRunWindow M c hstep 0 [default] (input.tail ++ [default])
      (List.cons_ne_nil _ _)
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      (by rw [hc0, init_tape_left])
      (by rw [hc0, init_tape_right])
  | t + 1 =>
    let prev := runWindowSeq M input c hc0 hstep t
    buildRunWindow M c hstep (t + 1) prev.next_L prev.next_R
      prev.next_L_ne prev.next_R_ne prev.next_L_eq prev.next_R_eq

private lemma hasOmegaSolution_of_not_tm0_eval_dom
    [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (input : List Γ)
    (hndom : ¬ (TM0.eval M input).Dom) :
    (tm0ToOmegaPCP M input).HasOmegaSolution := by
  rcases (not_tm0_eval_dom_iff_exists_run M input).mp hndom with ⟨c, hc0, hstep⟩
  let W := runWindowSeq M input c hc0 hstep
  have hW_next : ∀ t, (W (t + 1)).L = (W t).next_L ∧ (W (t + 1)).R = (W t).next_R :=
    fun _ ↦ ⟨rfl, rfl⟩
  let blocks : ℕ → List (Tile (TM0PCPSym Γ Λ))
    | 0 => [tm0StartTile input]
    | t + 1 => (W t).block
  let rem : ℕ → List (TM0PCPSym Γ Λ)
    | 0 => []
    | t + 1 => tm0CfgWord (t % 2 == 1) (c t).q (c t).Tape.head (W t).L (W t).R
  refine Instance.HasOmegaSolution.of_blocks blocks ?_ ?_ rem rfl ?_
  · intro t
    cases t with
    | zero => simp [blocks]
    | succ t => exact (W t).block_ne
  · intro t tile htile
    cases t with
    | zero =>
      simp only [blocks, List.mem_singleton] at htile
      subst htile
      exact List.mem_cons_self ..
    | succ t =>
      exact List.mem_cons_of_mem _ ((W t).block_mem tile htile)
  · intro t
    cases t with
    | zero =>
      have hL0 : (W 0).L = [default] := rfl
      have hR0 : (W 0).R = input.tail ++ [default] := rfl
      have hq0 : (c 0).q = default := by rw [hc0]; rfl
      have hh0 : (c 0).Tape.head = input.headI := by rw [hc0, init_tape_head]
      simp [blocks, rem, tm0StartTile, hL0, hR0, hq0, hh0]
    | succ t =>
      have hbot := (W t).block_bot
      have htop := (W t).block_top
      have hnext := hW_next t
      have hrem_next : rem (t + 2) =
          tm0CfgWord ((t + 1) % 2 == 1) (c (t + 1)).q (c (t + 1)).Tape.head
            (W t).next_L (W t).next_R := by
        simp [rem, hnext.1, hnext.2]
      simp only [blocks, rem, hbot, htop, hrem_next]

private lemma isTM0Tile_length_le
    {M : TM0.Machine Γ Λ} {input : List Γ}
    {t : Tile (TM0PCPSym Γ Λ)} (ht : IsTM0Tile M input t) :
    t.bot.length ≤ t.top.length := by
  cases ht <;> simp [tm0StartTile, tm0CfgWord, tm0LeftPad1, tm0LeftPad2, tm0RightPad1,
    tm0RightPad2, tm0CopyTile, tm0WriteTile, tm0MoveLeftTile, tm0MoveRightTile]

private lemma isTM0Tile_head_eq_iff
    {M : TM0.Machine Γ Λ} {input : List Γ}
    {t : Tile (TM0PCPSym Γ Λ)} (ht : IsTM0Tile M input t) :
    t.top[0]'t.top_length_pos = t.bot[0]'t.bot_length_pos ↔ t = tm0StartTile input := by
  cases ht with
  | start => simp [tm0StartTile]
  | leftPad1 p => cases p <;> simp [tm0StartTile, tm0LeftPad1]
  | leftPad2 p => cases p <;> simp [tm0StartTile, tm0LeftPad2]
  | rightPad1 p => simp [tm0StartTile, tm0RightPad1]
  | rightPad2 p => simp [tm0StartTile, tm0RightPad2]
  | copy p a => cases p <;> simp [tm0StartTile, tm0CopyTile]
  | write p q q' a b _ => cases p <;> simp [tm0StartTile, tm0WriteTile]
  | moveLeft p q q' a c _ => simp [tm0StartTile, tm0MoveLeftTile]
  | moveRight p q q' a c _ => simp [tm0StartTile, tm0MoveRightTile]

private lemma isTM0Tile_bot_prefix_of_eq
    {M : TM0.Machine Γ Λ} {input : List Γ}
    {t : Tile (TM0PCPSym Γ Λ)} (ht : IsTM0Tile M input t)
    {x : TM0PCPSym Γ Λ} {xs rem' : List (TM0PCPSym Γ Λ)}
    (heq : (x :: xs) ++ t.top = t.bot ++ rem') :
    ∃ rest : List (TM0PCPSym Γ Λ), x :: xs = t.bot ++ rest ∧ rem' = rest ++ t.top := by
  revert heq
  cases ht with
  | start =>
    intro heq
    simp only [tm0StartTile, List.cons_append, List.nil_append] at heq
    injection heq with h1 h2
    subst h1 h2
    exact ⟨xs, rfl, rfl⟩
  | leftPad1 p =>
    intro heq
    simp only [tm0LeftPad1, List.cons_append, List.nil_append] at heq
    injection heq with h1 h2
    subst h1 h2
    exact ⟨xs, rfl, rfl⟩
  | leftPad2 p =>
    intro heq
    simp only [tm0LeftPad2, List.cons_append, List.nil_append] at heq
    injection heq with h1 h2
    subst h1 h2
    exact ⟨xs, rfl, rfl⟩
  | rightPad1 p =>
    intro heq
    simp only [tm0RightPad1, List.cons_append, List.nil_append] at heq
    injection heq with h1 h2
    subst h1 h2
    exact ⟨xs, rfl, rfl⟩
  | rightPad2 p =>
    intro heq
    simp only [tm0RightPad2, List.cons_append, List.nil_append] at heq
    injection heq with h1 h2
    subst h1 h2
    exact ⟨xs, rfl, rfl⟩
  | copy p a =>
    intro heq
    simp only [tm0CopyTile, List.cons_append, List.nil_append] at heq
    injection heq with h1 h2
    subst h1 h2
    exact ⟨xs, rfl, rfl⟩
  | write p q q' a b _ =>
    intro heq
    simp only [tm0WriteTile, List.cons_append, List.nil_append] at heq
    injection heq with h1 h2
    subst h1 h2
    exact ⟨xs, rfl, rfl⟩
  | moveLeft p q q' a c _ =>
    intro heq
    cases xs with
    | nil =>
      simp only [tm0MoveLeftTile, List.cons_append, List.nil_append] at heq
      injection heq with _ h2
      injection h2 with h2' _
      injection h2' with hp _
      exact False.elim ((Bool.not_eq_self p).mp hp)
    | cons y ys =>
      simp only [tm0MoveLeftTile, List.cons_append, List.nil_append] at heq
      injection heq with h1 h2
      injection h2 with h2' h3
      subst h1 h2' h3
      exact ⟨ys, rfl, rfl⟩
  | moveRight p q q' a c _ =>
    intro heq
    cases xs with
    | nil =>
      simp only [tm0MoveRightTile, List.cons_append, List.nil_append] at heq
      injection heq with _ h2
      injection h2 with h2' _
      injection h2' with hp _
      exact False.elim ((Bool.not_eq_self p).mp hp)
    | cons y ys =>
      simp only [tm0MoveRightTile, List.cons_append, List.nil_append] at heq
      injection heq with h1 h2
      injection h2 with h2' h3
      subst h1 h2' h3
      exact ⟨ys, rfl, rfl⟩

private lemma consume_cell_list
    (M : TM0.Machine Γ Λ) (input : List Γ)
    (f : ℕ → Tile (TM0PCPSym Γ Λ)) (hf : ∀ k, IsTM0Tile M input (f k))
    (remAt : ℕ → List (TM0PCPSym Γ Λ))
    (hstep : ∀ m ≥ 1, ∀ x xs, remAt m = x :: xs →
      ∃ rest, x :: xs = (f m).bot ++ rest ∧ remAt (m + 1) = rest ++ (f m).top)
    (p : Bool) (cs : List Γ) (suf : List (TM0PCPSym Γ Λ))
    (hsuf : ∀ q a rest, suf ≠ .head p q a :: rest) :
    ∀ m ≥ 1, remAt m = cs.map (.cell p) ++ suf →
      remAt (m + cs.length) = suf ++ cs.map (.cell (!p)) := by
  induction cs generalizing suf with
  | nil =>
    intro m _ hrem
    simpa using hrem
  | cons c cs ih =>
    intro m hm hrem
    have hrem' : remAt m = .cell p c :: (cs.map (.cell p) ++ suf) := by
      simpa using hrem
    rcases hstep m hm (.cell p c) (cs.map (.cell p) ++ suf) hrem' with ⟨rest, hbot, hnext⟩
    have hfm : f m = tm0CopyTile p c := by
      have htile := hf m
      generalize hfm_eq : f m = tile at htile hbot
      cases htile with
      | start => simp [tm0StartTile] at hbot
      | leftPad1 _ => simp [tm0LeftPad1] at hbot
      | leftPad2 _ => simp [tm0LeftPad2] at hbot
      | rightPad1 _ => simp [tm0RightPad1] at hbot
      | rightPad2 _ => simp [tm0RightPad2] at hbot
      | copy p' a' =>
        simp only [tm0CopyTile, List.singleton_append, List.cons.injEq] at hbot
        rcases hbot with ⟨⟨rfl, rfl⟩, rfl⟩
        rfl
      | write _ _ _ _ _ _ => simp [tm0WriteTile] at hbot
      | moveLeft p' q' a' c' _ =>
        simp only [tm0MoveLeftTile, List.cons_append, List.cons.injEq] at hbot
        rcases hbot with ⟨⟨rfl, rfl⟩, hrest⟩
        match cs with
        | [] =>
          simp only [List.nil_append, List.map_nil] at hrest
          exact False.elim (hsuf q' c' rest hrest)
        | c₂ :: cs₂ => simp at hrest
      | moveRight _ _ _ _ _ _ => simp [tm0MoveRightTile] at hbot
    rw [hfm] at hbot hnext
    simp only [tm0CopyTile, List.singleton_append, List.cons.injEq, true_and] at hbot
    subst hbot
    have hnext' : remAt (m + 1) = cs.map (.cell p) ++ (suf ++ [.cell (!p) c]) := by
      simpa [tm0CopyTile, List.append_assoc] using hnext
    have hsuf' : ∀ q a rest, suf ++ [.cell (!p) c] ≠ .head p q a :: rest := by
      intro q a rest heq
      cases suf with
      | nil => simp at heq
      | cons s ss =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact hsuf q a ss (congrArg (· :: ss) heq.1)
    have hrec := ih (suf ++ [.cell (!p) c]) hsuf' (m + 1) (by omega) hnext'
    simp only [List.length_cons]
    have hlen : m + (cs.length + 1) = m + 1 + cs.length := by omega
    rw [hlen]
    simpa [List.append_assoc] using hrec

private lemma not_tm0_eval_dom_of_hasOmegaSolution
    [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (input : List Γ)
    (hsol : (tm0ToOmegaPCP M input).HasOmegaSolution) :
    ¬ (TM0.eval M input).Dom := by
  rcases hsol with ⟨f, hmem, heq⟩
  have hf : ∀ k, IsTM0Tile M input (f k) := fun k ↦ isTM0Tile_of_mem (hmem k)
  have hpref := (topWord_eq_botWord_iff_prefix f).mp heq
  have hf0 : f 0 = tm0StartTile input := by
    have h0 : (f 0).top[0]'(f 0).top_length_pos = (f 0).bot[0]'(f 0).bot_length_pos := by
      rcases hpref 1 with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · simp only [topPrefix_one, botPrefix_one] at hrest
        have hn : 0 < ((f 0).top ++ rest).length := by simpa [hrest] using (f 0).bot_length_pos
        calc
          (f 0).top[0]'(f 0).top_length_pos
              = ((f 0).top ++ rest)[0]'hn := (List.getElem_append_left (f 0).top_length_pos).symm
          _ = (f 0).bot[0]'(f 0).bot_length_pos := by congr 1
      · simp only [topPrefix_one, botPrefix_one] at hrest
        have hn : 0 < ((f 0).bot ++ rest).length := by simpa [hrest] using (f 0).top_length_pos
        calc
          (f 0).top[0]'(f 0).top_length_pos
              = ((f 0).bot ++ rest)[0]'hn := by congr 1; exact hrest.symm
          _ = (f 0).bot[0]'(f 0).bot_length_pos := List.getElem_append_left (f 0).bot_length_pos
    exact (isTM0Tile_head_eq_iff (hf 0)).mp h0
  let remAt : ℕ → List (TM0PCPSym Γ Λ) := fun m ↦ (topPrefix f m).drop (botPrefix f m).length
  have hrem_eq : ∀ m ≥ 1, topPrefix f m = botPrefix f m ++ remAt m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hm) with rfl | hm'
      · simp [remAt, hf0]
      · have ih' := ih (Nat.succ_le_of_lt hm')
        have htop_s : topPrefix f (m + 1) = topPrefix f m ++ (f m).top :=
          topPrefix_succ f m
        have hbot_s : botPrefix f (m + 1) = botPrefix f m ++ (f m).bot :=
          botPrefix_succ f m
        rcases hpref (m + 1) with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
        · have hzero : rest = [] := by
            apply_fun List.length at hrest
            rw [htop_s, hbot_s, ih', List.length_append, List.length_append, List.length_append,
              List.length_append] at hrest
            have := isTM0Tile_length_le (hf m)
            have : rest.length = 0 := by omega
            exact List.eq_nil_of_length_eq_zero this
          subst hzero
          rw [List.append_nil] at hrest
          simp [remAt, hrest]
        · have hdrop : remAt (m + 1) = rest := by
            simp [remAt, ← hrest]
          rw [← hrest, hdrop]
  have hrem1 :
      remAt 1 = tm0CfgWord false default input.headI [default] (input.tail ++ [default]) := by
    simp [remAt, hf0]
  have hstep : ∀ m ≥ 1, ∀ x xs, remAt m = x :: xs →
      ∃ rest, x :: xs = (f m).bot ++ rest ∧ remAt (m + 1) = rest ++ (f m).top := by
    intro m hm x xs hrem
    have h1 := hrem_eq m hm
    have h2 := hrem_eq (m + 1) (by omega)
    have htop_s : topPrefix f (m + 1) = topPrefix f m ++ (f m).top :=
      topPrefix_succ f m
    have hbot_s : botPrefix f (m + 1) = botPrefix f m ++ (f m).bot :=
      botPrefix_succ f m
    have heq' : (x :: xs) ++ (f m).top = (f m).bot ++ remAt (m + 1) := by
      have hcomb : botPrefix f m ++ (remAt m ++ (f m).top) =
          botPrefix f m ++ ((f m).bot ++ remAt (m + 1)) := by
        rw [← List.append_assoc, ← h1, ← htop_s, h2, hbot_s, List.append_assoc]
      rw [← hrem]
      exact List.append_cancel_left hcomb
    exact isTM0Tile_bot_prefix_of_eq (hf m) heq'
  -- Step-by-step simulation of configurations along `remAt`.
  have hsim_step : ∀ (t m : ℕ) (c : TM0.Cfg Γ Λ) (L R : List Γ),
      m ≥ 1 → L ≠ [] → R ≠ [] →
      ListBlank.mk L = c.Tape.left → ListBlank.mk R = c.Tape.right →
      remAt m = tm0CfgWord (t % 2 == 1) c.q c.Tape.head L R →
      ∃ (m' : ℕ) (c' : TM0.Cfg Γ Λ) (L' R' : List Γ),
        m' ≥ 1 ∧ L' ≠ [] ∧ R' ≠ [] ∧
        ListBlank.mk L' = c'.Tape.left ∧ ListBlank.mk R' = c'.Tape.right ∧
        TM0.step M c = some c' ∧
        remAt m' = tm0CfgWord ((t + 1) % 2 == 1) c'.q c'.Tape.head L' R' := by
    intro t m c L R hm hL_ne hR_ne hL_eq hR_eq hrem
    let p : Bool := (t % 2 == 1)
    have hp_succ : ((t + 1) % 2 == 1) = !p := bool_parity_succ t
    -- 1. Consume `leftMarker p`.
    have hrem_lm : remAt m = .leftMarker p ::
        (L.reverse.map (.cell p) ++ [.head p c.q c.Tape.head] ++
          R.map (.cell p) ++ [.rightMarker p]) := by
      simpa [tm0CfgWord, p] using hrem
    rcases hstep m hm _ _ hrem_lm with ⟨rest1, hbot1, hnext1⟩
    have hleft_pad : ∃ dL : List Γ, dL ≠ [] ∧ dL.reverse = dL ∧
        (∀ l : List Γ, ListBlank.mk (l ++ dL) = ListBlank.mk l) ∧
        (f m).bot = [.leftMarker p] ∧
        (f m).top = [.leftMarker (!p)] ++ dL.map (.cell (!p)) := by
      have htile := hf m
      generalize hfm_eq : f m = tile at htile hbot1
      cases htile with
      | start => simp [tm0StartTile] at hbot1
      | leftPad1 p' =>
        simp only [tm0LeftPad1, List.singleton_append, List.cons.injEq,
          TM0PCPSym.leftMarker.injEq] at hbot1
        rcases hbot1 with ⟨rfl, rfl⟩
        exact ⟨[default], List.cons_ne_nil _ _, rfl,
          fun l ↦ listBlank_mk_append_default l, rfl, by simp [tm0LeftPad1]⟩
      | leftPad2 p' =>
        simp only [tm0LeftPad2, List.singleton_append, List.cons.injEq,
          TM0PCPSym.leftMarker.injEq] at hbot1
        rcases hbot1 with ⟨rfl, rfl⟩
        exact ⟨[default, default], List.cons_ne_nil _ _, rfl,
          fun l ↦ by
            have h2 : l ++ [default, default] = (l ++ [default]) ++ [default] := by simp
            rw [h2, listBlank_mk_append_default, listBlank_mk_append_default],
          rfl, by simp [tm0LeftPad2]⟩
      | rightPad1 _ => simp [tm0RightPad1] at hbot1
      | rightPad2 _ => simp [tm0RightPad2] at hbot1
      | copy _ _ => simp [tm0CopyTile] at hbot1
      | write _ _ _ _ _ _ => simp [tm0WriteTile] at hbot1
      | moveLeft _ _ _ _ _ _ => simp [tm0MoveLeftTile] at hbot1
      | moveRight _ _ _ _ _ _ => simp [tm0MoveRightTile] at hbot1
    rcases hleft_pad with ⟨dL, hdL_ne, hdL_rev, hdL_lb, hfbot1, hftop1⟩
    rw [hfbot1] at hbot1
    simp only [List.singleton_append, List.cons.injEq, true_and] at hbot1
    subst hbot1
    rw [hftop1] at hnext1
    -- 2. Split `L = l₀ :: ls` and consume `ls.reverse.map (.cell p)`.
    rcases List.exists_cons_of_ne_nil hL_ne with ⟨l₀, ls, rfl⟩
    let suf1 : List (TM0PCPSym Γ Λ) :=
      [.cell p l₀, .head p c.q c.Tape.head] ++ R.map (.cell p) ++
        [.rightMarker p, .leftMarker (!p)] ++ dL.map (.cell (!p))
    have hrem_ls : remAt (m + 1) = ls.reverse.map (.cell p) ++ suf1 := by
      simpa [suf1, List.reverse_cons, List.append_assoc] using hnext1
    have hsuf1 : ∀ q' a' rest', suf1 ≠ .head p q' a' :: rest' := by
      intro q' a' rest' heq'
      simp [suf1] at heq'
    have hrem_after_ls := consume_cell_list M input f hf remAt hstep p ls.reverse suf1 hsuf1
      (m + 1) (by omega) hrem_ls
    let m2 := m + 1 + ls.reverse.length
    -- 3. Inspect tile at `m2` (starts with `.cell p l₀`).
    have hrem_m2 : remAt m2 = .cell p l₀ :: ([.head p c.q c.Tape.head] ++
        R.map (.cell p) ++ [.rightMarker p, .leftMarker (!p)] ++
        dL.map (.cell (!p)) ++ ls.reverse.map (.cell (!p))) := by
      simpa [m2, suf1, List.append_assoc] using hrem_after_ls
    rcases hstep m2 (by omega) _ _ hrem_m2 with ⟨rest2, hbot2, hnext2⟩
    -- Determine whether `f m2` is `copyTile` or `moveLeftTile`.
    have htile2 := hf m2
    generalize hfm2_eq : f m2 = tile2 at htile2 hbot2 hnext2
    cases htile2 with
    | start => simp [tm0StartTile] at hbot2
    | leftPad1 _ => simp [tm0LeftPad1] at hbot2
    | leftPad2 _ => simp [tm0LeftPad2] at hbot2
    | rightPad1 _ => simp [tm0RightPad1] at hbot2
    | rightPad2 _ => simp [tm0RightPad2] at hbot2
    | copy p' a' =>
      -- `f m2 = copyTile p l₀`: next symbol is `.head p c.q c.Tape.head`!
      simp only [tm0CopyTile, List.singleton_append, List.cons.injEq,
        TM0PCPSym.cell.injEq] at hbot2
      rcases hbot2 with ⟨⟨rfl, rfl⟩, rfl⟩
      have hrem_m3 : remAt (m2 + 1) = .head p c.q c.Tape.head ::
          (R.map (.cell p) ++ [.rightMarker p, .leftMarker (!p)] ++
            dL.map (.cell (!p)) ++ ls.reverse.map (.cell (!p)) ++ [.cell (!p) l₀]) := by
        simpa [tm0CopyTile, List.append_assoc] using hnext2
      rcases hstep (m2 + 1) (by omega) _ _ hrem_m3 with ⟨rest3, hbot3, hnext3⟩
      -- `f (m2 + 1)` must be `writeTile` or `moveRightTile`!
      have htile3 := hf (m2 + 1)
      generalize hfm3_eq : f (m2 + 1) = tile3 at htile3 hbot3 hnext3
      cases htile3 with
      | start => simp [tm0StartTile] at hbot3
      | leftPad1 _ => simp [tm0LeftPad1] at hbot3
      | leftPad2 _ => simp [tm0LeftPad2] at hbot3
      | rightPad1 _ => simp [tm0RightPad1] at hbot3
      | rightPad2 _ => simp [tm0RightPad2] at hbot3
      | copy _ _ => simp [tm0CopyTile] at hbot3
      | write p' q_w q' a_w b' hM_write =>
        -- Subcase `write b'`
        simp only [tm0WriteTile, List.singleton_append, List.cons.injEq,
          TM0PCPSym.head.injEq] at hbot3
        rcases hbot3 with ⟨⟨rfl, hq_eq, ha_eq⟩, rfl⟩
        let sufR : List (TM0PCPSym Γ Λ) := [.rightMarker p, .leftMarker (!p)] ++
          dL.map (.cell (!p)) ++ ls.reverse.map (.cell (!p)) ++
          [.cell (!p) l₀, .head (!p) q' b']
        have hrem_R : remAt (m2 + 1 + 1) = R.map (.cell p) ++ sufR := by
          simpa [tm0WriteTile, sufR, List.append_assoc] using hnext3
        have hsufR : ∀ q₁ a₁ rest₁, sufR ≠ .head p q₁ a₁ :: rest₁ := by
          intro q₁ a₁ rest₁ heq'
          simp [sufR] at heq'
        have hrem_after_R := consume_cell_list M input f hf remAt hstep p R sufR hsufR
          (m2 + 1 + 1) (by omega) hrem_R
        let m4 := m2 + 1 + 1 + R.length
        have hrem_rm : remAt m4 = .rightMarker p ::
            ([.leftMarker (!p)] ++ dL.map (.cell (!p)) ++ ls.reverse.map (.cell (!p)) ++
              [.cell (!p) l₀, .head (!p) q' b'] ++ R.map (.cell (!p))) := by
          simpa [m4, sufR, List.append_assoc] using hrem_after_R
        rcases hstep m4 (by omega) _ _ hrem_rm with ⟨rest4, hbot4, hnext4⟩
        have hright_pad : ∃ dR : List Γ, dR ≠ [] ∧
            (∀ l : List Γ, ListBlank.mk (l ++ dR) = ListBlank.mk l) ∧
            (f m4).bot = [.rightMarker p] ∧
            (f m4).top = dR.map (.cell (!p)) ++ [.rightMarker (!p)] := by
          have htile4 := hf m4
          generalize hfm4_eq : f m4 = tile4 at htile4 hbot4
          cases htile4 with
          | start => simp [tm0StartTile] at hbot4
          | leftPad1 _ => simp [tm0LeftPad1] at hbot4
          | leftPad2 _ => simp [tm0LeftPad2] at hbot4
          | rightPad1 p₁ =>
            simp only [tm0RightPad1, List.singleton_append, List.cons.injEq,
              TM0PCPSym.rightMarker.injEq] at hbot4
            rcases hbot4 with ⟨rfl, rfl⟩
            exact ⟨[default], List.cons_ne_nil _ _,
              fun l ↦ listBlank_mk_append_default l, rfl, by simp [tm0RightPad1]⟩
          | rightPad2 p₁ =>
            simp only [tm0RightPad2, List.singleton_append, List.cons.injEq,
              TM0PCPSym.rightMarker.injEq] at hbot4
            rcases hbot4 with ⟨rfl, rfl⟩
            exact ⟨[default, default], List.cons_ne_nil _ _,
              fun l ↦ by
                have h2 : l ++ [default, default] = (l ++ [default]) ++ [default] := by simp
                rw [h2, listBlank_mk_append_default, listBlank_mk_append_default],
              rfl, by simp [tm0RightPad2]⟩
          | copy _ _ => simp [tm0CopyTile] at hbot4
          | write _ _ _ _ _ _ => simp [tm0WriteTile] at hbot4
          | moveLeft _ _ _ _ _ _ => simp [tm0MoveLeftTile] at hbot4
          | moveRight _ _ _ _ _ _ => simp [tm0MoveRightTile] at hbot4
        rcases hright_pad with ⟨dR, hdR_ne, hdR_lb, hfbot4, hftop4⟩
        rw [hfbot4] at hbot4
        simp only [List.singleton_append, List.cons.injEq, true_and] at hbot4
        subst hbot4
        rw [hftop4] at hnext4
        let c' : TM0.Cfg Γ Λ := ⟨q', c.Tape.write b'⟩
        have hc_step : TM0.step M c = some c' := by
          rcases c with ⟨qc, Tc⟩
          simp only [TM0.step, c']
          dsimp only at hq_eq ha_eq
          subst hq_eq
          have hM' : M qc Tc.1 = some (q', .write b') := by simpa [ha_eq] using hM_write
          simp [hM']
        refine ⟨m4 + 1, c', (l₀ :: ls) ++ dL, R ++ dR, by omega,
          List.append_ne_nil_of_right_ne_nil _ hdL_ne,
          List.append_ne_nil_of_right_ne_nil _ hdR_ne,
          by rw [hdL_lb (l₀ :: ls)]; exact hL_eq,
          by rw [hdR_lb R]; exact hR_eq,
          hc_step, ?_⟩
        have hc'q : c'.q = q' := rfl
        have hc'h : c'.Tape.head = b' := by rcases c with ⟨_, ⟨_, _, _⟩⟩; rfl
        rw [hp_succ, hc'q, hc'h]
        simpa [tm0CfgWord, hdL_rev, List.reverse_append, List.reverse_cons,
          List.map_append, List.map_cons, List.append_assoc] using hnext4
      | moveLeft _ _ _ _ _ _ => simp [tm0MoveLeftTile] at hbot3
      | moveRight p' q_r q' a_r c_r hM_right =>
        -- Subcase `move .right`
        rcases List.exists_cons_of_ne_nil hR_ne with ⟨r₀, rs, rfl⟩
        simp only [tm0MoveRightTile, List.map_cons, List.cons_append,
          List.cons.injEq, TM0PCPSym.head.injEq, TM0PCPSym.cell.injEq] at hbot3
        rcases hbot3 with ⟨⟨rfl, hq_eq, ha_eq⟩, ⟨_, rfl⟩, rfl⟩
        let sufR : List (TM0PCPSym Γ Λ) := [.rightMarker p, .leftMarker (!p)] ++
          dL.map (.cell (!p)) ++ ls.reverse.map (.cell (!p)) ++
          [.cell (!p) l₀, .cell (!p) c.Tape.head, .head (!p) q' r₀]
        have hrem_R : remAt (m2 + 1 + 1) = rs.map (.cell p) ++ sufR := by
          simpa [tm0MoveRightTile, sufR, ha_eq, List.append_assoc] using hnext3
        have hsufR : ∀ q₁ a₁ rest₁, sufR ≠ .head p q₁ a₁ :: rest₁ := by
          intro q₁ a₁ rest₁ heq'
          simp [sufR] at heq'
        have hrem_after_R := consume_cell_list M input f hf remAt hstep p rs sufR hsufR
          (m2 + 1 + 1) (by omega) hrem_R
        let m4 := m2 + 1 + 1 + rs.length
        have hrem_rm : remAt m4 = .rightMarker p ::
            ([.leftMarker (!p)] ++ dL.map (.cell (!p)) ++ ls.reverse.map (.cell (!p)) ++
              [.cell (!p) l₀, .cell (!p) c.Tape.head, .head (!p) q' r₀] ++
              rs.map (.cell (!p))) := by
          simpa [m4, sufR, List.append_assoc] using hrem_after_R
        rcases hstep m4 (by omega) _ _ hrem_rm with ⟨rest4, hbot4, hnext4⟩
        have hright_pad : ∃ dR : List Γ, dR ≠ [] ∧
            (∀ l : List Γ, ListBlank.mk (l ++ dR) = ListBlank.mk l) ∧
            (f m4).bot = [.rightMarker p] ∧
            (f m4).top = dR.map (.cell (!p)) ++ [.rightMarker (!p)] := by
          have htile4 := hf m4
          generalize hfm4_eq : f m4 = tile4 at htile4 hbot4
          cases htile4 with
          | start => simp [tm0StartTile] at hbot4
          | leftPad1 _ => simp [tm0LeftPad1] at hbot4
          | leftPad2 _ => simp [tm0LeftPad2] at hbot4
          | rightPad1 p₁ =>
            simp only [tm0RightPad1, List.singleton_append, List.cons.injEq,
              TM0PCPSym.rightMarker.injEq] at hbot4
            rcases hbot4 with ⟨rfl, rfl⟩
            exact ⟨[default], List.cons_ne_nil _ _,
              fun l ↦ listBlank_mk_append_default l, rfl, by simp [tm0RightPad1]⟩
          | rightPad2 p₁ =>
            simp only [tm0RightPad2, List.singleton_append, List.cons.injEq,
              TM0PCPSym.rightMarker.injEq] at hbot4
            rcases hbot4 with ⟨rfl, rfl⟩
            exact ⟨[default, default], List.cons_ne_nil _ _,
              fun l ↦ by
                have h2 : l ++ [default, default] = (l ++ [default]) ++ [default] := by simp
                rw [h2, listBlank_mk_append_default, listBlank_mk_append_default],
              rfl, by simp [tm0RightPad2]⟩
          | copy _ _ => simp [tm0CopyTile] at hbot4
          | write _ _ _ _ _ _ => simp [tm0WriteTile] at hbot4
          | moveLeft _ _ _ _ _ _ => simp [tm0MoveLeftTile] at hbot4
          | moveRight _ _ _ _ _ _ => simp [tm0MoveRightTile] at hbot4
        rcases hright_pad with ⟨dR, hdR_ne, hdR_lb, hfbot4, hftop4⟩
        rw [hfbot4] at hbot4
        simp only [List.singleton_append, List.cons.injEq, true_and] at hbot4
        subst hbot4
        rw [hftop4] at hnext4
        let c' : TM0.Cfg Γ Λ := ⟨q', c.Tape.move .right⟩
        have hc_step : TM0.step M c = some c' := by
          rcases c with ⟨qc, Tc⟩
          simp only [TM0.step, c']
          dsimp only at hq_eq ha_eq
          subst hq_eq
          have hM' : M qc Tc.1 = some (q', .move .right) := by simpa [ha_eq] using hM_right
          simp [hM']
        have hL'_eq : ListBlank.mk (c.Tape.head :: ((l₀ :: ls) ++ dL)) = c'.Tape.left := by
          have hcons : c.Tape.left.cons c.Tape.head = ListBlank.mk (c.Tape.head :: (l₀ :: ls)) := by
            rw [← hL_eq, ListBlank.cons_mk]
          change ListBlank.mk ([c.Tape.head] ++ ((l₀ :: ls) ++ dL)) = c.Tape.left.cons c.Tape.head
          rw [← ListBlank.append_mk, hdL_lb, ListBlank.append_mk]
          simp only [List.singleton_append]
          exact hcons.symm
        have hR'_eq : ListBlank.mk (rs ++ dR) = c'.Tape.right := by
          have htail : c.Tape.right.tail = ListBlank.mk rs := by
            rw [← hR_eq, ListBlank.tail_mk, List.tail_cons]
          simp [c', Tape.move, hdR_lb, htail]
        refine ⟨m4 + 1, c', c.Tape.head :: ((l₀ :: ls) ++ dL), rs ++ dR, by omega,
          List.cons_ne_nil _ _,
          List.append_ne_nil_of_right_ne_nil _ hdR_ne,
          hL'_eq, hR'_eq, hc_step, ?_⟩
        have hc'q : c'.q = q' := rfl
        have hc'h : c'.Tape.head = r₀ := by
          have hh : c.Tape.right.head = r₀ := by rw [← hR_eq, ListBlank.head_mk]; rfl
          simp [c', Tape.move, hh]
        rw [hp_succ, hc'q, hc'h]
        simpa [tm0CfgWord, hdL_rev, List.reverse_cons, List.reverse_append,
          List.reverse_singleton, List.singleton_append, List.map_append, List.map_cons,
          List.map_singleton, List.append_assoc] using hnext4
    | write _ _ _ _ _ _ => simp [tm0WriteTile] at hbot2
    | moveLeft p' q_l q' a' c_l hM_left =>
      -- `f m2 = moveLeftTile p q' a' l₀ c_l`!
      simp only [tm0MoveLeftTile, List.cons_append,
        List.cons.injEq, TM0PCPSym.cell.injEq, TM0PCPSym.head.injEq] at hbot2
      rcases hbot2 with ⟨⟨rfl, rfl⟩, ⟨_, hq_eq, ha_eq⟩, rfl⟩
      let sufR : List (TM0PCPSym Γ Λ) := [.rightMarker p, .leftMarker (!p)] ++
        dL.map (.cell (!p)) ++ ls.reverse.map (.cell (!p)) ++
        [.head (!p) q' l₀, .cell (!p) c.Tape.head]
      have hrem_R : remAt (m2 + 1) = R.map (.cell p) ++ sufR := by
        simpa [tm0MoveLeftTile, sufR, ha_eq, List.append_assoc] using hnext2
      have hsufR : ∀ q₁ a₁ rest₁, sufR ≠ .head p q₁ a₁ :: rest₁ := by
        intro q₁ a₁ rest₁ heq'
        simp [sufR] at heq'
      have hrem_after_R := consume_cell_list M input f hf remAt hstep p R sufR hsufR
        (m2 + 1) (by omega) hrem_R
      let m4 := m2 + 1 + R.length
      have hrem_rm : remAt m4 = .rightMarker p ::
          ([.leftMarker (!p)] ++ dL.map (.cell (!p)) ++ ls.reverse.map (.cell (!p)) ++
            [.head (!p) q' l₀, .cell (!p) c.Tape.head] ++ R.map (.cell (!p))) := by
        simpa [m4, sufR, List.append_assoc] using hrem_after_R
      rcases hstep m4 (by omega) _ _ hrem_rm with ⟨rest4, hbot4, hnext4⟩
      have hright_pad : ∃ dR : List Γ, dR ≠ [] ∧
          (∀ l : List Γ, ListBlank.mk (l ++ dR) = ListBlank.mk l) ∧
          (f m4).bot = [.rightMarker p] ∧
          (f m4).top = dR.map (.cell (!p)) ++ [.rightMarker (!p)] := by
        have htile4 := hf m4
        generalize hfm4_eq : f m4 = tile4 at htile4 hbot4
        cases htile4 with
        | start => simp [tm0StartTile] at hbot4
        | leftPad1 _ => simp [tm0LeftPad1] at hbot4
        | leftPad2 _ => simp [tm0LeftPad2] at hbot4
        | rightPad1 p₁ =>
          simp only [tm0RightPad1, List.singleton_append, List.cons.injEq,
            TM0PCPSym.rightMarker.injEq] at hbot4
          rcases hbot4 with ⟨rfl, rfl⟩
          exact ⟨[default], List.cons_ne_nil _ _,
            fun l ↦ listBlank_mk_append_default l, rfl, by simp [tm0RightPad1]⟩
        | rightPad2 p₁ =>
          simp only [tm0RightPad2, List.singleton_append, List.cons.injEq,
            TM0PCPSym.rightMarker.injEq] at hbot4
          rcases hbot4 with ⟨rfl, rfl⟩
          exact ⟨[default, default], List.cons_ne_nil _ _,
            fun l ↦ by
              have h2 : l ++ [default, default] = (l ++ [default]) ++ [default] := by simp
              rw [h2, listBlank_mk_append_default, listBlank_mk_append_default],
            rfl, by simp [tm0RightPad2]⟩
        | copy _ _ => simp [tm0CopyTile] at hbot4
        | write _ _ _ _ _ _ => simp [tm0WriteTile] at hbot4
        | moveLeft _ _ _ _ _ _ => simp [tm0MoveLeftTile] at hbot4
        | moveRight _ _ _ _ _ _ => simp [tm0MoveRightTile] at hbot4
      rcases hright_pad with ⟨dR, hdR_ne, hdR_lb, hfbot4, hftop4⟩
      rw [hfbot4] at hbot4
      simp only [List.singleton_append, List.cons.injEq, true_and] at hbot4
      subst hbot4
      rw [hftop4] at hnext4
      let c' : TM0.Cfg Γ Λ := ⟨q', c.Tape.move .left⟩
      have hc_step : TM0.step M c = some c' := by
        rcases c with ⟨qc, Tc⟩
        simp only [TM0.step, c']
        dsimp only at hq_eq ha_eq
        subst hq_eq
        have hM' : M qc Tc.1 = some (q', .move .left) := by simpa [ha_eq] using hM_left
        simp [hM']
      have hL'_eq : ListBlank.mk (ls ++ dL) = c'.Tape.left := by
        have htail : c.Tape.left.tail = ListBlank.mk ls := by
          rw [← hL_eq, ListBlank.tail_mk, List.tail_cons]
        simp [c', Tape.move, hdL_lb, htail]
      have hR'_eq : ListBlank.mk (c.Tape.head :: (R ++ dR)) = c'.Tape.right := by
        have hcons : c.Tape.right.cons c.Tape.head = ListBlank.mk (c.Tape.head :: R) := by
          rw [← hR_eq, ListBlank.cons_mk]
        change ListBlank.mk ([c.Tape.head] ++ (R ++ dR)) = c.Tape.right.cons c.Tape.head
        rw [← ListBlank.append_mk, hdR_lb, ListBlank.append_mk]
        simp only [List.singleton_append]
        exact hcons.symm
      refine ⟨m4 + 1, c', ls ++ dL, c.Tape.head :: (R ++ dR), by omega,
        List.append_ne_nil_of_right_ne_nil _ hdL_ne,
        List.cons_ne_nil _ _,
        hL'_eq, hR'_eq, hc_step, ?_⟩
      have hc'q : c'.q = q' := rfl
      have hc'h : c'.Tape.head = l₀ := by
        have hh : c.Tape.left.head = l₀ := by rw [← hL_eq, ListBlank.head_mk]; rfl
        simp [c', Tape.move, hh]
      rw [hp_succ, hc'q, hc'h]
      simpa [tm0CfgWord, hdL_rev, ha_eq, List.reverse_append,
        List.map_append, List.map_cons, List.append_assoc] using hnext4
    | moveRight _ _ _ _ _ _ => simp [tm0MoveRightTile] at hbot2
  -- Extract contradiction from `(TM0.eval M input).Dom`.
  intro hdom
  rcases Part.dom_iff_mem.mp hdom with ⟨out, hout⟩
  rcases (Part.mem_map_iff (fun cfg : TM0.Cfg Γ Λ ↦ cfg.Tape.right₀)).mp hout with ⟨b, hb, -⟩
  rcases StateTransition.mem_eval.mp hb with ⟨hreach, hnone⟩
  have hreach_cfg : ∀ cfg, StateTransition.Reaches (TM0.step M) (TM0.init input) cfg →
      ∃ t m L R, m ≥ 1 ∧ L ≠ [] ∧ R ≠ [] ∧
        ListBlank.mk L = cfg.Tape.left ∧ ListBlank.mk R = cfg.Tape.right ∧
        remAt m = tm0CfgWord (t % 2 == 1) cfg.q cfg.Tape.head L R := by
    intro cfg hr
    induction hr with
    | refl =>
      refine ⟨0, 1, [default], input.tail ++ [default], le_rfl, List.cons_ne_nil _ _,
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        (init_tape_left (Λ := Λ) (input := input)).symm,
        (init_tape_right (Λ := Λ) (input := input)).symm, ?_⟩
      rw [init_tape_head]
      exact hrem1
    | @tail y z _ hyz ih =>
      rcases ih with ⟨t, m, L, R, hm, hL_ne, hR_ne, hL_eq, hR_eq, hrem⟩
      rcases hsim_step t m y L R hm hL_ne hR_ne hL_eq hR_eq hrem with
        ⟨m', c', L', R', hm', hL', hR', hL'_eq, hR'_eq, hst, hrem'⟩
      have hzc : z = c' := Option.some.inj (hyz.symm.trans hst)
      subst hzc
      exact ⟨t + 1, m', L', R', hm', hL', hR', hL'_eq, hR'_eq, hrem'⟩
  rcases hreach_cfg b hreach with ⟨t, m, L, R, hm, hL_ne, hR_ne, hL_eq, hR_eq, hrem⟩
  rcases hsim_step t m b L R hm hL_ne hR_ne hL_eq hR_eq hrem with
    ⟨_, c', _, _, _, _, _, _, _, hst, _⟩
  rw [hst] at hnone
  cases hnone

/-- **Correctness of the `TM0`-to-$\omega$PCP Reduction**: for any finitary `TM0` machine $M$ and
input word $\mathrm{input}$, the $\omega$PCP instance `PaperLib.PostCorrespondence.tm0ToOmegaPCP`
admits an $\omega$-solution if and only if $M$ does not halt on $\mathrm{input}$. -/
theorem hasOmegaSolution_tm0ToOmegaPCP_iff
    [Fintype Γ] [Fintype Λ]
    (M : TM0.Machine Γ Λ) (input : List Γ) :
    (tm0ToOmegaPCP M input).HasOmegaSolution ↔ ¬ (TM0.eval M input).Dom :=
  ⟨not_tm0_eval_dom_of_hasOmegaSolution M input, hasOmegaSolution_of_not_tm0_eval_dom M input⟩

end Reduction

end PaperLib.PostCorrespondence
