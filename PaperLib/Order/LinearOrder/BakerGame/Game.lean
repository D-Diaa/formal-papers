module

public import PaperLib.Topology.Order.DedekindCompletion

/-!
# The Baker--Cantor Game on Ordered Sets

Formalization of the infinite two-player interval-nesting game $BG(X, S)$ (Baker's game / Cantor's
game) on ordered sets, winning strategies for Players I and II, incompatibility of simultaneous
winning strategies, order-isomorphism invariance, and foundational sufficient criteria for Player II
to win:

1. Game strategies (`PaperLib.Order.BakerPlayerOneStrategy`,
   `PaperLib.Order.BakerPlayerTwoStrategy`), legal plays, winning conditions, mutual exclusion
   (`PaperLib.Order.not_hasWinningBakerStrategyI_and_two`), and transfer along order isomorphisms
   (`PaperLib.Order.OrderIso.hasWinningBakerStrategyII_iff`).
2. Countable unions of well-ordered subsets
   (`PaperLib.Order.hasWinningBakerStrategyII_of_iUnion_wellFoundedLT`) and countable subsets
   (`PaperLib.Order.hasWinningBakerStrategyII_of_countable`).
3. Well-ordered setwise-decreasing unions
   (`PaperLib.Order.hasWinningBakerStrategyII_iUnion_of_ltSet`) and conversely well-ordered
   subsets (`PaperLib.Order.hasWinningBakerStrategyII_of_wellFoundedGT`).

## Main declarations

- `PaperLib.Order.BakerPlayerOneStrategy`,
  `PaperLib.Order.BakerPlayerOneStrategy.IsLegalPlay`,
  `PaperLib.Order.BakerPlayerOneStrategy.IsWinningFor`,
  `PaperLib.Order.HasWinningBakerStrategyI`
- `PaperLib.Order.BakerPlayerTwoStrategy`,
  `PaperLib.Order.BakerPlayerTwoStrategy.IsLegalPlay`,
  `PaperLib.Order.BakerPlayerTwoStrategy.IsWinningFor`,
  `PaperLib.Order.HasWinningBakerStrategyII`
- `PaperLib.Order.not_hasWinningBakerStrategyI_and_two`,
  `PaperLib.Order.OrderIso.hasWinningBakerStrategyII_iff`
- `PaperLib.Order.hasWinningBakerStrategyII_of_iUnion_wellFoundedLT`,
  `PaperLib.Order.hasWinningBakerStrategyII_of_countable`,
  `PaperLib.Order.hasWinningBakerStrategyII_iUnion_of_ltSet`,
  `PaperLib.Order.hasWinningBakerStrategyII_of_wellFoundedGT`

## References

- M. H. Baker, *Uncountable Sets and an Infinite Real Number Game* (2007),
  doi:10.1080/0025570x.2007.11953513.
- J. G. Rosenstein, *Linear Orderings*, Academic Press, 1982, ISBN 978-0-12-597680-0.
- T. Jech, *Set Theory*, Springer-Verlag, 2003, doi:10.1007/3-540-44761-x.
-/

public section

open OrderDual Set

namespace PaperLib.Order

section GameDefinitions

/-- A strategy for Player I in the Baker--Cantor game $BG(X, S)$, choosing initial move `move []`
and, after each response $b$ by Player II above the previous move, a point strictly between the
previous move and $b$. -/
@[ext]
structure BakerPlayerOneStrategy (X : Type*) [LT X] where
  /-- Move chosen by Player I given the finite sequence of Player II's previous moves. -/
  move : List X → X
  /-- When Player II plays $b$ strictly above Player I's current move, Player I's next move lies
  strictly between the current move and $b$. -/
  move_concat_between :
    ∀ (h : List X) (b : X), move h < b → move h < move (h ++ [b]) ∧ move (h ++ [b]) < b

namespace BakerPlayerOneStrategy

variable {X : Type*} [LT X]

/-- Predicate asserting that `b : ℕ → X` is a valid sequence of responses by Player II against
Player I's strategy `σ`. -/
@[expose] def IsLegalPlay (σ : BakerPlayerOneStrategy X) (b : ℕ → X) : Prop :=
  σ.move [] < b 0 ∧
    ∀ n : ℕ, σ.move (List.ofFn fun i : Fin (n + 1) ↦ b i) < b (n + 1) ∧ b (n + 1) < b n

/-- Definitional expansion of `BakerPlayerOneStrategy.IsLegalPlay`. -/
lemma isLegalPlay_def (σ : BakerPlayerOneStrategy X) (b : ℕ → X) :
    σ.IsLegalPlay b =
      (σ.move [] < b 0 ∧
        ∀ n : ℕ, σ.move (List.ofFn fun i : Fin (n + 1) ↦ b i) < b (n + 1) ∧
          b (n + 1) < b n) :=
  rfl

/-- Unfolding characterization of `BakerPlayerOneStrategy.IsLegalPlay`. -/
@[grind =]
lemma isLegalPlay_iff {σ : BakerPlayerOneStrategy X} {b : ℕ → X} :
    σ.IsLegalPlay b ↔
      σ.move [] < b 0 ∧
        ∀ n : ℕ, σ.move (List.ofFn fun i : Fin (n + 1) ↦ b i) < b (n + 1) ∧
          b (n + 1) < b n :=
  Iff.rfl

/-- `σ` is a winning strategy for Player I on `S` if every legal response sequence `b` by Player II
leaves at least one element of `S` in the intersection of all nested intervals. -/
@[expose] def IsWinningFor (σ : BakerPlayerOneStrategy X) (S : Set X) : Prop :=
  ∀ b : ℕ → X, σ.IsLegalPlay b →
    ∃ x ∈ S, ∀ n : ℕ, σ.move (List.ofFn fun i : Fin n ↦ b i) < x ∧ x < b n

/-- Definitional expansion of `BakerPlayerOneStrategy.IsWinningFor`. -/
lemma isWinningFor_def (σ : BakerPlayerOneStrategy X) (S : Set X) :
    σ.IsWinningFor S =
      (∀ b : ℕ → X, σ.IsLegalPlay b →
        ∃ x ∈ S, ∀ n : ℕ, σ.move (List.ofFn fun i : Fin n ↦ b i) < x ∧ x < b n) :=
  rfl

/-- Unfolding characterization of `BakerPlayerOneStrategy.IsWinningFor`. -/
@[grind =]
lemma isWinningFor_iff {σ : BakerPlayerOneStrategy X} {S : Set X} :
    σ.IsWinningFor S ↔
      ∀ b : ℕ → X, σ.IsLegalPlay b →
        ∃ x ∈ S, ∀ n : ℕ, σ.move (List.ofFn fun i : Fin n ↦ b i) < x ∧ x < b n :=
  Iff.rfl

/-- Subset monotonicity for winning strategies of Player I. -/
lemma IsWinningFor.mono {σ : BakerPlayerOneStrategy X} {S T : Set X}
    (hσ : σ.IsWinningFor S) (hST : S ⊆ T) : σ.IsWinningFor T := fun b hb ↦
  let ⟨x, hxS, hx⟩ := hσ b hb
  ⟨x, hST hxS, hx⟩

end BakerPlayerOneStrategy

/-- Existence of a winning strategy for Player I on `S` in $BG(X, S)$. -/
@[expose] def HasWinningBakerStrategyI {X : Type*} [LT X] (S : Set X) : Prop :=
  ∃ σ : BakerPlayerOneStrategy X, σ.IsWinningFor S

/-- Definitional expansion of `HasWinningBakerStrategyI`. -/
lemma hasWinningBakerStrategyI_def {X : Type*} [LT X] (S : Set X) :
    HasWinningBakerStrategyI S = ∃ σ : BakerPlayerOneStrategy X, σ.IsWinningFor S :=
  rfl

/-- Unfolding characterization of `HasWinningBakerStrategyI`. -/
@[grind =]
lemma hasWinningBakerStrategyI_iff {X : Type*} [LT X] {S : Set X} :
    HasWinningBakerStrategyI S ↔ ∃ σ : BakerPlayerOneStrategy X, σ.IsWinningFor S :=
  Iff.rfl

/-- Subset monotonicity of `HasWinningBakerStrategyI`. -/
lemma HasWinningBakerStrategyI.mono {X : Type*} [LT X] {S T : Set X}
    (hS : HasWinningBakerStrategyI S) (hST : S ⊆ T) : HasWinningBakerStrategyI T :=
  let ⟨σ, hσ⟩ := hS
  ⟨σ, hσ.mono hST⟩

/-- A strategy for Player II in the Baker--Cantor game $BG(X, S)$, choosing `move [a] > a` on
Player I's opening move and, after each valid move $a$ by Player I, a point strictly between $a$
and Player II's previous move. -/
@[ext]
structure BakerPlayerTwoStrategy (X : Type*) [LT X] where
  /-- Move chosen by Player II given the nonempty history of Player I's moves. -/
  move : List X → X
  /-- Player II's first response lies strictly above Player I's opening move. -/
  move_singleton_gt : ∀ a : X, a < move [a]
  /-- When Player I plays $a$ strictly between $a_{\mathrm{prev}}$ and Player II's previous
  response, Player II's next response lies strictly between $a$ and the previous response. -/
  move_concat_between :
    ∀ (h : List X) (a_prev a : X),
      a_prev < a → a < move (h ++ [a_prev]) →
      a < move (h ++ [a_prev, a]) ∧ move (h ++ [a_prev, a]) < move (h ++ [a_prev])

namespace BakerPlayerTwoStrategy

variable {X : Type*} [LT X]

/-- Predicate asserting that `a : ℕ → X` is a legal sequence of moves by Player I against
Player II's strategy `τ`. -/
@[expose] def IsLegalPlay (τ : BakerPlayerTwoStrategy X) (a : ℕ → X) : Prop :=
  ∀ n : ℕ, a n < a (n + 1) ∧ a (n + 1) < τ.move (List.ofFn fun i : Fin (n + 1) ↦ a i)

/-- Definitional expansion of `BakerPlayerTwoStrategy.IsLegalPlay`. -/
lemma isLegalPlay_def (τ : BakerPlayerTwoStrategy X) (a : ℕ → X) :
    τ.IsLegalPlay a =
      ∀ n : ℕ, a n < a (n + 1) ∧
        a (n + 1) < τ.move (List.ofFn fun i : Fin (n + 1) ↦ a i) :=
  rfl

/-- Unfolding characterization of `BakerPlayerTwoStrategy.IsLegalPlay`. -/
@[grind =]
lemma isLegalPlay_iff {τ : BakerPlayerTwoStrategy X} {a : ℕ → X} :
    τ.IsLegalPlay a ↔
      ∀ n : ℕ, a n < a (n + 1) ∧
        a (n + 1) < τ.move (List.ofFn fun i : Fin (n + 1) ↦ a i) :=
  Iff.rfl

/-- In any legal play against `τ`, Player II's `n`-th response strictly dominates Player I's
`n`-th move. -/
lemma IsLegalPlay.lt_move {τ : BakerPlayerTwoStrategy X} {a : ℕ → X}
    (ha : τ.IsLegalPlay a) (n : ℕ) :
    a n < τ.move (List.ofFn fun i : Fin (n + 1) ↦ a i) := by
  induction n with
  | zero =>
    simpa using τ.move_singleton_gt (a 0)
  | succ k _ =>
    have hk := ha k
    have hprev :
        (List.ofFn fun i : Fin (k + 1) ↦ a i) =
          (List.ofFn fun i : Fin k ↦ a i) ++ [a k] := by
      simpa using List.ofFn_succ' (f := fun i : Fin (k + 1) ↦ a i)
    have hcurr :
        (List.ofFn fun i : Fin (k + 2) ↦ a i) =
          (List.ofFn fun i : Fin k ↦ a i) ++ [a k, a (k + 1)] := by
      rw [List.ofFn_succ']
      simpa [List.append_assoc] using
        congrArg (· ++ [a (k + 1)]) (List.ofFn_succ' (f := fun i : Fin (k + 1) ↦ a i))
    rw [hcurr]
    rw [hprev] at hk
    exact (τ.move_concat_between (List.ofFn fun i : Fin k ↦ a i) (a k) (a (k + 1)) hk.1 hk.2).1

/-- Player I's moves in a legal play against `τ` form a strictly increasing sequence. -/
lemma IsLegalPlay.strictMono_play {Y : Type*} [Preorder Y] {τ : BakerPlayerTwoStrategy Y}
    {a : ℕ → Y} (ha : τ.IsLegalPlay a) : StrictMono a :=
  strictMono_nat_of_lt_succ fun n ↦ (ha n).1

/-- Player II's responses in a legal play against `τ` form a strictly decreasing sequence. -/
lemma IsLegalPlay.strictAnti_response {Y : Type*} [Preorder Y] {τ : BakerPlayerTwoStrategy Y}
    {a : ℕ → Y} (ha : τ.IsLegalPlay a) :
    StrictAnti fun n ↦ τ.move (List.ofFn fun i : Fin (n + 1) ↦ a i) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    have hn := ha n
    have hprev :
        (List.ofFn fun i : Fin (n + 1) ↦ a i) =
          (List.ofFn fun i : Fin n ↦ a i) ++ [a n] := by
      simpa using List.ofFn_succ' (f := fun i : Fin (n + 1) ↦ a i)
    have hcurr :
        (List.ofFn fun i : Fin (n + 2) ↦ a i) =
          (List.ofFn fun i : Fin n ↦ a i) ++ [a n, a (n + 1)] := by
      rw [List.ofFn_succ']
      simpa [List.append_assoc] using
        congrArg (· ++ [a (n + 1)]) (List.ofFn_succ' (f := fun i : Fin (n + 1) ↦ a i))
    rw [hcurr, hprev]
    rw [hprev] at hn
    exact (τ.move_concat_between (List.ofFn fun i : Fin n ↦ a i) (a n) (a (n + 1)) hn.1 hn.2).2

/-- `τ` is a winning strategy for Player II on `S` if for every legal play `a` by Player I, no
element of `S` lies in the intersection of all nested intervals. -/
@[expose] def IsWinningFor (τ : BakerPlayerTwoStrategy X) (S : Set X) : Prop :=
  ∀ a : ℕ → X, τ.IsLegalPlay a →
    ¬ ∃ x ∈ S, ∀ n : ℕ, a n < x ∧ x < τ.move (List.ofFn fun i : Fin (n + 1) ↦ a i)

/-- Definitional expansion of `BakerPlayerTwoStrategy.IsWinningFor`. -/
lemma isWinningFor_def (τ : BakerPlayerTwoStrategy X) (S : Set X) :
    τ.IsWinningFor S =
      (∀ a : ℕ → X, τ.IsLegalPlay a →
        ¬ ∃ x ∈ S, ∀ n : ℕ, a n < x ∧ x < τ.move (List.ofFn fun i : Fin (n + 1) ↦ a i)) :=
  rfl

/-- Unfolding characterization of `BakerPlayerTwoStrategy.IsWinningFor`. -/
@[grind =]
lemma isWinningFor_iff {τ : BakerPlayerTwoStrategy X} {S : Set X} :
    τ.IsWinningFor S ↔
      ∀ a : ℕ → X, τ.IsLegalPlay a →
        ¬ ∃ x ∈ S, ∀ n : ℕ, a n < x ∧ x < τ.move (List.ofFn fun i : Fin (n + 1) ↦ a i) :=
  Iff.rfl

/-- Antitonicity of `BakerPlayerTwoStrategy.IsWinningFor` under subset inclusion. -/
lemma IsWinningFor.mono {τ : BakerPlayerTwoStrategy X} {S T : Set X}
    (hτ : τ.IsWinningFor T) (hST : S ⊆ T) : τ.IsWinningFor S :=
  fun a ha ⟨x, hxS, hx⟩ ↦ hτ a ha ⟨x, hST hxS, hx⟩

end BakerPlayerTwoStrategy

/-- Existence of a winning strategy for Player II on `S` in $BG(X, S)$. -/
@[expose] def HasWinningBakerStrategyII {X : Type*} [LT X] (S : Set X) : Prop :=
  ∃ τ : BakerPlayerTwoStrategy X, τ.IsWinningFor S

/-- Definitional expansion of `HasWinningBakerStrategyII`. -/
lemma hasWinningBakerStrategyII_def {X : Type*} [LT X] (S : Set X) :
    HasWinningBakerStrategyII S = ∃ τ : BakerPlayerTwoStrategy X, τ.IsWinningFor S :=
  rfl

/-- Unfolding characterization of `HasWinningBakerStrategyII`. -/
@[grind =]
lemma hasWinningBakerStrategyII_iff {X : Type*} [LT X] {S : Set X} :
    HasWinningBakerStrategyII S ↔ ∃ τ : BakerPlayerTwoStrategy X, τ.IsWinningFor S :=
  Iff.rfl

/-- Antitonicity of `HasWinningBakerStrategyII` under subset inclusion. -/
lemma HasWinningBakerStrategyII.mono {X : Type*} [LT X] {S T : Set X}
    (hT : HasWinningBakerStrategyII T) (hST : S ⊆ T) : HasWinningBakerStrategyII S :=
  let ⟨τ, hτ⟩ := hT
  ⟨τ, hτ.mono hST⟩

/-- Players I and II cannot both possess winning strategies on the same subset `S`. -/
theorem not_hasWinningBakerStrategyI_and_two {X : Type*} [Preorder X] (S : Set X) :
    ¬ (HasWinningBakerStrategyI S ∧ HasWinningBakerStrategyII S) := by
  rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
  let hist : ℕ → List X × List X :=
    Nat.rec ([], []) fun _ p ↦
      let a := σ.move p.2
      let b := τ.move (p.1 ++ [a])
      (p.1 ++ [a], p.2 ++ [b])
  let a : ℕ → X := fun n ↦ σ.move (hist n).2
  let b : ℕ → X := fun n ↦ τ.move ((hist n).1 ++ [a n])
  have hhist :
      ∀ n : ℕ,
        (hist n).1 = (List.ofFn fun i : Fin n ↦ a i) ∧
          (hist n).2 = (List.ofFn fun i : Fin n ↦ b i) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · change (hist k).1 ++ [a k] = _
        rw [ih.1]
        simpa using (List.ofFn_succ' (f := fun i : Fin (k + 1) ↦ a i)).symm
      · change (hist k).2 ++ [b k] = _
        rw [ih.2]
        simpa using (List.ofFn_succ' (f := fun i : Fin (k + 1) ↦ b i)).symm
  have ha_eq : ∀ n : ℕ, a n = σ.move (List.ofFn fun i : Fin n ↦ b i) :=
    fun n ↦ congrArg σ.move (hhist n).2
  have hb_eq : ∀ n : ℕ, b n = τ.move (List.ofFn fun i : Fin (n + 1) ↦ a i) := by
    intro n
    change τ.move (hist (n + 1)).1 = _
    rw [(hhist (n + 1)).1]
  have hab :
      ∀ n : ℕ,
        a n < b n ∧ (a n < a (n + 1) ∧ a (n + 1) < b n) ∧
          (a (n + 1) < b (n + 1) ∧ b (n + 1) < b n) := by
    intro n
    have h0 : a 0 < b 0 := τ.move_singleton_gt (a 0)
    have hstep : ∀ k : ℕ, a k < b k →
        (a k < a (k + 1) ∧ a (k + 1) < b k) ∧
          (a (k + 1) < b (k + 1) ∧ b (k + 1) < b k) := by
      intro k hk
      have ha1 : a k < a (k + 1) ∧ a (k + 1) < b k := by
        change σ.move (hist k).2 < σ.move ((hist k).2 ++ [b k]) ∧
          σ.move ((hist k).2 ++ [b k]) < b k
        exact σ.move_concat_between (hist k).2 (b k) hk
      have hb1 : a (k + 1) < b (k + 1) ∧ b (k + 1) < b k := by
        have hcons :
            (hist (k + 1)).1 ++ [a (k + 1)] = (hist k).1 ++ [a k, a (k + 1)] :=
          List.append_assoc (hist k).1 [a k] [a (k + 1)]
        have hres := τ.move_concat_between (hist k).1 (a k) (a (k + 1)) ha1.1 ha1.2
        simpa [b, hcons] using hres
      exact ⟨ha1, hb1⟩
    induction n with
    | zero => exact ⟨h0, hstep 0 h0⟩
    | succ k ih => exact ⟨ih.2.2.1, hstep (k + 1) ih.2.2.1⟩
  have hblegal : σ.IsLegalPlay b := by
    refine ⟨?_, fun n ↦ ?_⟩
    · simpa [ha_eq 0] using (hab 0).1
    · rw [← ha_eq (n + 1)]
      exact (hab n).2.2
  have halegal : τ.IsLegalPlay a := fun n ↦ by
    rw [← hb_eq n]
    exact (hab n).2.1
  obtain ⟨x, hxS, hx⟩ := hσ b hblegal
  exact hτ a halegal ⟨x, hxS, fun n ↦ by simpa [ha_eq n, hb_eq n] using hx n⟩

private lemma hasWinningBakerStrategyII_image_of_orderIso {X Y : Type*} [Preorder X] [Preorder Y]
    (e : X ≃o Y) {S : Set X} (hS : HasWinningBakerStrategyII S) :
    HasWinningBakerStrategyII (e '' S) := by
  obtain ⟨τ, hτ⟩ := hS
  refine ⟨{
    move := fun l ↦ e (τ.move (l.map e.symm))
    move_singleton_gt := fun y ↦ by
      simpa using e.lt_iff_lt.mpr (τ.move_singleton_gt (e.symm y))
    move_concat_between := fun h y_prev y h1 h2 ↦ by
      have h1' : e.symm y_prev < e.symm y := e.symm.lt_iff_lt.mpr h1
      have h2' : e.symm y < τ.move (h.map e.symm ++ [e.symm y_prev]) := by
        simpa [List.map_append] using e.symm.lt_symm_apply.mp h2
      have hres := τ.move_concat_between (h.map e.symm) (e.symm y_prev) (e.symm y) h1' h2'
      refine ⟨?_, ?_⟩
      · simpa [List.map_append] using e.symm.lt_symm_apply.mpr hres.1
      · simpa [List.map_append, e.lt_iff_lt] using hres.2
  }, fun a ha ⟨y, hyS, hy⟩ ↦ ?_⟩
  obtain ⟨x, hxS, rfl⟩ := hyS
  have ha' : τ.IsLegalPlay (e.symm ∘ a) := fun n ↦ by
    have hn := ha n
    refine ⟨e.symm.lt_iff_lt.mpr hn.1, ?_⟩
    have hlt := e.symm.lt_iff_lt.mpr hn.2
    simpa [List.map_ofFn, Function.comp_def] using hlt
  refine hτ (e.symm ∘ a) ha' ⟨x, hxS, fun n ↦ ?_⟩
  have hn := hy n
  refine ⟨by simpa using e.symm.lt_iff_lt.mpr hn.1, ?_⟩
  have hlt := e.symm.lt_iff_lt.mpr hn.2
  simpa [List.map_ofFn, Function.comp_def] using hlt

/-- Existence of a winning strategy for Player II is invariant under order isomorphisms. -/
theorem OrderIso.hasWinningBakerStrategyII_iff {X Y : Type*} [Preorder X] [Preorder Y]
    (e : X ≃o Y) (S : Set X) :
    HasWinningBakerStrategyII (e '' S) ↔ HasWinningBakerStrategyII S :=
  ⟨fun h ↦ by simpa [e.symm_image_image] using hasWinningBakerStrategyII_image_of_orderIso e.symm h,
   hasWinningBakerStrategyII_image_of_orderIso e⟩

end GameDefinitions

section CountableAndWellFounded

private noncomputable def minIn {X : Type*} [LinearOrder X] (B : Set X) [WellFoundedLT ↥B]
    (T : Set X) (hT : (B ∩ T).Nonempty) : X :=
  ((wellFounded_lt (α := ↥B)).min {y : ↥B | y.1 ∈ T}
    ⟨⟨hT.choose, hT.choose_spec.1⟩, hT.choose_spec.2⟩).1

private lemma minIn_mem {X : Type*} [LinearOrder X] (B : Set X) [WellFoundedLT ↥B]
    (T : Set X) (hT : (B ∩ T).Nonempty) : minIn B T hT ∈ B ∧ minIn B T hT ∈ T :=
  ⟨((wellFounded_lt (α := ↥B)).min {y : ↥B | y.1 ∈ T}
      ⟨⟨hT.choose, hT.choose_spec.1⟩, hT.choose_spec.2⟩).2,
    (wellFounded_lt (α := ↥B)).min_mem {y : ↥B | y.1 ∈ T}
      ⟨⟨hT.choose, hT.choose_spec.1⟩, hT.choose_spec.2⟩⟩

private lemma minIn_le {X : Type*} [LinearOrder X] (B : Set X) [WellFoundedLT ↥B]
    (T : Set X) (hT : (B ∩ T).Nonempty) {x : X} (hxB : x ∈ B) (hxT : x ∈ T) :
    minIn B T hT ≤ x :=
  le_of_not_gt fun hlt ↦
    WellFounded.not_lt_min (H := wellFounded_lt (α := ↥B)) {y : ↥B | y.1 ∈ T}
      (x := ⟨x, hxB⟩) hxT hlt

private noncomputable def wellFoundedUnionMoveRev {X : Type*} [LinearOrder X]
    [DenselyOrdered X] [NoMaxOrder X] [Nonempty X]
    (A : ℕ → Set X) (hwf : ∀ n, WellFoundedLT ↥(A n)) : List X → X
  | [] => Classical.arbitrary X
  | [a] =>
    @dite _ (A 0 ∩ Ioi a).Nonempty (Classical.propDecidable _)
      (fun h ↦ minIn (A 0) (Ioi a) h)
      (fun _ ↦ Classical.choose (exists_gt a))
  | a :: a_prev :: rest =>
    let b_prev := wellFoundedUnionMoveRev A hwf (a_prev :: rest)
    let n := rest.length + 1
    @dite _ (a_prev < a ∧ a < b_prev) (Classical.propDecidable _)
      (fun h ↦
        @dite _ (A n ∩ Ioo a b_prev).Nonempty (Classical.propDecidable _)
          (fun hA ↦ minIn (A n) (Ioo a b_prev) hA)
          (fun _ ↦ Classical.choose (exists_between h.2)))
      (fun _ ↦ Classical.choose (exists_gt a))

/-- If $X$ is a nonempty densely ordered linear order without maximal element and $S$ is covered
by a countable family of well-ordered subsets $A_n$, then Player II has a winning strategy on
$S$. -/
theorem hasWinningBakerStrategyII_of_iUnion_wellFoundedLT {X : Type*} [LinearOrder X]
    [DenselyOrdered X] [NoMaxOrder X] [Nonempty X] {S : Set X} (A : ℕ → Set X)
    (hSA : S ⊆ ⋃ n, A n) (hwf : ∀ n, WellFoundedLT ↥(A n)) :
    HasWinningBakerStrategyII S := by
  let moveRev := wellFoundedUnionMoveRev A hwf
  refine ⟨{
    move := fun l ↦ moveRev l.reverse
    move_singleton_gt := fun a ↦ by
      change a < moveRev [a]
      dsimp [moveRev, wellFoundedUnionMoveRev]
      split_ifs with h
      · exact (minIn_mem (A 0) (Ioi a) h).2
      · exact Classical.choose_spec (exists_gt a)
    move_concat_between := fun h a_prev a h1 h2 ↦ by
      have hrev2 : (h ++ [a_prev, a]).reverse = a :: a_prev :: h.reverse := by
        simp [List.reverse_append]
      have hrev1 : (h ++ [a_prev]).reverse = a_prev :: h.reverse := by
        simp [List.reverse_append]
      change a < moveRev (h ++ [a_prev, a]).reverse ∧
        moveRev (h ++ [a_prev, a]).reverse < moveRev (h ++ [a_prev]).reverse
      rw [hrev2, hrev1]
      dsimp [moveRev, wellFoundedUnionMoveRev]
      have h2' : a < wellFoundedUnionMoveRev A hwf (a_prev :: h.reverse) := by
        rw [← hrev1]
        exact h2
      split_ifs with h12 hA
      · exact (minIn_mem (A (h.reverse.length + 1)) (Ioo a _) hA).2
      · exact Classical.choose_spec (exists_between h2')
      · exact False.elim (h12 ⟨h1, h2'⟩)
  }, fun a ha ⟨x, hxS, hx⟩ ↦ ?_⟩
  obtain ⟨n, hxAn⟩ := mem_iUnion.mp (hSA hxS)
  cases n with
  | zero =>
    have hx0 := hx 0
    have hrev0 : (List.ofFn fun i : Fin 1 ↦ a i).reverse = [a 0] := rfl
    have hne : (A 0 ∩ Ioi (a 0)).Nonempty := ⟨x, hxAn, hx0.1⟩
    have hle : moveRev (List.ofFn fun i : Fin 1 ↦ a i).reverse ≤ x := by
      rw [hrev0]
      dsimp [moveRev, wellFoundedUnionMoveRev]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact minIn_le (A 0) (Ioi (a 0)) hne hxAn hx0.1
    exact hle.not_gt hx0.2
  | succ k =>
    have hxk := hx (k + 1)
    have hak := ha k
    have hprev :
        (List.ofFn fun i : Fin (k + 1) ↦ a i) =
          (List.ofFn fun i : Fin k ↦ a i) ++ [a k] := by
      simpa using List.ofFn_succ' (f := fun i : Fin (k + 1) ↦ a i)
    have hcurr :
        (List.ofFn fun i : Fin (k + 2) ↦ a i) =
          (List.ofFn fun i : Fin k ↦ a i) ++ [a k, a (k + 1)] := by
      rw [List.ofFn_succ']
      simpa [List.append_assoc] using
        congrArg (· ++ [a (k + 1)]) (List.ofFn_succ' (f := fun i : Fin (k + 1) ↦ a i))
    let rest := (List.ofFn fun i : Fin k ↦ a i).reverse
    have hlen : rest.length + 1 = k + 1 := by simp [rest]
    have hrev_curr :
        (List.ofFn fun i : Fin (k + 2) ↦ a i).reverse = a (k + 1) :: a k :: rest := by
      rw [hcurr]
      simp [rest, List.reverse_append]
    have hrev_prev :
        (List.ofFn fun i : Fin (k + 1) ↦ a i).reverse = a k :: rest := by
      rw [hprev]
      simp [rest, List.reverse_append]
    have hak2 : a (k + 1) < wellFoundedUnionMoveRev A hwf (a k :: rest) := by
      rw [← hrev_prev]
      exact hak.2
    have hxb : x < wellFoundedUnionMoveRev A hwf (a k :: rest) := by
      rw [← hrev_prev]
      exact (hx k).2
    have hne :
        (A (rest.length + 1) ∩
          Ioo (a (k + 1)) (wellFoundedUnionMoveRev A hwf (a k :: rest))).Nonempty :=
      ⟨x, hlen ▸ hxAn, hxk.1, hxb⟩
    have hle : moveRev (List.ofFn fun i : Fin (k + 2) ↦ a i).reverse ≤ x := by
      rw [hrev_curr]
      dsimp [moveRev, wellFoundedUnionMoveRev]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hak.1, hak2⟩),
        dite_eq_left_of_eq_true (eq_true hne)]
      exact minIn_le (A (rest.length + 1)) _ hne (hlen ▸ hxAn) ⟨hxk.1, hxb⟩
    exact hle.not_gt hxk.2

/-- If $X$ is a nonempty densely ordered linear order without maximal element and $S \subseteq X$
is countable, then Player II has a winning strategy on $S$. -/
theorem hasWinningBakerStrategyII_of_countable {X : Type*} [LinearOrder X]
    [DenselyOrdered X] [NoMaxOrder X] [Nonempty X] {S : Set X} (hS : S.Countable) :
    HasWinningBakerStrategyII S := by
  by_cases hne : S.Nonempty
  · have hcnt : Countable ↥S := hS.to_subtype
    have hne' : Nonempty ↥S := hne.to_subtype
    obtain ⟨f, hf⟩ := exists_surjective_nat ↥S
    refine hasWinningBakerStrategyII_of_iUnion_wellFoundedLT
      (fun n ↦ {(f n).1}) (fun x hx ↦ ?_) (fun n ↦ Finite.to_wellFoundedLT)
    obtain ⟨n, hn⟩ := hf ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨n, congrArg Subtype.val hn.symm⟩
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact hasWinningBakerStrategyII_of_iUnion_wellFoundedLT
      (fun _ ↦ ∅) (fun _ h ↦ False.elim h) (fun _ ↦ Finite.to_wellFoundedLT)

end CountableAndWellFounded

section SetwiseDecreasingUnion

private inductive BlockState (X ι : Type*)
  | init
  | blocked (aPrev bPrev : X)
  | searchFirst (aPrev bPrev : X)
  | searching (aPrev bPrev : X) (α : ι)
  | following (aPrev bPrev : X) (idx : ι) (simRev : List X)
  | invalid (aPrev bPrev : X)

private noncomputable def searchStep {X ι : Type*} [LinearOrder X] [DenselyOrdered X]
    [LinearOrder ι] [WellFoundedLT ι]
    (τ : ι → BakerPlayerTwoStrategy X) (S : ι → Set X)
    (a bPrev : X) (hab : a < bPrev) (hL : {i : ι | ∃ y ∈ S i, y < a}.Nonempty) :
    X × BlockState X ι :=
  let α := (wellFounded_lt (α := ι)).min {i : ι | ∃ y ∈ S i, y < a} hL
  @dite _ (S α ∩ Ioo a bPrev).Nonempty (Classical.propDecidable _)
    (fun hSα ↦
      let b := Classical.choose (exists_between
        (lt_min hSα.choose_spec.2.1 (lt_min hab ((τ α).move_singleton_gt a))))
      (b, BlockState.following a b α [a]))
    (fun _ ↦
      @dite _ (∃ b ∈ Ioo a bPrev, (⋃ i < α, S i) ∩ Ioo a b = ∅) (Classical.propDecidable _)
        (fun hBlk ↦ (hBlk.choose, BlockState.blocked a hBlk.choose))
        (fun _ ↦
          let b := Classical.choose (exists_between hab)
          (b, BlockState.searching a b α)))

private lemma searchStep_between {X ι : Type*} [LinearOrder X] [DenselyOrdered X]
    [LinearOrder ι] [WellFoundedLT ι]
    (τ : ι → BakerPlayerTwoStrategy X) (S : ι → Set X)
    (a bPrev : X) (hab : a < bPrev) (hL : {i : ι | ∃ y ∈ S i, y < a}.Nonempty) :
    (searchStep τ S a bPrev hab hL).1 ∈ Ioo a bPrev := by
  dsimp [searchStep]
  set α := (wellFounded_lt (α := ι)).min {i : ι | ∃ y ∈ S i, y < a} hL
  by_cases hSα : (S α ∩ Ioo a bPrev).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hSα)]
    have hb := Classical.choose_spec (exists_between
      (lt_min hSα.choose_spec.2.1 (lt_min hab ((τ α).move_singleton_gt a))))
    exact ⟨hb.1, lt_of_lt_of_le hb.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  · rw [dite_eq_right_of_eq_false (eq_false hSα)]
    by_cases hBlk : ∃ b ∈ Ioo a bPrev, (⋃ i < α, S i) ∩ Ioo a b = ∅
    · rw [dite_eq_left_of_eq_true (eq_true hBlk)]
      exact hBlk.choose_spec.1
    · rw [dite_eq_right_of_eq_false (eq_false hBlk)]
      exact Classical.choose_spec (exists_between hab)

private noncomputable def ltSetUnionStep {X ι : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [LinearOrder ι] [WellFoundedLT ι]
    (τ : ι → BakerPlayerTwoStrategy X) (S : ι → Set X)
    (st : BlockState X ι) (a : X) : X × BlockState X ι :=
  match st with
  | BlockState.init =>
    @dite _ (∃ b > a, (⋃ i, S i) ∩ Ioo a b = ∅) (Classical.propDecidable _)
      (fun hBlk ↦ (hBlk.choose, BlockState.blocked a hBlk.choose))
      (fun _ ↦
        let b := Classical.choose (exists_gt a)
        (b, BlockState.searchFirst a b))
  | BlockState.blocked aPrev bPrev =>
    @dite _ (aPrev < a ∧ a < bPrev) (Classical.propDecidable _)
      (fun h ↦
        let b := Classical.choose (exists_between h.2)
        (b, BlockState.blocked a b))
      (fun _ ↦
        let b := Classical.choose (exists_gt a)
        (b, BlockState.invalid a b))
  | BlockState.searchFirst aPrev bPrev =>
    @dite _ (aPrev < a ∧ a < bPrev) (Classical.propDecidable _)
      (fun h ↦
        @dite _ {i : ι | ∃ y ∈ S i, y < a}.Nonempty (Classical.propDecidable _)
          (fun hL ↦ searchStep τ S a bPrev h.2 hL)
          (fun _ ↦
            let b := Classical.choose (exists_between h.2)
            (b, BlockState.invalid a b)))
      (fun _ ↦
        let b := Classical.choose (exists_gt a)
        (b, BlockState.invalid a b))
  | BlockState.searching aPrev bPrev _ =>
    @dite _ (aPrev < a ∧ a < bPrev) (Classical.propDecidable _)
      (fun h ↦
        @dite _ {i : ι | ∃ y ∈ S i, y < a}.Nonempty (Classical.propDecidable _)
          (fun hL ↦ searchStep τ S a bPrev h.2 hL)
          (fun _ ↦
            let b := Classical.choose (exists_between h.2)
            (b, BlockState.invalid a b)))
      (fun _ ↦
        let b := Classical.choose (exists_gt a)
        (b, BlockState.invalid a b))
  | BlockState.following aPrev bPrev idx simRev =>
    @dite _ (aPrev < a ∧ a < bPrev) (Classical.propDecidable _)
      (fun h ↦
        let simRev' := a :: simRev
        let b' := (τ idx).move simRev'.reverse
        @dite _ (a < b') (Classical.propDecidable _)
          (fun hab' ↦
            let b := Classical.choose (exists_between (lt_min h.2 hab'))
            (b, BlockState.following a b idx simRev'))
          (fun _ ↦
            let b := Classical.choose (exists_between h.2)
            (b, BlockState.invalid a b)))
      (fun _ ↦
        let b := Classical.choose (exists_gt a)
        (b, BlockState.invalid a b))
  | BlockState.invalid aPrev bPrev =>
    @dite _ (aPrev < a ∧ a < bPrev) (Classical.propDecidable _)
      (fun h ↦
        let b := Classical.choose (exists_between h.2)
        (b, BlockState.invalid a b))
      (fun _ ↦
        let b := Classical.choose (exists_gt a)
        (b, BlockState.invalid a b))

private noncomputable def ltSetUnionRunRev {X ι : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] [LinearOrder ι] [WellFoundedLT ι]
    (τ : ι → BakerPlayerTwoStrategy X) (S : ι → Set X) : List X → X × BlockState X ι
  | [] => (Classical.arbitrary X, BlockState.init)
  | [a] => ltSetUnionStep τ S BlockState.init a
  | a :: prev :: rest =>
    ltSetUnionStep τ S (ltSetUnionRunRev τ S (prev :: rest)).2 a

private lemma ltSetUnionStep_gt {X ι : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [LinearOrder ι] [WellFoundedLT ι]
    (τ : ι → BakerPlayerTwoStrategy X) (S : ι → Set X) (st : BlockState X ι) (a : X) :
    a < (ltSetUnionStep τ S st a).1 := by
  cases st with
  | init =>
    dsimp [ltSetUnionStep]
    split_ifs with hBlk
    · exact hBlk.choose_spec.1
    · exact Classical.choose_spec (exists_gt a)
  | blocked aPrev bPrev =>
    dsimp [ltSetUnionStep]
    split_ifs with h
    · exact (Classical.choose_spec (exists_between h.2)).1
    · exact Classical.choose_spec (exists_gt a)
  | searchFirst aPrev bPrev =>
    dsimp [ltSetUnionStep]
    split_ifs with h hL
    · exact (searchStep_between τ S a bPrev h.2 hL).1
    · exact (Classical.choose_spec (exists_between h.2)).1
    · exact Classical.choose_spec (exists_gt a)
  | searching aPrev bPrev α =>
    dsimp [ltSetUnionStep]
    split_ifs with h hL
    · exact (searchStep_between τ S a bPrev h.2 hL).1
    · exact (Classical.choose_spec (exists_between h.2)).1
    · exact Classical.choose_spec (exists_gt a)
  | following aPrev bPrev idx simRev =>
    dsimp [ltSetUnionStep]
    split_ifs with h hab'
    · exact (Classical.choose_spec (exists_between (lt_min h.2 hab'))).1
    · exact (Classical.choose_spec (exists_between h.2)).1
    · exact Classical.choose_spec (exists_gt a)
  | invalid aPrev bPrev =>
    dsimp [ltSetUnionStep]
    split_ifs with h
    · exact (Classical.choose_spec (exists_between h.2)).1
    · exact Classical.choose_spec (exists_gt a)

private lemma ltSetUnionStep_shape {X ι : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [LinearOrder ι] [WellFoundedLT ι]
    (τ : ι → BakerPlayerTwoStrategy X) (S : ι → Set X) (st : BlockState X ι) (a : X) :
    let b := (ltSetUnionStep τ S st a).1
    let st' := (ltSetUnionStep τ S st a).2
    st' = BlockState.blocked a b ∨
      st' = BlockState.searchFirst a b ∨
      (∃ α, st' = BlockState.searching a b α) ∨
      (∃ idx simRev, st' = BlockState.following a b idx simRev) ∨
      st' = BlockState.invalid a b := by
  cases st with
  | init =>
    dsimp [ltSetUnionStep]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | blocked _ _ =>
    dsimp [ltSetUnionStep]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | searchFirst _ _ =>
    dsimp [ltSetUnionStep]
    split_ifs with _ hL
    · dsimp [searchStep]
      split_ifs
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | searching _ _ _ =>
    dsimp [ltSetUnionStep]
    split_ifs with _ hL
    · dsimp [searchStep]
      split_ifs
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | following _ _ _ _ =>
    dsimp [ltSetUnionStep]
    split_ifs
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | invalid _ _ =>
    dsimp [ltSetUnionStep]
    split_ifs <;> exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private def BlockStateInv {X ι : Type*} [LinearOrder X] [LT ι]
    (τ : ι → BakerPlayerTwoStrategy X) (S : ι → Set X) : BlockState X ι → Prop
  | BlockState.init => True
  | BlockState.blocked aPrev bPrev => (⋃ i, S i) ∩ Ioo aPrev bPrev = ∅
  | BlockState.searchFirst aPrev _ =>
    ∀ x, aPrev < x → ((⋃ i, S i) ∩ Ioo aPrev x).Nonempty
  | BlockState.searching aPrev bPrev α =>
    (∃ yLow ∈ S α, yLow < aPrev) ∧
      ∀ x, aPrev < x → x < bPrev → ((⋃ i < α, S i) ∩ Ioo aPrev x).Nonempty
  | BlockState.following aPrev bPrev idx simRev =>
    (∃ yLow ∈ S idx, yLow < aPrev) ∧
      (∃ yHigh ∈ S idx, bPrev < yHigh) ∧
      bPrev < (τ idx).move simRev.reverse ∧
      ∀ aNext, aPrev < aNext → aNext < bPrev →
        aNext < (τ idx).move (aNext :: simRev).reverse
  | BlockState.invalid _ _ => True

private lemma searchStep_inv {X ι : Type*} [LinearOrder X] [DenselyOrdered X]
    [LinearOrder ι] [WellFoundedLT ι]
    (τ : ι → BakerPlayerTwoStrategy X) (S : ι → Set X)
    (hlt : ∀ ⦃i j : ι⦄, i < j → Set.LtSet (S j) (S i))
    (a bPrev : X) (hab : a < bPrev) (hL : {i : ι | ∃ y ∈ S i, y < a}.Nonempty) :
    BlockStateInv τ S (searchStep τ S a bPrev hab hL).2 := by
  dsimp [searchStep]
  set α := (wellFounded_lt (α := ι)).min {i : ι | ∃ y ∈ S i, y < a} hL
  have hα_mem : ∃ y ∈ S α, y < a :=
    (wellFounded_lt (α := ι)).min_mem {i : ι | ∃ y ∈ S i, y < a} hL
  by_cases hSα : (S α ∩ Ioo a bPrev).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hSα)]
    have hb := Classical.choose_spec (exists_between
      (lt_min hSα.choose_spec.2.1 (lt_min hab ((τ α).move_singleton_gt a))))
    have hb_move :
        Classical.choose (exists_between
          (lt_min hSα.choose_spec.2.1 (lt_min hab ((τ α).move_singleton_gt a)))) <
        (τ α).move [a] :=
      lt_of_lt_of_le hb.2 ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨hα_mem,
      ⟨hSα.choose, hSα.choose_spec.1, lt_of_lt_of_le hb.2 (min_le_left _ _)⟩,
      by simpa using hb_move, fun aNext ha1 ha2 ↦ ?_⟩
    simpa using ((τ α).move_concat_between [] a aNext ha1 (ha2.trans hb_move)).1
  · rw [dite_eq_right_of_eq_false (eq_false hSα)]
    by_cases hBlk : ∃ b ∈ Ioo a bPrev, (⋃ i < α, S i) ∩ Ioo a b = ∅
    · rw [dite_eq_left_of_eq_true (eq_true hBlk)]
      change (⋃ i, S i) ∩ Ioo a hBlk.choose = ∅
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hxU, hax, hxb⟩
      obtain ⟨j, hxSj⟩ := mem_iUnion.mp hxU
      rcases lt_trichotomy j α with hjα | rfl | hαj
      · exact (eq_empty_iff_forall_notMem.mp hBlk.choose_spec.2 x)
          ⟨mem_iUnion₂.mpr ⟨j, hjα, hxSj⟩, hax, hxb⟩
      · exact hSα ⟨x, hxSj, hax, lt_trans hxb hBlk.choose_spec.1.2⟩
      · obtain ⟨yLow, hyLow, hyLow_a⟩ := hα_mem
        exact (hax.trans' hyLow_a).not_gt ((hlt hαj).lt hxSj hyLow)
    · rw [dite_eq_right_of_eq_false (eq_false hBlk)]
      refine ⟨hα_mem, fun x hax hxb ↦ ?_⟩
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      exact hBlk ⟨x, ⟨hax, hxb.trans (Classical.choose_spec (exists_between hab)).2⟩, hemp⟩

private lemma ltSetUnionStep_inv {X ι : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [LinearOrder ι] [WellFoundedLT ι]
    (τ : ι → BakerPlayerTwoStrategy X) (S : ι → Set X)
    (hlt : ∀ ⦃i j : ι⦄, i < j → Set.LtSet (S j) (S i))
    {st : BlockState X ι} (hst : BlockStateInv τ S st) (a : X) :
    BlockStateInv τ S (ltSetUnionStep τ S st a).2 := by
  cases st with
  | init =>
    dsimp [ltSetUnionStep]
    split_ifs with hBlk
    · exact hBlk.choose_spec.2
    · intro x hax
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      exact hBlk ⟨x, hax, hemp⟩
  | blocked aPrev bPrev =>
    dsimp [ltSetUnionStep]
    split_ifs with h
    · have hb := Classical.choose_spec (exists_between h.2)
      change (⋃ i, S i) ∩ Ioo a _ = ∅
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hxU, hax, hxb⟩
      exact (eq_empty_iff_forall_notMem.mp hst x)
        ⟨hxU, h.1.trans hax, hxb.trans hb.2⟩
    · trivial
  | searchFirst aPrev bPrev =>
    dsimp [ltSetUnionStep]
    split_ifs with h hL
    · exact searchStep_inv τ S hlt a bPrev h.2 hL
    · trivial
    · trivial
  | searching aPrev bPrev α =>
    dsimp [ltSetUnionStep]
    split_ifs with h hL
    · exact searchStep_inv τ S hlt a bPrev h.2 hL
    · trivial
    · trivial
  | following aPrev bPrev idx simRev =>
    dsimp [ltSetUnionStep]
    split_ifs with h hab'
    · have hb := Classical.choose_spec (exists_between (lt_min h.2 hab'))
      have hb_move :
          Classical.choose (exists_between (lt_min h.2 hab')) <
            (τ idx).move (a :: simRev).reverse :=
        lt_of_lt_of_le hb.2 (min_le_right _ _)
      obtain ⟨yLow, hyLow, hyLow_a⟩ := hst.1
      refine ⟨⟨yLow, hyLow, hyLow_a.trans h.1⟩,
        ⟨hst.2.1.choose, hst.2.1.choose_spec.1,
          (lt_of_lt_of_le hb.2 (min_le_left _ _)).trans hst.2.1.choose_spec.2⟩,
        hb_move, fun aNext ha1 ha2 ↦ ?_⟩
      have hres := (τ idx).move_concat_between simRev.reverse a aNext ha1
        (by simpa using ha2.trans hb_move)
      simpa [List.append_assoc] using hres.1
    · trivial
    · trivial
  | invalid aPrev bPrev =>
    dsimp [ltSetUnionStep]
    split_ifs <;> trivial

/-- If $X$ is a nonempty densely ordered linear order without maximal element, $\iota$ is a
well-ordered linear order, and $(S_i)_{i \in \iota}$ is a family of subsets of $X$ such that
Player II has a winning strategy on each $S_i$ and $S_j <_s S_i$ whenever $i < j$, then Player II
has a winning strategy on $\bigcup_{i \in \iota} S_i$. -/
theorem hasWinningBakerStrategyII_iUnion_of_ltSet {X : Type*} [LinearOrder X]
    [DenselyOrdered X] [NoMaxOrder X] [Nonempty X]
    {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    (S : ι → Set X) (hwin : ∀ i, HasWinningBakerStrategyII (S i))
    (hlt : ∀ ⦃i j : ι⦄, i < j → Set.LtSet (S j) (S i)) :
    HasWinningBakerStrategyII (⋃ i, S i) := by
  classical
  let τ : ι → BakerPlayerTwoStrategy X := fun i ↦ Classical.choose (hwin i)
  have hτ : ∀ i, (τ i).IsWinningFor (S i) := fun i ↦ Classical.choose_spec (hwin i)
  let runRev := ltSetUnionRunRev τ S
  have hstep_between :
      ∀ (st : BlockState X ι) (aPrev bPrev a : X),
        (st = BlockState.blocked aPrev bPrev ∨
          st = BlockState.searchFirst aPrev bPrev ∨
          (∃ α, st = BlockState.searching aPrev bPrev α) ∨
          (∃ idx simRev, st = BlockState.following aPrev bPrev idx simRev) ∨
          st = BlockState.invalid aPrev bPrev) →
        aPrev < a → a < bPrev →
        a < (ltSetUnionStep τ S st a).1 ∧ (ltSetUnionStep τ S st a).1 < bPrev := by
    intro st aPrev bPrev a hst h1 h2
    refine ⟨ltSetUnionStep_gt τ S st a, ?_⟩
    rcases hst with rfl | rfl | ⟨α, rfl⟩ | ⟨idx, simRev, rfl⟩ | rfl
    · dsimp [ltSetUnionStep]
      rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]
      exact (Classical.choose_spec (exists_between h2)).2
    · dsimp [ltSetUnionStep]
      rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]
      split_ifs with hL
      · exact (searchStep_between τ S a bPrev h2 hL).2
      · exact (Classical.choose_spec (exists_between h2)).2
    · dsimp [ltSetUnionStep]
      rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]
      split_ifs with hL
      · exact (searchStep_between τ S a bPrev h2 hL).2
      · exact (Classical.choose_spec (exists_between h2)).2
    · dsimp [ltSetUnionStep]
      rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]
      split_ifs with hab'
      · exact lt_of_lt_of_le (Classical.choose_spec (exists_between (lt_min h2 hab'))).2
          (min_le_left _ _)
      · exact (Classical.choose_spec (exists_between h2)).2
    · dsimp [ltSetUnionStep]
      rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]
      exact (Classical.choose_spec (exists_between h2)).2
  refine ⟨{
    move := fun l ↦ (runRev l.reverse).1
    move_singleton_gt := fun a ↦ ltSetUnionStep_gt τ S BlockState.init a
    move_concat_between := fun h a_prev a h1 h2 ↦ by
      have hrev2 : (h ++ [a_prev, a]).reverse = a :: a_prev :: h.reverse := by
        simp [List.reverse_append]
      have hrev1 : (h ++ [a_prev]).reverse = a_prev :: h.reverse := by
        simp [List.reverse_append]
      change a < (runRev (h ++ [a_prev, a]).reverse).1 ∧
        (runRev (h ++ [a_prev, a]).reverse).1 < (runRev (h ++ [a_prev]).reverse).1
      rw [hrev2, hrev1]
      dsimp [runRev, ltSetUnionRunRev]
      have h2' : a < (ltSetUnionRunRev τ S (a_prev :: h.reverse)).1 := by
        rw [← hrev1]
        exact h2
      have hshape :
          let r := ltSetUnionRunRev τ S (a_prev :: h.reverse)
          r.2 = BlockState.blocked a_prev r.1 ∨
            r.2 = BlockState.searchFirst a_prev r.1 ∨
            (∃ α, r.2 = BlockState.searching a_prev r.1 α) ∨
            (∃ idx simRev, r.2 = BlockState.following a_prev r.1 idx simRev) ∨
            r.2 = BlockState.invalid a_prev r.1 := by
        cases hrev_eq : h.reverse with
        | nil => exact ltSetUnionStep_shape τ S BlockState.init a_prev
        | cons a2 rest2 =>
          exact ltSetUnionStep_shape τ S (ltSetUnionRunRev τ S (a2 :: rest2)).2 a_prev
      exact hstep_between _ a_prev _ a hshape h1 h2'
  }, fun a ha ⟨x, hxU, hx⟩ ↦ ?_⟩
  let st : ℕ → BlockState X ι :=
    fun n ↦ (runRev (List.ofFn fun i : Fin (n + 1) ↦ a i).reverse).2
  let b : ℕ → X :=
    fun n ↦ (runRev (List.ofFn fun i : Fin (n + 1) ↦ a i).reverse).1
  have hst0 : (b 0, st 0) = ltSetUnionStep τ S BlockState.init (a 0) := rfl
  have hst_succ :
      ∀ n : ℕ, (b (n + 1), st (n + 1)) = ltSetUnionStep τ S (st n) (a (n + 1)) := by
    intro n
    have hprev :
        (List.ofFn fun i : Fin (n + 1) ↦ a i) =
          (List.ofFn fun i : Fin n ↦ a i) ++ [a n] := by
      simpa using List.ofFn_succ' (f := fun i : Fin (n + 1) ↦ a i)
    have hcurr :
        (List.ofFn fun i : Fin (n + 2) ↦ a i) =
          (List.ofFn fun i : Fin n ↦ a i) ++ [a n, a (n + 1)] := by
      rw [List.ofFn_succ']
      simpa [List.append_assoc] using
        congrArg (· ++ [a (n + 1)]) (List.ofFn_succ' (f := fun i : Fin (n + 1) ↦ a i))
    have hrev_curr :
        (List.ofFn fun i : Fin (n + 2) ↦ a i).reverse =
          a (n + 1) :: a n :: (List.ofFn fun i : Fin n ↦ a i).reverse := by
      rw [hcurr]
      simp [List.reverse_append]
    have hrev_prev :
        (List.ofFn fun i : Fin (n + 1) ↦ a i).reverse =
          a n :: (List.ofFn fun i : Fin n ↦ a i).reverse := by
      rw [hprev]
      simp [List.reverse_append]
    dsimp [b, st, runRev]
    rw [hrev_curr, hrev_prev]
    rfl
  have hinv_shape :
      ∀ n : ℕ,
        BlockStateInv τ S (st n) ∧
          (st n = BlockState.blocked (a n) (b n) ∨
            st n = BlockState.searchFirst (a n) (b n) ∨
            (∃ α, st n = BlockState.searching (a n) (b n) α) ∨
            (∃ idx simRev, st n = BlockState.following (a n) (b n) idx simRev)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨ltSetUnionStep_inv τ S hlt (st := BlockState.init) trivial (a 0), ?_⟩
      rcases ltSetUnionStep_shape τ S BlockState.init (a 0) with h | h | h | h | h
      · exact Or.inl (by simpa [b, st, runRev, ltSetUnionRunRev] using h)
      · exact Or.inr (Or.inl (by simpa [b, st, runRev, ltSetUnionRunRev] using h))
      · obtain ⟨α, h'⟩ := h
        exact Or.inr (Or.inr (Or.inl ⟨α, by simpa [b, st, runRev, ltSetUnionRunRev] using h'⟩))
      · obtain ⟨idx, sr, h'⟩ := h
        exact Or.inr (Or.inr (Or.inr
          ⟨idx, sr, by simpa [b, st, runRev, ltSetUnionRunRev] using h'⟩))
      · have h' : (ltSetUnionStep τ S BlockState.init (a 0)).2 = _ := h
        dsimp [ltSetUnionStep] at h'
        split_ifs at h'
    | succ k ih =>
      obtain ⟨hinvk, hshapek⟩ := ih
      have heq : st (k + 1) = (ltSetUnionStep τ S (st k) (a (k + 1))).2 :=
        congrArg Prod.snd (hst_succ k)
      refine ⟨heq ▸ ltSetUnionStep_inv τ S hlt hinvk (a (k + 1)), ?_⟩
      have hk := ha k
      have hsucc := hst_succ k
      rcases hshapek with hblk | hsf | ⟨α, hsr⟩ | ⟨idx, simRev, hfol⟩
      · rw [hblk] at hsucc
        dsimp [ltSetUnionStep] at hsucc
        rw [dite_eq_left_of_eq_true (eq_true ⟨hk.1, hk.2⟩)] at hsucc
        obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
        rw [← hb'] at hst'
        exact Or.inl hst'
      · have hinvk' : BlockStateInv τ S (BlockState.searchFirst (a k) (b k)) := hsf ▸ hinvk
        obtain ⟨y, hyU, _, hya⟩ := hinvk' (a (k + 1)) hk.1
        obtain ⟨i, hySi⟩ := mem_iUnion.mp hyU
        have hL : {i : ι | ∃ y ∈ S i, y < a (k + 1)}.Nonempty := ⟨i, y, hySi, hya⟩
        rw [hsf] at hsucc
        dsimp [ltSetUnionStep] at hsucc
        rw [dite_eq_left_of_eq_true (eq_true ⟨hk.1, hk.2⟩),
          dite_eq_left_of_eq_true (eq_true hL)] at hsucc
        dsimp [searchStep] at hsucc
        split_ifs at hsucc
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact Or.inr (Or.inr (Or.inr ⟨_, _, hst'⟩))
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact Or.inl hst'
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact Or.inr (Or.inr (Or.inl ⟨_, hst'⟩))
      · have hinvk' : BlockStateInv τ S (BlockState.searching (a k) (b k) α) := hsr ▸ hinvk
        obtain ⟨y, hyU, _, hya⟩ := hinvk'.2 (a (k + 1)) hk.1 hk.2
        obtain ⟨i, _, hySi⟩ := mem_iUnion₂.mp hyU
        have hL : {i : ι | ∃ y ∈ S i, y < a (k + 1)}.Nonempty := ⟨i, y, hySi, hya⟩
        rw [hsr] at hsucc
        dsimp [ltSetUnionStep] at hsucc
        rw [dite_eq_left_of_eq_true (eq_true ⟨hk.1, hk.2⟩),
          dite_eq_left_of_eq_true (eq_true hL)] at hsucc
        dsimp [searchStep] at hsucc
        split_ifs at hsucc
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact Or.inr (Or.inr (Or.inr ⟨_, _, hst'⟩))
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact Or.inl hst'
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact Or.inr (Or.inr (Or.inl ⟨_, hst'⟩))
      · have hinvk' : BlockStateInv τ S (BlockState.following (a k) (b k) idx simRev) :=
          hfol ▸ hinvk
        have hab' : a (k + 1) < (τ idx).move (a (k + 1) :: simRev).reverse :=
          hinvk'.2.2.2 (a (k + 1)) hk.1 hk.2
        rw [hfol] at hsucc
        dsimp [ltSetUnionStep] at hsucc
        rw [dite_eq_left_of_eq_true (eq_true ⟨hk.1, hk.2⟩),
          dite_eq_left_of_eq_true (eq_true hab')] at hsucc
        obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
        rw [← hb'] at hst'
        exact Or.inr (Or.inr (Or.inr ⟨idx, a (k + 1) :: simRev, hst'⟩))
  have hinv : ∀ n : ℕ, BlockStateInv τ S (st n) := fun n ↦ (hinv_shape n).1
  have hshape_n :
      ∀ n : ℕ,
        st n = BlockState.blocked (a n) (b n) ∨
          st n = BlockState.searchFirst (a n) (b n) ∨
          (∃ α, st n = BlockState.searching (a n) (b n) α) ∨
          (∃ idx simRev, st n = BlockState.following (a n) (b n) idx simRev) :=
    fun n ↦ (hinv_shape n).2
  have hterm :
      ∃ N : ℕ,
        (st N = BlockState.blocked (a N) (b N)) ∨
          (∃ idx simRev, st N = BlockState.following (a N) (b N) idx simRev) := by
    by_contra hno
    push Not at hno
    have hsearch :
        ∀ k : ℕ, ∃ α : ι, st (k + 1) = BlockState.searching (a (k + 1)) (b (k + 1)) α := by
      intro k
      have hk := ha k
      have hsucc := hst_succ k
      rcases hshape_n k with hblk | hsf | ⟨α, hsr⟩ | ⟨idx, simRev, hfol⟩
      · exact False.elim ((hno k).1 hblk)
      · have hinvk : BlockStateInv τ S (BlockState.searchFirst (a k) (b k)) := hsf ▸ hinv k
        obtain ⟨y, hyU, _, hya⟩ := hinvk (a (k + 1)) hk.1
        obtain ⟨i, hySi⟩ := mem_iUnion.mp hyU
        have hL : {i : ι | ∃ y ∈ S i, y < a (k + 1)}.Nonempty := ⟨i, y, hySi, hya⟩
        rw [hsf] at hsucc
        dsimp [ltSetUnionStep] at hsucc
        rw [dite_eq_left_of_eq_true (eq_true ⟨hk.1, hk.2⟩),
          dite_eq_left_of_eq_true (eq_true hL)] at hsucc
        dsimp [searchStep] at hsucc
        split_ifs at hsucc
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact False.elim ((hno (k + 1)).2 _ _ hst')
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact False.elim ((hno (k + 1)).1 hst')
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact ⟨_, hst'⟩
      · have hinvk : BlockStateInv τ S (BlockState.searching (a k) (b k) α) := hsr ▸ hinv k
        obtain ⟨y, hyU, _, hya⟩ := hinvk.2 (a (k + 1)) hk.1 hk.2
        obtain ⟨i, _, hySi⟩ := mem_iUnion₂.mp hyU
        have hL : {i : ι | ∃ y ∈ S i, y < a (k + 1)}.Nonempty := ⟨i, y, hySi, hya⟩
        rw [hsr] at hsucc
        dsimp [ltSetUnionStep] at hsucc
        rw [dite_eq_left_of_eq_true (eq_true ⟨hk.1, hk.2⟩),
          dite_eq_left_of_eq_true (eq_true hL)] at hsucc
        dsimp [searchStep] at hsucc
        split_ifs at hsucc
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact False.elim ((hno (k + 1)).2 _ _ hst')
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact False.elim ((hno (k + 1)).1 hst')
        · obtain ⟨hb', hst'⟩ := Prod.mk.inj hsucc
          rw [← hb'] at hst'
          exact ⟨_, hst'⟩
      · exact False.elim ((hno k).2 idx simRev hfol)
    let seq : ℕ → ι := fun k ↦ Classical.choose (hsearch k)
    have hseq : ∀ k : ℕ, st (k + 1) = BlockState.searching (a (k + 1)) (b (k + 1)) (seq k) :=
      fun k ↦ Classical.choose_spec (hsearch k)
    have hdec : ∀ k : ℕ, seq (k + 1) < seq k := by
      intro k
      have hk := ha (k + 1)
      have hsucc := hst_succ (k + 1)
      rw [hseq k, hseq (k + 1)] at hsucc
      have hinvk : BlockStateInv τ S (BlockState.searching (a (k + 1)) (b (k + 1)) (seq k)) :=
        hseq k ▸ hinv (k + 1)
      obtain ⟨y, hyU, _, hya⟩ := hinvk.2 (a (k + 2)) hk.1 hk.2
      obtain ⟨i, hi_lt, hySi⟩ := mem_iUnion₂.mp hyU
      have hL : {i : ι | ∃ y ∈ S i, y < a (k + 2)}.Nonempty := ⟨i, y, hySi, hya⟩
      dsimp [ltSetUnionStep] at hsucc
      rw [dite_eq_left_of_eq_true (eq_true ⟨hk.1, hk.2⟩),
        dite_eq_left_of_eq_true (eq_true hL)] at hsucc
      have hstep_eq :
          searchStep τ S (a (k + 2)) (b (k + 1)) hk.2 hL =
            (b (k + 2), BlockState.searching (a (k + 2)) (b (k + 2)) (seq (k + 1))) :=
        hsucc.symm
      dsimp [searchStep] at hstep_eq
      have hα_eq : seq (k + 1) = (wellFounded_lt (α := ι)).min _ hL := by
        split_ifs at hstep_eq
        · exact absurd (congrArg Prod.snd hstep_eq) (by simp)
        · exact absurd (congrArg Prod.snd hstep_eq) (by simp)
        · injection (congrArg Prod.snd hstep_eq).symm
      rw [hα_eq]
      exact lt_of_le_of_lt
        (le_of_not_gt fun hlt' ↦
          WellFounded.not_lt_min (H := wellFounded_lt (α := ι))
            {i : ι | ∃ y ∈ S i, y < a (k + 2)} (x := i) ⟨y, hySi, hya⟩ hlt')
        hi_lt
    have hno_seq : ∀ x : ι, ∀ k : ℕ, seq k ≠ x := fun x ↦
      (wellFounded_lt (α := ι)).induction (C := fun x ↦ ∀ k : ℕ, seq k ≠ x) x
        fun x ih k hkx ↦ ih (seq (k + 1)) (hkx ▸ hdec k) (k + 1) rfl
    exact hno_seq (seq 0) 0 rfl
  let P : ℕ → Prop := fun N ↦
    (st N = BlockState.blocked (a N) (b N)) ∨
      (∃ idx simRev, st N = BlockState.following (a N) (b N) idx simRev)
  let N := Nat.find hterm
  have hN : P N := Nat.find_spec hterm
  rcases hN with hBlk | ⟨idx, simRev0, hFol0⟩
  · have hinvN : BlockStateInv τ S (BlockState.blocked (a N) (b N)) := hBlk ▸ hinv N
    exact (eq_empty_iff_forall_notMem.mp hinvN x) ⟨hxU, hx N⟩
  · have hsim0 : simRev0 = [a N] := by
      cases hN_eq : N with
      | zero =>
        rw [hN_eq] at hFol0
        have h := hst0
        dsimp [ltSetUnionStep] at h
        split_ifs at h
        · exact absurd ((congrArg Prod.snd h).symm.trans hFol0) (by simp)
        · exact absurd ((congrArg Prod.snd h).symm.trans hFol0) (by simp)
      | succ K =>
        rw [hN_eq] at hFol0
        have hK_lt : K < N := hN_eq ▸ Nat.lt_succ_self K
        have hK_not : ¬ P K := Nat.find_min hterm hK_lt
        have h := hst_succ K
        rw [hFol0] at h
        rcases hshape_n K with hblk | hsf | ⟨α, hsr⟩ | ⟨idx', simRev', hfol'⟩
        · exact False.elim (hK_not (Or.inl hblk))
        · rw [hsf] at h
          dsimp [ltSetUnionStep] at h
          split_ifs at h
          · dsimp [searchStep] at h
            split_ifs at h
            · injection (congrArg Prod.snd h).symm with _ _ _ hsim_eq
              exact hsim_eq.symm
            · exact absurd (congrArg Prod.snd h) (by simp)
            · exact absurd (congrArg Prod.snd h) (by simp)
          · exact absurd (congrArg Prod.snd h) (by simp)
          · exact absurd (congrArg Prod.snd h) (by simp)
        · rw [hsr] at h
          dsimp [ltSetUnionStep] at h
          split_ifs at h
          · dsimp [searchStep] at h
            split_ifs at h
            · injection (congrArg Prod.snd h).symm with _ _ _ hsim_eq
              exact hsim_eq.symm
            · exact absurd (congrArg Prod.snd h) (by simp)
            · exact absurd (congrArg Prod.snd h) (by simp)
          · exact absurd (congrArg Prod.snd h) (by simp)
          · exact absurd (congrArg Prod.snd h) (by simp)
        · exact False.elim (hK_not (Or.inr ⟨idx', simRev', hfol'⟩))
    rw [hsim0] at hFol0
    have hinvN : BlockStateInv τ S (BlockState.following (a N) (b N) idx [a N]) :=
      hFol0 ▸ hinv N
    obtain ⟨j, hxSj⟩ := mem_iUnion.mp hxU
    rcases lt_trichotomy j idx with hj_lt | hj_eq | hj_gt
    · obtain ⟨yHigh, hyHigh, hbHigh⟩ := hinvN.2.1
      exact ((hx N).2.trans hbHigh).not_gt ((hlt hj_lt).lt hyHigh hxSj)
    · rw [hj_eq] at hxSj
      have hfol_run :
          ∀ m : ℕ, ∃ simRev : List X,
            st (N + m) = BlockState.following (a (N + m)) (b (N + m)) idx simRev ∧
              simRev.reverse = (List.ofFn fun i : Fin (m + 1) ↦ a (N + i)) ∧
              b (N + m) < (τ idx).move (List.ofFn fun i : Fin (m + 1) ↦ a (N + i)) := by
        intro m
        induction m with
        | zero =>
          refine ⟨[a N], hFol0, rfl, ?_⟩
          simpa using hinvN.2.2.1
        | succ k ih =>
          obtain ⟨simRev, hstk, hrev_eq, hbk⟩ := ih
          have hk := ha (N + k)
          have hsucc := hst_succ (N + k)
          rw [hstk] at hsucc
          have hprev :
              (List.ofFn fun i : Fin (k + 1) ↦ a (N + i)) =
                (List.ofFn fun i : Fin k ↦ a (N + i)) ++ [a (N + k)] := by
            simpa using List.ofFn_succ' (f := fun i : Fin (k + 1) ↦ a (N + i))
          have hcurr :
              (List.ofFn fun i : Fin (k + 2) ↦ a (N + i)) =
                (List.ofFn fun i : Fin k ↦ a (N + i)) ++ [a (N + k), a (N + k + 1)] := by
            rw [List.ofFn_succ']
            have h1 := congrArg (· ++ [a (N + (k + 1))])
              (List.ofFn_succ' (f := fun i : Fin (k + 1) ↦ a (N + i)))
            simpa [List.append_assoc, Nat.add_assoc] using h1
          have hrev' :
              (a (N + k + 1) :: simRev).reverse =
                List.ofFn fun i : Fin (k + 2) ↦ a (N + i) := by
            rw [List.reverse_cons, hrev_eq, hcurr, hprev, List.append_assoc]
            rfl
          have hab' :
              a (N + k + 1) < (τ idx).move (a (N + k + 1) :: simRev).reverse := by
            rw [hrev', hcurr]
            have h2' :
                a (N + k + 1) <
                  (τ idx).move ((List.ofFn fun i : Fin k ↦ a (N + i)) ++ [a (N + k)]) := by
              rw [← hprev]
              exact hk.2.trans hbk
            exact ((τ idx).move_concat_between _ (a (N + k)) (a (N + k + 1)) hk.1 h2').1
          dsimp [ltSetUnionStep] at hsucc
          rw [dite_eq_left_of_eq_true (eq_true ⟨hk.1, hk.2⟩),
            dite_eq_left_of_eq_true (eq_true hab')] at hsucc
          obtain ⟨hb_eq, hst_eq⟩ := Prod.mk.inj hsucc
          rw [← hb_eq] at hst_eq
          have h1 := lt_of_lt_of_le
            (Classical.choose_spec (exists_between (lt_min hk.2 hab'))).2
            (min_le_right _ _)
          rw [← hb_eq, hrev'] at h1
          refine ⟨a (N + k + 1) :: simRev, by simpa [Nat.add_assoc] using hst_eq,
            hrev', by simpa [Nat.add_assoc] using h1⟩
      have ha_sub : (τ idx).IsLegalPlay (fun m ↦ a (N + m)) := fun m ↦ by
        obtain ⟨_, _, _, hbm⟩ := hfol_run m
        exact ⟨(ha (N + m)).1, (ha (N + m)).2.trans hbm⟩
      refine hτ idx (fun m ↦ a (N + m)) ha_sub ⟨x, hxSj, fun m ↦ ?_⟩
      obtain ⟨_, _, _, hbm⟩ := hfol_run m
      exact ⟨(hx (N + m)).1, (hx (N + m)).2.trans hbm⟩
    · obtain ⟨yLow, hyLow, hyLow_a⟩ := hinvN.1
      exact (hyLow_a.trans (hx N).1).not_gt ((hlt hj_gt).lt hxSj hyLow)

/-- If $X$ is a nonempty densely ordered linear order without maximal element and $S \subseteq X$
is conversely well-ordered (`WellFoundedGT ↥S`), then Player II has a winning strategy on $S$. -/
theorem hasWinningBakerStrategyII_of_wellFoundedGT {X : Type*} [LinearOrder X]
    [DenselyOrdered X] [NoMaxOrder X] [Nonempty X] {S : Set X} (hS : WellFoundedGT ↥S) :
    HasWinningBakerStrategyII S := by
  have hwf : WellFoundedLT (↥S)ᵒᵈ := hS
  refine (hasWinningBakerStrategyII_iUnion_of_ltSet (ι := (↥S)ᵒᵈ)
    (fun i ↦ {(ofDual i).1})
    (fun i ↦ hasWinningBakerStrategyII_of_countable (countable_singleton _))
    (fun i j hij ↦ by
      rw [ltSet_singleton_left]
      intro _ hb
      rw [hb]
      exact (ofDual_lt_ofDual.mpr hij : (ofDual j).1 < (ofDual i).1))).mono ?_
  intro x hx
  exact mem_iUnion.mpr ⟨toDual ⟨x, hx⟩, rfl⟩

end SetwiseDecreasingUnion

end PaperLib.Order
