module

public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Basic

/-!
# Combinatorial Bigon Reduction, Square-Swap Confluence, and Geodesic Normal Forms

This module establishes the Tits–Moussong / Genevois / Chepoi bigon reduction and square-swap
confluence theorems for combinatorial square complexes satisfying local nonpositive curvature
(`IsEmbeddedSquares`, `NoSharedConsecutiveEdges`, and `ThreeSquareCyclesSpanCube`), together with
global geodesic confluence and simple $4$-cycle square-filling under `IsSimplyConnected`.

## Main declarations

- **Reduced words and non-increasing reduction**: `PaperLib.SquareComplex.IsReduced`,
  `PaperLib.SquareComplex.isReduced_def`, `PaperLib.SquareComplex.isReduced_iff`,
  `PaperLib.SquareComplex.ReduceStep`, `PaperLib.SquareComplex.ReducesTo`,
  `PaperLib.SquareComplex.ReducesTo.length_le`, `PaperLib.SquareComplex.Homotopic.of_reducesTo`.
- **Parallel corridors and Tits prefix exchange**: `PaperLib.SquareComplex.ParallelPush`,
  `PaperLib.SquareComplex.ParallelPush.push_squareFlipStep`,
  `PaperLib.SquareComplex.ParallelPush.push_squareSwapEquiv`,
  `PaperLib.SquareComplex.ParallelPush.collapse_backtrack`,
  `PaperLib.SquareComplex.ParallelPush.push_reducesTo`,
  `PaperLib.SquareComplex.ParallelPush.track_squareSwapEquiv`,
  `PaperLib.SquareComplex.prefix_exchange_of_isReduced`,
  `PaperLib.SquareComplex.squareSwapEquiv_of_cons_eq_cons`.
- **Monotonic reduction, geodesics, and $4$-cycles**:
  `PaperLib.SquareComplex.reducesTo_common_of_homotopic`,
  `PaperLib.SquareComplex.reducesTo_of_homotopic`,
  `PaperLib.SquareComplex.squareSwapEquiv_of_homotopic_isReduced`,
  `PaperLib.SquareComplex.exists_backtrack_of_lt_length`,
  `PaperLib.SquareComplex.exists_backtrack_of_not_minLength`,
  `PaperLib.SquareComplex.squareSwapEquiv_of_homotopic_geodesics`,
  `PaperLib.SquareComplex.isReduced_iff_geodesic`,
  `PaperLib.SquareComplex.reducesTo_geodesic_of_isPath`,
  `PaperLib.SquareComplex.isSquare_of_fourCycle`,
  `PaperLib.SquareComplex.boundsSquare_of_fourCycle`.
- **`[Nontrivial]` and sharpness witnesses**:
  `PaperLib.SquareComplex.exists_isReduced_and_not_isReduced_cubeSquareComplex`,
  `PaperLib.SquareComplex.not_squareSwapEquiv_geodesics_cycleSixComplex`,
  `PaperLib.SquareComplex.not_boundsSquare_fourCycle_k23SquareComplex`.

## References

- D. T. Wise, *Complete square complexes*, Comment. Math. Helv. **82** (2007), 683–724.
- T. Elsner and P. Przytycki, *Square complexes and simplicial nonpositive curvature*,
  Proc. Amer. Math. Soc. **141** (2013), 2997–3004.
- Y. Glasner and S. Mozes, *Automata and Square Complexes*, Geom. Dedicata **111** (2005), 43–64.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib

namespace SquareComplex

/-! ### 1. Square-Swap Reduced Words and Non-Increasing Reduction Steps -/

section Defs
variable {V E : Type*} (X : SquareComplex V E)

/-- An edge list `w : List E` is *square-swap reduced* if it is not `SquareSwapEquiv` to any list
containing an adjacent backtrack `[e, X.opp e]`. -/
@[expose] def IsReduced (w : List E) : Prop :=
  ∀ (p s : List E) (e : E), ¬ X.SquareSwapEquiv w (p ++ e :: X.opp e :: s)

lemma isReduced_def (w : List E) :
    X.IsReduced w = ∀ (p s : List E) (e : E), ¬ X.SquareSwapEquiv w (p ++ e :: X.opp e :: s) :=
  rfl

@[grind =] lemma isReduced_iff {w : List E} :
    X.IsReduced w ↔ ∀ (p s : List E) (e : E), ¬ X.SquareSwapEquiv w (p ++ e :: X.opp e :: s) :=
  Iff.rfl

/-- Single non-increasing path reduction step: either an elementary square flip or a backtrack
deletion (never a backtrack insertion). -/
inductive ReduceStep (u v : V) : List E → List E → Prop
  | squareFlip {w₁ w₂ : List E} (hp : X.IsPath u w₁ v) (h : X.SquareFlipStep w₁ w₂) :
      ReduceStep u v w₁ w₂
  | delete {p s : List E} {m : V} {e : E} (hp : X.IsPath u p m) (hs : X.IsPath m s v)
      (he : X.src e = m) : ReduceStep u v (p ++ e :: X.opp e :: s) (p ++ s)

/-- Reflexive-transitive closure of `ReduceStep`, representing monotonic word reduction via
square flips and backtrack deletions only. -/
@[expose] def ReducesTo (u v : V) : List E → List E → Prop :=
  Relation.ReflTransGen (X.ReduceStep u v)

lemma reducesTo_def (u v : V) :
    X.ReducesTo u v = Relation.ReflTransGen (X.ReduceStep u v) := rfl

@[simp] lemma isReduced_nil : X.IsReduced [] := fun _ _ _ h ↦ by simpa using h.length_eq

@[simp] lemma isReduced_singleton (e₀ : E) : X.IsReduced [e₀] := fun _ _ _ h ↦ by
  have hlen := h.length_eq
  simp only [List.length_cons, List.length_nil, List.length_append] at hlen; omega

variable {X} {u v a b : V} {w₁ w₂ w₃ q : List E}

lemma SquareSwapEquiv.isReduced_iff (h : X.SquareSwapEquiv w₁ w₂) :
    X.IsReduced w₁ ↔ X.IsReduced w₂ :=
  ⟨fun h₁ p s e h₂ ↦ h₁ p s e (h.trans h₂), fun h₂ p s e h₁ ↦ h₂ p s e (h.symm.trans h₁)⟩

lemma IsReduced.of_append_left (h : X.IsReduced (w₁ ++ w₂)) : X.IsReduced w₁ := fun p s e hs ↦
  h p (s ++ w₂) e (by simpa only [List.append_assoc, List.cons_append] using hs.append_right w₂)

lemma IsReduced.of_append_right (h : X.IsReduced (w₁ ++ w₂)) : X.IsReduced w₂ := fun p s e hs ↦
  h (w₁ ++ p) s e (by simpa only [List.append_assoc] using hs.append_left w₁)

lemma SquareSwapEquiv.reverse (h : X.SquareSwapEquiv w₁ w₂) :
    X.SquareSwapEquiv (X.reversePath w₁) (X.reversePath w₂) := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.tail hs.reverse

lemma ReduceStep.isPath_left (h : X.ReduceStep u v w₁ w₂) : X.IsPath u w₁ v := by
  cases h with
  | squareFlip hp _ => exact hp
  | delete hp hs he => exact (BacktrackStep.delete hp hs he).isPath_left

lemma ReduceStep.isPath_right (h : X.ReduceStep u v w₁ w₂) : X.IsPath u w₂ v := by
  cases h with
  | squareFlip hp hf => exact hf.isPath_iff.mp hp | delete hp hs _ => exact hp.append hs

lemma ReduceStep.length_le (h : X.ReduceStep u v w₁ w₂) : w₂.length ≤ w₁.length := by
  cases h with
  | squareFlip _ hf => exact hf.length_eq.symm.le
  | delete _ _ _ => simp only [List.length_append, List.length_cons]; omega

lemma ReduceStep.toHomotopyStep (h : X.ReduceStep u v w₁ w₂) : X.HomotopyStep u v w₁ w₂ := by
  cases h with
  | squareFlip hp hf => exact .squareFlip hp hf
  | delete hp hs he => exact .backtrack (.delete hp hs he)

lemma ReduceStep.append_left (hq : X.IsPath a q u) (h : X.ReduceStep u v w₁ w₂) :
    X.ReduceStep a v (q ++ w₁) (q ++ w₂) := by
  cases h with
  | squareFlip hp hf => exact .squareFlip (hq.append hp) (hf.append_left q)
  | delete hp hs he => simpa only [List.append_assoc] using ReduceStep.delete (hq.append hp) hs he

lemma ReduceStep.append_right (h : X.ReduceStep u v w₁ w₂) (hq : X.IsPath v q b) :
    X.ReduceStep u b (w₁ ++ q) (w₂ ++ q) := by
  cases h with
  | squareFlip hp hf => exact .squareFlip (hp.append hq) (hf.append_right q)
  | delete hp hs he =>
    simpa only [List.append_assoc, List.cons_append] using ReduceStep.delete hp (hs.append hq) he

lemma ReducesTo.refl (w : List E) : X.ReducesTo u v w w := Relation.ReflTransGen.refl

lemma ReducesTo.trans (h₁ : X.ReducesTo u v w₁ w₂) (h₂ : X.ReducesTo u v w₂ w₃) :
    X.ReducesTo u v w₁ w₃ := Relation.ReflTransGen.trans h₁ h₂

lemma ReducesTo.of_squareSwapEquiv (hp : X.IsPath u w₁ v) (h : X.SquareSwapEquiv w₁ w₂) :
    X.ReducesTo u v w₁ w₂ := by
  induction h with
  | refl => exact .refl _
  | tail hprev hs ih =>
    exact ih.tail (.squareFlip ((SquareSwapEquiv.isPath_iff hprev).mp hp) hs)

lemma ReducesTo.delete {p s : List E} {m : V} {e : E} (hp : X.IsPath u p m) (hs : X.IsPath m s v)
    (he : X.src e = m) : X.ReducesTo u v (p ++ e :: X.opp e :: s) (p ++ s) :=
  Relation.ReflTransGen.single (.delete hp hs he)

lemma ReducesTo.delete_of_isPath {p s : List E} {e : E}
    (hp : X.IsPath u (p ++ e :: X.opp e :: s) v) :
    X.ReducesTo u v (p ++ e :: X.opp e :: s) (p ++ s) := by
  obtain ⟨m, hm, he_src, _, hs⟩ := isPath_append.mp hp
  rw [X.tgt_opp, he_src] at hs; exact ReducesTo.delete hm hs he_src

lemma ReducesTo.append_left (hq : X.IsPath a q u) (h : X.ReducesTo u v w₁ w₂) :
    X.ReducesTo a v (q ++ w₁) (q ++ w₂) := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.tail (hs.append_left hq)

lemma ReducesTo.append_right (h : X.ReducesTo u v w₁ w₂) (hq : X.IsPath v q b) :
    X.ReducesTo u b (w₁ ++ q) (w₂ ++ q) := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.tail (hs.append_right hq)

lemma ReducesTo.cons_left {e : E} (he : X.src e = a) (h : X.ReducesTo (X.tgt e) v w₁ w₂) :
    X.ReducesTo a v (e :: w₁) (e :: w₂) := by
  simpa only [List.singleton_append] using h.append_left (isPath_singleton.mpr ⟨he, rfl⟩)

lemma ReducesTo.length_le (h : X.ReducesTo u v w₁ w₂) : w₂.length ≤ w₁.length := by
  induction h with | refl => exact le_rfl | tail _ hs ih => exact hs.length_le.trans ih

lemma ReducesTo.isPath_iff (h : X.ReducesTo u v w₁ w₂) : X.IsPath u w₁ v ↔ X.IsPath u w₂ v := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hs ih => exact ⟨fun _ ↦ hs.isPath_right, fun _ ↦ ih.mpr hs.isPath_left⟩

/-- Every monotonic reduction `X.ReducesTo u v w₁ w₂` is a valid combinatorial homotopy. -/
theorem Homotopic.of_reducesTo (h : X.ReducesTo u v w₁ w₂) : X.Homotopic u v w₁ w₂ := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.tail hs.toHomotopyStep

lemma ReducesTo.squareSwapEquiv_of_length_eq (h : X.ReducesTo u v w₁ w₂)
    (hlen : w₁.length = w₂.length) : X.SquareSwapEquiv w₁ w₂ := by
  induction h with
  | refl => exact .refl _
  | tail hprev hs ih =>
    have h1 : _ ≤ w₁.length := ReducesTo.length_le hprev
    cases hs with
    | squareFlip _ hf => exact (ih (hlen.trans hf.length_eq.symm)).tail hf
    | delete _ _ _ => simp only [List.length_append, List.length_cons] at h1 hlen; omega

end Defs

/-! ### 2. Parallel Corridors, Prefix Exchange, and Reduced Normal Forms -/

section DiamondPush
variable {V E : Type*} {X : SquareComplex V E}

/-- `X.ParallelPush e u v f` witnesses a combinatorial strip (corridor) of squares transporting
initial edge `e` across edge list `u` to terminal edge `f` with opposite-side list `v` (`e :: u`
flips to `v ++ [f]` via `SquareSwapEquiv`). -/
inductive ParallelPush (X : SquareComplex V E) : E → List E → List E → E → Prop
  | nil (e : E) : ParallelPush X e [] [] e
  | cons {e a b e' f : E} {u v : List E}
      (hsq : X.isSquare e a (X.opp e') (X.opp b))
      (hrest : ParallelPush X e' u v f) :
      ParallelPush X e (a :: u) (b :: v) f

lemma ParallelPush.length_eq {e f : E} {u v : List E}
    (h : X.ParallelPush e u v f) : u.length = v.length := by
  induction h with | nil _ => rfl | cons _ _ ih => simp [ih]

lemma ParallelPush.isPath_left {e f : E} {u v : List E}
    (h : X.ParallelPush e u v f) : X.IsPath (X.tgt e) u (X.tgt f) := by
  induction h with
  | nil _ => exact isPath_nil.mpr rfl
  | cons hsq _ ih =>
    exact isPath_cons.mpr ⟨(X.isSquare_tgt_one hsq).symm, by
      rw [X.isSquare_tgt_two hsq, X.src_opp]; exact ih⟩

lemma ParallelPush.squareSwapEquiv_cons {e f : E} {u v : List E}
    (h : X.ParallelPush e u v f) : X.SquareSwapEquiv (e :: u) (v ++ [f]) := by
  induction h with
  | nil _ => exact .refl _
  | @cons e₀ a b e' _ u₀ _ hsq _ ih =>
    have hs₁ : X.SquareFlipStep (e₀ :: a :: u₀) (b :: e' :: u₀) := by
      simpa only [List.nil_append, X.opp_opp] using SquareFlipStep.flip [] u₀ hsq
    exact Relation.ReflTransGen.head hs₁ (ih.append_left [b])

lemma ParallelPush.symm_opp {e f : E} {u v : List E}
    (h : X.ParallelPush e u v f) : X.ParallelPush (X.opp e) v u (X.opp f) := by
  induction h with
  | nil _ => exact .nil _
  | @cons e₀ a b e' _ _ _ hsq _ ih =>
    exact .cons (by simpa only [X.opp_opp] using X.isSquare_rot_three (X.isSquare_rev hsq)) ih

lemma ParallelPush.isPath_right {e f : E} {u v : List E}
    (h : X.ParallelPush e u v f) : X.IsPath (X.src e) v (X.src f) := by
  simpa only [X.tgt_opp] using h.symm_opp.isPath_left

lemma ParallelPush.append {e g f : E} {u₁ v₁ u₂ v₂ : List E}
    (h₁ : X.ParallelPush e u₁ v₁ g) (h₂ : X.ParallelPush g u₂ v₂ f) :
    X.ParallelPush e (u₁ ++ u₂) (v₁ ++ v₂) f := by
  induction h₁ with | nil _ => simpa using h₂ | cons hsq _ ih => exact .cons hsq (ih h₂)

lemma ParallelPush.split_append {e f : E} {u₁ u₂ v : List E}
    (h : X.ParallelPush e (u₁ ++ u₂) v f) :
    ∃ v₁ v₂ g, v = v₁ ++ v₂ ∧ X.ParallelPush e u₁ v₁ g ∧ X.ParallelPush g u₂ v₂ f := by
  induction u₁ generalizing e v with
  | nil => exact ⟨[], v, e, rfl, .nil e, by simpa using h⟩
  | cons a u₁' ih =>
    cases h with
    | @cons _ _ b e' _ _ v' hsq hrest =>
      obtain ⟨v₁', v₂, g, rfl, hp₁, hp₂⟩ := ih hrest
      exact ⟨b :: v₁', v₂, g, rfl, .cons hsq hp₁, hp₂⟩

lemma ParallelPush.reverse {e f : E} {u v : List E}
    (h : X.ParallelPush e u v f) :
    X.ParallelPush f (X.reversePath u) (X.reversePath v) e := by
  induction h with
  | nil _ => exact .nil _
  | @cons e₀ a b e' _ u₀ v₀ hsq _ ih =>
    have hsq' : X.isSquare e' (X.opp a) (X.opp e₀) (X.opp (X.opp b)) := by
      simpa only [X.opp_opp] using X.isSquare_rot (X.isSquare_rev hsq)
    simpa only [reversePath_cons] using ih.append (.cons hsq' (.nil e₀))

/-- Transporting a corridor `X.ParallelPush e u₁ v₁ f` across a single elementary square flip
`X.SquareFlipStep u₁ u₂` using `ThreeSquareCyclesSpanCube` yields a parallel corridor
`X.ParallelPush e u₂ v₂ f` together with an elementary flip `X.SquareFlipStep v₁ v₂`. -/
lemma ParallelPush.push_squareFlipStep (hCube : X.ThreeSquareCyclesSpanCube)
    {e f : E} {u₁ u₂ v₁ : List E}
    (hcor : X.ParallelPush e u₁ v₁ f) (hflip : X.SquareFlipStep u₁ u₂) :
    ∃ v₂, X.ParallelPush e u₂ v₂ f ∧ X.SquareFlipStep v₁ v₂ := by
  cases hflip with
  | @flip p s a₁ a₂ a₃ a₄ hsq_ab =>
    obtain ⟨vp, vs_ab, e₁, rfl, hp_pre, hp_ab_s⟩ := hcor.split_append
    obtain ⟨v_ab, vs, e₃, rfl, hp_ab, hp_suf⟩ :=
      (show X.ParallelPush e₁ ([a₁, a₂] ++ s) vs_ab f by simpa using hp_ab_s).split_append
    cases hp_ab with
    | @cons _ _ b₁ e₂ _ _ _ hsq₁ hp_b =>
      cases hp_b with
      | @cons _ _ b₂ _ _ _ _ hsq₂ hp_nil =>
        cases hp_nil
        have hs12 : X.isSquare (X.opp a₁) (X.opp e₁) (X.opp (X.opp b₁)) (X.opp (X.opp e₂)) := by
          simpa only [X.opp_opp] using X.isSquare_rot_two (X.isSquare_rev hsq₁)
        have hs23 : X.isSquare (X.opp e₂) b₂ (X.opp (X.opp e₃)) (X.opp a₂) := by
          simpa only [X.opp_opp] using X.isSquare_rot_three (X.isSquare_rev hsq₂)
        have hs13 : X.isSquare (X.opp a₁) (X.opp a₄) (X.opp a₃) (X.opp a₂) :=
          X.isSquare_rot_three (X.isSquare_rev hsq_ab)
        obtain ⟨g₁, g₂, g₃, hg1, hg2, hg3⟩ := hCube hs12 hs23 hs13
        have hcor₁ : X.isSquare e₁ (X.opp a₄) (X.opp (X.opp g₂)) (X.opp g₃) := by
          simpa only [X.opp_opp] using X.isSquare_rot_three (X.isSquare_rev hg1)
        have hcor₂ : X.isSquare (X.opp g₂) (X.opp a₃) (X.opp e₃) (X.opp (X.opp g₁)) := by
          simpa only [X.opp_opp] using X.isSquare_rot_two (X.isSquare_rev hg3)
        have hflip_v : X.isSquare b₁ b₂ g₁ (X.opp g₃) := by
          simpa only [X.opp_opp] using X.isSquare_rot_three (X.isSquare_rev hg2)
        refine ⟨vp ++ g₃ :: X.opp g₁ :: vs, hp_pre.append (.cons hcor₁ (.cons hcor₂ hp_suf)), ?_⟩
        simpa only [List.append_assoc, List.cons_append, List.nil_append, X.opp_opp] using
          SquareFlipStep.flip vp vs hflip_v

lemma ParallelPush.push_squareSwapEquiv (hCube : X.ThreeSquareCyclesSpanCube)
    {e f : E} {u₁ u₂ v₁ : List E}
    (hcor : X.ParallelPush e u₁ v₁ f) (hswap : X.SquareSwapEquiv u₁ u₂) :
    ∃ v₂, X.ParallelPush e u₂ v₂ f ∧ X.SquareSwapEquiv v₁ v₂ := by
  induction hswap with
  | refl => exact ⟨v₁, hcor, .refl _⟩
  | tail _ hs ih =>
    obtain ⟨vm, hcor_m, hswap_m⟩ := ih
    obtain ⟨v₂, hcor_2, hf_2⟩ := hcor_m.push_squareFlipStep hCube hs
    exact ⟨v₂, hcor_2, hswap_m.tail hf_2⟩

/-- Collapsing a backtrack `[a, X.opp a]` along the base of a parallel corridor using
`NoSharedConsecutiveEdges`. -/
lemma ParallelPush.collapse_backtrack (hNoSh : X.NoSharedConsecutiveEdges)
    {e f a : E} {p s v : List E}
    (hcor : X.ParallelPush e (p ++ a :: X.opp a :: s) v f) :
    ∃ v', X.ParallelPush e (p ++ s) v' f := by
  obtain ⟨vp, vs_a, g, rfl, hp_p, hp_as⟩ := hcor.split_append
  obtain ⟨v_aa, vs, g₂, rfl, hp_aa, hp_s⟩ :=
    (show X.ParallelPush g ([a, X.opp a] ++ s) vs_a f by simpa using hp_as).split_append
  cases hp_aa with
  | @cons _ _ b₁ g₁ _ _ _ hsq₁ hp_b =>
    cases hp_b with
    | @cons _ _ b₂ _ _ _ _ hsq₂ hp_nil =>
      cases hp_nil
      have hsq₁' : X.isSquare g₁ (X.opp a) (X.opp g) b₁ := by
        simpa only [X.opp_opp] using X.isSquare_rot (X.isSquare_rev hsq₁)
      obtain ⟨hg, _⟩ := hNoSh hsq₁' hsq₂
      have hgeq : g = g₂ := X.opp_injective hg
      subst hgeq
      exact ⟨vp ++ vs, hp_p.append hp_s⟩

/-- Transporting a parallel corridor `X.ParallelPush e u₁ v₁ f` across any monotonic reduction
`X.ReducesTo a b u₁ u₂` using `NoSharedConsecutiveEdges` and `ThreeSquareCyclesSpanCube`. -/
lemma ParallelPush.push_reducesTo (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube)
    {e f : E} {a b : V} {u₁ u₂ v₁ : List E}
    (hcor : X.ParallelPush e u₁ v₁ f) (hred : X.ReducesTo a b u₁ u₂) :
    ∃ v₂, X.ParallelPush e u₂ v₂ f := by
  induction hred with
  | refl => exact ⟨v₁, hcor⟩
  | tail _ hs ih =>
    obtain ⟨vm, hcor_m⟩ := ih
    cases hs with
    | squareFlip _ hf =>
      obtain ⟨v₂, hcor₂, _⟩ := hcor_m.push_squareFlipStep hCube hf
      exact ⟨v₂, hcor₂⟩
    | delete _ _ _ => exact hcor_m.collapse_backtrack hNoSh

private lemma ParallelPush.pull_squareFlipStep (hCube : X.ThreeSquareCyclesSpanCube)
    {e f : E} {u₁ v₁ v₂ : List E}
    (hcor : X.ParallelPush e u₁ v₁ f) (hflip : X.SquareFlipStep v₁ v₂) :
    ∃ u₂, X.ParallelPush e u₂ v₂ f ∧ X.SquareFlipStep u₁ u₂ := by
  obtain ⟨u₂, hcor', hfu⟩ := hcor.symm_opp.push_squareFlipStep hCube hflip
  exact ⟨u₂, by simpa only [X.opp_opp] using hcor'.symm_opp, hfu⟩

private lemma split_single_vs_pair {α : Type*} {u v p s : List α} {f b₁ b₂ : α}
    (heq : u ++ f :: v = p ++ b₁ :: b₂ :: s) :
    (∃ mid, p = u ++ f :: mid ∧ v = mid ++ b₁ :: b₂ :: s) ∨
    (∃ mid, u = p ++ b₁ :: b₂ :: mid ∧ s = mid ++ f :: v) ∨
    (u = p ∧ f = b₁ ∧ v = b₂ :: s) ∨
    (u = p ++ [b₁] ∧ f = b₂ ∧ v = s) := by
  rcases le_or_gt (u.length + 1) p.length with hright | hlt_r
  · left
    have hlen : (u ++ [f]).length = u.length + 1 := by simp
    have ht := congrArg (List.take (u.length + 1)) (show (u ++ [f]) ++ v = p ++ (b₁ :: b₂ :: s) by
      simpa using heq)
    have hd := congrArg (List.drop (u.length + 1)) (show (u ++ [f]) ++ v = p ++ (b₁ :: b₂ :: s) by
      simpa using heq)
    rw [List.take_left' hlen, List.take_append_of_le_length hright] at ht
    rw [List.drop_left' hlen, List.drop_append_of_le_length hright] at hd
    exact ⟨p.drop (u.length + 1), by
      simpa [← ht] using (List.take_append_drop (u.length + 1) p).symm, hd⟩
  · rcases le_or_gt (p.length + 2) u.length with hleft | hlt_l
    · right; left
      have hlen : (p ++ [b₁, b₂]).length = p.length + 2 := by simp
      have ht := congrArg (List.take (p.length + 2))
        (show (p ++ [b₁, b₂]) ++ s = u ++ (f :: v) by simpa using heq.symm)
      have hd := congrArg (List.drop (p.length + 2))
        (show (p ++ [b₁, b₂]) ++ s = u ++ (f :: v) by simpa using heq.symm)
      rw [List.take_left' hlen, List.take_append_of_le_length hleft] at ht
      rw [List.drop_left' hlen, List.drop_append_of_le_length hleft] at hd
      exact ⟨u.drop (p.length + 2), by
        simpa [← ht] using (List.take_append_drop (p.length + 2) u).symm, hd⟩
    · rcases eq_or_ne u.length p.length with hlen | hne
      · right; right; left
        obtain ⟨hu, hv⟩ := List.append_inj heq hlen
        simp only [List.cons.injEq] at hv; exact ⟨hu, hv.1, hv.2⟩
      · right; right; right
        have hsucc : p.length + 1 = u.length := by omega
        obtain ⟨hu, hv⟩ := List.append_inj (show u ++ (f :: v) = (p ++ [b₁]) ++ (b₂ :: s) by
          simpa using heq) (by simpa using hsucc.symm)
        simp only [List.cons.injEq] at hv; exact ⟨hu, hv.1, hv.2⟩

/-- Pushing a single `SquareFlipStep` past a single marked edge `f` carried by a corridor
`X.ParallelPush e p u f` in `u ++ f :: v` tracks the marked edge to its new position in
`w₂ = u' ++ f' :: v'` while keeping `p ++ v` in the same `SquareSwapEquiv` class. -/
lemma ParallelPush.push_marked_step (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube)
    {e f : E} {p u v w₂ : List E}
    (hcor : X.ParallelPush e p u f)
    (hflip : X.SquareFlipStep (u ++ f :: v) w₂) :
    ∃ p' u' v' f', w₂ = u' ++ f' :: v' ∧ X.ParallelPush e p' u' f' ∧
      X.SquareSwapEquiv (p ++ v) (p' ++ v') := by
  generalize hw : u ++ f :: v = w₁ at hflip
  cases hflip with
  | @flip p₂ s₂ b₁ b₂ b₃ b₄ hsq =>
    rcases split_single_vs_pair hw with
      ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨p, u, mid ++ X.opp b₄ :: X.opp b₃ :: s₂, f, by simp [List.append_assoc], hcor, ?_⟩
      exact Relation.ReflTransGen.single (by
        simpa only [List.append_assoc] using SquareFlipStep.flip (p ++ mid) s₂ hsq)
    · obtain ⟨p', hcor', hfp⟩ := hcor.pull_squareFlipStep hCube (SquareFlipStep.flip p₂ mid hsq)
      exact ⟨p', p₂ ++ X.opp b₄ :: X.opp b₃ :: mid, v, f, by simp [List.append_assoc], hcor',
        Relation.ReflTransGen.single (hfp.append_right v)⟩
    · have hsq_cor : X.isSquare f b₂ (X.opp (X.opp b₃)) (X.opp (X.opp b₄)) := by
        simpa only [X.opp_opp] using hsq
      refine ⟨p ++ [b₂], u ++ [X.opp b₄], s₂, X.opp b₃, by simp [List.append_assoc],
        hcor.append (.cons hsq_cor (.nil _)), ?_⟩
      simpa only [List.append_assoc, List.singleton_append] using SquareSwapEquiv.refl _
    · obtain ⟨p_init, p_last, g, rfl, hp_init, hp_last⟩ := hcor.symm_opp.split_append
      cases hp_last with
      | @cons _ _ a_last _ _ _ _ hsq_last hp_nil =>
        cases hp_nil
        obtain ⟨hb₃, hb₄⟩ := hNoSh
          (by simpa only [X.opp_opp] using X.isSquare_rot hsq_last) hsq
        refine ⟨p_init, p₂, a_last :: v, X.opp g, by simp [← hb₃, ← hb₄, X.opp_opp],
          by simpa only [X.opp_opp] using hp_init.symm_opp, ?_⟩
        simpa only [List.append_assoc, List.singleton_append] using SquareSwapEquiv.refl _

/-- Multi-step corridor tracking: starting from `e :: w`, any `SquareSwapEquiv (e :: w) w'` splits
`w' = u ++ f :: v` with a corridor `X.ParallelPush e p u f` and `X.SquareSwapEquiv w (p ++ v)`. -/
theorem ParallelPush.track_squareSwapEquiv (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube)
    {e : E} {w w' : List E} (hswap : X.SquareSwapEquiv (e :: w) w') :
    ∃ p u v f, w' = u ++ f :: v ∧ X.ParallelPush e p u f ∧
      X.SquareSwapEquiv w (p ++ v) := by
  have hgen : ∀ {w₁ w₂ : List E}, X.SquareSwapEquiv w₁ w₂ →
      ∀ {p u v : List E} {f : E}, w₁ = u ++ f :: v → X.ParallelPush e p u f →
      ∃ p' u' v' f', w₂ = u' ++ f' :: v' ∧ X.ParallelPush e p' u' f' ∧
        X.SquareSwapEquiv (p ++ v) (p' ++ v') := by
    intro w₁ w₂ h
    induction h with
    | refl => intro p u v f hw hcor; exact ⟨p, u, v, f, hw, hcor, .refl _⟩
    | tail _ hs ih =>
      intro p u v f hw hcor
      obtain ⟨pm, um, vm, fm, rfl, hcorm, hswm⟩ := ih hw hcor
      obtain ⟨p', u', v', f', hw', hcor', hsw'⟩ := hcorm.push_marked_step hNoSh hCube hs
      exact ⟨p', u', v', f', hw', hcor', hswm.trans hsw'⟩
  simpa using hgen hswap (p := []) (u := []) (v := w) (f := e) rfl (.nil e)

/-- **Tits Prefix-Exchange Theorem**: Under `IsEmbeddedSquares`, `NoSharedConsecutiveEdges`, and
`ThreeSquareCyclesSpanCube`, if `w` is square-swap reduced (`X.IsReduced w`) and `e :: w` is
`SquareSwapEquiv` to a word containing an adjacent backtrack `p ++ f :: X.opp f :: s`, then `w` is
`SquareSwapEquiv` to `X.opp e :: (p ++ s)`. -/
theorem prefix_exchange_of_isReduced (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {e f : E} {w p s : List E} (hred : X.IsReduced w)
    (hswap : X.SquareSwapEquiv (e :: w) (p ++ f :: X.opp f :: s)) :
    X.SquareSwapEquiv w (X.opp e :: (p ++ s)) := by
  obtain ⟨q, u, v, g, heq, hcor, hsw_w⟩ := ParallelPush.track_squareSwapEquiv hNoSh hCube hswap
  rcases split_single_vs_pair heq.symm with
    ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact absurd (by simpa only [List.append_assoc] using hsw_w) (hred (q ++ mid) s f)
  · exfalso
    obtain ⟨q₁, q₂, g', rfl, _, hq₂⟩ := hcor.symm_opp.split_append
    obtain ⟨q_pair, q_mid, _, rfl, hp_pair, _⟩ :=
      (show X.ParallelPush g' ([f, X.opp f] ++ mid) q₂ (X.opp g) by simpa using hq₂).split_append
    cases hp_pair with
    | @cons _ _ a₁ g₁ _ _ _ hsq₁ hp_b =>
      cases hp_b with
      | @cons _ _ a₂ _ _ _ _ hsq₂ hp_nil =>
        cases hp_nil
        obtain ⟨_, ha⟩ := hNoSh
          (by simpa only [X.opp_opp] using X.isSquare_rot (X.isSquare_rev hsq₁)) hsq₂
        have ha₂ : a₂ = X.opp a₁ := by rw [ha, X.opp_opp]
        subst ha₂
        exact hred q₁ (q_mid ++ v) a₁
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hsw_w)
  · have hcor_swap : X.SquareSwapEquiv (X.opp e :: (u ++ s)) (q ++ X.opp g :: s) := by
      simpa only [List.cons_append, List.append_assoc, List.singleton_append,
        List.nil_append] using hcor.symm_opp.squareSwapEquiv_cons.append_right s
    exact hsw_w.trans hcor_swap.symm
  · exfalso
    obtain ⟨_, q_last, _, _, _, hq_last⟩ := hcor.symm_opp.split_append
    cases hq_last with
    | @cons _ _ _ _ _ _ _ hsq_last hp_nil =>
      cases hp_nil
      exact (isEmbeddedSquares_iff_diag_ne X).mp hEmb (X.isSquare_rot hsq_last)
        (by rw [← X.isSquare_tgt_two (X.isSquare_rot hsq_last), X.tgt_opp, X.opp_opp])

/-- Cancelling an identical leading edge from `SquareSwapEquiv (e :: w₁) (e :: w₂)` under
`IsEmbeddedSquares`, `NoSharedConsecutiveEdges`, and `ThreeSquareCyclesSpanCube`. -/
lemma squareSwapEquiv_of_cons_eq_cons (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {e : E} {w₁ w₂ : List E} (hswap : X.SquareSwapEquiv (e :: w₁) (e :: w₂)) :
    X.SquareSwapEquiv w₁ w₂ := by
  obtain ⟨q, u, v, g, heq, hcor, hsw_w⟩ := ParallelPush.track_squareSwapEquiv hNoSh hCube hswap
  cases u with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq
    obtain ⟨_, rfl⟩ := heq; cases hcor; simpa using hsw_w
  | cons a u' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq; exfalso
    cases hcor.symm_opp with
    | @cons _ _ _ _ _ _ _ hsq_first _ =>
      exact (isEmbeddedSquares_iff_diag_ne X).mp hEmb hsq_first
        (by rw [← X.isSquare_tgt_two hsq_first, X.src_opp])

private def PrependStep (X : SquareComplex V E) (e : E) (r w' : List E) : Prop :=
  X.IsReduced r ∧ X.IsReduced w' ∧
    (X.SquareSwapEquiv (e :: r) w' ∨ X.SquareSwapEquiv r (X.opp e :: w'))

private lemma exists_prependStep (hEmb : X.IsEmbeddedSquares) (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube) (e : E) {r : List E} (hr : X.IsReduced r) :
    ∃ w', X.PrependStep e r w' := by
  by_cases hred : X.IsReduced (e :: r)
  · exact ⟨e :: r, hr, hred, Or.inl (.refl _)⟩
  · rw [isReduced_iff] at hred; push Not at hred
    obtain ⟨p, s, f, hswap⟩ := hred
    have hex := prefix_exchange_of_isReduced hEmb hNoSh hCube hr hswap
    exact ⟨p ++ s, hr, by simpa using (hex.isReduced_iff.mp hr).of_append_right (w₁ := [X.opp e]),
      Or.inr hex⟩

private lemma prependStep_unique (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {e : E} {r₁ r₂ w₁ w₂ : List E} (hr_eq : X.SquareSwapEquiv r₁ r₂)
    (h₁ : X.PrependStep e r₁ w₁) (h₂ : X.PrependStep e r₂ w₂) :
    X.SquareSwapEquiv w₁ w₂ := by
  rcases h₁.2.2 with h1a | h1b
  · rcases h₂.2.2 with h2a | h2b
    · exact h1a.symm.trans ((hr_eq.append_left [e]).trans h2a)
    · exact absurd (h1a.symm.trans ((hr_eq.trans h2b).append_left [e])) (h₁.2.1 [] w₂ e)
  · rcases h₂.2.2 with h2a | h2b
    · exact absurd (h2a.symm.trans ((hr_eq.symm.trans h1b).append_left [e])) (h₂.2.1 [] w₁ e)
    · exact squareSwapEquiv_of_cons_eq_cons hEmb hNoSh hCube (h1b.symm.trans (hr_eq.trans h2b))

private lemma prependStep_involution (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {e : E} {r w₁ w₂ : List E}
    (h₁ : X.PrependStep e r w₁) (h₂ : X.PrependStep (X.opp e) w₁ w₂) :
    X.SquareSwapEquiv w₂ r :=
  prependStep_unique hEmb hNoSh hCube (.refl _) h₂ ⟨h₁.2.1, h₁.1, h₁.2.2.elim
    (fun h ↦ Or.inr (by simpa only [X.opp_opp] using h.symm)) (fun h ↦ Or.inl h.symm)⟩

private lemma prependStep_squareFlip (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {a b c d : E} (hsq : X.isSquare a b c d) {r w₁ w₂ w₁' w₂' : List E}
    (h₁ : X.PrependStep b r w₁) (h₂ : X.PrependStep a w₁ w₂)
    (h₁' : X.PrependStep (X.opp c) r w₁') (h₂' : X.PrependStep (X.opp d) w₁' w₂') :
    X.SquareSwapEquiv w₂ w₂' := by
  have hflip_ab : X.SquareSwapEquiv (a :: b :: r) (X.opp d :: X.opp c :: r) :=
    Relation.ReflTransGen.single (SquareFlipStep.flip [] r hsq)
  rcases h₁.2.2 with h1a | h1b
  · rcases h₂.2.2 with h2a | h2b
    · have hred_dc :=
        (h2a.symm.trans ((h1a.symm.append_left [a]).trans hflip_ab)).isReduced_iff.mp h₂.2.1
      have hred_c : X.IsReduced (X.opp c :: r) := by
        simpa using hred_dc.of_append_right (w₁ := [X.opp d])
      have h1'_eq := prependStep_unique hEmb hNoSh hCube (.refl _) h₁'
        ⟨h₁'.1, hred_c, Or.inl (.refl _)⟩
      have h2'_eq := prependStep_unique hEmb hNoSh hCube h1'_eq h₂'
        ⟨hred_c, hred_dc, Or.inl (.refl _)⟩
      exact h2a.symm.trans ((h1a.symm.append_left [a]).trans (hflip_ab.trans h2'_eq.symm))
    · rcases h₁'.2.2 with h1'a | h1'b
      · have hsw : X.SquareSwapEquiv (X.opp d :: w₁') ([] ++ a :: X.opp a :: w₂) :=
          (h1'a.symm.append_left [X.opp d]).trans
            (hflip_ab.symm.trans ((h1a.append_left [a]).trans (h2b.append_left [a])))
        exact prependStep_unique hEmb hNoSh hCube (.refl _)
          ⟨h₁'.2.1, h₂.2.1, Or.inr (by
            simpa using prefix_exchange_of_isReduced hEmb hNoSh hCube h₁'.2.1 hsw)⟩ h₂'
      · have hbc : X.SquareSwapEquiv (b :: c :: w₁') (X.opp a :: X.opp d :: w₁') :=
          Relation.ReflTransGen.single (SquareFlipStep.flip [] w₁' (X.isSquare_rot hsq))
        have h1'b' : X.SquareSwapEquiv r (c :: w₁') := by simpa only [X.opp_opp] using h1'b
        have hw₂_eq := squareSwapEquiv_of_cons_eq_cons hEmb hNoSh hCube
          (h2b.symm.trans (h1a.symm.trans ((h1'b'.append_left [b]).trans hbc)))
        exact prependStep_unique hEmb hNoSh hCube (.refl _)
          ⟨h₁'.2.1, h₂.2.1, Or.inl hw₂_eq.symm⟩ h₂'
  · rcases h₁'.2.2 with h1'a | h1'b
    · have hcb : X.SquareSwapEquiv (X.opp c :: X.opp b :: w₁) (d :: a :: w₁) :=
        Relation.ReflTransGen.single (by
          simpa only [List.nil_append, X.opp_opp] using
            SquareFlipStep.flip [] w₁ (X.isSquare_rot (X.isSquare_rev hsq)))
      have hw1' := h1'a.symm.trans ((h1b.append_left [X.opp c]).trans hcb)
      have hred_aw1 : X.IsReduced (a :: w₁) := by
        simpa using (hw1'.isReduced_iff.mp h₁'.2.1).of_append_right (w₁ := [d])
      have hw2_eq := prependStep_unique hEmb hNoSh hCube (.refl _) h₂
        ⟨h₁.2.1, hred_aw1, Or.inl (.refl _)⟩
      have hstep : X.SquareSwapEquiv w₁' (X.opp (X.opp d) :: w₂) := by
        simpa only [List.singleton_append, X.opp_opp] using hw1'.trans (hw2_eq.symm.append_left [d])
      exact prependStep_unique hEmb hNoSh hCube (.refl _) ⟨h₁'.2.1, h₂.2.1, Or.inr hstep⟩ h₂'
    · have hsw_bc : X.SquareSwapEquiv (X.opp b :: w₁) (c :: w₁') :=
        h1b.symm.trans (by simpa only [X.opp_opp] using h1'b)
      obtain ⟨q, u₀, v₀, g, heq, hcor, hsw_w1⟩ :=
        ParallelPush.track_squareSwapEquiv hNoSh hCube hsw_bc
      cases u₀ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq; obtain ⟨hgb, _⟩ := heq; cases hcor
        exact absurd (by rw [← X.isSquare_tgt_two (X.isSquare_rot hsq), hgb, X.tgt_opp])
          ((isEmbeddedSquares_iff_diag_ne X).mp hEmb (X.isSquare_rot hsq))
      | cons x u₀' =>
        cases hcor.symm_opp with
        | @cons _ _ y g₁ _ _ q' hsq_bc hp_rest =>
          simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, hw1'_eq⟩ := heq
          obtain ⟨hg₁, hy⟩ := hNoSh (by simpa only [X.opp_opp] using hsq_bc) (X.isSquare_rot hsq)
          have hy_eq : y = X.opp a := by rw [← X.opp_eq_iff]; exact hy
          have hg₁_eq : g₁ = X.opp d := by rw [← X.opp_eq_iff]; exact hg₁
          subst hy_eq hg₁_eq
          have hred_qv : X.IsReduced (q' ++ v₀) := by
            have h1 := hsw_w1.isReduced_iff.mp h₁.2.1
            simpa only [List.cons_append] using
              h1.of_append_right (w₁ := [X.opp a]) (w₂ := q' ++ v₀)
          have hw₂_qv := prependStep_unique hEmb hNoSh hCube (.refl _) h₂
            ⟨h₁.2.1, hred_qv, Or.inr (by simpa only [List.cons_append] using hsw_w1)⟩
          have hp_d : X.ParallelPush d q' u₀' g := by simpa only [X.opp_opp] using hp_rest.symm_opp
          have hw1'_d : X.SquareSwapEquiv w₁' (X.opp (X.opp d) :: (q' ++ v₀)) := by
            simpa only [X.opp_opp, hw1'_eq, List.cons_append, List.append_assoc,
              List.singleton_append, List.nil_append] using
              (hp_d.squareSwapEquiv_cons.append_right v₀).symm
          exact hw₂_qv.trans (prependStep_unique hEmb hNoSh hCube (.refl _) h₂'
            ⟨h₁'.2.1, hred_qv, Or.inr hw1'_d⟩).symm

private inductive EvalReduced (X : SquareComplex V E) : List E → List E → Prop
  | nil : EvalReduced X [] []
  | cons {e : E} {w r r' : List E}
      (heval : EvalReduced X w r) (hstep : X.PrependStep e r r') :
      EvalReduced X (e :: w) r'

private lemma EvalReduced.isReduced {w r : List E} (h : X.EvalReduced w r) : X.IsReduced r := by
  cases h with | nil => exact X.isReduced_nil | cons _ hstep => exact hstep.2.1

private lemma exists_evalReduced (hEmb : X.IsEmbeddedSquares) (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube) (w : List E) : ∃ r, X.EvalReduced w r := by
  induction w with
  | nil => exact ⟨[], .nil⟩
  | cons e w ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', hr'⟩ := exists_prependStep hEmb hNoSh hCube e hr.isReduced
    exact ⟨r', .cons hr hr'⟩

private lemma EvalReduced.unique (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {w r₁ r₂ : List E} (h₁ : X.EvalReduced w r₁) (h₂ : X.EvalReduced w r₂) :
    X.SquareSwapEquiv r₁ r₂ := by
  induction h₁ generalizing r₂ with
  | nil => cases h₂; exact .refl _
  | cons _ hstep₁ ih =>
    cases h₂ with | cons heval₂ hstep₂ =>
      exact prependStep_unique hEmb hNoSh hCube (ih heval₂) hstep₁ hstep₂

private lemma EvalReduced.of_isReduced {w : List E} (hred : X.IsReduced w) :
    X.EvalReduced w w := by
  induction w with
  | nil => exact .nil
  | cons e w ih =>
    have hred_w : X.IsReduced w := by simpa using hred.of_append_right (w₁ := [e])
    exact .cons (ih hred_w) ⟨hred_w, hred, Or.inl (.refl _)⟩

private lemma EvalReduced.reducesTo {u v : V} {w r : List E}
    (hp : X.IsPath u w v) (h : X.EvalReduced w r) : X.ReducesTo u v w r := by
  induction h generalizing u with
  | nil => exact .refl _
  | @cons e w₀ r₀ r' _ hstep ih =>
    obtain ⟨he_src, hp_w₀⟩ := isPath_cons.mp hp
    have hcons := (ih hp_w₀).cons_left he_src
    have hp_er₀ := hcons.isPath_iff.mp hp
    rcases hstep.2.2 with ha | hb
    · exact hcons.trans (ReducesTo.of_squareSwapEquiv hp_er₀ ha)
    · have hsw : X.SquareSwapEquiv (e :: r₀) ([] ++ e :: X.opp e :: r') := hb.append_left [e]
      exact hcons.trans ((ReducesTo.of_squareSwapEquiv hp_er₀ hsw).trans
        (by simpa using ReducesTo.delete_of_isPath ((SquareSwapEquiv.isPath_iff hsw).mp hp_er₀)))

private lemma EvalReduced.append_respects (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {p s₁ s₂ r₁ r₂ : List E} (h₁ : X.EvalReduced (p ++ s₁) r₁) (h₂ : X.EvalReduced (p ++ s₂) r₂)
    (hs : ∀ {t₁ t₂}, X.EvalReduced s₁ t₁ → X.EvalReduced s₂ t₂ → X.SquareSwapEquiv t₁ t₂) :
    X.SquareSwapEquiv r₁ r₂ := by
  induction p generalizing r₁ r₂ with
  | nil => exact hs h₁ h₂
  | cons _ _ ih =>
    cases h₁ with | cons he₁ hst₁ =>
      cases h₂ with | cons he₂ hst₂ =>
        exact prependStep_unique hEmb hNoSh hCube (ih he₁ he₂) hst₁ hst₂

private lemma EvalReduced.squareFlipStep_invariant (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {w₁ w₂ r₁ r₂ : List E} (hf : X.SquareFlipStep w₁ w₂)
    (h₁ : X.EvalReduced w₁ r₁) (h₂ : X.EvalReduced w₂ r₂) : X.SquareSwapEquiv r₁ r₂ := by
  cases hf with
  | @flip p s a b c d hsq =>
    refine EvalReduced.append_respects hEmb hNoSh hCube h₁ h₂ fun {t₁ t₂} ht₁ ht₂ ↦ ?_
    cases ht₁ with | cons ht₁_b hst_a => cases ht₁_b with | cons ht₁_s hst_b =>
      cases ht₂ with | cons ht₂_c hst_d => cases ht₂_c with | cons ht₂_s hst_c =>
        obtain ⟨m₁, hm₁⟩ := exists_prependStep hEmb hNoSh hCube (X.opp c) ht₁_s.isReduced
        obtain ⟨m₂, hm₂⟩ := exists_prependStep hEmb hNoSh hCube (X.opp d) hm₁.2.1
        have hm₁_eq := prependStep_unique hEmb hNoSh hCube
          (ht₁_s.unique hEmb hNoSh hCube ht₂_s) hm₁ hst_c
        exact (prependStep_squareFlip hEmb hNoSh hCube hsq hst_b hst_a hm₁ hm₂).trans
          (prependStep_unique hEmb hNoSh hCube hm₁_eq hm₂ hst_d)

private lemma EvalReduced.backtrack_invariant (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {p s r₁ r₂ : List E} {e : E}
    (h₁ : X.EvalReduced (p ++ e :: X.opp e :: s) r₁) (h₂ : X.EvalReduced (p ++ s) r₂) :
    X.SquareSwapEquiv r₁ r₂ := by
  refine EvalReduced.append_respects hEmb hNoSh hCube h₁ h₂ fun {t₁ t₂} ht₁ ht₂ ↦ ?_
  cases ht₁ with | cons ht₁_opp hst_e => cases ht₁_opp with | cons ht₁_s hst_opp =>
    exact (prependStep_involution hEmb hNoSh hCube hst_opp
      (by simpa only [X.opp_opp] using hst_e)).trans (ht₁_s.unique hEmb hNoSh hCube ht₂)

private lemma EvalReduced.homotopic_invariant (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {u v : V} {w₁ w₂ r₁ r₂ : List E} (hhom : X.Homotopic u v w₁ w₂)
    (h₁ : X.EvalReduced w₁ r₁) (h₂ : X.EvalReduced w₂ r₂) : X.SquareSwapEquiv r₁ r₂ := by
  induction hhom generalizing r₂ with
  | refl => exact h₁.unique hEmb hNoSh hCube h₂
  | @tail b _ _ hstep ih =>
    obtain ⟨rb, hrb⟩ := exists_evalReduced hEmb hNoSh hCube b
    refine (ih hrb).trans ?_
    cases hstep with
    | squareFlip _ hf => exact EvalReduced.squareFlipStep_invariant hEmb hNoSh hCube hf hrb h₂
    | backtrack hb =>
      cases hb with
      | delete _ _ _ => exact EvalReduced.backtrack_invariant hEmb hNoSh hCube hrb h₂
      | insert _ _ _ => exact (EvalReduced.backtrack_invariant hEmb hNoSh hCube h₂ hrb).symm

end DiamondPush

/-! ### 3. Bigon Reduction, Geodesic Confluence, and Simple $4$-Cycles -/

section BigonAndGeodesics
variable {V E : Type*} {X : SquareComplex V E} {u v : V} {w w₁ w₂ : List E}

/-- **Church–Rosser / Common Monotonic Reduct for Homotopic Paths**: Under `IsEmbeddedSquares`,
`NoSharedConsecutiveEdges`, and `ThreeSquareCyclesSpanCube`, any two combinatorially homotopic
paths `w₁` and `w₂` from `u` to `v` reduce monotonically (using only square flips and backtrack
deletions, with zero insertions) to a common square-swap reduced path `r`. -/
theorem reducesTo_common_of_homotopic (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (hp₁ : X.IsPath u w₁ v) (hhom : X.Homotopic u v w₁ w₂) :
    ∃ r : List E, X.IsReduced r ∧ X.ReducesTo u v w₁ r ∧ X.ReducesTo u v w₂ r := by
  obtain ⟨r₁, hr₁⟩ := exists_evalReduced hEmb hNoSh hCube w₁
  obtain ⟨r₂, hr₂⟩ := exists_evalReduced hEmb hNoSh hCube w₂
  have hred₁ := hr₁.reducesTo hp₁
  exact ⟨r₂, hr₂.isReduced, hred₁.trans (ReducesTo.of_squareSwapEquiv (hred₁.isPath_iff.mp hp₁)
    (EvalReduced.homotopic_invariant hEmb hNoSh hCube hhom hr₁ hr₂)),
    hr₂.reducesTo (hhom.isPath_iff.mp hp₁)⟩

/-- **Monotonic Reduction to Any Reduced Homotopic Path**: Under `IsEmbeddedSquares`,
`NoSharedConsecutiveEdges`, and `ThreeSquareCyclesSpanCube`, if `w₁` is combinatorially homotopic
to a square-swap reduced path `w₂`, then `w₁` reduces monotonically to `w₂`
(`X.ReducesTo u v w₁ w₂`, with zero backtrack insertions). -/
theorem reducesTo_of_homotopic (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (hp₁ : X.IsPath u w₁ v) (hhom : X.Homotopic u v w₁ w₂) (hred₂ : X.IsReduced w₂) :
    X.ReducesTo u v w₁ w₂ := by
  obtain ⟨r₁, hr₁⟩ := exists_evalReduced hEmb hNoSh hCube w₁
  have hred₁ := hr₁.reducesTo hp₁
  exact hred₁.trans (ReducesTo.of_squareSwapEquiv (hred₁.isPath_iff.mp hp₁)
    (EvalReduced.homotopic_invariant hEmb hNoSh hCube hhom hr₁ (EvalReduced.of_isReduced hred₂)))

/-- Any two homotopic square-swap reduced paths are `SquareSwapEquiv`. -/
theorem squareSwapEquiv_of_homotopic_isReduced (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (hhom : X.Homotopic u v w₁ w₂) (hred₁ : X.IsReduced w₁) (hred₂ : X.IsReduced w₂) :
    X.SquareSwapEquiv w₁ w₂ :=
  EvalReduced.homotopic_invariant hEmb hNoSh hCube hhom
    (EvalReduced.of_isReduced hred₁) (EvalReduced.of_isReduced hred₂)

/-- Every geodesic path (`w.length = X.oneSkeleton.dist u v`) is square-swap reduced. -/
lemma isReduced_of_length_eq_dist (hp : X.IsPath u w v) (hgeo : w.length = X.oneSkeleton.dist u v) :
    X.IsReduced w := fun p s e hswap ↦ by
  have hp_bt := (SquareSwapEquiv.isPath_iff hswap).mp hp
  have hle := X.dist_le_length_of_isPath ((ReducesTo.delete_of_isPath hp_bt).isPath_iff.mp hp_bt)
  have hlen := hswap.length_eq
  simp only [List.length_append, List.length_cons] at hlen hle
  omega

/-- **Bigon Reduction (Non-Geodesic Paths Have a Square-Swap Backtrack)**:
In a simply connected square complex satisfying `IsEmbeddedSquares`, `NoSharedConsecutiveEdges`,
and `ThreeSquareCyclesSpanCube`, any path `w` strictly longer than `X.oneSkeleton.dist u v` is
`SquareSwapEquiv` to a path containing an adjacent backtrack `[e, X.opp e]`. -/
theorem exists_backtrack_of_lt_length (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (hp : X.IsPath u w v) (hlt : X.oneSkeleton.dist u v < w.length) :
    ∃ p s e, X.SquareSwapEquiv w (p ++ e :: X.opp e :: s) := by
  obtain ⟨g, hpg, hglen⟩ := X.exists_isPath_length_eq_dist ⟨X.walkOfIsPath hp⟩
  by_contra hno; push Not at hno
  have hlen := (squareSwapEquiv_of_homotopic_isReduced hEmb hNoSh hCube
    (hSC.homotopic_of_isPath hp hpg) hno (isReduced_of_length_eq_dist hpg hglen)).length_eq
  omega

/-- Alias of `exists_backtrack_of_lt_length`: any path not of minimal length `dist u v` is
`SquareSwapEquiv` to a path containing an adjacent backtrack `[e, X.opp e]`. -/
theorem exists_backtrack_of_not_minLength (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (hp : X.IsPath u w v) (hne : w.length ≠ X.oneSkeleton.dist u v) :
    ∃ p s e, X.SquareSwapEquiv w (p ++ e :: X.opp e :: s) :=
  exists_backtrack_of_lt_length hSC hEmb hNoSh hCube hp
    (lt_of_le_of_ne (X.dist_le_length_of_isPath hp) hne.symm)

/-- **Geodesic Confluence**: Under `IsSimplyConnected`, `IsEmbeddedSquares`,
`NoSharedConsecutiveEdges`, and `ThreeSquareCyclesSpanCube`, any two shortest paths between the
same endpoints `u` and `v` are `SquareSwapEquiv`. -/
theorem squareSwapEquiv_of_homotopic_geodesics (hSC : X.IsSimplyConnected)
    (hEmb : X.IsEmbeddedSquares) (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube)
    (hp₁ : X.IsPath u w₁ v) (hp₂ : X.IsPath u w₂ v)
    (hgeo₁ : w₁.length = X.oneSkeleton.dist u v) (hgeo₂ : w₂.length = X.oneSkeleton.dist u v) :
    X.SquareSwapEquiv w₁ w₂ :=
  squareSwapEquiv_of_homotopic_isReduced hEmb hNoSh hCube (hSC.homotopic_of_isPath hp₁ hp₂)
    (isReduced_of_length_eq_dist hp₁ hgeo₁) (isReduced_of_length_eq_dist hp₂ hgeo₂)

/-- **Characterization of Geodesics as Square-Swap Reduced Paths**:
Under `IsSimplyConnected`, `IsEmbeddedSquares`, `NoSharedConsecutiveEdges`, and
`ThreeSquareCyclesSpanCube`, a path `w` from `u` to `v` is square-swap reduced if and only if it is
a geodesic (`w.length = X.oneSkeleton.dist u v`). -/
theorem isReduced_iff_geodesic (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (hp : X.IsPath u w v) :
    X.IsReduced w ↔ w.length = X.oneSkeleton.dist u v := by
  refine ⟨fun hred ↦ ?_, isReduced_of_length_eq_dist hp⟩
  by_contra hne
  obtain ⟨p, s, e, hsw⟩ := exists_backtrack_of_not_minLength hSC hEmb hNoSh hCube hp hne
  exact hred p s e hsw

/-- **Monotonic Reduction to Every Geodesic**: Under `IsSimplyConnected`, `IsEmbeddedSquares`,
`NoSharedConsecutiveEdges`, and `ThreeSquareCyclesSpanCube`, every path `w` from `u` to `v` reduces
to every geodesic `g` from `u` to `v` via finitely many square flips and backtrack deletions only
(zero backtrack insertions). -/
theorem reducesTo_geodesic_of_isPath (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (hp : X.IsPath u w v) {g : List E} (hpg : X.IsPath u g v)
    (hgeo : g.length = X.oneSkeleton.dist u v) :
    X.ReducesTo u v w g :=
  reducesTo_of_homotopic hEmb hNoSh hCube hp (hSC.homotopic_of_isPath hp hpg)
    (isReduced_of_length_eq_dist hpg hgeo)

/-- **Simple $4$-Cycle Filling (Edge Version)**: Under `IsSimplyConnected`, `IsEmbeddedSquares`,
`NoSharedConsecutiveEdges`, and `ThreeSquareCyclesSpanCube`, every simple closed $4$-cycle of
oriented edges `(e₁, e₂, e₃, e₄)` (`e₁.src ≠ e₃.src` and `e₂.src ≠ e₄.src`) bounds a square $2$-cell
`X.isSquare e₁ e₂ e₃ e₄`. -/
theorem isSquare_of_fourCycle (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {e₁ e₂ e₃ e₄ : E}
    (h12 : X.tgt e₁ = X.src e₂) (h23 : X.tgt e₂ = X.src e₃)
    (h34 : X.tgt e₃ = X.src e₄) (h41 : X.tgt e₄ = X.src e₁)
    (h13 : X.src e₁ ≠ X.src e₃) (h24 : X.src e₂ ≠ X.src e₄) :
    X.isSquare e₁ e₂ e₃ e₄ := by
  have hp₁ : X.IsPath (X.src e₁) [e₁, e₂] (X.src e₃) :=
    isPath_cons.mpr ⟨rfl, isPath_singleton.mpr ⟨h12.symm, h23⟩⟩
  have hp₂ : X.IsPath (X.src e₁) [X.opp e₄, X.opp e₃] (X.src e₃) :=
    isPath_cons.mpr ⟨by rw [X.src_opp, h41],
      isPath_singleton.mpr ⟨by rw [X.tgt_opp, X.src_opp, h34], X.tgt_opp e₃⟩⟩
  have hdist : X.oneSkeleton.dist (X.src e₁) (X.src e₃) = 2 := by
    have hle : X.oneSkeleton.dist (X.src e₁) (X.src e₃) ≤ 2 := X.dist_le_length_of_isPath hp₁
    have hne0 : X.oneSkeleton.dist (X.src e₁) (X.src e₃) ≠ 0 := fun h0 ↦
      h13 ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (not_not.mpr ⟨X.walkOfIsPath hp₁⟩))
    have hne1 : X.oneSkeleton.dist (X.src e₁) (X.src e₃) ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hpq, hqlen⟩ := X.exists_isPath_length_eq_dist ⟨X.walkOfIsPath hp₁⟩
      have hpar := Homotopic.length_mod_two (hSC.homotopic_of_isPath hp₁ hpq)
      rw [hqlen, h1] at hpar; simp at hpar
    omega
  have hsw := squareSwapEquiv_of_homotopic_geodesics hSC hEmb hNoSh hCube hp₁ hp₂
    (by simp [hdist]) (by simp [hdist])
  have flip_len_two : ∀ {x w' : List E} {a b : E}, x = [a, b] → X.SquareFlipStep x w' →
      ∃ c d, X.isSquare a b c d ∧ w' = [X.opp d, X.opp c] := fun hx hf ↦ by
    cases hf with
    | @flip p s _ _ c d hsq_ab =>
      rcases p with _ | ⟨_, _⟩
      · rcases s with _ | ⟨_, _⟩
        · simp only [List.nil_append, List.cons.injEq] at hx
          obtain ⟨rfl, rfl, _⟩ := hx; exact ⟨c, d, hsq_ab, rfl⟩
        · have := congrArg List.length hx; simp at this
      · have := congrArg List.length hx; simp at this; omega
  have hlen2 : ∀ {w : List E}, X.SquareSwapEquiv [e₁, e₂] w →
      w = [e₁, e₂] ∨ ∃ e₃' e₄', X.isSquare e₁ e₂ e₃' e₄' ∧ w = [X.opp e₄', X.opp e₃'] := fun h ↦ by
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hs ih =>
      rcases ih with rfl | ⟨e₃', e₄', hsq', rfl⟩
      · exact Or.inr (flip_len_two rfl hs)
      · obtain ⟨c, d, hsq_ab, rfl⟩ := flip_len_two rfl hs
        obtain ⟨hc, hd⟩ := hNoSh (X.isSquare_rev hsq') hsq_ab
        exact Or.inl (by simp [← hc, ← hd, X.opp_opp])
  rcases hlen2 hsw with heq | ⟨e₃', e₄', hsq', heq⟩
  · simp only [List.cons.injEq] at heq
    exact absurd (by rw [← h12, ← heq.1, X.tgt_opp]) h24
  · simp only [List.cons.injEq] at heq
    rwa [X.opp_injective heq.2.1.symm, X.opp_injective heq.1.symm] at hsq'

/-- **Simple $4$-Cycle Filling (Vertex Version)**: Under `IsSimplyConnected`, `IsEmbeddedSquares`,
`NoSharedConsecutiveEdges`, and `ThreeSquareCyclesSpanCube`, every simple $4$-cycle
`(u₁, u₂, u₃, u₄)` in `X.oneSkeleton` (`u₁ ≠ u₃`, `u₂ ≠ u₄`) bounds a square in `X`
(`X.BoundsSquare u₁ u₂ u₃ u₄`). -/
theorem boundsSquare_of_fourCycle (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {u₁ u₂ u₃ u₄ : V}
    (h12 : X.oneSkeleton.Adj u₁ u₂) (h23 : X.oneSkeleton.Adj u₂ u₃)
    (h34 : X.oneSkeleton.Adj u₃ u₄) (h41 : X.oneSkeleton.Adj u₄ u₁)
    (h13 : u₁ ≠ u₃) (h24 : u₂ ≠ u₄) :
    X.BoundsSquare u₁ u₂ u₃ u₄ :=
  ⟨X.edgeOfAdj h12, X.edgeOfAdj h23, X.edgeOfAdj h34, X.edgeOfAdj h41,
    isSquare_of_fourCycle hSC hEmb hNoSh hCube
      ((X.tgt_edgeOfAdj h12).trans (X.src_edgeOfAdj h23).symm)
      ((X.tgt_edgeOfAdj h23).trans (X.src_edgeOfAdj h34).symm)
      ((X.tgt_edgeOfAdj h34).trans (X.src_edgeOfAdj h41).symm)
      ((X.tgt_edgeOfAdj h41).trans (X.src_edgeOfAdj h12).symm)
      (by rwa [X.src_edgeOfAdj h12, X.src_edgeOfAdj h34])
      (by rwa [X.src_edgeOfAdj h23, X.src_edgeOfAdj h41]),
    X.src_edgeOfAdj h12, X.src_edgeOfAdj h23, X.src_edgeOfAdj h34, X.src_edgeOfAdj h41⟩

end BigonAndGeodesics

/-! ### 4. `[Nontrivial]` and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology witness for `SquareComplex.IsReduced` on `cubeSquareComplex 3`:
single edges are reduced, whereas an immediate backtrack `[e, opp e]` is not reduced. -/
theorem exists_isReduced_and_not_isReduced_cubeSquareComplex :
    ∃ (e : CubeEdge 3 Set.univ),
      (cubeSquareComplex 3).IsReduced [e] ∧
      ¬ (cubeSquareComplex 3).IsReduced [e, (cubeSquareComplex 3).opp e] :=
  ⟨⟨fun _ ↦ false, 0, trivial, trivial⟩, (cubeSquareComplex 3).isReduced_singleton _,
    fun h ↦ h [] [] _ (.refl _)⟩

/-- Sharpness witness for `IsSimplyConnected`: in `cycleSixComplex`, the two length-$3$ geodesics
between antipodal vertices `0` and `3` are not `SquareSwapEquiv` because `cycleSixComplex` has no
squares and fails `IsSimplyConnected`. -/
theorem not_squareSwapEquiv_geodesics_cycleSixComplex :
    ∃ (w₁ w₂ : List (ZMod 6 × Bool)),
      cycleSixComplex.IsPath (0 : ZMod 6) w₁ (3 : ZMod 6) ∧
      cycleSixComplex.IsPath (0 : ZMod 6) w₂ (3 : ZMod 6) ∧
      w₁.length = 3 ∧ w₂.length = 3 ∧
      ¬ cycleSixComplex.SquareSwapEquiv w₁ w₂ := by
  refine ⟨[(0, true), (1, true), (2, true)], [(0, false), (5, false), (4, false)],
    isPath_cons.mpr ⟨rfl, isPath_cons.mpr ⟨rfl, isPath_singleton.mpr ⟨rfl, rfl⟩⟩⟩,
    isPath_cons.mpr ⟨rfl, isPath_cons.mpr ⟨rfl, isPath_singleton.mpr ⟨rfl, rfl⟩⟩⟩,
    rfl, rfl, fun h ↦ ?_⟩
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact Bool.false_ne_true (congrArg Prod.snd (List.cons.inj heq).1).symm
  | inr hstep =>
    obtain ⟨_, hs, _⟩ := hstep
    have hnot : ∀ {a b : List (ZMod 6 × Bool)}, ¬ cycleSixComplex.SquareFlipStep a b :=
      fun hfs ↦ by cases hfs with | flip _ _ hsq => exact hsq
    exact hnot hs

/-- Sharpness witness for `NoSharedConsecutiveEdges`: in `k23SquareComplex`, the simple $4$-cycle
`(0, 3, 2, 4)` does not bound a square even though all four edges lie in the $1$-skeleton. -/
theorem not_boundsSquare_fourCycle_k23SquareComplex :
    k23SquareComplex.oneSkeleton.Adj (0 : Fin 5) 3 ∧
    k23SquareComplex.oneSkeleton.Adj (3 : Fin 5) 2 ∧
    k23SquareComplex.oneSkeleton.Adj (2 : Fin 5) 4 ∧
    k23SquareComplex.oneSkeleton.Adj (4 : Fin 5) 0 ∧
    ¬ k23SquareComplex.BoundsSquare (0 : Fin 5) 3 2 4 := by
  refine ⟨⟨⟨0, 3, Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩⟩, rfl, rfl⟩,
    ⟨⟨3, 2, Or.inr ⟨Or.inr rfl, Or.inr (Or.inl rfl)⟩⟩, rfl, rfl⟩,
    ⟨⟨2, 4, Or.inl ⟨Or.inr rfl, Or.inr (Or.inr rfl)⟩⟩, rfl, rfl⟩,
    ⟨⟨4, 0, Or.inr ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨e₁, e₂, e₃, e₄, hsq, hs₁, hs₂, hs₃, hs₄⟩
  rw [k23SquareComplex_isSquare_iff] at hsq
  have hv := hsq.2.2.2.2
  change e₁.src = 0 at hs₁; change e₂.src = 3 at hs₂
  change e₃.src = 2 at hs₃; change e₄.src = 4 at hs₄
  rw [hs₁, hs₂, hs₃, hs₄] at hv
  rcases hv with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩ <;> exact absurd h (by decide)

end Witnesses
end SquareComplex
end PaperLib
