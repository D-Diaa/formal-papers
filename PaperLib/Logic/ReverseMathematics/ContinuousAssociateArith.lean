/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ReverseMathematics.ContinuousAssociateModel

import Mathlib.Tactic.FinCases

/-!
# Primitive-Recursive Arithmetic Operations on $\mathsf{ECF}(\mathcal{S})$

This module constructs primitive-recursive arithmetic operations (`HasArithOps`) on Kohlenbach's
continuous associate model `PaperLib.TypeStructure.ecf hRCA` over any `ExpArith` model
$(M_0, \mathcal{S})$ of $\mathsf{RCA}_0$, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.TypeStructure.canonBinAssoc`: canonical type-$2$ associate for binary arithmetic
  operations $M_0 \to M_0 \to M_0$.
- `PaperLib.TypeStructure.natRecAssoc`: coded primitive-recursion associate built from minimal
  $\Sigma^0_0$-bounded computation traces.

## Main results

- `PaperLib.TypeStructure.isCodedFun_canonBinAssoc_of_isSigma0`,
  `PaperLib.TypeStructure.assocRel_canonBinAssoc`,
  `PaperLib.TypeStructure.ecf_evalBin_canonBinAssoc`: codedness, self-relatedness, and evaluation
  of canonical type-$2$ binary associates.
- `PaperLib.TypeStructure.isCodedFun_natRecAssoc`,
  `PaperLib.TypeStructure.assocRel_natRecAssoc`: codedness and self-relatedness of `natRecAssoc`.
- `PaperLib.TypeStructure.ecf_hasArithOps`: full realization of `HasArithOps` in `ecf hRCA`.

## References

* U. Kohlenbach, *Applied Proof Theory: Proof Interpretations and Their Use in Mathematics*,
  Springer Monographs in Mathematics, Springer, 2008, Ch. 3 & Ch. 10,
  doi:10.1007/978-3-540-77533-1, ISBN 978-3-540-77532-4.
* U. Kohlenbach, *Higher order reverse mathematics*, in *Reverse Mathematics 2001*,
  Lecture Notes in Logic 21, Assoc. Symbol. Logic, 2005, pp. 281–295.

## Tags

reverse mathematics, continuous associates, primitive recursion, higher-order arithmetic
-/

public section

open TypeStructure
open ExpArith

namespace PaperLib.TypeStructure

open scoped SimpleType
open PaperLib.ExpArith hiding mem_funGraph_mPair_iff

section ArithmeticOperations

variable {M₀ : Type} [ExpArith M₀] {𝒮 : Set (Set M₀)}

private theorem tupleCode_two (a b : M₀) :
    tupleCode ![a, b] = mPair a (mPair b 0) := by
  have h : (![a, b] : Fin 2 → M₀) = Fin.cons a (Fin.cons b Fin.elim0) := by
    ext i; fin_cases i <;> rfl
  rw [h, tupleCode_cons, tupleCode_cons, tupleCode_zero]

private theorem tupleCode_three (a b c : M₀) :
    tupleCode ![a, b, c] = mPair a (mPair b (mPair c 0)) := by
  have h : (![a, b, c] : Fin 3 → M₀) = Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0)) := by
    ext i; fin_cases i <;> rfl
  rw [h, tupleCode_cons, tupleCode_cons, tupleCode_cons, tupleCode_zero]

omit [ExpArith M₀] in
private theorem streamRep_base_eq (x₀ : ObjRep M₀ .base) (x : M₀) (hx : (x₀ : M₀) = x) :
    streamRep (σ := .base) x₀ = fun _ ↦ x := funext fun _ ↦ hx

omit [ExpArith M₀] in
private theorem streamRep_arrow_eq {σ τ : SimpleType} (α : ObjRep M₀ (σ ⇒ τ)) (f : M₀ → M₀)
    (hf : (α : M₀ → M₀) = f) : streamRep (σ := σ ⇒ τ) α = f := hf

/-- Canonical type-2 associate for a binary arithmetic operation $g : M_0 \to M_0 \to M_0$. -/
@[expose] noncomputable def canonBinAssoc (g : M₀ → M₀ → M₀) (p : M₀) : M₀ := by
  classical
  exact if mUnpair1 p = 0 then 0 else
    g (prefAt (mUnpair1 (mUnpair2 p)) 0) (prefAt (mUnpair1 (mUnpair2 (mUnpair2 p))) 0) + 1

/-- Definitional expansion of `canonBinAssoc`. -/
theorem canonBinAssoc_def (g : M₀ → M₀ → M₀) (p : M₀) : canonBinAssoc g p = (by
    classical
    exact if mUnpair1 p = 0 then 0 else
      g (prefAt (mUnpair1 (mUnpair2 p)) 0)
        (prefAt (mUnpair1 (mUnpair2 (mUnpair2 p))) 0) + 1) :=
  rfl

/-- Any $\Sigma^0_0$-definable binary operation $g$ has a coded `canonBinAssoc g` in
$\mathcal{S}$. -/
theorem isCodedFun_canonBinAssoc_of_isSigma0 (hRCA : ModelsRCA0 M₀ 𝒮)
    (g : M₀ → M₀ → M₀) (ψ : L2Formula 3 0) (hψ : ψ.IsSigma0)
    (hiff : ∀ a b r : M₀, ψ.Holds ![a, b, r] Fin.elim0 ↔ g a b = r) :
    IsCodedFun M₀ 𝒮 (canonBinAssoc g) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let tp : L2Term 2 := .var (Fin.last 0).castSucc
  let ty : L2Term 2 := .var (Fin.last 1)
  let tp9 : L2Term 9 := tp.lift.lift.lift.lift.lift.lift.lift
  let ty9 : L2Term 9 := ty.lift.lift.lift.lift.lift.lift.lift
  let tts : L2Term 9 := .var (Fin.last 2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let tu0 : L2Term 9 := .var (Fin.last 3).castSucc.castSucc.castSucc.castSucc.castSucc
  let tt1 : L2Term 9 := .var (Fin.last 4).castSucc.castSucc.castSucc.castSucc
  let tu1 : L2Term 9 := .var (Fin.last 5).castSucc.castSucc.castSucc
  let ta : L2Term 9 := .var (Fin.last 6).castSucc.castSucc
  let tb : L2Term 9 := .var (Fin.last 7).castSucc
  let tr : L2Term 9 := .var (Fin.last 8)
  let ρ : Fin 3 → Fin 9 :=
    ![(Fin.last 6).castSucc.castSucc, (Fin.last 7).castSucc, Fin.last 8]
  let hZero : L2Formula 2 0 := .and (mUnpair1EqFormula tp .zero) (.eq ty .zero)
  let hPos : L2Formula 2 0 :=
    .and (mUnpair1EqFormula tp .zero).not
      (L2Formula.bdExLe tp (L2Formula.bdExLe tp.lift (L2Formula.bdExLe tp.lift.lift
        (L2Formula.bdExLe tp.lift.lift.lift (L2Formula.bdExLe tp.lift.lift.lift.lift
          (L2Formula.bdExLe tp.lift.lift.lift.lift.lift
            (L2Formula.bdExLe ty.lift.lift.lift.lift.lift.lift
              (.and (mUnpair2EqFormula tp9 tts) (.and (mUnpair1EqFormula tts tu0)
                (.and (mUnpair2EqFormula tts tt1) (.and (mUnpair1EqFormula tt1 tu1)
                  (.and (prefAtEqFormula tu0 .zero ta) (.and (prefAtEqFormula tu1 .zero tb)
                    (.and (.eq ty9 (.add tr .one)) (ψ.renameVars ρ)))))))))))))))
  let φ : L2Formula 2 0 := .or hZero hPos
  have hφ : φ.IsSigma0 :=
    .or (.and (isSigma0_mUnpair1EqFormula _ _) (.eq _ _))
      (.and (isSigma0_mUnpair1EqFormula _ _).not (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _
        (.bdExLe _ (.bdExLe _ (.bdExLe _ (.and (isSigma0_mUnpair2EqFormula _ _)
          (.and (isSigma0_mUnpair1EqFormula _ _) (.and (isSigma0_mUnpair2EqFormula _ _)
            (.and (isSigma0_mUnpair1EqFormula _ _) (.and (isSigma0_prefAtEqFormula _ _ _)
              (.and (isSigma0_prefAtEqFormula _ _ _)
                (.and (.eq _ _) (hψ.renameVars ρ))))))))))))))))
  refine hRCA.1.isCodedFun_of_isSigma0 φ hφ Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j)
    (canonBinAssoc g) fun p y ↦ ?_
  simp only [φ, hZero, hPos, tp, ty, tp9, ty9, tts, tu0, tt1, tu1, ta, tb, tr,
    L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_not, holds_mUnpair1EqFormula_iff hI0,
    L2Formula.holds_eq, L2Formula.holds_bdExLe, holds_mUnpair2EqFormula_iff hI0,
    holds_prefAtEqFormula_iff hI0, L2Formula.holds_renameVars, L2Term.eval_lift, L2Term.eval_var,
    L2Term.eval_zero, L2Term.eval_add, L2Term.eval_one, Fin.snoc_last, Fin.snoc_castSucc]
  have hcomp : ∀ ts u0 t1 u1 a b r : M₀,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc Fin.elim0 p) y) ts) u0) t1) u1) a) b) r ∘ ρ) = ![a, b, r] :=
    fun ts u0 t1 u1 a b r ↦ by ext i; fin_cases i <;> rfl
  simp only [hcomp, hiff, canonBinAssoc_def]
  classical
  constructor
  · rintro (⟨h0, rfl⟩ | ⟨hne, ts, _, u0, _, t1, _, u1, _, a, _, b, _, r, _,
      hts, hu0, ht1, hu1, ha, hb, rfl, hgab⟩)
    · simp [h0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hts, hu0, ht1, hu1, ha, hb, hgab]
  · intro hy; split_ifs at hy with h0
    · exact Or.inl ⟨h0, hy.symm⟩
    · have hts : mUnpair2 p ≤ p := (le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 p)
      have hu0 : mUnpair1 (mUnpair2 p) ≤ mUnpair2 p :=
        (le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 (mUnpair2 p))
      have ht1 : mUnpair2 (mUnpair2 p) ≤ mUnpair2 p :=
        (le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 (mUnpair2 p))
      have hu1 : mUnpair1 (mUnpair2 (mUnpair2 p)) ≤ mUnpair2 (mUnpair2 p) :=
        (le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 (mUnpair2 (mUnpair2 p)))
      have ha : prefAt (mUnpair1 (mUnpair2 p)) 0 ≤ mUnpair1 (mUnpair2 p) :=
        le_trans (seqAt_le (hI0 := hI0) _ _ _)
          ((le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 _))
      have hb : prefAt (mUnpair1 (mUnpair2 (mUnpair2 p))) 0 ≤ mUnpair1 (mUnpair2 (mUnpair2 p)) :=
        le_trans (seqAt_le (hI0 := hI0) _ _ _)
          ((le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 _))
      exact Or.inr ⟨h0, _, hts, _, le_trans hu0 hts, _, le_trans ht1 hts,
        _, le_trans hu1 (le_trans ht1 hts), _, le_trans ha (le_trans hu0 hts),
        _, le_trans hb (le_trans hu1 (le_trans ht1 hts)), _, hy ▸ le_self_add,
        rfl, rfl, rfl, rfl, rfl, rfl, hy.symm, rfl⟩

private theorem canonBinAssoc_packCall (hRCA : ModelsRCA0 M₀ 𝒮) (g : M₀ → M₀ → M₀)
    {L : M₀} (hL : 0 < L) (x y : M₀) :
    canonBinAssoc g (packCall L ![prefCode (fun _ ↦ x) L, prefCode (fun _ ↦ y) L]) =
      g x y + 1 := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  classical
  rw [canonBinAssoc_def, packCall_def, tupleCode_two, mUnpair1_mPair hI0,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hL)), mUnpair2_mPair hI0,
    mUnpair1_mPair hI0, mUnpair2_mPair hI0, mUnpair1_mPair hI0,
    prefAt_prefCode hRCA (isCodedFun_const hRCA.1 x) hL,
    prefAt_prefCode hRCA (isCodedFun_const hRCA.1 y) hL]

/-- `canonBinAssoc g` is self-related at type `0 ⇒ 0 ⇒ 0` whenever it is coded in $\mathcal{S}$. -/
theorem assocRel_canonBinAssoc (hRCA : ModelsRCA0 M₀ 𝒮) {g : M₀ → M₀ → M₀}
    (hg : IsCodedFun M₀ 𝒮 (canonBinAssoc g)) :
    AssocRel hRCA (.base ⇒ .base ⇒ .base) (canonBinAssoc g) (canonBinAssoc g) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let f : ObjRep M₀ (.base ⇒ .base ⇒ .base) := canonBinAssoc g
  refine assocRel_of_penultApp (f₁ := f) (f₂ := f) hg hg fun xs₁ xs₂ ⟨hx, hy, _⟩ ↦ ?_
  rcases xs₁ with ⟨x₀, y₀, ⟨⟩⟩; rcases xs₂ with ⟨x₀', y₀', ⟨⟩⟩
  have hxe : (x₀ : M₀) = x₀' := hx; have hye : (y₀ : M₀) = y₀' := hy
  subst hxe; subst hye
  let x : M₀ := x₀; let y : M₀ := y₀
  let tup : ArgTuple M₀ (.base ⇒ .base ⇒ .base) := (x₀, (y₀, PUnit.unit))
  have htup_eq : ∀ L : M₀,
      (penultApp f tup).1 (packCall L ![prefCode (penultApp f tup).2 L]) =
        canonBinAssoc g (packCall L ![prefCode (fun _ ↦ x) L, prefCode (fun _ ↦ y) L]) := by
    intro L
    rw [penultApp_packCall hI0 f tup L]
    change canonBinAssoc g (packCall L (Fin.cons (prefCode (streamRep (σ := .base) x₀) L)
      (Fin.cons (prefCode (streamRep (σ := .base) y₀) L) Fin.elim0))) = _
    have hcon : Fin.cons (prefCode (fun _ ↦ x) L)
        (Fin.cons (prefCode (fun _ ↦ y) L) Fin.elim0) =
        ![prefCode (fun _ ↦ x) L, prefCode (fun _ ↦ y) L] := by
      ext i; fin_cases i <;> rfl
    rw [streamRep_base_eq x₀ x rfl, streamRep_base_eq y₀ y rfl, hcon]
  have hpos : ∀ L : M₀, 0 < (penultApp f tup).1 (packCall L ![prefCode (penultApp f tup).2 L]) →
      (penultApp f tup).1 (packCall L ![prefCode (penultApp f tup).2 L]) = g x y + 1 := by
    intro L hL
    rw [htup_eq L] at hL ⊢
    have hL0 : L ≠ 0 := fun h0 ↦ by
      subst h0; rw [canonBinAssoc_def, packCall_def, mUnpair1_mPair hI0] at hL
      classical
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hL
      exact absurd hL (lt_irrefl 0)
    exact canonBinAssoc_packCall hRCA g (lt_of_le_of_ne zero_le hL0.symm) x y
  have hp1 : 0 < (penultApp f tup).1 (packCall (1 : M₀) ![prefCode (penultApp f tup).2 1]) := by
    rw [htup_eq 1, canonBinAssoc_packCall hRCA g zero_lt_one x y]
    exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)
  have hu : HasUniqueAssocVal (penultApp f tup).1 (penultApp f tup).2 :=
    ⟨⟨1, hp1⟩, fun L₁ L₂ h₁ h₂ ↦ (hpos L₁ h₁).trans (hpos L₂ h₂).symm⟩
  exact ⟨hu, hu, rfl⟩

/-- Applying the quotient class of `canonBinAssoc g` in `ecf hRCA` computes `g x y`. -/
@[grind =] theorem ecf_evalBin_canonBinAssoc (hRCA : ModelsRCA0 M₀ 𝒮) {g : M₀ → M₀ → M₀}
    (hg : IsCodedFun M₀ 𝒮 (canonBinAssoc g)) (x y : M₀) :
    (ecf hRCA).toNat ((ecf hRCA).app ((ecf hRCA).app
      ⟦⟨canonBinAssoc g, assocRel_canonBinAssoc hRCA hg⟩⟧
      ((ecf hRCA).ofNat x)) ((ecf hRCA).ofNat y)) = g x y := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let f : ObjRep M₀ (.base ⇒ .base ⇒ .base) := canonBinAssoc g
  let x₀ : ObjRep M₀ .base := x
  let y₀ : ObjRep M₀ .base := y
  let tup : ArgTuple M₀ (.base ⇒ .base ⇒ .base) := (x₀, (y₀, PUnit.unit))
  have h1 : (ecf hRCA).toNat ((ecf hRCA).app ((ecf hRCA).app
      ⟦⟨f, assocRel_canonBinAssoc hRCA hg⟩⟧ ((ecf hRCA).ofNat x)) ((ecf hRCA).ofNat y)) =
      appArgs f tup := by
    rw [← ecfAppArgs_mk hRCA f (assocRel_canonBinAssoc hRCA hg) tup ⟨rfl, rfl, trivial⟩]
    rfl
  rw [h1, appArgs_eq_evalAssocBase f tup]
  have hu := (((assocRel_canonBinAssoc hRCA hg).2.2 x₀ x₀ rfl).2.2 y₀ y₀ rfl).1
  have hval : (penultApp f tup).1 (packCall (1 : M₀) ![prefCode (penultApp f tup).2 1]) =
      g x y + 1 := by
    rw [penultApp_packCall hI0 f tup 1]
    change canonBinAssoc g (packCall (1 : M₀) (Fin.cons (prefCode (streamRep (σ := .base) x₀) 1)
      (Fin.cons (prefCode (streamRep (σ := .base) y₀) 1) Fin.elim0))) = g x y + 1
    have hcon : Fin.cons (prefCode (fun _ ↦ x) (1 : M₀))
        (Fin.cons (prefCode (fun _ ↦ y) 1) Fin.elim0) =
        ![prefCode (fun _ ↦ x) 1, prefCode (fun _ ↦ y) 1] := by
      ext i; fin_cases i <;> rfl
    rw [streamRep_base_eq x₀ x rfl, streamRep_base_eq y₀ y rfl, hcon]
    exact canonBinAssoc_packCall hRCA g zero_lt_one x y
  have hp1 : 0 < (penultApp f tup).1 (packCall (1 : M₀) ![prefCode (penultApp f tup).2 1]) := by
    rw [hval]; exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)
  exact add_right_cancel' ((evalAssocBase_eq_of_pos hu hp1).trans hval)

private noncomputable def stepFun (s : ObjRep M₀ (.base ⇒ .base ⇒ .base)) (q : M₀) : M₀ :=
  let a : ObjRep M₀ .base := mUnpair1 (M := M₀) q
  evalAssocBase (M₀ := M₀) (@appRep M₀ _ .base (.base ⇒ .base) s a) (fun _ ↦ mUnpair2 q)

private theorem stepFun_def (s : ObjRep M₀ (.base ⇒ .base ⇒ .base)) (q : M₀) :
    stepFun s q =
      evalAssocBase (M₀ := M₀)
        (@appRep M₀ _ .base (.base ⇒ .base) s (mUnpair1 (M := M₀) q : ObjRep M₀ .base))
        (fun _ ↦ mUnpair2 q) := rfl

private theorem stepFun_mPair {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (s : ObjRep M₀ (.base ⇒ .base ⇒ .base)) (a b : M₀) :
    stepFun s (mPair a b) =
      evalAssocBase (M₀ := M₀)
        (@appRep M₀ _ .base (.base ⇒ .base) s (show ObjRep M₀ .base from a)) (fun _ ↦ b) := by
  rw [stepFun_def, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

private theorem isCodedFun_stepFun (hRCA : ModelsRCA0 M₀ 𝒮)
    {s : ObjRep M₀ (.base ⇒ .base ⇒ .base)}
    (hs : AssocRel hRCA (.base ⇒ .base ⇒ .base) s s) : IsCodedFun M₀ 𝒮 (stepFun s) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let tq : L2Term 2 := .var (Fin.last 0).castSucc
  let tw : L2Term 2 := .var (Fin.last 1)
  let ta : L2Term 9 := .var (Fin.last 2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let tb : L2Term 9 := .var (Fin.last 3).castSucc.castSucc.castSucc.castSucc.castSucc
  let tz : L2Term 9 := .var (Fin.last 4).castSucc.castSucc.castSucc.castSucc
  let tp : L2Term 9 := .var (Fin.last 5).castSucc.castSucc.castSucc
  let tL : L2Term 9 := .var (Fin.last 6).castSucc.castSucc
  let tu0 : L2Term 9 := .var (Fin.last 7).castSucc
  let tu1 : L2Term 9 := .var (Fin.last 8)
  let ψ₁ : L2Formula 2 1 :=
    L2Formula.bdExLe tq (L2Formula.bdExLe tq.lift (L2Formula.bdExLe tw.lift.lift
      (L2Formula.bdExLe tw.lift.lift.lift (L2Formula.bdExLe (.var (Fin.last 5))
        (L2Formula.bdExLe (.var (Fin.last 5).castSucc)
          (L2Formula.bdExLe (.var (Fin.last 5).castSucc.castSucc)
            (.and (mPairEqFormula ta tb tq.lift.lift.lift.lift.lift.lift.lift)
              (.and (mPairEqFormula tz tp tw.lift.lift.lift.lift.lift.lift.lift)
                (.and (packCallEqFormula tL ![tu0, tu1] tp)
                  (.and (isConstPrefCodeFormula ta tL tu0)
                    (.and (isConstPrefCodeFormula tb tL tu1)
                      (.and (mPairMemFormula 0 tp tz) (.lt .zero tz)))))))))))))
  let ψ₂ : L2Formula 3 1 :=
    L2Formula.bdExLe (.var (Fin.last 1).castSucc)
      (mPairEqFormula (.add (.var (Fin.last 2).castSucc) .one) (.var (Fin.last 3))
        (.var (Fin.last 1).castSucc.castSucc))
  have hψ₁ : ψ₁.IsSigma0 :=
    .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _
      (.and (isSigma0_mPairEqFormula _ _ _) (.and (isSigma0_mPairEqFormula _ _ _)
        (.and (isSigma0_packCallEqFormula _ _ _) (.and (isSigma0_isConstPrefCodeFormula _ _ _)
          (.and (isSigma0_isConstPrefCodeFormula _ _ _)
            (.and (isSigma0_mPairMemFormula _ _ _) (.lt _ _)))))))))))))
  have hψ₂ : ψ₂.IsSigma0 := .bdExLe _ (isSigma0_mPairEqFormula _ _ _)
  let sFun : M₀ → M₀ := s
  have hS : ∀ j : Fin 1, (![funGraph sFun] : Fin 1 → Set M₀) j ∈ 𝒮 :=
    fun j ↦ by fin_cases j; exact hs.isCodedFun.1
  have hψ₁_iff : ∀ q w : M₀,
      ψ₁.Holds (Fin.snoc (Fin.snoc Fin.elim0 q) w) ![funGraph sFun] ↔
      ∃ a b z p L u0 u1 : M₀, mPair a b = q ∧ w = mPair z p ∧ packCall L ![u0, u1] = p ∧
        IsPrefCode (fun _ ↦ a) L u0 ∧ IsPrefCode (fun _ ↦ b) L u1 ∧
        sFun p = z ∧ 0 < z := by
    intro q w
    simp only [ψ₁, tq, tw, ta, tb, tz, tp, tL, tu0, tu1, L2Formula.holds_bdExLe,
      L2Formula.holds_and, holds_mPairEqFormula_iff hI0, holds_packCallEqFormula_iff hI0,
      holds_isConstPrefCodeFormula_iff hI0, holds_mPairMemFormula_iff hI0, L2Formula.holds_lt,
      L2Term.eval_lift, L2Term.eval_var, L2Term.eval_zero, Fin.snoc_last, Fin.snoc_castSucc,
      Matrix.cons_val_zero, mem_funGraph_mPair_iff hI0]
    have hpack : ∀ a b z p L u0 u1 : M₀,
        (fun i : Fin 2 ↦ (![(L2Term.var (Fin.last 7).castSucc : L2Term 9),
            .var (Fin.last 8)] i).eval
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc Fin.elim0 q) w) a) b) z) p) L) u0) u1)) = ![u0, u1] :=
      fun _ _ _ _ _ _ _ ↦ by ext i; fin_cases i <;> rfl
    simp only [hpack]
    constructor
    · rintro ⟨a, _, b, _, z, _, p, _, L, _, u0, _, u1, _, hq, hw, hp, hu0, hu1, hz, hpos⟩
      exact ⟨a, b, z, p, L, u0, u1, hq, hw.symm, hp, hu0, hu1, hz, hpos⟩
    · rintro ⟨a, b, z, p, L, u0, u1, hq, hw, hp, hu0, hu1, hz, hpos⟩
      exact ⟨a, hq ▸ le_mPair_left hI0 _ _, b, hq ▸ le_mPair_right hI0 _ _,
        z, hw ▸ le_mPair_left hI0 _ _, p, hw ▸ le_mPair_right hI0 _ _,
        L, hp ▸ le_packCall_left hI0 L ![u0, u1],
        u0, hp ▸ arg_le_packCall hI0 L ![u0, u1] 0,
        u1, hp ▸ arg_le_packCall hI0 L ![u0, u1] 1, hq, hw.symm, hp, hu0, hu1, hz, hpos⟩
  refine isCodedFun_sigma0_witnessed hRCA.1 ψ₁ hψ₁ ψ₂ hψ₂ Fin.elim0 ![funGraph sFun] hS
    (stepFun s) (fun q ↦ ?_) fun q w y hw1 ↦ ?_
  · let q1 : ObjRep M₀ .base := mUnpair1 (M := M₀) q
    let q2 : ObjRep M₀ .base := mUnpair2 (M := M₀) q
    obtain ⟨L, hL⟩ := ((hs.2.2 q1 q1 rfl).2.2 q2 q2 rfl).1.1
    let u0 := prefCode (fun _ ↦ mUnpair1 q) L; let u1 := prefCode (fun _ ↦ mUnpair2 q) L
    let p := packCall L ![u0, u1]
    have hL' : 0 < sFun p := by
      have hcon : Fin.cons u0 ![u1] = ![u0, u1] := by ext i; fin_cases i <;> rfl
      have hL'' : 0 < (@appRep M₀ _ .base (.base ⇒ .base) s q1)
          (packCall L ![prefCode (streamRep (σ := .base) q2) L]) := hL
      rw [appRep_arrow_apply hI0 s q1 L ![prefCode (streamRep (σ := .base) q2) L],
        streamRep_base_eq q1 (mUnpair1 q) rfl, streamRep_base_eq q2 (mUnpair2 q) rfl,
        hcon] at hL''
      exact hL''
    exact ⟨mPair (sFun p) p, (hψ₁_iff q _).mpr ⟨mUnpair1 q, mUnpair2 q, sFun p,
      p, L, u0, u1, mPair_mUnpair hI0 q, rfl, rfl,
      prefCode_spec hRCA (isCodedFun_const hRCA.1 _) L,
      prefCode_spec hRCA (isCodedFun_const hRCA.1 _) L, rfl, hL'⟩⟩
  · obtain ⟨a, b, z, p, L, u0, u1, hq, hw, rfl, hu0, hu1, rfl, hpos⟩ := (hψ₁_iff q w).mp hw1
    have ha : mUnpair1 q = a := by rw [← hq, mUnpair1_mPair hI0]
    have hb : mUnpair2 q = b := by rw [← hq, mUnpair2_mPair hI0]
    have heu0 : u0 = prefCode (fun _ ↦ a) L := (prefCode_eq_of_isPrefCode hI0 hu0).symm
    have heu1 : u1 = prefCode (fun _ ↦ b) L := (prefCode_eq_of_isPrefCode hI0 hu1).symm
    have hcon : Fin.cons u0 ![u1] = ![u0, u1] := by ext i; fin_cases i <;> rfl
    let q1 : ObjRep M₀ .base := mUnpair1 (M := M₀) q
    let q2 : ObjRep M₀ .base := mUnpair2 (M := M₀) q
    have hEqApp : @appRep M₀ _ .base (.base ⇒ .base) s q1
        (packCall L ![prefCode (fun _ ↦ mUnpair2 q) L]) =
        sFun (packCall L ![u0, u1]) := by
      rw [appRep_arrow_apply hI0 s q1 L ![prefCode (fun _ ↦ mUnpair2 q) L],
        streamRep_base_eq q1 (mUnpair1 q) rfl]
      change sFun (packCall L (Fin.cons (prefCode (fun _ ↦ mUnpair1 q) L)
        ![prefCode (fun _ ↦ mUnpair2 q) L])) = _
      rw [ha, hb, ← heu0, ← heu1, hcon]
    have hu_val : HasUniqueAssocVal (@appRep M₀ _ .base (.base ⇒ .base) s q1)
        (fun _ ↦ mUnpair2 q) := by
      have hu0 := ((hs.2.2 q1 q1 rfl).2.2 q2 q2 rfl).1
      rwa [streamRep_base_eq q2 (mUnpair2 q) rfl] at hu0
    have hpos' : 0 < @appRep M₀ _ .base (.base ⇒ .base) s q1
        (packCall L ![prefCode (fun _ ↦ mUnpair2 q) L]) := by
      rw [hEqApp]; exact hpos
    have hev : stepFun s q + 1 = (s : M₀ → M₀) (packCall L ![u0, u1]) := by
      change evalAssocBase (@appRep M₀ _ .base (.base ⇒ .base) s q1) (fun _ ↦ mUnpair2 q) + 1 = _
      exact (evalAssocBase_eq_of_pos hu_val hpos').trans hEqApp
    simp only [ψ₂, L2Formula.holds_bdExLe, holds_mPairEqFormula_iff hI0, L2Term.eval_var,
      L2Term.eval_add, L2Term.eval_one, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · rintro ⟨p', _, hmp⟩
      obtain ⟨hyz, _⟩ := mPair_injective hI0 (hmp.trans hw)
      exact add_right_cancel' (hev.trans hyz.symm)
    · intro heq
      exact ⟨packCall L ![u0, u1], hw ▸ le_mPair_right hI0 _ _, by rw [← heq, hev, ← hw]⟩

private def IsNatRecStep (u_s L i v v' : M₀) : Prop :=
  ∃ q < L, ∃ L' ≤ q, ∃ u0 ≤ q, ∃ u1 ≤ q, packCall L' ![u0, u1] = q ∧
    IsPrefCode (fun _ ↦ i) L' u0 ∧ IsPrefCode (fun _ ↦ v) L' u1 ∧ prefAt u_s q = v' + 1

private def natRecStepFormula {m k : ℕ} (tu_s tL ti tv tv' : L2Term m) : L2Formula m k :=
  let tq : L2Term (m + 4) := .var (Fin.last m).castSucc.castSucc.castSucc
  let tL' : L2Term (m + 4) := .var (Fin.last (m + 1)).castSucc.castSucc
  let tu0 : L2Term (m + 4) := .var (Fin.last (m + 2)).castSucc
  let tu1 : L2Term (m + 4) := .var (Fin.last (m + 3))
  L2Formula.bdExLt tL (L2Formula.bdExLe (.var (Fin.last m))
    (L2Formula.bdExLe (.var (Fin.last m).castSucc)
      (L2Formula.bdExLe (.var (Fin.last m).castSucc.castSucc)
        (.and (packCallEqFormula tL' ![tu0, tu1] tq)
          (.and (isConstPrefCodeFormula ti.lift.lift.lift.lift tL' tu0)
            (.and (isConstPrefCodeFormula tv.lift.lift.lift.lift tL' tu1)
              (prefAtEqFormula tu_s.lift.lift.lift.lift tq
                (.add tv'.lift.lift.lift.lift .one))))))))

private theorem isSigma0_natRecStepFormula {m k : ℕ} (tu_s tL ti tv tv' : L2Term m) :
    (natRecStepFormula (k := k) tu_s tL ti tv tv').IsSigma0 :=
  .bdExLt _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.and (isSigma0_packCallEqFormula _ _ _)
    (.and (isSigma0_isConstPrefCodeFormula _ _ _)
      (.and (isSigma0_isConstPrefCodeFormula _ _ _) (isSigma0_prefAtEqFormula _ _ _)))))))

private theorem holds_natRecStepFormula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {m k : ℕ} (tu_s tL ti tv tv' : L2Term m) (v : Fin m → M₀) (S : Fin k → Set M₀) :
    (natRecStepFormula tu_s tL ti tv tv').Holds v S ↔
      IsNatRecStep (tu_s.eval v) (tL.eval v) (ti.eval v) (tv.eval v) (tv'.eval v) := by
  simp only [natRecStepFormula, L2Formula.holds_bdExLt, L2Formula.holds_bdExLe,
    L2Formula.holds_and, holds_packCallEqFormula_iff hI0, holds_isConstPrefCodeFormula_iff hI0,
    holds_prefAtEqFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var, L2Term.eval_add,
    L2Term.eval_one, Fin.snoc_last, Fin.snoc_castSucc]
  have hpair : ∀ q L' u0 u1 : M₀,
      (fun j : Fin 2 ↦ (![(L2Term.var (Fin.last (m + 2)).castSucc : L2Term (m + 4)),
          .var (Fin.last (m + 3))] j).eval
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v q) L') u0) u1)) = ![u0, u1] :=
    fun _ _ _ _ ↦ by ext j; fin_cases j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  simp only [hpair]
  rfl

private def IsNatRecTrace (u_z u_s L n c : M₀) : Prop :=
  let K := u_z + u_s + 1
  c < exp2 (K * (n + 1)) ∧ seqAt K c 0 = prefAt u_z 0 ∧
    ∀ i < n, IsNatRecStep u_s L i (seqAt K c i) (seqAt K c (i + 1))

private def natRecTraceFormula {m k : ℕ} (tu_z tu_s tL tn tc : L2Term m) : L2Formula m k :=
  let tK : L2Term m := .add (.add tu_z tu_s) .one
  let tK3 := tK.lift.lift.lift
  let tc3 := tc.lift.lift.lift
  let ti3 : L2Term (m + 3) := .var (Fin.last m).castSucc.castSucc
  let tvi3 : L2Term (m + 3) := .var (Fin.last (m + 1)).castSucc
  let tvi13 : L2Term (m + 3) := .var (Fin.last (m + 2))
  .and (.lt tc (.exp2 (.mul tK (.add tn .one))))
    (.and (L2Formula.bdExLe tu_z (.and (prefAtEqFormula tu_z.lift .zero (.var (Fin.last m)))
        (seqAtEqFormula tK.lift tc.lift .zero (.var (Fin.last m)))))
      (L2Formula.bdAllLt tn (L2Formula.bdExLe tc.lift (L2Formula.bdExLe tc.lift.lift
        (.and (seqAtEqFormula tK3 tc3 ti3 tvi3)
          (.and (seqAtEqFormula tK3 tc3 (.add ti3 .one) tvi13)
            (natRecStepFormula tu_s.lift.lift.lift tL.lift.lift.lift ti3 tvi3 tvi13)))))))

private theorem isSigma0_natRecTraceFormula {m k : ℕ} (tu_z tu_s tL tn tc : L2Term m) :
    (natRecTraceFormula (k := k) tu_z tu_s tL tn tc).IsSigma0 :=
  .and (.lt _ _) (.and (.bdExLe _ (.and (isSigma0_prefAtEqFormula _ _ _)
      (isSigma0_seqAtEqFormula _ _ _ _)))
    (.bdAllLt _ (.bdExLe _ (.bdExLe _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
      (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_natRecStepFormula _ _ _ _ _)))))))

private theorem holds_natRecTraceFormula_iff {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    {m k : ℕ} (tu_z tu_s tL tn tc : L2Term m) (v : Fin m → M₀) (S : Fin k → Set M₀) :
    (natRecTraceFormula tu_z tu_s tL tn tc).Holds v S ↔
      IsNatRecTrace (tu_z.eval v) (tu_s.eval v) (tL.eval v) (tn.eval v) (tc.eval v) := by
  simp only [natRecTraceFormula, IsNatRecTrace, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_bdExLe, holds_prefAtEqFormula_iff hI0, holds_seqAtEqFormula_iff hI0,
    L2Formula.holds_bdAllLt, holds_natRecStepFormula_iff hI0, L2Term.eval_exp2, L2Term.eval_mul,
    L2Term.eval_add, L2Term.eval_one, L2Term.eval_lift, L2Term.eval_var, L2Term.eval_zero,
    Fin.snoc_last, Fin.snoc_castSucc]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · rintro ⟨a, _, hpa, hseq⟩; exact hseq.trans hpa.symm
    · intro h
      refine ⟨prefAt (tu_z.eval v) 0, le_trans (seqAt_le (hI0 := hI0) _ _ _)
        ((le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 _)), rfl, h⟩
  · constructor
    · intro hall i hi
      obtain ⟨v1, _, v2, _, hv1, hv2, hst⟩ := hall i hi
      exact hv1 ▸ hv2 ▸ hst
    · intro hall i hi
      exact ⟨_, seqAt_le (hI0 := hI0) _ _ _, _, seqAt_le (hI0 := hI0) _ _ _, rfl, rfl, hall i hi⟩

private def MinNatRecTrace (u_z u_s L n c : M₀) : Prop :=
  IsNatRecTrace u_z u_s L n c ∧ ∀ c' < c, ¬ IsNatRecTrace u_z u_s L n c'

private theorem minNatRecTrace_unique {u_z u_s L n c₁ c₂ : M₀}
    (h₁ : MinNatRecTrace u_z u_s L n c₁) (h₂ : MinNatRecTrace u_z u_s L n c₂) : c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
  · exact absurd h₁.1 (h₂.2 c₁ hlt)
  · exact heq
  · exact absurd h₂.1 (h₁.2 c₂ hgt)

/-- Primitive-recursion associate at type `0 ⇒ (0 ⇒ 0 ⇒ 0) ⇒ 0 ⇒ 0`. -/
noncomputable def natRecAssoc (p : M₀) : M₀ := by
  classical
  exact if mUnpair1 p = 0 then 0 else
    let L := mUnpair1 p; let ts := mUnpair2 p
    let u_z := mUnpair1 ts; let u_s := mUnpair1 (mUnpair2 ts)
    let n := prefAt (mUnpair1 (mUnpair2 (mUnpair2 ts))) 0
    let K := u_z + u_s + 1
    if h : ∃ c < exp2 (K * (n + 1)), MinNatRecTrace u_z u_s L n c then
      seqAt K (Classical.choose h) n + 1 else 0

private theorem natRecAssoc_def (p : M₀) : natRecAssoc p = (by
    classical
    exact if mUnpair1 p = 0 then 0 else
      let L := mUnpair1 p; let ts := mUnpair2 p
      let u_z := mUnpair1 ts; let u_s := mUnpair1 (mUnpair2 ts)
      let n := prefAt (mUnpair1 (mUnpair2 (mUnpair2 ts))) 0
      let K := u_z + u_s + 1
      if h : ∃ c < exp2 (K * (n + 1)), MinNatRecTrace u_z u_s L n c then
        seqAt K (Classical.choose h) n + 1 else 0) :=
  rfl

/-- The primitive-recursion associate `natRecAssoc` is coded in $\mathcal{S}$. -/
theorem isCodedFun_natRecAssoc (hRCA : ModelsRCA0 M₀ 𝒮) :
    IsCodedFun M₀ 𝒮 (natRecAssoc (M₀ := M₀)) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let tp : L2Term 2 := .var (Fin.last 0).castSucc
  let ty : L2Term 2 := .var (Fin.last 1)
  let tp10 := tp.lift.lift.lift.lift.lift.lift.lift.lift
  let ty10 := ty.lift.lift.lift.lift.lift.lift.lift.lift
  let tL : L2Term 10 :=
    .var (Fin.last 2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let tts : L2Term 10 :=
    .var (Fin.last 3).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let tu_z : L2Term 10 := .var (Fin.last 4).castSucc.castSucc.castSucc.castSucc.castSucc
  let tt1 : L2Term 10 := .var (Fin.last 5).castSucc.castSucc.castSucc.castSucc
  let tu_s : L2Term 10 := .var (Fin.last 6).castSucc.castSucc.castSucc
  let tt2 : L2Term 10 := .var (Fin.last 7).castSucc.castSucc
  let tu_n : L2Term 10 := .var (Fin.last 8).castSucc
  let tn : L2Term 10 := .var (Fin.last 9)
  let tK : L2Term 10 := .add (.add tu_z tu_s) .one
  let tB : L2Term 10 := .exp2 (.mul tK (.add tn .one))
  let tc : L2Term 11 := .var (Fin.last 10)
  let hMin : L2Formula 11 0 :=
    .and (natRecTraceFormula tu_z.lift tu_s.lift tL.lift tn.lift tc)
      (L2Formula.bdAllLt tc (.not (natRecTraceFormula tu_z.lift.lift tu_s.lift.lift tL.lift.lift
        tn.lift.lift (.var (Fin.last 11)))))
  let hHit : L2Formula 10 0 := L2Formula.bdExLt tB (.and hMin
    (L2Formula.bdExLe tc
      (.and (seqAtEqFormula tK.lift.lift tc.lift tn.lift.lift (.var (Fin.last 11)))
        (.eq (.add (.var (Fin.last 11)) .one) ty10.lift.lift))))
  let hMiss : L2Formula 10 0 :=
    .and (.not (L2Formula.bdExLt tB
        (natRecTraceFormula tu_z.lift tu_s.lift tL.lift tn.lift tc)))
      (.eq ty10 .zero)
  let hZero : L2Formula 2 0 := .and (mUnpair1EqFormula tp .zero) (.eq ty .zero)
  let hPos : L2Formula 2 0 :=
    .and (mUnpair1EqFormula tp .zero).not
      (L2Formula.bdExLe tp (L2Formula.bdExLe tp.lift (L2Formula.bdExLe tp.lift.lift
        (L2Formula.bdExLe tp.lift.lift.lift (L2Formula.bdExLe tp.lift.lift.lift.lift
          (L2Formula.bdExLe tp.lift.lift.lift.lift.lift
            (L2Formula.bdExLe tp.lift.lift.lift.lift.lift.lift
              (L2Formula.bdExLe tp.lift.lift.lift.lift.lift.lift.lift
                (.and (mUnpair1EqFormula tp10 tL) (.and (mUnpair2EqFormula tp10 tts)
                  (.and (mUnpair1EqFormula tts tu_z) (.and (mUnpair2EqFormula tts tt1)
                    (.and (mUnpair1EqFormula tt1 tu_s) (.and (mUnpair2EqFormula tt1 tt2)
                      (.and (mUnpair1EqFormula tt2 tu_n) (.and (prefAtEqFormula tu_n .zero tn)
                        (.or hHit hMiss)))))))))))))))))
  let φ : L2Formula 2 0 := .or hZero hPos
  have hMinS : hMin.IsSigma0 :=
    .and (isSigma0_natRecTraceFormula _ _ _ _ _)
      (.bdAllLt _ (.not (isSigma0_natRecTraceFormula _ _ _ _ _)))
  have hφ : φ.IsSigma0 :=
    .or (.and (isSigma0_mUnpair1EqFormula _ _) (.eq _ _))
      (.and (isSigma0_mUnpair1EqFormula _ _).not (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _
        (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.and (isSigma0_mUnpair1EqFormula _ _)
          (.and (isSigma0_mUnpair2EqFormula _ _) (.and (isSigma0_mUnpair1EqFormula _ _)
            (.and (isSigma0_mUnpair2EqFormula _ _) (.and (isSigma0_mUnpair1EqFormula _ _)
              (.and (isSigma0_mUnpair2EqFormula _ _) (.and (isSigma0_mUnpair1EqFormula _ _)
                (.and (isSigma0_prefAtEqFormula _ _ _) (.or (.bdExLt _ (.and hMinS
                  (.bdExLe _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (.eq _ _)))))
                  (.and (.not (.bdExLt _ (isSigma0_natRecTraceFormula _ _ _ _ _)))
                    (.eq _ _))))))))))))))))))))
  refine hRCA.1.isCodedFun_of_isSigma0 φ hφ Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j)
    natRecAssoc fun p y ↦ ?_
  simp only [φ, hZero, hPos, hHit, hMiss, hMin, tp, ty, tp10, ty10, tL, tts, tu_z, tt1, tu_s,
    tt2, tu_n, tn, tK, tB, tc, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_not,
    holds_mUnpair1EqFormula_iff hI0, L2Formula.holds_eq, L2Formula.holds_bdExLe,
    holds_mUnpair2EqFormula_iff hI0, holds_prefAtEqFormula_iff hI0, L2Formula.holds_bdExLt,
    holds_natRecTraceFormula_iff hI0, L2Formula.holds_bdAllLt, holds_seqAtEqFormula_iff hI0,
    L2Term.eval_lift, L2Term.eval_var, L2Term.eval_zero, L2Term.eval_add, L2Term.eval_one,
    L2Term.eval_exp2, L2Term.eval_mul, Fin.snoc_last, Fin.snoc_castSucc]
  rw [natRecAssoc_def]
  classical
  have hex_iff : ∀ u_z u_s L n : M₀,
      (∃ c < exp2 ((u_z + u_s + 1) * (n + 1)), MinNatRecTrace u_z u_s L n c) ↔
      ∃ c < exp2 ((u_z + u_s + 1) * (n + 1)), IsNatRecTrace u_z u_s L n c := by
    intro u_z u_s L n
    refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, h.1⟩, fun ⟨c₀, hc₀, htr⟩ ↦ ?_⟩
    let ψ : L2Formula 5 0 := natRecTraceFormula
      (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc)
      (.var (Fin.last 1).castSucc.castSucc.castSucc) (.var (Fin.last 2).castSucc.castSucc)
      (.var (Fin.last 3).castSucc) (.var (Fin.last 4))
    have hψ : ψ.IsSigma0 := isSigma0_natRecTraceFormula _ _ _ _ _
    have hψ_iff : ∀ c : M₀, ψ.Holds (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0
        u_z) u_s) L) n) c) Fin.elim0 ↔ IsNatRecTrace u_z u_s L n c := fun c ↦ by
      simp only [ψ, holds_natRecTraceFormula_iff hI0, L2Term.eval_var, Fin.snoc_last,
        Fin.snoc_castSucc]
    obtain ⟨c, hc, hmin⟩ := exists_least_sigma0 hI0 ψ hψ
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 u_z) u_s) L) n) Fin.elim0
      (fun j ↦ Fin.elim0 j) ⟨c₀, (hψ_iff c₀).mpr htr⟩
    have hc_le : c ≤ c₀ := not_lt.mp fun hlt ↦ hmin c₀ hlt ((hψ_iff c₀).mpr htr)
    exact ⟨c, lt_of_le_of_lt hc_le hc₀, (hψ_iff c).mp hc,
      fun c' hc' ↦ (hψ_iff c').not.mp (hmin c' hc')⟩
  constructor
  · rintro (⟨h0, rfl⟩ | ⟨hne, L, _, ts, _, u_z, _, t1, _, u_s, _, t2, _, u_n, _, n, _,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (⟨c, hc, hmin, v, _, rfl, rfl⟩ | ⟨hnone, rfl⟩)⟩)
    · simp [h0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      have hex : ∃ c' < exp2 ((mUnpair1 (mUnpair2 p) + mUnpair1 (mUnpair2 (mUnpair2 p)) + 1) *
          (prefAt (mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 p)))) 0 + 1)),
          MinNatRecTrace (mUnpair1 (mUnpair2 p)) (mUnpair1 (mUnpair2 (mUnpair2 p))) (mUnpair1 p)
            (prefAt (mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 p)))) 0) c' := ⟨c, hc, hmin⟩
      rw [dite_eq_left hex, minNatRecTrace_unique hmin (Classical.choose_spec hex).2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      have hno : ¬ ∃ c' < exp2 ((mUnpair1 (mUnpair2 p) + mUnpair1 (mUnpair2 (mUnpair2 p)) + 1) *
          (prefAt (mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 p)))) 0 + 1)),
          MinNatRecTrace (mUnpair1 (mUnpair2 p)) (mUnpair1 (mUnpair2 (mUnpair2 p))) (mUnpair1 p)
            (prefAt (mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 p)))) 0) c' :=
        fun ⟨c, hc, hmin⟩ ↦ hnone ⟨c, hc, hmin.1⟩
      rw [dite_eq_right hno]
  · intro hy; split_ifs at hy with h0
    · exact Or.inl ⟨h0, hy.symm⟩
    · have hL : mUnpair1 p ≤ p := (le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 p)
      have hts : mUnpair2 p ≤ p := (le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 p)
      have huz : mUnpair1 (mUnpair2 p) ≤ p := le_trans ((le_mPair_left hI0 _ _).trans_eq
        (mPair_mUnpair hI0 _)) hts
      have ht1 : mUnpair2 (mUnpair2 p) ≤ p := le_trans ((le_mPair_right hI0 _ _).trans_eq
        (mPair_mUnpair hI0 _)) hts
      have hus : mUnpair1 (mUnpair2 (mUnpair2 p)) ≤ p := le_trans
        ((le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 _)) ht1
      have ht2 : mUnpair2 (mUnpair2 (mUnpair2 p)) ≤ p := le_trans
        ((le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 _)) ht1
      have hun : mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 p))) ≤ p := le_trans
        ((le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 _)) ht2
      have hn : prefAt (mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 p)))) 0 ≤ p :=
        le_trans (seqAt_le (hI0 := hI0) _ _ _) (le_trans ((le_mPair_right hI0 _ _).trans_eq
          (mPair_mUnpair hI0 _)) hun)
      refine Or.inr ⟨h0, _, hL, _, hts, _, huz, _, ht1, _, hus, _, ht2, _, hun, _, hn,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      by_cases hex : ∃ c < exp2 ((mUnpair1 (mUnpair2 p) + mUnpair1 (mUnpair2 (mUnpair2 p)) + 1) *
          (prefAt (mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 p)))) 0 + 1)),
          MinNatRecTrace (mUnpair1 (mUnpair2 p)) (mUnpair1 (mUnpair2 (mUnpair2 p))) (mUnpair1 p)
            (prefAt (mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 p)))) 0) c
      · rw [dite_eq_left hex] at hy
        obtain ⟨hc, hmin⟩ := Classical.choose_spec hex
        exact Or.inl ⟨_, hc, hmin, _, seqAt_le (hI0 := hI0) _ _ _, rfl, hy⟩
      · rw [dite_eq_right hex] at hy
        exact Or.inr ⟨(hex_iff _ _ _ _).not.mp hex, hy.symm⟩

private theorem natRecAssoc_eval_eq (hRCA : ModelsRCA0 M₀ 𝒮) {z : M₀}
    {s : ObjRep M₀ (.base ⇒ .base ⇒ .base)}
    (hs : AssocRel hRCA (.base ⇒ .base ⇒ .base) s s) {K₀ c₀ N L n : M₀}
    (h0 : seqAt K₀ c₀ 0 = z)
    (htr : ∀ i < N, seqAt K₀ c₀ (i + 1) = stepFun s (mPair i (seqAt K₀ c₀ i)))
    (hnN : n ≤ N) (hL : 0 < L)
    (hpos : 0 < natRecAssoc (packCall L
      ![prefCode (fun _ ↦ z) L, prefCode (s : M₀ → M₀) L, prefCode (fun _ ↦ n) L])) :
    natRecAssoc (packCall L
      ![prefCode (fun _ ↦ z) L, prefCode (s : M₀ → M₀) L, prefCode (fun _ ↦ n) L]) =
      seqAt K₀ c₀ n + 1 := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let uz := prefCode (fun _ ↦ z) L
  let us := prefCode (s : M₀ → M₀) L
  let K := uz + us + 1
  rw [natRecAssoc_def, packCall_def, tupleCode_three, mUnpair1_mPair hI0] at hpos ⊢
  classical
  have hne : L ≠ 0 := ne_of_gt hL
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hpos ⊢
  dsimp only at hpos ⊢
  rw [mUnpair2_mPair hI0, mUnpair1_mPair hI0, mUnpair2_mPair hI0,
    mUnpair1_mPair hI0, mUnpair2_mPair hI0, mUnpair1_mPair hI0,
    prefAt_prefCode hRCA (isCodedFun_const hRCA.1 n) hL] at hpos ⊢
  by_cases hex : ∃ c < exp2 (K * (n + 1)), MinNatRecTrace uz us L n c
  · rw [dite_eq_left hex]
    let c := Classical.choose hex
    have hrec : IsNatRecTrace uz us L n c := (Classical.choose_spec hex).2.1
    let v0 : Fin 5 → M₀ :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K₀) c₀) K) c) n
    let tK₀ : L2Term 6 := .var (Fin.last 0).castSucc.castSucc.castSucc.castSucc.castSucc
    let tc₀ : L2Term 6 := .var (Fin.last 1).castSucc.castSucc.castSucc.castSucc
    let tK : L2Term 6 := .var (Fin.last 2).castSucc.castSucc.castSucc
    let tc : L2Term 6 := .var (Fin.last 3).castSucc.castSucc
    let tn : L2Term 6 := .var (Fin.last 4).castSucc
    let ti : L2Term 6 := .var (Fin.last 5)
    let tv : L2Term 7 := .var (Fin.last 6)
    let φ : L2Formula 6 0 := .imp (.le ti tn) (L2Formula.bdExLe tc
      (.and (seqAtEqFormula tK.lift tc.lift ti.lift tv)
        (seqAtEqFormula tK₀.lift tc₀.lift ti.lift tv)))
    have hφ : φ.IsSigma0 := .imp (.le _ _) (.bdExLe _
      (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _)))
    have hev : ∀ i : M₀, φ.Holds (Fin.snoc v0 i) Fin.elim0 ↔
        (i ≤ n → seqAt K c i = seqAt K₀ c₀ i) := by
      intro i
      simp only [φ, v0, tK₀, tc₀, tK, tc, tn, ti, tv, L2Formula.holds_imp, L2Formula.holds_le,
        L2Formula.holds_bdExLe, L2Formula.holds_and, holds_seqAtEqFormula_iff hI0,
        L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
      refine imp_congr_right fun _ ↦ ⟨fun ⟨v, _, h1, h2⟩ ↦ h1.trans h2.symm, fun h ↦
        ⟨seqAt K c i, seqAt_le (hI0 := hI0) _ _ _, rfl, h.symm⟩⟩
    have hbase : φ.Holds (Fin.snoc v0 0) Fin.elim0 := (hev 0).mpr fun _ ↦ by
      have hcz : seqAt K c 0 = prefAt uz 0 := hrec.2.1
      rw [hcz, prefAt_prefCode hRCA (isCodedFun_const hRCA.1 z) hL, h0]
    have hstep : ∀ i : M₀, φ.Holds (Fin.snoc v0 i) Fin.elim0 →
        φ.Holds (Fin.snoc v0 (i + 1)) Fin.elim0 := fun i hi ↦ (hev (i + 1)).mpr fun hi1 ↦ by
      have hin : i < n := ExpArith.add_one_le_iff.mp hi1
      have hih : seqAt K c i = seqAt K₀ c₀ i := (hev i).mp hi (le_of_lt hin)
      obtain ⟨q, hqL, L', _, u0, _, u1, _, hq, hu0, hu1, hpre⟩ := hrec.2.2 i hin
      have hsq : prefAt us q = (s : M₀ → M₀) q := prefAt_prefCode hRCA hs.isCodedFun.1 hqL
      have heu0 : u0 = prefCode (fun _ ↦ i) L' := (prefCode_eq_of_isPrefCode hI0 hu0).symm
      have heu1 : u1 = prefCode (fun _ ↦ seqAt K₀ c₀ i) L' :=
        (hih ▸ prefCode_eq_of_isPrefCode hI0 hu1).symm
      have hcon : Fin.cons u0 ![u1] = ![u0, u1] := by ext j; fin_cases j <;> rfl
      let iRep : ObjRep M₀ .base := i
      let vVal : M₀ := seqAt K₀ c₀ i
      let vRep : ObjRep M₀ .base := vVal
      have hEqApp : @appRep M₀ _ .base (.base ⇒ .base) s iRep
          (packCall L' ![prefCode (fun _ ↦ seqAt K₀ c₀ i) L']) = seqAt K c (i + 1) + 1 := by
        rw [appRep_arrow_apply hI0 s iRep L' ![prefCode (fun _ ↦ seqAt K₀ c₀ i) L'],
          streamRep_base_eq iRep i rfl]
        change (s : M₀ → M₀) (packCall L' (Fin.cons (prefCode (fun _ ↦ i) L')
          ![prefCode (fun _ ↦ seqAt K₀ c₀ i) L'])) = _
        rw [← heu0, ← heu1, hcon, hq, ← hsq, hpre]
      have hu_val : HasUniqueAssocVal (@appRep M₀ _ .base (.base ⇒ .base) s iRep)
          (fun _ ↦ seqAt K₀ c₀ i) := by
        have hu0 := ((hs.2.2 iRep iRep rfl).2.2 vRep vRep rfl).1
        rwa [streamRep_base_eq vRep (seqAt K₀ c₀ i) rfl] at hu0
      have hspos : 0 < @appRep M₀ _ .base (.base ⇒ .base) s iRep
          (packCall L' ![prefCode (fun _ ↦ seqAt K₀ c₀ i) L']) := by
        rw [hEqApp]; exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)
      have hev_s : evalAssocBase (@appRep M₀ _ .base (.base ⇒ .base) s iRep)
          (fun _ ↦ seqAt K₀ c₀ i) + 1 = seqAt K c (i + 1) + 1 :=
        (evalAssocBase_eq_of_pos hu_val hspos).trans hEqApp
      have hst : stepFun s (mPair i (seqAt K₀ c₀ i)) = seqAt K₀ c₀ (i + 1) :=
        (htr i (lt_of_lt_of_le hin hnN)).symm
      rw [stepFun_mPair hI0] at hst
      change evalAssocBase (@appRep M₀ _ .base (.base ⇒ .base) s iRep)
        (fun _ ↦ seqAt K₀ c₀ i) = seqAt K₀ c₀ (i + 1) at hst
      rw [hst] at hev_s
      exact (add_right_cancel' hev_s).symm
    have heq := (hev n).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j) hbase hstep n) le_rfl
    exact congrArg (· + 1) heq
  · rw [dite_eq_right hex] at hpos
    exact absurd hpos (lt_irrefl 0)

private theorem exists_natRecTrace_pos (hRCA : ModelsRCA0 M₀ 𝒮) {z : M₀}
    {s : ObjRep M₀ (.base ⇒ .base ⇒ .base)}
    (hs : AssocRel hRCA (.base ⇒ .base ⇒ .base) s s) {K₀ c₀ n : M₀}
    (h0 : seqAt K₀ c₀ 0 = z)
    (htr : ∀ i < n, seqAt K₀ c₀ (i + 1) = stepFun s (mPair i (seqAt K₀ c₀ i))) :
    ∃ L : M₀, 0 < natRecAssoc (packCall L
      ![prefCode (fun _ ↦ z) L, prefCode (s : M₀ → M₀) L, prefCode (fun _ ↦ n) L]) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  let tK₀ : L2Term 4 := .var (Fin.last 0).castSucc.castSucc.castSucc
  let tc₀ : L2Term 4 := .var (Fin.last 1).castSucc.castSucc
  let ti : L2Term 4 := .var (Fin.last 2).castSucc
  let tw : L2Term 4 := .var (Fin.last 3)
  let tq : L2Term 10 := .var (Fin.last 4).castSucc.castSucc.castSucc.castSucc.castSucc
  let tsv : L2Term 10 := .var (Fin.last 5).castSucc.castSucc.castSucc.castSucc
  let tv : L2Term 10 := .var (Fin.last 6).castSucc.castSucc.castSucc
  let tL' : L2Term 10 := .var (Fin.last 7).castSucc.castSucc
  let tu0 : L2Term 10 := .var (Fin.last 8).castSucc
  let tu1 : L2Term 10 := .var (Fin.last 9)
  let θ : L2Formula 4 1 :=
    L2Formula.bdExLe tw (L2Formula.bdExLe tw.lift (L2Formula.bdExLe tc₀.lift.lift
      (L2Formula.bdExLe (.var (Fin.last 4).castSucc.castSucc)
        (L2Formula.bdExLe (.var (Fin.last 4).castSucc.castSucc.castSucc)
          (L2Formula.bdExLe (.var (Fin.last 4).castSucc.castSucc.castSucc.castSucc)
            (.and (mPairEqFormula tq tsv tw.lift.lift.lift.lift.lift.lift)
              (.and (seqAtEqFormula tK₀.lift.lift.lift.lift.lift.lift
                  tc₀.lift.lift.lift.lift.lift.lift ti.lift.lift.lift.lift.lift.lift tv)
                (.and (packCallEqFormula tL' ![tu0, tu1] tq)
                  (.and (isConstPrefCodeFormula ti.lift.lift.lift.lift.lift.lift tL' tu0)
                    (.and (isConstPrefCodeFormula tv tL' tu1)
                      (.and (mPairMemFormula 0 tq tsv) (.lt .zero tsv))))))))))))
  have hθ : θ.IsSigma0 :=
    .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _
      (.and (isSigma0_mPairEqFormula _ _ _) (.and (isSigma0_seqAtEqFormula _ _ _ _)
        (.and (isSigma0_packCallEqFormula _ _ _) (.and (isSigma0_isConstPrefCodeFormula _ _ _)
          (.and (isSigma0_isConstPrefCodeFormula _ _ _)
            (.and (isSigma0_mPairMemFormula _ _ _) (.lt _ _))))))))))))
  let sFun : M₀ → M₀ := s
  have hθ_iff : ∀ i w : M₀,
      θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K₀) c₀) i) w)
        ![funGraph sFun] ↔
      ∃ q sv v L' u0 u1 : M₀, w = mPair q sv ∧ seqAt K₀ c₀ i = v ∧
        packCall L' ![u0, u1] = q ∧ IsPrefCode (fun _ ↦ i) L' u0 ∧
        IsPrefCode (fun _ ↦ v) L' u1 ∧ sFun q = sv ∧ 0 < sv := by
    intro i w
    simp only [θ, tK₀, tc₀, ti, tw, tq, tsv, tv, tL', tu0, tu1, L2Formula.holds_bdExLe,
      L2Formula.holds_and, holds_mPairEqFormula_iff hI0, holds_seqAtEqFormula_iff hI0,
      holds_packCallEqFormula_iff hI0, holds_isConstPrefCodeFormula_iff hI0,
      holds_mPairMemFormula_iff hI0, L2Formula.holds_lt, L2Term.eval_lift, L2Term.eval_var,
      L2Term.eval_zero, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero,
      mem_funGraph_mPair_iff hI0]
    have hpack : ∀ q sv v L' u0 u1 : M₀,
        (fun j : Fin 2 ↦ (![(L2Term.var (Fin.last 8).castSucc : L2Term 10),
            .var (Fin.last 9)] j).eval
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc Fin.elim0 K₀) c₀) i) w) q) sv) v) L') u0) u1)) = ![u0, u1] :=
      fun _ _ _ _ _ _ ↦ by ext j; fin_cases j <;> rfl
    simp only [hpack]
    constructor
    · rintro ⟨q, _, sv, _, v, _, L', _, u0, _, u1, _, hw, hv, hq, hu0, hu1, hsv, hpos⟩
      exact ⟨q, sv, v, L', u0, u1, hw.symm, hv, hq, hu0, hu1, hsv, hpos⟩
    · rintro ⟨q, sv, v, L', u0, u1, hw, hv, hq, hu0, hu1, hsv, hpos⟩
      exact ⟨q, hw ▸ le_mPair_left hI0 _ _, sv, hw ▸ le_mPair_right hI0 _ _,
        v, hv ▸ seqAt_le (hI0 := hI0) _ _ _, L', hq ▸ le_packCall_left hI0 L' ![u0, u1],
        u0, hq ▸ arg_le_packCall hI0 L' ![u0, u1] 0,
        u1, hq ▸ arg_le_packCall hI0 L' ![u0, u1] 1, hw.symm, hv, hq, hu0, hu1, hsv, hpos⟩
  have hS : ∀ j : Fin 1, (![funGraph sFun] : Fin 1 → Set M₀) j ∈ 𝒮 :=
    fun j ↦ by fin_cases j; exact hs.isCodedFun.1
  have hall : ∀ i < n,
      ∃ w : M₀, θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K₀) c₀) i) w)
        ![funGraph sFun] := by
    intro i _
    let iRep : ObjRep M₀ .base := i
    let vVal : M₀ := seqAt K₀ c₀ i
    let vRep : ObjRep M₀ .base := vVal
    obtain ⟨L', hL'⟩ := ((hs.2.2 iRep iRep rfl).2.2 vRep vRep rfl).1.1
    let u0 := prefCode (fun _ ↦ i) L'; let u1 := prefCode (fun _ ↦ vVal) L'
    let q := packCall L' ![u0, u1]
    have hL's : 0 < sFun q := by
      have hcon : Fin.cons u0 ![u1] = ![u0, u1] := by ext j; fin_cases j <;> rfl
      have hL'' : 0 < (@appRep M₀ _ .base (.base ⇒ .base) s iRep)
          (packCall L' ![prefCode (streamRep (σ := .base) vRep) L']) := hL'
      rw [appRep_arrow_apply hI0 s iRep L' ![prefCode (streamRep (σ := .base) vRep) L'],
        streamRep_base_eq iRep i rfl, streamRep_base_eq vRep vVal rfl, hcon] at hL''
      exact hL''
    exact ⟨mPair q (sFun q), (hθ_iff i _).mpr ⟨q, sFun q, vVal, L',
      u0, u1, rfl, rfl, rfl, prefCode_spec hRCA (isCodedFun_const hRCA.1 _) L',
      prefCode_spec hRCA (isCodedFun_const hRCA.1 _) L', rfl, hL's⟩⟩
  obtain ⟨W, hW⟩ := ModelsISigma.modelsBSigma_one hI0 hRCA.2 θ
    (L2Formula.IsSigma.of_isSigma0 hθ) (Fin.snoc (Fin.snoc Fin.elim0 K₀) c₀)
    ![funGraph sFun] hS n hall
  let L := W + 1
  have hL : 0 < L := lt_of_le_of_lt zero_le (ExpArith.lt_add_one W)
  let uz := prefCode (fun _ ↦ z) L; let us := prefCode sFun L; let K := uz + us + 1
  have hmem_step : ∀ i < n, ∃ q < L, ∃ sv v L' u0 u1 : M₀,
      seqAt K₀ c₀ i = v ∧ packCall L' ![u0, u1] = q ∧
      IsPrefCode (fun _ ↦ i) L' u0 ∧ IsPrefCode (fun _ ↦ v) L' u1 ∧
      sFun q = sv ∧ 0 < sv ∧ prefAt us q = sv ∧ seqAt K₀ c₀ (i + 1) + 1 = sv := by
    intro i hi
    obtain ⟨w, hwW, hw⟩ := hW i hi
    obtain ⟨q, sv, v, L', u0, u1, rfl, hv, hq, hu0, hu1, hsv, hpos⟩ := (hθ_iff i w).mp hw
    have hqL : q < L := lt_of_le_of_lt (le_trans (le_mPair_left hI0 _ _) hwW.le)
      (ExpArith.lt_add_one W)
    have hpu : prefAt us q = sv := hsv ▸ prefAt_prefCode hRCA hs.isCodedFun.1 hqL
    have heu0 : u0 = prefCode (fun _ ↦ i) L' := (prefCode_eq_of_isPrefCode hI0 hu0).symm
    have heu1 : u1 = prefCode (fun _ ↦ v) L' := (prefCode_eq_of_isPrefCode hI0 hu1).symm
    have hcon : Fin.cons u0 ![u1] = ![u0, u1] := by ext j; fin_cases j <;> rfl
    let iRep : ObjRep M₀ .base := i
    let vRep : ObjRep M₀ .base := v
    have hEqApp : @appRep M₀ _ .base (.base ⇒ .base) s iRep
        (packCall L' ![prefCode (fun _ ↦ v) L']) = sv := by
      rw [appRep_arrow_apply hI0 s iRep L' ![prefCode (fun _ ↦ v) L'],
        streamRep_base_eq iRep i rfl]
      change sFun (packCall L' (Fin.cons (prefCode (fun _ ↦ i) L')
        ![prefCode (fun _ ↦ v) L'])) = _
      rw [← heu0, ← heu1, hcon, hq, hsv]
    have hpos' : 0 < @appRep M₀ _ .base (.base ⇒ .base) s iRep
        (packCall L' ![prefCode (fun _ ↦ v) L']) := by
      rw [hEqApp]; exact hpos
    have hu_val : HasUniqueAssocVal (@appRep M₀ _ .base (.base ⇒ .base) s iRep) (fun _ ↦ v) := by
      have hu0 := ((hs.2.2 iRep iRep rfl).2.2 vRep vRep rfl).1
      rwa [streamRep_base_eq vRep v rfl] at hu0
    have hev_s : evalAssocBase (@appRep M₀ _ .base (.base ⇒ .base) s iRep) (fun _ ↦ v) + 1 =
        sv :=
      (evalAssocBase_eq_of_pos hu_val hpos').trans hEqApp
    have hnxt : seqAt K₀ c₀ (i + 1) + 1 = sv := by
      rw [htr i hi, stepFun_mPair hI0, hv]
      exact hev_s
    exact ⟨q, hqL, sv, v, L', u0, u1, hv, hq, hu0, hu1, hsv, hpos, hpu, hnxt⟩
  have hlt_K : ∀ i < n, seqAt K₀ c₀ (i + 1) < exp2 K := fun i hi ↦ by
    obtain ⟨q, _, sv, _, _, _, _, _, _, _, _, _, _, hpu, hnxt⟩ := hmem_step i hi
    have h1 : sv ≤ us := le_trans (hpu ▸ seqAt_le (hI0 := hI0) _ _ _)
      ((le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 us))
    have h2 : seqAt K₀ c₀ (i + 1) < us := lt_of_lt_of_le (hnxt ▸ ExpArith.lt_add_one _) h1
    exact lt_trans h2 (lt_of_le_of_lt (le_trans le_add_self le_self_add) (lt_exp2 K))
  have hinit : z < exp2 K := by
    have hz1 : z ≤ uz := by
      rw [← prefAt_prefCode hRCA (isCodedFun_const hRCA.1 z) hL]
      exact le_trans (seqAt_le (hI0 := hI0) _ _ _)
        ((le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 uz))
    exact lt_of_le_of_lt (le_trans hz1 (le_trans le_self_add le_self_add)) (lt_exp2 K)
  let stepF : L2Formula 5 0 :=
    seqAtEqFormula (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc)
      (.var (Fin.last 1).castSucc.castSucc.castSucc)
      (.add (.var (Fin.last 2).castSucc.castSucc) .one) (.var (Fin.last 4))
  have hstepF : stepF.IsSigma0 := isSigma0_seqAtEqFormula _ _ _ _
  obtain ⟨c, hcB, hc0, hct⟩ := ModelsISigma.exists_bounded_primRec hI0 stepF hstepF
    (Fin.snoc (Fin.snoc Fin.elim0 K₀) c₀) Fin.elim0 (fun j ↦ Fin.elim0 j) K z n hinit
    fun i hi _ _ ↦ ⟨seqAt K₀ c₀ (i + 1), hlt_K i hi, by
      simp only [stepF, holds_seqAtEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_add,
        L2Term.eval_one, Fin.snoc_last, Fin.snoc_castSucc]⟩
  have hceq : ∀ i ≤ n, seqAt K c i = seqAt K₀ c₀ i := fun i hi ↦ by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ i) with h0' | hpos
    · rw [← h0', hc0, h0]
    · obtain ⟨j, hj⟩ := exists_add_of_le
        (show 1 ≤ i by simpa using ExpArith.add_one_le_iff.mpr hpos)
      rw [hj, add_comm] at hi ⊢
      have hjn : j < n := ExpArith.add_one_le_iff.mp hi
      have hst := hct j hjn
      simp only [stepF, holds_seqAtEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_add,
        L2Term.eval_one, Fin.snoc_last, Fin.snoc_castSucc] at hst
      exact hst.symm
  have htr_rec : IsNatRecTrace uz us L n c := by
    refine ⟨hcB, ?_, fun i hi ↦ ?_⟩
    · rw [hc0, prefAt_prefCode hRCA (isCodedFun_const hRCA.1 z) hL]
    · obtain ⟨q, hqL, sv, v, L', u0, u1, hv, hq, hu0, hu1, _, _, hpu, hnxt⟩ := hmem_step i hi
      have hL'q : L' ≤ q := hq ▸ le_packCall_left hI0 L' ![u0, u1]
      have hu0q : u0 ≤ q := hq ▸ arg_le_packCall hI0 L' ![u0, u1] 0
      have hu1q : u1 ≤ q := hq ▸ arg_le_packCall hI0 L' ![u0, u1] 1
      rw [hceq i (le_of_lt hi), hceq (i + 1) (ExpArith.add_one_le_iff.mpr hi)]
      exact ⟨q, hqL, L', hL'q, u0, hu0q, u1, hu1q, hq, hu0, hv ▸ hu1, hpu.trans hnxt.symm⟩
  have hpos_val : 0 < natRecAssoc (packCall L ![uz, us, prefCode (fun _ ↦ n) L]) := by
    rw [natRecAssoc_def, packCall_def, tupleCode_three, mUnpair1_mPair hI0]
    classical
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hL))]
    dsimp only
    rw [mUnpair2_mPair hI0, mUnpair1_mPair hI0, mUnpair2_mPair hI0, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, mUnpair1_mPair hI0,
      prefAt_prefCode hRCA (isCodedFun_const hRCA.1 n) hL]
    let ψ : L2Formula 5 0 := natRecTraceFormula
      (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc)
      (.var (Fin.last 1).castSucc.castSucc.castSucc) (.var (Fin.last 2).castSucc.castSucc)
      (.var (Fin.last 3).castSucc) (.var (Fin.last 4))
    have hψ : ψ.IsSigma0 := isSigma0_natRecTraceFormula _ _ _ _ _
    have hψ_iff : ∀ c' : M₀, ψ.Holds (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0
        uz) us) L) n) c') Fin.elim0 ↔ IsNatRecTrace uz us L n c' := fun c' ↦ by
      simp only [ψ, holds_natRecTraceFormula_iff hI0, L2Term.eval_var, Fin.snoc_last,
        Fin.snoc_castSucc]
    obtain ⟨c', hc', hmin⟩ := exists_least_sigma0 hI0 ψ hψ
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 uz) us) L) n) Fin.elim0
      (fun j ↦ Fin.elim0 j) ⟨c, (hψ_iff c).mpr htr_rec⟩
    have hc'_le : c' ≤ c := not_lt.mp fun hlt ↦ hmin c hlt ((hψ_iff c).mpr htr_rec)
    have hex : ∃ c'' < exp2 (K * (n + 1)), MinNatRecTrace uz us L n c'' :=
      ⟨c', lt_of_le_of_lt hc'_le hcB, (hψ_iff c').mp hc',
        fun c'' hc'' ↦ (hψ_iff c'').not.mp (hmin c'' hc'')⟩
    rw [dite_eq_left hex]
    exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)
  exact ⟨L, hpos_val⟩

/-- The primitive-recursion associate `natRecAssoc` is self-related at type
`0 ⇒ (0 ⇒ 0 ⇒ 0) ⇒ 0 ⇒ 0`. -/
theorem assocRel_natRecAssoc (hRCA : ModelsRCA0 M₀ 𝒮) :
    AssocRel hRCA (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base)
      (natRecAssoc (M₀ := M₀)) (natRecAssoc (M₀ := M₀)) := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  have hcod := isCodedFun_natRecAssoc hRCA
  let nr : ObjRep M₀ (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base) := natRecAssoc
  refine assocRel_of_penultApp (f₁ := nr) (f₂ := nr) hcod hcod fun xs₁ xs₂ ⟨hz, hs, hn, _⟩ ↦ ?_
  rcases xs₁ with ⟨z₀, s₁, n₀, ⟨⟩⟩; rcases xs₂ with ⟨z₀', s₂, n₀', ⟨⟩⟩
  have hze : (z₀ : M₀) = z₀' := hz; have hne : (n₀ : M₀) = n₀' := hn
  subst hze; subst hne
  let z : M₀ := z₀; let n : M₀ := n₀
  have hs1 : AssocRel hRCA (.base ⇒ .base ⇒ .base) s₁ s₁ := hs.trans hs.symm
  have hs2 : AssocRel hRCA (.base ⇒ .base ⇒ .base) s₂ s₂ := hs.symm.trans hs
  have hc1 : IsCodedFun M₀ 𝒮 (fun p ↦ stepFun s₁ (mPair (mUnpair1 p) (mUnpair2 p))) := by
    have hst := isCodedFun_stepFun hRCA hs1
    rwa [show (fun p : M₀ ↦ stepFun s₁ (mPair (mUnpair1 p) (mUnpair2 p))) = stepFun s₁ from
      funext fun p ↦ congrArg (stepFun s₁) (mPair_mUnpair hI0 p)]
  have hc2 : IsCodedFun M₀ 𝒮 (fun p ↦ stepFun s₂ (mPair (mUnpair1 p) (mUnpair2 p))) := by
    have hst := isCodedFun_stepFun hRCA hs2
    rwa [show (fun p : M₀ ↦ stepFun s₂ (mPair (mUnpair1 p) (mUnpair2 p))) = stepFun s₂ from
      funext fun p ↦ congrArg (stepFun s₂) (mPair_mUnpair hI0 p)]
  obtain ⟨K₁, c₁, _, h01, htr1⟩ :=
    ModelsRCA0.exists_primRec_trace hRCA (fun i v ↦ stepFun s₁ (mPair i v)) hc1 z n
  obtain ⟨K₂, c₂, _, h02, htr2⟩ :=
    ModelsRCA0.exists_primRec_trace hRCA (fun i v ↦ stepFun s₂ (mPair i v)) hc2 z n
  have hstep_eq : ∀ i v : M₀, stepFun s₁ (mPair i v) = stepFun s₂ (mPair i v) := fun i v ↦ by
    rw [stepFun_mPair hI0, stepFun_mPair hI0]
    let iRep : ObjRep M₀ .base := i
    let vRep : ObjRep M₀ .base := v
    exact ((hs.2.2 iRep iRep rfl).2.2 vRep vRep rfl).2.2
  have hagree : seqAt K₁ c₁ n = seqAt K₂ c₂ n := by
    let v0 : Fin 5 → M₀ :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K₁) c₁) K₂) c₂) n
    let tK1 : L2Term 6 := .var (Fin.last 0).castSucc.castSucc.castSucc.castSucc.castSucc
    let tc1 : L2Term 6 := .var (Fin.last 1).castSucc.castSucc.castSucc.castSucc
    let tK2 : L2Term 6 := .var (Fin.last 2).castSucc.castSucc.castSucc
    let tc2 : L2Term 6 := .var (Fin.last 3).castSucc.castSucc
    let tn : L2Term 6 := .var (Fin.last 4).castSucc
    let ti : L2Term 6 := .var (Fin.last 5)
    let tv : L2Term 7 := .var (Fin.last 6)
    let φ : L2Formula 6 0 := .imp (.le ti tn) (L2Formula.bdExLe tc1
      (.and (seqAtEqFormula tK1.lift tc1.lift ti.lift tv)
        (seqAtEqFormula tK2.lift tc2.lift ti.lift tv)))
    have hφ : φ.IsSigma0 := .imp (.le _ _)
      (.bdExLe _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _)))
    have hv0_eval : ∀ i : M₀,
        tK1.eval (Fin.snoc v0 i) = K₁ ∧ tc1.eval (Fin.snoc v0 i) = c₁ ∧
        tK2.eval (Fin.snoc v0 i) = K₂ ∧ tc2.eval (Fin.snoc v0 i) = c₂ ∧
        tn.eval (Fin.snoc v0 i) = n ∧ ti.eval (Fin.snoc v0 i) = i := fun i ↦ by
      simp only [tK1, tc1, tK2, tc2, tn, ti, v0, L2Term.eval_var, Fin.snoc_last,
        Fin.snoc_castSucc, and_self]
    have hev : ∀ i : M₀, φ.Holds (Fin.snoc v0 i) Fin.elim0 ↔
        (i ≤ n → seqAt K₁ c₁ i = seqAt K₂ c₂ i) := by
      intro i
      obtain ⟨hK1, hc1', hK2, hc2', hn', hi'⟩ := hv0_eval i
      simp only [φ, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLe,
        L2Formula.holds_and, holds_seqAtEqFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var,
        tv, Fin.snoc_last, hK1, hc1', hK2, hc2', hn', hi']
      refine imp_congr_right fun _ ↦ ⟨fun ⟨_, _, h1, h2⟩ ↦ h1.trans h2.symm,
        fun h ↦ ⟨seqAt K₁ c₁ i, seqAt_le (hI0 := hI0) _ _ _, rfl, h.symm⟩⟩
    have hbase : φ.Holds (Fin.snoc v0 0) Fin.elim0 := (hev 0).mpr fun _ ↦ h01.trans h02.symm
    have hst : ∀ i : M₀, φ.Holds (Fin.snoc v0 i) Fin.elim0 →
        φ.Holds (Fin.snoc v0 (i + 1)) Fin.elim0 := fun i hi ↦ (hev (i + 1)).mpr fun hi1 ↦ by
      have hin : i < n := ExpArith.add_one_le_iff.mp hi1
      rw [htr1 i hin, htr2 i hin, (hev i).mp hi (le_of_lt hin), hstep_eq]
    exact (hev n).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j) hbase hst n) le_rfl
  let tup1 : ArgTuple M₀ (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base) :=
    (z₀, (s₁, (n₀, PUnit.unit)))
  let tup2 : ArgTuple M₀ (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base) :=
    (z₀, (s₂, (n₀, PUnit.unit)))
  have htu1 : ∀ L : M₀,
      (penultApp nr tup1).1 (packCall L ![prefCode (penultApp nr tup1).2 L]) =
        natRecAssoc (packCall L
          ![prefCode (fun _ ↦ z) L, prefCode (s₁ : M₀ → M₀) L, prefCode (fun _ ↦ n) L]) := by
    intro L
    rw [penultApp_packCall hI0 nr tup1 L]
    change natRecAssoc (packCall L (Fin.cons (prefCode (streamRep (σ := .base) z₀) L)
      (Fin.cons (prefCode (streamRep (σ := .base ⇒ .base ⇒ .base) s₁) L)
        (Fin.cons (prefCode (streamRep (σ := .base) n₀) L) Fin.elim0)))) = _
    have hcon : Fin.cons (prefCode (fun _ ↦ z) L)
        (Fin.cons (prefCode (s₁ : M₀ → M₀) L)
          (Fin.cons (prefCode (fun _ ↦ n) L) Fin.elim0)) =
        ![prefCode (fun _ ↦ z) L, prefCode (s₁ : M₀ → M₀) L, prefCode (fun _ ↦ n) L] := by
      ext i; fin_cases i <;> rfl
    rw [streamRep_base_eq z₀ z rfl, streamRep_arrow_eq s₁ (s₁ : M₀ → M₀) rfl,
      streamRep_base_eq n₀ n rfl, hcon]
  have htu2 : ∀ L : M₀,
      (penultApp nr tup2).1 (packCall L ![prefCode (penultApp nr tup2).2 L]) =
        natRecAssoc (packCall L
          ![prefCode (fun _ ↦ z) L, prefCode (s₂ : M₀ → M₀) L, prefCode (fun _ ↦ n) L]) := by
    intro L
    rw [penultApp_packCall hI0 nr tup2 L]
    change natRecAssoc (packCall L (Fin.cons (prefCode (streamRep (σ := .base) z₀) L)
      (Fin.cons (prefCode (streamRep (σ := .base ⇒ .base ⇒ .base) s₂) L)
        (Fin.cons (prefCode (streamRep (σ := .base) n₀) L) Fin.elim0)))) = _
    have hcon : Fin.cons (prefCode (fun _ ↦ z) L)
        (Fin.cons (prefCode (s₂ : M₀ → M₀) L)
          (Fin.cons (prefCode (fun _ ↦ n) L) Fin.elim0)) =
        ![prefCode (fun _ ↦ z) L, prefCode (s₂ : M₀ → M₀) L, prefCode (fun _ ↦ n) L] := by
      ext i; fin_cases i <;> rfl
    rw [streamRep_base_eq z₀ z rfl, streamRep_arrow_eq s₂ (s₂ : M₀ → M₀) rfl,
      streamRep_base_eq n₀ n rfl, hcon]
  have hpos1 : ∀ L : M₀,
    0 < (penultApp nr tup1).1 (packCall L ![prefCode (penultApp nr tup1).2 L]) →
      (penultApp nr tup1).1 (packCall L ![prefCode (penultApp nr tup1).2 L]) =
        seqAt K₁ c₁ n + 1 := by
    intro L hL; rw [htu1 L] at hL ⊢
    have hL0 : L ≠ 0 := fun h0 ↦ by
      subst h0; rw [natRecAssoc_def, packCall_def, mUnpair1_mPair hI0] at hL
      classical
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hL
      exact absurd hL (lt_irrefl 0)
    exact natRecAssoc_eval_eq hRCA hs1 h01 htr1 le_rfl (lt_of_le_of_ne zero_le hL0.symm) hL
  have hpos2 : ∀ L : M₀,
    0 < (penultApp nr tup2).1 (packCall L ![prefCode (penultApp nr tup2).2 L]) →
      (penultApp nr tup2).1 (packCall L ![prefCode (penultApp nr tup2).2 L]) =
        seqAt K₂ c₂ n + 1 := by
    intro L hL; rw [htu2 L] at hL ⊢
    have hL0 : L ≠ 0 := fun h0 ↦ by
      subst h0; rw [natRecAssoc_def, packCall_def, mUnpair1_mPair hI0] at hL
      classical
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hL
      exact absurd hL (lt_irrefl 0)
    exact natRecAssoc_eval_eq hRCA hs2 h02 htr2 le_rfl (lt_of_le_of_ne zero_le hL0.symm) hL
  obtain ⟨L₁, hL₁⟩ := exists_natRecTrace_pos hRCA hs1 h01 htr1
  obtain ⟨L₂, hL₂⟩ := exists_natRecTrace_pos hRCA hs2 h02 htr2
  have hp1 : 0 < (penultApp nr tup1).1 (packCall L₁ ![prefCode (penultApp nr tup1).2 L₁]) := by
    rw [htu1 L₁]; exact hL₁
  have hp2 : 0 < (penultApp nr tup2).1 (packCall L₂ ![prefCode (penultApp nr tup2).2 L₂]) := by
    rw [htu2 L₂]; exact hL₂
  have hu1 : HasUniqueAssocVal (penultApp nr tup1).1 (penultApp nr tup1).2 :=
    ⟨⟨L₁, hp1⟩, fun a b ha hb ↦ (hpos1 a ha).trans (hpos1 b hb).symm⟩
  have hu2 : HasUniqueAssocVal (penultApp nr tup2).1 (penultApp nr tup2).2 :=
    ⟨⟨L₂, hp2⟩, fun a b ha hb ↦ (hpos2 a ha).trans (hpos2 b hb).symm⟩
  have hev1 : evalAssocBase (penultApp nr tup1).1 (penultApp nr tup1).2 = seqAt K₁ c₁ n :=
    add_right_cancel' ((evalAssocBase_eq_of_pos hu1 hp1).trans (hpos1 L₁ hp1))
  have hev2 : evalAssocBase (penultApp nr tup2).1 (penultApp nr tup2).2 = seqAt K₂ c₂ n :=
    add_right_cancel' ((evalAssocBase_eq_of_pos hu2 hp2).trans (hpos2 L₂ hp2))
  exact ⟨hu1, hu2, hev1.trans (hagree.trans hev2.symm)⟩

/-- `ecf hRCA` supports all primitive-recursive base arithmetic operations (`HasArithOps`). -/
theorem ecf_hasArithOps (hRCA : ModelsRCA0 M₀ 𝒮) : (ecf hRCA).HasArithOps := by
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1.1
  have hAdd : IsCodedFun M₀ 𝒮 (canonBinAssoc (· + ·)) :=
    isCodedFun_canonBinAssoc_of_isSigma0 hRCA (· + ·) (.eq (.var 2) (.add (.var 0) (.var 1)))
      (.eq _ _) fun a b r ↦ by simp [eq_comm]
  have hMul : IsCodedFun M₀ 𝒮 (canonBinAssoc (· * ·)) :=
    isCodedFun_canonBinAssoc_of_isSigma0 hRCA (· * ·) (.eq (.var 2) (.mul (.var 0) (.var 1)))
      (.eq _ _) fun a b r ↦ by simp [eq_comm]
  have hExp : IsCodedFun M₀ 𝒮 (ExpArith.exp2 : M₀ → M₀) := by
    refine hRCA.1.isCodedFun_of_isSigma0 (.eq (.var 1) (.exp2 (.var 0))) (.eq _ _) Fin.elim0
      Fin.elim0 (fun j ↦ Fin.elim0 j) ExpArith.exp2 fun x y ↦ ?_
    have hv : Fin.snoc (Fin.snoc Fin.elim0 x) y = ![x, y] := by ext i; fin_cases i <;> rfl
    simp [hv, eq_comm]
  let eqF : M₀ → M₀ → M₀ := fun x y ↦ by classical exact if x = y then 1 else 0
  have hEq : IsCodedFun M₀ 𝒮 (canonBinAssoc eqF) :=
    isCodedFun_canonBinAssoc_of_isSigma0 hRCA eqF
      (.or (.and (.eq (.var 0) (.var 1)) (.eq (.var 2) .one))
        (.and (.not (.eq (.var 0) (.var 1))) (.eq (.var 2) .zero)))
      (.or (.and (.eq _ _) (.eq _ _)) (.and (.not (.eq _ _)) (.eq _ _))) fun a b r ↦ by
        simp only [L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_eq,
          L2Formula.holds_not, L2Term.eval_var, L2Term.eval_one, L2Term.eval_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        dsimp only [eqF]; classical split_ifs with h <;> simp [h, eq_comm]
  let leF : M₀ → M₀ → M₀ := fun x y ↦ by classical exact if x ≤ y then 1 else 0
  have hLe : IsCodedFun M₀ 𝒮 (canonBinAssoc leF) :=
    isCodedFun_canonBinAssoc_of_isSigma0 hRCA leF
      (.or (.and (.le (.var 0) (.var 1)) (.eq (.var 2) .one))
        (.and (.not (.le (.var 0) (.var 1))) (.eq (.var 2) .zero)))
      (.or (.and (.le _ _) (.eq _ _)) (.and (.not (.le _ _)) (.eq _ _))) fun a b r ↦ by
        simp only [L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_le,
          L2Formula.holds_eq, L2Formula.holds_not, L2Term.eval_var, L2Term.eval_one,
          L2Term.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        dsimp only [leF]; classical split_ifs with h <;> simp [h, eq_comm]
  let addOp : ObjRep M₀ (.base ⇒ .base ⇒ .base) := canonBinAssoc (· + ·)
  let mulOp : ObjRep M₀ (.base ⇒ .base ⇒ .base) := canonBinAssoc (· * ·)
  let expOp : ObjRep M₀ (.base ⇒ .base) := canonAssoc ExpArith.exp2
  let eqOp : ObjRep M₀ (.base ⇒ .base ⇒ .base) := canonBinAssoc eqF
  let leOp : ObjRep M₀ (.base ⇒ .base ⇒ .base) := canonBinAssoc leF
  let nr : ObjRep M₀ (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base) := natRecAssoc
  refine ⟨⟨(ecf hRCA).ofNat 0, rfl⟩, ⟨(ecf hRCA).ofNat 1, rfl⟩,
    ⟨⟦⟨addOp, assocRel_canonBinAssoc hRCA hAdd⟩⟧, ecf_evalBin_canonBinAssoc hRCA hAdd⟩,
    ⟨⟦⟨mulOp, assocRel_canonBinAssoc hRCA hMul⟩⟧, ecf_evalBin_canonBinAssoc hRCA hMul⟩,
    ⟨⟦⟨expOp, assocRel_canonAssoc hRCA hExp⟩⟧, ecf_evalNat1_canonAssoc hRCA hExp⟩,
    ⟨⟦⟨eqOp, assocRel_canonBinAssoc hRCA hEq⟩⟧, fun x y ↦ by
      have hev := ecf_evalBin_canonBinAssoc hRCA hEq x y
      change (ecf hRCA).toNat ((ecf hRCA).app ((ecf hRCA).app
        ⟦⟨eqOp, assocRel_canonBinAssoc hRCA hEq⟩⟧ ((ecf hRCA).ofNat x)) ((ecf hRCA).ofNat y)) =
        eqF x y at hev
      rw [hev]
      dsimp only [eqF]; classical split_ifs with h
      · exact ⟨le_rfl, fun _ ↦ h, fun _ ↦ rfl⟩
      · exact ⟨(zero_le : (0 : M₀) ≤ 1),
          fun h0 ↦ absurd h0 (zero_lt_one : (0 : M₀) < 1).ne, fun hxy ↦ absurd hxy h⟩⟩,
    ⟨⟦⟨leOp, assocRel_canonBinAssoc hRCA hLe⟩⟧, fun x y ↦ by
      have hev := ecf_evalBin_canonBinAssoc hRCA hLe x y
      change (ecf hRCA).toNat ((ecf hRCA).app ((ecf hRCA).app
        ⟦⟨leOp, assocRel_canonBinAssoc hRCA hLe⟩⟧ ((ecf hRCA).ofNat x)) ((ecf hRCA).ofNat y)) =
        leF x y at hev
      rw [hev]
      dsimp only [leF]; classical split_ifs with h
      · exact ⟨le_rfl, fun _ ↦ h, fun _ ↦ rfl⟩
      · exact ⟨(zero_le : (0 : M₀) ≤ 1),
          fun h0 ↦ absurd h0 (zero_lt_one : (0 : M₀) < 1).ne, fun hle ↦ absurd hle h⟩⟩,
    ⟨(⟦⟨nr, assocRel_natRecAssoc hRCA⟩⟧ :
        (ecf hRCA).carrier (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base)),
      fun z step ↦ ?_⟩⟩
  induction z using Quotient.ind with
  | _ z₀ =>
    induction step using Quotient.ind with
    | _ s₀ =>
      rcases z₀ with ⟨zRep, hz⟩; rcases s₀ with ⟨s, hs⟩
      let z : M₀ := zRep
      let nrQ : (ecf hRCA).carrier (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base) :=
        ⟦⟨nr, assocRel_natRecAssoc hRCA⟩⟧
      let zQ : (ecf hRCA).carrier .base := ⟦⟨zRep, hz⟩⟧
      let sQ : (ecf hRCA).carrier (.base ⇒ .base ⇒ .base) := ⟦⟨s, hs⟩⟧
      let tup : M₀ → ArgTuple M₀ (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base) :=
        fun n ↦ (zRep, (s, ((n : ObjRep M₀ .base), PUnit.unit)))
      have heval : ∀ n : M₀, (ecf hRCA).toNat ((ecf hRCA).app ((ecf hRCA).app
          ((ecf hRCA).app nrQ zQ) sQ) ((ecf hRCA).ofNat n)) = appArgs nr (tup n) := fun n ↦
        (ecfAppArgs_mk hRCA nr (assocRel_natRecAssoc hRCA) (tup n) ⟨hz, hs, rfl, trivial⟩).symm
      have hrec_val : ∀ (N n : M₀) {K₀ c₀ : M₀},
          seqAt K₀ c₀ 0 = z →
          (∀ i < N, seqAt K₀ c₀ (i + 1) = stepFun s (mPair i (seqAt K₀ c₀ i))) →
          n ≤ N → appArgs nr (tup n) = seqAt K₀ c₀ n := by
        intro N n K₀ c₀ h0 htr hnN
        rw [appArgs_eq_evalAssocBase nr (tup n)]
        obtain ⟨L, hL⟩ := exists_natRecTrace_pos hRCA hs h0
          (fun i hi ↦ htr i (lt_of_lt_of_le hi hnN)) (n := n)
        have htu : (penultApp nr (tup n)).1 (packCall L ![prefCode (penultApp nr (tup n)).2 L]) =
            natRecAssoc (packCall L
              ![prefCode (fun _ ↦ z) L, prefCode (s : M₀ → M₀) L, prefCode (fun _ ↦ n) L]) := by
          rw [penultApp_packCall hI0 nr (tup n) L]
          let nRep : ObjRep M₀ .base := n
          change natRecAssoc (packCall L (Fin.cons (prefCode (streamRep (σ := .base) zRep) L)
            (Fin.cons (prefCode (streamRep (σ := .base ⇒ .base ⇒ .base) s) L)
              (Fin.cons (prefCode (streamRep (σ := .base) nRep) L) Fin.elim0)))) = _
          have hcon : Fin.cons (prefCode (fun _ ↦ z) L)
              (Fin.cons (prefCode (s : M₀ → M₀) L)
                (Fin.cons (prefCode (fun _ ↦ n) L) Fin.elim0)) =
              ![prefCode (fun _ ↦ z) L, prefCode (s : M₀ → M₀) L, prefCode (fun _ ↦ n) L] := by
            ext i; fin_cases i <;> rfl
          rw [streamRep_base_eq zRep z rfl, streamRep_arrow_eq s (s : M₀ → M₀) rfl,
            streamRep_base_eq nRep n rfl, hcon]
        let nRep : ObjRep M₀ .base := n
        have hu := ((assocRel_natRecAssoc hRCA).2.2 zRep zRep hz).2.2 s s hs |>.2.2
          nRep nRep rfl |>.1
        have hp : 0 < (penultApp nr (tup n)).1
            (packCall L ![prefCode (penultApp nr (tup n)).2 L]) := by
          rw [htu]; exact hL
        have h1 : evalAssocBase (penultApp nr (tup n)).1 (penultApp nr (tup n)).2 + 1 =
            (penultApp nr (tup n)).1 (packCall L ![prefCode (penultApp nr (tup n)).2 L]) :=
          evalAssocBase_eq_of_pos hu hp
        rw [htu] at h1
        have hL0 : L ≠ 0 := fun h0' ↦ by
          subst h0'; rw [natRecAssoc_def, packCall_def, mUnpair1_mPair hI0] at hL
          classical
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hL
          exact absurd hL (lt_irrefl 0)
        exact add_right_cancel' (h1.trans (natRecAssoc_eval_eq hRCA hs h0 htr hnN
          (lt_of_le_of_ne zero_le hL0.symm) hL))
      have hcoded : IsCodedFun M₀ 𝒮 (fun p ↦ stepFun s (mPair (mUnpair1 p) (mUnpair2 p))) := by
        have hst := isCodedFun_stepFun hRCA hs
        rwa [show (fun p : M₀ ↦ stepFun s (mPair (mUnpair1 p) (mUnpair2 p))) = stepFun s from
          funext fun p ↦ congrArg (stepFun s) (mPair_mUnpair hI0 p)]
      constructor
      · change (ecf hRCA).app ((ecf hRCA).app ((ecf hRCA).app nrQ zQ) sQ)
          ((ecf hRCA).ofNat (0 : M₀)) = zQ
        apply (ecf hRCA).toNat_inj.mp
        have hzQ : (ecf hRCA).toNat zQ = z := rfl
        rw [heval 0, hzQ]
        obtain ⟨K₀, c₀, _, h0, htr⟩ :=
          ModelsRCA0.exists_primRec_trace hRCA (fun i v ↦ stepFun s (mPair i v)) hcoded z (0 : M₀)
        exact (hrec_val 0 0 h0 htr le_rfl).trans h0
      · intro n
        let n₀ : M₀ := n
        change (ecf hRCA).app ((ecf hRCA).app ((ecf hRCA).app nrQ zQ) sQ)
            ((ecf hRCA).ofNat (n₀ + (1 : M₀))) =
          (ecf hRCA).app ((ecf hRCA).app sQ ((ecf hRCA).ofNat n₀))
            ((ecf hRCA).app ((ecf hRCA).app ((ecf hRCA).app nrQ zQ) sQ) ((ecf hRCA).ofNat n₀))
        apply (ecf hRCA).toNat_inj.mp
        have hrec_n := (ecf hRCA).ofNat_toNat
          ((ecf hRCA).app ((ecf hRCA).app ((ecf hRCA).app nrQ zQ) sQ) ((ecf hRCA).ofNat n₀))
        have hrhs : (ecf hRCA).toNat ((ecf hRCA).app ((ecf hRCA).app sQ ((ecf hRCA).ofNat n₀))
            ((ecf hRCA).app ((ecf hRCA).app ((ecf hRCA).app nrQ zQ) sQ)
              ((ecf hRCA).ofNat n₀))) =
            stepFun s (mPair n₀ (appArgs nr (tup n₀))) := by
          conv_lhs => rhs; rhs; rw [← hrec_n]
          rw [heval n₀]
          let nRep : ObjRep M₀ .base := n₀
          let v₀ : M₀ := appArgs nr (tup n₀)
          let vRep : ObjRep M₀ .base := v₀
          let sn : ObjRep M₀ (.base ⇒ .base) := @appRep M₀ _ .base (.base ⇒ .base) s nRep
          have hsn : AssocRel hRCA (.base ⇒ .base) sn sn :=
            hs.appRep (rfl : AssocRel hRCA .base nRep nRep)
          have h1 : (ecf hRCA).app (⟦⟨s, hs⟩⟧ : (ecf hRCA).carrier (.base ⇒ .base ⇒ .base))
              ((ecf hRCA).ofNat n₀) = ⟦⟨sn, hsn⟩⟧ := rfl
          have h2 : (ecf hRCA).app (⟦⟨sn, hsn⟩⟧ : (ecf hRCA).carrier (.base ⇒ .base))
              ((ecf hRCA).ofNat v₀) =
              ⟦⟨appRep sn vRep, hsn.appRep (rfl : AssocRel hRCA .base vRep vRep)⟩⟧ := rfl
          change (ecf hRCA).toNat ((ecf hRCA).app ((ecf hRCA).app ⟦⟨s, hs⟩⟧ ((ecf hRCA).ofNat n₀))
            ((ecf hRCA).ofNat v₀)) = stepFun s (mPair n₀ v₀)
          rw [h1, h2]
          change evalAssocBase sn (streamRep (σ := .base) vRep) = stepFun s (mPair n₀ v₀)
          rw [streamRep_base_eq vRep v₀ rfl, stepFun_mPair hI0]
        obtain ⟨K₀, c₀, _, h0, htr⟩ := ModelsRCA0.exists_primRec_trace hRCA
          (fun i v ↦ stepFun s (mPair i v)) hcoded z (n₀ + 1)
        rw [heval (n₀ + 1), hrhs, hrec_val (n₀ + 1) (n₀ + 1) h0 htr le_rfl,
          hrec_val (n₀ + 1) n₀ h0 htr (le_of_lt (ExpArith.lt_add_one n₀))]
        exact htr n₀ (ExpArith.lt_add_one n₀)

end ArithmeticOperations

end PaperLib.TypeStructure
