module

public import PaperLib.RingTheory.Groebner.OperatedAlgebra.GrobnerShirshov
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Composition–Diamond Lemma for Free Operated Associative Algebras

This module establishes the peak-word reduction lemma and the Composition–Diamond Lemma of Guo,
Sit, and Zhang for free non-unital associative operated algebras:

1. **Peak-word reduction (`congruentMod_subst_of_substWord_eq`)**: over a commutative ring `R` and
   a monomial operated well-order `lt`, if `S` is an operated Gröbner–Shirshov basis and two
   context substitutions `q₁.subst s₁` and `q₂.subst s₂` (`s₁, s₂ ∈ S`) share the same leading
   word `q₁[lc(s₁)] = w = q₂[lc(s₂)]`, then `q₁.subst s₁` and `q₂.subst s₂` are congruent modulo
   `S` strictly below `w`.
2. **Composition–Diamond Lemma (`composition_diamond_lemma`)**: over a nontrivial commutative ring
   `R` and a monomial operated well-order `lt`, for any operated Gröbner–Shirshov basis `S`:
   - Every nonzero element `f ∈ OperatedIdeal.span R op S` has leading word
     `q.substWord (leadingWord lt hs)` for some `q : OperatedContext X` and `s ∈ S`
     (`exists_substWord_leadingWord_of_mem_ideal_span`).
   - `FreeOperatedAlgebra R X` decomposes as the internal direct sum of the `R`-span of the
     `S`-irreducible monomials and `OperatedIdeal.span R op S`
     (`isCompl_span_irrWords_ideal_span`).
   - The cosets of `S`-irreducible monomials are `R`-linearly independent in
     `(OperatedIdeal.span R op S).Quotient` (`linearIndependent_mk_irrWords`).
   - No nonzero element with `S`-irreducible leading word is congruent to `0` modulo `(S, w)`
     (`not_congruentMod_zero_of_leadingWord_mem_irrWords`).

## Main declarations

- `FreeOperatedAlgebra.congruentMod_subst_of_substWord_eq`: peak-word reduction lemma for operated
  Gröbner–Shirshov bases.
- `FreeOperatedAlgebra.exists_substWord_leadingWord_of_mem_ideal_span`,
  `FreeOperatedAlgebra.isCompl_span_irrWords_ideal_span`,
  `FreeOperatedAlgebra.linearIndependent_mk_irrWords`,
  `FreeOperatedAlgebra.not_congruentMod_zero_of_leadingWord_mem_irrWords`,
  `FreeOperatedAlgebra.composition_diamond_lemma`: the four parts and bundled statement of the
  Composition–Diamond Lemma for free operated algebras, together with a concrete witness over `ℤ`
  (`FreeOperatedAlgebra.gen_zero_notMem_ideal_span_op_gen_zero_int`).
-/

public section

universe u v w

namespace PaperLib.OperatedAlgebra

namespace FreeOperatedAlgebra

section CompositionDiamond

private lemma coeff_finset_sum {R : Type u} {X : Type v} {ι : Type w} [Semiring R]
    (t : Finset ι) (φ : ι → FreeOperatedAlgebra R X) (u : OperatedWord X) :
    (∑ i ∈ t, φ i).coeff u = ∑ i ∈ t, (φ i).coeff u := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (_ + ·) ih

private lemma eq_or_lt_finset_max' {X : Type v}
    {lt : OperatedWord X → OperatedWord X → Prop} [IsWellOrder (OperatedWord X) lt]
    {s : Finset (OperatedWord X)} {u : OperatedWord X} (hu : u ∈ s) (hs : s.Nonempty) :
    u = @Finset.max' (OperatedWord X) (IsWellOrder.linearOrder lt) s hs ∨
      lt u (@Finset.max' (OperatedWord X) (IsWellOrder.linearOrder lt) s hs) := by
  have hle := @Finset.le_max' (OperatedWord X) (IsWellOrder.linearOrder lt) s u hu
  rcases trichotomous_of lt u
      (@Finset.max' (OperatedWord X) (IsWellOrder.linearOrder lt) s hs) with
    hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq
  · exact absurd hgt (@not_lt_of_ge _ (IsWellOrder.linearOrder lt).toPreorder _ _ hle)

private lemma list_append_inj_of_length_eq {α : Type*} :
    ∀ {l₁ l₂ r₁ r₂ : List α}, l₁.length = l₂.length → l₁ ++ r₁ = l₂ ++ r₂ → l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | a :: t₁, b :: t₂, r₁, r₂, hlen, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.cons_append, List.cons.injEq]
      at hlen h
    rcases list_append_inj_of_length_eq hlen h.2 with ⟨ht, hr⟩
    exact ⟨congrArg₂ List.cons h.1 ht, hr⟩

private lemma list_split_of_append_eq_of_length_le {α : Type*} :
    ∀ {l₁ l₂ r₁ r₂ : List α}, l₁.length ≤ l₂.length →
      l₁ ++ r₁ = l₂ ++ r₂ → ∃ mid : List α, l₂ = l₁ ++ mid ∧ r₁ = mid ++ r₂
  | [], l₂, _, _, _, h => ⟨l₂, rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | a :: t₁, b :: t₂, r₁, r₂, hlen, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right, List.cons_append, List.cons.injEq]
      at hlen h
    rcases list_split_of_append_eq_of_length_le hlen h.2 with ⟨mid, rfl, hr⟩
    exact ⟨mid, by simp [h.1], hr⟩

private lemma list_split_cons_of_append_eq_of_length_lt {α : Type*}
    {l₁ l₂ r₁ r₂ : List α} (hlen : l₁.length < l₂.length) (h : l₁ ++ r₁ = l₂ ++ r₂) :
    ∃ (c : α) (mid : List α), l₂ = l₁ ++ (c :: mid) ∧ r₁ = (c :: mid) ++ r₂ := by
  rcases list_split_of_append_eq_of_length_le (Nat.le_of_lt hlen) h with ⟨mid, rfl, hr⟩
  cases mid with | nil => simp at hlen | cons c cs => exact ⟨c, cs, rfl, hr⟩

private def wrapLeft {X : Type v} (pre : List (OperatedLetter X))
    (q : OperatedContext X) : OperatedContext X :=
  match pre with
  | [] => q
  | a :: rest => .leftMul (OperatedWord.ofLetters (a :: rest) (List.cons_ne_nil a rest)) q

private def wrapRight {X : Type v} (post : List (OperatedLetter X))
    (q : OperatedContext X) : OperatedContext X :=
  match post with
  | [] => q
  | b :: rest => .rightMul q (OperatedWord.ofLetters (b :: rest) (List.cons_ne_nil b rest))

private def wrapLetters {X : Type v} (pre post : List (OperatedLetter X))
    (q₀ : OperatedContext X) : OperatedContext X :=
  wrapRight post (wrapLeft pre q₀)

private lemma toLetters_wrapLetters_substWord {X : Type v}
    (pre post : List (OperatedLetter X)) (q₀ : OperatedContext X) (v : OperatedWord X) :
    ((wrapLetters pre post q₀).substWord v).toLetters =
      pre ++ (q₀.substWord v).toLetters ++ post := by
  dsimp only [wrapLetters, wrapLeft, wrapRight]
  cases pre <;> cases post <;> simp [List.append_assoc]

private lemma wrapLetters_comp_inner {X : Type v}
    (pre post : List (OperatedLetter X)) (q₁ q₂ : OperatedContext X) :
    (wrapLetters pre post q₁).comp q₂ = wrapLetters pre post (q₁.comp q₂) := by
  dsimp only [wrapLetters, wrapLeft, wrapRight]; cases pre <;> cases post <;> simp

private lemma subst_wrapLeft_append {R : Type u} {X : Type v} [Semiring R]
    (l₁ l₂ : List (OperatedLetter X)) (q : OperatedContext X) (f : FreeOperatedAlgebra R X) :
    (wrapLeft (l₁ ++ l₂) q).subst f = (wrapLeft l₁ (wrapLeft l₂ q)).subst f := by
  cases l₁ with
  | nil => rfl
  | cons a as =>
    cases l₂ with
    | nil => simp [wrapLeft]
    | cons b bs =>
      have happ := OperatedWord.ofLetters_append (List.cons_ne_nil a as) (List.cons_ne_nil b bs)
      simp only [List.cons_append] at happ
      dsimp only [wrapLeft]; simp only [List.cons_append, OperatedContext.subst_leftMul]
      conv_lhs => rw [happ, ← one_mul (1 : R), ← monomial_mul_monomial]
      rw [mul_assoc]

private lemma subst_wrapRight_append {R : Type u} {X : Type v} [Semiring R]
    (l₁ l₂ : List (OperatedLetter X)) (q : OperatedContext X) (f : FreeOperatedAlgebra R X) :
    (wrapRight (l₁ ++ l₂) q).subst f = (wrapRight l₂ (wrapRight l₁ q)).subst f := by
  cases l₁ with
  | nil => rfl
  | cons a as =>
    cases l₂ with
    | nil => simp [wrapRight]
    | cons b bs =>
      have happ := OperatedWord.ofLetters_append (List.cons_ne_nil a as) (List.cons_ne_nil b bs)
      simp only [List.cons_append] at happ
      dsimp only [wrapRight]; simp only [List.cons_append, OperatedContext.subst_rightMul]
      conv_lhs => rw [happ, ← one_mul (1 : R), ← monomial_mul_monomial]
      rw [mul_assoc]

private lemma subst_wrapRight_congr {R : Type u} {X : Type v} [Semiring R]
    (l : List (OperatedLetter X)) {q₁ q₂ : OperatedContext X} {f : FreeOperatedAlgebra R X}
    (h : q₁.subst f = q₂.subst f) : (wrapRight l q₁).subst f = (wrapRight l q₂).subst f := by
  cases l <;> simp [wrapRight, h]

private lemma subst_wrapLetters_prepend {R : Type u} {X : Type v} [Semiring R]
    (a : OperatedWord X) (pre post : List (OperatedLetter X))
    (q₀ : OperatedContext X) (f : FreeOperatedAlgebra R X) :
    (wrapLetters (a.toLetters ++ pre) post q₀).subst f =
      monomial a 1 * (wrapLetters pre post q₀).subst f := by
  have hcomm : ∀ (l : List (OperatedLetter X)) (q : OperatedContext X)
      (g : FreeOperatedAlgebra R X),
      (wrapRight l (wrapLeft a.toLetters q)).subst g = monomial a 1 * (wrapRight l q).subst g := by
    intro l q g; have ha : (wrapLeft a.toLetters q).subst g = monomial a 1 * q.subst g := by
      rcases List.exists_cons_of_ne_nil a.toLetters_ne_nil with ⟨c, cs, hl⟩
      have ha_eq : OperatedWord.ofLetters (c :: cs) (List.cons_ne_nil c cs) = a := by
        have h0 := a.ofLetters_toLetters; simp only [hl] at h0; exact h0
      simp [wrapLeft, hl, ha_eq]
    cases l <;> simp [wrapRight, ha, mul_assoc]
  dsimp only [wrapLetters]
  rw [subst_wrapRight_congr post (subst_wrapLeft_append a.toLetters pre q₀ f), hcomm]

private lemma subst_wrapLetters_append {R : Type u} {X : Type v} [Semiring R]
    (pre post : List (OperatedLetter X)) (b : OperatedWord X)
    (q₀ : OperatedContext X) (f : FreeOperatedAlgebra R X) :
    (wrapLetters pre (post ++ b.toLetters) q₀).subst f =
      (wrapLetters pre post q₀).subst f * monomial b 1 := by
  dsimp only [wrapLetters]; rw [subst_wrapRight_append]
  rcases List.exists_cons_of_ne_nil b.toLetters_ne_nil with ⟨d, ds, hl⟩
  have hb_eq : OperatedWord.ofLetters (d :: ds) (List.cons_ne_nil d ds) = b := by
    have h0 := b.ofLetters_toLetters; simp only [hl] at h0; exact h0
  simp [wrapRight, hl, hb_eq]

private lemma subst_wrapLetters_comp_wrapLetters {R : Type u} {X : Type v} [Semiring R]
    (pre₁ post₁ pre₂ post₂ : List (OperatedLetter X))
    (q₀ : OperatedContext X) (f : FreeOperatedAlgebra R X) :
    ((wrapLetters pre₁ post₁ .hole).comp (wrapLetters pre₂ post₂ q₀)).subst f =
      (wrapLetters (pre₁ ++ pre₂) (post₂ ++ post₁) q₀).subst f := by
  have hcomp : (wrapLetters pre₁ post₁ .hole).comp (wrapLetters pre₂ post₂ q₀) =
      wrapRight post₁ (wrapLeft pre₁ (wrapRight post₂ (wrapLeft pre₂ q₀))) := by
    dsimp only [wrapLetters, wrapLeft, wrapRight]; cases pre₁ <;> cases post₁ <;> simp
  have hcomm : ∀ (l₁ l₂ : List (OperatedLetter X)) (q : OperatedContext X)
      (g : FreeOperatedAlgebra R X),
      (wrapLeft l₁ (wrapRight l₂ q)).subst g = (wrapRight l₂ (wrapLeft l₁ q)).subst g := by
    intro l₁ l₂ q g; cases l₁ <;> cases l₂ <;> simp [wrapLeft, wrapRight, mul_assoc]
  rw [hcomp, subst_wrapRight_congr post₁ (hcomm pre₁ post₂ _ f),
    ← subst_wrapRight_append post₂ post₁]
  exact subst_wrapRight_congr _ (subst_wrapLeft_append pre₁ pre₂ q₀ f).symm

private inductive ContextSpan {X : Type v} (u w : OperatedWord X) : Type v
  | top (pre post : List (OperatedLetter X))
      (hw : w.toLetters = pre ++ u.toLetters ++ post) : ContextSpan u w
  | nested (pre : List (OperatedLetter X)) (u₀ : OperatedWord X)
      (post : List (OperatedLetter X)) (q' : OperatedContext X)
      (hw : w.toLetters = pre ++ [.op u₀] ++ post) (hu₀ : u₀ = q'.substWord u) : ContextSpan u w

private def decomposeContext {X : Type v} (q : OperatedContext X) (u : OperatedWord X) :
    ContextSpan u (q.substWord u) :=
  match q with
  | .hole => .top [] [] (by simp)
  | .leftMul a q' =>
    match decomposeContext q' u with
    | .top pre post hw => .top (a.toLetters ++ pre) post (by simp [hw, List.append_assoc])
    | .nested pre u₀ post q'' hw hu₀ =>
      .nested (a.toLetters ++ pre) u₀ post q'' (by simp [hw, List.append_assoc]) hu₀
  | .rightMul q' b =>
    match decomposeContext q' u with
    | .top pre post hw => .top pre (post ++ b.toLetters) (by simp [hw, List.append_assoc])
    | .nested pre u₀ post q'' hw hu₀ =>
      .nested pre u₀ (post ++ b.toLetters) q'' (by simp [hw, List.append_assoc]) hu₀
  | .op q' => .nested [] (q'.substWord u) [] q' (by simp) rfl

private lemma subst_eq_of_decomposeContext_top {R : Type u} {X : Type v} [Semiring R]
    (q : OperatedContext X) (u : OperatedWord X) {pre post : List (OperatedLetter X)}
    {hw : (q.substWord u).toLetters = pre ++ u.toLetters ++ post}
    (hdec : decomposeContext q u = .top pre post hw) (f : FreeOperatedAlgebra R X) :
    q.subst f = (wrapLetters pre post .hole).subst f := by
  induction q generalizing pre post with
  | hole => simp only [decomposeContext] at hdec; rcases hdec with ⟨rfl, rfl⟩; rfl
  | leftMul a q' ih =>
    simp only [decomposeContext] at hdec; generalize hd : decomposeContext q' u = cs at hdec
    cases cs with
    | top _ _ _ =>
      simp only [ContextSpan.top.injEq] at hdec; rcases hdec with ⟨rfl, rfl⟩
      rw [OperatedContext.subst_leftMul, ih hd, subst_wrapLetters_prepend]
    | nested _ _ _ _ _ _ => cases hdec
  | rightMul q' b ih =>
    simp only [decomposeContext] at hdec; generalize hd : decomposeContext q' u = cs at hdec
    cases cs with
    | top _ _ _ =>
      simp only [ContextSpan.top.injEq] at hdec; rcases hdec with ⟨rfl, rfl⟩
      rw [OperatedContext.subst_rightMul, ih hd, subst_wrapLetters_append]
    | nested _ _ _ _ _ _ => cases hdec
  | op _ => simp only [decomposeContext] at hdec; cases hdec

private lemma subst_eq_of_decomposeContext_nested {R : Type u} {X : Type v} [Semiring R]
    (q : OperatedContext X) (u : OperatedWord X)
    {pre : List (OperatedLetter X)} {u₀ : OperatedWord X}
    {post : List (OperatedLetter X)} {q' : OperatedContext X}
    {hw : (q.substWord u).toLetters = pre ++ [.op u₀] ++ post} {hu₀ : u₀ = q'.substWord u}
    (hdec : decomposeContext q u = .nested pre u₀ post q' hw hu₀) (f : FreeOperatedAlgebra R X) :
    q.subst f = (wrapLetters pre post (.op q')).subst f := by
  induction q generalizing pre u₀ post q' with
  | hole => simp only [decomposeContext] at hdec; cases hdec
  | leftMul a q₁ ih =>
    simp only [decomposeContext] at hdec; generalize hd : decomposeContext q₁ u = cs at hdec
    cases cs with
    | top _ _ _ => cases hdec
    | nested _ _ _ _ _ _ =>
      simp only [ContextSpan.nested.injEq] at hdec; rcases hdec with ⟨rfl, rfl, rfl, rfl⟩
      rw [OperatedContext.subst_leftMul, ih hd, subst_wrapLetters_prepend]
  | rightMul q₁ b ih =>
    simp only [decomposeContext] at hdec; generalize hd : decomposeContext q₁ u = cs at hdec
    cases cs with
    | top _ _ _ => cases hdec
    | nested _ _ _ _ _ _ =>
      simp only [ContextSpan.nested.injEq] at hdec; rcases hdec with ⟨rfl, rfl, rfl, rfl⟩
      rw [OperatedContext.subst_rightMul, ih hd, subst_wrapLetters_append]
  | op q₁ => simp only [decomposeContext] at hdec; rcases hdec with ⟨rfl, rfl, rfl, rfl⟩; rfl

private noncomputable def midProd {R : Type u} {X : Type v} [CommRing R]
    (mid : List (OperatedLetter X)) (x y : FreeOperatedAlgebra R X) : FreeOperatedAlgebra R X :=
  match mid with
  | [] => x * y
  | m :: ms => x * monomial (OperatedWord.ofLetters (m :: ms) (List.cons_ne_nil m ms)) 1 * y

private lemma midProd_add_left {R : Type u} {X : Type v} [CommRing R]
    (mid : List (OperatedLetter X)) (x₁ x₂ y : FreeOperatedAlgebra R X) :
    midProd mid (x₁ + x₂) y = midProd mid x₁ y + midProd mid x₂ y := by
  cases mid with
  | nil => simp [midProd, add_mul]
  | cons m ms => simp [midProd, add_mul]

private lemma midProd_add_right {R : Type u} {X : Type v} [CommRing R]
    (mid : List (OperatedLetter X)) (x y₁ y₂ : FreeOperatedAlgebra R X) :
    midProd mid x (y₁ + y₂) = midProd mid x y₁ + midProd mid x y₂ := by
  cases mid with
  | nil => simp [midProd, mul_add]
  | cons m ms => simp [midProd, mul_add]

private lemma wrap_midProd_monomial_right {R : Type u} {X : Type v} [CommRing R]
    (pre mid post : List (OperatedLetter X)) (c₁ : OperatedContext X)
    (y : OperatedWord X) (f : FreeOperatedAlgebra R X) :
    (wrapLetters pre post .hole).subst (midProd mid (c₁.subst f) (monomial y 1)) =
      (wrapLetters pre (mid ++ y.toLetters ++ post) c₁).subst f := by
  have hinner : midProd mid (c₁.subst f) (monomial y 1) =
      (wrapLetters [] (mid ++ y.toLetters) c₁).subst f := by
    cases mid with
    | nil =>
      simp only [List.nil_append]; rw [← List.nil_append y.toLetters, subst_wrapLetters_append]
      simp [midProd, wrapLetters, wrapLeft, wrapRight]
    | cons m ms =>
      have happ := OperatedWord.ofLetters_append (List.cons_ne_nil m ms) y.toLetters_ne_nil
      rw [OperatedWord.ofLetters_toLetters] at happ
      dsimp only [midProd, wrapLetters, wrapLeft, wrapRight]
      simp only [List.cons_append, OperatedContext.subst_rightMul]
      rw [mul_assoc, monomial_mul_monomial, mul_one, ← happ]; rfl
  rw [hinner, ← OperatedContext.subst_comp, subst_wrapLetters_comp_wrapLetters]; simp

private lemma wrap_midProd_monomial_left {R : Type u} {X : Type v} [CommRing R]
    (pre mid post : List (OperatedLetter X)) (x : OperatedWord X)
    (c₂ : OperatedContext X) (f : FreeOperatedAlgebra R X) :
    (wrapLetters pre post .hole).subst (midProd mid (monomial x 1) (c₂.subst f)) =
      (wrapLetters (pre ++ x.toLetters ++ mid) post c₂).subst f := by
  have hinner : midProd mid (monomial x 1) (c₂.subst f) =
      (wrapLetters (x.toLetters ++ mid) [] c₂).subst f := by
    cases mid with
    | nil => rw [subst_wrapLetters_prepend]; simp [midProd, wrapLetters, wrapLeft, wrapRight]
    | cons m ms =>
      rcases List.exists_cons_of_ne_nil x.toLetters_ne_nil with ⟨c, cs, hx_eq⟩
      have happ := OperatedWord.ofLetters_append x.toLetters_ne_nil (List.cons_ne_nil m ms)
      rw [OperatedWord.ofLetters_toLetters] at happ
      dsimp only [midProd, wrapLetters, wrapLeft, wrapRight]
      simp only [hx_eq, List.cons_append, OperatedContext.subst_leftMul]; simp only [hx_eq] at happ
      rw [monomial_mul_monomial, mul_one, ← happ]; rfl
  rw [hinner, ← OperatedContext.subst_comp, subst_wrapLetters_comp_wrapLetters, List.nil_append,
    List.append_assoc]

private lemma lt_of_mem_support_sub_leading {R : Type u} {X : Type v} [CommRing R]
    {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]
    {s : FreeOperatedAlgebra R X} (hsMonic : IsMonic lt s) (hs : s ≠ 0)
    (c : OperatedContext X) {y : OperatedWord X}
    (hy : y ∈ (c.subst s - monomial (c.substWord (leadingWord lt hs)) 1).coeff.support) :
    lt y (c.substWord (leadingWord lt hs)) := by
  set v := c.substWord (leadingWord lt hs)
  have hcoeff : (c.subst s).coeff v = 1 := by
    rw [OperatedContext.coeff_subst_substWord, ← leadingCoeff_def]
    exact hsMonic.leadingCoeff_eq_one
  have hy_ne : y ≠ v := fun h ↦ Finsupp.mem_support_iff.mp hy (by subst h; simp [hcoeff])
  have hy_supp : y ∈ (c.subst s).coeff.support := by
    rw [Finsupp.mem_support_iff] at hy ⊢
    intro h0; apply hy; simp [h0, coeff_monomial_of_ne (1 : R) hy_ne.symm]
  dsimp only [v] at hy_ne ⊢
  rw [← leadingWord_subst lt c hs] at hy_ne ⊢
  exact (le_leadingWord_of_mem_support lt (c.subst_ne_zero hs) hy_supp).resolve_left hy_ne

private lemma congruentMod_disjoint_holes {R : Type u} {X : Type v} [CommRing R]
    {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]
    {S : Set (FreeOperatedAlgebra R X)} (hmonic : ∀ s ∈ S, IsMonic lt s)
    {s₁ s₂ : FreeOperatedAlgebra R X} (hs₁S : s₁ ∈ S) (hs₂S : s₂ ∈ S) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (pre mid post : List (OperatedLetter X)) (c₁ c₂ : OperatedContext X) {w : OperatedWord X}
    (hw : w.toLetters = pre ++ (c₁.substWord (leadingWord lt hs₁)).toLetters ++ mid ++
      (c₂.substWord (leadingWord lt hs₂)).toLetters ++ post) :
    CongruentMod lt S w
      ((wrapLetters pre (mid ++ (c₂.substWord (leadingWord lt hs₂)).toLetters ++ post) c₁).subst s₁)
      ((wrapLetters (pre ++ (c₁.substWord (leadingWord lt hs₁)).toLetters ++ mid)
        post c₂).subst s₂) := by
  set v₁ := c₁.substWord (leadingWord lt hs₁); set v₂ := c₂.substWord (leadingWord lt hs₂)
  set z := (wrapLetters pre post .hole).subst (midProd mid (c₁.subst s₁) (c₂.subst s₂))
  have hz_left : CongruentMod lt S w z
      ((wrapLetters pre (mid ++ v₂.toLetters ++ post) c₁).subst s₁) := by
    set tail₂ := c₂.subst s₂ - monomial v₂ 1
    have hz_eq : z - (wrapLetters pre (mid ++ v₂.toLetters ++ post) c₁).subst s₁ =
        (wrapLetters pre post .hole).subst (midProd mid (c₁.subst s₁) tail₂) := by
      dsimp only [z]; rw [show c₂.subst s₂ = monomial v₂ 1 + tail₂ by simp [tail₂],
        midProd_add_right, map_add, wrap_midProd_monomial_right, add_sub_cancel_left]
    rw [congruentMod_iff, hz_eq]
    have hsum : (wrapLetters pre post .hole).subst (midProd mid (c₁.subst s₁) tail₂) =
        ∑ y ∈ tail₂.coeff.support,
          tail₂.coeff y • (wrapLetters pre (mid ++ y.toLetters ++ post) c₁).subst s₁ := by
      have htail : tail₂ = ∑ y ∈ tail₂.coeff.support, tail₂.coeff y • monomial y 1 := by
        conv_lhs => rw [← sum_support_monomial tail₂]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_monomial, mul_one]
      have hmid : midProd mid (c₁.subst s₁) tail₂ =
          ∑ y ∈ tail₂.coeff.support, tail₂.coeff y • midProd mid (c₁.subst s₁) (monomial y 1) := by
        conv_lhs => rw [htail]
        cases mid with
        | nil => simp only [midProd, Finset.mul_sum]
                 exact Finset.sum_congr rfl fun y _ ↦ mul_smul_comm _ _ _
        | cons m ms => simp only [midProd, Finset.mul_sum]
                       exact Finset.sum_congr rfl fun y _ ↦ mul_smul_comm _ _ _
      rw [hmid, map_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, wrap_midProd_monomial_right]
    rw [hsum]
    refine Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨wrapLetters pre (mid ++ y.toLetters ++ post) c₁, s₁, hs₁S, hs₁, ?_, rfl⟩
    let q_env := wrapLetters (pre ++ v₁.toLetters ++ mid) post .hole
    have hw_eq : q_env.substWord v₂ = w := OperatedWord.toLetters_injective <| by
      rw [toLetters_wrapLetters_substWord]; simpa [v₁, v₂, List.append_assoc] using hw.symm
    have hwy_eq : q_env.substWord y =
        (wrapLetters pre (mid ++ y.toLetters ++ post) c₁).substWord (leadingWord lt hs₁) :=
      OperatedWord.toLetters_injective <| by
        rw [toLetters_wrapLetters_substWord, toLetters_wrapLetters_substWord]
        simp [v₁, List.append_assoc]
    rw [← hwy_eq, ← hw_eq]
    exact IsMonomialOperatedOrder.lt_substWord
      (lt_of_mem_support_sub_leading (hmonic s₂ hs₂S) hs₂ c₂ hy)
  have hz_right : CongruentMod lt S w z
      ((wrapLetters (pre ++ v₁.toLetters ++ mid) post c₂).subst s₂) := by
    set tail₁ := c₁.subst s₁ - monomial v₁ 1
    have hz_eq : z - (wrapLetters (pre ++ v₁.toLetters ++ mid) post c₂).subst s₂ =
        (wrapLetters pre post .hole).subst (midProd mid tail₁ (c₂.subst s₂)) := by
      dsimp only [z]; rw [show c₁.subst s₁ = monomial v₁ 1 + tail₁ by simp [tail₁],
        midProd_add_left, map_add, wrap_midProd_monomial_left, add_sub_cancel_left]
    rw [congruentMod_iff, hz_eq]
    have hsum : (wrapLetters pre post .hole).subst (midProd mid tail₁ (c₂.subst s₂)) =
        ∑ x ∈ tail₁.coeff.support,
          tail₁.coeff x • (wrapLetters (pre ++ x.toLetters ++ mid) post c₂).subst s₂ := by
      have htail : tail₁ = ∑ x ∈ tail₁.coeff.support, tail₁.coeff x • monomial x 1 := by
        conv_lhs => rw [← sum_support_monomial tail₁]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_monomial, mul_one]
      have hmid : midProd mid tail₁ (c₂.subst s₂) =
          ∑ x ∈ tail₁.coeff.support, tail₁.coeff x • midProd mid (monomial x 1) (c₂.subst s₂) := by
        conv_lhs => rw [htail]
        cases mid with
        | nil => simp only [midProd, Finset.sum_mul]
                 exact Finset.sum_congr rfl fun x _ ↦ smul_mul_assoc _ _ _
        | cons m ms => simp only [midProd, Finset.sum_mul]
                       exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_mul_assoc, smul_mul_assoc]
      rw [hmid, map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, wrap_midProd_monomial_left]
    rw [hsum]
    refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨wrapLetters (pre ++ x.toLetters ++ mid) post c₂, s₂, hs₂S, hs₂, ?_, rfl⟩
    let q_env := wrapLetters pre (mid ++ v₂.toLetters ++ post) .hole
    have hw_eq : q_env.substWord v₁ = w := OperatedWord.toLetters_injective <| by
      rw [toLetters_wrapLetters_substWord]; simpa [v₁, v₂, List.append_assoc] using hw.symm
    have hwx_eq : q_env.substWord x =
        (wrapLetters (pre ++ x.toLetters ++ mid) post c₂).substWord (leadingWord lt hs₂) :=
      OperatedWord.toLetters_injective <| by
        rw [toLetters_wrapLetters_substWord, toLetters_wrapLetters_substWord]
        simp [v₂, List.append_assoc]
    rw [← hwx_eq, ← hw_eq]
    exact IsMonomialOperatedOrder.lt_substWord
      (lt_of_mem_support_sub_leading (hmonic s₁ hs₁S) hs₁ c₁ hx)
  exact congruentMod_trans (congruentMod_symm hz_left) hz_right

private lemma congruentMod_of_inclusionComp_wrap {R : Type u} {X : Type v} [CommRing R]
    {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]
    {S : Set (FreeOperatedAlgebra R X)} (hGS : IsOperatedGrobnerShirshovBasis lt S)
    {s_big s_small : FreeOperatedAlgebra R X} (hbigS : s_big ∈ S) (hsmallS : s_small ∈ S)
    (hbig : s_big ≠ 0) (hsmall : s_small ≠ 0)
    (pre_out post_out mid₁ mid₂ : List (OperatedLetter X)) (q_inner : OperatedContext X)
    {w : OperatedWord X} (hw : w.toLetters = pre_out ++ (leadingWord lt hbig).toLetters ++ post_out)
    (hqin : (wrapLetters mid₁ mid₂ q_inner).substWord (leadingWord lt hsmall) =
      leadingWord lt hbig) :
    CongruentMod lt S w ((wrapLetters pre_out post_out .hole).subst s_big)
      ((wrapLetters (pre_out ++ mid₁) (mid₂ ++ post_out) q_inner).subst s_small) := by
  let q_in := wrapLetters mid₁ mid₂ q_inner; let q_out := wrapLetters pre_out post_out .hole
  have hcomp := hGS.inclusion_congruentMod hbigS hsmallS hbig hsmall q_in (leadingWord lt hbig)
    rfl hqin
  have hcong_in : CongruentMod lt S (leadingWord lt hbig) s_big (q_in.subst s_small) := by
    rw [congruentMod_iff] at hcomp ⊢; simpa [inclusionComp_def] using hcomp
  have hqout_word : q_out.substWord (leadingWord lt hbig) = w := OperatedWord.toLetters_injective <|
    by rw [toLetters_wrapLetters_substWord]; simpa [q_out, List.append_assoc] using hw.symm
  have hcong_out := congruentMod_subst q_out hcong_in
  rw [hqout_word, ← OperatedContext.subst_comp, subst_wrapLetters_comp_wrapLetters] at hcong_out
  exact hcong_out

private lemma congruentMod_nested_top_aux {R : Type u} {X : Type v} [CommRing R]
    {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]
    {S : Set (FreeOperatedAlgebra R X)} (hGS : IsOperatedGrobnerShirshovBasis lt S)
    {s₁ s₂ : FreeOperatedAlgebra R X} (hs₁S : s₁ ∈ S) (hs₂S : s₂ ∈ S)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) {pre₁ post₁ pre₂ post₂ : List (OperatedLetter X)}
    {u₀ : OperatedWord X} {q₁' : OperatedContext X} {w : OperatedWord X}
    (hw₁ : w.toLetters = pre₁ ++ [.op u₀] ++ post₁) (hu₀ : u₀ = q₁'.substWord (leadingWord lt hs₁))
    (hw₂ : w.toLetters = pre₂ ++ (leadingWord lt hs₂).toLetters ++ post₂) : CongruentMod lt S w
      ((wrapLetters pre₁ post₁ (.op q₁')).subst s₁) ((wrapLetters pre₂ post₂ .hole).subst s₂) := by
  let u₁ := leadingWord lt hs₁; let u₂ := leadingWord lt hs₂; change u₀ = q₁'.substWord u₁ at hu₀
  have h12 : pre₁ ++ ([.op u₀] ++ post₁) = pre₂ ++ (u₂.toLetters ++ post₂) := by
    rw [← List.append_assoc, ← hw₁, hw₂, List.append_assoc]
  by_cases hlt : pre₁.length < pre₂.length
  · rcases list_split_cons_of_append_eq_of_length_lt hlt h12 with ⟨c, mid, rfl, hr⟩
    simp only [List.cons_append, List.cons.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
    have hdisj : w.toLetters = pre₁ ++ ((OperatedContext.op q₁').substWord u₁).toLetters ++
        mid ++ ((OperatedContext.hole : OperatedContext X).substWord u₂).toLetters ++ post₂ := by
      rw [hw₁]; simp only [OperatedContext.substWord_op, OperatedWord.toLetters_op,
        OperatedContext.substWord_hole, List.cons_append, List.append_assoc]; rw [← hu₀]
    have hd := congruentMod_disjoint_holes (fun _ ↦ hGS.isMonic) hs₁S hs₂S hs₁ hs₂ pre₁ mid post₂
      (.op q₁') .hole hdisj
    have heq₁ : mid ++ ((OperatedContext.hole : OperatedContext X).substWord u₂).toLetters ++
        post₂ = mid ++ (u₂.toLetters ++ post₂) := by
      simp only [OperatedContext.substWord_hole, List.append_assoc]
    have heq₂ : pre₁ ++ ((OperatedContext.op q₁').substWord u₁).toLetters ++ mid =
        pre₁ ++ OperatedLetter.op u₀ :: mid := by
      simp only [OperatedContext.substWord_op, OperatedWord.toLetters_op, List.append_assoc,
        List.singleton_append]; rw [← hu₀]
    rw [heq₁, heq₂] at hd; exact hd
  · have hle : pre₂.length ≤ pre₁.length := Nat.not_lt.mp hlt
    rcases list_split_of_append_eq_of_length_le hle h12.symm with ⟨mid₁, rfl, hr⟩
    by_cases hlen₂ : u₂.toLetters.length ≤ mid₁.length
    · rcases list_split_of_append_eq_of_length_le hlen₂ hr with ⟨mid, rfl, hr'⟩
      have hdisj : w.toLetters = pre₂ ++
          ((OperatedContext.hole : OperatedContext X).substWord u₂).toLetters ++ mid ++
          ((OperatedContext.op q₁').substWord u₁).toLetters ++ post₁ := by
        rw [hw₂, hr']; simp only [OperatedContext.substWord_hole, OperatedContext.substWord_op,
          OperatedWord.toLetters_op, List.append_assoc]; rw [← hu₀]
      have hd := congruentMod_disjoint_holes (fun _ ↦ hGS.isMonic) hs₂S hs₁S hs₂ hs₁ pre₂ mid post₁
        .hole (.op q₁') hdisj
      have heq₁ : mid ++ ((OperatedContext.op q₁').substWord u₁).toLetters ++ post₁ = post₂ := by
        rw [hr']; simp only [OperatedContext.substWord_op, OperatedWord.toLetters_op,
          List.append_assoc]; rw [← hu₀]
      have heq₂ : pre₂ ++ ((OperatedContext.hole : OperatedContext X).substWord u₂).toLetters ++
          mid = pre₂ ++ (u₂.toLetters ++ mid) := by
        simp only [OperatedContext.substWord_hole, List.append_assoc]
      rw [heq₁, heq₂] at hd; exact congruentMod_symm hd
    · have hlt₂ : mid₁.length < u₂.toLetters.length := by omega
      rcases list_split_cons_of_append_eq_of_length_lt hlt₂ hr.symm with ⟨c, mid₂, hu₂_eq, hr''⟩
      simp only [List.cons_append, List.cons.injEq] at hr''; rcases hr'' with ⟨rfl, rfl⟩
      have hqin : (wrapLetters mid₁ mid₂ (.op q₁')).substWord u₁ = u₂ :=
        OperatedWord.toLetters_injective <| by
          rw [toLetters_wrapLetters_substWord, hu₂_eq]
          simp only [OperatedContext.substWord_op, OperatedWord.toLetters_op,
            List.singleton_append, List.append_assoc]; rw [← hu₀]
      exact congruentMod_symm <| congruentMod_of_inclusionComp_wrap hGS hs₂S hs₁S hs₂ hs₁
        pre₂ post₂ mid₁ mid₂ (.op q₁') hw₂ hqin

private lemma congruentMod_top_top_aux {R : Type u} {X : Type v} [CommRing R]
    {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]
    {S : Set (FreeOperatedAlgebra R X)} (hGS : IsOperatedGrobnerShirshovBasis lt S)
    {s₁ s₂ : FreeOperatedAlgebra R X} (hs₁S : s₁ ∈ S) (hs₂S : s₂ ∈ S) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    {pre₁ post₁ pre₂ post₂ : List (OperatedLetter X)} {w : OperatedWord X}
    (hw₁ : w.toLetters = pre₁ ++ (leadingWord lt hs₁).toLetters ++ post₁)
    (hw₂ : w.toLetters = pre₂ ++ (leadingWord lt hs₂).toLetters ++ post₂)
    (hlen : pre₁.length ≤ pre₂.length) : CongruentMod lt S w
      ((wrapLetters pre₁ post₁ .hole).subst s₁) ((wrapLetters pre₂ post₂ .hole).subst s₂) := by
  let u₁ := leadingWord lt hs₁; let u₂ := leadingWord lt hs₂
  have h12 : pre₁ ++ (u₁.toLetters ++ post₁) = pre₂ ++ (u₂.toLetters ++ post₂) := by
    rw [← List.append_assoc, ← hw₁, hw₂, List.append_assoc]
  rcases list_split_of_append_eq_of_length_le hlen h12 with ⟨mid₁, rfl, hr⟩
  by_cases hdisj_len : u₁.toLetters.length ≤ mid₁.length
  · rcases list_split_of_append_eq_of_length_le hdisj_len hr with ⟨mid, rfl, hr'⟩
    have hdisj : w.toLetters = pre₁ ++
        ((OperatedContext.hole : OperatedContext X).substWord u₁).toLetters ++ mid ++
        ((OperatedContext.hole : OperatedContext X).substWord u₂).toLetters ++ post₂ := by
      rw [hw₁, hr']; simp only [OperatedContext.substWord_hole, List.append_assoc]; rfl
    have hd := congruentMod_disjoint_holes (fun _ ↦ hGS.isMonic) hs₁S hs₂S hs₁ hs₂ pre₁ mid post₂
      .hole .hole hdisj
    have heq₁ : mid ++ ((OperatedContext.hole : OperatedContext X).substWord u₂).toLetters ++
        post₂ = post₁ := by rw [hr']; simp only [OperatedContext.substWord_hole, List.append_assoc]
    have heq₂ : pre₁ ++ ((OperatedContext.hole : OperatedContext X).substWord u₁).toLetters ++
        mid = pre₁ ++ (u₁.toLetters ++ mid) := by
      simp only [OperatedContext.substWord_hole, List.append_assoc]
    rw [heq₁, heq₂] at hd; exact hd
  · have hlt₁ : mid₁.length < u₁.toLetters.length := by omega
    by_cases hsub_len : mid₁.length + u₂.toLetters.length ≤ u₁.toLetters.length
    · have hr' : (mid₁ ++ u₂.toLetters) ++ post₂ = u₁.toLetters ++ post₁ := by
        simpa [List.append_assoc] using hr.symm
      have hlen' : (mid₁ ++ u₂.toLetters).length ≤ u₁.toLetters.length := by
        simpa [List.length_append] using hsub_len
      rcases list_split_of_append_eq_of_length_le hlen' hr' with ⟨mid₂, hu₁_eq, rfl⟩
      have hqin : (wrapLetters mid₁ mid₂ .hole).substWord u₂ = u₁ :=
        OperatedWord.toLetters_injective <| by
          rw [toLetters_wrapLetters_substWord]; simpa [List.append_assoc] using hu₁_eq.symm
      exact congruentMod_of_inclusionComp_wrap hGS hs₁S hs₂S hs₁ hs₂ pre₁ post₁ mid₁ mid₂ .hole
        hw₁ hqin
    · have hr' : mid₁ ++ (u₂.toLetters ++ post₂) = u₁.toLetters ++ post₁ := hr.symm
      rcases list_split_cons_of_append_eq_of_length_lt hlt₁ hr' with ⟨c, ov, hu₁_eq, hr''⟩
      have hl₁ : u₁.toLetters.length = mid₁.length + (c :: ov).length := by
        rw [hu₁_eq, List.length_append]
      have hcov_lt : (c :: ov).length < u₂.toLetters.length := by
        rw [hl₁] at hsub_len; omega
      rcases list_split_cons_of_append_eq_of_length_lt hcov_lt hr''.symm with ⟨d, tail, hu₂_eq, rfl⟩
      have hl₂ : u₂.toLetters.length = (c :: ov).length + (d :: tail).length := by
        rw [hu₂_eq, List.length_append]
      by_cases hmid₁_nil : mid₁ = []
      · subst hmid₁_nil
        simp only [List.nil_append] at hu₁_eq
        have hqin : (wrapLetters [] (d :: tail) .hole).substWord u₁ = u₂ :=
          OperatedWord.toLetters_injective <| by
            rw [toLetters_wrapLetters_substWord]
            simp [hu₁_eq, hu₂_eq]
        simpa using congruentMod_symm <| congruentMod_of_inclusionComp_wrap hGS hs₂S hs₁S hs₂ hs₁
          pre₁ post₂ [] (d :: tail) .hole (by simpa using hw₂) hqin
      · have hmid₁_ne : mid₁ ≠ [] := hmid₁_nil
        let ν := OperatedWord.ofLetters mid₁ hmid₁_ne
        let μ := OperatedWord.ofLetters (d :: tail) (List.cons_ne_nil d tail); let w₀ := u₁ * μ
        have hνu₂ : ν * u₂ = w₀ := OperatedWord.toLetters_injective <| by
          simp [ν, μ, w₀, hu₁_eq, hu₂_eq, List.append_assoc]
        have hlen_w₀ : w₀.wordLength < u₁.wordLength + u₂.wordLength := by
          rw [← OperatedWord.length_toLetters, ← OperatedWord.length_toLetters,
            ← OperatedWord.length_toLetters]
          simp only [w₀, OperatedWord.toLetters_mul, μ, OperatedWord.toLetters_ofLetters,
            List.length_append]
          rw [hl₁, hl₂] at hsub_len ⊢
          omega
        have hcomp := hGS.intersection_congruentMod hs₁S hs₂S hs₁ hs₂ μ ν w₀ rfl hνu₂ hlen_w₀
        have hcong_w₀ : CongruentMod lt S w₀ (s₁ * monomial μ 1) (monomial ν 1 * s₂) := by
          rw [congruentMod_iff] at hcomp ⊢; simpa [intersectionComp_def] using hcomp
        let q_out := wrapLetters pre₁ post₂ .hole
        have hqout_word : q_out.substWord w₀ = w := OperatedWord.toLetters_injective <| by
          rw [toLetters_wrapLetters_substWord]
          simpa [q_out, w₀, μ, u₁, List.append_assoc] using hw₁.symm
        have hcong_out := congruentMod_subst q_out hcong_w₀; rw [hqout_word] at hcong_out
        have hqout_left : q_out.subst (s₁ * monomial μ 1) =
            (wrapLetters pre₁ ((d :: tail) ++ post₂) .hole).subst s₁ := by
          have hright : s₁ * monomial μ 1 = (wrapLetters [] (d :: tail) .hole).subst s₁ := by
            simp [wrapLetters, wrapLeft, wrapRight, μ]
          rw [hright, ← OperatedContext.subst_comp, subst_wrapLetters_comp_wrapLetters,
            List.append_nil]
        have hqout_right : q_out.subst (monomial ν 1 * s₂) =
            (wrapLetters (pre₁ ++ mid₁) post₂ .hole).subst s₂ := by
          have hleft : monomial ν 1 * s₂ = (wrapLetters mid₁ [] .hole).subst s₂ := by
            generalize hm : mid₁ = m at hmid₁_ne ν
            cases m with
            | nil => exact absurd rfl hmid₁_ne
            | cons b bs => simp [wrapLetters, wrapLeft, wrapRight, ν]
          rw [hleft, ← OperatedContext.subst_comp, subst_wrapLetters_comp_wrapLetters,
            List.nil_append]
        rw [hqout_left, hqout_right] at hcong_out; exact hcong_out

private lemma congruentMod_nested_nested_disjoint {R : Type u} {X : Type v} [CommRing R]
    {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]
    {S : Set (FreeOperatedAlgebra R X)} (hmonic : ∀ s ∈ S, IsMonic lt s)
    {s₁ s₂ : FreeOperatedAlgebra R X} (hs₁S : s₁ ∈ S) (hs₂S : s₂ ∈ S) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    {pre₁ post₁ pre₂ post₂ : List (OperatedLetter X)}
    {u₀₁ u₀₂ : OperatedWord X} {q₁' q₂' : OperatedContext X} {w : OperatedWord X}
    (hw₁ : w.toLetters = pre₁ ++ [.op u₀₁] ++ post₁)
    (hu₀₁ : u₀₁ = q₁'.substWord (leadingWord lt hs₁))
    (hw₂ : w.toLetters = pre₂ ++ [.op u₀₂] ++ post₂)
    (hu₀₂ : u₀₂ = q₂'.substWord (leadingWord lt hs₂)) (hlt : pre₁.length < pre₂.length) :
    CongruentMod lt S w ((wrapLetters pre₁ post₁ (.op q₁')).subst s₁)
      ((wrapLetters pre₂ post₂ (.op q₂')).subst s₂) := by
  have h12 : pre₁ ++ ([.op u₀₁] ++ post₁) = pre₂ ++ ([.op u₀₂] ++ post₂) := by
    rw [← List.append_assoc, ← hw₁, hw₂, List.append_assoc]
  rcases list_split_cons_of_append_eq_of_length_lt hlt h12 with ⟨c, mid, rfl, hr⟩
  simp only [List.cons_append, List.cons.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
  have hdisj : w.toLetters = pre₁ ++
      ((OperatedContext.op q₁').substWord (leadingWord lt hs₁)).toLetters ++ mid ++
      ((OperatedContext.op q₂').substWord (leadingWord lt hs₂)).toLetters ++ post₂ := by
    rw [hw₁]; simp only [OperatedContext.substWord_op, OperatedWord.toLetters_op,
      List.nil_append, List.cons_append, List.append_assoc]; rw [← hu₀₁, ← hu₀₂]
  have hd := congruentMod_disjoint_holes hmonic hs₁S hs₂S hs₁ hs₂ pre₁ mid post₂
    (.op q₁') (.op q₂') hdisj
  have heq₁ : mid ++ ((OperatedContext.op q₂').substWord (leadingWord lt hs₂)).toLetters ++
      post₂ = mid ++ OperatedLetter.op u₀₂ :: ([] ++ post₂) := by
    simp only [OperatedContext.substWord_op, OperatedWord.toLetters_op,
      List.nil_append, List.cons_append, List.append_assoc]; rw [← hu₀₂]
  have heq₂ : pre₁ ++ ((OperatedContext.op q₁').substWord (leadingWord lt hs₁)).toLetters ++
      mid = pre₁ ++ OperatedLetter.op u₀₁ :: mid := by
    simp only [OperatedContext.substWord_op, OperatedWord.toLetters_op, List.append_assoc,
      List.singleton_append]; rw [← hu₀₁]
  rw [heq₁, heq₂] at hd; exact hd

/-- **Peak-Word Reduction Lemma**: if `S` is an operated Gröbner–Shirshov basis with respect to a
monomial operated order `lt`, and two context substitutions `q₁.subst s₁` and `q₂.subst s₂`
(`s₁, s₂ ∈ S`) have the same leading word `q₁.substWord (leadingWord lt hs₁) = w =
q₂.substWord (leadingWord lt hs₂)`, then `q₁.subst s₁` and `q₂.subst s₂` are congruent modulo
`S` strictly below `w`. -/
theorem congruentMod_subst_of_substWord_eq {R : Type u} {X : Type v} [CommRing R]
    {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]
    {S : Set (FreeOperatedAlgebra R X)} (hGS : IsOperatedGrobnerShirshovBasis lt S)
    {s₁ s₂ : FreeOperatedAlgebra R X} (hs₁S : s₁ ∈ S) (hs₂S : s₂ ∈ S) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (q₁ q₂ : OperatedContext X) {w : OperatedWord X}
    (hq₁ : q₁.substWord (leadingWord lt hs₁) = w) (hq₂ : q₂.substWord (leadingWord lt hs₂) = w) :
    CongruentMod lt S w (q₁.subst s₁) (q₂.subst s₂) := by
  have hmain : ∀ (d : ℕ) (w : OperatedWord X), w.rDegree = d →
      ∀ {s₁ s₂ : FreeOperatedAlgebra R X}, s₁ ∈ S → s₂ ∈ S →
        ∀ (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (q₁ q₂ : OperatedContext X),
        q₁.substWord (leadingWord lt hs₁) = w → q₂.substWord (leadingWord lt hs₂) = w →
        CongruentMod lt S w (q₁.subst s₁) (q₂.subst s₂) := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro w hdeg s₁ s₂ hs₁S hs₂S hs₁ hs₂ q₁ q₂ hq₁ hq₂
      generalize hd₁ : decomposeContext q₁ (leadingWord lt hs₁) = cs₁
      generalize hd₂ : decomposeContext q₂ (leadingWord lt hs₂) = cs₂
      cases cs₁ with
      | top pre₁ post₁ hw₁ =>
        rw [subst_eq_of_decomposeContext_top q₁ (leadingWord lt hs₁) hd₁]; rw [hq₁] at hw₁
        cases cs₂ with
        | top pre₂ post₂ hw₂ =>
          rw [subst_eq_of_decomposeContext_top q₂ (leadingWord lt hs₂) hd₂]; rw [hq₂] at hw₂
          by_cases hlen : pre₁.length ≤ pre₂.length
          · exact congruentMod_top_top_aux hGS hs₁S hs₂S hs₁ hs₂ hw₁ hw₂ hlen
          · exact congruentMod_symm <|
              congruentMod_top_top_aux hGS hs₂S hs₁S hs₂ hs₁ hw₂ hw₁ (Nat.le_of_not_ge hlen)
        | nested pre₂ u₀₂ post₂ q₂' hw₂ hu₀₂ =>
          rw [subst_eq_of_decomposeContext_nested q₂ (leadingWord lt hs₂) hd₂]; rw [hq₂] at hw₂
          exact congruentMod_symm <| congruentMod_nested_top_aux hGS hs₂S hs₁S hs₂ hs₁ hw₂ hu₀₂ hw₁
      | nested pre₁ u₀₁ post₁ q₁' hw₁ hu₀₁ =>
        rw [subst_eq_of_decomposeContext_nested q₁ (leadingWord lt hs₁) hd₁]; rw [hq₁] at hw₁
        cases cs₂ with
        | top pre₂ post₂ hw₂ =>
          rw [subst_eq_of_decomposeContext_top q₂ (leadingWord lt hs₂) hd₂]; rw [hq₂] at hw₂
          exact congruentMod_nested_top_aux hGS hs₁S hs₂S hs₁ hs₂ hw₁ hu₀₁ hw₂
        | nested pre₂ u₀₂ post₂ q₂' hw₂ hu₀₂ =>
          rw [subst_eq_of_decomposeContext_nested q₂ (leadingWord lt hs₂) hd₂]; rw [hq₂] at hw₂
          have h12 : pre₁ ++ ([.op u₀₁] ++ post₁) = pre₂ ++ ([.op u₀₂] ++ post₂) := by
            rw [← List.append_assoc, ← hw₁, hw₂, List.append_assoc]
          by_cases heq : pre₁.length = pre₂.length
          · rcases list_append_inj_of_length_eq heq h12 with ⟨rfl, hr⟩
            simp only [List.cons_append, List.cons.injEq, OperatedLetter.op.injEq] at hr
            rcases hr with ⟨rfl, rfl⟩; have hu₀_deg : u₀₁.rDegree < d := by
              have hsum := OperatedWord.sum_map_rDegree_toLetters w
              rw [hw₁, List.map_append, List.map_append, List.sum_append, List.sum_append] at hsum
              simp only [List.map_cons, List.map_nil, OperatedLetter.rDegree_op, List.sum_cons,
                List.sum_nil, add_zero] at hsum; omega
            have hcong_u₀ := ih u₀₁.rDegree hu₀_deg u₀₁ rfl hs₁S hs₂S hs₁ hs₂ q₁' q₂'
              hu₀₁.symm hu₀₂.symm
            let q_out := wrapLetters pre₁ post₁ (.op .hole)
            have hqout_word : q_out.substWord u₀₁ = w := OperatedWord.toLetters_injective <| by
              rw [toLetters_wrapLetters_substWord]; simpa [q_out, List.append_assoc] using hw₁.symm
            have hcong_out := congruentMod_subst q_out hcong_u₀
            rw [hqout_word, ← OperatedContext.subst_comp, wrapLetters_comp_inner,
              ← OperatedContext.subst_comp, wrapLetters_comp_inner] at hcong_out
            simpa only [OperatedContext.op_comp, OperatedContext.hole_comp,
              List.nil_append] using hcong_out
          · by_cases hlt : pre₁.length < pre₂.length
            · exact congruentMod_nested_nested_disjoint (fun _ ↦ hGS.isMonic) hs₁S hs₂S hs₁ hs₂
                hw₁ hu₀₁ hw₂ hu₀₂ hlt
            · exact congruentMod_symm <| congruentMod_nested_nested_disjoint (fun _ ↦ hGS.isMonic)
                hs₂S hs₁S hs₂ hs₁ hw₂ hu₀₂ hw₁ hu₀₁ (by omega)
  exact hmain w.rDegree w rfl hs₁S hs₂S hs₁ hs₂ q₁ q₂ hq₁ hq₂

/-- **Composition–Diamond Lemma (Part 1)**: if `S` is an operated Gröbner–Shirshov basis with
respect to a monomial operated order `lt` over a commutative ring `R`, then the leading
word of every nonzero element `f ∈ OperatedIdeal.span R op S` has the form
`q.substWord (leadingWord lt hs)` for some `q : OperatedContext X` and `s ∈ S`. -/
theorem exists_substWord_leadingWord_of_mem_ideal_span
    {R : Type u} {X : Type v} [CommRing R]
    {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]
    {S : Set (FreeOperatedAlgebra R X)} (hGS : IsOperatedGrobnerShirshovBasis lt S)
    {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) (hf_mem : f ∈ OperatedIdeal.span R op S) :
    ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X) (_ : s ∈ S) (hs : s ≠ 0),
      leadingWord lt hf = q.substWord (leadingWord lt hs) := by
  classical
  have hwf : ∀ (w : OperatedWord X) (f : FreeOperatedAlgebra R X) (hf : f ≠ 0),
      (∃ (d : FreeOperatedAlgebra R X →₀ R), f = d.sum (fun g r ↦ r • g) ∧
        ∀ g ∈ d.support, ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X)
          (_ : s ∈ S) (hs0 : s ≠ 0), q.subst s = g ∧
          (q.substWord (leadingWord lt hs0) = w ∨ lt (q.substWord (leadingWord lt hs0)) w)) →
      ∃ (q₀ : OperatedContext X) (s₀ : FreeOperatedAlgebra R X) (_ : s₀ ∈ S) (hs₀ : s₀ ≠ 0),
        leadingWord lt hf = q₀.substWord (leadingWord lt hs₀) := by
    intro w; refine (@IsWellOrder.wf _ lt _).induction w
      (C := fun w ↦ ∀ (f : FreeOperatedAlgebra R X) (hf : f ≠ 0),
        (∃ (d : FreeOperatedAlgebra R X →₀ R), f = d.sum (fun g r ↦ r • g) ∧
          ∀ g ∈ d.support, ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X)
            (_ : s ∈ S) (hs0 : s ≠ 0), q.subst s = g ∧
            (q.substWord (leadingWord lt hs0) = w ∨ lt (q.substWord (leadingWord lt hs0)) w)) →
        ∃ (q₀ : OperatedContext X) (s₀ : FreeOperatedAlgebra R X) (_ : s₀ ∈ S) (hs₀ : s₀ ≠ 0),
          leadingWord lt hf = q₀.substWord (leadingWord lt hs₀))
      fun w ih f hf ⟨d, hf_eq, hd_spec⟩ ↦ ?_
    choose q s hsS hs0 hqs hw_bound using fun g (hg : g ∈ d.support) ↦ hd_spec g hg
    by_cases hcoeff : f.coeff w ≠ 0
    · have hw_supp : w ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hcoeff
      have hmax : ∀ u ∈ f.coeff.support, u ≠ w → lt u w := by
        intro u hu hne; rw [Finsupp.mem_support_iff] at hu
        have hex_g : ∃ g ∈ d.support, g.coeff u ≠ 0 := by
          by_contra hno; push Not at hno; apply hu; rw [hf_eq, Finsupp.sum, coeff_finset_sum]
          exact Finset.sum_eq_zero fun g hg ↦ by simp [hno g hg]
        rcases hex_g with ⟨g, hg, hgu⟩
        have hg_ne : g ≠ 0 := by rw [← hqs g hg]; exact (q g hg).subst_ne_zero (hs0 g hg)
        have hglw : leadingWord lt hg_ne = (q g hg).substWord (leadingWord lt (hs0 g hg)) := by
          have h1 : leadingWord lt hg_ne = leadingWord lt ((q g hg).subst_ne_zero (hs0 g hg)) := by
            congr 1; exact (hqs g hg).symm
          rw [h1, leadingWord_subst]
        rcases le_leadingWord_of_mem_support lt hg_ne (Finsupp.mem_support_iff.mpr hgu) with
          heq | hlt
        · rw [hglw] at heq; rcases hw_bound g hg with hw_eq | hw_lt
          · exact absurd (heq.trans hw_eq) hne
          · exact heq ▸ hw_lt
        · rw [hglw] at hlt; rcases hw_bound g hg with hw_eq | hw_lt
          · exact hw_eq ▸ hlt
          · exact trans_of lt hlt hw_lt
      have hex_g₀ : ∃ (g₀ : FreeOperatedAlgebra R X) (hg₀ : g₀ ∈ d.support),
          (q g₀ hg₀).substWord (leadingWord lt (hs0 g₀ hg₀)) = w := by
        by_contra hno; push Not at hno; apply hcoeff; rw [hf_eq, Finsupp.sum, coeff_finset_sum]
        refine Finset.sum_eq_zero fun g hg ↦ ?_
        have hw_lt : lt ((q g hg).substWord (leadingWord lt (hs0 g hg))) w :=
          (hw_bound g hg).resolve_left (hno g hg)
        rw [← leadingWord_subst lt (q g hg) (hs0 g hg)] at hw_lt; have hg_w : g.coeff w = 0 := by
          rw [← hqs g hg]
          exact coeff_eq_zero_of_lt_leadingWord lt ((q g hg).subst_ne_zero (hs0 g hg)) hw_lt
        simp [hg_w]
      rcases hex_g₀ with ⟨g₀, hg₀, hg₀_eq⟩; exact ⟨q g₀ hg₀, s g₀ hg₀, hsS g₀ hg₀, hs0 g₀ hg₀,
        (leadingWord_eq_of_mem_support_of_forall_lt lt hf hw_supp hmax).trans hg₀_eq.symm⟩
    · push Not at hcoeff; let J := d.support.attach
      let J_top := J.filter fun j ↦ (q j.1 j.2).substWord (leadingWord lt (hs0 j.1 j.2)) = w
      let J_low := J.filter fun j ↦ (q j.1 j.2).substWord (leadingWord lt (hs0 j.1 j.2)) ≠ w
      have hsum_top : ∑ j ∈ J_top, d j.1 = 0 := by
        have h0 : f.coeff w = 0 := hcoeff
        rw [hf_eq, Finsupp.sum, ← Finset.sum_attach, coeff_finset_sum,
          ← Finset.sum_filter_add_sum_filter_not J
            (fun j ↦ (q j.1 j.2).substWord (leadingWord lt (hs0 j.1 j.2)) = w)] at h0
        have hlow_zero : ∑ j ∈ J_low, (d j.1 • j.1).coeff w = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_; simp only [J_low, Finset.mem_filter] at hj
          have hw_lt : lt ((q j.1 j.2).substWord (leadingWord lt (hs0 j.1 j.2))) w :=
            (hw_bound j.1 j.2).resolve_left hj.2
          rw [← leadingWord_subst lt (q j.1 j.2) (hs0 j.1 j.2)] at hw_lt
          have hj_w : j.1.coeff w = 0 := by
            rw [← hqs j.1 j.2]; exact coeff_eq_zero_of_lt_leadingWord lt
              ((q j.1 j.2).subst_ne_zero (hs0 j.1 j.2)) hw_lt
          simp [hj_w]
        have htop_eq : ∑ j ∈ J_top, (d j.1 • j.1).coeff w = ∑ j ∈ J_top, d j.1 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [J_top, Finset.mem_filter] at hj; change d j.1 * j.1.coeff w = d j.1
          rw [← hqs j.1 j.2, ← hj.2, OperatedContext.coeff_subst_substWord, ← leadingCoeff_def,
            (hGS.isMonic (hsS j.1 j.2)).leadingCoeff_eq_one, mul_one]
        change ∑ j ∈ J_top, (d j.1 • j.1).coeff w + ∑ j ∈ J_low, (d j.1 • j.1).coeff w = 0 at h0
        rw [htop_eq, hlow_zero, add_zero] at h0; exact h0
      have hf_cong : CongruentMod lt S w f 0 := by
        rw [congruentMod_iff, sub_zero, hf_eq, Finsupp.sum, ← Finset.sum_attach,
          ← Finset.sum_filter_add_sum_filter_not J
            (fun j ↦ (q j.1 j.2).substWord (leadingWord lt (hs0 j.1 j.2)) = w)]
        refine Submodule.add_mem _ ?_ ?_
        · change ∑ j ∈ J_top, d j.1 • j.1 ∈ _
          by_cases htop_ne : J_top.Nonempty
          · rcases htop_ne with ⟨j₀, hj₀⟩; have hj₀_w := (Finset.mem_filter.mp hj₀).2
            have hrew : ∑ j ∈ J_top, d j.1 • j.1 =
                (∑ j ∈ J_top, d j.1) • j₀.1 + ∑ j ∈ J_top, d j.1 • (j.1 - j₀.1) := by
              rw [Finset.sum_smul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_add, add_sub_cancel]
            rw [hrew, hsum_top, zero_smul, zero_add]
            refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
            have hj_w := (Finset.mem_filter.mp hj).2; rw [← hqs j.1 j.2, ← hqs j₀.1 j₀.2]
            exact (congruentMod_iff lt S w _ _).mp <|
              congruentMod_subst_of_substWord_eq hGS (hsS j.1 j.2) (hsS j₀.1 j₀.2)
                (hs0 j.1 j.2) (hs0 j₀.1 j₀.2) (q j.1 j.2) (q j₀.1 j₀.2) hj_w hj₀_w
          · rw [Finset.not_nonempty_iff_eq_empty] at htop_ne
            rw [htop_ne, Finset.sum_empty]; exact Submodule.zero_mem _
        · change ∑ j ∈ J_low, d j.1 • j.1 ∈ _
          refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
          simp only [J_low, Finset.mem_filter] at hj
          exact Submodule.subset_span ⟨q j.1 j.2, s j.1 j.2, hsS j.1 j.2, hs0 j.1 j.2,
            (hw_bound j.1 j.2).resolve_left hj.2, hqs j.1 j.2⟩
      rw [congruentMod_iff, sub_zero, Submodule.mem_span_set] at hf_cong
      rcases hf_cong with ⟨d', hd'_supp, rfl⟩; have hd'_ne : d'.support.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [Finsupp.sum, hemp, Finset.sum_empty] at hf; exact hf rfl
      have hex' : ∀ g ∈ d'.support, ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X)
          (_ : s ∈ S) (hs0 : s ≠ 0), lt (q.substWord (leadingWord lt hs0)) w ∧ q.subst s = g :=
        fun g hg ↦ hd'_supp (Finset.mem_coe.mpr hg)
      choose q' s' hs'S hs'0 hlt' hq's' using hex'
      let K := d'.support.attach
      let w' := @Finset.max' (OperatedWord X) (IsWellOrder.linearOrder lt)
        (K.image fun k ↦ (q' k.1 k.2).substWord (leadingWord lt (hs'0 k.1 k.2)))
        (hd'_ne.attach.image _)
      have hw'_lt : lt w' w := by
        dsimp only [w']; rcases Finset.mem_image.mp (@Finset.max'_mem (OperatedWord X)
          (IsWellOrder.linearOrder lt) _ _) with ⟨k, _, hk⟩
        rw [← hk]; exact hlt' k.1 k.2
      refine ih w' hw'_lt (d'.sum fun g r ↦ r • g) hf ⟨d', rfl, fun g hg ↦
        ⟨q' g hg, s' g hg, hs'S g hg, hs'0 g hg, hq's' g hg, ?_⟩⟩
      exact eq_or_lt_finset_max' (lt := lt)
        (s := K.image fun k ↦ (q' k.1 k.2).substWord (leadingWord lt (hs'0 k.1 k.2)))
        (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨g, hg⟩)) _
  rw [OperatedIdeal.mem_span_iff, Submodule.mem_span_set] at hf_mem
  rcases hf_mem with ⟨d₀, hd₀_supp, rfl⟩
  have hex₀ : ∀ g ∈ d₀.support, ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X),
      s ∈ S ∧ q.subst s = g := fun g hg ↦ hd₀_supp (Finset.mem_coe.mpr hg)
  choose q₀ s₀ hs₀S hq₀s₀ using hex₀
  let d := d₀.erase (0 : FreeOperatedAlgebra R X)
  have hf_eq : d₀.sum (fun g r ↦ r • g) = d.sum (fun g r ↦ r • g) := by
    simp only [Finsupp.sum, d]
    symm
    refine Finset.sum_subset_zero_on_sdiff
      (Finsupp.support_erase.subset.trans
        (Finset.erase_subset (0 : FreeOperatedAlgebra R X) d₀.support))
      (fun g hg ↦ ?_) (fun g hg ↦ ?_)
    · rw [Finset.mem_sdiff, Finsupp.support_erase, Finset.mem_erase, not_and_or] at hg
      have hg0 : g = 0 := by
        rcases hg.2 with hne | hnot_supp
        · exact Classical.not_not.mp hne
        · exact absurd hg.1 hnot_supp
      subst hg0
      exact smul_zero _
    · rw [Finsupp.support_erase, Finset.mem_erase] at hg
      rw [Finsupp.erase_ne hg.1]
  have hd_spec : ∀ g ∈ d.support, ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X)
      (_ : s ∈ S) (_ : s ≠ 0), q.subst s = g := by
    intro g hg
    have hg' : g ∈ d.support := hg
    rw [show d = d₀.erase (0 : FreeOperatedAlgebra R X) from rfl, Finsupp.support_erase,
      Finset.mem_erase] at hg'
    refine ⟨q₀ g hg'.2, s₀ g hg'.2, hs₀S g hg'.2, ?_, hq₀s₀ g hg'.2⟩
    intro hs_zero; apply hg'.1; rw [← hq₀s₀ g hg'.2, hs_zero, map_zero]
  have hf_d : d.sum (fun g r ↦ r • g) ≠ 0 := hf_eq ▸ hf; have hd_ne : d.support.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [Finsupp.sum, hemp, Finset.sum_empty] at hf_d; exact hf_d rfl
  choose q₁ s₁ hs₁S hs₁0 hq₁s₁ using hd_spec
  let K := d.support.attach; let w₀ := @Finset.max' (OperatedWord X) (IsWellOrder.linearOrder lt)
    (K.image fun k ↦ (q₁ k.1 k.2).substWord (leadingWord lt (hs₁0 k.1 k.2))) (hd_ne.attach.image _)
  have hlw_eq : leadingWord lt hf = leadingWord lt hf_d := by congr 1
  rw [hlw_eq]
  refine hwf w₀ (d.sum fun g r ↦ r • g) hf_d ⟨d, rfl, fun g hg ↦
    ⟨q₁ g hg, s₁ g hg, hs₁S g hg, hs₁0 g hg, hq₁s₁ g hg, ?_⟩⟩
  exact eq_or_lt_finset_max' (lt := lt)
    (s := K.image fun k ↦ (q₁ k.1 k.2).substWord (leadingWord lt (hs₁0 k.1 k.2)))
    (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨g, hg⟩)) _

/-- **Composition–Diamond Lemma (Part 2)**: over a commutative ring `R`, for any
operated Gröbner–Shirshov basis `S` with respect to a monomial operated order `lt`,
`FreeOperatedAlgebra R X` decomposes as the internal direct sum of the `R`-span of the
`S`-irreducible monomials and the generated operated ideal `OperatedIdeal.span R op S`. -/
theorem isCompl_span_irrWords_ideal_span {R : Type u} {X : Type v} [CommRing R]
    {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]
    {S : Set (FreeOperatedAlgebra R X)} (hGS : IsOperatedGrobnerShirshovBasis lt S) :
    IsCompl (Submodule.span R ((fun u : OperatedWord X ↦ monomial u (1 : R)) '' irrWords lt S))
      (OperatedIdeal.span R op S).toSubmodule := by
  let N := Submodule.span R ((fun u : OperatedWord X ↦ monomial u (1 : R)) '' irrWords lt S)
  let I := (OperatedIdeal.span R op S).toSubmodule
  change IsCompl N I; rw [isCompl_iff]; refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro f hfN hfI; by_contra hf0
    have hsupp_irr : ∀ g ∈ N, ∀ u ∈ g.coeff.support, u ∈ irrWords lt S := by
      intro g hg; induction hg using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨v, hv, rfl⟩; intro u hu; rw [Finsupp.mem_support_iff] at hu
        by_cases huv : v = u
        · exact huv ▸ hv
        · exact absurd (coeff_monomial_of_ne 1 huv) hu
      | zero => intro u hu; simp at hu
      | add x y _ _ ihx ihy =>
        intro u hu; rw [Finsupp.mem_support_iff] at hu; change x.coeff u + y.coeff u ≠ 0 at hu
        by_cases hx : x.coeff u = 0
        · rw [hx, zero_add] at hu; exact ihy u (Finsupp.mem_support_iff.mpr hu)
        · exact ihx u (Finsupp.mem_support_iff.mpr hx)
      | smul r x _ ihx =>
        intro u hu; rw [Finsupp.mem_support_iff] at hu; change r * x.coeff u ≠ 0 at hu
        exact ihx u (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hu))
    have hlw_irr : leadingWord lt hf0 ∈ irrWords lt S :=
      hsupp_irr f hfN (leadingWord lt hf0) (leadingWord_mem_support lt hf0)
    rcases exists_substWord_leadingWord_of_mem_ideal_span hGS hf0 hfI with ⟨q, s, hsS, hs0, heq⟩
    exact (mem_irrWords_iff lt S _).mp hlw_irr q s hsS hs0 heq
  · rw [codisjoint_iff, eq_top_iff]; intro f _
    have hbound : ∀ (w : OperatedWord X) (g : FreeOperatedAlgebra R X),
        (∀ u ∈ g.coeff.support, u = w ∨ lt u w) → g ∈ N ⊔ I := by
      intro w; refine (@IsWellOrder.wf _ lt _).induction w
        (C := fun w ↦ ∀ g : FreeOperatedAlgebra R X,
          (∀ u ∈ g.coeff.support, u = w ∨ lt u w) → g ∈ N ⊔ I) fun w ih g hg ↦ ?_
      have hstep_lt : ∀ g' : FreeOperatedAlgebra R X,
          (∀ u ∈ g'.coeff.support, lt u w) → g' ∈ N ⊔ I := by
        intro g' hg'
        by_cases hg0 : g' = 0
        · subst hg0; exact Submodule.zero_mem _
        · have hvw : lt (leadingWord lt hg0) w := hg' _ (leadingWord_mem_support lt hg0)
          exact ih (leadingWord lt hg0) hvw g' fun u hu ↦ le_leadingWord_of_mem_support lt hg0 hu
      by_cases hgw : g.coeff w = 0
      · refine hstep_lt g fun u hu ↦ ?_; rcases hg u hu with rfl | hlt
        · exact absurd hgw (Finsupp.mem_support_iff.mp hu)
        · exact hlt
      · by_cases hw_irr : w ∈ irrWords lt S
        · have hmon_mem : monomial w (g.coeff w) ∈ N ⊔ I :=
            @Submodule.mem_sup_left R (FreeOperatedAlgebra R X) _ _ _ N I _ <| by
              rw [← mul_one (g.coeff w), ← smul_monomial]
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw_irr, rfl⟩)
          let g' := g - monomial w (g.coeff w); have hg'_mem : g' ∈ N ⊔ I := by
            refine hstep_lt g' fun u hu ↦ ?_; rw [Finsupp.mem_support_iff] at hu
            change g.coeff u - (monomial w (g.coeff w)).coeff u ≠ 0 at hu
            by_cases huw : u = w
            · subst huw; simp at hu
            · have hu_supp : u ∈ g.coeff.support := by
                rw [Finsupp.mem_support_iff]; intro h0; apply hu
                simp [h0, coeff_monomial_of_ne (g.coeff w) (Ne.symm huw)]
              exact (hg u hu_supp).resolve_left huw
          rw [show g = monomial w (g.coeff w) + g' by simp [g']]
          exact Submodule.add_mem _ hmon_mem hg'_mem
        · rw [mem_irrWords_iff] at hw_irr; rcases Classical.not_forall.mp hw_irr with ⟨q, hq⟩
          rcases Classical.not_forall.mp hq with ⟨s, hs⟩
          rcases Classical.not_forall.mp hs with ⟨hsS, hs'⟩
          rcases Classical.not_forall.mp hs' with ⟨hs0, hw_eq⟩; rw [Classical.not_not] at hw_eq
          have hq_mem : (g.coeff w) • q.subst s ∈ N ⊔ I :=
            @Submodule.mem_sup_right R (FreeOperatedAlgebra R X) _ _ _ N I _ <| by
              refine Submodule.smul_mem _ _ ?_
              rw [OperatedIdeal.mem_toSubmodule, OperatedIdeal.mem_span_iff]
              exact Submodule.subset_span ⟨q, s, hsS, rfl⟩
          let g' := g - (g.coeff w) • q.subst s; have hg'_mem : g' ∈ N ⊔ I := by
            refine hstep_lt g' fun u hu ↦ ?_; rw [Finsupp.mem_support_iff] at hu
            change g.coeff u - g.coeff w * (q.subst s).coeff u ≠ 0 at hu
            by_cases huw : u = w
            · subst huw
              have hcoeff_qs : (q.subst s).coeff (q.substWord (leadingWord lt hs0)) = 1 := by
                rw [OperatedContext.coeff_subst_substWord, ← leadingCoeff_def]
                exact (hGS.isMonic hsS).leadingCoeff_eq_one
              rw [← hw_eq] at hcoeff_qs; simp [hcoeff_qs] at hu
            · by_cases hu_g : u ∈ g.coeff.support
              · exact (hg u hu_g).resolve_left huw
              · rw [Finsupp.mem_support_iff, Classical.not_not] at hu_g
                have hu_qs : u ∈ (q.subst s).coeff.support := by
                  rw [Finsupp.mem_support_iff]; intro h0; apply hu; simp [hu_g, h0]
                have hlw_qs : leadingWord lt (q.subst_ne_zero hs0) = w :=
                  (leadingWord_subst lt q hs0).trans hw_eq.symm
                rcases le_leadingWord_of_mem_support lt (q.subst_ne_zero hs0) hu_qs with
                  heq | hlt
                · rw [hlw_qs] at heq; exact absurd heq huw
                · rw [hlw_qs] at hlt; exact hlt
          rw [show g = (g.coeff w) • q.subst s + g' by simp [g']]
          exact Submodule.add_mem _ hq_mem hg'_mem
    by_cases hf0 : f = 0
    · subst hf0; exact Submodule.zero_mem _
    · exact hbound (leadingWord lt hf0) f fun u hu ↦ le_leadingWord_of_mem_support lt hf0 hu

/-- **Composition–Diamond Lemma (Part 3)**: over a commutative ring `R`, for any
operated Gröbner–Shirshov basis `S` with respect to a monomial operated order `lt`, the images
`(OperatedIdeal.span R op S).mk (monomial u 1)` of `S`-irreducible words `u ∈ irrWords lt S`
are `R`-linearly independent in `(OperatedIdeal.span R op S).Quotient`. -/
theorem linearIndependent_mk_irrWords {R : Type u} {X : Type v} [CommRing R]
    {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]
    {S : Set (FreeOperatedAlgebra R X)} (hGS : IsOperatedGrobnerShirshovBasis lt S) :
    LinearIndependent R
      (fun u : irrWords lt S ↦ (OperatedIdeal.span R op S).mk (monomial u.1 (1 : R))) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum u hu
  have hmk : (OperatedIdeal.span R op S).mk (∑ v ∈ s, g v • monomial v.1 (1 : R)) = 0 := by
    rw [map_sum]; refine Eq.trans (Finset.sum_congr rfl fun v _ ↦ map_smul _ _ _) hsum
  rw [OperatedIdeal.mk_eq_zero, ← OperatedIdeal.mem_toSubmodule] at hmk
  have hspan : ∑ v ∈ s, g v • monomial v.1 (1 : R) ∈
      Submodule.span R ((fun w : OperatedWord X ↦ monomial w (1 : R)) '' irrWords lt S) :=
    Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v.1, v.2, rfl⟩)
  have hzero : ∑ v ∈ s, g v • monomial v.1 (1 : R) = 0 :=
    (Submodule.disjoint_def.mp (isCompl_span_irrWords_ideal_span hGS).disjoint) _ hspan hmk
  have hcoeff := congrArg (fun f : FreeOperatedAlgebra R X ↦ f.coeff u.1) hzero
  rw [coeff_finset_sum] at hcoeff; have hzero_u : (0 : FreeOperatedAlgebra R X).coeff u.1 = 0 := rfl
  rw [hzero_u] at hcoeff
  have hsum_single : ∑ v ∈ s, (g v • monomial v.1 (1 : R)).coeff u.1 = g u := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; have hne : v.1 ≠ u.1 := fun h ↦ hvu (Subtype.ext h)
      simp [smul_monomial, coeff_monomial_of_ne (g v) hne]
    · intro hnu; exact absurd hu hnu
  rw [hsum_single] at hcoeff; exact hcoeff

/-- **Composition–Diamond Lemma (Part 4)**: if `S` is an operated Gröbner–Shirshov basis with
respect to a monomial operated order `lt` over a commutative ring `R`, no nonzero
element `f` whose leading word lies in `irrWords lt S` can be congruent to `0` modulo `(S, w)`. -/
theorem not_congruentMod_zero_of_leadingWord_mem_irrWords
    {R : Type u} {X : Type v} [CommRing R]
    {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]
    {S : Set (FreeOperatedAlgebra R X)} (hGS : IsOperatedGrobnerShirshovBasis lt S)
    {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) (hirr : leadingWord lt hf ∈ irrWords lt S)
    (w : OperatedWord X) : ¬ CongruentMod lt S w f 0 := by
  intro hcong
  have hmem : f ∈ OperatedIdeal.span R op S := mem_ideal_span_of_congruentMod_zero hcong
  rcases exists_substWord_leadingWord_of_mem_ideal_span hGS hf hmem with ⟨q, s, hsS, hs0, heq⟩
  exact (mem_irrWords_iff lt S _).mp hirr q s hsS hs0 heq

/-- **Composition–Diamond Lemma for Free Operated Associative Algebras** (Guo–Sit–Zhang):
for any operated Gröbner–Shirshov basis `S ⊆ FreeOperatedAlgebra R X` with respect to a monomial
operated order `lt` over a commutative ring `R`:
1. Every nonzero element `f ∈ OperatedIdeal.span R op S` has leading word
   `leadingWord lt hf = q.substWord (leadingWord lt hs)` for some `q : OperatedContext X` and
   `s ∈ S`.
2. `FreeOperatedAlgebra R X` decomposes as `IsCompl (span R irrWords) (OperatedIdeal.span R op S)`.
3. The cosets of `S`-irreducible monomials are `R`-linearly independent in
   `(OperatedIdeal.span R op S).Quotient`.
4. No nonzero element with `S`-irreducible leading word is congruent to `0` modulo `(S, w)`. -/
theorem composition_diamond_lemma {R : Type u} {X : Type v} [CommRing R]
    (lt : OperatedWord X → OperatedWord X → Prop) [IsMonomialOperatedOrder lt]
    (S : Set (FreeOperatedAlgebra R X)) (hGS : IsOperatedGrobnerShirshovBasis lt S) :
    (∀ {f : FreeOperatedAlgebra R X} (hf : f ≠ 0),
      f ∈ OperatedIdeal.span R op S →
      ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X) (_ : s ∈ S) (hs : s ≠ 0),
        leadingWord lt hf = q.substWord (leadingWord lt hs)) ∧
    IsCompl (Submodule.span R ((fun u : OperatedWord X ↦ monomial u (1 : R)) '' irrWords lt S))
      (OperatedIdeal.span R op S).toSubmodule ∧
    LinearIndependent R
      (fun u : irrWords lt S ↦ (OperatedIdeal.span R op S).mk (monomial u.1 (1 : R))) ∧
    (∀ {f : FreeOperatedAlgebra R X} (hf : f ≠ 0),
      leadingWord lt hf ∈ irrWords lt S → ∀ w, ¬ CongruentMod lt S w f 0) :=
  ⟨fun hf hmem ↦ exists_substWord_leadingWord_of_mem_ideal_span hGS hf hmem,
   isCompl_span_irrWords_ideal_span hGS, linearIndependent_mk_irrWords hGS,
   fun hf hirr w ↦ not_congruentMod_zero_of_leadingWord_mem_irrWords hGS hf hirr w⟩

/-- Concrete witness over `ℤ`: in `FreeOperatedAlgebra ℤ ℕ` equipped with the Guo–Sit–Zhang
monomial order `OperatedWord.gszLt (· < ·)`, the singleton `{ monomial (.op (.gen 0)) 1 }` is an
operated Gröbner–Shirshov basis, and `monomial (.gen 0) 1` does not belong to the generated
operated ideal. -/
theorem gen_zero_notMem_ideal_span_op_gen_zero_int :
    monomial (.gen (0 : ℕ)) (1 : ℤ) ∉
      OperatedIdeal.span ℤ op ({ monomial (.op (.gen (0 : ℕ))) (1 : ℤ) } :
        Set (FreeOperatedAlgebra ℤ ℕ)) := by
  intro hmem
  have hS : ({ monomial (.op (.gen (0 : ℕ))) (1 : ℤ) } : Set (FreeOperatedAlgebra ℤ ℕ)) =
      (fun u ↦ monomial u (1 : ℤ)) '' { .op (.gen (0 : ℕ)) } := by simp
  rw [hS] at hmem; have hGS := isOperatedGrobnerShirshovBasis_monomial_one
    (R := ℤ) (OperatedWord.gszLt (X := ℕ) (· < ·)) { .op (.gen (0 : ℕ)) }
  rcases exists_substWord_leadingWord_of_mem_ideal_span hGS
      (monomial_ne_zero (u := .gen (0 : ℕ)) (one_ne_zero : (1 : ℤ) ≠ 0)) hmem with
    ⟨q, s, hsS, hs0, heq⟩
  rcases hsS with ⟨u, hu, rfl⟩; simp only [Set.mem_singleton_iff] at hu; subst hu
  rw [leadingWord_monomial _ one_ne_zero, leadingWord_monomial _ one_ne_zero] at heq
  have hdeg := congrArg OperatedWord.rDegree heq; simp at hdeg

end CompositionDiamond

end FreeOperatedAlgebra

end PaperLib.OperatedAlgebra
