module

public import PaperLib.ModelTheory.SequentialTheory.FactFQf

import TauCeti.ModelTheory.Semantics

/-!
# Solovay Cut Helper and Finite Array Concatenation

This module provides explicit Solovay cut shortening (`solovayCutF`) and an array coding layer
(`isSeqArrayF`, `inSeqArrayF`) with a $T$-provable definable cut `seqCutConcatF` over any
sequential theory `T` interpreting `paMinusTheory`:

1. **Solovay cut helper (`solovayCutF`)**: explicit unary cut-shortening formula whose
   definable-cut property and reduction are proved without introducing proof terms inside syntax.
2. **Array representation and concatenation (`isSeqArrayF`, `inSeqArrayF`, `seqCutConcatF`)**:
   provably in `T`, finite arrays indexed by `0 .. len - 1` with `len ∈ seqCutConcatF` support
   singleton creation (`exists_seqArray_singleton`), single-element extension
   (`exists_seqArray_extend`), and arbitrary-length concatenation (`exists_seqArray_concat`)
   using only `paMinusTheory` and `pudlakSeqExtensionSentence` (with zero induction axioms).

## Main declarations

- `FirstOrder.Language.Theory.InterpretsVia.to_robinsonQ_of_paMinus`: downgrades
  `T.InterpretsVia paMinusTheory I` to `T.InterpretsVia robinsonQ I`.
- `FirstOrder.Language.solovayCutF`, `FirstOrder.Language.isDefinableCut_solovayCutF`: explicit
  Solovay cut-shortening formula and verification theorem.
- `FirstOrder.Language.isSeqArrayF`, `FirstOrder.Language.inSeqArrayF`,
  `FirstOrder.Language.seqCutConcatF`, `FirstOrder.Language.isDefinableCut_seqCutConcatF`:
  array predicates and concatenation definable cut.
- `FirstOrder.Language.exists_seqArray_singleton`, `FirstOrder.Language.exists_seqArray_extend`,
  `FirstOrder.Language.exists_seqArray_concat`: singleton, extension, and concatenation lemmas.
- `FirstOrder.Language.seqCutConcatF_nat_witness`: `[Nontrivial]` witness on `ℕ`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

section Helpers

universe u v w w'

/-- Downgrades `T.InterpretsVia paMinusTheory I` to `T.InterpretsVia robinsonQ I`. -/
theorem Theory.InterpretsVia.to_robinsonQ_of_paMinus {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) : T.InterpretsVia robinsonQ I :=
  ⟨hI.1, fun σ hσ ↦ Theory.models_sentence_iff.mpr fun M ↦ by
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ robinsonQ :=
      models_robinsonQ_of_models_paMinusTheory _
    exact (I.realize_translateSentence_iff hV.interprets_quotient σ).mpr
      (Theory.realize_sentence_of_mem robinsonQ hσ)⟩

private def ltArith : Language.arithmetic.BoundedFormula Empty 2 := Term.lt (&0) (&1)

private def addEqArith : Language.arithmetic.BoundedFormula Empty 3 :=
  (&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&0 + &1)

private lemma realize_ltArith_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (a b : M) :
    ltArith.Realize Empty.elim ![a, b] ↔ a < b := by
  simp only [ltArith, Term.lt, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.realize_le, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact lt_iff_le_not_ge.symm

private lemma realize_addEqArith_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (a b c : M) :
    addEqArith.Realize Empty.elim ![a, b, c] ↔ c = a + b := by
  simp [addEqArith]

end Helpers

section SolovayCutHelper

universe u v w w'

/-- Explicit unary Solovay cut-shortening formula inside `I.domFormula` derived from `Φ`. -/
@[no_expose]
def solovayCutF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) (Φ : L.BoundedFormula Empty 1) :
    L.BoundedFormula Empty 1 :=
  let le10 := I.translateFormula false (Term.le (L := Language.arithmetic) (&1) (&0))
  let addEq := I.translateFormula false ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) ='
    (&1 + &0))
  let mulEq := I.translateFormula false ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) ='
    (&1 * &0))
  let J₀ := domTerm I 0 ⊓ ∀' ((domTerm I 1 ⊓ le10) ⟹ subst1 Φ &1)
  let J₁ := domTerm I 0 ⊓ ∀' ∀' ((domTerm I 1 ⊓ domTerm I 2 ⊓ subst1 J₀ &1 ⊓ addEq) ⟹
    subst1 J₀ &2)
  domTerm I 0 ⊓ ∀' ∀' ((domTerm I 1 ⊓ domTerm I 2 ⊓ subst1 J₁ &1 ⊓ mulEq) ⟹
    subst1 J₁ &2)

private lemma realize_solovayCutF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {M : Type w} {N : Type w'}
    [L.Structure M] [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N] {π : M → N}
    (hI : I.Interprets M N π) {Φ : L.BoundedFormula Empty 1} {P : N → Prop}
    (hΦP : ∀ x ∈ I.domSet M, Φ.Realize Empty.elim ![x] ↔ P (π x)) (x : M) :
    (solovayCutF I Φ).Realize Empty.elim ![x] ↔
      x ∈ I.domSet M ∧ ∀ b : N, (∀ c : N, (∀ d ≤ c, P d) → ∀ d ≤ c + b, P d) →
        ∀ c : N, (∀ d ≤ c, P d) → ∀ d ≤ c + b * π x, P d := by
  let addEq : Language.arithmetic.BoundedFormula Empty 3 :=
    (&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&1 + &0)
  let mulEq : Language.arithmetic.BoundedFormula Empty 3 :=
    (&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&1 * &0)
  have hadd : ∀ a b c : N, addEq.Realize Empty.elim ![a, b, c] ↔ c = b + a := fun a b c ↦ by
    simp [addEq]
  have hmul : ∀ a b c : N, mulEq.Realize Empty.elim ![a, b, c] ↔ c = b * a := fun a b c ↦ by
    simp [mulEq]
  have hstep : ∀ {J : L.BoundedFormula Empty 1} {Q : N → Prop}
      (_hJQ : ∀ u : M, J.Realize Empty.elim ![u] ↔ u ∈ I.domSet M ∧ Q (π u))
      (op : N → N → N) (opEq : Language.arithmetic.BoundedFormula Empty 3)
      (_hop : ∀ a b c : N, opEq.Realize Empty.elim ![a, b, c] ↔ c = op b a) (u : M),
      (domTerm I 0 ⊓ ∀' ∀' ((domTerm I 1 ⊓ domTerm I 2 ⊓ subst1 J &1 ⊓
          I.translateFormula false opEq) ⟹ subst1 J &2)).Realize Empty.elim ![u] ↔
        u ∈ I.domSet M ∧ ∀ b : N, Q b → Q (op b (π u)) := by
    intro J Q hJQ op opEq hop u
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_domTerm_iff, realize_subst1_iff, Function.comp_apply, Term.realize_var,
      Sum.elim_inr]
    refine and_congr_right fun hu ↦
      ⟨fun h b hb ↦ ?_, fun h y z ⟨⟨⟨hy, hz⟩, hJy⟩, hopM⟩ ↦ ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hI.surjOn_dom b
      obtain ⟨z, hz, hπz⟩ := hI.surjOn_dom (op (π y) (π u))
      have hvec : π ∘ ![u, y, z] = ![π u, π y, π z] := by ext i; fin_cases i <;> rfl
      have h3 := (I.realize_translateFormula_iff hI opEq false (v := Empty.elim) (fun e ↦ e.elim)
        (xs := ![u, y, z]) (fun j ↦ by fin_cases j <;> assumption)).mpr
        (by rw [Subsingleton.elim (π ∘ Empty.elim) Empty.elim, hvec]; exact (hop _ _ _).mpr hπz)
      exact hπz ▸ ((hJQ z).mp (h y z ⟨⟨⟨hy, hz⟩, (hJQ y).mpr ⟨hy, hb⟩⟩, by
        simpa [Fin.snoc] using h3⟩)).2
    · have hy' : Fin.snoc (α := fun _ ↦ M) (Fin.snoc ![u] y) z 1 = y := rfl
      have hz' : Fin.snoc (α := fun _ ↦ M) (Fin.snoc ![u] y) z 2 = z := rfl
      have hopN : opEq.Realize Empty.elim ![π u, π y, π z] := by
        have h3 := (I.realize_translateFormula_iff hI opEq false (v := Empty.elim)
          (fun e ↦ e.elim) (xs := ![u, y, z]) (fun j ↦ by fin_cases j <;> assumption)).mp
          (by simpa [Fin.snoc] using hopM)
        rw [Subsingleton.elim (π ∘ Empty.elim) Empty.elim] at h3
        have hvec : (π ∘ ![u, y, z] : Fin 3 → N) = ![π u, π y, π z] := by
          ext i; fin_cases i <;> rfl
        exact hvec ▸ h3
      rw [hy'] at hJy; rw [hz']
      exact (hJQ z).mpr ⟨hz, ((hop _ _ _).mp hopN) ▸ h (π y) ((hJQ y).mp hJy).2⟩
  let le10 : L.BoundedFormula Empty 2 :=
    I.translateFormula false (Term.le (L := Language.arithmetic) (&1) (&0))
  let J₀ := domTerm I 0 ⊓ ∀' ((domTerm I 1 ⊓ le10) ⟹ subst1 Φ &1)
  have hJ₀ : ∀ u : M, J₀.Realize Empty.elim ![u] ↔
      u ∈ I.domSet M ∧ ∀ d : N, d ≤ π u → P d := fun u ↦ by
    simp only [J₀, le10, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, realize_domTerm_iff, realize_subst1_iff, Function.comp_apply,
      Term.realize_var, Sum.elim_inr]
    refine and_congr_right fun hu ↦ ⟨fun h d hd ↦ ?_, fun h y ⟨hy, hle⟩ ↦ ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hI.surjOn_dom d
      have h2 := (I.realize_translateFormula_iff hI (Term.le (&1) (&0)) false (v := Empty.elim)
        (fun e ↦ e.elim) (xs := ![u, y]) (fun j ↦ by fin_cases j <;> assumption)).mpr
        (by simp [hd])
      exact (hΦP y hy).mp (h y ⟨hy, by simpa [Fin.snoc] using h2⟩)
    · have hy' : Fin.snoc (α := fun _ ↦ M) ![u] y 1 = y := rfl
      have h2 := (I.realize_translateFormula_iff hI (Term.le (&1) (&0)) false (v := Empty.elim)
        (fun e ↦ e.elim) (xs := ![u, y]) (fun j ↦ by fin_cases j <;> assumption)).mp
        (by simpa [Fin.snoc] using hle)
      simp only [Term.realize_le, Function.comp_apply, Term.realize_var, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      rw [hy']; exact (hΦP y hy).mpr (h (π y) h2)
  have hJ₁ := hstep (Q := fun c : N ↦ ∀ d ≤ c, P d) hJ₀ (fun b a ↦ b + a) addEq hadd
  exact hstep (Q := fun b : N ↦ ∀ c : N, (∀ d ≤ c, P d) → ∀ d ≤ c + b, P d)
    hJ₁ (fun b a ↦ b * a) mulEq hmul x

private lemma solovayCutF_props {N : Type*} [CommSemiring N] [LinearOrder N]
    [IsStrictOrderedRing N] [CanonicallyOrderedAdd N] [SuccAddOrder N] {P : N → Prop}
    (h0 : P 0) (hsucc : ∀ x : N, P x → P (x + 1)) :
    let P₀ (x : N) : Prop := ∀ y : N, y ≤ x → P y
    let P₁ (x : N) : Prop := ∀ y : N, P₀ y → P₀ (y + x)
    let P₂ (x : N) : Prop := ∀ y : N, P₁ y → P₁ (y * x)
    (∀ x, P₂ x → P x) ∧ P₂ 0 ∧ (∀ x, P₂ x → P₂ (x + 1)) ∧
    (∀ x y, P₂ x → P₂ y → P₂ (x + y)) ∧
    (∀ x y, P₂ x → P₂ y → P₂ (x * y)) ∧
    (∀ x y, P₂ x → y ≤ x → P₂ y) := by
  dsimp only
  let P₀ (x : N) : Prop := ∀ y : N, y ≤ x → P y
  let P₁ (x : N) : Prop := ∀ y : N, P₀ y → P₀ (y + x)
  let P₂ (x : N) : Prop := ∀ y : N, P₁ y → P₁ (y * x)
  have hP₀_0 : P₀ 0 := fun y hy ↦ (le_antisymm hy zero_le).symm ▸ h0
  have hP₀_down : ∀ {x z : N}, P₀ x → z ≤ x → P₀ z :=
    fun hx hzx y hyz ↦ hx y (hyz.trans hzx)
  have hP₀_succ : ∀ {x : N}, P₀ x → P₀ (x + 1) := fun {x} hx y hy ↦
    (le_or_gt y x).elim (hx y) fun hgt ↦
      (le_antisymm hy (Order.add_one_le_iff.mpr hgt)).symm ▸ hsucc x (hx x le_rfl)
  have hP₁_0 : P₁ 0 := fun y hy ↦ by rwa [add_zero]
  have hP₁_down : ∀ {x z : N}, P₁ x → z ≤ x → P₁ z := fun hx hzx y hy ↦
    hP₀_down (hx y hy) (add_le_add_right hzx y)
  have hP₁_succ : ∀ {x : N}, P₁ x → P₁ (x + 1) := fun hx y hy ↦ by
    rw [← add_assoc]; exact hP₀_succ (hx y hy)
  have hP₁_add : ∀ {x₁ x₂ : N}, P₁ x₁ → P₁ x₂ → P₁ (x₁ + x₂) :=
    fun hx₁ hx₂ y hy ↦ by rw [← add_assoc]; exact hx₂ _ (hx₁ y hy)
  have hP₁_1 : P₁ 1 := by simpa only [zero_add] using hP₁_succ hP₁_0
  refine ⟨fun x hx ↦ (by simpa only [zero_add] using
      (by simpa only [one_mul] using hx 1 hP₁_1 : P₁ x) 0 hP₀_0 : P₀ x) x le_rfl,
    fun y _ ↦ by rwa [mul_zero],
    fun x hx y hy ↦ by rw [mul_add, mul_one]; exact hP₁_add (hx y hy) hy,
    fun x₁ x₂ hx₁ hx₂ y hy ↦ by rw [mul_add]; exact hP₁_add (hx₁ y hy) (hx₂ y hy),
    fun x₁ x₂ hx₁ hx₂ y hy ↦ by rw [← mul_assoc]; exact hx₂ _ (hx₁ y hy),
    fun x z hx hzx y hy ↦ hP₁_down (hx y hy) (mul_le_mul_of_nonneg_left hzx zero_le)⟩

private lemma solovayCutF_model_props {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) {Φ : L.BoundedFormula Empty 1}
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    (hext : let hV := hI.validIn_of_models M
      ∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → hV.proj x = hV.proj y →
        (Φ.Realize Empty.elim ![x] ↔ Φ.Realize Empty.elim ![y]))
    (h0 : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      ∃ x ∈ I.domSet M, hV.proj x = (0 : I.InterpretedQuotient M hV.equivalence) ∧
        Φ.Realize Empty.elim ![x])
    (hsucc : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      ∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → Φ.Realize Empty.elim ![x] →
        hV.proj y = hV.proj x + 1 → Φ.Realize Empty.elim ![y]) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    ((∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → hV.proj x = hV.proj y →
        ((solovayCutF I Φ).Realize Empty.elim ![x] ↔
          (solovayCutF I Φ).Realize Empty.elim ![y])) ∧
      (∀ x : M, (solovayCutF I Φ).Realize Empty.elim ![x] → x ∈ I.domSet M) ∧
      (∃ x : M, x ∈ I.domSet M ∧ hV.proj x = evalNumeral _ 0 ∧
        (solovayCutF I Φ).Realize Empty.elim ![x]) ∧
      (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M →
        (solovayCutF I Φ).Realize Empty.elim ![x] →
        hV.proj y = Structure.funMap addFunc ![hV.proj x, Structure.funMap oneFunc ![] ] →
        (solovayCutF I Φ).Realize Empty.elim ![y]) ∧
      (∀ x y z : M, x ∈ I.domSet M → y ∈ I.domSet M → z ∈ I.domSet M →
        (solovayCutF I Φ).Realize Empty.elim ![x] →
        (solovayCutF I Φ).Realize Empty.elim ![y] →
        hV.proj z = Structure.funMap addFunc ![hV.proj x, hV.proj y] →
        (solovayCutF I Φ).Realize Empty.elim ![z]) ∧
      (∀ x y z : M, x ∈ I.domSet M → y ∈ I.domSet M → z ∈ I.domSet M →
        (solovayCutF I Φ).Realize Empty.elim ![x] →
        (solovayCutF I Φ).Realize Empty.elim ![y] →
        hV.proj z = Structure.funMap mulFunc ![hV.proj x, hV.proj y] →
        (solovayCutF I Φ).Realize Empty.elim ![z]) ∧
      (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M →
        (solovayCutF I Φ).Realize Empty.elim ![x] →
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hV.proj y, hV.proj x] →
        (solovayCutF I Φ).Realize Empty.elim ![y])) ∧
    (∀ x : M, (solovayCutF I Φ).Realize Empty.elim ![x] → Φ.Realize Empty.elim ![x]) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
  have _ := canonicallyOrderedAddOfPaMinus Q; have _ := succAddOrderOfPaMinus Q
  have hIM := hV.interprets_quotient
  let P (a : Q) : Prop := ∃ x ∈ I.domSet M, hV.proj x = a ∧ Φ.Realize Empty.elim ![x]
  have hΦP : ∀ x ∈ I.domSet M, Φ.Realize Empty.elim ![x] ↔ P (hV.proj x) := fun x hx ↦
    ⟨fun h ↦ ⟨x, hx, rfl, h⟩, fun ⟨y, hy, hπ, h⟩ ↦ (hext x y hx hy hπ.symm).mpr h⟩
  have hP0 : P 0 := h0
  have hPs : ∀ a : Q, P a → P (a + 1) := by
    rintro a ⟨x, hx, rfl, hΦx⟩; obtain ⟨y, hy, hπy⟩ := hIM.surjOn_dom (hV.proj x + 1)
    exact ⟨y, hy, hπy, hsucc x y hx hy hΦx hπy⟩
  have hJ := realize_solovayCutF_iff (P := P) hIM hΦP
  obtain ⟨hP₂P, hP₂0, hP₂s, hP₂a, hP₂m, hP₂d⟩ := solovayCutF_props hP0 hPs
  refine ⟨⟨fun x y hx hy hπ ↦ by
      rw [hJ, hJ, hπ]; exact and_congr_left fun _ ↦ ⟨fun _ ↦ hy, fun _ ↦ hx⟩,
    fun x hx ↦ ((hJ x).mp hx).1, ?_, ?_, ?_, ?_, ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨x, hx, hπx⟩ := hIM.surjOn_dom 0
    exact ⟨x, hx, by simpa [evalNumeral_zero] using hπx, (hJ x).mpr ⟨hx, hπx ▸ hP₂0⟩⟩
  · intro x y _ hy hJx hπy
    exact (hJ y).mpr ⟨hy, (by simpa [funMap_add, funMap_one] using hπy :
      hV.proj y = hV.proj x + 1) ▸ hP₂s _ ((hJ x).mp hJx).2⟩
  · intro x y z _ _ hz hJx hJy hπz
    exact (hJ z).mpr ⟨hz, (by simpa [funMap_add] using hπz :
      hV.proj z = hV.proj x + hV.proj y) ▸ hP₂a _ _ ((hJ x).mp hJx).2 ((hJ y).mp hJy).2⟩
  · intro x y z _ _ hz hJx hJy hπz
    exact (hJ z).mpr ⟨hz, (by simpa [funMap_mul] using hπz :
      hV.proj z = hV.proj x * hV.proj y) ▸ hP₂m _ _ ((hJ x).mp hJx).2 ((hJ y).mp hJy).2⟩
  · intro x y _ hy hJx hle
    exact (hJ y).mpr ⟨hy, hP₂d _ _ ((hJ x).mp hJx).2
      ((relMap_le ![hV.proj y, hV.proj x]).mp hle)⟩
  · obtain ⟨hxdom, hP₂x⟩ := (hJ x).mp hx; exact (hΦP x hxdom).mpr (hP₂P _ hP₂x)

/-- `solovayCutF I Φ` is a $T$-provable definable cut whenever `Φ` is `I`-extensional and closed
under `0` and `+ 1` across all models of `T`. -/
theorem isDefinableCut_solovayCutF {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) {Φ : L.BoundedFormula Empty 1}
    (hmod : ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] [M ⊨ T],
      let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → hV.proj x = hV.proj y →
        (Φ.Realize Empty.elim ![x] ↔ Φ.Realize Empty.elim ![y])) ∧
      (∃ x ∈ I.domSet M, hV.proj x = 0 ∧ Φ.Realize Empty.elim ![x]) ∧
      (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → Φ.Realize Empty.elim ![x] →
        hV.proj y = hV.proj x + 1 → Φ.Realize Empty.elim ![y])) :
    I.IsDefinableCut T (solovayCutF I Φ) :=
  (I.isDefinableCut_iff_forall_model hI.1 (solovayCutF I Φ)).mpr fun M _ _ _ ↦
    let h := hmod M
    (solovayCutF_model_props hI h.1 h.2.1 h.2.2).1

/-- Any element satisfying `solovayCutF I Φ` satisfies `Φ` when `Φ` is `I`-extensional and closed
under `0` and `+ 1` in `M`. -/
theorem realize_of_solovayCutF {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) {Φ : L.BoundedFormula Empty 1}
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    (hext : let hV := hI.validIn_of_models M
      ∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → hV.proj x = hV.proj y →
        (Φ.Realize Empty.elim ![x] ↔ Φ.Realize Empty.elim ![y]))
    (h0 : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      ∃ x ∈ I.domSet M, hV.proj x = (0 : I.InterpretedQuotient M hV.equivalence) ∧
        Φ.Realize Empty.elim ![x])
    (hsucc : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      ∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → Φ.Realize Empty.elim ![x] →
        hV.proj y = hV.proj x + 1 → Φ.Realize Empty.elim ![y])
    {x : M} (hx : (solovayCutF I Φ).Realize Empty.elim ![x]) : Φ.Realize Empty.elim ![x] :=
  (solovayCutF_model_props hI hext h0 hsucc).2 x hx

end SolovayCutHelper

section SeqArrayConcat

universe u v w w'

/-- Binary `L`-formula asserting `w` is an `extSeqFormula`-array of length `len` (`![len, w]`):
`len ∈ I.domSet` and every `i < len` has a unique entry in `w`. -/
@[no_expose]
def isSeqArrayF {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 2 :=
  domTerm I 0 ⊓ ∀' ((domTerm I 2 ⊓ transArith2 I ltArith 2 0) ⟹
    ∃' ∀' (subst3 (extSeqFormula I β) &4 &2 &1 ⇔ (&4 =' &3)))

/-- Ternary `L`-formula asserting `q` occurs at some index `< len` of array `w`
(`![q, len, w]`). -/
@[no_expose]
def inSeqArrayF {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 3 :=
  domTerm I 1 ⊓ ∃' (domTerm I 3 ⊓ transArith2 I ltArith 3 1 ⊓
    subst3 (extSeqFormula I β) &0 &3 &2)

/-- Semantic characterization of `isSeqArrayF`. -/
theorem realize_isSeqArrayF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (len w : M) :
    (isSeqArrayF I β).Realize Empty.elim ![len, w] ↔
      len ∈ I.domSet M ∧ ∀ i ∈ I.domSet M, π i < π len →
        ∃ y₀ : M,
          ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, i, w] ↔ y = y₀ := by
  rw [isSeqArrayF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    realize_domTerm_iff, and_imp]
  refine and_congr_right fun hlen ↦ forall₂_congr fun i hi ↦ ?_
  have e0 : Fin.snoc (α := fun _ ↦ M) ![len, w] i 0 = len := rfl
  have e2 : Fin.snoc (α := fun _ ↦ M) ![len, w] i 2 = i := rfl
  refine imp_congr ?_ (exists_congr fun y₀ ↦ forall_congr' fun y ↦ ?_)
  · rw [realize_transArith2_iff hI ltArith 2 0 hi (e0.symm ▸ hlen), e2, e0, realize_ltArith_iff]
  · rw [realize_subst3_iff]; rfl

/-- Semantic characterization of `inSeqArrayF`. -/
theorem realize_inSeqArrayF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (q len w : M) :
    (inSeqArrayF I β).Realize Empty.elim ![q, len, w] ↔
      len ∈ I.domSet M ∧ ∃ j ∈ I.domSet M, π j < π len ∧
        (extSeqFormula I β).Realize Empty.elim ![q, j, w] := by
  rw [inSeqArrayF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_domTerm_iff]
  refine and_congr_right fun hlen ↦ exists_congr fun j ↦ ?_
  have e1 : Fin.snoc (α := fun _ ↦ M) ![q, len, w] j 1 = len := rfl
  have e3 : Fin.snoc (α := fun _ ↦ M) ![q, len, w] j 3 = j := rfl
  rw [and_assoc]
  refine and_congr_right fun hj ↦ and_congr ?_ (by rw [realize_subst3_iff]; rfl)
  rw [realize_transArith2_iff hI ltArith 3 1 hj (e1.symm ▸ hlen), e3, e1, realize_ltArith_iff]

private def concatInductiveF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    L.BoundedFormula Empty 1 :=
  domTerm I 0 ⊓ ∀' ∀' ∀' ((domTerm I 1 ⊓ subst2 (isSeqArrayF I β) &0 &3) ⟹
    ∃' (∀' ((domTerm I 5 ⊓ transArith2 I ltArith 5 1) ⟹
        ∀' (subst3 (extSeqFormula I β) &6 &5 &4 ⇔ subst3 (extSeqFormula I β) &6 &5 &2)) ⊓
      ∀' ((domTerm I 5 ⊓ transArith2 I ltArith 5 0) ⟹
        ∃' (domTerm I 6 ⊓ transArith3 I addEqArith 1 5 6 ⊓
          ∀' (subst3 (extSeqFormula I β) &7 &6 &4 ⇔ subst3 (extSeqFormula I β) &7 &5 &3)))))

private lemma realize_concatInductiveF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π) (m : M) :
    (concatInductiveF I β).Realize Empty.elim ![m] ↔
      m ∈ I.domSet M ∧
      ∀ len₁ w₁ w₂ : M, len₁ ∈ I.domSet M →
        (isSeqArrayF I β).Realize Empty.elim ![m, w₂] →
        ∃ w : M,
          (∀ i ∈ I.domSet M, π i < π len₁ → ∀ y : M,
            (extSeqFormula I β).Realize Empty.elim ![y, i, w] ↔
              (extSeqFormula I β).Realize Empty.elim ![y, i, w₁]) ∧
          (∀ j ∈ I.domSet M, π j < π m → ∃ s ∈ I.domSet M, π s = π len₁ + π j ∧
            ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, s, w] ↔
              (extSeqFormula I β).Realize Empty.elim ![y, j, w₂]) := by
  rw [concatInductiveF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_domTerm_iff, and_imp]
  refine and_congr_right fun hm ↦ forall₃_congr fun len₁ w₁ w₂ ↦ ?_
  rw [realize_subst2_iff]
  refine imp_congr_right fun hlen₁ ↦ imp_congr_right fun _ ↦ exists_congr fun w ↦ and_congr
    (forall₂_congr fun i hi ↦ imp_congr ?_ (forall_congr' fun y ↦ ?_))
    (forall₂_congr fun j hj ↦ imp_congr ?_
      (exists_congr fun s ↦ by
        rw [and_assoc]
        refine and_congr_right fun hs ↦ and_congr ?_ (forall_congr' fun y ↦ ?_)
        · rw [realize_transArith3_iff hI addEqArith 1 5 6]
          · rw [realize_addEqArith_iff]; rfl
          · exact hlen₁
          · exact hj
          · exact hs
        · rw [realize_subst3_iff, realize_subst3_iff]; rfl))
  · rw [realize_transArith2_iff hI ltArith 5 1 hi hlen₁, realize_ltArith_iff]; rfl
  · rw [realize_subst3_iff, realize_subst3_iff]; rfl
  · rw [realize_transArith2_iff hI ltArith 5 0 hj hm, realize_ltArith_iff]; rfl

/-- Definable cut of `I` on which `isSeqArrayF` arrays support concatenation. -/
@[no_expose]
def seqCutConcatF {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 1 :=
  solovayCutF I (concatInductiveF I β)

private lemma concatInductiveF_models_props {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → hV.proj x = hV.proj y →
      ((concatInductiveF I β).Realize Empty.elim ![x] ↔
       (concatInductiveF I β).Realize Empty.elim ![y])) ∧
    (∃ x ∈ I.domSet M, hV.proj x = (0 : I.InterpretedQuotient M hV.equivalence) ∧
      (concatInductiveF I β).Realize Empty.elim ![x]) ∧
    (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M →
      (concatInductiveF I β).Realize Empty.elim ![x] → hV.proj y = hV.proj x + 1 →
      (concatInductiveF I β).Realize Empty.elim ![y]) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure
  have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q
  let _ := linearOrderOfPaMinus Q; let _ := compatibleArithmeticOfPaMinus Q
  have _ := isStrictOrderedRingOfPaMinus Q; have _ := canonicallyOrderedAddOfPaMinus Q
  have _ := succAddOrderOfPaMinus Q; have hIM := hV.interprets_quotient
  have hcongr_arr :
      ∀ {a b : M}, a ∈ I.domSet M → b ∈ I.domSet M → hV.proj a = hV.proj b →
      ∀ w₂ : M, (isSeqArrayF I β).Realize Empty.elim ![a, w₂] ↔
        (isSeqArrayF I β).Realize Empty.elim ![b, w₂] := fun ha hb hab w₂ ↦ by
    simp only [realize_isSeqArrayF_iff hIM, ha, hb, hab, true_and]
  refine ⟨fun x y hx hy hπ ↦ ?_, ?_, fun x y hx hy hcx hπy ↦ ?_⟩
  · simp only [realize_concatInductiveF_iff hIM, hx, hy, hπ, true_and]
    exact forall₃_congr fun len₁ w₁ w₂ ↦ imp_congr_right fun _ ↦ imp_congr
      (hcongr_arr hx hy hπ w₂) (exists_congr fun _ ↦ and_congr_right fun _ ↦
        forall_congr' fun _ ↦ imp_congr_right fun _ ↦ Iff.rfl)
  · obtain ⟨z0, hz0, hπz0⟩ := hIM.surjOn_dom 0
    refine ⟨z0, hz0, hπz0,
      (realize_concatInductiveF_iff hIM z0).mpr ⟨hz0, fun _ w₁ _ _ _ ↦ ?_⟩⟩
    exact ⟨w₁, fun _ _ _ _ ↦ Iff.rfl, fun j _ hj ↦ absurd (hπz0 ▸ hj) not_lt_zero⟩
  · rw [realize_concatInductiveF_iff hIM] at hcx ⊢
    refine ⟨hy, fun len₁ w₁ w₂ hlen₁ hw₂ ↦ ?_⟩
    have hw₂x : (isSeqArrayF I β).Realize Empty.elim ![x, w₂] := by
      rw [realize_isSeqArrayF_iff hIM] at hw₂ ⊢
      exact ⟨hx, fun i hi hlt ↦ hw₂.2 i hi (hπy ▸ hlt.trans (lt_add_one _))⟩
    obtain ⟨w, hw1, hw2⟩ := hcx.2 len₁ w₁ w₂ hlen₁ hw₂x
    rw [realize_isSeqArrayF_iff hIM] at hw₂
    obtain ⟨q₀, hq₀⟩ := hw₂.2 x hx (hπy ▸ lt_add_one _)
    obtain ⟨s₀, hs₀, hπs₀⟩ := hIM.surjOn_dom (hV.proj len₁ + hV.proj x)
    have hSeq' : T.IsSequentialVia I β := ⟨hI.to_robinsonQ_of_paMinus, hSeq⟩
    have hext := (realize_pudlakSeqExtensionSentence_iff hIM).mp (hSeq'.extSeq.2.realize_sentence M)
    obtain ⟨w', hw'⟩ := hext w q₀ s₀
    refine ⟨w', fun i hi hlt y' ↦ ?_, fun j hj hlt ↦ ?_⟩
    · have hle : hV.proj i ≤ hV.proj s₀ := hlt.le.trans (hπs₀ ▸ le_self_add)
      have hlts : hV.proj i < hV.proj s₀ := hlt.trans_le (hπs₀ ▸ le_self_add)
      have hr := hw' i y' hs₀ hi ((relMap_le _).mpr hle)
      simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, ← lt_iff_le_not_ge] at hr
      rw [hr, hw1 i hi hlt y']
      exact ⟨by rintro (⟨_, h⟩ | ⟨hne, _⟩); exacts [h, absurd hlts hne.symm.not_gt],
        fun h ↦ Or.inl ⟨hlts, h⟩⟩
    · rw [hπy, Order.lt_add_one_iff] at hlt
      rcases lt_or_eq_of_le hlt with hjx | hjx
      · obtain ⟨s, hs, hπs, hws⟩ := hw2 j hj hjx
        have hs_lt : hV.proj s < hV.proj s₀ := by
          rw [hπs, hπs₀]; exact add_lt_add_right hjx (hV.proj len₁)
        refine ⟨s, hs, hπs, fun y' ↦ ?_⟩
        have hr := hw' s y' hs₀ hs ((relMap_le _).mpr hs_lt.le)
        simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, ← lt_iff_le_not_ge] at hr
        rw [hr, hws y']
        exact ⟨by rintro (⟨_, h⟩ | ⟨hne, _⟩); exacts [h, absurd hs_lt hne.symm.not_gt],
          fun h ↦ Or.inl ⟨hs_lt, h⟩⟩
      · refine ⟨s₀, hs₀, hπs₀.trans (by rw [hjx]), fun y' ↦ ?_⟩
        have hr := hw' s₀ y' hs₀ hs₀ ((relMap_le _).mpr le_rfl)
        simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, ← lt_iff_le_not_ge] at hr
        rw [hr]
        have hq₀' : (extSeqFormula I β).Realize Empty.elim ![y', j, w₂] ↔ y' = q₀ :=
          (realize_extSeqFormula_congr hIM hj hx hjx).trans (hq₀ y')
        rw [hq₀']
        exact ⟨by rintro (⟨hlt', _⟩ | ⟨_, rfl⟩); exacts [absurd hlt' (lt_irrefl _), rfl],
          fun h ↦ Or.inr ⟨trivial, h⟩⟩

/-- `seqCutConcatF I β` is a $T$-provable definable cut of `I`. -/
@[simp]
theorem isDefinableCut_seqCutConcatF {L : Language.{0, 0}} {T : L.Theory}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    I.IsDefinableCut T (seqCutConcatF I β) :=
  isDefinableCut_solovayCutF hI (fun M _ _ _ ↦ concatInductiveF_models_props hI hSeq M)

private lemma concatInductiveF_of_mem_seqCutConcatF {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] {m : M}
    (hm : (seqCutConcatF I β).Realize Empty.elim ![m]) :
    (concatInductiveF I β).Realize Empty.elim ![m] :=
  let h := concatInductiveF_models_props hI hSeq M
  realize_of_solovayCutF hI h.1 h.2.1 h.2.2 hm

/-- Singleton array construction inside `seqCutConcatF`. -/
theorem exists_seqArray_singleton {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] (q₀ : M) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    ∃ len w : M, len ∈ I.domSet M ∧
      hV.proj len = @evalNumeral _ hV.quotientStructure 1 ∧
      (seqCutConcatF I β).Realize Empty.elim ![len] ∧
      (isSeqArrayF I β).Realize Empty.elim ![len, w] ∧
      ∀ q : M, (inSeqArrayF I β).Realize Empty.elim ![q, len, w] ↔ q = q₀ := by
  let hV := hI.validIn_of_models M
  let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure
  have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  have _ := isStrictOrderedRingOfPaMinus Q; have _ := canonicallyOrderedAddOfPaMinus Q
  have _ := succAddOrderOfPaMinus Q; have hIM := hV.interprets_quotient
  have hSeq' : T.IsSequentialVia I β := ⟨hI.to_robinsonQ_of_paMinus, hSeq⟩
  obtain ⟨len, hlen, hπlen, hlen_cut⟩ :=
    (isDefinableCut_seqCutConcatF I β hI hSeq).evalNumeral_mem hI M 1
  obtain ⟨w, hw⟩ := exists_seqCode_of_tuple hSeq' ![q₀]
  obtain ⟨z0, hz0, hπz0⟩ := hIM.surjOn_dom (evalNumeral Q 0)
  have hπlen' : hV.proj len = (1 : Q) := by simpa [evalNumeral_one] using hπlen
  have hw0 : ∀ j ∈ I.domSet M, hV.proj j < hV.proj len →
      ∃ y₀ : M, ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, j, w] ↔ y = y₀ := by
    intro j hj hjlt
    have hj0 : hV.proj j = evalNumeral Q 0 := by
      have : hV.proj j ≤ 0 := Order.lt_add_one_iff.mp (by simpa [hπlen'] using hjlt)
      exact (le_antisymm this zero_le).trans (evalNumeral_zero Q).symm
    exact ⟨q₀, hw 0 j hj hj0⟩
  refine ⟨len, w, hlen, hπlen, hlen_cut, (realize_isSeqArrayF_iff hIM len w).mpr ⟨hlen, hw0⟩,
    fun q ↦ ?_⟩
  rw [realize_inSeqArrayF_iff hIM q len w]
  refine ⟨fun ⟨_, j, hj, hjlt, hqj⟩ ↦ ?_, fun hq ↦ ?_⟩
  · have hj0 : hV.proj j = evalNumeral Q 0 := by
      have : hV.proj j ≤ 0 := Order.lt_add_one_iff.mp (by simpa [hπlen'] using hjlt)
      exact (le_antisymm this zero_le).trans (evalNumeral_zero Q).symm
    exact (hw 0 j hj hj0 q).mp hqj
  · subst hq
    refine ⟨hlen, z0, hz0, ?_, (hw 0 z0 hz0 hπz0 q).mpr rfl⟩
    rw [hπlen', hπz0, evalNumeral_zero]; exact zero_lt_one

/-- Single-element extension of a `seqCutConcatF` array. -/
theorem exists_seqArray_extend {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {len w : M}
    (hlen_cut : (seqCutConcatF I β).Realize Empty.elim ![len])
    (harr : (isSeqArrayF I β).Realize Empty.elim ![len, w]) (q₀ : M) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    ∃ len' w' : M, len' ∈ I.domSet M ∧ hV.proj len' = hV.proj len + 1 ∧
      (seqCutConcatF I β).Realize Empty.elim ![len'] ∧
      (isSeqArrayF I β).Realize Empty.elim ![len', w'] ∧
      ∀ q : M, (inSeqArrayF I β).Realize Empty.elim ![q, len', w'] ↔
        (inSeqArrayF I β).Realize Empty.elim ![q, len, w] ∨ q = q₀ := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
  have _ := succAddOrderOfPaMinus Q; have hIM := hV.interprets_quotient
  have hCut := isDefinableCut_seqCutConcatF I β hI hSeq
  have hlen : len ∈ I.domSet M :=
    (I.realize_cutSubsetDomSentence_iff M _).mp (hCut.2.1.realize_sentence M) len hlen_cut
  obtain ⟨len', hlen', hπlen'⟩ := hIM.surjOn_dom (hV.proj len + 1)
  have hlen'_cut : (seqCutConcatF I β).Realize Empty.elim ![len'] :=
    ((I.realize_cutClosedSuccSentence_iff hIM _).mp (hCut.2.2.2.1.realize_sentence M))
      len len' hlen hlen' hlen_cut (by simpa [funMap_add, funMap_one] using hπlen')
  have hSeq' : T.IsSequentialVia I β := ⟨hI.to_robinsonQ_of_paMinus, hSeq⟩
  have hext := (realize_pudlakSeqExtensionSentence_iff hIM).mp (hSeq'.extSeq.2.realize_sentence M)
  obtain ⟨w', hw'⟩ := hext w q₀ len
  rw [realize_isSeqArrayF_iff hIM] at harr
  refine ⟨len', w', hlen', hπlen', hlen'_cut, (realize_isSeqArrayF_iff hIM len' w').mpr ⟨hlen',
      fun i hi hlt ↦ ?_⟩, fun q ↦ ?_⟩
  · rw [hπlen', Order.lt_add_one_iff] at hlt
    have hr := fun y ↦ hw' i y hlen hi ((relMap_le _).mpr hlt)
    rcases lt_or_eq_of_le hlt with hlt' | heq
    · obtain ⟨y₀, hy₀⟩ := harr.2 i hi hlt'
      exact ⟨y₀, fun y ↦ by
        have h := hr y
        simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, ← lt_iff_le_not_ge] at h
        rw [h, hy₀ y]
        exact ⟨by rintro (⟨_, h'⟩ | ⟨hne, _⟩); exacts [h', absurd hlt' hne.symm.not_gt],
          fun h' ↦ Or.inl ⟨hlt', h'⟩⟩⟩
    · exact ⟨q₀, fun y ↦ by
        have h := hr y
        simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, ← lt_iff_le_not_ge] at h
        rw [h]
        exact ⟨by rintro (⟨hlt', _⟩ | ⟨_, rfl⟩); exacts [absurd heq hlt'.ne, rfl],
          fun h' ↦ Or.inr ⟨heq, h'⟩⟩⟩
  · simp only [realize_inSeqArrayF_iff hIM, hlen', hlen, true_and]
    constructor
    · rintro ⟨j, hj, hlt, hqj⟩
      rw [hπlen', Order.lt_add_one_iff] at hlt
      have hr := hw' j q hlen hj ((relMap_le _).mpr hlt)
      simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, ← lt_iff_le_not_ge] at hr
      rcases hr.mp hqj with ⟨hjlt, hqw⟩ | ⟨_, rfl⟩
      · exact Or.inl ⟨j, hj, hjlt, hqw⟩
      · exact Or.inr rfl
    · rintro (⟨j, hj, hjlt, hqw⟩ | hq)
      · have hr := hw' j q hlen hj ((relMap_le _).mpr hjlt.le)
        simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, ← lt_iff_le_not_ge] at hr
        exact ⟨j, hj, hπlen' ▸ hjlt.trans (lt_add_one _), hr.mpr (Or.inl ⟨hjlt, hqw⟩)⟩
      · have hr := hw' len q₀ hlen hlen ((relMap_le _).mpr le_rfl)
        simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, ← lt_iff_le_not_ge] at hr
        exact ⟨len, hlen, hπlen' ▸ lt_add_one _,
          hq ▸ hr.mpr (Or.inr ⟨trivial, trivial⟩)⟩

/-- Concatenation of two `seqCutConcatF` arrays inside `seqCutConcatF`. -/
theorem exists_seqArray_concat {L : Language.{0, 0}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {len₁ w₁ len₂ w₂ : M}
    (h1_cut : (seqCutConcatF I β).Realize Empty.elim ![len₁])
    (h2_cut : (seqCutConcatF I β).Realize Empty.elim ![len₂])
    (harr₁ : (isSeqArrayF I β).Realize Empty.elim ![len₁, w₁])
    (harr₂ : (isSeqArrayF I β).Realize Empty.elim ![len₂, w₂]) :
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    ∃ len₁₂ w₁₂ : M, len₁₂ ∈ I.domSet M ∧
      hV.proj len₁₂ = hV.proj len₁ + hV.proj len₂ ∧
      (seqCutConcatF I β).Realize Empty.elim ![len₁₂] ∧
      (isSeqArrayF I β).Realize Empty.elim ![len₁₂, w₁₂] ∧
      ∀ q : M, (inSeqArrayF I β).Realize Empty.elim ![q, len₁₂, w₁₂] ↔
        (inSeqArrayF I β).Realize Empty.elim ![q, len₁, w₁] ∨
        (inSeqArrayF I β).Realize Empty.elim ![q, len₂, w₂] := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
  have _ := canonicallyOrderedAddOfPaMinus Q; have hIM := hV.interprets_quotient
  have hCut := isDefinableCut_seqCutConcatF I β hI hSeq
  have hlen₁ : len₁ ∈ I.domSet M :=
    (I.realize_cutSubsetDomSentence_iff M _).mp (hCut.2.1.realize_sentence M) len₁ h1_cut
  have hlen₂ : len₂ ∈ I.domSet M :=
    (I.realize_cutSubsetDomSentence_iff M _).mp (hCut.2.1.realize_sentence M) len₂ h2_cut
  obtain ⟨len₁₂, hlen₁₂, hπlen₁₂⟩ :=
    hIM.surjOn_dom (hV.proj len₁ + hV.proj len₂)
  have h12_cut : (seqCutConcatF I β).Realize Empty.elim ![len₁₂] :=
    ((I.realize_cutClosedAddSentence_iff hIM _).mp
        (hCut.2.2.2.2.1.realize_sentence M)) len₁ len₂ len₁₂ hlen₁ hlen₂ hlen₁₂
      h1_cut h2_cut (by simpa [funMap_add] using hπlen₁₂)
  have hconc := (realize_concatInductiveF_iff hIM len₂).mp
    (concatInductiveF_of_mem_seqCutConcatF hI hSeq M h2_cut)
  obtain ⟨w₁₂, hw1, hw2⟩ := hconc.2 len₁ w₁ w₂ hlen₁ harr₂
  rw [realize_isSeqArrayF_iff hIM] at harr₁ harr₂
  refine ⟨len₁₂, w₁₂, hlen₁₂, hπlen₁₂, h12_cut, (realize_isSeqArrayF_iff hIM len₁₂ w₁₂).mpr
    ⟨hlen₁₂, fun r hr hlt ↦ ?_⟩, fun q ↦ ?_⟩
  · rw [hπlen₁₂] at hlt
    rcases lt_or_ge (hV.proj r) (hV.proj len₁) with hr₁ | hr₁
    · obtain ⟨y₀, hy₀⟩ := harr₁.2 r hr hr₁
      exact ⟨y₀, fun y ↦ (hw1 r hr hr₁ y).trans (hy₀ y)⟩
    · obtain ⟨d, hd⟩ := le_iff_exists_add.mp hr₁
      have hdlt : d < hV.proj len₂ := by
        rw [hd] at hlt; exact (add_lt_add_iff_left (hV.proj len₁)).mp hlt
      obtain ⟨dm, hdm, hπdm⟩ := hIM.surjOn_dom d
      obtain ⟨y₀, hy₀⟩ := harr₂.2 dm hdm (hπdm ▸ hdlt)
      obtain ⟨s, hs, hπs, hws⟩ := hw2 dm hdm (hπdm ▸ hdlt)
      have hsr : hV.proj s = hV.proj r := by rw [hπs, hπdm, ← hd]
      exact ⟨y₀, fun y ↦
        ((realize_extSeqFormula_congr hIM hr hs hsr.symm).trans (hws y)).trans (hy₀ y)⟩
  · simp only [realize_inSeqArrayF_iff hIM, hlen₁₂, hlen₁, hlen₂, true_and]
    constructor
    · rintro ⟨r, hr, hlt, hqr⟩
      rw [hπlen₁₂] at hlt
      rcases lt_or_ge (hV.proj r) (hV.proj len₁) with hr₁ | hr₁
      · exact Or.inl ⟨r, hr, hr₁, (hw1 r hr hr₁ q).mp hqr⟩
      · obtain ⟨d, hd⟩ := le_iff_exists_add.mp hr₁
        have hdlt : d < hV.proj len₂ := by
          rw [hd] at hlt; exact (add_lt_add_iff_left (hV.proj len₁)).mp hlt
        obtain ⟨dm, hdm, hπdm⟩ := hIM.surjOn_dom d
        obtain ⟨s, hs, hπs, hws⟩ := hw2 dm hdm (hπdm ▸ hdlt)
        have hrs : hV.proj r = hV.proj s := by rw [hd, hπs, hπdm]
        exact Or.inr ⟨dm, hdm, hπdm ▸ hdlt,
          (hws q).mp ((realize_extSeqFormula_congr hIM hr hs hrs).mp hqr)⟩
    · rintro (⟨i, hi, hilt, hqi⟩ | ⟨j, hj, hjlt, hqj⟩)
      · exact ⟨i, hi, hπlen₁₂ ▸ hilt.trans_le le_self_add, (hw1 i hi hilt q).mpr hqi⟩
      · obtain ⟨s, hs, hπs, hws⟩ := hw2 j hj hjlt
        exact ⟨s, hs, hπlen₁₂ ▸ hπs ▸ add_lt_add_right hjlt (hV.proj len₁),
          (hws q).mpr hqj⟩

end SeqArrayConcat

section NontrivialWitnesses

/-- Positive and negative `[Nontrivial]` witnesses for `seqCutConcatF` and array concatenation on
`ℕ` over `peanoTheory`. -/
theorem seqCutConcatF_nat_witness : Nontrivial ℕ ∧ ℕ ⊨ peanoTheory ∧
    ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (β : Language.arithmetic.BoundedFormula Empty 3),
      peanoTheory.InterpretsVia paMinusTheory I ∧
      peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β ∧
      I.IsDefinableCut peanoTheory (seqCutConcatF I β) ∧
      ∃ len w : ℕ, (seqCutConcatF I β).Realize Empty.elim ![len] ∧
        (inSeqArrayF I β).Realize Empty.elim ![7, len, w] ∧
        ¬ (inSeqArrayF I β).Realize Empty.elim ![9, len, w] := by
  obtain ⟨I₀, β, hSeq₀⟩ := FirstOrder.Arithmetic.peanoTheory_isSequential
  let I := I₀.restrictCut I₀.paCutFormula
  have hSeq' : peanoTheory.IsSequentialVia I β := hSeq₀.restrictCut_paCut
  have hI : peanoTheory.InterpretsVia paMinusTheory I :=
    hSeq₀.interpretsVia_robinsonQ.restrictCut_paCut
  obtain ⟨len, w, _, _, hcut, _, hmem⟩ := exists_seqArray_singleton hI hSeq'.2 (7 : ℕ)
  exact ⟨inferInstance, inferInstance, I, β, hI, hSeq'.2,
    isDefinableCut_seqCutConcatF I β hI hSeq'.2, len, w, hcut, (hmem 7).mpr rfl,
    by rw [hmem]; omega⟩

end NontrivialWitnesses

end FirstOrder.Language
