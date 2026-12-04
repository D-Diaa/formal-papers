module

public import PaperLib.ModelTheory.Arithmetic.SubstCoding

import PaperLib.ModelTheory.Arithmetic.SubstNumVec

/-!
# Beta-Coded Assignments and Internalized Term Evaluation in $\mathsf{PA}$

This module develops Gödel $\beta$-coded finite variable assignments and internalized term
evaluation inside compatible models `M ⊨ peanoTheory`:

- **Variable-assignment coding (`FirstOrder.Arithmetic.EncodesVec`,
  `FirstOrder.Arithmetic.extendsBetaFormula`)**: predicates and bounded formulas asserting that a
  single element `s : M` $\beta$-encodes a finite tuple `xs : Fin m → M`, together with single-step
  extension `extendsBetaFormula ![s, m, y, s']` for existential and universal quantifier steps.
- **Internalized term evaluation (`FirstOrder.Arithmetic.termEvalFormula`)**: an explicit
  `Language.arithmetic` formula evaluating coded arithmetic terms against $\beta$-coded variable
  assignments via bottom-up $\beta$-tables, proved total and functional in every compatible model
  `M ⊨ peanoTheory` and exact on `encodeTerm t` whenever `s` encodes `xs : Fin m → M`.

## Main declarations

- `FirstOrder.Arithmetic.EncodesVec`, `FirstOrder.Arithmetic.encodesVec_def`,
  `FirstOrder.Arithmetic.encodesVec_iff`,
  `FirstOrder.Arithmetic.exists_encodesVec`, `FirstOrder.Arithmetic.extendsBetaFormula`,
  `FirstOrder.Arithmetic.extendsBetaFormula_def`,
  `FirstOrder.Arithmetic.realize_extendsBetaFormula_iff`,
  `FirstOrder.Arithmetic.exists_extendsBetaFormula`,
  `FirstOrder.Arithmetic.EncodesVec.snoc_of_extendsBetaFormula`.
- `FirstOrder.Arithmetic.termEvalStepFormula`, `FirstOrder.Arithmetic.termEvalFormula`,
  `FirstOrder.Arithmetic.termEvalFormula_def`,
  `FirstOrder.Arithmetic.existsUnique_termEvalFormula_of_models_peanoTheory`,
  `FirstOrder.Arithmetic.realize_termEvalFormula_encodeTerm_iff`.

## Formalization notes

None.
-/

public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-! ### 1. Gödel $\beta$-Sequence Encoding of Finite Assignments -/

section BetaAssignments

/-- Predicate asserting that `s : M` encodes the finite vector `xs : Fin m → M` via
`betaFormula`. -/
def EncodesVec {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    (m : ℕ) (s : M) (xs : Fin m → M) : Prop :=
  ∀ i : Fin m, betaFormula.Realize Empty.elim ![s, (i.val : M), xs i]

/-- Definitional equation unfolding `EncodesVec`. -/
theorem encodesVec_def {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    (m : ℕ) (s : M) (xs : Fin m → M) :
    EncodesVec m s xs = ∀ i : Fin m, betaFormula.Realize Empty.elim ![s, (i.val : M), xs i] := by
  rfl

/-- Unfolding equivalence for `EncodesVec`. -/
@[simp] theorem encodesVec_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (m : ℕ) (s : M) (xs : Fin m → M) :
    EncodesVec m s xs ↔
      ∀ i : Fin m, betaFormula.Realize Empty.elim ![s, (i.val : M), xs i] :=
  Iff.rfl

/-- Every finite vector `xs : Fin m → M` in a compatible model `M ⊨ peanoTheory` is encoded by
some `s : M`. -/
theorem exists_encodesVec {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] {m : ℕ} (xs : Fin m → M) :
    ∃ s : M, EncodesVec m s xs := by
  induction m with
  | zero => exact ⟨0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    obtain ⟨s, hs⟩ := ih (fun i : Fin m ↦ xs i.castSucc)
    obtain ⟨s', hpres, hat⟩ :=
      exists_betaFormula_extend_of_models_peanoTheory s (m : M) (xs (Fin.last m))
    refine ⟨s', fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using hat
    · exact (hpres (j.val : M) (Nat.cast_lt.mpr j.isLt) (xs j.castSucc)).mpr (hs j)

/-- Bounded arithmetic formula (`&0 = s`, `&1 = m`, `&2 = y`, `&3 = s'`) asserting that `s'`
agrees with `s` at every index `i < m` and takes value `y` at index `m`. -/
def extendsBetaFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  bdAllLt (&1)
    (∀' (betaFormula.substBound ![&0, &4, &5] ⇔ betaFormula.substBound ![&3, &4, &5])) ⊓
  betaFormula.substBound ![&3, &1, &2]

/-- Definitional equation unfolding `extendsBetaFormula`. -/
theorem extendsBetaFormula_def :
    extendsBetaFormula =
      (bdAllLt (&1)
        (∀' (betaFormula.substBound ![&0, &4, &5] ⇔ betaFormula.substBound ![&3, &4, &5])) ⊓
      betaFormula.substBound ![&3, &1, &2]) := by
  rfl

private lemma fin_snoc_empty' {α : Type*} (x : α) : Fin.snoc (![] : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_cons' {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (x : α) :
    Fin.snoc (Matrix.vecCons a v) x = Matrix.vecCons a (Fin.snoc v x) := by
  ext i; refine Fin.lastCases (by simp [Fin.last]) (fun j ↦ ?_) i
  refine Fin.cases (by simp) (fun k ↦ by simp) j

private lemma fin6_val4' {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 4 = e := rfl

private lemma fin6_val5' {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 5 = f := rfl

private lemma realize_bvar'' {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

private lemma realize_subst3'' {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

private lemma realize_subst5'' {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 5)
    (t₀ t₁ t₂ t₃ t₄ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃, t₄]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs),
        t₃.realize (Sum.elim Empty.elim xs), t₄.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

/-- Semantic unfolding of `extendsBetaFormula` in any compatible arithmetic structure. -/
theorem realize_extendsBetaFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (s m y s' : M) :
    extendsBetaFormula.Realize Empty.elim ![s, m, y, s'] ↔
      (∀ i < m, ∀ r : M,
        betaFormula.Realize Empty.elim ![s, i, r] ↔ betaFormula.Realize Empty.elim ![s', i, r]) ∧
      betaFormula.Realize Empty.elim ![s', m, y] := by
  simp only [extendsBetaFormula, BoundedFormula.realize_inf, realize_bdAllLt,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_subst3'', realize_bvar'',
    fin_snoc_cons', fin_snoc_empty', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, fin6_val4', fin6_val5']
  exact Iff.rfl

/-- Any sequence code `s` admits an extension `s'` satisfying `extendsBetaFormula ![s, m, y, s']`
in every compatible model `M ⊨ peanoTheory`. -/
theorem exists_extendsBetaFormula {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (s m y : M) :
    ∃ s' : M, extendsBetaFormula.Realize Empty.elim ![s, m, y, s'] := by
  obtain ⟨s', hpres, hat⟩ := exists_betaFormula_extend_of_models_peanoTheory s m y
  exact ⟨s', (realize_extendsBetaFormula_iff s m y s').mpr
    ⟨fun i hi r ↦ (hpres i hi r).symm, hat⟩⟩

/-- If `s` encodes `xs : Fin m → M` and `extendsBetaFormula ![s, (m : M), y, s']`, then `s'`
encodes `Fin.snoc xs y`. -/
theorem EncodesVec.snoc_of_extendsBetaFormula {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {m : ℕ} {s s' y : M} {xs : Fin m → M}
    (hs : EncodesVec m s xs)
    (hext : extendsBetaFormula.Realize Empty.elim ![s, (m : M), y, s']) :
    EncodesVec (m + 1) s' (Fin.snoc xs y) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨hpres, hat⟩ := (realize_extendsBetaFormula_iff s (m : M) y s').mp hext
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using hat
  · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    exact (hpres (j.val : M) (Nat.cast_lt.mpr j.isLt) (xs j)).mp (hs j)

end BetaAssignments

/-! ### 2. Internalized Term Evaluation Formula `termEvalFormula` -/

section TermEvaluation

/-- Single-step validity formula (`&0 = s, &1 = c, &2 = i, &3 = x, &4 = y`) for a bottom-up
$\beta$-coded term-evaluation table evaluating coded terms `x` relative to assignment `s`. -/
def termEvalStepFormula : Language.arithmetic.BoundedFormula Empty 5 :=
  ∃' ∃' (pairFormula.substBound ![&5, &6, &3] ⊓
    ((&5 =' 0 ⊓ betaFormula.substBound ![&0, &6, &4]) ⊔
     (&5 =' 1 ⊓ &4 =' 0) ⊔
     (&5 =' (1 + 1) ⊓ &4 =' 1) ⊔
     ((&5 =' (1 + 1 + 1) ⊔ &5 =' (1 + 1 + 1 + 1)) ⊓
      ∃' ∃' ∃' ∃' ∃' ∃'
        (pairFormula.substBound ![&7, &8, &6] ⊓
         bdExLt (&2) (pairFormula.substBound ![&7, &9, &11] ⊓
           betaFormula.substBound ![&1, &13, &11]) ⊓
         bdExLt (&2) (pairFormula.substBound ![&8, &10, &12] ⊓
           betaFormula.substBound ![&1, &13, &12]) ⊓
         (&5 =' (1 + 1 + 1) ⟹ &4 =' (&9 + &10)) ⊓
         (&5 =' (1 + 1 + 1 + 1) ⟹ &4 =' (&9 * &10)))) ⊔
     (Term.lt (1 + 1 + 1 + 1) (&5) ⊓ &4 =' 0)))

/-- Explicit formula (`&0 = t`, `&1 = s`, `&2 = val`) evaluating coded terms `encodeTerm t` against
$\beta$-coded assignments `s`. -/
def termEvalFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' ∃'
    ((∃' (pairFormula.substBound ![&0, &2, &5] ⊓ betaFormula.substBound ![&4, &3, &5])) ⊓
     bdAllLe (&3) (∃' ∃' ∃'
       (pairFormula.substBound ![&7, &8, &6] ⊓ betaFormula.substBound ![&4, &5, &6] ⊓
        termEvalStepFormula.substBound ![&1, &4, &5, &7, &8])))

/-- Definitional equation unfolding `termEvalFormula`. -/
theorem termEvalFormula_def :
    termEvalFormula =
      (∃' ∃'
        ((∃' (pairFormula.substBound ![&0, &2, &5] ⊓ betaFormula.substBound ![&4, &3, &5])) ⊓
         bdAllLe (&3) (∃' ∃' ∃'
           (pairFormula.substBound ![&7, &8, &6] ⊓ betaFormula.substBound ![&4, &5, &6] ⊓
            termEvalStepFormula.substBound ![&1, &4, &5, &7, &8])))) := by
  rfl

private lemma realize_termEvalStep_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (s c i x y : M) :
    termEvalStepFormula.Realize Empty.elim ![s, c, i, x, y] ↔
      ∃ tag pay : M, pairFormula.Realize Empty.elim ![tag, pay, x] ∧
        ((tag = 0 ∧ betaFormula.Realize Empty.elim ![s, pay, y]) ∨
         (tag = 1 ∧ y = 0) ∨
         (tag = 1 + 1 ∧ y = 1) ∨
         ((tag = 1 + 1 + 1 ∨ tag = 1 + 1 + 1 + 1) ∧
          ∃ a₁ a₂ b₁ b₂ e₁ e₂ : M,
            pairFormula.Realize Empty.elim ![a₁, a₂, pay] ∧
            (∃ j₁ < i, pairFormula.Realize Empty.elim ![a₁, b₁, e₁] ∧
              betaFormula.Realize Empty.elim ![c, j₁, e₁]) ∧
            (∃ j₂ < i, pairFormula.Realize Empty.elim ![a₂, b₂, e₂] ∧
              betaFormula.Realize Empty.elim ![c, j₂, e₂]) ∧
            (tag = 1 + 1 + 1 → y = b₁ + b₂) ∧
            (tag = 1 + 1 + 1 + 1 → y = b₁ * b₂)) ∨
         (1 + 1 + 1 + 1 < tag ∧ y = 0)) := by
  simp only [termEvalStepFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    Term.realize_lt, realize_bdExLt, realize_subst3'', realize_zero, realize_one, realize_add,
    realize_mul, realize_bvar'', fin_snoc_cons', fin_snoc_empty', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    and_assoc, or_assoc]; rfl

private lemma realize_termEvalFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (t s val : M) :
    termEvalFormula.Realize Empty.elim ![t, s, val] ↔
      ∃ L c : M,
        (∃ eL : M, pairFormula.Realize Empty.elim ![t, val, eL] ∧
          betaFormula.Realize Empty.elim ![c, L, eL]) ∧
        ∀ i ≤ L, ∃ e x y : M,
          pairFormula.Realize Empty.elim ![x, y, e] ∧
          betaFormula.Realize Empty.elim ![c, i, e] ∧
          termEvalStepFormula.Realize Empty.elim ![s, c, i, x, y] := by
  simp only [termEvalFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdAllLe, realize_subst3'', realize_subst5'', realize_bvar'', fin_snoc_cons',
    fin_snoc_empty', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    and_assoc]; rfl

private lemma uniq_eq {α : Type*} {P : α → Prop} (h : ∃! x, P x) {a b : α}
    (ha : P a) (hb : P b) : a = b := by
  obtain ⟨_, _, hu⟩ := h; exact (hu a ha).trans (hu b hb).symm

private lemma unpair_eq {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] {a₁ a₂ b₁ b₂ p : M}
    (h1 : pairFormula.Realize Empty.elim ![a₁, a₂, p])
    (h2 : pairFormula.Realize Empty.elim ![b₁, b₂, p]) : a₁ = b₁ ∧ a₂ = b₂ :=
  Prod.mk.inj <| uniq_eq (existsUnique_unpair_of_models_peanoTheory p)
    ⟨h1, pairFormula_le_of_models_peanoTheory h1⟩ ⟨h2, pairFormula_le_of_models_peanoTheory h2⟩

private lemma pa_ind {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1))
    (u : Fin k → M) (h0 : φ.Realize Empty.elim (Fin.snoc u 0))
    (hstep : ∀ x : M, φ.Realize Empty.elim (Fin.snoc u x) →
      φ.Realize Empty.elim (Fin.snoc u (x + 1)))
    (x : M) : φ.Realize Empty.elim (Fin.snoc u x) := by
  have hind : M ⊨ inductionSentence φ :=
    Theory.realize_sentence_of_mem peanoTheory (inductionSentence_mem_peanoTheory φ)
  rw [realize_inductionSentence] at hind
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [hemp] at hind; exact hind u ⟨h0, hstep⟩ x

private lemma pa_strong_exUnique_termEval {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (s : M)
    (hstep_at : ∀ u : M, (∀ v < u, ∃! r : M, termEvalFormula.Realize Empty.elim ![v, s, r]) →
      ∃! r : M, termEvalFormula.Realize Empty.elim ![u, s, r]) (a : M) :
    ∃! r : M, termEvalFormula.Realize Empty.elim ![a, s, r] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let indF : Language.arithmetic.BoundedFormula Empty 2 :=
    bdAllLe (&1) (∃' (termEvalFormula.substBound ![&2, &0, &3] ⊓
      ∀' (termEvalFormula.substBound ![&2, &0, &4] ⟹ &4 =' &3)))
  have hindF : ∀ m : M, indF.Realize Empty.elim (Fin.snoc ![s] m) ↔
      ∀ u ≤ m, ∃! r : M, termEvalFormula.Realize Empty.elim ![u, s, r] := fun m ↦ by
    simp only [indF, realize_bdAllLe, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
      realize_subst3'', realize_bvar'', fin_snoc_cons', fin_snoc_empty',
      Matrix.cons_val_zero]; rfl
  refine (hindF a).mp (pa_ind indF ![s] ((hindF 0).mpr fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu zero_le; subst hu0
    exact hstep_at 0 fun _ hv ↦ absurd hv (not_lt_of_ge zero_le))
    (fun m hm ↦ (hindF (m + 1)).mpr fun u hu ↦
      (lt_or_eq_of_le hu).elim (fun hlt ↦ (hindF m).mp hm u (Order.lt_add_one_iff.mp hlt))
        (fun heq ↦ heq ▸ hstep_at (m + 1) fun v hv ↦
          (hindF m).mp hm v (Order.lt_add_one_iff.mp hv))) a) a le_rfl

private lemma termEvalStep_shift {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {s c₁ c₂ shift bound : M}
    (hagree : ∀ j ≤ bound, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c₂, shift + j, e])
    {i x y : M} (hi : i ≤ bound)
    (hst : termEvalStepFormula.Realize Empty.elim ![s, c₁, i, x, y]) :
    termEvalStepFormula.Realize Empty.elim ![s, c₂, shift + i, x, y] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨tag, pay, hp, hcase⟩ := (realize_termEvalStep_M s c₁ i x y).mp hst
  refine (realize_termEvalStep_M s c₂ (shift + i) x y).mpr ⟨tag, pay, hp, ?_⟩
  rcases hcase with h0 | h1 | h2 | ⟨htag, a₁, a₂, b₁, b₂, e₁, e₂, hpa,
    ⟨j₁, hj₁, he₁, hβ₁⟩, ⟨j₂, hj₂, he₂, hβ₂⟩, hadd, hmul⟩ | hgt
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨htag, a₁, a₂, b₁, b₂, e₁, e₂, hpa,
      ⟨shift + j₁, add_lt_add_right hj₁ shift, he₁, hagree j₁ (hj₁.le.trans hi) e₁ hβ₁⟩,
      ⟨shift + j₂, add_lt_add_right hj₂ shift, he₂, hagree j₂ (hj₂.le.trans hi) e₂ hβ₂⟩,
      hadd, hmul⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hgt)))

private lemma exists_betaTable_bin_eval {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (s : M)
    {L₁ L₂ c₁ c₂ a₁ b₁ a₂ b₂ e₁ e₂ t r : M}
    (hp₁ : pairFormula.Realize Empty.elim ![a₁, b₁, e₁])
    (hβ₁ : betaFormula.Realize Empty.elim ![c₁, L₁, e₁])
    (hst₁ : ∀ i ≤ L₁, ∃ e x y : M, pairFormula.Realize Empty.elim ![x, y, e] ∧
      betaFormula.Realize Empty.elim ![c₁, i, e] ∧
      termEvalStepFormula.Realize Empty.elim ![s, c₁, i, x, y])
    (hp₂ : pairFormula.Realize Empty.elim ![a₂, b₂, e₂])
    (hβ₂ : betaFormula.Realize Empty.elim ![c₂, L₂, e₂])
    (hst₂ : ∀ i ≤ L₂, ∃ e x y : M, pairFormula.Realize Empty.elim ![x, y, e] ∧
      betaFormula.Realize Empty.elim ![c₂, i, e] ∧
      termEvalStepFormula.Realize Empty.elim ![s, c₂, i, x, y])
    (hlast : ∀ c N : M,
      (∃ j₁ < N, pairFormula.Realize Empty.elim ![a₁, b₁, e₁] ∧
        betaFormula.Realize Empty.elim ![c, j₁, e₁]) →
      (∃ j₂ < N, pairFormula.Realize Empty.elim ![a₂, b₂, e₂] ∧
        betaFormula.Realize Empty.elim ![c, j₂, e₂]) →
      termEvalStepFormula.Realize Empty.elim ![s, c, N, t, r]) :
    termEvalFormula.Realize Empty.elim ![t, s, r] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let N₁ : M := L₁ + 1; let N₂ : M := N₁ + L₂ + 1
  obtain ⟨c', hc'₁, hc'₂⟩ := exists_betaFormula_concat_of_models_peanoTheory L₁ L₂ c₁ c₂
  obtain ⟨eN, heN, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t r
  obtain ⟨c, hc_pres, hc_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c' N₂ eN
  have hagree₁ : ∀ j ≤ L₁, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c, 0 + j, e] := fun j hj e he ↦ by
    rw [zero_add]
    exact (hc_pres j (lt_of_le_of_lt (hj.trans (le_self_add : L₁ ≤ N₁))
      (lt_of_le_of_lt le_self_add (lt_add_of_pos_right _ zero_lt_one))) e).mpr (hc'₁ j hj e he)
  have hagree₂ : ∀ j ≤ L₂, ∀ e : M, betaFormula.Realize Empty.elim ![c₂, j, e] →
      betaFormula.Realize Empty.elim ![c, N₁ + j, e] := fun j hj e he ↦
    (hc_pres (N₁ + j) (lt_of_le_of_lt (add_le_add_right hj N₁)
      (lt_add_of_pos_right _ zero_lt_one)) e).mpr (hc'₂ j hj e he)
  refine (realize_termEvalFormula_M t s r).mpr ⟨N₂, c, ⟨eN, heN, hc_at⟩, fun i hi ↦ ?_⟩
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have hi' : i ≤ N₁ + L₂ := Order.lt_add_one_iff.mp hlt
    rcases lt_or_ge i N₁ with hlt1 | hge1
    · have hi1 : i ≤ L₁ := Order.lt_add_one_iff.mp hlt1
      obtain ⟨e, x, y, hpxy, hβi, hst⟩ := hst₁ i hi1
      exact ⟨e, x, y, hpxy, by simpa only [zero_add] using hagree₁ i hi1 e hβi,
        by simpa only [zero_add] using termEvalStep_shift hagree₁ hi1 hst⟩
    · obtain ⟨j, hj⟩ := exists_add_of_le hge1
      have hjL : j ≤ L₂ := by rw [hj] at hi'; exact (add_le_add_iff_left N₁).mp hi'
      obtain ⟨e, x, y, hpxy, hβj, hst⟩ := hst₂ j hjL
      subst hj
      exact ⟨e, x, y, hpxy, hagree₂ j hjL e hβj, termEvalStep_shift hagree₂ hjL hst⟩
  · exact ⟨eN, t, r, heN, hc_at, hlast c N₂
      ⟨L₁, lt_of_le_of_lt (le_self_add.trans le_self_add) (lt_add_of_pos_right _ zero_lt_one),
        hp₁, by simpa only [zero_add] using hagree₁ L₁ le_rfl e₁ hβ₁⟩
      ⟨N₁ + L₂, lt_add_of_pos_right _ zero_lt_one, hp₂, hagree₂ L₂ le_rfl e₂ hβ₂⟩⟩

private lemma termEvalFormula_of_base {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {s t r : M}
    (hstep : ∀ c : M, termEvalStepFormula.Realize Empty.elim ![s, c, 0, t, r]) :
    termEvalFormula.Realize Empty.elim ![t, s, r] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨e, he, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t r
  obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory e
  refine (realize_termEvalFormula_M t s r).mpr ⟨0, c, ⟨e, he, hc⟩, fun i hi ↦ ?_⟩
  have hi0 : i = 0 := le_antisymm hi zero_le; subst hi0
  exact ⟨e, t, r, he, hc, hstep c⟩

private lemma termEval_unpack {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {t s r tag pay : M}
    (hp : pairFormula.Realize Empty.elim ![tag, pay, t])
    (h : termEvalFormula.Realize Empty.elim ![t, s, r]) :
    (tag = 0 ∧ betaFormula.Realize Empty.elim ![s, pay, r]) ∨
    (tag = 1 ∧ r = 0) ∨
    (tag = 1 + 1 ∧ r = 1) ∨
    ((tag = 1 + 1 + 1 ∨ tag = 1 + 1 + 1 + 1) ∧
      ∃ a₁ a₂ b₁ b₂ : M,
        pairFormula.Realize Empty.elim ![a₁, a₂, pay] ∧
        termEvalFormula.Realize Empty.elim ![a₁, s, b₁] ∧
        termEvalFormula.Realize Empty.elim ![a₂, s, b₂] ∧
        (tag = 1 + 1 + 1 → r = b₁ + b₂) ∧
        (tag = 1 + 1 + 1 + 1 → r = b₁ * b₂)) ∨
    (1 + 1 + 1 + 1 < tag ∧ r = 0) := by
  obtain ⟨L, c, ⟨eL, hpeL, hβL⟩, hst⟩ := (realize_termEvalFormula_M t s r).mp h
  obtain ⟨e, t', r', hpe', hβ', hste⟩ := hst L le_rfl
  rw [uniq_eq (existsUnique_betaFormula_of_models_peanoTheory c L) hβ' hβL] at hpe'
  obtain ⟨rfl, rfl⟩ := unpair_eq hpe' hpeL
  obtain ⟨tag', pay', hp', hcase⟩ := (realize_termEvalStep_M s c L t' r').mp hste
  obtain ⟨rfl, rfl⟩ := unpair_eq hp' hp
  rcases hcase with h0 | h1 | h2 | ⟨htag, a₁, a₂, b₁, b₂, e₁, e₂, hpa,
    ⟨j₁, hj₁, he₁, hβ₁⟩, ⟨j₂, hj₂, he₂, hβ₂⟩, hadd, hmul⟩ | hgt
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨htag, a₁, a₂, b₁, b₂, hpa,
      (realize_termEvalFormula_M a₁ s b₁).mpr
        ⟨j₁, c, ⟨e₁, he₁, hβ₁⟩, fun i hi ↦ hst i (hi.trans hj₁.le)⟩,
      (realize_termEvalFormula_M a₂ s b₂).mpr
        ⟨j₂, c, ⟨e₂, he₂, hβ₂⟩, fun i hi ↦ hst i (hi.trans hj₂.le)⟩,
      hadd, hmul⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hgt)))

private lemma cases_tag4 {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] (t : M) :
    t = 0 ∨ t = 1 ∨ t = 1 + 1 ∨ (t = 1 + 1 + 1 ∨ t = 1 + 1 + 1 + 1) ∨ 1 + 1 + 1 + 1 < t := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rcases eq_or_lt_of_le (zero_le : (0 : M) ≤ t) with h0 | h0; · exact Or.inl h0.symm
  rcases eq_or_lt_of_le (by simpa only [zero_add] using Order.add_one_le_iff.mpr h0 : (1 : M) ≤ t)
    with h1 | h1; · exact Or.inr (Or.inl h1.symm)
  rcases eq_or_lt_of_le (Order.add_one_le_iff.mpr h1) with h2 | h2
  · exact Or.inr (Or.inr (Or.inl h2.symm))
  rcases eq_or_lt_of_le (Order.add_one_le_iff.mpr h2) with h3 | h3
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h3.symm))))
  rcases eq_or_lt_of_le (Order.add_one_le_iff.mpr h3) with h4 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h4.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

private lemma tag_chain {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] :
    ((0 : M) < 1) ∧ ((1 : M) < 1 + 1) ∧ ((1 : M) + 1 < 1 + 1 + 1) ∧
      ((1 : M) + 1 + 1 < 1 + 1 + 1 + 1) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact ⟨zero_lt_one, lt_add_of_pos_right _ zero_lt_one,
    lt_add_of_pos_right _ zero_lt_one, lt_add_of_pos_right _ zero_lt_one⟩

/-- `termEvalFormula` is provably total and functional in every compatible model `M ⊨ peanoTheory`.
-/
theorem existsUnique_termEvalFormula_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (t s : M) :
    ∃! val : M, termEvalFormula.Realize Empty.elim ![t, s, val] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨h01, h12, h23, h34⟩ := tag_chain (M := M)
  exact pa_strong_exUnique_termEval s (fun u ih ↦ by
    obtain ⟨⟨tag, pay⟩, ⟨hpu, _⟩, _⟩ := existsUnique_unpair_of_models_peanoTheory u
    dsimp only at hpu
    rcases cases_tag4 tag with rfl | rfl | rfl | h34' | hgt4
    · obtain ⟨v, hv, hvu⟩ := existsUnique_betaFormula_of_models_peanoTheory s pay
      refine ⟨v, termEvalFormula_of_base fun c ↦ (realize_termEvalStep_M s c 0 u v).mpr
        ⟨0, pay, hpu, Or.inl ⟨rfl, hv⟩⟩, fun r hr ↦ ?_⟩
      rcases termEval_unpack hpu hr with ⟨_, hβ⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hvu r hβ
      · exact absurd h (ne_of_lt h01)
      · exact absurd h (ne_of_lt (h01.trans h12))
      · rcases h with h | h
        · exact absurd h (ne_of_lt (h01.trans (h12.trans h23)))
        · exact absurd h (ne_of_lt (h01.trans (h12.trans (h23.trans h34))))
      · exact absurd h (not_lt_of_ge zero_le)
    · refine ⟨0, termEvalFormula_of_base fun c ↦ (realize_termEvalStep_M s c 0 u 0).mpr
        ⟨1, pay, hpu, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun r hr ↦ ?_⟩
      rcases termEval_unpack hpu hr with ⟨h, _⟩ | ⟨_, hr0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (ne_of_gt h01)
      · exact hr0
      · exact absurd h (ne_of_lt h12)
      · rcases h with h | h
        · exact absurd h (ne_of_lt (h12.trans h23))
        · exact absurd h (ne_of_lt (h12.trans (h23.trans h34)))
      · exact absurd h (not_lt_of_gt (h12.trans (h23.trans h34)))
    · refine ⟨1, termEvalFormula_of_base fun c ↦ (realize_termEvalStep_M s c 0 u 1).mpr
        ⟨1 + 1, pay, hpu, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, fun r hr ↦ ?_⟩
      rcases termEval_unpack hpu hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hr1⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (ne_of_gt (h01.trans h12))
      · exact absurd h (ne_of_gt h12)
      · exact hr1
      · rcases h with h | h
        · exact absurd h (ne_of_lt h23)
        · exact absurd h (ne_of_lt (h23.trans h34))
      · exact absurd h (not_lt_of_gt (h23.trans h34))
    · obtain ⟨⟨a₁, a₂⟩, ⟨hpa, _⟩, _⟩ := existsUnique_unpair_of_models_peanoTheory pay
      dsimp only at hpa
      have htag_pos : (0 : M) < tag := by
        rcases h34' with rfl | rfl
        · exact h01.trans (h12.trans h23)
        · exact h01.trans (h12.trans (h23.trans h34))
      have hpay_lt : pay < u := lt_of_pairFormula_pos_left hpu htag_pos
      obtain ⟨b₁, hb₁, hb₁_u⟩ :=
        ih a₁ (lt_of_le_of_lt (pairFormula_le_of_models_peanoTheory hpa).1 hpay_lt)
      obtain ⟨b₂, hb₂, hb₂_u⟩ :=
        ih a₂ (lt_of_le_of_lt (pairFormula_le_of_models_peanoTheory hpa).2 hpay_lt)
      obtain ⟨L₁, c₁, ⟨e₁, he₁, hβ₁⟩, hst₁⟩ := (realize_termEvalFormula_M a₁ s b₁).mp hb₁
      obtain ⟨L₂, c₂, ⟨e₂, he₂, hβ₂⟩, hst₂⟩ := (realize_termEvalFormula_M a₂ s b₂).mp hb₂
      let r₀ : M := if tag = 1 + 1 + 1 then b₁ + b₂ else b₁ * b₂
      have hex₀ : termEvalFormula.Realize Empty.elim ![u, s, r₀] :=
        exists_betaTable_bin_eval s he₁ hβ₁ hst₁ he₂ hβ₂ hst₂ fun c N h₁ h₂ ↦
          (realize_termEvalStep_M s c N u r₀).mpr
            ⟨tag, pay, hpu, Or.inr (Or.inr (Or.inr (Or.inl ⟨h34', a₁, a₂, b₁, b₂, e₁, e₂,
              hpa, h₁, h₂,
              fun h3 ↦ by simp [r₀, h3],
              fun h4 ↦ by
                have hne : tag ≠ 1 + 1 + 1 := h4 ▸ ne_of_gt h34
                simp [r₀, hne]⟩)))⟩
      refine ⟨r₀, hex₀, fun r hr ↦ ?_⟩
      rcases termEval_unpack hpu hr with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, a₁', a₂', b₁', b₂', hpa', hb₁', hb₂', hadd, hmul⟩ | ⟨h, _⟩
      · rcases h34' with rfl | rfl
        · exact absurd h (ne_of_gt (h01.trans (h12.trans h23)))
        · exact absurd h (ne_of_gt (h01.trans (h12.trans (h23.trans h34))))
      · rcases h34' with rfl | rfl
        · exact absurd h (ne_of_gt (h12.trans h23))
        · exact absurd h (ne_of_gt (h12.trans (h23.trans h34)))
      · rcases h34' with rfl | rfl
        · exact absurd h (ne_of_gt h23)
        · exact absurd h (ne_of_gt (h23.trans h34))
      · obtain ⟨rfl, rfl⟩ := unpair_eq hpa' hpa
        rw [hb₁_u b₁' hb₁', hb₂_u b₂' hb₂'] at hadd hmul
        rcases h34' with rfl | rfl
        · simp [r₀, hadd rfl]
        · have hne : (1 : M) + 1 + 1 + 1 ≠ 1 + 1 + 1 := ne_of_gt h34
          simp [r₀, hmul rfl, hne]
      · rcases h34' with rfl | rfl
        · exact absurd h (not_lt_of_gt h34)
        · exact absurd h (lt_irrefl _)
    · refine ⟨0, termEvalFormula_of_base fun c ↦ (realize_termEvalStep_M s c 0 u 0).mpr
        ⟨tag, pay, hpu, Or.inr (Or.inr (Or.inr (Or.inr ⟨hgt4, rfl⟩)))⟩, fun r hr ↦ ?_⟩
      rcases termEval_unpack hpu hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hr0⟩
      · exact absurd h (ne_of_gt (h01.trans (h12.trans (h23.trans (h34.trans hgt4)))))
      · exact absurd h (ne_of_gt (h12.trans (h23.trans (h34.trans hgt4))))
      · exact absurd h (ne_of_gt (h23.trans (h34.trans hgt4)))
      · rcases h with h | h
        · exact absurd h (ne_of_gt (h34.trans hgt4))
        · exact absurd h (ne_of_gt hgt4)
      · exact hr0) t

/-- Whenever `s` encodes `xs : Fin m → M` in a compatible model `M ⊨ peanoTheory`,
`termEvalFormula` evaluates `(encodeTerm t : M)` uniquely to `t.realize (Sum.elim Empty.elim xs)`.
-/
theorem realize_termEvalFormula_encodeTerm_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {m : ℕ} {s : M} {xs : Fin m → M}
    (hs : EncodesVec m s xs) (t : Language.arithmetic.Term (Empty ⊕ Fin m)) (val : M) :
    termEvalFormula.Realize Empty.elim ![(encodeTerm t : M), s, val] ↔
      val = t.realize (Sum.elim Empty.elim xs) := by
  have hval : termEvalFormula.Realize Empty.elim
      ![(encodeTerm t : M), s, t.realize (Sum.elim Empty.elim xs)] := by
    induction t with
    | var x =>
      rcases x with e | i; · exact e.elim
      rw [encodeTerm_var]
      exact termEvalFormula_of_base fun c ↦ (realize_termEvalStep_M s c 0 _ _).mpr
        ⟨0, (i.val : M), by simpa using pairFormula_natCast_M (M := M) 0 i.val,
          Or.inl ⟨rfl, hs i⟩⟩
    | func f ts ih =>
      rcases f with f | f
      · cases f with
        | zero =>
          have hts : ts = ![] := funext fun i ↦ i.elim0
          have henc : encodeTerm (Term.func (Sum.inl .zero) ts :
              Language.arithmetic.Term (Empty ⊕ Fin m)) = Nat.pair 1 0 := by
            rw [hts]; exact encodeTerm_zero
          have hreal : (Term.func (Sum.inl .zero) ts :
              Language.arithmetic.Term (Empty ⊕ Fin m)).realize (Sum.elim Empty.elim xs) = 0 :=
            CompatibleArithmetic.funMap_zero _
          rw [henc, hreal]
          exact termEvalFormula_of_base fun c ↦ (realize_termEvalStep_M s c 0 _ 0).mpr
            ⟨1, 0, by simpa using pairFormula_natCast_M (M := M) 1 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        | one =>
          have hts : ts = ![] := funext fun i ↦ i.elim0
          have henc : encodeTerm (Term.func (Sum.inl .one) ts :
              Language.arithmetic.Term (Empty ⊕ Fin m)) = Nat.pair 2 0 := by
            rw [hts]; exact encodeTerm_one
          have hreal : (Term.func (Sum.inl .one) ts :
              Language.arithmetic.Term (Empty ⊕ Fin m)).realize (Sum.elim Empty.elim xs) = 1 :=
            CompatibleArithmetic.funMap_one _
          rw [henc, hreal]
          exact termEvalFormula_of_base fun c ↦ (realize_termEvalStep_M s c 0 _ 1).mpr
            ⟨1 + 1, 0, by simpa using pairFormula_tag2_natCast_M (M := M) 0,
              Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        | add =>
          let u₁ := (ts 0).realize (Sum.elim Empty.elim xs)
          let u₂ := (ts 1).realize (Sum.elim Empty.elim xs)
          have hts : ts = ![ts 0, ts 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
          have henc : encodeTerm (Term.func (Sum.inl .add) ts :
              Language.arithmetic.Term (Empty ⊕ Fin m)) =
              Nat.pair 3 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1))) := by
            rw [hts]; exact encodeTerm_add (ts 0) (ts 1)
          have hreal : (Term.func (Sum.inl .add) ts :
              Language.arithmetic.Term (Empty ⊕ Fin m)).realize (Sum.elim Empty.elim xs) =
              u₁ + u₂ := CompatibleArithmetic.funMap_add _
          rw [hreal]
          obtain ⟨L₁, c₁, ⟨e₁, he₁, hβ₁⟩, hst₁⟩ :=
            (realize_termEvalFormula_M (encodeTerm (ts 0) : M) s u₁).mp (ih 0)
          obtain ⟨L₂, c₂, ⟨e₂, he₂, hβ₂⟩, hst₂⟩ :=
            (realize_termEvalFormula_M (encodeTerm (ts 1) : M) s u₂).mp (ih 1)
          have hp_inner : pairFormula.Realize Empty.elim
              ![(encodeTerm (ts 0) : M), (encodeTerm (ts 1) : M),
                (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)) : M)] :=
            pairFormula_natCast_M _ _
          have hp_outer : pairFormula.Realize Empty.elim
              ![(1 : M) + 1 + 1, (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)) : M),
                (encodeTerm (Term.func (Sum.inl .add) ts :
                  Language.arithmetic.Term (Empty ⊕ Fin m)) : M)] := by
            rw [henc]; exact pairFormula_tag3_natCast_M _
          exact exists_betaTable_bin_eval s he₁ hβ₁ hst₁ he₂ hβ₂ hst₂ fun c N h₁ h₂ ↦
            (realize_termEvalStep_M s c N _ (u₁ + u₂)).mpr
              ⟨1 + 1 + 1, _, hp_outer, Or.inr (Or.inr (Or.inr (Or.inl
                ⟨Or.inl rfl, _, _, _, _, _, _, hp_inner, h₁, h₂, fun _ ↦ rfl,
                  fun h ↦ absurd h (ne_of_lt tag_chain.2.2.2)⟩)))⟩
        | mul =>
          let u₁ := (ts 0).realize (Sum.elim Empty.elim xs)
          let u₂ := (ts 1).realize (Sum.elim Empty.elim xs)
          have hts : ts = ![ts 0, ts 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
          have henc : encodeTerm (Term.func (Sum.inl .mul) ts :
              Language.arithmetic.Term (Empty ⊕ Fin m)) =
              Nat.pair 4 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1))) := by
            rw [hts]; exact encodeTerm_mul (ts 0) (ts 1)
          have hreal : (Term.func (Sum.inl .mul) ts :
              Language.arithmetic.Term (Empty ⊕ Fin m)).realize (Sum.elim Empty.elim xs) =
              u₁ * u₂ := CompatibleArithmetic.funMap_mul _
          rw [hreal]
          obtain ⟨L₁, c₁, ⟨e₁, he₁, hβ₁⟩, hst₁⟩ :=
            (realize_termEvalFormula_M (encodeTerm (ts 0) : M) s u₁).mp (ih 0)
          obtain ⟨L₂, c₂, ⟨e₂, he₂, hβ₂⟩, hst₂⟩ :=
            (realize_termEvalFormula_M (encodeTerm (ts 1) : M) s u₂).mp (ih 1)
          have hp_inner : pairFormula.Realize Empty.elim
              ![(encodeTerm (ts 0) : M), (encodeTerm (ts 1) : M),
                (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)) : M)] :=
            pairFormula_natCast_M _ _
          have hp_outer : pairFormula.Realize Empty.elim
              ![(1 : M) + 1 + 1 + 1, (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)) : M),
                (encodeTerm (Term.func (Sum.inl .mul) ts :
                  Language.arithmetic.Term (Empty ⊕ Fin m)) : M)] := by
            rw [henc]; exact pairFormula_tag4_natCast_M _
          exact exists_betaTable_bin_eval s he₁ hβ₁ hst₁ he₂ hβ₂ hst₂ fun c N h₁ h₂ ↦
            (realize_termEvalStep_M s c N _ (u₁ * u₂)).mpr
              ⟨1 + 1 + 1 + 1, _, hp_outer, Or.inr (Or.inr (Or.inr (Or.inl
                ⟨Or.inr rfl, _, _, _, _, _, _, hp_inner, h₁, h₂,
                  fun h ↦ absurd h (ne_of_gt tag_chain.2.2.2), fun _ ↦ rfl⟩)))⟩
      · exact f.elim
  exact ⟨fun h ↦ uniq_eq (existsUnique_termEvalFormula_of_models_peanoTheory _ s) h hval,
    fun h ↦ h ▸ hval⟩

end TermEvaluation

end FirstOrder.Arithmetic
