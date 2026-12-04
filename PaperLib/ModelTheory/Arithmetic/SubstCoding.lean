module

public import PaperLib.ModelTheory.Arithmetic.SyntaxCoding

/-!
# Explicit $\Sigma_1$ Numeral-Coding and Variable-Substitution Predicates

This module constructs explicit `IsOrderSigma1` formulas in `Language.arithmetic` representing
numeral Gödel-code generation (`numeralCodeFormula`), code-level term substitution
(`substVarTermExplicit`), code-level formula substitution (`substVarFormulaExplicit`), and
code-level numeral substitution (`substNumVarFormula`). Unlike opaque primitive-recursive graph
predicates, these explicit $\beta$-table definitions satisfy $\mathsf{PA}$-provable totality,
functionality, exactness over `ℕ`, and full structural recursion equations inside every compatible
model `M ⊨ peanoTheory`, including at nonstandard elements.

## Main declarations

- `FirstOrder.Arithmetic.lt_of_pairFormula_pos_left`,
  `FirstOrder.Arithmetic.exists_betaFormula_concat_of_models_peanoTheory`: Cantor-pair strict
  monotonicity and $\beta$-sequence concatenation inside arbitrary `M ⊨ peanoTheory`.
- `FirstOrder.Arithmetic.numeralCodeFormula`,
  `FirstOrder.Arithmetic.isOrderSigma1_numeralCodeFormula`,
  `FirstOrder.Arithmetic.existsUnique_numeralCodeFormula_of_models_peanoTheory`,
  `FirstOrder.Arithmetic.realize_numeralCodeFormula_iff`,
  `FirstOrder.Arithmetic.realize_numeralCodeFormula_zero`,
  `FirstOrder.Arithmetic.realize_numeralCodeFormula_succ`: explicit $\Sigma_1$ numeral-code graph.
- `FirstOrder.Arithmetic.substVarTermExplicit`,
  `FirstOrder.Arithmetic.isOrderSigma1_substVarTermExplicit`,
  `FirstOrder.Arithmetic.existsUnique_substVarTermExplicit_of_models_peanoTheory`,
  `FirstOrder.Arithmetic.realize_substVarTermExplicit_iff`: explicit $\Sigma_1$ term substitution
  with structural recursion lemmas in every `M ⊨ peanoTheory`.
- `FirstOrder.Arithmetic.substVarFormulaExplicit`,
  `FirstOrder.Arithmetic.isOrderSigma1_substVarFormulaExplicit`,
  `FirstOrder.Arithmetic.existsUnique_substVarFormulaExplicit_of_models_peanoTheory`,
  `FirstOrder.Arithmetic.realize_substVarFormulaExplicit_iff`: explicit $\Sigma_1$ formula
  substitution with structural recursion lemmas in every `M ⊨ peanoTheory`.
- `FirstOrder.Arithmetic.substNumVarFormula`,
  `FirstOrder.Arithmetic.isOrderSigma1_substNumVarFormula`,
  `FirstOrder.Arithmetic.existsUnique_substNumVarFormula_of_models_peanoTheory`,
  `FirstOrder.Arithmetic.realize_substNumVarFormula_iff`: explicit $\Sigma_1$ numeral substitution
  for formulas with full structural recursion equations in every `M ⊨ peanoTheory`.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-! ### 1. Realization, Pairing, and $\beta$-Concatenation Helpers -/

section Helpers

private lemma fin_snoc_empty {α : Type*} (x : α) : Fin.snoc (![] : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_cons {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (x : α) :
    Fin.snoc (Matrix.vecCons a v) x = Matrix.vecCons a (Fin.snoc v x) := by
  ext i; refine Fin.lastCases (by simp [Fin.last]) (fun j ↦ ?_) i
  refine Fin.cases (by simp) (fun k ↦ by simp) j

private lemma realize_bvar' {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

private lemma realize_subst2' {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

private lemma realize_subst3' {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

private lemma realize_subst4' {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs),
        t₃.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

private lemma realize_subst6' {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 6)
    (t₀ t₁ t₂ t₃ t₄ t₅ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃, t₄, t₅]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs),
        t₃.realize (Sum.elim Empty.elim xs), t₄.realize (Sum.elim Empty.elim xs),
        t₅.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

private lemma isOrderSigma1_bdExLt' {n : ℕ} {t : Language.arithmetic.Term (Empty ⊕ Fin n)}
    {φ : Language.arithmetic.BoundedFormula Empty (n + 1)} (hφ : φ.IsOrderSigma1) :
    (bdExLt t φ).IsOrderSigma1 := by
  rw [bdExLt_def]
  exact (((BoundedFormula.IsAtomic.rel _ _).isOrderDelta0.inf
    (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0.not).isOrderSigma1.inf hφ).ex

private lemma isOrderDelta0_lt' {n : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) :
    (Term.lt (L := Language.arithmetic) t₁ t₂).IsOrderDelta0 :=
  (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0.inf
    (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0.not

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

private lemma uniq_eq {α : Type*} {P : α → Prop} (h : ∃! x, P x) {a b : α}
    (ha : P a) (hb : P b) : a = b := by
  obtain ⟨_, _, hu⟩ := h; exact (hu a ha).trans (hu b hb).symm

private lemma unpair_eq {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] {a₁ a₂ b₁ b₂ p : M}
    (h1 : pairFormula.Realize Empty.elim ![a₁, a₂, p])
    (h2 : pairFormula.Realize Empty.elim ![b₁, b₂, p]) : a₁ = b₁ ∧ a₂ = b₂ :=
  Prod.mk.inj <| uniq_eq (existsUnique_unpair_of_models_peanoTheory p)
    ⟨h1, pairFormula_le_of_models_peanoTheory h1⟩ ⟨h2, pairFormula_le_of_models_peanoTheory h2⟩

private lemma cases_tag4_M {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] (t : M) :
    t = 0 ∨ (t = 1 ∨ t = 1 + 1) ∨ t = 1 + 1 + 1 ∨ t = 1 + 1 + 1 + 1 ∨ 1 + 1 + 1 + 1 < t := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rcases eq_or_lt_of_le (zero_le : (0 : M) ≤ t) with h0 | h0; · exact Or.inl h0.symm
  rcases eq_or_lt_of_le (by simpa only [zero_add] using Order.add_one_le_iff.mpr h0 : (1 : M) ≤ t)
    with h1 | h1; · exact Or.inr (Or.inl (Or.inl h1.symm))
  rcases eq_or_lt_of_le (Order.add_one_le_iff.mpr h1) with h2 | h2
  · exact Or.inr (Or.inl (Or.inr h2.symm))
  rcases eq_or_lt_of_le (Order.add_one_le_iff.mpr h2) with h3 | h3
  · exact Or.inr (Or.inr (Or.inl h3.symm))
  rcases eq_or_lt_of_le (Order.add_one_le_iff.mpr h3) with h4 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

private lemma tag_ne_01234 {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] :
    ((0 : M) < 1) ∧ ((1 : M) < 1 + 1) ∧ ((1 : M) + 1 < 1 + 1 + 1) ∧
      ((1 : M) + 1 + 1 < 1 + 1 + 1 + 1) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact ⟨zero_lt_one, lt_add_of_pos_right _ zero_lt_one,
    lt_add_of_pos_right _ zero_lt_one, lt_add_of_pos_right _ zero_lt_one⟩

/-- In any compatible `M ⊨ peanoTheory`, if `pairFormula(a, b, p)` and `0 < a`, then `b < p`. -/
theorem lt_of_pairFormula_pos_left {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b p : M}
    (h : pairFormula.Realize Empty.elim ![a, b, p]) (ha : 0 < a) : b < p := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rcases (realize_pairFormula_iff_of_models_peanoTheory a b p).mp h with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
  · have hb1 : (1 : M) ≤ b := by
      simpa only [zero_add] using Order.add_one_le_iff.mpr (lt_trans ha hlt)
    have hbb : b ≤ b * b := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb1 (zero_le : (0 : M) ≤ b)
    exact lt_of_le_of_lt hbb (lt_add_of_pos_right (b * b) ha)
  · have hpos : (0 : M) < a * a + a := add_pos_of_nonneg_of_pos zero_le ha
    simpa only [add_comm] using lt_add_of_pos_right b hpos

/-- Concatenation of two $\beta$-coded sequences in any compatible `M ⊨ peanoTheory`. -/
theorem exists_betaFormula_concat_of_models_peanoTheory {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (L₁ L₂ c₁ c₂ : M) :
    ∃ d : M,
      (∀ i ≤ L₁, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, i, e] →
        betaFormula.Realize Empty.elim ![d, i, e]) ∧
      (∀ i ≤ L₂, ∀ e : M, betaFormula.Realize Empty.elim ![c₂, i, e] →
        betaFormula.Realize Empty.elim ![d, L₁ + 1 + i, e]) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let N₁ : M := L₁ + 1
  let φ : Language.arithmetic.BoundedFormula Empty 5 :=
    Term.le (L := Language.arithmetic) (&4) (&1) ⟹
      ∃' (bdAllLe (&0) (∀' (betaFormula.substBound ![&2, &6, &7] ⟹
            betaFormula.substBound ![&5, &6, &7])) ⊓
          bdAllLe (&4) (∀' (betaFormula.substBound ![&3, &6, &7] ⟹
            betaFormula.substBound ![&5, &0 + 1 + &6, &7])))
  have hφ : ∀ m : M, φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] m) ↔
      m ≤ L₂ → ∃ d : M,
        (∀ i ≤ L₁, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, i, e] →
          betaFormula.Realize Empty.elim ![d, i, e]) ∧
        (∀ i ≤ m, ∀ e : M, betaFormula.Realize Empty.elim ![c₂, i, e] →
          betaFormula.Realize Empty.elim ![d, L₁ + 1 + i, e]) := by
    intro m
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_bdAllLe, BoundedFormula.realize_all, realize_subst3', Term.realize_le, realize_add,
      realize_one, realize_bvar', fin_snoc_cons, fin_snoc_empty, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]; rfl
  have hbase : φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] 0) := (hφ 0).mpr fun _ ↦ by
    obtain ⟨v₀, hv₀, _⟩ := existsUnique_betaFormula_of_models_peanoTheory c₂ 0
    obtain ⟨d, hd_pres, hd_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c₁ N₁ v₀
    refine ⟨d, fun i hi e he ↦ (hd_pres i (lt_of_le_of_lt hi (lt_add_of_pos_right L₁ zero_lt_one))
      e).mpr he, fun i hi e he ↦ ?_⟩
    have hi0 : i = 0 := le_antisymm hi zero_le; subst hi0; rw [add_zero]
    exact (uniq_eq (existsUnique_betaFormula_of_models_peanoTheory c₂ 0) he hv₀) ▸ hd_at
  have hstep : ∀ m : M, φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] m) →
      φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] (m + 1)) := by
    intro m hm; refine (hφ (m + 1)).mpr fun hm1 ↦ ?_
    obtain ⟨d, hd₁, hd₂⟩ := (hφ m).mp hm ((le_self_add : m ≤ m + 1).trans hm1)
    obtain ⟨vm, hvm, _⟩ := existsUnique_betaFormula_of_models_peanoTheory c₂ (m + 1)
    obtain ⟨d', hd'_pres, hd'_at⟩ :=
      exists_betaFormula_extend_of_models_peanoTheory d (N₁ + (m + 1)) vm
    refine ⟨d', fun i hi e he ↦ ?_, fun i hi e he ↦ ?_⟩
    · exact (hd'_pres i (lt_of_le_of_lt (hi.trans (le_self_add : L₁ ≤ N₁))
        (lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos zero_le zero_lt_one))) e).mpr
        (hd₁ i hi e he)
    · rcases lt_or_eq_of_le hi with hlt | rfl
      · have hile : i ≤ m := Order.lt_add_one_iff.mp hlt
        exact (hd'_pres (N₁ + i) (add_lt_add_right (lt_of_le_of_lt hile
          (lt_add_of_pos_right m zero_lt_one)) N₁) e).mpr (hd₂ i hile e he)
      · exact (uniq_eq (existsUnique_betaFormula_of_models_peanoTheory c₂ (m + 1)) he hvm) ▸ hd'_at
  exact (hφ L₂).mp (pa_ind φ ![L₁, L₂, c₁, c₂] hbase hstep L₂) le_rfl

private lemma exists_betaTable_bin {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (Step : M → M → M → M → Prop)
    (hshift : ∀ {c₁ c₂ shift bound : M},
      (∀ j ≤ bound, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
        betaFormula.Realize Empty.elim ![c₂, shift + j, e]) →
      ∀ {i x y : M}, i ≤ bound → Step c₁ i x y → Step c₂ (shift + i) x y)
    {L₁ L₂ c₁ c₂ a₁ b₁ a₂ b₂ e₁ e₂ t r : M}
    (hp₁ : pairFormula.Realize Empty.elim ![a₁, b₁, e₁])
    (hβ₁ : betaFormula.Realize Empty.elim ![c₁, L₁, e₁])
    (hst₁ : ∀ i ≤ L₁, ∃ e x y : M, pairFormula.Realize Empty.elim ![x, y, e] ∧
      betaFormula.Realize Empty.elim ![c₁, i, e] ∧ Step c₁ i x y)
    (hp₂ : pairFormula.Realize Empty.elim ![a₂, b₂, e₂])
    (hβ₂ : betaFormula.Realize Empty.elim ![c₂, L₂, e₂])
    (hst₂ : ∀ i ≤ L₂, ∃ e x y : M, pairFormula.Realize Empty.elim ![x, y, e] ∧
      betaFormula.Realize Empty.elim ![c₂, i, e] ∧ Step c₂ i x y)
    (hlast : ∀ c N : M,
      (∃ j₁ < N, pairFormula.Realize Empty.elim ![a₁, b₁, e₁] ∧
        betaFormula.Realize Empty.elim ![c, j₁, e₁]) →
      (∃ j₂ < N, pairFormula.Realize Empty.elim ![a₂, b₂, e₂] ∧
        betaFormula.Realize Empty.elim ![c, j₂, e₂]) →
      Step c N t r) :
    ∃ L c : M,
      (∃ eL : M, pairFormula.Realize Empty.elim ![t, r, eL] ∧
        betaFormula.Realize Empty.elim ![c, L, eL]) ∧
      ∀ i ≤ L, ∃ e x y : M, pairFormula.Realize Empty.elim ![x, y, e] ∧
        betaFormula.Realize Empty.elim ![c, i, e] ∧ Step c i x y := by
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
  refine ⟨N₂, c, ⟨eN, heN, hc_at⟩, fun i hi ↦ ?_⟩
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have hi' : i ≤ N₁ + L₂ := Order.lt_add_one_iff.mp hlt
    rcases lt_or_ge i N₁ with hlt1 | hge1
    · have hi1 : i ≤ L₁ := Order.lt_add_one_iff.mp hlt1
      obtain ⟨e, x, y, hpxy, hβi, hst⟩ := hst₁ i hi1
      exact ⟨e, x, y, hpxy, by simpa only [zero_add] using hagree₁ i hi1 e hβi,
        by simpa only [zero_add] using hshift hagree₁ hi1 hst⟩
    · obtain ⟨j, hj⟩ := exists_add_of_le hge1
      have hjL : j ≤ L₂ := by rw [hj] at hi'; exact (add_le_add_iff_left N₁).mp hi'
      obtain ⟨e, x, y, hpxy, hβj, hst⟩ := hst₂ j hjL
      subst hj
      exact ⟨e, x, y, hpxy, hagree₂ j hjL e hβj, hshift hagree₂ hjL hst⟩
  · exact ⟨eN, t, r, heN, hc_at, hlast c N₂
      ⟨L₁, lt_of_le_of_lt (le_self_add.trans le_self_add) (lt_add_of_pos_right _ zero_lt_one),
        hp₁, by simpa only [zero_add] using hagree₁ L₁ le_rfl e₁ hβ₁⟩
      ⟨N₁ + L₂, lt_add_of_pos_right _ zero_lt_one, hp₂, hagree₂ L₂ le_rfl e₂ hβ₂⟩⟩

private lemma pa_strong_exUnique_4 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (F : Language.arithmetic.BoundedFormula Empty 4)
    (k s : M)
    (hstep_at : ∀ u : M, (∀ v < u, ∃! r : M, F.Realize Empty.elim ![k, s, v, r]) →
      ∃! r : M, F.Realize Empty.elim ![k, s, u, r]) (a : M) :
    ∃! r : M, F.Realize Empty.elim ![k, s, a, r] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let indF : Language.arithmetic.BoundedFormula Empty 3 :=
    bdAllLe (&2) (∃' (F.substBound ![&0, &1, &3, &4] ⊓
      ∀' (F.substBound ![&0, &1, &3, &5] ⟹ &5 =' &4)))
  have hindF : ∀ m : M, indF.Realize Empty.elim (Fin.snoc ![k, s] m) ↔
      ∀ u ≤ m, ∃! r : M, F.Realize Empty.elim ![k, s, u, r] := fun m ↦ by
    simp only [indF, realize_bdAllLe, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
      realize_subst4', realize_bvar', fin_snoc_cons, fin_snoc_empty,
      Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  refine (hindF a).mp (pa_ind indF ![k, s] ((hindF 0).mpr fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu zero_le; subst hu0
    exact hstep_at 0 fun _ hv ↦ absurd hv (not_lt_of_ge zero_le))
    (fun m hm ↦ (hindF (m + 1)).mpr fun u hu ↦
      (lt_or_eq_of_le hu).elim (fun hlt ↦ (hindF m).mp hm u (Order.lt_add_one_iff.mp hlt))
        (fun heq ↦ heq ▸ hstep_at (m + 1) fun v hv ↦
          (hindF m).mp hm v (Order.lt_add_one_iff.mp hv))) a) a le_rfl

private lemma pairFormula_natCast {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (a b : ℕ) :
    pairFormula.Realize Empty.elim ![(a : M), (b : M), (Nat.pair a b : M)] := by
  have h := (realize_isOrderDelta0_standardEmbedding_iff (M := M) isOrderDelta0_pairFormula
    (v := Empty.elim) (xs := ![a, b, Nat.pair a b])).mpr (by simp)
  have he1 : standardEmbedding M ∘ Empty.elim = Empty.elim := funext fun e ↦ e.elim
  have he2 : standardEmbedding M ∘ ![a, b, Nat.pair a b] =
      ![(a : M), (b : M), (Nat.pair a b : M)] := by ext i; fin_cases i <;> simp
  rwa [he1, he2] at h

end Helpers

/-! ### 2. Explicit $\Sigma_1$ Numeral-Code Formula `numeralCodeFormula` -/

section NumeralCode

/-- Explicit `IsOrderSigma1` formula (`&0 = n`, `&1 = s`) defining `s = encodeNumeral n` via a
$\beta$-coded recursion sequence starting at `Nat.pair 1 0` and stepping by
`u ↦ Nat.pair 3 (Nat.pair u (Nat.pair 2 0))`. -/
def numeralCodeFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' (betaFormula.substBound ![&2, 0, (Nat.pair 1 0 : Language.arithmetic.Term _)] ⊓
      bdAllLe (&0) (∼(Term.lt (&3) (&0)) ⊔ ∃' ∃' ∃'
        (betaFormula.substBound ![&2, &3, &4] ⊓
         pairFormula.substBound ![&4, (Nat.pair 2 0 : Language.arithmetic.Term _), &5] ⊓
         pairFormula.substBound ![1 + 1 + 1, &5, &6] ⊓
         betaFormula.substBound ![&2, &3 + 1, &6])) ⊓
      betaFormula.substBound ![&2, &0, &1])

/-- Definitional equation unfolding `numeralCodeFormula`. -/
theorem numeralCodeFormula_def : numeralCodeFormula =
    ∃' (betaFormula.substBound ![&2, 0, (Nat.pair 1 0 : Language.arithmetic.Term _)] ⊓
        bdAllLe (&0) (∼(Term.lt (&3) (&0)) ⊔ ∃' ∃' ∃'
          (betaFormula.substBound ![&2, &3, &4] ⊓
           pairFormula.substBound ![&4, (Nat.pair 2 0 : Language.arithmetic.Term _), &5] ⊓
           pairFormula.substBound ![1 + 1 + 1, &5, &6] ⊓
           betaFormula.substBound ![&2, &3 + 1, &6])) ⊓
        betaFormula.substBound ![&2, &0, &1]) := rfl

/-- `numeralCodeFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_numeralCodeFormula : numeralCodeFormula.IsOrderSigma1 := by
  have hstep : (∃' ∃' ∃'
      (betaFormula.substBound ![&2, &3, &4] ⊓
       pairFormula.substBound ![&4, (Nat.pair 2 0 : Language.arithmetic.Term _), &5] ⊓
       pairFormula.substBound ![1 + 1 + 1, &5, &6] ⊓
       betaFormula.substBound ![&2, &3 + 1, &6]) :
      Language.arithmetic.BoundedFormula Empty 4).IsOrderSigma1 :=
    ((((isOrderDelta0_betaFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex.ex.ex
  exact (((isOrderDelta0_betaFormula.substBound _).isOrderSigma1.inf
    (.bdAllLe _ ((isOrderDelta0_lt' _ _).not.isOrderSigma1.sup hstep))).inf
    (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex

private lemma realize_numeralCodeFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (n s : M) :
    numeralCodeFormula.Realize Empty.elim ![n, s] ↔
      ∃ seq : M,
        betaFormula.Realize Empty.elim ![seq, 0, (Nat.pair 1 0 : M)] ∧
        (∀ j < n, ∃ u p v : M,
          betaFormula.Realize Empty.elim ![seq, j, u] ∧
          pairFormula.Realize Empty.elim ![u, (Nat.pair 2 0 : M), p] ∧
          pairFormula.Realize Empty.elim ![1 + 1 + 1, p, v] ∧
          betaFormula.Realize Empty.elim ![seq, j + 1, v]) ∧
        betaFormula.Realize Empty.elim ![seq, n, s] := by
  simp only [numeralCodeFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdAllLe, BoundedFormula.realize_sup, BoundedFormula.realize_not, Term.realize_lt,
    realize_subst3', realize_zero, realize_one, realize_add, realize_natCast, realize_bvar',
    fin_snoc_cons, fin_snoc_empty, Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]
  refine exists_congr fun seq ↦ and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact ⟨fun h j hj ↦ (h j hj.le).resolve_left (not_not.mpr hj),
    fun h j _ ↦ by_cases (fun hj : j < n ↦ Or.inr (h j hj)) (fun hj ↦ Or.inl hj)⟩

/-- Base equation for `numeralCodeFormula` at `0` in every compatible `M ⊨ peanoTheory`. -/
theorem realize_numeralCodeFormula_zero {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] :
    numeralCodeFormula.Realize Empty.elim ![0, (Nat.pair 1 0 : M)] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨seq, hseq⟩ := exists_betaFormula_base_of_models_peanoTheory (Nat.pair 1 0 : M)
  exact (realize_numeralCodeFormula_M 0 _).mpr
    ⟨seq, hseq, fun _ hj ↦ absurd hj (not_lt_of_ge zero_le), hseq⟩

/-- Successor equation for `numeralCodeFormula` in every compatible `M ⊨ peanoTheory`. -/
theorem realize_numeralCodeFormula_succ {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n s p s' : M}
    (hs : numeralCodeFormula.Realize Empty.elim ![n, s])
    (hp : pairFormula.Realize Empty.elim ![s, (Nat.pair 2 0 : M), p])
    (hs' : pairFormula.Realize Empty.elim ![1 + 1 + 1, p, s']) :
    numeralCodeFormula.Realize Empty.elim ![n + 1, s'] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨seq, h0, hst, hn⟩ := (realize_numeralCodeFormula_M n s).mp hs
  obtain ⟨seq', hpres, hat⟩ := exists_betaFormula_extend_of_models_peanoTheory seq (n + 1) s'
  refine (realize_numeralCodeFormula_M (n + 1) s').mpr
    ⟨seq', (hpres 0 (add_pos_of_nonneg_of_pos zero_le zero_lt_one) _).mpr h0, fun j hj ↦ ?_, hat⟩
  rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hj) with hlt | rfl
  · obtain ⟨u, q, v, hu, hq, hv, hβv⟩ := hst j hlt
    exact ⟨u, q, v, (hpres j (hlt.trans (lt_add_of_pos_right n zero_lt_one)) u).mpr hu, hq, hv,
      (hpres (j + 1) (add_lt_add_left hlt 1) v).mpr hβv⟩
  · exact ⟨s, p, s', (hpres j (lt_add_of_pos_right j zero_lt_one) s).mpr hn, hp, hs', hat⟩

/-- `numeralCodeFormula` is provably total and functional in every compatible `M ⊨ peanoTheory`. -/
theorem existsUnique_numeralCodeFormula_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (n : M) :
    ∃! s : M, numeralCodeFormula.Realize Empty.elim ![n, s] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let exF : Language.arithmetic.BoundedFormula Empty 1 := ∃' numeralCodeFormula
  let nilM : Fin 0 → M := ![]
  have hex : ∀ m : M, exF.Realize Empty.elim (Fin.snoc nilM m) ↔
      ∃ s : M, numeralCodeFormula.Realize Empty.elim ![m, s] := by
    intro m
    have hsnoc : Fin.snoc nilM m = ![m] := by ext i; fin_cases i; rfl
    simp only [exF, BoundedFormula.realize_ex, hsnoc, fin_snoc_cons, fin_snoc_empty]
  have hbase : exF.Realize Empty.elim (Fin.snoc nilM 0) :=
    (hex 0).mpr ⟨(Nat.pair 1 0 : M), realize_numeralCodeFormula_zero⟩
  have hstep : ∀ m : M, exF.Realize Empty.elim (Fin.snoc nilM m) →
      exF.Realize Empty.elim (Fin.snoc nilM (m + 1)) := by
    intro m hm
    obtain ⟨s, hs⟩ := (hex m).mp hm
    obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s (Nat.pair 2 0 : M)
    obtain ⟨s', hs', _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p
    exact (hex (m + 1)).mpr ⟨s', realize_numeralCodeFormula_succ hs hp hs'⟩
  obtain ⟨s, hs⟩ := (hex n).mp (pa_ind exF nilM hbase hstep n)
  refine ⟨s, hs, fun s' hs' ↦ ?_⟩
  obtain ⟨seq, h0, hst, hn⟩ := (realize_numeralCodeFormula_M n s).mp hs
  obtain ⟨seq', h0', hst', hn'⟩ := (realize_numeralCodeFormula_M n s').mp hs'
  let eqF : Language.arithmetic.BoundedFormula Empty 4 :=
    Term.le (L := Language.arithmetic) (&3) (&2) ⟹
      ∀' (betaFormula.substBound ![&0, &3, &4] ⇔ betaFormula.substBound ![&1, &3, &4])
  have heqF : ∀ m : M, eqF.Realize Empty.elim (Fin.snoc ![seq, seq', n] m) ↔
      m ≤ n → ∀ r : M, betaFormula.Realize Empty.elim ![seq, m, r] ↔
        betaFormula.Realize Empty.elim ![seq', m, r] := by
    intro m
    simp only [eqF, BoundedFormula.realize_imp, Term.realize_le, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, realize_subst3', realize_bvar', fin_snoc_cons, fin_snoc_empty,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; rfl
  have heq0 : eqF.Realize Empty.elim (Fin.snoc ![seq, seq', n] 0) := (heqF 0).mpr fun _ r ↦
    ⟨fun h ↦ uniq_eq (existsUnique_betaFormula_of_models_peanoTheory seq 0) h h0 ▸ h0',
     fun h ↦ uniq_eq (existsUnique_betaFormula_of_models_peanoTheory seq' 0) h h0' ▸ h0⟩
  have heq_step : ∀ m : M, eqF.Realize Empty.elim (Fin.snoc ![seq, seq', n] m) →
      eqF.Realize Empty.elim (Fin.snoc ![seq, seq', n] (m + 1)) := by
    intro m hm; refine (heqF (m + 1)).mpr fun hm1 r ↦ ?_
    have hmn : m < n := Order.add_one_le_iff.mp hm1
    obtain ⟨u, p, v, hu, hp, hv, hβv⟩ := hst m hmn
    obtain ⟨u', p', v', hu', hp', hv', hβv'⟩ := hst' m hmn
    have hu_eq : u' = u := uniq_eq (existsUnique_betaFormula_of_models_peanoTheory seq m)
      (((heqF m).mp hm hmn.le u').mpr hu') hu
    subst hu_eq
    have hp_eq : p' = p :=
      uniq_eq (existsUnique_pairFormula_of_models_peanoTheory u' (Nat.pair 2 0 : M)) hp' hp
    subst hp_eq
    have hv_eq : v' = v :=
      uniq_eq (existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p') hv' hv
    subst hv_eq
    exact ⟨fun h ↦
        uniq_eq (existsUnique_betaFormula_of_models_peanoTheory seq (m + 1)) h hβv ▸ hβv',
      fun h ↦ uniq_eq (existsUnique_betaFormula_of_models_peanoTheory seq' (m + 1)) h hβv' ▸ hβv⟩
  have heqn := (heqF n).mp (pa_ind eqF ![seq, seq', n] heq0 heq_step n) le_rfl s'
  exact uniq_eq (existsUnique_betaFormula_of_models_peanoTheory seq n) (heqn.mpr hn') hn

/-- Over `ℕ`, `numeralCodeFormula` defines the exact graph `encodeNumeral n = s`. -/
@[simp, grind =]
theorem realize_numeralCodeFormula_iff (n s : ℕ) :
    numeralCodeFormula.Realize Empty.elim ![n, s] ↔ encodeNumeral n = s := by
  have hval : ∀ m : ℕ, numeralCodeFormula.Realize Empty.elim ![m, encodeNumeral m] := by
    intro m; induction m with
    | zero => exact realize_numeralCodeFormula_zero
    | succ m ih =>
      exact realize_numeralCodeFormula_succ (p := Nat.pair (encodeNumeral m) (Nat.pair 2 0))
        ih (by simp) (by simp)
  exact ⟨fun hs ↦ uniq_eq (existsUnique_numeralCodeFormula_of_models_peanoTheory (M := ℕ) n)
      (hval n) hs, fun h ↦ h ▸ hval n⟩

/-- Over any compatible `M ⊨ peanoTheory`, `numeralCodeFormula` evaluates `(n : M)` to
`(encodeNumeral n : M)`. -/
theorem realize_numeralCodeFormula_natCast_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (n : ℕ) (s : M) :
    numeralCodeFormula.Realize Empty.elim ![(n : M), s] ↔ s = (encodeNumeral n : M) := by
  have hM : numeralCodeFormula.Realize Empty.elim ![(n : M), (encodeNumeral n : M)] := by
    have h := realize_isOrderSigma1_of_nat (M := M) isOrderSigma1_numeralCodeFormula
      ((realize_numeralCodeFormula_iff n (encodeNumeral n)).mpr rfl)
    have he1 : standardEmbedding M ∘ Empty.elim = Empty.elim := funext fun e ↦ e.elim
    have he2 : standardEmbedding M ∘ ![n, encodeNumeral n] = ![(n : M), (encodeNumeral n : M)] := by
      ext i; fin_cases i <;> simp
    rwa [he1, he2] at h
  exact ⟨fun hs ↦ uniq_eq (existsUnique_numeralCodeFormula_of_models_peanoTheory (M := M) (n : M))
      hs hM, fun h ↦ h ▸ hM⟩

end NumeralCode

/-! ### 3. Explicit $\Sigma_1$ Term-Substitution Formula `substVarTermExplicit` -/

section SubstVarTerm

/-- Single-step validity formula (`&0 = k, &1 = s, &2 = c, &3 = i, &4 = x, &5 = y`) for a
bottom-up $\beta$-coded computation table of `substVarTermCode k s`. -/
def substVarTermStepFormula : Language.arithmetic.BoundedFormula Empty 6 :=
  ∃' ∃' (pairFormula.substBound ![&6, &7, &4] ⊓
    ((&6 =' 0 ⊓
      ((&7 =' &0 ⊓ &5 =' &1) ⊔
       (Term.lt (&0) (&7) ⊓ ∃' (&7 =' (&8 + 1) ⊓ pairFormula.substBound ![0, &8, &5])) ⊔
       (Term.lt (&7) (&0) ⊓ &5 =' &4))) ⊔
     ((&6 =' (1 + 1 + 1) ⊔ &6 =' (1 + 1 + 1 + 1)) ⊓
      ∃' ∃' ∃' ∃' ∃' ∃' ∃'
        (pairFormula.substBound ![&8, &9, &7] ⊓
         bdExLt (&3) (pairFormula.substBound ![&8, &10, &12] ⊓
           betaFormula.substBound ![&2, &15, &12]) ⊓
         bdExLt (&3) (pairFormula.substBound ![&9, &11, &13] ⊓
           betaFormula.substBound ![&2, &15, &13]) ⊓
         pairFormula.substBound ![&10, &11, &14] ⊓
         pairFormula.substBound ![&6, &14, &5])) ⊔
     ((&6 =' 1 ⊔ &6 =' (1 + 1) ⊔ Term.lt (1 + 1 + 1 + 1) (&6)) ⊓ &5 =' &4)))

/-- Explicit `IsOrderSigma1` formula (`&0 = k, &1 = s, &2 = t, &3 = r`) defining the graph
`substVarTermCode k s t = r` via a finite bottom-up computation table. -/
def substVarTermExplicit : Language.arithmetic.BoundedFormula Empty 4 :=
  ∃' ∃'
    ((∃' (pairFormula.substBound ![&2, &3, &6] ⊓ betaFormula.substBound ![&5, &4, &6])) ⊓
     bdAllLe (&4) (∃' ∃' ∃'
       (pairFormula.substBound ![&8, &9, &7] ⊓ betaFormula.substBound ![&5, &6, &7] ⊓
        substVarTermStepFormula.substBound ![&0, &1, &5, &6, &8, &9])))

/-- Definitional equation unfolding `substVarTermExplicit`. -/
theorem substVarTermExplicit_def : substVarTermExplicit =
    ∃' ∃'
      ((∃' (pairFormula.substBound ![&2, &3, &6] ⊓ betaFormula.substBound ![&5, &4, &6])) ⊓
       bdAllLe (&4) (∃' ∃' ∃'
         (pairFormula.substBound ![&8, &9, &7] ⊓ betaFormula.substBound ![&5, &6, &7] ⊓
          substVarTermStepFormula.substBound ![&0, &1, &5, &6, &8, &9]))) := rfl

private theorem isOrderSigma1_substVarTermStepFormula : substVarTermStepFormula.IsOrderSigma1 := by
  have heq : ∀ {n} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)),
      (t₁ =' t₂).IsOrderSigma1 := fun _ _ ↦
    (BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.isOrderSigma1
  have hlt : ∀ {n} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)),
      (Term.lt t₁ t₂).IsOrderSigma1 := fun _ _ ↦ (isOrderDelta0_lt' _ _).isOrderSigma1
  have hp : ∀ {n} (σ : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin n)),
      (pairFormula.substBound σ).IsOrderSigma1 := fun _ ↦
    (isOrderDelta0_pairFormula.substBound _).isOrderSigma1
  have hb : ∀ {n} (σ : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin n)),
      (betaFormula.substBound σ).IsOrderSigma1 := fun _ ↦
    (isOrderDelta0_betaFormula.substBound _).isOrderSigma1
  refine ((hp _).inf ((((heq _ _).inf ((((heq _ _).inf (heq _ _)).sup
    ((hlt _ _).inf (((heq _ _).inf (hp _)).ex))).sup ((hlt _ _).inf (heq _ _)))).sup
    (((heq _ _).sup (heq _ _)).inf
      ((((((hp _).inf (isOrderSigma1_bdExLt' ((hp _).inf (hb _)))).inf
        (isOrderSigma1_bdExLt' ((hp _).inf (hb _)))).inf (hp _)).inf
        (hp _)).ex.ex.ex.ex.ex.ex.ex))).sup
    ((((heq _ _).sup (heq _ _)).sup (hlt _ _)).inf (heq _ _)))).ex.ex

/-- `substVarTermExplicit` is `IsOrderSigma1`. -/
theorem isOrderSigma1_substVarTermExplicit : substVarTermExplicit.IsOrderSigma1 :=
  ((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
    (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex).inf
    (.bdAllLe _ ((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
      (isOrderSigma1_substVarTermStepFormula.substBound _)).ex.ex.ex))).ex.ex

private lemma realize_substVarTermStep_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (k s c i x y : M) :
    substVarTermStepFormula.Realize Empty.elim ![k, s, c, i, x, y] ↔
      ∃ tag pay : M, pairFormula.Realize Empty.elim ![tag, pay, x] ∧
        ((tag = 0 ∧
          ((pay = k ∧ y = s) ∨
           (k < pay ∧ ∃ v' : M, pay = v' + 1 ∧ pairFormula.Realize Empty.elim ![0, v', y]) ∨
           (pay < k ∧ y = x))) ∨
         ((tag = 1 + 1 + 1 ∨ tag = 1 + 1 + 1 + 1) ∧
          ∃ a₁ a₂ b₁ b₂ e₁ e₂ p₂ : M,
            pairFormula.Realize Empty.elim ![a₁, a₂, pay] ∧
            (∃ j₁ < i, pairFormula.Realize Empty.elim ![a₁, b₁, e₁] ∧
              betaFormula.Realize Empty.elim ![c, j₁, e₁]) ∧
            (∃ j₂ < i, pairFormula.Realize Empty.elim ![a₂, b₂, e₂] ∧
              betaFormula.Realize Empty.elim ![c, j₂, e₂]) ∧
            pairFormula.Realize Empty.elim ![b₁, b₂, p₂] ∧
            pairFormula.Realize Empty.elim ![tag, p₂, y]) ∨
         ((tag = 1 ∨ tag = 1 + 1 ∨ 1 + 1 + 1 + 1 < tag) ∧ y = x)) := by
  simp only [substVarTermStepFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_lt, realize_bdExLt,
    realize_subst3', realize_zero, realize_one, realize_add, realize_bvar', fin_snoc_cons,
    fin_snoc_empty, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, and_assoc, or_assoc]; rfl

private lemma realize_substVarTermExplicit_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (k s t r : M) :
    substVarTermExplicit.Realize Empty.elim ![k, s, t, r] ↔
      ∃ L c : M,
        (∃ eL : M, pairFormula.Realize Empty.elim ![t, r, eL] ∧
          betaFormula.Realize Empty.elim ![c, L, eL]) ∧
        ∀ i ≤ L, ∃ e x y : M,
          pairFormula.Realize Empty.elim ![x, y, e] ∧
          betaFormula.Realize Empty.elim ![c, i, e] ∧
          substVarTermStepFormula.Realize Empty.elim ![k, s, c, i, x, y] := by
  simp only [substVarTermExplicit, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdAllLe, realize_subst3', realize_subst6', realize_bvar', fin_snoc_cons,
    fin_snoc_empty, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, and_assoc]; rfl

private lemma substVarTermStep_shift {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s c₁ c₂ shift bound : M}
    (hagree : ∀ j ≤ bound, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c₂, shift + j, e])
    {i x y : M} (hi : i ≤ bound)
    (hst : substVarTermStepFormula.Realize Empty.elim ![k, s, c₁, i, x, y]) :
    substVarTermStepFormula.Realize Empty.elim ![k, s, c₂, shift + i, x, y] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨tag, pay, hp, hcase⟩ := (realize_substVarTermStep_M k s c₁ i x y).mp hst
  refine (realize_substVarTermStep_M k s c₂ (shift + i) x y).mpr ⟨tag, pay, hp, ?_⟩
  rcases hcase with h0 | ⟨htag, a₁, a₂, b₁, b₂, e₁, e₂, p₂, hpa,
    ⟨j₁, hj₁, he₁, hβ₁⟩, ⟨j₂, hj₂, he₂, hβ₂⟩, hpb, hpy⟩ | hdef
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨htag, a₁, a₂, b₁, b₂, e₁, e₂, p₂, hpa,
      ⟨shift + j₁, add_lt_add_right hj₁ shift, he₁, hagree j₁ (hj₁.le.trans hi) e₁ hβ₁⟩,
      ⟨shift + j₂, add_lt_add_right hj₂ shift, he₂, hagree j₂ (hj₂.le.trans hi) e₂ hβ₂⟩,
      hpb, hpy⟩)
  · exact Or.inr (Or.inr hdef)

private lemma substVarTermExplicit_of_base {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s t r : M}
    (hstep : ∀ c : M, substVarTermStepFormula.Realize Empty.elim ![k, s, c, 0, t, r]) :
    substVarTermExplicit.Realize Empty.elim ![k, s, t, r] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨e, he, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t r
  obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory e
  refine (realize_substVarTermExplicit_M k s t r).mpr ⟨0, c, ⟨e, he, hc⟩, fun i hi ↦ ?_⟩
  have hi0 : i = 0 := le_antisymm hi zero_le; subst hi0
  exact ⟨e, t, r, he, hc, hstep c⟩

/-- Substitution of `k` into variable `&k` yields `s` in every compatible `M ⊨ peanoTheory`. -/
theorem substVarTermExplicit_var_eq {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s t : M}
    (ht : pairFormula.Realize Empty.elim ![0, k, t]) :
    substVarTermExplicit.Realize Empty.elim ![k, s, t, s] :=
  substVarTermExplicit_of_base fun c ↦
    (realize_substVarTermStep_M k s c 0 t s).mpr ⟨0, k, ht, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- Substitution of `k` into variable `&v` with `v < k` leaves it unchanged. -/
theorem substVarTermExplicit_var_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s v t : M}
    (ht : pairFormula.Realize Empty.elim ![0, v, t]) (hv : v < k) :
    substVarTermExplicit.Realize Empty.elim ![k, s, t, t] :=
  substVarTermExplicit_of_base fun c ↦
    (realize_substVarTermStep_M k s c 0 t t).mpr
      ⟨0, v, ht, Or.inl ⟨rfl, Or.inr (Or.inr ⟨hv, rfl⟩)⟩⟩

/-- Substitution of `k` into variable `&(v' + 1)` with `k < v' + 1` yields `&v'`. -/
theorem substVarTermExplicit_var_gt {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s v' t r : M}
    (ht : pairFormula.Realize Empty.elim ![0, v' + 1, t]) (hv : k < v' + 1)
    (hr : pairFormula.Realize Empty.elim ![0, v', r]) :
    substVarTermExplicit.Realize Empty.elim ![k, s, t, r] :=
  substVarTermExplicit_of_base fun c ↦
    (realize_substVarTermStep_M k s c 0 t r).mpr
      ⟨0, v' + 1, ht, Or.inl ⟨rfl, Or.inr (Or.inl ⟨hv, v', rfl, hr⟩)⟩⟩

/-- Substitution of `k` into a constant or non-variable/non-binary term code leaves it unchanged. -/
theorem substVarTermExplicit_const {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s tag pay t : M}
    (ht : pairFormula.Realize Empty.elim ![tag, pay, t])
    (htag : tag = 1 ∨ tag = 1 + 1 ∨ 1 + 1 + 1 + 1 < tag) :
    substVarTermExplicit.Realize Empty.elim ![k, s, t, t] :=
  substVarTermExplicit_of_base fun c ↦
    (realize_substVarTermStep_M k s c 0 t t).mpr ⟨tag, pay, ht, Or.inr (Or.inr ⟨htag, rfl⟩)⟩

/-- Substitution of `k` commutes with binary term constructors (`tag = 3` for `+`, `tag = 4` for
`*`) in every compatible `M ⊨ peanoTheory`. -/
theorem substVarTermExplicit_bin {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s tag pay a₁ a₂ b₁ b₂ p₂ t r : M}
    (htag : tag = 1 + 1 + 1 ∨ tag = 1 + 1 + 1 + 1)
    (hpa : pairFormula.Realize Empty.elim ![a₁, a₂, pay])
    (ht : pairFormula.Realize Empty.elim ![tag, pay, t])
    (h1 : substVarTermExplicit.Realize Empty.elim ![k, s, a₁, b₁])
    (h2 : substVarTermExplicit.Realize Empty.elim ![k, s, a₂, b₂])
    (hpb : pairFormula.Realize Empty.elim ![b₁, b₂, p₂])
    (hr : pairFormula.Realize Empty.elim ![tag, p₂, r]) :
    substVarTermExplicit.Realize Empty.elim ![k, s, t, r] := by
  obtain ⟨L₁, c₁, ⟨e₁, hp₁, hβ₁⟩, hst₁⟩ := (realize_substVarTermExplicit_M k s a₁ b₁).mp h1
  obtain ⟨L₂, c₂, ⟨e₂, hp₂, hβ₂⟩, hst₂⟩ := (realize_substVarTermExplicit_M k s a₂ b₂).mp h2
  exact (realize_substVarTermExplicit_M k s t r).mpr <|
    exists_betaTable_bin
      (fun c i x y ↦ substVarTermStepFormula.Realize Empty.elim ![k, s, c, i, x, y])
      (fun {_ _ _ _} hagree {_ _ _} hi hst ↦ substVarTermStep_shift hagree hi hst)
      hp₁ hβ₁ hst₁ hp₂ hβ₂ hst₂ fun c N hj₁ hj₂ ↦
        (realize_substVarTermStep_M k s c N t r).mpr
          ⟨tag, pay, ht, Or.inr (Or.inl
            ⟨htag, a₁, a₂, b₁, b₂, e₁, e₂, p₂, hpa, hj₁, hj₂, hpb, hr⟩)⟩

private lemma substVarTerm_unpack {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s u tag pay r : M}
    (hpu : pairFormula.Realize Empty.elim ![tag, pay, u])
    (hr : substVarTermExplicit.Realize Empty.elim ![k, s, u, r]) :
    (tag = 0 ∧ ((pay = k ∧ r = s) ∨
      (k < pay ∧ ∃ v' : M, pay = v' + 1 ∧ pairFormula.Realize Empty.elim ![0, v', r]) ∨
      (pay < k ∧ r = u))) ∨
    ((tag = 1 + 1 + 1 ∨ tag = 1 + 1 + 1 + 1) ∧
      ∃ a₁ a₂ b₁ b₂ p₂ : M,
        pairFormula.Realize Empty.elim ![a₁, a₂, pay] ∧
        substVarTermExplicit.Realize Empty.elim ![k, s, a₁, b₁] ∧
        substVarTermExplicit.Realize Empty.elim ![k, s, a₂, b₂] ∧
        pairFormula.Realize Empty.elim ![b₁, b₂, p₂] ∧
        pairFormula.Realize Empty.elim ![tag, p₂, r]) ∨
    ((tag = 1 ∨ tag = 1 + 1 ∨ 1 + 1 + 1 + 1 < tag) ∧ r = u) := by
  obtain ⟨L, c, ⟨eL, hpL, hβL⟩, hst⟩ := (realize_substVarTermExplicit_M k s u r).mp hr
  obtain ⟨e, x, y, hpxy, hβL', hstepL⟩ := hst L le_rfl
  have he : e = eL := uniq_eq (existsUnique_betaFormula_of_models_peanoTheory c L) hβL' hβL
  subst he
  have hxy : (x, y) = (u, r) := uniq_eq (existsUnique_unpair_of_models_peanoTheory e)
    ⟨hpxy, pairFormula_le_of_models_peanoTheory hpxy⟩
    ⟨hpL, pairFormula_le_of_models_peanoTheory hpL⟩
  cases hxy
  obtain ⟨tag', pay', hpu', hcase⟩ := (realize_substVarTermStep_M k s c L u r).mp hstepL
  obtain ⟨rfl, rfl⟩ := unpair_eq hpu' hpu
  rcases hcase with h0 | ⟨htag, a₁, a₂, b₁, b₂, e₁, e₂, p₂, hpa,
    ⟨j₁, hj₁, he₁, hβ₁⟩, ⟨j₂, hj₂, he₂, hβ₂⟩, hpb, hpr⟩ | hdef
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨htag, a₁, a₂, b₁, b₂, p₂, hpa,
      (realize_substVarTermExplicit_M k s a₁ b₁).mpr
        ⟨j₁, c, ⟨e₁, he₁, hβ₁⟩, fun i hi ↦ hst i (hi.trans hj₁.le)⟩,
      (realize_substVarTermExplicit_M k s a₂ b₂).mpr
        ⟨j₂, c, ⟨e₂, he₂, hβ₂⟩, fun i hi ↦ hst i (hi.trans hj₂.le)⟩,
      hpb, hpr⟩)
  · exact Or.inr (Or.inr hdef)

/-- `substVarTermExplicit` is provably total and functional in every compatible `M ⊨ peanoTheory`.
-/
theorem existsUnique_substVarTermExplicit_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (k s t : M) :
    ∃! r : M, substVarTermExplicit.Realize Empty.elim ![k, s, t, r] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨h01, h12, h23, h34⟩ := tag_ne_01234 (M := M)
  exact pa_strong_exUnique_4 substVarTermExplicit k s (fun u ih ↦ by
    obtain ⟨⟨tag, pay⟩, ⟨hpu, _⟩, _⟩ := existsUnique_unpair_of_models_peanoTheory u
    have hbin : (tag = 1 + 1 + 1 ∨ tag = 1 + 1 + 1 + 1) →
        ∃! r : M, substVarTermExplicit.Realize Empty.elim ![k, s, u, r] := by
      intro htag
      have hpos : (0 : M) < tag := htag.elim (fun h ↦ h ▸ h01.trans (h12.trans h23))
        (fun h ↦ h ▸ h01.trans (h12.trans (h23.trans h34)))
      obtain ⟨⟨a₁, a₂⟩, ⟨hpa, _⟩, _⟩ := existsUnique_unpair_of_models_peanoTheory pay
      have hpay_lt : pay < u := lt_of_pairFormula_pos_left hpu hpos
      obtain ⟨b₁, hb₁, hb₁_u⟩ :=
        ih a₁ (lt_of_le_of_lt (pairFormula_le_of_models_peanoTheory hpa).1 hpay_lt)
      obtain ⟨b₂, hb₂, hb₂_u⟩ :=
        ih a₂ (lt_of_le_of_lt (pairFormula_le_of_models_peanoTheory hpa).2 hpay_lt)
      obtain ⟨p₂, hpb, _⟩ := existsUnique_pairFormula_of_models_peanoTheory b₁ b₂
      obtain ⟨r₀, hr₀, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag p₂
      refine ⟨r₀, substVarTermExplicit_bin htag hpa hpu hb₁ hb₂ hpb hr₀, fun r hr ↦ ?_⟩
      rcases substVarTerm_unpack hpu hr with ⟨h0, _⟩ |
        ⟨_, a₁', a₂', b₁', b₂', p₂', hpa', hb₁', hb₂', hpb', hpr'⟩ | ⟨hd, _⟩
      · exact absurd h0 (ne_of_gt hpos)
      · obtain ⟨rfl, rfl⟩ := unpair_eq hpa' hpa
        rw [hb₁_u b₁' hb₁', hb₂_u b₂' hb₂'] at hpb'
        rw [uniq_eq (existsUnique_pairFormula_of_models_peanoTheory b₁ b₂) hpb' hpb] at hpr'
        exact uniq_eq (existsUnique_pairFormula_of_models_peanoTheory tag p₂) hpr' hr₀
      · rcases htag with rfl | rfl <;> rcases hd with h | h | h <;>
          first | exact absurd h (ne_of_gt (h12.trans h23)) | exact absurd h (ne_of_gt h23)
                | exact absurd h (not_lt_of_gt h34) | exact absurd h (lt_irrefl _)
                | exact absurd h (ne_of_gt (h12.trans (h23.trans h34)))
                | exact absurd h (ne_of_gt (h23.trans h34))
    have hconst : (tag = 1 ∨ tag = 1 + 1 ∨ 1 + 1 + 1 + 1 < tag) →
        ∃! r : M, substVarTermExplicit.Realize Empty.elim ![k, s, u, r] := by
      intro hd; refine ⟨u, substVarTermExplicit_const hpu hd, fun r hr ↦ ?_⟩
      rcases substVarTerm_unpack hpu hr with ⟨h0, _⟩ | ⟨hb, _⟩ | ⟨_, hru⟩
      · rcases hd with rfl | rfl | hgt <;>
          first | exact absurd h0 (ne_of_gt h01) | exact absurd h0 (ne_of_gt (h01.trans h12))
                | exact absurd h0 (ne_of_gt (h01.trans (h12.trans (h23.trans (h34.trans hgt)))))
      · rcases hd with rfl | rfl | hgt <;> rcases hb with h | h <;>
          first | exact absurd h (ne_of_lt (h12.trans h23))
                | exact absurd h (ne_of_lt (h12.trans (h23.trans h34)))
                | exact absurd h (ne_of_lt h23) | exact absurd h (ne_of_lt (h23.trans h34))
                | exact absurd h (ne_of_gt (h34.trans hgt)) | exact absurd h (ne_of_gt hgt)
      · exact hru
    rcases cases_tag4_M tag with rfl | h12' | rfl | rfl | hgt4
    · have hnotbin : ¬ ((0 : M) = 1 + 1 + 1 ∨ (0 : M) = 1 + 1 + 1 + 1) := by
        rintro (h | h)
        · exact absurd h (ne_of_lt (h01.trans (h12.trans h23)))
        · exact absurd h (ne_of_lt (h01.trans (h12.trans (h23.trans h34))))
      have hnotdef : ¬ ((0 : M) = 1 ∨ (0 : M) = 1 + 1 ∨ 1 + 1 + 1 + 1 < (0 : M)) := by
        rintro (h | h | h)
        · exact absurd h (ne_of_lt h01)
        · exact absurd h (ne_of_lt (h01.trans h12))
        · exact absurd h (not_lt_of_gt (h01.trans (h12.trans (h23.trans h34))))
      rcases lt_trichotomy pay k with hlt | rfl | hgt
      · refine ⟨u, substVarTermExplicit_var_lt hpu hlt, fun r hr ↦ ?_⟩
        rcases substVarTerm_unpack hpu hr with
          ⟨_, ⟨heq, _⟩ | ⟨hk, _⟩ | ⟨_, hru⟩⟩ | ⟨hb, _⟩ | ⟨hd, _⟩
        · exact absurd heq (ne_of_lt hlt)
        · exact absurd hk (not_lt_of_gt hlt)
        · exact hru
        · exact absurd hb hnotbin
        · exact absurd hd hnotdef
      · refine ⟨s, substVarTermExplicit_var_eq hpu, fun r hr ↦ ?_⟩
        rcases substVarTerm_unpack hpu hr with ⟨_, ⟨_, hrs⟩ | ⟨hk, _⟩ | ⟨hk, _⟩⟩ | ⟨hb, _⟩ | ⟨hd, _⟩
        · exact hrs
        · exact absurd hk (lt_irrefl _)
        · exact absurd hk (lt_irrefl _)
        · exact absurd hb hnotbin
        · exact absurd hd hnotdef
      · have hpay_pos : (0 : M) < pay := lt_of_le_of_lt zero_le hgt
        obtain ⟨v', hv'⟩ := exists_add_of_le
          (show (1 : M) ≤ pay by simpa only [zero_add] using Order.add_one_le_iff.mpr hpay_pos)
        rw [add_comm] at hv'
        obtain ⟨r₀, hr₀, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) v'
        refine ⟨r₀, substVarTermExplicit_var_gt (hv' ▸ hpu) (hv' ▸ hgt) hr₀, fun r hr ↦ ?_⟩
        rcases substVarTerm_unpack hpu hr with
          ⟨_, ⟨heq, _⟩ | ⟨_, v'', hv'', hr'⟩ | ⟨hk, _⟩⟩ | ⟨hb, _⟩ | ⟨hd, _⟩
        · exact absurd heq (ne_of_gt hgt)
        · have hv_eq : v'' = v' := add_right_cancel (hv''.symm.trans hv')
          subst hv_eq
          exact uniq_eq (existsUnique_pairFormula_of_models_peanoTheory (0 : M) v'') hr' hr₀
        · exact absurd hk (not_lt_of_gt hgt)
        · exact absurd hb hnotbin
        · exact absurd hd hnotdef
    · exact hconst (h12'.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
    · exact hbin (Or.inl rfl)
    · exact hbin (Or.inr rfl)
    · exact hconst (Or.inr (Or.inr hgt4))) t

/-- Over `ℕ`, `substVarTermExplicit` defines the exact graph `substVarTermCode k s t = r`. -/
@[simp, grind =]
theorem realize_substVarTermExplicit_iff (k s t r : ℕ) :
    substVarTermExplicit.Realize Empty.elim ![k, s, t, r] ↔ substVarTermCode k s t = r := by
  have hval : ∀ u : ℕ,
      substVarTermExplicit.Realize Empty.elim ![k, s, u, substVarTermCode k s u] := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      rw [substVarTermCode_unfold k s u]
      have hpu : pairFormula.Realize Empty.elim ![u.unpair.1, u.unpair.2, u] := by
        simp [Nat.pair_unpair]
      by_cases h0 : u.unpair.1 = 0
      · simp only [h0, ↓reduceIte]
        rw [h0] at hpu
        rcases lt_trichotomy u.unpair.2 k with hlt | heq | hgt
        · simp only [ne_of_lt hlt, Nat.not_lt.mpr hlt.le, ↓reduceIte]
          have hpair : Nat.pair 0 u.unpair.2 = u := by rw [← h0, Nat.pair_unpair]
          rw [hpair]; exact substVarTermExplicit_var_lt hpu hlt
        · simp only [heq, ↓reduceIte]
          rw [heq] at hpu; exact substVarTermExplicit_var_eq hpu
        · simp only [ne_of_gt hgt, hgt, ↓reduceIte]
          have hv : u.unpair.2 = (u.unpair.2 - 1) + 1 := by omega
          exact substVarTermExplicit_var_gt (hv ▸ hpu) (hv ▸ hgt) (by simp)
      · by_cases h34 : u.unpair.1 = 3 ∨ u.unpair.1 = 4
        · simp only [h0, h34, ↓reduceIte]
          have h1lt : u.unpair.2.unpair.1 < u :=
            lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
          have h2lt : u.unpair.2.unpair.2 < u :=
            lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
          exact substVarTermExplicit_bin
            (p₂ := Nat.pair (substVarTermCode k s u.unpair.2.unpair.1)
              (substVarTermCode k s u.unpair.2.unpair.2))
            h34 (by simp [Nat.pair_unpair]) hpu (ih _ h1lt) (ih _ h2lt) (by simp) (by simp)
        · simp only [h0, h34, ↓reduceIte]
          have hdef : u.unpair.1 = 1 ∨ u.unpair.1 = 2 ∨ 4 < u.unpair.1 := by omega
          exact substVarTermExplicit_const hpu hdef
  exact ⟨fun hr ↦ uniq_eq (existsUnique_substVarTermExplicit_of_models_peanoTheory (M := ℕ) k s t)
      (hval t) hr, fun h ↦ h ▸ hval t⟩

/-- Closed numeral term codes are fixed by `substVarTermExplicit` in every compatible
`M ⊨ peanoTheory`. -/
theorem substVarTermExplicit_of_numeralCode {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s n t : M}
    (ht : numeralCodeFormula.Realize Empty.elim ![n, t]) :
    substVarTermExplicit.Realize Empty.elim ![k, s, t, t] := by
  let indF : Language.arithmetic.BoundedFormula Empty 3 :=
    ∀' (numeralCodeFormula.substBound ![&2, &3] ⟹
      substVarTermExplicit.substBound ![&0, &1, &3, &3])
  have hindF : ∀ m : M, indF.Realize Empty.elim (Fin.snoc ![k, s] m) ↔
      ∀ u : M, numeralCodeFormula.Realize Empty.elim ![m, u] →
        substVarTermExplicit.Realize Empty.elim ![k, s, u, u] := by
    intro m
    simp only [indF, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_subst2',
      realize_subst4', realize_bvar', fin_snoc_cons, fin_snoc_empty,
      Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  have hp0 : pairFormula.Realize Empty.elim ![(1 : M), 0, (Nat.pair 1 0 : M)] := by
    simpa using pairFormula_natCast (M := M) 1 0
  have hp1 : pairFormula.Realize Empty.elim ![(1 : M) + 1, 0, (Nat.pair 2 0 : M)] := by
    simpa [one_add_one_eq_two] using pairFormula_natCast (M := M) 2 0
  have hbase : indF.Realize Empty.elim (Fin.snoc ![k, s] 0) := (hindF 0).mpr fun u hu ↦ by
    have hu0 : u = (Nat.pair 1 0 : M) :=
      uniq_eq (existsUnique_numeralCodeFormula_of_models_peanoTheory (0 : M)) hu
        realize_numeralCodeFormula_zero
    subst hu0
    exact substVarTermExplicit_const hp0 (Or.inl rfl)
  have hstep : ∀ m : M, indF.Realize Empty.elim (Fin.snoc ![k, s] m) →
      indF.Realize Empty.elim (Fin.snoc ![k, s] (m + 1)) := by
    intro m hm; refine (hindF (m + 1)).mpr fun u hu ↦ ?_
    obtain ⟨u₀, hu₀, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory m
    obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory u₀ (Nat.pair 2 0 : M)
    obtain ⟨u₁, hu₁, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p
    have hu_eq : u = u₁ :=
      uniq_eq (existsUnique_numeralCodeFormula_of_models_peanoTheory (m + 1)) hu
        (realize_numeralCodeFormula_succ hu₀ hp hu₁)
    subst hu_eq
    exact substVarTermExplicit_bin (Or.inl rfl) hp hu₁ ((hindF m).mp hm u₀ hu₀)
      (substVarTermExplicit_const hp1 (Or.inr (Or.inl rfl))) hp hu₁
  exact (hindF n).mp (pa_ind indF ![k, s] hbase hstep n) t ht

end SubstVarTerm

/-! ### 4. Explicit $\Sigma_1$ Formula-Substitution Formula `substVarFormulaExplicit` -/

section SubstVarFormula

/-- Single-step validity formula (`&0 = k, &1 = s, &2 = c, &3 = i, &4 = x, &5 = y`) for a
bottom-up $\beta$-coded computation table of `substVarFormulaCode k s`. -/
def substVarFormulaStepFormula : Language.arithmetic.BoundedFormula Empty 6 :=
  ∃' ∃' (pairFormula.substBound ![&6, &7, &4] ⊓
    (((&6 =' 1 ⊔ &6 =' (1 + 1)) ⊓
      ∃' ∃' ∃' ∃' ∃'
        (pairFormula.substBound ![&8, &9, &7] ⊓
         substVarTermExplicit.substBound ![&0, &1, &8, &10] ⊓
         substVarTermExplicit.substBound ![&0, &1, &9, &11] ⊓
         pairFormula.substBound ![&10, &11, &12] ⊓
         pairFormula.substBound ![&6, &12, &5])) ⊔
     (&6 =' (1 + 1 + 1) ⊓
      ∃' ∃' ∃' ∃' ∃' ∃' ∃'
        (pairFormula.substBound ![&8, &9, &7] ⊓
         bdExLt (&3) (pairFormula.substBound ![&8, &10, &12] ⊓
           betaFormula.substBound ![&2, &15, &12]) ⊓
         bdExLt (&3) (pairFormula.substBound ![&9, &11, &13] ⊓
           betaFormula.substBound ![&2, &15, &13]) ⊓
         pairFormula.substBound ![&10, &11, &14] ⊓
         pairFormula.substBound ![1 + 1 + 1, &14, &5])) ⊔
     (&6 =' (1 + 1 + 1 + 1) ⊓
      ∃' ∃'
        (bdExLt (&3) (pairFormula.substBound ![&7, &8, &9] ⊓
           betaFormula.substBound ![&2, &10, &9]) ⊓
         pairFormula.substBound ![1 + 1 + 1 + 1, &8, &5])) ⊔
     ((&6 =' 0 ⊔ Term.lt (1 + 1 + 1 + 1) (&6)) ⊓ &5 =' &4)))

/-- Explicit `IsOrderSigma1` formula (`&0 = k, &1 = s, &2 = a, &3 = b`) defining the graph
`substVarFormulaCode k s a = b` via a finite bottom-up computation table. -/
def substVarFormulaExplicit : Language.arithmetic.BoundedFormula Empty 4 :=
  ∃' ∃'
    ((∃' (pairFormula.substBound ![&2, &3, &6] ⊓ betaFormula.substBound ![&5, &4, &6])) ⊓
     bdAllLe (&4) (∃' ∃' ∃'
       (pairFormula.substBound ![&8, &9, &7] ⊓ betaFormula.substBound ![&5, &6, &7] ⊓
        substVarFormulaStepFormula.substBound ![&0, &1, &5, &6, &8, &9])))

/-- Definitional equation unfolding `substVarFormulaExplicit`. -/
theorem substVarFormulaExplicit_def : substVarFormulaExplicit =
    ∃' ∃'
      ((∃' (pairFormula.substBound ![&2, &3, &6] ⊓ betaFormula.substBound ![&5, &4, &6])) ⊓
       bdAllLe (&4) (∃' ∃' ∃'
         (pairFormula.substBound ![&8, &9, &7] ⊓ betaFormula.substBound ![&5, &6, &7] ⊓
          substVarFormulaStepFormula.substBound ![&0, &1, &5, &6, &8, &9]))) := rfl

private theorem isOrderSigma1_substVarFormulaStepFormula :
    substVarFormulaStepFormula.IsOrderSigma1 := by
  have heq : ∀ {n} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)),
      (t₁ =' t₂).IsOrderSigma1 := fun _ _ ↦
    (BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.isOrderSigma1
  have hlt : ∀ {n} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)),
      (Term.lt t₁ t₂).IsOrderSigma1 := fun _ _ ↦ (isOrderDelta0_lt' _ _).isOrderSigma1
  have hp : ∀ {n} (σ : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin n)),
      (pairFormula.substBound σ).IsOrderSigma1 := fun _ ↦
    (isOrderDelta0_pairFormula.substBound _).isOrderSigma1
  have hb : ∀ {n} (σ : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin n)),
      (betaFormula.substBound σ).IsOrderSigma1 := fun _ ↦
    (isOrderDelta0_betaFormula.substBound _).isOrderSigma1
  have ht : ∀ {n} (σ : Fin 4 → Language.arithmetic.Term (Empty ⊕ Fin n)),
      (substVarTermExplicit.substBound σ).IsOrderSigma1 := fun _ ↦
    isOrderSigma1_substVarTermExplicit.substBound _
  refine ((hp _).inf
    ((((((heq _ _).sup (heq _ _)).inf
      ((((((hp _).inf (ht _)).inf (ht _)).inf (hp _)).inf (hp _)).ex.ex.ex.ex.ex)).sup
      ((heq _ _).inf ((((((hp _).inf (isOrderSigma1_bdExLt' ((hp _).inf (hb _)))).inf
        (isOrderSigma1_bdExLt' ((hp _).inf (hb _)))).inf (hp _)).inf
        (hp _)).ex.ex.ex.ex.ex.ex.ex))).sup
      ((heq _ _).inf (((isOrderSigma1_bdExLt' ((hp _).inf (hb _))).inf (hp _)).ex.ex))).sup
      (((heq _ _).sup (hlt _ _)).inf (heq _ _)))).ex.ex

/-- `substVarFormulaExplicit` is `IsOrderSigma1`. -/
theorem isOrderSigma1_substVarFormulaExplicit : substVarFormulaExplicit.IsOrderSigma1 :=
  ((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
    (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex).inf
    (.bdAllLe _ ((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
      (isOrderSigma1_substVarFormulaStepFormula.substBound _)).ex.ex.ex))).ex.ex

private lemma realize_substVarFormulaStep_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (k s c i x y : M) :
    substVarFormulaStepFormula.Realize Empty.elim ![k, s, c, i, x, y] ↔
      ∃ tag pay : M, pairFormula.Realize Empty.elim ![tag, pay, x] ∧
        (((tag = 1 ∨ tag = 1 + 1) ∧
          ∃ a₁ a₂ b₁ b₂ p₂ : M,
            pairFormula.Realize Empty.elim ![a₁, a₂, pay] ∧
            substVarTermExplicit.Realize Empty.elim ![k, s, a₁, b₁] ∧
            substVarTermExplicit.Realize Empty.elim ![k, s, a₂, b₂] ∧
            pairFormula.Realize Empty.elim ![b₁, b₂, p₂] ∧
            pairFormula.Realize Empty.elim ![tag, p₂, y]) ∨
         (tag = 1 + 1 + 1 ∧
          ∃ a₁ a₂ b₁ b₂ e₁ e₂ p₂ : M,
            pairFormula.Realize Empty.elim ![a₁, a₂, pay] ∧
            (∃ j₁ < i, pairFormula.Realize Empty.elim ![a₁, b₁, e₁] ∧
              betaFormula.Realize Empty.elim ![c, j₁, e₁]) ∧
            (∃ j₂ < i, pairFormula.Realize Empty.elim ![a₂, b₂, e₂] ∧
              betaFormula.Realize Empty.elim ![c, j₂, e₂]) ∧
            pairFormula.Realize Empty.elim ![b₁, b₂, p₂] ∧
            pairFormula.Realize Empty.elim ![1 + 1 + 1, p₂, y]) ∨
         (tag = 1 + 1 + 1 + 1 ∧
          ∃ b₁ e₁ : M,
            (∃ j < i, pairFormula.Realize Empty.elim ![pay, b₁, e₁] ∧
              betaFormula.Realize Empty.elim ![c, j, e₁]) ∧
            pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, b₁, y]) ∨
         ((tag = 0 ∨ 1 + 1 + 1 + 1 < tag) ∧ y = x)) := by
  simp only [substVarFormulaStepFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_lt, realize_bdExLt,
    realize_subst3', realize_subst4', realize_zero, realize_one, realize_add, realize_bvar',
    fin_snoc_cons, fin_snoc_empty, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, and_assoc, or_assoc]; rfl

private lemma realize_substVarFormulaExplicit_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (k s a b : M) :
    substVarFormulaExplicit.Realize Empty.elim ![k, s, a, b] ↔
      ∃ L c : M,
        (∃ eL : M, pairFormula.Realize Empty.elim ![a, b, eL] ∧
          betaFormula.Realize Empty.elim ![c, L, eL]) ∧
        ∀ i ≤ L, ∃ e x y : M,
          pairFormula.Realize Empty.elim ![x, y, e] ∧
          betaFormula.Realize Empty.elim ![c, i, e] ∧
          substVarFormulaStepFormula.Realize Empty.elim ![k, s, c, i, x, y] := by
  simp only [substVarFormulaExplicit, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdAllLe, realize_subst3', realize_subst6', realize_bvar', fin_snoc_cons,
    fin_snoc_empty, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, and_assoc]; rfl

private lemma substVarFormulaStep_shift {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s c₁ c₂ shift bound : M}
    (hagree : ∀ j ≤ bound, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c₂, shift + j, e])
    {i x y : M} (hi : i ≤ bound)
    (hst : substVarFormulaStepFormula.Realize Empty.elim ![k, s, c₁, i, x, y]) :
    substVarFormulaStepFormula.Realize Empty.elim ![k, s, c₂, shift + i, x, y] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨tag, pay, hp, hcase⟩ := (realize_substVarFormulaStep_M k s c₁ i x y).mp hst
  refine (realize_substVarFormulaStep_M k s c₂ (shift + i) x y).mpr ⟨tag, pay, hp, ?_⟩
  rcases hcase with hatom | ⟨h3, a₁, a₂, b₁, b₂, e₁, e₂, p₂, hpa,
    ⟨j₁, hj₁, he₁, hβ₁⟩, ⟨j₂, hj₂, he₂, hβ₂⟩, hpb, hpy⟩ |
    ⟨h4, b₁, e₁, ⟨j, hj, he₁, hβ₁⟩, hpy⟩ | hdef
  · exact Or.inl hatom
  · exact Or.inr (Or.inl ⟨h3, a₁, a₂, b₁, b₂, e₁, e₂, p₂, hpa,
      ⟨shift + j₁, add_lt_add_right hj₁ shift, he₁, hagree j₁ (hj₁.le.trans hi) e₁ hβ₁⟩,
      ⟨shift + j₂, add_lt_add_right hj₂ shift, he₂, hagree j₂ (hj₂.le.trans hi) e₂ hβ₂⟩,
      hpb, hpy⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h4, b₁, e₁,
      ⟨shift + j, add_lt_add_right hj shift, he₁, hagree j (hj.le.trans hi) e₁ hβ₁⟩, hpy⟩))
  · exact Or.inr (Or.inr (Or.inr hdef))

private lemma substVarFormulaExplicit_of_base {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s a b : M}
    (hstep : ∀ c : M, substVarFormulaStepFormula.Realize Empty.elim ![k, s, c, 0, a, b]) :
    substVarFormulaExplicit.Realize Empty.elim ![k, s, a, b] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨e, he, _⟩ := existsUnique_pairFormula_of_models_peanoTheory a b
  obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory e
  refine (realize_substVarFormulaExplicit_M k s a b).mpr ⟨0, c, ⟨e, he, hc⟩, fun i hi ↦ ?_⟩
  have hi0 : i = 0 := le_antisymm hi zero_le; subst hi0
  exact ⟨e, a, b, he, hc, hstep c⟩

/-- Substitution leaves `tag = 0` (including `botCode = 0`) and `tag > 4` unchanged. -/
theorem substVarFormulaExplicit_default {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s tag pay a : M}
    (ha : pairFormula.Realize Empty.elim ![tag, pay, a])
    (htag : tag = 0 ∨ 1 + 1 + 1 + 1 < tag) :
    substVarFormulaExplicit.Realize Empty.elim ![k, s, a, a] :=
  substVarFormulaExplicit_of_base fun c ↦
    (realize_substVarFormulaStep_M k s c 0 a a).mpr
      ⟨tag, pay, ha, Or.inr (Or.inr (Or.inr ⟨htag, rfl⟩))⟩

/-- Substitution leaves `botCode = 0` unchanged in every compatible `M ⊨ peanoTheory`. -/
theorem substVarFormulaExplicit_bot {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (k s : M) :
    substVarFormulaExplicit.Realize Empty.elim ![k, s, 0, 0] := by
  have h0 : pairFormula.Realize Empty.elim ![(0 : M), 0, 0] :=
    (realize_pairFormula_iff_of_models_peanoTheory (0 : M) 0 0).mpr (Or.inr ⟨le_rfl, by simp⟩)
  exact substVarFormulaExplicit_default h0 (Or.inl rfl)

/-- Substitution commutes with atomic formulas (`tag = 1` for `=`, `tag = 2` for `≤`). -/
theorem substVarFormulaExplicit_atom {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s tag pay a₁ a₂ b₁ b₂ p₂ a b : M}
    (htag : tag = 1 ∨ tag = 1 + 1)
    (hpa : pairFormula.Realize Empty.elim ![a₁, a₂, pay])
    (ha : pairFormula.Realize Empty.elim ![tag, pay, a])
    (h1 : substVarTermExplicit.Realize Empty.elim ![k, s, a₁, b₁])
    (h2 : substVarTermExplicit.Realize Empty.elim ![k, s, a₂, b₂])
    (hpb : pairFormula.Realize Empty.elim ![b₁, b₂, p₂])
    (hb : pairFormula.Realize Empty.elim ![tag, p₂, b]) :
    substVarFormulaExplicit.Realize Empty.elim ![k, s, a, b] :=
  substVarFormulaExplicit_of_base fun c ↦
    (realize_substVarFormulaStep_M k s c 0 a b).mpr
      ⟨tag, pay, ha, Or.inl ⟨htag, a₁, a₂, b₁, b₂, p₂, hpa, h1, h2, hpb, hb⟩⟩

/-- Substitution commutes with `impCodeFormula` in every compatible `M ⊨ peanoTheory`. -/
theorem substVarFormulaExplicit_imp {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s a₁ a₂ b₁ b₂ a b : M}
    (ha : impCodeFormula.Realize Empty.elim ![a₁, a₂, a])
    (h1 : substVarFormulaExplicit.Realize Empty.elim ![k, s, a₁, b₁])
    (h2 : substVarFormulaExplicit.Realize Empty.elim ![k, s, a₂, b₂])
    (hb : impCodeFormula.Realize Empty.elim ![b₁, b₂, b]) :
    substVarFormulaExplicit.Realize Empty.elim ![k, s, a, b] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [impCodeFormula_def] at ha hb
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3', realize_add, realize_one,
    realize_bvar', fin_snoc_cons, fin_snoc_empty, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at ha hb
  obtain ⟨pay, _, hpa, hta⟩ := ha
  obtain ⟨p₂, _, hpb, htb⟩ := hb
  obtain ⟨L₁, c₁, ⟨e₁, hp₁, hβ₁⟩, hst₁⟩ := (realize_substVarFormulaExplicit_M k s a₁ b₁).mp h1
  obtain ⟨L₂, c₂, ⟨e₂, hp₂, hβ₂⟩, hst₂⟩ := (realize_substVarFormulaExplicit_M k s a₂ b₂).mp h2
  exact (realize_substVarFormulaExplicit_M k s a b).mpr <|
    exists_betaTable_bin
      (fun c i x y ↦ substVarFormulaStepFormula.Realize Empty.elim ![k, s, c, i, x, y])
      (fun {_ _ _ _} hagree {_ _ _} hi hst ↦ substVarFormulaStep_shift hagree hi hst)
      hp₁ hβ₁ hst₁ hp₂ hβ₂ hst₂ fun c N hj₁ hj₂ ↦
        (realize_substVarFormulaStep_M k s c N a b).mpr
          ⟨1 + 1 + 1, pay, hta, Or.inr (Or.inl
            ⟨rfl, a₁, a₂, b₁, b₂, e₁, e₂, p₂, hpa, hj₁, hj₂, hpb, htb⟩)⟩

/-- Substitution commutes with universal quantification (`allCode`, tag `4`) in every compatible
`M ⊨ peanoTheory`. -/
theorem substVarFormulaExplicit_all {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s a₁ b₁ a b : M}
    (ha : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a₁, a])
    (h1 : substVarFormulaExplicit.Realize Empty.elim ![k, s, a₁, b₁])
    (hb : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, b₁, b]) :
    substVarFormulaExplicit.Realize Empty.elim ![k, s, a, b] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨L, c₁, ⟨eL, hpL, hβL⟩, hst₁⟩ := (realize_substVarFormulaExplicit_M k s a₁ b₁).mp h1
  obtain ⟨eN, heN, _⟩ := existsUnique_pairFormula_of_models_peanoTheory a b
  obtain ⟨c, hc_pres, hc_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c₁ (L + 1) eN
  have hagree : ∀ j ≤ L, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c, 0 + j, e] := fun j hj e he ↦ by
    rw [zero_add]
    exact (hc_pres j (lt_of_le_of_lt hj (lt_add_of_pos_right L zero_lt_one)) e).mpr he
  refine (realize_substVarFormulaExplicit_M k s a b).mpr ⟨L + 1, c, ⟨eN, heN, hc_at⟩, fun i hi ↦ ?_⟩
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have hiL : i ≤ L := Order.lt_add_one_iff.mp hlt
    obtain ⟨e, x, y, hpxy, hβi, hst⟩ := hst₁ i hiL
    exact ⟨e, x, y, hpxy, by simpa only [zero_add] using hagree i hiL e hβi,
      by simpa only [zero_add] using substVarFormulaStep_shift hagree hiL hst⟩
  · exact ⟨eN, a, b, heN, hc_at, (realize_substVarFormulaStep_M k s c (L + 1) a b).mpr
      ⟨1 + 1 + 1 + 1, a₁, ha, Or.inr (Or.inr (Or.inl ⟨rfl, b₁, eL,
        ⟨L, lt_add_of_pos_right L zero_lt_one, hpL,
          by simpa only [zero_add] using hagree L le_rfl eL hβL⟩, hb⟩))⟩⟩

private lemma substVarFormula_unpack {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s u tag pay b : M}
    (hpu : pairFormula.Realize Empty.elim ![tag, pay, u])
    (hb : substVarFormulaExplicit.Realize Empty.elim ![k, s, u, b]) :
    ((tag = 1 ∨ tag = 1 + 1) ∧
      ∃ a₁ a₂ b₁ b₂ p₂ : M,
        pairFormula.Realize Empty.elim ![a₁, a₂, pay] ∧
        substVarTermExplicit.Realize Empty.elim ![k, s, a₁, b₁] ∧
        substVarTermExplicit.Realize Empty.elim ![k, s, a₂, b₂] ∧
        pairFormula.Realize Empty.elim ![b₁, b₂, p₂] ∧
        pairFormula.Realize Empty.elim ![tag, p₂, b]) ∨
    (tag = 1 + 1 + 1 ∧
      ∃ a₁ a₂ b₁ b₂ p₂ : M,
        pairFormula.Realize Empty.elim ![a₁, a₂, pay] ∧
        substVarFormulaExplicit.Realize Empty.elim ![k, s, a₁, b₁] ∧
        substVarFormulaExplicit.Realize Empty.elim ![k, s, a₂, b₂] ∧
        pairFormula.Realize Empty.elim ![b₁, b₂, p₂] ∧
        pairFormula.Realize Empty.elim ![1 + 1 + 1, p₂, b]) ∨
    (tag = 1 + 1 + 1 + 1 ∧
      ∃ b₁ : M,
        substVarFormulaExplicit.Realize Empty.elim ![k, s, pay, b₁] ∧
        pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, b₁, b]) ∨
    ((tag = 0 ∨ 1 + 1 + 1 + 1 < tag) ∧ b = u) := by
  obtain ⟨L, c, ⟨eL, hpL, hβL⟩, hst⟩ := (realize_substVarFormulaExplicit_M k s u b).mp hb
  obtain ⟨e, x, y, hpxy, hβL', hstepL⟩ := hst L le_rfl
  have he : e = eL := uniq_eq (existsUnique_betaFormula_of_models_peanoTheory c L) hβL' hβL
  subst he
  have hxy : (x, y) = (u, b) := uniq_eq (existsUnique_unpair_of_models_peanoTheory e)
    ⟨hpxy, pairFormula_le_of_models_peanoTheory hpxy⟩
    ⟨hpL, pairFormula_le_of_models_peanoTheory hpL⟩
  cases hxy
  obtain ⟨tag', pay', hpu', hcase⟩ := (realize_substVarFormulaStep_M k s c L u b).mp hstepL
  have htp : (tag', pay') = (tag, pay) := uniq_eq (existsUnique_unpair_of_models_peanoTheory u)
    ⟨hpu', pairFormula_le_of_models_peanoTheory hpu'⟩
    ⟨hpu, pairFormula_le_of_models_peanoTheory hpu⟩
  cases htp
  rcases hcase with hatom | ⟨h3, a₁, a₂, b₁, b₂, e₁, e₂, p₂, hpa,
    ⟨j₁, hj₁, he₁, hβ₁⟩, ⟨j₂, hj₂, he₂, hβ₂⟩, hpb, hpy⟩ |
    ⟨h4, b₁, e₁, ⟨j, hj, he₁, hβ₁⟩, hpy⟩ | hdef
  · exact Or.inl hatom
  · exact Or.inr (Or.inl ⟨h3, a₁, a₂, b₁, b₂, p₂, hpa,
      (realize_substVarFormulaExplicit_M k s a₁ b₁).mpr
        ⟨j₁, c, ⟨e₁, he₁, hβ₁⟩, fun i hi ↦ hst i (hi.trans hj₁.le)⟩,
      (realize_substVarFormulaExplicit_M k s a₂ b₂).mpr
        ⟨j₂, c, ⟨e₂, he₂, hβ₂⟩, fun i hi ↦ hst i (hi.trans hj₂.le)⟩,
      hpb, hpy⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h4, b₁,
      (realize_substVarFormulaExplicit_M k s pay b₁).mpr
        ⟨j, c, ⟨e₁, he₁, hβ₁⟩, fun i hi ↦ hst i (hi.trans hj.le)⟩, hpy⟩))
  · exact Or.inr (Or.inr (Or.inr hdef))

/-- `substVarFormulaExplicit` is provably total and functional in every compatible
`M ⊨ peanoTheory`. -/
theorem existsUnique_substVarFormulaExplicit_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (k s a : M) :
    ∃! b : M, substVarFormulaExplicit.Realize Empty.elim ![k, s, a, b] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨h01, h12, h23, h34⟩ := tag_ne_01234 (M := M)
  exact pa_strong_exUnique_4 substVarFormulaExplicit k s (fun u ih ↦ by
    obtain ⟨⟨tag, pay⟩, ⟨hpu, _⟩, _⟩ := existsUnique_unpair_of_models_peanoTheory u
    have hdef : (tag = 0 ∨ 1 + 1 + 1 + 1 < tag) →
        ∃! b : M, substVarFormulaExplicit.Realize Empty.elim ![k, s, u, b] := by
      intro hd; refine ⟨u, substVarFormulaExplicit_default hpu hd, fun b hb ↦ ?_⟩
      rcases substVarFormula_unpack hpu hb with ⟨ht, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, hbu⟩
      · rcases hd with rfl | hgt <;> rcases ht with h | h <;>
          first | exact absurd h (ne_of_lt h01) | exact absurd h (ne_of_lt (h01.trans h12))
                | exact absurd h (ne_of_gt (h12.trans (h23.trans (h34.trans hgt))))
                | exact absurd h (ne_of_gt (h23.trans (h34.trans hgt)))
      · rcases hd with rfl | hgt
        · exact absurd h3 (ne_of_lt (h01.trans (h12.trans h23)))
        · exact absurd h3 (ne_of_gt (h34.trans hgt))
      · rcases hd with rfl | hgt
        · exact absurd h4 (ne_of_lt (h01.trans (h12.trans (h23.trans h34))))
        · exact absurd h4 (ne_of_gt hgt)
      · exact hbu
    have mkImp : ∀ x y p z : M, pairFormula.Realize Empty.elim ![x, y, p] →
        pairFormula.Realize Empty.elim ![1 + 1 + 1, p, z] →
        impCodeFormula.Realize Empty.elim ![x, y, z] := fun x y p z hp hz ↦ by
      rw [impCodeFormula_def]
      simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3', realize_add,
        realize_one, realize_bvar', fin_snoc_cons, fin_snoc_empty, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      exact ⟨p, (pairFormula_le_of_models_peanoTheory hz).2, hp, hz⟩
    rcases cases_tag4_M tag with rfl | h12' | rfl | rfl | hgt4
    · exact hdef (Or.inl rfl)
    · obtain ⟨⟨a₁, a₂⟩, ⟨hpa, _⟩, _⟩ := existsUnique_unpair_of_models_peanoTheory pay
      obtain ⟨b₁, hb₁, hb₁_u⟩ := existsUnique_substVarTermExplicit_of_models_peanoTheory k s a₁
      obtain ⟨b₂, hb₂, hb₂_u⟩ := existsUnique_substVarTermExplicit_of_models_peanoTheory k s a₂
      obtain ⟨p₂, hpb, _⟩ := existsUnique_pairFormula_of_models_peanoTheory b₁ b₂
      obtain ⟨b₀, hb₀, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag p₂
      refine ⟨b₀, substVarFormulaExplicit_atom h12' hpa hpu hb₁ hb₂ hpb hb₀, fun b hb ↦ ?_⟩
      rcases substVarFormula_unpack hpu hb with
        ⟨_, a₁', a₂', b₁', b₂', p₂', hpa', hb₁', hb₂', hpb', hpb0'⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨hd, _⟩
      · obtain ⟨rfl, rfl⟩ := unpair_eq hpa' hpa
        rw [hb₁_u b₁' hb₁', hb₂_u b₂' hb₂'] at hpb'
        rw [uniq_eq (existsUnique_pairFormula_of_models_peanoTheory b₁ b₂) hpb' hpb] at hpb0'
        exact uniq_eq (existsUnique_pairFormula_of_models_peanoTheory tag p₂) hpb0' hb₀
      · rcases h12' with rfl | rfl
        · exact absurd h3 (ne_of_lt (h12.trans h23))
        · exact absurd h3 (ne_of_lt h23)
      · rcases h12' with rfl | rfl
        · exact absurd h4 (ne_of_lt (h12.trans (h23.trans h34)))
        · exact absurd h4 (ne_of_lt (h23.trans h34))
      · rcases h12' with rfl | rfl <;> rcases hd with h | h <;>
          first | exact absurd h (ne_of_gt h01)
                | exact absurd h (not_lt_of_gt (h12.trans (h23.trans h34)))
                | exact absurd h (ne_of_gt (h01.trans h12))
                | exact absurd h (not_lt_of_gt (h23.trans h34))
    · obtain ⟨⟨a₁, a₂⟩, ⟨hpa, _⟩, _⟩ := existsUnique_unpair_of_models_peanoTheory pay
      have hpay_lt : pay < u := lt_of_pairFormula_pos_left hpu (h01.trans (h12.trans h23))
      obtain ⟨b₁, hb₁, hb₁_u⟩ :=
        ih a₁ (lt_of_le_of_lt (pairFormula_le_of_models_peanoTheory hpa).1 hpay_lt)
      obtain ⟨b₂, hb₂, hb₂_u⟩ :=
        ih a₂ (lt_of_le_of_lt (pairFormula_le_of_models_peanoTheory hpa).2 hpay_lt)
      obtain ⟨p₂, hpb, _⟩ := existsUnique_pairFormula_of_models_peanoTheory b₁ b₂
      obtain ⟨b₀, hb₀, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p₂
      refine ⟨b₀, substVarFormulaExplicit_imp (mkImp _ _ _ _ hpa hpu) hb₁ hb₂
        (mkImp _ _ _ _ hpb hb₀), fun b hb ↦ ?_⟩
      rcases substVarFormula_unpack hpu hb with ⟨ht, _⟩ |
        ⟨_, a₁', a₂', b₁', b₂', p₂', hpa', hb₁', hb₂', hpb', hpb0'⟩ | ⟨h4, _⟩ | ⟨hd, _⟩
      · rcases ht with h | h
        · exact absurd h (ne_of_gt (h12.trans h23))
        · exact absurd h (ne_of_gt h23)
      · obtain ⟨rfl, rfl⟩ := unpair_eq hpa' hpa
        rw [hb₁_u b₁' hb₁', hb₂_u b₂' hb₂'] at hpb'
        rw [uniq_eq (existsUnique_pairFormula_of_models_peanoTheory b₁ b₂) hpb' hpb] at hpb0'
        exact uniq_eq (existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p₂)
          hpb0' hb₀
      · exact absurd h4 (ne_of_lt h34)
      · rcases hd with h | h
        · exact absurd h (ne_of_gt (h01.trans (h12.trans h23)))
        · exact absurd h (not_lt_of_gt h34)
    · have hpay_lt : pay < u :=
        lt_of_pairFormula_pos_left hpu (h01.trans (h12.trans (h23.trans h34)))
      obtain ⟨b₁, hb₁, hb₁_u⟩ := ih pay hpay_lt
      obtain ⟨b₀, hb₀, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) b₁
      refine ⟨b₀, substVarFormulaExplicit_all hpu hb₁ hb₀, fun b hb ↦ ?_⟩
      rcases substVarFormula_unpack hpu hb with ⟨ht, _⟩ | ⟨h3, _⟩ | ⟨_, b₁', hb₁', hpb0'⟩ | ⟨hd, _⟩
      · rcases ht with h | h
        · exact absurd h (ne_of_gt (h12.trans (h23.trans h34)))
        · exact absurd h (ne_of_gt (h23.trans h34))
      · exact absurd h3 (ne_of_gt h34)
      · rw [hb₁_u b₁' hb₁'] at hpb0'
        exact uniq_eq (existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) b₁)
          hpb0' hb₀
      · rcases hd with h | h
        · exact absurd h (ne_of_gt (h01.trans (h12.trans (h23.trans h34))))
        · exact absurd h (lt_irrefl _)
    · exact hdef (Or.inr hgt4)) a

/-- Over `ℕ`, `substVarFormulaExplicit` defines the exact graph
`substVarFormulaCode k s a = b`. -/
@[simp, grind =]
theorem realize_substVarFormulaExplicit_iff (k s a b : ℕ) :
    substVarFormulaExplicit.Realize Empty.elim ![k, s, a, b] ↔ substVarFormulaCode k s a = b := by
  have hval : ∀ u : ℕ,
      substVarFormulaExplicit.Realize Empty.elim ![k, s, u, substVarFormulaCode k s u] := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      rw [substVarFormulaCode_unfold k s u]
      have hpu : pairFormula.Realize Empty.elim ![u.unpair.1, u.unpair.2, u] := by
        simp [Nat.pair_unpair]
      by_cases h12 : u.unpair.1 = 1 ∨ u.unpair.1 = 2
      · simp only [h12, ↓reduceIte]
        exact substVarFormulaExplicit_atom
          (a₁ := u.unpair.2.unpair.1) (a₂ := u.unpair.2.unpair.2)
          (p₂ := Nat.pair (substVarTermCode k s u.unpair.2.unpair.1)
            (substVarTermCode k s u.unpair.2.unpair.2))
          h12 (by simp) hpu
          ((realize_substVarTermExplicit_iff _ _ _ _).mpr rfl)
          ((realize_substVarTermExplicit_iff _ _ _ _).mpr rfl) (by simp) (by simp)
      · by_cases h3 : u.unpair.1 = 3
        · simp only [h3, ↓reduceIte]
          have h1lt : u.unpair.2.unpair.1 < u :=
            lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
          have h2lt : u.unpair.2.unpair.2 < u :=
            lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
          have himpu : impCodeFormula.Realize Empty.elim
              ![u.unpair.2.unpair.1, u.unpair.2.unpair.2, u] := by
            rw [realize_impCodeFormula_iff, Nat.pair_unpair, ← h3, Nat.pair_unpair]
          exact substVarFormulaExplicit_imp himpu (ih _ h1lt) (ih _ h2lt)
            ((realize_impCodeFormula_iff _ _ _).mpr rfl)
        · by_cases h4 : u.unpair.1 = 4
          · simp only [h4, ↓reduceIte]
            have hlt : u.unpair.2 < u := nat_unpair_right_lt_of_pos_left (by omega)
            rw [h4] at hpu
            exact substVarFormulaExplicit_all hpu (ih _ hlt) (by simp)
          · simp only [h12, h3, h4, ↓reduceIte]
            have hdef : u.unpair.1 = 0 ∨ 4 < u.unpair.1 := by omega
            exact substVarFormulaExplicit_default hpu hdef
  exact ⟨fun hb ↦ uniq_eq
      (existsUnique_substVarFormulaExplicit_of_models_peanoTheory (M := ℕ) k s a)
      (hval a) hb, fun h ↦ h ▸ hval a⟩

end SubstVarFormula

/-! ### 5. Explicit $\Sigma_1$ Numeral-Substitution Formula `substNumVarFormula` -/

section SubstNumVar

/-- Explicit `IsOrderSigma1` formula (`&0 = k, &1 = n, &2 = a, &3 = b`) representing
`substVarFormulaCode k (encodeNumeral n) a = b`, provably total, functional, and structurally
recursive in every compatible model `M ⊨ peanoTheory`. -/
def substNumVarFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  ∃' (numeralCodeFormula.substBound ![&1, &4] ⊓
      substVarFormulaExplicit.substBound ![&0, &4, &2, &3])

/-- Definitional equation unfolding `substNumVarFormula`. -/
theorem substNumVarFormula_def : substNumVarFormula =
    ∃' (numeralCodeFormula.substBound ![&1, &4] ⊓
        substVarFormulaExplicit.substBound ![&0, &4, &2, &3]) := rfl

/-- `substNumVarFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_substNumVarFormula : substNumVarFormula.IsOrderSigma1 :=
  ((isOrderSigma1_numeralCodeFormula.substBound _).inf
    (isOrderSigma1_substVarFormulaExplicit.substBound _)).ex

/-- Semantic unfolding of `substNumVarFormula` in any compatible arithmetic structure `M`. -/
theorem realize_substNumVarFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (k n a b : M) :
    substNumVarFormula.Realize Empty.elim ![k, n, a, b] ↔
      ∃ s : M, numeralCodeFormula.Realize Empty.elim ![n, s] ∧
        substVarFormulaExplicit.Realize Empty.elim ![k, s, a, b] := by
  simp only [substNumVarFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_subst2', realize_subst4', realize_bvar', fin_snoc_cons, fin_snoc_empty,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

/-- `substNumVarFormula` is provably total and functional in every compatible `M ⊨ peanoTheory`. -/
theorem existsUnique_substNumVarFormula_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (k n a : M) :
    ∃! b : M, substNumVarFormula.Realize Empty.elim ![k, n, a, b] := by
  obtain ⟨s, hs, hs_u⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory n
  obtain ⟨b, hb, hb_u⟩ := existsUnique_substVarFormulaExplicit_of_models_peanoTheory k s a
  refine ⟨b, (realize_substNumVarFormula_M k n a b).mpr ⟨s, hs, hb⟩, fun b' hb' ↦ ?_⟩
  obtain ⟨s', hs', hb''⟩ := (realize_substNumVarFormula_M k n a b').mp hb'
  rw [hs_u s' hs'] at hb''
  exact hb_u b' hb''

/-- Over `ℕ`, `substNumVarFormula` defines the exact graph
`substVarFormulaCode k (encodeNumeral n) a = b`. -/
@[simp, grind =]
theorem realize_substNumVarFormula_iff (k n a b : ℕ) :
    substNumVarFormula.Realize Empty.elim ![k, n, a, b] ↔
      substVarFormulaCode k (encodeNumeral n) a = b := by
  rw [realize_substNumVarFormula_M]
  simp only [realize_numeralCodeFormula_iff, realize_substVarFormulaExplicit_iff]
  exact ⟨fun ⟨_, hs, hb⟩ ↦ hs ▸ hb, fun h ↦ ⟨encodeNumeral n, rfl, h⟩⟩

/-- `substNumVarFormula` leaves `botCode = 0` unchanged in every compatible `M ⊨ peanoTheory`. -/
theorem substNumVarFormula_bot {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (k n : M) :
    substNumVarFormula.Realize Empty.elim ![k, n, 0, 0] := by
  obtain ⟨s, hs, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory n
  exact (realize_substNumVarFormula_M k n 0 0).mpr ⟨s, hs, substVarFormulaExplicit_bot k s⟩

/-- `substNumVarFormula` commutes with atomic formulas (`tag = 1` or `tag = 2`) in every
compatible `M ⊨ peanoTheory`. -/
theorem substNumVarFormula_atom {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k n s tag pay a₁ a₂ b₁ b₂ p₂ a b : M}
    (hs : numeralCodeFormula.Realize Empty.elim ![n, s])
    (htag : tag = 1 ∨ tag = 1 + 1)
    (hpa : pairFormula.Realize Empty.elim ![a₁, a₂, pay])
    (ha : pairFormula.Realize Empty.elim ![tag, pay, a])
    (h1 : substVarTermExplicit.Realize Empty.elim ![k, s, a₁, b₁])
    (h2 : substVarTermExplicit.Realize Empty.elim ![k, s, a₂, b₂])
    (hpb : pairFormula.Realize Empty.elim ![b₁, b₂, p₂])
    (hb : pairFormula.Realize Empty.elim ![tag, p₂, b]) :
    substNumVarFormula.Realize Empty.elim ![k, n, a, b] :=
  (realize_substNumVarFormula_M k n a b).mpr
    ⟨s, hs, substVarFormulaExplicit_atom htag hpa ha h1 h2 hpb hb⟩

/-- `substNumVarFormula` commutes with `impCodeFormula` in every compatible `M ⊨ peanoTheory`. -/
theorem substNumVarFormula_imp {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k n a₁ a₂ b₁ b₂ a b : M}
    (ha : impCodeFormula.Realize Empty.elim ![a₁, a₂, a])
    (h1 : substNumVarFormula.Realize Empty.elim ![k, n, a₁, b₁])
    (h2 : substNumVarFormula.Realize Empty.elim ![k, n, a₂, b₂])
    (hb : impCodeFormula.Realize Empty.elim ![b₁, b₂, b]) :
    substNumVarFormula.Realize Empty.elim ![k, n, a, b] := by
  obtain ⟨s₁, hs₁, h1'⟩ := (realize_substNumVarFormula_M k n a₁ b₁).mp h1
  obtain ⟨s₂, hs₂, h2'⟩ := (realize_substNumVarFormula_M k n a₂ b₂).mp h2
  have hs_eq : s₂ = s₁ := uniq_eq (existsUnique_numeralCodeFormula_of_models_peanoTheory n) hs₂ hs₁
  subst hs_eq
  exact (realize_substNumVarFormula_M k n a b).mpr
    ⟨s₂, hs₁, substVarFormulaExplicit_imp ha h1' h2' hb⟩

/-- `substNumVarFormula` commutes with `negCodeFormula` in every compatible `M ⊨ peanoTheory`. -/
theorem substNumVarFormula_neg {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k n a₁ b₁ a b : M}
    (ha : negCodeFormula.Realize Empty.elim ![a₁, a])
    (h1 : substNumVarFormula.Realize Empty.elim ![k, n, a₁, b₁])
    (hb : negCodeFormula.Realize Empty.elim ![b₁, b]) :
    substNumVarFormula.Realize Empty.elim ![k, n, a, b] := by
  have toImp : ∀ x y : M, negCodeFormula.Realize Empty.elim ![x, y] →
      impCodeFormula.Realize Empty.elim ![x, 0, y] := by
    intro x y h
    rw [negCodeFormula_def] at h; rw [impCodeFormula_def]
    simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3', realize_zero,
      realize_add, realize_one, realize_bvar', fin_snoc_cons, fin_snoc_empty,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h ⊢
    exact h
  exact substNumVarFormula_imp (toImp a₁ a ha) h1 (substNumVarFormula_bot k n) (toImp b₁ b hb)

/-- `substNumVarFormula` commutes with universal quantification (`allCode`, tag `4`) in every
compatible `M ⊨ peanoTheory`. -/
theorem substNumVarFormula_all {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k n a₁ b₁ a b : M}
    (ha : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a₁, a])
    (h1 : substNumVarFormula.Realize Empty.elim ![k, n, a₁, b₁])
    (hb : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, b₁, b]) :
    substNumVarFormula.Realize Empty.elim ![k, n, a, b] := by
  obtain ⟨s, hs, h1'⟩ := (realize_substNumVarFormula_M k n a₁ b₁).mp h1
  exact (realize_substNumVarFormula_M k n a b).mpr
    ⟨s, hs, substVarFormulaExplicit_all ha h1' hb⟩

end SubstNumVar

end FirstOrder.Arithmetic
