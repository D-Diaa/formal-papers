module

public import PaperLib.ModelTheory.Arithmetic.ProvabilityDeduction

/-!
# Iterated Numeral-Vector Substitution and Bound-Variable Transfer in $\mathsf{PA}$

This module develops iterated numeral-vector substitution (`TermSubstNumVec`, `SubstNumVec`) on
term and formula Gödel codes inside arbitrary compatible models `M ⊨ peanoTheory`, together with
bound-variable lifting, substitution commutation (`substLastZero`, `substLastSucc`), and
internalized instantiation of universally quantified `peanoTheory` theorems.

## Main declarations

- `FirstOrder.Arithmetic.TermSubstNumVec`, `FirstOrder.Arithmetic.SubstNumVec`: iterated
  numeral-vector substitution predicates on term and formula codes inside compatible models
  `M ⊨ peanoTheory`.
- `FirstOrder.Arithmetic.existsUnique_termSubstNumVec`,
  `FirstOrder.Arithmetic.existsUnique_substNumVec`: totality and functionality in `M ⊨ peanoTheory`.
- `FirstOrder.Arithmetic.termSubstNumVec_isTermCode0`: closedness of numeral-substituted term codes.
- `FirstOrder.Arithmetic.liftMidFormula`, `FirstOrder.Arithmetic.substNumVec_substBound_of_vars`,
  `FirstOrder.Arithmetic.substNumVec_substLastZero`,
  `FirstOrder.Arithmetic.substNumVec_substLastSucc`: bound-variable substitution commutation.
- `FirstOrder.Arithmetic.realize_provFormula_of_models_substNumVec`: internalized instantiation of
  universally quantified `peanoTheory` theorems at arbitrary numeral vectors in `M`.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-! ### 1. Basic Code-Formula Helpers in Models of $\mathsf{PA}$ -/

section CodeHelpers

private lemma uniq_eq_M {α : Type*} {Q : α → Prop} (h : ∃! x, Q x) {a b : α}
    (ha : Q a) (hb : Q b) : a = b := by
  obtain ⟨_, _, hu⟩ := h; exact (hu a ha).trans (hu b hb).symm

/-- Pair code realization for standard natural casts in any compatible `M ⊨ peanoTheory`. -/
theorem pairFormula_natCast_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (a b : ℕ) :
    pairFormula.Realize Empty.elim ![(a : M), (b : M), (Nat.pair a b : M)] := by
  have h := (realize_isOrderDelta0_standardEmbedding_iff (M := M) isOrderDelta0_pairFormula
    (v := Empty.elim) (xs := ![a, b, Nat.pair a b])).mpr (by simp)
  have he1 : standardEmbedding M ∘ Empty.elim = Empty.elim := funext fun e ↦ e.elim
  have he2 : standardEmbedding M ∘ ![a, b, Nat.pair a b] =
      ![(a : M), (b : M), (Nat.pair a b : M)] := by ext i; fin_cases i <;> simp
  rwa [he1, he2] at h

/-- Implication code realization for standard natural casts in any compatible `M ⊨ peanoTheory`. -/
theorem impCodeFormula_natCast_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (a b : ℕ) :
    impCodeFormula.Realize Empty.elim ![(a : M), (b : M), (impCode a b : M)] := by
  have h := (realize_isOrderDelta0_standardEmbedding_iff (M := M) isOrderDelta0_impCodeFormula
    (v := Empty.elim) (xs := ![a, b, impCode a b])).mpr ((realize_impCodeFormula_iff _ _ _).mpr rfl)
  have he1 : standardEmbedding M ∘ Empty.elim = Empty.elim := funext fun e ↦ e.elim
  have he2 : standardEmbedding M ∘ ![a, b, impCode a b] =
      ![(a : M), (b : M), (impCode a b : M)] := by ext i; fin_cases i <;> simp
  rwa [he1, he2] at h

/-- Negation code realization for standard natural casts in any compatible `M ⊨ peanoTheory`. -/
theorem negCodeFormula_natCast_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (a : ℕ) :
    negCodeFormula.Realize Empty.elim ![(a : M), (negCode a : M)] := by
  have h := (realize_isOrderDelta0_standardEmbedding_iff (M := M) isOrderDelta0_negCodeFormula
    (v := Empty.elim) (xs := ![a, negCode a])).mpr ((realize_negCodeFormula_iff _ _).mpr rfl)
  have he1 : standardEmbedding M ∘ Empty.elim = Empty.elim := funext fun e ↦ e.elim
  have he2 : standardEmbedding M ∘ ![a, negCode a] =
      ![(a : M), (negCode a : M)] := by ext i; fin_cases i <;> simp
  rwa [he1, he2] at h

/-- Equivalence between `negCodeFormula(a, na)` and `impCodeFormula(a, 0, na)` in `M`. -/
theorem negCodeFormula_iff_imp_bot_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {a na : M} :
    negCodeFormula.Realize Empty.elim ![a, na] ↔
      impCodeFormula.Realize Empty.elim ![a, 0, na] := by
  rw [negCodeFormula_def, impCodeFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_substBound]
  refine exists_congr fun p ↦ and_congr (by simp) (and_congr ?_ ?_)
  · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
    ext i; fin_cases i <;> simp
  · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
    ext i; fin_cases i <;> simp

/-- `negCodeFormula` is provably total and functional in every compatible `M ⊨ peanoTheory`. -/
theorem existsUnique_negCodeFormula_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (a : M) :
    ∃! na : M, negCodeFormula.Realize Empty.elim ![a, na] := by
  obtain ⟨na, hna, hu⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a (0 : M)
  exact ⟨na, negCodeFormula_iff_imp_bot_M.mpr hna,
    fun y hy ↦ hu y (negCodeFormula_iff_imp_bot_M.mp hy)⟩

/-- Tag-2 pair code realization for standard natural casts in any compatible `M ⊨ peanoTheory`. -/
theorem pairFormula_tag2_natCast_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (b : ℕ) :
    pairFormula.Realize Empty.elim ![(1 : M) + 1, (b : M), (Nat.pair 2 b : M)] := by
  have h := pairFormula_natCast_M (M := M) 2 b
  have h2 : ((2 : ℕ) : M) = 1 + 1 := (Nat.cast_two (R := M)).trans one_add_one_eq_two.symm
  rwa [h2] at h

/-- Tag-3 pair code realization for standard natural casts in any compatible `M ⊨ peanoTheory`. -/
theorem pairFormula_tag3_natCast_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (b : ℕ) :
    pairFormula.Realize Empty.elim ![(1 : M) + 1 + 1, (b : M), (Nat.pair 3 b : M)] := by
  have h := pairFormula_natCast_M (M := M) 3 b
  have h3 : ((2 + 1 : ℕ) : M) = 1 + 1 + 1 := by
    rw [Nat.cast_add, Nat.cast_two, ← one_add_one_eq_two, Nat.cast_one]
  rwa [h3] at h

/-- Tag-4 pair code realization for standard natural casts in any compatible `M ⊨ peanoTheory`. -/
theorem pairFormula_tag4_natCast_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (b : ℕ) :
    pairFormula.Realize Empty.elim ![(1 : M) + 1 + 1 + 1, (b : M), (Nat.pair 4 b : M)] := by
  have h := pairFormula_natCast_M (M := M) 4 b
  have h4 : ((2 + 1 + 1 : ℕ) : M) = 1 + 1 + 1 + 1 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_two, ← one_add_one_eq_two, Nat.cast_one]
  rwa [h4] at h

/-- Universal-closure realization characterization for `Empty`-variable bounded formulas. -/
theorem realize_alls_iff {M : Type*} [Language.arithmetic.Structure M] :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k),
      (M ⊨ BoundedFormula.alls φ) ↔ ∀ xs : Fin k → M, φ.Realize Empty.elim xs
  | 0, φ => by
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    have hfin : (default : Fin 0 → M) = ![] := Subsingleton.elim _ _
    simp only [BoundedFormula.alls, Sentence.Realize, Formula.Realize, hemp, hfin]
    exact ⟨fun h xs ↦ Subsingleton.elim xs ![] ▸ h, fun h ↦ h ![]⟩
  | k + 1, φ => by
    change (M ⊨ BoundedFormula.alls (∀' φ)) ↔ _
    rw [realize_alls_iff (∀' φ)]
    constructor
    · intro h xs
      rw [← Fin.snoc_init_self xs]
      exact (BoundedFormula.realize_all.mp (h (Fin.init xs))) (xs (Fin.last k))
    · intro h xs
      rw [BoundedFormula.realize_all]
      exact fun x ↦ h (Fin.snoc xs x)

/-- Semantic entailment over `peanoTheory` proved uniformly over compatible models. -/
theorem peanoTheory_models_of_compat {σ : Language.arithmetic.Sentence}
    (h : ∀ (M : Type) [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
      [M ⊨ peanoTheory], M ⊨ σ) : peanoTheory ⊨ᵇ σ := by
  rw [Theory.models_sentence_iff]
  intro M
  let _ := commSemiringOfPaMinus M
  let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  exact h M

end CodeHelpers

/-! ### 2. Iterated Numeral-Vector Substitution `TermSubstNumVec` and `SubstNumVec` -/

section SubstNumVec

/-- Iterated numeral-vector substitution on term codes inside a compatible model `M`: substitutes
the numerals of `xs 0, ..., xs (k - 1)` successively at bound-variable index `0`. -/
def TermSubstNumVec {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] :
    ∀ {k : ℕ}, (Fin k → M) → M → M → Prop
  | 0, _, t, r => r = t
  | _ + 1, xs, t, r =>
    ∃ t' s : M, TermSubstNumVec (Fin.init xs) t t' ∧
      numeralCodeFormula.Realize Empty.elim ![xs (Fin.last _), s] ∧
      substVarTermExplicit.Realize Empty.elim ![0, s, t', r]

/-- Definitional base equation for `TermSubstNumVec` at arity `0`. -/
@[simp, grind =]
theorem termSubstNumVec_zero {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    (xs : Fin 0 → M) (t r : M) : TermSubstNumVec xs t r ↔ r = t := Iff.rfl

/-- Definitional step equation for `TermSubstNumVec` at arity `k + 1`. -/
theorem termSubstNumVec_succ {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    {k : ℕ} (xs : Fin (k + 1) → M) (t r : M) :
    TermSubstNumVec xs t r ↔
      ∃ t' s : M, TermSubstNumVec (Fin.init xs) t t' ∧
        numeralCodeFormula.Realize Empty.elim ![xs (Fin.last k), s] ∧
        substVarTermExplicit.Realize Empty.elim ![0, s, t', r] := Iff.rfl

/-- Iterated numeral-vector substitution on formula codes inside a compatible model `M`:
substitutes the numerals of `xs 0, ..., xs (k - 1)` successively at bound-variable index `0`. -/
def SubstNumVec {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] :
    ∀ {k : ℕ}, (Fin k → M) → M → M → Prop
  | 0, _, a, b => b = a
  | _ + 1, xs, a, b =>
    ∃ a' : M, SubstNumVec (Fin.init xs) a a' ∧
      substNumVarFormula.Realize Empty.elim ![0, xs (Fin.last _), a', b]

/-- Definitional base equation for `SubstNumVec` at arity `0`. -/
@[simp, grind =]
theorem substNumVec_zero {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    (xs : Fin 0 → M) (a b : M) : SubstNumVec xs a b ↔ b = a := Iff.rfl

/-- Definitional step equation for `SubstNumVec` at arity `k + 1`. -/
theorem substNumVec_succ {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    {k : ℕ} (xs : Fin (k + 1) → M) (a b : M) :
    SubstNumVec xs a b ↔
      ∃ a' : M, SubstNumVec (Fin.init xs) a a' ∧
        substNumVarFormula.Realize Empty.elim ![0, xs (Fin.last k), a', b] := Iff.rfl

/-- `TermSubstNumVec xs t` is total and functional in every compatible `M ⊨ peanoTheory`. -/
theorem existsUnique_termSubstNumVec {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] :
    ∀ {k : ℕ} (xs : Fin k → M) (t : M), ∃! r : M, TermSubstNumVec xs t r
  | 0, _, t => ⟨t, rfl, fun _ h ↦ h⟩
  | _ + 1, xs, t => by
    obtain ⟨t', ht', ht'_u⟩ := existsUnique_termSubstNumVec (Fin.init xs) t
    obtain ⟨s, hs, hs_u⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs (Fin.last _))
    obtain ⟨r, hr, hr_u⟩ := existsUnique_substVarTermExplicit_of_models_peanoTheory 0 s t'
    refine ⟨r, ⟨t', s, ht', hs, hr⟩, fun r' ⟨t'', s', ht'', hs', hr'⟩ ↦ ?_⟩
    rw [ht'_u t'' ht'', hs_u s' hs'] at hr'
    exact hr_u r' hr'

/-- `SubstNumVec xs a` is total and functional in every compatible `M ⊨ peanoTheory`. -/
theorem existsUnique_substNumVec {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] :
    ∀ {k : ℕ} (xs : Fin k → M) (a : M), ∃! b : M, SubstNumVec xs a b
  | 0, _, a => ⟨a, rfl, fun _ h ↦ h⟩
  | _ + 1, xs, a => by
    obtain ⟨a', ha', ha'_u⟩ := existsUnique_substNumVec (Fin.init xs) a
    obtain ⟨b, hb, hb_u⟩ :=
      existsUnique_substNumVarFormula_of_models_peanoTheory 0 (xs (Fin.last _)) a'
    refine ⟨b, ⟨a', ha', hb⟩, fun b' ⟨a'', ha'', hb'⟩ ↦ ?_⟩
    rw [ha'_u a'' ha''] at hb'
    exact hb_u b' hb'

/-- Unfolding `TermSubstNumVec` on `Fin.snoc xs x`. -/
theorem termSubstNumVec_snoc {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    {k : ℕ} (xs : Fin k → M) (x t r : M) :
    TermSubstNumVec (Fin.snoc xs x) t r ↔
      ∃ t' s : M, TermSubstNumVec xs t t' ∧
        numeralCodeFormula.Realize Empty.elim ![x, s] ∧
        substVarTermExplicit.Realize Empty.elim ![0, s, t', r] := by
  simp only [termSubstNumVec_succ, Fin.init_snoc, Fin.snoc_last]

/-- Unfolding `SubstNumVec` on `Fin.snoc xs x`. -/
theorem substNumVec_snoc {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    {k : ℕ} (xs : Fin k → M) (x a b : M) :
    SubstNumVec (Fin.snoc xs x) a b ↔
      ∃ a' : M, SubstNumVec xs a a' ∧
        substNumVarFormula.Realize Empty.elim ![0, x, a', b] := by
  simp only [substNumVec_succ, Fin.init_snoc, Fin.snoc_last]

private lemma termSubstNumVec_const {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {tag pay u : M}
    (hu : pairFormula.Realize Empty.elim ![tag, pay, u])
    (htag : tag = 1 ∨ tag = 1 + 1 ∨ 1 + 1 + 1 + 1 < tag) :
    ∀ {k : ℕ} (xs : Fin k → M), TermSubstNumVec xs u u
  | 0, _ => rfl
  | _ + 1, xs => by
    obtain ⟨s, hs, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs (Fin.last _))
    exact ⟨u, s, termSubstNumVec_const hu htag (Fin.init xs), hs,
      substVarTermExplicit_const hu htag⟩

/-- `TermSubstNumVec xs` preserves the constant `0` term code `Nat.pair 1 0`. -/
theorem termSubstNumVec_zero_code {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ} (xs : Fin k → M) :
    TermSubstNumVec xs (Nat.pair 1 0 : M) (Nat.pair 1 0 : M) :=
  termSubstNumVec_const (by simpa using pairFormula_natCast_M (M := M) 1 0) (Or.inl rfl) xs

/-- `TermSubstNumVec xs` preserves the constant `1` term code `Nat.pair 2 0`. -/
theorem termSubstNumVec_one_code {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ} (xs : Fin k → M) :
    TermSubstNumVec xs (Nat.pair 2 0 : M) (Nat.pair 2 0 : M) :=
  termSubstNumVec_const (by simpa using pairFormula_tag2_natCast_M (M := M) 0)
    (Or.inr (Or.inl rfl)) xs

private lemma termSubstNumVec_var_aux {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] :
    ∀ {k : ℕ} (xs : Fin k → M) (m : ℕ),
      (∀ (hm : m < k) (s : M),
        numeralCodeFormula.Realize Empty.elim ![xs ⟨m, hm⟩, s] →
        TermSubstNumVec xs (Nat.pair 0 m : M) s) ∧
      (k ≤ m → TermSubstNumVec xs (Nat.pair 0 m : M) (Nat.pair 0 (m - k) : M))
  | 0, _, m => ⟨fun hm ↦ absurd hm (Nat.not_lt_zero m), fun _ ↦ by simp⟩
  | k + 1, xs, m => by
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    obtain ⟨ih_lt, ih_ge⟩ := termSubstNumVec_var_aux (Fin.init xs) m
    refine ⟨fun hm s hs ↦ ?_, fun hm ↦ ?_⟩
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
      · have hx : (Fin.init xs) ⟨m, hlt⟩ = xs ⟨m, hm⟩ := by simp [Fin.init]
        have hs' : numeralCodeFormula.Realize Empty.elim ![(Fin.init xs) ⟨m, hlt⟩, s] := hx ▸ hs
        obtain ⟨sL, hsL, _⟩ :=
          existsUnique_numeralCodeFormula_of_models_peanoTheory (xs (Fin.last k))
        exact ⟨s, sL, ih_lt hlt s hs', hsL, substVarTermExplicit_of_numeralCode hs⟩
      · have h0 : TermSubstNumVec (Fin.init xs) (Nat.pair 0 m : M) (Nat.pair 0 0 : M) := by
          simpa using ih_ge le_rfl
        have hp0 : pairFormula.Realize Empty.elim ![(0 : M), 0, (Nat.pair 0 0 : M)] := by
          simpa using pairFormula_natCast_M (M := M) 0 0
        have hlast : xs ⟨m, hm⟩ = xs (Fin.last m) := congrArg xs (Fin.ext rfl)
        exact ⟨(Nat.pair 0 0 : M), s, h0, hlast ▸ hs, substVarTermExplicit_var_eq hp0⟩
    · have h0 : TermSubstNumVec (Fin.init xs) (Nat.pair 0 m : M) (Nat.pair 0 (m - k) : M) :=
        ih_ge (Nat.le_of_succ_le hm)
      obtain ⟨sL, hsL, _⟩ :=
        existsUnique_numeralCodeFormula_of_models_peanoTheory (xs (Fin.last k))
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      have hp1 : pairFormula.Realize Empty.elim
          ![(0 : M), ((m - (k + 1) : ℕ) : M) + 1, (Nat.pair 0 (m - k) : M)] := by
        rw [hsub]; simpa using pairFormula_natCast_M (M := M) 0 ((m - (k + 1)) + 1)
      have hp2 : pairFormula.Realize Empty.elim
          ![(0 : M), ((m - (k + 1) : ℕ) : M), (Nat.pair 0 (m - (k + 1)) : M)] := by
        simpa using pairFormula_natCast_M (M := M) 0 (m - (k + 1))
      have hpos : (0 : M) < ((m - (k + 1) : ℕ) : M) + 1 :=
        add_pos_of_nonneg_of_pos zero_le zero_lt_one
      exact ⟨(Nat.pair 0 (m - k) : M), sL, h0, hsL, substVarTermExplicit_var_gt hp1 hpos hp2⟩

/-- `TermSubstNumVec xs` evaluates any standard bound variable `&i` (`i : Fin k`) to the numeral
code of `xs i`. -/
theorem termSubstNumVec_var {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ} (xs : Fin k → M) (i : Fin k) {s : M}
    (hs : numeralCodeFormula.Realize Empty.elim ![xs i, s]) :
    TermSubstNumVec xs (encodeTerm (&i : Language.arithmetic.Term (Empty ⊕ Fin k)) : M) s :=
  (termSubstNumVec_var_aux xs i.val).1 i.isLt s hs

/-- `TermSubstNumVec xs` commutes with binary term constructors (`+` with tag `3`, `*` with
tag `4`). -/
theorem termSubstNumVec_bin {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {tag pay a₁ a₂ b₁ b₂ p₂ a b : M}
    (htag : tag = 1 + 1 + 1 ∨ tag = 1 + 1 + 1 + 1)
    (hpa : pairFormula.Realize Empty.elim ![a₁, a₂, pay])
    (ha : pairFormula.Realize Empty.elim ![tag, pay, a])
    (hpb : pairFormula.Realize Empty.elim ![b₁, b₂, p₂])
    (hb : pairFormula.Realize Empty.elim ![tag, p₂, b]) :
    ∀ {k : ℕ} {xs : Fin k → M},
      TermSubstNumVec xs a₁ b₁ → TermSubstNumVec xs a₂ b₂ → TermSubstNumVec xs a b
  | 0, _, h1, h2 => by
    subst h1; subst h2
    rw [uniq_eq_M (existsUnique_pairFormula_of_models_peanoTheory _ _) hpb hpa] at hb
    exact uniq_eq_M (existsUnique_pairFormula_of_models_peanoTheory tag pay) hb ha
  | _ + 1, xs, ⟨a₁', s₁, h1a, hs₁, h1b⟩, ⟨a₂', s₂, h2a, hs₂, h2b⟩ => by
    have hs_eq :=
      uniq_eq_M (existsUnique_numeralCodeFormula_of_models_peanoTheory (xs (Fin.last _))) hs₂ hs₁
    subst hs_eq
    obtain ⟨p', hp', _⟩ := existsUnique_pairFormula_of_models_peanoTheory a₁' a₂'
    obtain ⟨a', ha', _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag p'
    exact ⟨a', s₂, termSubstNumVec_bin htag hpa ha hp' ha' h1a h2a, hs₁,
      substVarTermExplicit_bin htag hp' ha' h1b h2b hpb hb⟩

/-- `TermSubstNumVec xs` commutes with standard addition terms `t₁ + t₂`. -/
theorem termSubstNumVec_bin_std_add {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n k : ℕ} {xs : Fin k → M}
    {t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)} {b₁ b₂ p₂ b : M}
    (h1 : TermSubstNumVec xs (encodeTerm t₁ : M) b₁)
    (h2 : TermSubstNumVec xs (encodeTerm t₂ : M) b₂)
    (hpb : pairFormula.Realize Empty.elim ![b₁, b₂, p₂])
    (hb : pairFormula.Realize Empty.elim ![1 + 1 + 1, p₂, b]) :
    TermSubstNumVec xs (encodeTerm (t₁ + t₂) : M) b :=
  termSubstNumVec_bin (Or.inl rfl) (pairFormula_natCast_M _ _)
    (pairFormula_tag3_natCast_M _) hpb hb h1 h2

/-- `TermSubstNumVec xs` commutes with standard multiplication terms `t₁ * t₂`. -/
theorem termSubstNumVec_bin_std_mul {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n k : ℕ} {xs : Fin k → M}
    {t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)} {b₁ b₂ p₂ b : M}
    (h1 : TermSubstNumVec xs (encodeTerm t₁ : M) b₁)
    (h2 : TermSubstNumVec xs (encodeTerm t₂ : M) b₂)
    (hpb : pairFormula.Realize Empty.elim ![b₁, b₂, p₂])
    (hb : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, p₂, b]) :
    TermSubstNumVec xs (encodeTerm (t₁ * t₂) : M) b :=
  termSubstNumVec_bin (Or.inr rfl) (pairFormula_natCast_M _ _)
    (pairFormula_tag4_natCast_M _) hpb hb h1 h2

/-- `SubstNumVec xs` leaves `botCode = 0` unchanged. -/
theorem substNumVec_bot {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] :
    ∀ {k : ℕ} (xs : Fin k → M), SubstNumVec xs 0 0
  | 0, _ => rfl
  | _ + 1, xs => ⟨0, substNumVec_bot (Fin.init xs), substNumVarFormula_bot 0 (xs (Fin.last _))⟩

/-- `SubstNumVec xs` commutes with atomic formulas (`tag = 1` for `=`, `tag = 2` for `≤`). -/
theorem substNumVec_atom {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {tag pay a₁ a₂ b₁ b₂ p₂ a b : M}
    (htag : tag = 1 ∨ tag = 1 + 1)
    (hpa : pairFormula.Realize Empty.elim ![a₁, a₂, pay])
    (ha : pairFormula.Realize Empty.elim ![tag, pay, a])
    (hpb : pairFormula.Realize Empty.elim ![b₁, b₂, p₂])
    (hb : pairFormula.Realize Empty.elim ![tag, p₂, b]) :
    ∀ {k : ℕ} {xs : Fin k → M},
      TermSubstNumVec xs a₁ b₁ → TermSubstNumVec xs a₂ b₂ → SubstNumVec xs a b
  | 0, _, h1, h2 => by
    subst h1; subst h2
    rw [uniq_eq_M (existsUnique_pairFormula_of_models_peanoTheory _ _) hpb hpa] at hb
    exact uniq_eq_M (existsUnique_pairFormula_of_models_peanoTheory tag pay) hb ha
  | _ + 1, xs, ⟨a₁', s₁, h1a, hs₁, h1b⟩, ⟨a₂', s₂, h2a, hs₂, h2b⟩ => by
    have hs_eq :=
      uniq_eq_M (existsUnique_numeralCodeFormula_of_models_peanoTheory (xs (Fin.last _))) hs₂ hs₁
    subst hs_eq
    obtain ⟨p', hp', _⟩ := existsUnique_pairFormula_of_models_peanoTheory a₁' a₂'
    obtain ⟨a', ha', _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag p'
    exact ⟨a', substNumVec_atom htag hpa ha hp' ha' h1a h2a,
      substNumVarFormula_atom hs₁ htag hp' ha' h1b h2b hpb hb⟩

/-- `SubstNumVec xs` commutes with standard equality formulas `t₁ =' t₂`. -/
theorem substNumVec_equal_std {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n k : ℕ} {xs : Fin k → M}
    {t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)} {b₁ b₂ p₂ b : M}
    (h1 : TermSubstNumVec xs (encodeTerm t₁ : M) b₁)
    (h2 : TermSubstNumVec xs (encodeTerm t₂ : M) b₂)
    (hpb : pairFormula.Realize Empty.elim ![b₁, b₂, p₂])
    (hb : pairFormula.Realize Empty.elim ![1, p₂, b]) :
    SubstNumVec xs (encodeBoundedFormula (t₁ =' t₂) : M) b :=
  substNumVec_atom (Or.inl rfl) (pairFormula_natCast_M (encodeTerm t₁) (encodeTerm t₂))
    (by simpa using pairFormula_natCast_M (M := M) 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)))
    hpb hb h1 h2

/-- `SubstNumVec xs` commutes with standard inequality formulas `t₁.le t₂`. -/
theorem substNumVec_le_std {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n k : ℕ} {xs : Fin k → M}
    {t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)} {b₁ b₂ p₂ b : M}
    (h1 : TermSubstNumVec xs (encodeTerm t₁ : M) b₁)
    (h2 : TermSubstNumVec xs (encodeTerm t₂ : M) b₂)
    (hpb : pairFormula.Realize Empty.elim ![b₁, b₂, p₂])
    (hb : pairFormula.Realize Empty.elim ![1 + 1, p₂, b]) :
    SubstNumVec xs (encodeBoundedFormula (t₁.le t₂) : M) b :=
  substNumVec_atom (Or.inr rfl) (pairFormula_natCast_M (encodeTerm t₁) (encodeTerm t₂))
    (pairFormula_tag2_natCast_M (Nat.pair (encodeTerm t₁) (encodeTerm t₂))) hpb hb h1 h2

/-- `SubstNumVec xs` commutes with `impCodeFormula`. -/
theorem substNumVec_imp {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a₁ a₂ b₁ b₂ a b : M}
    (ha : impCodeFormula.Realize Empty.elim ![a₁, a₂, a])
    (hb : impCodeFormula.Realize Empty.elim ![b₁, b₂, b]) :
    ∀ {k : ℕ} {xs : Fin k → M},
      SubstNumVec xs a₁ b₁ → SubstNumVec xs a₂ b₂ → SubstNumVec xs a b
  | 0, _, h1, h2 => by
    subst h1; subst h2
    exact uniq_eq_M (existsUnique_impCodeFormula_of_models_peanoTheory _ _) hb ha
  | _ + 1, _, ⟨a₁', h1a, h1b⟩, ⟨a₂', h2a, h2b⟩ => by
    obtain ⟨a', ha', _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a₁' a₂'
    exact ⟨a', substNumVec_imp ha ha' h1a h2a, substNumVarFormula_imp ha' h1b h2b hb⟩

/-- `SubstNumVec xs` commutes with standard implication formulas `φ ⟹ ψ`. -/
theorem substNumVec_imp_std {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n k : ℕ} {xs : Fin k → M}
    {φ ψ : Language.arithmetic.BoundedFormula Empty n} {b₁ b₂ b : M}
    (h1 : SubstNumVec xs (encodeBoundedFormula φ : M) b₁)
    (h2 : SubstNumVec xs (encodeBoundedFormula ψ : M) b₂)
    (hb : impCodeFormula.Realize Empty.elim ![b₁, b₂, b]) :
    SubstNumVec xs (encodeBoundedFormula (φ ⟹ ψ) : M) b :=
  substNumVec_imp
    (by simpa [impCode_encodeBoundedFormula] using
      impCodeFormula_natCast_M (M := M) (encodeBoundedFormula φ) (encodeBoundedFormula ψ))
    hb h1 h2

/-- `SubstNumVec xs` commutes with `negCodeFormula`. -/
theorem substNumVec_neg {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a₁ b₁ a b : M}
    (ha : negCodeFormula.Realize Empty.elim ![a₁, a])
    (hb : negCodeFormula.Realize Empty.elim ![b₁, b]) {k : ℕ} {xs : Fin k → M}
    (h1 : SubstNumVec xs a₁ b₁) : SubstNumVec xs a b :=
  substNumVec_imp (negCodeFormula_iff_imp_bot_M.mp ha) (negCodeFormula_iff_imp_bot_M.mp hb)
    h1 (substNumVec_bot xs)

/-- `SubstNumVec xs` commutes with standard negation formulas `∼φ`. -/
theorem substNumVec_neg_std {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n k : ℕ} {xs : Fin k → M}
    {φ : Language.arithmetic.BoundedFormula Empty n} {b₁ b : M}
    (h1 : SubstNumVec xs (encodeBoundedFormula φ : M) b₁)
    (hb : negCodeFormula.Realize Empty.elim ![b₁, b]) :
    SubstNumVec xs (encodeBoundedFormula (∼φ) : M) b :=
  substNumVec_neg
    (by simpa [negCode_encodeBoundedFormula] using
      negCodeFormula_natCast_M (M := M) (encodeBoundedFormula φ)) hb h1

/-- `SubstNumVec xs` commutes with universal quantification (`allCode`, tag `4`). -/
theorem substNumVec_all {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a₁ b₁ a b : M}
    (ha : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a₁, a])
    (hb : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, b₁, b]) :
    ∀ {k : ℕ} {xs : Fin k → M}, SubstNumVec xs a₁ b₁ → SubstNumVec xs a b
  | 0, _, h1 => by
    subst h1
    exact uniq_eq_M (existsUnique_pairFormula_of_models_peanoTheory (1 + 1 + 1 + 1) _) hb ha
  | _ + 1, _, ⟨a₁', h1a, h1b⟩ => by
    obtain ⟨a', ha', _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 + 1 + 1 + 1) a₁'
    exact ⟨a', substNumVec_all ha ha' h1a, substNumVarFormula_all ha' h1b hb⟩

/-- `SubstNumVec xs` commutes with standard universal formulas `∀' φ`. -/
theorem substNumVec_all_std {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n k : ℕ} {xs : Fin k → M}
    {φ : Language.arithmetic.BoundedFormula Empty (n + 1)} {b₁ b : M}
    (h1 : SubstNumVec xs (encodeBoundedFormula φ : M) b₁)
    (hb : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, b₁, b]) :
    SubstNumVec xs (encodeBoundedFormula (∀' φ) : M) b :=
  substNumVec_all (pairFormula_tag4_natCast_M (encodeBoundedFormula φ)) hb h1

/-- Every closed substituted standard term code satisfies `isTermCodeFormula(0, r)`. -/
theorem termSubstNumVec_isTermCode0 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ} (xs : Fin k → M)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) {r : M}
    (hr : TermSubstNumVec xs (encodeTerm t : M) r) :
    isTermCodeFormula.Realize Empty.elim ![0, r] := by
  induction t generalizing r with
  | var x =>
    rcases x with e | i; · exact e.elim
    obtain ⟨s, hs, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs i)
    have heq := uniq_eq_M (existsUnique_termSubstNumVec xs _) hr (termSubstNumVec_var xs i hs)
    subst heq; exact isTermCodeFormula_of_numeralCode (0 : M) hs
  | func f as ih =>
    rcases f with f | f; swap; · exact f.elim
    cases f with
    | zero =>
      have heq := uniq_eq_M (existsUnique_termSubstNumVec xs _) hr (termSubstNumVec_zero_code xs)
      subst heq
      exact isTermCodeFormula_const (Or.inl (by simpa using pairFormula_natCast_M (M := M) 1 0))
    | one =>
      have heq := uniq_eq_M (existsUnique_termSubstNumVec xs _) hr (termSubstNumVec_one_code xs)
      subst heq
      exact isTermCodeFormula_const (Or.inr (by simpa using pairFormula_tag2_natCast_M (M := M) 0))
    | add =>
      obtain ⟨r₀, hr₀, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm (as 0) : M)
      obtain ⟨r₁, hr₁, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm (as 1) : M)
      obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory r₀ r₁
      obtain ⟨r', hr', _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p
      have heq := uniq_eq_M (existsUnique_termSubstNumVec xs _) hr
        (termSubstNumVec_bin_std_add (t₁ := as 0) (t₂ := as 1) hr₀ hr₁ hp hr')
      subst heq; exact isTermCodeFormula_bin (Or.inl rfl) (ih 0 hr₀) (ih 1 hr₁) hp hr'
    | mul =>
      obtain ⟨r₀, hr₀, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm (as 0) : M)
      obtain ⟨r₁, hr₁, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm (as 1) : M)
      obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory r₀ r₁
      obtain ⟨r', hr', _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) p
      have heq := uniq_eq_M (existsUnique_termSubstNumVec xs _) hr
        (termSubstNumVec_bin_std_mul (t₁ := as 0) (t₂ := as 1) hr₀ hr₁ hp hr')
      subst heq; exact isTermCodeFormula_bin (Or.inr rfl) (ih 0 hr₀) (ih 1 hr₁) hp hr'

end SubstNumVec

/-! ### 3. Bound-Variable Lifting, Substitution Commutation, and Instantiation -/

section BoundSubstComm

/-- Inserts an unused bound variable at slot `k` into a `(k + 1)`-ary formula, shifting slot `k` to
`k + 1`. -/
def liftMidFormula {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    Language.arithmetic.BoundedFormula Empty (k + 2) :=
  φ.substBound (Fin.snoc (fun i : Fin k ↦ &i.castSucc.castSucc) (&(Fin.last (k + 1))))

/-- Definitional equation unfolding `liftMidFormula`. -/
theorem liftMidFormula_def {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    liftMidFormula φ =
      φ.substBound (Fin.snoc (fun i : Fin k ↦ &i.castSucc.castSucc) (&(Fin.last (k + 1)))) := rfl

/-- Realization of `liftMidFormula` ignores the middle variable `u`. -/
@[simp, grind =]
theorem realize_liftMidFormula {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1))
    (xs : Fin k → M) (u y : M) :
    (liftMidFormula φ).Realize Empty.elim (Fin.snoc (Fin.snoc xs u) y) ↔
      φ.Realize Empty.elim (Fin.snoc xs y) := by
  rw [liftMidFormula, realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ ?_))
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma encodeTerm_castSucc_M {n : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin n)) :
    encodeTerm (t.relabel (Sum.map id Fin.castSucc)) = encodeTerm t := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rfl
  | func f ts ih =>
    rcases f with f | f; swap; · exact f.elim
    cases f with
    | zero | one => rfl
    | add => exact congrArg (Nat.pair 3) (congrArg₂ Nat.pair (ih 0) (ih 1))
    | mul => exact congrArg (Nat.pair 4) (congrArg₂ Nat.pair (ih 0) (ih 1))

/-- `TermSubstNumVec` transfer across term variable substitutions. -/
theorem termSubstNumVec_subst_of_vars {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n₁ n₂ k₁ k₂ : ℕ}
    (xs₁ : Fin k₁ → M) (xs₂ : Fin k₂ → M)
    (σ : Fin n₁ → Language.arithmetic.Term (Empty ⊕ Fin n₂))
    (hvar : ∀ (i : Fin n₁) {r : M},
      TermSubstNumVec xs₁ (encodeTerm (&i : Language.arithmetic.Term (Empty ⊕ Fin n₁)) : M) r →
      TermSubstNumVec xs₂ (encodeTerm (σ i) : M) r)
    (t : Language.arithmetic.Term (Empty ⊕ Fin n₁)) {r : M}
    (hr : TermSubstNumVec xs₁ (encodeTerm t : M) r) :
    TermSubstNumVec xs₂ (encodeTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) : M) r := by
  induction t generalizing r with
  | var x =>
    rcases x with e | i; · exact e.elim
    exact hvar i hr
  | func f ts ih =>
    rcases f with f | f; swap; · exact f.elim
    cases f with
    | zero =>
      change TermSubstNumVec xs₁ (Nat.pair 1 0 : M) r at hr
      have heq := uniq_eq_M (existsUnique_termSubstNumVec xs₁ _) hr (termSubstNumVec_zero_code xs₁)
      subst heq; exact termSubstNumVec_zero_code xs₂
    | one =>
      change TermSubstNumVec xs₁ (Nat.pair 2 0 : M) r at hr
      have heq := uniq_eq_M (existsUnique_termSubstNumVec xs₁ _) hr (termSubstNumVec_one_code xs₁)
      subst heq; exact termSubstNumVec_one_code xs₂
    | add =>
      have hcode : encodeTerm (Term.func (.inl .add) ts) = encodeTerm (ts 0 + ts 1) := rfl
      rw [hcode] at hr
      obtain ⟨b₁, hb₁, _⟩ := existsUnique_termSubstNumVec xs₁ (encodeTerm (ts 0) : M)
      obtain ⟨b₂, hb₂, _⟩ := existsUnique_termSubstNumVec xs₁ (encodeTerm (ts 1) : M)
      obtain ⟨p₂, hpb, _⟩ := existsUnique_pairFormula_of_models_peanoTheory b₁ b₂
      obtain ⟨b, hb, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p₂
      have heq := uniq_eq_M (existsUnique_termSubstNumVec xs₁ _) hr
        (termSubstNumVec_bin_std_add hb₁ hb₂ hpb hb)
      subst heq
      exact termSubstNumVec_bin_std_add (ih 0 hb₁) (ih 1 hb₂) hpb hb
    | mul =>
      have hcode : encodeTerm (Term.func (.inl .mul) ts) = encodeTerm (ts 0 * ts 1) := rfl
      rw [hcode] at hr
      obtain ⟨b₁, hb₁, _⟩ := existsUnique_termSubstNumVec xs₁ (encodeTerm (ts 0) : M)
      obtain ⟨b₂, hb₂, _⟩ := existsUnique_termSubstNumVec xs₁ (encodeTerm (ts 1) : M)
      obtain ⟨p₂, hpb, _⟩ := existsUnique_pairFormula_of_models_peanoTheory b₁ b₂
      obtain ⟨b, hb, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) p₂
      have heq := uniq_eq_M (existsUnique_termSubstNumVec xs₁ _) hr
        (termSubstNumVec_bin_std_mul hb₁ hb₂ hpb hb)
      subst heq
      exact termSubstNumVec_bin_std_mul (ih 0 hb₁) (ih 1 hb₂) hpb hb

/-- `TermSubstNumVec` invariance under `Fin.snoc` when relabelling a term by `Fin.castSucc`. -/
theorem termSubstNumVec_relabel_castSucc {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ} (xs : Fin k → M) (u : M)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) {r : M}
    (hr : TermSubstNumVec xs (encodeTerm t : M) r) :
    TermSubstNumVec (Fin.snoc xs u)
      (encodeTerm (t.relabel (Sum.map id Fin.castSucc)) : M) r := by
  have hrel_eq : t.relabel (Sum.map id Fin.castSucc) =
      t.subst (Sum.elim (Term.var ∘ Sum.inl) (fun i : Fin k ↦ &i.castSucc)) := by
    clear hr
    induction t with
    | var x =>
      rcases x with e | i
      · exact e.elim
      · rfl
    | func f ts ih =>
      simp only [Term.relabel, Term.subst]
      congr 1; funext i; exact ih i
  rw [hrel_eq]
  refine termSubstNumVec_subst_of_vars xs (Fin.snoc xs u) (fun i ↦ &i.castSucc) ?_ t hr
  intro i v hv
  obtain ⟨si, hsi, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs i)
  have hv_eq : v = si := uniq_eq_M (existsUnique_termSubstNumVec xs _) hv
    (termSubstNumVec_var xs i hsi)
  rw [hv_eq]
  have hxsi : Fin.snoc (α := fun _ ↦ M) xs u i.castSucc = xs i := by simp
  exact termSubstNumVec_var (Fin.snoc xs u) i.castSucc (hxsi ▸ hsi)

/-- `SubstNumVec` transfer across bounded-formula variable substitutions. -/
theorem substNumVec_substBound_of_vars {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k₁ k₂ : ℕ}
    (xs₁ : Fin k₁ → M) (xs₂ : Fin k₂ → M) :
    ∀ {n₁ n₂ : ℕ}, k₁ ≤ n₁ → k₂ ≤ n₂ → n₁ - k₁ = n₂ - k₂ →
      ∀ (φ : Language.arithmetic.BoundedFormula Empty n₁)
      (σ : Fin n₁ → Language.arithmetic.Term (Empty ⊕ Fin n₂)),
      (∀ (i : Fin n₁) {r : M},
        TermSubstNumVec xs₁ (encodeTerm (&i : Language.arithmetic.Term (Empty ⊕ Fin n₁)) : M) r →
        TermSubstNumVec xs₂ (encodeTerm (σ i) : M) r) →
      ∀ {b : M}, SubstNumVec xs₁ (encodeBoundedFormula φ : M) b →
        SubstNumVec xs₂ (encodeBoundedFormula (φ.substBound σ) : M) b := by
  intro n₁ n₂ hk₁ hk₂ hdiff φ
  induction φ generalizing n₂ with
  | @falsum n₁ =>
    intro σ _ b hb
    have h0a : encodeBoundedFormula (falsum : Language.arithmetic.BoundedFormula Empty n₁) = 0 :=
      encodeBoundedFormula_bot
    have h0b : encodeBoundedFormula
        ((falsum : Language.arithmetic.BoundedFormula Empty n₁).substBound σ) = 0 :=
      encodeBoundedFormula_bot
    rw [h0a, Nat.cast_zero] at hb
    have heq := uniq_eq_M (existsUnique_substNumVec xs₁ 0) hb (substNumVec_bot xs₁)
    subst heq; rw [h0b, Nat.cast_zero]; exact substNumVec_bot xs₂
  | equal t₁ t₂ =>
    intro σ hvar b hb
    have hcode : encodeBoundedFormula (equal t₁ t₂) = encodeBoundedFormula (t₁ =' t₂) := rfl
    rw [hcode] at hb
    obtain ⟨b₁, hb₁, _⟩ := existsUnique_termSubstNumVec xs₁ (encodeTerm t₁ : M)
    obtain ⟨b₂, hb₂, _⟩ := existsUnique_termSubstNumVec xs₁ (encodeTerm t₂ : M)
    obtain ⟨p₂, hpb, _⟩ := existsUnique_pairFormula_of_models_peanoTheory b₁ b₂
    obtain ⟨b₀, hb₀, _⟩ := existsUnique_pairFormula_of_models_peanoTheory 1 p₂
    have heq := uniq_eq_M (existsUnique_substNumVec xs₁ _) hb
      (substNumVec_equal_std hb₁ hb₂ hpb hb₀)
    subst heq
    exact substNumVec_equal_std
      (termSubstNumVec_subst_of_vars xs₁ xs₂ σ hvar t₁ hb₁)
      (termSubstNumVec_subst_of_vars xs₁ xs₂ σ hvar t₂ hb₂) hpb hb₀
  | rel R ts =>
    rcases R with r | r; · exact r.elim
    cases r
    intro σ hvar b hb
    have hcode : encodeBoundedFormula (rel (.inr .le) ts) =
        encodeBoundedFormula ((ts 0).le (ts 1)) := rfl
    rw [hcode] at hb
    obtain ⟨b₁, hb₁, _⟩ := existsUnique_termSubstNumVec xs₁ (encodeTerm (ts 0) : M)
    obtain ⟨b₂, hb₂, _⟩ := existsUnique_termSubstNumVec xs₁ (encodeTerm (ts 1) : M)
    obtain ⟨p₂, hpb, _⟩ := existsUnique_pairFormula_of_models_peanoTheory b₁ b₂
    obtain ⟨b₀, hb₀, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 + 1) p₂
    have heq := uniq_eq_M (existsUnique_substNumVec xs₁ _) hb
      (substNumVec_le_std hb₁ hb₂ hpb hb₀)
    subst heq
    exact substNumVec_le_std
      (termSubstNumVec_subst_of_vars xs₁ xs₂ σ hvar (ts 0) hb₁)
      (termSubstNumVec_subst_of_vars xs₁ xs₂ σ hvar (ts 1) hb₂) hpb hb₀
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro σ hvar b hb
    obtain ⟨b₁, hb₁, _⟩ := existsUnique_substNumVec xs₁ (encodeBoundedFormula φ₁ : M)
    obtain ⟨b₂, hb₂, _⟩ := existsUnique_substNumVec xs₁ (encodeBoundedFormula φ₂ : M)
    obtain ⟨b₀, hb₀, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b₁ b₂
    have heq := uniq_eq_M (existsUnique_substNumVec xs₁ _) hb
      (substNumVec_imp_std hb₁ hb₂ hb₀)
    subst heq
    exact substNumVec_imp_std
      (ih₁ hk₁ hk₂ hdiff σ hvar hb₁) (ih₂ hk₁ hk₂ hdiff σ hvar hb₂) hb₀
  | @all n₁ φ ih =>
    intro σ hvar b hb
    obtain ⟨b₁, hb₁, _⟩ := existsUnique_substNumVec xs₁ (encodeBoundedFormula φ : M)
    obtain ⟨b₀, hb₀, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 + 1 + 1 + 1) b₁
    have heq := uniq_eq_M (existsUnique_substNumVec xs₁ _) hb (substNumVec_all_std hb₁ hb₀)
    subst heq
    let σ' : Fin (n₁ + 1) → Language.arithmetic.Term (Empty ⊕ Fin (n₂ + 1)) :=
      Fin.snoc (fun i : Fin n₁ ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last n₂))
    refine substNumVec_all_std
      (ih (by omega) (by omega) (by omega) σ' (fun i {r} ↦ ?_) hb₁) hb₀
    refine Fin.lastCases (fun hr ↦ ?_) (fun j hr ↦ ?_) i
    · simp only [σ', Fin.snoc_last]
      change TermSubstNumVec xs₁ (Nat.pair 0 n₁ : M) r at hr
      have heq1 := uniq_eq_M (existsUnique_termSubstNumVec xs₁ _) hr
        ((termSubstNumVec_var_aux xs₁ n₁).2 hk₁)
      subst heq1
      change TermSubstNumVec xs₂ (Nat.pair 0 n₂ : M) (Nat.pair 0 (n₁ - k₁) : M)
      simpa [hdiff] using (termSubstNumVec_var_aux xs₂ n₂).2 hk₂
    · simp only [σ', Fin.snoc_castSucc, encodeTerm_castSucc_M]
      exact hvar j hr

/-- `SubstNumVec` commutes with `substLastZero`. -/
theorem substNumVec_substLastZero {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ} (xs : Fin k → M)
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) {b : M}
    (hb : SubstNumVec (Fin.snoc xs 0) (encodeBoundedFormula φ : M) b) :
    SubstNumVec xs (encodeBoundedFormula (substLastZero φ) : M) b := by
  rw [substLastZero_def]
  refine substNumVec_substBound_of_vars (Fin.snoc xs 0) xs le_rfl le_rfl (by omega) φ _
    (fun i {r} ↦ ?_) hb
  refine Fin.lastCases (fun hr ↦ ?_) (fun j hr ↦ ?_) i
  · simp only [Fin.snoc_last]
    have hlast0 : Fin.snoc (α := fun _ ↦ M) xs 0 (Fin.last k) = 0 := by simp
    have hs0 : numeralCodeFormula.Realize Empty.elim
        ![Fin.snoc (α := fun _ ↦ M) xs 0 (Fin.last k), (Nat.pair 1 0 : M)] := by
      rw [hlast0]; exact realize_numeralCodeFormula_zero (M := M)
    have heq := uniq_eq_M (existsUnique_termSubstNumVec (Fin.snoc xs 0) _) hr
      (termSubstNumVec_var (Fin.snoc xs 0) (Fin.last k) hs0)
    subst heq
    exact termSubstNumVec_zero_code xs
  · simp only [Fin.snoc_castSucc]
    obtain ⟨s, hs, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs j)
    have hxs : Fin.snoc (α := fun _ ↦ M) xs 0 j.castSucc = xs j := by simp
    have heq : r = s := uniq_eq_M (existsUnique_termSubstNumVec (Fin.snoc xs 0) _) hr
      (termSubstNumVec_var (Fin.snoc xs 0) j.castSucc (hxs ▸ hs))
    rw [heq]
    exact termSubstNumVec_var xs j hs

/-- `SubstNumVec` commutes with `substLastSucc`. -/
theorem substNumVec_substLastSucc {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ} (xs : Fin k → M) (u : M)
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) {b : M}
    (hb : SubstNumVec (Fin.snoc xs (u + 1)) (encodeBoundedFormula φ : M) b) :
    SubstNumVec (Fin.snoc xs u) (encodeBoundedFormula (substLastSucc φ) : M) b := by
  rw [substLastSucc_def]
  refine substNumVec_substBound_of_vars (Fin.snoc xs (u + 1)) (Fin.snoc xs u) le_rfl le_rfl
    (by omega) φ _ (fun i {r} ↦ ?_) hb
  refine Fin.lastCases (fun hr ↦ ?_) (fun j hr ↦ ?_) i
  · simp only [Fin.snoc_last]
    obtain ⟨su, hsu, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory u
    obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory su (Nat.pair 2 0 : M)
    obtain ⟨su1, hsu1, _⟩ :=
      existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p
    have hlast1 : Fin.snoc (α := fun _ ↦ M) xs (u + 1) (Fin.last k) = u + 1 := by simp
    have hlast0 : Fin.snoc (α := fun _ ↦ M) xs u (Fin.last k) = u := by simp
    have hnum1 : numeralCodeFormula.Realize Empty.elim
        ![Fin.snoc (α := fun _ ↦ M) xs (u + 1) (Fin.last k), su1] := by
      rw [hlast1]; exact realize_numeralCodeFormula_succ hsu hp hsu1
    have heq : r = su1 := uniq_eq_M (existsUnique_termSubstNumVec (Fin.snoc xs (u + 1)) _) hr
      (termSubstNumVec_var (Fin.snoc xs (u + 1)) (Fin.last k) hnum1)
    rw [heq]
    have hnum0 : numeralCodeFormula.Realize Empty.elim
        ![Fin.snoc (α := fun _ ↦ M) xs u (Fin.last k), su] := by
      rw [hlast0]; exact hsu
    have hvu : TermSubstNumVec (Fin.snoc xs u)
        (encodeTerm (&(Fin.last k) : Language.arithmetic.Term (Empty ⊕ Fin (k + 1))) : M) su :=
      termSubstNumVec_var (Fin.snoc xs u) (Fin.last k) hnum0
    exact termSubstNumVec_bin_std_add (t₁ := &(Fin.last k)) (t₂ := 1)
      hvu (termSubstNumVec_one_code (Fin.snoc xs u)) hp hsu1
  · simp only [Fin.snoc_castSucc]
    obtain ⟨s, hs, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs j)
    have hxs1 : Fin.snoc (α := fun _ ↦ M) xs (u + 1) j.castSucc = xs j := by simp
    have hxs0 : Fin.snoc (α := fun _ ↦ M) xs u j.castSucc = xs j := by simp
    have heq : r = s := uniq_eq_M (existsUnique_termSubstNumVec (Fin.snoc xs (u + 1)) _) hr
      (termSubstNumVec_var (Fin.snoc xs (u + 1)) j.castSucc (hxs1 ▸ hs))
    rw [heq]
    exact termSubstNumVec_var (Fin.snoc xs u) j.castSucc (hxs0 ▸ hs)

/-- Internalized provability of any `peanoTheory`-entailed sentence in any compatible
`M ⊨ peanoTheory`. -/
theorem realize_provFormula_of_peanoModels {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {σ : Language.arithmetic.Sentence}
    (h : peanoTheory ⊨ᵇ σ) :
    peanoPresentation.provFormula.Realize Empty.elim ![(encodeSentence σ : M)] :=
  (realize_substNumeral_iff _ _).mp
    ((peanoPresentation.models_provFormula_of_models h).realize_sentence M)

/-- Internalized numeral-vector instantiation of any universally quantified `peanoTheory` theorem
inside `peanoPresentation.provFormula`. -/
theorem realize_provFormula_of_models_substNumVec {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) (xs : Fin k → M) {b : M},
      peanoTheory ⊨ᵇ BoundedFormula.alls φ →
      SubstNumVec xs (encodeBoundedFormula φ : M) b →
      peanoPresentation.provFormula.Realize Empty.elim ![b]
  | 0, φ, _, _, hmod, hb => by
    subst hb
    exact realize_provFormula_of_peanoModels hmod
  | k + 1, φ, xs, b, hmod, ⟨a', ha', hsub⟩ => by
    obtain ⟨all_a', hall_a', _⟩ :=
      existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) a'
    have hprov_all : peanoPresentation.provFormula.Realize Empty.elim ![all_a'] :=
      realize_provFormula_of_models_substNumVec (∀' φ) (Fin.init xs)
        (by simpa [BoundedFormula.alls] using hmod)
        (substNumVec_all_std ha' hall_a')
    exact peanoPresentation.realize_provFormula_allInst_numeral hall_a' hsub hprov_all

end BoundSubstComm

end FirstOrder.Arithmetic
