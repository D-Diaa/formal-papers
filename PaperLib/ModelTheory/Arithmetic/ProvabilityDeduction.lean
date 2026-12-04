module

public import PaperLib.ModelTheory.Arithmetic.Provability

/-!
# Arithmetized Deduction Theorem and Consistency-Refutability Equivalence

This module proves the **Code-Level Internalized Deduction Theorem** inside arbitrary compatible
models `M ⊨ peanoTheory`: if `P + a` proves `x` in `M` (at any possibly nonstandard sentence code
`a : M`), then `P` proves `impCode(a, x)` in `M`. As corollaries, it establishes both the
parameterized consistency-vs-refutability equivalence
`M ⊨ Con(P + a) ↔ ¬ M ⊨ Prov_P(¬ a)` and the standard sentence form
`peanoTheory ⊨ᵇ Con(P + σ) ⇔ ∼Prov_P(⌈∼σ⌉)`, together with internalized numeral universal
instantiation `realize_provFormula_allInst_numeral`.

## Main declarations

- `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_provFormula_allInst_numeral`:
  internalized universal instantiation at arbitrary `n : M` in `M ⊨ peanoTheory`.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_provFormula_imp_of_prfAddCode`:
  Code-Level Internalized Deduction Theorem in `M ⊨ peanoTheory`.
- `ArithTheoryPresentation.realize_conAddCodeFormula_iff_not_provFormula_negCode`:
  code-level consistency-vs-refutability equivalence `Con(P + a) ↔ ¬ Prov_P(¬ a)`.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_conAddSentence_iff_not_provFormula_not`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.models_conAddSentence_iff_not_provFormula_not`:
  sentence-level consistency-vs-refutability equivalence in `peanoTheory`.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula
open PaperLib.FirstOrder.Language.Theory (HilbertProves hilbertProves_iff_models)

namespace ArithTheoryPresentation

/-! ### 5. Internalized Deduction Theorem -/

section InternalizedDeduction

/-- Arithmetized Hilbert proof formula `P.prfArityFormula` (`&0 = k, &1 = x, &2 = p`) at arbitrary
bound-variable arity `k : M`. -/
noncomputable def prfArityFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 3 :=
  bdExLe (&2) (bdExLe (&2)
    (pairFormula.substBound ![&3, &4, &2] ⊓
     ∃' (pairFormula.substBound ![&0, &1, &5] ⊓ betaFormula.substBound ![&4, &3, &5]) ⊓
     bdAllLe (&3) (∃' ∃' ∃'
       (pairFormula.substBound ![&7, &8, &6] ⊓ betaFormula.substBound ![&4, &5, &6] ⊓
        (prfStepWith P.axiomFormula).substBound ![&4, &5, &7, &8]))))

/-- Definitional equation unfolding `prfArityFormula`. -/
theorem prfArityFormula_def (P : ArithTheoryPresentation) :
    P.prfArityFormula =
      bdExLe (&2) (bdExLe (&2)
        (pairFormula.substBound ![&3, &4, &2] ⊓
         ∃' (pairFormula.substBound ![&0, &1, &5] ⊓ betaFormula.substBound ![&4, &3, &5]) ⊓
         bdAllLe (&3) (∃' ∃' ∃'
           (pairFormula.substBound ![&7, &8, &6] ⊓ betaFormula.substBound ![&4, &5, &6] ⊓
            (prfStepWith P.axiomFormula).substBound ![&4, &5, &7, &8])))) := rfl

/-- Arithmetized Hilbert provability formula `P.provArityFormula` (`&0 = k`, `&1 = x`) at arbitrary
bound-variable arity `k : M`. -/
noncomputable def provArityFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' P.prfArityFormula

/-- Definitional equation unfolding `provArityFormula`. -/
theorem provArityFormula_def (P : ArithTheoryPresentation) :
    P.provArityFormula = ∃' P.prfArityFormula := rfl

private lemma realize_prfArityFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (P : ArithTheoryPresentation) (k x p : M) :
    P.prfArityFormula.Realize Empty.elim ![k, x, p] ↔
      ∃ L ≤ p, ∃ c ≤ p,
        pairFormula.Realize Empty.elim ![L, c, p] ∧
        (∃ eL : M, pairFormula.Realize Empty.elim ![k, x, eL] ∧
          betaFormula.Realize Empty.elim ![c, L, eL]) ∧
        ∀ i ≤ L, ∃ e k' f : M,
          pairFormula.Realize Empty.elim ![k', f, e] ∧
          betaFormula.Realize Empty.elim ![c, i, e] ∧
          (prfStepWith P.axiomFormula).Realize Empty.elim ![c, i, k', f] := by
  simp only [prfArityFormula, realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_bdAllLe, realize_subst3_M, realize_subst4_M, realize_bvar_M,
    fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7, fin_snoc_8,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    and_assoc]
  rfl

private lemma realize_provArityFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (P : ArithTheoryPresentation) (k x : M) :
    P.provArityFormula.Realize Empty.elim ![k, x] ↔
      ∃ p : M, P.prfArityFormula.Realize Empty.elim ![k, x, p] := by
  simp only [provArityFormula, BoundedFormula.realize_ex, fin_snoc_2]

/-- Equivalence between `P.provArityFormula` at arity `0` and `P.provFormula` in every compatible
model `M`. -/
theorem realize_provArityFormula_zero_iff {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] (x : M) :
    P.provArityFormula.Realize Empty.elim ![0, x] ↔ P.provFormula.Realize Empty.elim ![x] := by
  rw [realize_provArityFormula_M, provFormula_def, BoundedFormula.realize_ex]
  refine exists_congr fun p ↦ ?_
  rw [fin_snoc_1, prfFormula_def, realize_prfFormulaOf_M, realize_prfArityFormula_M]

private lemma realize_provFormula_of_provArity_zero {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    {x : M} (h : P.provArityFormula.Realize Empty.elim ![0, x]) :
    P.provFormula.Realize Empty.elim ![x] :=
  (realize_provArityFormula_zero_iff x).mp h

private lemma realize_provArity_of_axiom {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {x : M} (hax : P.axiomFormula.Realize Empty.elim ![x]) :
    P.provArityFormula.Realize Empty.elim ![0, x] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨e, he, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) x
  obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory e
  obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) c
  refine (realize_provArityFormula_M P 0 x).mpr ⟨p, (realize_prfArityFormula_M P 0 x p).mpr
    ⟨0, (pairFormula_le_of_models_peanoTheory hp).1,
     c, (pairFormula_le_of_models_peanoTheory hp).2, hp, ⟨e, he, hc⟩, fun i hi ↦ ?_⟩⟩
  have hi0 : i = 0 := le_antisymm hi zero_le; subst hi0
  exact ⟨e, 0, x, he, hc, (realize_prfStepWith_M _ _ _ _ _).mpr (Or.inl ⟨rfl, hax⟩)⟩

private lemma realize_provArity_of_logicalAxiom {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k x : M} (hlog : logicalAxiomFormula.Realize Empty.elim ![k, x]) :
    P.provArityFormula.Realize Empty.elim ![k, x] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨e, he, _⟩ := existsUnique_pairFormula_of_models_peanoTheory k x
  obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory e
  obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) c
  refine (realize_provArityFormula_M P k x).mpr ⟨p, (realize_prfArityFormula_M P k x p).mpr
    ⟨0, (pairFormula_le_of_models_peanoTheory hp).1,
     c, (pairFormula_le_of_models_peanoTheory hp).2, hp, ⟨e, he, hc⟩, fun i hi ↦ ?_⟩⟩
  have hi0 : i = 0 := le_antisymm hi zero_le; subst hi0
  exact ⟨e, k, x, he, hc, (realize_prfStepWith_M _ _ _ _ _).mpr (Or.inr (Or.inl hlog))⟩

private lemma realize_provArity_of_coreLogic {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k x : M} (hcore : prfCoreLogicFormula.Realize Empty.elim ![k, x]) :
    P.provArityFormula.Realize Empty.elim ![k, x] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨e, he, _⟩ := existsUnique_pairFormula_of_models_peanoTheory k x
  obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory e
  obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) c
  refine (realize_provArityFormula_M P k x).mpr ⟨p, (realize_prfArityFormula_M P k x p).mpr
    ⟨0, (pairFormula_le_of_models_peanoTheory hp).1,
     c, (pairFormula_le_of_models_peanoTheory hp).2, hp, ⟨e, he, hc⟩, fun i hi ↦ ?_⟩⟩
  have hi0 : i = 0 := le_antisymm hi zero_le; subst hi0
  exact ⟨e, k, x, he, hc, (realize_prfStepWith_M _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl hcore)))⟩

/-- Internalized modus ponens for `P.provArityFormula` at arbitrary arity `k : M`. -/
theorem realize_provArity_mp {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k a b ab : M} (himp : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (h1 : P.provArityFormula.Realize Empty.elim ![k, ab])
    (h2 : P.provArityFormula.Realize Empty.elim ![k, a]) :
    P.provArityFormula.Realize Empty.elim ![k, b] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨p₁, hp₁⟩ := (realize_provArityFormula_M P k ab).mp h1
  obtain ⟨p₂, hp₂⟩ := (realize_provArityFormula_M P k a).mp h2
  obtain ⟨L₁, _, c₁, _, _, ⟨eL₁, hk₁, hβL₁⟩, hsteps₁⟩ :=
    (realize_prfArityFormula_M P k ab p₁).mp hp₁
  obtain ⟨L₂, _, c₂, _, _, ⟨eL₂, hk₂, hβL₂⟩, hsteps₂⟩ :=
    (realize_prfArityFormula_M P k a p₂).mp hp₂
  let N₁ : M := L₁ + 1
  let N₂ : M := N₁ + L₂ + 1
  obtain ⟨eB, heB, _⟩ := existsUnique_pairFormula_of_models_peanoTheory k b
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
      realize_bdAllLe, BoundedFormula.realize_all, realize_subst3_M, Term.realize_le,
      realize_add, realize_one, realize_bvar_M, fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]
    rfl
  have hbase : φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] 0) := (hφ 0).mpr fun _ ↦ by
    obtain ⟨v₀, hv₀, _⟩ := existsUnique_betaFormula_of_models_peanoTheory c₂ 0
    obtain ⟨d, hd_pres, hd_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c₁ N₁ v₀
    refine ⟨d, fun i hi e he ↦ (hd_pres i (lt_of_le_of_lt hi (lt_add_of_pos_right L₁ zero_lt_one))
      e).mpr he, fun i hi e he ↦ ?_⟩
    have hi0 : i = 0 := le_antisymm hi zero_le; subst hi0; rw [add_zero]
    exact (unique_eq_of_existsUnique (existsUnique_betaFormula_of_models_peanoTheory c₂ 0)
      he hv₀) ▸ hd_at
  have hstep_ind : ∀ m : M, φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] m) →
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
      · exact (unique_eq_of_existsUnique (existsUnique_betaFormula_of_models_peanoTheory c₂ (m + 1))
          he hvm) ▸ hd'_at
  obtain ⟨c', hc'₁, hc'₂⟩ := (hφ L₂).mp (pa_induction φ ![L₁, L₂, c₁, c₂] hbase hstep_ind L₂) le_rfl
  obtain ⟨c, hc_pres, hc_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c' N₂ eB
  obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory N₂ c
  refine (realize_provArityFormula_M P k b).mpr ⟨p, (realize_prfArityFormula_M P k b p).mpr
    ⟨N₂, (pairFormula_le_of_models_peanoTheory hp).1,
     c, (pairFormula_le_of_models_peanoTheory hp).2, hp, ⟨eB, heB, hc_at⟩, fun i hi ↦ ?_⟩⟩
  have hagree₁ : ∀ j ≤ L₁, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c, 0 + j, e] := fun j hj e he ↦ by
    rw [zero_add]
    exact (hc_pres j (lt_of_le_of_lt (hj.trans (le_self_add : L₁ ≤ N₁))
      (lt_of_le_of_lt le_self_add (lt_add_of_pos_right _ zero_lt_one))) e).mpr (hc'₁ j hj e he)
  have hagree₂ : ∀ j ≤ L₂, ∀ e : M, betaFormula.Realize Empty.elim ![c₂, j, e] →
      betaFormula.Realize Empty.elim ![c, N₁ + j, e] := fun j hj e he ↦
    (hc_pres (N₁ + j) (lt_of_le_of_lt (add_le_add_right hj N₁)
      (lt_add_of_pos_right _ zero_lt_one)) e).mpr (hc'₂ j hj e he)
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have hi' : i ≤ N₁ + L₂ := Order.lt_add_one_iff.mp hlt
    rcases lt_or_ge i N₁ with hlt1 | hge1
    · have hi1 : i ≤ L₁ := Order.lt_add_one_iff.mp hlt1
      obtain ⟨e, k', f, hpkf, hβi, hst⟩ := hsteps₁ i hi1
      refine ⟨e, k', f, hpkf, ?_, ?_⟩
      · simpa only [zero_add] using hagree₁ i hi1 e hβi
      · simpa only [zero_add] using prfStepWith_shift hagree₁ hi1 hst
    · obtain ⟨j, hj⟩ := exists_add_of_le hge1
      have hjL : j ≤ L₂ := by rw [hj] at hi'; exact (add_le_add_iff_left N₁).mp hi'
      obtain ⟨e, k', f, hpkf, hβj, hst⟩ := hsteps₂ j hjL
      subst hj
      exact ⟨e, k', f, hpkf, hagree₂ j hjL e hβj, prfStepWith_shift hagree₂ hjL hst⟩
  · refine ⟨eB, k, b, heB, hc_at,
      (realize_prfStepWith_M _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
    refine (realize_prfMPStepFormula_M c N₂ k b).mpr
      ⟨L₁, lt_of_le_of_lt (le_self_add.trans le_self_add) (lt_add_of_pos_right _ zero_lt_one),
       N₁ + L₂, lt_add_of_pos_right _ zero_lt_one, eL₁, eL₂, a, ab, hk₁, hk₂, ?_, ?_, himp⟩
    · simpa only [zero_add] using hagree₁ L₁ le_rfl eL₁ hβL₁
    · exact hagree₂ L₂ le_rfl eL₂ hβL₂

/-- Internalized universal generalization for `P.provArityFormula` from arity `k + 1` to `k`. -/
theorem realize_provArity_gen {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k a fa : M} (hall : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a, fa])
    (h : P.provArityFormula.Realize Empty.elim ![k + 1, a]) :
    P.provArityFormula.Realize Empty.elim ![k, fa] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨p₁, hp₁⟩ := (realize_provArityFormula_M P (k + 1) a).mp h
  obtain ⟨L, _, c₁, _, _, ⟨eL, hkL, hβL⟩, hsteps⟩ :=
    (realize_prfArityFormula_M P (k + 1) a p₁).mp hp₁
  obtain ⟨eN, heN, _⟩ := existsUnique_pairFormula_of_models_peanoTheory k fa
  obtain ⟨c, hc_pres, hc_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c₁ (L + 1) eN
  obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (L + 1) c
  refine (realize_provArityFormula_M P k fa).mpr ⟨p, (realize_prfArityFormula_M P k fa p).mpr
    ⟨L + 1, (pairFormula_le_of_models_peanoTheory hp).1,
     c, (pairFormula_le_of_models_peanoTheory hp).2, hp, ⟨eN, heN, hc_at⟩, fun i hi ↦ ?_⟩⟩
  have hagree : ∀ j ≤ L, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c, 0 + j, e] := fun j hj e he ↦ by
    rw [zero_add]
    exact (hc_pres j (lt_of_le_of_lt hj (lt_add_of_pos_right L zero_lt_one)) e).mpr he
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have hiL : i ≤ L := Order.lt_add_one_iff.mp hlt
    obtain ⟨e, k', f, hpkf, hβi, hst⟩ := hsteps i hiL
    refine ⟨e, k', f, hpkf, ?_, ?_⟩
    · simpa only [zero_add] using hagree i hiL e hβi
    · simpa only [zero_add] using prfStepWith_shift hagree hiL hst
  · refine ⟨eN, k, fa, heN, hc_at,
      (realize_prfStepWith_M _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩
    refine (realize_prfGenStepFormula_M c (L + 1) k fa).mpr
      ⟨L, lt_add_of_pos_right L zero_lt_one, a, eL, hkL, ?_, hall⟩
    simpa only [zero_add] using hagree L le_rfl eL hβL

private lemma impShiftFormula_impCode {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k' x₁ y₁ x₂ y₂ x y : M}
    (h1 : impShiftFormula.Realize Empty.elim ![k', x₁, y₁])
    (h2 : impShiftFormula.Realize Empty.elim ![k', x₂, y₂])
    (hx : impCodeFormula.Realize Empty.elim ![x₁, x₂, x])
    (hy : impCodeFormula.Realize Empty.elim ![y₁, y₂, y]) :
    impShiftFormula.Realize Empty.elim ![k', x, y] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨L₁, c₁, ⟨eL₁, hpL₁, hβL₁⟩, hsteps₁⟩ := (realize_impShiftFormula_M k' x₁ y₁).mp h1
  obtain ⟨L₂, c₂, ⟨eL₂, hpL₂, hβL₂⟩, hsteps₂⟩ := (realize_impShiftFormula_M k' x₂ y₂).mp h2
  let N₁ : M := L₁ + 1
  let N₂ : M := N₁ + L₂ + 1
  obtain ⟨eN, heN, _⟩ := existsUnique_pairFormula_of_models_peanoTheory x y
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
      realize_bdAllLe, BoundedFormula.realize_all, realize_subst3_M, Term.realize_le,
      realize_add, realize_one, realize_bvar_M, fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]
    rfl
  have hbase : φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] 0) := (hφ 0).mpr fun _ ↦ by
    obtain ⟨v₀, hv₀, _⟩ := existsUnique_betaFormula_of_models_peanoTheory c₂ 0
    obtain ⟨d, hd_pres, hd_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c₁ N₁ v₀
    refine ⟨d, fun i hi e he ↦ (hd_pres i (lt_of_le_of_lt hi (lt_add_of_pos_right L₁ zero_lt_one))
      e).mpr he, fun i hi e he ↦ ?_⟩
    have hi0 : i = 0 := le_antisymm hi zero_le; subst hi0; rw [add_zero]
    exact (unique_eq_of_existsUnique (existsUnique_betaFormula_of_models_peanoTheory c₂ 0)
      he hv₀) ▸ hd_at
  have hstep_ind : ∀ m : M, φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] m) →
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
      · exact (unique_eq_of_existsUnique (existsUnique_betaFormula_of_models_peanoTheory c₂ (m + 1))
          he hvm) ▸ hd'_at
  obtain ⟨c', hc'₁, hc'₂⟩ := (hφ L₂).mp (pa_induction φ ![L₁, L₂, c₁, c₂] hbase hstep_ind L₂) le_rfl
  obtain ⟨c, hc_pres, hc_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c' N₂ eN
  refine (realize_impShiftFormula_M k' x y).mpr ⟨N₂, c, ⟨eN, heN, hc_at⟩, fun i hi ↦ ?_⟩
  have hagree₁ : ∀ j ≤ L₁, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c, j, e] := fun j hj e he ↦
    (hc_pres j (lt_of_le_of_lt (hj.trans (le_self_add : L₁ ≤ N₁))
      (lt_of_le_of_lt le_self_add (lt_add_of_pos_right _ zero_lt_one))) e).mpr (hc'₁ j hj e he)
  have hagree₂ : ∀ j ≤ L₂, ∀ e : M, betaFormula.Realize Empty.elim ![c₂, j, e] →
      betaFormula.Realize Empty.elim ![c, N₁ + j, e] := fun j hj e he ↦
    (hc_pres (N₁ + j) (lt_of_le_of_lt (add_le_add_right hj N₁)
      (lt_add_of_pos_right _ zero_lt_one)) e).mpr (hc'₂ j hj e he)
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have hi' : i ≤ N₁ + L₂ := Order.lt_add_one_iff.mp hlt
    rcases lt_or_ge i N₁ with hlt1 | hge1
    · have hi1 : i ≤ L₁ := Order.lt_add_one_iff.mp hlt1
      obtain ⟨e, u, v, hpuv, hβi, hst⟩ := hsteps₁ i hi1
      refine ⟨e, u, v, hpuv, hagree₁ i hi1 e hβi, ?_⟩
      rcases hst with hsh | ⟨j₁, hj₁, j₂, hj₂, a₁, b₁, a₂, b₂, e₁, e₂, hp1, hβ1, hp2, hβ2, ha, hb⟩
      · exact Or.inl hsh
      · exact Or.inr ⟨j₁, hj₁, j₂, hj₂, a₁, b₁, a₂, b₂, e₁, e₂, hp1,
          hagree₁ j₁ (hj₁.le.trans hi1) e₁ hβ1, hp2, hagree₁ j₂ (hj₂.le.trans hi1) e₂ hβ2, ha, hb⟩
    · obtain ⟨j, hj⟩ := exists_add_of_le hge1
      have hjL : j ≤ L₂ := by rw [hj] at hi'; exact (add_le_add_iff_left N₁).mp hi'
      obtain ⟨e, u, v, hpuv, hβj, hst⟩ := hsteps₂ j hjL
      subst hj
      refine ⟨e, u, v, hpuv, hagree₂ j hjL e hβj, ?_⟩
      rcases hst with hsh | ⟨j₁, hj₁, j₂, hj₂, a₁, b₁, a₂, b₂, e₁, e₂, hp1, hβ1, hp2, hβ2, ha, hb⟩
      · exact Or.inl hsh
      · exact Or.inr ⟨N₁ + j₁, add_lt_add_right hj₁ N₁, N₁ + j₂, add_lt_add_right hj₂ N₁,
          a₁, b₁, a₂, b₂, e₁, e₂, hp1, hagree₂ j₁ (hj₁.le.trans hjL) e₁ hβ1, hp2,
          hagree₂ j₂ (hj₂.le.trans hjL) e₂ hβ2, ha, hb⟩
  · exact ⟨eN, x, y, heN, hc_at, Or.inr
      ⟨L₁, lt_of_le_of_lt (le_self_add.trans le_self_add) (lt_add_of_pos_right _ zero_lt_one),
       N₁ + L₂, lt_add_of_pos_right _ zero_lt_one, x₁, y₁, x₂, y₂, eL₁, eL₂, hpL₁,
       hagree₁ L₁ le_rfl eL₁ hβL₁, hpL₂, hagree₂ L₂ le_rfl eL₂ hβL₂, hx, hy⟩⟩

private lemma realize_provArity_weaken_imp {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k u v uv su sv susv : M}
    (huv : impCodeFormula.Realize Empty.elim ![u, v, uv])
    (hsu : impShiftFormula.Realize Empty.elim ![k, u, su])
    (hsv : impShiftFormula.Realize Empty.elim ![k, v, sv])
    (hsusv : impCodeFormula.Realize Empty.elim ![su, sv, susv])
    (h : P.provArityFormula.Realize Empty.elim ![k, uv]) :
    P.provArityFormula.Realize Empty.elim ![k + 1, susv] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨p₁, hp₁⟩ := (realize_provArityFormula_M P k uv).mp h
  obtain ⟨L, _, c₁, _, _, ⟨eL, hkL, hβL⟩, hsteps⟩ :=
    (realize_prfArityFormula_M P k uv p₁).mp hp₁
  obtain ⟨eN, heN, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (k + 1) susv
  obtain ⟨c, hc_pres, hc_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c₁ (L + 1) eN
  obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (L + 1) c
  refine (realize_provArityFormula_M P (k + 1) susv).mpr
    ⟨p, (realize_prfArityFormula_M P (k + 1) susv p).mpr
      ⟨L + 1, (pairFormula_le_of_models_peanoTheory hp).1,
       c, (pairFormula_le_of_models_peanoTheory hp).2, hp, ⟨eN, heN, hc_at⟩, fun i hi ↦ ?_⟩⟩
  have hagree : ∀ j ≤ L, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c, 0 + j, e] := fun j hj e he ↦ by
    rw [zero_add]
    exact (hc_pres j (lt_of_le_of_lt hj (lt_add_of_pos_right L zero_lt_one)) e).mpr he
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have hiL : i ≤ L := Order.lt_add_one_iff.mp hlt
    obtain ⟨e, k', f, hpkf, hβi, hst⟩ := hsteps i hiL
    refine ⟨e, k', f, hpkf, ?_, ?_⟩
    · simpa only [zero_add] using hagree i hiL e hβi
    · simpa only [zero_add] using prfStepWith_shift hagree hiL hst
  · refine ⟨eN, k + 1, susv, heN, hc_at,
      (realize_prfStepWith_M _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))⟩
    refine (realize_prfWeakenStepFormula_M c (L + 1) (k + 1) susv).mpr
      ⟨L, lt_add_of_pos_right L zero_lt_one, k, uv, eL, hkL, ?_, rfl,
       impShiftFormula_impCode hsu hsv huv hsusv⟩
    simpa only [zero_add] using hagree L le_rfl eL hβL

private lemma realize_provArity_propK {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k a b ba ab_a : M}
    (h1 : impCodeFormula.Realize Empty.elim ![b, a, ba])
    (h2 : impCodeFormula.Realize Empty.elim ![a, ba, ab_a]) :
    P.provArityFormula.Realize Empty.elim ![k, ab_a] :=
  realize_provArity_of_coreLogic ((realize_prfCoreLogicFormula_M k ab_a).mpr
    (Or.inl ⟨a, b, ba, h1, h2⟩))

private lemma realize_provArity_propS {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k a b d bd abd ab ad ab_ad res : M}
    (h1 : impCodeFormula.Realize Empty.elim ![b, d, bd])
    (h2 : impCodeFormula.Realize Empty.elim ![a, bd, abd])
    (h3 : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (h4 : impCodeFormula.Realize Empty.elim ![a, d, ad])
    (h5 : impCodeFormula.Realize Empty.elim ![ab, ad, ab_ad])
    (h6 : impCodeFormula.Realize Empty.elim ![abd, ab_ad, res]) :
    P.provArityFormula.Realize Empty.elim ![k, res] :=
  realize_provArity_of_coreLogic ((realize_prfCoreLogicFormula_M k res).mpr
    (Or.inr (Or.inl ⟨a, b, d, bd, abd, ab, ad, ab_ad, h1, h2, h3, h4, h5, h6⟩)))

private lemma realize_provArity_allDist {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k a b ab all_ab all_a all_b rhs res : M}
    (h1 : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (h2 : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, ab, all_ab])
    (h3 : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a, all_a])
    (h4 : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, b, all_b])
    (h5 : impCodeFormula.Realize Empty.elim ![all_a, all_b, rhs])
    (h6 : impCodeFormula.Realize Empty.elim ![all_ab, rhs, res]) :
    P.provArityFormula.Realize Empty.elim ![k, res] :=
  realize_provArity_of_coreLogic ((realize_prfCoreLogicFormula_M k res).mpr
    (Or.inr (Or.inr (Or.inl ⟨a, b, ab, all_ab, all_a, all_b, rhs, h1, h2, h3, h4, h5, h6⟩))))

private lemma realize_provArity_allVac {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k a sa all_sa res : M}
    (h1 : shiftFormulaCodeFormula.Realize Empty.elim ![k, a, sa])
    (h2 : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, sa, all_sa])
    (h3 : impCodeFormula.Realize Empty.elim ![a, all_sa, res]) :
    P.provArityFormula.Realize Empty.elim ![k, res] :=
  realize_provArity_of_coreLogic ((realize_prfCoreLogicFormula_M k res).mpr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, sa, all_sa, h1, h2, h3⟩)))))

/-- Internalized numeral universal instantiation at arbitrary arity `k : M`: from
`P.provArityFormula(k, ∀' a)` derive `P.provArityFormula(k, substNumVar(k, n, a))`. -/
theorem realize_provArity_allInst_numeral {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k n a all_a sub_a : M}
    (hall : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a, all_a])
    (hsub : substNumVarFormula.Realize Empty.elim ![k, n, a, sub_a])
    (h : P.provArityFormula.Realize Empty.elim ![k, all_a]) :
    P.provArityFormula.Realize Empty.elim ![k, sub_a] := by
  obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory all_a sub_a
  have hax : P.provArityFormula.Realize Empty.elim ![k, imp_c] :=
    realize_provArity_of_coreLogic ((realize_prfCoreLogicFormula_M k imp_c).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, n, all_a, sub_a, hall, hsub, himp_c⟩))))))
  exact realize_provArity_mp himp_c hax h

/-- Internalized numeral universal instantiation at arity `0`: from `Prov_P(∀' a)` derive
`Prov_P(substNumVar(0, n, a))` for every `n : M` in every compatible `M ⊨ peanoTheory`. -/
theorem realize_provFormula_allInst_numeral {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {n a all_a sub_a : M}
    (hall : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a, all_a])
    (hsub : substNumVarFormula.Realize Empty.elim ![0, n, a, sub_a])
    (h : P.provFormula.Realize Empty.elim ![all_a]) :
    P.provFormula.Realize Empty.elim ![sub_a] :=
  realize_provFormula_of_provArity_zero <|
    realize_provArity_allInst_numeral hall hsub ((realize_provArityFormula_zero_iff all_a).mpr h)

/-- Internalized term universal instantiation at arity `0`: from `Prov_P(∀' a)` and
`isTermCodeFormula(0, s)` derive `Prov_P(substVarFormulaCode(0, s, a))` in every compatible
`M ⊨ peanoTheory`. -/
theorem realize_provFormula_allInst_term {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {s a all_a sub_a : M}
    (hs : isTermCodeFormula.Realize Empty.elim ![0, s])
    (hall : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a, all_a])
    (hsub : substVarFormulaCodeFormula.Realize Empty.elim ![0, s, a, sub_a])
    (h : P.provFormula.Realize Empty.elim ![all_a]) :
    P.provFormula.Realize Empty.elim ![sub_a] := by
  have h0 : P.provArityFormula.Realize Empty.elim ![0, all_a] :=
    (realize_provArityFormula_zero_iff all_a).mpr h
  obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory all_a sub_a
  have hax : P.provArityFormula.Realize Empty.elim ![0, imp_c] :=
    realize_provArity_of_coreLogic ((realize_prfCoreLogicFormula_M 0 imp_c).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a, s, all_a, sub_a, hs, hall, hsub, himp_c⟩)))))))
  exact realize_provFormula_of_provArity_zero (realize_provArity_mp himp_c hax h0)

/-- Internalized double-negation elimination `Prov_P((¬¬a) ⟹ a)` at arity `0` in every compatible
`M ⊨ peanoTheory`. -/
theorem realize_provFormula_propDN {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {a na nna res : M}
    (h1 : negCodeFormula.Realize Empty.elim ![a, na])
    (h2 : negCodeFormula.Realize Empty.elim ![na, nna])
    (h3 : impCodeFormula.Realize Empty.elim ![nna, a, res]) :
    P.provFormula.Realize Empty.elim ![res] :=
  realize_provFormula_of_provArity_zero <| realize_provArity_of_coreLogic <|
    (realize_prfCoreLogicFormula_M 0 res).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, na, nna, h1, h2, h3⟩))))))

/-- Internalized `propK` axiom `Prov_P(a ⟹ b ⟹ a)` at arity `0` in every compatible
`M ⊨ peanoTheory`. -/
theorem realize_provFormula_propK {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {a b ba ab_a : M}
    (h1 : impCodeFormula.Realize Empty.elim ![b, a, ba])
    (h2 : impCodeFormula.Realize Empty.elim ![a, ba, ab_a]) :
    P.provFormula.Realize Empty.elim ![ab_a] :=
  realize_provFormula_of_provArity_zero (realize_provArity_propK h1 h2)

/-- Internalized `propS` axiom `Prov_P((a ⟹ b ⟹ d) ⟹ (a ⟹ b) ⟹ (a ⟹ d))` at arity `0` in every
compatible `M ⊨ peanoTheory`. -/
theorem realize_provFormula_propS {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {a b d bd abd ab ad ab_ad res : M}
    (h1 : impCodeFormula.Realize Empty.elim ![b, d, bd])
    (h2 : impCodeFormula.Realize Empty.elim ![a, bd, abd])
    (h3 : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (h4 : impCodeFormula.Realize Empty.elim ![a, d, ad])
    (h5 : impCodeFormula.Realize Empty.elim ![ab, ad, ab_ad])
    (h6 : impCodeFormula.Realize Empty.elim ![abd, ab_ad, res]) :
    P.provFormula.Realize Empty.elim ![res] :=
  realize_provFormula_of_provArity_zero (realize_provArity_propS h1 h2 h3 h4 h5 h6)

/-- In any compatible `M ⊨ peanoTheory`, `P.provFormula` contains every `P`-axiom in `M`. -/
theorem realize_provFormula_of_axiom {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {x : M} (hax : P.axiomFormula.Realize Empty.elim ![x]) :
    P.provFormula.Realize Empty.elim ![x] :=
  realize_provFormula_of_provArity_zero (realize_provArity_of_axiom hax)

/-- Internalized implication transitivity for `P.provFormula` on standard sentences in any
compatible `M ⊨ peanoTheory`. -/
theorem realize_provFormula_imp_trans {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {σ τ χ : Language.arithmetic.Sentence}
    (h1 : P.provFormula.Realize Empty.elim ![(encodeSentence (σ ⟹ τ) : M)])
    (h2 : P.provFormula.Realize Empty.elim ![(encodeSentence (τ ⟹ χ) : M)]) :
    P.provFormula.Realize Empty.elim ![(encodeSentence (σ ⟹ χ) : M)] := by
  have hmeta : P.theory ⊨ᵇ ((σ ⟹ τ) ⟹ (τ ⟹ χ) ⟹ (σ ⟹ χ)) := by
    rw [← hilbertProves_iff_models]
    exact HilbertProves.deduction <| HilbertProves.deduction <|
      HilbertProves.imp_trans
        (HilbertProves.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (HilbertProves.ax (Set.mem_insert _ _))
  have hm := (realize_substNumeral_iff _ _).mp
    ((P.models_provFormula_of_models hmeta).realize_sentence M)
  have hstep1 := (models_provFormula_mp (P := P) (σ := σ ⟹ τ)
    (τ := (τ ⟹ χ) ⟹ (σ ⟹ χ))).realize_sentence M
  simp only [Sentence.realize_imp, realize_substNumeral_iff] at hstep1
  have hstep2 := (models_provFormula_mp (P := P) (σ := τ ⟹ χ) (τ := σ ⟹ χ)).realize_sentence M
  simp only [Sentence.realize_imp, realize_substNumeral_iff] at hstep2
  exact hstep2 (hstep1 hm h1) h2

private lemma realize_provArity_id {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k a aa : M} (haa : impCodeFormula.Realize Empty.elim ![a, a, aa]) :
    P.provArityFormula.Realize Empty.elim ![k, aa] := by
  obtain ⟨a_aa, ha_aa, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a aa
  obtain ⟨aa_a, haa_a, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory aa a
  obtain ⟨a_aaa, ha_aaa, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a aa_a
  obtain ⟨mid, hmid, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a_aa aa
  obtain ⟨sAx, hsAx, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a_aaa mid
  have hS := realize_provArity_propS (P := P) (k := k) haa_a ha_aaa ha_aa haa hmid hsAx
  have hK1 := realize_provArity_propK (P := P) (k := k) haa_a ha_aaa
  have hK2 := realize_provArity_propK (P := P) (k := k) haa ha_aa
  exact realize_provArity_mp hmid (realize_provArity_mp hsAx hS hK1) hK2

private lemma realize_provArity_imp_trans {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {k a b d ab bd ad : M}
    (hab : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (hbd : impCodeFormula.Realize Empty.elim ![b, d, bd])
    (had : impCodeFormula.Realize Empty.elim ![a, d, ad])
    (h1 : P.provArityFormula.Realize Empty.elim ![k, ab])
    (h2 : P.provArityFormula.Realize Empty.elim ![k, bd]) :
    P.provArityFormula.Realize Empty.elim ![k, ad] := by
  obtain ⟨abd, habd, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a bd
  obtain ⟨bd_abd, hbd_abd, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory bd abd
  obtain ⟨ab_ad, hab_ad, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab ad
  obtain ⟨sAx, hsAx, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory abd ab_ad
  have hS := realize_provArity_propS (P := P) (k := k) hbd habd hab had hab_ad hsAx
  have hK := realize_provArity_propK (P := P) (k := k) habd hbd_abd
  exact realize_provArity_mp hab_ad
    (realize_provArity_mp hsAx hS (realize_provArity_mp hbd_abd hK h2)) h1

/-- Explicit iterated-weakening relation in `M ⊨ peanoTheory` (`&0 = k, &1 = a, &2 = w`):
`w` is the result of applying `shiftFormulaCodeFormula` iteratively `k` times to `a` starting from
arity `0`. Defined directly via `betaFormula` so its base and step equations hold provably in every
compatible `M ⊨ peanoTheory`. -/
private noncomputable def weakenIterFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' (betaFormula.substBound ![&3, 0, &1] ⊓
      bdAllLt (&0) (∃' ∃'
        (betaFormula.substBound ![&3, &4, &5] ⊓
         shiftFormulaCodeFormula.substBound ![&4, &5, &6] ⊓
         betaFormula.substBound ![&3, &4 + 1, &6])) ⊓
      betaFormula.substBound ![&3, &0, &2])

private lemma realize_weakenIterFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (k a w : M) :
    weakenIterFormula.Realize Empty.elim ![k, a, w] ↔
      ∃ seq : M,
        betaFormula.Realize Empty.elim ![seq, 0, a] ∧
        (∀ j < k, ∃ u v : M,
          betaFormula.Realize Empty.elim ![seq, j, u] ∧
          shiftFormulaCodeFormula.Realize Empty.elim ![j, u, v] ∧
          betaFormula.Realize Empty.elim ![seq, j + 1, v]) ∧
        betaFormula.Realize Empty.elim ![seq, k, w] := by
  simp only [weakenIterFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdAllLt, realize_subst3_M, realize_zero, realize_one, realize_add, realize_bvar_M,
    fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, and_assoc]
  rfl

private lemma existsUnique_weakenIterFormula_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (k a : M) :
    ∃! w : M, weakenIterFormula.Realize Empty.elim ![k, a, w] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let exF : Language.arithmetic.BoundedFormula Empty 2 :=
    ∃' (betaFormula.substBound ![&2, 0, &0] ⊓
        bdAllLt (&1) (∃' ∃'
          (betaFormula.substBound ![&2, &3, &4] ⊓
           shiftFormulaCodeFormula.substBound ![&3, &4, &5] ⊓
           betaFormula.substBound ![&2, &3 + 1, &5])))
  have hexF : ∀ m : M, exF.Realize Empty.elim (Fin.snoc ![a] m) ↔
      ∃ seq : M, betaFormula.Realize Empty.elim ![seq, 0, a] ∧
        ∀ j < m, ∃ u v : M,
          betaFormula.Realize Empty.elim ![seq, j, u] ∧
          shiftFormulaCodeFormula.Realize Empty.elim ![j, u, v] ∧
          betaFormula.Realize Empty.elim ![seq, j + 1, v] := by
    intro m
    simp only [exF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_bdAllLt,
      realize_subst3_M, realize_zero, realize_one, realize_add, realize_bvar_M,
      fin_snoc_1, fin_snoc_2, fin_snoc_3, fin_snoc_4, fin_snoc_5,
      Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]
    rfl
  have hbase : exF.Realize Empty.elim (Fin.snoc ![a] 0) := (hexF 0).mpr <| by
    obtain ⟨s₀, hs₀⟩ := exists_betaFormula_base_of_models_peanoTheory a
    exact ⟨s₀, hs₀, fun _ hj ↦ absurd hj (not_lt_of_ge zero_le)⟩
  have hstep : ∀ m : M, exF.Realize Empty.elim (Fin.snoc ![a] m) →
      exF.Realize Empty.elim (Fin.snoc ![a] (m + 1)) := by
    intro m hm
    obtain ⟨seq, h0, hst⟩ := (hexF m).mp hm
    obtain ⟨um, hum, _⟩ := existsUnique_betaFormula_of_models_peanoTheory seq m
    obtain ⟨vm, hvm, _⟩ := existsUnique_shiftFormulaCodeFormula_of_models_peanoTheory m um
    obtain ⟨seq', hpres, hat⟩ := exists_betaFormula_extend_of_models_peanoTheory seq (m + 1) vm
    refine (hexF (m + 1)).mpr ⟨seq',
      (hpres 0 (add_pos_of_nonneg_of_pos zero_le zero_lt_one) a).mpr h0, fun j hj ↦ ?_⟩
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hj) with hlt | heq
    · obtain ⟨u, v, hu, hsh, hv⟩ := hst j hlt
      exact ⟨u, v, (hpres j (hlt.trans (lt_add_of_pos_right m zero_lt_one)) u).mpr hu, hsh,
        (hpres (j + 1) (add_lt_add_left hlt 1) v).mpr hv⟩
    · subst heq
      exact ⟨um, vm, (hpres j (lt_add_of_pos_right j zero_lt_one) um).mpr hum, hvm, hat⟩
  obtain ⟨seq, h0, hst⟩ := (hexF k).mp (pa_induction exF ![a] hbase hstep k)
  obtain ⟨w, hw, _⟩ := existsUnique_betaFormula_of_models_peanoTheory seq k
  refine ⟨w, (realize_weakenIterFormula_M k a w).mpr ⟨seq, h0, hst, hw⟩, fun w' hw' ↦ ?_⟩
  obtain ⟨seq', h0', hst', hw'b⟩ := (realize_weakenIterFormula_M k a w').mp hw'
  let eqF : Language.arithmetic.BoundedFormula Empty 4 :=
    Term.le (L := Language.arithmetic) (&3) (&2) ⟹
      ∀' (betaFormula.substBound ![&0, &3, &4] ⇔ betaFormula.substBound ![&1, &3, &4])
  have heqF : ∀ m : M, eqF.Realize Empty.elim (Fin.snoc ![seq, seq', k] m) ↔
      m ≤ k → ∀ r : M, betaFormula.Realize Empty.elim ![seq, m, r] ↔
        betaFormula.Realize Empty.elim ![seq', m, r] := by
    intro m
    simp only [eqF, BoundedFormula.realize_imp, Term.realize_le, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, realize_subst3_M, realize_bvar_M, fin_snoc_3, fin_snoc_4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rfl
  have heq0 : eqF.Realize Empty.elim (Fin.snoc ![seq, seq', k] 0) := (heqF 0).mpr fun _ r ↦
    ⟨fun h ↦ unique_eq_of_existsUnique
        (existsUnique_betaFormula_of_models_peanoTheory seq 0) h h0 ▸ h0',
     fun h ↦ unique_eq_of_existsUnique
        (existsUnique_betaFormula_of_models_peanoTheory seq' 0) h h0' ▸ h0⟩
  have heq_step : ∀ m : M, eqF.Realize Empty.elim (Fin.snoc ![seq, seq', k] m) →
      eqF.Realize Empty.elim (Fin.snoc ![seq, seq', k] (m + 1)) := by
    intro m hm; refine (heqF (m + 1)).mpr fun hm1 r ↦ ?_
    have hmk : m < k := Order.add_one_le_iff.mp hm1
    obtain ⟨u, v, hu, hsh, hv⟩ := hst m hmk
    obtain ⟨u', v', hu', hsh', hv'⟩ := hst' m hmk
    have hu_eq : u' = u := unique_eq_of_existsUnique
      (existsUnique_betaFormula_of_models_peanoTheory seq m)
      (((heqF m).mp hm hmk.le u').mpr hu') hu
    subst hu_eq
    have hv_eq : v' = v := unique_eq_of_existsUnique
      (existsUnique_shiftFormulaCodeFormula_of_models_peanoTheory m u') hsh' hsh
    subst hv_eq
    exact ⟨fun h ↦ unique_eq_of_existsUnique
        (existsUnique_betaFormula_of_models_peanoTheory seq (m + 1)) h hv ▸ hv',
      fun h ↦ unique_eq_of_existsUnique
        (existsUnique_betaFormula_of_models_peanoTheory seq' (m + 1)) h hv' ▸ hv⟩
  have heqk := (heqF k).mp (pa_induction eqF ![seq, seq', k] heq0 heq_step k) le_rfl w'
  exact unique_eq_of_existsUnique (existsUnique_betaFormula_of_models_peanoTheory seq k)
    (heqk.mpr hw'b) hw

private lemma weakenIterFormula_zero_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (a : M) :
    weakenIterFormula.Realize Empty.elim ![0, a, a] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨s₀, hs₀⟩ := exists_betaFormula_base_of_models_peanoTheory a
  exact (realize_weakenIterFormula_M 0 a a).mpr
    ⟨s₀, hs₀, fun _ hj ↦ absurd hj (not_lt_of_ge zero_le), hs₀⟩

private lemma weakenIterFormula_succ_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k a w sw : M}
    (hw : weakenIterFormula.Realize Empty.elim ![k, a, w])
    (hsh : shiftFormulaCodeFormula.Realize Empty.elim ![k, w, sw]) :
    weakenIterFormula.Realize Empty.elim ![k + 1, a, sw] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨seq, h0, hst, hwk⟩ := (realize_weakenIterFormula_M k a w).mp hw
  obtain ⟨seq', hpres, hat⟩ := exists_betaFormula_extend_of_models_peanoTheory seq (k + 1) sw
  refine (realize_weakenIterFormula_M (k + 1) a sw).mpr
    ⟨seq', (hpres 0 (add_pos_of_nonneg_of_pos zero_le zero_lt_one) a).mpr h0, fun j hj ↦ ?_, hat⟩
  rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hj) with hlt | heq
  · obtain ⟨u, v, hu, hshj, hv⟩ := hst j hlt
    exact ⟨u, v, (hpres j (hlt.trans (lt_add_of_pos_right k zero_lt_one)) u).mpr hu, hshj,
      (hpres (j + 1) (add_lt_add_left hlt 1) v).mpr hv⟩
  · subst heq
    exact ⟨w, sw, (hpres j (lt_add_of_pos_right j zero_lt_one) w).mpr hwk, hsh, hat⟩

/-- **Code-Level Internalized Deduction Theorem** in every compatible model `M ⊨ peanoTheory`:
if `P + a` proves `x` inside `M` (via `P.prfAddCodeFormula`), then `P` proves `a ⟹ x` inside `M`.
-/
theorem realize_provFormula_imp_of_prfAddCode {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {a x ax p : M} (himp : impCodeFormula.Realize Empty.elim ![a, x, ax])
    (hp : P.prfAddCodeFormula.Realize Empty.elim ![a, x, p]) :
    P.provFormula.Realize Empty.elim ![ax] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨L, _, c, _, _, ⟨eL, h0x, hβL⟩, hsteps⟩ := (realize_prfAddCodeFormula_M P a x p).mp hp
  let indF : Language.arithmetic.BoundedFormula Empty 4 :=
    Term.le (L := Language.arithmetic) (&3) (&2) ⟹
      bdAllLe (&3) (∀' ∀' ∀' ∀' ∀'
        (pairFormula.substBound ![&6, &7, &5] ⟹
         betaFormula.substBound ![&1, &4, &5] ⟹
         weakenIterFormula.substBound ![&6, &0, &8] ⟹
         impCodeFormula.substBound ![&8, &7, &9] ⟹
         P.provArityFormula.substBound ![&6, &9]))
  have hindF : ∀ m : M, indF.Realize Empty.elim (Fin.snoc ![a, c, L] m) ↔
      m ≤ L → ∀ i ≤ m, ∀ e k f w wf : M,
        pairFormula.Realize Empty.elim ![k, f, e] →
        betaFormula.Realize Empty.elim ![c, i, e] →
        weakenIterFormula.Realize Empty.elim ![k, a, w] →
        impCodeFormula.Realize Empty.elim ![w, f, wf] →
        P.provArityFormula.Realize Empty.elim ![k, wf] := by
    intro m
    simp only [indF, BoundedFormula.realize_imp, Term.realize_le, realize_bdAllLe,
      BoundedFormula.realize_all, realize_subst2_M, realize_subst3_M, realize_bvar_M,
      fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7, fin_snoc_8, fin_snoc_9,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    rfl
  have hstep_at : ∀ i ≤ L,
      (∀ j < i, ∀ e k f w wf : M,
        pairFormula.Realize Empty.elim ![k, f, e] →
        betaFormula.Realize Empty.elim ![c, j, e] →
        weakenIterFormula.Realize Empty.elim ![k, a, w] →
        impCodeFormula.Realize Empty.elim ![w, f, wf] →
        P.provArityFormula.Realize Empty.elim ![k, wf]) →
      ∀ e k f w wf : M,
        pairFormula.Realize Empty.elim ![k, f, e] →
        betaFormula.Realize Empty.elim ![c, i, e] →
        weakenIterFormula.Realize Empty.elim ![k, a, w] →
        impCodeFormula.Realize Empty.elim ![w, f, wf] →
        P.provArityFormula.Realize Empty.elim ![k, wf] := by
    intro i hi ih e k f w wf hpkf hβi hw hwf
    obtain ⟨e', k', f', hpkf', hβi', hst⟩ := hsteps i hi
    have hee : e' = e := unique_eq_of_existsUnique
      (existsUnique_betaFormula_of_models_peanoTheory c i) hβi' hβi
    subst hee
    have hkf : (k', f') = (k, f) := unique_eq_of_existsUnique
      (existsUnique_unpair_of_models_peanoTheory e')
      ⟨hpkf', pairFormula_le_of_models_peanoTheory hpkf'⟩
      ⟨hpkf, pairFormula_le_of_models_peanoTheory hpkf⟩
    cases hkf
    rcases hst with ⟨hk0, hax | hfa⟩ | hlog | hcore | hmp | hgen | hwk
    · subst hk0
      obtain ⟨f_wf, hf_wf, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory f wf
      exact realize_provArity_mp hf_wf (realize_provArity_propK hwf hf_wf)
        (realize_provArity_of_axiom hax)
    · subst hk0; subst hfa
      have hwa : w = f := unique_eq_of_existsUnique
        (existsUnique_weakenIterFormula_of_models_peanoTheory 0 f) hw (weakenIterFormula_zero_M f)
      subst hwa
      exact realize_provArity_id hwf
    · obtain ⟨f_wf, hf_wf, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory f wf
      exact realize_provArity_mp hf_wf (realize_provArity_propK hwf hf_wf)
        (realize_provArity_of_logicalAxiom hlog)
    · obtain ⟨f_wf, hf_wf, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory f wf
      exact realize_provArity_mp hf_wf (realize_provArity_propK hwf hf_wf)
        (realize_provArity_of_coreLogic hcore)
    · obtain ⟨j₁, hj₁, j₂, hj₂, e₁, e₂, u, b, hp1, hp2, hβ1, hβ2, hub⟩ :=
        (realize_prfMPStepFormula_M c i k f).mp hmp
      obtain ⟨wu, hwu, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory w u
      obtain ⟨wb, hwb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory w b
      obtain ⟨wu_wf, hwu_wf, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory wu wf
      obtain ⟨sAx, hsAx, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory wb wu_wf
      have h1 := ih j₁ hj₁ e₁ k b w wb hp1 hβ1 hw hwb
      have h2 := ih j₂ hj₂ e₂ k u w wu hp2 hβ2 hw hwu
      have hS := realize_provArity_propS (P := P) (k := k) hub hwb hwu hwf hwu_wf hsAx
      exact realize_provArity_mp hwu_wf (realize_provArity_mp hsAx hS h1) h2
    · obtain ⟨j, hj, u, e₁, hp1, hβ1, h4⟩ := (realize_prfGenStepFormula_M c i k f).mp hgen
      obtain ⟨sw, hsw, _⟩ := existsUnique_shiftFormulaCodeFormula_of_models_peanoTheory k w
      have hw1 : weakenIterFormula.Realize Empty.elim ![k + 1, a, sw] :=
        weakenIterFormula_succ_M hw hsw
      obtain ⟨sw_u, hsw_u, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory sw u
      have hih := ih j hj e₁ (k + 1) u sw sw_u hp1 hβ1 hw1 hsw_u
      obtain ⟨all_sw_u, hall_sw_u, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) sw_u
      obtain ⟨all_sw, hall_sw, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) sw
      obtain ⟨rhs, hrhs, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory all_sw f
      obtain ⟨distAx, hdistAx, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory all_sw_u rhs
      obtain ⟨vacAx, hvacAx, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory w all_sw
      have hGen := realize_provArity_gen hall_sw_u hih
      have hDist := realize_provArity_allDist (P := P) (k := k) hsw_u hall_sw_u hall_sw h4
        hrhs hdistAx
      have hAllImp := realize_provArity_mp hdistAx hDist hGen
      have hVac := realize_provArity_allVac (P := P) (k := k) hsw hall_sw hvacAx
      exact realize_provArity_imp_trans hvacAx hrhs hwf hVac hAllImp
    · obtain ⟨j, hj, k₀, u, e₁, hp1, hβ1, hk_eq, hsh⟩ :=
        (realize_prfWeakenStepFormula_M c i k f).mp hwk
      subst hk_eq
      obtain ⟨w₀, hw₀, _⟩ := existsUnique_weakenIterFormula_of_models_peanoTheory k₀ a
      obtain ⟨sw₀, hsw₀, _⟩ := existsUnique_shiftFormulaCodeFormula_of_models_peanoTheory k₀ w₀
      have hweq : w = sw₀ := unique_eq_of_existsUnique
        (existsUnique_weakenIterFormula_of_models_peanoTheory (k₀ + 1) a)
        hw (weakenIterFormula_succ_M hw₀ hsw₀)
      subst hweq
      obtain ⟨w₀u, hw₀u, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory w₀ u
      have hih := ih j hj e₁ k₀ u w₀ w₀u hp1 hβ1 hw₀ hw₀u
      exact realize_provArity_weaken_imp hw₀u (impShiftFormula_of_shiftFormulaCode hsw₀) hsh hwf hih
  have hbase : indF.Realize Empty.elim (Fin.snoc ![a, c, L] 0) := (hindF 0).mpr fun h0L i hi0 ↦ by
    have hi : i = 0 := le_antisymm hi0 zero_le; subst hi
    exact hstep_at 0 h0L fun _ hj ↦ absurd hj (not_lt_of_ge zero_le)
  have hstep : ∀ m : M, indF.Realize Empty.elim (Fin.snoc ![a, c, L] m) →
      indF.Realize Empty.elim (Fin.snoc ![a, c, L] (m + 1)) := by
    intro m hm; refine (hindF (m + 1)).mpr fun hm1 i hi ↦ ?_
    have hmL : m ≤ L := (le_self_add : m ≤ m + 1).trans hm1
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact (hindF m).mp hm hmL i (Order.lt_add_one_iff.mp hlt)
    · exact hstep_at (m + 1) hm1 fun j hj ↦ (hindF m).mp hm hmL j (Order.lt_add_one_iff.mp hj)
  have hL := (hindF L).mp (pa_induction indF ![a, c, L] hbase hstep L) le_rfl L le_rfl
    eL 0 x a ax h0x hβL (weakenIterFormula_zero_M a) himp
  exact realize_provFormula_of_provArity_zero hL

/-- Internalized consistency-vs-refutability equivalence at arbitrary code `a : M` in every
compatible model `M ⊨ peanoTheory`: `Con(P + a) ↔ ¬ Prov_P(¬ a)`. -/
theorem realize_conAddCodeFormula_iff_not_provFormula_negCode {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {a na : M} (hna : negCodeFormula.Realize Empty.elim ![a, na]) :
    P.conAddCodeFormula.Realize Empty.elim ![a] ↔ ¬ P.provFormula.Realize Empty.elim ![na] := by
  have hbot0 : (botCode : M) = 0 := by
    have : botCode = 0 := by decide
    rw [this, Nat.cast_zero]
  have himp : impCodeFormula.Realize Empty.elim ![a, (botCode : M), na] := by
    rw [hbot0, impCodeFormula_def]
    simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
      realize_add, realize_one, realize_bvar_M, fin_snoc_3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    rw [negCodeFormula_def] at hna
    simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
      realize_zero, realize_add, realize_one, realize_bvar_M, fin_snoc_2, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hna
    exact hna
  have hcon_iff : P.conAddCodeFormula.Realize Empty.elim ![a] ↔
      ¬ ∃ p : M, P.prfAddCodeFormula.Realize Empty.elim ![a, (botCode : M), p] := by
    rw [conAddCodeFormula_def]
    simp only [BoundedFormula.realize_not, BoundedFormula.realize_ex,
      realize_subst3_M, realize_natCast, realize_bvar_M, fin_snoc_1, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  rw [hcon_iff]
  constructor
  · intro hcon hprov
    apply hcon
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    have hprov_add : ∀ x : M, P.provFormula.Realize Empty.elim ![x] →
        ∃ p : M, P.prfAddCodeFormula.Realize Empty.elim ![a, x, p] := by
      intro x hx
      rw [provFormula_def, BoundedFormula.realize_ex] at hx
      obtain ⟨p, hp⟩ := hx
      rw [fin_snoc_1, prfFormula_def] at hp
      obtain ⟨L, hL, c, hc, hpLc, hlast, hsteps⟩ := (realize_prfFormulaOf_M _ x p).mp hp
      refine ⟨p, (realize_prfAddCodeFormula_M P a x p).mpr
        ⟨L, hL, c, hc, hpLc, hlast, fun i hi ↦ ?_⟩⟩
      obtain ⟨e, k, f, hpkf, hβi, hst⟩ := hsteps i hi
      refine ⟨e, k, f, hpkf, hβi, ?_⟩
      rcases (realize_prfStepWith_M _ _ _ _ _).mp hst with ⟨hk0, hax⟩ | hrest
      · exact Or.inl ⟨hk0, Or.inl hax⟩
      · exact Or.inr hrest
    obtain ⟨p₁, hp₁⟩ := hprov_add na hprov
    obtain ⟨eA, heA, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) a
    obtain ⟨L, _, c₁, _, _, ⟨eL, h0na, hβL⟩, hsteps⟩ :=
      (realize_prfAddCodeFormula_M P a na p₁).mp hp₁
    obtain ⟨eB, heB, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) (botCode : M)
    obtain ⟨c₂, hc₂_pres, hc₂_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c₁ (L + 1) eA
    obtain ⟨c₃, hc₃_pres, hc₃_at⟩ :=
      exists_betaFormula_extend_of_models_peanoTheory c₂ (L + 1 + 1) eB
    obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (L + 1 + 1) c₃
    have hagree : ∀ j ≤ L, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
        betaFormula.Realize Empty.elim ![c₃, 0 + j, e] := fun j hj e he ↦ by
      rw [zero_add]
      have h1 : j < L + 1 := lt_of_le_of_lt hj (lt_add_of_pos_right L zero_lt_one)
      have h2 : j < L + 1 + 1 := h1.trans (lt_add_of_pos_right _ zero_lt_one)
      exact (hc₃_pres j h2 e).mpr ((hc₂_pres j h1 e).mpr he)
    refine ⟨p, (realize_prfAddCodeFormula_M P a (botCode : M) p).mpr
      ⟨L + 1 + 1, (pairFormula_le_of_models_peanoTheory hp).1,
       c₃, (pairFormula_le_of_models_peanoTheory hp).2, hp, ⟨eB, heB, hc₃_at⟩, fun i hi ↦ ?_⟩⟩
    rcases lt_or_eq_of_le hi with hlt2 | rfl
    · have hi1 : i ≤ L + 1 := Order.lt_add_one_iff.mp hlt2
      rcases lt_or_eq_of_le hi1 with hlt1 | rfl
      · have hiL : i ≤ L := Order.lt_add_one_iff.mp hlt1
        obtain ⟨e, k, f, hpkf, hβi, hst⟩ := hsteps i hiL
        refine ⟨e, k, f, hpkf, by simpa only [zero_add] using hagree i hiL e hβi, ?_⟩
        rcases hst with h1 | h2 | h3 | hmp | hgen | hwk
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · obtain ⟨j₁, hj₁, j₂, hj₂, e₁, e₂, u, b, hp1, hp2, hβ1, hβ2, hub⟩ :=
            (realize_prfMPStepFormula_M c₁ i k f).mp hmp
          exact Or.inr (Or.inr (Or.inr (Or.inl ((realize_prfMPStepFormula_M c₃ i k f).mpr
            ⟨j₁, hj₁, j₂, hj₂, e₁, e₂, u, b, hp1, hp2,
             by simpa only [zero_add] using hagree j₁ (hj₁.le.trans hiL) e₁ hβ1,
             by simpa only [zero_add] using hagree j₂ (hj₂.le.trans hiL) e₂ hβ2, hub⟩))))
        · obtain ⟨j, hj, u, e₁, hp1, hβ1, h4⟩ := (realize_prfGenStepFormula_M c₁ i k f).mp hgen
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((realize_prfGenStepFormula_M c₃ i k f).mpr
            ⟨j, hj, u, e₁, hp1, by simpa only [zero_add] using hagree j (hj.le.trans hiL) e₁ hβ1,
             h4⟩)))))
        · obtain ⟨j, hj, k₀, u, e₁, hp1, hβ1, hk_eq, hsh⟩ :=
            (realize_prfWeakenStepFormula_M c₁ i k f).mp hwk
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ((realize_prfWeakenStepFormula_M c₃ i k f).mpr
              ⟨j, hj, k₀, u, e₁, hp1,
               by simpa only [zero_add] using hagree j (hj.le.trans hiL) e₁ hβ1, hk_eq, hsh⟩)))))
      · exact ⟨eA, 0, a, heA,
          (hc₃_pres (L + 1) (lt_add_of_pos_right _ zero_lt_one) eA).mpr hc₂_at,
          Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · refine ⟨eB, 0, (botCode : M), heB, hc₃_at,
        Or.inr (Or.inr (Or.inr (Or.inl ((realize_prfMPStepFormula_M c₃ (L + 1 + 1) 0 _).mpr
          ⟨L, (lt_add_of_pos_right L zero_lt_one).trans (lt_add_of_pos_right _ zero_lt_one),
           L + 1, lt_add_of_pos_right _ zero_lt_one, eL, eA, a, na, h0na, heA,
           by simpa only [zero_add] using hagree L le_rfl eL hβL,
           (hc₃_pres (L + 1) (lt_add_of_pos_right _ zero_lt_one) eA).mpr hc₂_at, himp⟩))))⟩
  · rintro hnprov ⟨p, hp⟩
    exact hnprov (realize_provFormula_imp_of_prfAddCode himp hp)

/-- Internalized consistency-vs-refutability equivalence for any standard sentence `σ` in every
compatible model `M ⊨ peanoTheory`: `M ⊨ Con(P + σ) ↔ ¬ M ⊨ Prov_P(⌈∼σ⌉)`. -/
theorem realize_conAddSentence_iff_not_provFormula_not {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    (σ : Language.arithmetic.Sentence) :
    (M ⊨ P.conAddSentence σ) ↔ ¬ P.provFormula.Realize Empty.elim ![(encodeSentence (∼σ) : M)] := by
  rw [← realize_conAddCodeFormula_natCast_iff]
  have hna : negCodeFormula.Realize Empty.elim ![(encodeSentence σ : M),
      (encodeSentence (∼σ) : M)] := by
    have hnat : negCodeFormula.Realize Empty.elim ![encodeSentence σ, encodeSentence (∼σ)] := by
      rw [realize_negCodeFormula_iff]; exact negCode_encodeBoundedFormula σ
    have hM := (realize_isOrderDelta0_standardEmbedding_iff (M := M) isOrderDelta0_negCodeFormula
      (v := Empty.elim) (xs := ![encodeSentence σ, encodeSentence (∼σ)])).mpr hnat
    have he1 : standardEmbedding M ∘ Empty.elim = Empty.elim := funext fun e ↦ e.elim
    have he2 : standardEmbedding M ∘ ![encodeSentence σ, encodeSentence (∼σ)] =
        ![(encodeSentence σ : M), (encodeSentence (∼σ) : M)] := by ext i; fin_cases i <;> simp
    rwa [he1, he2] at hM
  exact realize_conAddCodeFormula_iff_not_provFormula_negCode hna

/-- `peanoTheory` proves `Con(P + σ) ↔ ¬ Prov_P(⌈∼σ⌉)` for every presentation `P` and sentence `σ`.
-/
theorem models_conAddSentence_iff_not_provFormula_not (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) :
    peanoTheory ⊨ᵇ
      (P.conAddSentence σ ⇔ ∼(substNumeral P.provFormula (encodeSentence (∼σ)))) := by
  rw [Theory.models_sentence_iff]
  intro M
  let _ := commSemiringOfPaMinus M
  let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  rw [Sentence.realize_iff, Sentence.realize_not, realize_substNumeral_iff]
  exact realize_conAddSentence_iff_not_provFormula_not σ

end InternalizedDeduction

end ArithTheoryPresentation

end FirstOrder.Arithmetic
