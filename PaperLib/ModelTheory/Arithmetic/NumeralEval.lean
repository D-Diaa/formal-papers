/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.Arithmetic.SubstNumVec

/-!
# Internalized Numeral Arithmetic and Closed-Term Evaluation

This module formalizes internalized equational reasoning, numeral arithmetic, and closed-term
evaluation inside Peano arithmetic's provability predicate `peanoPresentation.provFormula`, in
any compatible model `M ⊨ peanoTheory`.

## Main results

- `realize_provFormula_eq_refl`, `realize_provFormula_eq_symm`, `realize_provFormula_eq_trans`:
  internalized reflexivity, symmetry, and transitivity of equality on closed term codes.
- `realize_provFormula_atom_cong`: internalized congruence of `=` and `≤` on closed term codes.
- `realize_provFormula_numeral_add`, `realize_provFormula_numeral_mul`: internalized proofs of
  `num(a) + num(b) = num(a + b)` and `num(a) * num(b) = num(a * b)` by PA induction in `M`.
- `realize_provFormula_term_eval`: internalized evaluation `t[num(xs)] = num(t.realize xs)` for
  every term `t`.
- `realize_provFormula_numeral_le`, `realize_provFormula_numeral_not_le`,
  `realize_provFormula_numeral_eq`, `realize_provFormula_numeral_ne`: internalized atomic
  completeness and refutation for numeral comparisons.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open scoped FirstOrder.Language

section InternalizedArithmetic

private lemma uniq_eq_M {α : Type*} {Q : α → Prop} (h : ∃! x, Q x) {a b : α}
    (ha : Q a) (hb : Q b) : a = b := by
  obtain ⟨_, _, hu⟩ := h; exact (hu a ha).trans (hu b hb).symm

private lemma realize_provFormula_subst1_term {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory]
    (φ : Language.arithmetic.BoundedFormula Empty 1)
    (hmod : peanoTheory ⊨ᵇ ∀' φ) {s b : M}
    (hs : isTermCodeFormula.Realize Empty.elim ![0, s])
    (hb : substVarFormulaCodeFormula.Realize Empty.elim ![0, s, (encodeBoundedFormula φ : M), b]) :
    peanoPresentation.provFormula.Realize Empty.elim ![b] := by
  have hall_code : pairFormula.Realize Empty.elim
      ![(1 : M) + 1 + 1 + 1, (encodeBoundedFormula φ : M), (encodeSentence (∀' φ) : M)] :=
    pairFormula_tag4_natCast_M (encodeBoundedFormula φ)
  exact peanoPresentation.realize_provFormula_allInst_term hs hall_code hb
    (realize_provFormula_of_peanoModels hmod)

private lemma realize_provFormula_subst2_terms {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory]
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (hmod : peanoTheory ⊨ᵇ ∀' ∀' φ) {s₁ s₂ a₁ b : M}
    (hs₁ : isTermCodeFormula.Realize Empty.elim ![0, s₁])
    (hs₂ : isTermCodeFormula.Realize Empty.elim ![0, s₂])
    (ha₁ : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₁, (encodeBoundedFormula φ : M), a₁])
    (hb : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₂, a₁, b]) :
    peanoPresentation.provFormula.Realize Empty.elim ![b] := by
  obtain ⟨all_a₁, hall_a₁, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) a₁
  have hsub1 : substVarFormulaCodeFormula.Realize Empty.elim
      ![0, s₁, (encodeBoundedFormula (∀' φ) : M), all_a₁] :=
    substVarFormulaExplicit_all (pairFormula_tag4_natCast_M (encodeBoundedFormula φ)) ha₁ hall_a₁
  have hprov1 := realize_provFormula_subst1_term (∀' φ) hmod hs₁ hsub1
  exact peanoPresentation.realize_provFormula_allInst_term hs₂ hall_a₁ hb hprov1

private lemma realize_provFormula_subst3_terms {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory]
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (hmod : peanoTheory ⊨ᵇ ∀' ∀' ∀' φ) {s₁ s₂ s₃ a₁ a₂ b : M}
    (hs₁ : isTermCodeFormula.Realize Empty.elim ![0, s₁])
    (hs₂ : isTermCodeFormula.Realize Empty.elim ![0, s₂])
    (hs₃ : isTermCodeFormula.Realize Empty.elim ![0, s₃])
    (ha₁ : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₁, (encodeBoundedFormula φ : M), a₁])
    (ha₂ : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₂, a₁, a₂])
    (hb : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₃, a₂, b]) :
    peanoPresentation.provFormula.Realize Empty.elim ![b] := by
  obtain ⟨all_a₁, hall_a₁, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) a₁
  obtain ⟨all_a₂, hall_a₂, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) a₂
  have hsub1 : substVarFormulaCodeFormula.Realize Empty.elim
      ![0, s₁, (encodeBoundedFormula (∀' φ) : M), all_a₁] :=
    substVarFormulaExplicit_all (pairFormula_tag4_natCast_M (encodeBoundedFormula φ)) ha₁ hall_a₁
  have hsub2 : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₂, all_a₁, all_a₂] :=
    substVarFormulaExplicit_all hall_a₁ ha₂ hall_a₂
  have hprov2 := realize_provFormula_subst2_terms (∀' φ) hmod hs₁ hs₂ hsub1 hsub2
  exact peanoPresentation.realize_provFormula_allInst_term hs₃ hall_a₂ hb hprov2

private lemma realize_provFormula_subst4_terms {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory]
    (φ : Language.arithmetic.BoundedFormula Empty 4)
    (hmod : peanoTheory ⊨ᵇ ∀' ∀' ∀' ∀' φ) {s₁ s₂ s₃ s₄ a₁ a₂ a₃ b : M}
    (hs₁ : isTermCodeFormula.Realize Empty.elim ![0, s₁])
    (hs₂ : isTermCodeFormula.Realize Empty.elim ![0, s₂])
    (hs₃ : isTermCodeFormula.Realize Empty.elim ![0, s₃])
    (hs₄ : isTermCodeFormula.Realize Empty.elim ![0, s₄])
    (ha₁ : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₁, (encodeBoundedFormula φ : M), a₁])
    (ha₂ : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₂, a₁, a₂])
    (ha₃ : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₃, a₂, a₃])
    (hb : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₄, a₃, b]) :
    peanoPresentation.provFormula.Realize Empty.elim ![b] := by
  obtain ⟨all_a₁, hall_a₁, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) a₁
  obtain ⟨all_a₂, hall_a₂, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) a₂
  obtain ⟨all_a₃, hall_a₃, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) a₃
  have hsub1 : substVarFormulaCodeFormula.Realize Empty.elim
      ![0, s₁, (encodeBoundedFormula (∀' φ) : M), all_a₁] :=
    substVarFormulaExplicit_all (pairFormula_tag4_natCast_M (encodeBoundedFormula φ)) ha₁ hall_a₁
  have hsub2 : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₂, all_a₁, all_a₂] :=
    substVarFormulaExplicit_all hall_a₁ ha₂ hall_a₂
  have hsub3 : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₃, all_a₂, all_a₃] :=
    substVarFormulaExplicit_all hall_a₂ ha₃ hall_a₃
  have hprov3 := realize_provFormula_subst3_terms (∀' φ) hmod hs₁ hs₂ hs₃ hsub1 hsub2 hsub3
  exact peanoPresentation.realize_provFormula_allInst_term hs₄ hall_a₃ hb hprov3

private lemma substVarTermExplicit_of_isTermCode0 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k s t : M}
    (ht : isTermCodeFormula.Realize Empty.elim ![0, t]) :
    substVarTermExplicit.Realize Empty.elim ![k, s, t, t] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let P : Language.arithmetic.BoundedFormula Empty 3 :=
    isTermCodeFormula.substBound ![0, &2] ⟹ substVarTermExplicit.substBound ![&0, &1, &2, &2]
  have hP : ∀ u : M, P.Realize Empty.elim (Fin.snoc ![k, s] u) ↔
      isTermCodeFormula.Realize Empty.elim ![0, u] →
      substVarTermExplicit.Realize Empty.elim ![k, s, u, u] := fun u ↦ by
    simp only [P, BoundedFormula.realize_imp, realize_substBound]
    refine imp_congr ?_ ?_
    · refine iff_of_eq (congrArg (isTermCodeFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (substVarTermExplicit.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
  let Q : Language.arithmetic.BoundedFormula Empty 3 :=
    bdAllLe (&2) (P.substBound ![&0, &1, &3])
  have hQ : ∀ m : M, Q.Realize Empty.elim (Fin.snoc ![k, s] m) ↔
      ∀ u ≤ m, isTermCodeFormula.Realize Empty.elim ![0, u] →
      substVarTermExplicit.Realize Empty.elim ![k, s, u, u] := fun m ↦ by
    simp only [Q, realize_bdAllLe, realize_substBound]
    refine forall₂_congr fun u _ ↦ ?_
    rw [← hP u]
    refine iff_of_eq (congrArg (P.Realize Empty.elim) ?_)
    ext i; fin_cases i <;> simp
  have hstep_at : ∀ u : M,
      (∀ v < u, isTermCodeFormula.Realize Empty.elim ![0, v] →
        substVarTermExplicit.Realize Empty.elim ![k, s, v, v]) →
      isTermCodeFormula.Realize Empty.elim ![0, u] →
      substVarTermExplicit.Realize Empty.elim ![k, s, u, u] := by
    intro u ih hu
    obtain ⟨L, c, hβL, hst⟩ := (realize_isTermCodeFormula_M 0 u).mp hu
    obtain ⟨x, hβx, hcase⟩ := hst L le_rfl
    have hxu : x = u := uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory c L) hβx hβL
    subst hxu
    rcases hcase with ⟨v, hv, _⟩ | hc0 | hc1 | ⟨tag, a₁, a₂, p, htag, hp, htx,
        ⟨j₁, hj₁, hβ₁⟩, ⟨j₂, hj₂, hβ₂⟩⟩
    · exact absurd hv (not_lt_of_ge zero_le)
    · exact substVarTermExplicit_const hc0 (Or.inl rfl)
    · exact substVarTermExplicit_const hc1 (Or.inr (Or.inl rfl))
    · have htag_pos : (0 : M) < tag := by
        rcases htag with rfl | rfl <;> exact add_pos_of_nonneg_of_pos zero_le zero_lt_one
      have hp_lt : p < x := lt_of_pairFormula_pos_left htx htag_pos
      have ha₁_lt : a₁ < x := lt_of_le_of_lt (pairFormula_le_of_models_peanoTheory hp).1 hp_lt
      have ha₂_lt : a₂ < x := lt_of_le_of_lt (pairFormula_le_of_models_peanoTheory hp).2 hp_lt
      have htc_sub : ∀ j < L, ∀ a : M, betaFormula.Realize Empty.elim ![c, j, a] →
          isTermCodeFormula.Realize Empty.elim ![0, a] := fun j hj a hβa ↦
        (realize_isTermCodeFormula_M 0 a).mpr ⟨j, c, hβa, fun i hi ↦ hst i (hi.trans hj.le)⟩
      exact substVarTermExplicit_bin htag hp htx
        (ih a₁ ha₁_lt (htc_sub j₁ hj₁ a₁ hβ₁))
        (ih a₂ ha₂_lt (htc_sub j₂ hj₂ a₂ hβ₂)) hp htx
  have hQ0 : Q.Realize Empty.elim (Fin.snoc ![k, s] 0) := (hQ 0).mpr fun u hu0 hu ↦ by
    have h0 : u = 0 := le_antisymm hu0 zero_le; subst h0
    exact hstep_at 0 (fun _ hv ↦ absurd hv (not_lt_of_ge zero_le)) hu
  have hQs : ∀ m : M, Q.Realize Empty.elim (Fin.snoc ![k, s] m) →
      Q.Realize Empty.elim (Fin.snoc ![k, s] (m + 1)) := fun m hm ↦ (hQ (m + 1)).mpr fun u hu ↦ by
    rcases lt_or_eq_of_le hu with hlt | rfl
    · exact (hQ m).mp hm u (Order.lt_add_one_iff.mp hlt)
    · exact hstep_at (m + 1) fun v hv ↦ (hQ m).mp hm v (Order.lt_add_one_iff.mp hv)
  exact (hQ t).mp (ArithTheoryPresentation.pa_induction Q ![k, s] hQ0 hQs t) t le_rfl ht

private lemma substVarTerm_var_code_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {s₁ : M} :
    substVarTermExplicit.Realize Empty.elim ![0, s₁, (Nat.pair 0 0 : M), s₁] :=
  substVarTermExplicit_var_eq (by simpa using pairFormula_natCast_M (M := M) 0 0)

private lemma substVarTerm_var_succ_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (s : M) (m : ℕ) :
    substVarTermExplicit.Realize Empty.elim
      ![0, s, (Nat.pair 0 (m + 1) : M), (Nat.pair 0 m : M)] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact substVarTermExplicit_var_gt
    (by simpa using pairFormula_natCast_M (M := M) 0 (m + 1))
    (add_pos_of_nonneg_of_pos zero_le zero_lt_one)
    (by simpa using pairFormula_natCast_M (M := M) 0 m)

private lemma pairFormula_eq_natCast_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) :
    pairFormula.Realize Empty.elim
      ![(1 : M), (Nat.pair (encodeTerm t₁) (encodeTerm t₂) : M),
        (encodeBoundedFormula (t₁ =' t₂) : M)] := by
  rw [encodeBoundedFormula_equal]
  simpa only [Nat.cast_one] using
    pairFormula_natCast_M (M := M) 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))

private lemma impCodeFormula_encode_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n : ℕ}
    (φ₁ φ₂ : Language.arithmetic.BoundedFormula Empty n) :
    impCodeFormula.Realize Empty.elim
      ![(encodeBoundedFormula φ₁ : M), (encodeBoundedFormula φ₂ : M),
        (encodeBoundedFormula (φ₁ ⟹ φ₂) : M)] := by
  have h := impCodeFormula_natCast_M (M := M) (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
  rwa [impCode_encodeBoundedFormula] at h

/-- Internalized reflexivity `Prov_PA(t = t)` for any closed term code `t` in `M ⊨ peanoTheory`. -/
theorem realize_provFormula_eq_refl {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {t p eq_c : M}
    (ht : isTermCodeFormula.Realize Empty.elim ![0, t])
    (hp : pairFormula.Realize Empty.elim ![t, t, p])
    (heq : pairFormula.Realize Empty.elim ![1, p, eq_c]) :
    peanoPresentation.provFormula.Realize Empty.elim ![eq_c] := by
  let φ : Language.arithmetic.BoundedFormula Empty 1 := (&0 =' &0)
  have hmod : peanoTheory ⊨ᵇ ∀' φ := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
    rw [ArithTheoryPresentation.realize_all1_M]; intro x; simp [φ]
  have hsub : substVarFormulaCodeFormula.Realize Empty.elim
      ![0, t, (encodeBoundedFormula φ : M), eq_c] :=
    substVarFormulaExplicit_atom (Or.inl rfl)
      (pairFormula_natCast_M (Nat.pair 0 0) (Nat.pair 0 0))
      (pairFormula_eq_natCast_M (&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) (&0))
      substVarTerm_var_code_M substVarTerm_var_code_M hp heq
  exact realize_provFormula_subst1_term φ hmod ht hsub

/-- Internalized symmetry `Prov_PA(s = t) → Prov_PA(t = s)` for closed term codes in `M`. -/
theorem realize_provFormula_eq_symm {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {s t p₁ eq₁ p₂ eq₂ : M}
    (hs : isTermCodeFormula.Realize Empty.elim ![0, s])
    (ht : isTermCodeFormula.Realize Empty.elim ![0, t])
    (hp₁ : pairFormula.Realize Empty.elim ![s, t, p₁])
    (heq₁ : pairFormula.Realize Empty.elim ![1, p₁, eq₁])
    (hp₂ : pairFormula.Realize Empty.elim ![t, s, p₂])
    (heq₂ : pairFormula.Realize Empty.elim ![1, p₂, eq₂])
    (h : peanoPresentation.provFormula.Realize Empty.elim ![eq₁]) :
    peanoPresentation.provFormula.Realize Empty.elim ![eq₂] := by
  let φ : Language.arithmetic.BoundedFormula Empty 2 := ((&0 =' &1) ⟹ (&1 =' &0))
  have hmod : peanoTheory ⊨ᵇ ∀' ∀' φ := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
    change N ⊨ BoundedFormula.alls φ
    rw [realize_alls_iff]; intro ys
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
    exact Eq.symm
  obtain ⟨q₁, hq₁, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s (Nat.pair 0 0 : M)
  obtain ⟨e₁, he₁, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) q₁
  obtain ⟨q₂, hq₂, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (Nat.pair 0 0 : M) s
  obtain ⟨e₂, he₂, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) q₂
  obtain ⟨a₁, ha₁, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e₁ e₂
  obtain ⟨b, hb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory eq₁ eq₂
  have hs1a : substVarFormulaCodeFormula.Realize Empty.elim
      ![0, s, (encodeBoundedFormula ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)) =' &1) : M),
        e₁] :=
    substVarFormulaExplicit_atom (Or.inl rfl)
      (pairFormula_natCast_M (Nat.pair 0 0) (Nat.pair 0 1))
      (pairFormula_eq_natCast_M (&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)) (&1))
      substVarTerm_var_code_M (substVarTerm_var_succ_M s 0) hq₁ he₁
  have hs1b : substVarFormulaCodeFormula.Realize Empty.elim
      ![0, s, (encodeBoundedFormula ((&1 : Language.arithmetic.Term (Empty ⊕ Fin 2)) =' &0) : M),
        e₂] :=
    substVarFormulaExplicit_atom (Or.inl rfl)
      (pairFormula_natCast_M (Nat.pair 0 1) (Nat.pair 0 0))
      (pairFormula_eq_natCast_M (&1 : Language.arithmetic.Term (Empty ⊕ Fin 2)) (&0))
      (substVarTerm_var_succ_M s 0) substVarTerm_var_code_M hq₂ he₂
  have hs1 : substVarFormulaCodeFormula.Realize Empty.elim
      ![0, s, (encodeBoundedFormula φ : M), a₁] :=
    substVarFormulaExplicit_imp
      (impCodeFormula_encode_M ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)) =' &1)
        ((&1 : Language.arithmetic.Term (Empty ⊕ Fin 2)) =' &0))
      hs1a hs1b ha₁
  have hs2a : substVarFormulaCodeFormula.Realize Empty.elim ![0, t, e₁, eq₁] :=
    substVarFormulaExplicit_atom (Or.inl rfl) hq₁ he₁
      (substVarTermExplicit_of_isTermCode0 hs) substVarTerm_var_code_M hp₁ heq₁
  have hs2b : substVarFormulaCodeFormula.Realize Empty.elim ![0, t, e₂, eq₂] :=
    substVarFormulaExplicit_atom (Or.inl rfl) hq₂ he₂
      substVarTerm_var_code_M (substVarTermExplicit_of_isTermCode0 hs) hp₂ heq₂
  have hs2 : substVarFormulaCodeFormula.Realize Empty.elim ![0, t, a₁, b] :=
    substVarFormulaExplicit_imp ha₁ hs2a hs2b hb
  exact peanoPresentation.realize_provFormula_mp hb
    (realize_provFormula_subst2_terms φ hmod hs ht hs1 hs2) h

/-- Internalized transitivity `Prov_PA(s = t) → Prov_PA(t = u) → Prov_PA(s = u)`. -/
theorem realize_provFormula_eq_trans {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {s t u p₁ e₁ p₂ e₂ p₃ e₃ : M}
    (hs : isTermCodeFormula.Realize Empty.elim ![0, s])
    (ht : isTermCodeFormula.Realize Empty.elim ![0, t])
    (hu : isTermCodeFormula.Realize Empty.elim ![0, u])
    (hp₁ : pairFormula.Realize Empty.elim ![s, t, p₁])
    (he₁ : pairFormula.Realize Empty.elim ![1, p₁, e₁])
    (hp₂ : pairFormula.Realize Empty.elim ![t, u, p₂])
    (he₂ : pairFormula.Realize Empty.elim ![1, p₂, e₂])
    (hp₃ : pairFormula.Realize Empty.elim ![s, u, p₃])
    (he₃ : pairFormula.Realize Empty.elim ![1, p₃, e₃])
    (h1 : peanoPresentation.provFormula.Realize Empty.elim ![e₁])
    (h2 : peanoPresentation.provFormula.Realize Empty.elim ![e₂]) :
    peanoPresentation.provFormula.Realize Empty.elim ![e₃] := by
  let φ : Language.arithmetic.BoundedFormula Empty 3 :=
    ((&0 =' &1) ⟹ (&1 =' &2) ⟹ (&0 =' &2))
  have hmod : peanoTheory ⊨ᵇ ∀' ∀' ∀' φ := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
    change N ⊨ BoundedFormula.alls φ
    rw [realize_alls_iff]; intro ys
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
    exact Eq.trans
  obtain ⟨q1, hq1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s (Nat.pair 0 0 : M)
  obtain ⟨f1, hf1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) q1
  obtain ⟨q2, hq2, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory (Nat.pair 0 0 : M) (Nat.pair 0 1 : M)
  obtain ⟨f2, hf2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) q2
  obtain ⟨q3, hq3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s (Nat.pair 0 1 : M)
  obtain ⟨f3, hf3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) q3
  obtain ⟨f23, hf23, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory f2 f3
  obtain ⟨a1, ha1, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory f1 f23
  obtain ⟨r2, hr2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t (Nat.pair 0 0 : M)
  obtain ⟨g2, hg2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) r2
  obtain ⟨r3, hr3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s (Nat.pair 0 0 : M)
  obtain ⟨g3, hg3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) r3
  obtain ⟨g23, hg23, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory g2 g3
  obtain ⟨a2, ha2, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e₁ g23
  obtain ⟨e23, he23, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e₂ e₃
  obtain ⟨b, hb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e₁ e23
  have hs1 : substVarFormulaCodeFormula.Realize Empty.elim
      ![0, s, (encodeBoundedFormula φ : M), a1] := by
    have h1a := substVarFormulaExplicit_atom (Or.inl rfl)
      (pairFormula_natCast_M (Nat.pair 0 0) (Nat.pair 0 1))
      (pairFormula_eq_natCast_M (&0 : Language.arithmetic.Term (Empty ⊕ Fin 3)) (&1))
      substVarTerm_var_code_M (substVarTerm_var_succ_M s 0) hq1 hf1
    have h1b := substVarFormulaExplicit_atom (Or.inl rfl)
      (pairFormula_natCast_M (Nat.pair 0 1) (Nat.pair 0 2))
      (pairFormula_eq_natCast_M (&1 : Language.arithmetic.Term (Empty ⊕ Fin 3)) (&2))
      (substVarTerm_var_succ_M s 0) (substVarTerm_var_succ_M s 1) hq2 hf2
    have h1c := substVarFormulaExplicit_atom (Or.inl rfl)
      (pairFormula_natCast_M (Nat.pair 0 0) (Nat.pair 0 2))
      (pairFormula_eq_natCast_M (&0 : Language.arithmetic.Term (Empty ⊕ Fin 3)) (&2))
      substVarTerm_var_code_M (substVarTerm_var_succ_M s 1) hq3 hf3
    have h1bc := substVarFormulaExplicit_imp
      (impCodeFormula_encode_M ((&1 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' &2)
        ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' &2))
      h1b h1c hf23
    exact substVarFormulaExplicit_imp
      (impCodeFormula_encode_M ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' &1)
        (((&1 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' &2) ⟹ (&0 =' &2)))
      h1a h1bc ha1
  have hs2 : substVarFormulaCodeFormula.Realize Empty.elim ![0, t, a1, a2] := by
    have h2a := substVarFormulaExplicit_atom (Or.inl rfl) hq1 hf1
      (substVarTermExplicit_of_isTermCode0 hs) substVarTerm_var_code_M hp₁ he₁
    have h2b := substVarFormulaExplicit_atom (Or.inl rfl) hq2 hf2
      substVarTerm_var_code_M (substVarTerm_var_succ_M t 0) hr2 hg2
    have h2c := substVarFormulaExplicit_atom (Or.inl rfl) hq3 hf3
      (substVarTermExplicit_of_isTermCode0 hs) (substVarTerm_var_succ_M t 0) hr3 hg3
    exact substVarFormulaExplicit_imp ha1 h2a (substVarFormulaExplicit_imp hf23 h2b h2c hg23) ha2
  have hs3 : substVarFormulaCodeFormula.Realize Empty.elim ![0, u, a2, b] := by
    have h3a := substVarFormulaExplicit_atom (Or.inl rfl) hp₁ he₁
      (substVarTermExplicit_of_isTermCode0 (k := 0) (s := u) hs)
      (substVarTermExplicit_of_isTermCode0 (k := 0) (s := u) ht) hp₁ he₁
    have h3b := substVarFormulaExplicit_atom (Or.inl rfl) hr2 hg2
      (substVarTermExplicit_of_isTermCode0 ht) substVarTerm_var_code_M hp₂ he₂
    have h3c := substVarFormulaExplicit_atom (Or.inl rfl) hr3 hg3
      (substVarTermExplicit_of_isTermCode0 hs) substVarTerm_var_code_M hp₃ he₃
    exact substVarFormulaExplicit_imp ha2 h3a (substVarFormulaExplicit_imp hg23 h3b h3c he23) hb
  have hprov := realize_provFormula_subst3_terms φ hmod hs ht hu hs1 hs2 hs3
  exact peanoPresentation.realize_provFormula_mp he23
    (peanoPresentation.realize_provFormula_mp hb hprov h1) h2

private lemma realize_provFormula_bin_cong {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {tag s₁ t₁ s₂ t₂ p₁ e₁ p₂ e₂ ps ss pt tt pst est : M}
    (htag : tag = 1 + 1 + 1 ∨ tag = 1 + 1 + 1 + 1)
    (hs₁ : isTermCodeFormula.Realize Empty.elim ![0, s₁])
    (ht₁ : isTermCodeFormula.Realize Empty.elim ![0, t₁])
    (hs₂ : isTermCodeFormula.Realize Empty.elim ![0, s₂])
    (ht₂ : isTermCodeFormula.Realize Empty.elim ![0, t₂])
    (hp₁ : pairFormula.Realize Empty.elim ![s₁, t₁, p₁])
    (he₁ : pairFormula.Realize Empty.elim ![1, p₁, e₁])
    (hp₂ : pairFormula.Realize Empty.elim ![s₂, t₂, p₂])
    (he₂ : pairFormula.Realize Empty.elim ![1, p₂, e₂])
    (hps : pairFormula.Realize Empty.elim ![s₁, s₂, ps])
    (hss : pairFormula.Realize Empty.elim ![tag, ps, ss])
    (hpt : pairFormula.Realize Empty.elim ![t₁, t₂, pt])
    (htt : pairFormula.Realize Empty.elim ![tag, pt, tt])
    (hpst : pairFormula.Realize Empty.elim ![ss, tt, pst])
    (hest : pairFormula.Realize Empty.elim ![1, pst, est])
    (h1 : peanoPresentation.provFormula.Realize Empty.elim ![e₁])
    (h2 : peanoPresentation.provFormula.Realize Empty.elim ![e₂]) :
    peanoPresentation.provFormula.Realize Empty.elim ![est] := by
  let op : Language.arithmetic.Term (Empty ⊕ Fin 4) →
      Language.arithmetic.Term (Empty ⊕ Fin 4) →
      Language.arithmetic.Term (Empty ⊕ Fin 4) :=
    if tag = 1 + 1 + 1 then (· + ·) else (· * ·)
  have hcode_op : ∀ a b : Language.arithmetic.Term (Empty ⊕ Fin 4),
      pairFormula.Realize Empty.elim
        ![tag, (Nat.pair (encodeTerm a) (encodeTerm b) : M), (encodeTerm (op a b) : M)] := by
    intro a b
    rcases htag with rfl | rfl
    · simp only [op, ↓reduceIte, encodeTerm_add]; exact pairFormula_tag3_natCast_M _
    · obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
      have hne : (1 : M) + 1 + 1 + 1 ≠ 1 + 1 + 1 := ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
      simp only [op, hne, ↓reduceIte, encodeTerm_mul]; exact pairFormula_tag4_natCast_M _
  let φ : Language.arithmetic.BoundedFormula Empty 4 :=
    ((&0 =' &1) ⟹ (&2 =' &3) ⟹ (op (&0) (&2) =' op (&1) (&3)))
  have hmod : peanoTheory ⊨ᵇ ∀' ∀' ∀' ∀' φ := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
    change N ⊨ BoundedFormula.alls φ
    rw [realize_alls_iff]; intro ys
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
    intro h01 h23
    have h01' : ys 0 = ys 1 := by simpa using h01
    have h23' : ys 2 = ys 3 := by simpa using h23
    by_cases ht : tag = 1 + 1 + 1
    · simp only [op, ht, ↓reduceIte, realize_add, Function.comp_apply, Term.realize_var,
        Sum.elim_inr, h01', h23']
    · simp only [op, ht, ↓reduceIte, realize_mul, Function.comp_apply, Term.realize_var,
        Sum.elim_inr, h01', h23']
  obtain ⟨q1, hq1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₁ (Nat.pair 0 0 : M)
  obtain ⟨f1, hf1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) q1
  obtain ⟨q2, hq2, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory (Nat.pair 0 1 : M) (Nat.pair 0 2 : M)
  obtain ⟨f2, hf2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) q2
  obtain ⟨pl1, hpl1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₁ (Nat.pair 0 1 : M)
  obtain ⟨tl1, htl1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag pl1
  obtain ⟨pr1, hpr1, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory (Nat.pair 0 0 : M) (Nat.pair 0 2 : M)
  obtain ⟨tr1, htr1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag pr1
  obtain ⟨q3, hq3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tl1 tr1
  obtain ⟨f3, hf3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) q3
  obtain ⟨f23, hf23, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory f2 f3
  obtain ⟨a1, ha1, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory f1 f23
  obtain ⟨r2, hr2, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory (Nat.pair 0 0 : M) (Nat.pair 0 1 : M)
  obtain ⟨g2, hg2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) r2
  obtain ⟨pl2, hpl2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₁ (Nat.pair 0 0 : M)
  obtain ⟨tl2, htl2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag pl2
  obtain ⟨pr2, hpr2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t₁ (Nat.pair 0 1 : M)
  obtain ⟨tr2, htr2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag pr2
  obtain ⟨r3, hr3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tl2 tr2
  obtain ⟨g3, hg3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) r3
  obtain ⟨g23, hg23, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory g2 g3
  obtain ⟨a2, ha2, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e₁ g23
  obtain ⟨u2, hu2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₂ (Nat.pair 0 0 : M)
  obtain ⟨h2c, hh2c, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) u2
  obtain ⟨pr3, hpr3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t₁ (Nat.pair 0 0 : M)
  obtain ⟨tr3, htr3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag pr3
  obtain ⟨u3, hu3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ss tr3
  obtain ⟨h3c, hh3c, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) u3
  obtain ⟨h23, hh23, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory h2c h3c
  obtain ⟨a3, ha3, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e₁ h23
  obtain ⟨e23, he23, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e₂ est
  obtain ⟨b, hb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e₁ e23
  have hs1' : substVarFormulaCodeFormula.Realize Empty.elim
      ![0, s₁, (encodeBoundedFormula φ : M), a1] := by
    have k1 := substVarFormulaExplicit_atom (Or.inl rfl)
      (pairFormula_natCast_M (Nat.pair 0 0) (Nat.pair 0 1))
      (pairFormula_eq_natCast_M (&0 : Language.arithmetic.Term (Empty ⊕ Fin 4)) (&1))
      substVarTerm_var_code_M (substVarTerm_var_succ_M s₁ 0) hq1 hf1
    have k2 := substVarFormulaExplicit_atom (Or.inl rfl)
      (pairFormula_natCast_M (Nat.pair 0 2) (Nat.pair 0 3))
      (pairFormula_eq_natCast_M (&2 : Language.arithmetic.Term (Empty ⊕ Fin 4)) (&3))
      (substVarTerm_var_succ_M s₁ 1) (substVarTerm_var_succ_M s₁ 2) hq2 hf2
    have kl1 := substVarTermExplicit_bin htag
      (pairFormula_natCast_M (Nat.pair 0 0) (Nat.pair 0 2)) (hcode_op (&0) (&2))
      substVarTerm_var_code_M (substVarTerm_var_succ_M s₁ 1) hpl1 htl1
    have kr1 := substVarTermExplicit_bin htag
      (pairFormula_natCast_M (Nat.pair 0 1) (Nat.pair 0 3)) (hcode_op (&1) (&3))
      (substVarTerm_var_succ_M s₁ 0) (substVarTerm_var_succ_M s₁ 2) hpr1 htr1
    have k3 := substVarFormulaExplicit_atom (Or.inl rfl)
      (pairFormula_natCast_M (encodeTerm (op (&0) (&2))) (encodeTerm (op (&1) (&3))))
      (pairFormula_eq_natCast_M (op (&0) (&2)) (op (&1) (&3)))
      kl1 kr1 hq3 hf3
    have k23 := substVarFormulaExplicit_imp
      (impCodeFormula_encode_M ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 4)) =' &3)
        (op (&0) (&2) =' op (&1) (&3)))
      k2 k3 hf23
    exact substVarFormulaExplicit_imp
      (impCodeFormula_encode_M ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 4)) =' &1)
        (((&2 : Language.arithmetic.Term (Empty ⊕ Fin 4)) =' &3) ⟹
          (op (&0) (&2) =' op (&1) (&3))))
      k1 k23 ha1
  have hs2' : substVarFormulaCodeFormula.Realize Empty.elim ![0, t₁, a1, a2] := by
    have k1 := substVarFormulaExplicit_atom (Or.inl rfl) hq1 hf1
      (substVarTermExplicit_of_isTermCode0 hs₁) substVarTerm_var_code_M hp₁ he₁
    have k2 := substVarFormulaExplicit_atom (Or.inl rfl) hq2 hf2
      (substVarTerm_var_succ_M t₁ 0) (substVarTerm_var_succ_M t₁ 1) hr2 hg2
    have kl2 := substVarTermExplicit_bin htag hpl1 htl1
      (substVarTermExplicit_of_isTermCode0 hs₁) (substVarTerm_var_succ_M t₁ 0) hpl2 htl2
    have kr2 := substVarTermExplicit_bin htag hpr1 htr1
      substVarTerm_var_code_M (substVarTerm_var_succ_M t₁ 1) hpr2 htr2
    have k3 := substVarFormulaExplicit_atom (Or.inl rfl) hq3 hf3 kl2 kr2 hr3 hg3
    exact substVarFormulaExplicit_imp ha1 k1 (substVarFormulaExplicit_imp hf23 k2 k3 hg23) ha2
  have hs3' : substVarFormulaCodeFormula.Realize Empty.elim ![0, s₂, a2, a3] := by
    have k1 := substVarFormulaExplicit_atom (Or.inl rfl) hp₁ he₁
      (substVarTermExplicit_of_isTermCode0 (k := 0) (s := s₂) hs₁)
      (substVarTermExplicit_of_isTermCode0 (k := 0) (s := s₂) ht₁) hp₁ he₁
    have k2 := substVarFormulaExplicit_atom (Or.inl rfl) hr2 hg2
      substVarTerm_var_code_M (substVarTerm_var_succ_M s₂ 0) hu2 hh2c
    have kl3 := substVarTermExplicit_bin htag hpl2 htl2
      (substVarTermExplicit_of_isTermCode0 hs₁) substVarTerm_var_code_M hps hss
    have kr3 := substVarTermExplicit_bin htag hpr2 htr2
      (substVarTermExplicit_of_isTermCode0 ht₁) (substVarTerm_var_succ_M s₂ 0) hpr3 htr3
    have k3 := substVarFormulaExplicit_atom (Or.inl rfl) hr3 hg3 kl3 kr3 hu3 hh3c
    exact substVarFormulaExplicit_imp ha2 k1 (substVarFormulaExplicit_imp hg23 k2 k3 hh23) ha3
  have hs4' : substVarFormulaCodeFormula.Realize Empty.elim ![0, t₂, a3, b] := by
    have k1 := substVarFormulaExplicit_atom (Or.inl rfl) hp₁ he₁
      (substVarTermExplicit_of_isTermCode0 (k := 0) (s := t₂) hs₁)
      (substVarTermExplicit_of_isTermCode0 (k := 0) (s := t₂) ht₁) hp₁ he₁
    have k2 := substVarFormulaExplicit_atom (Or.inl rfl) hu2 hh2c
      (substVarTermExplicit_of_isTermCode0 hs₂) substVarTerm_var_code_M hp₂ he₂
    have kl4 := substVarTermExplicit_of_isTermCode0 (k := 0) (s := t₂)
      (isTermCodeFormula_bin htag hs₁ hs₂ hps hss)
    have kr4 := substVarTermExplicit_bin htag hpr3 htr3
      (substVarTermExplicit_of_isTermCode0 ht₁) substVarTerm_var_code_M hpt htt
    have k3 := substVarFormulaExplicit_atom (Or.inl rfl) hu3 hh3c kl4 kr4 hpst hest
    exact substVarFormulaExplicit_imp ha3 k1 (substVarFormulaExplicit_imp hh23 k2 k3 he23) hb
  have hprov := realize_provFormula_subst4_terms φ hmod hs₁ ht₁ hs₂ ht₂ hs1' hs2' hs3' hs4'
  exact peanoPresentation.realize_provFormula_mp he23
    (peanoPresentation.realize_provFormula_mp hb hprov h1) h2

/-- Internalized congruence for atomic formulas (`=` with tag `1`, `≤` with tag `2`): from
`Prov_PA(s₁ = t₁)` and `Prov_PA(s₂ = t₂)`, derives both implications between `R(s₁, s₂)` and
`R(t₁, t₂)`. -/
theorem realize_provFormula_atom_cong {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {tag s₁ t₁ s₂ t₂ p₁ e₁ p₂ e₂ ps as pt at_ : M}
    (htag : tag = 1 ∨ tag = 1 + 1)
    (hs₁ : isTermCodeFormula.Realize Empty.elim ![0, s₁])
    (ht₁ : isTermCodeFormula.Realize Empty.elim ![0, t₁])
    (hs₂ : isTermCodeFormula.Realize Empty.elim ![0, s₂])
    (ht₂ : isTermCodeFormula.Realize Empty.elim ![0, t₂])
    (hp₁ : pairFormula.Realize Empty.elim ![s₁, t₁, p₁])
    (he₁ : pairFormula.Realize Empty.elim ![1, p₁, e₁])
    (hp₂ : pairFormula.Realize Empty.elim ![s₂, t₂, p₂])
    (he₂ : pairFormula.Realize Empty.elim ![1, p₂, e₂])
    (hps : pairFormula.Realize Empty.elim ![s₁, s₂, ps])
    (has : pairFormula.Realize Empty.elim ![tag, ps, as])
    (hpt : pairFormula.Realize Empty.elim ![t₁, t₂, pt])
    (hat : pairFormula.Realize Empty.elim ![tag, pt, at_])
    (h1 : peanoPresentation.provFormula.Realize Empty.elim ![e₁])
    (h2 : peanoPresentation.provFormula.Realize Empty.elim ![e₂]) :
    (∀ i₁ : M, impCodeFormula.Realize Empty.elim ![as, at_, i₁] →
      peanoPresentation.provFormula.Realize Empty.elim ![i₁]) ∧
    (∀ i₂ : M, impCodeFormula.Realize Empty.elim ![at_, as, i₂] →
      peanoPresentation.provFormula.Realize Empty.elim ![i₂]) := by
  have hdir : ∀ {u₁ v₁ u₂ v₂ q₁ d₁ q₂ d₂ pu au pv av imp_c : M},
      isTermCodeFormula.Realize Empty.elim ![0, u₁] →
      isTermCodeFormula.Realize Empty.elim ![0, v₁] →
      isTermCodeFormula.Realize Empty.elim ![0, u₂] →
      isTermCodeFormula.Realize Empty.elim ![0, v₂] →
      pairFormula.Realize Empty.elim ![u₁, v₁, q₁] →
      pairFormula.Realize Empty.elim ![1, q₁, d₁] →
      pairFormula.Realize Empty.elim ![u₂, v₂, q₂] →
      pairFormula.Realize Empty.elim ![1, q₂, d₂] →
      pairFormula.Realize Empty.elim ![u₁, u₂, pu] →
      pairFormula.Realize Empty.elim ![tag, pu, au] →
      pairFormula.Realize Empty.elim ![v₁, v₂, pv] →
      pairFormula.Realize Empty.elim ![tag, pv, av] →
      impCodeFormula.Realize Empty.elim ![au, av, imp_c] →
      peanoPresentation.provFormula.Realize Empty.elim ![d₁] →
      peanoPresentation.provFormula.Realize Empty.elim ![d₂] →
      peanoPresentation.provFormula.Realize Empty.elim ![imp_c] := by
    intro u₁ v₁ u₂ v₂ q₁ d₁ q₂ d₂ pu au pv av imp_c
      hu₁ hv₁ hu₂ hv₂ hq₁ hd₁ hq₂ hd₂ hpu hau hpv hav himp h1' h2'
    let relF : Language.arithmetic.Term (Empty ⊕ Fin 4) →
        Language.arithmetic.Term (Empty ⊕ Fin 4) →
        Language.arithmetic.BoundedFormula Empty 4 :=
      if tag = 1 then (· =' ·) else Term.le
    have hcode_rel : ∀ a b : Language.arithmetic.Term (Empty ⊕ Fin 4),
        pairFormula.Realize Empty.elim
          ![tag, (Nat.pair (encodeTerm a) (encodeTerm b) : M),
            (encodeBoundedFormula (relF a b) : M)] := by
      intro a b
      rcases htag with rfl | rfl
      · simp only [relF, ↓reduceIte, encodeBoundedFormula_equal]
        simpa using pairFormula_natCast_M (M := M) 1 (Nat.pair (encodeTerm a) (encodeTerm b))
      · obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
        have hne : (1 : M) + 1 ≠ 1 := ne_of_gt (lt_add_of_pos_right 1 zero_lt_one)
        simp only [relF, hne, ↓reduceIte, encodeBoundedFormula_le]
        exact pairFormula_tag2_natCast_M _
    let φ : Language.arithmetic.BoundedFormula Empty 4 :=
      ((&0 =' &1) ⟹ (&2 =' &3) ⟹ (relF (&0) (&2) ⟹ relF (&1) (&3)))
    have hmod : peanoTheory ⊨ᵇ ∀' ∀' ∀' ∀' φ := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      change N ⊨ BoundedFormula.alls φ
      rw [realize_alls_iff]; intro ys
      simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
      intro h01 h23 hrel
      have h01' : ys 0 = ys 1 := by simpa using h01
      have h23' : ys 2 = ys 3 := by simpa using h23
      by_cases ht : tag = 1
      · simp only [relF, ht, ↓reduceIte, BoundedFormula.realize_bdEqual, Function.comp_apply,
          Term.realize_var, Sum.elim_inr] at hrel ⊢
        rw [← h01', ← h23']; exact hrel
      · simp only [relF, ht, ↓reduceIte, Term.realize_le, Function.comp_apply,
          Term.realize_var, Sum.elim_inr] at hrel ⊢
        rw [← h01', ← h23']; exact hrel
    obtain ⟨w1, hw1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory u₁ (Nat.pair 0 0 : M)
    obtain ⟨f1, hf1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) w1
    obtain ⟨w2, hw2, _⟩ :=
      existsUnique_pairFormula_of_models_peanoTheory (Nat.pair 0 1 : M) (Nat.pair 0 2 : M)
    obtain ⟨f2, hf2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) w2
    obtain ⟨pl1, hpl1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory u₁ (Nat.pair 0 1 : M)
    obtain ⟨fl1, hfl1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag pl1
    obtain ⟨pr1, hpr1, _⟩ :=
      existsUnique_pairFormula_of_models_peanoTheory (Nat.pair 0 0 : M) (Nat.pair 0 2 : M)
    obtain ⟨fr1, hfr1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag pr1
    obtain ⟨f3, hf3, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory fl1 fr1
    obtain ⟨f23, hf23, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory f2 f3
    obtain ⟨a1, ha1, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory f1 f23
    obtain ⟨r2, hr2, _⟩ :=
      existsUnique_pairFormula_of_models_peanoTheory (Nat.pair 0 0 : M) (Nat.pair 0 1 : M)
    obtain ⟨g2, hg2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) r2
    obtain ⟨pl2, hpl2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory u₁ (Nat.pair 0 0 : M)
    obtain ⟨gl2, hgl2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag pl2
    obtain ⟨pr2, hpr2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory v₁ (Nat.pair 0 1 : M)
    obtain ⟨gr2, hgr2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag pr2
    obtain ⟨g3, hg3, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gl2 gr2
    obtain ⟨g23, hg23, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory g2 g3
    obtain ⟨a2, ha2, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory d₁ g23
    obtain ⟨z2, hz2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory u₂ (Nat.pair 0 0 : M)
    obtain ⟨h2c, hh2c, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) z2
    obtain ⟨pr3, hpr3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory v₁ (Nat.pair 0 0 : M)
    obtain ⟨hr3, hhr3, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag pr3
    obtain ⟨h3c, hh3c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory au hr3
    obtain ⟨h23, hh23, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory h2c h3c
    obtain ⟨a3, ha3, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory d₁ h23
    obtain ⟨d23, hd23, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory d₂ imp_c
    obtain ⟨b, hb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory d₁ d23
    have hs1' : substVarFormulaCodeFormula.Realize Empty.elim
        ![0, u₁, (encodeBoundedFormula φ : M), a1] := by
      have k1 := substVarFormulaExplicit_atom (Or.inl rfl)
        (pairFormula_natCast_M (Nat.pair 0 0) (Nat.pair 0 1))
        (pairFormula_eq_natCast_M (&0 : Language.arithmetic.Term (Empty ⊕ Fin 4)) (&1))
        substVarTerm_var_code_M (substVarTerm_var_succ_M u₁ 0) hw1 hf1
      have k2 := substVarFormulaExplicit_atom (Or.inl rfl)
        (pairFormula_natCast_M (Nat.pair 0 2) (Nat.pair 0 3))
        (pairFormula_eq_natCast_M (&2 : Language.arithmetic.Term (Empty ⊕ Fin 4)) (&3))
        (substVarTerm_var_succ_M u₁ 1) (substVarTerm_var_succ_M u₁ 2) hw2 hf2
      have kl := substVarFormulaExplicit_atom htag
        (pairFormula_natCast_M (Nat.pair 0 0) (Nat.pair 0 2)) (hcode_rel (&0) (&2))
        substVarTerm_var_code_M (substVarTerm_var_succ_M u₁ 1) hpl1 hfl1
      have kr := substVarFormulaExplicit_atom htag
        (pairFormula_natCast_M (Nat.pair 0 1) (Nat.pair 0 3)) (hcode_rel (&1) (&3))
        (substVarTerm_var_succ_M u₁ 0) (substVarTerm_var_succ_M u₁ 2) hpr1 hfr1
      have k3 := substVarFormulaExplicit_imp
        (impCodeFormula_encode_M (relF (&0) (&2)) (relF (&1) (&3)))
        kl kr hf3
      have k23 := substVarFormulaExplicit_imp
        (impCodeFormula_encode_M ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 4)) =' &3)
          (relF (&0) (&2) ⟹ relF (&1) (&3)))
        k2 k3 hf23
      exact substVarFormulaExplicit_imp
        (impCodeFormula_encode_M ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 4)) =' &1)
          (((&2 : Language.arithmetic.Term (Empty ⊕ Fin 4)) =' &3) ⟹
            (relF (&0) (&2) ⟹ relF (&1) (&3))))
        k1 k23 ha1
    have hs2' : substVarFormulaCodeFormula.Realize Empty.elim ![0, v₁, a1, a2] := by
      have k1 := substVarFormulaExplicit_atom (Or.inl rfl) hw1 hf1
        (substVarTermExplicit_of_isTermCode0 hu₁) substVarTerm_var_code_M hq₁ hd₁
      have k2 := substVarFormulaExplicit_atom (Or.inl rfl) hw2 hf2
        (substVarTerm_var_succ_M v₁ 0) (substVarTerm_var_succ_M v₁ 1) hr2 hg2
      have kl := substVarFormulaExplicit_atom htag hpl1 hfl1
        (substVarTermExplicit_of_isTermCode0 hu₁) (substVarTerm_var_succ_M v₁ 0) hpl2 hgl2
      have kr := substVarFormulaExplicit_atom htag hpr1 hfr1
        substVarTerm_var_code_M (substVarTerm_var_succ_M v₁ 1) hpr2 hgr2
      exact substVarFormulaExplicit_imp ha1 k1
        (substVarFormulaExplicit_imp hf23 k2 (substVarFormulaExplicit_imp hf3 kl kr hg3) hg23) ha2
    have hs3' : substVarFormulaCodeFormula.Realize Empty.elim ![0, u₂, a2, a3] := by
      have k1 := substVarFormulaExplicit_atom (Or.inl rfl) hq₁ hd₁
        (substVarTermExplicit_of_isTermCode0 (k := 0) (s := u₂) hu₁)
        (substVarTermExplicit_of_isTermCode0 (k := 0) (s := u₂) hv₁) hq₁ hd₁
      have k2 := substVarFormulaExplicit_atom (Or.inl rfl) hr2 hg2
        substVarTerm_var_code_M (substVarTerm_var_succ_M u₂ 0) hz2 hh2c
      have kl := substVarFormulaExplicit_atom htag hpl2 hgl2
        (substVarTermExplicit_of_isTermCode0 hu₁) substVarTerm_var_code_M hpu hau
      have kr := substVarFormulaExplicit_atom htag hpr2 hgr2
        (substVarTermExplicit_of_isTermCode0 hv₁) (substVarTerm_var_succ_M u₂ 0) hpr3 hhr3
      exact substVarFormulaExplicit_imp ha2 k1
        (substVarFormulaExplicit_imp hg23 k2 (substVarFormulaExplicit_imp hg3 kl kr hh3c) hh23) ha3
    have hs4' : substVarFormulaCodeFormula.Realize Empty.elim ![0, v₂, a3, b] := by
      have k1 := substVarFormulaExplicit_atom (Or.inl rfl) hq₁ hd₁
        (substVarTermExplicit_of_isTermCode0 (k := 0) (s := v₂) hu₁)
        (substVarTermExplicit_of_isTermCode0 (k := 0) (s := v₂) hv₁) hq₁ hd₁
      have k2 := substVarFormulaExplicit_atom (Or.inl rfl) hz2 hh2c
        (substVarTermExplicit_of_isTermCode0 hu₂) substVarTerm_var_code_M hq₂ hd₂
      have kl := substVarFormulaExplicit_atom htag hpu hau
        (substVarTermExplicit_of_isTermCode0 (k := 0) (s := v₂) hu₁)
        (substVarTermExplicit_of_isTermCode0 (k := 0) (s := v₂) hu₂) hpu hau
      have kr := substVarFormulaExplicit_atom htag hpr3 hhr3
        (substVarTermExplicit_of_isTermCode0 hv₁) substVarTerm_var_code_M hpv hav
      exact substVarFormulaExplicit_imp ha3 k1
        (substVarFormulaExplicit_imp hh23 k2 (substVarFormulaExplicit_imp hh3c kl kr himp) hd23) hb
    have hprov := realize_provFormula_subst4_terms φ hmod hu₁ hv₁ hu₂ hv₂ hs1' hs2' hs3' hs4'
    exact peanoPresentation.realize_provFormula_mp hd23
      (peanoPresentation.realize_provFormula_mp hb hprov h1') h2'
  refine ⟨fun i₁ hi₁ ↦ hdir hs₁ ht₁ hs₂ ht₂ hp₁ he₁ hp₂ he₂ hps has hpt hat hi₁ h1 h2,
    fun i₂ hi₂ ↦ ?_⟩
  obtain ⟨q₁, hq₁, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t₁ s₁
  obtain ⟨d₁, hd₁, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) q₁
  obtain ⟨q₂, hq₂, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t₂ s₂
  obtain ⟨d₂, hd₂, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) q₂
  exact hdir ht₁ hs₁ ht₂ hs₂ hq₁ hd₁ hq₂ hd₂ hpt hat hps has hi₂
    (realize_provFormula_eq_symm hs₁ ht₁ hp₁ he₁ hq₁ hd₁ h1)
    (realize_provFormula_eq_symm hs₂ ht₂ hp₂ he₂ hq₂ hd₂ h2)

/-- **Internalized numeral addition**: in any compatible `M ⊨ peanoTheory`, `peanoTheory`
internally proves `num(a) + num(b) = num(a + b)` for all (possibly nonstandard) `a, b : M`. -/
theorem realize_provFormula_numeral_add {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b sa sb sab p_add t_add p_eq eq_c : M}
    (hsa : numeralCodeFormula.Realize Empty.elim ![a, sa])
    (hsb : numeralCodeFormula.Realize Empty.elim ![b, sb])
    (hsab : numeralCodeFormula.Realize Empty.elim ![a + b, sab])
    (hp_add : pairFormula.Realize Empty.elim ![sa, sb, p_add])
    (ht_add : pairFormula.Realize Empty.elim ![1 + 1 + 1, p_add, t_add])
    (hp_eq : pairFormula.Realize Empty.elim ![t_add, sab, p_eq])
    (heq : pairFormula.Realize Empty.elim ![1, p_eq, eq_c]) :
    peanoPresentation.provFormula.Realize Empty.elim ![eq_c] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let indF : Language.arithmetic.BoundedFormula Empty 2 :=
    ∀' ∀' ∀' ∀' ∀' ∀' ∀'
      (numeralCodeFormula.substBound ![&0, &2] ⟹
       numeralCodeFormula.substBound ![&1, &3] ⟹
       numeralCodeFormula.substBound ![&0 + &1, &4] ⟹
       pairFormula.substBound ![&2, &3, &5] ⟹
       pairFormula.substBound ![1 + 1 + 1, &5, &6] ⟹
       pairFormula.substBound ![&6, &4, &7] ⟹
       pairFormula.substBound ![1, &7, &8] ⟹
       peanoPresentation.provFormula.substBound ![&8])
  have hindF : ∀ y : M, indF.Realize Empty.elim (Fin.snoc ![a] y) ↔
      ∀ sa' sb' sab' p1 t1 p2 e2 : M,
        numeralCodeFormula.Realize Empty.elim ![a, sa'] →
        numeralCodeFormula.Realize Empty.elim ![y, sb'] →
        numeralCodeFormula.Realize Empty.elim ![a + y, sab'] →
        pairFormula.Realize Empty.elim ![sa', sb', p1] →
        pairFormula.Realize Empty.elim ![1 + 1 + 1, p1, t1] →
        pairFormula.Realize Empty.elim ![t1, sab', p2] →
        pairFormula.Realize Empty.elim ![1, p2, e2] →
        peanoPresentation.provFormula.Realize Empty.elim ![e2] := fun y ↦ by
    simp only [indF, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_substBound]
    refine forall_congr' fun sa' ↦ forall_congr' fun sb' ↦ forall_congr' fun sab' ↦
      forall_congr' fun p1 ↦ forall_congr' fun t1 ↦ forall_congr' fun p2 ↦
      forall_congr' fun e2 ↦ imp_congr ?_ (imp_congr ?_ (imp_congr ?_ (imp_congr ?_
        (imp_congr ?_ (imp_congr ?_ (imp_congr ?_ ?_))))))
    · refine iff_of_eq (congrArg (numeralCodeFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (numeralCodeFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (numeralCodeFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (peanoPresentation.provFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i; simp
  have hbase : indF.Realize Empty.elim (Fin.snoc ![a] 0) :=
    (hindF 0).mpr fun sa' s0 sa0 p1 t1 p2 e2 hsa' hs0 hsa0 hp1 ht1 hp2 he2 ↦ by
      have hs0_eq : s0 = (Nat.pair 1 0 : M) := uniq_eq_M
        (existsUnique_numeralCodeFormula_of_models_peanoTheory 0) hs0
        realize_numeralCodeFormula_zero
      subst hs0_eq
      rw [add_zero] at hsa0
      have hsa0_eq : sa0 = sa' := uniq_eq_M
        (existsUnique_numeralCodeFormula_of_models_peanoTheory a) hsa0 hsa'
      subst hsa0_eq
      let φ0 : Language.arithmetic.BoundedFormula Empty 1 := ((&0 + 0) =' &0)
      have hmod0 : peanoTheory ⊨ᵇ ∀' φ0 := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
        rw [ArithTheoryPresentation.realize_all1_M]; intro x; simp [φ0]
      have hsub : SubstNumVec ![a] (encodeBoundedFormula φ0 : M) e2 :=
        substNumVec_equal_std
          (termSubstNumVec_bin_std_add (termSubstNumVec_var ![a] 0 hsa')
            (termSubstNumVec_zero_code ![a]) hp1 ht1)
          (termSubstNumVec_var ![a] 0 hsa') hp2 he2
      exact realize_provFormula_of_models_substNumVec φ0 ![a] hmod0 hsub
  have hstep : ∀ y : M, indF.Realize Empty.elim (Fin.snoc ![a] y) →
      indF.Realize Empty.elim (Fin.snoc ![a] (y + 1)) := fun y hy ↦
    (hindF (y + 1)).mpr fun sa' sy1 say1 p1 t1 p2 e2 hsa' hsy1 hsay1 hp1 ht1 hp2 he2 ↦ by
      obtain ⟨sy, hsy, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory y
      obtain ⟨say, hsay, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (a + y)
      obtain ⟨py1, hpy1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sy (Nat.pair 2 0 : M)
      obtain ⟨ty1, hty1, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) py1
      have hsy1_eq : sy1 = ty1 := uniq_eq_M
        (existsUnique_numeralCodeFormula_of_models_peanoTheory (y + 1)) hsy1
        (realize_numeralCodeFormula_succ hsy hpy1 hty1)
      subst hsy1_eq
      obtain ⟨pay1, hpay1, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory say (Nat.pair 2 0 : M)
      obtain ⟨tay1, htay1, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) pay1
      have hsay1_eq : say1 = tay1 := uniq_eq_M
        (existsUnique_numeralCodeFormula_of_models_peanoTheory (a + y + 1))
        (by rwa [← add_assoc] at hsay1)
        (realize_numeralCodeFormula_succ hsay hpay1 htay1)
      subst hsay1_eq
      obtain ⟨p_ay, hp_ay, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sa' sy
      obtain ⟨t_ay, ht_ay, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p_ay
      obtain ⟨pe_ay, hpe_ay, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t_ay say
      obtain ⟨e_ay, he_ay, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_ay
      have hih := (hindF y).mp hy sa' sy say p_ay t_ay pe_ay e_ay hsa' hsy hsay hp_ay ht_ay hpe_ay
        he_ay
      obtain ⟨p_ay1, hp_ay1, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory t_ay (Nat.pair 2 0 : M)
      obtain ⟨t_ay1, ht_ay1, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p_ay1
      obtain ⟨pe_assoc, hpe_assoc, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t1 t_ay1
      obtain ⟨e_assoc, he_assoc, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_assoc
      let φa : Language.arithmetic.BoundedFormula Empty 2 :=
        ((&0 + (&1 + 1)) =' ((&0 + &1) + 1))
      have hmoda : peanoTheory ⊨ᵇ ∀' ∀' φa := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
        change N ⊨ BoundedFormula.alls φa
        rw [realize_alls_iff]; intro ys
        simp only [φa, BoundedFormula.realize_bdEqual, realize_add, realize_one,
          Function.comp_apply, Term.realize_var, Sum.elim_inr]
        exact (add_assoc (ys 0) (ys 1) 1).symm
      have hsub_a : SubstNumVec ![a, y] (encodeBoundedFormula φa : M) e_assoc :=
        substNumVec_equal_std
          (termSubstNumVec_bin_std_add (termSubstNumVec_var ![a, y] 0 hsa')
            (termSubstNumVec_bin_std_add (termSubstNumVec_var ![a, y] 1 hsy)
              (termSubstNumVec_one_code ![a, y]) hpy1 hty1) hp1 ht1)
          (termSubstNumVec_bin_std_add
            (termSubstNumVec_bin_std_add (termSubstNumVec_var ![a, y] 0 hsa')
              (termSubstNumVec_var ![a, y] 1 hsy) hp_ay ht_ay)
            (termSubstNumVec_one_code ![a, y]) hp_ay1 ht_ay1) hpe_assoc he_assoc
      have hprov_assoc := realize_provFormula_of_models_substNumVec φa ![a, y] hmoda hsub_a
      obtain ⟨pe_11, hpe_11, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory (Nat.pair 2 0 : M) (Nat.pair 2 0 : M)
      obtain ⟨e_11, he_11, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_11
      have htc_1 : isTermCodeFormula.Realize Empty.elim ![0, (Nat.pair 2 0 : M)] :=
        isTermCodeFormula_const (Or.inr (by simpa using pairFormula_tag2_natCast_M (M := M) 0))
      have hprov_11 := realize_provFormula_eq_refl htc_1 hpe_11 he_11
      have htc_sa := isTermCodeFormula_of_numeralCode (0 : M) hsa'
      have htc_sy := isTermCodeFormula_of_numeralCode (0 : M) hsy
      have htc_say := isTermCodeFormula_of_numeralCode (0 : M) hsay
      have htc_tay := isTermCodeFormula_bin (Or.inl rfl) htc_sa htc_sy hp_ay ht_ay
      obtain ⟨pe_cong, hpe_cong, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t_ay1 say1
      obtain ⟨e_cong, he_cong, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_cong
      have hprov_cong := realize_provFormula_bin_cong (Or.inl rfl) htc_tay htc_say htc_1 htc_1
        hpe_ay he_ay hpe_11 he_11 hp_ay1 ht_ay1 hpay1 htay1 hpe_cong he_cong hih hprov_11
      have htc_t1 := isTermCodeFormula_bin (Or.inl rfl) htc_sa
        (isTermCodeFormula_bin (Or.inl rfl) htc_sy htc_1 hpy1 hty1) hp1 ht1
      have htc_tay1 := isTermCodeFormula_bin (Or.inl rfl) htc_tay htc_1 hp_ay1 ht_ay1
      have htc_say1 := isTermCodeFormula_bin (Or.inl rfl) htc_say htc_1 hpay1 htay1
      exact realize_provFormula_eq_trans htc_t1 htc_tay1 htc_say1
        hpe_assoc he_assoc hpe_cong he_cong hp2 he2 hprov_assoc hprov_cong
  exact (hindF b).mp (ArithTheoryPresentation.pa_induction indF ![a] hbase hstep b) sa sb sab p_add
    t_add p_eq eq_c hsa hsb hsab hp_add ht_add hp_eq heq

/-- **Internalized numeral multiplication**: in any compatible `M ⊨ peanoTheory`, `peanoTheory`
internally proves `num(a) * num(b) = num(a * b)` for all (possibly nonstandard) `a, b : M`. -/
theorem realize_provFormula_numeral_mul {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b sa sb sab p_mul t_mul p_eq eq_c : M}
    (hsa : numeralCodeFormula.Realize Empty.elim ![a, sa])
    (hsb : numeralCodeFormula.Realize Empty.elim ![b, sb])
    (hsab : numeralCodeFormula.Realize Empty.elim ![a * b, sab])
    (hp_mul : pairFormula.Realize Empty.elim ![sa, sb, p_mul])
    (ht_mul : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, p_mul, t_mul])
    (hp_eq : pairFormula.Realize Empty.elim ![t_mul, sab, p_eq])
    (heq : pairFormula.Realize Empty.elim ![1, p_eq, eq_c]) :
    peanoPresentation.provFormula.Realize Empty.elim ![eq_c] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let indF : Language.arithmetic.BoundedFormula Empty 2 :=
    ∀' ∀' ∀' ∀' ∀' ∀' ∀'
      (numeralCodeFormula.substBound ![&0, &2] ⟹
       numeralCodeFormula.substBound ![&1, &3] ⟹
       numeralCodeFormula.substBound ![&0 * &1, &4] ⟹
       pairFormula.substBound ![&2, &3, &5] ⟹
       pairFormula.substBound ![1 + 1 + 1 + 1, &5, &6] ⟹
       pairFormula.substBound ![&6, &4, &7] ⟹
       pairFormula.substBound ![1, &7, &8] ⟹
       peanoPresentation.provFormula.substBound ![&8])
  have hindF : ∀ y : M, indF.Realize Empty.elim (Fin.snoc ![a] y) ↔
      ∀ sa' sb' sab' p1 t1 p2 e2 : M,
        numeralCodeFormula.Realize Empty.elim ![a, sa'] →
        numeralCodeFormula.Realize Empty.elim ![y, sb'] →
        numeralCodeFormula.Realize Empty.elim ![a * y, sab'] →
        pairFormula.Realize Empty.elim ![sa', sb', p1] →
        pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, p1, t1] →
        pairFormula.Realize Empty.elim ![t1, sab', p2] →
        pairFormula.Realize Empty.elim ![1, p2, e2] →
        peanoPresentation.provFormula.Realize Empty.elim ![e2] := fun y ↦ by
    simp only [indF, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_substBound]
    refine forall_congr' fun sa' ↦ forall_congr' fun sb' ↦ forall_congr' fun sab' ↦
      forall_congr' fun p1 ↦ forall_congr' fun t1 ↦ forall_congr' fun p2 ↦
      forall_congr' fun e2 ↦ imp_congr ?_ (imp_congr ?_ (imp_congr ?_ (imp_congr ?_
        (imp_congr ?_ (imp_congr ?_ (imp_congr ?_ ?_))))))
    · refine iff_of_eq (congrArg (numeralCodeFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (numeralCodeFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (numeralCodeFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (peanoPresentation.provFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i; simp
  have hbase : indF.Realize Empty.elim (Fin.snoc ![a] 0) :=
    (hindF 0).mpr fun sa' s0 sa0 p1 t1 p2 e2 hsa' hs0 hsa0 hp1 ht1 hp2 he2 ↦ by
      have hs0_eq : s0 = (Nat.pair 1 0 : M) := uniq_eq_M
        (existsUnique_numeralCodeFormula_of_models_peanoTheory 0) hs0
        realize_numeralCodeFormula_zero
      subst hs0_eq
      rw [mul_zero] at hsa0
      have hsa0_eq : sa0 = (Nat.pair 1 0 : M) := uniq_eq_M
        (existsUnique_numeralCodeFormula_of_models_peanoTheory 0) hsa0
        realize_numeralCodeFormula_zero
      subst hsa0_eq
      let φ0 : Language.arithmetic.BoundedFormula Empty 1 := ((&0 * 0) =' 0)
      have hmod0 : peanoTheory ⊨ᵇ ∀' φ0 := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
        rw [ArithTheoryPresentation.realize_all1_M]; intro x; simp [φ0]
      have hsub : SubstNumVec ![a] (encodeBoundedFormula φ0 : M) e2 :=
        substNumVec_equal_std
          (termSubstNumVec_bin_std_mul (termSubstNumVec_var ![a] 0 hsa')
            (termSubstNumVec_zero_code ![a]) hp1 ht1)
          (termSubstNumVec_zero_code ![a]) hp2 he2
      exact realize_provFormula_of_models_substNumVec φ0 ![a] hmod0 hsub
  have hstep : ∀ y : M, indF.Realize Empty.elim (Fin.snoc ![a] y) →
      indF.Realize Empty.elim (Fin.snoc ![a] (y + 1)) := fun y hy ↦
    (hindF (y + 1)).mpr fun sa' sy1 say1 p1 t1 p2 e2 hsa' hsy1 hsay1 hp1 ht1 hp2 he2 ↦ by
      obtain ⟨sy, hsy, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory y
      obtain ⟨say, hsay, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (a * y)
      obtain ⟨py1, hpy1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sy (Nat.pair 2 0 : M)
      obtain ⟨ty1, hty1, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) py1
      have hsy1_eq : sy1 = ty1 := uniq_eq_M
        (existsUnique_numeralCodeFormula_of_models_peanoTheory (y + 1)) hsy1
        (realize_numeralCodeFormula_succ hsy hpy1 hty1)
      subst hsy1_eq
      obtain ⟨p_ay, hp_ay, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sa' sy
      obtain ⟨t_ay, ht_ay, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) p_ay
      obtain ⟨pe_ay, hpe_ay, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t_ay say
      obtain ⟨e_ay, he_ay, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_ay
      have hih := (hindF y).mp hy sa' sy say p_ay t_ay pe_ay e_ay hsa' hsy hsay hp_ay ht_ay hpe_ay
        he_ay
      obtain ⟨p_d, hp_d, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t_ay sa'
      obtain ⟨t_d, ht_d, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p_d
      obtain ⟨pe_dist, hpe_dist, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t1 t_d
      obtain ⟨e_dist, he_dist, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_dist
      let φd : Language.arithmetic.BoundedFormula Empty 2 :=
        ((&0 * (&1 + 1)) =' ((&0 * &1) + &0))
      have hmodd : peanoTheory ⊨ᵇ ∀' ∀' φd := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
        change N ⊨ BoundedFormula.alls φd
        rw [realize_alls_iff]; intro ys
        simp only [φd, BoundedFormula.realize_bdEqual, realize_add, realize_mul,
          realize_one, Function.comp_apply, Term.realize_var, Sum.elim_inr]
        rw [mul_add, mul_one]
      have hsub_d : SubstNumVec ![a, y] (encodeBoundedFormula φd : M) e_dist :=
        substNumVec_equal_std
          (termSubstNumVec_bin_std_mul (termSubstNumVec_var ![a, y] 0 hsa')
            (termSubstNumVec_bin_std_add (termSubstNumVec_var ![a, y] 1 hsy)
              (termSubstNumVec_one_code ![a, y]) hpy1 hty1) hp1 ht1)
          (termSubstNumVec_bin_std_add
            (termSubstNumVec_bin_std_mul (termSubstNumVec_var ![a, y] 0 hsa')
              (termSubstNumVec_var ![a, y] 1 hsy) hp_ay ht_ay)
            (termSubstNumVec_var ![a, y] 0 hsa') hp_d ht_d) hpe_dist he_dist
      have hprov_dist := realize_provFormula_of_models_substNumVec φd ![a, y] hmodd hsub_d
      obtain ⟨p_s, hp_s, _⟩ := existsUnique_pairFormula_of_models_peanoTheory say sa'
      obtain ⟨t_s, ht_s, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p_s
      obtain ⟨pe_aa, hpe_aa, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sa' sa'
      obtain ⟨e_aa, he_aa, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_aa
      have htc_sa := isTermCodeFormula_of_numeralCode (0 : M) hsa'
      have htc_sy := isTermCodeFormula_of_numeralCode (0 : M) hsy
      have htc_say := isTermCodeFormula_of_numeralCode (0 : M) hsay
      have htc_1 : isTermCodeFormula.Realize Empty.elim ![0, (Nat.pair 2 0 : M)] :=
        isTermCodeFormula_const (Or.inr (by simpa using pairFormula_tag2_natCast_M (M := M) 0))
      have htc_tay := isTermCodeFormula_bin (Or.inr rfl) htc_sa htc_sy hp_ay ht_ay
      have hprov_aa := realize_provFormula_eq_refl htc_sa hpe_aa he_aa
      obtain ⟨pe_cong, hpe_cong, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t_d t_s
      obtain ⟨e_cong, he_cong, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_cong
      have hprov_cong := realize_provFormula_bin_cong (Or.inl rfl) htc_tay htc_say htc_sa htc_sa
        hpe_ay he_ay hpe_aa he_aa hp_d ht_d hp_s ht_s hpe_cong he_cong hih hprov_aa
      obtain ⟨pe_add, hpe_add, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t_s say1
      obtain ⟨e_add, he_add, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_add
      have hsay1' : numeralCodeFormula.Realize Empty.elim ![a * y + a, say1] := by
        rwa [mul_add, mul_one] at hsay1
      have hprov_add := realize_provFormula_numeral_add hsay hsa' hsay1' hp_s ht_s hpe_add he_add
      have htc_t1 := isTermCodeFormula_bin (Or.inr rfl) htc_sa
        (isTermCodeFormula_bin (Or.inl rfl) htc_sy htc_1 hpy1 hty1) hp1 ht1
      have htc_td := isTermCodeFormula_bin (Or.inl rfl) htc_tay htc_sa hp_d ht_d
      have htc_ts := isTermCodeFormula_bin (Or.inl rfl) htc_say htc_sa hp_s ht_s
      have htc_say1 := isTermCodeFormula_of_numeralCode (0 : M) hsay1
      obtain ⟨pe_mid, hpe_mid, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t1 t_s
      obtain ⟨e_mid, he_mid, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_mid
      have hprov_mid := realize_provFormula_eq_trans htc_t1 htc_td htc_ts
        hpe_dist he_dist hpe_cong he_cong hpe_mid he_mid hprov_dist hprov_cong
      exact realize_provFormula_eq_trans htc_t1 htc_ts htc_say1
        hpe_mid he_mid hpe_add he_add hp2 he2 hprov_mid hprov_add
  exact (hindF b).mp (ArithTheoryPresentation.pa_induction indF ![a] hbase hstep b) sa sb sab p_mul
    t_mul p_eq eq_c hsa hsb hsab hp_mul ht_mul hp_eq heq

/-- **Internalized closed-term evaluation**: for every `k`-ary term `t` and vector `xs : Fin k → M`
in any compatible `M ⊨ peanoTheory`, `peanoTheory` internally proves
`t[num(xs)] = num(t.realize xs)`. -/
theorem realize_provFormula_term_eval {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ} (xs : Fin k → M)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) {ts tv p eq_c : M}
    (hts : TermSubstNumVec xs (encodeTerm t : M) ts)
    (htv : numeralCodeFormula.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs), tv])
    (hp : pairFormula.Realize Empty.elim ![ts, tv, p])
    (heq : pairFormula.Realize Empty.elim ![1, p, eq_c]) :
    peanoPresentation.provFormula.Realize Empty.elim ![eq_c] := by
  induction t generalizing ts tv p eq_c with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp only [Term.realize_var, Sum.elim_inr] at htv
    have hts_eq : ts = tv := uniq_eq_M (existsUnique_termSubstNumVec xs _) hts
      (termSubstNumVec_var xs i htv)
    subst hts_eq
    exact realize_provFormula_eq_refl (isTermCodeFormula_of_numeralCode (0 : M) htv) hp heq
  | func f as ih =>
    rcases f with f | f; swap; · exact f.elim
    cases f with
    | zero =>
      have hts_eq : ts = (Nat.pair 1 0 : M) := uniq_eq_M (existsUnique_termSubstNumVec xs _) hts
        (termSubstNumVec_zero_code xs)
      have hval : (Term.func (.inl .zero) as : Language.arithmetic.Term (Empty ⊕ Fin k)).realize
          (Sum.elim Empty.elim xs) = 0 := by
        have h0 : Term.func (L := Language.arithmetic) (.inl .zero) as = 0 := by
          change Term.func (L := Language.arithmetic) (.inl .zero) as =
            Term.func (L := Language.arithmetic) (.inl .zero) ![]
          congr 1; ext i; exact i.elim0
        rw [h0, realize_zero]
      rw [hval] at htv
      have htv_eq : tv = (Nat.pair 1 0 : M) := uniq_eq_M
        (existsUnique_numeralCodeFormula_of_models_peanoTheory 0) htv
        realize_numeralCodeFormula_zero
      subst hts_eq; subst htv_eq
      exact realize_provFormula_eq_refl (isTermCodeFormula_of_numeralCode (0 : M) htv) hp heq
    | one =>
      have hts_eq : ts = (Nat.pair 2 0 : M) := uniq_eq_M (existsUnique_termSubstNumVec xs _) hts
        (termSubstNumVec_one_code xs)
      have hval : (Term.func (.inl .one) as : Language.arithmetic.Term (Empty ⊕ Fin k)).realize
          (Sum.elim Empty.elim xs) = 1 := by
        have h1 : Term.func (L := Language.arithmetic) (.inl .one) as = 1 := by
          change Term.func (L := Language.arithmetic) (.inl .one) as =
            Term.func (L := Language.arithmetic) (.inl .one) ![]
          congr 1; ext i; exact i.elim0
        rw [h1, realize_one]
      rw [hval] at htv
      obtain ⟨p01, hp01, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory (Nat.pair 1 0 : M) (Nat.pair 2 0 : M)
      obtain ⟨t01, ht01, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p01
      have htv_eq : tv = t01 := uniq_eq_M
        (existsUnique_numeralCodeFormula_of_models_peanoTheory (0 + 1 : M))
        (by rwa [zero_add])
        (realize_numeralCodeFormula_succ realize_numeralCodeFormula_zero hp01 ht01)
      subst hts_eq
      rw [htv_eq] at hp
      let σ1 : Language.arithmetic.Sentence := ((1 : Language.arithmetic.Term _) =' (0 + 1))
      have hmod1 : peanoTheory ⊨ᵇ σ1 := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
        change N ⊨ BoundedFormula.alls σ1
        rw [realize_alls_iff]; intro _
        simp only [σ1, BoundedFormula.realize_bdEqual, realize_add, realize_zero, realize_one,
          zero_add]
      have hcode_eq : eq_c = (encodeSentence σ1 : M) := by
        have hp01' := pairFormula_natCast_M (M := M) (Nat.pair 1 0) (Nat.pair 2 0)
        have ht01' := pairFormula_tag3_natCast_M (M := M) (Nat.pair (Nat.pair 1 0) (Nat.pair 2 0))
        have h1 : p01 = (Nat.pair (Nat.pair 1 0) (Nat.pair 2 0) : M) := uniq_eq_M
          (existsUnique_pairFormula_of_models_peanoTheory _ _) hp01 hp01'
        subst h1
        have h2 : t01 = (Nat.pair 3 (Nat.pair (Nat.pair 1 0) (Nat.pair 2 0)) : M) := uniq_eq_M
          (existsUnique_pairFormula_of_models_peanoTheory _ _) ht01 ht01'
        subst h2
        have h3 : p = (Nat.pair (Nat.pair 2 0)
            (Nat.pair 3 (Nat.pair (Nat.pair 1 0) (Nat.pair 2 0))) : M) := uniq_eq_M
          (existsUnique_pairFormula_of_models_peanoTheory _ _) hp (pairFormula_natCast_M _ _)
        subst h3
        have heq1 : pairFormula.Realize Empty.elim
            ![(1 : M),
              (Nat.pair (Nat.pair 2 0) (Nat.pair 3 (Nat.pair (Nat.pair 1 0) (Nat.pair 2 0))) : M),
              (encodeSentence σ1 : M)] := by
          rw [encodeSentence_def]
          exact pairFormula_eq_natCast_M (1 : Language.arithmetic.Term (Empty ⊕ Fin 0)) (0 + 1)
        exact uniq_eq_M (existsUnique_pairFormula_of_models_peanoTheory (1 : M) _) heq heq1
      rw [hcode_eq]
      exact realize_provFormula_of_peanoModels hmod1
    | add =>
      have hval : (Term.func (.inl .add) as : Language.arithmetic.Term (Empty ⊕ Fin k)).realize
          (Sum.elim Empty.elim xs) =
          (as 0).realize (Sum.elim Empty.elim xs) + (as 1).realize (Sum.elim Empty.elim xs) := by
        have ha : Term.func (L := Language.arithmetic) (.inl .add) as = as 0 + as 1 := by
          change Term.func (L := Language.arithmetic) (.inl .add) as =
            Term.func (L := Language.arithmetic) (.inl .add) ![as 0, as 1]
          congr 1; ext i; fin_cases i <;> rfl
        rw [ha, realize_add]
      rw [hval] at htv
      obtain ⟨s₀, hs₀, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm (as 0) : M)
      obtain ⟨s₁, hs₁, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm (as 1) : M)
      obtain ⟨v₀, hv₀, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory
        ((as 0).realize (Sum.elim Empty.elim xs))
      obtain ⟨v₁, hv₁, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory
        ((as 1).realize (Sum.elim Empty.elim xs))
      obtain ⟨ps, hps, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₀ s₁
      obtain ⟨ts', hts', _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) ps
      have hts_eq : ts = ts' := uniq_eq_M (existsUnique_termSubstNumVec xs _) hts
        (termSubstNumVec_bin_std_add (t₁ := as 0) (t₂ := as 1) hs₀ hs₁ hps hts')
      subst hts_eq
      obtain ⟨pe₀, hpe₀, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₀ v₀
      obtain ⟨e₀, he₀, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe₀
      obtain ⟨pe₁, hpe₁, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₁ v₁
      obtain ⟨e₁, he₁, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe₁
      have hih0 := ih 0 hs₀ hv₀ hpe₀ he₀
      have hih1 := ih 1 hs₁ hv₁ hpe₁ he₁
      obtain ⟨pv, hpv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory v₀ v₁
      obtain ⟨tv_sum, htv_sum, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) pv
      obtain ⟨pe_c, hpe_c, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ts tv_sum
      obtain ⟨e_c, he_c, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_c
      obtain ⟨pe_a, hpe_a, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tv_sum tv
      obtain ⟨e_a, he_a, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_a
      have htc_s0 := termSubstNumVec_isTermCode0 xs (as 0) hs₀
      have htc_s1 := termSubstNumVec_isTermCode0 xs (as 1) hs₁
      have htc_v0 := isTermCodeFormula_of_numeralCode (0 : M) hv₀
      have htc_v1 := isTermCodeFormula_of_numeralCode (0 : M) hv₁
      have hcong := realize_provFormula_bin_cong (Or.inl rfl) htc_s0 htc_v0 htc_s1 htc_v1
        hpe₀ he₀ hpe₁ he₁ hps hts' hpv htv_sum hpe_c he_c hih0 hih1
      have hadd := realize_provFormula_numeral_add hv₀ hv₁ htv hpv htv_sum hpe_a he_a
      exact realize_provFormula_eq_trans
        (isTermCodeFormula_bin (Or.inl rfl) htc_s0 htc_s1 hps hts')
        (isTermCodeFormula_bin (Or.inl rfl) htc_v0 htc_v1 hpv htv_sum)
        (isTermCodeFormula_of_numeralCode (0 : M) htv) hpe_c he_c hpe_a he_a hp heq hcong hadd
    | mul =>
      have hval : (Term.func (.inl .mul) as : Language.arithmetic.Term (Empty ⊕ Fin k)).realize
          (Sum.elim Empty.elim xs) =
          (as 0).realize (Sum.elim Empty.elim xs) * (as 1).realize (Sum.elim Empty.elim xs) := by
        have hm : Term.func (L := Language.arithmetic) (.inl .mul) as = as 0 * as 1 := by
          change Term.func (L := Language.arithmetic) (.inl .mul) as =
            Term.func (L := Language.arithmetic) (.inl .mul) ![as 0, as 1]
          congr 1; ext i; fin_cases i <;> rfl
        rw [hm, realize_mul]
      rw [hval] at htv
      obtain ⟨s₀, hs₀, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm (as 0) : M)
      obtain ⟨s₁, hs₁, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm (as 1) : M)
      obtain ⟨v₀, hv₀, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory
        ((as 0).realize (Sum.elim Empty.elim xs))
      obtain ⟨v₁, hv₁, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory
        ((as 1).realize (Sum.elim Empty.elim xs))
      obtain ⟨ps, hps, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₀ s₁
      obtain ⟨ts', hts', _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) ps
      have hts_eq : ts = ts' := uniq_eq_M (existsUnique_termSubstNumVec xs _) hts
        (termSubstNumVec_bin_std_mul (t₁ := as 0) (t₂ := as 1) hs₀ hs₁ hps hts')
      subst hts_eq
      obtain ⟨pe₀, hpe₀, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₀ v₀
      obtain ⟨e₀, he₀, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe₀
      obtain ⟨pe₁, hpe₁, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₁ v₁
      obtain ⟨e₁, he₁, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe₁
      have hih0 := ih 0 hs₀ hv₀ hpe₀ he₀
      have hih1 := ih 1 hs₁ hv₁ hpe₁ he₁
      obtain ⟨pv, hpv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory v₀ v₁
      obtain ⟨tv_prod, htv_prod, _⟩ :=
        existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) pv
      obtain ⟨pe_c, hpe_c, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ts tv_prod
      obtain ⟨e_c, he_c, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_c
      obtain ⟨pe_m, hpe_m, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tv_prod tv
      obtain ⟨e_m, he_m, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_m
      have htc_s0 := termSubstNumVec_isTermCode0 xs (as 0) hs₀
      have htc_s1 := termSubstNumVec_isTermCode0 xs (as 1) hs₁
      have htc_v0 := isTermCodeFormula_of_numeralCode (0 : M) hv₀
      have htc_v1 := isTermCodeFormula_of_numeralCode (0 : M) hv₁
      have hcong := realize_provFormula_bin_cong (Or.inr rfl) htc_s0 htc_v0 htc_s1 htc_v1
        hpe₀ he₀ hpe₁ he₁ hps hts' hpv htv_prod hpe_c he_c hih0 hih1
      have hmul := realize_provFormula_numeral_mul hv₀ hv₁ htv hpv htv_prod hpe_m he_m
      exact realize_provFormula_eq_trans
        (isTermCodeFormula_bin (Or.inr rfl) htc_s0 htc_s1 hps hts')
        (isTermCodeFormula_bin (Or.inr rfl) htc_v0 htc_v1 hpv htv_prod)
        (isTermCodeFormula_of_numeralCode (0 : M) htv) hpe_c he_c hpe_m he_m hp heq hcong hmul

/-- Internalized numeral inequality: if `a ≤ b` in a compatible `M ⊨ peanoTheory`, then
`peanoTheory` internally proves `num(a) ≤ num(b)`. -/
theorem realize_provFormula_numeral_le {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b sa sb p le_c : M}
    (hle : a ≤ b)
    (hsa : numeralCodeFormula.Realize Empty.elim ![a, sa])
    (hsb : numeralCodeFormula.Realize Empty.elim ![b, sb])
    (hp : pairFormula.Realize Empty.elim ![sa, sb, p])
    (hle_c : pairFormula.Realize Empty.elim ![1 + 1, p, le_c]) :
    peanoPresentation.provFormula.Realize Empty.elim ![le_c] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨d, rfl⟩ := exists_add_of_le hle
  obtain ⟨sd, hsd, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory d
  obtain ⟨p_ad, hp_ad, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sa sd
  obtain ⟨t_ad, ht_ad, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p_ad
  obtain ⟨pe_ad, hpe_ad, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t_ad sb
  obtain ⟨e_ad, he_ad, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_ad
  have hadd := realize_provFormula_numeral_add hsa hsd hsb hp_ad ht_ad hpe_ad he_ad
  obtain ⟨p_le0, hp_le0, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sa t_ad
  obtain ⟨le0, hle0, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1) p_le0
  let φle : Language.arithmetic.BoundedFormula Empty 2 := (&0).le (&0 + &1)
  have hmod : peanoTheory ⊨ᵇ ∀' ∀' φle := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : N ⊨ paMinusTheory)
    change N ⊨ BoundedFormula.alls φle
    rw [realize_alls_iff]; intro ys
    simp only [φle, Term.realize_le, realize_add, Function.comp_apply, Term.realize_var,
      Sum.elim_inr]
    exact le_self_add
  have hsub : SubstNumVec ![a, d] (encodeBoundedFormula φle : M) le0 :=
    substNumVec_le_std (termSubstNumVec_var ![a, d] 0 hsa)
      (termSubstNumVec_bin_std_add (termSubstNumVec_var ![a, d] 0 hsa)
        (termSubstNumVec_var ![a, d] 1 hsd) hp_ad ht_ad) hp_le0 hle0
  have hprov0 := realize_provFormula_of_models_substNumVec φle ![a, d] hmod hsub
  obtain ⟨pe_aa, hpe_aa, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sa sa
  obtain ⟨e_aa, he_aa, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_aa
  have htc_sa := isTermCodeFormula_of_numeralCode (0 : M) hsa
  have htc_sd := isTermCodeFormula_of_numeralCode (0 : M) hsd
  have htc_sb := isTermCodeFormula_of_numeralCode (0 : M) hsb
  have htc_tad := isTermCodeFormula_bin (Or.inl rfl) htc_sa htc_sd hp_ad ht_ad
  have hprov_aa := realize_provFormula_eq_refl htc_sa hpe_aa he_aa
  obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory le0 le_c
  have hcong := (realize_provFormula_atom_cong (Or.inr rfl) htc_sa htc_sa htc_tad htc_sb
    hpe_aa he_aa hpe_ad he_ad hp_le0 hle0 hp hle_c hprov_aa hadd).1 imp_c himp_c
  exact peanoPresentation.realize_provFormula_mp himp_c hcong hprov0

/-- Internalized numeral strict inequality refutation: if `¬ a ≤ b` in a compatible
`M ⊨ peanoTheory`, then `peanoTheory` internally proves `∼(num(a) ≤ num(b))`. -/
theorem realize_provFormula_numeral_not_le {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b sa sb p le_c nle_c : M}
    (hnle : ¬ a ≤ b)
    (hsa : numeralCodeFormula.Realize Empty.elim ![a, sa])
    (hsb : numeralCodeFormula.Realize Empty.elim ![b, sb])
    (hp : pairFormula.Realize Empty.elim ![sa, sb, p])
    (hle_c : pairFormula.Realize Empty.elim ![1 + 1, p, le_c])
    (hnle_c : negCodeFormula.Realize Empty.elim ![le_c, nle_c]) :
    peanoPresentation.provFormula.Realize Empty.elim ![nle_c] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hba : b + 1 ≤ a := Order.add_one_le_iff.mpr (lt_of_not_ge hnle)
  obtain ⟨d, hd⟩ := exists_add_of_le hba
  have hsum : b + (d + 1) = a := by rw [hd, add_comm d 1, ← add_assoc]
  obtain ⟨sd, hsd, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory d
  obtain ⟨p_d1, hp_d1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sd (Nat.pair 2 0 : M)
  obtain ⟨sd1, hsd1, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p_d1
  have hnum_d1 := realize_numeralCodeFormula_succ hsd hp_d1 hsd1
  obtain ⟨p_bd1, hp_bd1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sb sd1
  obtain ⟨t_bd1, ht_bd1, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p_bd1
  obtain ⟨pe_a, hpe_a, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t_bd1 sa
  obtain ⟨e_a, he_a, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_a
  have hadd := realize_provFormula_numeral_add hsb hnum_d1 (hsum ▸ hsa) hp_bd1 ht_bd1 hpe_a he_a
  obtain ⟨p_le0, hp_le0, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t_bd1 sb
  obtain ⟨le0, hle0, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1) p_le0
  obtain ⟨nle0, hnle0, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory le0
  let φnle : Language.arithmetic.BoundedFormula Empty 2 :=
    ∼(((&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)) + (&1 + 1)).le (&0))
  have hmod : peanoTheory ⊨ᵇ ∀' ∀' φnle := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : N ⊨ paMinusTheory)
    change N ⊨ BoundedFormula.alls φnle
    rw [realize_alls_iff]; intro ys
    simp only [φnle, BoundedFormula.realize_not, Term.realize_le, realize_add,
      realize_one, Function.comp_apply, Term.realize_var, Sum.elim_inr]
    exact not_le_of_gt (lt_add_of_pos_right (ys 0) (add_pos_of_nonneg_of_pos zero_le zero_lt_one))
  have hsub : SubstNumVec ![b, d] (encodeBoundedFormula φnle : M) nle0 :=
    substNumVec_neg_std
      (substNumVec_le_std
        (termSubstNumVec_bin_std_add (termSubstNumVec_var ![b, d] 0 hsb)
          (termSubstNumVec_bin_std_add (termSubstNumVec_var ![b, d] 1 hsd)
            (termSubstNumVec_one_code ![b, d]) hp_d1 hsd1) hp_bd1 ht_bd1)
        (termSubstNumVec_var ![b, d] 0 hsb) hp_le0 hle0) hnle0
  have hprov0 := realize_provFormula_of_models_substNumVec φnle ![b, d] hmod hsub
  obtain ⟨pe_bb, hpe_bb, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sb sb
  obtain ⟨e_bb, he_bb, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_bb
  have htc_sa := isTermCodeFormula_of_numeralCode (0 : M) hsa
  have htc_sb := isTermCodeFormula_of_numeralCode (0 : M) hsb
  have htc_sd1 := isTermCodeFormula_of_numeralCode (0 : M) hnum_d1
  have htc_tbd1 := isTermCodeFormula_bin (Or.inl rfl) htc_sb htc_sd1 hp_bd1 ht_bd1
  have hprov_bb := realize_provFormula_eq_refl htc_sb hpe_bb he_bb
  obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory le_c le0
  have hcong := (realize_provFormula_atom_cong (Or.inr rfl) htc_tbd1 htc_sa htc_sb htc_sb
    hpe_a he_a hpe_bb he_bb hp_le0 hle0 hp hle_c hadd hprov_bb).2 imp_c himp_c
  have himp0 : impCodeFormula.Realize Empty.elim ![le0, 0, nle0] :=
    negCodeFormula_iff_imp_bot_M.mp hnle0
  have himpc : impCodeFormula.Realize Empty.elim ![le_c, 0, nle_c] :=
    negCodeFormula_iff_imp_bot_M.mp hnle_c
  obtain ⟨a_bd, ha_bd, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory le_c nle0
  obtain ⟨k_ax, hk_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory nle0 a_bd
  obtain ⟨mid, hmid, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory imp_c nle_c
  obtain ⟨s_ax, hs_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a_bd mid
  have hK := peanoPresentation.realize_provFormula_propK ha_bd hk_ax
  have hS := peanoPresentation.realize_provFormula_propS himp0 ha_bd himp_c himpc hmid hs_ax
  exact peanoPresentation.realize_provFormula_mp hmid
    (peanoPresentation.realize_provFormula_mp hs_ax hS
      (peanoPresentation.realize_provFormula_mp hk_ax hK hprov0)) hcong

/-- Internalized numeral equality: if `a = b` in a compatible `M ⊨ peanoTheory`, then
`peanoTheory` internally proves `num(a) = num(b)`. -/
theorem realize_provFormula_numeral_eq {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b sa sb p eq_c : M}
    (hab : a = b)
    (hsa : numeralCodeFormula.Realize Empty.elim ![a, sa])
    (hsb : numeralCodeFormula.Realize Empty.elim ![b, sb])
    (hp : pairFormula.Realize Empty.elim ![sa, sb, p])
    (heq : pairFormula.Realize Empty.elim ![1, p, eq_c]) :
    peanoPresentation.provFormula.Realize Empty.elim ![eq_c] := by
  subst hab
  have hsb_eq : sb = sa :=
    uniq_eq_M (existsUnique_numeralCodeFormula_of_models_peanoTheory a) hsb hsa
  subst hsb_eq
  exact realize_provFormula_eq_refl (isTermCodeFormula_of_numeralCode (0 : M) hsa) hp heq

/-- Internalized numeral disequality: if `a ≠ b` in a compatible `M ⊨ peanoTheory`, then
`peanoTheory` internally proves `∼(num(a) = num(b))`. -/
theorem realize_provFormula_numeral_ne {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b sa sb p eq_c neq_c : M}
    (hne : a ≠ b)
    (hsa : numeralCodeFormula.Realize Empty.elim ![a, sa])
    (hsb : numeralCodeFormula.Realize Empty.elim ![b, sb])
    (hp : pairFormula.Realize Empty.elim ![sa, sb, p])
    (heq : pairFormula.Realize Empty.elim ![1, p, eq_c])
    (hneq : negCodeFormula.Realize Empty.elim ![eq_c, neq_c]) :
    peanoPresentation.provFormula.Realize Empty.elim ![neq_c] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hlt_case : ∀ {x y sx sy q e ne : M}, x < y →
      numeralCodeFormula.Realize Empty.elim ![x, sx] →
      numeralCodeFormula.Realize Empty.elim ![y, sy] →
      pairFormula.Realize Empty.elim ![sx, sy, q] →
      pairFormula.Realize Empty.elim ![1, q, e] →
      negCodeFormula.Realize Empty.elim ![e, ne] →
      peanoPresentation.provFormula.Realize Empty.elim ![ne] := by
    intro x y sx sy q e ne hxy hsx hsy hq he hne'
    obtain ⟨p_le, hp_le, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sy sx
    obtain ⟨le_c, hle_c, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1) p_le
    obtain ⟨nle_c, hnle_c, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory le_c
    have hnle := realize_provFormula_numeral_not_le (not_le_of_gt hxy) hsy hsx hp_le hle_c hnle_c
    obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e le_c
    let φ : Language.arithmetic.BoundedFormula Empty 2 := ((&0 =' &1) ⟹ (&1).le (&0))
    have hmod : peanoTheory ⊨ᵇ ∀' ∀' φ := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      change N ⊨ BoundedFormula.alls φ
      rw [realize_alls_iff]; intro ys
      simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, Term.realize_le]
      exact fun h ↦ h.ge
    have hsub : SubstNumVec ![x, y] (encodeBoundedFormula φ : M) imp_c :=
      substNumVec_imp_std
        (substNumVec_equal_std (termSubstNumVec_var ![x, y] 0 hsx)
          (termSubstNumVec_var ![x, y] 1 hsy) hq he)
        (substNumVec_le_std (termSubstNumVec_var ![x, y] 1 hsy)
          (termSubstNumVec_var ![x, y] 0 hsx) hp_le hle_c) himp_c
    have hprov_imp := realize_provFormula_of_models_substNumVec φ ![x, y] hmod hsub
    have himp0 := negCodeFormula_iff_imp_bot_M.mp hnle_c
    have himpc := negCodeFormula_iff_imp_bot_M.mp hne'
    obtain ⟨a_bd, ha_bd, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e nle_c
    obtain ⟨k_ax, hk_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory nle_c a_bd
    obtain ⟨mid, hmid, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory imp_c ne
    obtain ⟨s_ax, hs_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a_bd mid
    have hK := peanoPresentation.realize_provFormula_propK ha_bd hk_ax
    have hS := peanoPresentation.realize_provFormula_propS himp0 ha_bd himp_c himpc hmid hs_ax
    exact peanoPresentation.realize_provFormula_mp hmid
      (peanoPresentation.realize_provFormula_mp hs_ax hS
        (peanoPresentation.realize_provFormula_mp hk_ax hK hnle)) hprov_imp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_case hlt hsa hsb hp heq hneq
  · obtain ⟨q, hq, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sb sa
    obtain ⟨e2, he2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) q
    obtain ⟨ne2, hne2, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory e2
    have hprov2 := hlt_case hgt hsb hsa hq he2 hne2
    obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory eq_c e2
    let φs : Language.arithmetic.BoundedFormula Empty 2 := ((&0 =' &1) ⟹ (&1 =' &0))
    have hmods : peanoTheory ⊨ᵇ ∀' ∀' φs := peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      change N ⊨ BoundedFormula.alls φs
      rw [realize_alls_iff]; intro ys
      simp only [φs, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
      exact Eq.symm
    have hsub : SubstNumVec ![a, b] (encodeBoundedFormula φs : M) imp_c :=
      substNumVec_imp_std
        (substNumVec_equal_std (termSubstNumVec_var ![a, b] 0 hsa)
          (termSubstNumVec_var ![a, b] 1 hsb) hp heq)
        (substNumVec_equal_std (termSubstNumVec_var ![a, b] 1 hsb)
          (termSubstNumVec_var ![a, b] 0 hsa) hq he2) himp_c
    have hprov_s := realize_provFormula_of_models_substNumVec φs ![a, b] hmods hsub
    have himp0 := negCodeFormula_iff_imp_bot_M.mp hne2
    have himpc := negCodeFormula_iff_imp_bot_M.mp hneq
    obtain ⟨a_bd, ha_bd, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory eq_c ne2
    obtain ⟨k_ax, hk_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ne2 a_bd
    obtain ⟨mid, hmid, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory imp_c neq_c
    obtain ⟨s_ax, hs_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a_bd mid
    have hK := peanoPresentation.realize_provFormula_propK ha_bd hk_ax
    have hS := peanoPresentation.realize_provFormula_propS himp0 ha_bd himp_c himpc hmid hs_ax
    exact peanoPresentation.realize_provFormula_mp hmid
      (peanoPresentation.realize_provFormula_mp hs_ax hS
        (peanoPresentation.realize_provFormula_mp hk_ax hK hprov2)) hprov_s

end InternalizedArithmetic

end FirstOrder.Arithmetic
