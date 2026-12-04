/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.Arithmetic.NumeralEval

/-!
# Formalized $\Delta_0$- and $\Sigma_1$-Completeness in Peano Arithmetic

This module proves formalized $\Delta_0$-completeness (both positive and negative) and
formalized $\Sigma_1$-completeness inside Peano arithmetic's provability predicate
`peanoPresentation.provFormula`, uniformly in every compatible model `M ⊨ peanoTheory`.

## Main results

- `realize_provFormula_of_isOrderDelta0_vec`: simultaneous positive and negative formalized
  $\Delta_0$-completeness for arbitrary $k$-ary $\Delta_0$ formulas and vectors `xs : Fin k → M`.
- `realize_provFormula_of_isOrderSigma1_vec`: formalized $\Sigma_1$-completeness for arbitrary
  $k$-ary $\Sigma_1$ formulas and vectors `xs : Fin k → M`.
- `realize_provFormula_substNum_of_isOrderSigma1`: unary parametric $\Sigma_1$-completeness via
  `substNumVarFormula` at arbitrary (possibly nonstandard) elements `x : M`.
- `realize_provFormula_substNumeral_of_isOrderSigma1`: unary $\Sigma_1$-completeness at standard
  numerals `n : ℕ`.
- `models_provFormula_of_isOrderSigma1`: sentence-level $\Sigma_1$-completeness
  `peanoTheory ⊨ᵇ σ ⟹ Prov_PA(⌈σ⌉)`.
- `ArithTheoryPresentation.models_provFormula_of_isOrderSigma1`: sentence-level
  $\Sigma_1$-completeness for any presentation `P` provably extending `peanoPresentation`.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open scoped FirstOrder.Language

private lemma uniq_eq_M {α : Type*} {Q : α → Prop} (h : ∃! x, Q x) {a b : α}
    (ha : Q a) (hb : Q b) : a = b := by
  obtain ⟨_, _, hu⟩ := h; exact (hu a ha).trans (hu b hb).symm

section FormalizedSigma1

private lemma prov_imp_trans_code {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b d ab bd ad : M}
    (hab : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (hbd : impCodeFormula.Realize Empty.elim ![b, d, bd])
    (had : impCodeFormula.Realize Empty.elim ![a, d, ad])
    (h1 : peanoPresentation.provFormula.Realize Empty.elim ![ab])
    (h2 : peanoPresentation.provFormula.Realize Empty.elim ![bd]) :
    peanoPresentation.provFormula.Realize Empty.elim ![ad] := by
  obtain ⟨abd, habd, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a bd
  obtain ⟨bd_abd, hbd_abd, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory bd abd
  obtain ⟨ab_ad, hab_ad, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab ad
  obtain ⟨sAx, hsAx, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory abd ab_ad
  have hS := peanoPresentation.realize_provFormula_propS hbd habd hab had hab_ad hsAx
  have hK := peanoPresentation.realize_provFormula_propK habd hbd_abd
  exact peanoPresentation.realize_provFormula_mp hab_ad
    (peanoPresentation.realize_provFormula_mp hsAx hS
      (peanoPresentation.realize_provFormula_mp hbd_abd hK h2)) h1

private lemma prov_bot_imp_code {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a ba : M}
    (hba : impCodeFormula.Realize Empty.elim ![0, a, ba]) :
    peanoPresentation.provFormula.Realize Empty.elim ![ba] := by
  -- `⊥ ⟹ a` via `propK(⊥, ¬a)` and `propDN(a)`.
  obtain ⟨na, hna, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory a
  obtain ⟨nna, hnna, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory na
  obtain ⟨k_ax, hk_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory (0 : M) nna
  obtain ⟨dn_ax, hdn_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory nna a
  have hK :=
    peanoPresentation.realize_provFormula_propK (negCodeFormula_iff_imp_bot_M.mp hnna) hk_ax
  have hDN := peanoPresentation.realize_provFormula_propDN hna hnna hdn_ax
  exact prov_imp_trans_code hk_ax hdn_ax hba hK hDN

private lemma prov_neg_imp_of_true_false {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b ab nb nab : M}
    (hab : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (hnb : negCodeFormula.Realize Empty.elim ![b, nb])
    (hnab : negCodeFormula.Realize Empty.elim ![ab, nab])
    (ha : peanoPresentation.provFormula.Realize Empty.elim ![a])
    (hpb : peanoPresentation.provFormula.Realize Empty.elim ![nb]) :
    peanoPresentation.provFormula.Realize Empty.elim ![nab] := by
  obtain ⟨ab_a, hab_a, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab a
  obtain ⟨ab_b, hab_b, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab b
  obtain ⟨ab_ab, hab_ab, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab ab
  obtain ⟨a_aba, ha_aba, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a ab_a
  obtain ⟨mid, hmid, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab_a ab_b
  obtain ⟨s_ax, hs_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab_ab mid
  have hprov_id : peanoPresentation.provFormula.Realize Empty.elim ![ab_ab] := by
    obtain ⟨ab_ab_ab, h1, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab ab_ab
    obtain ⟨ab2_ab, h2, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab_ab ab
    obtain ⟨a_b_d, h3, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab ab2_ab
    obtain ⟨m3, hm3, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab_ab_ab ab_ab
    obtain ⟨s3, hs3, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a_b_d m3
    have hK_a := peanoPresentation.realize_provFormula_propK h2 h3
    have hK_b := peanoPresentation.realize_provFormula_propK hab_ab h1
    have hS_id := peanoPresentation.realize_provFormula_propS h2 h3 h1 hab_ab hm3 hs3
    exact peanoPresentation.realize_provFormula_mp hm3
      (peanoPresentation.realize_provFormula_mp hs3 hS_id hK_a) hK_b
  have hprov_aba := peanoPresentation.realize_provFormula_mp ha_aba
    (peanoPresentation.realize_provFormula_propK hab_a ha_aba) ha
  have hS := peanoPresentation.realize_provFormula_propS hab hab_ab hab_a hab_b hmid hs_ax
  have hprov_abb := peanoPresentation.realize_provFormula_mp hmid
    (peanoPresentation.realize_provFormula_mp hs_ax hS hprov_id) hprov_aba
  exact prov_imp_trans_code hab_b (negCodeFormula_iff_imp_bot_M.mp hnb)
    (negCodeFormula_iff_imp_bot_M.mp hnab) hprov_abb hpb

private lemma prov_imp_of_neg {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b ab na : M}
    (hab : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (hna : negCodeFormula.Realize Empty.elim ![a, na])
    (hpa : peanoPresentation.provFormula.Realize Empty.elim ![na]) :
    peanoPresentation.provFormula.Realize Empty.elim ![ab] := by
  obtain ⟨ba, hba, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory (0 : M) b
  exact prov_imp_trans_code (negCodeFormula_iff_imp_bot_M.mp hna) hba hab hpa
    (prov_bot_imp_code hba)

private lemma prov_imp_of_right {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b ab : M}
    (hab : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (hpb : peanoPresentation.provFormula.Realize Empty.elim ![b]) :
    peanoPresentation.provFormula.Realize Empty.elim ![ab] := by
  obtain ⟨k_ax, hk_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b ab
  exact peanoPresentation.realize_provFormula_mp hk_ax
    (peanoPresentation.realize_provFormula_propK hab hk_ax) hpb

private lemma prov_inf_intro {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b nb ab inf_c : M}
    (hnb : negCodeFormula.Realize Empty.elim ![b, nb])
    (hab : impCodeFormula.Realize Empty.elim ![a, nb, ab])
    (hinf : negCodeFormula.Realize Empty.elim ![ab, inf_c])
    (ha : peanoPresentation.provFormula.Realize Empty.elim ![a])
    (hb : peanoPresentation.provFormula.Realize Empty.elim ![b]) :
    peanoPresentation.provFormula.Realize Empty.elim ![inf_c] := by
  obtain ⟨nnb, hnnb, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory nb
  have hnnb_prov : peanoPresentation.provFormula.Realize Empty.elim ![nnb] := by
    obtain ⟨bb, hbb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory (0 : M) (0 : M)
    exact prov_neg_imp_of_true_false (negCodeFormula_iff_imp_bot_M.mp hnb)
      (negCodeFormula_iff_imp_bot_M.mpr hbb) hnnb hb (prov_bot_imp_code hbb)
  exact prov_neg_imp_of_true_false hab hnnb hinf ha hnnb_prov

private lemma prov_sup_intro_left {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {a b na sup_c : M}
    (hna : negCodeFormula.Realize Empty.elim ![a, na])
    (hsup : impCodeFormula.Realize Empty.elim ![na, b, sup_c])
    (ha : peanoPresentation.provFormula.Realize Empty.elim ![a]) :
    peanoPresentation.provFormula.Realize Empty.elim ![sup_c] := by
  obtain ⟨nna, hnna, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory na
  obtain ⟨bb, hbb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory (0 : M) (0 : M)
  have hnna_prov : peanoPresentation.provFormula.Realize Empty.elim ![nna] :=
    prov_neg_imp_of_true_false (negCodeFormula_iff_imp_bot_M.mp hna)
      (negCodeFormula_iff_imp_bot_M.mpr hbb) hnna ha (prov_bot_imp_code hbb)
  exact prov_imp_of_neg hsup hnna hnna_prov

private lemma prov_sup_intro_right {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {b na sup_c : M}
    (hsup : impCodeFormula.Realize Empty.elim ![na, b, sup_c])
    (hb : peanoPresentation.provFormula.Realize Empty.elim ![b]) :
    peanoPresentation.provFormula.Realize Empty.elim ![sup_c] :=
  prov_imp_of_right hsup hb

private lemma realize_provFormula_of_coreLogic0 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {x : M}
    (hcore : ArithTheoryPresentation.prfCoreLogicFormula.Realize Empty.elim ![0, x]) :
    peanoPresentation.provFormula.Realize Empty.elim ![x] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨e, he, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) x
  obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory e
  obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) c
  rw [peanoPresentation.provFormula_def, BoundedFormula.realize_ex]
  refine ⟨p, ?_⟩
  have hsnoc : Fin.snoc (![x] : Fin 1 → M) p = ![x, p] := by ext j; fin_cases j <;> rfl
  rw [hsnoc, peanoPresentation.prfFormula_def, ArithTheoryPresentation.realize_prfFormulaOf_M]
  refine ⟨0, (pairFormula_le_of_models_peanoTheory hp).1,
    c, (pairFormula_le_of_models_peanoTheory hp).2, hp, ⟨e, he, hc⟩, fun i hi ↦ ?_⟩
  have hi0 : i = 0 := le_antisymm hi zero_le; subst hi0
  exact ⟨e, 0, x, he, hc,
    (ArithTheoryPresentation.realize_prfStepWith_M _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl hcore)))⟩

private lemma prov_ex_intro_numeral {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n a sub_a na all_na ex_a : M}
    (hsub : substNumVarFormula.Realize Empty.elim ![0, n, a, sub_a])
    (hna : negCodeFormula.Realize Empty.elim ![a, na])
    (hall : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, na, all_na])
    (hex : negCodeFormula.Realize Empty.elim ![all_na, ex_a])
    (hprov : peanoPresentation.provFormula.Realize Empty.elim ![sub_a]) :
    peanoPresentation.provFormula.Realize Empty.elim ![ex_a] := by
  obtain ⟨nsub, hnsub, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory sub_a
  have hsub_na : substNumVarFormula.Realize Empty.elim ![0, n, na, nsub] :=
    substNumVarFormula_neg hna hsub hnsub
  obtain ⟨inst_c, hinst_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory all_na nsub
  have hinst_prov : peanoPresentation.provFormula.Realize Empty.elim ![inst_c] :=
    realize_provFormula_of_coreLogic0 <|
      (ArithTheoryPresentation.realize_prfCoreLogicFormula_M 0 inst_c).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨na, n, all_na, nsub, hall, hsub_na, hinst_c⟩)))))
  obtain ⟨nsub_bot, hnsub_bot, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory nsub
  obtain ⟨bb, hbb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory (0 : M) (0 : M)
  have hnnsub : peanoPresentation.provFormula.Realize Empty.elim ![nsub_bot] :=
    prov_neg_imp_of_true_false (negCodeFormula_iff_imp_bot_M.mp hnsub)
      (negCodeFormula_iff_imp_bot_M.mpr hbb) hnsub_bot hprov (prov_bot_imp_code hbb)
  exact prov_imp_trans_code hinst_c (negCodeFormula_iff_imp_bot_M.mp hnsub_bot)
    (negCodeFormula_iff_imp_bot_M.mp hex) hinst_prov hnnsub

private lemma prov_bdAllLe_of_forall {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ} (xs : Fin k → M)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1))
    (hforall : ∀ x ≤ t.realize (Sum.elim Empty.elim xs), ∀ bx : M,
      SubstNumVec (Fin.snoc xs x) (encodeBoundedFormula φ : M) bx →
      peanoPresentation.provFormula.Realize Empty.elim ![bx])
    {b : M} (hb : SubstNumVec xs (encodeBoundedFormula (BoundedFormula.bdAllLe t φ) : M) b) :
    peanoPresentation.provFormula.Realize Empty.elim ![b] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  -- Let `ψ(xs, u) := ∀ y ≤ u, liftMidFormula φ(xs, u, y)` in `BoundedFormula Empty (k + 1)`.
  let ψ : Language.arithmetic.BoundedFormula Empty (k + 1) :=
    BoundedFormula.bdAllLe (&(Fin.last k)) (liftMidFormula φ)
  -- First prove by `pa_induction` on `u` that `u ≤ bound → Prov_PA(ψ[xs, u])`.
  let bound : M := t.realize (Sum.elim Empty.elim xs)
  -- For any `u : M`, express `SubstNumVec (Fin.snoc xs u) (encodeBoundedFormula ψ) c`.
  -- Notice `SubstNumVec xs` applied to `encodeBoundedFormula ψ` gives a single fixed code `c_ψ`!
  obtain ⟨c_ψ, hc_ψ, _⟩ := existsUnique_substNumVec xs (encodeBoundedFormula ψ : M)
  let indF : Language.arithmetic.BoundedFormula Empty 3 :=
    Term.le (L := Language.arithmetic) (&2) (&1) ⟹
      ∀' (substNumVarFormula.substBound ![0, &2, &0, &3] ⟹
        peanoPresentation.provFormula.substBound ![&3])
  have hindF : ∀ u : M, indF.Realize Empty.elim (Fin.snoc ![c_ψ, bound] u) ↔
      u ≤ bound → ∀ c : M, substNumVarFormula.Realize Empty.elim ![0, u, c_ψ, c] →
        peanoPresentation.provFormula.Realize Empty.elim ![c] := fun u ↦ by
    simp only [indF, BoundedFormula.realize_imp, Term.realize_le, BoundedFormula.realize_all,
      realize_substBound]
    refine imp_congr (by simp) (forall_congr' fun c ↦ imp_congr ?_ ?_)
    · refine iff_of_eq (congrArg (substNumVarFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (peanoPresentation.provFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i; simp
  -- Base case `u = 0`: `∀' (φ(xs, 0) ⟹ ∀ y ≤ 0, φ(xs, y))` is provable in PA.
  have hbase : indF.Realize Empty.elim (Fin.snoc ![c_ψ, bound] 0) :=
    (hindF 0).mpr fun h0b c hc ↦ by
      obtain ⟨b0, hb0, _⟩ := existsUnique_substNumVec (Fin.snoc xs 0) (encodeBoundedFormula φ : M)
      have hprov0 : peanoPresentation.provFormula.Realize Empty.elim ![b0] :=
        hforall 0 h0b b0 hb0
      have hb0' : SubstNumVec xs (encodeBoundedFormula (substLastZero φ) : M) b0 :=
        substNumVec_substLastZero xs φ hb0
      have hc' : SubstNumVec (Fin.snoc xs 0) (encodeBoundedFormula ψ : M) c :=
        (substNumVec_snoc xs 0 _ c).mpr ⟨c_ψ, hc_ψ, hc⟩
      have hc0 : SubstNumVec xs (encodeBoundedFormula (substLastZero ψ) : M) c :=
        substNumVec_substLastZero xs ψ hc'
      obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b0 c
      let χ0 : Language.arithmetic.BoundedFormula Empty k :=
        substLastZero φ ⟹ substLastZero ψ
      have hmod0 : peanoTheory ⊨ᵇ BoundedFormula.alls χ0 :=
        peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
          obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : N ⊨ paMinusTheory)
          rw [realize_alls_iff]; intro ys
          simp only [χ0, ψ, BoundedFormula.realize_imp, realize_substLastZero, realize_bdAllLe,
            Function.comp_apply, Term.realize_var, Fin.snoc_last, Sum.elim_inr]
          intro hφ0 y hy0
          have hy : y = 0 := le_antisymm hy0 zero_le; subst hy
          exact (realize_liftMidFormula φ ys 0 0).mpr hφ0
      have hsub0 : SubstNumVec xs (encodeBoundedFormula χ0 : M) imp_c :=
        substNumVec_imp_std hb0' hc0 himp_c
      exact peanoPresentation.realize_provFormula_mp himp_c
        (realize_provFormula_of_models_substNumVec χ0 xs hmod0 hsub0) hprov0
  -- Step case `u → u + 1`: `PA ⊨ ∀ xs u, ψ(xs, u) ⟹ φ(xs, u + 1) ⟹ ψ(xs, u + 1)`.
  have hstep : ∀ u : M, indF.Realize Empty.elim (Fin.snoc ![c_ψ, bound] u) →
      indF.Realize Empty.elim (Fin.snoc ![c_ψ, bound] (u + 1)) := fun u hu ↦
    (hindF (u + 1)).mpr fun hu1b c1 hc1 ↦ by
      have hub : u ≤ bound := (le_self_add : u ≤ u + 1).trans hu1b
      obtain ⟨cu, hcu, _⟩ := existsUnique_substNumVarFormula_of_models_peanoTheory 0 u c_ψ
      have hprov_u := (hindF u).mp hu hub cu hcu
      obtain ⟨bu1, hbu1, _⟩ :=
        existsUnique_substNumVec (Fin.snoc xs (u + 1)) (encodeBoundedFormula φ : M)
      have hprov_u1 := hforall (u + 1) hu1b bu1 hbu1
      have hcu_vec : SubstNumVec (Fin.snoc xs u) (encodeBoundedFormula ψ : M) cu :=
        (substNumVec_snoc xs u _ cu).mpr ⟨c_ψ, hc_ψ, hcu⟩
      have hbu1_vec : SubstNumVec (Fin.snoc xs u)
          (encodeBoundedFormula (substLastSucc φ) : M) bu1 :=
        substNumVec_substLastSucc xs u φ hbu1
      have hc1_vec : SubstNumVec (Fin.snoc xs u) (encodeBoundedFormula (substLastSucc ψ) : M) c1 :=
        substNumVec_substLastSucc xs u ψ ((substNumVec_snoc xs (u + 1) _ c1).mpr ⟨c_ψ, hc_ψ, hc1⟩)
      obtain ⟨imp2, himp2, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory bu1 c1
      obtain ⟨imp1, himp1, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory cu imp2
      let χs : Language.arithmetic.BoundedFormula Empty (k + 1) :=
        ψ ⟹ substLastSucc φ ⟹ substLastSucc ψ
      have hmods : peanoTheory ⊨ᵇ BoundedFormula.alls χs :=
        peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
          obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : N ⊨ paMinusTheory)
          rw [realize_alls_iff]; intro ys
          have hys : ys = Fin.snoc (Fin.init ys) (ys (Fin.last k)) := (Fin.snoc_init_self ys).symm
          rw [hys]
          simp only [χs, ψ, BoundedFormula.realize_imp, realize_substLastSucc, realize_bdAllLe,
            Function.comp_apply, Term.realize_var, Fin.snoc_last, Fin.init_snoc, Sum.elim_inr]
          intro hψu hφu1 y hy
          rcases lt_or_eq_of_le hy with hlt | rfl
          · have hyu : y ≤ ys (Fin.last k) := Order.lt_add_one_iff.mp hlt
            exact (realize_liftMidFormula φ (Fin.init ys) _ y).mpr
              ((realize_liftMidFormula φ (Fin.init ys) _ y).mp (hψu y hyu))
          · exact (realize_liftMidFormula φ (Fin.init ys) _ _).mpr hφu1
      have hsub_s : SubstNumVec (Fin.snoc xs u) (encodeBoundedFormula χs : M) imp1 :=
        substNumVec_imp_std hcu_vec (substNumVec_imp_std hbu1_vec hc1_vec himp2) himp1
      exact peanoPresentation.realize_provFormula_mp himp2
        (peanoPresentation.realize_provFormula_mp himp1
          (realize_provFormula_of_models_substNumVec χs (Fin.snoc xs u) hmods hsub_s) hprov_u)
        hprov_u1
  -- Conclude `Prov_PA(ψ[xs, bound])`.
  obtain ⟨c_bd, hc_bd, _⟩ := existsUnique_substNumVarFormula_of_models_peanoTheory 0 bound c_ψ
  have hprov_bd := (hindF bound).mp
    (ArithTheoryPresentation.pa_induction indF ![c_ψ, bound] hbase hstep bound) le_rfl c_bd hc_bd
  -- Transfer from `ψ[xs, bound]` (`∀ y ≤ num(bound), φ[xs, y]`) to `b` (`∀ y ≤ t[xs], φ[xs, y]`)
  -- using `Prov_PA(t[xs] = num(bound))` and `PA ⊨ ∀ xs u, (t(xs) = u) ⟹ ψ(xs, u) ⟹ bdAllLe t φ`.
  obtain ⟨ts, hts, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm t : M)
  obtain ⟨s_bd, hs_bd, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory bound
  obtain ⟨pe, hpe, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ts s_bd
  obtain ⟨eq_c, heq_c, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe
  have hprov_eval := realize_provFormula_term_eval xs t hts hs_bd hpe heq_c
  let χf : Language.arithmetic.BoundedFormula Empty (k + 1) :=
    (t.relabel (Sum.map id Fin.castSucc) =' &(Fin.last k)) ⟹ ψ ⟹
      (BoundedFormula.bdAllLe t φ).substBound (fun i : Fin k ↦ &i.castSucc)
  have hmodf : peanoTheory ⊨ᵇ BoundedFormula.alls χf :=
    peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
      rw [realize_alls_iff]; intro ys
      have hys : ys = Fin.snoc (Fin.init ys) (ys (Fin.last k)) := (Fin.snoc_init_self ys).symm
      rw [hys]
      simp only [χf, ψ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
        realize_bdAllLe, realize_substBound, Term.realize_relabel, Function.comp_apply,
        Term.realize_var, Fin.snoc_last, Fin.snoc_castSucc, Sum.elim_inr]
      have hrel : Sum.elim Empty.elim (Fin.snoc (Fin.init ys) (ys (Fin.last k))) ∘
          Sum.map id Fin.castSucc = Sum.elim Empty.elim (Fin.init ys) :=
        funext fun | .inl e => e.elim | .inr i => by simp [Fin.init]
      have hvec : (fun i : Fin k ↦ Fin.init ys i) = Fin.init ys := rfl
      rw [hrel]
      intro heq_t hψ_bd y hy
      rw [heq_t] at hy
      exact (realize_liftMidFormula φ (Fin.init ys) (ys (Fin.last k)) y).mp (hψ_bd y hy)
  obtain ⟨imp2, himp2, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory c_bd b
  obtain ⟨imp1, himp1, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory eq_c imp2
  have ht_rel : TermSubstNumVec (Fin.snoc xs bound)
      (encodeTerm (t.relabel (Sum.map id Fin.castSucc)) : M) ts :=
    termSubstNumVec_relabel_castSucc xs bound t hts
  have hlast_bd : numeralCodeFormula.Realize Empty.elim
      ![Fin.snoc (α := fun _ ↦ M) xs bound (Fin.last k), s_bd] := by simpa using hs_bd
  have hb_lift : SubstNumVec (Fin.snoc xs bound)
      (encodeBoundedFormula
        ((BoundedFormula.bdAllLe t φ).substBound (fun i : Fin k ↦ &i.castSucc)) : M) b := by
    refine substNumVec_substBound_of_vars xs (Fin.snoc xs bound) le_rfl le_rfl
      (by omega) (BoundedFormula.bdAllLe t φ) (fun i ↦ &i.castSucc) ?_ hb
    intro i r hr
    obtain ⟨si, hsi, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs i)
    have hr_eq : r = si := uniq_eq_M (existsUnique_termSubstNumVec xs _) hr
      (termSubstNumVec_var xs i hsi)
    rw [hr_eq]
    have hxsi : Fin.snoc (α := fun _ ↦ M) xs bound i.castSucc = xs i := by simp
    exact termSubstNumVec_var (Fin.snoc xs bound) i.castSucc (hxsi ▸ hsi)
  have hsub_f : SubstNumVec (Fin.snoc xs bound) (encodeBoundedFormula χf : M) imp1 :=
    substNumVec_imp_std
      (substNumVec_equal_std ht_rel (termSubstNumVec_var (Fin.snoc xs bound) (Fin.last k) hlast_bd)
        hpe heq_c)
      (substNumVec_imp_std ((substNumVec_snoc xs bound _ c_bd).mpr ⟨c_ψ, hc_ψ, hc_bd⟩)
        hb_lift himp2) himp1
  exact peanoPresentation.realize_provFormula_mp himp2
    (peanoPresentation.realize_provFormula_mp himp1
      (realize_provFormula_of_models_substNumVec χf (Fin.snoc xs bound) hmodf hsub_f) hprov_eval)
    hprov_bd

private lemma prov_bdExLe_of_witness {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ} (xs : Fin k → M)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) {x bx b : M}
    (hxle : x ≤ t.realize (Sum.elim Empty.elim xs))
    (hbx : SubstNumVec (Fin.snoc xs x) (encodeBoundedFormula φ : M) bx)
    (hprov_x : peanoPresentation.provFormula.Realize Empty.elim ![bx])
    (hb : SubstNumVec xs (encodeBoundedFormula (BoundedFormula.bdExLe t φ) : M) b) :
    peanoPresentation.provFormula.Realize Empty.elim ![b] := by
  -- `bdExLe t φ = ∃' ((&k ≤ t.relabel) ⊓ φ) = ∼ ∀' ∼ ((&k ≤ t.relabel) ⊓ φ)`.
  obtain ⟨ts, hts, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm t : M)
  obtain ⟨sx, hsx, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory x
  obtain ⟨tv, htv, _⟩ :=
    existsUnique_numeralCodeFormula_of_models_peanoTheory (t.realize (Sum.elim Empty.elim xs))
  obtain ⟨p_tv, hp_tv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ts tv
  obtain ⟨e_tv, he_tv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p_tv
  have hprov_eval := realize_provFormula_term_eval xs t hts htv hp_tv he_tv
  obtain ⟨p_xv, hp_xv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sx tv
  obtain ⟨le_xv, hle_xv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1) p_xv
  have hprov_le_xv := realize_provFormula_numeral_le hxle hsx htv hp_xv hle_xv
  -- Transport `num(x) ≤ num(t.realize xs)` to `num(x) ≤ t[xs]`.
  obtain ⟨p_xs, hp_xs, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sx ts
  obtain ⟨le_xs, hle_xs, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1) p_xs
  obtain ⟨p_xx, hp_xx, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sx sx
  obtain ⟨e_xx, he_xx, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p_xx
  have htc_sx := isTermCodeFormula_of_numeralCode (0 : M) hsx
  have htc_tv := isTermCodeFormula_of_numeralCode (0 : M) htv
  have htc_ts : isTermCodeFormula.Realize Empty.elim ![0, ts] :=
    termSubstNumVec_isTermCode0 xs t hts
  have hprov_xx := realize_provFormula_eq_refl htc_sx hp_xx he_xx
  obtain ⟨imp_le, himp_le, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory le_xv le_xs
  have hcong := (realize_provFormula_atom_cong (Or.inr rfl) htc_sx htc_sx htc_ts htc_tv
    hp_xx he_xx hp_tv he_tv hp_xs hle_xs hp_xv hle_xv hprov_xx hprov_eval).2 imp_le himp_le
  have hprov_le_xs := peanoPresentation.realize_provFormula_mp himp_le hcong hprov_le_xv
  -- Combine `le_xs` and `bx` into `(le_xs ⊓ bx)`, then apply `prov_ex_intro_numeral`.
  let body : Language.arithmetic.BoundedFormula Empty (k + 1) :=
    ((Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))) ⊓ φ
  obtain ⟨c_body, hc_body, _⟩ := existsUnique_substNumVec xs (encodeBoundedFormula body : M)
  obtain ⟨nbx, hnbx, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory bx
  obtain ⟨imp_inf, himp_inf, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory le_xs nbx
  obtain ⟨inf_c, hinf_c, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory imp_inf
  have hprov_inf := prov_inf_intro hnbx himp_inf hinf_c hprov_le_xs hprov_x
  -- Show `SubstNumVec (Fin.snoc xs x) (encodeBoundedFormula body) inf_c`.
  have ht_rel : TermSubstNumVec (Fin.snoc xs x)
      (encodeTerm (t.relabel (Sum.map id Fin.castSucc)) : M) ts :=
    termSubstNumVec_relabel_castSucc xs x t hts
  have hlast_x : numeralCodeFormula.Realize Empty.elim
      ![Fin.snoc (α := fun _ ↦ M) xs x (Fin.last k), sx] := by simpa using hsx
  have hsub_body_x : SubstNumVec (Fin.snoc xs x) (encodeBoundedFormula body : M) inf_c :=
    substNumVec_neg_std
      (substNumVec_imp_std
        (substNumVec_le_std (termSubstNumVec_var (Fin.snoc xs x) (Fin.last k) hlast_x)
          ht_rel hp_xs hle_xs)
        (substNumVec_neg_std hbx hnbx) himp_inf) hinf_c
  obtain ⟨c_sub, hc_sub, _⟩ := existsUnique_substNumVarFormula_of_models_peanoTheory 0 x c_body
  have hsub_eq : inf_c = c_sub := uniq_eq_M (existsUnique_substNumVec (Fin.snoc xs x) _)
    hsub_body_x ((substNumVec_snoc xs x _ c_sub).mpr ⟨c_body, hc_body, hc_sub⟩)
  subst hsub_eq
  obtain ⟨nc_body, hnc_body, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory c_body
  obtain ⟨all_nc, hall_nc, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) nc_body
  obtain ⟨ex_c, hex_c, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory all_nc
  have hb_eq : b = ex_c := uniq_eq_M (existsUnique_substNumVec xs _) hb
    (substNumVec_neg_std (substNumVec_all_std (substNumVec_neg_std hc_body hnc_body) hall_nc) hex_c)
  subst hb_eq
  exact prov_ex_intro_numeral hc_sub hnc_body hall_nc hex_c hprov_inf

private lemma prov_not_bdAllLe_of_witness {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ} (xs : Fin k → M)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) {x bx nbx b nb : M}
    (hxle : x ≤ t.realize (Sum.elim Empty.elim xs))
    (hbx : SubstNumVec (Fin.snoc xs x) (encodeBoundedFormula φ : M) bx)
    (hnbx : negCodeFormula.Realize Empty.elim ![bx, nbx])
    (hprov_nx : peanoPresentation.provFormula.Realize Empty.elim ![nbx])
    (hb : SubstNumVec xs (encodeBoundedFormula (BoundedFormula.bdAllLe t φ) : M) b)
    (hnb : negCodeFormula.Realize Empty.elim ![b, nb]) :
    peanoPresentation.provFormula.Realize Empty.elim ![nb] := by
  -- From `bdAllLe t φ`, instantiate at `num(x)` to get `num(x) ≤ t[xs] ⟹ bx`.
  -- Combine with `num(x) ≤ t[xs]` and `bx ⟹ ⊥` to get `b ⟹ ⊥`.
  obtain ⟨ts, hts, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm t : M)
  obtain ⟨sx, hsx, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory x
  obtain ⟨tv, htv, _⟩ :=
    existsUnique_numeralCodeFormula_of_models_peanoTheory (t.realize (Sum.elim Empty.elim xs))
  obtain ⟨p_tv, hp_tv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ts tv
  obtain ⟨e_tv, he_tv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p_tv
  have hprov_eval := realize_provFormula_term_eval xs t hts htv hp_tv he_tv
  obtain ⟨p_xv, hp_xv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sx tv
  obtain ⟨le_xv, hle_xv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1) p_xv
  have hprov_le_xv := realize_provFormula_numeral_le hxle hsx htv hp_xv hle_xv
  obtain ⟨p_xs, hp_xs, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sx ts
  obtain ⟨le_xs, hle_xs, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1) p_xs
  obtain ⟨p_xx, hp_xx, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sx sx
  obtain ⟨e_xx, he_xx, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p_xx
  have htc_sx := isTermCodeFormula_of_numeralCode (0 : M) hsx
  have htc_tv := isTermCodeFormula_of_numeralCode (0 : M) htv
  have htc_ts := termSubstNumVec_isTermCode0 xs t hts
  have hprov_xx := realize_provFormula_eq_refl htc_sx hp_xx he_xx
  obtain ⟨imp_le, himp_le, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory le_xv le_xs
  have hcong := (realize_provFormula_atom_cong (Or.inr rfl) htc_sx htc_sx htc_ts htc_tv
    hp_xx he_xx hp_tv he_tv hp_xs hle_xs hp_xv hle_xv hprov_xx hprov_eval).2 imp_le himp_le
  have hprov_le_xs := peanoPresentation.realize_provFormula_mp himp_le hcong hprov_le_xv
  let body : Language.arithmetic.BoundedFormula Empty (k + 1) :=
    ((Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))) ⟹ φ
  obtain ⟨c_body, hc_body, _⟩ := existsUnique_substNumVec xs (encodeBoundedFormula body : M)
  obtain ⟨imp_xb, himp_xb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory le_xs bx
  have ht_rel : TermSubstNumVec (Fin.snoc xs x)
      (encodeTerm (t.relabel (Sum.map id Fin.castSucc)) : M) ts :=
    termSubstNumVec_relabel_castSucc xs x t hts
  have hlast_x : numeralCodeFormula.Realize Empty.elim
      ![Fin.snoc (α := fun _ ↦ M) xs x (Fin.last k), sx] := by simpa using hsx
  have hsub_body_x : SubstNumVec (Fin.snoc xs x) (encodeBoundedFormula body : M) imp_xb :=
    substNumVec_imp_std
      (substNumVec_le_std (termSubstNumVec_var (Fin.snoc xs x) (Fin.last k) hlast_x)
        ht_rel hp_xs hle_xs) hbx himp_xb
  obtain ⟨c_sub, hc_sub, _⟩ := existsUnique_substNumVarFormula_of_models_peanoTheory 0 x c_body
  have hsub_eq : c_sub = imp_xb := uniq_eq_M (existsUnique_substNumVec (Fin.snoc xs x) _)
    ((substNumVec_snoc xs x _ c_sub).mpr ⟨c_body, hc_body, hc_sub⟩) hsub_body_x
  subst hsub_eq
  obtain ⟨all_c, hall_c, _⟩ :=
    existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) c_body
  have hb_eq : b = all_c := uniq_eq_M (existsUnique_substNumVec xs _) hb
    (substNumVec_all_std hc_body hall_c)
  subst hb_eq
  obtain ⟨inst_c, hinst_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b c_sub
  have hinst_prov : peanoPresentation.provFormula.Realize Empty.elim ![inst_c] :=
    realize_provFormula_of_coreLogic0 <|
      (ArithTheoryPresentation.realize_prfCoreLogicFormula_M 0 inst_c).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨c_body, x, b, c_sub, hall_c, hc_sub, hinst_c⟩)))))
  obtain ⟨nimp, hnimp, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory c_sub
  have hnimp_prov := prov_neg_imp_of_true_false himp_xb hnbx hnimp hprov_le_xs hprov_nx
  exact prov_imp_trans_code hinst_c (negCodeFormula_iff_imp_bot_M.mp hnimp)
    (negCodeFormula_iff_imp_bot_M.mp hnb) hinst_prov hnimp_prov

/-- **Formalized $\Delta_0$-Completeness** (positive and negative simultaneously):
for any `IsOrderDelta0` formula `φ : BoundedFormula Empty k` and vector `xs : Fin k → M` in a
compatible `M ⊨ peanoTheory`, if `b` is the numeral-substituted code of `φ` at `xs` and `nb` is its
negation code, then `φ(xs) → Prov_PA(b)` and `¬ φ(xs) → Prov_PA(nb)`. -/
theorem realize_provFormula_of_isOrderDelta0_vec {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k} (hφ : φ.IsOrderDelta0)
    (xs : Fin k → M) {b nb : M}
    (hb : SubstNumVec xs (encodeBoundedFormula φ : M) b)
    (hnb : negCodeFormula.Realize Empty.elim ![b, nb]) :
    (φ.Realize Empty.elim xs → peanoPresentation.provFormula.Realize Empty.elim ![b]) ∧
    (¬ φ.Realize Empty.elim xs → peanoPresentation.provFormula.Realize Empty.elim ![nb]) := by
  induction hφ generalizing b nb with
  | @falsum n =>
    have h0 : encodeBoundedFormula
        (BoundedFormula.falsum : Language.arithmetic.BoundedFormula Empty n) = 0 :=
      encodeBoundedFormula_bot
    rw [h0, Nat.cast_zero] at hb
    have hb0 : b = 0 := uniq_eq_M (existsUnique_substNumVec xs 0) hb (substNumVec_bot xs)
    subst hb0
    exact ⟨fun h ↦ False.elim (BoundedFormula.realize_bot.mp h),
      fun _ ↦ prov_bot_imp_code (negCodeFormula_iff_imp_bot_M.mp hnb)⟩
  | @of_isAtomic n ψ hat =>
    cases hat with
    | equal t₁ t₂ =>
      obtain ⟨s₁, hs₁, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm t₁ : M)
      obtain ⟨s₂, hs₂, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm t₂ : M)
      obtain ⟨v₁, hv₁, _⟩ :=
        existsUnique_numeralCodeFormula_of_models_peanoTheory (t₁.realize (Sum.elim Empty.elim xs))
      obtain ⟨v₂, hv₂, _⟩ :=
        existsUnique_numeralCodeFormula_of_models_peanoTheory (t₂.realize (Sum.elim Empty.elim xs))
      obtain ⟨ps, hps, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₁ s₂
      obtain ⟨bs, hbs, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) ps
      have hb_eq : bs = b := uniq_eq_M (existsUnique_substNumVec xs _)
        (substNumVec_equal_std hs₁ hs₂ hps hbs) hb
      subst hb_eq
      obtain ⟨pv, hpv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory v₁ v₂
      obtain ⟨bv, hbv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pv
      obtain ⟨p1, hp1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₁ v₁
      obtain ⟨e1, he1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p1
      obtain ⟨p2, hp2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₂ v₂
      obtain ⟨e2, he2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p2
      have hpe1 := realize_provFormula_term_eval xs t₁ hs₁ hv₁ hp1 he1
      have hpe2 := realize_provFormula_term_eval xs t₂ hs₂ hv₂ hp2 he2
      have htc_s1 := termSubstNumVec_isTermCode0 xs t₁ hs₁
      have htc_s2 := termSubstNumVec_isTermCode0 xs t₂ hs₂
      have htc_v1 := isTermCodeFormula_of_numeralCode (0 : M) hv₁
      have htc_v2 := isTermCodeFormula_of_numeralCode (0 : M) hv₂
      have hcong := realize_provFormula_atom_cong (Or.inl rfl) htc_s1 htc_v1 htc_s2 htc_v2
        hp1 he1 hp2 he2 hps hbs hpv hbv hpe1 hpe2
      constructor
      · intro htrue
        rw [BoundedFormula.realize_bdEqual] at htrue
        have hnum := realize_provFormula_numeral_eq htrue hv₁ hv₂ hpv hbv
        obtain ⟨i2, hi2, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory bv bs
        exact peanoPresentation.realize_provFormula_mp hi2 (hcong.2 i2 hi2) hnum
      · intro hfalse
        rw [BoundedFormula.realize_bdEqual] at hfalse
        obtain ⟨nbv, hnbv, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory bv
        have hnum := realize_provFormula_numeral_ne hfalse hv₁ hv₂ hpv hbv hnbv
        obtain ⟨i1, hi1, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory bs bv
        exact prov_imp_trans_code hi1 (negCodeFormula_iff_imp_bot_M.mp hnbv)
          (negCodeFormula_iff_imp_bot_M.mp hnb) (hcong.1 i1 hi1) hnum
    | rel R ts =>
      rcases R with r | r; · exact r.elim
      cases r
      obtain ⟨s₁, hs₁, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm (ts 0) : M)
      obtain ⟨s₂, hs₂, _⟩ := existsUnique_termSubstNumVec xs (encodeTerm (ts 1) : M)
      obtain ⟨v₁, hv₁, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory
        ((ts 0).realize (Sum.elim Empty.elim xs))
      obtain ⟨v₂, hv₂, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory
        ((ts 1).realize (Sum.elim Empty.elim xs))
      obtain ⟨ps, hps, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₁ s₂
      obtain ⟨bs, hbs, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1) ps
      have hb_eq : bs = b := uniq_eq_M (existsUnique_substNumVec xs _)
        (substNumVec_le_std hs₁ hs₂ hps hbs) hb
      subst hb_eq
      obtain ⟨pv, hpv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory v₁ v₂
      obtain ⟨bv, hbv, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1) pv
      obtain ⟨p1, hp1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₁ v₁
      obtain ⟨e1, he1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p1
      obtain ⟨p2, hp2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory s₂ v₂
      obtain ⟨e2, he2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p2
      have hpe1 := realize_provFormula_term_eval xs (ts 0) hs₁ hv₁ hp1 he1
      have hpe2 := realize_provFormula_term_eval xs (ts 1) hs₂ hv₂ hp2 he2
      have htc_s1 := termSubstNumVec_isTermCode0 xs (ts 0) hs₁
      have htc_s2 := termSubstNumVec_isTermCode0 xs (ts 1) hs₂
      have htc_v1 := isTermCodeFormula_of_numeralCode (0 : M) hv₁
      have htc_v2 := isTermCodeFormula_of_numeralCode (0 : M) hv₂
      have hcong := realize_provFormula_atom_cong (Or.inr rfl) htc_s1 htc_v1 htc_s2 htc_v2
        hp1 he1 hp2 he2 hps hbs hpv hbv hpe1 hpe2
      have hrel_eq : Language.Relations.boundedFormula (L := Language.arithmetic)
          (Sum.inr .le) ts = (ts 0).le (ts 1) := by
        change Language.Relations.boundedFormula (L := Language.arithmetic) (Sum.inr .le) ts =
          Language.Relations.boundedFormula (L := Language.arithmetic) (Sum.inr .le) ![ts 0, ts 1]
        congr 1; ext i; fin_cases i <;> rfl
      rw [hrel_eq, Term.realize_le]
      constructor
      · intro htrue
        have hnum := realize_provFormula_numeral_le htrue hv₁ hv₂ hpv hbv
        obtain ⟨i2, hi2, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory bv bs
        exact peanoPresentation.realize_provFormula_mp hi2 (hcong.2 i2 hi2) hnum
      · intro hfalse
        obtain ⟨nbv, hnbv, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory bv
        have hnum := realize_provFormula_numeral_not_le hfalse hv₁ hv₂ hpv hbv hnbv
        obtain ⟨i1, hi1, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory bs bv
        exact prov_imp_trans_code hi1 (negCodeFormula_iff_imp_bot_M.mp hnbv)
          (negCodeFormula_iff_imp_bot_M.mp hnb) (hcong.1 i1 hi1) hnum
  | @imp n φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨b₁, hb₁, _⟩ := existsUnique_substNumVec xs (encodeBoundedFormula φ₁ : M)
    obtain ⟨b₂, hb₂, _⟩ := existsUnique_substNumVec xs (encodeBoundedFormula φ₂ : M)
    obtain ⟨nb₁, hnb₁, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory b₁
    obtain ⟨nb₂, hnb₂, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory b₂
    obtain ⟨b₀, hb₀, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b₁ b₂
    have hb_eq : b = b₀ := uniq_eq_M (existsUnique_substNumVec xs _) hb
      (substNumVec_imp_std hb₁ hb₂ hb₀)
    subst hb_eq
    obtain ⟨h1t, h1f⟩ := ih₁ xs hb₁ hnb₁
    obtain ⟨h2t, h2f⟩ := ih₂ xs hb₂ hnb₂
    rw [BoundedFormula.realize_imp]
    constructor
    · intro himp
      by_cases h1 : φ₁.Realize Empty.elim xs
      · exact prov_imp_of_right hb₀ (h2t (himp h1))
      · exact prov_imp_of_neg hb₀ hnb₁ (h1f h1)
    · intro hnimp
      push Not at hnimp
      exact prov_neg_imp_of_true_false hb₀ hnb₂ hnb (h1t hnimp.1) (h2f hnimp.2)
  | @bdAllLe n t ψ _ ih =>
    rw [realize_bdAllLe]
    constructor
    · intro hall
      refine prov_bdAllLe_of_forall xs t ψ (fun x hx bx hbx ↦ ?_) hb
      obtain ⟨nbx, hnbx, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory bx
      exact (ih (Fin.snoc xs x) hbx hnbx).1 (hall x hx)
    · intro hnall
      push Not at hnall
      obtain ⟨x, hxle, hnx⟩ := hnall
      obtain ⟨bx, hbx, _⟩ := existsUnique_substNumVec (Fin.snoc xs x) (encodeBoundedFormula ψ : M)
      obtain ⟨nbx, hnbx, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory bx
      exact prov_not_bdAllLe_of_witness xs t ψ hxle hbx hnbx ((ih (Fin.snoc xs x) hbx hnbx).2 hnx)
        hb hnb
  | @bdExLe n t ψ _ ih =>
    rw [realize_bdExLe]
    constructor
    · rintro ⟨x, hxle, hx⟩
      obtain ⟨bx, hbx, _⟩ := existsUnique_substNumVec (Fin.snoc xs x) (encodeBoundedFormula ψ : M)
      obtain ⟨nbx, hnbx, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory bx
      exact prov_bdExLe_of_witness xs t ψ hxle hbx ((ih (Fin.snoc xs x) hbx hnbx).1 hx) hb
    · intro hnex
      push Not at hnex
      -- Prove `bdAllLe t (∼ψ)` first, then derive `∼(bdExLe t ψ)` via PA entailment.
      obtain ⟨b_all, hb_all, _⟩ :=
        existsUnique_substNumVec xs (encodeBoundedFormula (BoundedFormula.bdAllLe t (∼ψ)) : M)
      have hprov_all : peanoPresentation.provFormula.Realize Empty.elim ![b_all] := by
        refine prov_bdAllLe_of_forall xs t (∼ψ) (fun x hx bx hbx ↦ ?_) hb_all
        obtain ⟨b0, hb0, _⟩ := existsUnique_substNumVec (Fin.snoc xs x) (encodeBoundedFormula ψ : M)
        obtain ⟨nb0, hnb0, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory b0
        have heq : bx = nb0 := uniq_eq_M (existsUnique_substNumVec (Fin.snoc xs x) _) hbx
          (substNumVec_neg_std hb0 hnb0)
        subst heq
        exact (ih (Fin.snoc xs x) hb0 hnb0).2 (hnex x hx)
      obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b_all nb
      let χ : Language.arithmetic.BoundedFormula Empty n :=
        BoundedFormula.bdAllLe t (∼ψ) ⟹ ∼(BoundedFormula.bdExLe t ψ)
      have hmod : peanoTheory ⊨ᵇ BoundedFormula.alls χ :=
        peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
          rw [realize_alls_iff]; intro ys
          simp only [χ, BoundedFormula.realize_imp, BoundedFormula.realize_not,
            realize_bdAllLe, realize_bdExLe]
          rintro hall ⟨x, hx, hψx⟩; exact hall x hx hψx
      have hsub : SubstNumVec xs (encodeBoundedFormula χ : M) imp_c :=
        substNumVec_imp_std hb_all (substNumVec_neg_std hb hnb) himp_c
      exact peanoPresentation.realize_provFormula_mp himp_c
        (realize_provFormula_of_models_substNumVec χ xs hmod hsub) hprov_all

/-- **Formalized $\Sigma_1$-Completeness (vector form)**: for every `IsOrderSigma1` formula
`φ : BoundedFormula Empty k` and vector `xs : Fin k → M` in any compatible `M ⊨ peanoTheory`,
if `φ` holds at `xs` in `M`, then `peanoTheory` internally proves the numeral-substituted code of
`φ` at `xs`. -/
theorem realize_provFormula_of_isOrderSigma1_vec {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k} (hφ : φ.IsOrderSigma1)
    (xs : Fin k → M) {b : M}
    (hb : SubstNumVec xs (encodeBoundedFormula φ : M) b)
    (htrue : φ.Realize Empty.elim xs) :
    peanoPresentation.provFormula.Realize Empty.elim ![b] := by
  induction hφ generalizing b with
  | of_isOrderDelta0 hd0 =>
    obtain ⟨nb, hnb, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory b
    exact (realize_provFormula_of_isOrderDelta0_vec hd0 xs hb hnb).1 htrue
  | @inf n φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := BoundedFormula.realize_inf.mp htrue
    obtain ⟨b₁, hb₁, _⟩ := existsUnique_substNumVec xs (encodeBoundedFormula φ₁ : M)
    obtain ⟨b₂, hb₂, _⟩ := existsUnique_substNumVec xs (encodeBoundedFormula φ₂ : M)
    obtain ⟨nb₂, hnb₂, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory b₂
    obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b₁ nb₂
    obtain ⟨inf_c, hinf_c, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory imp_c
    have hb_eq : b = inf_c := uniq_eq_M (existsUnique_substNumVec xs _) hb
      (substNumVec_neg_std (substNumVec_imp_std hb₁ (substNumVec_neg_std hb₂ hnb₂) himp_c) hinf_c)
    subst hb_eq
    exact prov_inf_intro hnb₂ himp_c hinf_c (ih₁ xs hb₁ h1) (ih₂ xs hb₂ h2)
  | @sup n φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨b₁, hb₁, _⟩ := existsUnique_substNumVec xs (encodeBoundedFormula φ₁ : M)
    obtain ⟨b₂, hb₂, _⟩ := existsUnique_substNumVec xs (encodeBoundedFormula φ₂ : M)
    obtain ⟨nb₁, hnb₁, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory b₁
    obtain ⟨sup_c, hsup_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory nb₁ b₂
    have hb_eq : b = sup_c := uniq_eq_M (existsUnique_substNumVec xs _) hb
      (substNumVec_imp_std (substNumVec_neg_std hb₁ hnb₁) hb₂ hsup_c)
    subst hb_eq
    rcases BoundedFormula.realize_sup.mp htrue with h1 | h2
    · exact prov_sup_intro_left hnb₁ hsup_c (ih₁ xs hb₁ h1)
    · exact prov_sup_intro_right hsup_c (ih₂ xs hb₂ h2)
  | @bdAllLe n t ψ _ ih =>
    rw [realize_bdAllLe] at htrue
    exact prov_bdAllLe_of_forall xs t ψ (fun x hx bx hbx ↦ ih (Fin.snoc xs x) hbx (htrue x hx)) hb
  | @bdExLe n t ψ _ ih =>
    obtain ⟨x, hxle, hx⟩ := realize_bdExLe.mp htrue
    obtain ⟨bx, hbx, _⟩ := existsUnique_substNumVec (Fin.snoc xs x) (encodeBoundedFormula ψ : M)
    exact prov_bdExLe_of_witness xs t ψ hxle hbx (ih (Fin.snoc xs x) hbx hx) hb
  | @ex n ψ _ ih =>
    obtain ⟨x, hx⟩ := BoundedFormula.realize_ex.mp htrue
    obtain ⟨c_ψ, hc_ψ, _⟩ := existsUnique_substNumVec xs (encodeBoundedFormula ψ : M)
    obtain ⟨bx, hbx, _⟩ := existsUnique_substNumVarFormula_of_models_peanoTheory 0 x c_ψ
    have hprov_x := ih (Fin.snoc xs x) ((substNumVec_snoc xs x _ bx).mpr ⟨c_ψ, hc_ψ, hbx⟩) hx
    obtain ⟨nc_ψ, hnc_ψ, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory c_ψ
    obtain ⟨all_nc, hall_nc, _⟩ :=
      existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) nc_ψ
    obtain ⟨ex_c, hex_c, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory all_nc
    have hb_eq : b = ex_c := uniq_eq_M (existsUnique_substNumVec xs _) hb
      (substNumVec_neg_std (substNumVec_all_std (substNumVec_neg_std hc_ψ hnc_ψ) hall_nc) hex_c)
    subst hb_eq
    exact prov_ex_intro_numeral hbx hnc_ψ hall_nc hex_c hprov_x

/-- **Formalized $\Sigma_1$-Completeness (unary parametric form)**: for any unary `IsOrderSigma1`
formula `φ : BoundedFormula Empty 1` and arbitrary (possibly nonstandard) `x : M` in a compatible
`M ⊨ peanoTheory`, if `φ` holds at `x` and `substNumVarFormula(0, x, ⌈φ⌉, b)`, then
`peanoTheory` internally proves `b`. -/
theorem realize_provFormula_substNum_of_isOrderSigma1 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {φ : Language.arithmetic.BoundedFormula Empty 1} (hφ : φ.IsOrderSigma1) {x b : M}
    (htrue : φ.Realize Empty.elim ![x])
    (hsub : substNumVarFormula.Realize Empty.elim ![0, x, (encodeBoundedFormula φ : M), b]) :
    peanoPresentation.provFormula.Realize Empty.elim ![b] := by
  have hvec : SubstNumVec ![x] (encodeBoundedFormula φ : M) b := by
    refine ⟨(encodeBoundedFormula φ : M), rfl, ?_⟩
    simpa using hsub
  exact realize_provFormula_of_isOrderSigma1_vec hφ ![x] hvec htrue

/-- **Formalized $\Sigma_1$-Completeness (standard sentence form for `peanoTheory`)**: for every
`IsOrderSigma1` sentence `σ`, `peanoTheory ⊨ᵇ σ ⟹ Prov_PA(⌈σ⌉)`. -/
theorem models_provFormula_of_isOrderSigma1 {σ : Language.arithmetic.Sentence}
    (hσ : σ.IsOrderSigma1) :
    peanoTheory ⊨ᵇ (σ ⟹ substNumeral peanoPresentation.provFormula (encodeSentence σ)) :=
  peanoTheory_models_of_compat fun M _ _ _ _ ↦ by
    rw [Sentence.realize_imp, realize_substNumeral_iff]
    intro htrue
    have htrue' : BoundedFormula.Realize σ Empty.elim ![] :=
      (realize_alls_iff (M := M) σ).mp htrue ![]
    exact realize_provFormula_of_isOrderSigma1_vec hσ ![] rfl htrue'

/-- **Formalized $\Sigma_1$-Completeness (sentence form for any presentation extending PA)**:
if `peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)`, then for every `IsOrderSigma1`
sentence `σ`, `peanoTheory ⊨ᵇ σ ⟹ Prov_P(⌈σ⌉)`. -/
theorem ArithTheoryPresentation.models_provFormula_of_isOrderSigma1 {P : ArithTheoryPresentation}
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula))
    {σ : Language.arithmetic.Sentence} (hσ : σ.IsOrderSigma1) :
    peanoTheory ⊨ᵇ (σ ⟹ substNumeral P.provFormula (encodeSentence σ)) :=
  peanoTheory_models_of_compat fun M _ _ _ _ ↦ by
    rw [Sentence.realize_imp, realize_substNumeral_iff]
    intro htrue
    have htrue' : BoundedFormula.Realize σ Empty.elim ![] :=
      (realize_alls_iff (M := M) σ).mp htrue ![]
    have hpa_prov : peanoPresentation.provFormula.Realize Empty.elim ![(encodeSentence σ : M)] :=
      realize_provFormula_of_isOrderSigma1_vec hσ ![] rfl htrue'
    have hmono := (ArithTheoryPresentation.realize_all1_M _).mp
      ((ArithTheoryPresentation.models_provFormula_mono (P₁ := peanoPresentation) (P₂ := P)
        hPA).realize_sentence M) (encodeSentence σ : M)
    exact BoundedFormula.realize_imp.mp hmono hpa_prov

/-- **Formalized $\Sigma_1$-Completeness (standard numeral-substitution form)**: for any unary
`IsOrderSigma1` formula `φ` and standard `n : ℕ`, if `φ` holds at `(n : M)` in a compatible
`M ⊨ peanoTheory`, then `peanoTheory` internally proves `substNumeral φ n`. -/
theorem realize_provFormula_substNumeral_of_isOrderSigma1 {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {φ : Language.arithmetic.BoundedFormula Empty 1} (hφ : φ.IsOrderSigma1) (n : ℕ)
    (htrue : φ.Realize Empty.elim ![(n : M)]) :
    peanoPresentation.provFormula.Realize Empty.elim ![(encodeSentence (substNumeral φ n) : M)] :=
  realize_provFormula_of_isOrderSigma1_vec (isOrderSigma1_substNumeral hφ n) ![] rfl
    ((realize_alls_iff (M := M) (substNumeral φ n)).mp ((realize_substNumeral_iff φ n).mpr htrue)
      ![])

end FormalizedSigma1

end FirstOrder.Arithmetic
