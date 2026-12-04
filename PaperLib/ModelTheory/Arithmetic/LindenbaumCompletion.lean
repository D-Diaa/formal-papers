/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.Arithmetic.LobIncompleteness

/-!
# Definable Greedy Lindenbaum Completion and Pair-Vector Coding in $\mathsf{PA}$

This module develops the definable greedy Lindenbaum completion `T*` of an arbitrary arithmetical
theory presentation `P : ArithTheoryPresentation` inside any compatible model `M ⊨ peanoTheory`,
together with reusable internalized `P`-provability helpers, iterated Cantor pair-vector coding
`pairVecFormula`, and the bounded-formula least-number principle.

## Main declarations

- `FirstOrder.Arithmetic.andCodeFormula`, `FirstOrder.Arithmetic.andCodeFormula_def`,
  `FirstOrder.Arithmetic.realize_andCodeFormula_iff`,
  `FirstOrder.Arithmetic.existsUnique_andCodeFormula`:
  ordered $\Delta_0$-formula defining conjunction Gödel codes `a ⊓ b` and its totality/uniqueness.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_provFormula_of_peanoModels`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_provFormula_of_models_substNumVec`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.exists_provFormula_add_eq`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.exists_provFormula_mul_eq`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.exists_provFormula_le`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.exists_provFormula_not_le`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_provFormula_pairFormula`:
  internalized `P`-provability of $\mathsf{PA}$ consequences, numeral arithmetic equations and
  inequalities, and Cantor pairing for presentations with `peanoTheory ⊆ P.theory`.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.lindenbaumMemFormula`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.MemLindenbaum`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.memLindenbaum_def`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_lindenbaumMemFormula_iff`:
  definable membership predicate `T*` for the greedy Lindenbaum completion of `P` in `M`.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.not_memLindenbaum_of_provFormula_neg`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.memLindenbaum_of_provFormula`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.not_memLindenbaum_bot`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.memLindenbaum_neg_iff`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.memLindenbaum_imp_iff`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.memLindenbaum_substNumVec_imp_of_peanoModels`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.memLindenbaum_substNumVec_imp2_of_peanoModels`,
  `FirstOrder.Arithmetic.memLindenbaum_peanoPresentation_imp_bot_nat`,
  `FirstOrder.Arithmetic.not_memLindenbaum_peanoPresentation_bot_nat`:
  consistency, completeness, and propositional/$\mathsf{PA}$-closure of `T*` when
  `M ⊨ P.conSentence`, together with nontrivial positive and negative witnesses on `ℕ`.
- `FirstOrder.Arithmetic.substNumVec_relabel`, `FirstOrder.Arithmetic.pairVecFormula`,
  `FirstOrder.Arithmetic.pairVecFormula_zero_def`, `FirstOrder.Arithmetic.pairVecFormula_succ_def`,
  `FirstOrder.Arithmetic.realize_pairVecFormula_zero`,
  `FirstOrder.Arithmetic.realize_pairVecFormula_succ`,
  `FirstOrder.Arithmetic.existsUnique_pairVecFormula_pack`,
  `FirstOrder.Arithmetic.existsUnique_pairVecFormula_unpack`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_provFormula_pairVecFormula`,
  `FirstOrder.Arithmetic.pa_exists_least_boundedFormula`:
  bound-variable relabeling for `SubstNumVec`, iterated Cantor pair-vector coding and its
  internalized `P`-provability, and the definable least-number principle for bounded formulas.
-/

public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open scoped FirstOrder.Language

section Helpers

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]

private lemma uniq_eq_M {α : Type*} {Q : α → Prop} (h : ∃! x, Q x) {a b : α}
    (ha : Q a) (hb : Q b) : a = b := by
  obtain ⟨_, _, hu⟩ := h; exact (hu a ha).trans (hu b hb).symm

private lemma models_mono {T₁ T₂ : Language.arithmetic.Theory} (hsub : T₁ ⊆ T₂)
    {σ : Language.arithmetic.Sentence} (h : T₁ ⊨ᵇ σ) : T₂ ⊨ᵇ σ :=
  Theory.models_sentence_iff.mpr fun N ↦ by
    have : ↑N ⊨ T₁ := (Theory.model_iff T₁).mpr fun _ hτ ↦
      Theory.realize_sentence_of_mem T₂ (hsub hτ)
    exact h.realize_sentence N

/-- Ordered $\Delta_0$-formula (`&0 = a, &1 = b, &2 = c`) defining the Gödel code of conjunction
`a ⊓ b` (`c = negCode(impCode(a, negCode b))`). -/
@[expose] def andCodeFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  bdExLe (&2) (bdExLe (&2)
    (negCodeFormula.substBound ![&1, &3] ⊓
     impCodeFormula.substBound ![&0, &3, &4] ⊓
     negCodeFormula.substBound ![&4, &2]))

/-- Definitional equation unfolding `andCodeFormula`. -/
theorem andCodeFormula_def :
    andCodeFormula =
      bdExLe (&2) (bdExLe (&2)
        (negCodeFormula.substBound ![&1, &3] ⊓
         impCodeFormula.substBound ![&0, &3, &4] ⊓
         negCodeFormula.substBound ![&4, &2])) := rfl

variable [M ⊨ peanoTheory]

/-- Realization characterization of `andCodeFormula` in any compatible `M ⊨ peanoTheory`. -/
@[simp, grind =]
theorem realize_andCodeFormula_iff (a b c : M) :
    andCodeFormula.Realize Empty.elim ![a, b, c] ↔
      ∃ nb ab : M, negCodeFormula.Realize Empty.elim ![b, nb] ∧
        impCodeFormula.Realize Empty.elim ![a, nb, ab] ∧
        negCodeFormula.Realize Empty.elim ![ab, c] := by
  simp only [andCodeFormula, realize_bdExLe, BoundedFormula.realize_inf, realize_substBound]
  have hle_neg : ∀ {u v : M}, negCodeFormula.Realize Empty.elim ![u, v] → u ≤ v :=
    fun {u _} huv ↦ by
      rw [negCodeFormula_def] at huv
      simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_substBound] at huv
      obtain ⟨w, hwv, hpu, _⟩ := huv
      have hp : pairFormula.Realize Empty.elim ![u, 0, w] := by
        convert hpu using 1; ext i; fin_cases i <;> simp
      exact (pairFormula_le_of_models_peanoTheory hp).1.trans hwv
  have hle_imp : ∀ {x y z : M}, impCodeFormula.Realize Empty.elim ![x, y, z] → y ≤ z :=
    fun {x y _} h ↦ by
      rw [impCodeFormula_def] at h
      simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_substBound] at h
      obtain ⟨w, hwz, hpxy, _⟩ := h
      have hp : pairFormula.Realize Empty.elim ![x, y, w] := by
        convert hpxy using 1; ext i; fin_cases i <;> simp
      exact (pairFormula_le_of_models_peanoTheory hp).2.trans hwz
  exact ⟨fun ⟨nb, _, ab, _, ⟨h1, h2⟩, h3⟩ ↦ ⟨nb, ab,
      by convert h1 using 1; ext i; fin_cases i <;> simp,
      by convert h2 using 1; ext i; fin_cases i <;> simp,
      by convert h3 using 1; ext i; fin_cases i <;> simp⟩,
    fun ⟨nb, ab, h1, h2, h3⟩ ↦ ⟨nb, (hle_imp h2).trans (hle_neg h3), ab, hle_neg h3,
      ⟨by convert h1 using 1; ext i; fin_cases i <;> simp,
       by convert h2 using 1; ext i; fin_cases i <;> simp⟩,
      by convert h3 using 1; ext i; fin_cases i <;> simp⟩⟩

/-- `andCodeFormula` is total and functional in every compatible `M ⊨ peanoTheory`. -/
theorem existsUnique_andCodeFormula (a b : M) :
    ∃! c : M, andCodeFormula.Realize Empty.elim ![a, b, c] := by
  obtain ⟨nb, hnb, hnb_u⟩ := existsUnique_negCodeFormula_of_models_peanoTheory b
  obtain ⟨ab, hab, hab_u⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a nb
  obtain ⟨c, hc, hc_u⟩ := existsUnique_negCodeFormula_of_models_peanoTheory ab
  refine ⟨c, (realize_andCodeFormula_iff a b c).mpr ⟨nb, ab, hnb, hab, hc⟩, fun c' hc' ↦ ?_⟩
  obtain ⟨nb', ab', hnb', hab', hc''⟩ := (realize_andCodeFormula_iff a b c').mp hc'
  rw [hnb_u nb' hnb'] at hab'; rw [hab_u ab' hab'] at hc''; exact hc_u c' hc''

private lemma substNumVec_and_std {n k : ℕ} {xs : Fin k → M}
    {φ ψ : Language.arithmetic.BoundedFormula Empty n} {b₁ b₂ b : M}
    (h1 : SubstNumVec xs (encodeBoundedFormula φ : M) b₁)
    (h2 : SubstNumVec xs (encodeBoundedFormula ψ : M) b₂)
    (hb : andCodeFormula.Realize Empty.elim ![b₁, b₂, b]) :
    SubstNumVec xs (encodeBoundedFormula (φ ⊓ ψ) : M) b := by
  obtain ⟨_, _, hnb₂, hab, hc⟩ := (realize_andCodeFormula_iff b₁ b₂ b).mp hb
  exact substNumVec_neg_std (substNumVec_imp_std h1 (substNumVec_neg_std h2 hnb₂) hab) hc

/-! ### 1. Arity-0 Propositional Helpers for `P.provFormula` -/

variable {P : ArithTheoryPresentation}

private lemma prov_id {a aa : M} (haa : impCodeFormula.Realize Empty.elim ![a, a, aa]) :
    P.provFormula.Realize Empty.elim ![aa] := by
  obtain ⟨a_aa, ha_aa, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a aa
  obtain ⟨aa_a, haa_a, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory aa a
  obtain ⟨a_aaa, ha_aaa, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a aa_a
  obtain ⟨mid, hmid, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a_aa aa
  obtain ⟨sAx, hsAx, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a_aaa mid
  exact P.realize_provFormula_mp hmid
    (P.realize_provFormula_mp hsAx
      (P.realize_provFormula_propS haa_a ha_aaa ha_aa haa hmid hsAx)
      (P.realize_provFormula_propK haa_a ha_aaa))
    (P.realize_provFormula_propK haa ha_aa)

private lemma prov_imp_trans {a b d ab bd ad : M}
    (hab : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (hbd : impCodeFormula.Realize Empty.elim ![b, d, bd])
    (had : impCodeFormula.Realize Empty.elim ![a, d, ad])
    (h1 : P.provFormula.Realize Empty.elim ![ab]) (h2 : P.provFormula.Realize Empty.elim ![bd]) :
    P.provFormula.Realize Empty.elim ![ad] := by
  obtain ⟨abd, habd, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a bd
  obtain ⟨bd_abd, hbd_abd, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory bd abd
  obtain ⟨ab_ad, hab_ad, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab ad
  obtain ⟨sAx, hsAx, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory abd ab_ad
  exact P.realize_provFormula_mp hab_ad
    (P.realize_provFormula_mp hsAx (P.realize_provFormula_propS hbd habd hab had hab_ad hsAx)
      (P.realize_provFormula_mp hbd_abd (P.realize_provFormula_propK habd hbd_abd) h2)) h1

private lemma prov_efq {a ba : M} (hba : impCodeFormula.Realize Empty.elim ![0, a, ba]) :
    P.provFormula.Realize Empty.elim ![ba] := by
  obtain ⟨na, hna, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory a
  obtain ⟨nna, hnna, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory na
  obtain ⟨k_ax, hk_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory (0 : M) nna
  obtain ⟨dn_ax, hdn_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory nna a
  exact prov_imp_trans hk_ax hdn_ax hba
    (P.realize_provFormula_propK (negCodeFormula_iff_imp_bot_M.mp hnna) hk_ax)
    (P.realize_provFormula_propDN hna hnna hdn_ax)

private lemma prov_imp_of_right {a b ab : M}
    (hab : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (hb : P.provFormula.Realize Empty.elim ![b]) :
    P.provFormula.Realize Empty.elim ![ab] := by
  obtain ⟨k_ax, hk_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b ab
  exact P.realize_provFormula_mp hk_ax (P.realize_provFormula_propK hab hk_ax) hb

private lemma prov_imp_mp_ctx {g a b ab ga gb gd : M}
    (hab : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (hgab : impCodeFormula.Realize Empty.elim ![g, ab, gd])
    (hga : impCodeFormula.Realize Empty.elim ![g, a, ga])
    (hgb : impCodeFormula.Realize Empty.elim ![g, b, gb])
    (h1 : P.provFormula.Realize Empty.elim ![gd]) (h2 : P.provFormula.Realize Empty.elim ![ga]) :
    P.provFormula.Realize Empty.elim ![gb] := by
  obtain ⟨mid, hmid, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ga gb
  obtain ⟨sAx, hsAx, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gd mid
  exact P.realize_provFormula_mp hmid
    (P.realize_provFormula_mp hsAx (P.realize_provFormula_propS hab hgab hga hgb hmid hsAx) h1) h2

private lemma prov_contradict {g a na ga gna ng : M}
    (hna : negCodeFormula.Realize Empty.elim ![a, na])
    (hga : impCodeFormula.Realize Empty.elim ![g, a, ga])
    (hgna : impCodeFormula.Realize Empty.elim ![g, na, gna])
    (hng : negCodeFormula.Realize Empty.elim ![g, ng])
    (h1 : P.provFormula.Realize Empty.elim ![ga]) (h2 : P.provFormula.Realize Empty.elim ![gna]) :
    P.provFormula.Realize Empty.elim ![ng] :=
  prov_imp_mp_ctx (negCodeFormula_iff_imp_bot_M.mp hna) hgna hga
    (negCodeFormula_iff_imp_bot_M.mp hng) h2 h1

private lemma prov_dn_elim {a na nna : M}
    (hna : negCodeFormula.Realize Empty.elim ![a, na])
    (hnna : negCodeFormula.Realize Empty.elim ![na, nna])
    (h : P.provFormula.Realize Empty.elim ![nna]) :
    P.provFormula.Realize Empty.elim ![a] := by
  obtain ⟨dn_ax, hdn_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory nna a
  exact P.realize_provFormula_mp hdn_ax (P.realize_provFormula_propDN hna hnna hdn_ax) h

private lemma prov_neg_imp_of_imp {x y c nx xy c_nx : M}
    (hxy : impCodeFormula.Realize Empty.elim ![x, y, xy])
    (hc_neg : negCodeFormula.Realize Empty.elim ![y, c])
    (hnx : negCodeFormula.Realize Empty.elim ![x, nx])
    (hc_nx : impCodeFormula.Realize Empty.elim ![c, nx, c_nx])
    (h1 : P.provFormula.Realize Empty.elim ![xy]) :
    P.provFormula.Realize Empty.elim ![c_nx] := by
  obtain ⟨x_c, hx_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory x c
  obtain ⟨c_xc, hc_xc, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory c x_c
  obtain ⟨mid, hmid, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory xy nx
  obtain ⟨s_ax, hs_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory x_c mid
  obtain ⟨c_mid, hc_mid, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory c mid
  obtain ⟨c_xy, hc_xy, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory c xy
  exact prov_imp_mp_ctx hmid hc_mid hc_xy hc_nx
    (prov_imp_trans hc_xc hs_ax hc_mid (P.realize_provFormula_propK hx_c hc_xc)
      (P.realize_provFormula_propS (negCodeFormula_iff_imp_bot_M.mp hc_neg) hx_c hxy
        (negCodeFormula_iff_imp_bot_M.mp hnx) hmid hs_ax))
    (prov_imp_of_right hc_xy h1)

private lemma prov_neg_imp_of_neg_right {a b ab na na_ab : M}
    (hab : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (hna : negCodeFormula.Realize Empty.elim ![a, na])
    (hna_ab : impCodeFormula.Realize Empty.elim ![na, ab, na_ab]) :
    P.provFormula.Realize Empty.elim ![na_ab] := by
  obtain ⟨b0, hb0, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory (0 : M) b
  obtain ⟨a_b0, ha_b0, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a b0
  obtain ⟨k_ax, hk_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b0 a_b0
  obtain ⟨s_ax, hs_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory a_b0 na_ab
  exact P.realize_provFormula_mp hs_ax
    (P.realize_provFormula_propS hb0 ha_b0 (negCodeFormula_iff_imp_bot_M.mp hna) hab hna_ab hs_ax)
    (P.realize_provFormula_mp hk_ax (P.realize_provFormula_propK ha_b0 hk_ax) (prov_efq hb0))

private lemma prov_and_left {a b c res : M}
    (hc : andCodeFormula.Realize Empty.elim ![a, b, c])
    (hres : impCodeFormula.Realize Empty.elim ![c, a, res]) :
    P.provFormula.Realize Empty.elim ![res] := by
  obtain ⟨_, ab, _, hab, hc_neg⟩ := (realize_andCodeFormula_iff a b c).mp hc
  obtain ⟨na, hna, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory a
  obtain ⟨nna, hnna, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory na
  obtain ⟨na_ab, hna_ab, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory na ab
  obtain ⟨c_nna, hc_nna, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory c nna
  obtain ⟨dn_ax, hdn_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory nna a
  exact prov_imp_trans hc_nna hdn_ax hres
    (prov_neg_imp_of_imp hna_ab hc_neg hnna hc_nna (prov_neg_imp_of_neg_right hab hna hna_ab))
    (P.realize_provFormula_propDN hna hnna hdn_ax)

private lemma prov_and_right {a b c res : M}
    (hc : andCodeFormula.Realize Empty.elim ![a, b, c])
    (hres : impCodeFormula.Realize Empty.elim ![c, b, res]) :
    P.provFormula.Realize Empty.elim ![res] := by
  obtain ⟨nb, ab, hnb, hab, hc_neg⟩ := (realize_andCodeFormula_iff a b c).mp hc
  obtain ⟨nnb, hnnb, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory nb
  obtain ⟨nb_ab, hnb_ab, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory nb ab
  obtain ⟨c_nnb, hc_nnb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory c nnb
  obtain ⟨dn_ax, hdn_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory nnb b
  exact prov_imp_trans hc_nnb hdn_ax hres
    (prov_neg_imp_of_imp hnb_ab hc_neg hnnb hc_nnb (P.realize_provFormula_propK hab hnb_ab))
    (P.realize_provFormula_propDN hnb hnnb hdn_ax)

private lemma prov_and_intro {a b c : M}
    (hc : andCodeFormula.Realize Empty.elim ![a, b, c])
    (ha : P.provFormula.Realize Empty.elim ![a]) (hb : P.provFormula.Realize Empty.elim ![b]) :
    P.provFormula.Realize Empty.elim ![c] := by
  obtain ⟨nb, ab, hnb, hab, hc_neg⟩ := (realize_andCodeFormula_iff a b c).mp hc
  obtain ⟨ab_a, hab_a, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab a
  obtain ⟨ab_nb, hab_nb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab nb
  obtain ⟨ab_ab, hab_ab, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab ab
  obtain ⟨ab_b, hab_b, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory ab b
  exact prov_contradict hnb hab_b hab_nb hc_neg (prov_imp_of_right hab_b hb)
    (prov_imp_mp_ctx hab hab_ab hab_a hab_nb (prov_id hab_ab) (prov_imp_of_right hab_a ha))

private lemma prov_ex_intro_numeral {n a sub_a na all_na ex_a : M}
    (hsub : substNumVarFormula.Realize Empty.elim ![0, n, a, sub_a])
    (hna : negCodeFormula.Realize Empty.elim ![a, na])
    (hall : pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, na, all_na])
    (hex : negCodeFormula.Realize Empty.elim ![all_na, ex_a])
    (hprov : P.provFormula.Realize Empty.elim ![sub_a]) :
    P.provFormula.Realize Empty.elim ![ex_a] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨nsub, hnsub, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory sub_a
  obtain ⟨inst_c, hinst_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory all_na nsub
  obtain ⟨all_sub, hall_sub, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory all_na sub_a
  refine prov_contradict hnsub hall_sub hinst_c hex (prov_imp_of_right hall_sub hprov) ?_
  obtain ⟨e, he, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) inst_c
  obtain ⟨c0, hc0⟩ := exists_betaFormula_base_of_models_peanoTheory e
  obtain ⟨p0, hp0, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) c0
  rw [P.provFormula_def, BoundedFormula.realize_ex]
  refine ⟨p0, ?_⟩
  rw [show Fin.snoc (![inst_c] : Fin 1 → M) p0 = ![inst_c, p0] by ext j; fin_cases j <;> rfl,
    P.prfFormula_def, ArithTheoryPresentation.realize_prfFormulaOf_M]
  refine ⟨0, (pairFormula_le_of_models_peanoTheory hp0).1,
    c0, (pairFormula_le_of_models_peanoTheory hp0).2, hp0, ⟨e, he, hc0⟩, fun i hi ↦ ?_⟩
  cases le_antisymm hi zero_le
  exact ⟨e, 0, inst_c, he, hc0, (ArithTheoryPresentation.realize_prfStepWith_M _ _ _ _ _).mpr
    (Or.inr (Or.inr (Or.inl ((ArithTheoryPresentation.realize_prfCoreLogicFormula_M 0 inst_c).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨na, n, all_na, nsub, hall, substNumVarFormula_neg hna hsub hnsub, hinst_c⟩)))))))))⟩

/-- Bound-variable relabeling preserves `SubstNumVec` in every compatible `M ⊨ peanoTheory`. -/
theorem substNumVec_relabel {k₁ k₂ : ℕ} (xs₁ : Fin k₁ → M) (xs₂ : Fin k₂ → M) (σ : Fin k₁ → Fin k₂)
    (hσ : ∀ i, xs₂ (σ i) = xs₁ i) (φ : Language.arithmetic.BoundedFormula Empty k₁) {b : M}
    (hb : SubstNumVec xs₁ (encodeBoundedFormula φ : M) b) :
    SubstNumVec xs₂ (encodeBoundedFormula (φ.substBound (fun i ↦ &(σ i))) : M) b := by
  refine substNumVec_substBound_of_vars xs₁ xs₂ le_rfl le_rfl (by omega) φ (fun i ↦ &(σ i))
    (fun i {r} hr ↦ ?_) hb
  obtain ⟨si, hsi, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs₁ i)
  rw [uniq_eq_M (existsUnique_termSubstNumVec xs₁ _) hr (termSubstNumVec_var xs₁ i hsi)]
  exact termSubstNumVec_var xs₂ (σ i) ((hσ i).symm ▸ hsi)

end Helpers

/-! ### 2. Internalized `P`-Provability of Numeral Arithmetic and Pairing -/

section ProvabilityArithmetic

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]

/-- If `peanoTheory ⊆ P.theory` and `peanoTheory ⊨ᵇ σ`, then `P.provFormula` holds at
`encodeSentence σ` in every compatible model `M ⊨ peanoTheory`. -/
theorem ArithTheoryPresentation.realize_provFormula_of_peanoModels (P : ArithTheoryPresentation)
    (hPA : peanoTheory ⊆ P.theory) {σ : Language.arithmetic.Sentence} (h : peanoTheory ⊨ᵇ σ) :
    P.provFormula.Realize Empty.elim ![(encodeSentence σ : M)] :=
  (realize_substNumeral_iff _ _).mp
    ((P.models_provFormula_of_models (models_mono hPA h)).realize_sentence M)

/-- If `peanoTheory ⊆ P.theory` and `peanoTheory ⊨ᵇ BoundedFormula.alls φ`, then `P.provFormula`
holds at any `SubstNumVec xs (encodeBoundedFormula φ : M)` instance in a compatible
`M ⊨ peanoTheory`. -/
theorem ArithTheoryPresentation.realize_provFormula_of_models_substNumVec
    (P : ArithTheoryPresentation) (hPA : peanoTheory ⊆ P.theory) :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) (xs : Fin k → M) {b : M},
      peanoTheory ⊨ᵇ BoundedFormula.alls φ →
      SubstNumVec xs (encodeBoundedFormula φ : M) b →
      P.provFormula.Realize Empty.elim ![b]
  | 0, φ, _, _, hmod, hb => by subst hb; exact P.realize_provFormula_of_peanoModels hPA hmod
  | _ + 1, φ, xs, _, hmod, ⟨a', ha', hsub⟩ => by
    obtain ⟨all_a', hall_a', _⟩ :=
      existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) a'
    exact P.realize_provFormula_allInst_numeral hall_a' hsub
      (P.realize_provFormula_of_models_substNumVec hPA (∀' φ) (Fin.init xs)
        (by simpa [BoundedFormula.alls] using hmod) (substNumVec_all_std ha' hall_a'))

private lemma realize_provFormula_P_numeral_bin {P : ArithTheoryPresentation}
    (op : M → M → M) (tag : M) (opT tagT : Language.arithmetic.Term (Empty ⊕ Fin 9))
    (hopT : ∀ xs : Fin 9 → M, opT.realize (Sum.elim Empty.elim xs) = op (xs 0) (xs 1))
    (htagT : ∀ xs : Fin 9 → M, tagT.realize (Sum.elim Empty.elim xs) = tag)
    (hbase_step : ∀ {a sa p1 t1 p2 e2 sab0 : M},
      numeralCodeFormula.Realize Empty.elim ![a, sa] →
      pairFormula.Realize Empty.elim ![sa, (Nat.pair 1 0 : M), p1] →
      pairFormula.Realize Empty.elim ![tag, p1, t1] →
      numeralCodeFormula.Realize Empty.elim ![op a 0, sab0] →
      pairFormula.Realize Empty.elim ![t1, sab0, p2] →
      pairFormula.Realize Empty.elim ![1, p2, e2] → P.provFormula.Realize Empty.elim ![e2])
    (hsucc_step : ∀ {a y sa' sy say p_ay t_ay pe_ay e_ay sy1 say1 p1 t1 p2 e2 py1 : M},
      numeralCodeFormula.Realize Empty.elim ![a, sa'] →
      numeralCodeFormula.Realize Empty.elim ![y, sy] →
      numeralCodeFormula.Realize Empty.elim ![op a y, say] →
      pairFormula.Realize Empty.elim ![sa', sy, p_ay] →
      pairFormula.Realize Empty.elim ![tag, p_ay, t_ay] →
      pairFormula.Realize Empty.elim ![t_ay, say, pe_ay] →
      pairFormula.Realize Empty.elim ![1, pe_ay, e_ay] → P.provFormula.Realize Empty.elim ![e_ay] →
      pairFormula.Realize Empty.elim ![sy, (Nat.pair 2 0 : M), py1] →
      pairFormula.Realize Empty.elim ![1 + 1 + 1, py1, sy1] →
      numeralCodeFormula.Realize Empty.elim ![op a (y + 1), say1] →
      pairFormula.Realize Empty.elim ![sa', sy1, p1] →
      pairFormula.Realize Empty.elim ![tag, p1, t1] →
      pairFormula.Realize Empty.elim ![t1, say1, p2] →
      pairFormula.Realize Empty.elim ![1, p2, e2] → P.provFormula.Realize Empty.elim ![e2])
    {a b sa sb sab p_op t_op p_eq eq_c : M}
    (hsa : numeralCodeFormula.Realize Empty.elim ![a, sa])
    (hsb : numeralCodeFormula.Realize Empty.elim ![b, sb])
    (hsab : numeralCodeFormula.Realize Empty.elim ![op a b, sab])
    (hp_op : pairFormula.Realize Empty.elim ![sa, sb, p_op])
    (ht_op : pairFormula.Realize Empty.elim ![tag, p_op, t_op])
    (hp_eq : pairFormula.Realize Empty.elim ![t_op, sab, p_eq])
    (heq : pairFormula.Realize Empty.elim ![1, p_eq, eq_c]) :
    P.provFormula.Realize Empty.elim ![eq_c] := by
  let indF : Language.arithmetic.BoundedFormula Empty 2 :=
    ∃' ∃' ∃' ∃' ∃' ∃' ∃'
      (numeralCodeFormula.substBound ![&0, &2] ⊓ numeralCodeFormula.substBound ![&1, &3] ⊓
       numeralCodeFormula.substBound ![opT, &4] ⊓ pairFormula.substBound ![&2, &3, &5] ⊓
       pairFormula.substBound ![tagT, &5, &6] ⊓ pairFormula.substBound ![&6, &4, &7] ⊓
       pairFormula.substBound ![1, &7, &8] ⊓ P.provFormula.substBound ![&8])
  have hindF : ∀ y : M, indF.Realize Empty.elim (Fin.snoc ![a] y) ↔
      ∃ sa' sb' sab' p1 t1 p2 e2 : M,
        numeralCodeFormula.Realize Empty.elim ![a, sa'] ∧
        numeralCodeFormula.Realize Empty.elim ![y, sb'] ∧
        numeralCodeFormula.Realize Empty.elim ![op a y, sab'] ∧
        pairFormula.Realize Empty.elim ![sa', sb', p1] ∧
        pairFormula.Realize Empty.elim ![tag, p1, t1] ∧
        pairFormula.Realize Empty.elim ![t1, sab', p2] ∧
        pairFormula.Realize Empty.elim ![1, p2, e2] ∧
        P.provFormula.Realize Empty.elim ![e2] := fun y ↦ by
    simp only [indF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_substBound,
      and_assoc]
    refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
      exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ ?_
    refine and_congr (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp))) <|
      and_congr (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp))) <|
      and_congr (iff_of_eq (congrArg _ (by
        ext i; fin_cases i
        · change opT.realize (Sum.elim Empty.elim _) = op a y; rw [hopT]; simp
        · simp))) <|
      and_congr (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp))) <|
      and_congr (iff_of_eq (congrArg _ (by
        ext i; fin_cases i
        · change tagT.realize (Sum.elim Empty.elim _) = tag; exact htagT _
        · simp
        · simp))) <|
      and_congr (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp))) <|
      and_congr (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp)))
        (iff_of_eq (congrArg _ (by ext i; fin_cases i; simp)))
  have hbase : indF.Realize Empty.elim (Fin.snoc ![a] 0) := by
    obtain ⟨sab0, hsab0, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (op a 0)
    obtain ⟨p1, hp1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sa (Nat.pair 1 0 : M)
    obtain ⟨t1, ht1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag p1
    obtain ⟨p2, hp2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t1 sab0
    obtain ⟨e2, he2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p2
    exact (hindF 0).mpr ⟨sa, (Nat.pair 1 0 : M), sab0, p1, t1, p2, e2, hsa,
      realize_numeralCodeFormula_zero, hsab0, hp1, ht1, hp2, he2,
      hbase_step hsa hp1 ht1 hsab0 hp2 he2⟩
  have hstep : ∀ y : M, indF.Realize Empty.elim (Fin.snoc ![a] y) →
      indF.Realize Empty.elim (Fin.snoc ![a] (y + 1)) := fun y hy ↦ by
    obtain ⟨sa', sy, say, p_ay, t_ay, pe_ay, e_ay, hsa', hsy, hsay, hp_ay, ht_ay, hpe_ay, he_ay,
      hih⟩ := (hindF y).mp hy
    obtain ⟨py1, hpy1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sy (Nat.pair 2 0 : M)
    obtain ⟨sy1, hsy1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) py1
    obtain ⟨say1, hsay1, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (op a (y + 1))
    obtain ⟨p1, hp1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sa' sy1
    obtain ⟨t1, ht1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tag p1
    obtain ⟨p2, hp2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory t1 say1
    obtain ⟨e2, he2, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p2
    exact (hindF (y + 1)).mpr ⟨sa', sy1, say1, p1, t1, p2, e2, hsa',
      realize_numeralCodeFormula_succ hsy hpy1 hsy1, hsay1, hp1, ht1, hp2, he2,
      hsucc_step hsa' hsy hsay hp_ay ht_ay hpe_ay he_ay hih hpy1 hsy1 hsay1 hp1 ht1 hp2 he2⟩
  obtain ⟨sa', sb', sab', p1, t1, p2, e2, hsa', hsb', hsab', hp1, ht1, hp2, he2, hprov⟩ :=
    (hindF b).mp (ArithTheoryPresentation.pa_induction indF ![a] hbase hstep b)
  rw [uniq_eq_M (existsUnique_numeralCodeFormula_of_models_peanoTheory a) hsa' hsa,
    uniq_eq_M (existsUnique_numeralCodeFormula_of_models_peanoTheory b) hsb' hsb] at hp1
  rw [uniq_eq_M (existsUnique_pairFormula_of_models_peanoTheory _ _) hp1 hp_op] at ht1
  rw [uniq_eq_M (existsUnique_pairFormula_of_models_peanoTheory _ _) ht1 ht_op,
    uniq_eq_M (existsUnique_numeralCodeFormula_of_models_peanoTheory (op a b)) hsab' hsab] at hp2
  rw [uniq_eq_M (existsUnique_pairFormula_of_models_peanoTheory _ _) hp2 hp_eq] at he2
  rwa [uniq_eq_M (existsUnique_pairFormula_of_models_peanoTheory _ _) he2 heq] at hprov

/-- Internalized numeral addition equation for `P`: if `xs i + xs j = xs l` in a compatible
`M ⊨ peanoTheory` and `peanoTheory ⊆ P.theory`, then `P` internally proves `num(xs i) + num(xs j) =
num(xs l)`. -/
theorem ArithTheoryPresentation.exists_provFormula_add_eq (P : ArithTheoryPresentation)
    (hPA : peanoTheory ⊆ P.theory) {k : ℕ} (xs : Fin k → M) (i j l : Fin k)
    (hij : xs i + xs j = xs l) :
    ∃ eq_c : M, SubstNumVec xs (encodeBoundedFormula ((&i + &j) =' &l) : M) eq_c ∧
      P.provFormula.Realize Empty.elim ![eq_c] := by
  obtain ⟨si, hsi, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs i)
  obtain ⟨sj, hsj, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs j)
  obtain ⟨sl, hsl, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs l)
  obtain ⟨pa, hpa, _⟩ := existsUnique_pairFormula_of_models_peanoTheory si sj
  obtain ⟨ta, hta, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) pa
  obtain ⟨p_eq, hp_eq, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ta sl
  obtain ⟨eq_c, heq, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p_eq
  refine ⟨eq_c, substNumVec_equal_std (termSubstNumVec_bin_std_add (termSubstNumVec_var xs i hsi)
      (termSubstNumVec_var xs j hsj) hpa hta) (termSubstNumVec_var xs l hsl) hp_eq heq,
    realize_provFormula_P_numeral_bin (· + ·) (1 + 1 + 1) (&0 + &1) (1 + 1 + 1)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun {a _ _ _ p2 _ _} hsa hp1 ht1 hsab0 hp2 he2 ↦ ?_)
      (fun {a y _ _ say _ _ _ e_ay _ _ _ _ p2 e2 _} hsa' hsy hsay hp_ay ht_ay hpe_ay he_ay hih
        hpy1 hsy1 hsay1 hp1 ht1 hp2 he2 ↦ ?_) hsi hsj (hij.symm ▸ hsl) hpa hta hp_eq heq⟩
  · rw [uniq_eq_M (existsUnique_numeralCodeFormula_of_models_peanoTheory (a + 0)) hsab0
      (by rwa [add_zero])] at hp2
    exact P.realize_provFormula_of_models_substNumVec hPA ((&0 + 0) =' &0) ![a]
      (peanoTheory_models_of_compat fun N _ _ _ _ ↦ by rw [realize_alls_iff]; simp)
      (substNumVec_equal_std (termSubstNumVec_bin_std_add (termSubstNumVec_var ![a] 0 hsa)
        (termSubstNumVec_zero_code ![a]) hp1 ht1) (termSubstNumVec_var ![a] 0 hsa) hp2 he2)
  · obtain ⟨pa1, hpa1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory say (Nat.pair 2 0 : M)
    obtain ⟨sa1, hsa1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) pa1
    rw [uniq_eq_M (existsUnique_numeralCodeFormula_of_models_peanoTheory (a + (y + 1))) hsay1
      (by rw [← add_assoc]; exact realize_numeralCodeFormula_succ hsay hpa1 hsa1)] at hp2
    obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e_ay e2
    let ys : Fin 3 → M := ![a, y, a + y]
    exact P.realize_provFormula_mp himp_c
      (P.realize_provFormula_of_models_substNumVec hPA
        (((&0 + &1) =' &2) ⟹ ((&0 + (&1 + 1)) =' (&2 + 1))) ys
        (peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
          rw [realize_alls_iff]; intro zs
          simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_add,
            realize_one, Function.comp_apply, Term.realize_var, Sum.elim_inr]
          intro h; rw [← add_assoc, h])
        (substNumVec_imp_std
          (substNumVec_equal_std (termSubstNumVec_bin_std_add (termSubstNumVec_var ys 0 hsa')
              (termSubstNumVec_var ys 1 hsy) hp_ay ht_ay)
            (termSubstNumVec_var ys 2 hsay) hpe_ay he_ay)
          (substNumVec_equal_std (termSubstNumVec_bin_std_add (termSubstNumVec_var ys 0 hsa')
            (termSubstNumVec_bin_std_add (termSubstNumVec_var ys 1 hsy)
              (termSubstNumVec_one_code ys) hpy1 hsy1) hp1 ht1)
            (termSubstNumVec_bin_std_add (termSubstNumVec_var ys 2 hsay)
              (termSubstNumVec_one_code ys) hpa1 hsa1) hp2 he2) himp_c)) hih

/-- Internalized numeral multiplication equation for `P`: if `xs i * xs j = xs l` in a compatible
`M ⊨ peanoTheory` and `peanoTheory ⊆ P.theory`, then `P` internally proves
`num(xs i) * num(xs j) = num(xs l)`. -/
theorem ArithTheoryPresentation.exists_provFormula_mul_eq (P : ArithTheoryPresentation)
    (hPA : peanoTheory ⊆ P.theory) {k : ℕ} (xs : Fin k → M) (i j l : Fin k)
    (hij : xs i * xs j = xs l) :
    ∃ eq_c : M, SubstNumVec xs (encodeBoundedFormula ((&i * &j) =' &l) : M) eq_c ∧
      P.provFormula.Realize Empty.elim ![eq_c] := by
  obtain ⟨si, hsi, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs i)
  obtain ⟨sj, hsj, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs j)
  obtain ⟨sl, hsl, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs l)
  obtain ⟨pm, hpm, _⟩ := existsUnique_pairFormula_of_models_peanoTheory si sj
  obtain ⟨tm, htm, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) pm
  obtain ⟨p_eq, hp_eq, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tm sl
  obtain ⟨eq_c, heq, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p_eq
  refine ⟨eq_c, substNumVec_equal_std (termSubstNumVec_bin_std_mul (termSubstNumVec_var xs i hsi)
      (termSubstNumVec_var xs j hsj) hpm htm) (termSubstNumVec_var xs l hsl) hp_eq heq,
    realize_provFormula_P_numeral_bin (· * ·) (1 + 1 + 1 + 1) (&0 * &1) (1 + 1 + 1 + 1)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun {a _ _ _ p2 _ _} hsa hp1 ht1 hsab0 hp2 he2 ↦ ?_)
      (fun {a y _ _ _ _ _ _ e_ay _ _ _ _ p2 e2 _} hsa' hsy hsay hp_ay ht_ay hpe_ay he_ay hih
        hpy1 hsy1 hsay1 hp1 ht1 hp2 he2 ↦ ?_) hsi hsj (hij.symm ▸ hsl) hpm htm hp_eq heq⟩
  · rw [uniq_eq_M (existsUnique_numeralCodeFormula_of_models_peanoTheory (a * 0)) hsab0
      (by rw [mul_zero]; exact realize_numeralCodeFormula_zero)] at hp2
    exact P.realize_provFormula_of_models_substNumVec hPA ((&0 * 0) =' 0) ![a]
      (peanoTheory_models_of_compat fun N _ _ _ _ ↦ by rw [realize_alls_iff]; simp)
      (substNumVec_equal_std (termSubstNumVec_bin_std_mul (termSubstNumVec_var ![a] 0 hsa)
        (termSubstNumVec_zero_code ![a]) hp1 ht1) (termSubstNumVec_zero_code ![a]) hp2 he2)
  · let xs4 : Fin 4 → M := ![a, y, a * y, a * (y + 1)]
    obtain ⟨e_add, hsub_add, hprov_add⟩ := P.exists_provFormula_add_eq hPA xs4 2 0 3
      (by simp [xs4, mul_add, mul_one])
    obtain ⟨imp2, himp2, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e_add e2
    obtain ⟨imp1, himp1, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e_ay imp2
    exact P.realize_provFormula_mp himp2 (P.realize_provFormula_mp himp1
      (P.realize_provFormula_of_models_substNumVec hPA
        (((&0 * &1) =' &2) ⟹ ((&2 + &0) =' &3) ⟹ ((&0 * (&1 + 1)) =' &3)) xs4
        (peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
          rw [realize_alls_iff]; intro ys
          simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_add,
            realize_mul, realize_one, Function.comp_apply, Term.realize_var, Sum.elim_inr]
          intro h1 h2; rw [mul_add, mul_one, h1, h2])
        (substNumVec_imp_std
          (substNumVec_equal_std (termSubstNumVec_bin_std_mul (termSubstNumVec_var xs4 0 hsa')
              (termSubstNumVec_var xs4 1 hsy) hp_ay ht_ay)
            (termSubstNumVec_var xs4 2 hsay) hpe_ay he_ay)
          (substNumVec_imp_std hsub_add
            (substNumVec_equal_std (termSubstNumVec_bin_std_mul (termSubstNumVec_var xs4 0 hsa')
              (termSubstNumVec_bin_std_add (termSubstNumVec_var xs4 1 hsy)
                (termSubstNumVec_one_code xs4) hpy1 hsy1) hp1 ht1)
              (termSubstNumVec_var xs4 3 hsay1) hp2 he2) himp2) himp1)) hih) hprov_add

/-- Internalized numeral inequality for `P`: if `xs i ≤ xs j` in a compatible `M ⊨ peanoTheory`
and `peanoTheory ⊆ P.theory`, then `P` internally proves `num(xs i) ≤ num(xs j)`. -/
theorem ArithTheoryPresentation.exists_provFormula_le (P : ArithTheoryPresentation)
    (hPA : peanoTheory ⊆ P.theory) {k : ℕ} (xs : Fin k → M) (i j : Fin k) (hle : xs i ≤ xs j) :
    ∃ le_c : M, SubstNumVec xs (encodeBoundedFormula ((&i).le (&j)) : M) le_c ∧
      P.provFormula.Realize Empty.elim ![le_c] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨d, hd⟩ := exists_add_of_le hle
  let ys : Fin 3 → M := ![xs i, d, xs j]
  obtain ⟨e_ad, hsub_ad, hprov_ad⟩ := P.exists_provFormula_add_eq hPA ys 0 1 2 hd.symm
  obtain ⟨si, hsi, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs i)
  obtain ⟨sj, hsj, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs j)
  obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory si sj
  obtain ⟨le_c, hle_c, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1) p
  obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e_ad le_c
  exact ⟨le_c, substNumVec_le_std (termSubstNumVec_var xs i hsi) (termSubstNumVec_var xs j hsj)
      hp hle_c, P.realize_provFormula_mp himp_c
    (P.realize_provFormula_of_models_substNumVec hPA (((&0 + &1) =' &2) ⟹ (&0).le (&2)) ys
      (peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
        obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : N ⊨ paMinusTheory)
        rw [realize_alls_iff]; intro zs
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, Term.realize_le,
          realize_add, Function.comp_apply, Term.realize_var, Sum.elim_inr]
        intro h; rw [← h]; exact le_self_add)
      (substNumVec_imp_std hsub_ad (substNumVec_le_std (termSubstNumVec_var ys 0 hsi)
        (termSubstNumVec_var ys 2 hsj) hp hle_c) himp_c)) hprov_ad⟩

/-- Internalized numeral inequality refutation for `P`: if `¬ xs i ≤ xs j` in a compatible
`M ⊨ peanoTheory` and `peanoTheory ⊆ P.theory`, then `P` internally proves
`∼(num(xs i) ≤ num(xs j))`. -/
theorem ArithTheoryPresentation.exists_provFormula_not_le (P : ArithTheoryPresentation)
    (hPA : peanoTheory ⊆ P.theory) {k : ℕ} (xs : Fin k → M) (i j : Fin k) (hnle : ¬ xs i ≤ xs j) :
    ∃ nle_c : M, SubstNumVec xs (encodeBoundedFormula (∼((&i).le (&j))) : M) nle_c ∧
      P.provFormula.Realize Empty.elim ![nle_c] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨d, hd⟩ := exists_add_of_le (Order.add_one_le_iff.mpr (lt_of_not_ge hnle))
  let zs : Fin 3 → M := ![xs j, d, xs i]
  obtain ⟨si, hsi, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs i)
  obtain ⟨sj, hsj, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (xs j)
  obtain ⟨sd, hsd, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory d
  obtain ⟨pd1, hpd1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sd (Nat.pair 2 0 : M)
  obtain ⟨sd1, hsd1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) pd1
  obtain ⟨e_sum, hsub_sum, hprov_sum⟩ := P.exists_provFormula_add_eq hPA ![xs j, d + 1, xs i] 0 1 2
    (by change xs j + (d + 1) = xs i; rw [hd, add_comm d 1, ← add_assoc])
  obtain ⟨pj1, hpj1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory sj sd1
  obtain ⟨tj1, htj1, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) pj1
  obtain ⟨pe_sum, hpe_sum, _⟩ := existsUnique_pairFormula_of_models_peanoTheory tj1 si
  obtain ⟨e_sum', he_sum', _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) pe_sum
  have hnum_d1 := realize_numeralCodeFormula_succ hsd hpd1 hsd1
  rw [uniq_eq_M (existsUnique_substNumVec ![xs j, d + 1, xs i] _) hsub_sum
    (substNumVec_equal_std (termSubstNumVec_bin_std_add
        (termSubstNumVec_var ![xs j, d + 1, xs i] 0 hsj)
        (termSubstNumVec_var ![xs j, d + 1, xs i] 1 hnum_d1) hpj1 htj1)
      (termSubstNumVec_var ![xs j, d + 1, xs i] 2 hsi) hpe_sum he_sum')] at hprov_sum
  obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory si sj
  obtain ⟨le_c, hle_c, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1) p
  obtain ⟨nle_c, hnle_c, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory le_c
  obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory e_sum' nle_c
  exact ⟨nle_c, substNumVec_neg_std (substNumVec_le_std (termSubstNumVec_var xs i hsi)
      (termSubstNumVec_var xs j hsj) hp hle_c) hnle_c, P.realize_provFormula_mp himp_c
    (P.realize_provFormula_of_models_substNumVec hPA
      (((&0 + (&1 + 1)) =' &2) ⟹ ∼((&2).le (&0))) zs
      (peanoTheory_models_of_compat fun N _ _ _ _ ↦ by
        obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : N ⊨ paMinusTheory)
        rw [realize_alls_iff]; intro ws
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not,
          BoundedFormula.realize_bdEqual, Term.realize_le, realize_add, realize_one,
          Function.comp_apply, Term.realize_var, Sum.elim_inr]
        intro h; rw [← h]
        exact not_le_of_gt (lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos zero_le zero_lt_one)))
      (substNumVec_imp_std
        (substNumVec_equal_std (termSubstNumVec_bin_std_add (termSubstNumVec_var zs 0 hsj)
            (termSubstNumVec_bin_std_add (termSubstNumVec_var zs 1 hsd)
              (termSubstNumVec_one_code zs) hpd1 hsd1) hpj1 htj1)
          (termSubstNumVec_var zs 2 hsi) hpe_sum he_sum')
        (substNumVec_neg_std (substNumVec_le_std (termSubstNumVec_var zs 2 hsi)
          (termSubstNumVec_var zs 0 hsj) hp hle_c) hnle_c) himp_c)) hprov_sum⟩

/-- Internalized Cantor pairing for `P`: if `pairFormula` holds at `(a, b, p)` in a compatible
`M ⊨ peanoTheory` and `peanoTheory ⊆ P.theory`, then `P` internally proves
`pairFormula[num(a), num(b), num(p)]`. -/
theorem ArithTheoryPresentation.realize_provFormula_pairFormula (P : ArithTheoryPresentation)
    (hPA : peanoTheory ⊆ P.theory) {a b p b_code : M}
    (hpair : pairFormula.Realize Empty.elim ![a, b, p])
    (hsub : SubstNumVec ![a, b, p] (encodeBoundedFormula pairFormula : M) b_code) :
    P.provFormula.Realize Empty.elim ![b_code] := by
  have hmp4 : ∀ {k : ℕ} (xs : Fin (3 + k) → M)
      {φ₁ φ₂ φ₃ φ₄ : Language.arithmetic.BoundedFormula Empty (3 + k)} {c₁ c₂ c₃ c₄ : M},
      SubstNumVec xs (encodeBoundedFormula φ₁ : M) c₁ → P.provFormula.Realize Empty.elim ![c₁] →
      SubstNumVec xs (encodeBoundedFormula φ₂ : M) c₂ → P.provFormula.Realize Empty.elim ![c₂] →
      SubstNumVec xs (encodeBoundedFormula φ₃ : M) c₃ → P.provFormula.Realize Empty.elim ![c₃] →
      SubstNumVec xs (encodeBoundedFormula φ₄ : M) c₄ → P.provFormula.Realize Empty.elim ![c₄] →
      xs 0 = a → xs 1 = b → xs (2 : Fin (3 + k)) = p →
      peanoTheory ⊨ᵇ BoundedFormula.alls
        (φ₁ ⟹ φ₂ ⟹ φ₃ ⟹ φ₄ ⟹ pairFormula.substBound (m := 3 + k) ![&0, &1, &2]) →
      P.provFormula.Realize Empty.elim ![b_code] := by
    intro k xs φ₁ φ₂ φ₃ φ₄ c₁ c₂ c₃ c₄ hs1 hp1 hs2 hp2 hs3 hp3 hs4 hp4 h0 h1 h2 hmod
    have hvar3 : SubstNumVec xs
        (encodeBoundedFormula (pairFormula.substBound (m := 3 + k) ![&0, &1, &2]) : M) b_code := by
      let σ : Fin 3 → Fin (3 + k) := ![0, 1, (2 : Fin (3 + k))]
      rw [show (![&0, &1, &2] : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin (3 + k))) =
          (fun j ↦ &(σ j)) by ext j; fin_cases j <;> rfl]
      exact substNumVec_relabel ![a, b, p] xs σ (fun j ↦ by fin_cases j <;> simp [σ, h0, h1, h2])
        pairFormula hsub
    obtain ⟨i4, hi4, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory c₄ b_code
    obtain ⟨i3, hi3, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory c₃ i4
    obtain ⟨i2, hi2, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory c₂ i3
    obtain ⟨i1, hi1, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory c₁ i2
    exact P.realize_provFormula_mp hi4 (P.realize_provFormula_mp hi3 (P.realize_provFormula_mp hi2
      (P.realize_provFormula_mp hi1 (P.realize_provFormula_of_models_substNumVec hPA _ xs hmod
        (substNumVec_imp_std hs1 (substNumVec_imp_std hs2 (substNumVec_imp_std hs3
          (substNumVec_imp_std hs4 hvar3 hi4) hi3) hi2) hi1)) hp1) hp2) hp3) hp4
  by_cases hlt : a < b
  · have hp_val : b * b + a = p := ((realize_pairFormula_iff_of_models_peanoTheory a b p).mp
      hpair).elim (fun h ↦ h.2.symm) (fun h ↦ absurd hlt (not_lt_of_ge h.1))
    let xs4 : Fin 4 → M := ![a, b, p, b * b]
    obtain ⟨c1, hs1, hp1⟩ := P.exists_provFormula_le hPA xs4 0 1 hlt.le
    obtain ⟨c2, hs2, hp2⟩ := P.exists_provFormula_not_le hPA xs4 1 0 (not_le_of_gt hlt)
    obtain ⟨c3, hs3, hp3⟩ := P.exists_provFormula_mul_eq hPA xs4 1 1 3 rfl
    obtain ⟨c4, hs4, hp4⟩ := P.exists_provFormula_add_eq hPA xs4 3 0 2 hp_val
    refine hmp4 (k := 1) xs4 hs1 hp1 hs2 hp2 hs3 hp3 hs4 hp4 rfl rfl rfl
      (peanoTheory_models_of_compat fun N _ _ _ _ ↦ ?_)
    rw [realize_alls_iff]; intro ys
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_le, realize_add, realize_mul,
      BoundedFormula.realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr]
    intro hle1 hnle1 hbb hp1
    convert (realize_pairFormula_iff_of_models_peanoTheory (ys 0) (ys 1) (ys 2)).mpr
      (Or.inl ⟨lt_of_le_not_ge hle1 hnle1, by rw [hbb, hp1]⟩) using 1
    ext i; fin_cases i <;> rfl
  · have hp_val : a * a + a + b = p := ((realize_pairFormula_iff_of_models_peanoTheory a b p).mp
      hpair).elim (fun h ↦ absurd h.1 hlt) (fun h ↦ h.2.symm)
    let xs5 : Fin 5 → M := ![a, b, p, a * a, a * a + a]
    obtain ⟨c1, hs1, hp1⟩ := P.exists_provFormula_le hPA xs5 1 0 (le_of_not_gt hlt)
    obtain ⟨c2, hs2, hp2⟩ := P.exists_provFormula_mul_eq hPA xs5 0 0 3 rfl
    obtain ⟨c3, hs3, hp3⟩ := P.exists_provFormula_add_eq hPA xs5 3 0 4 rfl
    obtain ⟨c4, hs4, hp4⟩ := P.exists_provFormula_add_eq hPA xs5 4 1 2 hp_val
    refine hmp4 (k := 2) xs5 hs1 hp1 hs2 hp2 hs3 hp3 hs4 hp4 rfl rfl rfl
      (peanoTheory_models_of_compat fun N _ _ _ _ ↦ ?_)
    rw [realize_alls_iff]; intro ys
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, Term.realize_le,
      realize_add, realize_mul, BoundedFormula.realize_substBound, Function.comp_apply,
      Term.realize_var, Sum.elim_inr]
    intro hba1 haa ha1 hp1
    convert (realize_pairFormula_iff_of_models_peanoTheory (ys 0) (ys 1) (ys 2)).mpr
      (Or.inr ⟨hba1, by rw [haa, ha1, hp1]⟩) using 1
    ext i; fin_cases i <;> rfl

end ProvabilityArithmetic

/-! ### 3. Definable Greedy Lindenbaum Completion `T*` in `M ⊨ peanoTheory` -/

section LindenbaumCompletion

/-- Step relation (`&0 = g, &1 = i, &2 = g'`) for the greedy Lindenbaum sequence:
if `¬ P.provFormula(¬(g ∧ i))` then `g' = g ∧ i`, else `g' = g ∧ ¬i`. -/
private noncomputable def lindenbaumStepFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' ∃' ∃' ∃' (andCodeFormula.substBound ![&0, &1, &3] ⊓ negCodeFormula.substBound ![&3, &4] ⊓
    negCodeFormula.substBound ![&1, &5] ⊓ andCodeFormula.substBound ![&0, &5, &6] ⊓
    ((∼(P.provFormula.substBound ![&4]) ⊓ (&2 =' &3)) ⊔
     (P.provFormula.substBound ![&4] ⊓ (&2 =' &6))))

/-- Formula (`&0 = seq, &1 = n`) stating that `seq` encodes the greedy Lindenbaum sequence up to
index `n` (`β(seq, 0) = impCode(0, 0)` and `lindenbaumStepFormula` for all `i < n`). -/
private noncomputable def lindenbaumSeqFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  (∃' (impCodeFormula.substBound ![0, 0, &2] ⊓ betaFormula.substBound ![&0, 0, &2])) ⊓
  bdAllLt (&1) (∃' ∃' (betaFormula.substBound ![&0, &2, &3] ⊓
    (lindenbaumStepFormula P).substBound ![&3, &2, &4] ⊓
    betaFormula.substBound ![&0, &2 + 1, &4]))

/-- Formula (`&0 = c`) defining membership `c ∈ T*` in the definable greedy Lindenbaum completion
of `P` inside any compatible `M ⊨ peanoTheory`. -/
noncomputable def ArithTheoryPresentation.lindenbaumMemFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' ∃' ∃' ∃' ((lindenbaumSeqFormula P).substBound ![&1, &0 + 1] ⊓
    betaFormula.substBound ![&1, &0, &2] ⊓ andCodeFormula.substBound ![&2, &0, &3] ⊓
    negCodeFormula.substBound ![&3, &4] ⊓ ∼(P.provFormula.substBound ![&4]))

section MemDef

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]

/-- Membership predicate `P.MemLindenbaum c` (`c ∈ T*`) for the definable greedy Lindenbaum
completion of `P` inside a compatible arithmetic structure `M`. -/
def ArithTheoryPresentation.MemLindenbaum (P : ArithTheoryPresentation) (c : M) : Prop :=
  P.lindenbaumMemFormula.Realize Empty.elim ![c]

/-- Definitional equation unfolding `ArithTheoryPresentation.MemLindenbaum`. -/
theorem ArithTheoryPresentation.memLindenbaum_def (P : ArithTheoryPresentation) (c : M) :
    P.MemLindenbaum c ↔ P.lindenbaumMemFormula.Realize Empty.elim ![c] := Iff.rfl

/-- Realization of `P.lindenbaumMemFormula` at `![c]` is equivalent to `P.MemLindenbaum c`. -/
@[simp, grind =]
theorem ArithTheoryPresentation.realize_lindenbaumMemFormula_iff (P : ArithTheoryPresentation)
    (c : M) : P.lindenbaumMemFormula.Realize Empty.elim ![c] ↔ P.MemLindenbaum c := Iff.rfl

end MemDef

variable {P : ArithTheoryPresentation} {M : Type*} [CommSemiring M] [LinearOrder M]
  [CompatibleArithmetic M]

private lemma realize_lindenbaumStepFormula_M (g i g' : M) :
    (lindenbaumStepFormula P).Realize Empty.elim ![g, i, g'] ↔
      ∃ g_pos n_pos ni g_neg : M,
        andCodeFormula.Realize Empty.elim ![g, i, g_pos] ∧
        negCodeFormula.Realize Empty.elim ![g_pos, n_pos] ∧
        negCodeFormula.Realize Empty.elim ![i, ni] ∧
        andCodeFormula.Realize Empty.elim ![g, ni, g_neg] ∧
        ((¬ P.provFormula.Realize Empty.elim ![n_pos] ∧ g' = g_pos) ∨
         (P.provFormula.Realize Empty.elim ![n_pos] ∧ g' = g_neg)) := by
  simp only [lindenbaumStepFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    realize_substBound, and_assoc]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ ?_
  repeat' refine and_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp))) ?_
  exact or_congr
    (and_congr (not_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j; simp)))) (by simp))
    (and_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j; simp))) (by simp))

private lemma realize_lindenbaumSeqFormula_M (seq n : M) :
    (lindenbaumSeqFormula P).Realize Empty.elim ![seq, n] ↔
      (∃ top_c : M, impCodeFormula.Realize Empty.elim ![0, 0, top_c] ∧
        betaFormula.Realize Empty.elim ![seq, 0, top_c]) ∧
      ∀ i < n, ∃ g g' : M, betaFormula.Realize Empty.elim ![seq, i, g] ∧
        (lindenbaumStepFormula P).Realize Empty.elim ![g, i, g'] ∧
        betaFormula.Realize Empty.elim ![seq, i + 1, g'] := by
  simp only [lindenbaumSeqFormula, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_bdAllLt, realize_substBound, and_assoc]
  exact and_congr
    (exists_congr fun _ ↦ and_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp)))
      (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp))))
    (forall_congr' fun _ ↦ imp_congr Iff.rfl (exists_congr fun _ ↦ exists_congr fun _ ↦
      and_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp)))
        (and_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp)))
          (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp))))))

private lemma memLindenbaum_iff (c : M) :
    P.MemLindenbaum c ↔
      ∃ seq g g_pos n_pos : M, (lindenbaumSeqFormula P).Realize Empty.elim ![seq, c + 1] ∧
        betaFormula.Realize Empty.elim ![seq, c, g] ∧
        andCodeFormula.Realize Empty.elim ![g, c, g_pos] ∧
        negCodeFormula.Realize Empty.elim ![g_pos, n_pos] ∧
        ¬ P.provFormula.Realize Empty.elim ![n_pos] := by
  simp only [ArithTheoryPresentation.MemLindenbaum, ArithTheoryPresentation.lindenbaumMemFormula,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_substBound, and_assoc]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp))) <|
    and_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp))) <|
    and_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp))) <|
    and_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp)))
      (not_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j; simp))))

private lemma not_prov_bot_of_conSentence (hCon : M ⊨ P.conSentence) :
    ¬ P.provFormula.Realize Empty.elim ![(0 : M)] := by
  have hc := hCon
  rw [P.conSentence_def, Sentence.realize_not, realize_substNumeral_iff, botCode_def] at hc
  rwa [show (Nat.pair 0 0 : ℕ) = 0 by decide, Nat.cast_zero] at hc

variable [M ⊨ peanoTheory]

private lemma existsUnique_lindenbaumStepFormula (g i : M) :
    ∃! g' : M, (lindenbaumStepFormula P).Realize Empty.elim ![g, i, g'] := by
  obtain ⟨g_pos, hg_pos, hg_pos_u⟩ := existsUnique_andCodeFormula g i
  obtain ⟨n_pos, hn_pos, hn_pos_u⟩ := existsUnique_negCodeFormula_of_models_peanoTheory g_pos
  obtain ⟨ni, hni, hni_u⟩ := existsUnique_negCodeFormula_of_models_peanoTheory i
  obtain ⟨g_neg, hg_neg, hg_neg_u⟩ := existsUnique_andCodeFormula g ni
  by_cases hprov : P.provFormula.Realize Empty.elim ![n_pos]
  · refine ⟨g_neg, (realize_lindenbaumStepFormula_M g i g_neg).mpr
      ⟨g_pos, n_pos, ni, g_neg, hg_pos, hn_pos, hni, hg_neg, Or.inr ⟨hprov, rfl⟩⟩, fun y hy ↦ ?_⟩
    obtain ⟨gp, np, ni', gn, hgp, hnp, hni', hgn, hcases⟩ :=
      (realize_lindenbaumStepFormula_M g i y).mp hy
    rw [hg_pos_u gp hgp] at hnp; rw [hn_pos_u np hnp] at hcases; rw [hni_u ni' hni'] at hgn
    exact hcases.elim (fun h ↦ absurd hprov h.1) (fun h ↦ h.2 ▸ hg_neg_u gn hgn)
  · refine ⟨g_pos, (realize_lindenbaumStepFormula_M g i g_pos).mpr
      ⟨g_pos, n_pos, ni, g_neg, hg_pos, hn_pos, hni, hg_neg, Or.inl ⟨hprov, rfl⟩⟩, fun y hy ↦ ?_⟩
    obtain ⟨gp, np, _, _, hgp, hnp, _, _, hcases⟩ := (realize_lindenbaumStepFormula_M g i y).mp hy
    have hgp_eq := hg_pos_u gp hgp; rw [hgp_eq] at hnp; rw [hn_pos_u np hnp] at hcases
    exact hcases.elim (fun h ↦ h.2 ▸ hgp_eq) (fun h ↦ absurd h.1 hprov)

private lemma exists_lindenbaumSeq (n : M) :
    ∃ seq : M, (lindenbaumSeqFormula P).Realize Empty.elim ![seq, n] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let indF : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (lindenbaumSeqFormula P).substBound ![&1, &0]
  have hindF : ∀ k : M, indF.Realize Empty.elim (Fin.snoc ![] k) ↔
      ∃ seq : M, (lindenbaumSeqFormula P).Realize Empty.elim ![seq, k] := fun k ↦ by
    simp only [indF, BoundedFormula.realize_ex, realize_substBound]
    exact exists_congr fun _ ↦ iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp))
  have hbase : indF.Realize Empty.elim (Fin.snoc ![] (0 : M)) := by
    obtain ⟨top_c, htop, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory (0 : M) 0
    obtain ⟨seq0, hseq0⟩ := exists_betaFormula_base_of_models_peanoTheory top_c
    exact (hindF 0).mpr ⟨seq0, (realize_lindenbaumSeqFormula_M seq0 0).mpr
      ⟨⟨top_c, htop, hseq0⟩, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩⟩
  have hstep : ∀ k : M, indF.Realize Empty.elim (Fin.snoc ![] k) →
      indF.Realize Empty.elim (Fin.snoc ![] (k + 1)) := fun k hk ↦ by
    obtain ⟨seq, hseq⟩ := (hindF k).mp hk
    obtain ⟨⟨top_c, htop, hb0⟩, hsteps⟩ := (realize_lindenbaumSeqFormula_M seq k).mp hseq
    obtain ⟨gk, hgk, _⟩ := existsUnique_betaFormula_of_models_peanoTheory seq k
    obtain ⟨gk', hstep_k, _⟩ := existsUnique_lindenbaumStepFormula (P := P) gk k
    obtain ⟨seq', hpres, hbk1⟩ := exists_betaFormula_extend_of_models_peanoTheory seq (k + 1) gk'
    refine (hindF (k + 1)).mpr ⟨seq', (realize_lindenbaumSeqFormula_M seq' (k + 1)).mpr
      ⟨⟨top_c, htop, (hpres 0 (add_pos_of_nonneg_of_pos zero_le zero_lt_one) top_c).mpr hb0⟩,
       fun i hi ↦ ?_⟩⟩
    rcases eq_or_lt_of_le (Order.lt_add_one_iff.mp hi) with rfl | hlt
    · exact ⟨gk, gk', (hpres i (lt_add_of_pos_right i zero_lt_one) gk).mpr hgk, hstep_k, hbk1⟩
    · obtain ⟨g, g', hg, hst, hg'⟩ := hsteps i hlt
      exact ⟨g, g', (hpres i (hlt.trans (lt_add_of_pos_right k zero_lt_one)) g).mpr hg,
        hst, (hpres (i + 1) (add_lt_add_left hlt 1) g').mpr hg'⟩
  exact (hindF n).mp (ArithTheoryPresentation.pa_induction indF ![] hbase hstep n)

private lemma lindenbaumSeq_unique {seq₁ seq₂ n₁ n₂ : M}
    (h1 : (lindenbaumSeqFormula P).Realize Empty.elim ![seq₁, n₁])
    (h2 : (lindenbaumSeqFormula P).Realize Empty.elim ![seq₂, n₂]) :
    ∀ i : M, i ≤ n₁ → i ≤ n₂ → ∀ r : M,
      betaFormula.Realize Empty.elim ![seq₁, i, r] ↔
        betaFormula.Realize Empty.elim ![seq₂, i, r] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨⟨top₁, htop₁, hb1_0⟩, hst1⟩ := (realize_lindenbaumSeqFormula_M seq₁ n₁).mp h1
  obtain ⟨⟨top₂, htop₂, hb2_0⟩, hst2⟩ := (realize_lindenbaumSeqFormula_M seq₂ n₂).mp h2
  let indF : Language.arithmetic.BoundedFormula Empty 5 :=
    ((&4).le (&2) ⊓ (&4).le (&3)) ⟹
      ∀' (betaFormula.substBound ![&0, &4, &5] ⇔ betaFormula.substBound ![&1, &4, &5])
  have hindF : ∀ k : M, indF.Realize Empty.elim (Fin.snoc ![seq₁, seq₂, n₁, n₂] k) ↔
      (k ≤ n₁ ∧ k ≤ n₂ → ∀ r : M, betaFormula.Realize Empty.elim ![seq₁, k, r] ↔
        betaFormula.Realize Empty.elim ![seq₂, k, r]) := fun k ↦ by
    simp only [indF, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_iff, Term.realize_le, realize_substBound,
      Function.comp_apply, Term.realize_var, Sum.elim_inr]
    exact imp_congr Iff.rfl (forall_congr' fun _ ↦ iff_congr
      (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp)))
      (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp))))
  have hbase : indF.Realize Empty.elim (Fin.snoc ![seq₁, seq₂, n₁, n₂] 0) := by
    rw [uniq_eq_M (existsUnique_impCodeFormula_of_models_peanoTheory (0 : M) 0) htop₁ htop₂]
      at hb1_0
    exact (hindF 0).mpr fun _ r ↦ ⟨fun hr ↦ by
        rwa [uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory seq₁ 0) hr hb1_0],
      fun hr ↦ by rwa [uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory seq₂ 0) hr hb2_0]⟩
  have hstep : ∀ k : M, indF.Realize Empty.elim (Fin.snoc ![seq₁, seq₂, n₁, n₂] k) →
      indF.Realize Empty.elim (Fin.snoc ![seq₁, seq₂, n₁, n₂] (k + 1)) := fun k hk ↦ by
    have hih := (hindF k).mp hk; rw [hindF]; rintro ⟨hk1, hk2⟩ r
    have hlt1 : k < n₁ := Order.add_one_le_iff.mp hk1
    have hlt2 : k < n₂ := Order.add_one_le_iff.mp hk2
    obtain ⟨g1, g1', hg1, hstep1, hg1'⟩ := hst1 k hlt1
    obtain ⟨g2, g2', hg2, hstep2, hg2'⟩ := hst2 k hlt2
    rw [uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory seq₂ k)
      ((hih ⟨hlt1.le, hlt2.le⟩ g1).mp hg1) hg2] at hstep1
    rw [uniq_eq_M (existsUnique_lindenbaumStepFormula g2 k) hstep1 hstep2] at hg1'
    exact ⟨fun hr ↦ by
        rwa [uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory seq₁ (k + 1)) hr hg1'],
      fun hr ↦ by
        rwa [uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory seq₂ (k + 1)) hr hg2']⟩
  exact fun i hi1 hi2 r ↦
    (hindF i).mp (ArithTheoryPresentation.pa_induction indF ![seq₁, seq₂, n₁, n₂] hbase hstep i)
      ⟨hi1, hi2⟩ r

private lemma lindenbaumSeq_consistent (hCon : M ⊨ P.conSentence) {seq n g ng : M}
    (hseq : (lindenbaumSeqFormula P).Realize Empty.elim ![seq, n])
    (hbg : betaFormula.Realize Empty.elim ![seq, n, g])
    (hng : negCodeFormula.Realize Empty.elim ![g, ng]) :
    ¬ P.provFormula.Realize Empty.elim ![ng] := by
  have hnbot := not_prov_bot_of_conSentence hCon
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let indF : Language.arithmetic.BoundedFormula Empty 3 :=
    (&2).le (&1) ⟹ ∀' ∀' ((betaFormula.substBound ![&0, &2, &3] ⊓
      negCodeFormula.substBound ![&3, &4]) ⟹ ∼(P.provFormula.substBound ![&4]))
  have hindF : ∀ k : M, indF.Realize Empty.elim (Fin.snoc ![seq, n] k) ↔
      (k ≤ n → ∀ gk ngk : M, betaFormula.Realize Empty.elim ![seq, k, gk] →
        negCodeFormula.Realize Empty.elim ![gk, ngk] →
        ¬ P.provFormula.Realize Empty.elim ![ngk]) := fun k ↦ by
    simp only [indF, BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, Term.realize_le, realize_substBound,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc, and_imp]
    exact imp_congr (by simp) (forall_congr' fun _ ↦ forall_congr' fun _ ↦
      imp_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp)))
        (imp_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp)))
          (not_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j; simp))))))
  obtain ⟨⟨top_c, htop, hb0⟩, hsteps⟩ := (realize_lindenbaumSeqFormula_M seq n).mp hseq
  have hbase : indF.Realize Empty.elim (Fin.snoc ![seq, n] 0) :=
    (hindF 0).mpr fun _ gk ngk hbg0 hng0 hprov_ng ↦ by
      rw [uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory seq 0) hbg0 hb0] at hng0
      exact hnbot (P.realize_provFormula_mp (negCodeFormula_iff_imp_bot_M.mp hng0) hprov_ng
        (prov_id htop))
  have hstep : ∀ k : M, indF.Realize Empty.elim (Fin.snoc ![seq, n] k) →
      indF.Realize Empty.elim (Fin.snoc ![seq, n] (k + 1)) := fun k hk ↦ by
    have hih := (hindF k).mp hk; rw [hindF]; intro hk1 gk1 ngk1 hbg1 hng1 hprov_ng1
    have hlt : k < n := Order.add_one_le_iff.mp hk1
    obtain ⟨gk, gk', hbgk, hstep_k, hbgk'⟩ := hsteps k hlt
    rw [uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory seq (k + 1)) hbg1 hbgk'] at hng1
    obtain ⟨g_pos, n_pos, ni, g_neg, hg_pos, hn_pos, hni, hg_neg, hcases⟩ :=
      (realize_lindenbaumStepFormula_M gk k gk').mp hstep_k
    rcases hcases with ⟨hnprov_pos, hgk_eq⟩ | ⟨hprov_pos, hgk_eq⟩ <;> rw [hgk_eq] at hng1
    · rw [uniq_eq_M (existsUnique_negCodeFormula_of_models_peanoTheory g_pos) hng1 hn_pos]
        at hprov_ng1
      exact hnprov_pos hprov_ng1
    · obtain ⟨n_neg, hn_neg, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory g_neg
      rw [uniq_eq_M (existsUnique_negCodeFormula_of_models_peanoTheory g_neg) hng1 hn_neg]
        at hprov_ng1
      obtain ⟨ni1, ab_pos, hni1, hab_pos, hgp_neg⟩ :=
        (realize_andCodeFormula_iff gk k g_pos).mp hg_pos
      rw [uniq_eq_M (existsUnique_negCodeFormula_of_models_peanoTheory k) hni1 hni] at hab_pos
      obtain ⟨nni, ab_neg, hnni, hab_neg, hgn_neg⟩ :=
        (realize_andCodeFormula_iff gk ni g_neg).mp hg_neg
      obtain ⟨dn_ax, hdn_ax, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory nni k
      obtain ⟨gk_k, hgk_k, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gk k
      obtain ⟨ngk, hngk, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory gk
      exact hih hlt.le gk ngk hbgk hngk (prov_contradict hni hgk_k hab_pos hngk
        (prov_imp_trans hab_neg hdn_ax hgk_k (prov_dn_elim hgn_neg hn_neg hprov_ng1)
          (P.realize_provFormula_propDN hni hnni hdn_ax))
        (prov_dn_elim hgp_neg hn_pos hprov_pos))
  exact (hindF n).mp (ArithTheoryPresentation.pa_induction indF ![seq, n] hbase hstep n) le_rfl
    g ng hbg hng

private lemma lindenbaumSeq_step_choice {seq n i g g' : M} (hi : i < n)
    (hseq : (lindenbaumSeqFormula P).Realize Empty.elim ![seq, n])
    (hbg : betaFormula.Realize Empty.elim ![seq, i, g])
    (hbg' : betaFormula.Realize Empty.elim ![seq, i + 1, g']) :
    (P.MemLindenbaum i → andCodeFormula.Realize Empty.elim ![g, i, g']) ∧
    (¬ P.MemLindenbaum i → ∃ ni : M, negCodeFormula.Realize Empty.elim ![i, ni] ∧
      andCodeFormula.Realize Empty.elim ![g, ni, g']) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨_, hsteps⟩ := (realize_lindenbaumSeqFormula_M seq n).mp hseq
  obtain ⟨g0, g0', hg0, hst, hg0'⟩ := hsteps i hi
  rw [uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory seq i) hg0 hbg,
    uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory seq (i + 1)) hg0' hbg'] at hst
  obtain ⟨g_pos, n_pos, ni, g_neg, hg_pos, hn_pos, hni, hg_neg, hcases⟩ :=
    (realize_lindenbaumStepFormula_M g i g').mp hst
  refine ⟨fun hmem ↦ ?_, fun hnmem ↦ ?_⟩
  · obtain ⟨seq_m, gm, gp_m, np_m, hseq_m, hbgm, hgpm, hnpm, hnprov_m⟩ :=
      (memLindenbaum_iff i).mp hmem
    rw [uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory seq i)
      ((lindenbaumSeq_unique hseq_m hseq i (le_add_of_nonneg_right zero_le) hi.le gm).mp hbgm) hbg]
      at hgpm
    rw [uniq_eq_M (existsUnique_andCodeFormula g i) hgpm hg_pos] at hnpm
    rw [uniq_eq_M (existsUnique_negCodeFormula_of_models_peanoTheory g_pos) hnpm hn_pos] at hnprov_m
    exact hcases.elim (fun h ↦ h.2.symm ▸ hg_pos) (fun h ↦ absurd h.1 hnprov_m)
  · rcases hcases with ⟨hnprov_pos, _⟩ | ⟨_, h_eq⟩
    · obtain ⟨seq_m, hseq_m⟩ := exists_lindenbaumSeq (P := P) (i + 1)
      exact absurd ((memLindenbaum_iff i).mpr ⟨seq_m, g, g_pos, n_pos, hseq_m,
        (lindenbaumSeq_unique hseq hseq_m i hi.le (le_add_of_nonneg_right zero_le) g).mp hbg,
        hg_pos, hn_pos, hnprov_pos⟩) hnmem
    · exact ⟨ni, hni, h_eq.symm ▸ hg_neg⟩

private lemma lindenbaumSeq_proj {seq n i gn : M} (hi : i < n)
    (hseq : (lindenbaumSeqFormula P).Realize Empty.elim ![seq, n])
    (hbgn : betaFormula.Realize Empty.elim ![seq, n, gn]) :
    (P.MemLindenbaum i → ∀ imp_c : M, impCodeFormula.Realize Empty.elim ![gn, i, imp_c] →
      P.provFormula.Realize Empty.elim ![imp_c]) ∧
    (¬ P.MemLindenbaum i → ∀ ni imp_c : M, negCodeFormula.Realize Empty.elim ![i, ni] →
      impCodeFormula.Realize Empty.elim ![gn, ni, imp_c] →
      P.provFormula.Realize Empty.elim ![imp_c]) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨_, hsteps⟩ := (realize_lindenbaumSeqFormula_M seq n).mp hseq
  have hchain : ∀ t0 : M,
      (∀ g gi1 imp0 : M, betaFormula.Realize Empty.elim ![seq, i, g] →
        betaFormula.Realize Empty.elim ![seq, i + 1, gi1] →
        impCodeFormula.Realize Empty.elim ![gi1, t0, imp0] →
        P.provFormula.Realize Empty.elim ![imp0]) →
      ∀ imp_c : M, impCodeFormula.Realize Empty.elim ![gn, t0, imp_c] →
        P.provFormula.Realize Empty.elim ![imp_c] := fun t0 hbase_i imp_c himp_c ↦ by
    let indF : Language.arithmetic.BoundedFormula Empty 5 :=
      (Term.le (&2 + 1) (&4) ⊓ (&4).le (&1)) ⟹
        ∀' ∀' ((betaFormula.substBound ![&0, &4, &5] ⊓ impCodeFormula.substBound ![&5, &3, &6]) ⟹
          P.provFormula.substBound ![&6])
    have hindF : ∀ k : M, indF.Realize Empty.elim (Fin.snoc ![seq, n, i, t0] k) ↔
        (i + 1 ≤ k ∧ k ≤ n → ∀ gk impk : M,
          betaFormula.Realize Empty.elim ![seq, k, gk] →
          impCodeFormula.Realize Empty.elim ![gk, t0, impk] →
          P.provFormula.Realize Empty.elim ![impk]) := fun k ↦ by
      simp only [indF, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_all, Term.realize_le, realize_add, realize_one, realize_substBound,
        Function.comp_apply, Term.realize_var, Sum.elim_inr]
      refine imp_congr Iff.rfl (forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_)
      rw [and_imp]
      exact imp_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp)))
        (imp_congr (iff_of_eq (congrArg _ (by ext j; fin_cases j <;> simp)))
          (iff_of_eq (congrArg _ (by ext j; fin_cases j; simp))))
    have hb0 : indF.Realize Empty.elim (Fin.snoc ![seq, n, i, t0] 0) :=
      (hindF 0).mpr fun ⟨h1, _⟩ ↦
        absurd h1 (not_le_of_gt (add_pos_of_nonneg_of_pos zero_le zero_lt_one))
    have hst : ∀ k : M, indF.Realize Empty.elim (Fin.snoc ![seq, n, i, t0] k) →
        indF.Realize Empty.elim (Fin.snoc ![seq, n, i, t0] (k + 1)) := fun k hk ↦ by
      have hih := (hindF k).mp hk; rw [hindF]; rintro ⟨hik1, hk1n⟩ gk1 impk1 hbgk1 himpk1
      rcases eq_or_lt_of_le (le_of_add_le_add_right hik1) with rfl | hlt_ik
      · obtain ⟨gi, hgi, _⟩ := existsUnique_betaFormula_of_models_peanoTheory seq i
        exact hbase_i gi gk1 impk1 hgi hbgk1 himpk1
      · have hkn : k < n := Order.add_one_le_iff.mp hk1n
        obtain ⟨gk, gk', hbgk, hstep_k, hbgk'⟩ := hsteps k hkn
        rw [uniq_eq_M (existsUnique_betaFormula_of_models_peanoTheory seq (k + 1)) hbgk1 hbgk']
          at himpk1
        obtain ⟨g_pos, _, _, g_neg, hg_pos, _, _, hg_neg, hcases⟩ :=
          (realize_lindenbaumStepFormula_M gk k gk').mp hstep_k
        obtain ⟨imp_gk, himp_gk, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gk t0
        obtain ⟨step_l, hstep_l, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gk' gk
        have hp_step_l : P.provFormula.Realize Empty.elim ![step_l] := by
          rcases hcases with ⟨_, h_eq⟩ | ⟨_, h_eq⟩ <;> rw [h_eq] at hstep_l
          · exact prov_and_left hg_pos hstep_l
          · exact prov_and_left hg_neg hstep_l
        exact prov_imp_trans hstep_l himp_gk himpk1 hp_step_l
          (hih ⟨Order.add_one_le_iff.mpr hlt_ik, hkn.le⟩ gk imp_gk hbgk himp_gk)
    exact (hindF n).mp (ArithTheoryPresentation.pa_induction indF ![seq, n, i, t0] hb0 hst n)
      ⟨Order.add_one_le_iff.mpr hi, le_rfl⟩ gn imp_c hbgn himp_c
  exact ⟨fun hmem ↦ hchain i fun _ _ _ hbg hbgi1 himp0 ↦
      prov_and_right ((lindenbaumSeq_step_choice hi hseq hbg hbgi1).1 hmem) himp0,
    fun hnmem ni _ hni ↦ hchain ni (fun _ _ _ hbg hbgi1 himp0 ↦ by
      obtain ⟨ni', hni', hand⟩ := (lindenbaumSeq_step_choice hi hseq hbg hbgi1).2 hnmem
      rw [uniq_eq_M (existsUnique_negCodeFormula_of_models_peanoTheory i) hni' hni] at hand
      exact prov_and_right hand himp0) _⟩

private lemma lindenbaumSeq_contradict_at (hCon : M ⊨ P.conSentence) {seq n gn a na gn_a gn_na : M}
    (hseq : (lindenbaumSeqFormula P).Realize Empty.elim ![seq, n])
    (hbgn : betaFormula.Realize Empty.elim ![seq, n, gn])
    (hna : negCodeFormula.Realize Empty.elim ![a, na])
    (hgn_a : impCodeFormula.Realize Empty.elim ![gn, a, gn_a])
    (hgn_na : impCodeFormula.Realize Empty.elim ![gn, na, gn_na])
    (ha : P.provFormula.Realize Empty.elim ![gn_a])
    (h_na : P.provFormula.Realize Empty.elim ![gn_na]) : False := by
  obtain ⟨ngn, hngn, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory gn
  exact lindenbaumSeq_consistent hCon hseq hbgn hngn (prov_contradict hna hgn_a hgn_na hngn ha h_na)

/-- If `P` is internally consistent in `M` and `P` internally proves `¬c`, then `c ∉ T*`. -/
theorem ArithTheoryPresentation.not_memLindenbaum_of_provFormula_neg (P : ArithTheoryPresentation)
    (hCon : M ⊨ P.conSentence) {c nc : M} (hnc : negCodeFormula.Realize Empty.elim ![c, nc])
    (hprov : P.provFormula.Realize Empty.elim ![nc]) : ¬ P.MemLindenbaum c := fun hmem ↦ by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨seq, hseq⟩ := exists_lindenbaumSeq (P := P) (c + 1)
  obtain ⟨gn, hbgn, _⟩ := existsUnique_betaFormula_of_models_peanoTheory seq (c + 1)
  obtain ⟨gn_c, hgn_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn c
  obtain ⟨gn_nc, hgn_nc, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn nc
  exact lindenbaumSeq_contradict_at hCon hseq hbgn hnc hgn_c hgn_nc
    ((lindenbaumSeq_proj (lt_add_of_pos_right c zero_lt_one) hseq hbgn).1 hmem gn_c hgn_c)
    (prov_imp_of_right hgn_nc hprov)

/-- If `P` is internally consistent in `M` and `P` internally proves `c`, then `c ∈ T*`. -/
theorem ArithTheoryPresentation.memLindenbaum_of_provFormula (P : ArithTheoryPresentation)
    (hCon : M ⊨ P.conSentence) {c : M} (hprov : P.provFormula.Realize Empty.elim ![c]) :
    P.MemLindenbaum c := by
  by_contra hnmem
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨seq, hseq⟩ := exists_lindenbaumSeq (P := P) (c + 1)
  obtain ⟨gn, hbgn, _⟩ := existsUnique_betaFormula_of_models_peanoTheory seq (c + 1)
  obtain ⟨nc, hnc, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory c
  obtain ⟨gn_c, hgn_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn c
  obtain ⟨gn_nc, hgn_nc, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn nc
  exact lindenbaumSeq_contradict_at hCon hseq hbgn hnc hgn_c hgn_nc (prov_imp_of_right hgn_c hprov)
    ((lindenbaumSeq_proj (lt_add_of_pos_right c zero_lt_one) hseq hbgn).2 hnmem nc gn_nc hnc hgn_nc)

/-- If `P` is internally consistent in `M`, then `⊥` (code `0`) is not in `T*`. -/
theorem ArithTheoryPresentation.not_memLindenbaum_bot (P : ArithTheoryPresentation)
    (hCon : M ⊨ P.conSentence) : ¬ P.MemLindenbaum (0 : M) := by
  obtain ⟨n0, hn0, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory (0 : M)
  exact P.not_memLindenbaum_of_provFormula_neg hCon hn0
    (prov_id (negCodeFormula_iff_imp_bot_M.mp hn0))

/-- Negation completeness of `T*`: if `M ⊨ P.conSentence` and `negCodeFormula(a, na)`, then
`na ∈ T* ↔ a ∉ T*`. -/
theorem ArithTheoryPresentation.memLindenbaum_neg_iff (P : ArithTheoryPresentation)
    (hCon : M ⊨ P.conSentence) {a na : M} (hna : negCodeFormula.Realize Empty.elim ![a, na]) :
    P.MemLindenbaum na ↔ ¬ P.MemLindenbaum a := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let n : M := max a na + 1
  have ha_lt : a < n := lt_of_le_of_lt (le_max_left a na) (lt_add_of_pos_right _ zero_lt_one)
  have hna_lt : na < n := lt_of_le_of_lt (le_max_right a na) (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨seq, hseq⟩ := exists_lindenbaumSeq (P := P) n
  obtain ⟨gn, hbgn, _⟩ := existsUnique_betaFormula_of_models_peanoTheory seq n
  obtain ⟨gn_a, hgn_a, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn a
  obtain ⟨gn_na, hgn_na, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn na
  refine ⟨fun hm_na hm_a ↦ lindenbaumSeq_contradict_at hCon hseq hbgn hna hgn_a hgn_na
    ((lindenbaumSeq_proj ha_lt hseq hbgn).1 hm_a gn_a hgn_a)
    ((lindenbaumSeq_proj hna_lt hseq hbgn).1 hm_na gn_na hgn_na), fun hnm_a ↦ ?_⟩
  by_contra hnm_na
  obtain ⟨nna, hnna, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory na
  obtain ⟨gn_nna, hgn_nna, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn nna
  exact lindenbaumSeq_contradict_at hCon hseq hbgn hnna hgn_na hgn_nna
    ((lindenbaumSeq_proj ha_lt hseq hbgn).2 hnm_a na gn_na hna hgn_na)
    ((lindenbaumSeq_proj hna_lt hseq hbgn).2 hnm_na nna gn_nna hnna hgn_nna)

/-- Implication completeness of `T*`: if `M ⊨ P.conSentence` and `impCodeFormula(a, b, ab)`, then
`ab ∈ T* ↔ (a ∈ T* → b ∈ T*)`. -/
theorem ArithTheoryPresentation.memLindenbaum_imp_iff (P : ArithTheoryPresentation)
    (hCon : M ⊨ P.conSentence) {a b ab : M} (hab : impCodeFormula.Realize Empty.elim ![a, b, ab]) :
    P.MemLindenbaum ab ↔ (P.MemLindenbaum a → P.MemLindenbaum b) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let n : M := max (max a b) ab + 1
  have ha_lt : a < n := lt_of_le_of_lt ((le_max_left a b).trans (le_max_left _ ab))
    (lt_add_of_pos_right _ zero_lt_one)
  have hb_lt : b < n := lt_of_le_of_lt ((le_max_right a b).trans (le_max_left _ ab))
    (lt_add_of_pos_right _ zero_lt_one)
  have hab_lt : ab < n := lt_of_le_of_lt (le_max_right _ ab) (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨seq, hseq⟩ := exists_lindenbaumSeq (P := P) n
  obtain ⟨gn, hbgn, _⟩ := existsUnique_betaFormula_of_models_peanoTheory seq n
  obtain ⟨gn_a, hgn_a, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn a
  obtain ⟨gn_b, hgn_b, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn b
  obtain ⟨gn_ab, hgn_ab, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn ab
  refine ⟨fun hm_ab hm_a ↦ ?_, fun himp ↦ ?_⟩
  · by_contra hnm_b
    obtain ⟨nb, hnb, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory b
    obtain ⟨gn_nb, hgn_nb, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn nb
    exact lindenbaumSeq_contradict_at hCon hseq hbgn hnb hgn_b hgn_nb
      (prov_imp_mp_ctx hab hgn_ab hgn_a hgn_b
        ((lindenbaumSeq_proj hab_lt hseq hbgn).1 hm_ab gn_ab hgn_ab)
        ((lindenbaumSeq_proj ha_lt hseq hbgn).1 hm_a gn_a hgn_a))
      ((lindenbaumSeq_proj hb_lt hseq hbgn).2 hnm_b nb gn_nb hnb hgn_nb)
  · by_contra hnm_ab
    obtain ⟨nab, hnab, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory ab
    obtain ⟨gn_nab, hgn_nab, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn nab
    have hp_ab : P.provFormula.Realize Empty.elim ![gn_ab] := by
      by_cases hm_a : P.MemLindenbaum a
      · obtain ⟨b_ab, hb_ab, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b ab
        exact prov_imp_trans hgn_b hb_ab hgn_ab
          ((lindenbaumSeq_proj hb_lt hseq hbgn).1 (himp hm_a) gn_b hgn_b)
          (P.realize_provFormula_propK hab hb_ab)
      · obtain ⟨na, hna, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory a
        obtain ⟨gn_na, hgn_na, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory gn na
        obtain ⟨na_ab, hna_ab, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory na ab
        exact prov_imp_trans hgn_na hna_ab hgn_ab
          ((lindenbaumSeq_proj ha_lt hseq hbgn).2 hm_a na gn_na hna hgn_na)
          (prov_neg_imp_of_neg_right hab hna hna_ab)
    exact lindenbaumSeq_contradict_at hCon hseq hbgn hnab hgn_ab hgn_nab hp_ab
      ((lindenbaumSeq_proj hab_lt hseq hbgn).2 hnm_ab nab gn_nab hnab hgn_nab)

/-- Unary `PA`-implication closure of `T*`: if `peanoTheory ⊆ P.theory`, `M ⊨ P.conSentence`, and
`peanoTheory ⊨ᵇ BoundedFormula.alls (ψ₁ ⟹ ψ₂)`, then `T*` is closed under substituting `ms` into
`ψ₁ ⟹ ψ₂`. -/
theorem ArithTheoryPresentation.memLindenbaum_substNumVec_imp_of_peanoModels
    (P : ArithTheoryPresentation) (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    {k : ℕ} {ψ₁ ψ₂ : Language.arithmetic.BoundedFormula Empty k}
    (hmod : peanoTheory ⊨ᵇ BoundedFormula.alls (ψ₁ ⟹ ψ₂)) (ms : Fin k → M) {b₁ b₂ : M}
    (hb₁ : SubstNumVec ms (encodeBoundedFormula ψ₁ : M) b₁)
    (hb₂ : SubstNumVec ms (encodeBoundedFormula ψ₂ : M) b₂) :
    P.MemLindenbaum b₁ → P.MemLindenbaum b₂ := by
  obtain ⟨imp_c, himp_c, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b₁ b₂
  exact (P.memLindenbaum_imp_iff hCon himp_c).mp (P.memLindenbaum_of_provFormula hCon
    (P.realize_provFormula_of_models_substNumVec hPA (ψ₁ ⟹ ψ₂) ms hmod
      (substNumVec_imp_std hb₁ hb₂ himp_c)))

/-- Binary `PA`-implication closure of `T*`: if `peanoTheory ⊆ P.theory`, `M ⊨ P.conSentence`, and
`peanoTheory ⊨ᵇ BoundedFormula.alls (ψ₁ ⟹ ψ₂ ⟹ ψ₃)`, then `T*` is closed under substituting `ms`
into `ψ₁ ⟹ ψ₂ ⟹ ψ₃`. -/
theorem ArithTheoryPresentation.memLindenbaum_substNumVec_imp2_of_peanoModels
    (P : ArithTheoryPresentation) (hPA : peanoTheory ⊆ P.theory) (hCon : M ⊨ P.conSentence)
    {k : ℕ} {ψ₁ ψ₂ ψ₃ : Language.arithmetic.BoundedFormula Empty k}
    (hmod : peanoTheory ⊨ᵇ BoundedFormula.alls (ψ₁ ⟹ ψ₂ ⟹ ψ₃)) (ms : Fin k → M) {b₁ b₂ b₃ : M}
    (hb₁ : SubstNumVec ms (encodeBoundedFormula ψ₁ : M) b₁)
    (hb₂ : SubstNumVec ms (encodeBoundedFormula ψ₂ : M) b₂)
    (hb₃ : SubstNumVec ms (encodeBoundedFormula ψ₃ : M) b₃) :
    P.MemLindenbaum b₁ → P.MemLindenbaum b₂ → P.MemLindenbaum b₃ := by
  obtain ⟨imp2, himp2, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b₂ b₃
  obtain ⟨imp1, himp1, _⟩ := existsUnique_impCodeFormula_of_models_peanoTheory b₁ imp2
  have hprov := P.realize_provFormula_of_models_substNumVec hPA (ψ₁ ⟹ ψ₂ ⟹ ψ₃) ms hmod
    (substNumVec_imp_std hb₁ (substNumVec_imp_std hb₂ hb₃ himp2) himp1)
  exact fun h1 h2 ↦ (P.memLindenbaum_imp_iff hCon himp2).mp
    ((P.memLindenbaum_imp_iff hCon himp1).mp (P.memLindenbaum_of_provFormula hCon hprov) h1) h2

end LindenbaumCompletion

section Witnesses

/-- Positive non-vacuity witness on `ℕ`: the tautology `⊥ ⟹ ⊥` (code `impCode 0 0`) lies in the
greedy Lindenbaum completion of `peanoPresentation`. -/
theorem memLindenbaum_peanoPresentation_imp_bot_nat :
    peanoPresentation.MemLindenbaum (impCode 0 0 : ℕ) :=
  peanoPresentation.memLindenbaum_of_provFormula
    (peanoPresentation.realize_conSentence_iff.mpr
      (by simpa [peanoPresentation_def] using peanoTheory_isSyntacticallyConsistent))
    (prov_id ((realize_impCodeFormula_iff 0 0 (impCode 0 0)).mpr rfl))

/-- Negative non-tautology witness on `ℕ`: `⊥` (code `0`) does not lie in the greedy Lindenbaum
completion of `peanoPresentation`. -/
theorem not_memLindenbaum_peanoPresentation_bot_nat :
    ¬ peanoPresentation.MemLindenbaum (0 : ℕ) :=
  peanoPresentation.not_memLindenbaum_bot (peanoPresentation.realize_conSentence_iff.mpr
    (by simpa [peanoPresentation_def] using peanoTheory_isSyntacticallyConsistent))

end Witnesses

/-! ### 4. Iterated Pair-Vector Coding and Least-Number Principle -/

section PairVecAndLeast

/-- Iterated Cantor-pairing formula (`&0..&(k-1)` packed into `&k`). -/
@[expose] def pairVecFormula : ∀ k : ℕ, Language.arithmetic.BoundedFormula Empty (k + 1)
  | 0 => &0 =' 0
  | k + 1 =>
    ∃' ((pairVecFormula k).substBound
        (Fin.snoc (fun i : Fin k ↦ &i.castSucc.castSucc.castSucc) (&(Fin.last (k + 2)))) ⊓
      pairFormula.substBound
        ![&(Fin.last (k + 2)), &(Fin.last k).castSucc.castSucc, &(Fin.last (k + 1)).castSucc])

/-- Definitional base equation unfolding `pairVecFormula 0`. -/
theorem pairVecFormula_zero_def : pairVecFormula 0 = (&0 =' 0) := rfl

/-- Definitional step equation unfolding `pairVecFormula (k + 1)`. -/
theorem pairVecFormula_succ_def (k : ℕ) :
    pairVecFormula (k + 1) =
      ∃' ((pairVecFormula k).substBound
          (Fin.snoc (fun i : Fin k ↦ &i.castSucc.castSucc.castSucc) (&(Fin.last (k + 2)))) ⊓
        pairFormula.substBound
          ![&(Fin.last (k + 2)), &(Fin.last k).castSucc.castSucc,
            &(Fin.last (k + 1)).castSucc]) := rfl

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]

/-- Realization characterization of `pairVecFormula 0`. -/
@[simp, grind =]
theorem realize_pairVecFormula_zero (p : M) :
    (pairVecFormula 0).Realize Empty.elim ![p] ↔ p = 0 := by simp [pairVecFormula]

/-- Realization characterization of `pairVecFormula (k + 1)` on `Fin.snoc xs p`. -/
@[simp, grind =]
theorem realize_pairVecFormula_succ {k : ℕ} (xs : Fin (k + 1) → M) (p : M) :
    (pairVecFormula (k + 1)).Realize Empty.elim (Fin.snoc xs p) ↔
      ∃ q : M, (pairVecFormula k).Realize Empty.elim (Fin.snoc (Fin.init xs) q) ∧
        pairFormula.Realize Empty.elim ![q, xs (Fin.last k), p] := by
  simp only [pairVecFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_substBound]
  refine exists_congr fun _ ↦ and_congr
    (iff_of_eq (congrArg _ (by
      ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.init]) i)))
    (iff_of_eq (congrArg _ (by ext i; fin_cases i <;> simp)))

/-- `pairVecFormula k` packs every vector `xs : Fin k → M` to a unique code `p : M` in any
compatible `M ⊨ peanoTheory`. -/
theorem existsUnique_pairVecFormula_pack [M ⊨ peanoTheory] :
    ∀ {k : ℕ} (xs : Fin k → M), ∃! p : M, (pairVecFormula k).Realize Empty.elim (Fin.snoc xs p)
  | 0, xs => ⟨0, by convert (realize_pairVecFormula_zero (0 : M)).mpr rfl; ext i; fin_cases i; rfl,
      fun p hp ↦ (realize_pairVecFormula_zero p).mp
        (by convert hp using 1; ext i; fin_cases i; rfl)⟩
  | k + 1, xs => by
    obtain ⟨q, hq, hq_u⟩ := existsUnique_pairVecFormula_pack (Fin.init xs)
    obtain ⟨p, hp, hp_u⟩ := existsUnique_pairFormula_of_models_peanoTheory q (xs (Fin.last k))
    refine ⟨p, (realize_pairVecFormula_succ xs p).mpr ⟨q, hq, hp⟩, fun p' hp' ↦ ?_⟩
    obtain ⟨q', hq', hp''⟩ := (realize_pairVecFormula_succ xs p').mp hp'
    rw [hq_u q' hq'] at hp''; exact hp_u p' hp''

variable [M ⊨ peanoTheory]

/-- Injectivity of `pairVecFormula k` unpacking in any compatible `M ⊨ peanoTheory`. -/
theorem existsUnique_pairVecFormula_unpack :
    ∀ (k : ℕ) (p : M),
      (∃ xs : Fin k → M, (pairVecFormula k).Realize Empty.elim (Fin.snoc xs p)) →
      ∀ xs₁ xs₂ : Fin k → M,
        (pairVecFormula k).Realize Empty.elim (Fin.snoc xs₁ p) →
        (pairVecFormula k).Realize Empty.elim (Fin.snoc xs₂ p) → xs₁ = xs₂
  | 0, _, _, xs₁, xs₂, _, _ => Subsingleton.elim xs₁ xs₂
  | k + 1, p, _, xs₁, xs₂, h1, h2 => by
    obtain ⟨q₁, hq₁, hp₁⟩ := (realize_pairVecFormula_succ xs₁ p).mp h1
    obtain ⟨q₂, hq₂, hp₂⟩ := (realize_pairVecFormula_succ xs₂ p).mp h2
    obtain ⟨_, _, hab_u⟩ := existsUnique_unpair_of_models_peanoTheory p
    have heq := Prod.mk.inj <|
      (hab_u (q₁, xs₁ (Fin.last k)) ⟨hp₁, pairFormula_le_of_models_peanoTheory hp₁⟩).trans
        (hab_u (q₂, xs₂ (Fin.last k)) ⟨hp₂, pairFormula_le_of_models_peanoTheory hp₂⟩).symm
    rw [heq.1] at hq₁
    rw [← Fin.snoc_init_self xs₁, ← Fin.snoc_init_self xs₂,
      existsUnique_pairVecFormula_unpack k q₂ ⟨Fin.init xs₁, hq₁⟩ _ _ hq₁ hq₂, heq.2]

/-- Internalized `pairVecFormula` provability for `P`: if `(pairVecFormula k)` holds at
`Fin.snoc xs p` in a compatible `M ⊨ peanoTheory` and `peanoTheory ⊆ P.theory`, then `P` internally
proves the corresponding `SubstNumVec` instance. -/
theorem ArithTheoryPresentation.realize_provFormula_pairVecFormula (P : ArithTheoryPresentation)
    (hPA : peanoTheory ⊆ P.theory) :
    ∀ {k : ℕ} (xs : Fin k → M) {p b : M},
      (pairVecFormula k).Realize Empty.elim (Fin.snoc xs p) →
      SubstNumVec (Fin.snoc xs p) (encodeBoundedFormula (pairVecFormula k) : M) b →
      P.provFormula.Realize Empty.elim ![b]
  | 0, xs, p, b, hp, hb => by
    have h0 : Fin.snoc xs p = ![p] := by ext i; fin_cases i; rfl
    cases (realize_pairVecFormula_zero p).mp (h0 ▸ hp)
    obtain ⟨p00, hp00, _⟩ :=
      existsUnique_pairFormula_of_models_peanoTheory (Nat.pair 1 0 : M) (Nat.pair 1 0 : M)
    obtain ⟨e00, he00, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (1 : M) p00
    have hs0 : numeralCodeFormula.Realize Empty.elim ![(0 : M), (Nat.pair 1 0 : M)] :=
      realize_numeralCodeFormula_zero
    rw [uniq_eq_M (existsUnique_substNumVec (Fin.snoc xs 0) _) hb
      (substNumVec_equal_std (termSubstNumVec_var (Fin.snoc xs 0) 0 (by simpa [h0] using hs0))
        (termSubstNumVec_zero_code (Fin.snoc xs 0)) hp00 he00)]
    exact P.realize_provFormula_of_models_substNumVec hPA (&0 =' &0) ![(0 : M)]
      (peanoTheory_models_of_compat fun N _ _ _ _ ↦ by rw [realize_alls_iff]; simp)
      (substNumVec_equal_std (termSubstNumVec_var ![(0 : M)] 0 hs0)
        (termSubstNumVec_var ![(0 : M)] 0 hs0) hp00 he00)
  | k + 1, xs, p, b, hp, hb => by
    obtain ⟨q, hq, hpair⟩ := (realize_pairVecFormula_succ xs p).mp hp
    let ys : Fin (k + 3) → M := Fin.snoc (Fin.snoc xs p) q
    obtain ⟨b_pv, hb_pv, _⟩ :=
      existsUnique_substNumVec (Fin.snoc (Fin.init xs) q) (encodeBoundedFormula (pairVecFormula k))
    obtain ⟨b_pf, hb_pf, _⟩ :=
      existsUnique_substNumVec ![q, xs (Fin.last k), p] (encodeBoundedFormula pairFormula)
    let σpv : Fin (k + 1) → Fin (k + 3) :=
      Fin.snoc (fun j : Fin k ↦ j.castSucc.castSucc.castSucc) (Fin.last (k + 2))
    have hsub_pv_ys : SubstNumVec ys
        (encodeBoundedFormula ((pairVecFormula k).substBound
          (Fin.snoc (fun i : Fin k ↦ &i.castSucc.castSucc.castSucc) (&(Fin.last (k + 2))))) : M)
        b_pv := by
      rw [show (Fin.snoc (fun i : Fin k ↦ &i.castSucc.castSucc.castSucc) (&(Fin.last (k + 2))) :
            Fin (k + 1) → Language.arithmetic.Term (Empty ⊕ Fin (k + 3))) = (fun i ↦ &(σpv i)) by
          ext i; refine Fin.lastCases (by simp [σpv]) (fun _ ↦ by simp [σpv]) i]
      exact substNumVec_relabel (Fin.snoc (Fin.init xs) q) ys σpv
        (fun i ↦ Fin.lastCases (by simp [ys, σpv]) (fun _ ↦ by simp [ys, σpv, Fin.init]) i) _ hb_pv
    let σ3 : Fin 3 → Fin (k + 3) :=
      ![Fin.last (k + 2), (Fin.last k).castSucc.castSucc, (Fin.last (k + 1)).castSucc]
    have hsub_pf_ys : SubstNumVec ys
        (encodeBoundedFormula (pairFormula.substBound
          ![&(Fin.last (k + 2)), &(Fin.last k).castSucc.castSucc,
            &(Fin.last (k + 1)).castSucc]) : M) b_pf := by
      rw [show (![&(Fin.last (k + 2)), &(Fin.last k).castSucc.castSucc,
            &(Fin.last (k + 1)).castSucc] : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin (k + 3)))
          = (fun i : Fin 3 ↦ &(σ3 i)) by ext i; fin_cases i <;> rfl]
      exact substNumVec_relabel ![q, xs (Fin.last k), p] ys σ3
        (fun i ↦ by fin_cases i <;> simp [ys, σ3]) pairFormula hb_pf
    obtain ⟨b_body, hb_body_and, _⟩ := existsUnique_andCodeFormula b_pv b_pf
    obtain ⟨a_body, ha_body, hsub_q⟩ := (substNumVec_snoc (Fin.snoc xs p) q _ b_body).mp
      (substNumVec_and_std hsub_pv_ys hsub_pf_ys hb_body_and)
    obtain ⟨na_body, hna_body, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory a_body
    obtain ⟨all_na, hall_na, _⟩ :=
      existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1 + 1) na_body
    obtain ⟨ex_a, hex_a, _⟩ := existsUnique_negCodeFormula_of_models_peanoTheory all_na
    rw [uniq_eq_M (existsUnique_substNumVec (Fin.snoc xs p) _) hb
      (substNumVec_neg_std
        (substNumVec_all_std (substNumVec_neg_std ha_body hna_body) hall_na) hex_a)]
    exact prov_ex_intro_numeral hsub_q hna_body hall_na hex_a
      (prov_and_intro hb_body_and (P.realize_provFormula_pairVecFormula hPA (Fin.init xs) hq hb_pv)
        (P.realize_provFormula_pairFormula hPA hpair hb_pf))

/-- Definable least-number principle specialized directly to `BoundedFormula Empty (k + 1)`. -/
theorem pa_exists_least_boundedFormula {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (u : Fin k → M)
    (hne : ∃ x : M, φ.Realize Empty.elim (Fin.snoc u x)) :
    ∃ m : M, φ.Realize Empty.elim (Fin.snoc u m) ∧
      ∀ x < m, ¬ φ.Realize Empty.elim (Fin.snoc u x) := by
  have hdef : (Set.univ : Set M).Definable₁ Language.arithmetic
      {x : M | φ.Realize Empty.elim (Fin.snoc u x)} := by
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
    let g : Fin (k + 1) → Language.arithmetic.Term (((Set.univ : Set M) ⊕ Fin 1) ⊕ Fin 0) :=
      Fin.snoc (fun i ↦ Term.var (.inl (.inl ⟨u i, Set.mem_univ _⟩))) (Term.var (.inl (.inr 0)))
    let ψ : Language.arithmetic.BoundedFormula ((Set.univ : Set M) ⊕ Fin 1) (k + 1) :=
      (φ.relabel (n := 0) Empty.elim).castLE (Nat.zero_add (k + 1)).le
    refine ⟨ψ.substBound g, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Formula.Realize, realize_substBound, ψ,
      BoundedFormula.realize_castLE_of_eq (Nat.zero_add (k + 1)), BoundedFormula.realize_relabel]
    refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _) ?_)
    ext i; simp only [Function.comp_apply]
    rw [show Fin.cast (Nat.zero_add (k + 1)) (Fin.natAdd 0 i) = i from Fin.ext (Nat.zero_add i.1)]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [g]
  obtain ⟨m, hm, hmle⟩ := definable₁_exists_least hdef hne
  exact ⟨m, hm, fun x hxm hφx ↦ not_le_of_gt hxm (hmle x hφx)⟩

end PairVecAndLeast

end FirstOrder.Arithmetic
