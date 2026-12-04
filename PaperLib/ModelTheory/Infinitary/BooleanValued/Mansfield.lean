/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Infinitary.BooleanValued.ConsistencyProperty

/-!
# Mansfield's Boolean-Valued Model Existence Theorem for $\mathrm{L}_{\infty\infty}$

This module develops Mansfield's Boolean-valued model construction and Model Existence Theorem
for arbitrary $\mathrm{L}_{\infty\infty}$-theories over relational $\omega$-signatures. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `InfinitaryLogic.regCond`: canonical regular open neighborhood $\mathrm{Reg}(N_p)$ in
  `Forcing.RegularOpenAlgebra S.ForcingCond` for a forcing condition `p : S.ForcingCond`.
* `InfinitaryLogic.mansfieldL`: syntactic truth-value approximation
  $L_S(\phi) = \bigvee \{ \mathrm{Reg}(N_p) : \phi \in p \}$.
* `InfinitaryLogic.mansfieldModel`: Mansfield's canonical Boolean-valued model over
  `Forcing.RegularOpenAlgebra S.ForcingCond` with domain `(L.withConstants C).Const`, constant
  interpretation `id`, and atomic truth values given by `mansfieldL`.
* `InfinitaryLogic.natBinLtStructure`, `InfinitaryLogic.natBinGtStructure`,
  `InfinitaryLogic.natBinOrderConsistencyProperty`, `InfinitaryLogic.natBinRelZeroOne`: concrete
  binary-order consistency property and ground sentence witnessing intermediate Boolean truth
  values.

## Main results

* `InfinitaryLogic.regCond_ne_bot`, `InfinitaryLogic.regCond_mono`,
  `InfinitaryLogic.regCond_inf_eq_iSup`: basic order and binary-meet identities for regular open
  neighborhoods.
* `InfinitaryLogic.regCond_le_mansfieldL`, `InfinitaryLogic.mansfieldL_inf`,
  `InfinitaryLogic.iInf_finset_mansfieldL_eq_iSup`: meet formulas for `mansfieldL`.
* `InfinitaryLogic.mansfield_claim1`: Mansfield's dense-extension inequality.
* `InfinitaryLogic.mansfieldL_equal_refl`, `InfinitaryLogic.mansfieldL_equal_symm`,
  `InfinitaryLogic.mansfieldL_equal_trans`, `InfinitaryLogic.mansfieldL_rel_congr`: Boolean
  equivalence and relation congruence laws justifying `mansfieldModel`.
* `InfinitaryLogic.mansfield_claim2`: Mansfield's fundamental valuation inequality
  `mansfieldL S φ ≤ (mansfieldModel S hL).evalSentence φ`, proved by well-founded negation-rank
  induction.
* `InfinitaryLogic.nontrivial_Iic_regCond`,
  `InfinitaryLogic.restrictIic_mansfieldModel_evalSentence_eq_top`,
  `InfinitaryLogic.reduct_restrictIic_mansfieldModel_evalSentence_eq_top`,
  `InfinitaryLogic.mansfield_model_existence`,
  `InfinitaryLogic.isBVSatisfiable_of_consistencyProperty`: Mansfield's Model Existence Theorem and
  Boolean satisfiability for every member of a consistency property.
* `InfinitaryLogic.mansfieldModel_natBinOrder_lt_intermediate`,
  `InfinitaryLogic.mansfield_model_existence_natBinOrder`: non-vacuity witnesses exhibiting
  strictly intermediate truth values and satisfaction of an $\mathrm{L}_{\omega_1\omega}$ theory.

## References

* Richard Mansfield, *The completeness theorem for infinitary logic*, J. Symbolic Logic **37**
  (1972), 31–34, `doi:10.2307/2272542`.
* H. Jerome Keisler, *Model Theory for Infinitary Logic*, Studies in Logic and the Foundations of
  Mathematics, vol. 62, North-Holland, 1971, `doi:10.1016/s0049-237x(08)x7034-x`.
* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, 3rd ed., Oxford
  University Press, 2005, `doi:10.1093/acprof:oso/9780198568520.001.0001`.
-/

public section

universe u

namespace InfinitaryLogic

section RegularNeighborhoods

variable {L : RelSignature.{u}} {C : Type u}

/-- Canonical regular open neighborhood $\mathrm{Reg}(N_p)$ in
`Forcing.RegularOpenAlgebra S.ForcingCond` associated with a forcing condition
`p : S.ForcingCond`. -/
@[expose] def regCond (S : ConsistencyProperty L C) (p : S.ForcingCond) :
    Forcing.RegularOpenAlgebra S.ForcingCond :=
  Forcing.toRegularOpen p

/-- Unfolding equation for `regCond`. -/
theorem regCond_def (S : ConsistencyProperty L C) (p : S.ForcingCond) :
    regCond S p = Forcing.toRegularOpen p := rfl

/-- Every forcing condition `p : S.ForcingCond` maps to a nonzero element of
`Forcing.RegularOpenAlgebra S.ForcingCond`. -/
@[simp]
theorem regCond_ne_bot (S : ConsistencyProperty L C) (p : S.ForcingCond) :
    regCond S p ≠ ⊥ :=
  Forcing.toRegularOpen_ne_bot p

/-- `regCond S` is monotone with respect to the reverse-inclusion forcing order on
`S.ForcingCond`. -/
theorem regCond_mono (S : ConsistencyProperty L C) : Monotone (regCond S) :=
  Forcing.toRegularOpen.monotone

/-- Exact binary meet formula in `Forcing.RegularOpenAlgebra S.ForcingCond`:
`regCond S p ⊓ regCond S q = ⨆ (r : S.ForcingCond) (_ : r ≤ p ∧ r ≤ q), regCond S r`. -/
theorem regCond_inf_eq_iSup (S : ConsistencyProperty L C) (p q : S.ForcingCond) :
    regCond S p ⊓ regCond S q =
      ⨆ (r : S.ForcingCond) (_ : r ≤ p ∧ r ≤ q), regCond S r := by
  have hIic : (LowerSet.Iic p ⊓ LowerSet.Iic q : LowerSet S.ForcingCond) =
      ⨆ (r : S.ForcingCond) (_ : r ≤ p ∧ r ≤ q), LowerSet.Iic r := by
    refine le_antisymm (fun r hr ↦ ?_) (iSup₂_le fun r hr ↦ le_inf
      (LowerSet.Iic_le.mpr hr.1) (LowerSet.Iic_le.mpr hr.2))
    exact LowerSet.Iic_le.mp ((le_iSup (fun _ : r ≤ p ∧ r ≤ q ↦ LowerSet.Iic r) hr).trans
      (le_iSup (fun x ↦ ⨆ (_ : x ≤ p ∧ x ≤ q), LowerSet.Iic x) r))
  rw [regCond_def, regCond_def, Forcing.toRegularOpen_apply, Forcing.toRegularOpen_apply,
    ← Heyting.Regular.toRegular_inf, hIic, Heyting.Regular.toRegular_iSup₂]
  rfl

/-- Mansfield's Boolean approximation $L(\phi) = \bigvee \{ \mathrm{Reg}(N_p) : \phi \in p \}$ in
`Forcing.RegularOpenAlgebra S.ForcingCond`. -/
@[expose] def mansfieldL (S : ConsistencyProperty L C) (φ : InfSentence (L.withConstants C)) :
    Forcing.RegularOpenAlgebra S.ForcingCond :=
  ⨆ p : {p : S.ForcingCond // φ ∈ p.1}, regCond S p.1

/-- Unfolding equation for `mansfieldL`. -/
theorem mansfieldL_def (S : ConsistencyProperty L C) (φ : InfSentence (L.withConstants C)) :
    mansfieldL S φ = ⨆ p : {p : S.ForcingCond // φ ∈ p.1}, regCond S p.1 := rfl

/-- If `φ ∈ p.1`, then `regCond S p ≤ mansfieldL S φ`. -/
theorem regCond_le_mansfieldL {S : ConsistencyProperty L C} {φ : InfSentence (L.withConstants C)}
    {p : S.ForcingCond} (hp : φ ∈ p.1) : regCond S p ≤ mansfieldL S φ :=
  le_iSup (fun q : {q : S.ForcingCond // φ ∈ q.1} ↦ regCond S q.1) ⟨p, hp⟩

/-- Binary meet of Mansfield Boolean approximations:
`mansfieldL S φ ⊓ mansfieldL S ψ = ⨆ p : {p : S.ForcingCond // φ ∈ p.1 ∧ ψ ∈ p.1}, regCond S p.1`.
-/
theorem mansfieldL_inf (S : ConsistencyProperty L C) (φ ψ : InfSentence (L.withConstants C)) :
    mansfieldL S φ ⊓ mansfieldL S ψ =
      ⨆ p : {p : S.ForcingCond // φ ∈ p.1 ∧ ψ ∈ p.1}, regCond S p.1 := by
  rw [mansfieldL_def, mansfieldL_def, iSup_inf_eq]
  simp_rw [inf_iSup_eq, regCond_inf_eq_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p ↦ iSup_le fun q ↦ iSup₂_le fun r ⟨hrp, hrq⟩ ↦ ?_
    have hpr : p.1.1 ⊆ r.1 := ConsistencyProperty.forcingCond_le_iff.mp hrp
    have hqr : q.1.1 ⊆ r.1 := ConsistencyProperty.forcingCond_le_iff.mp hrq
    exact le_iSup (fun x : {x : S.ForcingCond // φ ∈ x.1 ∧ ψ ∈ x.1} ↦ regCond S x.1)
      ⟨r, hpr p.2, hqr q.2⟩
  · refine iSup_le fun r ↦ ?_
    refine le_iSup_of_le ⟨r.1, r.2.1⟩ (le_iSup_of_le ⟨r.1, r.2.2⟩ ?_)
    exact le_iSup_of_le r.1 (le_iSup_of_le ⟨le_rfl, le_rfl⟩ le_rfl)

/-- Finite-infimum formula for `mansfieldL`:
`⨅ φ ∈ s, mansfieldL S φ = ⨆ p : {p : S.ForcingCond // ↑s ⊆ p.1}, regCond S p.1`. -/
theorem iInf_finset_mansfieldL_eq_iSup (S : ConsistencyProperty L C)
    (s : Finset (InfSentence (L.withConstants C))) :
    (⨅ φ ∈ s, mansfieldL S φ) =
      ⨆ p : {p : S.ForcingCond // (s : Set (InfSentence (L.withConstants C))) ⊆ p.1},
        regCond S p.1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false, iInf_top]
    have htop := Forcing.biSup_toRegularOpen_eq_top_of_isDense
      (Forcing.isDense_univ (P := S.ForcingCond))
    refine le_antisymm (htop ▸ iSup_le fun p ↦ iSup_le fun _ ↦ ?_) le_top
    have hsub : (↑(∅ : Finset (InfSentence (L.withConstants C))) :
        Set (InfSentence (L.withConstants C))) ⊆ p.1 := by
      rw [Finset.coe_empty]
      exact Set.empty_subset _
    exact le_iSup_of_le ⟨p, hsub⟩ le_rfl
  | @insert φ t _ ih =>
    have hsplit : (⨅ ψ ∈ insert φ t, mansfieldL S ψ) =
        mansfieldL S φ ⊓ ⨅ ψ ∈ t, mansfieldL S ψ := by
      simp only [Finset.mem_insert, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
    rw [hsplit, ih, mansfieldL_def, iSup_inf_eq]
    simp_rw [inf_iSup_eq, regCond_inf_eq_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun p ↦ iSup_le fun q ↦ iSup₂_le fun r ⟨hrp, hrq⟩ ↦ ?_
      have hpr : p.1.1 ⊆ r.1 := ConsistencyProperty.forcingCond_le_iff.mp hrp
      have hqr : q.1.1 ⊆ r.1 := ConsistencyProperty.forcingCond_le_iff.mp hrq
      refine le_iSup (fun x : {x : S.ForcingCond //
          (↑(insert φ t) : Set (InfSentence (L.withConstants C))) ⊆ x.1} ↦ regCond S x.1)
        ⟨r, ?_⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset (hpr p.2) (q.2.trans hqr)
    · refine iSup_le fun r ↦ ?_
      have hφ_mem : φ ∈ r.1.1 := r.2 (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      have ht_sub : (t : Set (InfSentence (L.withConstants C))) ⊆ r.1.1 := fun ψ hψ ↦
        r.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hψ))
      exact le_iSup_of_le ⟨r.1, hφ_mem⟩
        (le_iSup_of_le ⟨r.1, ht_sub⟩ (le_iSup_of_le r.1 (le_iSup_of_le ⟨le_rfl, le_rfl⟩ le_rfl)))

end RegularNeighborhoods

section MansfieldModel

variable {L : RelSignature.{u}} {C : Type u}

private lemma downwardClosure_subset {S : ConsistencyProperty L C}
    {s t : Set (InfSentence (L.withConstants C))} (ht : t ∈ S.downwardClosure) (hst : s ⊆ t) :
    s ∈ S.downwardClosure := by
  obtain ⟨s₀, hs₀, hts₀⟩ := ConsistencyProperty.mem_downwardClosure_iff.mp ht
  exact ConsistencyProperty.mem_downwardClosure_iff.mpr ⟨s₀, hs₀, hst.trans hts₀⟩

private lemma regCond_le_of_exists_extension {S : ConsistencyProperty L C}
    {p : S.ForcingCond} {b : Forcing.RegularOpenAlgebra S.ForcingCond}
    (h : ∀ r ≤ p, ∃ q ≤ r, regCond S q ≤ b) :
    regCond S p ≤ b := by
  rw [regCond_def, Forcing.toRegularOpen_le_iff_mem]
  refine (LowerSet.isRegular_iff_forall.mp b.prop) p fun r hrp ↦ ?_
  obtain ⟨q, hqr, hqb⟩ := h r hrp
  exact ⟨q, hqr, Forcing.toRegularOpen_le_iff_mem.mp hqb⟩

/-- **Mansfield's dense-extension inequality**: if every strengthening `t ≤ p` in `S.ForcingCond`
can be extended by `φ` within `S.downwardClosure`, then `regCond S p ≤ mansfieldL S φ`. -/
theorem mansfield_claim1 (S : ConsistencyProperty L C) (p : S.ForcingCond)
    (φ : InfSentence (L.withConstants C))
    (h : ∀ t ≤ p, insert φ t.1 ∈ S.downwardClosure) :
    regCond S p ≤ mansfieldL S φ :=
  regCond_le_of_exists_extension fun t htp ↦
    ⟨⟨insert φ t.1, h t htp⟩,
      ConsistencyProperty.forcingCond_le_iff.mpr (Set.subset_insert φ t.1),
      regCond_le_mansfieldL (Set.mem_insert φ t.1)⟩

/-- Reflexivity of `mansfieldL`-equality over all constants of `L.withConstants C`. -/
theorem mansfieldL_equal_refl (S : ConsistencyProperty L C) (c : (L.withConstants C).Const) :
    mansfieldL S (.equal (.const c) (.const c)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← Forcing.biSup_toRegularOpen_eq_top_of_isDense (Forcing.isDense_univ (P := S.ForcingCond))]
  refine iSup₂_le fun p _ ↦ mansfield_claim1 S p _ fun t _ ↦ ?_
  obtain ⟨d, hd⟩ := S.downwardClosure.str3 t.1 t.2 c
  let t₁ : Set (InfSentence (L.withConstants C)) :=
    insert (.equal (.const (Sum.inr d)) (.const c)) t.1
  have ht₂ := S.downwardClosure.str1 t₁ hd (Sum.inr d) c (Set.mem_insert _ _)
  let ψ : InfFormula (L.withConstants C) (PEmpty.{u + 1} ⊕ PUnit.{u + 1}) :=
    .equal (.var (Sum.inr PUnit.unit)) (.const c)
  have hψ1 : ψ.instConsts (fun _ ↦ Sum.inr d) = .equal (.const (Sum.inr d)) (.const c) := rfl
  have hψ2 : ψ.instConsts (fun _ ↦ c) = .equal (.const c) (.const c) := rfl
  have ht₃ := S.downwardClosure.str2 _ ht₂ c (Sum.inr d) ψ trivial (Set.mem_insert _ _)
    (by rw [hψ1]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  rw [hψ2] at ht₃
  exact downwardClosure_subset ht₃ (Set.insert_subset_insert
    (Set.subset_insert _ _ |>.trans (Set.subset_insert _ _)))

/-- Symmetry of `mansfieldL`-equality over all constants of `L.withConstants C`. -/
theorem mansfieldL_equal_symm (S : ConsistencyProperty L C)
    (c d : (L.withConstants C).Const) :
    mansfieldL S (.equal (.const c) (.const d)) =
      mansfieldL S (.equal (.const d) (.const c)) := by
  have hle : ∀ a b : (L.withConstants C).Const,
      mansfieldL S (.equal (.const a) (.const b)) ≤
        mansfieldL S (.equal (.const b) (.const a)) := fun a b ↦ by
    refine iSup_le fun p ↦ mansfield_claim1 S p.1 _ fun t htp ↦ ?_
    have hmem : (InfFormula.equal (.const a) (.const b) :
        InfSentence (L.withConstants C)) ∈ t.1 :=
      (ConsistencyProperty.forcingCond_le_iff.mp htp) p.2
    exact S.downwardClosure.str1 t.1 t.2 a b hmem
  exact le_antisymm (hle c d) (hle d c)

/-- Transitivity of `mansfieldL`-equality over all constants of `L.withConstants C`. -/
theorem mansfieldL_equal_trans (S : ConsistencyProperty L C)
    (c d e : (L.withConstants C).Const) :
    mansfieldL S (.equal (.const c) (.const d)) ⊓
        mansfieldL S (.equal (.const d) (.const e)) ≤
      mansfieldL S (.equal (.const c) (.const e)) := by
  rw [mansfieldL_inf]
  refine iSup_le fun p ↦ mansfield_claim1 S p.1 _ fun t htp ↦ ?_
  have hsub : p.1.1 ⊆ t.1 := ConsistencyProperty.forcingCond_le_iff.mp htp
  let ψ : InfFormula (L.withConstants C) (PEmpty.{u + 1} ⊕ PUnit.{u + 1}) :=
    .equal (.var (Sum.inr PUnit.unit)) (.const e)
  have hψ1 : ψ.instConsts (fun _ ↦ d) = .equal (.const d) (.const e) := rfl
  have hψ2 : ψ.instConsts (fun _ ↦ c) = .equal (.const c) (.const e) := rfl
  have ht := S.downwardClosure.str2 t.1 t.2 c d ψ trivial (hsub p.2.1)
    (by rw [hψ1]; exact hsub p.2.2)
  rwa [hψ2] at ht

/-- Infinitary substitution congruence for relation symbols in `mansfieldL` over a relational
$\omega$-signature `L` (proved via `iInf_finset_mansfieldL_eq_iSup` and induction on
`Finset.univ`). -/
theorem mansfieldL_rel_congr (S : ConsistencyProperty L C) (hL : L.IsOmegaSig)
    (R : (L.withConstants C).Rel)
    (x y : (L.withConstants C).arity R → (L.withConstants C).Const) :
    (⨅ i, mansfieldL S (.equal (.const (x i)) (.const (y i)))) ⊓
        mansfieldL S (.rel R (fun i ↦ .const (x i))) ≤
      mansfieldL S (.rel R (fun i ↦ .const (y i))) := by
  classical
  -- Step 1: Collect the finite arity hypotheses into a single finset meet.
  have : Finite ((L.withConstants C).arity R) := hL R
  cases nonempty_fintype ((L.withConstants C).arity R)
  let s : Finset (InfSentence (L.withConstants C)) :=
    insert (.rel R (fun i ↦ .const (x i)))
      (Finset.univ.image fun i ↦ .equal (.const (x i)) (.const (y i)))
  have hs_eq : (⨅ i, mansfieldL S (.equal (.const (x i)) (.const (y i)))) ⊓
      mansfieldL S (.rel R (fun i ↦ .const (x i))) = ⨅ φ ∈ s, mansfieldL S φ := by
    refine le_antisymm (le_iInf fun φ ↦ le_iInf fun hφ ↦ ?_) (le_inf (le_iInf fun i ↦ ?_) ?_)
    · rcases Finset.mem_insert.mp hφ with rfl | hmem
      · exact inf_le_right
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
        exact inf_le_left.trans (iInf_le _ i)
    · exact iInf₂_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact iInf₂_le _ (Finset.mem_insert_self _ _)
  rw [hs_eq, iInf_finset_mansfieldL_eq_iSup]
  refine iSup_le fun p ↦ mansfield_claim1 S p.1 _ fun u hup ↦ ?_
  have hp_rel : (InfFormula.rel R (fun i ↦ .const (x i)) :
      InfSentence (L.withConstants C)) ∈ p.1.1 :=
    p.2 (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hp_eq : ∀ i, (InfFormula.equal (.const (x i)) (.const (y i)) :
      InfSentence (L.withConstants C)) ∈ p.1.1 := fun i ↦
    p.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  -- Step 2: Replace `x i` by `y i` one coordinate at a time via `(Str.1)` and `(Str.2)`.
  have hstep : ∀ t : Finset ((L.withConstants C).arity R), ∀ v ≤ p.1,
      insert (InfFormula.rel R (fun i ↦ .const (if i ∈ t then y i else x i)) :
        InfSentence (L.withConstants C)) v.1 ∈ S.downwardClosure := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro v hvp
      simp only [Finset.notMem_empty, ↓reduceIte]
      have hmem : (InfFormula.rel R (fun i ↦ .const (x i)) :
          InfSentence (L.withConstants C)) ∈ v.1 :=
        (ConsistencyProperty.forcingCond_le_iff.mp hvp) hp_rel
      rw [Set.insert_eq_of_mem hmem]
      exact v.2
    | @insert a t ha ih =>
      intro v hvp
      let v₁ : S.ForcingCond :=
        ⟨insert (.rel R (fun i ↦ .const (if i ∈ t then y i else x i))) v.1, ih v hvp⟩
      have hv₁p : v₁ ≤ p.1 :=
        (ConsistencyProperty.forcingCond_le_iff.mpr (Set.subset_insert _ v.1)).trans hvp
      have heq_a : (InfFormula.equal (.const (x a)) (.const (y a)) :
          InfSentence (L.withConstants C)) ∈ v₁.1 :=
        (ConsistencyProperty.forcingCond_le_iff.mp hv₁p) (hp_eq a)
      have hv₂ := S.downwardClosure.str1 v₁.1 v₁.2 (x a) (y a) heq_a
      let ψ : InfFormula (L.withConstants C) (PEmpty.{u + 1} ⊕ PUnit.{u + 1}) :=
        .rel R (fun i ↦ if i = a then .var (Sum.inr PUnit.unit)
          else .const (if i ∈ t then y i else x i))
      have hψ1 : ψ.instConsts (fun _ ↦ x a) =
          .rel R (fun i ↦ .const (if i ∈ t then y i else x i)) := by
        rw [InfFormula.instConsts_def, InfFormula.inst_def, InfFormula.subst_rel]
        congr 1; funext i
        by_cases hia : i = a
        · subst hia
          rw [eq_true rfl, ite_true, InfTerm.subst_var, Sum.elim_inr]
          exact congrArg InfTerm.const (ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)).symm
        · rw [eq_false hia, ite_false, InfTerm.subst_const]
      have hψ2 : ψ.instConsts (fun _ ↦ y a) =
          .rel R (fun i ↦ .const (if i ∈ insert a t then y i else x i)) := by
        rw [InfFormula.instConsts_def, InfFormula.inst_def, InfFormula.subst_rel]
        congr 1; funext i
        by_cases hia : i = a
        · subst hia
          rw [eq_true rfl, ite_true, InfTerm.subst_var, Sum.elim_inr]
          exact congrArg InfTerm.const
            (ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_insert_self _ _))).symm
        · rw [eq_false hia, ite_false, InfTerm.subst_const]
          exact congrArg InfTerm.const (if_congr ⟨Finset.mem_insert_of_mem,
            fun h ↦ (Finset.mem_insert.mp h).resolve_left hia⟩ rfl rfl)
      have hstr2 := S.downwardClosure.str2 _ hv₂ (y a) (x a) ψ trivial (Set.mem_insert _ _)
        (by rw [hψ1]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      rw [hψ2] at hstr2
      exact downwardClosure_subset hstr2 (Set.insert_subset_insert
        ((Set.subset_insert _ v.1).trans (Set.subset_insert _ _)))
  simpa only [Finset.mem_univ, ↓reduceIte] using hstep Finset.univ u hup

/-- **Mansfield's canonical Boolean-valued model** over `Forcing.RegularOpenAlgebra S.ForcingCond`
with domain `(L.withConstants C).Const`, constant interpretation `id`, and atomic truth values
given by `mansfieldL`. -/
@[expose] def mansfieldModel (S : ConsistencyProperty L C) (hL : L.IsOmegaSig) [Nonempty C] :
    BVStructure (L.withConstants C) (Forcing.RegularOpenAlgebra S.ForcingCond)
      (L.withConstants C).Const where
  nonempty := ⟨Sum.inr (Classical.arbitrary C)⟩
  eqVal c d := mansfieldL S (.equal (.const c) (.const d))
  eqVal_refl := mansfieldL_equal_refl S
  eqVal_symm := mansfieldL_equal_symm S
  eqVal_trans := mansfieldL_equal_trans S
  relVal R cs := mansfieldL S (.rel R (fun i ↦ .const (cs i)))
  relVal_congr := mansfieldL_rel_congr S hL
  constVal := id

/-- Equality interpretation in `mansfieldModel`. -/
@[simp, grind =]
theorem mansfieldModel_eqVal (S : ConsistencyProperty L C) (hL : L.IsOmegaSig) [Nonempty C]
    (c d : (L.withConstants C).Const) :
    (mansfieldModel S hL).eqVal c d = mansfieldL S (.equal (.const c) (.const d)) := rfl

/-- Relation interpretation in `mansfieldModel`. -/
@[simp, grind =]
theorem mansfieldModel_relVal (S : ConsistencyProperty L C) (hL : L.IsOmegaSig) [Nonempty C]
    (R : (L.withConstants C).Rel)
    (cs : (L.withConstants C).arity R → (L.withConstants C).Const) :
    (mansfieldModel S hL).relVal R cs = mansfieldL S (.rel R (fun i ↦ .const (cs i))) := rfl

/-- Constant interpretation in `mansfieldModel` is the identity. -/
@[simp, grind =]
theorem mansfieldModel_constVal (S : ConsistencyProperty L C) (hL : L.IsOmegaSig) [Nonempty C]
    (c : (L.withConstants C).Const) :
    (mansfieldModel S hL).constVal c = c := rfl

private theorem evalSentence_mansfieldModel_of_isAtomic (S : ConsistencyProperty L C)
    (hL : L.IsOmegaSig) [Nonempty C] {φ : InfSentence (L.withConstants C)}
    (hφ : φ.IsAtomic) :
    (mansfieldModel S hL).evalSentence φ = mansfieldL S φ := by
  cases φ with
  | equal t₁ t₂ =>
    cases t₁ with
    | var v => exact v.elim
    | const c₁ =>
      cases t₂ with
      | var v => exact v.elim
      | const c₂ =>
        rw [BVStructure.evalSentence_equal, BVStructure.evalTerm_const,
          BVStructure.evalTerm_const, mansfieldModel_eqVal, mansfieldModel_constVal,
          mansfieldModel_constVal]
  | rel R ts =>
    have hts : (fun i ↦ .const ((mansfieldModel S hL).evalTerm PEmpty.elim (ts i))) = ts := by
      funext i
      cases hti : ts i with
      | var v => exact v.elim
      | const c => rw [BVStructure.evalTerm_const, mansfieldModel_constVal]
    rw [BVStructure.evalSentence_rel, mansfieldModel_relVal, hts]
  | neg _ | conj _ _ | disj _ _ | all _ _ | ex _ _ => exact False.elim hφ

private theorem mansfieldL_neg_le_compl (S : ConsistencyProperty L C)
    (ψ : InfSentence (L.withConstants C)) :
    mansfieldL S ψ.neg ≤ (mansfieldL S ψ)ᶜ := by
  refine iSup_le fun p ↦ ?_
  rw [mansfieldL_def, compl_iSup]
  refine le_iInf fun q ↦ le_compl_iff_disjoint_left.mpr ?_
  rw [regCond_def, regCond_def, Forcing.disjoint_toRegularOpen_iff]
  rintro ⟨r, hrq, hrp⟩
  have h1 : ψ.neg ∈ r.1 := (ConsistencyProperty.forcingCond_le_iff.mp hrp) p.2
  have h2 : ψ ∈ r.1 := (ConsistencyProperty.forcingCond_le_iff.mp hrq) q.2
  exact S.downwardClosure.con r.1 r.2 ψ h2 h1

/-- **Mansfield's fundamental valuation inequality**: for every
$\mathrm{L}_{\infty\infty}$-sentence `φ : InfSentence (L.withConstants C)`,
`mansfieldL S φ ≤ (mansfieldModel S hL).evalSentence φ`. -/
theorem mansfield_claim2 (S : ConsistencyProperty L C) (hL : L.IsOmegaSig) [Nonempty C]
    (φ : InfSentence (L.withConstants C)) :
    mansfieldL S φ ≤ (mansfieldModel S hL).evalSentence φ := by
  refine InfFormula.sentence_neg_induction
    (P := fun ψ ↦ mansfieldL S ψ ≤ (mansfieldModel S hL).evalSentence ψ)
    (fun φ ih ↦ ?_) φ
  cases φ with
  | equal t₁ t₂ =>
    exact (evalSentence_mansfieldModel_of_isAtomic S hL (InfFormula.isAtomic_equal t₁ t₂)).ge
  | rel R ts =>
    exact (evalSentence_mansfieldModel_of_isAtomic S hL (InfFormula.isAtomic_rel R ts)).ge
  | neg ψ =>
    classical
    by_cases hψ : ψ.IsAtomic
    · rw [BVStructure.evalSentence_neg, evalSentence_mansfieldModel_of_isAtomic S hL hψ]
      exact mansfieldL_neg_le_compl S ψ
    · have hlt : Prod.Lex (· < ·) (· < ·) ψ.moveNegInside.negRank ψ.neg.negRank :=
        InfFormula.negRank_moveNegInside_lt hψ
      have hle : mansfieldL S ψ.neg ≤ mansfieldL S ψ.moveNegInside := by
        refine iSup_le fun p ↦ mansfield_claim1 S p.1 _ fun t htp ↦ ?_
        exact S.downwardClosure.ind1 t.1 t.2 ψ
          ((ConsistencyProperty.forcingCond_le_iff.mp htp) p.2)
      refine hle.trans ((ih ψ.moveNegInside hlt).trans_eq ?_)
      rw [BVStructure.evalSentence_moveNegInside, BVStructure.evalSentence_neg]
  | conj I φs =>
    rw [BVStructure.evalSentence_conj]
    refine le_iInf fun i ↦ ?_
    have hlt : Prod.Lex (· < ·) (· < ·) (φs i).negRank (InfFormula.conj I φs).negRank :=
      Prod.Lex.left _ _ (InfFormula.structRank_lt_conj I φs i)
    have hle : mansfieldL S (.conj I φs) ≤ mansfieldL S (φs i) := by
      refine iSup_le fun p ↦ mansfield_claim1 S p.1 _ fun t htp ↦ ?_
      exact S.downwardClosure.ind2 t.1 t.2 I φs
        ((ConsistencyProperty.forcingCond_le_iff.mp htp) p.2) i
    exact hle.trans (ih (φs i) hlt)
  | disj I φs =>
    rw [BVStructure.evalSentence_disj]
    refine iSup_le fun p ↦ regCond_le_of_exists_extension fun r hrp ↦ ?_
    have hr_disj : InfFormula.disj I φs ∈ r.1 :=
      (ConsistencyProperty.forcingCond_le_iff.mp hrp) p.2
    obtain ⟨i, hi⟩ := S.downwardClosure.ind4 r.1 r.2 I φs hr_disj
    refine ⟨⟨insert (φs i) r.1, hi⟩,
      ConsistencyProperty.forcingCond_le_iff.mpr (Set.subset_insert _ _), ?_⟩
    have hlt : Prod.Lex (· < ·) (· < ·) (φs i).negRank (InfFormula.disj I φs).negRank :=
      Prod.Lex.left _ _ (InfFormula.structRank_lt_disj I φs i)
    exact (regCond_le_mansfieldL (Set.mem_insert _ _)).trans
      ((ih (φs i) hlt).trans (le_iSup (fun j ↦ (mansfieldModel S hL).evalSentence (φs j)) i))
  | all B φ₀ =>
    rw [BVStructure.evalSentence_all]
    refine le_iInf fun f ↦ ?_
    have hlt : Prod.Lex (· < ·) (· < ·)
        (φ₀.instConsts f).negRank (InfFormula.all B φ₀).negRank := by
      rw [InfFormula.instConsts_def]
      exact InfFormula.negRank_inst_lt_all φ₀ _
    have hle : mansfieldL S (.all B φ₀) ≤ mansfieldL S (φ₀.instConsts f) := by
      refine iSup_le fun p ↦ mansfield_claim1 S p.1 _ fun t htp ↦ ?_
      exact S.downwardClosure.ind3 t.1 t.2 B φ₀
        ((ConsistencyProperty.forcingCond_le_iff.mp htp) p.2) f
    refine hle.trans ((ih (φ₀.instConsts f) hlt).trans_eq ?_)
    rw [BVStructure.evalSentence_instConsts]
    rfl
  | ex B φ₀ =>
    rw [BVStructure.evalSentence_ex]
    refine iSup_le fun p ↦ regCond_le_of_exists_extension fun r hrp ↦ ?_
    have hr_ex : InfFormula.ex B φ₀ ∈ r.1 :=
      (ConsistencyProperty.forcingCond_le_iff.mp hrp) p.2
    obtain ⟨cs, hcs⟩ := S.downwardClosure.ind5 r.1 r.2 B φ₀ hr_ex
    refine ⟨⟨insert (φ₀.instConsts (Sum.inr ∘ cs)) r.1, hcs⟩,
      ConsistencyProperty.forcingCond_le_iff.mpr (Set.subset_insert _ _), ?_⟩
    have hlt : Prod.Lex (· < ·) (· < ·)
        (φ₀.instConsts (Sum.inr ∘ cs)).negRank (InfFormula.ex B φ₀).negRank := by
      rw [InfFormula.instConsts_def]
      exact InfFormula.negRank_inst_lt_ex φ₀ _
    refine (regCond_le_mansfieldL (Set.mem_insert _ _)).trans
      ((ih (φ₀.instConsts (Sum.inr ∘ cs)) hlt).trans ?_)
    rw [BVStructure.evalSentence_instConsts]
    exact le_iSup (fun f : B → (L.withConstants C).Const ↦
      (mansfieldModel S hL).eval φ₀ (Sum.elim PEmpty.elim f)) (Sum.inr ∘ cs)

end MansfieldModel

section ModelExistence

variable {L : RelSignature.{u}} {C : Type u}

/-- The principal-interval Boolean algebra `Set.Iic (regCond S p)` is nontrivial for every
forcing condition `p : S.ForcingCond`. -/
theorem nontrivial_Iic_regCond (S : ConsistencyProperty L C) (p : S.ForcingCond) :
    Nontrivial (Set.Iic (regCond S p)) :=
  ⟨⟨⊥, ⊤, fun h ↦ regCond_ne_bot S p (congrArg Subtype.val h).symm⟩⟩

/-- In the relativized Mansfield model `(mansfieldModel S hL).restrictIic (regCond S ⟨s₀, ...⟩)`,
every sentence `φ ∈ s₀` receives truth value `⊤`. -/
theorem restrictIic_mansfieldModel_evalSentence_eq_top (S : ConsistencyProperty L C)
    (hL : L.IsOmegaSig) [Nonempty C] {s₀ : Set (InfSentence (L.withConstants C))} (hs₀ : s₀ ∈ S)
    {φ : InfSentence (L.withConstants C)} (hφ : φ ∈ s₀) :
    ((mansfieldModel S hL).restrictIic
      (regCond S ⟨s₀, S.subset_downwardClosure hs₀⟩)).evalSentence φ = ⊤ := by
  let p₀ : S.ForcingCond := ⟨s₀, S.subset_downwardClosure hs₀⟩
  apply Subtype.ext
  rw [BVStructure.evalSentence_def, BVStructure.coe_eval_restrictIic]
  have hle : regCond S p₀ ≤ (mansfieldModel S hL).evalSentence φ :=
    (regCond_le_mansfieldL hφ).trans (mansfield_claim2 S hL φ)
  exact inf_eq_right.mpr hle

/-- In the `L`-reduct of the relativized Mansfield model for `s₀ ∈ S`, every `L`-sentence whose
`withConstantsInl`-lift belongs to `s₀` receives truth value `⊤`. -/
theorem reduct_restrictIic_mansfieldModel_evalSentence_eq_top (S : ConsistencyProperty L C)
    (hL : L.IsOmegaSig) [Nonempty C] {s₀ : Set (InfSentence (L.withConstants C))} (hs₀ : s₀ ∈ S)
    {χ : InfSentence L} (hχ : χ.mapHom (RelSignature.Hom.withConstantsInl L C) ∈ s₀) :
    (((mansfieldModel S hL).restrictIic
      (regCond S ⟨s₀, S.subset_downwardClosure hs₀⟩)).reduct
        (RelSignature.Hom.withConstantsInl L C)).evalSentence χ = ⊤ := by
  rw [BVStructure.evalSentence_def, BVStructure.eval_reduct]
  exact restrictIic_mansfieldModel_evalSentence_eq_top S hL hs₀ hχ

/-- **Mansfield's Model Existence Theorem**: given a relational $\omega$-signature `L`, a nonempty
constant supply `C`, a consistency property `S : ConsistencyProperty L C`, and a member `s₀ ∈ S`,
there exists a nontrivial complete Boolean algebra `B = Set.Iic (regCond S ⟨s₀, ...⟩)` and
Boolean-valued models over `L.withConstants C` and its `L`-reduct assigning truth value `⊤` to
every `φ ∈ s₀` (and every `L`-sentence lifted into `s₀`). -/
theorem mansfield_model_existence (S : ConsistencyProperty L C) (hL : L.IsOmegaSig)
    [Nonempty C] {s₀ : Set (InfSentence (L.withConstants C))} (hs₀ : s₀ ∈ S) :
    ∃ (B : Type (u + 1)) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B)
      (M : Type u) (ℳC : BVStructure (L.withConstants C) B M) (ℳL : BVStructure L B M),
      ℳL = ℳC.reduct (RelSignature.Hom.withConstantsInl L C) ∧
      (∀ φ ∈ s₀, ℳC.evalSentence φ = ⊤) ∧
      (∀ χ : InfSentence L,
        χ.mapHom (RelSignature.Hom.withConstantsInl L C) ∈ s₀ → ℳL.evalSentence χ = ⊤) := by
  let p₀ : S.ForcingCond := ⟨s₀, S.subset_downwardClosure hs₀⟩
  let ℳC := (mansfieldModel S hL).restrictIic (regCond S p₀)
  refine ⟨Set.Iic (regCond S p₀), inferInstance, nontrivial_Iic_regCond S p₀,
    (L.withConstants C).Const, ℳC, ℳC.reduct (RelSignature.Hom.withConstantsInl L C), rfl,
    fun φ hφ ↦ restrictIic_mansfieldModel_evalSentence_eq_top S hL hs₀ hφ,
    fun χ hχ ↦ reduct_restrictIic_mansfieldModel_evalSentence_eq_top S hL hs₀ hχ⟩

/-- Every `s₀ ∈ S` in a consistency property over a relational $\omega$-signature with nonempty `C`
is Boolean satisfiable (`IsBVSatisfiable`). -/
theorem isBVSatisfiable_of_consistencyProperty (S : ConsistencyProperty L C) (hL : L.IsOmegaSig)
    [Nonempty C] {s₀ : Set (InfSentence (L.withConstants C))} (hs₀ : s₀ ∈ S) :
    IsBVSatisfiable.{u, u + 1, u} s₀ :=
  let ⟨B, _, _, M, ℳC, _, _, hsat, _⟩ := mansfield_model_existence S hL hs₀
  ⟨B, inferInstance, inferInstance, M, ℳC, hsat⟩

end ModelExistence

section Witnesses

/-- Tarski structure on `ℕ` over `natBinRelSig` interpreting the single binary relation as `<`. -/
@[expose] def natBinLtStructure : TarskiStructure natBinRelSig ℕ where
  nonempty := ⟨0⟩
  relMap _ xs := xs (0 : Fin 2) < xs (1 : Fin 2)
  constMap := id

/-- Tarski structure on `ℕ` over `natBinRelSig` interpreting the single binary relation as `>`. -/
@[expose] def natBinGtStructure : TarskiStructure natBinRelSig ℕ where
  nonempty := ⟨0⟩
  relMap _ xs := xs (1 : Fin 2) < xs (0 : Fin 2)
  constMap := id

/-- Concrete nontrivial consistency property over `natBinRelSig` generated by `{<, >}` on `ℕ`. -/
@[expose] def natBinOrderConsistencyProperty : ConsistencyProperty natBinRelSig ℕ :=
  ConsistencyProperty.ofTarskiClass {⟨ℕ, natBinLtStructure⟩, ⟨ℕ, natBinGtStructure⟩}
    Set.Finite (fun _ hs _ ↦ hs.insert _)

/-- The ground sentence `R(c_0, c_1)` in `(natBinRelSig.withConstants ℕ)`. -/
@[expose] def natBinRelZeroOne : InfSentence (natBinRelSig.withConstants ℕ) :=
  .rel () (Fin.cases (.const (Sum.inl (0 : ℕ))) fun _ ↦ .const (Sum.inl (1 : ℕ)))

private lemma realize_natBinRelZeroOne_lt :
    (ConsistencyProperty.expandTarski natBinLtStructure id).RealizeSentence natBinRelZeroOne :=
  show (0 : ℕ) < 1 from Nat.zero_lt_one

private lemma realize_natBinRelZeroOne_neg_gt :
    (ConsistencyProperty.expandTarski natBinGtStructure id).RealizeSentence
      natBinRelZeroOne.neg :=
  show ¬ (1 : ℕ) < 0 from Nat.not_lt_zero 1

private lemma expandTarski_id_realize_natCovering (ℳ : TarskiStructure natBinRelSig ℕ)
    (hconst : ℳ.constMap = id) :
    (ConsistencyProperty.expandTarski ℳ id).RealizeSentence
      (natCoveringSentence.mapHom (RelSignature.Hom.withConstantsInl natBinRelSig ℕ)) := by
  intro f
  refine ⟨f (), ?_⟩
  change f () = (ConsistencyProperty.expandTarski ℳ id).constMap (Sum.inl (f ()))
  change f () = ℳ.constMap (f ())
  rw [hconst]
  rfl

/-- Concrete non-vacuity witness for `mansfieldModel`: over `natBinOrderConsistencyProperty`,
the Boolean truth value of `natBinRelZeroOne` in `mansfieldModel` is strictly between `⊥` and `⊤`.
-/
theorem mansfieldModel_natBinOrder_lt_intermediate :
    let ℳ := mansfieldModel natBinOrderConsistencyProperty isOmegaSig_natBinRelSig
    (⊥ : Forcing.RegularOpenAlgebra natBinOrderConsistencyProperty.ForcingCond) <
        ℳ.evalSentence natBinRelZeroOne ∧
      ℳ.evalSentence natBinRelZeroOne < ⊤ := by
  have hs₁ : ({natBinRelZeroOne} :
      Set (InfSentence (natBinRelSig.withConstants ℕ))) ∈ natBinOrderConsistencyProperty := by
    refine ⟨Set.finite_singleton _, ℕ, natBinLtStructure, id, Or.inl rfl,
      Function.surjective_id, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_singleton_iff.mp hψ with rfl
    exact realize_natBinRelZeroOne_lt
  have hs₂ : ({natBinRelZeroOne.neg} :
      Set (InfSentence (natBinRelSig.withConstants ℕ))) ∈ natBinOrderConsistencyProperty := by
    refine ⟨Set.finite_singleton _, ℕ, natBinGtStructure, id, Or.inr rfl,
      Function.surjective_id, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_singleton_iff.mp hψ with rfl
    exact realize_natBinRelZeroOne_neg_gt
  let p₁ : natBinOrderConsistencyProperty.ForcingCond :=
    ⟨{natBinRelZeroOne}, natBinOrderConsistencyProperty.subset_downwardClosure hs₁⟩
  let p₂ : natBinOrderConsistencyProperty.ForcingCond :=
    ⟨{natBinRelZeroOne.neg}, natBinOrderConsistencyProperty.subset_downwardClosure hs₂⟩
  let ℳ := mansfieldModel natBinOrderConsistencyProperty isOmegaSig_natBinRelSig
  have hlo : regCond natBinOrderConsistencyProperty p₁ ≤ ℳ.evalSentence natBinRelZeroOne :=
    (regCond_le_mansfieldL (Set.mem_singleton _)).trans
      (mansfield_claim2 natBinOrderConsistencyProperty isOmegaSig_natBinRelSig natBinRelZeroOne)
  have hhi_neg : regCond natBinOrderConsistencyProperty p₂ ≤
      ℳ.evalSentence natBinRelZeroOne.neg :=
    (regCond_le_mansfieldL (Set.mem_singleton _)).trans
      (mansfield_claim2 natBinOrderConsistencyProperty isOmegaSig_natBinRelSig
        natBinRelZeroOne.neg)
  rw [BVStructure.evalSentence_neg] at hhi_neg
  have hhi : ℳ.evalSentence natBinRelZeroOne ≤
      (regCond natBinOrderConsistencyProperty p₂)ᶜ :=
    le_compl_of_le_compl hhi_neg
  refine ⟨lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (regCond_ne_bot _ p₁)) hlo,
    lt_of_le_of_lt hhi (lt_top_iff_ne_top.mpr fun htop ↦ ?_)⟩
  exact regCond_ne_bot _ p₂ (compl_injective (htop.trans compl_bot.symm))

/-- Concrete non-vacuity witness for `mansfield_model_existence`: the infinitary theory
`{natCoveringSentence.mapHom withConstantsInl, natBinRelZeroOne}` belongs to
`natBinOrderConsistencyProperty` and therefore admits a nontrivial Boolean-valued model and
`natBinRelSig`-reduct assigning `⊤` to both `natCoveringSentence` and `natBinRelZeroOne`. -/
theorem mansfield_model_existence_natBinOrder :
    ∃ (B : Type 1) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B)
      (M : Type) (ℳC : BVStructure (natBinRelSig.withConstants ℕ) B M)
      (ℳL : BVStructure natBinRelSig B M),
      ℳL = ℳC.reduct (RelSignature.Hom.withConstantsInl natBinRelSig ℕ) ∧
      ℳC.evalSentence natBinRelZeroOne = ⊤ ∧
      ℳL.evalSentence natCoveringSentence = ⊤ := by
  let s₀ : Set (InfSentence (natBinRelSig.withConstants ℕ)) :=
    {natCoveringSentence.mapHom (RelSignature.Hom.withConstantsInl natBinRelSig ℕ),
      natBinRelZeroOne}
  have hs₀ : s₀ ∈ natBinOrderConsistencyProperty := by
    refine ⟨(Set.finite_singleton _).insert _, ℕ, natBinLtStructure, id, Or.inl rfl,
      Function.surjective_id, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ
    · exact expandTarski_id_realize_natCovering natBinLtStructure rfl
    · rcases Set.mem_singleton_iff.mp hψ with rfl
      exact realize_natBinRelZeroOne_lt
  obtain ⟨B, _, _, M, ℳC, ℳL, hred, hC, hL⟩ :=
    mansfield_model_existence natBinOrderConsistencyProperty isOmegaSig_natBinRelSig hs₀
  exact ⟨B, inferInstance, inferInstance, M, ℳC, ℳL, hred,
    hC _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    hL _ (Set.mem_insert _ _)⟩

end Witnesses

end InfinitaryLogic
