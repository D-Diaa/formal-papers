module

public import TauCeti.ModelTheory.Infinitary.Polarity
public import TauCeti.ModelTheory.Infinitary.Satisfiability

import TauCeti.ModelTheory.Infinitary.GraphTranslation.Polarity
import TauCeti.ModelTheory.Infinitary.GraphTranslation.Reconstruction
import TauCeti.ModelTheory.Interpolation.ConstantElimination
import TauCeti.ModelTheory.Interpolation.SignedInseparability
import TauCeti.ModelTheory.ModelExistence.CountableModel
import TauCeti.ModelTheory.ModelExistence.ModelExistence

/-!
# Lyndon Polarity-Sensitive Interpolation in $L_{\omega_1\omega}$

This module builds the signed paired-inseparability consistency property over the Henkin expansion
`L[[ℕ]]` and proves Lyndon's polarity-sensitive interpolation theorem for $L_{\omega_1\omega}$
sentences over relational and arbitrary first-order languages as well as for countable
$L_{\omega_1\omega}$ theories, all unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.FirstOrder.Language.lyndon_interpolation_relational_interpolation`: relational Lyndon
  interpolation for $L_{\omega_1\omega}$ sentences over any relational language `L`.
- `PaperLib.FirstOrder.Language.lyndon_interpolation_interpolation`: Lyndon interpolation for
  $L_{\omega_1\omega}$ sentences over arbitrary first-order languages (with function and relation
  symbols) via graph translation and back-translation.
- `PaperLib.FirstOrder.Language.Theoryω.lyndon_interpolation_interpolation`: countable-theory
  Lyndon interpolation for $L_{\omega_1\omega}$.

## References

- R. C. Lyndon, *An interpolation theorem in the predicate calculus*, Pacific Journal of
  Mathematics 9 (1959), no. 1, 129–142, `doi:10.2140/pjm.1959.9.129`.
- E. G. K. López–Escobar, *An interpolation theorem for denumerably long formulas*, Fundamenta
  Mathematicae 57 (1965), no. 3, 253–272, `doi:10.4064/fm-57-3-253-272`.
- H. J. Keisler, *Model Theory for Infinitary Logic*, Studies in Logic and the Foundations of
  Mathematics 62, North-Holland, Amsterdam (1971), ISBN `0-7204-2258-2`,
  `doi:10.1016/s0049-237x(08)x7034-x`.
- W. Hodges, *Model Theory*, Cambridge University Press (1993), ISBN `978-0-521-30442-9`,
  `doi:10.1017/cbo9780511551574`.
- D. Marker, *Lectures on Infinitary Model Theory*, Cambridge University Press (2016),
  `doi:10.1017/cbo9781316855560`.

## Tags

model theory, infinitary logic, Lyndon interpolation, polarity, consistency property
-/

public section

universe u v

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

open BoundedFormulaInf

/-! ### Signed paired-inseparability consistency property -/

section Engine

variable {L : Language.{u, v}}

private abbrev liftRel (R : Set (Σ n, L.Relations n)) : Set (Σ n, L[[ℕ]].Relations n) :=
  (fun s ↦ ⟨s.1, (L.lhomWithConstants ℕ).onRelation s.2⟩) '' R

private theorem liftRel_inter (R₁ R₂ : Set (Σ n, L.Relations n)) :
    liftRel R₁ ∩ liftRel R₂ = liftRel (R₁ ∩ R₂) :=
  (Set.image_inter
    (Function.injective_id.sigma_map fun _ ↦ (L.lhomWithConstants_injective ℕ).onRelation)).symm

private def pairSupport (Γ Δ : L[[ℕ]].Theoryω) : Set ℕ :=
  (⋃ χ ∈ Γ, χ.constantSupport) ∪ (⋃ χ ∈ Δ, χ.constantSupport)

private theorem pairSupport_comm (Γ Δ : L[[ℕ]].Theoryω) : pairSupport Γ Δ = pairSupport Δ Γ :=
  Set.union_comm _ _

private theorem subset_pairSupport_left {Γ Δ : L[[ℕ]].Theoryω} {χ : L[[ℕ]].Sentenceω}
    (hχ : χ ∈ Γ) : χ.constantSupport ⊆ pairSupport Γ Δ :=
  (Set.subset_biUnion_of_mem hχ).trans Set.subset_union_left

private theorem subset_pairSupport_right {Γ Δ : L[[ℕ]].Theoryω} {χ : L[[ℕ]].Sentenceω}
    (hχ : χ ∈ Δ) : χ.constantSupport ⊆ pairSupport Γ Δ :=
  (Set.subset_biUnion_of_mem hχ).trans Set.subset_union_right

private theorem pairSupport_insert_left {Γ Δ : L[[ℕ]].Theoryω} (χ : L[[ℕ]].Sentenceω) :
    pairSupport (insert χ Γ) Δ = pairSupport Γ Δ ∪ χ.constantSupport := by
  ext; simp only [pairSupport, Set.mem_union, Set.mem_iUnion, Set.mem_insert_iff]; aesop

private theorem pairSupport_insert_left_of_subset {Γ Δ : L[[ℕ]].Theoryω} {χ : L[[ℕ]].Sentenceω}
    (h : χ.constantSupport ⊆ pairSupport Γ Δ) :
    pairSupport (insert χ Γ) Δ = pairSupport Γ Δ := by
  rw [pairSupport_insert_left, Set.union_eq_self_of_subset_right h]

private theorem pairSupport_insert_right_of_subset {Γ Δ : L[[ℕ]].Theoryω} {χ : L[[ℕ]].Sentenceω}
    (h : χ.constantSupport ⊆ pairSupport Γ Δ) :
    pairSupport Γ (insert χ Δ) = pairSupport Γ Δ := by
  rw [pairSupport_comm, pairSupport_insert_left_of_subset (pairSupport_comm Γ Δ ▸ h),
    pairSupport_comm]

private theorem signedInseparable_of_finite_extra
    {R : Bool → Set (Σ n, L[[ℕ]].Relations n)} {K E : Set ℕ}
    (hE : E.Finite) {Γ Δ : L[[ℕ]].Theoryω} (hΓK : ∀ χ ∈ Γ, χ.constantSupport ⊆ K)
    (h : Theoryω.SignedInseparable Γ Δ R K) :
    Theoryω.SignedInseparable Γ Δ R (K ∪ E) := by
  rw [Theoryω.signedInseparable_iff]
  intro θ hr hsupp hΓ hΔ
  obtain ⟨χ, hχr, -, hk, hΓχ, hΔχ⟩ :=
    Theoryω.exists_separator_constantSupport_subset hE hΓK hsupp hΓ hΔ
  exact Theoryω.signedInseparable_iff.1 h χ (fun s ↦ (hχr s).trans_subset (hr s)) hk hΓχ hΔχ

private structure SignedInsepPair (R₁ R₂ : Bool → Set (Σ n, L.Relations n))
    (Γ Δ : L[[ℕ]].Theoryω) : Prop where
  finite_left : Γ.Finite
  finite_right : Δ.Finite
  rel_left : ∀ χ ∈ Γ, ∀ s, χ.relationsInSigned s ⊆ liftRel (R₁ s)
  rel_right : ∀ χ ∈ Δ, ∀ s, χ.relationsInSigned s ⊆ liftRel (R₂ (!s))
  supp_left : ∀ χ ∈ Γ, χ.constantSupport.Finite
  supp_right : ∀ χ ∈ Δ, χ.constantSupport.Finite
  insep : Theoryω.SignedInseparable Γ Δ (fun s ↦ liftRel (R₁ s ∩ R₂ s)) (pairSupport Γ Δ)

private theorem SignedInsepPair.finite_pairSupport
    {R₁ R₂ : Bool → Set (Σ n, L.Relations n)} {Γ Δ : L[[ℕ]].Theoryω}
    (h : SignedInsepPair R₁ R₂ Γ Δ) : (pairSupport Γ Δ).Finite :=
  (h.finite_left.biUnion h.supp_left).union (h.finite_right.biUnion h.supp_right)

private theorem SignedInsepPair.symm {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (h : SignedInsepPair R₁ R₂ Γ Δ) :
    SignedInsepPair (fun s ↦ R₂ (!s)) (fun s ↦ R₁ (!s)) Δ Γ :=
  ⟨h.finite_right, h.finite_left, h.rel_right,
    fun χ hχ s ↦ by simpa only [Bool.not_not] using h.rel_left χ hχ s,
    h.supp_right, h.supp_left,
    by simpa only [Set.inter_comm, pairSupport_comm] using h.insep.symm⟩

private theorem SignedInsepPair.of_symm {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω}
    (h : SignedInsepPair (fun s ↦ R₂ (!s)) (fun s ↦ R₁ (!s)) Δ Γ) :
    SignedInsepPair R₁ R₂ Γ Δ := by
  simpa only [Bool.not_not] using h.symm

private theorem SignedInsepPair.insert_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (h : SignedInsepPair R₁ R₂ Γ Δ) {χ : L[[ℕ]].Sentenceω}
    (hrel : ∀ s, χ.relationsInSigned s ⊆ liftRel (R₁ s)) (hfin : χ.constantSupport.Finite)
    (hinsep : Theoryω.SignedInseparable (insert χ Γ) Δ (fun s ↦ liftRel (R₁ s ∩ R₂ s))
      (pairSupport (insert χ Γ) Δ)) :
    SignedInsepPair R₁ R₂ (insert χ Γ) Δ :=
  ⟨h.finite_left.insert χ, h.finite_right,
    fun _ hψ s ↦ hψ.elim (fun e ↦ e ▸ hrel s) (fun h' ↦ h.rel_left _ h' s), h.rel_right,
    fun _ hψ ↦ hψ.elim (fun e ↦ e ▸ hfin) (h.supp_left _), h.supp_right, hinsep⟩

private theorem SignedInsepPair.insert_left_of_entails
    {R₁ R₂ : Bool → Set (Σ n, L.Relations n)} {Γ Δ : L[[ℕ]].Theoryω}
    (h : SignedInsepPair R₁ R₂ Γ Δ) {χ : L[[ℕ]].Sentenceω}
    (hrel : ∀ s, χ.relationsInSigned s ⊆ liftRel (R₁ s))
    (hsupp : χ.constantSupport ⊆ pairSupport Γ Δ) (hent : Γ.Entails χ) :
    SignedInsepPair R₁ R₂ (insert χ Γ) Δ :=
  h.insert_left hrel (h.finite_pairSupport.subset hsupp)
    (pairSupport_insert_left_of_subset hsupp ▸ h.insep.insert_left_of_entails hent)

private theorem SignedInsepPair.not_bot_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ) (hbot : ⊥ ∈ Γ) : False :=
  (Theoryω.isSatisfiable_iff_not_entails_bot.1 hp.insep.isSatisfiable_left)
    (Theoryω.entails_of_mem hbot)

private theorem SignedInsepPair.not_contradiction_same
    {R₁ R₂ : Bool → Set (Σ n, L.Relations n)} {Γ Δ : L[[ℕ]].Theoryω}
    (hp : SignedInsepPair R₁ R₂ Γ Δ) {φ : L[[ℕ]].Sentenceω}
    (hφ : φ ∈ Γ) (hnφ : φ.not ∈ Γ) : False :=
  (Theoryω.isSatisfiable_iff_not_entails_bot.1 hp.insep.isSatisfiable_left)
    (Theoryω.entails_iff.2 fun _ _ _ hM ↦
      (SentenceInf.realize_not.1 (hM.realize_of_mem hnφ) (hM.realize_of_mem hφ)).elim)

private theorem SignedInsepPair.not_contradiction_cross
    {R₁ R₂ : Bool → Set (Σ n, L.Relations n)} {Γ Δ : L[[ℕ]].Theoryω}
    (hp : SignedInsepPair R₁ R₂ Γ Δ) {φ : L[[ℕ]].Sentenceω}
    (hφ : φ ∈ Γ) (hnφ : φ.not ∈ Δ) : False :=
  Theoryω.signedInseparable_iff.1 hp.insep φ
    (fun s ↦ liftRel_inter (R₁ s) (R₂ s) ▸ Set.subset_inter (hp.rel_left φ hφ s)
      (by simpa using hp.rel_right φ.not hnφ (!s)))
    (subset_pairSupport_left hφ) (Theoryω.entails_of_mem hφ) (Theoryω.entails_of_mem hnφ)

private theorem SignedInsepPair.imp_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ) {φ ψ : L[[ℕ]].Sentenceω}
    (himp : φ.imp ψ ∈ Γ) :
    SignedInsepPair R₁ R₂ (insert φ.not Γ) Δ ∨ SignedInsepPair R₁ R₂ (insert ψ Γ) Δ := by
  have hrel (s : Bool) :=
    Set.union_subset_iff.1 (relationsInSigned_imp s φ ψ ▸ hp.rel_left _ himp s)
  have hsupp :=
    Set.union_subset_iff.1 (constantSupport_imp φ ψ ▸ subset_pairSupport_left (Δ := Δ) himp)
  have hsupp₁ : φ.not.constantSupport ⊆ pairSupport Γ Δ := by simpa using hsupp.1
  exact (hp.insep.imp_left himp).imp
    (fun h ↦ hp.insert_left (fun s ↦ by simpa using (hrel s).1)
      (hp.finite_pairSupport.subset hsupp₁) (pairSupport_insert_left_of_subset hsupp₁ ▸ h))
    (fun h ↦ hp.insert_left (fun s ↦ (hrel s).2) (hp.finite_pairSupport.subset hsupp.2)
      (pairSupport_insert_left_of_subset hsupp.2 ▸ h))

private theorem SignedInsepPair.not_imp_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ) {φ ψ : L[[ℕ]].Sentenceω}
    (hnimp : (φ.imp ψ).not ∈ Γ) :
    SignedInsepPair R₁ R₂ (insert φ Γ) Δ ∧ SignedInsepPair R₁ R₂ (insert ψ.not Γ) Δ := by
  have hrel (s : Bool) : φ.relationsInSigned s ∪ ψ.relationsInSigned (!s) ⊆ liftRel (R₁ s) := by
    simpa using hp.rel_left _ hnimp s
  have hsupp : φ.constantSupport ∪ ψ.constantSupport ⊆ pairSupport Γ Δ := by
    simpa using subset_pairSupport_left (Δ := Δ) hnimp
  exact ⟨hp.insert_left_of_entails (fun s ↦ (Set.union_subset_iff.1 (hrel s)).1)
      (Set.union_subset_iff.1 hsupp).1
      (Theoryω.entails_iff.2 fun _ _ _ hM ↦ (hM.realize_of_not_imp_mem hnimp).1),
    hp.insert_left_of_entails (fun s ↦ by simpa using (Set.union_subset_iff.1 (hrel s)).2)
      (by simpa using (Set.union_subset_iff.1 hsupp).2)
      (Theoryω.entails_iff.2 fun _ _ _ hM ↦ (hM.realize_of_not_imp_mem hnimp).2)⟩

private theorem SignedInsepPair.iInf_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ) {φs : ℕ → L[[ℕ]].Sentenceω}
    (hiInf : BoundedFormulaInf.iInf φs ∈ Γ) (k : ℕ) :
    SignedInsepPair R₁ R₂ (insert (φs k) Γ) Δ :=
  hp.insert_left_of_entails
    (fun s ↦ (Set.subset_iUnion (fun i ↦ (φs i).relationsInSigned s) k).trans
      (by simpa using hp.rel_left _ hiInf s))
    ((Set.subset_iUnion (fun i ↦ (φs i).constantSupport) k).trans
      (by simpa using subset_pairSupport_left (Δ := Δ) hiInf))
    (Theoryω.entails_iff.2 fun _ _ _ hM ↦ SentenceInf.realize_iInf.1 (hM.realize_of_mem hiInf) k)

private theorem SignedInsepPair.not_iInf_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ) {φs : ℕ → L[[ℕ]].Sentenceω}
    (hniInf : (BoundedFormulaInf.iInf φs).not ∈ Γ) :
    ∃ k, SignedInsepPair R₁ R₂ (insert (φs k).not Γ) Δ := by
  obtain ⟨k, hk⟩ := hp.insep.not_iInf_left hniInf
  have hsupp : (φs k).not.constantSupport ⊆ pairSupport Γ Δ := by
    simpa using (Set.subset_iUnion (fun i ↦ (φs i).constantSupport) k).trans
      (by simpa using subset_pairSupport_left (Δ := Δ) hniInf)
  refine ⟨k, hp.insert_left (fun s ↦ ?_) (hp.finite_pairSupport.subset hsupp)
    (pairSupport_insert_left_of_subset hsupp ▸ hk)⟩
  simpa using (Set.subset_iUnion (fun i ↦ (φs i).relationsInSigned (!s)) k).trans
    (by simpa using hp.rel_left _ hniInf s)

private theorem SignedInsepPair.iSup_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ) {φs : ℕ → L[[ℕ]].Sentenceω}
    (hiSup : BoundedFormulaInf.iSup φs ∈ Γ) :
    ∃ k, SignedInsepPair R₁ R₂ (insert (φs k) Γ) Δ := by
  obtain ⟨k, hk⟩ := hp.insep.iSup_left hiSup
  have hsupp : (φs k).constantSupport ⊆ pairSupport Γ Δ :=
    (Set.subset_iUnion (fun i ↦ (φs i).constantSupport) k).trans
      (by simpa using subset_pairSupport_left (Δ := Δ) hiSup)
  exact ⟨k, hp.insert_left
    (fun s ↦ (Set.subset_iUnion (fun i ↦ (φs i).relationsInSigned s) k).trans
      (by simpa using hp.rel_left _ hiSup s))
    (hp.finite_pairSupport.subset hsupp) (pairSupport_insert_left_of_subset hsupp ▸ hk)⟩

private theorem SignedInsepPair.not_iSup_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ) {φs : ℕ → L[[ℕ]].Sentenceω}
    (hniSup : (BoundedFormulaInf.iSup φs).not ∈ Γ) (k : ℕ) :
    SignedInsepPair R₁ R₂ (insert (φs k).not Γ) Δ :=
  hp.insert_left_of_entails
    (fun s ↦ by
      simpa using (Set.subset_iUnion (fun i ↦ (φs i).relationsInSigned (!s)) k).trans
        (by simpa using hp.rel_left _ hniSup s))
    (by
      simpa using (Set.subset_iUnion (fun i ↦ (φs i).constantSupport) k).trans
        (by simpa using subset_pairSupport_left (Δ := Δ) hniSup))
    (Theoryω.entails_iff.2 fun _ _ _ hM ↦ hM.realize_of_not_iSup_mem hniSup k)

private theorem SignedInsepPair.all_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ) {φ : L[[ℕ]].BoundedFormulaω Empty 1}
    (hall : φ.all ∈ Γ) (c : ℕ) :
    SignedInsepPair R₁ R₂ (insert (φ.inst (L.con c).term) Γ) Δ := by
  have hsupp : (φ.inst (L.con c).term).constantSupport ⊆ pairSupport Γ Δ ∪ {c} :=
    (constantSupport_inst_subset φ (L.con c).term).trans
      (Set.union_subset_union (by simpa using subset_pairSupport_left (Δ := Δ) hall) (by simp))
  refine hp.insert_left (fun s ↦ by simpa using hp.rel_left φ.all hall s)
    ((hp.finite_pairSupport.union (Set.finite_singleton c)).subset hsupp) ?_
  refine ((signedInseparable_of_finite_extra (Set.finite_singleton c)
    (fun _ ↦ subset_pairSupport_left) hp.insep).insert_left_of_entails ?_).mono_budget
    (fun _ ↦ subset_rfl) (pairSupport_insert_left _ ▸ Set.union_subset Set.subset_union_left hsupp)
  exact Theoryω.entails_iff.2 fun _ _ _ hM ↦
    SentenceInf.realize_inst_of_realize_all (hM.realize_of_mem hall) _

private theorem SignedInsepPair.not_all_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ) {φ : L[[ℕ]].BoundedFormulaω Empty 1}
    (hnall : φ.all.not ∈ Γ) :
    ∃ c, SignedInsepPair R₁ R₂ (insert (φ.inst (L.con c).term).not Γ) Δ := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset hp.finite_pairSupport.toFinset
  have hcK : c ∉ pairSupport Γ Δ := fun h ↦ hc (hp.finite_pairSupport.mem_toFinset.2 h)
  have hφK : φ.constantSupport ⊆ pairSupport Γ Δ := by
    simpa using subset_pairSupport_left (Δ := Δ) hnall
  have hsupp : (φ.inst (L.con c).term).not.constantSupport ⊆ pairSupport Γ Δ ∪ {c} := by
    rw [constantSupport_not]
    exact (constantSupport_inst_subset φ (L.con c).term).trans
      (Set.union_subset_union hφK (by simp))
  refine ⟨c, hp.insert_left (fun s ↦ by simpa using hp.rel_left φ.all.not hnall s)
    ((hp.finite_pairSupport.union (Set.finite_singleton c)).subset hsupp) ?_⟩
  rw [Theoryω.signedInseparable_iff]
  intro θ hr hθsupp hΓθ hΔθ
  have hs' : θ.constantSupport ⊆ pairSupport Γ Δ ∪ {c} := hθsupp.trans <| by
    rw [pairSupport_insert_left]; exact Set.union_subset Set.subset_union_left hsupp
  obtain ⟨hΓ', hΔ'⟩ := Theoryω.entails_ex_abstractConst_separator
    (fun _ hχ h' ↦ hcK (subset_pairSupport_right hχ h')) hΓθ hΔθ
  apply Theoryω.signedInseparable_iff.1 hp.insep (abstractConst c θ).ex
    (fun s ↦ by simpa using hr s)
    (by rw [constantSupport_ex, constantSupport_abstractConst]
        exact fun d hd ↦ (hs' hd.1).resolve_right hd.2) ?_ hΔ'
  refine Theoryω.Entails.of_insert_inst (φ := φ.not)
    (fun _ hχ h' ↦ hcK (subset_pairSupport_left hχ h'))
    (fun h' ↦ hcK (hφK (by simpa using h'))) (by simp)
    (Theoryω.entails_of_mem hnall).ex_not_of_not_all ?_
  rwa [inst_def, substBounds_not, ← inst_def]

private theorem SignedInsepPair.eq_refl_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ) (t : L[[ℕ]].Term (Empty ⊕ Fin 0)) :
    SignedInsepPair R₁ R₂ (insert (equal t t) Γ) Δ :=
  hp.insert_left (fun _ ↦ by simp) (by simpa using t.finite_constantSupport) <|
    ((signedInseparable_of_finite_extra t.finite_constantSupport
      (fun _ ↦ subset_pairSupport_left) hp.insep).insert_left_of_entails
      (Theoryω.entails_iff.2 fun _ _ _ _ ↦ by simp)).mono_budget
      (fun _ ↦ subset_rfl) (by simp [pairSupport_insert_left])

private theorem SignedInsepPair.eq_subst_same {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ)
    {t t' : L[[ℕ]].Term (Empty ⊕ Fin 0)} {φ : L[[ℕ]].BoundedFormulaω Empty 1}
    (heq : equal t t' ∈ Γ) (hinst : φ.inst t ∈ Γ) :
    SignedInsepPair R₁ R₂ (insert (φ.inst t') Γ) Δ := by
  have htK :=
    Set.union_subset_iff.1 (constantSupport_equal t t' ▸ subset_pairSupport_left (Δ := Δ) heq)
  have hsupp : (φ.inst t').constantSupport ⊆ pairSupport Γ Δ :=
    (constantSupport_inst_subset φ t').trans (Set.union_subset
      ((constantSupport_subset_inst φ t).trans (subset_pairSupport_left (Δ := Δ) hinst)) htK.2)
  exact hp.insert_left_of_entails (fun s ↦ by simpa using hp.rel_left (φ.inst t) hinst s) hsupp
    (Theoryω.entails_iff.2 fun _ _ _ hM ↦
      SentenceInf.realize_inst_of_realize_equal (hM.realize_of_mem heq) (hM.realize_of_mem hinst))

private theorem SignedInsepPair.eq_subst_cross {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ)
    {t t' : L[[ℕ]].Term (Empty ⊕ Fin 0)} {φ : L[[ℕ]].BoundedFormulaω Empty 1}
    (heq : equal t t' ∈ Γ) (hinst : φ.inst t ∈ Δ) :
    SignedInsepPair R₁ R₂ Γ (insert (φ.inst t') Δ) := by
  have htK :=
    Set.union_subset_iff.1 (constantSupport_equal t t' ▸ subset_pairSupport_left (Δ := Δ) heq)
  have hsupp : (φ.inst t').constantSupport ⊆ pairSupport Γ Δ :=
    (constantSupport_inst_subset φ t').trans (Set.union_subset
      ((constantSupport_subset_inst φ t).trans (subset_pairSupport_right (Γ := Γ) hinst)) htK.2)
  refine .of_symm (hp.symm.insert_left (fun s ↦ by simpa using hp.rel_right (φ.inst t) hinst s)
    (hp.finite_pairSupport.subset hsupp) ?_)
  rw [pairSupport_comm, pairSupport_insert_right_of_subset hsupp]
  refine Theoryω.SignedInseparable.symm (R := fun s ↦ liftRel (R₂ s ∩ R₁ s))
    (Theoryω.signedInseparable_iff.2 fun θ hθrel hθsupp hΓθ hΔθ ↦ ?_)
  refine Theoryω.signedInseparable_iff.1 hp.insep (equal t t' ⊓ θ)
    (fun s ↦ by simpa [Set.inter_comm] using hθrel s) (by simp [htK.1, htK.2, hθsupp])
    (Theoryω.entails_iff.2 fun M _ _ hM ↦
      SentenceInf.realize_inf.2 ⟨hM.realize_of_mem heq, (Theoryω.entails_iff.1 hΓθ) M hM⟩)
    (Theoryω.entails_iff.2 fun M _ _ hM ↦ ?_)
  rw [SentenceInf.realize_not, SentenceInf.realize_inf, not_and]
  exact fun htM ↦ SentenceInf.realize_not.1 ((Theoryω.entails_iff.1 hΔθ) M
    (Theoryω.model_insert_iff.2
      ⟨SentenceInf.realize_inst_of_realize_equal htM (hM.realize_of_mem hinst), hM⟩))

private theorem SignedInsepPair.eq_name_left {R₁ R₂ : Bool → Set (Σ n, L.Relations n)}
    {Γ Δ : L[[ℕ]].Theoryω} (hp : SignedInsepPair R₁ R₂ Γ Δ) (t : L[[ℕ]].Term (Empty ⊕ Fin 0)) :
    ∃ c, SignedInsepPair R₁ R₂ (insert (equal (L.con c).term t) Γ) Δ := by
  classical
  have hKt := hp.finite_pairSupport.union t.finite_constantSupport
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset hKt.toFinset
  have hcKt : c ∉ pairSupport Γ Δ ∪ t.constantSupport := fun h ↦ hc (hKt.mem_toFinset.2 h)
  refine ⟨c, hp.insert_left (fun _ ↦ by simp)
    (by rw [constantSupport_equal, Term.constantSupport_con]
        exact (Set.finite_singleton c).union t.finite_constantSupport) ?_⟩
  rw [Theoryω.signedInseparable_iff]
  intro θ hr hθsupp hΓθ hΔθ
  have hs' : θ.constantSupport ⊆ (pairSupport Γ Δ ∪ t.constantSupport) ∪ {c} := hθsupp.trans <| by
    rw [pairSupport_insert_left, constantSupport_equal, Term.constantSupport_con]
    intro d hd; aesop
  obtain ⟨hΓ', hΔ'⟩ := Theoryω.entails_ex_abstractConst_separator
    (fun _ hχ h' ↦ hcKt (.inl (subset_pairSupport_right hχ h'))) hΓθ hΔθ
  apply Theoryω.signedInseparable_iff.1
    (signedInseparable_of_finite_extra t.finite_constantSupport
      (fun _ ↦ subset_pairSupport_left) hp.insep)
    (abstractConst c θ).ex (fun s ↦ by simpa using hr s)
    (by rw [constantSupport_ex, constantSupport_abstractConst]
        exact fun d hd ↦ (hs' hd.1).resolve_right hd.2) ?_ hΔ'
  let eqFormula : L[[ℕ]].BoundedFormulaω Empty 1 :=
    equal (Term.var (Sum.inr 0)) (t.relabel (Sum.map id Fin.castSucc))
  have hinst_eq : ∀ u : L[[ℕ]].Term (Empty ⊕ Fin 0), eqFormula.inst u = equal u t := by
    intro u
    rw [inst_def, substBounds_equal, Term.subst, Term.subst_relabel]
    refine congrArg (equal u) ?_
    convert Term.subst_var t using 2
    ext (e | j)
    · exact Empty.elim e
    · exact Fin.elim0 j
  refine Theoryω.Entails.of_insert_inst (φ := eqFormula)
    (fun _ hχ h' ↦ hcKt (.inl (subset_pairSupport_left hχ h')))
    (by rw [constantSupport_equal, Term.constantSupport_var, Set.empty_union,
          Term.mem_constantSupport, Term.functionsIn_relabel, ← Term.mem_constantSupport]
        exact fun h' ↦ hcKt (.inr h'))
    (by simp)
    (Theoryω.entails_iff.2 fun M _ _ _ ↦ by
      rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_ex]
      refine ⟨t.realize (Sum.elim Empty.elim default), ?_⟩
      have hself : SentenceInf.Realize (equal t t : L[[ℕ]].Sentenceω) M :=
        SentenceInf.realize_equal_self t
      rw [← hinst_eq t, SentenceInf.realize_def, realize_inst, ← Fin.snoc_zero] at hself
      exact hself)
    (by rwa [hinst_eq])

private def signedInsepConsistencyProperty (R₁ R₂ : Bool → Set (Σ n, L.Relations n)) :
    ConsistencyProperty L where
  sets := {s | ∃ Γ Δ, s = Γ ∪ Δ ∧ SignedInsepPair R₁ R₂ Γ Δ}
  no_falsum := by rintro _ ⟨_, _, rfl, hp⟩ h; exact h.elim hp.not_bot_left hp.symm.not_bot_left
  no_contradiction := by
    rintro _ ⟨_, _, rfl, hp⟩ _ (hφ | hφ) (hnφ | hnφ)
    · exact hp.not_contradiction_same hφ hnφ
    · exact hp.not_contradiction_cross hφ hnφ
    · exact hp.symm.not_contradiction_cross hφ hnφ
    · exact hp.symm.not_contradiction_same hφ hnφ
  imp := by
    rintro _ ⟨_, _, rfl, hp⟩ _ _ (h | h)
    · exact (hp.imp_left h).imp (⟨_, _, Set.insert_union.symm, ·⟩)
        (⟨_, _, Set.insert_union.symm, ·⟩)
    · exact (hp.symm.imp_left h).imp (fun h' ↦ ⟨_, _, Set.union_insert.symm, .of_symm h'⟩)
        (fun h' ↦ ⟨_, _, Set.union_insert.symm, .of_symm h'⟩)
  not_imp := by
    rintro _ ⟨_, _, rfl, hp⟩ _ _ (h | h)
    · exact (hp.not_imp_left h).imp (⟨_, _, Set.insert_union.symm, ·⟩)
        (⟨_, _, Set.insert_union.symm, ·⟩)
    · exact (hp.symm.not_imp_left h).imp (fun h' ↦ ⟨_, _, Set.union_insert.symm, .of_symm h'⟩)
        (fun h' ↦ ⟨_, _, Set.union_insert.symm, .of_symm h'⟩)
  iInf := by
    rintro _ ⟨_, _, rfl, hp⟩ _ (h | h) k
    · exact ⟨_, _, Set.insert_union.symm, hp.iInf_left h k⟩
    · exact ⟨_, _, Set.union_insert.symm, .of_symm (hp.symm.iInf_left h k)⟩
  not_iInf := by
    rintro _ ⟨_, _, rfl, hp⟩ _ (h | h)
    · exact (hp.not_iInf_left h).imp fun _ hk ↦ ⟨_, _, Set.insert_union.symm, hk⟩
    · exact (hp.symm.not_iInf_left h).imp fun _ hk ↦ ⟨_, _, Set.union_insert.symm, .of_symm hk⟩
  iSup := by
    rintro _ ⟨_, _, rfl, hp⟩ _ (h | h)
    · exact (hp.iSup_left h).imp fun _ hk ↦ ⟨_, _, Set.insert_union.symm, hk⟩
    · exact (hp.symm.iSup_left h).imp fun _ hk ↦ ⟨_, _, Set.union_insert.symm, .of_symm hk⟩
  not_iSup := by
    rintro _ ⟨_, _, rfl, hp⟩ _ (h | h) k
    · exact ⟨_, _, Set.insert_union.symm, hp.not_iSup_left h k⟩
    · exact ⟨_, _, Set.union_insert.symm, .of_symm (hp.symm.not_iSup_left h k)⟩
  all := by
    rintro _ ⟨_, _, rfl, hp⟩ _ (h | h) c
    · exact ⟨_, _, Set.insert_union.symm, hp.all_left h c⟩
    · exact ⟨_, _, Set.union_insert.symm, .of_symm (hp.symm.all_left h c)⟩
  not_all := by
    rintro _ ⟨_, _, rfl, hp⟩ _ (h | h)
    · exact (hp.not_all_left h).imp fun _ hc ↦ ⟨_, _, Set.insert_union.symm, hc⟩
    · exact (hp.symm.not_all_left h).imp fun _ hc ↦ ⟨_, _, Set.union_insert.symm, .of_symm hc⟩
  eq_refl := by rintro _ ⟨_, _, rfl, hp⟩ t; exact ⟨_, _, Set.insert_union.symm, hp.eq_refl_left t⟩
  eq_subst := by
    rintro _ ⟨_, _, rfl, hp⟩ _ _ _ _ (heq | heq) (hinst | hinst)
    · exact ⟨_, _, Set.insert_union.symm, hp.eq_subst_same heq hinst⟩
    · exact ⟨_, _, Set.union_insert.symm, hp.eq_subst_cross heq hinst⟩
    · exact ⟨_, _, Set.insert_union.symm, .of_symm (hp.symm.eq_subst_cross heq hinst)⟩
    · exact ⟨_, _, Set.union_insert.symm, .of_symm (hp.symm.eq_subst_same heq hinst)⟩
  eq_name := by
    rintro _ ⟨_, _, rfl, hp⟩ t
    exact (hp.eq_name_left t).imp fun _ hc ↦ ⟨_, _, Set.insert_union.symm, hc⟩

end Engine

/-! ### Lyndon interpolation for $L_{\omega_1\omega}$ -/

section Lyndon

variable {L : Language.{u, v}}

private theorem lyndon_interpolation_relational_of_countable [L.IsRelational]
    [Countable (Σ n, L.Relations n)] (φ ψ : L.Sentenceω) (h : φ.Entails ψ) :
    ∃ θ : L.Sentenceω,
      (∀ s, θ.relationsInSigned s ⊆ φ.relationsInSigned s ∩ ψ.relationsInSigned s) ∧
      φ.Entails θ ∧ θ.Entails ψ := by
  have : IsEmpty (Σ n, L.Functions n) := ⟨fun s ↦ isEmptyElim s.2⟩
  by_contra hno
  let g := L.lhomWithConstants ℕ
  let φ' : L[[ℕ]].Sentenceω := g.onBoundedFormulaInf φ
  let ψ' : L[[ℕ]].Sentenceω := g.onBoundedFormulaInf ψ
  have hs : ({φ'} : L[[ℕ]].Theoryω) ∪ {ψ'.not} ∈
      (signedInsepConsistencyProperty (fun s ↦ φ.relationsInSigned s)
        (fun s ↦ ψ.relationsInSigned s)).sets := by
    refine ⟨{φ'}, {ψ'.not}, rfl, Set.finite_singleton _, Set.finite_singleton _,
      fun _ hχ s ↦ by rw [Set.mem_singleton_iff.1 hχ, LHom.relationsInSigned_onBoundedFormulaInf],
      fun _ hχ s ↦ by
        rw [Set.mem_singleton_iff.1 hχ, relationsInSigned_not,
          LHom.relationsInSigned_onBoundedFormulaInf],
      fun _ hχ ↦ by rw [Set.mem_singleton_iff.1 hχ]; simp [φ', g],
      fun _ hχ ↦ by rw [Set.mem_singleton_iff.1 hχ]; simp [ψ', g], ?_⟩
    rw [Theoryω.signedInseparable_iff]
    intro θ' hθ'rel hθ'supp hφ'θ' hψ'θ'
    have hK : pairSupport ({φ'} : L[[ℕ]].Theoryω) {ψ'.not} = ∅ := by simp [pairSupport, φ', ψ', g]
    obtain ⟨θ, rfl⟩ := constantSupport_eq_empty_iff.1 (Set.subset_empty_iff.1 (hK ▸ hθ'supp))
    refine hno ⟨θ, fun s ⟨n, r⟩ hr ↦ ?_,
      (Sentenceω.entails_onBoundedFormulaInf_iff (L.lhomWithConstants_injective ℕ)).1
        (Sentenceω.entails_def.2 hφ'θ'), ?_⟩
    · have hsub := hθ'rel s
      rw [LHom.relationsInSigned_onBoundedFormulaInf] at hsub
      obtain ⟨⟨m, r₀⟩, hr₀, hm⟩ := hsub ⟨⟨n, r⟩, hr, rfl⟩
      obtain ⟨rfl, heq⟩ := Sigma.mk.inj_iff.1 hm
      obtain rfl := (L.lhomWithConstants_injective ℕ).onRelation (eq_of_heq heq)
      exact hr₀
    · have hnot : Sentenceω.Entails ψ.not θ.not :=
        (Sentenceω.entails_onBoundedFormulaInf_iff (L.lhomWithConstants_injective ℕ)).1
          (by simpa [ψ', g] using Sentenceω.entails_def.2 hψ'θ')
      exact Sentenceω.entails_iff.2 fun M _ _ hθM ↦ by_contra fun hψM ↦
        SentenceInf.realize_not.1 (hnot.realize M (SentenceInf.realize_not.2 hψM)) hθM
  obtain ⟨M, _, _, _, hM, _⟩ :=
    (signedInsepConsistencyProperty (fun s ↦ φ.relationsInSigned s)
      (fun s ↦ ψ.relationsInSigned s)).model_existence.{u, v, max u v}
      hs ((Set.countable_singleton _).union (Set.countable_singleton _))
  let : L.Structure M := g.reduct M
  exact SentenceInf.realize_not.1 (hM.realize_of_mem (.inr (Set.mem_singleton _)))
    ((LHom.realize_sentenceInf_onBoundedFormulaInf g ψ).2
      (h.realize M ((LHom.realize_sentenceInf_onBoundedFormulaInf g φ).1
        (hM.realize_of_mem (.inl (Set.mem_singleton _))))))

/-- **Relational Lyndon interpolation for $L_{\omega_1\omega}$.** Over any relational language `L`
(of arbitrary cardinality and in arbitrary universes), if `φ.Entails ψ` for `φ ψ : L.Sentenceω`,
there exists an interpolant `θ : L.Sentenceω` such that at each polarity `s : Bool` its signed
relation occurrences lie in `φ.relationsInSigned s ∩ ψ.relationsInSigned s`, `φ.Entails θ`, and
`θ.Entails ψ`. -/
theorem lyndon_interpolation_relational_interpolation [L.IsRelational] (φ ψ : L.Sentenceω)
    (h : φ.Entails ψ) :
    ∃ θ : L.Sentenceω,
      (∀ s, θ.relationsInSigned s ⊆ φ.relationsInSigned s ∩ ψ.relationsInSigned s) ∧
      φ.Entails θ ∧ θ.Entails ψ := by
  let F : Set (Σ n, L.Functions n) := ∅
  let R : Set (Σ n, L.Relations n) := φ.relationsIn ∪ ψ.relationsIn
  have : Countable R := (φ.relationsIn_countable.union ψ.relationsIn_countable).to_subtype
  have hFφ : φ.functionsIn ⊆ F := fun s _ ↦ isEmptyElim s.2
  have hFψ : ψ.functionsIn ⊆ F := fun s _ ↦ isEmptyElim s.2
  let φ₀ : (symbSublang F R).Sentenceω := φ.restrictSymbols hFφ Set.subset_union_left
  let ψ₀ : (symbSublang F R).Sentenceω := ψ.restrictSymbols hFψ Set.subset_union_right
  have hφ₀ : (symbSublangIncl F R).onBoundedFormulaInf φ₀ = φ :=
    onBoundedFormulaInf_restrictSymbols φ hFφ Set.subset_union_left
  have hψ₀ : (symbSublangIncl F R).onBoundedFormulaInf ψ₀ = ψ :=
    onBoundedFormulaInf_restrictSymbols ψ hFψ Set.subset_union_right
  obtain ⟨θ₀, hrel₀, hφθ₀, hθψ₀⟩ := lyndon_interpolation_relational_of_countable φ₀ ψ₀
    ((Sentenceω.entails_onBoundedFormulaInf_iff (symbSublangIncl_injective F R)).1
      (by rwa [hφ₀, hψ₀]))
  refine ⟨(symbSublangIncl F R).onBoundedFormulaInf θ₀, fun s ↦ ?_,
    hφ₀ ▸ hφθ₀.onBoundedFormulaInf (symbSublangIncl F R),
    hψ₀ ▸ hθψ₀.onBoundedFormulaInf (symbSublangIncl F R)⟩
  rw [LHom.relationsInSigned_onBoundedFormulaInf]
  refine ((Set.image_mono (hrel₀ s)).trans (Set.image_inter_subset _ _ _)).trans ?_
  rw [← LHom.relationsInSigned_onBoundedFormulaInf, ← LHom.relationsInSigned_onBoundedFormulaInf,
    hφ₀, hψ₀]

/-- **Lyndon interpolation for $L_{\omega_1\omega}$.** Over any first-order language `L` (of
arbitrary cardinality, with function and relation symbols, in arbitrary universes), if
`φ.Entails ψ` for `φ ψ : L.Sentenceω`, there exists an interpolant `θ : L.Sentenceω` whose
occurring function symbols lie in `φ.functionsIn ∩ ψ.functionsIn` and whose signed relation
occurrences at each polarity `s : Bool` lie in `φ.relationsInSigned s ∩ ψ.relationsInSigned s`,
with `φ.Entails θ` and `θ.Entails ψ`. -/
theorem lyndon_interpolation_interpolation (φ ψ : L.Sentenceω) (h : φ.Entails ψ) :
    ∃ θ : L.Sentenceω, θ.functionsIn ⊆ φ.functionsIn ∩ ψ.functionsIn ∧
      (∀ s, θ.relationsInSigned s ⊆ φ.relationsInSigned s ∩ ψ.relationsInSigned s) ∧
      φ.Entails θ ∧ θ.Entails ψ := by
  have hFφ : (graphAxioms φ.functionsIn).Countable := φ.functionsIn_countable.graphAxioms
  have hFψ : (graphAxioms ψ.functionsIn).Countable := ψ.functionsIn_countable.graphAxioms
  have hgt : Sentenceω.Entails
      ((graphAxioms φ.functionsIn).conjunction hFφ ⊓ φ.relationalize)
      (((graphAxioms ψ.functionsIn).conjunction hFψ).imp ψ.relationalize) := by
    refine Sentenceω.entails_iff.2 fun N _ _ hN ↦ SentenceInf.realize_imp.2 fun hAψ ↦ ?_
    obtain ⟨hAφ, hφN⟩ := SentenceInf.realize_inf.1 hN
    have hgt₀ := Sentenceω.entails_iff.1 (Sentenceω.entails_iff_graphTranslation.1 h) N
    rw [SentenceInf.realize_inf, SentenceInf.realize_imp] at hgt₀
    exact hgt₀ ⟨realize_graphAxiomsSentence _ _ |>.2 fun f hf ↦
        (model_graphAxioms_iff.1 ((Theoryω.realize_conjunction_iff hFφ).1 hAφ)) ⟨_, f⟩ hf, hφN⟩
      (realize_graphAxiomsSentence _ _ |>.2 fun f hf ↦
        (model_graphAxioms_iff.1 ((Theoryω.realize_conjunction_iff hFψ).1 hAψ)) ⟨_, f⟩ hf)
  obtain ⟨θ, hrel, hφθ, hθψ⟩ := lyndon_interpolation_relational_interpolation _ _ hgt
  have hsym (s : Bool) : θ.relationsInSigned s ⊆
      relSym (φ.functionsIn ∩ ψ.functionsIn) (φ.relationsInSigned s ∩ ψ.relationsInSigned s) := by
    rw [← relSym_inter]
    refine (hrel s).trans ?_
    rw [relationsInSigned_conjunction_graphAxioms_inf_relationalize s hFφ φ subset_rfl,
      relationsInSigned_conjunction_graphAxioms_imp_relationalize s hFψ ψ subset_rfl]
  refine ⟨θ.backTranslate, ?_, fun s ↦ ?_, ?_, ?_⟩
  · rw [functionsIn_backTranslate, ← relationsInSigned_union_not true θ]
    have hunion : θ.relationsInSigned true ∪ θ.relationsInSigned false ⊆
        relSym (φ.functionsIn ∩ ψ.functionsIn)
          ((φ.relationsInSigned true ∩ ψ.relationsInSigned true) ∪
            (φ.relationsInSigned false ∩ ψ.relationsInSigned false)) := by
      rw [← Set.union_self (φ.functionsIn ∩ ψ.functionsIn), relSym_union]
      exact Set.union_subset_union (hsym true) (hsym false)
    simpa only [Bool.not_true, preimage_graphRelSym_relSym] using
      Set.preimage_mono (f := graphRelSym) hunion
  · rw [relationsInSigned_backTranslate]
    simpa only [preimage_baseRelSym_relSym] using Set.preimage_mono (f := baseRelSym) (hsym s)
  · refine Sentenceω.entails_iff.2 fun M _ _ hφM ↦ ?_
    let := graphExpansion L M
    simpa only [SentenceInf.realize_def, FormulaInf.realize_def, realize_backTranslate] using
      Sentenceω.entails_iff.1 hφθ M (SentenceInf.realize_inf.2
        ⟨(Theoryω.realize_conjunction_iff hFφ).2 (model_graphAxioms_graphExpansion L M _), by
          simpa only [SentenceInf.realize_def, FormulaInf.realize_def, realize_relationalize]
            using hφM⟩)
  · refine Sentenceω.entails_iff.2 fun M _ _ hθM ↦ ?_
    let := graphExpansion L M
    have hM := SentenceInf.realize_imp.1 (Sentenceω.entails_iff.1 hθψ M <| by
      simpa only [SentenceInf.realize_def, FormulaInf.realize_def, realize_backTranslate]
        using hθM)
      ((Theoryω.realize_conjunction_iff hFψ).2 (model_graphAxioms_graphExpansion L M _))
    simpa only [SentenceInf.realize_def, FormulaInf.realize_def, realize_relationalize] using hM

/-- **Countable-theory Lyndon interpolation for $L_{\omega_1\omega}$.** If a countable theory
`T : L.Theoryω` entails `ψ : L.Sentenceω`, there exists an interpolant `θ : L.Sentenceω` whose
occurring function symbols lie in `(⋃ φ ∈ T, φ.functionsIn) ∩ ψ.functionsIn` and whose signed
relation occurrences at each polarity `s : Bool` lie in
`(⋃ φ ∈ T, φ.relationsInSigned s) ∩ ψ.relationsInSigned s`, with `T.Entails θ` and
`θ.Entails ψ`. -/
theorem Theoryω.lyndon_interpolation_interpolation {T : L.Theoryω} (hT : T.Countable)
    (ψ : L.Sentenceω) (h : T.Entails ψ) :
    ∃ θ : L.Sentenceω, θ.functionsIn ⊆ (⋃ φ ∈ T, φ.functionsIn) ∩ ψ.functionsIn ∧
      (∀ s, θ.relationsInSigned s ⊆ (⋃ φ ∈ T, φ.relationsInSigned s) ∩ ψ.relationsInSigned s) ∧
      T.Entails θ ∧ θ.Entails ψ := by
  obtain ⟨θ, hfun, hrel, hTθ, hθψ⟩ :=
    PaperLib.FirstOrder.Language.lyndon_interpolation_interpolation (T.conjunction hT) ψ
      ((Theoryω.entails_iff_conjunction_entails hT).1 h)
  refine ⟨θ, hfun.trans (Set.inter_subset_inter_left _ ?_),
    fun s ↦ (hrel s).trans (Set.inter_subset_inter_left _ (by simp)),
    (Theoryω.entails_iff_conjunction_entails hT).2 hTθ, hθψ⟩
  rw [Theoryω.conjunction_def, functionsIn_iInfAlong]
  exact Set.iUnion_subset fun φ ↦ Set.subset_biUnion_of_mem φ.2

end Lyndon

end PaperLib.FirstOrder.Language
