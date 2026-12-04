/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Awareness.HMSCalculus
import Mathlib.Order.Zorn

/-!
# Completeness of $\Lambda_{\mathrm{HMS}}$ Over HMS Spaces and FH Awareness Structures

This module establishes the strong and weak completeness theorems for the Heifetz–Meier–Schipper
(HMS) deductive calculus $\Lambda_{\mathrm{HMS}}$ over the explicit-knowledge awareness language
$\mathcal{L}$ (`EpistemicAwareness.AwarenessFormula`) under standard Lean axioms, together with
the Halpern–Rêgo translation functor from HMS spaces to partitional, propositionally determined
Fagin–Halpern (FH) awareness structures:

- **Sub-language maximally consistent sets (`EpistemicAwareness.HMSSubMCS`,
  `EpistemicAwareness.HMSMCS`)**: maximally consistent sets of $\mathcal{L}$-formulas restricted
  to a sub-vocabulary `X : Set At`, with deductive closure, negation completeness, conjunction
  closure, Zorn's Lemma Lindenbaum extensions, and surjective functorial projections.
- **Canonical HMS frame and space (`EpistemicAwareness.canonicalHMSFrame`,
  `EpistemicAwareness.canonicalHMSSpace`)**: indexed over `Set At` by `HMSSubMCS Ag At`,
  verifying Confinement, Generalized Reflexivity, Stationarity, Projections Preserve Ignorance,
  and Projections Preserve Knowledge (`conf`, `gref`, `stat`, `ppi`, `ppk`), exact defined-atom
  identification, the canonical Truth Lemma, and strong and weak completeness of
  $\Lambda_{\mathrm{HMS}}$ over HMS spaces.
- **Halpern–Rêgo functor and FH completeness (`EpistemicAwareness.HMSSpace.HRWorld`,
  `EpistemicAwareness.HMSSpace.toPartitionalFH`)**: embeds any HMS space `M` into a partitional,
  propositionally determined FH awareness structure preserving satisfaction of all defined-atom
  formulas, yielding strong and weak completeness of $\Lambda_{\mathrm{HMS}}$ over partitional
  propositionally determined FH structures.

## Main definitions

- `EpistemicAwareness.HMSSubMCS`, `EpistemicAwareness.HMSMCS`,
  `EpistemicAwareness.hmsSubMCSProj`, `EpistemicAwareness.hmsSubMCSAwareAtoms`
- `EpistemicAwareness.canonicalHMSFrame`, `EpistemicAwareness.canonicalHMSSpace`
- `EpistemicAwareness.HMSSpace.HRWorld`, `EpistemicAwareness.HMSSpace.hrWorldOfState`,
  `EpistemicAwareness.HMSSpace.toPartitionalFH`

## Main results

- `EpistemicAwareness.HMSSubMCS.mem_of_provable`,
  `EpistemicAwareness.HMSSubMCS.mem_of_theorem`,
  `EpistemicAwareness.HMSSubMCS.neg_mem_iff`, `EpistemicAwareness.HMSSubMCS.top_mem`,
  `EpistemicAwareness.HMSSubMCS.and_mem_iff`,
  `EpistemicAwareness.HMSSubMCS.conjList_mem_iff_forall`
- `EpistemicAwareness.exists_hmsSubMCS_of_consistent`,
  `EpistemicAwareness.exists_hmsMCS_of_consistent`,
  `EpistemicAwareness.instNonemptyHMSSubMCS`, `EpistemicAwareness.hmsSubMCSProj_self`,
  `EpistemicAwareness.hmsSubMCSProj_comp`, `EpistemicAwareness.hmsSubMCSProj_surj`,
  `EpistemicAwareness.hmsSubMCSAwareAtoms_subset`,
  `EpistemicAwareness.aware_mem_iff_atoms_subset_hmsSubMCSAwareAtoms`,
  `EpistemicAwareness.hmsSubMCSAwareAtoms_proj`
- `EpistemicAwareness.canonicalHMSSpace_definedAtoms`,
  `EpistemicAwareness.canonicalHMSSpace_models_iff`,
  `EpistemicAwareness.hmsProvable_complete_hms_strong`,
  `EpistemicAwareness.HMSTheorem.complete_hms_weak`
- `EpistemicAwareness.HMSSpace.toPartitionalFH_isEquiv`,
  `EpistemicAwareness.HMSSpace.toPartitionalFH_isPropGenerated`,
  `EpistemicAwareness.HMSSpace.toPartitionalFH_knowsAwareness`,
  `EpistemicAwareness.HMSSpace.toPartitionalFH_isPropDetermined`,
  `EpistemicAwareness.HMSSpace.toPartitionalFH_models_iff`,
  `EpistemicAwareness.hmsProvable_complete_fh_strong`,
  `EpistemicAwareness.HMSTheorem.complete_fh_weak`

## References

- Aviad Heifetz, Martin Meier, and Burkhard C. Schipper (2007/2008),
  *A canonical model for interactive unawareness*, Games and Economic Behavior,
  doi:10.1016/j.geb.2007.07.003.
- Joseph Y. Halpern and Leandro C. Rêgo (2005/2008),
  *Interactive Unawareness Revisited*, Games and Economic Behavior / arXiv:cs/0509058,
  doi:10.48550/arxiv.cs/0509058.
-/

public section

namespace EpistemicAwareness

universe u v s w

open AwarenessFormula

/-! ### Private Tautology and List Helpers -/

section PrivateHelpers

private lemma hms_taut {Ag : Type u} {At : Type v} {φ : AwarenessFormula Ag At}
    (h : ∀ (vA : At → Bool) (vK : Ag → AwarenessFormula Ag At → Bool),
      φ.propEval vA vK = true) :
    HMSTheorem φ :=
  HMSTheorem.taut ((isTautology_def φ).mpr h)

private lemma hmsPropEval_bot {Ag : Type u} {At : Type v} (vA : At → Bool)
    (vK : Ag → AwarenessFormula Ag At → Bool) :
    (bot : AwarenessFormula Ag At).propEval vA vK = false := by
  rw [bot_def, propEval_neg, propEval_top]
  rfl

private lemma hmsPropEval_or {Ag : Type u} {At : Type v} (vA : At → Bool)
    (vK : Ag → AwarenessFormula Ag At → Bool) (φ ψ : AwarenessFormula Ag At) :
    (φ.or ψ).propEval vA vK = (φ.propEval vA vK || ψ.propEval vA vK) := by
  rw [or_def, propEval_neg, propEval_and, propEval_neg, propEval_neg]
  cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl

private lemma hmsPropEval_imp {Ag : Type u} {At : Type v} (vA : At → Bool)
    (vK : Ag → AwarenessFormula Ag At → Bool) (φ ψ : AwarenessFormula Ag At) :
    (φ.imp ψ).propEval vA vK = (!(φ.propEval vA vK) || ψ.propEval vA vK) := by
  rw [imp_def, propEval_neg, propEval_and, propEval_neg]
  cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl

private lemma hmsPropEval_iff {Ag : Type u} {At : Type v} (vA : At → Bool)
    (vK : Ag → AwarenessFormula Ag At → Bool) (φ ψ : AwarenessFormula Ag At) :
    (φ.iff ψ).propEval vA vK = (φ.propEval vA vK == ψ.propEval vA vK) := by
  rw [AwarenessFormula.iff_def, propEval_and, hmsPropEval_imp, hmsPropEval_imp]
  cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl

private lemma hms_imp_trans {Ag : Type u} {At : Type v} {φ ψ χ : AwarenessFormula Ag At}
    (h₁ : HMSTheorem (φ.imp ψ)) (h₂ : HMSTheorem (ψ.imp χ)) : HMSTheorem (φ.imp χ) := by
  have ht : HMSTheorem ((ψ.imp χ).imp ((φ.imp ψ).imp (φ.imp χ))) :=
    hms_taut fun vA vK ↦ by
      simp only [hmsPropEval_imp]
      cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> cases χ.propEval vA vK <;> rfl
  exact HMSTheorem.mp (HMSTheorem.mp ht h₂) h₁

private lemma hms_iff_mp {Ag : Type u} {At : Type v} {φ ψ : AwarenessFormula Ag At}
    (h : HMSTheorem (φ.iff ψ)) : HMSTheorem (φ.imp ψ) :=
  HMSTheorem.mp (hms_taut fun vA vK ↦ by
    simp only [hmsPropEval_imp, hmsPropEval_iff]
    cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl) h

private lemma hms_iff_mpr {Ag : Type u} {At : Type v} {φ ψ : AwarenessFormula Ag At}
    (h : HMSTheorem (φ.iff ψ)) : HMSTheorem (ψ.imp φ) :=
  HMSTheorem.mp (hms_taut fun vA vK ↦ by
    simp only [hmsPropEval_imp, hmsPropEval_iff]
    cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl) h

private lemma hms_iff_intro {Ag : Type u} {At : Type v} {φ ψ : AwarenessFormula Ag At}
    (h₁ : HMSTheorem (φ.imp ψ)) (h₂ : HMSTheorem (ψ.imp φ)) : HMSTheorem (φ.iff ψ) := by
  have ht : HMSTheorem ((φ.imp ψ).imp ((ψ.imp φ).imp (φ.iff ψ))) :=
    hms_taut fun vA vK ↦ by
      simp only [hmsPropEval_imp, hmsPropEval_iff]
      cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl
  exact HMSTheorem.mp (HMSTheorem.mp ht h₁) h₂

private lemma hms_iff_trans {Ag : Type u} {At : Type v} {φ ψ χ : AwarenessFormula Ag At}
    (h₁ : HMSTheorem (φ.iff ψ)) (h₂ : HMSTheorem (ψ.iff χ)) : HMSTheorem (φ.iff χ) :=
  hms_iff_intro (hms_imp_trans (hms_iff_mp h₁) (hms_iff_mp h₂))
    (hms_imp_trans (hms_iff_mpr h₂) (hms_iff_mpr h₁))

private lemma hms_and_congr {Ag : Type u} {At : Type v} {φ₁ φ₂ ψ₁ ψ₂ : AwarenessFormula Ag At}
    (h₁ : HMSTheorem (φ₁.iff φ₂)) (h₂ : HMSTheorem (ψ₁.iff ψ₂)) :
    HMSTheorem ((φ₁.and ψ₁).iff (φ₂.and ψ₂)) := by
  have ht : HMSTheorem ((φ₁.iff φ₂).imp ((ψ₁.iff ψ₂).imp ((φ₁.and ψ₁).iff (φ₂.and ψ₂)))) :=
    hms_taut fun vA vK ↦ by
      simp only [hmsPropEval_imp, hmsPropEval_iff, propEval_and]
      cases φ₁.propEval vA vK <;> cases φ₂.propEval vA vK <;>
        cases ψ₁.propEval vA vK <;> cases ψ₂.propEval vA vK <;> rfl
  exact HMSTheorem.mp (HMSTheorem.mp ht h₁) h₂

private lemma hms_conjList_append {Ag : Type u} {At : Type v}
    (Δ₁ Δ₂ : List (AwarenessFormula Ag At)) :
    HMSTheorem ((conjList (Δ₁ ++ Δ₂)).iff ((conjList Δ₁).and (conjList Δ₂))) := by
  induction Δ₁ with
  | nil =>
      exact hms_taut fun vA vK ↦ by
        simp only [List.nil_append, conjList_nil, hmsPropEval_iff, propEval_and, propEval_top]
        cases (conjList Δ₂).propEval vA vK <;> rfl
  | cons ψ rest ih =>
      simp only [List.cons_append, conjList_cons]
      have hcongr := hms_and_congr
        (hms_taut fun vA vK ↦ by simp only [hmsPropEval_iff]; cases ψ.propEval vA vK <;> rfl)
        ih
      have hassoc : HMSTheorem
          ((ψ.and ((conjList rest).and (conjList Δ₂))).iff
            ((ψ.and (conjList rest)).and (conjList Δ₂))) :=
        hms_taut fun vA vK ↦ by
          simp only [hmsPropEval_iff, propEval_and]
          cases ψ.propEval vA vK <;> cases (conjList rest).propEval vA vK <;>
            cases (conjList Δ₂).propEval vA vK <;> rfl
      exact hms_iff_trans hcongr hassoc

private lemma exists_hms_mem_chain_of_list {α : Type*} (c : Set (Set α))
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (Δ : List α) (hΔ : ∀ x ∈ Δ, x ∈ ⋃₀ c) :
    ∃ s ∈ c, ∀ x ∈ Δ, x ∈ s := by
  induction Δ with
  | nil =>
      obtain ⟨s, hs⟩ := hne
      exact ⟨s, hs, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons x rest ih =>
      obtain ⟨s₁, hs₁, hx⟩ := hΔ x (List.mem_cons_self ..)
      obtain ⟨s₂, hs₂, hrest⟩ := ih fun y hy ↦ hΔ y (List.mem_cons_of_mem _ hy)
      rcases hc.total hs₁ hs₂ with h12 | h21
      · exact ⟨s₂, hs₂, fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ h12 hx) (hrest y)⟩
      · exact ⟨s₁, hs₁, fun y hy ↦
          (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hx) (fun h ↦ h21 (hrest y h))⟩

private lemma split_hmsList_union {Ag : Type u} {At : Type v}
    (A B : Set (AwarenessFormula Ag At)) (L : List (AwarenessFormula Ag At))
    (hL : ∀ χ ∈ L, χ ∈ A ∪ B) :
    ∃ L₁ L₂ : List (AwarenessFormula Ag At),
      (∀ χ ∈ L₁, χ ∈ A) ∧ (∀ χ ∈ L₂, χ ∈ B) ∧
      HMSTheorem (((conjList L₁).and (conjList L₂)).imp (conjList L)) := by
  induction L with
  | nil =>
      refine ⟨[], [], fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
      exact hms_taut fun _ _ ↦ by
        simp only [conjList_nil, hmsPropEval_imp, propEval_and, propEval_top]
        rfl
  | cons χ rest ih =>
      obtain ⟨L₁, L₂, hL₁, hL₂, hd⟩ := ih fun η hη ↦ hL η (List.mem_cons_of_mem _ hη)
      rcases hL χ (List.mem_cons_self ..) with hχA | hχB
      · refine ⟨χ :: L₁, L₂, fun η hη ↦ (List.mem_cons.mp hη).elim (fun h ↦ h ▸ hχA) (hL₁ η),
          hL₂, ?_⟩
        exact HMSTheorem.mp (hms_taut fun vA vK ↦ by
          simp only [conjList_cons, hmsPropEval_imp, propEval_and]
          cases χ.propEval vA vK <;> cases (conjList L₁).propEval vA vK <;>
            cases (conjList L₂).propEval vA vK <;>
            cases (conjList rest).propEval vA vK <;> rfl) hd
      · refine ⟨L₁, χ :: L₂, hL₁,
          fun η hη ↦ (List.mem_cons.mp hη).elim (fun h ↦ h ▸ hχB) (hL₂ η), ?_⟩
        exact HMSTheorem.mp (hms_taut fun vA vK ↦ by
          simp only [conjList_cons, hmsPropEval_imp, propEval_and]
          cases χ.propEval vA vK <;> cases (conjList L₁).propEval vA vK <;>
            cases (conjList L₂).propEval vA vK <;>
            cases (conjList rest).propEval vA vK <;> rfl) hd

private lemma hmsConsistent_singleton_neg_of_not_theorem {Ag : Type u} {At : Type v}
    {φ : AwarenessFormula Ag At} (hnot : ¬ HMSTheorem φ) :
    HMSConsistent ({φ.neg} : Set (AwarenessFormula Ag At)) := by
  rw [hmsConsistent_def]
  intro hbot
  have hbot' : HMSProvable (insert φ.neg ∅) bot := by simpa using hbot
  rw [HMSProvable.deduction, hmsProvable_def] at hbot'
  rcases hbot' with ⟨Δ, hΔ, hd⟩
  have hnil : Δ = [] := List.eq_nil_iff_forall_not_mem.mpr hΔ
  subst hnil
  have himp : HMSTheorem φ :=
    HMSTheorem.mp
      (hms_imp_trans
        (hms_taut fun vA vK ↦ by
          simp only [conjList_nil, hmsPropEval_imp, propEval_top]
          cases φ.propEval vA vK <;> rfl)
        (hms_imp_trans hd (hms_taut fun vA vK ↦ by
          simp only [hmsPropEval_imp, propEval_neg, hmsPropEval_bot]
          cases φ.propEval vA vK <;> rfl)))
      (hms_taut fun _ _ ↦ propEval_top _ _)
  exact hnot himp

end PrivateHelpers

/-! ### Sub-Language Maximally Consistent Sets, Lindenbaum, and Projections -/

section SubMCS

/-- Maximally consistent set of $\mathcal{L}$-formulas in $\Lambda_{\mathrm{HMS}}$ restricted to
the atomic sub-vocabulary `X : Set At`. -/
@[ext]
structure HMSSubMCS (Ag : Type u) (At : Type v) (X : Set At) where
  /-- Underlying set of $\mathcal{L}$-formulas. -/
  formulas : Set (AwarenessFormula Ag At)
  /-- Every formula in `formulas` uses only atoms in `X`. -/
  atoms_subset : ∀ {φ : AwarenessFormula Ag At}, φ ∈ formulas → φ.atoms ⊆ X
  /-- Syntactic consistency `formulas ⊬_{HMS} ⊥`. -/
  consistent : HMSConsistent formulas
  /-- Negation completeness on the sub-language `At(φ) ⊆ X`. -/
  neg_or_mem : ∀ φ : AwarenessFormula Ag At, φ.atoms ⊆ X → φ ∈ formulas ∨ φ.neg ∈ formulas

/-- Full-language maximally consistent set of $\mathcal{L}$-formulas in $\Lambda_{\mathrm{HMS}}$. -/
abbrev HMSMCS (Ag : Type u) (At : Type v) := HMSSubMCS Ag At Set.univ

namespace HMSSubMCS

variable {Ag : Type u} {At : Type v} {X : Set At} (Γ : HMSSubMCS Ag At X)

/-- Sub-MCSs are deductively closed under `HMSProvable` for formulas whose atoms lie in `X`. -/
theorem mem_of_provable {φ : AwarenessFormula Ag At} (hφ : φ.atoms ⊆ X)
    (hprov : HMSProvable Γ.formulas φ) : φ ∈ Γ.formulas := by
  rcases Γ.neg_or_mem φ hφ with h | hneg
  · exact h
  · exfalso
    have ht : HMSTheorem (φ.imp (φ.neg.imp bot)) :=
      hms_taut fun vA vK ↦ by
        simp only [hmsPropEval_imp, propEval_neg, hmsPropEval_bot]
        cases φ.propEval vA vK <;> rfl
    exact (hmsConsistent_def _).mp Γ.consistent
      (((HMSProvable.of_theorem ht).mp hprov).mp (HMSProvable.hyp hneg))

private lemma mem_of_imp_theorem {Ag : Type u} {At : Type v} {X : Set At}
    {Γ : HMSSubMCS Ag At X} {φ ψ : AwarenessFormula Ag At}
    (hψ : ψ.atoms ⊆ X) (hthm : HMSTheorem (φ.imp ψ)) (hφ : φ ∈ Γ.formulas) :
    ψ ∈ Γ.formulas :=
  Γ.mem_of_provable hψ ((HMSProvable.of_theorem hthm).mp (HMSProvable.hyp hφ))

private lemma mem_of_imp₂_theorem {Ag : Type u} {At : Type v} {X : Set At}
    {Γ : HMSSubMCS Ag At X} {φ₁ φ₂ ψ : AwarenessFormula Ag At}
    (hψ : ψ.atoms ⊆ X) (hthm : HMSTheorem (φ₁.imp (φ₂.imp ψ)))
    (h₁ : φ₁ ∈ Γ.formulas) (h₂ : φ₂ ∈ Γ.formulas) :
    ψ ∈ Γ.formulas :=
  Γ.mem_of_provable hψ
    (((HMSProvable.of_theorem hthm).mp (HMSProvable.hyp h₁)).mp (HMSProvable.hyp h₂))

/-- Every theorem of $\Lambda_{\mathrm{HMS}}$ with atoms in `X` belongs to `Γ.formulas`. -/
theorem mem_of_theorem {φ : AwarenessFormula Ag At} (hφ : φ.atoms ⊆ X) (hthm : HMSTheorem φ) :
    φ ∈ Γ.formulas :=
  Γ.mem_of_provable hφ (HMSProvable.of_theorem hthm)

/-- Membership of `¬ φ` in `Γ.formulas` coincides with `φ ∉ Γ.formulas` when `φ.atoms ⊆ X`. -/
@[simp] theorem neg_mem_iff {φ : AwarenessFormula Ag At} (hφ : φ.atoms ⊆ X) :
    φ.neg ∈ Γ.formulas ↔ φ ∉ Γ.formulas := by
  constructor
  · intro hneg hmem
    have ht : HMSTheorem (φ.imp (φ.neg.imp bot)) :=
      hms_taut fun vA vK ↦ by
        simp only [hmsPropEval_imp, propEval_neg, hmsPropEval_bot]
        cases φ.propEval vA vK <;> rfl
    exact (hmsConsistent_def _).mp Γ.consistent
      (((HMSProvable.of_theorem ht).mp (HMSProvable.hyp hmem)).mp (HMSProvable.hyp hneg))
  · intro hnot
    exact (Γ.neg_or_mem φ hφ).resolve_left hnot

/-- Verum `⊤` belongs to every `HMSSubMCS`. -/
@[simp] theorem top_mem : (top : AwarenessFormula Ag At) ∈ Γ.formulas :=
  Γ.mem_of_theorem (by simp) (hms_taut fun _ _ ↦ propEval_top _ _)

/-- Conjunction membership in `Γ.formulas`. -/
@[simp] theorem and_mem_iff (φ ψ : AwarenessFormula Ag At) :
    (φ.and ψ) ∈ Γ.formulas ↔ φ ∈ Γ.formulas ∧ ψ ∈ Γ.formulas := by
  constructor
  · intro hand
    have hsub : φ.atoms ∪ ψ.atoms ⊆ X := by simpa using Γ.atoms_subset hand
    have h₁ : HMSTheorem ((φ.and ψ).imp φ) :=
      hms_taut fun vA vK ↦ by
        simp only [hmsPropEval_imp, propEval_and]
        cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl
    have h₂ : HMSTheorem ((φ.and ψ).imp ψ) :=
      hms_taut fun vA vK ↦ by
        simp only [hmsPropEval_imp, propEval_and]
        cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl
    exact ⟨mem_of_imp_theorem (Set.subset_union_left.trans hsub) h₁ hand,
      mem_of_imp_theorem (Set.subset_union_right.trans hsub) h₂ hand⟩
  · rintro ⟨h1, h2⟩
    have hsub : (φ.and ψ).atoms ⊆ X := by
      simp only [atoms_and]
      exact Set.union_subset (Γ.atoms_subset h1) (Γ.atoms_subset h2)
    have h₁₂ : HMSTheorem (φ.imp (ψ.imp (φ.and ψ))) :=
      hms_taut fun vA vK ↦ by
        simp only [hmsPropEval_imp, propEval_and]
        cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl
    exact mem_of_imp₂_theorem hsub h₁₂ h1 h2

/-- Finite conjunction membership in `Γ.formulas`. -/
theorem conjList_mem_iff_forall (Δ : List (AwarenessFormula Ag At)) :
    conjList Δ ∈ Γ.formulas ↔ ∀ ψ ∈ Δ, ψ ∈ Γ.formulas := by
  induction Δ with
  | nil => simp [Γ.top_mem]
  | cons ψ rest ih => simp [conjList_cons, Γ.and_mem_iff, ih]

end HMSSubMCS

/-- Lindenbaum extension lemma for sub-vocabularies `X : Set At`: every consistent set `Γ₀` of
$\mathcal{L}$-formulas with atoms in `X` extends to an `HMSSubMCS Ag At X`. -/
theorem exists_hmsSubMCS_of_consistent {Ag : Type u} {At : Type v} (X : Set At)
    (Γ₀ : Set (AwarenessFormula Ag At)) (hsub₀ : ∀ φ ∈ Γ₀, φ.atoms ⊆ X)
    (hcon₀ : HMSConsistent Γ₀) :
    ∃ Γ : HMSSubMCS Ag At X, Γ₀ ⊆ Γ.formulas := by
  -- Step 1: Verify chain upper bounds for consistent sub-language formula sets.
  let S : Set (Set (AwarenessFormula Ag At)) :=
    {Γ | (∀ φ ∈ Γ, φ.atoms ⊆ X) ∧ HMSConsistent Γ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro φ ⟨s, hs, hφ⟩
      exact (hcS hs).1 φ hφ
    · rw [hmsConsistent_def, hmsProvable_def]
      rintro ⟨Δ, hΔ, hd⟩
      obtain ⟨s, hs, hΔs⟩ := exists_hms_mem_chain_of_list c hc hne Δ hΔ
      exact (hmsConsistent_def _).mp (hcS hs).2 ((hmsProvable_def _ _).mpr ⟨Δ, hΔs, hd⟩)
  -- Step 2: Apply Zorn's Lemma and prove negation completeness of the maximal extension `M`.
  obtain ⟨M, hΓ₀M, hMmax⟩ := zorn_subset_nonempty S hchain Γ₀ ⟨hsub₀, hcon₀⟩
  refine ⟨⟨M, fun h ↦ hMmax.prop.1 _ h, hMmax.prop.2, fun φ hφ ↦ ?_⟩, hΓ₀M⟩
  by_cases hmem : φ ∈ M
  · exact Or.inl hmem
  · right
    have hsub_ins : ∀ ψ ∈ insert φ M, ψ.atoms ⊆ X := fun ψ hψ ↦
      (Set.mem_insert_iff.mp hψ).elim (fun h ↦ h ▸ hφ) (fun h ↦ hMmax.prop.1 ψ h)
    have hincon : ¬ HMSConsistent (insert φ M) :=
      fun hcon ↦ hmem (hMmax.le_of_ge ⟨hsub_ins, hcon⟩ (Set.subset_insert φ M)
        (Set.mem_insert φ M))
    rw [hmsConsistent_def, not_not, HMSProvable.deduction] at hincon
    have hsub_neg : ∀ ψ ∈ insert φ.neg M, ψ.atoms ⊆ X := fun ψ hψ ↦
      (Set.mem_insert_iff.mp hψ).elim (fun h ↦ by simpa [h] using hφ) (fun h ↦ hMmax.prop.1 ψ h)
    have hcon_neg : HMSConsistent (insert φ.neg M) := by
      rw [hmsConsistent_def]
      intro hbot
      rw [HMSProvable.deduction] at hbot
      have ht : HMSTheorem ((φ.imp bot).imp ((φ.neg.imp bot).imp bot)) :=
        hms_taut fun vA vK ↦ by
          simp only [hmsPropEval_imp, propEval_neg, hmsPropEval_bot]
          cases φ.propEval vA vK <;> rfl
      exact (hmsConsistent_def _).mp hMmax.prop.2 (((HMSProvable.of_theorem ht).mp hincon).mp hbot)
    exact hMmax.le_of_ge ⟨hsub_neg, hcon_neg⟩ (Set.subset_insert φ.neg M)
      (Set.mem_insert φ.neg M)

/-- Full-language Lindenbaum extension lemma for $\Lambda_{\mathrm{HMS}}$. -/
theorem exists_hmsMCS_of_consistent {Ag : Type u} {At : Type v}
    (Γ₀ : Set (AwarenessFormula Ag At)) (hcon₀ : HMSConsistent Γ₀) :
    ∃ Γ : HMSMCS Ag At, Γ₀ ⊆ Γ.formulas :=
  exists_hmsSubMCS_of_consistent Set.univ Γ₀ (fun _ _ ↦ Set.subset_univ _) hcon₀

instance instNonemptyHMSSubMCS {Ag : Type u} {At : Type v} (X : Set At) :
    Nonempty (HMSSubMCS Ag At X) :=
  let ⟨Γ, _⟩ := exists_hmsSubMCS_of_consistent X (∅ : Set (AwarenessFormula Ag At))
    (fun _ h ↦ False.elim h) (hmsConsistent_empty Ag At)
  ⟨Γ⟩

/-- Downwards restriction of an `HMSSubMCS` along a vocabulary inclusion `h : Y ≤ X`. -/
def hmsSubMCSProj {Ag : Type u} {At : Type v} {Y X : Set At} (h : Y ≤ X)
    (Γ : HMSSubMCS Ag At X) : HMSSubMCS Ag At Y where
  formulas := Γ.formulas ∩ {φ | φ.atoms ⊆ Y}
  atoms_subset hmem := hmem.2
  consistent := (hmsConsistent_def _).mpr fun hprov ↦
    (hmsConsistent_def _).mp Γ.consistent (hprov.mono Set.inter_subset_left)
  neg_or_mem φ hφ := by
    rcases Γ.neg_or_mem φ (hφ.trans h) with hmem | hneg
    · exact Or.inl ⟨hmem, hφ⟩
    · exact Or.inr ⟨hneg, show φ.neg.atoms ⊆ Y from (atoms_neg φ).symm ▸ hφ⟩

/-- Definitional characterization of `hmsSubMCSProj.formulas`. -/
theorem hmsSubMCSProj_formulas_def {Ag : Type u} {At : Type v} {Y X : Set At} (h : Y ≤ X)
    (Γ : HMSSubMCS Ag At X) :
    (hmsSubMCSProj h Γ).formulas = Γ.formulas ∩ {φ | φ.atoms ⊆ Y} := by rfl

/-- Membership characterization for `hmsSubMCSProj`. -/
@[simp, grind =] theorem mem_hmsSubMCSProj_iff {Ag : Type u} {At : Type v} {Y X : Set At}
    {h : Y ≤ X} {Γ : HMSSubMCS Ag At X} {φ : AwarenessFormula Ag At} :
    φ ∈ (hmsSubMCSProj h Γ).formulas ↔ φ ∈ Γ.formulas ∧ φ.atoms ⊆ Y := by rfl

/-- Projection along `le_rfl : X ≤ X` is the identity on `HMSSubMCS Ag At X`. -/
@[simp] theorem hmsSubMCSProj_self {Ag : Type u} {At : Type v} (X : Set At)
    (Γ : HMSSubMCS Ag At X) : hmsSubMCSProj (le_rfl : X ≤ X) Γ = Γ := by
  ext φ
  simp only [mem_hmsSubMCSProj_iff, and_iff_left_iff_imp]
  exact fun hmem ↦ Γ.atoms_subset hmem

/-- Projections on `HMSSubMCS` compose along `Z ≤ Y ≤ X`. -/
theorem hmsSubMCSProj_comp {Ag : Type u} {At : Type v} {Z Y X : Set At}
    (hZY : Z ≤ Y) (hYX : Y ≤ X) (Γ : HMSSubMCS Ag At X) :
    hmsSubMCSProj (hZY.trans hYX) Γ = hmsSubMCSProj hZY (hmsSubMCSProj hYX Γ) := by
  ext φ
  simp only [mem_hmsSubMCSProj_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hZY⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Downwards projections `hmsSubMCSProj h` are surjective for every `h : Y ≤ X`. -/
theorem hmsSubMCSProj_surj {Ag : Type u} {At : Type v} {Y X : Set At} (h : Y ≤ X) :
    Function.Surjective (hmsSubMCSProj (Ag := Ag) (At := At) h) := by
  intro Δ
  obtain ⟨Γ, hΔΓ⟩ := exists_hmsSubMCS_of_consistent X Δ.formulas
    (fun φ hφ ↦ (Δ.atoms_subset hφ).trans h) Δ.consistent
  refine ⟨Γ, ?_⟩
  ext φ
  simp only [mem_hmsSubMCSProj_iff]
  constructor
  · rintro ⟨hφΓ, hφY⟩
    rcases Δ.neg_or_mem φ hφY with hmem | hneg
    · exact hmem
    · exfalso
      exact ((Γ.neg_mem_iff (hφY.trans h)).mp (hΔΓ hneg)) hφΓ
  · intro hφΔ
    exact ⟨hΔΓ hφΔ, Δ.atoms_subset hφΔ⟩

/-- The set of atoms `p : At` of which agent `a` is aware (`A_a p ∈ Γ.formulas`) in `Γ`. -/
def hmsSubMCSAwareAtoms {Ag : Type u} {At : Type v} {X : Set At}
    (Γ : HMSSubMCS Ag At X) (a : Ag) : Set At :=
  {p : At | (var p).aware a ∈ Γ.formulas}

/-- Definitional expansion of `hmsSubMCSAwareAtoms`. -/
theorem hmsSubMCSAwareAtoms_def {Ag : Type u} {At : Type v} {X : Set At}
    (Γ : HMSSubMCS Ag At X) (a : Ag) :
    hmsSubMCSAwareAtoms Γ a = {p : At | (var p).aware a ∈ Γ.formulas} := by rfl

/-- Membership characterization for `hmsSubMCSAwareAtoms`. -/
@[simp, grind =] theorem mem_hmsSubMCSAwareAtoms_iff {Ag : Type u} {At : Type v} {X : Set At}
    {Γ : HMSSubMCS Ag At X} {a : Ag} {p : At} :
    p ∈ hmsSubMCSAwareAtoms Γ a ↔ (var p).aware a ∈ Γ.formulas := by rfl

/-- Every atom in `hmsSubMCSAwareAtoms Γ a` belongs to the ambient vocabulary `X`. -/
theorem hmsSubMCSAwareAtoms_subset {Ag : Type u} {At : Type v} {X : Set At}
    (Γ : HMSSubMCS Ag At X) (a : Ag) :
    hmsSubMCSAwareAtoms Γ a ⊆ X := by
  intro p hp
  have hsub := Γ.atoms_subset (mem_hmsSubMCSAwareAtoms_iff.mp hp)
  simp only [atoms_aware, atoms_var, Set.singleton_subset_iff] at hsub
  exact hsub

/-- Atomic awareness decomposition inside any `HMSSubMCS`: `A_a φ ∈ Γ.formulas` if and only if
every atom of `φ` lies in `hmsSubMCSAwareAtoms Γ a`. -/
theorem aware_mem_iff_atoms_subset_hmsSubMCSAwareAtoms {Ag : Type u} {At : Type v} {X : Set At}
    (Γ : HMSSubMCS Ag At X) (a : Ag) (φ : AwarenessFormula Ag At) :
    φ.aware a ∈ Γ.formulas ↔ φ.atoms ⊆ hmsSubMCSAwareAtoms Γ a := by
  have heq := hms_aware_iff_conjList_atoms a φ
  have hconj_atoms :
      (conjList (φ.atomList.map fun p ↦ (var p).aware a)).atoms = φ.atoms := by
    rw [atoms_conjList]
    ext p
    simp only [Set.mem_iUnion, List.mem_map, exists_prop]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hpq⟩
      rw [atoms_aware, atoms_var, Set.mem_singleton_iff] at hpq
      subst hpq
      exact mem_atomList_iff.mp hq
    · intro hp
      refine ⟨(var p).aware a, ⟨p, mem_atomList_iff.mpr hp, rfl⟩, ?_⟩
      rw [atoms_aware, atoms_var]
      exact Set.mem_singleton p
  constructor
  · intro haw p hp
    have hsubX : φ.atoms ⊆ X := by simpa only [atoms_aware] using Γ.atoms_subset haw
    have hconj : conjList (φ.atomList.map fun q ↦ (var q).aware a) ∈ Γ.formulas :=
      Γ.mem_of_provable (by rw [hconj_atoms]; exact hsubX)
        ((HMSProvable.of_theorem (hms_iff_mp heq)).mp (HMSProvable.hyp haw))
    rw [Γ.conjList_mem_iff_forall] at hconj
    exact mem_hmsSubMCSAwareAtoms_iff.mpr
      (hconj ((var p).aware a) (List.mem_map.mpr ⟨p, mem_atomList_iff.mpr hp, rfl⟩))
  · intro hsub
    have hsubX : φ.atoms ⊆ X := hsub.trans (hmsSubMCSAwareAtoms_subset Γ a)
    have hconj : conjList (φ.atomList.map fun q ↦ (var q).aware a) ∈ Γ.formulas := by
      rw [Γ.conjList_mem_iff_forall]
      intro χ hχ
      rcases List.mem_map.mp hχ with ⟨p, hp, rfl⟩
      exact mem_hmsSubMCSAwareAtoms_iff.mp (hsub (mem_atomList_iff.mp hp))
    exact Γ.mem_of_provable (by simpa only [atoms_aware] using hsubX)
      ((HMSProvable.of_theorem (hms_iff_mpr heq)).mp (HMSProvable.hyp hconj))

/-- Restriction of `hmsSubMCSAwareAtoms` under `hmsSubMCSProj h` equals intersection with `Y`. -/
theorem hmsSubMCSAwareAtoms_proj {Ag : Type u} {At : Type v} {Y X : Set At} (h : Y ≤ X)
    (Γ : HMSSubMCS Ag At X) (a : Ag) :
    hmsSubMCSAwareAtoms (hmsSubMCSProj h Γ) a = hmsSubMCSAwareAtoms Γ a ∩ Y := by
  ext p
  simp only [mem_hmsSubMCSAwareAtoms_iff, mem_hmsSubMCSProj_iff, atoms_aware, atoms_var,
    Set.singleton_subset_iff, Set.mem_inter_iff]

end SubMCS

/-! ### Canonical HMS Frame, Canonical HMS Space, and HMS Completeness -/

section CanonicalHMSSpace

private lemma know_mem_awareAtoms_subset {Ag : Type u} {At : Type v} {X : Set At}
    {Γ : HMSSubMCS Ag At X} {a : Ag} {φ : AwarenessFormula Ag At}
    (hk : φ.know a ∈ Γ.formulas) :
    φ.atoms ⊆ hmsSubMCSAwareAtoms Γ a := by
  rw [← aware_mem_iff_atoms_subset_hmsSubMCSAwareAtoms]
  have hsubX : (φ.aware a).atoms ⊆ X := by
    simpa only [atoms_aware, atoms_know] using Γ.atoms_subset hk
  have ht : HMSTheorem ((φ.know a).imp (φ.aware a)) :=
    hms_taut fun vA vK ↦ by
      simp only [aware_def, hmsPropEval_imp, hmsPropEval_or]
      cases (φ.know a).propEval vA vK <;> cases ((φ.know a).neg.know a).propEval vA vK <;> rfl
  exact Γ.mem_of_imp_theorem hsubX ht hk

private lemma know_mem_of_conjList_imp {Ag : Type u} {At : Type v} {X : Set At}
    (Γ : HMSSubMCS Ag At X) (a : Ag) {L : List (AwarenessFormula Ag At)}
    {ψ : AwarenessFormula Ag At}
    (hL : ∀ χ ∈ L, χ.know a ∈ Γ.formulas)
    (hψ_aw : ψ.atoms ⊆ hmsSubMCSAwareAtoms Γ a)
    (himp : HMSTheorem ((conjList L).imp ψ)) :
    ψ.know a ∈ Γ.formulas := by
  -- Step 1: Adjoin atomic awareness `A_a p` (`p ∈ ψ.atomList`) so `RK`-Inference applies.
  let L_aw : List (AwarenessFormula Ag At) := ψ.atomList.map fun p ↦ (var p).aware a
  let L' : List (AwarenessFormula Ag At) := L ++ L_aw
  have hsub_at : ψ.atoms ⊆ (conjList L').atoms := by
    intro p hp
    rw [atoms_conjList]
    refine Set.mem_iUnion₂.mpr ⟨(var p).aware a, List.mem_append_right _ ?_, by simp⟩
    exact List.mem_map.mpr ⟨p, mem_atomList_iff.mpr hp, rfl⟩
  have hL'imp : HMSTheorem ((conjList L').imp ψ) := by
    have hleft : HMSTheorem ((conjList L').imp (conjList L)) :=
      hms_imp_trans (hms_iff_mp (hms_conjList_append L L_aw))
        (hms_taut fun vA vK ↦ by
          simp only [hmsPropEval_imp, propEval_and]
          cases (conjList L).propEval vA vK <;> cases (conjList L_aw).propEval vA vK <;> rfl)
    exact hms_imp_trans hleft himp
  have hrk := HMSTheorem.rk a L' ψ hsub_at hL'imp
  -- Step 2: Every `K_a`-prefixed element of `L'` lies in `Γ` via awareness introspection.
  have hL'_mem : ∀ η ∈ L'.map (know a), η ∈ Γ.formulas := by
    intro η hη
    rcases List.mem_map.mp hη with ⟨χ, hχ, rfl⟩
    rcases List.mem_append.mp hχ with hχL | hχaw
    · exact hL χ hχL
    · rcases List.mem_map.mp hχaw with ⟨p, hp, rfl⟩
      have hp_aw : p ∈ hmsSubMCSAwareAtoms Γ a := hψ_aw (mem_atomList_iff.mp hp)
      have hpΓ : (var p).aware a ∈ Γ.formulas := mem_hmsSubMCSAwareAtoms_iff.mp hp_aw
      have hsubX : (((var p).aware a).know a).atoms ⊆ X := by
        simp only [atoms_know, atoms_aware, atoms_var, Set.singleton_subset_iff]
        exact hmsSubMCSAwareAtoms_subset Γ a hp_aw
      exact Γ.mem_of_imp_theorem hsubX (hms_aware_introspection a (var p)) hpΓ
  have hconjΓ : conjList (L'.map (know a)) ∈ Γ.formulas :=
    (Γ.conjList_mem_iff_forall _).mpr hL'_mem
  have hψX : (ψ.know a).atoms ⊆ X := by
    simpa only [atoms_know] using hψ_aw.trans (hmsSubMCSAwareAtoms_subset Γ a)
  exact Γ.mem_of_imp_theorem hψX hrk hconjΓ

private lemma canonical_poss_gref {Ag : Type u} {At : Type v} (a : Ag)
    (w : Σ X : Set At, HMSSubMCS Ag At X) :
    ∀ φ : AwarenessFormula Ag At, φ.know a ∈ w.2.formulas →
      φ ∈ (hmsSubMCSProj (hmsSubMCSAwareAtoms_subset w.2 a) w.2).formulas := by
  intro φ hk
  rw [mem_hmsSubMCSProj_iff]
  have hsubX : φ.atoms ⊆ w.1 := by simpa only [atoms_know] using w.2.atoms_subset hk
  exact ⟨w.2.mem_of_imp_theorem hsubX (HMSTheorem.axT a φ) hk, know_mem_awareAtoms_subset hk⟩

private lemma canonical_poss_stat {Ag : Type u} {At : Type v} (a : Ag)
    {X Y : Set At} {Γ : HMSSubMCS Ag At X} {Δ : HMSSubMCS Ag At Y}
    (hY : Y = hmsSubMCSAwareAtoms Γ a)
    (hksub : ∀ φ : AwarenessFormula Ag At, φ.know a ∈ Γ.formulas → φ ∈ Δ.formulas) :
    hmsSubMCSAwareAtoms Δ a = hmsSubMCSAwareAtoms Γ a ∧
      ∀ φ : AwarenessFormula Ag At, φ.know a ∈ Δ.formulas ↔ φ.know a ∈ Γ.formulas := by
  have haw : hmsSubMCSAwareAtoms Δ a = hmsSubMCSAwareAtoms Γ a := by
    ext p
    simp only [mem_hmsSubMCSAwareAtoms_iff]
    constructor
    · intro hpΔ
      have hpY := Δ.atoms_subset hpΔ
      simp only [atoms_aware, atoms_var, Set.singleton_subset_iff] at hpY
      rw [hY] at hpY
      exact mem_hmsSubMCSAwareAtoms_iff.mp hpY
    · intro hpΓ
      have hsubX : (((var p).aware a).know a).atoms ⊆ X := by
        simpa only [atoms_know] using Γ.atoms_subset hpΓ
      exact hksub ((var p).aware a)
        (Γ.mem_of_imp_theorem hsubX (hms_aware_introspection a (var p)) hpΓ)
  refine ⟨haw, fun φ ↦ ⟨fun hkΔ ↦ ?_, fun hkΓ ↦ ?_⟩⟩
  · have hsubY : φ.atoms ⊆ Y := by simpa only [atoms_know] using Δ.atoms_subset hkΔ
    have hsubAw : φ.atoms ⊆ hmsSubMCSAwareAtoms Γ a := hY ▸ hsubY
    have hawΓ : φ.aware a ∈ Γ.formulas :=
      (aware_mem_iff_atoms_subset_hmsSubMCSAwareAtoms Γ a φ).mpr hsubAw
    have hsubX : (φ.know a).atoms ⊆ X := by
      simpa only [atoms_know] using hsubAw.trans (hmsSubMCSAwareAtoms_subset Γ a)
    rcases Γ.neg_or_mem (φ.know a) hsubX with hkΓ | hknegΓ
    · exact hkΓ
    · exfalso
      have ht : HMSTheorem ((φ.aware a).imp ((φ.know a).neg.imp ((φ.know a).neg.know a))) :=
        hms_taut fun vA vK ↦ by
          simp only [aware_def, hmsPropEval_imp, hmsPropEval_or, propEval_neg]
          cases (φ.know a).propEval vA vK <;>
            cases ((φ.know a).neg.know a).propEval vA vK <;> rfl
      have hsubX' : ((φ.know a).neg.know a).atoms ⊆ X := by
        simpa only [atoms_know, atoms_neg] using hsubX
      have hnegΔ : (φ.know a).neg ∈ Δ.formulas :=
        hksub _ (Γ.mem_of_imp₂_theorem hsubX' ht hawΓ hknegΓ)
      exact ((Δ.neg_mem_iff (by simpa only [atoms_know] using hsubY)).mp hnegΔ) hkΔ
  · have hsubX : ((φ.know a).know a).atoms ⊆ X := by
      simpa only [atoms_know] using Γ.atoms_subset hkΓ
    exact hksub (φ.know a) (Γ.mem_of_imp_theorem hsubX (HMSTheorem.ax4 a φ) hkΓ)

private lemma canonical_poss_ppk_dir {Ag : Type u} {At : Type v} (a : Ag)
    {Z Y X : Set At} (hij : Z ≤ Y) (hjk : Y ≤ X) (Γ : HMSSubMCS Ag At X)
    (hAwareΓ : hmsSubMCSAwareAtoms Γ a = Y) (Ξ : HMSSubMCS Ag At Z)
    (hΞ : ∀ φ : AwarenessFormula Ag At,
      φ.know a ∈ (hmsSubMCSProj (hij.trans hjk) Γ).formulas → φ ∈ Ξ.formulas) :
    ∃ Δ : HMSSubMCS Ag At Y,
      (Y = hmsSubMCSAwareAtoms Γ a ∧
        ∀ φ : AwarenessFormula Ag At, φ.know a ∈ Γ.formulas → φ ∈ Δ.formulas) ∧
      hmsSubMCSProj hij Δ = Ξ := by
  -- Step 1: Form `Δ₀ := Ξ ∪ {φ | K_a φ ∈ Γ}` and check atomic containment in `Y`.
  let Δ₀ : Set (AwarenessFormula Ag At) := Ξ.formulas ∪ {φ | φ.know a ∈ Γ.formulas}
  have hsub₀ : ∀ ψ ∈ Δ₀, ψ.atoms ⊆ Y := by
    intro ψ hψ
    rcases hψ with hψΞ | hψΓ
    · exact (Ξ.atoms_subset hψΞ).trans hij
    · exact hAwareΓ ▸ know_mem_awareAtoms_subset hψΓ
  -- Step 2: Prove consistency of `Δ₀` via `RK`-Inference (`know_mem_of_conjList_imp`).
  have hcon₀ : HMSConsistent Δ₀ := by
    rw [hmsConsistent_def, hmsProvable_def]
    rintro ⟨L, hL, hd⟩
    obtain ⟨L₁, L₂, hL₁, hL₂, hsplit⟩ := split_hmsList_union Ξ.formulas
      {φ | φ.know a ∈ Γ.formulas} L hL
    have hL₂imp : HMSTheorem ((conjList L₂).imp (conjList L₁).neg) :=
      HMSTheorem.mp (hms_taut fun vA vK ↦ by
        simp only [hmsPropEval_imp, propEval_and, propEval_neg, hmsPropEval_bot]
        cases (conjList L₁).propEval vA vK <;> cases (conjList L₂).propEval vA vK <;>
          cases (conjList L).propEval vA vK <;> rfl)
        (hms_imp_trans hsplit hd)
    have hL₁_atoms : (conjList L₁).atoms ⊆ Z := by
      rw [atoms_conjList]
      exact Set.iUnion₂_subset fun χ hχ ↦ Ξ.atoms_subset (hL₁ χ hχ)
    have hknegΓ : (conjList L₁).neg.know a ∈ Γ.formulas :=
      know_mem_of_conjList_imp Γ a hL₂
        (by simpa only [atoms_neg] using hAwareΓ ▸ hL₁_atoms.trans hij) hL₂imp
    have hknegZ : (conjList L₁).neg.know a ∈ (hmsSubMCSProj (hij.trans hjk) Γ).formulas := by
      rw [mem_hmsSubMCSProj_iff, atoms_know, atoms_neg]
      exact ⟨hknegΓ, hL₁_atoms⟩
    have hnegΞ : (conjList L₁).neg ∈ Ξ.formulas := hΞ _ hknegZ
    have hconjΞ : conjList L₁ ∈ Ξ.formulas := (Ξ.conjList_mem_iff_forall L₁).mpr hL₁
    exact ((Ξ.neg_mem_iff hL₁_atoms).mp hnegΞ) hconjΞ
  -- Step 3: Extend `Δ₀` to `Δ ∈ HMSSubMCS Ag At Y` and verify `ρ_Z^Y(Δ) = Ξ`.
  obtain ⟨Δ, hΔ₀Δ⟩ := exists_hmsSubMCS_of_consistent Y Δ₀ hsub₀ hcon₀
  refine ⟨Δ, ⟨hAwareΓ.symm, fun φ hφ ↦ hΔ₀Δ (Or.inr hφ)⟩, ?_⟩
  ext φ
  simp only [mem_hmsSubMCSProj_iff]
  constructor
  · rintro ⟨hφΔ, hφZ⟩
    rcases Ξ.neg_or_mem φ hφZ with hmem | hneg
    · exact hmem
    · exfalso
      have hnegΔ : φ.neg ∈ Δ.formulas := hΔ₀Δ (Or.inl hneg)
      exact ((Δ.neg_mem_iff (hφZ.trans hij)).mp hnegΔ) hφΔ
  · intro hφΞ
    exact ⟨hΔ₀Δ (Or.inl hφΞ), Ξ.atoms_subset hφΞ⟩

/-- The canonical Heifetz–Meier–Schipper unawareness frame over agent type `Ag` and atom type
`At`, with state-spaces indexed by `Set At` and `Space X = HMSSubMCS Ag At X`. -/
def canonicalHMSFrame (Ag : Type u) (At : Type v) :
    UnawarenessFrame Ag (Set At) (HMSSubMCS Ag At) where
  proj h Γ := hmsSubMCSProj h Γ
  proj_surj h := hmsSubMCSProj_surj h
  proj_self X Γ := hmsSubMCSProj_self X Γ
  proj_comp hij hjk Γ := hmsSubMCSProj_comp hij hjk Γ
  poss a w := {v | v.1 = hmsSubMCSAwareAtoms w.2 a ∧
    ∀ φ : AwarenessFormula Ag At, φ.know a ∈ w.2.formulas → φ ∈ v.2.formulas}
  conf a w := ⟨hmsSubMCSAwareAtoms w.2 a, hmsSubMCSAwareAtoms_subset w.2 a, fun _ hv ↦ hv.1⟩
  gref a w := ⟨⟨hmsSubMCSAwareAtoms w.2 a, hmsSubMCSProj (hmsSubMCSAwareAtoms_subset w.2 a) w.2⟩,
    ⟨rfl, canonical_poss_gref a w⟩, hmsSubMCSAwareAtoms_subset w.2 a, rfl⟩
  stat a {w v} hv := by
    rcases w with ⟨X, Γ⟩
    rcases v with ⟨Y, Δ⟩
    obtain ⟨hY, hksub⟩ := hv
    obtain ⟨haw, hkeq⟩ := canonical_poss_stat a hY hksub
    ext ⟨Z, Θ⟩
    simp only [Set.mem_ofPred_eq]
    rw [haw]
    exact and_congr_right fun _ ↦
      ⟨fun h φ hφ ↦ h φ ((hkeq φ).mpr hφ), fun h φ hφ ↦ h φ ((hkeq φ).mp hφ)⟩
  ppi a {Y X} h Γ u := by
    rintro ⟨⟨M, Ξ⟩, ⟨hM, hΞ⟩, hMZ, hproj⟩
    rcases u with ⟨Z, Θ⟩
    dsimp only at hM hΞ hMZ hproj
    let Y' := hmsSubMCSAwareAtoms (hmsSubMCSProj h Γ) a
    have hY'_eq : Y' = M ∩ Y := by
      dsimp only [Y']
      rw [hmsSubMCSAwareAtoms_proj, hM]
    have hY'Z : Y' ≤ Z := by
      rw [hY'_eq]
      exact Set.inter_subset_left.trans hMZ
    refine ⟨⟨Y', hmsSubMCSProj hY'Z Θ⟩, ⟨rfl, fun φ hφ ↦ ?_⟩, hY'Z, rfl⟩
    rw [mem_hmsSubMCSProj_iff] at hφ ⊢
    rcases hφ with ⟨hkΓ, hkY⟩
    have hφΞ : φ ∈ Ξ.formulas := hΞ φ hkΓ
    rw [← hproj, mem_hmsSubMCSProj_iff] at hφΞ
    have hφM : φ.atoms ⊆ M := hM ▸ know_mem_awareAtoms_subset hkΓ
    have hφY : φ.atoms ⊆ Y := by simpa only [atoms_know] using hkY
    exact ⟨hφΞ.1, show φ.atoms ⊆ Y' from hY'_eq.symm ▸ Set.subset_inter hφM hφY⟩
  ppk a {Z Y X} hij hjk Γ hsub u := by
    have hAwareΓ : hmsSubMCSAwareAtoms Γ a = Y :=
      hsub ⟨hmsSubMCSAwareAtoms Γ a, hmsSubMCSProj (hmsSubMCSAwareAtoms_subset Γ a) Γ⟩
        ⟨rfl, canonical_poss_gref a ⟨X, Γ⟩⟩
    have hAwareZ : hmsSubMCSAwareAtoms (hmsSubMCSProj (hij.trans hjk) Γ) a = Z := by
      rw [hmsSubMCSAwareAtoms_proj, hAwareΓ]
      exact Set.inter_eq_right.mpr hij
    constructor
    · rcases u with ⟨M, Ξ⟩
      rintro ⟨hM, hΞ⟩
      dsimp only at hM hΞ
      rw [hAwareZ] at hM
      subst hM
      obtain ⟨Δ, hΔ, hproj⟩ := canonical_poss_ppk_dir a hij hjk Γ hAwareΓ Ξ hΞ
      exact ⟨⟨Y, Δ⟩, hΔ, rfl, Sigma.ext rfl (heq_of_eq hproj.symm)⟩
    · rintro ⟨⟨Y', Δ'⟩, ⟨hY'aw, hΔ'⟩, hY', rfl⟩
      dsimp only at hY' hY'aw hΔ'
      subst hY'
      refine ⟨hAwareZ.symm, fun φ hφ ↦ ?_⟩
      rw [mem_hmsSubMCSProj_iff] at hφ ⊢
      exact ⟨hΔ' φ hφ.1, by simpa only [atoms_know] using hφ.2⟩

/-- Projection characterization in `canonicalHMSFrame`. -/
@[simp] theorem canonicalHMSFrame_proj {Ag : Type u} {At : Type v} {Y X : Set At} (h : Y ≤ X)
    (Γ : HMSSubMCS Ag At X) :
    (canonicalHMSFrame Ag At).proj h Γ = hmsSubMCSProj h Γ := by rfl

/-- Possibility characterization in `canonicalHMSFrame`. -/
@[simp] theorem canonicalHMSFrame_mem_poss_iff {Ag : Type u} {At : Type v} (a : Ag)
    (w v : Σ X : Set At, HMSSubMCS Ag At X) :
    v ∈ (canonicalHMSFrame Ag At).poss a w ↔
      v.1 = hmsSubMCSAwareAtoms w.2 a ∧
        ∀ φ : AwarenessFormula Ag At, φ.know a ∈ w.2.formulas → φ ∈ v.2.formulas := by rfl

/-- Exact identification of `possBase` in `canonicalHMSFrame`. -/
@[simp] theorem canonicalHMSFrame_possBase {Ag : Type u} {At : Type v} (a : Ag)
    (w : Σ X : Set At, HMSSubMCS Ag At X) :
    (canonicalHMSFrame Ag At).possBase a w = hmsSubMCSAwareAtoms w.2 a := by
  obtain ⟨v, hv, _⟩ := (canonicalHMSFrame Ag At).gref a w
  rw [(canonicalHMSFrame Ag At).possBase_eq_of_mem hv]
  exact ((canonicalHMSFrame_mem_poss_iff a w v).mp hv).1

/-- The canonical HMS space over `Ag` and `At`. -/
def canonicalHMSSpace (Ag : Type u) (At : Type v) :
    HMSSpace Ag At (Set At) (HMSSubMCS Ag At) where
  frame := canonicalHMSFrame Ag At
  val p := ⟨{p}, {Γ | var p ∈ Γ.formulas}⟩

/-- Frame characterization for `canonicalHMSSpace`. -/
theorem canonicalHMSSpace_frame_def (Ag : Type u) (At : Type v) :
    (canonicalHMSSpace Ag At).frame = canonicalHMSFrame Ag At := by rfl

/-- Base state-space index of atomic valuation `(canonicalHMSSpace Ag At).val p` is `{p}`. -/
@[simp] theorem canonicalHMSSpace_val_base (Ag : Type u) (At : Type v) (p : At) :
    ((canonicalHMSSpace Ag At).val p).base = {p} := by rfl

/-- Event-set membership for atomic valuation `(canonicalHMSSpace Ag At).val p`. -/
@[simp] theorem canonicalHMSSpace_mem_val_set_iff {Ag : Type u} {At : Type v}
    (w : Σ X : Set At, HMSSubMCS Ag At X) (p : At) :
    w ∈ ((canonicalHMSSpace Ag At).val p).set ↔ var p ∈ w.2.formulas := by
  rcases w with ⟨X, Γ⟩
  rw [Event.set_def, (canonicalHMSSpace Ag At).frame.mem_upwardsClosure_iff]
  constructor
  · rintro ⟨_, hmem⟩
    exact hmem.1
  · intro hmem
    have hpX : ({p} : Set At) ≤ X := by
      simpa only [atoms_var] using Γ.atoms_subset hmem
    exact ⟨hpX, hmem, show (var p : AwarenessFormula Ag At).atoms ⊆ {p} by rw [atoms_var]⟩

/-- Defined atoms at fiber `X : Set At` in `canonicalHMSSpace Ag At` equal `X`. -/
@[simp] theorem canonicalHMSSpace_definedAtoms (Ag : Type u) (At : Type v) (X : Set At) :
    (canonicalHMSSpace Ag At).definedAtoms X = X := by
  ext p
  simp [HMSSpace.mem_definedAtoms_iff]

/-- Canonical Truth Lemma for `canonicalHMSSpace Ag At`: for every state `⟨X, Γ⟩` and every
$\mathcal{L}$-formula `φ`, `(canonicalHMSSpace Ag At).Models ⟨X, Γ⟩ φ ↔ φ ∈ Γ.formulas`. -/
theorem canonicalHMSSpace_models_iff {Ag : Type u} {At : Type v}
    (w : Σ X : Set At, HMSSubMCS Ag At X) (φ : AwarenessFormula Ag At) :
    (canonicalHMSSpace Ag At).Models w φ ↔ φ ∈ w.2.formulas := by
  rcases w with ⟨X, Γ⟩
  induction φ generalizing X Γ with
  | top =>
      simp only [HMSSpace.models_top, Γ.top_mem]
  | var p =>
      rw [HMSSpace.models_var, canonicalHMSSpace_mem_val_set_iff]
  | neg ψ ih =>
      rw [HMSSpace.models_neg, canonicalHMSSpace_definedAtoms, ih]
      constructor
      · rintro ⟨hψ, hnot⟩
        exact (Γ.neg_mem_iff hψ).mpr hnot
      · intro hneg
        have hψ : ψ.atoms ⊆ X := by simpa only [atoms_neg] using Γ.atoms_subset hneg
        exact ⟨hψ, (Γ.neg_mem_iff hψ).mp hneg⟩
  | and ψ χ ih₁ ih₂ =>
      rw [HMSSpace.models_and, ih₁, ih₂, Γ.and_mem_iff]
  | know a ψ ih =>
      rw [HMSSpace.models_know]
      constructor
      · intro hall
        -- Step 1: Use Generalized Reflexivity to bound `ψ.atoms ⊆ hmsSubMCSAwareAtoms Γ a`.
        let Y := hmsSubMCSAwareAtoms Γ a
        have hY : Y ≤ X := hmsSubMCSAwareAtoms_subset Γ a
        have hv₀ : (⟨Y, hmsSubMCSProj hY Γ⟩ : Σ Z, HMSSubMCS Ag At Z) ∈
            (canonicalHMSSpace Ag At).frame.poss a ⟨X, Γ⟩ := by
          rw [canonicalHMSSpace_frame_def, canonicalHMSFrame_mem_poss_iff]
          exact ⟨rfl, canonical_poss_gref a ⟨X, Γ⟩⟩
        have hψY : ψ.atoms ⊆ Y := by
          have hsub := (canonicalHMSSpace Ag At).atoms_subset_of_models (hall _ hv₀)
          rwa [canonicalHMSSpace_definedAtoms] at hsub
        -- Step 2: Assuming `K_a ψ ∉ Γ`, show `{¬ψ} ∪ {χ | K_a χ ∈ Γ}` is consistent via `RK`.
        by_contra hnot
        let Δ₀ : Set (AwarenessFormula Ag At) := insert ψ.neg {χ | χ.know a ∈ Γ.formulas}
        have hsub₀ : ∀ η ∈ Δ₀, η.atoms ⊆ Y := by
          intro η hη
          rcases Set.mem_insert_iff.mp hη with rfl | hχ
          · simpa only [atoms_neg] using hψY
          · exact know_mem_awareAtoms_subset hχ
        have hcon₀ : HMSConsistent Δ₀ := by
          rw [hmsConsistent_def]
          intro hbot
          have hbot' : HMSProvable (insert ψ.neg {χ | χ.know a ∈ Γ.formulas}) bot := hbot
          rw [HMSProvable.deduction, hmsProvable_def] at hbot'
          rcases hbot' with ⟨L, hL, hd⟩
          have himp : HMSTheorem ((conjList L).imp ψ) :=
            hms_imp_trans hd (hms_taut fun vA vK ↦ by
              simp only [hmsPropEval_imp, propEval_neg, hmsPropEval_bot]
              cases ψ.propEval vA vK <;> rfl)
          exact hnot (know_mem_of_conjList_imp Γ a hL hψY himp)
        -- Step 3: Extend `Δ₀` to `Δ ∈ Π_a(X, Γ)` with `¬ψ ∈ Δ`, contradicting `hall`.
        obtain ⟨Δ, hΔ⟩ := exists_hmsSubMCS_of_consistent Y Δ₀ hsub₀ hcon₀
        have hv : (⟨Y, Δ⟩ : Σ Z, HMSSubMCS Ag At Z) ∈
            (canonicalHMSSpace Ag At).frame.poss a ⟨X, Γ⟩ := by
          rw [canonicalHMSSpace_frame_def, canonicalHMSFrame_mem_poss_iff]
          exact ⟨rfl, fun χ hχ ↦ hΔ (Set.mem_insert_of_mem _ hχ)⟩
        have hmod := hall ⟨Y, Δ⟩ hv
        rw [ih] at hmod
        exact (Δ.neg_mem_iff hψY).mp (hΔ (Set.mem_insert ψ.neg _)) hmod
      · intro hknow v hv
        rw [canonicalHMSSpace_frame_def, canonicalHMSFrame_mem_poss_iff] at hv
        rw [ih]
        exact hv.2 ψ hknow

/-- Strong completeness of `HMSProvable` over HMS spaces: every consistent set `Γ` of
$\mathcal{L}$-formulas is simultaneously satisfied in `canonicalHMSSpace Ag At`. -/
theorem hmsProvable_complete_hms_strong {Ag : Type u} {At : Type v}
    (Γ : Set (AwarenessFormula Ag At)) (hcon : HMSConsistent Γ) :
    ∃ Γ' : HMSMCS Ag At, ∀ φ ∈ Γ, (canonicalHMSSpace Ag At).Models ⟨Set.univ, Γ'⟩ φ := by
  obtain ⟨Γ', hΓΓ'⟩ := exists_hmsMCS_of_consistent Γ hcon
  exact ⟨Γ', fun φ hφ ↦ (canonicalHMSSpace_models_iff ⟨Set.univ, Γ'⟩ φ).mpr (hΓΓ' hφ)⟩

/-- Weak completeness of `HMSTheorem` over the class of all HMS spaces. -/
theorem HMSTheorem.complete_hms_weak {Ag : Type u} {At : Type v}
    (φ : AwarenessFormula Ag At)
    (hvalid : ∀ {SIdx : Type v} {Space : SIdx → Type (max u v)}
      [CompleteLattice SIdx] [∀ i, Nonempty (Space i)],
      HMSValidOn (Set.univ : Set (HMSSpace Ag At SIdx Space)) φ) :
    HMSTheorem φ := by
  by_contra hnot
  have hcon := hmsConsistent_singleton_neg_of_not_theorem hnot
  obtain ⟨Γ', hΓ'⟩ := hmsProvable_complete_hms_strong {φ.neg} hcon
  have hneg := hΓ' φ.neg (Set.mem_singleton φ.neg)
  rw [HMSSpace.models_neg, canonicalHMSSpace_definedAtoms] at hneg
  have hmod := (hmsValidOn_def _ _).mp
    (hvalid (SIdx := Set At) (Space := HMSSubMCS Ag At))
    (canonicalHMSSpace Ag At) (Set.mem_univ _) ⟨Set.univ, Γ'⟩
    (by simp)
  exact hneg.2 hmod

end CanonicalHMSSpace

/-! ### Halpern–Rêgo Embedding Functor and Partitional FH Completeness -/

section HalpernRegoFunctor

namespace HMSSpace

variable {Ag : Type u} {At : Type v} {SIdx : Type s} {Space : SIdx → Type w}
  [CompleteLattice SIdx] [∀ i, Nonempty (Space i)] (M : HMSSpace Ag At SIdx Space)

/-- Halpern–Rêgo world type associated with an HMS space `M`: pairs `(w, g)` of an HMS state
`w ∈ Σ i, Space i` and a total Boolean atom valuation `g : At → Bool` agreeing with `M.val` on
all atoms defined at `w.1`. -/
@[expose] def HRWorld : Type (max v s w) :=
  {p : (Σ i, Space i) × (At → Bool) //
    ∀ q ∈ M.definedAtoms p.1.1, p.2 q = true ↔ p.1 ∈ (M.val q).set}

/-- Definitional expansion of `HMSSpace.HRWorld`. -/
theorem hrWorld_def :
    M.HRWorld =
      {p : (Σ i, Space i) × (At → Bool) //
        ∀ q ∈ M.definedAtoms p.1.1, p.2 q = true ↔ p.1 ∈ (M.val q).set} := by rfl

/-- Canonical lift of an HMS state `w : Σ i, Space i` into `M.HRWorld`. -/
noncomputable def hrWorldOfState (w : Σ i, Space i) : M.HRWorld :=
  ⟨(w, fun q ↦ by classical exact decide (w ∈ (M.val q).set)), by
    intro q _
    classical
    simp⟩

/-- Underlying HMS state of `M.hrWorldOfState w` equals `w`. -/
@[simp] theorem hrWorldOfState_state (w : Σ i, Space i) : (M.hrWorldOfState w).1.1 = w := by rfl

instance instNonemptyHRWorld : Nonempty M.HRWorld :=
  ⟨M.hrWorldOfState ⟨⊥, Classical.arbitrary (Space ⊥)⟩⟩

/-- Partitional, propositionally determined Fagin–Halpern awareness structure induced by an HMS
space `M` via the Halpern–Rêgo construction. -/
noncomputable def toPartitionalFH :
    AwarenessStructure Ag At M.HRWorld (AwarenessFormula Ag At) where
  rel a := {(u, v) | M.frame.poss a u.1.1 = M.frame.poss a v.1.1}
  val p := {u | u.1.2 p = true}
  aware a u := {φ | φ.atoms ⊆ M.definedAtoms (M.frame.possBase a u.1.1)}

/-- Accessibility characterization for `M.toPartitionalFH`. -/
@[simp] theorem toPartitionalFH_rel (a : Ag) (u v : M.HRWorld) :
    (u, v) ∈ M.toPartitionalFH.rel a ↔ M.frame.poss a u.1.1 = M.frame.poss a v.1.1 := by rfl

/-- Atomic valuation characterization for `M.toPartitionalFH`. -/
@[simp] theorem toPartitionalFH_val (p : At) (u : M.HRWorld) :
    u ∈ M.toPartitionalFH.val p ↔ u.1.2 p = true := by rfl

/-- Syntactic awareness characterization for `M.toPartitionalFH`. -/
@[simp] theorem toPartitionalFH_aware (a : Ag) (u : M.HRWorld)
    (φ : AwarenessFormula Ag At) :
    φ ∈ M.toPartitionalFH.aware a u ↔
      φ.atoms ⊆ M.definedAtoms (M.frame.possBase a u.1.1) := by rfl

/-- Every accessibility relation of `M.toPartitionalFH` is an equivalence relation. -/
theorem toPartitionalFH_isEquiv (a : Ag) :
    SetRel.IsRefl (M.toPartitionalFH.rel a) ∧
    SetRel.IsSymm (M.toPartitionalFH.rel a) ∧
    SetRel.IsTrans (M.toPartitionalFH.rel a) :=
  ⟨⟨fun _ ↦ rfl⟩, ⟨fun _ _ h ↦ h.symm⟩, ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩⟩

/-- `M.toPartitionalFH` is propositionally generated (`PP`). -/
theorem toPartitionalFH_isPropGenerated :
    M.toPartitionalFH.IsPropGenerated var atoms := by
  rw [AwarenessStructure.isPropGenerated_def]
  intro a u φ
  simp only [toPartitionalFH_aware, atoms_var, Set.singleton_subset_iff]
  rfl

/-- `M.toPartitionalFH` satisfies knowing awareness (`KA`). -/
theorem toPartitionalFH_knowsAwareness :
    M.toPartitionalFH.KnowsAwareness := by
  rw [AwarenessStructure.knowsAwareness_def]
  intro a u v huv
  rw [toPartitionalFH_rel] at huv
  have hbase : M.frame.possBase a u.1.1 = M.frame.possBase a v.1.1 := by
    have hw := M.frame.proj_possBase_mem_poss a u.1.1
    have hwv := hw
    rw [huv] at hwv
    exact (M.frame.possBase_eq_of_mem hwv).symm
  ext φ
  simp only [toPartitionalFH_aware, hbase]

/-- `M.toPartitionalFH` is propositionally determined (`PP ∧ KA`). -/
theorem toPartitionalFH_isPropDetermined :
    M.toPartitionalFH.IsPropDetermined var atoms := by
  rw [AwarenessStructure.isPropDetermined_def]
  exact ⟨M.toPartitionalFH_isPropGenerated, M.toPartitionalFH_knowsAwareness⟩

/-- Halpern–Rêgo Truth-Preservation Theorem: for any `u : M.HRWorld` and any formula `φ` whose
atoms are defined at `u.1.1.1`, `M.toPartitionalFH.Models u φ ↔ M.Models u.1.1 φ`. -/
theorem toPartitionalFH_models_iff (u : M.HRWorld) {φ : AwarenessFormula Ag At}
    (hdef : φ.atoms ⊆ M.definedAtoms u.1.1.1) :
    M.toPartitionalFH.Models u φ ↔ M.Models u.1.1 φ := by
  induction φ generalizing u with
  | top =>
      simp only [AwarenessStructure.models_top, M.models_top]
  | var p =>
      have hp : p ∈ M.definedAtoms u.1.1.1 := by
        simpa only [atoms_var, Set.singleton_subset_iff] using hdef
      rw [AwarenessStructure.models_var, toPartitionalFH_val, M.models_var]
      exact u.2 p hp
  | neg ψ ih =>
      have hψ : ψ.atoms ⊆ M.definedAtoms u.1.1.1 := by
        simpa only [atoms_neg] using hdef
      rw [AwarenessStructure.models_neg, ih u hψ, M.models_neg]
      exact (and_iff_right hψ).symm
  | and ψ χ ih₁ ih₂ =>
      simp only [atoms_and, Set.union_subset_iff] at hdef
      rw [AwarenessStructure.models_and, ih₁ u hdef.1, ih₂ u hdef.2, M.models_and]
  | know a ψ ih =>
      rw [AwarenessStructure.models_know, M.models_know]
      constructor
      · rintro ⟨haw, hall⟩ w hw
        rw [toPartitionalFH_aware] at haw
        have hw_fst : w.1 = M.frame.possBase a u.1.1 := M.frame.poss_fst_eq_possBase hw
        have hψw : ψ.atoms ⊆ M.definedAtoms w.1 := hw_fst ▸ haw
        let v := M.hrWorldOfState w
        have huv : (u, v) ∈ M.toPartitionalFH.rel a := by
          rw [toPartitionalFH_rel]
          dsimp only [v]
          rw [hrWorldOfState_state]
          exact (M.frame.stat a hw).symm
        have hvmod := hall v huv
        have hψv : ψ.atoms ⊆ M.definedAtoms v.1.1.1 := by
          dsimp only [v]
          rw [hrWorldOfState_state]
          exact hψw
        have hm := (ih v hψv).mp hvmod
        dsimp only [v] at hm
        rwa [hrWorldOfState_state] at hm
      · intro hknow
        refine ⟨?_, fun v huv ↦ ?_⟩
        · rw [toPartitionalFH_aware]
          have hw₀ := M.frame.proj_possBase_mem_poss a u.1.1
          have hsub := M.atoms_subset_of_models (hknow _ hw₀)
          exact hsub
        · rw [toPartitionalFH_rel] at huv
          let wv : Σ i, Space i :=
            ⟨M.frame.possBase a v.1.1, M.frame.proj (M.frame.possBase_le a v.1.1) v.1.1.2⟩
          have hwv_v : wv ∈ M.frame.poss a v.1.1 := M.frame.proj_possBase_mem_poss a v.1.1
          have hwv_u : wv ∈ M.frame.poss a u.1.1 := huv ▸ hwv_v
          have hmod_wv : M.Models wv ψ := hknow wv hwv_u
          have hψ_wv : ψ.atoms ⊆ M.definedAtoms (M.frame.possBase a v.1.1) :=
            M.atoms_subset_of_models hmod_wv
          have hψ_v : ψ.atoms ⊆ M.definedAtoms v.1.1.1 :=
            hψ_wv.trans (M.definedAtoms_mono (M.frame.possBase_le a v.1.1))
          exact (ih v hψ_v).mpr (M.models_of_proj hmod_wv (M.frame.possBase_le a v.1.1) rfl)

end HMSSpace

/-- Strong completeness of `HMSProvable` over partitional, propositionally determined
Fagin–Halpern awareness structures. -/
theorem hmsProvable_complete_fh_strong {Ag : Type u} {At : Type v}
    (Γ : Set (AwarenessFormula Ag At)) (hcon : HMSConsistent Γ) :
    ∃ u : (canonicalHMSSpace Ag At).HRWorld,
      ∀ φ ∈ Γ, (canonicalHMSSpace Ag At).toPartitionalFH.Models u φ := by
  obtain ⟨Γ', hΓ'⟩ := hmsProvable_complete_hms_strong Γ hcon
  let u := (canonicalHMSSpace Ag At).hrWorldOfState ⟨Set.univ, Γ'⟩
  refine ⟨u, fun φ hφ ↦ ?_⟩
  have hdef : φ.atoms ⊆ (canonicalHMSSpace Ag At).definedAtoms u.1.1.1 := by
    rw [HMSSpace.hrWorldOfState_state, canonicalHMSSpace_definedAtoms]
    exact Set.subset_univ _
  rw [(canonicalHMSSpace Ag At).toPartitionalFH_models_iff u hdef]
  exact hΓ' φ hφ

/-- Weak completeness of `HMSTheorem` over partitional, propositionally determined Fagin–Halpern
awareness structures. -/
theorem HMSTheorem.complete_fh_weak {Ag : Type u} {At : Type v}
    (φ : AwarenessFormula Ag At)
    (hvalid : ∀ {W : Type (max u v)} [Nonempty W],
      FHValidOn
        {S : AwarenessStructure Ag At W (AwarenessFormula Ag At) |
          S.IsPropGenerated var atoms ∧ S.KnowsAwareness ∧
          ∀ a, SetRel.IsRefl (S.rel a) ∧ SetRel.IsSymm (S.rel a) ∧
            SetRel.IsTrans (S.rel a)} φ) :
    HMSTheorem φ := by
  by_contra hnot
  have hcon := hmsConsistent_singleton_neg_of_not_theorem hnot
  obtain ⟨u, hu⟩ := hmsProvable_complete_fh_strong {φ.neg} hcon
  have hneg := hu φ.neg (Set.mem_singleton φ.neg)
  rw [AwarenessStructure.models_neg] at hneg
  have hS : (canonicalHMSSpace Ag At).toPartitionalFH ∈
      {S : AwarenessStructure Ag At (canonicalHMSSpace Ag At).HRWorld
        (AwarenessFormula Ag At) |
        S.IsPropGenerated var atoms ∧ S.KnowsAwareness ∧
        ∀ a, SetRel.IsRefl (S.rel a) ∧ SetRel.IsSymm (S.rel a) ∧
          SetRel.IsTrans (S.rel a)} :=
    ⟨(canonicalHMSSpace Ag At).toPartitionalFH_isPropGenerated,
      (canonicalHMSSpace Ag At).toPartitionalFH_knowsAwareness,
      (canonicalHMSSpace Ag At).toPartitionalFH_isEquiv⟩
  exact hneg ((fhValidOn_def _ φ).mp hvalid _ hS u)

end HalpernRegoFunctor

end EpistemicAwareness
