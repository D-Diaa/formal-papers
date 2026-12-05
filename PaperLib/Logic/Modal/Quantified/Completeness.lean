/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Quantified.Hilbert.Conservativity
public import PaperLib.Logic.Modal.Quantified.Completeness.WitnessTower

import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.ModelTheory.Term.Substitution

/-!
# Kripke Completeness of Quantified Modal Logic $\mathbf{QS4}$ over Expanding Domains

Establishes strong local completeness and global Kripke completeness of quantified modal logic
`QS4` over expanding-domain Kripke models with reflexive and transitive accessibility relations
(Hughes and Cresswell 1996), over an arbitrary first-order language `L : FirstOrder.Language.{u, v}`
and an arbitrary (possibly empty, finite, or uncountable) free-variable type `V : Type u'` under
standard Lean axioms:

1. **Open-Assumption `QS4` Derivability and Lindenbaum's Lemma**: finite-conjunction open
   entailment `OpenDerivableQS4`, open consistency, maximal open consistency, `∀`-witnessing, open
   deduction, and Zorn's-lemma maximal extension (`lindenbaum_qs4`).
2. **Layered Witness Tower and Polish-Prefix Cardinality Bounds**: infinite witness tower
   `VarTower L V k` over symbol alphabet `Sym L V` (`μ = #(Sym L V) ≥ ℵ₀`), subsupplies
   `LayerSubset L V k m`, Polish-prefix injectivity (`termPrefix`, `modalFormulaPrefix`), and
   `ω`-stage Zorn–Henkin saturation (`henkin_extend_qs4`).
3. **Canonical Expanding-Domain `QS4` Kripke Model**: term model `canonicalQS4Carrier` (together
   with subset-inclusion realization `canonicalQS4SubsetCarrier`), `IsQS4` validity, box existence
   (`canonical_box_exists`), and the truth lemma (`canonical_truth_lemma`).
4. **Strong Local and Global Completeness**: `openDerivableQS4_iff_localEntailsQS4`,
   `provableS4_iff_validQS4`, and `provableS4_iff_validQS4_subset`.

## Main definitions

- `PaperLib.QuantifiedModal.OpenDerivableQS4`, `IsOpenConsistentQS4`, `IsMaxOpenConsistentQS4`,
  `IsForallWitnessed`
- `PaperLib.QuantifiedModal.Sym`, `VarTower`, `VarLimit`, `LayerSubset`, `Layer`, `LayerDiff`
- `PaperLib.QuantifiedModal.CanonicalWorld`, `canonicalQS4Carrier`, `canonicalQS4SubsetCarrier`

## Main results

- `PaperLib.QuantifiedModal.lindenbaum_qs4`, `henkin_extend_qs4`
- `PaperLib.QuantifiedModal.canonical_box_exists`, `canonical_truth_lemma`
- `PaperLib.QuantifiedModal.openDerivableQS4_iff_localEntailsQS4`,
  `PaperLib.QuantifiedModal.provableS4_iff_validQS4`,
  `PaperLib.QuantifiedModal.provableS4_iff_validQS4_subset`

## References

- G. E. Hughes and M. J. Cresswell, *A New Introduction to Modal Logic*, Routledge, 1996,
  doi:10.4324/9780203028100.
- M. Fitting and R. L. Mendelsohn, *First-Order Modal Logic*, Kluwer Academic Publishers, 1998.

## Tags

quantified modal logic, QS4, Kripke completeness, Henkin construction, expanding domains
-/

public section

universe u u' v w z

namespace PaperLib

namespace QuantifiedModal

open FirstOrder FirstOrder.Language

/-! ### 1. Open-Assumption Derivability, Maximal Consistency, and Lindenbaum's Lemma -/

section OpenDerivability

variable {L : Language.{u, v}} {α : Type u'}

/-- Open-assumption `QS4` derivability `Γ ⊢^{open}_{QS4, α} φ`: there exists a finite list `fs`
of formulas in `Γ` such that `∅ ⊢_QS4 (bigAnd fs) → φ`. -/
@[expose] def OpenDerivableQS4 (Γ : Set (Formula L α)) (φ : Formula L α) : Prop :=
  ∃ fs : List (Formula L α), (∀ σ ∈ fs, σ ∈ Γ) ∧
    BoundedFormula.ProvableS4 (∅ : Set (Formula L α)) ((BoundedFormula.bigAnd fs).imp φ)

/-- Open consistency of `Γ`: `Γ` does not open-derive `⊥` in `QS4`. -/
@[expose] def IsOpenConsistentQS4 (Γ : Set (Formula L α)) : Prop :=
  ¬ OpenDerivableQS4 Γ BoundedFormula.falsum

/-- Maximal open-consistent `QS4` theory over `α`. -/
@[expose] def IsMaxOpenConsistentQS4 (Γ : Set (Formula L α)) : Prop :=
  IsOpenConsistentQS4 Γ ∧ ∀ θ : Formula L α, θ ∈ Γ ∨ θ.neg ∈ Γ

/-- Universal witnessing property over `α`: every unprovable `∀χ` has a counterwitness `c : α`
with `¬(χ^c) ∈ Γ`. -/
@[expose] def IsForallWitnessed (Γ : Set (Formula L α)) : Prop :=
  ∀ χ : BoundedFormula L α 1, χ.all ∉ Γ → ∃ c : α, (χ.openVar c).neg ∈ Γ

private abbrev pvQ {k : ℕ} (i : Fin k) : _root_.PropForm (Fin k) := _root_.PropForm.var i

private lemma modal_taut {k : ℕ} {S : ModalSystemSpec} {A : Set (Formula L α)} {n : ℕ}
    (v : Fin k → BoundedFormula L α n) (θ : _root_.PropForm (Fin k))
    (h : ∀ w : Fin k → Bool, θ.eval w = true) :
    BoundedFormula.Provable S A (BoundedFormula.PropForm.toModalFormula v θ) :=
  BoundedFormula.Provable.of_propForm_semanticEntails v (fun w _ ↦ h w)
    (fun _ hm ↦ False.elim (Set.notMem_empty _ hm))

private lemma provable_and_fst {S : ModalSystemSpec} {A : Set (Formula L α)} {n : ℕ}
    (φ ψ : BoundedFormula L α n) : BoundedFormula.Provable S A ((φ.and ψ).imp φ) :=
  modal_taut ![φ, ψ] (((((pvQ 0).imp ((pvQ 1).imp .bot))).imp .bot).imp (pvQ 0)) (by decide)

private lemma provable_and_snd {S : ModalSystemSpec} {A : Set (Formula L α)} {n : ℕ}
    (φ ψ : BoundedFormula L α n) : BoundedFormula.Provable S A ((φ.and ψ).imp ψ) :=
  modal_taut ![φ, ψ] (((((pvQ 0).imp ((pvQ 1).imp .bot))).imp .bot).imp (pvQ 1)) (by decide)

private lemma provable_imp_and {S : ModalSystemSpec} {A : Set (Formula L α)} {n : ℕ}
    {χ φ ψ : BoundedFormula L α n}
    (h₁ : BoundedFormula.Provable S A (χ.imp φ))
    (h₂ : BoundedFormula.Provable S A (χ.imp ψ)) :
    BoundedFormula.Provable S A (χ.imp (φ.and ψ)) :=
  .mp (.mp (modal_taut ![χ, φ, ψ]
    (((pvQ 0).imp (pvQ 1)).imp (((pvQ 0).imp (pvQ 2)).imp
      ((pvQ 0).imp ((((pvQ 1).imp ((pvQ 2).imp .bot))).imp .bot)))) (by decide)) h₁) h₂

private lemma provable_bigAnd_imp_mem {S : ModalSystemSpec} {A : Set (Formula L α)} {n : ℕ} :
    ∀ {fs : List (BoundedFormula L α n)} {φ : BoundedFormula L α n},
      φ ∈ fs → BoundedFormula.Provable S A ((BoundedFormula.bigAnd fs).imp φ)
  | [], _, h => False.elim (List.not_mem_nil h)
  | ψ :: fs, φ, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact provable_and_fst φ (BoundedFormula.bigAnd fs)
    · exact .imp_trans (provable_and_snd ψ (BoundedFormula.bigAnd fs))
        (provable_bigAnd_imp_mem hmem)

private lemma provable_imp_bigAnd {S : ModalSystemSpec} {A : Set (Formula L α)} {n : ℕ}
    {χ : BoundedFormula L α n} :
    ∀ {fs : List (BoundedFormula L α n)},
      (∀ φ ∈ fs, BoundedFormula.Provable S A (χ.imp φ)) →
        BoundedFormula.Provable S A (χ.imp (BoundedFormula.bigAnd fs))
  | [], _ => .mp (.propI1 BoundedFormula.top χ) BoundedFormula.Provable.top
  | φ :: fs, h =>
    provable_imp_and (h φ List.mem_cons_self)
      (provable_imp_bigAnd (fs := fs) fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

private lemma provable_bigAnd_imp_bigAnd {S : ModalSystemSpec} {A : Set (Formula L α)} {n : ℕ}
    {fs₁ fs₂ : List (BoundedFormula L α n)} (hsub : ∀ φ ∈ fs₂, φ ∈ fs₁) :
    BoundedFormula.Provable S A ((BoundedFormula.bigAnd fs₁).imp (BoundedFormula.bigAnd fs₂)) :=
  provable_imp_bigAnd fun φ hφ ↦ provable_bigAnd_imp_mem (hsub φ hφ)

private lemma provable_bigAnd_map_box_imp_box {S : ModalSystemSpec} {A : Set (Formula L α)}
    {n : ℕ} : ∀ (fs : List (BoundedFormula L α n)),
      BoundedFormula.Provable S A
        ((BoundedFormula.bigAnd (fs.map BoundedFormula.box)).imp (BoundedFormula.bigAnd fs).box)
  | [] => .mp (.propI1 _ _) (.nec BoundedFormula.Provable.top)
  | φ :: fs => by
    have ih := provable_bigAnd_map_box_imp_box (S := S) (A := A) fs
    have h₁ : BoundedFormula.Provable S A
        ((φ.box.and (BoundedFormula.bigAnd (fs.map BoundedFormula.box))).imp
          (φ.box.and (BoundedFormula.bigAnd fs).box)) :=
      provable_imp_and (provable_and_fst _ _) (.imp_trans (provable_and_snd _ _) ih)
    exact .imp_trans h₁ (BoundedFormula.Provable.box_and_of_and_box φ (BoundedFormula.bigAnd fs))

/-- Membership `φ ∈ Γ` implies `Γ ⊢^{open}_{QS4} φ`. -/
theorem OpenDerivableQS4.hyp {Γ : Set (Formula L α)} {φ : Formula L α} (h : φ ∈ Γ) :
    OpenDerivableQS4 Γ φ :=
  ⟨[φ], fun _ hmem ↦ (List.mem_singleton.mp hmem) ▸ h,
    provable_bigAnd_imp_mem (List.mem_singleton_self φ)⟩

/-- Any `QS4`-theorem is open-derivable from any `Γ`. -/
theorem OpenDerivableQS4.of_provable {Γ : Set (Formula L α)} {φ : Formula L α}
    (h : BoundedFormula.ProvableS4 (∅ : Set (Formula L α)) φ) : OpenDerivableQS4 Γ φ :=
  ⟨[], fun _ hm ↦ False.elim (List.not_mem_nil hm), .mp (.propI1 φ _) h⟩

/-- Modus ponens for open-assumption `QS4` derivability. -/
theorem OpenDerivableQS4.mp {Γ : Set (Formula L α)} {φ ψ : Formula L α}
    (h₁ : OpenDerivableQS4 Γ (φ.imp ψ)) (h₂ : OpenDerivableQS4 Γ φ) :
    OpenDerivableQS4 Γ ψ := by
  rcases h₁ with ⟨fs₁, hfs₁, hp₁⟩
  rcases h₂ with ⟨fs₂, hfs₂, hp₂⟩
  refine ⟨fs₁ ++ fs₂, fun σ hσ ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hσ with hm | hm
    · exact hfs₁ σ hm
    · exact hfs₂ σ hm
  · have hc₁ := BoundedFormula.Provable.imp_trans
      (provable_bigAnd_imp_bigAnd (fs₁ := fs₁ ++ fs₂) (fs₂ := fs₁)
        fun _ hm ↦ List.mem_append_left fs₂ hm) hp₁
    have hc₂ := BoundedFormula.Provable.imp_trans
      (provable_bigAnd_imp_bigAnd (fs₁ := fs₁ ++ fs₂) (fs₂ := fs₂)
        fun _ hm ↦ List.mem_append_right fs₁ hm) hp₂
    exact .mp (.mp (.propI2 (BoundedFormula.bigAnd (fs₁ ++ fs₂)) φ ψ) hc₁) hc₂

/-- Monotonicity of `OpenDerivableQS4` under hypothesis inclusion. -/
theorem OpenDerivableQS4.mono {Γ Γ' : Set (Formula L α)} (hsub : Γ ⊆ Γ')
    {φ : Formula L α} (h : OpenDerivableQS4 Γ φ) : OpenDerivableQS4 Γ' φ := by
  rcases h with ⟨fs, hfs, hp⟩
  exact ⟨fs, fun σ hσ ↦ hsub (hfs σ hσ), hp⟩

private lemma bigAnd_filter_imp_mem_insert {σ : Formula L α} [DecidableEq (Formula L α)] :
    ∀ (fs : List (Formula L α)),
      BoundedFormula.ProvableS4 (∅ : Set (Formula L α))
        ((BoundedFormula.bigAnd (fs.filter (· != σ))).imp (σ.imp (BoundedFormula.bigAnd fs)))
  | [] => .mp (.propI1 _ _) (.mp (.propI1 _ _) BoundedFormula.Provable.top)
  | τ :: fs => by
    have ih := bigAnd_filter_imp_mem_insert (σ := σ) fs
    by_cases hEq : τ = σ
    · rw [hEq, List.filter_cons, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.bigAnd_cons]
      have hcomb := modal_taut (S := modalS4) (A := ∅) ![σ, BoundedFormula.bigAnd fs]
        (((pvQ 0).imp (pvQ 1)).imp ((pvQ 0).imp ((((pvQ 0).imp ((pvQ 1).imp .bot))).imp .bot)))
        (by decide)
      exact .imp_trans ih hcomb
    · have hne : (τ != σ) = true := bne_iff_ne.mpr hEq
      simp only [List.filter_cons, hne, ↓reduceIte, BoundedFormula.bigAnd_cons]
      have hcomb := modal_taut (S := modalS4) (A := ∅)
        ![τ, σ, BoundedFormula.bigAnd (fs.filter (· != σ)), BoundedFormula.bigAnd fs]
        (((pvQ 2).imp ((pvQ 1).imp (pvQ 3))).imp
          ((((((pvQ 0).imp ((pvQ 2).imp .bot))).imp .bot)).imp
            ((pvQ 1).imp ((((pvQ 0).imp ((pvQ 3).imp .bot))).imp .bot))))
        (by decide)
      exact .mp hcomb ih

/-- Open deduction theorem: `insert σ Γ ⊢^{open}_{QS4} φ ↔ Γ ⊢^{open}_{QS4} σ → φ`. -/
theorem openDerivableQS4_insert_iff {Γ : Set (Formula L α)} {σ φ : Formula L α} :
    OpenDerivableQS4 (insert σ Γ) φ ↔ OpenDerivableQS4 Γ (σ.imp φ) := by
  classical
  constructor
  · rintro ⟨fs, hfs, hp⟩
    refine ⟨fs.filter (· != σ), fun τ hτ ↦ ?_, ?_⟩
    · rcases List.mem_filter.mp hτ with ⟨hm, hne⟩
      have hne' : τ ≠ σ := bne_iff_ne.mp (by simpa using hne)
      exact (Set.mem_insert_iff.mp (hfs τ hm)).resolve_left hne'
    · have h1 := bigAnd_filter_imp_mem_insert (σ := σ) fs
      have hcomb := modal_taut (S := modalS4) (A := ∅)
        ![BoundedFormula.bigAnd (fs.filter (· != σ)), σ, BoundedFormula.bigAnd fs, φ]
        (((pvQ 0).imp ((pvQ 1).imp (pvQ 2))).imp
          (((pvQ 2).imp (pvQ 3)).imp ((pvQ 0).imp ((pvQ 1).imp (pvQ 3)))))
        (by decide)
      exact .mp (.mp hcomb h1) hp
  · rintro ⟨fs, hfs, hp⟩
    refine ⟨σ :: fs, fun τ hτ ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hτ with hEq | hm
      · exact hEq ▸ Set.mem_insert σ Γ
      · exact Set.mem_insert_of_mem σ (hfs τ hm)
    · have hcomb := modal_taut (S := modalS4) (A := ∅)
        ![σ, BoundedFormula.bigAnd fs, φ]
        (((pvQ 1).imp ((pvQ 0).imp (pvQ 2))).imp
          ((((((pvQ 0).imp ((pvQ 1).imp .bot))).imp .bot)).imp (pvQ 2)))
        (by decide)
      exact .mp hcomb hp


/-- Chain-union compactness for `OpenDerivableQS4`. -/
lemma OpenDerivableQS4.exists_mem_of_sUnion_chain {c : Set (Set (Formula L α))}
    (hc : IsChain (· ⊆ ·) c) (hcne : c.Nonempty) {φ : Formula L α}
    (h : OpenDerivableQS4 (⋃₀ c) φ) : ∃ Δ ∈ c, OpenDerivableQS4 Δ φ := by
  rcases h with ⟨fs, hfs, hp⟩
  obtain ⟨Δ, hΔc, hfsΔ⟩ := list_subset_chain_sUnion hc hcne fs hfs
  exact ⟨Δ, hΔc, fs, hfsΔ, hp⟩

/-- Lindenbaum's lemma for `QS4`: every open-consistent set `Γ` extends to a maximal
open-consistent set `Δ ⊇ Γ` over `α`. -/
theorem lindenbaum_qs4 {Γ : Set (Formula L α)} (hΓ : IsOpenConsistentQS4 Γ) :
    ∃ Δ : Set (Formula L α), Γ ⊆ Δ ∧ IsMaxOpenConsistentQS4 Δ := by
  let 𝒮 : Set (Set (Formula L α)) := {Δ | Γ ⊆ Δ ∧ IsOpenConsistentQS4 Δ}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝒮, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s₀, hs₀⟩ := hne
      exact (hcS hs₀).1.trans (Set.subset_sUnion_of_mem hs₀)
    · intro hbot
      obtain ⟨Δ, hΔc, hΔbot⟩ := OpenDerivableQS4.exists_mem_of_sUnion_chain hch hne hbot
      exact (hcS hΔc).2 hΔbot
  obtain ⟨Δ, hΓΔ, hmax⟩ := zorn_subset_nonempty 𝒮 hchain Γ ⟨Set.Subset.rfl, hΓ⟩
  refine ⟨Δ, hΓΔ, hmax.prop.2, fun θ ↦ ?_⟩
  by_contra hnone
  simp only [not_or] at hnone
  have hcons₁ : ¬ IsOpenConsistentQS4 (insert θ Δ) := fun hc ↦
    hnone.1 ((hmax.eq_of_le ⟨hmax.prop.1.trans (Set.subset_insert _ _), hc⟩
      (Set.subset_insert θ Δ)) ▸ Set.mem_insert θ Δ)
  have hcons₂ : ¬ IsOpenConsistentQS4 (insert θ.neg Δ) := fun hc ↦
    hnone.2 ((hmax.eq_of_le ⟨hmax.prop.1.trans (Set.subset_insert _ _), hc⟩
      (Set.subset_insert θ.neg Δ)) ▸ Set.mem_insert θ.neg Δ)
  have hd₁ : OpenDerivableQS4 Δ θ.neg :=
    openDerivableQS4_insert_iff.mp (not_not.mp hcons₁)
  have hd₂ : OpenDerivableQS4 Δ θ.neg.neg :=
    openDerivableQS4_insert_iff.mp (not_not.mp hcons₂)
  exact hmax.prop.2 (OpenDerivableQS4.mp hd₂ hd₁)

section MaxConsistentProps

variable {Δ : Set (Formula L α)} (hΔ : IsMaxOpenConsistentQS4 Δ)

include hΔ

lemma IsMaxOpenConsistentQS4.not_falsum_mem : (BoundedFormula.falsum : Formula L α) ∉ Δ :=
  fun h ↦ hΔ.1 (OpenDerivableQS4.hyp h)

lemma IsMaxOpenConsistentQS4.openDerivable_iff_mem {θ : Formula L α} :
    OpenDerivableQS4 Δ θ ↔ θ ∈ Δ := by
  refine ⟨fun hd ↦ ?_, OpenDerivableQS4.hyp⟩
  rcases hΔ.2 θ with hθ | hneg
  · exact hθ
  · exact False.elim (hΔ.1 (OpenDerivableQS4.mp (OpenDerivableQS4.hyp hneg) hd))

lemma IsMaxOpenConsistentQS4.mem_of_provable {θ : Formula L α}
    (h : BoundedFormula.ProvableS4 (∅ : Set (Formula L α)) θ) : θ ∈ Δ :=
  (hΔ.openDerivable_iff_mem).mp (OpenDerivableQS4.of_provable h)

lemma IsMaxOpenConsistentQS4.neg_mem_iff_not_mem {θ : Formula L α} : θ.neg ∈ Δ ↔ θ ∉ Δ := by
  refine ⟨fun hneg hmem ↦ hΔ.1 (OpenDerivableQS4.mp (.hyp hneg) (.hyp hmem)), fun hnot ↦ ?_⟩
  exact (hΔ.2 θ).resolve_left hnot

lemma IsMaxOpenConsistentQS4.imp_mem_iff {θ₁ θ₂ : Formula L α} :
    (θ₁.imp θ₂) ∈ Δ ↔ (θ₁ ∈ Δ → θ₂ ∈ Δ) := by
  constructor
  · intro himp h₁
    exact (hΔ.openDerivable_iff_mem).mp (OpenDerivableQS4.mp (.hyp himp) (.hyp h₁))
  · intro h
    by_cases h₁ : θ₁ ∈ Δ
    · exact (hΔ.openDerivable_iff_mem).mp (OpenDerivableQS4.mp (.of_provable (.propI1 _ _))
        (.hyp (h h₁)))
    · have hneg : θ₁.neg ∈ Δ := (hΔ.neg_mem_iff_not_mem).mpr h₁
      have ht : BoundedFormula.ProvableS4 (∅ : Set (Formula L α)) (θ₁.neg.imp (θ₁.imp θ₂)) :=
        modal_taut ![θ₁, θ₂] (((pvQ 0).imp .bot).imp ((pvQ 0).imp (pvQ 1))) (by decide)
      exact (hΔ.openDerivable_iff_mem).mp (OpenDerivableQS4.mp (.of_provable ht) (.hyp hneg))

lemma IsMaxOpenConsistentQS4.all_mem_iff_forall_substLast (hw : IsForallWitnessed Δ)
    (χ : BoundedFormula L α 1) :
    χ.all ∈ Δ ↔ ∀ t : L.Term α, χ.substLast (t.relabel Sum.inl) ∈ Δ := by
  constructor
  · intro hall t
    exact (hΔ.openDerivable_iff_mem).mp
      (OpenDerivableQS4.mp (.of_provable (.allInst χ (t.relabel Sum.inl))) (.hyp hall))
  · intro h
    by_contra hnot
    obtain ⟨c, hc⟩ := hw χ hnot
    have hmem : χ.substLast ((Term.var c).relabel Sum.inl) ∈ Δ := h (Term.var c)
    change χ.substLast (Term.var (.inl c)) ∈ Δ at hmem
    rw [← BoundedFormula.openVar_def] at hmem
    exact ((hΔ.neg_mem_iff_not_mem).mp hc) hmem

end MaxConsistentProps

end OpenDerivability

/-! ### 2. Layered Witness Tower, Polish-Prefix Cardinality, and Henkin Saturation -/

section WitnessTowerAndHenkin

/-! #### Polish-Prefix Injectivity and Cardinality Bounds for Modal Formulas -/

/-- Token alphabet for Polish-prefix serialization of quantified modal formulas. -/
inductive ModalFormulaToken (L : Language.{u, v}) (U : Type w) : Type max u v w where
  /-- Falsum token. -/
  | falsum : ModalFormulaToken L U
  /-- Relation token of arity `l`. -/
  | rel {l : ℕ} (R : L.Relations l) : ModalFormulaToken L U
  /-- Implication token. -/
  | imp : ModalFormulaToken L U
  /-- Universal quantifier token. -/
  | all : ModalFormulaToken L U
  /-- Modal box token. -/
  | box : ModalFormulaToken L U
  /-- Embedded term token. -/
  | term (t : TermToken L U) : ModalFormulaToken L U

/-- Polish-prefix traversal of `BoundedFormula L U n`. -/
@[expose] def modalFormulaPrefix {L : Language.{u, v}} {U : Type w} :
    ∀ {n : ℕ}, BoundedFormula L U n → List (ModalFormulaToken L U)
  | _, .falsum => [.falsum]
  | _, .rel R ts =>
    .rel R :: (List.ofFn fun i ↦ (termPrefix (ts i)).map .term).flatten
  | _, .imp φ ψ => .imp :: (modalFormulaPrefix φ ++ modalFormulaPrefix ψ)
  | _, .all φ => .all :: modalFormulaPrefix φ
  | _, .box φ => .box :: modalFormulaPrefix φ

private lemma modalFormulaPrefix_append_aux {L : Language.{u, v}} {U : Type w} :
    ∀ {n : ℕ} (φ₁ φ₂ : BoundedFormula L U n) (r₁ r₂ : List (ModalFormulaToken L U)),
      modalFormulaPrefix φ₁ ++ r₁ = modalFormulaPrefix φ₂ ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂
  | _, .falsum, φ₂, r₁, r₂, h => by
    cases φ₂ with
    | falsum => simp only [modalFormulaPrefix, List.singleton_append, List.cons.injEq,
        true_and] at h; exact ⟨rfl, h⟩
    | _ => simp only [modalFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
        false_and] at h
  | _, .rel R₁ ts₁, φ₂, r₁, r₂, h => by
    cases φ₂ with
    | rel R₂ ts₂ =>
      simp only [modalFormulaPrefix, List.cons_append, List.cons.injEq,
        ModalFormulaToken.rel.injEq] at h
      rcases h with ⟨⟨rfl, hReq⟩, htail⟩
      cases hReq
      have hvec : ∀ (k m' : ℕ) (a₁ a₂ : Fin k → L.Term (U ⊕ Fin m'))
          {s₁ s₂ : List (ModalFormulaToken L U)},
          (List.ofFn fun i ↦ (termPrefix (a₁ i)).map ModalFormulaToken.term).flatten ++ s₁ =
            (List.ofFn fun i ↦ (termPrefix (a₂ i)).map ModalFormulaToken.term).flatten ++ s₂ →
          a₁ = a₂ ∧ s₁ = s₂ := by
        intro k m'
        induction k with
        | zero =>
          intro a₁ a₂ s₁ s₂ h0
          simp only [List.ofFn_zero, List.flatten_nil, List.nil_append] at h0
          exact ⟨funext fun i ↦ Fin.elim0 i, h0⟩
        | succ k ih =>
          intro a₁ a₂ s₁ s₂ hlen
          simp only [List.ofFn_succ, List.flatten_cons, List.append_assoc] at hlen
          obtain ⟨h0, hrest⟩ := list_map_termPrefix_append_inj
            (fun _ _ ht ↦ ModalFormulaToken.term.inj ht) hlen
          obtain ⟨htail', hr⟩ := ih (fun j ↦ a₁ j.succ) (fun j ↦ a₂ j.succ) hrest
          exact ⟨funext (Fin.cases h0 fun j ↦ congrFun htail' j), hr⟩
      obtain ⟨hts, hr⟩ := hvec _ _ ts₁ ts₂ htail
      exact ⟨congrArg (BoundedFormula.rel R₁) hts, hr⟩
    | _ => simp only [modalFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
        false_and] at h
  | _, .imp φ₁ ψ₁, φ₂, r₁, r₂, h => by
    cases φ₂ with
    | imp φ₂ ψ₂ =>
      simp only [modalFormulaPrefix, List.cons_append, List.cons.injEq, List.append_assoc,
        true_and] at h
      obtain ⟨rfl, hrest⟩ := modalFormulaPrefix_append_aux φ₁ φ₂ _ _ h
      obtain ⟨rfl, hr⟩ := modalFormulaPrefix_append_aux ψ₁ ψ₂ r₁ r₂ hrest
      exact ⟨rfl, hr⟩
    | _ => simp only [modalFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
        false_and] at h
  | _, .all φ₁, φ₂, r₁, r₂, h => by
    cases φ₂ with
    | all φ₂ =>
      simp only [modalFormulaPrefix, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hr⟩ := modalFormulaPrefix_append_aux φ₁ φ₂ r₁ r₂ h
      exact ⟨rfl, hr⟩
    | _ => simp only [modalFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
        false_and] at h
  | _, .box φ₁, φ₂, r₁, r₂, h => by
    cases φ₂ with
    | box φ₂ =>
      simp only [modalFormulaPrefix, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hr⟩ := modalFormulaPrefix_append_aux φ₁ φ₂ r₁ r₂ h
      exact ⟨rfl, hr⟩
    | _ => simp only [modalFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
        false_and] at h

theorem modalFormulaPrefix_injective {L : Language.{u, v}} {U : Type w} {n : ℕ} :
    Function.Injective (modalFormulaPrefix : BoundedFormula L U n → List (ModalFormulaToken L U)) :=
  fun φ₁ φ₂ h ↦ (modalFormulaPrefix_append_aux φ₁ φ₂ [] [] (by simpa using h)).1

/-- Existence of an injective witness enumeration
`c_{k, m} : BoundedFormula L (Layer L V k m) 1 ↪ LayerDiff L V k m`. -/
theorem exists_witness_inj_layer {L : Language.{u, v}} {V : Type u'} (k m : ℕ) :
    ∃ c : BoundedFormula L (Layer L V k m) 1 → LayerDiff L V k m, Function.Injective c := by
  let encTok : ModalFormulaToken L (Layer L V k m) →
      Sym L V ⊕ TermToken L (Layer L V k m) ⊕ Sym L V
    | .falsum => .inr (.inr (natSym 0))
    | .imp => .inr (.inr (natSym 1))
    | .all => .inr (.inr (natSym 2))
    | .box => .inr (.inr (natSym 3))
    | .rel R => .inl (.inr (.inl ⟨_, R⟩))
    | .term t => .inr (.inl t)
  have hencTok : Function.Injective encTok := by
    intro a b h
    cases a <;> cases b <;>
      simp only [encTok, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    all_goals try exact absurd (natSym_injective h) (by decide)
    · rfl
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, heq⟩
      cases eq_of_heq heq
      rfl
    · rfl
    · rfl
    · rfl
    · subst h; rfl
  have hinf : Cardinal.aleph0 ≤ Cardinal.mk (Sym L V) := Cardinal.aleph0_le_mk _
  have hTermTok := card_termToken_le_sym (card_layer_le_sym (L := L) (V := V) k m)
  have hsub1 : Cardinal.mk (TermToken L (Layer L V k m) ⊕ Sym L V) ≤ Cardinal.mk (Sym L V) := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.add_le_max _ _).trans (max_le (max_le hTermTok le_rfl) hinf)
  have hTok : Cardinal.mk (ModalFormulaToken L (Layer L V k m)) ≤ Cardinal.mk (Sym L V) := by
    refine (Cardinal.mk_le_of_injective hencTok).trans ?_
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.add_le_max _ _).trans (max_le (max_le le_rfl hsub1) hinf)
  have hCard : Cardinal.mk (BoundedFormula L (Layer L V k m) 1) ≤
      Cardinal.mk (LayerDiff L V k m) :=
    (Cardinal.mk_le_of_injective modalFormulaPrefix_injective).trans
      ((card_list_le_sym hTok).trans (sym_le_card_layerDiff k m))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hCard
  exact ⟨e, e.injective⟩

/-! #### Conservativity Retraction for Open Derivability and ω-Stage Henkin Saturation -/

private lemma preimage_list_relabel {L : Language.{u, v}} {β : Type u'} {γ : Type w}
    {g : β → γ} {Γ : Set (Formula L β)} :
    ∀ fs : List (Formula L γ), (∀ σ ∈ fs, ∃ σ₀ ∈ Γ, σ₀.relabel g = σ) →
      ∃ fs₀ : List (Formula L β), (∀ σ₀ ∈ fs₀, σ₀ ∈ Γ) ∧
        fs₀.map (BoundedFormula.relabel g) = fs
  | [], _ => ⟨[], fun _ hm ↦ False.elim (List.not_mem_nil hm), rfl⟩
  | σ :: fs, h => by
    obtain ⟨σ₀, hσ₀Γ, rfl⟩ := h σ List.mem_cons_self
    obtain ⟨fs₀, hfs₀Γ, hmap⟩ := preimage_list_relabel fs
      fun τ hτ ↦ h τ (List.mem_cons_of_mem _ hτ)
    refine ⟨σ₀ :: fs₀, fun τ hτ ↦ ?_, by simp [hmap]⟩
    rcases List.mem_cons.mp hτ with rfl | hτ'
    · exact hσ₀Γ
    · exact hfs₀Γ τ hτ'

/-- Open-derivability retraction along any injective variable renaming `g : β → γ`. -/
theorem openDerivableQS4_relabel_inj {L : Language.{u, v}} {β : Type u'} {γ : Type w}
    {g : β → γ} (hg : Function.Injective g) {Γ : Set (Formula L β)} {φ : Formula L β}
    (h : OpenDerivableQS4 ((fun ψ ↦ ψ.relabel g) '' Γ) (φ.relabel g)) :
    OpenDerivableQS4 Γ φ := by
  rcases h with ⟨fs, hfs, hp⟩
  obtain ⟨fs₀, hfs₀, rfl⟩ := preimage_list_relabel fs hfs
  rw [BoundedFormula.provableS4_def] at hp
  refine ⟨fs₀, hfs₀, BoundedFormula.provable_of_relabel_inj (S := modalS4) hg ?_⟩
  simpa only [BoundedFormula.relabel_imp, BoundedFormula.relabel_bigAnd] using hp

private lemma collect_henkin_witnesses {L : Language.{u, v}} {V : Type u'} (k m : ℕ)
    (Δm : Set (Formula L (Layer L V k m)))
    (wit : BoundedFormula L (Layer L V k m) 1 → Formula L (Layer L V k (m + 1))) :
    ∀ ls : List (Formula L (Layer L V k (m + 1))),
      (∀ σ ∈ ls, σ ∈ (fun φ ↦ φ.relabel (layerStep (Nat.le_succ m))) '' Δm ∪
        {τ | ∃ χ, χ.all ∉ Δm ∧ τ = wit χ}) →
      ∃ ws : List (BoundedFormula L (Layer L V k m) 1),
        (∀ χ ∈ ws, χ.all ∉ Δm) ∧
        ∀ σ ∈ ls, σ ∈ (fun φ ↦ φ.relabel (layerStep (Nat.le_succ m))) '' Δm ∪
          {τ | ∃ χ ∈ ws, τ = wit χ}
  | [], _ => ⟨[], fun _ hm ↦ False.elim (List.not_mem_nil hm),
      fun _ hm ↦ False.elim (List.not_mem_nil hm)⟩
  | σ :: ls, hls => by
    obtain ⟨ws, hws, hcov⟩ := collect_henkin_witnesses k m Δm wit ls
      fun τ hτ ↦ hls τ (List.mem_cons_of_mem σ hτ)
    rcases hls σ List.mem_cons_self with hbase | ⟨χ, hχall, rfl⟩
    · refine ⟨ws, hws, fun τ hτ ↦ ?_⟩
      rcases List.mem_cons.mp hτ with rfl | hτ'
      · exact Or.inl hbase
      · exact hcov τ hτ'
    · refine ⟨χ :: ws, fun χ' hχ' ↦ ?_, fun τ hτ ↦ ?_⟩
      · rcases List.mem_cons.mp hχ' with rfl | hm
        · exact hχall
        · exact hws χ' hm
      · rcases List.mem_cons.mp hτ with rfl | hτ'
        · exact Or.inr ⟨χ, List.mem_cons_self, rfl⟩
        · rcases hcov τ hτ' with h1 | ⟨χ', hχ', hEq⟩
          · exact Or.inl h1
          · exact Or.inr ⟨χ', List.mem_cons_of_mem χ hχ', hEq⟩

private noncomputable def henkinWit {L : Language.{u, v}} {V : Type u'} (k m : ℕ)
    (χ : BoundedFormula L (Layer L V k m) 1) : Formula L (Layer L V k (m + 1)) :=
  let c := (exists_witness_inj_layer (L := L) (V := V) k m).choose
  ((χ.relabel (layerStep (Nat.le_succ m))).openVar ⟨(c χ).1, (c χ).2.1⟩).neg

private lemma henkinNextStage_consistent {L : Language.{u, v}} {V : Type u'} (k m : ℕ)
    (Δm : {Δ : Set (Formula L (Layer L V k m)) // IsMaxOpenConsistentQS4 Δ}) :
    IsOpenConsistentQS4
      ((fun φ ↦ φ.relabel (layerStep (Nat.le_succ m))) '' Δm.1 ∪
        {σ | ∃ χ, χ.all ∉ Δm.1 ∧ σ = henkinWit k m χ}) := by
  classical
  let ι : Layer L V k m → Layer L V k (m + 1) := layerStep (Nat.le_succ m)
  let c := (exists_witness_inj_layer (L := L) (V := V) k m).choose
  let hc : Function.Injective c := (exists_witness_inj_layer (L := L) (V := V) k m).choose_spec
  let wit := henkinWit (L := L) (V := V) k m
  intro ⟨fs, hfs, hp⟩
  obtain ⟨ws₀, hws₀, hcov⟩ := collect_henkin_witnesses k m Δm.1 wit fs hfs
  let ws := ws₀.dedup
  have hnd : ws.Nodup := List.nodup_dedup ws₀
  have hwsall : ∀ χ ∈ ws, χ.all ∉ Δm.1 := fun χ hχ ↦ hws₀ χ (List.mem_dedup.mp hχ)
  have hder : OpenDerivableQS4 ((fun φ ↦ φ.relabel ι) '' Δm.1 ∪ {σ | ∃ χ ∈ ws, σ = wit χ})
      BoundedFormula.falsum := ⟨fs, fun σ hσ ↦ by
    rcases hcov σ hσ with hbase | ⟨χ, hχ, rfl⟩
    · exact Or.inl hbase
    · exact Or.inr ⟨χ, List.mem_dedup.mpr hχ, rfl⟩, hp⟩
  have hreduce : ∀ (ws : List (BoundedFormula L (Layer L V k m) 1)),
      ws.Nodup → (∀ χ ∈ ws, χ.all ∉ Δm.1) →
      OpenDerivableQS4 ((fun φ ↦ φ.relabel ι) '' Δm.1 ∪ {σ | ∃ χ ∈ ws, σ = wit χ})
        BoundedFormula.falsum →
      OpenDerivableQS4 ((fun φ ↦ φ.relabel ι) '' Δm.1) BoundedFormula.falsum := by
    intro ws
    induction ws with
    | nil =>
      intro _ _ h0
      simpa using h0
    | cons χ₀ ws ih =>
      intro hnd hws hder
      have hχ₀all : χ₀.all ∉ Δm.1 := hws χ₀ List.mem_cons_self
      have hws' : ∀ χ ∈ ws, χ.all ∉ Δm.1 := fun χ hχ ↦ hws χ (List.mem_cons_of_mem _ hχ)
      have hnd_pair := List.nodup_cons.mp hnd
      have hsub : ((fun φ ↦ φ.relabel ι) '' Δm.1 ∪ {σ | ∃ χ ∈ χ₀ :: ws, σ = wit χ}) ⊆
          insert (wit χ₀) ((fun φ ↦ φ.relabel ι) '' Δm.1 ∪ {σ | ∃ χ ∈ ws, σ = wit χ}) := by
        intro τ hτ
        rcases hτ with h1 | ⟨χ, hχ, rfl⟩
        · exact Set.mem_insert_of_mem _ (Or.inl h1)
        · rcases List.mem_cons.mp hχ with rfl | hχ'
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Or.inr ⟨χ, hχ', rfl⟩)
      have hder_ins : OpenDerivableQS4
          (insert (wit χ₀) ((fun φ ↦ φ.relabel ι) '' Δm.1 ∪ {σ | ∃ χ ∈ ws, σ = wit χ}))
          BoundedFormula.falsum := hder.mono hsub
      have hder_negneg : OpenDerivableQS4
          ((fun φ ↦ φ.relabel ι) '' Δm.1 ∪ {σ | ∃ χ ∈ ws, σ = wit χ}) (wit χ₀).neg :=
        openDerivableQS4_insert_iff.mp hder_ins
      have hder_open : OpenDerivableQS4
          ((fun φ ↦ φ.relabel ι) '' Δm.1 ∪ {σ | ∃ χ ∈ ws, σ = wit χ})
          ((χ₀.relabel ι).openVar ⟨(c χ₀).1, (c χ₀).2.1⟩) :=
        OpenDerivableQS4.mp (.of_provable (.propDNE _)) hder_negneg
      rcases hder_open with ⟨gs, hgs, hgp⟩
      let c₀ : Layer L V k (m + 1) := ⟨(c χ₀).1, (c χ₀).2.1⟩
      have hc₀_not_range : ∀ x : Layer L V k m, ι x ≠ c₀ := by
        intro x hx
        have hx' : x.1 = (c χ₀).1 := congrArg (fun z : Layer L V k (m + 1) ↦ z.1) hx
        exact (c χ₀).2.2 (hx' ▸ x.2)
      have hc₀_not_gs : c₀ ∉ (BoundedFormula.bigAnd gs).freeVarSet := by
        rw [BoundedFormula.freeVarSet_bigAnd]
        intro hc₀
        simp only [Set.mem_iUnion] at hc₀
        rcases hc₀ with ⟨τ, hτgs, hc₀τ⟩
        rcases hgs τ hτgs with ⟨φ₀, _, rfl⟩ | ⟨χ, hχws, rfl⟩
        · rw [BoundedFormula.freeVarSet_relabel] at hc₀τ
          rcases hc₀τ with ⟨x, _, hx⟩
          exact hc₀_not_range x hx
        · have hχne : χ ≠ χ₀ := fun heq ↦ hnd_pair.1 (heq ▸ hχws)
          have hcne : c χ ≠ c χ₀ := fun heq ↦ hχne (hc heq)
          have hc₀ne : (⟨(c χ).1, (c χ).2.1⟩ : Layer L V k (m + 1)) ≠ c₀ := fun heq ↦ by
            have hval : (c χ).1 = (c χ₀).1 := congrArg (fun z : Layer L V k (m + 1) ↦ z.1) heq
            exact hcne (Subtype.ext hval)
          change c₀ ∈ (henkinWit k m χ).freeVarSet at hc₀τ
          rw [henkinWit, BoundedFormula.freeVarSet_neg] at hc₀τ
          have hc₀' := BoundedFormula.freeVarSet_openVar _ _ hc₀τ
          rcases Set.mem_insert_iff.mp hc₀' with h1 | h2
          · exact hc₀ne h1.symm
          · rw [BoundedFormula.freeVarSet_relabel] at h2
            rcases h2 with ⟨x, _, hx⟩
            exact hc₀_not_range x hx
      have hc₀_not_χ₀ : c₀ ∉ (χ₀.relabel ι).freeVarSet := by
        rw [BoundedFormula.freeVarSet_relabel]
        rintro ⟨x, _, hx⟩
        exact hc₀_not_range x hx
      have hgen : BoundedFormula.ProvableS4 (∅ : Set (Formula L (Layer L V k (m + 1))))
          ((((BoundedFormula.bigAnd gs).imp
            ((χ₀.relabel ι).openVar c₀)).abstractVar c₀).all) :=
        .genFree c₀ hgp
      rw [BoundedFormula.abstractVar_imp,
        BoundedFormula.abstractVar_liftAt_one_zero_of_notMem c₀ _ hc₀_not_gs,
        BoundedFormula.abstractVar_openVar_of_notMem_freeVarSet c₀ _ hc₀_not_χ₀] at hgen
      have hall_imp : BoundedFormula.ProvableS4 (∅ : Set (Formula L (Layer L V k (m + 1))))
          ((BoundedFormula.bigAnd gs).imp (χ₀.relabel ι).all) :=
        BoundedFormula.Provable.imp_trans (.allVac (BoundedFormula.bigAnd gs))
          (.mp (.allDist _ _) hgen)
      have hder_all : OpenDerivableQS4
          ((fun φ ↦ φ.relabel ι) '' Δm.1 ∪ {σ | ∃ χ ∈ ws, σ = wit χ})
          (χ₀.relabel ι).all := ⟨gs, hgs, hall_imp⟩
      have hneg_all : (χ₀.all).neg ∈ Δm.1 :=
        (Δm.2.neg_mem_iff_not_mem).mpr hχ₀all
      have hneg_mem : (χ₀.relabel ι).all.neg ∈
          ((fun φ ↦ φ.relabel ι) '' Δm.1 ∪ {σ | ∃ χ ∈ ws, σ = wit χ}) :=
        Or.inl ⟨χ₀.all.neg, hneg_all, rfl⟩
      exact ih hnd_pair.2 hws' (OpenDerivableQS4.mp (.hyp hneg_mem) hder_all)
  have hbase := hreduce ws hnd hwsall hder
  exact Δm.2.1 (openDerivableQS4_relabel_inj (layerStep_injective (Nat.le_succ m)) hbase)

private noncomputable def henkinNextStage {L : Language.{u, v}} {V : Type u'} (k m : ℕ)
    (Δm : {Δ : Set (Formula L (Layer L V k m)) // IsMaxOpenConsistentQS4 Δ}) :
    {Δ : Set (Formula L (Layer L V k (m + 1))) // IsMaxOpenConsistentQS4 Δ} :=
  let hLind := lindenbaum_qs4 (henkinNextStage_consistent k m Δm)
  ⟨hLind.choose, hLind.choose_spec.2⟩

private noncomputable def henkinSeq {L : Language.{u, v}} {V : Type u'} (k : ℕ)
    {Γ₀ : Set (Formula L (Layer L V k 0))} (hΓ₀ : IsOpenConsistentQS4 Γ₀) :
    (m : ℕ) → {Δ : Set (Formula L (Layer L V k m)) // IsMaxOpenConsistentQS4 Δ}
  | 0 =>
    let h := lindenbaum_qs4 hΓ₀
    ⟨h.choose, h.choose_spec.2⟩
  | m + 1 => henkinNextStage k m (henkinSeq k hΓ₀ m)

private lemma henkinSeq_zero_subset {L : Language.{u, v}} {V : Type u'} (k : ℕ)
    {Γ₀ : Set (Formula L (Layer L V k 0))} (hΓ₀ : IsOpenConsistentQS4 Γ₀) :
    Γ₀ ⊆ (henkinSeq k hΓ₀ 0).1 :=
  (lindenbaum_qs4 hΓ₀).choose_spec.1

private lemma henkinSeq_step_subset {L : Language.{u, v}} {V : Type u'} (k : ℕ)
    {Γ₀ : Set (Formula L (Layer L V k 0))} (hΓ₀ : IsOpenConsistentQS4 Γ₀) (m : ℕ) :
    (fun φ ↦ φ.relabel (layerStep (Nat.le_succ m))) '' (henkinSeq k hΓ₀ m).1 ⊆
      (henkinSeq k hΓ₀ (m + 1)).1 := by
  have h1 := (lindenbaum_qs4 (henkinNextStage_consistent k m (henkinSeq k hΓ₀ m))).choose_spec.1
  intro σ hσ
  exact h1 (Or.inl hσ)

private lemma henkinSeq_step_witness {L : Language.{u, v}} {V : Type u'} (k : ℕ)
    {Γ₀ : Set (Formula L (Layer L V k 0))} (hΓ₀ : IsOpenConsistentQS4 Γ₀) (m : ℕ)
    (χ : BoundedFormula L (Layer L V k m) 1) (hχ : χ.all ∉ (henkinSeq k hΓ₀ m).1) :
    ∃ c : Layer L V k (m + 1),
      ((χ.relabel (layerStep (Nat.le_succ m))).openVar c).neg ∈
        (henkinSeq k hΓ₀ (m + 1)).1 := by
  let c := (exists_witness_inj_layer (L := L) (V := V) k m).choose
  refine ⟨⟨(c χ).1, (c χ).2.1⟩, ?_⟩
  have h1 := (lindenbaum_qs4 (henkinNextStage_consistent k m (henkinSeq k hΓ₀ m))).choose_spec.1
  exact h1 (Or.inr ⟨χ, hχ, rfl⟩)

private lemma henkinSeq_mono {L : Language.{u, v}} {V : Type u'} (k : ℕ)
    {Γ₀ : Set (Formula L (Layer L V k 0))} (hΓ₀ : IsOpenConsistentQS4 Γ₀) :
    ∀ {m n : ℕ} (hmn : m ≤ n),
      (fun φ ↦ φ.relabel (layerStep hmn)) '' (henkinSeq k hΓ₀ m).1 ⊆ (henkinSeq k hΓ₀ n).1
  | m, n, hmn => by
    induction hmn with
    | refl =>
      rintro _ ⟨φ, hφ, rfl⟩
      have hid : layerStep (L := L) (V := V) (k := k) (le_refl m) = id := rfl
      simpa [hid] using hφ
    | @step r hmr ih =>
      rintro _ ⟨φ, hφ, rfl⟩
      have hs := henkinSeq_step_subset k hΓ₀ r ⟨φ.relabel (layerStep hmr), ih ⟨φ, hφ, rfl⟩, rfl⟩
      dsimp only at hs
      rw [BoundedFormula.relabel_relabel] at hs
      exact hs

private lemma exists_layerSubset_of_finset {L : Language.{u, v}} {V : Type u'} (k : ℕ)
    (s : Finset (VarTower L V k)) :
    ∃ m : ℕ, ∀ x ∈ s, x ∈ LayerSubset L V k m := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  | @insert x s _ ih =>
    obtain ⟨m₀, hm₀⟩ := ih
    obtain ⟨mx, hmx⟩ := mem_layerSubset_of_varTower k x
    refine ⟨max mx m₀, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact layerSubset_mono (le_max_left _ _) hmx
    · exact layerSubset_mono (le_max_right _ _) (hm₀ y hy')

private lemma exists_layer_preimage_formula {L : Language.{u, v}} {V : Type u'} (k : ℕ) :
    ∀ {n : ℕ} (φ : BoundedFormula L (VarTower L V k) n),
      ∃ (m : ℕ) (φ₀ : BoundedFormula L (Layer L V k m) n),
        φ₀.relabel (layerToTower k m) = φ := by
  classical
  intro n φ
  have hfin : φ.freeVarSet.Finite := φ.freeVarSet_finite
  obtain ⟨m, hm⟩ := exists_layerSubset_of_finset k hfin.toFinset
  let inv : VarTower L V k → Layer L V k m := fun x ↦
    if hx : x ∈ LayerSubset L V k m then ⟨x, hx⟩
    else ⟨.inr ⟨⟨0, Nat.zero_lt_succ k⟩, 0, natSym 0⟩, Or.inr (Nat.zero_le m)⟩
  refine ⟨m, φ.relabel inv, ?_⟩
  rw [BoundedFormula.relabel_relabel]
  conv_rhs => rw [← BoundedFormula.relabel_id φ]
  refine BoundedFormula.relabel_congr_set fun x hx ↦ ?_
  have hxm : x ∈ LayerSubset L V k m := hm x (hfin.mem_toFinset.mpr hx)
  change layerToTower k m (inv x) = x
  dsimp only [inv]
  split_ifs
  rfl

private lemma exists_stage_of_list_mem_iUnion {L : Language.{u, v}} {V : Type u'} (k : ℕ)
    {Γ₀ : Set (Formula L (Layer L V k 0))} (hΓ₀ : IsOpenConsistentQS4 Γ₀) :
    ∀ ls : List (Formula L (VarTower L V k)),
      (∀ σ ∈ ls, σ ∈ ⋃ m : ℕ, (fun φ ↦ φ.relabel (layerToTower k m)) '' (henkinSeq k hΓ₀ m).1) →
      ∃ m : ℕ, ∀ σ ∈ ls, σ ∈ (fun φ ↦ φ.relabel (layerToTower k m)) '' (henkinSeq k hΓ₀ m).1
  | [], _ => ⟨0, fun _ hm ↦ False.elim (List.not_mem_nil hm)⟩
  | σ :: ls, hls => by
    obtain ⟨m₁, φ₁, hφ₁, hσeq⟩ := Set.mem_iUnion.mp (hls σ List.mem_cons_self)
    obtain ⟨m₂, hm₂⟩ := exists_stage_of_list_mem_iUnion k hΓ₀ ls
      fun τ hτ ↦ hls τ (List.mem_cons_of_mem σ hτ)
    refine ⟨max m₁ m₂, fun τ hτ ↦ ?_⟩
    rcases List.mem_cons.mp hτ with rfl | hτ'
    · refine ⟨φ₁.relabel (layerStep (le_max_left _ _)),
        henkinSeq_mono k hΓ₀ (le_max_left _ _) ⟨φ₁, hφ₁, rfl⟩, ?_⟩
      dsimp only at hσeq ⊢
      rw [BoundedFormula.relabel_relabel, ← hσeq]
      rfl
    · obtain ⟨ψ, hψ, rfl⟩ := hm₂ τ hτ'
      refine ⟨ψ.relabel (layerStep (le_max_right _ _)),
        henkinSeq_mono k hΓ₀ (le_max_right _ _) ⟨ψ, hψ, rfl⟩, ?_⟩
      dsimp only
      rw [BoundedFormula.relabel_relabel]
      rfl

/-- `ω`-stage Zorn–Henkin saturation: every open-consistent `Γ₀` over `U_{k, 0}` extends to a
maximal open-consistent, `∀`-witnessed set `Δ` over `V_k`. -/
theorem henkin_extend_qs4 {L : Language.{u, v}} {V : Type u'} (k : ℕ)
    {Γ₀ : Set (Formula L (Layer L V k 0))} (hΓ₀ : IsOpenConsistentQS4 Γ₀) :
    ∃ Δ : Set (Formula L (VarTower L V k)),
      (fun φ ↦ φ.relabel (layerToTower k 0)) '' Γ₀ ⊆ Δ ∧
      IsMaxOpenConsistentQS4 Δ ∧ IsForallWitnessed Δ := by
  classical
  let seq := henkinSeq k hΓ₀
  let Δ : Set (Formula L (VarTower L V k)) :=
    ⋃ m : ℕ, (fun φ ↦ φ.relabel (layerToTower k m)) '' (seq m).1
  have hsub₀ : (fun φ ↦ φ.relabel (layerToTower k 0)) '' Γ₀ ⊆ Δ := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact Set.mem_iUnion.mpr ⟨0, φ, henkinSeq_zero_subset k hΓ₀ hφ, rfl⟩
  have hcons : IsOpenConsistentQS4 Δ := by
    intro ⟨fs, hfs, hp⟩
    obtain ⟨m, hm⟩ := exists_stage_of_list_mem_iUnion k hΓ₀ fs hfs
    have hbot : OpenDerivableQS4 ((fun φ ↦ φ.relabel (layerToTower k m)) '' (seq m).1)
        (BoundedFormula.falsum.relabel (layerToTower k m)) := ⟨fs, hm, hp⟩
    exact (seq m).2.1 (openDerivableQS4_relabel_inj (layerToTower_injective k m) hbot)
  have hmax : IsMaxOpenConsistentQS4 Δ := by
    refine ⟨hcons, fun θ ↦ ?_⟩
    obtain ⟨m, θ₀, rfl⟩ := exists_layer_preimage_formula k θ
    rcases (seq m).2.2 θ₀ with hpos | hneg
    · exact Or.inl (Set.mem_iUnion.mpr ⟨m, θ₀, hpos, rfl⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨m, θ₀.neg, hneg, rfl⟩)
  have hwit : IsForallWitnessed Δ := by
    intro χ hχnot
    obtain ⟨m, χ₀, rfl⟩ := exists_layer_preimage_formula k χ
    have hχ₀not : χ₀.all ∉ (seq m).1 := fun hmem ↦
      hχnot (Set.mem_iUnion.mpr ⟨m, χ₀.all, hmem, rfl⟩)
    obtain ⟨c, hc⟩ := henkinSeq_step_witness k hΓ₀ m χ₀ hχ₀not
    refine ⟨layerToTower k (m + 1) c, Set.mem_iUnion.mpr ⟨m + 1, _, hc, ?_⟩⟩
    dsimp only
    rw [BoundedFormula.relabel_neg, BoundedFormula.relabel_openVar,
      BoundedFormula.relabel_relabel]
    rfl
  exact ⟨Δ, hsub₀, hmax, hwit⟩

end WitnessTowerAndHenkin

/-! ### 3. Canonical Expanding-Domain `QS4` Kripke Model and Truth Lemma -/

section CanonicalModel

/-- Canonical world `(k, Γ)` consisting of layer `k : ℕ` and a maximal open-consistent,
`∀`-witnessed formula set `Γ ⊆ Formula L (VarTower L V k)`. -/
structure CanonicalWorld (L : Language.{u, v}) (V : Type u') where
  /-- Layer index `k : ℕ`. -/
  layer : ℕ
  /-- Theory `Γ` over `VarTower L V layer`. -/
  formulas : Set (Formula L (VarTower L V layer))
  /-- Maximal open consistency of `formulas`. -/
  maxConsistent : IsMaxOpenConsistentQS4 formulas
  /-- `∀`-witnessing of `formulas`. -/
  forallWitnessed : IsForallWitnessed formulas

/-- Canonical expanding-domain `QS4` Kripke carrier over `L` and `V`. -/
@[expose] def canonicalQS4Carrier (L : Language.{u, v}) (V : Type u') :
    ModalKripkeCarrier.{u, v, max u v u', max u v u'} L (CanonicalWorld L V) where
  rel := {p | ∃ h : p.1.layer ≤ p.2.layer,
    ∀ θ : Formula L (VarTower L V p.1.layer),
      θ.box ∈ p.1.formulas → θ.relabel (varTowerCast h) ∈ p.2.formulas}
  domain w := L.Term (VarTower L V w.layer)
  struct w :=
    { funMap := fun f ts ↦ Term.func f ts
      RelMap := fun R ts ↦
        BoundedFormula.rel R (fun i ↦ (ts i).relabel Sum.inl) ∈ w.formulas }
  trans hwu t := t.relabel (varTowerCast hwu.choose)

instance instIsQS4CanonicalQS4Carrier (L : Language.{u, v}) (V : Type u') :
    IsQS4 (canonicalQS4Carrier L V) where
  nonempty_domain w := ⟨Term.var (.inr ⟨⟨0, Nat.zero_lt_succ w.layer⟩, 0, natSym 0⟩)⟩
  trans_funMap := by intros; rfl
  rel_refl w := ⟨le_rfl, fun θ hθ ↦ by
    rw [varTowerCast_refl, BoundedFormula.relabel_id]
    exact (w.maxConsistent.openDerivable_iff_mem).mp
      (OpenDerivableQS4.mp (.of_provable (.axiomT rfl θ)) (.hyp hθ))⟩
  rel_trans {w u v} hwu huv := by
    rcases hwu with ⟨h₁, hbox₁⟩
    rcases huv with ⟨h₂, hbox₂⟩
    refine ⟨h₁.trans h₂, fun θ hθ ↦ ?_⟩
    have h4 : θ.box.box ∈ w.formulas :=
      (w.maxConsistent.openDerivable_iff_mem).mp
        (OpenDerivableQS4.mp (.of_provable (.axiom4 rfl θ)) (.hyp hθ))
    have hu : (θ.relabel (varTowerCast h₁)).box ∈ u.formulas := by
      simpa only [BoundedFormula.relabel_box] using hbox₁ θ.box h4
    have hv := hbox₂ _ hu
    rwa [BoundedFormula.relabel_relabel, varTowerCast_comp h₁ h₂] at hv
  trans_refl := fun _ t ↦ by
    dsimp only [canonicalQS4Carrier] at t ⊢
    refine (congrArg (fun g ↦ Term.relabel g t) (funext fun x ↦ ?_)).trans (Term.relabel_id t)
    rcases x with v | ⟨i, j, s⟩
    · rfl
    · exact congrArg Sum.inr (Prod.ext (Fin.ext rfl) rfl)
  trans_comp := fun hwu huv hwv t ↦ by
    dsimp only [canonicalQS4Carrier] at t ⊢
    rw [Term.relabel_relabel, varTowerCast_comp]

/-- Ambient subset-inclusion `SubsetKripkeCarrier` realizing `canonicalQS4Carrier` inside
`L.Term (VarLimit L V)`. -/
@[expose] noncomputable def canonicalQS4SubsetCarrier (L : Language.{u, v}) (V : Type u') :
    SubsetKripkeCarrier.{u, v, max u v u', max u v u'} L (CanonicalWorld L V)
      (L.Term (VarLimit L V)) where
  rel := (canonicalQS4Carrier L V).rel
  domainPred w := {t | ∃ t₀ : L.Term (VarTower L V w.layer),
    t₀.relabel (varTowerToLimit w.layer) = t}
  nonempty_domain w :=
    ⟨(Term.var (.inr ⟨⟨0, Nat.zero_lt_succ w.layer⟩, 0, natSym 0⟩) :
      L.Term (VarTower L V w.layer)).relabel (varTowerToLimit w.layer), _, rfl⟩
  mono hwu t ht := by
    rcases ht with ⟨t₀, rfl⟩
    refine ⟨t₀.relabel (varTowerCast hwu.choose), ?_⟩
    rw [Term.relabel_relabel, varTowerToLimit_comp_cast]
  struct w :=
    { funMap := fun f ds ↦ ⟨Term.func f (fun i ↦ (ds i).1),
        ⟨Term.func f (fun i ↦ (ds i).2.choose), by
          simp only [Term.relabel]; congr 1; funext i; exact (ds i).2.choose_spec⟩⟩
      RelMap := fun R ds ↦ BoundedFormula.rel R
        (fun i ↦ ((ds i).2.choose).relabel Sum.inl) ∈ w.formulas }
  trans_funMap := by intros; rfl

lemma canonicalQS4SubsetCarrier_isQS4 (L : Language.{u, v}) (V : Type u') :
    IsQS4 (canonicalQS4SubsetCarrier L V).toModalKripkeCarrier :=
  (canonicalQS4SubsetCarrier L V).isQS4
    (instIsQS4CanonicalQS4Carrier L V).rel_refl
    (instIsQS4CanonicalQS4Carrier L V).rel_trans

private lemma term_relabel_injective {L : Language.{u, v}} {α β : Type*} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (Term.relabel (L := L) f) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var x₁ =>
    cases t₂ with
    | var x₂ =>
      simp only [Term.relabel, Term.var.injEq] at h
      exact congrArg Term.var (hf h)
    | func _ _ => simp only [Term.relabel, reduceCtorEq] at h
  | func f₁ ts₁ ih =>
    cases t₂ with
    | var _ => simp only [Term.relabel, reduceCtorEq] at h
    | func f₂ ts₂ =>
      simp only [Term.relabel, Term.func.injEq] at h
      rcases h with ⟨rfl, hEq, hts⟩
      cases hEq
      have hts' : ts₁ = ts₂ := funext fun i ↦ ih i (congrFun (eq_of_heq hts) i)
      exact congrArg (Term.func f₁) hts'

/-- Domain equivalence between `canonicalQS4Carrier` and `canonicalQS4SubsetCarrier`. -/
noncomputable def canonicalEquivDom {L : Language.{u, v}} {V : Type u'}
    (w : CanonicalWorld L V) :
    (canonicalQS4Carrier L V).domain w ≃
      (canonicalQS4SubsetCarrier L V).toModalKripkeCarrier.domain w where
  toFun t := ⟨(t : L.Term (VarTower L V w.layer)).relabel (varTowerToLimit w.layer), t, rfl⟩
  invFun d := d.2.choose
  left_inv t := by
    apply term_relabel_injective (varTowerToLimit_injective w.layer)
    exact (⟨(t : L.Term (VarTower L V w.layer)), rfl⟩ :
      ∃ t₀, t₀.relabel (varTowerToLimit w.layer) =
        (t : L.Term (VarTower L V w.layer)).relabel (varTowerToLimit w.layer)).choose_spec
  right_inv d := Subtype.ext d.2.choose_spec

private lemma canonicalEquivDom_apply_left {L : Language.{u, v}} {V : Type u'}
    (w : CanonicalWorld L V) (t : (canonicalQS4Carrier L V).domain w) :
    (canonicalEquivDom w t).2.choose = t := by
  apply term_relabel_injective (varTowerToLimit_injective w.layer)
  exact (canonicalEquivDom w t).2.choose_spec

private lemma canonicalEquivDom_realizeTerm {L : Language.{u, v}} {V : Type u'}
    (w : CanonicalWorld L V) {α : Type*} {n : ℕ} (ν : α → (canonicalQS4Carrier L V).domain w)
    (a : Fin n → (canonicalQS4Carrier L V).domain w) (t : L.Term (α ⊕ Fin n)) :
    (canonicalQS4SubsetCarrier L V).toModalKripkeCarrier.realizeTerm w
        (canonicalEquivDom w ∘ ν) (canonicalEquivDom w ∘ a) t =
      canonicalEquivDom w ((canonicalQS4Carrier L V).realizeTerm w ν a t) := by
  induction t with
  | var z => rcases z with x | i <;> rfl
  | func f ts ih =>
    simp only [ModalKripkeCarrier.realizeTerm_func]
    apply Subtype.ext
    change Term.func f (fun i ↦
        ((canonicalQS4SubsetCarrier L V).toModalKripkeCarrier.realizeTerm w
          (canonicalEquivDom w ∘ ν) (canonicalEquivDom w ∘ a) (ts i)).1) =
      Term.relabel (varTowerToLimit w.layer)
        (Term.func f (fun i ↦ (canonicalQS4Carrier L V).realizeTerm w ν a (ts i)))
    simp only [Term.relabel]
    exact congrArg (Term.func f) (funext fun i ↦ congrArg Subtype.val (ih i))

/-- Satisfaction in `canonicalQS4Carrier` agrees with `canonicalQS4SubsetCarrier`. -/
theorem canonicalQS4_satisfies_iff_subset {L : Language.{u, v}} {V : Type u'}
    {α : Type*} {n : ℕ} (w : CanonicalWorld L V)
    (ν : α → (canonicalQS4Carrier L V).domain w)
    (a : Fin n → (canonicalQS4Carrier L V).domain w) (φ : BoundedFormula L α n) :
    (canonicalQS4Carrier L V).Satisfies w ν a φ ↔
      (canonicalQS4SubsetCarrier L V).toModalKripkeCarrier.Satisfies w
        (canonicalEquivDom w ∘ ν) (canonicalEquivDom w ∘ a) φ := by
  induction φ generalizing w with
  | falsum => exact Iff.rfl
  | rel R ts =>
    simp only [ModalKripkeCarrier.satisfies_rel]
    have harg : ∀ i, (((canonicalQS4SubsetCarrier L V).toModalKripkeCarrier.realizeTerm w
        (canonicalEquivDom w ∘ ν) (canonicalEquivDom w ∘ a) (ts i)).2.choose).relabel
          (Sum.inl : VarTower L V w.layer → VarTower L V w.layer ⊕ Fin 0) =
        (((canonicalQS4Carrier L V).realizeTerm w ν a (ts i)) :
          L.Term (VarTower L V w.layer)).relabel Sum.inl := by
      intro i
      rw [canonicalEquivDom_realizeTerm, canonicalEquivDom_apply_left]
    dsimp only [canonicalQS4Carrier, canonicalQS4SubsetCarrier]
    exact iff_of_eq (congrArg (· ∈ w.formulas)
      (congrArg (BoundedFormula.rel R) (funext fun i ↦ (harg i).symm)))
  | imp φ ψ ihφ ihψ =>
    simp only [ModalKripkeCarrier.satisfies_imp, ihφ w ν a, ihψ w ν a]
  | all φ ih =>
    simp only [ModalKripkeCarrier.satisfies_all]
    have hsnoc : ∀ d, canonicalEquivDom w ∘ Fin.snoc a d =
        Fin.snoc (canonicalEquivDom w ∘ a) (canonicalEquivDom w d) := fun d ↦
      funext (Fin.lastCases (by simp) fun j ↦ by simp)
    constructor
    · intro h d
      have hd := h ((canonicalEquivDom w).symm d)
      rw [ih w ν _] at hd
      rw [hsnoc] at hd
      simpa [(canonicalEquivDom w).apply_symm_apply d] using hd
    · intro h d
      have hd := h (canonicalEquivDom w d)
      rw [← hsnoc] at hd
      exact (ih w ν _).mpr hd
  | box φ ih =>
    simp only [ModalKripkeCarrier.satisfies_box]
    have htr : ∀ {u : CanonicalWorld L V} (hwu : (w, u) ∈ (canonicalQS4Carrier L V).rel),
        (canonicalQS4SubsetCarrier L V).toModalKripkeCarrier.trans hwu ∘ canonicalEquivDom w =
          canonicalEquivDom u ∘ (canonicalQS4Carrier L V).trans hwu := by
      intro u hwu; funext t
      apply Subtype.ext
      dsimp only [canonicalQS4Carrier] at t
      change (t : L.Term (VarTower L V w.layer)).relabel (varTowerToLimit w.layer) =
        ((t : L.Term (VarTower L V w.layer)).relabel (varTowerCast hwu.choose)).relabel
          (varTowerToLimit u.layer)
      rw [Term.relabel_relabel, varTowerToLimit_comp_cast]
    constructor
    · intro h u hwu
      have hu := (ih u _ _).mp (h hwu)
      rwa [← Function.comp_assoc _ _ ν, ← Function.comp_assoc _ _ a, ← htr hwu] at hu
    · intro h u hwu
      have hu := h hwu
      rw [← Function.comp_assoc _ _ ν, ← Function.comp_assoc _ _ a, htr hwu] at hu
      exact (ih u _ _).mpr hu

private lemma split_box_exists_list {L : Language.{u, v}} {V : Type u'}
    (w : CanonicalWorld L V) (ψ : Formula L (VarTower L V w.layer)) :
    let ι₀ := towerCastToLayerZero (L := L) (V := V) w.layer
    ∀ ls : List (Formula L (Layer L V (w.layer + 1) 0)),
      (∀ σ ∈ ls, σ ∈ ({σ | ∃ θ : Formula L (VarTower L V w.layer),
          θ.box ∈ w.formulas ∧ σ = θ.relabel ι₀} ∪ {(ψ.relabel ι₀).neg})) →
      ∃ θs : List (Formula L (VarTower L V w.layer)),
        (∀ θ ∈ θs, θ.box ∈ w.formulas) ∧
        ∀ σ ∈ ls, σ = (ψ.relabel ι₀).neg ∨ ∃ θ ∈ θs, σ = θ.relabel ι₀
  | [], _ => ⟨[], fun _ hm ↦ False.elim (List.not_mem_nil hm),
      fun _ hm ↦ False.elim (List.not_mem_nil hm)⟩
  | σ :: ls, hls => by
    obtain ⟨θs, hθs, hcov⟩ := split_box_exists_list w ψ ls
      fun τ hτ ↦ hls τ (List.mem_cons_of_mem σ hτ)
    rcases hls σ List.mem_cons_self with ⟨θ, hθ, rfl⟩ | hneg
    · refine ⟨θ :: θs, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
      · rcases List.mem_cons.mp hτ with rfl | hτ'
        · exact hθ
        · exact hθs τ hτ'
      · rcases List.mem_cons.mp hτ with rfl | hτ'
        · exact Or.inr ⟨θ, List.mem_cons_self, rfl⟩
        · rcases hcov τ hτ' with h1 | ⟨θ', hθ', rfl⟩
          · exact Or.inl h1
          · exact Or.inr ⟨θ', List.mem_cons_of_mem θ hθ', rfl⟩
    · refine ⟨θs, hθs, fun τ hτ ↦ ?_⟩
      rcases List.mem_cons.mp hτ with rfl | hτ'
      · exact Or.inl (Set.mem_singleton_iff.mp hneg)
      · exact hcov τ hτ'

/-- Box existence in `canonicalQS4Carrier`: if `□ψ ∉ w.formulas`, there exists an accessible
world `u` at layer `w.layer + 1` with `ψ.relabel (varTowerCast hwu.choose) ∉ u.formulas`. -/
theorem canonical_box_exists {L : Language.{u, v}} {V : Type u'} (w : CanonicalWorld L V)
    {ψ : Formula L (VarTower L V w.layer)} (hnot : ψ.box ∉ w.formulas) :
    ∃ (u : CanonicalWorld L V) (hwu : (w, u) ∈ (canonicalQS4Carrier L V).rel),
      ψ.relabel (varTowerCast hwu.choose) ∉ u.formulas := by
  let ι₀ : VarTower L V w.layer → Layer L V (w.layer + 1) 0 := towerCastToLayerZero w.layer
  let Γ₀ : Set (Formula L (Layer L V (w.layer + 1) 0)) :=
    {σ | ∃ θ : Formula L (VarTower L V w.layer), θ.box ∈ w.formulas ∧ σ = θ.relabel ι₀} ∪
      {(ψ.relabel ι₀).neg}
  have hcons : IsOpenConsistentQS4 Γ₀ := by
    intro hbot
    rcases hbot with ⟨fs, hfs, hp⟩
    obtain ⟨θs, hθs, hcov⟩ := split_box_exists_list w ψ fs hfs
    have himp_pos : BoundedFormula.ProvableS4 (∅ : Set (Formula L (Layer L V (w.layer + 1) 0)))
        ((BoundedFormula.bigAnd (θs.map (BoundedFormula.relabel ι₀))).imp (ψ.relabel ι₀)) := by
      have hbig : BoundedFormula.ProvableS4 (∅ : Set (Formula L (Layer L V (w.layer + 1) 0)))
          (((BoundedFormula.bigAnd (θs.map (BoundedFormula.relabel ι₀))).and
            (ψ.relabel ι₀).neg).imp (BoundedFormula.bigAnd fs)) := by
        apply provable_imp_bigAnd
        intro σ hσ
        rcases hcov σ hσ with rfl | ⟨θ, hθ, rfl⟩
        · exact provable_and_snd _ _
        · exact .imp_trans (provable_and_fst _ _)
            (provable_bigAnd_imp_mem (List.mem_map.mpr ⟨θ, hθ, rfl⟩))
      have hbot' := BoundedFormula.Provable.imp_trans hbig hp
      have hcomb := modal_taut (S := modalS4) (A := ∅)
        ![BoundedFormula.bigAnd (θs.map (BoundedFormula.relabel ι₀)), ψ.relabel ι₀]
        ((((((pvQ 0).imp (((pvQ 1).imp .bot).imp .bot))).imp .bot).imp .bot).imp
          ((pvQ 0).imp (pvQ 1))) (by decide)
      exact .mp hcomb hbot'
    have himp_w : BoundedFormula.ProvableS4 (∅ : Set (Formula L (VarTower L V w.layer)))
        ((BoundedFormula.bigAnd θs).imp ψ) := by
      rw [BoundedFormula.provableS4_def] at himp_pos ⊢
      apply BoundedFormula.provable_of_relabel_inj (S := modalS4)
        (towerCastToLayerZero_injective w.layer)
      simpa only [BoundedFormula.relabel_imp, BoundedFormula.relabel_bigAnd] using himp_pos
    have hbox_w : BoundedFormula.ProvableS4 (∅ : Set (Formula L (VarTower L V w.layer)))
        ((BoundedFormula.bigAnd (θs.map BoundedFormula.box)).imp ψ.box) :=
      .imp_trans (provable_bigAnd_map_box_imp_box θs)
        (BoundedFormula.Provable.box_mono himp_w)
    have hbox_der : OpenDerivableQS4 w.formulas ψ.box :=
      ⟨θs.map BoundedFormula.box, fun σ hσ ↦ by
        rcases List.mem_map.mp hσ with ⟨θ, hθ, rfl⟩
        exact hθs θ hθ, hbox_w⟩
    exact hnot ((w.maxConsistent.openDerivable_iff_mem).mp hbox_der)
  obtain ⟨Δ, hΓ₀Δ, hΔmax, hΔwit⟩ := henkin_extend_qs4 (w.layer + 1) hcons
  let u : CanonicalWorld L V := ⟨w.layer + 1, Δ, hΔmax, hΔwit⟩
  have hcast : layerToTower (w.layer + 1) 0 ∘ ι₀ = varTowerCast (Nat.le_succ w.layer) := rfl
  have hwu : (w, u) ∈ (canonicalQS4Carrier L V).rel := by
    refine ⟨Nat.le_succ w.layer, fun θ hθ ↦ ?_⟩
    have hmem := hΓ₀Δ ⟨θ.relabel ι₀, Or.inl ⟨θ, hθ, rfl⟩, rfl⟩
    dsimp only at hmem
    rwa [BoundedFormula.relabel_relabel, hcast] at hmem
  have hψ_not : ψ.relabel (varTowerCast hwu.choose) ∉ u.formulas := by
    have hneg_mem : (ψ.relabel (varTowerCast hwu.choose)).neg ∈ u.formulas := by
      have hmem := hΓ₀Δ ⟨(ψ.relabel ι₀).neg, Or.inr rfl, rfl⟩
      dsimp only at hmem
      rwa [BoundedFormula.relabel_neg, BoundedFormula.relabel_relabel, hcast] at hmem
    exact (u.maxConsistent.neg_mem_iff_not_mem).mp hneg_mem
  exact ⟨u, hwu, hψ_not⟩

private lemma realizeTerm_canonical {L : Language.{u, v}} {V : Type u'}
    (w : CanonicalWorld L V) {α : Type*} {n : ℕ}
    (ν : α → (canonicalQS4Carrier L V).domain w)
    (a : Fin n → (canonicalQS4Carrier L V).domain w) (t : L.Term (α ⊕ Fin n)) :
    (canonicalQS4Carrier L V).realizeTerm w ν a t = t.subst (Sum.elim ν a) := by
  induction t with
  | var z => rcases z with x | i <;> rfl
  | func f ts ih =>
    simp only [ModalKripkeCarrier.realizeTerm_func, Term.subst]
    exact congrArg (Term.func f) (funext ih)

private lemma termSubstBound_eq_subst {L : Language.{u, v}} {α : Type*} {m n : ℕ}
    (ρ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin n)) :
    BoundedFormula.termSubstBound ρ t = t.subst (BoundedFormula.substBoundVar ρ) := rfl

private lemma termSubstBound_subst_inl {L : Language.{u, v}} {α : Type*} {β : Type*} {n : ℕ}
    (ν : α → L.Term β) (a : Fin n → L.Term β) (t : L.Term (α ⊕ Fin n)) :
    BoundedFormula.termSubstBound (fun i ↦ ((a i).relabel Sum.inl : L.Term (β ⊕ Fin 0)))
        (t.subst (Sum.elim (Term.relabel (Sum.inl : β → β ⊕ Fin n) ∘ ν) (Term.var ∘ Sum.inr))) =
      ((t.subst (Sum.elim ν a)).relabel Sum.inl : L.Term (β ⊕ Fin 0)) := by
  induction t with
  | var z =>
    rcases z with x | i
    · simp only [Term.subst, Sum.elim_inl, Function.comp_def, termSubstBound_eq_subst]
      rw [Term.subst_relabel, Term.relabel_eq_subst]
      rfl
    · rfl
  | func f ts ih =>
    simp only [Term.subst, BoundedFormula.termSubstBound_func, Term.relabel]
    exact congrArg (Term.func f) (funext ih)

private lemma canonical_all_subst_aux {L : Language.{u, v}} {α : Type*} {β : Type*} {n : ℕ}
    (ν : α → L.Term β) (a : Fin n → L.Term β)
    (φ : BoundedFormula L α (n + 1)) (d : L.Term β) :
    (((φ.subst ν).substBound (Fin.snoc
        (fun i : Fin n ↦ ((a i).relabel Sum.inl).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last 0))))).substLast (d.relabel Sum.inl)) =
      (φ.subst ν).substBound
        (fun i ↦ Term.relabel (Sum.inl : β → β ⊕ Fin 0)
          ((Fin.snoc a d : Fin (n + 1) → L.Term β) i)) := by
  rw [BoundedFormula.substLast_eq_substBound, BoundedFormula.substBound_substBound]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    rw [BoundedFormula.termSubstBound_var_inr]
    simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc, termSubstBound_eq_subst]
    rw [Term.relabel_relabel, Term.subst_relabel]
    conv_rhs => rw [Term.relabel_eq_subst]
    congr 1

private lemma canonical_rel_subst {L : Language.{u, v}} {V : Type u'} {α : Type*} {k m n : ℕ}
    (ν : α → L.Term (VarTower L V k)) (a : Fin n → L.Term (VarTower L V k))
    (φ : BoundedFormula L α n) (h : k ≤ m) :
    (φ.subst (Term.relabel (varTowerCast h) ∘ ν)).substBound
        (fun i ↦ Term.relabel (Sum.inl : VarTower L V m → VarTower L V m ⊕ Fin 0)
          (Term.relabel (varTowerCast h) (a i))) =
      ((φ.subst ν).substBound (fun i ↦ Term.relabel Sum.inl (a i))).relabel
        (varTowerCast h) := by
  rw [show Term.relabel (varTowerCast h) ∘ ν = fun x ↦ (ν x).relabel (varTowerCast h) from rfl,
    ← BoundedFormula.relabel_subst, BoundedFormula.relabel_substBound]
  congr 1; funext i
  simp only [Term.relabel_relabel]; rfl

private theorem canonical_truth_lemma_gen {L : Language.{u, v}} {V : Type u'} {α : Type*} :
    ∀ {n : ℕ} (φ : BoundedFormula L α n) (w : CanonicalWorld L V)
      (ν : α → (canonicalQS4Carrier L V).domain w)
      (a : Fin n → (canonicalQS4Carrier L V).domain w),
      (canonicalQS4Carrier L V).Satisfies w ν a φ ↔
        ((φ.subst (ν : α → L.Term (VarTower L V w.layer))).substBound
          (fun i ↦ Term.relabel Sum.inl (a i : L.Term (VarTower L V w.layer)))) ∈ w.formulas
  | _, .falsum, w, _, _ => by
    rw [ModalKripkeCarrier.satisfies_falsum]
    exact ⟨False.elim, w.maxConsistent.not_falsum_mem⟩
  | _, .rel R ts, w, ν, a => by
    rw [ModalKripkeCarrier.satisfies_rel]
    have hrt : ∀ i, (canonicalQS4Carrier L V).realizeTerm w ν a (ts i) =
        (ts i).subst (Sum.elim (ν : α → L.Term (VarTower L V w.layer)) a) :=
      fun i ↦ realizeTerm_canonical w ν a (ts i)
    simp_rw [hrt]
    dsimp only [canonicalQS4Carrier] at ν a ⊢
    rw [BoundedFormula.subst_rel, BoundedFormula.substBound_rel]
    refine iff_of_eq (congrArg (· ∈ w.formulas)
      (congrArg (BoundedFormula.rel R) (funext fun i ↦ ?_)))
    exact (termSubstBound_subst_inl ν a (ts i)).symm
  | _, .imp φ ψ, w, ν, a => by
    rw [ModalKripkeCarrier.satisfies_imp, canonical_truth_lemma_gen φ w ν a,
      canonical_truth_lemma_gen ψ w ν a]
    dsimp only [canonicalQS4Carrier] at ν a ⊢
    rw [BoundedFormula.subst_imp, BoundedFormula.substBound_imp, w.maxConsistent.imp_mem_iff]
  | _, .all φ, w, ν, a => by
    rw [ModalKripkeCarrier.satisfies_all]
    dsimp only [canonicalQS4Carrier] at ν a ⊢
    rw [BoundedFormula.subst_all, BoundedFormula.substBound_all, Fin.last_zero,
      w.maxConsistent.all_mem_iff_forall_substLast w.forallWitnessed]
    constructor
    · intro h d
      have hd := (canonical_truth_lemma_gen φ w ν (Fin.snoc a d)).mp (h d)
      dsimp only [canonicalQS4Carrier] at hd
      rwa [← canonical_all_subst_aux ν a φ d] at hd
    · intro h d
      refine (canonical_truth_lemma_gen φ w ν (Fin.snoc a d)).mpr ?_
      dsimp only [canonicalQS4Carrier]
      rw [← canonical_all_subst_aux ν a φ d]
      exact h d
  | _, .box φ, w, ν, a => by
    rw [ModalKripkeCarrier.satisfies_box]
    dsimp only [canonicalQS4Carrier] at ν a ⊢
    rw [BoundedFormula.subst_box, BoundedFormula.substBound_box]
    let ψ : Formula L (VarTower L V w.layer) :=
      (φ.subst ν).substBound (fun i ↦ Term.relabel Sum.inl (a i))
    constructor
    · intro h
      by_contra hnot
      obtain ⟨u, hwu, hψu⟩ := canonical_box_exists w hnot
      have hsat := h hwu
      have hmem := (canonical_truth_lemma_gen φ u _ _).mp hsat
      have hmem' : (φ.subst (Term.relabel (varTowerCast hwu.choose) ∘ ν)).substBound
          (fun i ↦ Term.relabel Sum.inl (Term.relabel (varTowerCast hwu.choose) (a i))) ∈
          u.formulas := hmem
      rw [canonical_rel_subst ν a φ hwu.choose] at hmem'
      exact hψu hmem'
    · intro hbox u hwu
      have hmem : ψ.relabel (varTowerCast hwu.choose) ∈ u.formulas := hwu.choose_spec ψ hbox
      rw [← canonical_rel_subst ν a φ hwu.choose] at hmem
      exact (canonical_truth_lemma_gen φ u _ _).mpr hmem

/-- Truth lemma for `canonicalQS4Carrier`: satisfaction of any bounded formula at `(k, Γ)`
under term assignments `(ν, a)` holds iff `(φ.subst ν).substBound (a · .relabel .inl) ∈ Γ`. -/
theorem canonical_truth_lemma {L : Language.{u, v}} {V : Type u'} {n : ℕ}
    (w : CanonicalWorld L V)
    (ν : VarTower L V w.layer → (canonicalQS4Carrier L V).domain w)
    (a : Fin n → (canonicalQS4Carrier L V).domain w)
    (φ : BoundedFormula L (VarTower L V w.layer) n) :
    (canonicalQS4Carrier L V).Satisfies w ν a φ ↔
      ((φ.subst ν).substBound (fun i ↦ Term.relabel Sum.inl (a i))) ∈ w.formulas :=
  canonical_truth_lemma_gen φ w ν a

lemma canonical_truth_lemma_formula {L : Language.{u, v}} {V : Type u'}
    (w : CanonicalWorld L V) (φ : Formula L (VarTower L V w.layer)) :
    (canonicalQS4Carrier L V).Satisfies w
        (Term.var : VarTower L V w.layer → (canonicalQS4Carrier L V).domain w) Fin.elim0 φ ↔
      φ ∈ w.formulas := by
  have h := canonical_truth_lemma w Term.var Fin.elim0 φ
  have hsb : (φ.subst Term.var).substBound
      (fun i : Fin 0 ↦
        Term.relabel (Sum.inl : VarTower L V w.layer → VarTower L V w.layer ⊕ Fin 0)
          (Fin.elim0 i)) = φ := by
    rw [BoundedFormula.subst_var]
    conv_rhs => rw [← BoundedFormula.substBound_id φ]
    congr 1; funext i; exact Fin.elim0 i
  convert h using 2
  exact hsb.symm

end CanonicalModel

/-! ### 4. Strong Local and Global Kripke Completeness of $\mathbf{QS4}$ -/

section CompletenessTheorems

private lemma satisfiable_bigAnd_of_set {L : Language.{u, v}} {V : Type u'}
    {W : Type w} (M : ModalKripkeCarrier.{u, v, w, z} L W) (w : W) (ν : V → M.domain w)
    {Γ : Set (Formula L V)} (hΓ : ∀ ψ ∈ Γ, M.Satisfies w ν Fin.elim0 ψ) :
    ∀ {fs : List (Formula L V)}, (∀ σ ∈ fs, σ ∈ Γ) →
      M.Satisfies w ν Fin.elim0 (BoundedFormula.bigAnd fs)
  | [], _ => (ModalKripkeCarrier.satisfies_top M w ν Fin.elim0).mpr trivial
  | σ :: fs, hfs =>
    (ModalKripkeCarrier.satisfies_and M w ν Fin.elim0 σ (BoundedFormula.bigAnd fs)).mpr
      ⟨hΓ σ (hfs σ List.mem_cons_self),
        satisfiable_bigAnd_of_set M w ν hΓ (fs := fs)
          fun τ hτ ↦ hfs τ (List.mem_cons_of_mem σ hτ)⟩

private lemma split_canonical_open_list {L : Language.{u, v}} {V : Type u'}
    (Γ : Set (Formula L V)) (φ : Formula L V) :
    let ι₀ := baseToLayerZero (L := L) (V := V)
    ∀ ls : List (Formula L (Layer L V 0 0)),
      (∀ σ ∈ ls, σ ∈ ((fun ψ ↦ ψ.relabel ι₀) '' Γ ∪ {(φ.relabel ι₀).neg})) →
      ∃ ψs : List (Formula L V), (∀ ψ ∈ ψs, ψ ∈ Γ) ∧
        ∀ σ ∈ ls, σ = (φ.relabel ι₀).neg ∨ ∃ ψ ∈ ψs, σ = ψ.relabel ι₀
  | [], _ => ⟨[], fun _ hm ↦ False.elim (List.not_mem_nil hm),
      fun _ hm ↦ False.elim (List.not_mem_nil hm)⟩
  | σ :: ls, hls => by
    obtain ⟨ψs, hψs, hcov⟩ := split_canonical_open_list Γ φ ls
      fun τ hτ ↦ hls τ (List.mem_cons_of_mem σ hτ)
    rcases hls σ List.mem_cons_self with ⟨ψ, hψ, rfl⟩ | hneg
    · refine ⟨ψ :: ψs, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
      · rcases List.mem_cons.mp hτ with rfl | hτ'
        · exact hψ
        · exact hψs τ hτ'
      · rcases List.mem_cons.mp hτ with rfl | hτ'
        · exact Or.inr ⟨ψ, List.mem_cons_self, rfl⟩
        · rcases hcov τ hτ' with h1 | ⟨ψ', hψ', rfl⟩
          · exact Or.inl h1
          · exact Or.inr ⟨ψ', List.mem_cons_of_mem ψ hψ', rfl⟩
    · refine ⟨ψs, hψs, fun τ hτ ↦ ?_⟩
      rcases List.mem_cons.mp hτ with rfl | hτ'
      · exact Or.inl (Set.mem_singleton_iff.mp hneg)
      · exact hcov τ hτ'

private lemma openDerivableQS4_of_canonical_entails {L : Language.{u, v}} {V : Type u'}
    (Γ : Set (Formula L V)) (φ : Formula L V)
    (hent : ∀ (w : CanonicalWorld L V) (ν : V → (canonicalQS4Carrier L V).domain w),
      (∀ ψ ∈ Γ, (canonicalQS4Carrier L V).Satisfies w ν Fin.elim0 ψ) →
        (canonicalQS4Carrier L V).Satisfies w ν Fin.elim0 φ) :
    OpenDerivableQS4 Γ φ := by
  by_contra hnot
  let ι₀ : V → Layer L V 0 0 := baseToLayerZero
  let Γ₀ : Set (Formula L (Layer L V 0 0)) :=
    (fun ψ ↦ ψ.relabel ι₀) '' Γ ∪ {(φ.relabel ι₀).neg}
  have hcons : IsOpenConsistentQS4 Γ₀ := by
    intro ⟨fs, hfs, hp⟩
    obtain ⟨ψs, hψs, hcov⟩ := split_canonical_open_list Γ φ fs hfs
    have himp : BoundedFormula.ProvableS4 (∅ : Set (Formula L (Layer L V 0 0)))
        ((BoundedFormula.bigAnd (ψs.map (BoundedFormula.relabel ι₀))).imp (φ.relabel ι₀)) := by
      have hbig : BoundedFormula.ProvableS4 (∅ : Set (Formula L (Layer L V 0 0)))
          (((BoundedFormula.bigAnd (ψs.map (BoundedFormula.relabel ι₀))).and
            (φ.relabel ι₀).neg).imp (BoundedFormula.bigAnd fs)) := by
        apply provable_imp_bigAnd
        intro σ hσ
        rcases hcov σ hσ with rfl | ⟨ψ, hψ, rfl⟩
        · exact provable_and_snd _ _
        · exact .imp_trans (provable_and_fst _ _)
            (provable_bigAnd_imp_mem (List.mem_map.mpr ⟨ψ, hψ, rfl⟩))
      have hbot' := BoundedFormula.Provable.imp_trans hbig hp
      have hcomb := modal_taut (S := modalS4) (A := ∅)
        ![BoundedFormula.bigAnd (ψs.map (BoundedFormula.relabel ι₀)), φ.relabel ι₀]
        ((((((pvQ 0).imp (((pvQ 1).imp .bot).imp .bot))).imp .bot).imp .bot).imp
          ((pvQ 0).imp (pvQ 1))) (by decide)
      exact .mp hcomb hbot'
    have himp₀ : BoundedFormula.ProvableS4 (∅ : Set (Formula L V))
        ((BoundedFormula.bigAnd ψs).imp φ) := by
      rw [BoundedFormula.provableS4_def] at himp ⊢
      apply BoundedFormula.provable_of_relabel_inj (S := modalS4) baseToLayerZero_injective
      simpa only [BoundedFormula.relabel_imp, BoundedFormula.relabel_bigAnd] using himp
    exact hnot ⟨ψs, hψs, himp₀⟩
  obtain ⟨Δ, hΓ₀Δ, hΔmax, hΔwit⟩ := henkin_extend_qs4 0 hcons
  let w₀ : CanonicalWorld L V := ⟨0, Δ, hΔmax, hΔwit⟩
  let ν₀ : V → (canonicalQS4Carrier L V).domain w₀ := fun v ↦ Term.var (.inl v)
  have hsat_Γ : ∀ ψ ∈ Γ, (canonicalQS4Carrier L V).Satisfies w₀ ν₀ Fin.elim0 ψ := by
    intro ψ hψ
    have hmem := hΓ₀Δ ⟨ψ.relabel ι₀, Or.inl ⟨ψ, hψ, rfl⟩, rfl⟩
    dsimp only at hmem
    have heq : layerToTower 0 0 ∘ ι₀ = Sum.inl := rfl
    rw [BoundedFormula.relabel_relabel, heq] at hmem
    have hsat := (canonical_truth_lemma_formula w₀ (ψ.relabel Sum.inl)).mpr hmem
    exact (ModalKripkeCarrier.satisfies_relabel (canonicalQS4Carrier L V) w₀
      (Sum.inl : V → VarTower L V w₀.layer)
      (Term.var : VarTower L V w₀.layer → (canonicalQS4Carrier L V).domain w₀) Fin.elim0 ψ).mp
      hsat
  have hsat_φ := hent w₀ ν₀ hsat_Γ
  have hmem_neg := hΓ₀Δ ⟨(φ.relabel ι₀).neg, Or.inr rfl, rfl⟩
  dsimp only at hmem_neg
  have heq : layerToTower 0 0 ∘ ι₀ = Sum.inl := rfl
  rw [BoundedFormula.relabel_neg, BoundedFormula.relabel_relabel, heq] at hmem_neg
  have hnot_mem : φ.relabel Sum.inl ∉ w₀.formulas :=
    (w₀.maxConsistent.neg_mem_iff_not_mem).mp hmem_neg
  have hsat_relabel : (canonicalQS4Carrier L V).Satisfies w₀
      (Term.var : VarTower L V w₀.layer → (canonicalQS4Carrier L V).domain w₀) Fin.elim0
      (φ.relabel (Sum.inl : V → VarTower L V w₀.layer)) :=
    (ModalKripkeCarrier.satisfies_relabel (canonicalQS4Carrier L V) w₀
      (Sum.inl : V → VarTower L V w₀.layer)
      (Term.var : VarTower L V w₀.layer → (canonicalQS4Carrier L V).domain w₀) Fin.elim0 φ).mpr
      hsat_φ
  exact hnot_mem ((canonical_truth_lemma_formula w₀ _).mp hsat_relabel)

/-- Strong local Kripke completeness of `QS4` (Hughes & Cresswell 1996): for arbitrary signature
`L` and arbitrary free-variable type `V`, `Γ ⊢^{open}_{QS4, V} φ ↔ Γ ⊨^{local}_{QS4} φ`. -/
theorem openDerivableQS4_iff_localEntailsQS4 {L : Language.{u, v}} {V : Type u'}
    (Γ : Set (Formula L V)) (φ : Formula L V) :
    OpenDerivableQS4 Γ φ ↔ LocalEntailsQS4.{u, u', v, max u v u', max u v u'} Γ φ := by
  constructor
  · rintro ⟨fs, hfs, hp⟩ W M _ w ν hΓ
    have hvalid := BoundedFormula.sound_qs4 hp M w ν Fin.elim0
    rw [ModalKripkeCarrier.satisfies_imp] at hvalid
    exact hvalid (satisfiable_bigAnd_of_set M w ν hΓ hfs)
  · intro hent
    exact openDerivableQS4_of_canonical_entails Γ φ fun w ν hΓ ↦
      hent (canonicalQS4Carrier L V) w ν hΓ

private lemma validIn_alls_iff {L : Language.{u, v}} {α : Type u'}
    {W : Type w} (M : ModalKripkeCarrier.{u, v, w, z} L W) :
    ∀ {n : ℕ} {φ : BoundedFormula L α n}, M.ValidIn φ.alls ↔ M.ValidIn φ
  | 0, _ => Iff.rfl
  | n + 1, φ => by
    rw [BoundedFormula.alls_succ, validIn_alls_iff M]
    constructor
    · intro h w ν a
      have ha : (Fin.snoc (a ∘ Fin.castSucc) (a (Fin.last n))) = a :=
        Fin.snoc_init_self a
      simpa [ha] using h w ν (a ∘ Fin.castSucc) (a (Fin.last n))
    · intro h w ν a d
      exact h w ν (Fin.snoc a d)

/-- Global Kripke completeness of `QS4` (Hughes & Cresswell 1996) at arbitrary bound depth `n`:
`∅ ⊢_QS4 φ ↔ ⊨_QS4 φ`. -/
theorem provableS4_iff_validQS4 {L : Language.{u, v}} {V : Type u'} {n : ℕ}
    (φ : BoundedFormula L V n) :
    BoundedFormula.ProvableS4 (∅ : Set (Formula L V)) φ ↔
      ValidQS4.{u, u', v, max u v u', max u v u'} φ := by
  constructor
  · exact BoundedFormula.sound_qs4
  · intro hval
    rw [BoundedFormula.provableS4_def, ← BoundedFormula.provable_alls_iff]
    have hlocal : LocalEntailsQS4.{u, u', v, max u v u', max u v u'} ∅ φ.alls := by
      intro W M _ w ν _
      have hall := (validIn_alls_iff M).mpr (hval M)
      exact hall w ν Fin.elim0
    obtain ⟨fs, hfs, hp⟩ := (openDerivableQS4_iff_localEntailsQS4 ∅ φ.alls).mpr hlocal
    cases fs with
    | nil => exact .mp hp BoundedFormula.Provable.top
    | cons σ _ => exact False.elim (Set.notMem_empty σ (hfs σ List.mem_cons_self))

/-- Subset-inclusion global Kripke completeness of `QS4`: `∅ ⊢_QS4 φ` iff `φ` is valid in
all expanding-domain `SubsetKripkeCarrier` models with reflexive and transitive accessibility. -/
theorem provableS4_iff_validQS4_subset {L : Language.{u, v}} {V : Type u'} {n : ℕ}
    (φ : BoundedFormula L V n) :
    BoundedFormula.ProvableS4 (∅ : Set (Formula L V)) φ ↔
      ∀ {W : Type max u v u'} (M : SubsetKripkeCarrier.{u, v, max u v u', max u v u'} L W
          (L.Term (VarLimit L V))),
        (∀ w : W, (w, w) ∈ M.rel) →
        (∀ {w u v : W}, (w, u) ∈ M.rel → (u, v) ∈ M.rel → (w, v) ∈ M.rel) →
        M.toModalKripkeCarrier.ValidIn φ := by
  constructor
  · intro h W M hr ht
    have : IsQS4 M.toModalKripkeCarrier := M.isQS4 hr ht
    exact BoundedFormula.sound_qs4 h M.toModalKripkeCarrier
  · intro hsub
    rw [BoundedFormula.provableS4_def, ← BoundedFormula.provable_alls_iff]
    have hcan : OpenDerivableQS4 (∅ : Set (Formula L V)) φ.alls := by
      apply openDerivableQS4_of_canonical_entails ∅ φ.alls
      intro w ν _
      have hval := (validIn_alls_iff (canonicalQS4SubsetCarrier L V).toModalKripkeCarrier).mpr
        (hsub (canonicalQS4SubsetCarrier L V)
          (instIsQS4CanonicalQS4Carrier L V).rel_refl
          (instIsQS4CanonicalQS4Carrier L V).rel_trans)
      have hres := hval w (canonicalEquivDom w ∘ ν) Fin.elim0
      have he : canonicalEquivDom w ∘ Fin.elim0 = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rw [← he] at hres
      exact (canonicalQS4_satisfies_iff_subset w ν Fin.elim0 φ.alls).mpr hres
    obtain ⟨fs, hfs, hp⟩ := hcan
    cases fs with
    | nil => exact .mp hp BoundedFormula.Provable.top
    | cons σ _ => exact False.elim (Set.notMem_empty σ (hfs σ List.mem_cons_self))

end CompletenessTheorems

end QuantifiedModal

end PaperLib
