/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Intuitionistic.Predicate.Completeness.Conservativity
public import PaperLib.Logic.Intuitionistic.Predicate.Kripke
public import PaperLib.Logic.Modal.Quantified.Completeness.WitnessTower

import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.ModelTheory.Term.Substitution

/-!
# Strong and Global Kripke Completeness of First-Order Intuitionistic Predicate Logic (`∀INT`)

Establishes strong Kripke completeness and empty-context global Kripke completeness of
first-order intuitionistic predicate logic (`∀INT`) over expanding-domain Kripke models on
preorders, for an arbitrary first-order language `L : FirstOrder.Language.{u, v}` and an
arbitrary (possibly empty, finite, or uncountable) free-variable type `V : Type u'` under
standard Lean axioms:

1. **Open-Assumption `∀INT` Derivability and Prime Avoiding Extensions**: finite-conjunction open
   entailment `OpenDerivableIPC`, avoiding/deductively-closed/prime/`∃`-witnessed theories, open
   deduction (`openDerivableIPC_insert_iff`), and Zorn's-lemma prime avoiding extension
   (`exists_prime_avoiding_extension`).
2. **Polish-Prefix Cardinality Bounds and `ω`-Stage Henkin Saturation**: formula prefix injectivity
   over the layered witness tower (`VarTower L V k`, `LayerSubset L V k m`), conservativity
   retraction (`openDerivableIPC_relabel_inj`), and `ω`-stage Zorn–Henkin prime saturation
   (`henkin_extend_ipc`).
3. **Canonical Expanding-Domain Intuitionistic Term Kripke Model**: `CanonicalIntWorld`,
   `canonicalIntKripkeCarrier`, `IsIntKripke` validity, implication and universal witness lemmas
   (`canonical_imp_successor`, `canonical_all_successor`), and the truth lemma
   (`canonicalInt_truth_lemma`).
4. **Strong and Global Completeness**: `openDerivableIPC_iff_kripkeEntailsIPC`,
   `provable_iff_validInKripke`, and `intFOProvable_iff_validInKripke`.

## Main definitions

- `PaperLib.IntuitionisticPredicate.OpenDerivableIPC`, `IsAvoiding`, `IsDeductivelyClosed`,
  `IsPrime`, `IsExistsWitnessed`, `KripkeEntailsIPC`
- `PaperLib.IntuitionisticPredicate.CanonicalIntWorld`, `canonicalIntKripkeCarrier`

## Main results

- `PaperLib.IntuitionisticPredicate.openDerivableIPC_insert_iff`,
  `PaperLib.IntuitionisticPredicate.exists_prime_avoiding_extension`,
  `PaperLib.IntuitionisticPredicate.henkin_extend_ipc`
- `PaperLib.IntuitionisticPredicate.canonical_imp_successor`,
  `PaperLib.IntuitionisticPredicate.canonical_all_successor`,
  `PaperLib.IntuitionisticPredicate.canonicalInt_truth_lemma`
- `PaperLib.IntuitionisticPredicate.openDerivableIPC_iff_kripkeEntailsIPC`,
  `PaperLib.IntuitionisticPredicate.provable_iff_validInKripke`,
  `PaperLib.IntuitionisticPredicate.intFOProvable_iff_validInKripke`

## References

- R. H. Thomason, "On the strong semantical completeness of the intuitionistic predicate calculus",
  *Journal of Symbolic Logic* 33(1), 1968, 1–7, doi:10.2307/2270047.
- A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics: An Introduction*, Vol. I–II,
  North-Holland, 1988, doi:10.1016/s0049-237x(09)x7019-9.
- A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd ed., Cambridge University
  Press, 2000.

## Tags

intuitionistic predicate logic, Kripke completeness, Henkin construction, prime theory
-/

public section

universe u u' v w z

namespace PaperLib

namespace IntuitionisticPredicate

open FirstOrder FirstOrder.Language
open FirstOrder.Language.IntBoundedFormula
open QuantifiedModal (Sym VarTower VarLimit varTowerCast varTowerCast_refl varTowerCast_comp
  varTowerCast_injective varTowerToLimit LayerSubset Layer LayerDiff layerStep layerStep_injective
  layerToTower layerToTower_injective baseToLayerZero baseToLayerZero_injective
  towerCastToLayerZero symToLayerDiff natSym natSym_injective TermToken termPrefix
  termPrefix_append_inj list_map_termPrefix_append_inj card_list_le_sym card_termToken_le_sym
  card_layer_le_sym sym_le_card_layerDiff list_subset_chain_sUnion)

/-! ### 1. Open-Assumption Derivability, Primeness, and Prime Avoiding Extensions -/

section OpenDerivability

variable {L : Language.{u, v}} {α : Type u'}

/-- Open-assumption `∀INT` derivability `Γ ⊢^{open}_{IPC, α} φ`: there exists a finite list `fs`
of formulas in `Γ` such that `∅ ⊢ (bigAnd fs) → φ`. -/
@[expose] def OpenDerivableIPC (Γ : Set (L.IntFormula α)) (φ : L.IntFormula α) : Prop :=
  ∃ fs : List (L.IntFormula α), (∀ σ ∈ fs, σ ∈ Γ) ∧
    Provable (∅ : Set (L.IntFormula α)) ((bigAnd fs).imp φ)

/-- Target-avoidance predicate: `Γ` does not open-derive `ψ₀`. -/
@[expose] def IsAvoiding (Γ : Set (L.IntFormula α)) (ψ₀ : L.IntFormula α) : Prop :=
  ¬ OpenDerivableIPC Γ ψ₀

/-- Deductive closure of `Γ` under open-assumption `∀INT` derivability. -/
@[expose] def IsDeductivelyClosed (Γ : Set (L.IntFormula α)) : Prop :=
  ∀ θ : L.IntFormula α, OpenDerivableIPC Γ θ → θ ∈ Γ

/-- Disjunction primeness of `Γ`: `(θ₁ ∨ θ₂) ∈ Γ` implies `θ₁ ∈ Γ` or `θ₂ ∈ Γ`. -/
@[expose] def IsPrime (Γ : Set (L.IntFormula α)) : Prop :=
  ∀ θ₁ θ₂ : L.IntFormula α, θ₁.or θ₂ ∈ Γ → θ₁ ∈ Γ ∨ θ₂ ∈ Γ

/-- Existential witnessing property over `α`: every `(∃χ) ∈ Γ` has a witness `c : α` with
`χ.openVar c ∈ Γ`. -/
@[expose] def IsExistsWitnessed (Γ : Set (L.IntFormula α)) : Prop :=
  ∀ χ : L.IntBoundedFormula α 1, χ.ex ∈ Γ → ∃ c : α, χ.openVar c ∈ Γ

/-- Global/semantic Kripke entailment `Γ ⊨_{IPC} φ` over all valid expanding-domain intuitionistic
Kripke models. -/
@[expose] def KripkeEntailsIPC {V : Type u'} (Γ : Set (L.IntFormula V)) (φ : L.IntFormula V) :
    Prop :=
  ∀ ⦃W : Type w⦄ [Preorder W] (M : IntKripkeCarrier.{u, v, w, z} L W) [IsIntKripke M]
    (w : W) (v : V → M.domain w),
    (∀ θ ∈ Γ, M.Forces w v Fin.elim0 θ) → M.Forces w v Fin.elim0 φ

private lemma provable_bigAnd_imp_mem {Ax : Set (L.IntFormula α)} {n : ℕ} :
    ∀ {fs : List (L.IntBoundedFormula α n)} {φ : L.IntBoundedFormula α n},
      φ ∈ fs → Provable Ax ((bigAnd fs).imp φ)
  | _ :: _, _, .head _ => .propC1 _ _
  | _ :: _, _, .tail _ hmem =>
      Provable.imp_trans (.propC2 _ _) (provable_bigAnd_imp_mem hmem)

private lemma provable_imp_bigAnd {Ax : Set (L.IntFormula α)} {n : ℕ}
    {χ : L.IntBoundedFormula α n} :
    ∀ {fs : List (L.IntBoundedFormula α n)},
      (∀ φ ∈ fs, Provable Ax (χ.imp φ)) → Provable Ax (χ.imp (bigAnd fs))
  | [], _ => .mp (.propI1 _ _) Provable.top
  | φ :: _fs, hfs =>
      Provable.imp_and_iff.mpr
        ⟨hfs φ (.head _), provable_imp_bigAnd fun ψ hψ ↦ hfs ψ (.tail _ hψ)⟩

private lemma provable_bigAnd_imp_bigAnd {Ax : Set (L.IntFormula α)} {n : ℕ}
    {fs₁ fs₂ : List (L.IntBoundedFormula α n)} (hsub : ∀ φ ∈ fs₂, φ ∈ fs₁) :
    Provable Ax ((bigAnd fs₁).imp (bigAnd fs₂)) :=
  provable_imp_bigAnd fun φ hφ ↦ provable_bigAnd_imp_mem (hsub φ hφ)

/-- Membership `φ ∈ Γ` implies `Γ ⊢^{open}_{IPC} φ`. -/
theorem OpenDerivableIPC.hyp {Γ : Set (L.IntFormula α)} {φ : L.IntFormula α} (h : φ ∈ Γ) :
    OpenDerivableIPC Γ φ :=
  ⟨[φ], fun _ hm ↦ by rcases List.mem_singleton.mp hm with rfl; exact h, .propC1 _ _⟩

/-- Any theorem `∅ ⊢ φ` is open-derivable from any `Γ`. -/
theorem OpenDerivableIPC.of_provable {Γ : Set (L.IntFormula α)} {φ : L.IntFormula α}
    (h : Provable (∅ : Set (L.IntFormula α)) φ) : OpenDerivableIPC Γ φ :=
  ⟨[], fun _ hm ↦ False.elim (List.not_mem_nil hm), .mp (.propI1 φ _) h⟩

/-- Modus ponens for open-assumption `∀INT` derivability. -/
theorem OpenDerivableIPC.mp {Γ : Set (L.IntFormula α)} {φ ψ : L.IntFormula α}
    (h₁ : OpenDerivableIPC Γ (φ.imp ψ)) (h₂ : OpenDerivableIPC Γ φ) :
    OpenDerivableIPC Γ ψ := by
  rcases h₁ with ⟨fs₁, hfs₁, hp₁⟩
  rcases h₂ with ⟨fs₂, hfs₂, hp₂⟩
  refine ⟨fs₁ ++ fs₂, fun σ hσ ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hσ with h | h
    · exact hfs₁ σ h
    · exact hfs₂ σ h
  · have hA₁ := Provable.imp_trans (provable_bigAnd_imp_bigAnd (fs₁ := fs₁ ++ fs₂) (fs₂ := fs₁)
      fun _ h ↦ List.mem_append.mpr (.inl h)) hp₁
    have hA₂ := Provable.imp_trans (provable_bigAnd_imp_bigAnd (fs₁ := fs₁ ++ fs₂) (fs₂ := fs₂)
      fun _ h ↦ List.mem_append.mpr (.inr h)) hp₂
    exact .mp (.mp (.propI2 _ _ _) hA₁) hA₂

/-- Monotonicity of `OpenDerivableIPC` under hypothesis inclusion. -/
theorem OpenDerivableIPC.mono {Γ Γ' : Set (L.IntFormula α)} (hsub : Γ ⊆ Γ')
    {φ : L.IntFormula α} (h : OpenDerivableIPC Γ φ) : OpenDerivableIPC Γ' φ :=
  let ⟨fs, hfs, hp⟩ := h
  ⟨fs, fun σ hσ ↦ hsub (hfs σ hσ), hp⟩

private lemma openDerivableIPC_cut_list {Γ : Set (L.IntFormula α)} :
    ∀ fs : List (L.IntFormula α), (∀ σ ∈ fs, OpenDerivableIPC Γ σ) →
      OpenDerivableIPC Γ (bigAnd fs)
  | [], _ => OpenDerivableIPC.of_provable Provable.top
  | σ :: fs, hfs =>
      have hσ := hfs σ (.head _)
      have htail := openDerivableIPC_cut_list fs fun τ hτ ↦ hfs τ (.tail _ hτ)
      ((OpenDerivableIPC.of_provable (.propC3 σ (bigAnd fs))).mp hσ).mp htail

/-- Cut admissibility for `OpenDerivableIPC`. -/
theorem OpenDerivableIPC.cut {Γ Γ' : Set (L.IntFormula α)} {θ : L.IntFormula α}
    (h₁ : OpenDerivableIPC Γ' θ) (h₂ : ∀ σ ∈ Γ', OpenDerivableIPC Γ σ) :
    OpenDerivableIPC Γ θ := by
  rcases h₁ with ⟨fs, hfs, hp⟩
  exact (OpenDerivableIPC.of_provable hp).mp
    (openDerivableIPC_cut_list fs fun σ hσ ↦ h₂ σ (hfs σ hσ))

private lemma provable_imp_and_distrib {σ τ χ : L.IntFormula α} :
    Provable (∅ : Set (L.IntFormula α))
      (((σ.imp τ).and (σ.imp χ)).imp (σ.imp (τ.and χ))) :=
  Provable.and_imp_iff.mp (Provable.imp_and_iff.mpr
    ⟨Provable.and_imp_iff.mpr (.propC1 (σ.imp τ) (σ.imp χ)),
     Provable.and_imp_iff.mpr (.propC2 (σ.imp τ) (σ.imp χ))⟩)

private lemma bigAnd_filter_imp_mem_insert {σ : L.IntFormula α} [DecidableEq (L.IntFormula α)] :
    ∀ fs : List (L.IntFormula α),
      Provable (∅ : Set (L.IntFormula α)) ((bigAnd (fs.filter (· != σ))).imp (σ.imp (bigAnd fs)))
  | [] => .mp (.propI1 _ _) (.mp (.propI1 _ _) Provable.top)
  | τ :: fs => by
      have ih := bigAnd_filter_imp_mem_insert (σ := σ) fs
      by_cases hτ : τ == σ
      · rcases eq_of_beq hτ with rfl
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bigAnd_cons]
        have hself : Provable (∅ : Set (L.IntFormula α))
            ((bigAnd (fs.filter (· != τ))).imp (τ.imp τ)) :=
          .mp (.propI1 _ _) (Provable.imp_refl τ)
        exact Provable.imp_trans (Provable.imp_and_iff.mpr ⟨hself, ih⟩) provable_imp_and_distrib
      · have hne : (τ != σ) = true := bne_iff_ne.mpr fun heq ↦ hτ (beq_iff_eq.mpr heq)
        simp only [List.filter_cons, hne, ↓reduceIte, bigAnd_cons]
        have hF : Provable (∅ : Set (L.IntFormula α))
            ((τ.and (bigAnd (fs.filter (· != σ)))).imp (σ.imp τ)) :=
          Provable.imp_trans (.propC1 _ _) (.propI1 _ _)
        have hS : Provable (∅ : Set (L.IntFormula α))
            ((τ.and (bigAnd (fs.filter (· != σ)))).imp (σ.imp (bigAnd fs))) :=
          Provable.imp_trans (.propC2 _ _) ih
        exact Provable.imp_trans (Provable.imp_and_iff.mpr ⟨hF, hS⟩) provable_imp_and_distrib

/-- Open deduction theorem: `insert σ Γ ⊢^{open}_{IPC} φ ↔ Γ ⊢^{open}_{IPC} σ → φ`. -/
theorem openDerivableIPC_insert_iff {Γ : Set (L.IntFormula α)} {σ φ : L.IntFormula α} :
    OpenDerivableIPC (insert σ Γ) φ ↔ OpenDerivableIPC Γ (σ.imp φ) := by
  classical
  constructor
  · rintro ⟨fs, hfs, hp⟩
    refine ⟨fs.filter (· != σ), fun τ hτ ↦ ?_, ?_⟩
    · have hmem := List.mem_filter.mp hτ
      rcases Set.mem_insert_iff.mp (hfs τ hmem.1) with rfl | hΓ
      · simp at hmem
      · exact hΓ
    · have h1 := bigAnd_filter_imp_mem_insert (σ := σ) fs
      have h2 : Provable (∅ : Set (L.IntFormula α)) ((σ.imp (bigAnd fs)).imp (σ.imp φ)) :=
        .mp (.propI2 σ (bigAnd fs) φ) (.mp (.propI1 _ _) hp)
      exact Provable.imp_trans h1 h2
  · intro h
    exact (h.mono (Set.subset_insert σ Γ)).mp (.hyp (Set.mem_insert σ Γ))

/-- Chain-union compactness for `OpenDerivableIPC`. -/
lemma OpenDerivableIPC.exists_mem_of_sUnion_chain {c : Set (Set (L.IntFormula α))}
    (hc : IsChain (· ⊆ ·) c) (hcne : c.Nonempty) {φ : L.IntFormula α}
    (h : OpenDerivableIPC (⋃₀ c) φ) : ∃ Δ ∈ c, OpenDerivableIPC Δ φ := by
  rcases h with ⟨fs, hfs, hp⟩
  obtain ⟨Δ, hΔc, hΔfs⟩ := list_subset_chain_sUnion hc hcne fs hfs
  exact ⟨Δ, hΔc, ⟨fs, hΔfs, hp⟩⟩

/-- Zorn's-lemma prime avoiding extension: if `Γ ⊬^{open} ψ₀`, there exists a deductively closed,
prime, `ψ₀`-avoiding superset `Δ ⊇ Γ` over `α`. -/
theorem exists_prime_avoiding_extension {Γ : Set (L.IntFormula α)} {ψ₀ : L.IntFormula α}
    (havoid : IsAvoiding Γ ψ₀) :
    ∃ Δ : Set (L.IntFormula α),
      Γ ⊆ Δ ∧ IsAvoiding Δ ψ₀ ∧ IsDeductivelyClosed Δ ∧ IsPrime Δ := by
  let S : Set (Set (L.IntFormula α)) := {Δ | Γ ⊆ Δ ∧ IsAvoiding Δ ψ₀}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch hne
    refine ⟨⋃₀ c, ⟨?_, fun hder ↦ ?_⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s₀, hs₀⟩ := hne
      exact (hcS hs₀).1.trans (Set.subset_sUnion_of_mem hs₀)
    · obtain ⟨Δ, hΔc, hΔder⟩ := OpenDerivableIPC.exists_mem_of_sUnion_chain hch hne hder
      exact (hcS hΔc).2 hΔder
  obtain ⟨Δ, hΓΔ, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, havoid⟩
  have hclosed : IsDeductivelyClosed Δ := by
    intro θ hθ
    by_contra hnot
    have hsub : Δ ⊆ insert θ Δ := Set.subset_insert θ Δ
    have hnotS : insert θ Δ ∉ S := fun hS ↦
      hnot ((hmax.eq_of_le hS hsub) ▸ Set.mem_insert θ Δ)
    have hins_der : OpenDerivableIPC (insert θ Δ) ψ₀ := by
      by_contra hinc
      exact hnotS ⟨hmax.prop.1.trans hsub, hinc⟩
    exact hmax.prop.2 (hins_der.cut fun σ hσ ↦ by
      rcases Set.mem_insert_iff.mp hσ with rfl | hΔ
      · exact hθ
      · exact .hyp hΔ)
  have hprime : IsPrime Δ := by
    intro θ₁ θ₂ hor
    by_contra hneither
    rcases not_or.mp hneither with ⟨hn₁, hn₂⟩
    have h1 : OpenDerivableIPC (insert θ₁ Δ) ψ₀ := by
      by_contra ha
      exact hn₁ ((hmax.eq_of_le ⟨hmax.prop.1.trans (Set.subset_insert _ _), ha⟩
        (Set.subset_insert _ _)) ▸ Set.mem_insert _ _)
    have h2 : OpenDerivableIPC (insert θ₂ Δ) ψ₀ := by
      by_contra ha
      exact hn₂ ((hmax.eq_of_le ⟨hmax.prop.1.trans (Set.subset_insert _ _), ha⟩
        (Set.subset_insert _ _)) ▸ Set.mem_insert _ _)
    have hi₁ := openDerivableIPC_insert_iff.mp h1
    have hi₂ := openDerivableIPC_insert_iff.mp h2
    have hdisj : OpenDerivableIPC Δ ((θ₁.or θ₂).imp ψ₀) :=
      ((OpenDerivableIPC.of_provable (.propD3 θ₁ θ₂ ψ₀)).mp hi₁).mp hi₂
    exact hmax.prop.2 (hdisj.mp (.hyp hor))
  exact ⟨Δ, hΓΔ, hmax.prop.2, hclosed, hprime⟩

section TheoryProps

variable {Δ : Set (L.IntFormula α)}

lemma IsDeductivelyClosed.not_falsum_mem_of_avoiding {ψ₀ : L.IntFormula α}
    (_hclosed : IsDeductivelyClosed Δ) (havoid : IsAvoiding Δ ψ₀) :
    (falsum : L.IntFormula α) ∉ Δ :=
  fun h ↦ havoid ((OpenDerivableIPC.of_provable (.propEFQ ψ₀)).mp (.hyp h))

lemma IsDeductivelyClosed.mem_of_provable (hclosed : IsDeductivelyClosed Δ) {θ : L.IntFormula α}
    (h : Provable (∅ : Set (L.IntFormula α)) θ) : θ ∈ Δ :=
  hclosed θ (.of_provable h)

lemma IsDeductivelyClosed.mp (hclosed : IsDeductivelyClosed Δ) {θ₁ θ₂ : L.IntFormula α}
    (h₁₂ : θ₁.imp θ₂ ∈ Δ) (h₁ : θ₁ ∈ Δ) : θ₂ ∈ Δ :=
  hclosed θ₂ ((OpenDerivableIPC.hyp h₁₂).mp (.hyp h₁))

lemma IsDeductivelyClosed.and_mem_iff (hclosed : IsDeductivelyClosed Δ)
    {θ₁ θ₂ : L.IntFormula α} : (θ₁.and θ₂) ∈ Δ ↔ θ₁ ∈ Δ ∧ θ₂ ∈ Δ :=
  ⟨fun h ↦ ⟨hclosed θ₁ ((OpenDerivableIPC.of_provable (.propC1 _ _)).mp (.hyp h)),
      hclosed θ₂ ((OpenDerivableIPC.of_provable (.propC2 _ _)).mp (.hyp h))⟩,
   fun ⟨h₁, h₂⟩ ↦ hclosed _ (((OpenDerivableIPC.of_provable (.propC3 _ _)).mp (.hyp h₁)).mp
      (.hyp h₂))⟩

lemma IsDeductivelyClosed.or_mem_iff (hclosed : IsDeductivelyClosed Δ) (hprime : IsPrime Δ)
    {θ₁ θ₂ : L.IntFormula α} : (θ₁.or θ₂) ∈ Δ ↔ θ₁ ∈ Δ ∨ θ₂ ∈ Δ :=
  ⟨fun h ↦ hprime θ₁ θ₂ h,
   fun h ↦ h.elim (fun h₁ ↦ hclosed _ ((OpenDerivableIPC.of_provable (.propD1 _ _)).mp (.hyp h₁)))
      (fun h₂ ↦ hclosed _ ((OpenDerivableIPC.of_provable (.propD2 _ _)).mp (.hyp h₂)))⟩

lemma IsDeductivelyClosed.ex_mem_of_substLast (hclosed : IsDeductivelyClosed Δ)
    {χ : L.IntBoundedFormula α 1} {t : L.Term α}
    (ht : χ.substLast (t.relabel Sum.inl) ∈ Δ) : χ.ex ∈ Δ :=
  hclosed _ ((OpenDerivableIPC.of_provable (.exIntro χ (t.relabel Sum.inl))).mp (.hyp ht))

end TheoryProps

end OpenDerivability

/-! ### 2. Polish-Prefix Cardinality Bounds and `ω`-Stage Henkin Saturation -/

section WitnessTowerAndHenkin

variable {L : Language.{u, v}}

/-! #### Polish-Prefix Injectivity and Cardinality Bounds for `IntBoundedFormula` -/

/-- Token alphabet for Polish-prefix serialization of intuitionistic first-order formulas. -/
inductive IntFormulaToken (L : Language.{u, v}) (U : Type w) : Type max u v w where
  /-- Term token wrapper. -/ | term (t : TermToken L U) : IntFormulaToken L U
  /-- Falsum token `⊥`. -/ | falsum : IntFormulaToken L U
  /-- Atomic relation token `R`. -/ | rel {l : ℕ} (R : L.Relations l) : IntFormulaToken L U
  /-- Conjunction token `∧`. -/ | and : IntFormulaToken L U
  /-- Disjunction token `∨`. -/ | or : IntFormulaToken L U
  /-- Implication token `→`. -/ | imp : IntFormulaToken L U
  /-- Universal quantifier token `∀`. -/ | all : IntFormulaToken L U
  /-- Existential quantifier token `∃`. -/ | ex : IntFormulaToken L U

/-- Polish-prefix traversal of an intuitionistic bounded formula `φ : L.IntBoundedFormula U n`. -/
@[expose] def intFormulaPrefix {L : Language.{u, v}} {U : Type w} :
    ∀ {n : ℕ}, L.IntBoundedFormula U n → List (IntFormulaToken L U)
  | _, .falsum => [.falsum]
  | _, .rel R ts => .rel R :: (List.ofFn fun i ↦ (termPrefix (ts i)).map .term).flatten
  | _, .and φ₁ φ₂ => .and :: (intFormulaPrefix φ₁ ++ intFormulaPrefix φ₂)
  | _, .or φ₁ φ₂ => .or :: (intFormulaPrefix φ₁ ++ intFormulaPrefix φ₂)
  | _, .imp φ₁ φ₂ => .imp :: (intFormulaPrefix φ₁ ++ intFormulaPrefix φ₂)
  | _, .all φ => .all :: intFormulaPrefix φ
  | _, .ex φ => .ex :: intFormulaPrefix φ

private lemma intFormulaPrefix_append_aux {L : Language.{u, v}} {U : Type w} :
    ∀ {n : ℕ} (φ₁ φ₂ : L.IntBoundedFormula U n) (r₁ r₂ : List (IntFormulaToken L U)),
      intFormulaPrefix φ₁ ++ r₁ = intFormulaPrefix φ₂ ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂
  | _, .falsum, φ₂, r₁, r₂, h => by
      cases φ₂ with
      | falsum => simp only [intFormulaPrefix, List.singleton_append, List.cons.injEq,
          true_and] at h; exact ⟨rfl, h⟩
      | _ => simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
          false_and] at h
  | _, .rel R₁ ts₁, φ₂, r₁, r₂, h => by
      cases φ₂ with
      | rel R₂ ts₂ =>
          simp only [intFormulaPrefix, List.cons_append, List.cons.injEq,
            IntFormulaToken.rel.injEq] at h
          rcases h with ⟨⟨rfl, hReq⟩, htail⟩
          cases hReq
          have hvec : ∀ (k m' : ℕ) (a₁ a₂ : Fin k → L.Term (U ⊕ Fin m'))
              {s₁ s₂ : List (IntFormulaToken L U)},
              (List.ofFn fun i ↦ (termPrefix (a₁ i)).map IntFormulaToken.term).flatten ++ s₁ =
                (List.ofFn fun i ↦ (termPrefix (a₂ i)).map IntFormulaToken.term).flatten ++ s₂ →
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
                  (fun _ _ ht ↦ IntFormulaToken.term.inj ht) hlen
                obtain ⟨htail', hr⟩ := ih (fun j ↦ a₁ j.succ) (fun j ↦ a₂ j.succ) hrest
                exact ⟨funext (Fin.cases h0 fun j ↦ congrFun htail' j), hr⟩
          obtain ⟨hts, hr⟩ := hvec _ _ ts₁ ts₂ htail
          exact ⟨congrArg (IntBoundedFormula.rel R₁) hts, hr⟩
      | _ => simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
          false_and] at h
  | _, .and φ₁ ψ₁, φ₂, r₁, r₂, h => by
      cases φ₂ with
      | and φ₂ ψ₂ =>
          simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, List.append_assoc,
            true_and] at h
          obtain ⟨rfl, hrest⟩ := intFormulaPrefix_append_aux φ₁ φ₂ _ _ h
          obtain ⟨rfl, hr⟩ := intFormulaPrefix_append_aux ψ₁ ψ₂ r₁ r₂ hrest
          exact ⟨rfl, hr⟩
      | _ => simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
          false_and] at h
  | _, .or φ₁ ψ₁, φ₂, r₁, r₂, h => by
      cases φ₂ with
      | or φ₂ ψ₂ =>
          simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, List.append_assoc,
            true_and] at h
          obtain ⟨rfl, hrest⟩ := intFormulaPrefix_append_aux φ₁ φ₂ _ _ h
          obtain ⟨rfl, hr⟩ := intFormulaPrefix_append_aux ψ₁ ψ₂ r₁ r₂ hrest
          exact ⟨rfl, hr⟩
      | _ => simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
          false_and] at h
  | _, .imp φ₁ ψ₁, φ₂, r₁, r₂, h => by
      cases φ₂ with
      | imp φ₂ ψ₂ =>
          simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, List.append_assoc,
            true_and] at h
          obtain ⟨rfl, hrest⟩ := intFormulaPrefix_append_aux φ₁ φ₂ _ _ h
          obtain ⟨rfl, hr⟩ := intFormulaPrefix_append_aux ψ₁ ψ₂ r₁ r₂ hrest
          exact ⟨rfl, hr⟩
      | _ => simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
          false_and] at h
  | _, .all φ₁, φ₂, r₁, r₂, h => by
      cases φ₂ with
      | all φ₂ =>
          simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨rfl, hr⟩ := intFormulaPrefix_append_aux φ₁ φ₂ r₁ r₂ h
          exact ⟨rfl, hr⟩
      | _ => simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
          false_and] at h
  | _, .ex φ₁, φ₂, r₁, r₂, h => by
      cases φ₂ with
      | ex φ₂ =>
          simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨rfl, hr⟩ := intFormulaPrefix_append_aux φ₁ φ₂ r₁ r₂ h
          exact ⟨rfl, hr⟩
      | _ => simp only [intFormulaPrefix, List.cons_append, List.cons.injEq, reduceCtorEq,
          false_and] at h

/-- Polish-prefix injectivity for `L.IntBoundedFormula U n`. -/
theorem intFormulaPrefix_injective {L : Language.{u, v}} {U : Type w} {n : ℕ} :
    Function.Injective (intFormulaPrefix : L.IntBoundedFormula U n → List (IntFormulaToken L U)) :=
  fun φ₁ φ₂ h ↦ (intFormulaPrefix_append_aux φ₁ φ₂ [] [] (by simpa using h)).1

/-- Existence of an injective witness enumeration
`c_{k, m} : L.IntBoundedFormula (Layer L V k m) 1 ↪ LayerDiff L V k m`. -/
theorem exists_int_witness_inj_layer {L : Language.{u, v}} {V : Type u'} (k m : ℕ) :
    ∃ c : L.IntBoundedFormula (Layer L V k m) 1 → LayerDiff L V k m, Function.Injective c := by
  let encTok : IntFormulaToken L (Layer L V k m) →
      Sym L V ⊕ TermToken L (Layer L V k m) ⊕ Sym L V
    | .falsum => .inr (.inr (natSym 0))
    | .and => .inr (.inr (natSym 1))
    | .or => .inr (.inr (natSym 2))
    | .imp => .inr (.inr (natSym 3))
    | .all => .inr (.inr (natSym 4))
    | .ex => .inr (.inr (natSym 5))
    | .rel R => .inl (.inr (.inl ⟨_, R⟩))
    | .term t => .inr (.inl t)
  have hencTok : Function.Injective encTok := by
    intro a b h
    cases a <;> cases b <;>
      simp only [encTok, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    all_goals first
      | rfl
      | (subst h; rfl)
      | (rcases Sigma.mk.inj_iff.mp h with ⟨rfl, heq⟩; cases eq_of_heq heq; rfl)
      | exact absurd (natSym_injective h) (by decide)
  have hinf : Cardinal.aleph0 ≤ Cardinal.mk (Sym L V) := Cardinal.aleph0_le_mk _
  have hTermTok := card_termToken_le_sym (card_layer_le_sym (L := L) (V := V) k m)
  have hsub1 : Cardinal.mk (TermToken L (Layer L V k m) ⊕ Sym L V) ≤ Cardinal.mk (Sym L V) := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.add_le_max _ _).trans (max_le (max_le hTermTok le_rfl) hinf)
  have hTok : Cardinal.mk (IntFormulaToken L (Layer L V k m)) ≤ Cardinal.mk (Sym L V) := by
    refine (Cardinal.mk_le_of_injective hencTok).trans ?_
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.add_le_max _ _).trans (max_le (max_le le_rfl hsub1) hinf)
  have hCard : Cardinal.mk (L.IntBoundedFormula (Layer L V k m) 1) ≤
      Cardinal.mk (LayerDiff L V k m) :=
    (Cardinal.mk_le_of_injective intFormulaPrefix_injective).trans
      ((card_list_le_sym hTok).trans (sym_le_card_layerDiff k m))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hCard
  exact ⟨e, e.injective⟩

/-! #### Conservativity Retraction and `ω`-Stage Zorn–Henkin Saturation -/

private lemma bigAnd_relabel {β : Type u'} {γ : Type w} (g : β → γ) :
    ∀ {n : ℕ} (fs : List (L.IntBoundedFormula β n)),
      (bigAnd fs).relabel g = bigAnd (fs.map (relabel g))
  | _, [] => rfl
  | _, _ :: fs => by simp [bigAnd_relabel g fs]

private lemma preimage_list_relabel {β : Type u'} {γ : Type w}
    {g : β → γ} {Γ : Set (L.IntFormula β)} :
    ∀ fs : List (L.IntFormula γ), (∀ σ ∈ fs, ∃ σ₀ ∈ Γ, σ₀.relabel g = σ) →
      ∃ fs₀ : List (L.IntFormula β), (∀ σ₀ ∈ fs₀, σ₀ ∈ Γ) ∧ fs₀.map (relabel g) = fs
  | [], _ => ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  | σ :: fs, h => by
      obtain ⟨σ₀, hσ₀, rfl⟩ := h σ (.head _)
      obtain ⟨fs₀, hfs₀, hmap⟩ := preimage_list_relabel fs fun τ hτ ↦ h τ (.tail _ hτ)
      exact ⟨σ₀ :: fs₀, fun τ hτ ↦ by
        rcases List.mem_cons.mp hτ with rfl | htail
        · exact hσ₀
        · exact hfs₀ τ htail, by simp [hmap]⟩

/-- Open-derivability retraction along any injective variable renaming `g : β → γ`. -/
theorem openDerivableIPC_relabel_inj {β : Type u'} {γ : Type w}
    {g : β → γ} (hg : Function.Injective g) {Γ : Set (L.IntFormula β)} {φ : L.IntFormula β}
    (h : OpenDerivableIPC ((fun ψ ↦ ψ.relabel g) '' Γ) (φ.relabel g)) :
    OpenDerivableIPC Γ φ := by
  rcases h with ⟨fs, hfs, hp⟩
  obtain ⟨fs₀, hfs₀, rfl⟩ := preimage_list_relabel fs hfs
  rw [← bigAnd_relabel g fs₀, ← relabel_imp] at hp
  exact ⟨fs₀, hfs₀, provable_of_relabel_inj hg hp⟩

private lemma collect_ipc_witnesses {V : Type u'} (k m : ℕ)
    (Δm : Set (L.IntFormula (Layer L V k m)))
    (wit : L.IntBoundedFormula (Layer L V k m) 1 → L.IntFormula (Layer L V k (m + 1))) :
    ∀ ls : List (L.IntFormula (Layer L V k (m + 1))),
      (∀ σ ∈ ls, σ ∈ (fun φ ↦ φ.relabel (layerStep (Nat.le_succ m))) '' Δm ∪
        {τ | ∃ χ, χ.ex ∈ Δm ∧ τ = wit χ}) →
      ∃ ws : List (L.IntBoundedFormula (Layer L V k m) 1),
        (∀ χ ∈ ws, χ.ex ∈ Δm) ∧
        ∀ σ ∈ ls, σ ∈ (fun φ ↦ φ.relabel (layerStep (Nat.le_succ m))) '' Δm ∪
          {τ | ∃ χ ∈ ws, τ = wit χ}
  | [], _ => ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h),
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | σ :: ls, h => by
      obtain ⟨ws, hws, hls⟩ := collect_ipc_witnesses k m Δm wit ls fun τ hτ ↦ h τ (.tail _ hτ)
      rcases h σ (.head _) with hbase | ⟨χ, hχ, hEq⟩
      · exact ⟨ws, hws, fun τ hτ ↦ by
          rcases List.mem_cons.mp hτ with rfl | htail
          · exact Or.inl hbase
          · rcases hls τ htail with hL | ⟨χ', hχ', hτEq⟩
            · exact Or.inl hL
            · exact Or.inr ⟨χ', hχ', hτEq⟩⟩
      · exact ⟨χ :: ws, fun χ' hχ' ↦ by
          rcases List.mem_cons.mp hχ' with rfl | htail
          · exact hχ
          · exact hws χ' htail,
          fun τ hτ ↦ by
            rcases List.mem_cons.mp hτ with rfl | htail
            · exact Or.inr ⟨χ, .head _, hEq⟩
            · rcases hls τ htail with hL | ⟨χ', hχ', hτEq⟩
              · exact Or.inl hL
              · exact Or.inr ⟨χ', .tail _ hχ', hτEq⟩⟩

private noncomputable def ipcWit {V : Type u'} (k m : ℕ)
    (χ : L.IntBoundedFormula (Layer L V k m) 1) : L.IntFormula (Layer L V k (m + 1)) :=
  let c := (exists_int_witness_inj_layer (L := L) (V := V) k m).choose
  (χ.relabel (layerStep (Nat.le_succ m))).openVar ⟨(c χ).1, (c χ).2.1⟩

private lemma ipcWit_not_mem_step {V : Type u'} (k m : ℕ)
    (χ : L.IntBoundedFormula (Layer L V k m) 1) (x : Layer L V k m) :
    (⟨(exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ |>.1,
        (exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ |>.2.1⟩ :
        Layer L V k (m + 1)) ≠ layerStep (Nat.le_succ m) x := by
  intro hEq
  have h1 : ((exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ).1 ∈
      LayerSubset L V k m := by
    have := congrArg Subtype.val hEq
    rw [this]
    exact x.2
  exact ((exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ).2.2 h1

private lemma ipcWit_fresh_in_relabel {V : Type u'} (k m : ℕ)
    [DecidableEq (Layer L V k (m + 1))]
    {χ : L.IntBoundedFormula (Layer L V k m) 1} {n : ℕ}
    (φ : L.IntBoundedFormula (Layer L V k m) n) :
    (⟨(exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ |>.1,
        (exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ |>.2.1⟩ :
        Layer L V k (m + 1)) ∉ (φ.relabel (layerStep (Nat.le_succ m))).freeVarFinset := by
  classical
  rw [freeVarFinset_relabel]
  rintro hmem
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
  exact ipcWit_not_mem_step k m χ x hx.symm

private lemma ipcWit_fresh_in_wit {V : Type u'} (k m : ℕ)
    [DecidableEq (Layer L V k (m + 1))]
    {χ₁ χ₂ : L.IntBoundedFormula (Layer L V k m) 1} (hne : χ₁ ≠ χ₂) :
    (⟨(exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ₁ |>.1,
        (exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ₁ |>.2.1⟩ :
        Layer L V k (m + 1)) ∉ (ipcWit (L := L) k m χ₂).freeVarFinset := by
  classical
  intro hmem
  have hsub := freeVarFinset_openVar
    (⟨(exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ₂ |>.1,
      (exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ₂ |>.2.1⟩ :
      Layer L V k (m + 1))
    (χ₂.relabel (layerStep (Nat.le_succ m))) hmem
  rcases Finset.mem_insert.mp hsub with hEq | hrel
  · have hEq' : (exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ₁ =
        (exists_int_witness_inj_layer (L := L) (V := V) k m).choose χ₂ :=
      Subtype.ext (congrArg (Subtype.val : Layer L V k (m + 1) → _) hEq)
    exact hne ((exists_int_witness_inj_layer (L := L) (V := V) k m).choose_spec hEq')
  · exact ipcWit_fresh_in_relabel k m χ₂ hrel

private lemma ipcNextStage_avoiding {V : Type u'} (k m : ℕ)
    {ψ₀m : L.IntFormula (Layer L V k m)}
    (Δm : Set (L.IntFormula (Layer L V k m)))
    (_hclosed : IsDeductivelyClosed Δm) (havoid : IsAvoiding Δm ψ₀m) :
    IsAvoiding
      ((fun φ ↦ φ.relabel (layerStep (Nat.le_succ m))) '' Δm ∪
        {σ | ∃ χ, χ.ex ∈ Δm ∧ σ = ipcWit k m χ})
      (ψ₀m.relabel (layerStep (Nat.le_succ m))) := by
  classical
  let ι := layerStep (L := L) (V := V) (k := k) (Nat.le_succ m)
  let Γ' : Set (L.IntFormula (Layer L V k (m + 1))) := (fun φ ↦ φ.relabel ι) '' Δm
  let ψ₀' : L.IntFormula (Layer L V k (m + 1)) := ψ₀m.relabel ι
  intro ⟨ls, hls, hls_p⟩
  obtain ⟨ws₀, hws₀, hls_ws⟩ := collect_ipc_witnesses k m Δm (ipcWit k m) ls hls
  have hsub_ws : OpenDerivableIPC (Γ' ∪ {τ | ∃ χ ∈ ws₀, τ = ipcWit k m χ}) ψ₀' :=
    ⟨ls, hls_ws, hls_p⟩
  have helim : ∀ ws : List (L.IntBoundedFormula (Layer L V k m) 1), ws.Nodup →
      (∀ χ ∈ ws, χ.ex ∈ Δm) →
      OpenDerivableIPC (Γ' ∪ {τ | ∃ χ ∈ ws, τ = ipcWit k m χ}) ψ₀' →
      OpenDerivableIPC Γ' ψ₀' := by
    intro ws
    induction ws with
    | nil =>
        intro _ _ h
        simpa using h
    | cons χ ws ih =>
        intro hnd hmem hder
        have hχex : χ.ex ∈ Δm := hmem χ (.head _)
        have hws_nd : ws.Nodup := (List.nodup_cons.mp hnd).2
        have hχ_nmem : χ ∉ ws := (List.nodup_cons.mp hnd).1
        have hws_mem : ∀ χ' ∈ ws, χ'.ex ∈ Δm := fun χ' hχ' ↦ hmem χ' (.tail _ hχ')
        let Γws : Set (L.IntFormula (Layer L V k (m + 1))) :=
          Γ' ∪ {τ | ∃ χ' ∈ ws, τ = ipcWit k m χ'}
        have hins : OpenDerivableIPC (insert (ipcWit k m χ) Γws) ψ₀' := by
          refine hder.mono fun τ hτ ↦ ?_
          rcases hτ with hΓ | ⟨χ', hχ', rfl⟩
          · exact Or.inr (Or.inl hΓ)
          · rcases List.mem_cons.mp hχ' with rfl | htail
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨χ', htail, rfl⟩)
        have h_imp := openDerivableIPC_insert_iff.mp hins
        rcases h_imp with ⟨fs, hfs, hp⟩
        let c := (exists_int_witness_inj_layer (L := L) (V := V) k m).choose
        let cχ : Layer L V k (m + 1) := ⟨(c χ).1, (c χ).2.1⟩
        have hcf_fs : cχ ∉ (bigAnd fs).freeVarFinset := by
          rw [mem_freeVarFinset_bigAnd]
          rintro ⟨σ, hσfs, hσ⟩
          rcases hfs σ hσfs with ⟨φ, _, rfl⟩ | ⟨χ', hχ', rfl⟩
          · exact ipcWit_fresh_in_relabel k m φ hσ
          · exact ipcWit_fresh_in_wit k m (fun hEq ↦ hχ_nmem (by subst hEq; exact hχ')) hσ
        have hcf_ψ₀ : cχ ∉ ψ₀'.freeVarFinset := ipcWit_fresh_in_relabel k m ψ₀m
        have hcf_χ : cχ ∉ (χ.relabel ι).freeVarFinset := ipcWit_fresh_in_relabel k m χ
        have hgen : Provable (∅ : Set (L.IntFormula (Layer L V k (m + 1))))
            (((bigAnd fs).imp ((ipcWit k m χ).imp ψ₀')).abstractVar cχ).all :=
          .genFree cχ hp
        have habs : (((bigAnd fs).imp ((ipcWit k m χ).imp ψ₀')).abstractVar cχ) =
            ((bigAnd fs).liftAt 1 0).imp ((χ.relabel ι).imp (ψ₀'.liftAt 1 0)) := by
          simp only [abstractVar_imp, abstractVar_liftAt_one_zero cχ (bigAnd fs) hcf_fs,
            abstractVar_liftAt_one_zero cχ ψ₀' hcf_ψ₀]
          congr 1; congr 1
          exact abstractVar_openVar cχ (χ.relabel ι) hcf_χ
        rw [habs] at hgen
        have hstep1 : Provable (∅ : Set (L.IntFormula (Layer L V k (m + 1))))
            ((bigAnd fs).imp ((χ.relabel ι).imp (ψ₀'.liftAt 1 0)).all) :=
          Provable.imp_trans (.allVac (bigAnd fs)) (.mp (.allDist _ _) hgen)
        have hstep2 : Provable (∅ : Set (L.IntFormula (Layer L V k (m + 1))))
            ((bigAnd fs).imp ((χ.relabel ι).ex.imp ψ₀')) :=
          Provable.imp_trans hstep1 (.exElim (χ.relabel ι) ψ₀')
        have h_ex_imp : OpenDerivableIPC Γws ((χ.relabel ι).ex.imp ψ₀') :=
          ⟨fs, hfs, hstep2⟩
        have h_ex_in : OpenDerivableIPC Γws (χ.relabel ι).ex :=
          .hyp (Or.inl ⟨χ.ex, hχex, rfl⟩)
        exact ih hws_nd hws_mem (h_ex_imp.mp h_ex_in)
  have hΓ'_der : OpenDerivableIPC Γ' ψ₀' :=
    helim ws₀.dedup (List.nodup_dedup ws₀) (fun χ hχ ↦ hws₀ χ (List.mem_dedup.mp hχ))
      (hsub_ws.mono fun τ hτ ↦ by
        rcases hτ with hL | ⟨χ, hχ, rfl⟩
        · exact Or.inl hL
        · exact Or.inr ⟨χ, List.mem_dedup.mpr hχ, rfl⟩)
  exact havoid (openDerivableIPC_relabel_inj (layerStep_injective (Nat.le_succ m)) hΓ'_der)

private noncomputable def henkinIntNextStage {V : Type u'} (k m : ℕ)
    {ψ₀m : L.IntFormula (Layer L V k m)}
    (prev : {Δ : Set (L.IntFormula (Layer L V k m)) //
      IsAvoiding Δ ψ₀m ∧ IsDeductivelyClosed Δ ∧ IsPrime Δ}) :
    {Δ : Set (L.IntFormula (Layer L V k (m + 1))) //
      IsAvoiding Δ (ψ₀m.relabel (layerStep (Nat.le_succ m))) ∧
      IsDeductivelyClosed Δ ∧ IsPrime Δ} :=
  let h := exists_prime_avoiding_extension (ipcNextStage_avoiding k m prev.1 prev.2.2.1 prev.2.1)
  ⟨h.choose, h.choose_spec.2⟩

private noncomputable def henkinIntSeq {V : Type u'} (k : ℕ)
    {Γ₀ : Set (L.IntFormula (Layer L V k 0))} {ψ₀ : L.IntFormula (Layer L V k 0)}
    (havoid : IsAvoiding Γ₀ ψ₀) :
    (m : ℕ) → {Δ : Set (L.IntFormula (Layer L V k m)) //
      IsAvoiding Δ (ψ₀.relabel (layerStep (Nat.zero_le m))) ∧
      IsDeductivelyClosed Δ ∧ IsPrime Δ}
  | 0 =>
      let h := exists_prime_avoiding_extension havoid
      ⟨h.choose, by
        have hstep : layerStep (L := L) (V := V) (k := k) (Nat.zero_le 0) = id := rfl
        rw [hstep, relabel_id]
        exact h.choose_spec.2⟩
  | m + 1 =>
      let next := henkinIntNextStage k m (henkinIntSeq k havoid m)
      ⟨next.1, by
        convert next.2 using 2
        rw [relabel_relabel]
        rfl⟩

private lemma henkinIntSeq_zero_subset {V : Type u'} (k : ℕ)
    {Γ₀ : Set (L.IntFormula (Layer L V k 0))} {ψ₀ : L.IntFormula (Layer L V k 0)}
    (havoid : IsAvoiding Γ₀ ψ₀) :
    Γ₀ ⊆ (henkinIntSeq k havoid 0).1 :=
  (exists_prime_avoiding_extension havoid).choose_spec.1

private lemma henkinIntSeq_step_subset {V : Type u'} (k : ℕ)
    {Γ₀ : Set (L.IntFormula (Layer L V k 0))} {ψ₀ : L.IntFormula (Layer L V k 0)}
    (havoid : IsAvoiding Γ₀ ψ₀) (m : ℕ) :
    (fun φ ↦ φ.relabel (layerStep (Nat.le_succ m))) '' (henkinIntSeq k havoid m).1 ⊆
      (henkinIntSeq k havoid (m + 1)).1 := by
  rintro σ ⟨φ, hφ, rfl⟩
  dsimp only [henkinIntSeq, henkinIntNextStage]
  exact (exists_prime_avoiding_extension
    (ipcNextStage_avoiding k m _ (henkinIntSeq k havoid m).2.2.1
      (henkinIntSeq k havoid m).2.1)).choose_spec.1 (Or.inl ⟨φ, hφ, rfl⟩)

private lemma henkinIntSeq_step_witness {V : Type u'} (k : ℕ)
    {Γ₀ : Set (L.IntFormula (Layer L V k 0))} {ψ₀ : L.IntFormula (Layer L V k 0)}
    (havoid : IsAvoiding Γ₀ ψ₀) (m : ℕ)
    (χ : L.IntBoundedFormula (Layer L V k m) 1) (hχ : χ.ex ∈ (henkinIntSeq k havoid m).1) :
    ∃ c : Layer L V k (m + 1),
      (χ.relabel (layerStep (Nat.le_succ m))).openVar c ∈ (henkinIntSeq k havoid (m + 1)).1 := by
  let c := (exists_int_witness_inj_layer (L := L) (V := V) k m).choose
  refine ⟨⟨(c χ).1, (c χ).2.1⟩, ?_⟩
  dsimp only [henkinIntSeq, henkinIntNextStage]
  exact (exists_prime_avoiding_extension
    (ipcNextStage_avoiding k m _ (henkinIntSeq k havoid m).2.2.1
      (henkinIntSeq k havoid m).2.1)).choose_spec.1 (Or.inr ⟨χ, hχ, rfl⟩)

private lemma henkinIntSeq_mono {V : Type u'} (k : ℕ)
    {Γ₀ : Set (L.IntFormula (Layer L V k 0))} {ψ₀ : L.IntFormula (Layer L V k 0)}
    (havoid : IsAvoiding Γ₀ ψ₀) :
    ∀ {m n : ℕ} (hmn : m ≤ n),
      (fun φ ↦ φ.relabel (layerStep hmn)) '' (henkinIntSeq k havoid m).1 ⊆
        (henkinIntSeq k havoid n).1
  | m, _, hmn => by
      induction hmn with
      | refl =>
          rintro σ ⟨φ, hφ, rfl⟩
          dsimp only
          have hstep : layerStep (L := L) (V := V) (k := k) (le_refl m) = id := rfl
          rwa [hstep, relabel_id]
      | @step n hmn ih =>
          rintro σ ⟨φ, hφ, rfl⟩
          have h1 : φ.relabel (layerStep hmn) ∈ (henkinIntSeq k havoid n).1 :=
            ih ⟨φ, hφ, rfl⟩
          have h2 : (φ.relabel (layerStep hmn)).relabel (layerStep (Nat.le_succ n)) ∈
              (henkinIntSeq k havoid (n + 1)).1 :=
            henkinIntSeq_step_subset k havoid n ⟨_, h1, rfl⟩
          rw [relabel_relabel] at h2
          exact h2

private lemma exists_layerSubset_of_finset {V : Type u'} (k : ℕ)
    (s : Finset (VarTower L V k)) :
    ∃ m : ℕ, ∀ x ∈ s, x ∈ LayerSubset L V k m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a s _ ih =>
      obtain ⟨m₁, hm₁⟩ := QuantifiedModal.mem_layerSubset_of_varTower (L := L) (V := V) k a
      obtain ⟨m₂, hm₂⟩ := ih
      refine ⟨max m₁ m₂, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact QuantifiedModal.layerSubset_mono (le_max_left m₁ m₂) hm₁
      · exact QuantifiedModal.layerSubset_mono (le_max_right m₁ m₂) (hm₂ x hxs)

private lemma exists_layer_preimage_formula {V : Type u'} (k : ℕ) :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula (VarTower L V k) n),
      ∃ (m : ℕ) (φ₀ : L.IntBoundedFormula (Layer L V k m) n),
        φ₀.relabel (layerToTower k m) = φ := by
  classical
  intro n φ
  obtain ⟨m, hm⟩ := exists_layerSubset_of_finset (L := L) k φ.freeVarFinset
  let f : VarTower L V k → Layer L V k m := fun x ↦
    if hx : x ∈ LayerSubset L V k m then ⟨x, hx⟩
    else ⟨.inr ⟨⟨0, Nat.zero_lt_succ k⟩, 0, natSym 0⟩, Or.inr (Nat.zero_le m)⟩
  refine ⟨m, φ.relabel f, ?_⟩
  rw [relabel_relabel, relabel_eq_subst]
  conv_rhs => rw [← subst_var φ]
  exact subst_congr fun a ha ↦ by
    have ha' : a ∈ LayerSubset L V k m := hm a ha
    dsimp [f, layerToTower]
    simp [ha']

private lemma exists_stage_of_list_mem_iUnion {V : Type u'} (k : ℕ)
    {Γ₀ : Set (L.IntFormula (Layer L V k 0))} {ψ₀ : L.IntFormula (Layer L V k 0)}
    (havoid : IsAvoiding Γ₀ ψ₀) :
    ∀ ls : List (L.IntFormula (VarTower L V k)),
      (∀ σ ∈ ls, σ ∈ ⋃ m : ℕ, (fun φ ↦ φ.relabel (layerToTower k m)) ''
        (henkinIntSeq k havoid m).1) →
      ∃ m : ℕ, ∀ σ ∈ ls, σ ∈ (fun φ ↦ φ.relabel (layerToTower k m)) ''
        (henkinIntSeq k havoid m).1
  | [], _ => ⟨0, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | σ :: ls, h => by
      have hhead := Set.mem_iUnion.mp (h σ (.head _))
      obtain ⟨m₁, φ₁, hφ₁, rfl⟩ := hhead
      obtain ⟨m₂, hm₂⟩ := exists_stage_of_list_mem_iUnion k havoid ls fun τ hτ ↦ h τ (.tail _ hτ)
      refine ⟨max m₁ m₂, fun τ hτ ↦ ?_⟩
      rcases List.mem_cons.mp hτ with rfl | htail
      · refine ⟨φ₁.relabel (layerStep (le_max_left m₁ m₂)),
          henkinIntSeq_mono k havoid (le_max_left m₁ m₂) ⟨φ₁, hφ₁, rfl⟩, ?_⟩
        dsimp only; rw [relabel_relabel]; rfl
      · obtain ⟨φ₂, hφ₂, rfl⟩ := hm₂ τ htail
        refine ⟨φ₂.relabel (layerStep (le_max_right m₁ m₂)),
          henkinIntSeq_mono k havoid (le_max_right m₁ m₂) ⟨φ₂, hφ₂, rfl⟩, ?_⟩
        dsimp only; rw [relabel_relabel]; rfl

private lemma relabel_eq_or_iff {β γ : Type*} (g : β → γ)
    (φ : L.IntFormula β) (θ₁ θ₂ : L.IntFormula γ)
    (h : φ.relabel g = θ₁.or θ₂) :
    ∃ φ₁ φ₂ : L.IntFormula β, φ = φ₁.or φ₂ ∧ φ₁.relabel g = θ₁ ∧ φ₂.relabel g = θ₂ := by
  cases φ with
  | or φ₁ φ₂ =>
      simp only [relabel_or] at h
      exact ⟨φ₁, φ₂, rfl, (IntBoundedFormula.or.inj h).1, (IntBoundedFormula.or.inj h).2⟩
  | falsum | rel _ _ | and _ _ | imp _ _ | all _ | ex _ => cases h

private lemma relabel_eq_ex_iff {β γ : Type*} (g : β → γ)
    (φ : L.IntFormula β) (χ : L.IntBoundedFormula γ 1) (h : φ.relabel g = χ.ex) :
    ∃ χ₀ : L.IntBoundedFormula β 1, φ = χ₀.ex ∧ χ₀.relabel g = χ := by
  cases φ with
  | ex χ₀ =>
      simp only [relabel_ex] at h
      exact ⟨χ₀, rfl, IntBoundedFormula.ex.inj h⟩
  | falsum | rel _ _ | and _ _ | or _ _ | imp _ _ | all _ => cases h

private lemma relabel_substBound {α β : Type*} {m : ℕ} (g : α → β) :
    ∀ {n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m)) (φ : L.IntBoundedFormula α n),
      (φ.substBound ρ).relabel g =
        (φ.relabel g).substBound (fun i ↦ (ρ i).relabel (Sum.map g id))
  | _, _, .falsum => rfl
  | _, ρ, .rel R ts => by
      simp only [substBound_rel, relabel_rel]
      congr 1; funext i
      simp only [Term.substBound, Term.relabel_subst, Term.subst_relabel]
      congr 1; funext z; cases z <;> rfl
  | _, ρ, .and φ₁ φ₂ => by
      simp only [substBound_and, relabel_and, relabel_substBound g ρ φ₁,
        relabel_substBound g ρ φ₂]
  | _, ρ, .or φ₁ φ₂ => by
      simp only [substBound_or, relabel_or, relabel_substBound g ρ φ₁,
        relabel_substBound g ρ φ₂]
  | _, ρ, .imp φ₁ φ₂ => by
      simp only [substBound_imp, relabel_imp, relabel_substBound g ρ φ₁,
        relabel_substBound g ρ φ₂]
  | _, ρ, .all φ => by
      simp only [substBound_all, relabel_all, relabel_substBound]
      congr 2; funext i; refine Fin.lastCases (by simp [Term.relabel]) (fun j ↦ ?_) i
      simp [Term.relabel_relabel]
  | _, ρ, .ex φ => by
      simp only [substBound_ex, relabel_ex, relabel_substBound]
      congr 2; funext i; refine Fin.lastCases (by simp [Term.relabel]) (fun j ↦ ?_) i
      simp [Term.relabel_relabel]

private lemma relabel_openVar {β γ : Type*} (g : β → γ) (x : β) {n : ℕ}
    (φ : L.IntBoundedFormula β (n + 1)) :
    (φ.openVar x).relabel g = (φ.relabel g).openVar (g x) := by
  rw [openVar_def, openVar_def, substLast_eq_substBound, substLast_eq_substBound,
    relabel_substBound]
  congr 1; funext i
  refine Fin.lastCases (by simp [Term.relabel]) (fun j ↦ by simp [Term.relabel]) i

/-- `ω`-stage Zorn–Henkin prime saturation: for any `k : ℕ`, `Γ₀` over `U_{k, 0}`, and `ψ₀` over
`U_{k, 0}` with `Γ₀ ⊬^{open} ψ₀`, there exists a deductively closed, prime, `∃`-witnessed theory `Δ`
over `V_k` containing the image of `Γ₀` and avoiding the image of `ψ₀`. -/
theorem henkin_extend_ipc {V : Type u'} (k : ℕ)
    {Γ₀ : Set (L.IntFormula (Layer L V k 0))} {ψ₀ : L.IntFormula (Layer L V k 0)}
    (havoid : IsAvoiding Γ₀ ψ₀) :
    ∃ Δ : Set (L.IntFormula (VarTower L V k)),
      (fun φ ↦ φ.relabel (layerToTower k 0)) '' Γ₀ ⊆ Δ ∧
      IsAvoiding Δ (ψ₀.relabel (layerToTower k 0)) ∧
      IsDeductivelyClosed Δ ∧ IsPrime Δ ∧ IsExistsWitnessed Δ := by
  classical
  let seq := henkinIntSeq k havoid
  let Δ : Set (L.IntFormula (VarTower L V k)) :=
    ⋃ m : ℕ, (fun φ ↦ φ.relabel (layerToTower k m)) '' (seq m).1
  have hsubΓ₀ : (fun φ ↦ φ.relabel (layerToTower k 0)) '' Γ₀ ⊆ Δ := by
    intro σ ⟨φ, hφ, hEq⟩
    exact Set.mem_iUnion.mpr ⟨0, ⟨φ, henkinIntSeq_zero_subset k havoid hφ, hEq⟩⟩
  have havoidΔ : IsAvoiding Δ (ψ₀.relabel (layerToTower k 0)) := by
    intro ⟨fs, hfs, hp⟩
    obtain ⟨m, hm⟩ := exists_stage_of_list_mem_iUnion k havoid fs hfs
    have hψm : ψ₀.relabel (layerToTower k 0) =
        (ψ₀.relabel (layerStep (Nat.zero_le m))).relabel (layerToTower k m) := by
      rw [relabel_relabel]; rfl
    have hder : OpenDerivableIPC ((fun φ ↦ φ.relabel (layerToTower k m)) '' (seq m).1)
        ((ψ₀.relabel (layerStep (Nat.zero_le m))).relabel (layerToTower k m)) :=
      hψm ▸ ⟨fs, hm, hp⟩
    exact (seq m).2.1 (openDerivableIPC_relabel_inj (layerToTower_injective k m) hder)
  have hclosedΔ : IsDeductivelyClosed Δ := by
    intro θ ⟨fs, hfs, hp⟩
    obtain ⟨m₁, hm₁⟩ := exists_stage_of_list_mem_iUnion k havoid fs hfs
    obtain ⟨m₂, θ₀, rfl⟩ := exists_layer_preimage_formula k θ
    let M := max m₁ m₂
    have hfsM : ∀ σ ∈ fs, σ ∈ (fun φ ↦ φ.relabel (layerToTower k M)) '' (seq M).1 := by
      intro σ hσ
      obtain ⟨φ, hφ, rfl⟩ := hm₁ σ hσ
      refine ⟨φ.relabel (layerStep (le_max_left m₁ m₂)),
        henkinIntSeq_mono k havoid (le_max_left m₁ m₂) ⟨φ, hφ, rfl⟩, ?_⟩
      dsimp only; rw [relabel_relabel]; rfl
    let θM := θ₀.relabel (layerStep (le_max_right m₁ m₂))
    have hθM : θ₀.relabel (layerToTower k m₂) = θM.relabel (layerToTower k M) := by
      dsimp only [θM]; rw [relabel_relabel]; rfl
    have hderM : OpenDerivableIPC (seq M).1 θM :=
      openDerivableIPC_relabel_inj (layerToTower_injective k M) (hθM ▸ ⟨fs, hfsM, hp⟩)
    exact Set.mem_iUnion.mpr ⟨M, ⟨θM, (seq M).2.2.1 θM hderM, hθM.symm⟩⟩
  have hprimeΔ : IsPrime Δ := by
    intro θ₁ θ₂ hmem
    obtain ⟨m, φ, hφ, hEq⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨φ₁, φ₂, rfl, h₁, h₂⟩ := relabel_eq_or_iff (layerToTower k m) φ θ₁ θ₂ hEq
    rcases (seq m).2.2.2 φ₁ φ₂ hφ with hleft | hright
    · exact Or.inl (Set.mem_iUnion.mpr ⟨m, ⟨φ₁, hleft, h₁⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨m, ⟨φ₂, hright, h₂⟩⟩)
  have hwitΔ : IsExistsWitnessed Δ := by
    intro χ hmem
    obtain ⟨m, φ, hφ, hEq⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨χ₀, rfl, hχ⟩ := relabel_eq_ex_iff (layerToTower k m) φ χ hEq
    obtain ⟨c, hc⟩ := henkinIntSeq_step_witness k havoid m χ₀ hφ
    refine ⟨layerToTower k (m + 1) c, Set.mem_iUnion.mpr ⟨m + 1, _, hc, ?_⟩⟩
    dsimp only
    have hcomp : layerToTower (L := L) (V := V) k (m + 1) ∘ layerStep (Nat.le_succ m) =
        layerToTower k m := rfl
    rw [relabel_openVar, relabel_relabel, hcomp, hχ]
  exact ⟨Δ, hsubΓ₀, havoidΔ, hclosedΔ, hprimeΔ, hwitΔ⟩

end WitnessTowerAndHenkin

/-! ### 3. Canonical Expanding-Domain Intuitionistic Kripke Model and Truth Lemma -/

section CanonicalModel

variable {L : Language.{u, v}}

/-- Canonical intuitionistic world `(k, Γ)` consisting of layer `k : ℕ` and a deductively closed,
prime, `∃`-witnessed theory `Γ ⊆ L.IntFormula (VarTower L V k)` with `⊥ ∉ Γ`. -/
structure CanonicalIntWorld (L : Language.{u, v}) (V : Type u') where
  /-- Layer index `k : ℕ`. -/
  layer : ℕ
  /-- Theory `Γ` over `VarTower L V layer`. -/
  formulas : Set (L.IntFormula (VarTower L V layer))
  /-- Deductive closure of `formulas`. -/
  closed : IsDeductivelyClosed formulas
  /-- Disjunction primeness of `formulas`. -/
  prime : IsPrime formulas
  /-- Existential witnessing of `formulas`. -/
  existsWitnessed : IsExistsWitnessed formulas
  /-- Consistency `⊥ ∉ formulas`. -/
  bot_not_mem : (IntBoundedFormula.falsum : L.IntFormula (VarTower L V layer)) ∉ formulas

/-- Canonical preorder on `CanonicalIntWorld L V`: `(k, Γ) ≤ (m, Δ)` iff `k ≤ m` and the
relabeling `(varTowerCast h)_*(Γ)` is contained in `Δ`. -/
instance instPreorderCanonicalIntWorld (L : Language.{u, v}) (V : Type u') :
    Preorder (CanonicalIntWorld L V) where
  le w u := ∃ h : w.layer ≤ u.layer,
    (fun θ ↦ θ.relabel (varTowerCast h)) '' w.formulas ⊆ u.formulas
  le_refl w := ⟨le_rfl, by
    rintro θ ⟨θ₀, hθ₀, rfl⟩
    simpa [varTowerCast_refl, relabel_id] using hθ₀⟩
  le_trans _ _ _ hwu huv := by
    rcases hwu with ⟨h₁, hsub₁⟩
    rcases huv with ⟨h₂, hsub₂⟩
    refine ⟨h₁.trans h₂, ?_⟩
    rintro θ ⟨θ₀, hθ₀, rfl⟩
    have hu := hsub₁ ⟨θ₀, hθ₀, rfl⟩
    have hv := hsub₂ ⟨θ₀.relabel (varTowerCast h₁), hu, rfl⟩
    dsimp only at hv ⊢
    rwa [relabel_relabel, varTowerCast_comp] at hv

/-- Canonical expanding-domain intuitionistic term Kripke carrier over `L` and `V`. -/
@[expose] def canonicalIntKripkeCarrier (L : Language.{u, v}) (V : Type u') :
    IntKripkeCarrier.{u, v, max u v u', max u v u'} L (CanonicalIntWorld L V) where
  domain w := L.Term (VarTower L V w.layer)
  struct w :=
    { funMap := fun f ts ↦ Term.func f ts
      RelMap := fun R ts ↦
        IntBoundedFormula.rel R (fun i ↦ (ts i).relabel Sum.inl) ∈ w.formulas }
  trans hwu t := t.relabel (varTowerCast hwu.choose)

instance instIsIntKripkeCanonical (L : Language.{u, v}) (V : Type u') :
    IsIntKripke (canonicalIntKripkeCarrier L V) where
  nonempty_domain w := ⟨Term.var (.inr ⟨⟨0, Nat.zero_lt_succ w.layer⟩, 0, natSym 0⟩)⟩
  trans_refl {w} a := by
    dsimp only [canonicalIntKripkeCarrier] at a ⊢
    refine (congrArg (fun g ↦ Term.relabel g a) (funext fun x ↦ ?_)).trans (Term.relabel_id a)
    rcases x with v | ⟨i, j, s⟩
    · rfl
    · exact congrArg Sum.inr (Prod.ext (Fin.ext rfl) rfl)
  trans_comp {w u v} hwu huv a := by
    dsimp only [canonicalIntKripkeCarrier] at a ⊢
    rw [Term.relabel_relabel, varTowerCast_comp]
  trans_funMap {w u} _ {_} _ _ := rfl
  trans_relMap {w u} hwu {l} R xs hrel := by
    change (IntBoundedFormula.rel R fun i ↦
      Term.relabel Sum.inl (Term.relabel (varTowerCast hwu.choose)
        (xs i : L.Term (VarTower L V w.layer)))) ∈ u.formulas
    have hmem := hwu.choose_spec ⟨_, hrel, rfl⟩
    dsimp only at hmem
    rw [relabel_rel] at hmem
    convert hmem using 2
    funext i
    exact (Term.relabel_relabel (varTowerCast hwu.choose) Sum.inl
      (xs i : L.Term (VarTower L V w.layer))).trans
      (Term.relabel_relabel Sum.inl (Sum.map (varTowerCast hwu.choose) id)
        (xs i : L.Term (VarTower L V w.layer))).symm

private lemma openDerivableIPC_varTower_relabel_step {V : Type u'} (k : ℕ)
    {Γ : Set (L.IntFormula (VarTower L V k))} {ψ : L.IntFormula (VarTower L V k)} :
    OpenDerivableIPC ((fun φ ↦ φ.relabel (towerCastToLayerZero k)) '' Γ)
        (ψ.relabel (towerCastToLayerZero k)) →
      OpenDerivableIPC Γ ψ :=
  openDerivableIPC_relabel_inj (QuantifiedModal.towerCastToLayerZero_injective k)

/-- Implication witness lemma in `canonicalIntKripkeCarrier`: if `(θ₁ → θ₂) ∉ w.formulas`, there
exists `u ≥ w` at layer `w.layer + 1` with `(varTowerCast h)_*(θ₁) ∈ u.formulas` and
`(varTowerCast h)_*(θ₂) ∉ u.formulas`. -/
theorem canonical_imp_successor {V : Type u'} (w : CanonicalIntWorld L V)
    {θ₁ θ₂ : L.IntFormula (VarTower L V w.layer)} (hnot : θ₁.imp θ₂ ∉ w.formulas) :
    ∃ (u : CanonicalIntWorld L V) (hwu : w ≤ u),
      θ₁.relabel (varTowerCast hwu.choose) ∈ u.formulas ∧
      θ₂.relabel (varTowerCast hwu.choose) ∉ u.formulas := by
  let ι₀ := towerCastToLayerZero (L := L) (V := V) w.layer
  let Γ₀ : Set (L.IntFormula (Layer L V (w.layer + 1) 0)) :=
    insert (θ₁.relabel ι₀) ((fun φ ↦ φ.relabel ι₀) '' w.formulas)
  have havoid : IsAvoiding Γ₀ (θ₂.relabel ι₀) := by
    intro hder
    have himp₀ : OpenDerivableIPC ((fun φ ↦ φ.relabel ι₀) '' w.formulas)
        ((θ₁.imp θ₂).relabel ι₀) := by
      rw [relabel_imp]
      exact openDerivableIPC_insert_iff.mp hder
    have hder_w : OpenDerivableIPC w.formulas (θ₁.imp θ₂) :=
      openDerivableIPC_varTower_relabel_step w.layer himp₀
    exact hnot (w.closed _ hder_w)
  obtain ⟨Δ, hΓ₀Δ, havoidΔ, hclosedΔ, hprimeΔ, hwitΔ⟩ := henkin_extend_ipc (w.layer + 1) havoid
  let u : CanonicalIntWorld L V :=
    ⟨w.layer + 1, Δ, hclosedΔ, hprimeΔ, hwitΔ,
      hclosedΔ.not_falsum_mem_of_avoiding havoidΔ⟩
  have hcast : ∀ φ : L.IntFormula (VarTower L V w.layer),
      (φ.relabel ι₀).relabel (layerToTower (w.layer + 1) 0) =
        φ.relabel (varTowerCast (Nat.le_succ w.layer)) := fun φ ↦ by
    rw [relabel_relabel]; rfl
  have hwu : w ≤ u := ⟨Nat.le_succ w.layer, by
    rintro σ ⟨φ, hφ, rfl⟩
    have h1 := hΓ₀Δ ⟨φ.relabel ι₀, Or.inr ⟨φ, hφ, rfl⟩, rfl⟩
    dsimp only at h1
    rwa [hcast] at h1⟩
  have hθ₁ : θ₁.relabel (varTowerCast hwu.choose) ∈ u.formulas := by
    have h1 := hΓ₀Δ ⟨θ₁.relabel ι₀, Or.inl rfl, rfl⟩
    dsimp only at h1
    rwa [hcast] at h1
  have hθ₂ : θ₂.relabel (varTowerCast hwu.choose) ∉ u.formulas := by
    intro hmem
    have hmem' : (θ₂.relabel ι₀).relabel (layerToTower (w.layer + 1) 0) ∈ Δ := by
      rwa [hcast]
    exact havoidΔ (.hyp hmem')
  exact ⟨u, hwu, hθ₁, hθ₂⟩

/-- Universal witness lemma in `canonicalIntKripkeCarrier`: if `∀χ ∉ w.formulas`, there exist
`u ≥ w` at layer `w.layer + 1` and `c : VarTower L V u.layer` with
`((varTowerCast h)_*(χ)).openVar c ∉ u.formulas`. -/
theorem canonical_all_successor {V : Type u'} (w : CanonicalIntWorld L V)
    {χ : L.IntBoundedFormula (VarTower L V w.layer) 1} (hnot : χ.all ∉ w.formulas) :
    ∃ (u : CanonicalIntWorld L V) (hwu : w ≤ u) (c : VarTower L V u.layer),
      (χ.relabel (varTowerCast hwu.choose)).openVar c ∉ u.formulas := by
  classical
  let ι₀ := towerCastToLayerZero (L := L) (V := V) w.layer
  let s0 : Sym L V := natSym 0
  let c₀ : Layer L V (w.layer + 1) 0 :=
    ⟨.inr ⟨⟨w.layer + 1, Nat.lt_succ_self (w.layer + 1)⟩, 0, s0⟩, Or.inr (Nat.zero_le 0)⟩
  have hc₀_not_range : ∀ x : VarTower L V w.layer, ι₀ x ≠ c₀ := by
    intro x hEq
    have hv := congrArg Subtype.val hEq
    rcases x with a | ⟨⟨i, hi⟩, r, s⟩
    · simp [ι₀, towerCastToLayerZero, varTowerCast] at hv
    · simp only [ι₀, towerCastToLayerZero, varTowerCast, Sum.map_inr, Sum.inr.injEq,
        Prod.mk.injEq, c₀] at hv
      have hfin := congrArg Fin.val hv.1
      simp only [Fin.val_castLE] at hfin
      omega
  let Γ₀ : Set (L.IntFormula (Layer L V (w.layer + 1) 0)) :=
    (fun φ ↦ φ.relabel ι₀) '' w.formulas
  let ψ₀ : L.IntFormula (Layer L V (w.layer + 1) 0) := (χ.relabel ι₀).openVar c₀
  have havoid : IsAvoiding Γ₀ ψ₀ := by
    intro ⟨fs, hfs, hp⟩
    obtain ⟨fs₀, hfs₀, rfl⟩ := preimage_list_relabel fs hfs
    have hc₀_fs : c₀ ∉ ((bigAnd fs₀).relabel ι₀).freeVarFinset := by
      rw [freeVarFinset_relabel]
      rintro hmem
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
      exact hc₀_not_range x hx
    have hc₀_χ : c₀ ∉ (χ.relabel ι₀).freeVarFinset := by
      rw [freeVarFinset_relabel]
      rintro hmem
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
      exact hc₀_not_range x hx
    rw [← bigAnd_relabel] at hp
    have hgen : Provable (∅ : Set (L.IntFormula (Layer L V (w.layer + 1) 0)))
        ((((bigAnd fs₀).relabel ι₀).imp ψ₀).abstractVar c₀).all :=
      .genFree c₀ hp
    have habs : (((bigAnd fs₀).relabel ι₀).imp ψ₀).abstractVar c₀ =
        (((bigAnd fs₀).relabel ι₀).liftAt 1 0).imp (χ.relabel ι₀) := by
      simp only [abstractVar_imp,
        abstractVar_liftAt_one_zero c₀ ((bigAnd fs₀).relabel ι₀) hc₀_fs]
      congr 1
      exact abstractVar_openVar c₀ (χ.relabel ι₀) hc₀_χ
    rw [habs] at hgen
    have hall : Provable (∅ : Set (L.IntFormula (Layer L V (w.layer + 1) 0)))
        (((bigAnd fs₀).relabel ι₀).imp (χ.relabel ι₀).all) :=
      Provable.imp_trans (.allVac _) (.mp (.allDist _ _) hgen)
    rw [← relabel_all, ← relabel_imp] at hall
    have hder₀ : OpenDerivableIPC Γ₀ (χ.all.relabel ι₀) :=
      ⟨fs₀.map (relabel ι₀), fun σ hσ ↦ by
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hσ
        exact ⟨φ, hfs₀ φ hφ, rfl⟩, by rw [← bigAnd_relabel]; exact hall⟩
    exact hnot (w.closed _ (openDerivableIPC_varTower_relabel_step w.layer hder₀))
  obtain ⟨Δ, hΓ₀Δ, havoidΔ, hclosedΔ, hprimeΔ, hwitΔ⟩ := henkin_extend_ipc (w.layer + 1) havoid
  let u : CanonicalIntWorld L V :=
    ⟨w.layer + 1, Δ, hclosedΔ, hprimeΔ, hwitΔ,
      hclosedΔ.not_falsum_mem_of_avoiding havoidΔ⟩
  have hcast : ∀ φ : L.IntFormula (VarTower L V w.layer),
      (φ.relabel ι₀).relabel (layerToTower (w.layer + 1) 0) =
        φ.relabel (varTowerCast (Nat.le_succ w.layer)) := fun φ ↦ by
    rw [relabel_relabel]; rfl
  have hwu : w ≤ u := ⟨Nat.le_succ w.layer, by
    rintro σ ⟨φ, hφ, rfl⟩
    have h1 := hΓ₀Δ ⟨φ.relabel ι₀, ⟨φ, hφ, rfl⟩, rfl⟩
    dsimp only at h1
    rwa [hcast] at h1⟩
  refine ⟨u, hwu, layerToTower (w.layer + 1) 0 c₀, ?_⟩
  intro hmem
  apply havoidΔ
  refine .hyp ?_
  dsimp only [ψ₀]
  rwa [relabel_openVar, relabel_relabel,
    show layerToTower (w.layer + 1) 0 ∘ ι₀ = varTowerCast hwu.choose from rfl]

private lemma realizeTerm_canonical {V : Type u'} (w : CanonicalIntWorld L V)
    {α : Type*} {n : ℕ} (ν : α → (canonicalIntKripkeCarrier L V).domain w)
    (a : Fin n → (canonicalIntKripkeCarrier L V).domain w) (t : L.Term (α ⊕ Fin n)) :
    (canonicalIntKripkeCarrier L V).realizeTerm w ν a t = t.subst (Sum.elim ν a) := by
  induction t with
  | var z => rcases z with x | i <;> rfl
  | func f ts ih =>
      simp only [IntKripkeCarrier.realizeTerm_func, Term.subst]
      exact congrArg (Term.func f) (funext ih)

private lemma term_substBound_eq_subst {α : Type*} {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (t : L.Term (α ⊕ Fin n)) : t.substBound ρ = t.subst (substBoundVar ρ) := rfl

private lemma termSubstBound_subst_inl {α β : Type*} {n : ℕ}
    (ν : α → L.Term β) (a : Fin n → L.Term β) (t : L.Term (α ⊕ Fin n)) :
    (t.subst (Sum.elim (Term.relabel (Sum.inl : β → β ⊕ Fin n) ∘ ν)
          (Term.var ∘ Sum.inr))).substBound
        (fun i ↦ ((a i).relabel Sum.inl : L.Term (β ⊕ Fin 0))) =
      ((t.subst (Sum.elim ν a)).relabel Sum.inl : L.Term (β ⊕ Fin 0)) := by
  induction t with
  | var z =>
      rcases z with x | i
      · simp only [Term.subst, Sum.elim_inl, Function.comp_def, term_substBound_eq_subst]
        rw [Term.subst_relabel, Term.relabel_eq_subst]
        rfl
      · rfl
  | func f ts ih =>
      simp only [Term.subst, Term.substBound_func, Term.relabel]
      exact congrArg (Term.func f) (funext ih)

private lemma canonicalInt_all_subst_aux {α β : Type*} {n : ℕ}
    (ν : α → L.Term β) (a : Fin n → L.Term β)
    (φ : L.IntBoundedFormula α (n + 1)) (d : L.Term β) :
    (((φ.subst ν).substBound (Fin.snoc
        (fun i : Fin n ↦ ((a i).relabel Sum.inl).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last 0))))).substLast (d.relabel Sum.inl)) =
      (φ.subst ν).substBound
        (fun i ↦ Term.relabel (Sum.inl : β → β ⊕ Fin 0)
          ((Fin.snoc a d : Fin (n + 1) → L.Term β) i)) := by
  rw [substLast_eq_substBound, substBound_substBound]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    rw [Term.substBound_var_inr]; simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc, term_substBound_eq_subst]
    rw [Term.relabel_relabel, Term.subst_relabel]
    conv_rhs => rw [Term.relabel_eq_subst]
    congr 1

private lemma canonicalInt_rel_subst {V : Type u'} {α : Type*} {k m n : ℕ}
    (ν : α → L.Term (VarTower L V k)) (a : Fin n → L.Term (VarTower L V k))
    (φ : L.IntBoundedFormula α n) (h : k ≤ m) :
    (φ.subst (Term.relabel (varTowerCast h) ∘ ν)).substBound
        (fun i ↦ Term.relabel (Sum.inl : VarTower L V m → VarTower L V m ⊕ Fin 0)
          (Term.relabel (varTowerCast h) (a i))) =
      ((φ.subst ν).substBound (fun i ↦ Term.relabel Sum.inl (a i))).relabel
        (varTowerCast h) := by
  rw [show Term.relabel (varTowerCast h) ∘ ν = fun x ↦ (ν x).relabel (varTowerCast h) from rfl,
    ← relabel_subst, relabel_substBound]
  congr 1; funext i
  simp only [Term.relabel_relabel]; rfl

private theorem canonicalInt_truth_lemma_gen {V : Type u'} {α : Type*} :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n) (w : CanonicalIntWorld L V)
      (ν : α → (canonicalIntKripkeCarrier L V).domain w)
      (a : Fin n → (canonicalIntKripkeCarrier L V).domain w),
      (canonicalIntKripkeCarrier L V).Forces w ν a φ ↔
        ((φ.subst (ν : α → L.Term (VarTower L V w.layer))).substBound
          (fun i ↦ Term.relabel Sum.inl (a i : L.Term (VarTower L V w.layer)))) ∈ w.formulas
  | _, .falsum, w, _, _ => by
      rw [IntKripkeCarrier.forces_falsum]
      exact ⟨False.elim, w.bot_not_mem⟩
  | _, .rel R ts, w, ν, a => by
      rw [IntKripkeCarrier.forces_rel]
      have hrt : ∀ i, (canonicalIntKripkeCarrier L V).realizeTerm w ν a (ts i) =
          (ts i).subst (Sum.elim (ν : α → L.Term (VarTower L V w.layer)) a) :=
        fun i ↦ realizeTerm_canonical w ν a (ts i)
      simp_rw [hrt]
      dsimp only [canonicalIntKripkeCarrier] at ν a ⊢
      rw [subst_rel, substBound_rel]
      refine iff_of_eq (congrArg (· ∈ w.formulas)
        (congrArg (IntBoundedFormula.rel R) (funext fun i ↦ ?_)))
      exact (termSubstBound_subst_inl ν a (ts i)).symm
  | _, .and φ ψ, w, ν, a => by
      rw [IntKripkeCarrier.forces_and, canonicalInt_truth_lemma_gen φ w ν a,
        canonicalInt_truth_lemma_gen ψ w ν a]
      dsimp only [canonicalIntKripkeCarrier] at ν a ⊢
      rw [subst_and, substBound_and, w.closed.and_mem_iff]
  | _, .or φ ψ, w, ν, a => by
      rw [IntKripkeCarrier.forces_or, canonicalInt_truth_lemma_gen φ w ν a,
        canonicalInt_truth_lemma_gen ψ w ν a]
      dsimp only [canonicalIntKripkeCarrier] at ν a ⊢
      rw [subst_or, substBound_or, w.closed.or_mem_iff w.prime]
  | _, .imp φ ψ, w, ν, a => by
      rw [IntKripkeCarrier.forces_imp]
      dsimp only [canonicalIntKripkeCarrier] at ν a ⊢
      rw [subst_imp, substBound_imp]
      let θ₁ : L.IntFormula (VarTower L V w.layer) :=
        (φ.subst ν).substBound (fun i ↦ Term.relabel Sum.inl (a i))
      let θ₂ : L.IntFormula (VarTower L V w.layer) :=
        (ψ.subst ν).substBound (fun i ↦ Term.relabel Sum.inl (a i))
      constructor
      · intro h
        by_contra hnot
        obtain ⟨u, hwu, hθ₁, hθ₂⟩ := canonical_imp_successor w hnot
        have hu₁ : (canonicalIntKripkeCarrier L V).Forces u
            ((canonicalIntKripkeCarrier L V).trans hwu ∘ ν)
            ((canonicalIntKripkeCarrier L V).trans hwu ∘ a) φ := by
          refine (canonicalInt_truth_lemma_gen φ u _ _).mpr ?_
          dsimp only [canonicalIntKripkeCarrier]
          change (φ.subst (Term.relabel (varTowerCast hwu.choose) ∘ ν)).substBound
            (fun i ↦ Term.relabel Sum.inl (Term.relabel (varTowerCast hwu.choose) (a i))) ∈
            u.formulas
          rwa [canonicalInt_rel_subst ν a φ hwu.choose]
        have hu₂ := h hwu hu₁
        have hmem₂ := (canonicalInt_truth_lemma_gen ψ u _ _).mp hu₂
        change (ψ.subst (Term.relabel (varTowerCast hwu.choose) ∘ ν)).substBound
          (fun i ↦ Term.relabel Sum.inl (Term.relabel (varTowerCast hwu.choose) (a i))) ∈
          u.formulas at hmem₂
        rw [canonicalInt_rel_subst ν a ψ hwu.choose] at hmem₂
        exact hθ₂ hmem₂
      · intro himp u hwu hu₁
        have himp_u : (θ₁.relabel (varTowerCast hwu.choose)).imp
            (θ₂.relabel (varTowerCast hwu.choose)) ∈ u.formulas := by
          have hs := hwu.choose_spec ⟨_, himp, rfl⟩
          dsimp only at hs
          rwa [relabel_imp] at hs
        have hmem₁ : θ₁.relabel (varTowerCast hwu.choose) ∈ u.formulas := by
          have h := (canonicalInt_truth_lemma_gen φ u _ _).mp hu₁
          change (φ.subst (Term.relabel (varTowerCast hwu.choose) ∘ ν)).substBound
            (fun i ↦ Term.relabel Sum.inl (Term.relabel (varTowerCast hwu.choose) (a i))) ∈
            u.formulas at h
          rwa [canonicalInt_rel_subst ν a φ hwu.choose] at h
        have hmem₂ : θ₂.relabel (varTowerCast hwu.choose) ∈ u.formulas :=
          u.closed.mp himp_u hmem₁
        rw [← canonicalInt_rel_subst ν a ψ hwu.choose] at hmem₂
        exact (canonicalInt_truth_lemma_gen ψ u _ _).mpr hmem₂
  | _, .all φ, w, ν, a => by
      rw [IntKripkeCarrier.forces_all]
      dsimp only [canonicalIntKripkeCarrier] at ν a ⊢
      rw [subst_all, substBound_all, Fin.last_zero]
      let η : L.IntBoundedFormula (VarTower L V w.layer) 1 :=
        (φ.subst ν).substBound (Fin.snoc
          (fun i ↦ ((a i).relabel Sum.inl).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last 0))))
      constructor
      · intro h
        by_contra hnot
        obtain ⟨u, hwu, c, hcnot⟩ := canonical_all_successor w hnot
        have hsat := h hwu (Term.var c)
        have hsub_u := (canonicalInt_truth_lemma_gen φ u _ _).mp hsat
        change (φ.subst (Term.relabel (varTowerCast hwu.choose) ∘ ν)).substBound
          (fun i ↦ Term.relabel
            (Sum.inl : VarTower L V u.layer → VarTower L V u.layer ⊕ Fin 0)
            ((Fin.snoc (Term.relabel (varTowerCast hwu.choose) ∘ a)
              (Term.var c : L.Term (VarTower L V u.layer)) :
                Fin (_ + 1) → L.Term (VarTower L V u.layer)) i)) ∈ u.formulas at hsub_u
        rw [← canonicalInt_all_subst_aux (Term.relabel (varTowerCast hwu.choose) ∘ ν)
          (Term.relabel (varTowerCast hwu.choose) ∘ a) φ (Term.var c)] at hsub_u
        have hηrel : (η.relabel (varTowerCast hwu.choose)) =
            (φ.subst (Term.relabel (varTowerCast hwu.choose) ∘ ν)).substBound (Fin.snoc
              (fun i ↦ ((Term.relabel (varTowerCast hwu.choose) (a i)).relabel Sum.inl).relabel
                (Sum.map id Fin.castSucc))
              (Term.var (.inr (Fin.last 0)))) := by
          dsimp only [η]
          rw [show Term.relabel (varTowerCast hwu.choose) ∘ ν =
              fun x ↦ (ν x).relabel (varTowerCast hwu.choose) from rfl,
            ← relabel_subst, relabel_substBound]
          congr 1; funext i
          refine Fin.lastCases (by simp [Term.relabel]) (fun j ↦ ?_) i
          simp [Term.relabel_relabel]; rfl
        dsimp only [Function.comp_apply] at hsub_u
        rw [← hηrel] at hsub_u
        exact hcnot hsub_u
      · intro hall u hwu d
        have hall_u : (η.relabel (varTowerCast hwu.choose)).all ∈ u.formulas := by
          have hs := hwu.choose_spec ⟨η.all, hall, rfl⟩
          dsimp only at hs
          rwa [relabel_all] at hs
        have hinst : (η.relabel (varTowerCast hwu.choose)).substLast (d.relabel Sum.inl) ∈
            u.formulas :=
          u.closed.mp (u.closed.mem_of_provable (.allInst _ (d.relabel Sum.inl))) hall_u
        have hηrel : (η.relabel (varTowerCast hwu.choose)) =
            (φ.subst (Term.relabel (varTowerCast hwu.choose) ∘ ν)).substBound (Fin.snoc
              (fun i ↦ ((Term.relabel (varTowerCast hwu.choose) (a i)).relabel Sum.inl).relabel
                (Sum.map id Fin.castSucc))
              (Term.var (.inr (Fin.last 0)))) := by
          dsimp only [η]
          rw [show Term.relabel (varTowerCast hwu.choose) ∘ ν =
              fun x ↦ (ν x).relabel (varTowerCast hwu.choose) from rfl,
            ← relabel_subst, relabel_substBound]
          congr 1; funext i
          refine Fin.lastCases (by simp [Term.relabel]) (fun j ↦ ?_) i
          simp [Term.relabel_relabel]; rfl
        rw [hηrel, canonicalInt_all_subst_aux _ _ φ d] at hinst
        exact (canonicalInt_truth_lemma_gen φ u _ _).mpr hinst
  | _, .ex φ, w, ν, a => by
      rw [IntKripkeCarrier.forces_ex]
      dsimp only [canonicalIntKripkeCarrier] at ν a ⊢
      rw [subst_ex, substBound_ex, Fin.last_zero]
      let η : L.IntBoundedFormula (VarTower L V w.layer) 1 :=
        (φ.subst ν).substBound (Fin.snoc
          (fun i ↦ ((a i).relabel Sum.inl).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last 0))))
      constructor
      · rintro ⟨d, hd⟩
        have hmem := (canonicalInt_truth_lemma_gen φ w ν (Fin.snoc a d)).mp hd
        dsimp only [canonicalIntKripkeCarrier] at hmem
        rw [← canonicalInt_all_subst_aux ν a φ d] at hmem; exact w.closed.ex_mem_of_substLast hmem
      · intro hex; obtain ⟨c, hc⟩ := w.existsWitnessed η hex
        refine ⟨Term.var c, (canonicalInt_truth_lemma_gen φ w ν (Fin.snoc a (Term.var c))).mpr ?_⟩
        dsimp only [canonicalIntKripkeCarrier]
        rw [← canonicalInt_all_subst_aux ν a φ (Term.var c)]; exact hc

/-- Truth lemma for `canonicalIntKripkeCarrier`: forcing of any bounded formula at `(k, Γ)`
under term assignments `(ν, a)` holds iff `(φ.subst ν).substBound (a · .relabel .inl) ∈ Γ`. -/
theorem canonicalInt_truth_lemma {V : Type u'} {n : ℕ} (w : CanonicalIntWorld L V)
    (ν : VarTower L V w.layer → (canonicalIntKripkeCarrier L V).domain w)
    (a : Fin n → (canonicalIntKripkeCarrier L V).domain w)
    (φ : L.IntBoundedFormula (VarTower L V w.layer) n) :
    (canonicalIntKripkeCarrier L V).Forces w ν a φ ↔
      ((φ.subst ν).substBound (fun i ↦ Term.relabel Sum.inl (a i))) ∈ w.formulas :=
  canonicalInt_truth_lemma_gen φ w ν a

lemma canonicalInt_truth_lemma_formula {V : Type u'} (w : CanonicalIntWorld L V)
    (φ : L.IntFormula (VarTower L V w.layer)) :
    (canonicalIntKripkeCarrier L V).Forces w
        (Term.var : VarTower L V w.layer → (canonicalIntKripkeCarrier L V).domain w)
        Fin.elim0 φ ↔ φ ∈ w.formulas := by
  have h := canonicalInt_truth_lemma w Term.var Fin.elim0 φ
  have hsb : (φ.subst Term.var).substBound
      (fun i : Fin 0 ↦ Term.relabel Sum.inl (Fin.elim0 i)) = φ := by
    rw [subst_var]; conv_rhs => rw [← substBound_id φ]
    congr 1; funext i; exact Fin.elim0 i
  convert h using 2; exact hsb.symm

end CanonicalModel

/-! ### 4. Strong and Global Kripke Completeness of `∀INT` -/

section CompletenessTheorems

private lemma forces_bigAnd_of_set {L : Language.{u, v}} {V : Type u'} {W : Type w} [Preorder W]
    (M : IntKripkeCarrier.{u, v, w, z} L W) [IsIntKripke M] (w : W) (v : V → M.domain w)
    {Γ : Set (L.IntFormula V)} (hΓ : ∀ ψ ∈ Γ, M.Forces w v Fin.elim0 ψ) :
    ∀ {fs : List (L.IntFormula V)}, (∀ σ ∈ fs, σ ∈ Γ) →
      M.Forces w v Fin.elim0 (bigAnd fs)
  | [], _ => (IntKripkeCarrier.forces_top M w v Fin.elim0).mpr trivial
  | σ :: fs, hfs =>
      (IntKripkeCarrier.forces_and M w v Fin.elim0 σ (bigAnd fs)).mpr
        ⟨hΓ σ (hfs σ List.mem_cons_self),
          forces_bigAnd_of_set M w v hΓ (fs := fs) fun τ hτ ↦ hfs τ (List.mem_cons_of_mem σ hτ)⟩

private lemma openDerivableIPC_of_canonical_entails {L : Language.{u, v}} {V : Type u'}
    (Γ : Set (L.IntFormula V)) (φ : L.IntFormula V)
    (hent : ∀ (w : CanonicalIntWorld L V) (v : V → (canonicalIntKripkeCarrier L V).domain w),
      (∀ θ ∈ Γ, (canonicalIntKripkeCarrier L V).Forces w v Fin.elim0 θ) →
        (canonicalIntKripkeCarrier L V).Forces w v Fin.elim0 φ) :
    OpenDerivableIPC Γ φ := by
  by_contra hnot
  let ι₀ : V → Layer L V 0 0 := baseToLayerZero
  let Γ₀ : Set (L.IntFormula (Layer L V 0 0)) := (fun ψ ↦ ψ.relabel ι₀) '' Γ
  let ψ₀ : L.IntFormula (Layer L V 0 0) := φ.relabel ι₀
  have havoid : IsAvoiding Γ₀ ψ₀ := fun hder ↦
    hnot (openDerivableIPC_relabel_inj baseToLayerZero_injective hder)
  obtain ⟨Δ, hΓ₀Δ, havoidΔ, hclosedΔ, hprimeΔ, hwitΔ⟩ := henkin_extend_ipc 0 havoid
  let w₀ : CanonicalIntWorld L V :=
    ⟨0, Δ, hclosedΔ, hprimeΔ, hwitΔ, hclosedΔ.not_falsum_mem_of_avoiding havoidΔ⟩
  let ν₀ : V → (canonicalIntKripkeCarrier L V).domain w₀ := fun v ↦ Term.var (.inl v)
  have hforcesΓ : ∀ θ ∈ Γ, (canonicalIntKripkeCarrier L V).Forces w₀ ν₀ Fin.elim0 θ := by
    intro θ hθ
    have hmem := hΓ₀Δ ⟨θ.relabel ι₀, ⟨θ, hθ, rfl⟩, rfl⟩
    dsimp only at hmem
    have heq : layerToTower 0 0 ∘ ι₀ = Sum.inl := rfl
    rw [relabel_relabel, heq] at hmem
    change (canonicalIntKripkeCarrier L V).Forces w₀
      ((Term.var : VarTower L V w₀.layer → (canonicalIntKripkeCarrier L V).domain w₀) ∘ Sum.inl)
      Fin.elim0 θ
    rw [← IntKripkeCarrier.forces_relabel (canonicalIntKripkeCarrier L V) w₀ Sum.inl
      (Term.var : VarTower L V w₀.layer → (canonicalIntKripkeCarrier L V).domain w₀)
      Fin.elim0 θ]
    exact (canonicalInt_truth_lemma_formula w₀ (θ.relabel Sum.inl)).mpr hmem
  have hforcesφ := hent w₀ ν₀ hforcesΓ
  have hφ_mem : φ.relabel Sum.inl ∈ Δ := by
    have h1 := (IntKripkeCarrier.forces_relabel (canonicalIntKripkeCarrier L V) w₀ Sum.inl Term.var
      Fin.elim0 φ).mpr hforcesφ
    exact (canonicalInt_truth_lemma_formula w₀ (φ.relabel Sum.inl)).mp h1
  have hψ₀_mem : ψ₀.relabel (layerToTower 0 0) ∈ Δ := by
    dsimp only [ψ₀]
    rwa [relabel_relabel, show layerToTower 0 0 ∘ ι₀ = Sum.inl from rfl]
  exact havoidΔ (.hyp hψ₀_mem)

/-- Strong Kripke completeness of `∀INT` (Thomason 1968, Troelstra & van Dalen 1988): for
arbitrary signature `L` and arbitrary free-variable type `V`,
`Γ ⊢^{open}_{IPC, V} φ ↔ Γ ⊨_{IPC} φ`. -/
theorem openDerivableIPC_iff_kripkeEntailsIPC {L : Language.{u, v}} {V : Type u'}
    (Γ : Set (L.IntFormula V)) (φ : L.IntFormula V) :
    OpenDerivableIPC Γ φ ↔ KripkeEntailsIPC.{u, u', v, max u v u', max u v u'} Γ φ := by
  constructor
  · rintro ⟨fs, hfs, hp⟩ W _ M _ w v hΓ
    have hval := Provable.validInKripke (M := M) (fun _ h ↦ False.elim h) hp
    have hbig := forces_bigAnd_of_set M w v hΓ hfs
    have himp := (IntKripkeCarrier.forces_imp M w v Fin.elim0 (bigAnd fs) φ).mp
      (hval w v Fin.elim0) le_rfl
    have htrans_v : M.trans le_rfl ∘ v = v := funext fun x ↦ M.trans_self le_rfl (v x)
    have htrans_a : M.trans le_rfl ∘ (Fin.elim0 : Fin 0 → M.domain w) = Fin.elim0 :=
      funext fun i ↦ Fin.elim0 i
    rw [htrans_v, htrans_a] at himp; exact himp hbig
  · intro hent; exact openDerivableIPC_of_canonical_entails Γ φ fun w ν hΓ ↦ hent _ w ν hΓ

/-- Global Kripke completeness of `∀INT` at arbitrary bound depth `n`: `∅ ⊢ φ` if and only if
`φ` is globally valid in all `[IsIntKripke M]` expanding-domain intuitionistic Kripke models. -/
theorem provable_iff_validInKripke {L : Language.{u, v}} {V : Type u'} {n : ℕ}
    (φ : L.IntBoundedFormula V n) :
    Provable (∅ : Set (L.IntFormula V)) φ ↔
      ∀ ⦃W : Type max u v u'⦄ [Preorder W]
        (M : IntKripkeCarrier.{u, v, max u v u', max u v u'} L W) [IsIntKripke M],
        M.ValidInKripke φ := by
  constructor
  · intro h _ _ M _; exact Provable.validInKripke (fun _ hm ↦ False.elim hm) h
  · intro hval; rw [← provable_alls_iff φ]
    have hent : KripkeEntailsIPC.{u, u', v, max u v u', max u v u'} ∅ φ.alls :=
      fun W _ M _ w v _ ↦ IntKripkeCarrier.ValidInKripke.alls (hval M) w v Fin.elim0
    obtain ⟨fs, hfs, hp⟩ := (openDerivableIPC_iff_kripkeEntailsIPC ∅ φ.alls).mpr hent
    have hnil : fs = [] := List.eq_nil_iff_forall_not_mem.mpr fun σ hσ ↦ hfs σ hσ
    subst hnil; exact .mp hp Provable.top

/-- Deductive Kripke completeness of `IntFOProvable`: `IntFOProvable L V φ` holds iff `φ` is
globally valid in all `[IsIntKripke M]` expanding-domain intuitionistic Kripke models. -/
theorem intFOProvable_iff_validInKripke {L : Language.{u, v}} {V : Type u'}
    (φ : L.IntFormula V) :
    IntFOProvable L V φ ↔
      ∀ ⦃W : Type max u v u'⦄ [Preorder W]
        (M : IntKripkeCarrier.{u, v, max u v u', max u v u'} L W) [IsIntKripke M],
        M.ValidInKripke φ :=
  provable_iff_validInKripke φ

end CompletenessTheorems
end IntuitionisticPredicate
end PaperLib
