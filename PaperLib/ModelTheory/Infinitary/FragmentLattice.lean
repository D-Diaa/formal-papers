/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.FirstOrderImage
public import TauCeti.ModelTheory.Infinitary.LanguageMap
public import Mathlib.Order.Closure

import TauCeti.ModelTheory.Infinitary.FormationClosed
import TauCeti.ModelTheory.Infinitary.Fragment
import TauCeti.ModelTheory.Infinitary.NegationClosed
import TauCeti.ModelTheory.Infinitary.Symbols
import Mathlib.Data.Set.Countable
import Mathlib.Order.CompleteLattice.Basic

/-!
# Closure Operators, Order Isomorphisms, and Lattice Separations for Infinitary Fragments

This module develops Kuratowski–Moore closure operators for negation-closed and formation-closed
fragments of `L_{ω₁ω}`, order-isomorphic transport of fragments along first-order language
equivalences `L ≃ᴸ L'`, signature countability extraction for countable formation-closed fragments,
and strict separations in the complete lattice `Fragment L`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FirstOrder.Language.Fragment.negationClosureOperator`: bundled `ClosureOperator` on
  sets of arity-tagged `L_{ω₁ω}` formulas whose closed sets are underlying sets of negation-closed
  fragments.
- `PaperLib.FirstOrder.Language.Fragment.formationClosureOperator`: bundled `ClosureOperator` on
  sets of arity-tagged `L_{ω₁ω}` formulas whose closed sets are underlying sets of formation-closed
  fragments.
- `PaperLib.FirstOrder.Language.LEquiv.onFragment`: order isomorphism `Fragment L ≃o Fragment L'`
  induced by a first-order language equivalence `e : L ≃ᴸ L'`.

## Main results

- `PaperLib.FirstOrder.Language.Fragment.negationClosure_idem`,
  `PaperLib.FirstOrder.Language.Fragment.negationClosure_sInf_eq`,
  `PaperLib.FirstOrder.Language.Fragment.formationClosure_isNegationClosed`,
  `PaperLib.FirstOrder.Language.Fragment.formationClosure_idem`,
  `PaperLib.FirstOrder.Language.Fragment.formationClosure_sInf_eq`,
  `PaperLib.FirstOrder.Language.Fragment.negationClosureOperator_subset_formationClosureOperator`:
  idempotence, Moore infimum characterizations, and comparison of the negation and formation
  closure operators.
- `PaperLib.FirstOrder.Language.Fragment.FormationClosed.countable_symbols`: every countable
  formation-closed fragment forces the full symbol type `L.Symbols` to be countable.
- `PaperLib.FirstOrder.Language.LEquiv.isAtomic_onBoundedFormulaInf`,
  `PaperLib.FirstOrder.Language.LEquiv.onFragment_negationClosed_iff`,
  `PaperLib.FirstOrder.Language.LEquiv.onFragment_formationClosed_iff`,
  `PaperLib.FirstOrder.Language.LEquiv.onFragment_generated`,
  `PaperLib.FirstOrder.Language.LEquiv.onFragment_negationClosure`,
  `PaperLib.FirstOrder.Language.LEquiv.onFragment_formationClosure`,
  `PaperLib.FirstOrder.Language.LEquiv.onFragment_firstOrder`: preservation of atomicity,
  negation-closedness, formation-closedness, closure operators, and the finitary image fragment
  along `L ≃ᴸ L'`.
- `PaperLib.FirstOrder.Language.Fragment.firstOrder_lt_top`,
  `PaperLib.FirstOrder.Language.Fragment.not_countable_top`,
  `PaperLib.FirstOrder.Language.Fragment.not_formationClosed_bot`,
  `PaperLib.FirstOrder.Language.Fragment.not_negationClosed_generated_falsum`,
  `PaperLib.FirstOrder.Language.Fragment.generated_falsum_lt_negationClosure`: strict lattice and
  countability separations among `⊥`, generated fragments, negation-closed fragments,
  `Fragment.firstOrder L`, and `⊤`.

## References

- H. Jerome Keisler (1971), *Model Theory for Infinitary Logic*, Studies in Logic and the
  Foundations of Mathematics 62, North-Holland, ISBN `0-7204-2258-2`, Chapter 1.
- Jon Barwise (1975), *Admissible Sets and Structures*, Perspectives in Mathematical Logic,
  Springer, `doi:10.1007/978-3-662-11035-5`, Chapter III.
-/

public section

open Cardinal FirstOrder
open FirstOrder.Language hiding Equiv

namespace PaperLib.FirstOrder.Language

universe u v u' v' u'' v'' uα uι

namespace Fragment

section ClosureOperators

variable {L : Language.{u, v}}

/-- Idempotence of `Fragment.negationClosure` on the underlying formula set of a fragment. -/
@[simp]
theorem negationClosure_idem (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Fragment.negationClosure (Fragment.negationClosure S : Set (Σ n, L.BoundedFormulaω Empty n)) =
      Fragment.negationClosure S :=
  (Fragment.negationClosed_negationClosure S).negationClosure_eq

/-- Moore family infimum representation of `Fragment.negationClosure`. -/
theorem negationClosure_sInf_eq (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Fragment.negationClosure S = sInf {A : Fragment L | A.NegationClosed ∧ S ⊆ A} := by
  ext p
  simp [Fragment.mem_negationClosure, and_imp]

/-- Bundled `ClosureOperator` on formula sets induced by `Fragment.negationClosure`. -/
@[expose]
def negationClosureOperator (L : Language.{u, v}) :
    ClosureOperator (Set (Σ n, L.BoundedFormulaω Empty n)) :=
  ClosureOperator.ofPred
    (fun S ↦ (Fragment.negationClosure S : Set (Σ n, L.BoundedFormulaω Empty n)))
    (fun S ↦ ∃ A : Fragment L, A.NegationClosed ∧ (A : Set (Σ n, L.BoundedFormulaω Empty n)) = S)
    Fragment.subset_negationClosure
    (fun S ↦ ⟨Fragment.negationClosure S, Fragment.negationClosed_negationClosure S, rfl⟩)
    (fun _ _ hST ⟨A, hA, hAT⟩ ↦ by
      subst hAT
      exact SetLike.coe_subset_coe.mpr ((Fragment.negationClosure_le_iff hA).mpr hST))

/-- Applying `negationClosureOperator L` yields the underlying set of `Fragment.negationClosure`. -/
@[grind =]
theorem negationClosureOperator_apply (L : Language.{u, v})
    (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    negationClosureOperator L S =
      (Fragment.negationClosure S : Set (Σ n, L.BoundedFormulaω Empty n)) :=
  rfl

/-- Closed sets of `negationClosureOperator L` are underlying sets of negation-closed fragments. -/
theorem negationClosureOperator_isClosed_iff (L : Language.{u, v})
    (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    (negationClosureOperator L).IsClosed S ↔
      ∃ A : Fragment L, A.NegationClosed ∧ (A : Set (Σ n, L.BoundedFormulaω Empty n)) = S :=
  Iff.rfl

/-- A fragment's underlying set is closed for `negationClosureOperator L` iff `A.NegationClosed`. -/
@[simp]
theorem negationClosureOperator_isClosed_coe (L : Language.{u, v}) (A : Fragment L) :
    (negationClosureOperator L).IsClosed (A : Set (Σ n, L.BoundedFormulaω Empty n)) ↔
      A.NegationClosed := by
  rw [negationClosureOperator_isClosed_iff]
  exact ⟨fun ⟨B, hB, hBA⟩ ↦ SetLike.coe_injective hBA ▸ hB, fun hA ↦ ⟨A, hA, rfl⟩⟩

/-- The formation closure of any set of formulas is negation-closed. -/
theorem formationClosure_isNegationClosed (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    (Fragment.formationClosure S).NegationClosed :=
  (Fragment.formationClosed_formationClosure S).negationClosed

/-- Idempotence of `Fragment.formationClosure` on the underlying formula set of a fragment. -/
@[simp]
theorem formationClosure_idem (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Fragment.formationClosure (Fragment.formationClosure S : Set (Σ n, L.BoundedFormulaω Empty n)) =
      Fragment.formationClosure S :=
  (Fragment.formationClosed_formationClosure S).formationClosure_eq

/-- Moore family infimum representation of `Fragment.formationClosure`. -/
theorem formationClosure_sInf_eq (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Fragment.formationClosure S = sInf {A : Fragment L | A.FormationClosed ∧ S ⊆ A} := by
  ext p
  simp [Fragment.mem_formationClosure, and_imp]

/-- Set-level inclusion `negationClosure S ⊆ formationClosure S`. -/
theorem negationClosure_subset_formationClosure (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    (Fragment.negationClosure S : Set (Σ n, L.BoundedFormulaω Empty n)) ⊆
      Fragment.formationClosure S :=
  SetLike.coe_subset_coe.mpr (Fragment.negationClosure_le_formationClosure S)

/-- Bundled `ClosureOperator` on formula sets induced by `Fragment.formationClosure`. -/
@[expose]
def formationClosureOperator (L : Language.{u, v}) :
    ClosureOperator (Set (Σ n, L.BoundedFormulaω Empty n)) :=
  ClosureOperator.ofPred
    (fun S ↦ (Fragment.formationClosure S : Set (Σ n, L.BoundedFormulaω Empty n)))
    (fun S ↦ ∃ A : Fragment L,
      A.FormationClosed ∧ (A : Set (Σ n, L.BoundedFormulaω Empty n)) = S)
    Fragment.subset_formationClosure
    (fun S ↦ ⟨Fragment.formationClosure S, Fragment.formationClosed_formationClosure S, rfl⟩)
    (fun _ _ hST ⟨A, hA, hAT⟩ ↦ by
      subst hAT
      exact SetLike.coe_subset_coe.mpr ((Fragment.formationClosure_le_iff hA).mpr hST))

/-- Applying `formationClosureOperator L` yields the underlying set of
`Fragment.formationClosure`. -/
@[grind =]
theorem formationClosureOperator_apply (L : Language.{u, v})
    (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    formationClosureOperator L S =
      (Fragment.formationClosure S : Set (Σ n, L.BoundedFormulaω Empty n)) :=
  rfl

/-- Closed sets of `formationClosureOperator L` are underlying sets of formation-closed
fragments. -/
theorem formationClosureOperator_isClosed_iff (L : Language.{u, v})
    (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    (formationClosureOperator L).IsClosed S ↔
      ∃ A : Fragment L, A.FormationClosed ∧ (A : Set (Σ n, L.BoundedFormulaω Empty n)) = S :=
  Iff.rfl

/-- A fragment's underlying set is closed for `formationClosureOperator L` iff
`A.FormationClosed`. -/
@[simp]
theorem formationClosureOperator_isClosed_coe (L : Language.{u, v}) (A : Fragment L) :
    (formationClosureOperator L).IsClosed (A : Set (Σ n, L.BoundedFormulaω Empty n)) ↔
      A.FormationClosed := by
  rw [formationClosureOperator_isClosed_iff]
  exact ⟨fun ⟨B, hB, hBA⟩ ↦ SetLike.coe_injective hBA ▸ hB, fun hA ↦ ⟨A, hA, rfl⟩⟩

/-- Pointwise inclusion `negationClosureOperator L S ⊆ formationClosureOperator L S` on formula
sets. -/
theorem negationClosureOperator_subset_formationClosureOperator (L : Language.{u, v})
    (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    negationClosureOperator L S ⊆ formationClosureOperator L S :=
  negationClosure_subset_formationClosure S

/-- Every countable formation-closed fragment forces the full symbol set `L.Symbols` to be
countable. -/
theorem FormationClosed.countable_symbols {A : Fragment L} (hA : A.FormationClosed)
    (hc : (A : Set (Σ n, L.BoundedFormulaω Empty n)).Countable) :
    Countable L.Symbols :=
  @instCountableSum _ _ (hA.countable_functions hc) (hA.countable_relations hc)

end ClosureOperators

section Separations

/-- Strict separation `Fragment.firstOrder L < (⊤ : Fragment L)`: the countable conjunction
`⋀_{k : ℕ} ⊥` lies in `⊤` but is not the image of any finitary formula. -/
theorem firstOrder_lt_top (L : Language.{u, v}) :
    Fragment.firstOrder L < (⊤ : Fragment L) := by
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  let φ : L.BoundedFormulaω Empty 0 :=
    BoundedFormulaInf.iInf (fun _ : ℕ ↦ (.falsum : L.BoundedFormulaω Empty 0))
  have hmem : (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Fragment.firstOrder L :=
    htop ▸ Fragment.mem_top ⟨0, φ⟩
  obtain ⟨ψ, hψ⟩ := Fragment.mem_firstOrder_iff.1 hmem
  cases ψ with
  | falsum | equal _ _ | rel _ _ | imp _ _ | all _ => simp [φ] at hψ

/-- The top fragment `⊤ : Fragment L` is uncountable over every language `L`. -/
theorem not_countable_top (L : Language.{u, v}) :
    ¬ ((⊤ : Fragment L) : Set (Σ n, L.BoundedFormulaω Empty n)).Countable := by
  intro hc
  let emb : (ℕ → Bool) → (⊤ : Fragment L) := fun f ↦
    ⟨⟨0, BoundedFormulaInf.iInf
      (fun n : ℕ ↦ if f n then (⊤ : L.BoundedFormulaω Empty 0) else ⊥)⟩,
      Fragment.mem_top _⟩
  have hemb : Function.Injective emb := by
    intro f g hfg
    funext n
    have h0 : (⟨0, BoundedFormulaInf.iInf
        (fun k : ℕ ↦ if f k then (⊤ : L.BoundedFormulaω Empty 0) else ⊥)⟩ :
        Σ n, L.BoundedFormulaω Empty n) =
        ⟨0, BoundedFormulaInf.iInf
          (fun k : ℕ ↦ if g k then (⊤ : L.BoundedFormulaω Empty 0) else ⊥)⟩ :=
      congrArg Subtype.val hfg
    have h0' : BoundedFormulaInf.iInf
        (fun k : ℕ ↦ if f k then (⊤ : L.BoundedFormulaω Empty 0) else ⊥) =
        BoundedFormulaInf.iInf
          (fun k : ℕ ↦ if g k then (⊤ : L.BoundedFormulaω Empty 0) else ⊥) := by
      simpa using h0
    have hn := congrFun (BoundedFormulaInf.iInf.inj h0') n
    by_cases hf : f n = true <;> by_cases hg : g n = true
    · rw [hf, hg]
    · have hg' : g n = false := Bool.eq_false_iff.mpr hg
      rw [hf, hg'] at hn
      simp only [↓reduceIte, Bool.false_eq_true] at hn
      have hne : (⊤ : L.BoundedFormulaω Empty 0) ≠ ⊥ := by
        rw [BoundedFormulaInf.top_def, BoundedFormulaInf.bot_def]
        exact fun h ↦ by cases h
      exact absurd hn hne
    · have hf' : f n = false := Bool.eq_false_iff.mpr hf
      rw [hf', hg] at hn
      simp only [Bool.false_eq_true, ↓reduceIte] at hn
      have hne : (⊥ : L.BoundedFormulaω Empty 0) ≠ ⊤ := by
        rw [BoundedFormulaInf.top_def, BoundedFormulaInf.bot_def]
        exact fun h ↦ by cases h
      exact absurd hn hne
    · rw [Bool.eq_false_iff.mpr hf, Bool.eq_false_iff.mpr hg]
  have hsub : Countable (ℕ → Bool) := @Function.Injective.countable _ _ hc.to_subtype emb hemb
  have hle : #(ℕ → Bool) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hsub
  have hlt : ℵ₀ < #(ℕ → Bool) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.lift_ofNat]
    exact Cardinal.cantor (ℵ₀ : Cardinal.{0})
  exact not_le_of_gt hlt hle

/-- The empty fragment `⊥ : Fragment L` is not formation-closed (even though it is
negation-closed). -/
theorem not_formationClosed_bot (L : Language.{u, v}) :
    ¬ (⊥ : Fragment L).FormationClosed :=
  fun h ↦ Fragment.notMem_bot ⟨0, ⊥⟩ (h.bot_mem 0)

private theorem eq_falsum_of_generatedFrom_singleton_falsum {L : Language.{u, v}}
    {p : Σ n, L.BoundedFormulaω Empty n}
    (hp : Fragment.GeneratedFrom {⟨0, (.falsum : L.BoundedFormulaω Empty 0)⟩} p) :
    p = ⟨0, .falsum⟩ := by
  induction hp with
  | base h => exact h
  | imp_left _ ih => cases ih
  | imp_right _ ih => cases ih
  | all_body _ ih => cases ih
  | iInf_comp _ _ ih => cases ih
  | iSup_comp _ _ ih => cases ih

/-- The fragment generated by `{⟨0, ⊥⟩}` is non-bot (`≠ ⊥`). -/
theorem generated_falsum_ne_bot (L : Language.{u, v}) :
    Fragment.generated {⟨0, (.falsum : L.BoundedFormulaω Empty 0)⟩} ≠ ⊥ := by
  have hmem : (⟨0, (.falsum : L.BoundedFormulaω Empty 0)⟩ : Σ n, L.BoundedFormulaω Empty n) ∈
      Fragment.generated {⟨0, (.falsum : L.BoundedFormulaω Empty 0)⟩} :=
    Fragment.subset_generated _ rfl
  exact fun hbot ↦ Fragment.notMem_bot ⟨0, .falsum⟩ (hbot ▸ hmem)

/-- The fragment generated by `{⟨0, ⊥⟩}` is not negation-closed. -/
theorem not_negationClosed_generated_falsum (L : Language.{u, v}) :
    ¬ (Fragment.generated {⟨0, (.falsum : L.BoundedFormulaω Empty 0)⟩}).NegationClosed := by
  intro hneg
  have hmem : (⟨0, (.falsum : L.BoundedFormulaω Empty 0)⟩ : Σ n, L.BoundedFormulaω Empty n) ∈
      Fragment.generated {⟨0, (.falsum : L.BoundedFormulaω Empty 0)⟩} :=
    Fragment.subset_generated _ rfl
  have hnot : (⟨0, (.falsum : L.BoundedFormulaω Empty 0).not⟩ :
      Σ n, L.BoundedFormulaω Empty n) ∈
      Fragment.generated {⟨0, (.falsum : L.BoundedFormulaω Empty 0)⟩} :=
    hneg.not_mem hmem
  have heq := eq_falsum_of_generatedFrom_singleton_falsum (Fragment.mem_generated.mp hnot)
  have hform : (.falsum : L.BoundedFormulaω Empty 0).not = .falsum :=
    eq_of_heq (Sigma.mk.inj_iff.1 heq).2
  cases hform

/-- The fragment generated by `{⟨0, ⊥⟩}` lies strictly below its negation closure. -/
theorem generated_falsum_lt_negationClosure (L : Language.{u, v}) :
    Fragment.generated {⟨0, (.falsum : L.BoundedFormulaω Empty 0)⟩} <
      Fragment.negationClosure {⟨0, (.falsum : L.BoundedFormulaω Empty 0)⟩} := by
  refine lt_of_le_of_ne (Fragment.generated_le_negationClosure _) fun heq ↦ ?_
  apply not_negationClosed_generated_falsum L
  rw [heq]
  exact Fragment.negationClosed_negationClosure _

end Separations

end Fragment

namespace LEquiv

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}

/-- `FirstOrder.Language.LEquiv.onBoundedFormulaInf` on `LEquiv.refl L` is `Equiv.refl`. -/
@[simp]
theorem onBoundedFormulaInf_refl (L : Language.{u, v}) (ι : Type uι) (α : Type uα) (n : ℕ) :
    (FirstOrder.Language.LEquiv.refl L).onBoundedFormulaInf (ι := ι) (α := α) (n := n) =
      Equiv.refl (L.BoundedFormulaInf ι α n) := by
  ext φ
  simp [FirstOrder.Language.LEquiv.onBoundedFormulaInf_apply, LHom.id_onBoundedFormulaInf]

/-- Composition of `FirstOrder.Language.LEquiv.onBoundedFormulaInf` along `LEquiv.trans`. -/
theorem onBoundedFormulaInf_trans (e₁ : L ≃ᴸ L') (e₂ : L' ≃ᴸ L'') (ι : Type uι) (α : Type uα)
    (n : ℕ) :
    (e₁.trans e₂).onBoundedFormulaInf (ι := ι) (α := α) (n := n) =
      (e₁.onBoundedFormulaInf (ι := ι) (α := α) (n := n)).trans
        (e₂.onBoundedFormulaInf (ι := ι) (α := α) (n := n)) := by
  ext φ
  simp [FirstOrder.Language.LEquiv.onBoundedFormulaInf_apply, LHom.comp_onBoundedFormulaInf]

private theorem isAtomic_onBoundedFormulaInf_aux {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (g : L₁ →ᴸ L₂) {ι : Type uι} {α : Type uα} {n : ℕ}
    {φ : L₁.BoundedFormulaInf ι α n} (h : φ.IsAtomic) : (g.onBoundedFormulaInf φ).IsAtomic := by
  cases h with
  | equal t₁ t₂ => rw [LHom.onBoundedFormulaInf_equal]; exact .equal _ _
  | rel R ts => rw [LHom.onBoundedFormulaInf_rel]; exact .rel _ _

/-- Translation along a language equivalence preserves and reflects atomicity of infinitary
formulas. -/
@[simp]
theorem isAtomic_onBoundedFormulaInf (e : L ≃ᴸ L') {ι : Type uι} {α : Type uα} {n : ℕ}
    (φ : L.BoundedFormulaInf ι α n) :
    (e.toLHom.onBoundedFormulaInf φ).IsAtomic ↔ φ.IsAtomic := by
  refine ⟨fun h ↦ ?_, isAtomic_onBoundedFormulaInf_aux e.toLHom⟩
  have hinv := isAtomic_onBoundedFormulaInf_aux e.invLHom h
  rwa [← LHom.comp_onBoundedFormulaInf, e.left_inv, LHom.id_onBoundedFormulaInf] at hinv

private def mapFragmentFun (e : L ≃ᴸ L') (A : Fragment L) : Fragment L' where
  toSet := {p | ⟨p.1, e.invLHom.onBoundedFormulaInf p.2⟩ ∈ A}
  imp_left_mem' {n φ ψ} h := by
    change (⟨n, e.invLHom.onBoundedFormulaInf (φ.imp ψ)⟩ :
      Σ n, L.BoundedFormulaω Empty n) ∈ A at h
    rw [LHom.onBoundedFormulaInf_imp] at h
    exact A.imp_left_mem h
  imp_right_mem' {n φ ψ} h := by
    change (⟨n, e.invLHom.onBoundedFormulaInf (φ.imp ψ)⟩ :
      Σ n, L.BoundedFormulaω Empty n) ∈ A at h
    rw [LHom.onBoundedFormulaInf_imp] at h
    exact A.imp_right_mem h
  all_mem' {n φ} h := by
    change (⟨n, e.invLHom.onBoundedFormulaInf φ.all⟩ :
      Σ n, L.BoundedFormulaω Empty n) ∈ A at h
    rw [LHom.onBoundedFormulaInf_all] at h
    exact A.all_mem h
  iInf_mem' {n φs} h k := by
    change (⟨n, e.invLHom.onBoundedFormulaInf (.iInf φs)⟩ :
      Σ n, L.BoundedFormulaω Empty n) ∈ A at h
    rw [LHom.onBoundedFormulaInf_iInf] at h
    exact A.iInf_mem h k
  iSup_mem' {n φs} h k := by
    change (⟨n, e.invLHom.onBoundedFormulaInf (.iSup φs)⟩ :
      Σ n, L.BoundedFormulaω Empty n) ∈ A at h
    rw [LHom.onBoundedFormulaInf_iSup] at h
    exact A.iSup_mem h k

private theorem mapFragmentFun_left_inv (e : L ≃ᴸ L') (A : Fragment L) :
    mapFragmentFun e.symm (mapFragmentFun e A) = A := by
  ext ⟨n, φ⟩
  change (⟨n, e.invLHom.onBoundedFormulaInf (e.toLHom.onBoundedFormulaInf φ)⟩ :
    Σ n, L.BoundedFormulaω Empty n) ∈ A ↔ ⟨n, φ⟩ ∈ A
  rw [← LHom.comp_onBoundedFormulaInf, e.left_inv, LHom.id_onBoundedFormulaInf]

private theorem mapFragmentFun_right_inv (e : L ≃ᴸ L') (B : Fragment L') :
    mapFragmentFun e (mapFragmentFun e.symm B) = B :=
  mapFragmentFun_left_inv e.symm B

/-- Order isomorphism `Fragment L ≃o Fragment L'` induced by `e : L ≃ᴸ L'`. -/
def onFragment (e : L ≃ᴸ L') : Fragment L ≃o Fragment L' where
  toFun := mapFragmentFun e
  invFun := mapFragmentFun e.symm
  left_inv := mapFragmentFun_left_inv e
  right_inv := mapFragmentFun_right_inv e
  map_rel_iff' {A B} := by
    refine ⟨fun h ⟨n, φ⟩ hA ↦ ?_, fun h ⟨n, ψ⟩ hA ↦ h hA⟩
    have hmem : (⟨n, e.toLHom.onBoundedFormulaInf φ⟩ :
        Σ n, L'.BoundedFormulaω Empty n) ∈ mapFragmentFun e A := by
      change (⟨n, e.invLHom.onBoundedFormulaInf (e.toLHom.onBoundedFormulaInf φ)⟩ :
        Σ n, L.BoundedFormulaω Empty n) ∈ A
      rwa [← LHom.comp_onBoundedFormulaInf, e.left_inv, LHom.id_onBoundedFormulaInf]
    have hmemB := h hmem
    change (⟨n, e.invLHom.onBoundedFormulaInf (e.toLHom.onBoundedFormulaInf φ)⟩ :
      Σ n, L.BoundedFormulaω Empty n) ∈ B at hmemB
    rwa [← LHom.comp_onBoundedFormulaInf, e.left_inv, LHom.id_onBoundedFormulaInf] at hmemB

/-- Membership characterization for `LEquiv.onFragment`. -/
@[simp]
theorem onFragment_mem_iff (e : L ≃ᴸ L') (A : Fragment L) {n : ℕ}
    (ψ : L'.BoundedFormulaω Empty n) :
    (⟨n, ψ⟩ : Σ n, L'.BoundedFormulaω Empty n) ∈ onFragment e A ↔
      (⟨n, e.invLHom.onBoundedFormulaInf ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A :=
  Iff.rfl

/-- Inverse membership characterization for `LEquiv.onFragment`. -/
theorem onFragment_symm_mem_iff (e : L ≃ᴸ L') (B : Fragment L') {n : ℕ}
    (φ : L.BoundedFormulaω Empty n) :
    (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ (onFragment e).symm B ↔
      (⟨n, e.toLHom.onBoundedFormulaInf φ⟩ : Σ n, L'.BoundedFormulaω Empty n) ∈ B :=
  Iff.rfl

/-- Forward membership characterization for `LEquiv.onFragment`. -/
theorem onFragment_onBoundedFormulaInf_mem_iff (e : L ≃ᴸ L') (A : Fragment L) {n : ℕ}
    (φ : L.BoundedFormulaω Empty n) :
    (⟨n, e.toLHom.onBoundedFormulaInf φ⟩ : Σ n, L'.BoundedFormulaω Empty n) ∈ onFragment e A ↔
      (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A := by
  rw [onFragment_mem_iff, ← LHom.comp_onBoundedFormulaInf, e.left_inv, LHom.id_onBoundedFormulaInf]

/-- Symmetry of `LEquiv.onFragment` agrees with `onFragment` of `e.symm`. -/
@[simp]
theorem onFragment_symm (e : L ≃ᴸ L') : (onFragment e).symm = onFragment e.symm :=
  RelIso.ext fun B ↦ Fragment.ext fun p ↦
    (onFragment_symm_mem_iff e B p.2).trans (onFragment_mem_iff e.symm B p.2).symm

/-- `LEquiv.onFragment` on `LEquiv.refl L` is `OrderIso.refl`. -/
@[simp]
theorem onFragment_refl (L : Language.{u, v}) :
    onFragment (FirstOrder.Language.LEquiv.refl L) = OrderIso.refl (Fragment L) := by
  ext A ⟨n, φ⟩
  simp [LHom.id_onBoundedFormulaInf]

/-- Composition of `LEquiv.onFragment` along `LEquiv.trans`. -/
theorem onFragment_trans (e₁ : L ≃ᴸ L') (e₂ : L' ≃ᴸ L'') :
    onFragment (e₁.trans e₂) = (onFragment e₁).trans (onFragment e₂) := by
  ext A ⟨n, φ⟩
  simp [LHom.comp_onBoundedFormulaInf]

private theorem onFragment_negationClosed_of (e : L ≃ᴸ L') {A : Fragment L}
    (hA : A.NegationClosed) : (onFragment e A).NegationClosed where
  not_mem {n ψ} hψ := by
    rw [onFragment_mem_iff] at hψ ⊢
    rw [LHom.onBoundedFormulaInf_not]
    exact hA.not_mem hψ

/-- `LEquiv.onFragment` preserves and reflects `Fragment.NegationClosed`. -/
@[simp]
theorem onFragment_negationClosed_iff (e : L ≃ᴸ L') (A : Fragment L) :
    (onFragment e A).NegationClosed ↔ A.NegationClosed := by
  refine ⟨fun h ↦ ?_, onFragment_negationClosed_of e⟩
  have hsymm := onFragment_negationClosed_of e.symm h
  rwa [← onFragment_symm, (onFragment e).symm_apply_apply] at hsymm

private theorem onFragment_formationClosed_of (e : L ≃ᴸ L') {A : Fragment L}
    (hA : A.FormationClosed) : (onFragment e A).FormationClosed where
  bot_mem n := by
    rw [onFragment_mem_iff, LHom.onBoundedFormulaInf_bot]
    exact hA.bot_mem n
  atomic_mem {n ψ} hψ := by
    rw [onFragment_mem_iff]
    exact hA.atomic_mem ((isAtomic_onBoundedFormulaInf e.symm ψ).mpr hψ)
  imp_mem {n φ ψ} hφ hψ := by
    rw [onFragment_mem_iff] at hφ hψ ⊢
    rw [LHom.onBoundedFormulaInf_imp]
    exact hA.imp_mem hφ hψ
  all_mem {n φ} hφ := by
    rw [onFragment_mem_iff] at hφ ⊢
    rw [LHom.onBoundedFormulaInf_all]
    exact hA.all_mem hφ
  mapBound_mem {m k φ} f hφ := by
    rw [onFragment_mem_iff] at hφ ⊢
    rw [LHom.onBoundedFormulaInf_mapBound]
    exact hA.mapBound_mem f hφ

/-- `LEquiv.onFragment` preserves and reflects `Fragment.FormationClosed`. -/
@[simp]
theorem onFragment_formationClosed_iff (e : L ≃ᴸ L') (A : Fragment L) :
    (onFragment e A).FormationClosed ↔ A.FormationClosed := by
  refine ⟨fun h ↦ ?_, onFragment_formationClosed_of e⟩
  have hsymm := onFragment_formationClosed_of e.symm h
  rwa [← onFragment_symm, (onFragment e).symm_apply_apply] at hsymm

/-- `LEquiv.onFragment` commutes with `Fragment.generated`. -/
@[simp]
theorem onFragment_generated (e : L ≃ᴸ L') (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    onFragment e (Fragment.generated S) =
      Fragment.generated
        ((fun p : Σ n, L.BoundedFormulaω Empty n ↦
          ⟨p.1, e.toLHom.onBoundedFormulaInf p.2⟩) '' S) := by
  refine le_antisymm ?_ ?_
  · rw [(onFragment e).to_galoisConnection.le_iff_le, Fragment.generated_le_iff]
    rintro ⟨n, φ⟩ hφ
    rw [SetLike.mem_coe, onFragment_symm_mem_iff]
    exact Fragment.subset_generated _ ⟨⟨n, φ⟩, hφ, rfl⟩
  · rw [Fragment.generated_le_iff]
    rintro _ ⟨⟨n, φ⟩, hφ, rfl⟩
    exact (onFragment_onBoundedFormulaInf_mem_iff e (Fragment.generated S) φ).mpr
      (Fragment.subset_generated S hφ)

/-- `LEquiv.onFragment` commutes with `Fragment.negationClosure`. -/
@[simp]
theorem onFragment_negationClosure (e : L ≃ᴸ L') (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    onFragment e (Fragment.negationClosure S) =
      Fragment.negationClosure
        ((fun p : Σ n, L.BoundedFormulaω Empty n ↦
          ⟨p.1, e.toLHom.onBoundedFormulaInf p.2⟩) '' S) := by
  refine le_antisymm ?_ ?_
  · rw [(onFragment e).to_galoisConnection.le_iff_le, Fragment.negationClosure_le_iff
      (by rw [onFragment_symm, onFragment_negationClosed_iff]
          exact Fragment.negationClosed_negationClosure _)]
    rintro ⟨n, φ⟩ hφ
    rw [SetLike.mem_coe, onFragment_symm_mem_iff]
    exact Fragment.subset_negationClosure _ ⟨⟨n, φ⟩, hφ, rfl⟩
  · rw [Fragment.negationClosure_le_iff
      ((onFragment_negationClosed_iff e _).mpr (Fragment.negationClosed_negationClosure S))]
    rintro _ ⟨⟨n, φ⟩, hφ, rfl⟩
    exact (onFragment_onBoundedFormulaInf_mem_iff e (Fragment.negationClosure S) φ).mpr
      (Fragment.subset_negationClosure S hφ)

/-- `LEquiv.onFragment` commutes with `Fragment.formationClosure`. -/
@[simp]
theorem onFragment_formationClosure (e : L ≃ᴸ L') (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    onFragment e (Fragment.formationClosure S) =
      Fragment.formationClosure
        ((fun p : Σ n, L.BoundedFormulaω Empty n ↦
          ⟨p.1, e.toLHom.onBoundedFormulaInf p.2⟩) '' S) := by
  refine le_antisymm ?_ ?_
  · rw [(onFragment e).to_galoisConnection.le_iff_le, Fragment.formationClosure_le_iff
      (by rw [onFragment_symm, onFragment_formationClosed_iff]
          exact Fragment.formationClosed_formationClosure _)]
    rintro ⟨n, φ⟩ hφ
    rw [SetLike.mem_coe, onFragment_symm_mem_iff]
    exact Fragment.subset_formationClosure _ ⟨⟨n, φ⟩, hφ, rfl⟩
  · rw [Fragment.formationClosure_le_iff
      ((onFragment_formationClosed_iff e _).mpr (Fragment.formationClosed_formationClosure S))]
    rintro _ ⟨⟨n, φ⟩, hφ, rfl⟩
    exact (onFragment_onBoundedFormulaInf_mem_iff e (Fragment.formationClosure S) φ).mpr
      (Fragment.subset_formationClosure S hφ)

/-- `LEquiv.onFragment` maps `Fragment.firstOrder L` to `Fragment.firstOrder L'`. -/
@[simp]
theorem onFragment_firstOrder (e : L ≃ᴸ L') :
    onFragment e (Fragment.firstOrder L) = Fragment.firstOrder L' := by
  rw [← Fragment.formationClosure_empty, ← Fragment.formationClosure_empty,
    onFragment_formationClosure, Set.image_empty]

end LEquiv

end PaperLib.FirstOrder.Language
