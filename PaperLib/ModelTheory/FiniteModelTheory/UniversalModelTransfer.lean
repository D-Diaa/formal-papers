/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.ExistentialRules

import PaperLib.ModelTheory.FiniteModelTheory.UniversalModel

/-!
# Universe Transfer and Isomorphism Invariance for Universal Models

This module proves cross-universe isomorphism invariance of knowledge base satisfaction and
model universality (`PaperLib.RelModelTheory.RelInstance.Iso.modelsKB_iff`,
`PaperLib.RelModelTheory.RelInstance.Iso.isUniversalModel_iff`), embeds every countable relational
instance over an arbitrary null universe into a countable instance over `SkolemNull sig C Empty`
(`PaperLib.RelModelTheory.RelInstance.IsCountable.exists_iso_skolemNull`), and provides a
universe-transfer criterion for finite-$w$ ruleset membership
(`RelModelTheory.IsFiniteWSet.of_iso_universal`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.RelModelTheory.RelInstance.Iso.modelsKB_iff`: relational instance isomorphisms across
  arbitrary null universes preserve and reflect knowledge base satisfaction.
- `PaperLib.RelModelTheory.RelInstance.Iso.isUniversalModel_iff`: relational instance isomorphisms
  across arbitrary null universes preserve and reflect universality for a knowledge base.
- `PaperLib.RelModelTheory.RelInstance.IsCountable.exists_iso_of_injective_nat`: every countable
  relational instance is isomorphic to a countable instance over any null type admitting an
  injection from `ℕ`.
- `PaperLib.RelModelTheory.RelInstance.IsCountable.exists_iso_skolemNull`: every countable
  relational instance over an arbitrary null type is isomorphic to a countable instance over
  `SkolemNull sig C Empty`.
- `RelModelTheory.IsFiniteWSet.of_iso_universal`: transfers countable universal models of finite
  width from an arbitrary null universe `N` to `SkolemNull sig C Empty` along any
  isomorphism-invariant width measure.

## References

* R. Fagin, P. G. Kolaitis, R. J. Miller, and L. Popa, *Data exchange: semantics and query
  answering*, Theoretical Computer Science **336**(1) (2005), 89–124,
  DOI `10.1016/j.tcs.2004.10.033`.
* J.-F. Baget, M. Leclère, M.-L. Mugnier, and E. Salvat, *On rules with existential variables:
  walking the decidability line*, Artificial Intelligence **175**(9–10) (2011), 1620–1654,
  DOI `10.1016/j.artint.2011.03.002`.
* A. Calì, G. Gottlob, and M. Kifer, *Taming the infinite chase: query answering under expressive
  relational constraints*, Journal of Artificial Intelligence Research **48** (2013), 115–174,
  DOI `10.1613/jair.3873`.
* S. Abiteboul, R. Hull, and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  ISBN `0-201-53771-0`.
* L. Libkin, *Elements of Finite Model Theory*, Texts in Theoretical Computer Science,
  Springer-Verlag, Berlin, 2004, DOI `10.1007/978-3-662-07003-1`.

## Tags

finite model theory, existential rules, universal model, Skolem chase, isomorphism invariance
-/

public section

namespace PaperLib.RelModelTheory

open _root_.RelModelTheory

universe u v w w₁ w₂

private theorem hom_mem_facts_of_args {sig : RelSignature.{u}} {C : Type v}
    {N₁ : Type w₁} {N₂ : Type w₂} {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (f : I.Hom J) {P : sig.Pred} {args₁ : Fin (sig.arity P) → C ⊕ N₁}
    {args₂ : Fin (sig.arity P) → C ⊕ N₂}
    (hb : (⟨P, args₁⟩ : RelAtom sig (C ⊕ N₁)) ∈ I.facts)
    (hargs : ∀ i : Fin (sig.arity P),
      (f ⟨args₁ i, I.mem_domain_of_mem_facts hb i⟩).1 = args₂ i) :
    (⟨P, args₂⟩ : RelAtom sig (C ⊕ N₂)) ∈ J.facts := by
  have heq : (⟨P, fun i ↦ (f ⟨args₁ i, I.mem_domain_of_mem_facts hb i⟩).1⟩ :
      RelAtom sig (C ⊕ N₂)) = ⟨P, args₂⟩ :=
    congrArg (RelAtom.mk P) (funext hargs)
  exact heq ▸ f.map_fact hb

private theorem iso_modelsKB_mp {sig : RelSignature.{u}} {C : Type v}
    {K : KnowledgeBase sig C} {N₁ : Type w₁} {N₂ : Type w₂}
    {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (e : I.Iso J) (hI : K.Models I) : K.Models J := by
  rw [KnowledgeBase.models_iff, Ruleset.models_iff] at hI ⊢
  refine ⟨?_, fun ρ hρ ↦ ?_⟩
  · rw [Database.toRelInstance_subset_iff]
    intro d hd
    have hdI : (⟨d.pred, Sum.inl ∘ d.args⟩ : RelAtom sig (C ⊕ N₁)) ∈ I.facts := by
      rw [← RelAtom.map_def, ← RelAtom.toSum_def]
      exact (Database.toRelInstance_subset_iff K.db).mp hI.1 d hd
    rw [RelAtom.toSum_def, RelAtom.map_def]
    exact hom_mem_facts_of_args e.toHom hdI fun i ↦
      e.toHom.map_const (d.args i) (I.mem_domain_of_mem_facts hdI i)
  · rw [ExistentialRule.modelsRule_iff]
    intro h
    obtain ⟨valE, hva⟩ := (ExistentialRule.modelsRule_iff.mp (hI.2 ρ hρ)) (h.mapHom e.invHom)
    refine ⟨fun k ↦ e.toHom (valE k), fun a ha ↦ ?_⟩
    let σ₁ : C ⊕ (Fin ρ.frVar ⊕ Fin ρ.exVar) → C ⊕ N₁ :=
      Sum.elim Sum.inl (Sum.elim (fun j ↦ ((h.mapHom e.invHom).valF j).1) (fun k ↦ (valE k).1))
    have haI : (⟨a.pred, σ₁ ∘ a.args⟩ : RelAtom sig (C ⊕ N₁)) ∈ I.facts := by
      rw [← RelAtom.map_def]
      exact hva a ha
    rw [RelAtom.map_def]
    refine hom_mem_facts_of_args e.toHom haI fun i ↦ ?_
    rcases harg : a.args i with c | (j | k)
    · simp only [Function.comp_apply, harg, σ₁, Sum.elim_inl]
      exact e.toHom.map_const c _
    · simp only [Function.comp_apply, harg, σ₁, Sum.elim_inr, Sum.elim_inl,
        Trigger.mapHom_valF, RelInstance.Iso.invHom_apply]
      exact congrArg Subtype.val (e.toEquiv.apply_symm_apply (h.valF j))
    · simp only [Function.comp_apply, harg, σ₁, Sum.elim_inr, Sum.elim_inr]

/-- Satisfaction of a knowledge base `K = (D, R)` is invariant under relational instance
isomorphisms across arbitrary null universes. -/
theorem RelInstance.Iso.modelsKB_iff {sig : RelSignature.{u}} {C : Type v}
    {K : KnowledgeBase sig C} {N₁ : Type w₁} {N₂ : Type w₂}
    {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (e : I.Iso J) :
    K.Models I ↔ K.Models J :=
  ⟨iso_modelsKB_mp e, iso_modelsKB_mp e.symm⟩

/-- Universality of a model of `K = (D, R)` is invariant under relational instance isomorphisms
across arbitrary null universes. -/
theorem RelInstance.Iso.isUniversalModel_iff {sig : RelSignature.{u}} {C : Type v}
    {K : KnowledgeBase sig C} {N₁ : Type w₁} {N₂ : Type w₂}
    {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (e : I.Iso J) :
    I.IsUniversalModel K ↔ J.IsUniversalModel K := by
  rw [RelInstance.isUniversalModel_iff, RelInstance.isUniversalModel_iff, e.modelsKB_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun N' M ↦ imp_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨f⟩ ↦ ⟨f.comp e.invHom⟩, fun ⟨g⟩ ↦ ⟨g.comp e.toHom⟩⟩

/-- Every countable relational instance `I : RelInstance sig C N₁` is isomorphic to a countable
instance over any null type `N₂` admitting an injection `ℕ → N₂`. -/
theorem RelInstance.IsCountable.exists_iso_of_injective_nat {sig : RelSignature.{u}} {C : Type v}
    {N₁ : Type w₁} {N₂ : Type w₂} {I : RelInstance sig C N₁} (hI : I.IsCountable)
    {emb : ℕ → N₂} (hemb : Function.Injective emb) :
    ∃ J : RelInstance sig C N₂, J.IsCountable ∧ Nonempty (I.Iso J) := by
  obtain ⟨I₀, hI₀, ⟨e₁⟩⟩ := RelInstance.IsCountable.exists_iso_nat hI
  let invEmb : N₂ → ℕ := Function.invFun emb
  have hinv_left : ∀ n : ℕ, invEmb (emb n) = n := Function.leftInverse_invFun hemb
  let f : C ⊕ ℕ → C ⊕ N₂ := Sum.map id emb
  let g : C ⊕ N₂ → C ⊕ ℕ := Sum.map id invEmb
  have hgf : ∀ t : C ⊕ ℕ, g (f t) = t := fun t ↦ by
    rcases t with c | n
    · rfl
    · simp [f, g, hinv_left n]
  let J : RelInstance sig C N₂ :=
    { facts := RelAtom.map f '' I₀.facts
      domain := f '' I₀.domain
      mem_domain_of_mem_facts := by
        rintro _ ⟨a, ha, rfl⟩ i
        exact ⟨a.args i, I₀.mem_domain_of_mem_facts ha i, rfl⟩ }
  let e₂ : I₀.Iso J := RelInstance.Iso.ofTotal f g
    (fun {t} ht ↦ ⟨t, ht, rfl⟩)
    (by
      rintro _ ⟨t, ht, rfl⟩
      rwa [hgf t])
    (fun {t} _ ↦ hgf t)
    (by
      rintro _ ⟨t, _, rfl⟩
      rw [hgf t])
    (fun c _ ↦ rfl)
    (fun c _ ↦ rfl)
    (fun {a} ha ↦ ⟨a, ha, rfl⟩)
    (by
      rintro _ ⟨a, ha, rfl⟩
      have hcomp : (a.map f).map g = a := by
        rw [← RelAtom.map_comp, show g ∘ f = id from funext hgf, RelAtom.map_id]
      rwa [hcomp])
  have hJ_count : J.IsCountable := (RelInstance.Isomorphic.isCountable_iff ⟨e₂⟩).mp hI₀
  exact ⟨J, hJ_count, ⟨e₁.trans e₂⟩⟩

/-- Every countable relational instance `I : RelInstance sig C N` is isomorphic to a countable
instance over `SkolemNull sig C Empty`. -/
theorem RelInstance.IsCountable.exists_iso_skolemNull {sig : RelSignature.{u}} {C : Type v}
    {N : Type w} {I : RelInstance sig C N} (hI : I.IsCountable) :
    ∃ J : RelInstance sig C (SkolemNull sig C Empty), J.IsCountable ∧ Nonempty (I.Iso J) := by
  let s₀ : SkolemNull sig C Empty :=
    SkolemNull.skolem { bVar := 0, frVar := 0, exVar := 1, body := ∅, head := ∅ }
      Fin.elim0 (0 : Fin 1)
  let step : SkolemNull sig C Empty → SkolemNull sig C Empty := fun s ↦
    SkolemNull.skolem { bVar := 0, frVar := 1, exVar := 1, body := ∅, head := ∅ }
      (fun _ ↦ Sum.inr s) (0 : Fin 1)
  let emb : ℕ → SkolemNull sig C Empty := Nat.rec s₀ (fun _ s ↦ step s)
  have hmono : StrictMono (fun n ↦ (emb n).depth) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      have hlt := SkolemNull.termDepth_lt_skolem
        { bVar := 0, frVar := 1, exVar := 1, body := ∅, head := ∅ }
        (fun _ ↦ Sum.inr (emb n)) (0 : Fin 1) (0 : Fin 1)
      rw [SkolemNull.termDepth_inr] at hlt
      exact hlt
  have hemb_inj : Function.Injective emb := fun m n hmn ↦
    hmono.injective (congrArg SkolemNull.depth hmn)
  exact RelInstance.IsCountable.exists_iso_of_injective_nat hI hemb_inj

end PaperLib.RelModelTheory

namespace RelModelTheory

open PaperLib.RelModelTheory

universe u v w

/-- Transferring `IsFiniteWSet` from countable universal models in an arbitrary null universe `N`
along an isomorphism-invariant width measure. -/
theorem IsFiniteWSet.of_iso_universal {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {R : Ruleset sig C} {w₁ : RelInstance sig C N → ℕ∞}
    {w₂ : RelInstance sig C (SkolemNull sig C Empty) → ℕ∞}
    (hw : ∀ {I : RelInstance sig C N} {J : RelInstance sig C (SkolemNull sig C Empty)},
      Nonempty (I.Iso J) → w₂ J = w₁ I)
    (h : ∀ D : Database sig C, ∃ I : RelInstance sig C N,
      I.IsCountable ∧ I.IsUniversalModel ⟨D, R⟩ ∧ w₁ I < ⊤) :
    IsFiniteWSet R w₂ := by
  rw [isFiniteWSet_iff]
  intro D
  obtain ⟨I, hIc, hIU, hwI⟩ := h D
  obtain ⟨J, hJc, ⟨e⟩⟩ := RelInstance.IsCountable.exists_iso_skolemNull hIc
  refine ⟨J, hJc, e.isUniversalModel_iff.mp hIU, ?_⟩
  rw [hw ⟨e⟩]
  exact hwI

end RelModelTheory
