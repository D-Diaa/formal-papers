module

public import Mathlib.ModelTheory.Complexity
public import TauCeti.ModelTheory.Infinitary.QuantifierClass
public import TauCeti.ModelTheory.Scott.CharacteristicSentence

import Mathlib.SetTheory.Ordinal.Principal
import TauCeti.ModelTheory.Complexity

import all TauCeti.ModelTheory.Scott.Formula

/-!
# Transfinite Infinitary Quantifier-Alternation Hierarchy

This module formalizes the transfinite infinitary quantifier-alternation hierarchy
($\Pi^{\mathrm{inf}}_\beta$ and $\Sigma^{\mathrm{inf}}_\beta$) for bounded formulas of
$\mathcal{L}_{I\omega}$, proves its closure, duality, monotonicity, syntax-invariance, and
low-level bridge properties, establishes the limit-ordinal doubling identity
$1 + 2 \cdot \lambda = \lambda$, and computes the syntactic $\Pi$- and $\Sigma$-complexities of
atomic diagrams, canonical Scott formulas, Scott sentences, and finite characteristic sentences.

## Main declarations

- `FirstOrder.Language.BoundedFormulaInf.infHierarchySigned`,
  `FirstOrder.Language.BoundedFormulaInf.IsInfPi`,
  `FirstOrder.Language.BoundedFormulaInf.IsInfSigma`: recursive signed transfinite
  $\Pi^{\mathrm{inf}}_\beta$ and $\Sigma^{\mathrm{inf}}_\beta$ quantifier-alternation classes over
  any branching carrier `ι` and ordinal universe.
- `FirstOrder.Language.BoundedFormulaInf.infHierarchySigned_mono`,
  `FirstOrder.Language.BoundedFormulaInf.infHierarchySigned_of_lt`,
  `FirstOrder.Language.BoundedFormulaInf.IsInfPi.mono`,
  `FirstOrder.Language.BoundedFormulaInf.IsInfSigma.mono`,
  `FirstOrder.Language.BoundedFormulaInf.IsInfSigma.isInfPi_of_lt`,
  `FirstOrder.Language.BoundedFormulaInf.IsInfPi.isInfSigma_of_lt`: same-polarity monotonicity and
  strict cross-polarity promotion across ordinals.
- `FirstOrder.Language.BoundedFormulaInf.infHierarchySigned_lift`,
  `FirstOrder.Language.BoundedFormulaInf.infHierarchySigned_mapBound`,
  `FirstOrder.Language.BoundedFormulaInf.infHierarchySigned_castLE`,
  `FirstOrder.Language.BoundedFormulaInf.infHierarchySigned_substBounds`,
  `FirstOrder.Language.BoundedFormulaInf.infHierarchySigned_reindex`,
  `FirstOrder.Language.BoundedFormulaInf.infHierarchySigned_subst`,
  `FirstOrder.Language.BoundedFormulaInf.infHierarchySigned_relabel`,
  `FirstOrder.Language.LHom.infHierarchySigned_onBoundedFormulaInf`: preservation and reflection
  under ordinal lifts, variable and term operations, carrier recoding, and language homomorphisms.
- `FirstOrder.Language.BoundedFormulaInf.qrank_eq_zero_of_infHierarchySigned_zero`,
  `FirstOrder.Language.BoundedFormula.IsQF.infHierarchySigned_toInf`,
  `FirstOrder.Language.BoundedFormulaInf.infHierarchySigned_one_imp_universalSigned`,
  `FirstOrder.Language.BoundedFormulaInf.IsInfPi.isUniversal_one`,
  `FirstOrder.Language.BoundedFormulaInf.IsInfSigma.isExistential_one`: level-`0` quantifier-rank
  vanishing, finitary quantifier-free embedding, and level-`1` inclusion into `∀₁` / `∃₁`, with
  negative and nontrivial separation witnesses (`not_isInfPi_zero_all_top`,
  `not_isInfSigma_zero_all_top`, `not_isInfSigma_one_all_top`, `not_isInfPi_one_ex_top`,
  `exists_nontrivial_isInfPi_zero`, `exists_nontrivial_not_isInfPi_zero`,
  `exists_nontrivial_isUniversal_not_isInfPi_one`, `exists_nontrivial_isInfSigma_zero`,
  `exists_nontrivial_not_isInfSigma_zero`, `exists_nontrivial_isInfPi_one_not_isInfSigma_one`,
  `exists_nontrivial_isExistential_not_isInfSigma_one`).
- `Ordinal.two_mul_of_isSuccLimit`, `Ordinal.one_add_two_mul_of_isSuccLimit`,
  `Ordinal.one_add_two_mul_add_natCast_of_isSuccLimit`: ordinal doubling absorption at limit
  ordinals.
- `TauCeti.isInfPi_atomicDiagram`, `TauCeti.isInfPi_firstOrderAtomicDiagram_toInf`,
  `TauCeti.isInfSigma_firstOrderAtomicDiagram_toInf`, `TauCeti.isInfPi_scottFormula`,
  `TauCeti.isInfPi_scottFormula_natCast`, `TauCeti.isInfPi_scottFormula_of_isSuccLimit`,
  `TauCeti.isInfPi_scottFormula_add_natCast_of_isSuccLimit`, `TauCeti.isInfPi_scottSentenceAt`,
  `TauCeti.isInfPi_scottSentenceAt_of_isSuccLimit`, `TauCeti.isInfPi_scottSentence`,
  `TauCeti.isInfSigma_characteristicSentence_toInf`: syntactic alternation bounds for atomic
  diagrams, canonical Scott formulas, Scott sentences, and finite characteristic sentences.
-/

@[expose] public section

universe u v u' v' o o' uι uκ uα uβ w

namespace FirstOrder.Language.BoundedFormulaInf

section Hierarchy

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {n : ℕ}

/-- Recursive signed transfinite quantifier-alternation hierarchy on `L.BoundedFormulaInf ι α n`:
polarity `true` defines $\Pi^{\mathrm{inf}}_\beta$ (universal quantifiers and infinitary
conjunctions at level $\beta \ge 1$; existential/disjunctive alternations strictly below $\beta$ at
levels $\delta \ge 1$) and polarity `false` defines $\Sigma^{\mathrm{inf}}_\beta$ dually, with
implication flipping the polarity of its antecedent. -/
def infHierarchySigned : ∀ {n : ℕ}, Bool → Ordinal.{o} → L.BoundedFormulaInf ι α n → Prop
  | _, _, _, .falsum => True
  | _, _, _, .equal _ _ => True
  | _, _, _, .rel _ _ => True
  | _, s, β, .imp φ ψ => infHierarchySigned (!s) β φ ∧ infHierarchySigned s β ψ
  | _, true, β, .all φ => 1 ≤ β ∧ infHierarchySigned true β φ
  | _, false, β, .all φ => ∃ δ < β, 1 ≤ δ ∧ infHierarchySigned true δ φ
  | _, false, β, .iSup φs => 1 ≤ β ∧ ∀ i, infHierarchySigned false β (φs i)
  | _, true, β, .iSup φs => ∃ δ < β, 1 ≤ δ ∧ ∀ i, infHierarchySigned false δ (φs i)
  | _, true, β, .iInf φs => 1 ≤ β ∧ ∀ i, infHierarchySigned true β (φs i)
  | _, false, β, .iInf φs => ∃ δ < β, 1 ≤ δ ∧ ∀ i, infHierarchySigned true δ (φs i)

/-- The positive-polarity transfinite class $\Pi^{\mathrm{inf}}_\beta$ of bounded infinitary
formulas (`infHierarchySigned true β φ`). -/
abbrev IsInfPi (β : Ordinal.{o}) (φ : L.BoundedFormulaInf ι α n) : Prop :=
  infHierarchySigned true β φ

/-- The negative-polarity transfinite class $\Sigma^{\mathrm{inf}}_\beta$ of bounded infinitary
formulas (`infHierarchySigned false β φ`). -/
abbrev IsInfSigma (β : Ordinal.{o}) (φ : L.BoundedFormulaInf ι α n) : Prop :=
  infHierarchySigned false β φ

/-- Explicit signed-hierarchy unfolding of `IsInfPi`. -/
theorem isInfPi_def (β : Ordinal.{o}) (φ : L.BoundedFormulaInf ι α n) :
    φ.IsInfPi β ↔ infHierarchySigned true β φ :=
  Iff.rfl

/-- Explicit signed-hierarchy unfolding of `IsInfSigma`. -/
theorem isInfSigma_def (β : Ordinal.{o}) (φ : L.BoundedFormulaInf ι α n) :
    φ.IsInfSigma β ↔ infHierarchySigned false β φ :=
  Iff.rfl

/-- Falsum lies in every signed class $\Pi^{\mathrm{inf}}_\beta$ and $\Sigma^{\mathrm{inf}}_\beta$.
-/
@[simp]
theorem infHierarchySigned_falsum (s : Bool) (β : Ordinal.{o}) :
    infHierarchySigned s β (falsum : L.BoundedFormulaInf ι α n) :=
  trivial

/-- Equality formulas lie in every signed class $\Pi^{\mathrm{inf}}_\beta$ and
$\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp]
theorem infHierarchySigned_equal (s : Bool) (β : Ordinal.{o})
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    infHierarchySigned s β (equal t₁ t₂ : L.BoundedFormulaInf ι α n) :=
  trivial

/-- Atomic relation formulas lie in every signed class $\Pi^{\mathrm{inf}}_\beta$ and
$\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp]
theorem infHierarchySigned_rel (s : Bool) (β : Ordinal.{o}) {k : ℕ}
    (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) :
    infHierarchySigned s β (rel R ts : L.BoundedFormulaInf ι α n) :=
  trivial

/-- Implication flips the polarity of its antecedent in the signed hierarchy. -/
@[simp, grind =]
theorem infHierarchySigned_imp (s : Bool) (β : Ordinal.{o})
    (φ ψ : L.BoundedFormulaInf ι α n) :
    infHierarchySigned s β (φ.imp ψ) ↔
      infHierarchySigned (!s) β φ ∧ infHierarchySigned s β ψ :=
  Iff.rfl

/-- A universally quantified formula lies in $\Pi^{\mathrm{inf}}_\beta$ iff $1 \le \beta$ and its
body lies in $\Pi^{\mathrm{inf}}_\beta$. -/
@[simp, grind =]
theorem infHierarchySigned_all_true (β : Ordinal.{o})
    (φ : L.BoundedFormulaInf ι α (n + 1)) :
    infHierarchySigned true β φ.all ↔ 1 ≤ β ∧ infHierarchySigned true β φ :=
  Iff.rfl

/-- A universally quantified formula lies in $\Sigma^{\mathrm{inf}}_\beta$ iff its body lies in
$\Pi^{\mathrm{inf}}_\delta$ for some $1 \le \delta < \beta$. -/
@[grind =]
theorem infHierarchySigned_all_false (β : Ordinal.{o})
    (φ : L.BoundedFormulaInf ι α (n + 1)) :
    infHierarchySigned false β φ.all ↔
      ∃ δ < β, 1 ≤ δ ∧ infHierarchySigned true δ φ :=
  Iff.rfl

/-- An infinitary disjunction lies in $\Sigma^{\mathrm{inf}}_\beta$ iff $1 \le \beta$ and each
disjunct lies in $\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp, grind =]
theorem infHierarchySigned_iSup_false (β : Ordinal.{o})
    (φs : ι → L.BoundedFormulaInf ι α n) :
    infHierarchySigned false β (iSup φs) ↔
      1 ≤ β ∧ ∀ i, infHierarchySigned false β (φs i) :=
  Iff.rfl

/-- An infinitary disjunction lies in $\Pi^{\mathrm{inf}}_\beta$ iff all disjuncts lie in
$\Sigma^{\mathrm{inf}}_\delta$ for a uniform $1 \le \delta < \beta$. -/
@[grind =]
theorem infHierarchySigned_iSup_true (β : Ordinal.{o})
    (φs : ι → L.BoundedFormulaInf ι α n) :
    infHierarchySigned true β (iSup φs) ↔
      ∃ δ < β, 1 ≤ δ ∧ ∀ i, infHierarchySigned false δ (φs i) :=
  Iff.rfl

/-- An infinitary conjunction lies in $\Pi^{\mathrm{inf}}_\beta$ iff $1 \le \beta$ and each
conjunct lies in $\Pi^{\mathrm{inf}}_\beta$. -/
@[simp, grind =]
theorem infHierarchySigned_iInf_true (β : Ordinal.{o})
    (φs : ι → L.BoundedFormulaInf ι α n) :
    infHierarchySigned true β (iInf φs) ↔
      1 ≤ β ∧ ∀ i, infHierarchySigned true β (φs i) :=
  Iff.rfl

/-- An infinitary conjunction lies in $\Sigma^{\mathrm{inf}}_\beta$ iff all conjuncts lie in
$\Pi^{\mathrm{inf}}_\delta$ for a uniform $1 \le \delta < \beta$. -/
@[grind =]
theorem infHierarchySigned_iInf_false (β : Ordinal.{o})
    (φs : ι → L.BoundedFormulaInf ι α n) :
    infHierarchySigned false β (iInf φs) ↔
      ∃ δ < β, 1 ≤ δ ∧ ∀ i, infHierarchySigned true δ (φs i) :=
  Iff.rfl

/-- Negation exchanges the $\Pi^{\mathrm{inf}}_\beta$ and $\Sigma^{\mathrm{inf}}_\beta$ classes. -/
@[simp, grind =]
theorem infHierarchySigned_not (s : Bool) (β : Ordinal.{o})
    (φ : L.BoundedFormulaInf ι α n) :
    infHierarchySigned s β φ.not ↔ infHierarchySigned (!s) β φ := by
  change infHierarchySigned s β (φ.imp .falsum) ↔ infHierarchySigned (!s) β φ
  simp

/-- `⊥` lies in every signed class $\Pi^{\mathrm{inf}}_\beta$ and $\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp]
theorem infHierarchySigned_bot (s : Bool) (β : Ordinal.{o}) :
    infHierarchySigned s β (⊥ : L.BoundedFormulaInf ι α n) := by
  simp [bot_def]

/-- `⊤` lies in every signed class $\Pi^{\mathrm{inf}}_\beta$ and $\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp]
theorem infHierarchySigned_top (s : Bool) (β : Ordinal.{o}) :
    infHierarchySigned s β (⊤ : L.BoundedFormulaInf ι α n) := by
  simp [top_def]

/-- Binary conjunction preserves every signed class $\Pi^{\mathrm{inf}}_\beta$ and
$\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp, grind =]
theorem infHierarchySigned_inf (s : Bool) (β : Ordinal.{o})
    (φ ψ : L.BoundedFormulaInf ι α n) :
    infHierarchySigned s β (φ ⊓ ψ) ↔
      infHierarchySigned s β φ ∧ infHierarchySigned s β ψ := by
  simp [inf_def]

/-- Binary disjunction preserves every signed class $\Pi^{\mathrm{inf}}_\beta$ and
$\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp, grind =]
theorem infHierarchySigned_sup (s : Bool) (β : Ordinal.{o})
    (φ ψ : L.BoundedFormulaInf ι α n) :
    infHierarchySigned s β (φ ⊔ ψ) ↔
      infHierarchySigned s β φ ∧ infHierarchySigned s β ψ := by
  simp [sup_def]

/-- Biconditional `φ.iff ψ` lies in `infHierarchySigned s β` iff both `φ` and `ψ` lie in both
polarities at level `β`. -/
theorem infHierarchySigned_iff (s : Bool) (β : Ordinal.{o})
    (φ ψ : L.BoundedFormulaInf ι α n) :
    infHierarchySigned s β (φ.iff ψ) ↔
      (infHierarchySigned s β φ ∧ infHierarchySigned (!s) β φ) ∧
        (infHierarchySigned s β ψ ∧ infHierarchySigned (!s) β ψ) := by
  simp only [iff_def, infHierarchySigned_inf, infHierarchySigned_imp]
  tauto

/-- An existentially quantified formula lies in $\Sigma^{\mathrm{inf}}_\beta$ iff $1 \le \beta$ and
its body lies in $\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp, grind =]
theorem infHierarchySigned_ex_false (β : Ordinal.{o})
    (φ : L.BoundedFormulaInf ι α (n + 1)) :
    infHierarchySigned false β φ.ex ↔ 1 ≤ β ∧ infHierarchySigned false β φ := by
  change infHierarchySigned false β φ.not.all.not ↔ 1 ≤ β ∧ infHierarchySigned false β φ
  simp

/-- An existentially quantified formula lies in $\Pi^{\mathrm{inf}}_\beta$ iff its body lies in
$\Sigma^{\mathrm{inf}}_\delta$ for some $1 \le \delta < \beta$. -/
@[grind =]
theorem infHierarchySigned_ex_true (β : Ordinal.{o})
    (φ : L.BoundedFormulaInf ι α (n + 1)) :
    infHierarchySigned true β φ.ex ↔
      ∃ δ < β, 1 ≤ δ ∧ infHierarchySigned false δ φ := by
  change infHierarchySigned true β φ.not.all.not ↔
    ∃ δ < β, 1 ≤ δ ∧ infHierarchySigned false δ φ
  simp [infHierarchySigned_all_false]

/-- For $1 \le \beta$, universal closure of all bound-variable slots preserves and reflects
$\Pi^{\mathrm{inf}}_\beta$. -/
@[simp, grind =]
theorem infHierarchySigned_alls_true_of_one_le {β : Ordinal.{o}} (hβ : 1 ≤ β)
    (φ : L.BoundedFormulaInf ι α n) :
    infHierarchySigned true β φ.alls ↔ infHierarchySigned true β φ := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, hβ]

/-- For $1 \le \beta$, existential closure of all bound-variable slots preserves and reflects
$\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp, grind =]
theorem infHierarchySigned_exs_false_of_one_le {β : Ordinal.{o}} (hβ : 1 ≤ β)
    (φ : L.BoundedFormulaInf ι α n) :
    infHierarchySigned false β φ.exs ↔ infHierarchySigned false β φ := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, hβ]

/-- Coded infinitary conjunction belongs to $\Pi^{\mathrm{inf}}_\beta$ if and only if $1 \le \beta$
and every branch belongs to $\Pi^{\mathrm{inf}}_\beta$. -/
@[simp, grind =]
theorem infHierarchySigned_iInfAlong_true {κ : Type uκ} (β : Ordinal.{o})
    (c : TauCeti.IndexCoding ι κ) (φs : ι → L.BoundedFormulaInf κ α n) :
    infHierarchySigned true β (iInfAlong c φs) ↔
      1 ≤ β ∧ ∀ i, infHierarchySigned true β (φs i) := by
  rw [iInfAlong_def, infHierarchySigned_iInf_true]
  have hpad := c.comp_pad (infHierarchySigned true β) ⊤ φs
  simp only [infHierarchySigned_top] at hpad
  exact and_congr_right' <| by
    simpa only [← congrFun hpad, Function.comp_apply] using
      c.forall_pad_true_iff (infHierarchySigned true β ∘ φs)

/-- Coded infinitary disjunction belongs to $\Sigma^{\mathrm{inf}}_\beta$ if and only if
$1 \le \beta$ and every branch belongs to $\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp, grind =]
theorem infHierarchySigned_iSupAlong_false {κ : Type uκ} (β : Ordinal.{o})
    (c : TauCeti.IndexCoding ι κ) (φs : ι → L.BoundedFormulaInf κ α n) :
    infHierarchySigned false β (iSupAlong c φs) ↔
      1 ≤ β ∧ ∀ i, infHierarchySigned false β (φs i) := by
  rw [iSupAlong_def, infHierarchySigned_iSup_false]
  have hpad := c.comp_pad (infHierarchySigned false β) ⊥ φs
  simp only [infHierarchySigned_bot] at hpad
  exact and_congr_right' <| by
    simpa only [← congrFun hpad, Function.comp_apply] using
      c.forall_pad_true_iff (infHierarchySigned false β ∘ φs)

private theorem infHierarchySigned_mono_and_of_lt :
    ∀ {n : ℕ} (φ : L.BoundedFormulaInf ι α n) (s : Bool) {γ β : Ordinal.{o}},
      (γ ≤ β → infHierarchySigned s γ φ → infHierarchySigned s β φ) ∧
        (γ < β → infHierarchySigned (!s) γ φ → infHierarchySigned s β φ) := by
  intro n φ
  induction φ with
  | falsum => intro s γ β; exact ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  | equal => intro s γ β; exact ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  | rel => intro s γ β; exact ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  | imp φ ψ ihφ ihψ =>
    intro s γ β
    refine ⟨fun hle ⟨hφ, hψ⟩ ↦ ⟨(ihφ (!s)).1 hle hφ, (ihψ s).1 hle hψ⟩,
      fun hlt ⟨hφ, hψ⟩ ↦ ?_⟩
    rw [Bool.not_not] at hφ
    exact ⟨(ihφ (!s)).2 hlt (by simpa using hφ), (ihψ s).2 hlt hψ⟩
  | all φ ih =>
    intro s γ β
    cases s with
    | false =>
      refine ⟨fun hle ⟨δ, hδγ, h₁δ, hφ⟩ ↦ ⟨δ, hδγ.trans_le hle, h₁δ, hφ⟩,
        fun hlt ⟨h₁γ, hφ⟩ ↦ ⟨γ, hlt, h₁γ, hφ⟩⟩
    | true =>
      refine ⟨fun hle ⟨h₁γ, hφ⟩ ↦ ⟨h₁γ.trans hle, (ih true).1 hle hφ⟩,
        fun hlt ⟨δ, hδγ, h₁δ, hφ⟩ ↦ ?_⟩
      have hδβ : δ < β := hδγ.trans hlt
      exact ⟨h₁δ.trans hδβ.le, (ih true).1 hδβ.le hφ⟩
  | iSup φs ih =>
    intro s γ β
    cases s with
    | false =>
      refine ⟨fun hle ⟨h₁γ, hφs⟩ ↦ ⟨h₁γ.trans hle, fun i ↦ (ih i false).1 hle (hφs i)⟩,
        fun hlt ⟨δ, hδγ, h₁δ, hφs⟩ ↦ ?_⟩
      have hδβ : δ < β := hδγ.trans hlt
      exact ⟨h₁δ.trans hδβ.le, fun i ↦ (ih i false).1 hδβ.le (hφs i)⟩
    | true =>
      refine ⟨fun hle ⟨δ, hδγ, h₁δ, hφs⟩ ↦ ⟨δ, hδγ.trans_le hle, h₁δ, hφs⟩,
        fun hlt ⟨h₁γ, hφs⟩ ↦ ⟨γ, hlt, h₁γ, hφs⟩⟩
  | iInf φs ih =>
    intro s γ β
    cases s with
    | false =>
      refine ⟨fun hle ⟨δ, hδγ, h₁δ, hφs⟩ ↦ ⟨δ, hδγ.trans_le hle, h₁δ, hφs⟩,
        fun hlt ⟨h₁γ, hφs⟩ ↦ ⟨γ, hlt, h₁γ, hφs⟩⟩
    | true =>
      refine ⟨fun hle ⟨h₁γ, hφs⟩ ↦ ⟨h₁γ.trans hle, fun i ↦ (ih i true).1 hle (hφs i)⟩,
        fun hlt ⟨δ, hδγ, h₁δ, hφs⟩ ↦ ?_⟩
      have hδβ : δ < β := hδγ.trans hlt
      exact ⟨h₁δ.trans hδβ.le, fun i ↦ (ih i true).1 hδβ.le (hφs i)⟩

/-- Same-polarity monotonicity: if $\gamma \le \beta$, then `infHierarchySigned s γ φ` implies
`infHierarchySigned s β φ`. -/
theorem infHierarchySigned_mono {s : Bool} {γ β : Ordinal.{o}} {φ : L.BoundedFormulaInf ι α n}
    (h : γ ≤ β) (hφ : infHierarchySigned s γ φ) : infHierarchySigned s β φ :=
  (infHierarchySigned_mono_and_of_lt φ s).1 h hφ

/-- Strict cross-polarity promotion: if $\gamma < \beta$, then `infHierarchySigned (!s) γ φ`
implies `infHierarchySigned s β φ`. -/
theorem infHierarchySigned_of_lt {s : Bool} {γ β : Ordinal.{o}} {φ : L.BoundedFormulaInf ι α n}
    (h : γ < β) (hφ : infHierarchySigned (!s) γ φ) : infHierarchySigned s β φ :=
  (infHierarchySigned_mono_and_of_lt φ s).2 h hφ

/-- Monotonicity of $\Pi^{\mathrm{inf}}_\gamma$ along $\gamma \le \beta$. -/
theorem IsInfPi.mono {γ β : Ordinal.{o}} {φ : L.BoundedFormulaInf ι α n}
    (hφ : φ.IsInfPi γ) (h : γ ≤ β) : φ.IsInfPi β :=
  infHierarchySigned_mono h hφ

/-- Monotonicity of $\Sigma^{\mathrm{inf}}_\gamma$ along $\gamma \le \beta$. -/
theorem IsInfSigma.mono {γ β : Ordinal.{o}} {φ : L.BoundedFormulaInf ι α n}
    (hφ : φ.IsInfSigma γ) (h : γ ≤ β) : φ.IsInfSigma β :=
  infHierarchySigned_mono h hφ

/-- Strict cross-polarity promotion $\Sigma^{\mathrm{inf}}_\gamma \subseteq
\Pi^{\mathrm{inf}}_\beta$ for $\gamma < \beta$. -/
theorem IsInfSigma.isInfPi_of_lt {γ β : Ordinal.{o}} {φ : L.BoundedFormulaInf ι α n}
    (hφ : φ.IsInfSigma γ) (h : γ < β) : φ.IsInfPi β :=
  infHierarchySigned_of_lt (s := true) h hφ

/-- Strict cross-polarity promotion $\Pi^{\mathrm{inf}}_\gamma \subseteq
\Sigma^{\mathrm{inf}}_\beta$ for $\gamma < \beta$. -/
theorem IsInfPi.isInfSigma_of_lt {γ β : Ordinal.{o}} {φ : L.BoundedFormulaInf ι α n}
    (hφ : φ.IsInfPi γ) (h : γ < β) : φ.IsInfSigma β :=
  infHierarchySigned_of_lt (s := false) h hφ

private theorem one_le_lift_iff {β : Ordinal.{o}} :
    (1 : Ordinal.{max o o'}) ≤ Ordinal.lift.{o', o} β ↔ 1 ≤ β := by
  rw [← Ordinal.lift_one.{o, o'}, Ordinal.lift_le.{o', o}]

/-- Membership in $\Pi^{\mathrm{inf}}_\beta$ and $\Sigma^{\mathrm{inf}}_\beta$ is preserved and
reflected under `Ordinal.lift`. -/
@[simp]
theorem infHierarchySigned_lift (s : Bool) (β : Ordinal.{o})
    (φ : L.BoundedFormulaInf ι α n) :
    infHierarchySigned s (Ordinal.lift.{o'} β) φ ↔ infHierarchySigned s β φ := by
  induction φ generalizing s β with
  | falsum => simp
  | equal => simp
  | rel => simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    cases s with
    | true => simp [one_le_lift_iff, ih]
    | false =>
      simp only [infHierarchySigned_all_false]
      constructor
      · rintro ⟨δ', hδ', h₁δ', hφ⟩
        obtain ⟨δ, hδβ, rfl⟩ := Ordinal.lt_lift_iff.mp hδ'
        exact ⟨δ, hδβ, one_le_lift_iff.mp h₁δ', (ih true δ).mp hφ⟩
      · rintro ⟨δ, hδβ, h₁δ, hφ⟩
        exact ⟨Ordinal.lift.{o'} δ, Ordinal.lift_lt.mpr hδβ, one_le_lift_iff.mpr h₁δ,
          (ih true δ).mpr hφ⟩
  | iSup φs ih =>
    cases s with
    | false => simp [one_le_lift_iff, ih]
    | true =>
      simp only [infHierarchySigned_iSup_true]
      constructor
      · rintro ⟨δ', hδ', h₁δ', hφs⟩
        obtain ⟨δ, hδβ, rfl⟩ := Ordinal.lt_lift_iff.mp hδ'
        exact ⟨δ, hδβ, one_le_lift_iff.mp h₁δ', fun i ↦ (ih i false δ).mp (hφs i)⟩
      · rintro ⟨δ, hδβ, h₁δ, hφs⟩
        exact ⟨Ordinal.lift.{o'} δ, Ordinal.lift_lt.mpr hδβ, one_le_lift_iff.mpr h₁δ,
          fun i ↦ (ih i false δ).mpr (hφs i)⟩
  | iInf φs ih =>
    cases s with
    | true => simp [one_le_lift_iff, ih]
    | false =>
      simp only [infHierarchySigned_iInf_false]
      constructor
      · rintro ⟨δ', hδ', h₁δ', hφs⟩
        obtain ⟨δ, hδβ, rfl⟩ := Ordinal.lt_lift_iff.mp hδ'
        exact ⟨δ, hδβ, one_le_lift_iff.mp h₁δ', fun i ↦ (ih i true δ).mp (hφs i)⟩
      · rintro ⟨δ, hδβ, h₁δ, hφs⟩
        exact ⟨Ordinal.lift.{o'} δ, Ordinal.lift_lt.mpr hδβ, one_le_lift_iff.mpr h₁δ,
          fun i ↦ (ih i true δ).mpr (hφs i)⟩

/-- Bound-term substitution preserves and reflects $\Pi^{\mathrm{inf}}_\beta$ and
$\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp]
theorem infHierarchySigned_substBounds (s : Bool) (β : Ordinal.{o}) {m k : ℕ}
    (σ : Fin m → L.Term (α ⊕ Fin k)) (φ : L.BoundedFormulaInf ι α m) :
    infHierarchySigned s β (substBounds σ φ) ↔ infHierarchySigned s β φ := by
  induction φ generalizing s β k with
  | falsum => simp
  | equal => simp
  | rel => simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    cases s with
    | true => simp [ih]
    | false => simp [infHierarchySigned_all_false, ih]
  | iSup φs ih =>
    cases s with
    | false => simp [ih]
    | true => simp [infHierarchySigned_iSup_true, ih]
  | iInf φs ih =>
    cases s with
    | true => simp [ih]
    | false => simp [infHierarchySigned_iInf_false, ih]

/-- Bound-slot relabeling preserves and reflects $\Pi^{\mathrm{inf}}_\beta$ and
$\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp]
theorem infHierarchySigned_mapBound (s : Bool) (β : Ordinal.{o}) {m : ℕ}
    (f : Fin m → Fin n) (φ : L.BoundedFormulaInf ι α m) :
    infHierarchySigned s β (mapBound f φ) ↔ infHierarchySigned s β φ := by
  rw [mapBound_eq_substBounds, infHierarchySigned_substBounds]

/-- Bound-slot weakening preserves and reflects $\Pi^{\mathrm{inf}}_\beta$ and
$\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp]
theorem infHierarchySigned_castLE (s : Bool) (β : Ordinal.{o}) {m : ℕ} (h : m ≤ n)
    (φ : L.BoundedFormulaInf ι α m) :
    infHierarchySigned s β (castLE h φ) ↔ infHierarchySigned s β φ := by
  rw [castLE_def, infHierarchySigned_mapBound]

private theorem infHierarchySigned_iInfAlong_false {κ : Type uκ} (β : Ordinal.{o})
    (c : TauCeti.IndexCoding ι κ) (φs : ι → L.BoundedFormulaInf κ α n) :
    infHierarchySigned false β (iInfAlong c φs) ↔
      ∃ δ < β, 1 ≤ δ ∧ ∀ i, infHierarchySigned true δ (φs i) := by
  rw [iInfAlong_def, infHierarchySigned_iInf_false]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hpad := c.comp_pad (infHierarchySigned true δ) ⊤ φs
  simp only [infHierarchySigned_top] at hpad
  simpa only [← congrFun hpad, Function.comp_apply] using
    c.forall_pad_true_iff (infHierarchySigned true δ ∘ φs)

private theorem infHierarchySigned_iSupAlong_true {κ : Type uκ} (β : Ordinal.{o})
    (c : TauCeti.IndexCoding ι κ) (φs : ι → L.BoundedFormulaInf κ α n) :
    infHierarchySigned true β (iSupAlong c φs) ↔
      ∃ δ < β, 1 ≤ δ ∧ ∀ i, infHierarchySigned false δ (φs i) := by
  rw [iSupAlong_def, infHierarchySigned_iSup_true]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hpad := c.comp_pad (infHierarchySigned false δ) ⊥ φs
  simp only [infHierarchySigned_bot] at hpad
  simpa only [← congrFun hpad, Function.comp_apply] using
    c.forall_pad_true_iff (infHierarchySigned false δ ∘ φs)

/-- Recoding the branching carrier preserves and reflects $\Pi^{\mathrm{inf}}_\beta$ and
$\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp]
theorem infHierarchySigned_reindex (s : Bool) (β : Ordinal.{o}) {κ : Type uκ}
    (c : TauCeti.IndexCoding ι κ) (φ : L.BoundedFormulaInf ι α n) :
    infHierarchySigned s β (reindex c φ) ↔ infHierarchySigned s β φ := by
  induction φ generalizing s β with
  | falsum => simp
  | equal => simp
  | rel => simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    cases s with
    | true => simp [ih]
    | false => simp [infHierarchySigned_all_false, ih]
  | iSup φs ih =>
    cases s with
    | false => simp [ih]
    | true => simp [infHierarchySigned_iSupAlong_true, infHierarchySigned_iSup_true, ih]
  | iInf φs ih =>
    cases s with
    | true => simp [ih]
    | false => simp [infHierarchySigned_iInfAlong_false, infHierarchySigned_iInf_false, ih]

/-- Substituting terms for free variables preserves and reflects $\Pi^{\mathrm{inf}}_\beta$ and
$\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp]
theorem infHierarchySigned_subst {β₀ : Type uβ} (s : Bool) (β : Ordinal.{o})
    (φ : L.BoundedFormulaInf ι α n) (f : α → L.Term β₀) :
    infHierarchySigned s β (TauCeti.BoundedFormulaInf.subst φ f) ↔
      infHierarchySigned s β φ := by
  induction φ generalizing s β with
  | falsum => simp
  | equal => simp
  | rel => simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    cases s with
    | true => simp [ih]
    | false => simp [infHierarchySigned_all_false, ih]
  | iSup φs ih =>
    cases s with
    | false => simp [ih]
    | true => simp [infHierarchySigned_iSup_true, ih]
  | iInf φs ih =>
    cases s with
    | true => simp [ih]
    | false => simp [infHierarchySigned_iInf_false, ih]

/-- Relabeling free variables (including into new bound slots) preserves and reflects
$\Pi^{\mathrm{inf}}_\beta$ and $\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp]
theorem infHierarchySigned_relabel {β₀ : Type uβ} {m : ℕ} (s : Bool) (β : Ordinal.{o})
    (g : α → β₀ ⊕ Fin m) (φ : L.BoundedFormulaInf ι α n) :
    infHierarchySigned s β (TauCeti.BoundedFormulaInf.relabel g φ) ↔
      infHierarchySigned s β φ := by
  induction φ generalizing s β with
  | falsum => simp
  | equal => simp
  | rel => simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    cases s with
    | true => simp [ih]
    | false => simp [infHierarchySigned_all_false, ih]
  | iSup φs ih =>
    cases s with
    | false => simp [ih]
    | true => simp [infHierarchySigned_iSup_true, ih]
  | iInf φs ih =>
    cases s with
    | true => simp [ih]
    | false => simp [infHierarchySigned_iInf_false, ih]

/-- Every formula in $\Pi^{\mathrm{inf}}_0$ or $\Sigma^{\mathrm{inf}}_0$ has quantifier rank $0$. -/
theorem qrank_eq_zero_of_infHierarchySigned_zero {s : Bool} {φ : L.BoundedFormulaInf ι α n}
    (h : infHierarchySigned s (0 : Ordinal.{o}) φ) : φ.qrank = 0 := by
  induction φ generalizing s with
  | falsum => simp
  | equal => simp
  | rel => simp
  | imp φ ψ ihφ ihψ =>
    rw [qrank_imp, ihφ h.1, ihψ h.2, max_self]
  | all _ _ =>
    cases s with
    | true => exact (not_le_of_gt zero_lt_one h.1).elim
    | false => rcases h with ⟨_, hlt, -⟩; exact (not_lt_bot hlt).elim
  | iSup _ _ =>
    cases s with
    | false => exact (not_le_of_gt zero_lt_one h.1).elim
    | true => rcases h with ⟨_, hlt, -⟩; exact (not_lt_bot hlt).elim
  | iInf _ _ =>
    cases s with
    | true => exact (not_le_of_gt zero_lt_one h.1).elim
    | false => rcases h with ⟨_, hlt, -⟩; exact (not_lt_bot hlt).elim

/-- Every formula in $\Pi^{\mathrm{inf}}_1$ (resp. $\Sigma^{\mathrm{inf}}_1$) belongs to the signed
universal/existential polarity class `universalSigned s` ($\forall_1$ / $\exists_1$). -/
theorem infHierarchySigned_one_imp_universalSigned {s : Bool} {φ : L.BoundedFormulaInf ι α n}
    (h : infHierarchySigned s (1 : Ordinal.{o}) φ) : universalSigned s φ := by
  have hno : ∀ δ : Ordinal.{o}, δ < 1 → 1 ≤ δ → False := fun δ hlt hle ↦
    not_le_of_gt hlt hle
  induction φ generalizing s with
  | falsum => simp
  | equal => simp
  | rel => simp
  | imp φ ψ ihφ ihψ => exact (universalSigned_imp _ _ _).mpr ⟨ihφ h.1, ihψ h.2⟩
  | all φ ih =>
    cases s with
    | false => rcases h with ⟨δ, hlt, hle, -⟩; exact (hno δ hlt hle).elim
    | true => exact (universalSigned_all _ _).mpr ⟨rfl, ih h.2⟩
  | iSup φs ih =>
    cases s with
    | false => exact (universalSigned_iSup _ _).mpr fun i ↦ ih i (h.2 i)
    | true => rcases h with ⟨δ, hlt, hle, -⟩; exact (hno δ hlt hle).elim
  | iInf φs ih =>
    cases s with
    | false => rcases h with ⟨δ, hlt, hle, -⟩; exact (hno δ hlt hle).elim
    | true => exact (universalSigned_iInf _ _).mpr fun i ↦ ih i (h.2 i)

/-- Every $\Pi^{\mathrm{inf}}_1$ formula is universal ($\forall_1$). -/
theorem IsInfPi.isUniversal_one {φ : L.BoundedFormulaInf ι α n}
    (h : φ.IsInfPi (1 : Ordinal.{o})) : φ.IsUniversal :=
  infHierarchySigned_one_imp_universalSigned h

/-- Every $\Sigma^{\mathrm{inf}}_1$ formula is existential ($\exists_1$). -/
theorem IsInfSigma.isExistential_one {φ : L.BoundedFormulaInf ι α n}
    (h : φ.IsInfSigma (1 : Ordinal.{o})) : φ.IsExistential :=
  infHierarchySigned_one_imp_universalSigned h

/-- `∀ x, ⊤` does not belong to $\Pi^{\mathrm{inf}}_0$. -/
theorem not_isInfPi_zero_all_top :
    ¬((⊤ : L.BoundedFormulaInf ι α (n + 1)).all).IsInfPi (0 : Ordinal.{o}) :=
  fun h ↦ not_le_of_gt zero_lt_one h.1

/-- `∀ x, ⊤` does not belong to $\Sigma^{\mathrm{inf}}_0$. -/
theorem not_isInfSigma_zero_all_top :
    ¬((⊤ : L.BoundedFormulaInf ι α (n + 1)).all).IsInfSigma (0 : Ordinal.{o}) :=
  fun ⟨_, hlt, _⟩ ↦ not_lt_bot hlt

/-- `∀ x, ⊤` does not belong to $\Sigma^{\mathrm{inf}}_1$ (though it lies in
$\Pi^{\mathrm{inf}}_1$). -/
theorem not_isInfSigma_one_all_top :
    ¬((⊤ : L.BoundedFormulaInf ι α (n + 1)).all).IsInfSigma (1 : Ordinal.{o}) :=
  fun ⟨_, hlt, hle, _⟩ ↦ not_le_of_gt hlt hle

/-- `∃ x, ⊤` does not belong to $\Pi^{\mathrm{inf}}_1$ (though it lies in
$\Sigma^{\mathrm{inf}}_1$). -/
theorem not_isInfPi_one_ex_top :
    ¬((⊤ : L.BoundedFormulaInf ι α (n + 1)).ex).IsInfPi (1 : Ordinal.{o}) :=
  fun h ↦ let ⟨_, hlt, hle, _⟩ := (infHierarchySigned_ex_true 1 _).mp h; not_le_of_gt hlt hle

/-- Positive non-vacuity witness for `IsInfPi 0` over nontrivial branching and variable carriers. -/
theorem exists_nontrivial_isInfPi_zero :
    ∃ (ι α : Type) (_ : Nontrivial ι) (_ : Nontrivial α)
      (φ : Language.empty.BoundedFormulaInf ι α 0), φ.IsInfPi (0 : Ordinal.{o}) :=
  ⟨ℕ, ℕ, inferInstance, inferInstance, .falsum, trivial⟩

/-- Negative non-tautology witness for `IsInfPi 0` over nontrivial branching and variable
carriers. -/
theorem exists_nontrivial_not_isInfPi_zero :
    ∃ (ι α : Type) (_ : Nontrivial ι) (_ : Nontrivial α)
      (φ : Language.empty.BoundedFormulaInf ι α 0), ¬φ.IsInfPi (0 : Ordinal.{o}) :=
  ⟨ℕ, ℕ, inferInstance, inferInstance, (.falsum : Language.empty.BoundedFormulaInf ℕ ℕ 1).all,
    fun h ↦ not_le_of_gt zero_lt_one h.1⟩

/-- Strict separation witness showing $\Pi^{\mathrm{inf}}_1 \subsetneq \forall_1$ over nontrivial
branching and variable carriers: $\bigvee_{n \in \mathbb{N}} \top$ belongs to `IsUniversal` but not
to `IsInfPi 1`. -/
theorem exists_nontrivial_isUniversal_not_isInfPi_one :
    ∃ (ι α : Type) (_ : Nontrivial ι) (_ : Nontrivial α)
      (φ : Language.empty.BoundedFormulaInf ι α 0),
      φ.IsUniversal ∧ ¬φ.IsInfPi (1 : Ordinal.{o}) :=
  ⟨ℕ, ℕ, inferInstance, inferInstance, iSup fun _ ↦ ⊤,
    (universalSigned_iSup _ _).mpr fun _ ↦ universalSigned_top _,
    fun ⟨_, hlt, hle, _⟩ ↦ not_le_of_gt hlt hle⟩

/-- Positive non-vacuity witness for `IsInfSigma 0` over nontrivial branching and variable
carriers (`Fin 2`). -/
theorem exists_nontrivial_isInfSigma_zero :
    ∃ (ι α : Type) (_ : Nontrivial ι) (_ : Nontrivial α)
      (φ : Language.empty.BoundedFormulaInf ι α 0), φ.IsInfSigma (0 : Ordinal.{o}) :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, .falsum, trivial⟩

/-- Negative non-tautology witness for `IsInfSigma 0` over nontrivial branching and variable
carriers (`Fin 2`). -/
theorem exists_nontrivial_not_isInfSigma_zero :
    ∃ (ι α : Type) (_ : Nontrivial ι) (_ : Nontrivial α)
      (φ : Language.empty.BoundedFormulaInf ι α 0), ¬φ.IsInfSigma (0 : Ordinal.{o}) :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance,
    (⊤ : Language.empty.BoundedFormulaInf (Fin 2) (Fin 2) 1).all, not_isInfSigma_zero_all_top⟩

/-- Strict separation witness showing $\Pi^{\mathrm{inf}}_1 \not\subseteq \Sigma^{\mathrm{inf}}_1$
over nontrivial branching and variable carriers (`Fin 2`): `∀ x, ⊤` lies in `IsInfPi 1` but not
in `IsInfSigma 1`. -/
theorem exists_nontrivial_isInfPi_one_not_isInfSigma_one :
    ∃ (ι α : Type) (_ : Nontrivial ι) (_ : Nontrivial α)
      (φ : Language.empty.BoundedFormulaInf ι α 0),
      φ.IsInfPi (1 : Ordinal.{o}) ∧ ¬φ.IsInfSigma (1 : Ordinal.{o}) :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance,
    (⊤ : Language.empty.BoundedFormulaInf (Fin 2) (Fin 2) 1).all,
    ⟨le_rfl, infHierarchySigned_top true 1⟩, not_isInfSigma_one_all_top⟩

/-- Strict separation witness showing $\Sigma^{\mathrm{inf}}_1 \subsetneq \exists_1$ over
nontrivial branching and variable carriers (`Fin 2`): $\bigwedge_{i : \mathrm{Fin}\,2} \top$
belongs to `IsExistential` but not to `IsInfSigma 1`. -/
theorem exists_nontrivial_isExistential_not_isInfSigma_one :
    ∃ (ι α : Type) (_ : Nontrivial ι) (_ : Nontrivial α)
      (φ : Language.empty.BoundedFormulaInf ι α 0),
      φ.IsExistential ∧ ¬φ.IsInfSigma (1 : Ordinal.{o}) :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, iInf fun _ ↦ ⊤,
    (universalSigned_iInf _ _).mpr fun _ ↦ universalSigned_top _,
    fun ⟨_, hlt, hle, _⟩ ↦ not_le_of_gt hlt hle⟩

end Hierarchy

end FirstOrder.Language.BoundedFormulaInf

namespace FirstOrder.Language.LHom

/-- Language homomorphisms preserve and reflect $\Pi^{\mathrm{inf}}_\beta$ and
$\Sigma^{\mathrm{inf}}_\beta$. -/
@[simp]
theorem infHierarchySigned_onBoundedFormulaInf {L : Language.{u, v}} {L' : Language.{u', v'}}
    {ι : Type uι} {α : Type uα} {n : ℕ} (g : L →ᴸ L') (s : Bool) (β : Ordinal.{o})
    (φ : L.BoundedFormulaInf ι α n) :
    BoundedFormulaInf.infHierarchySigned s β (g.onBoundedFormulaInf φ) ↔
      BoundedFormulaInf.infHierarchySigned s β φ := by
  induction φ generalizing s β with
  | falsum => simp
  | equal => simp
  | rel => simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    cases s with
    | true => simp [ih]
    | false => simp [BoundedFormulaInf.infHierarchySigned_all_false, ih]
  | iSup φs ih =>
    cases s with
    | false => simp [ih]
    | true => simp [BoundedFormulaInf.infHierarchySigned_iSup_true, ih]
  | iInf φs ih =>
    cases s with
    | true => simp [ih]
    | false => simp [BoundedFormulaInf.infHierarchySigned_iInf_false, ih]

end FirstOrder.Language.LHom

namespace FirstOrder.Language.BoundedFormula

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {n : ℕ}

/-- Every finitary quantifier-free bounded formula embeds into both $\Pi^{\mathrm{inf}}_\beta$ and
$\Sigma^{\mathrm{inf}}_\beta$ at every ordinal $\beta$ (in particular at $\beta = 0$). -/
theorem IsQF.infHierarchySigned_toInf {ψ : L.BoundedFormula α n} (h : ψ.IsQF)
    (s : Bool) (β : Ordinal.{o}) :
    BoundedFormulaInf.infHierarchySigned s β (ψ.toInf (ι := ι)) := by
  induction h generalizing s with
  | falsum => simp
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      change BoundedFormulaInf.infHierarchySigned s β
        (BoundedFormula.equal t₁ t₂).toInf
      rw [BoundedFormula.toInf_equal]
      exact trivial
    | rel R ts =>
      change BoundedFormulaInf.infHierarchySigned s β
        (BoundedFormula.rel R ts).toInf
      rw [BoundedFormula.toInf_rel]
      exact trivial
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end FirstOrder.Language.BoundedFormula

namespace Ordinal

/-- At any limit ordinal $l$, doubling from the left satisfies $2 \cdot l = l$. -/
theorem two_mul_of_isSuccLimit {l : Ordinal.{o}} (hl : Order.IsSuccLimit l) : 2 * l = l :=
  mul_omega0_dvd zero_lt_two (by simp)
    (isSuccPrelimit_iff_omega0_dvd.mp hl.isSuccPrelimit)

/-- At any limit ordinal $l$, one has $1 + 2 \cdot l = l$. -/
theorem one_add_two_mul_of_isSuccLimit {l : Ordinal.{o}} (hl : Order.IsSuccLimit l) :
    1 + 2 * l = l := by
  rw [two_mul_of_isSuccLimit hl, one_add_of_omega0_le (omega0_le_of_isSuccLimit hl)]

/-- For any limit ordinal $l$ and any natural number $k \in \mathbb{N}$, one has
$1 + 2 \cdot (l + k) = l + 2k$. -/
theorem one_add_two_mul_add_natCast_of_isSuccLimit {l : Ordinal.{o}}
    (hl : Order.IsSuccLimit l) (k : ℕ) :
    1 + 2 * (l + k) = l + (2 * k : ℕ) := by
  rw [mul_add, two_mul_of_isSuccLimit hl, ← add_assoc,
    one_add_of_omega0_le (omega0_le_of_isSuccLimit hl)]
  norm_cast

end Ordinal

namespace TauCeti

open FirstOrder FirstOrder.Language Fin Ordinal
open scoped Ordinal

section ScottComplexity

variable {L : Language.{u, v}}

private theorem atomicIdx_toFormula_isQF {n : ℕ} (i : AtomicIdx L n) : i.toFormula.IsQF := by
  cases i with
  | eq j k =>
    rw [AtomicIdx.toFormula_eq]
    exact (BoundedFormula.IsAtomic.equal _ _).isQF
  | rel r f =>
    rw [AtomicIdx.toFormula_rel]
    exact (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem firstOrderAtomicDiagram_isQF [Finite (Σ k, L.Relations k)]
    {M : Type w} [L.Structure M] {n : ℕ} (a : Fin n → M) :
    (firstOrderAtomicDiagram (L := L) a).IsQF := by
  rw [firstOrderAtomicDiagram_def]
  refine BoundedFormula.IsQF.iInf fun i ↦ ?_
  by_cases h : i.Holds a
  · simp only [h, ↓reduceIte]
    exact atomicIdx_toFormula_isQF i
  · simp only [h, ↓reduceIte]
    exact (atomicIdx_toFormula_isQF i).not

/-- Over a finite relation language, the infinitary embedding of the first-order atomic diagram of a
tuple belongs to $\Pi^{\mathrm{inf}}_0$. -/
theorem isInfPi_firstOrderAtomicDiagram_toInf [Finite (Σ k, L.Relations k)]
    {ι : Type uι} {M : Type w} [L.Structure M] {n : ℕ} (a : Fin n → M) :
    ((firstOrderAtomicDiagram (L := L) a).toInf (ι := ι)).IsInfPi (0 : Ordinal.{o}) :=
  (firstOrderAtomicDiagram_isQF a).infHierarchySigned_toInf true 0

/-- Over a finite relation language, the infinitary embedding of the first-order atomic diagram of a
tuple belongs to $\Sigma^{\mathrm{inf}}_0$. -/
theorem isInfSigma_firstOrderAtomicDiagram_toInf [Finite (Σ k, L.Relations k)]
    {ι : Type uι} {M : Type w} [L.Structure M] {n : ℕ} (a : Fin n → M) :
    ((firstOrderAtomicDiagram (L := L) a).toInf (ι := ι)).IsInfSigma (0 : Ordinal.{o}) :=
  (firstOrderAtomicDiagram_isQF a).infHierarchySigned_toInf false 0

/-- Over a language with countably many relation symbols, the infinitary atomic diagram of any
tuple belongs to $\Pi^{\mathrm{inf}}_1$. -/
theorem isInfPi_atomicDiagram [Countable (Σ k, L.Relations k)]
    {M : Type w} [L.Structure M] {n : ℕ} (a : Fin n → M) :
    (atomicDiagram (L := L) a).IsInfPi (1 : Ordinal.{o}) := by
  rw [atomicDiagram_def, BoundedFormulaInf.IsInfPi,
    BoundedFormulaInf.infHierarchySigned_iInfAlong_true]
  refine ⟨le_rfl, fun i ↦ ?_⟩
  by_cases h : i.Holds a
  · simp only [h, ↓reduceIte]
    exact (atomicIdx_toFormula_isQF i).infHierarchySigned_toInf true 1
  · simp only [h, ↓reduceIte, BoundedFormulaInf.infHierarchySigned_not]
    exact (atomicIdx_toFormula_isQF i).infHierarchySigned_toInf false 1

private theorem scottFormula_limit_of_not_lt [Countable (Σ k, L.Relations k)]
    {M : Type w} [L.Structure M] [Countable M]
    {n : ℕ} (a : Fin n → M) {α : Ordinal.{o}}
    (hlim : Order.IsSuccLimit α) (hα : ¬ α < ω₁) :
    scottFormula (L := L) a α = ⊤ := by
  classical
  have hdef : scottFormula (L := L) a α =
      Ordinal.limitRecOn
        (motive := fun _ => (k : ℕ) → (Fin k → M) → L.BoundedFormulaω Empty k) α
        (fun _ a => atomicDiagram a)
        (fun _ ih k a => ih k a ⊓
          (.iInfAlong (IndexCoding.ofEncodableWith (Encodable.ofCountable M))
            (fun x => (ih (k + 1) (Fin.snoc a x)).ex) ⊓
          (BoundedFormulaInf.iSupAlong (IndexCoding.ofEncodableWith (Encodable.ofCountable M))
            (fun x => ih (k + 1) (Fin.snoc a x))).all))
        (fun β _ ih k a => if hβ : β < ω₁ then
          let := (Cardinal.countable_Iio_of_lt_omega_one hβ).to_subtype
          .iInfAlong (IndexCoding.ofEncodableWith (Encodable.ofCountable (Set.Iio β)))
            (fun γ => ih γ γ.prop k a)
          else ⊤)
        n a := rfl
  rw [hdef, Ordinal.limitRecOn_limit _ _ _ _ hlim]
  simp [hα]

/-- For every tuple `a` in a countable structure over a language with countably many relation
symbols and every ordinal $\alpha$, the canonical Scott formula `scottFormula a α` belongs to
$\Pi^{\mathrm{inf}}_{1 + 2 \cdot \alpha}$. -/
theorem isInfPi_scottFormula [Countable (Σ k, L.Relations k)]
    {M : Type w} [L.Structure M] [Countable M]
    {n : ℕ} (a : Fin n → M) (α : Ordinal.{o}) :
    (scottFormula (L := L) a α).IsInfPi (1 + 2 * α) := by
  induction α using Ordinal.limitRecOn generalizing n with
  | zero =>
    simpa using isInfPi_atomicDiagram (L := L) a
  | add_one α ih =>
    let β : Ordinal.{o} := 1 + 2 * α
    have hEq : 1 + 2 * (α + 1) = β + 2 := by
      rw [mul_add, mul_one, ← add_assoc]
    have h₁β : (1 : Ordinal.{o}) ≤ β := le_self_add
    have h₁β1 : (1 : Ordinal.{o}) ≤ β + 1 := h₁β.trans le_self_add
    have h₁β2 : (1 : Ordinal.{o}) ≤ β + 2 := h₁β.trans le_self_add
    have hlt1 : β < β + 1 := lt_add_one β
    have hlt2 : β + 1 < β + 2 := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact lt_add_one (β + 1)
    rw [hEq, scottFormula_add_one, BoundedFormulaInf.IsInfPi,
      BoundedFormulaInf.infHierarchySigned_inf, BoundedFormulaInf.infHierarchySigned_inf]
    refine ⟨(ih a).mono le_self_add, ?_, ?_⟩
    · rw [BoundedFormulaInf.infHierarchySigned_iInfAlong_true]
      refine ⟨h₁β2, fun x ↦ ?_⟩
      have hex : ((scottFormula (L := L) (snoc a x) α).ex).IsInfSigma (β + 1) := by
        rw [BoundedFormulaInf.IsInfSigma, BoundedFormulaInf.infHierarchySigned_ex_false]
        exact ⟨h₁β1, (ih (snoc a x)).isInfSigma_of_lt hlt1⟩
      exact hex.isInfPi_of_lt hlt2
    · rw [BoundedFormulaInf.infHierarchySigned_all_true]
      refine ⟨h₁β2, ?_⟩
      have hsup :
          (BoundedFormulaInf.iSupAlong
            (IndexCoding.ofEncodableWith (Encodable.ofCountable M))
            (fun x ↦ scottFormula (L := L) (snoc a x) α)).IsInfSigma (β + 1) := by
        rw [BoundedFormulaInf.IsInfSigma, BoundedFormulaInf.infHierarchySigned_iSupAlong_false]
        exact ⟨h₁β1, fun x ↦ (ih (snoc a x)).isInfSigma_of_lt hlt1⟩
      exact hsup.isInfPi_of_lt hlt2
  | limit α hlim ih =>
    by_cases hα : α < ω₁
    · rw [scottFormula_limit a hlim hα, BoundedFormulaInf.IsInfPi,
        BoundedFormulaInf.infHierarchySigned_iInfAlong_true]
      refine ⟨le_self_add, fun γ ↦ (ih γ.1 γ.2 a).mono ?_⟩
      gcongr
      exact γ.2.le
    · rw [scottFormula_limit_of_not_lt a hlim hα]
      exact BoundedFormulaInf.infHierarchySigned_top true _

/-- At any finite ordinal $k \in \mathbb{N}$, `scottFormula a k` belongs to
$\Pi^{\mathrm{inf}}_{2k + 1}$. -/
theorem isInfPi_scottFormula_natCast [Countable (Σ k, L.Relations k)]
    {M : Type w} [L.Structure M] [Countable M]
    {n : ℕ} (a : Fin n → M) (k : ℕ) :
    (scottFormula (L := L) a (k : Ordinal.{o})).IsInfPi ((2 * k + 1 : ℕ) : Ordinal.{o}) := by
  have hEq : (1 : Ordinal.{o}) + 2 * (k : Ordinal.{o}) = ((2 * k + 1 : ℕ) : Ordinal.{o}) := by
    rw [add_comm]
    norm_cast
  simpa only [hEq] using isInfPi_scottFormula (L := L) a (k : Ordinal.{o})

/-- At any limit ordinal $l$, `scottFormula a l` belongs to $\Pi^{\mathrm{inf}}_l$. -/
theorem isInfPi_scottFormula_of_isSuccLimit [Countable (Σ k, L.Relations k)]
    {M : Type w} [L.Structure M] [Countable M]
    {n : ℕ} (a : Fin n → M) {l : Ordinal.{o}} (hl : Order.IsSuccLimit l) :
    (scottFormula (L := L) a l).IsInfPi l := by
  simpa only [Ordinal.one_add_two_mul_of_isSuccLimit hl] using isInfPi_scottFormula (L := L) a l

/-- At any ordinal $l + k$ with $l$ a limit ordinal and $k \in \mathbb{N}$,
`scottFormula a (l + k)` belongs to $\Pi^{\mathrm{inf}}_{l + 2k}$. -/
theorem isInfPi_scottFormula_add_natCast_of_isSuccLimit [Countable (Σ k, L.Relations k)]
    {M : Type w} [L.Structure M] [Countable M]
    {n : ℕ} (a : Fin n → M) {l : Ordinal.{o}} (hl : Order.IsSuccLimit l) (k : ℕ) :
    (scottFormula (L := L) a (l + k)).IsInfPi (l + (2 * k : ℕ)) := by
  simpa only [Ordinal.one_add_two_mul_add_natCast_of_isSuccLimit hl k] using
    isInfPi_scottFormula (L := L) a (l + k)

/-- For every countable structure `M` over a language with countably many relation symbols and every
ordinal $\alpha$, the level-$\alpha$ Scott sentence `scottSentenceAt M α` belongs to
$\Pi^{\mathrm{inf}}_{1 + 2 \cdot (\alpha + 1)}$. -/
theorem isInfPi_scottSentenceAt [Countable (Σ k, L.Relations k)]
    (M : Type w) [L.Structure M] [Countable M] (α : Ordinal.{o}) :
    (scottSentenceAt (L := L) M α).IsInfPi (1 + 2 * (α + 1)) := by
  let γ : Ordinal.{o} := 1 + 2 * (α + 1)
  have hγ_eq : γ = (1 + 2 * α) + 2 := by
    dsimp [γ]
    rw [mul_add, mul_one, ← add_assoc]
  have hlt : 1 + 2 * α < γ := by
    rw [hγ_eq]
    exact lt_add_of_pos_right _ zero_lt_two
  have h₁γ : (1 : Ordinal.{o}) ≤ γ := le_self_add
  rw [scottSentenceAt_def, BoundedFormulaInf.IsInfPi, BoundedFormulaInf.infHierarchySigned_inf]
  refine ⟨(isInfPi_scottFormula (L := L) (Fin.elim0 : Fin 0 → M) α).mono hlt.le, ?_⟩
  rw [BoundedFormulaInf.infHierarchySigned_iInfAlong_true]
  refine ⟨h₁γ, fun p ↦ ?_⟩
  rw [BoundedFormulaInf.infHierarchySigned_alls_true_of_one_le h₁γ,
    BoundedFormulaInf.infHierarchySigned_imp]
  exact ⟨(isInfPi_scottFormula (L := L) p.2 α).isInfSigma_of_lt hlt,
    isInfPi_scottFormula (L := L) p.2 (α + 1)⟩

/-- At any limit ordinal $l$, `scottSentenceAt M l` belongs to $\Pi^{\mathrm{inf}}_{l + 2}$. -/
theorem isInfPi_scottSentenceAt_of_isSuccLimit [Countable (Σ k, L.Relations k)]
    (M : Type w) [L.Structure M] [Countable M] {l : Ordinal.{o}} (hl : Order.IsSuccLimit l) :
    (scottSentenceAt (L := L) M l).IsInfPi (l + 2) := by
  have hEq : (1 : Ordinal.{o}) + 2 * (l + 1) = l + 2 := by
    simpa using Ordinal.one_add_two_mul_add_natCast_of_isSuccLimit hl 1
  simpa only [hEq] using isInfPi_scottSentenceAt (L := L) M l

/-- For any countable relational structure `M` over a language with countably many relation
symbols, the canonical Scott sentence `scottSentence M` belongs to
$\Pi^{\mathrm{inf}}_{1 + 2 \cdot (\alpha_{\mathrm{stab}}(M) + 1)}$. -/
theorem isInfPi_scottSentence [L.IsRelational] [Countable (Σ k, L.Relations k)]
    (M : Type w) [L.Structure M] [Countable M] :
    (scottSentence (L := L) M).IsInfPi (1 + 2 * (selfStabilizationOrdinal (L := L) M + 1)) := by
  rw [scottSentence_def]
  exact isInfPi_scottSentenceAt (L := L) M (selfStabilizationOrdinal (L := L) M)

/-- Over a finite relation language, the infinitary embedding of the first-order characteristic
sentence `characteristicSentence M` of a finite structure `M` belongs to
$\Sigma^{\mathrm{inf}}_2$. -/
theorem isInfSigma_characteristicSentence_toInf [Finite (Σ k, L.Relations k)]
    {ι : Type uι} (M : Type w) [L.Structure M] [Finite M] :
    ((characteristicSentence (L := L) M).toInf (ι := ι)).IsInfSigma (2 : Ordinal.{o}) := by
  have htoInf_inf : ∀ {k : ℕ} (φ ψ : L.BoundedFormula Empty k),
      (φ ⊓ ψ).toInf (ι := ι) = φ.toInf ⊓ ψ.toInf := fun φ ψ ↦ by
    change (((φ.imp ψ.not).not).toInf : L.BoundedFormulaInf ι Empty _) = _
    rw [BoundedFormula.toInf_not, BoundedFormula.toInf_imp, BoundedFormula.toInf_not,
      ← BoundedFormulaInf.inf_def]
  rw [characteristicSentence_def, BoundedFormula.toInf_exs, BoundedFormulaInf.IsInfSigma,
    BoundedFormulaInf.infHierarchySigned_exs_false_of_one_le one_le_two, htoInf_inf]
  have hlt : (1 : Ordinal.{o}) < 2 := one_lt_two
  refine BoundedFormulaInf.IsInfPi.isInfSigma_of_lt ?_ hlt
  rw [BoundedFormulaInf.IsInfPi, BoundedFormulaInf.infHierarchySigned_inf]
  refine ⟨(isInfPi_firstOrderAtomicDiagram_toInf (L := L)
      (Finite.equivFin M).symm).mono zero_le_one, ?_⟩
  rw [BoundedFormula.toInf_all, BoundedFormulaInf.infHierarchySigned_all_true]
  refine ⟨le_rfl, ?_⟩
  have hqf : (BoundedFormula.iSup fun i : Fin (Nat.card M) ↦
      (&(Fin.last (Nat.card M))).bdEqual &i.castSucc :
      L.BoundedFormula Empty (Nat.card M + 1)).IsQF :=
    BoundedFormula.IsQF.iSup fun _ ↦ (BoundedFormula.IsAtomic.equal _ _).isQF
  exact hqf.infHierarchySigned_toInf true 1

end ScottComplexity

end TauCeti
