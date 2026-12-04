/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Infinitary.PositiveHierarchy
public import TauCeti.ModelTheory.Infinitary.FormationClosed
public import TauCeti.ModelTheory.ModelExistence.Morleyization

/-!
# Positive $\Sigma_\alpha$ Fragment Closures, Relativized Complexity, and Morleyization Reduction

This module develops positive-primitive and positive fragment closures of tagged
$\mathcal{L}_{\omega_1\omega}$ formula sets, the relativized transfinite positive complexity
hierarchy $(\Sigma_\beta(\Phi), \Pi_\beta(\Phi))$, the canonical model bijection between a theory
$T$ and its Morleyized expansion $\iota_\Phi(T) \cup \mathcal{T}_{\mathrm{def}}(\Phi)$, and
two-way syntactic/semantic complexity reduction between relativized $(\Sigma_\beta(\Phi),
\Pi_\beta(\Phi))$ formulas of $\mathcal{L}$ and bare $(\Sigma_\beta, \Pi_\beta)$ formulas of
`morleyize L Φ`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `FirstOrder.Language.IsPPClosed`, `FirstOrder.Language.ppClosure`,
  `FirstOrder.Language.IsPositivelyClosed`, `FirstOrder.Language.positiveClosure`:
  positive-primitive and positive fragment closures of tagged $\mathcal{L}_{\omega_1\omega}$
  formula sets.
* `FirstOrder.Language.BoundedFormulaInf.IsRelSigma`,
  `FirstOrder.Language.BoundedFormulaInf.IsRelPi`: the relativized transfinite positive
  $(\Sigma_\beta(\Phi), \Pi_\beta(\Phi))$ hierarchy.
* `FirstOrder.Language.morleyModelEquiv`: canonical bijection between $\mathcal{L}$-structures
  modeling $T$ and $\mathcal{L}_\Phi$-structures modeling
  $\iota_\Phi(T) \cup \mathcal{T}_{\mathrm{def}}(\Phi)$.

## Main results

* `FirstOrder.Language.countable_positiveClosure`, `FirstOrder.Language.countable_ppClosure`,
  `FirstOrder.Language.countable_generated_positiveClosure`,
  `FirstOrder.Language.isPositivePrimitive_of_mem_ppClosure`,
  `FirstOrder.Language.isSigma_of_mem_positiveClosure`,
  `FirstOrder.Language.isSigma1_of_mem_positiveClosure`,
  `FirstOrder.Language.not_exists_isSigma1_equivTo_not_equal`: countability, preservation of
  `IsPositivePrimitive`/`IsSigma`/`IsSigma1`, and separation from negation-closed
  `FormationClosed` fragments.
* `FirstOrder.Language.BoundedFormulaInf.isRelSigma_empty_iff`,
  `FirstOrder.Language.BoundedFormulaInf.isRelPi_empty_iff`,
  `FirstOrder.Language.BoundedFormulaInf.IsRelSigma.substBounds`,
  `FirstOrder.Language.BoundedFormulaInf.IsRelPi.substBounds`,
  `FirstOrder.Language.BoundedFormulaInf.IsRelPi.exists_isRelSigma_realize_not_iff`:
  $\Phi = \emptyset$ collapse, bound-variable substitution closure, and De Morgan negation duality.
* `FirstOrder.Language.coe_morleyModelEquiv_apply`,
  `FirstOrder.Language.coe_morleyModelEquiv_symm_apply`,
  `FirstOrder.Language.BoundedFormulaInf.equivModTheory_definingTheory_unMorleyize`,
  `FirstOrder.Language.BoundedFormulaInf.IsSigma.unMorleyize_isRelSigma`,
  `FirstOrder.Language.BoundedFormulaInf.IsPi.unMorleyize_isRelPi`,
  `FirstOrder.Language.BoundedFormulaInf.IsRelSigma.exists_isSigma_unMorleyize_eq`,
  `FirstOrder.Language.BoundedFormulaInf.IsRelPi.exists_isPi_unMorleyize_eq`,
  `FirstOrder.Language.BoundedFormulaInf.isRelSigma_iff_exists_isSigma_unMorleyize_eq`,
  `FirstOrder.Language.BoundedFormulaInf.isRelPi_iff_exists_isPi_unMorleyize_eq`: two-way
  Morleyization complexity reduction modulo `definingTheory Φ`.

## References

* H. J. Keisler, *Model Theory for Infinitary Logic* (1971), Studies in Logic and the Foundations
  of Mathematics 62, North-Holland, Amsterdam, doi:10.1016/s0049-237x(08)x7034-x.
* W. Hodges, *Model Theory* (1993), Cambridge University Press,
  doi:10.1017/cbo9780511551574, ISBN 978-0-521-30442-9.
* C. J. Ash and J. Knight, *Computable Structures and the Hyperarithmetical Hierarchy* (2000),
  Studies in Logic and the Foundations of Mathematics 144, Elsevier,
  doi:10.1016/s0049-237x(00)x8001-9.
* A. Montalbán, *Computable Structure Theory* (2021), Cambridge University Press,
  doi:10.1017/9781108525749.

## Tags

infinitary logic, Morleyization, positive fragment, positive hierarchy, complexity reduction
-/

public section
open scoped Ordinal
universe u v u' w

namespace FirstOrder.Language

/-! ### 1. Positive-primitive and positive fragment closures -/

section PositiveClosures
variable {L : Language.{u, v}}

/-- A tagged set of bound-variable $\mathcal{L}_{\omega_1\omega}$ formulas is
**positive-primitive closed** if it contains $(n, \top)$ and all $n$-ary atomic formulas at every
arity $n \in \mathbb{N}$ and is closed under binary conjunction $\sqcap$, existential
quantification `ex`, and bound-variable relabeling `mapBound`. -/
@[expose] def IsPPClosed (Φ : Set (Σ n, L.BoundedFormulaω Empty n)) : Prop :=
  (∀ n : ℕ, (⟨n, ⊤⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ) ∧
  (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty n}, φ.IsAtomic → ⟨n, φ⟩ ∈ Φ) ∧
  (∀ {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ⟩ ∈ Φ → ⟨n, ψ⟩ ∈ Φ → ⟨n, φ ⊓ ψ⟩ ∈ Φ) ∧
  (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty (n + 1)}, ⟨n + 1, φ⟩ ∈ Φ → ⟨n, φ.ex⟩ ∈ Φ) ∧
  (∀ {m k : ℕ} (f : Fin m → Fin k) {φ : L.BoundedFormulaω Empty m},
    ⟨m, φ⟩ ∈ Φ → ⟨k, φ.mapBound f⟩ ∈ Φ)

/-- Definitional unfolding of `IsPPClosed`. -/
theorem isPPClosed_def (Φ : Set (Σ n, L.BoundedFormulaω Empty n)) :
    IsPPClosed Φ =
      ((∀ n : ℕ, (⟨n, ⊤⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ) ∧
      (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty n}, φ.IsAtomic → ⟨n, φ⟩ ∈ Φ) ∧
      (∀ {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ⟩ ∈ Φ → ⟨n, ψ⟩ ∈ Φ → ⟨n, φ ⊓ ψ⟩ ∈ Φ) ∧
      (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty (n + 1)}, ⟨n + 1, φ⟩ ∈ Φ → ⟨n, φ.ex⟩ ∈ Φ) ∧
      (∀ {m k : ℕ} (f : Fin m → Fin k) {φ : L.BoundedFormulaω Empty m},
        ⟨m, φ⟩ ∈ Φ → ⟨k, φ.mapBound f⟩ ∈ Φ)) := rfl

/-- Componentwise characterization of positive-primitive closure `IsPPClosed`. -/
@[grind =]
theorem isPPClosed_iff {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} :
    IsPPClosed Φ ↔
      (∀ n : ℕ, (⟨n, ⊤⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ) ∧
      (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty n}, φ.IsAtomic → ⟨n, φ⟩ ∈ Φ) ∧
      (∀ {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ⟩ ∈ Φ → ⟨n, ψ⟩ ∈ Φ → ⟨n, φ ⊓ ψ⟩ ∈ Φ) ∧
      (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty (n + 1)}, ⟨n + 1, φ⟩ ∈ Φ → ⟨n, φ.ex⟩ ∈ Φ) ∧
      (∀ {m k : ℕ} (f : Fin m → Fin k) {φ : L.BoundedFormulaω Empty m},
        ⟨m, φ⟩ ∈ Φ → ⟨k, φ.mapBound f⟩ ∈ Φ) := Iff.rfl

/-- Every positive-primitive closed set contains `(n, ⊤)` at every arity `n`. -/
theorem IsPPClosed.top_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} (h : IsPPClosed Φ)
    (n : ℕ) : (⟨n, ⊤⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ := h.1 n

/-- Every positive-primitive closed set contains all atomic formulas. -/
theorem IsPPClosed.atomic_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} (h : IsPPClosed Φ)
    {n : ℕ} {φ : L.BoundedFormulaω Empty n} (hφ : φ.IsAtomic) : ⟨n, φ⟩ ∈ Φ := h.2.1 hφ

/-- Every positive-primitive closed set is closed under binary conjunction `⊓`. -/
theorem IsPPClosed.inf_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} (h : IsPPClosed Φ)
    {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n} (hφ : ⟨n, φ⟩ ∈ Φ) (hψ : ⟨n, ψ⟩ ∈ Φ) :
    ⟨n, φ ⊓ ψ⟩ ∈ Φ := h.2.2.1 hφ hψ

/-- Every positive-primitive closed set is closed under existential quantification `ex`. -/
theorem IsPPClosed.ex_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} (h : IsPPClosed Φ)
    {n : ℕ} {φ : L.BoundedFormulaω Empty (n + 1)} (hφ : ⟨n + 1, φ⟩ ∈ Φ) :
    ⟨n, φ.ex⟩ ∈ Φ := h.2.2.2.1 hφ

/-- Every positive-primitive closed set is closed under bound-variable relabeling `mapBound`. -/
theorem IsPPClosed.mapBound_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} (h : IsPPClosed Φ)
    {m k : ℕ} (f : Fin m → Fin k) {φ : L.BoundedFormulaω Empty m} (hφ : ⟨m, φ⟩ ∈ Φ) :
    ⟨k, φ.mapBound f⟩ ∈ Φ := h.2.2.2.2 f hφ

/-- A tagged set of bound-variable $\mathcal{L}_{\omega_1\omega}$ formulas is
**positively fragment-closed** if it contains $(n, \bot)$, $(n, \top)$, and all $n$-ary atomic
formulas at every arity $n \in \mathbb{N}$ and is closed under binary conjunction $\sqcap$,
binary disjunction $\sqcup$, existential quantification `ex`, and bound-variable relabeling
`mapBound`. -/
@[expose] def IsPositivelyClosed (Φ : Set (Σ n, L.BoundedFormulaω Empty n)) : Prop :=
  (∀ n : ℕ, (⟨n, ⊥⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ) ∧
  (∀ n : ℕ, (⟨n, ⊤⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ) ∧
  (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty n}, φ.IsAtomic → ⟨n, φ⟩ ∈ Φ) ∧
  (∀ {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ⟩ ∈ Φ → ⟨n, ψ⟩ ∈ Φ → ⟨n, φ ⊓ ψ⟩ ∈ Φ) ∧
  (∀ {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ⟩ ∈ Φ → ⟨n, ψ⟩ ∈ Φ → ⟨n, φ ⊔ ψ⟩ ∈ Φ) ∧
  (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty (n + 1)}, ⟨n + 1, φ⟩ ∈ Φ → ⟨n, φ.ex⟩ ∈ Φ) ∧
  (∀ {m k : ℕ} (f : Fin m → Fin k) {φ : L.BoundedFormulaω Empty m},
    ⟨m, φ⟩ ∈ Φ → ⟨k, φ.mapBound f⟩ ∈ Φ)

/-- Definitional unfolding of `IsPositivelyClosed`. -/
theorem isPositivelyClosed_def (Φ : Set (Σ n, L.BoundedFormulaω Empty n)) :
    IsPositivelyClosed Φ =
      ((∀ n : ℕ, (⟨n, ⊥⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ) ∧
      (∀ n : ℕ, (⟨n, ⊤⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ) ∧
      (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty n}, φ.IsAtomic → ⟨n, φ⟩ ∈ Φ) ∧
      (∀ {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ⟩ ∈ Φ → ⟨n, ψ⟩ ∈ Φ → ⟨n, φ ⊓ ψ⟩ ∈ Φ) ∧
      (∀ {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ⟩ ∈ Φ → ⟨n, ψ⟩ ∈ Φ → ⟨n, φ ⊔ ψ⟩ ∈ Φ) ∧
      (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty (n + 1)}, ⟨n + 1, φ⟩ ∈ Φ → ⟨n, φ.ex⟩ ∈ Φ) ∧
      (∀ {m k : ℕ} (f : Fin m → Fin k) {φ : L.BoundedFormulaω Empty m},
        ⟨m, φ⟩ ∈ Φ → ⟨k, φ.mapBound f⟩ ∈ Φ)) := rfl

/-- Componentwise characterization of positive fragment closure `IsPositivelyClosed`. -/
@[grind =]
theorem isPositivelyClosed_iff {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} :
    IsPositivelyClosed Φ ↔
      (∀ n : ℕ, (⟨n, ⊥⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ) ∧
      (∀ n : ℕ, (⟨n, ⊤⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ) ∧
      (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty n}, φ.IsAtomic → ⟨n, φ⟩ ∈ Φ) ∧
      (∀ {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ⟩ ∈ Φ → ⟨n, ψ⟩ ∈ Φ → ⟨n, φ ⊓ ψ⟩ ∈ Φ) ∧
      (∀ {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ⟩ ∈ Φ → ⟨n, ψ⟩ ∈ Φ → ⟨n, φ ⊔ ψ⟩ ∈ Φ) ∧
      (∀ {n : ℕ} {φ : L.BoundedFormulaω Empty (n + 1)}, ⟨n + 1, φ⟩ ∈ Φ → ⟨n, φ.ex⟩ ∈ Φ) ∧
      (∀ {m k : ℕ} (f : Fin m → Fin k) {φ : L.BoundedFormulaω Empty m},
        ⟨m, φ⟩ ∈ Φ → ⟨k, φ.mapBound f⟩ ∈ Φ) := Iff.rfl

/-- Every positively fragment-closed set contains `(n, ⊥)` at every arity `n`. -/
theorem IsPositivelyClosed.bot_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (h : IsPositivelyClosed Φ) (n : ℕ) : (⟨n, ⊥⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ := h.1 n

/-- Every positively fragment-closed set contains `(n, ⊤)` at every arity `n`. -/
theorem IsPositivelyClosed.top_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (h : IsPositivelyClosed Φ) (n : ℕ) : (⟨n, ⊤⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Φ := h.2.1 n

/-- Every positively fragment-closed set contains all atomic formulas. -/
theorem IsPositivelyClosed.atomic_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (h : IsPositivelyClosed Φ) {n : ℕ} {φ : L.BoundedFormulaω Empty n} (hφ : φ.IsAtomic) :
    ⟨n, φ⟩ ∈ Φ := h.2.2.1 hφ

/-- Every positively fragment-closed set is closed under binary conjunction `⊓`. -/
theorem IsPositivelyClosed.inf_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (h : IsPositivelyClosed Φ) {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}
    (hφ : ⟨n, φ⟩ ∈ Φ) (hψ : ⟨n, ψ⟩ ∈ Φ) : ⟨n, φ ⊓ ψ⟩ ∈ Φ := h.2.2.2.1 hφ hψ

/-- Every positively fragment-closed set is closed under binary disjunction `⊔`. -/
theorem IsPositivelyClosed.sup_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (h : IsPositivelyClosed Φ) {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}
    (hφ : ⟨n, φ⟩ ∈ Φ) (hψ : ⟨n, ψ⟩ ∈ Φ) : ⟨n, φ ⊔ ψ⟩ ∈ Φ := h.2.2.2.2.1 hφ hψ

/-- Every positively fragment-closed set is closed under existential quantification `ex`. -/
theorem IsPositivelyClosed.ex_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (h : IsPositivelyClosed Φ) {n : ℕ} {φ : L.BoundedFormulaω Empty (n + 1)}
    (hφ : ⟨n + 1, φ⟩ ∈ Φ) : ⟨n, φ.ex⟩ ∈ Φ := h.2.2.2.2.2.1 hφ

/-- Every positively fragment-closed set is closed under bound-variable relabeling `mapBound`. -/
theorem IsPositivelyClosed.mapBound_mem {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (h : IsPositivelyClosed Φ) {m k : ℕ} (f : Fin m → Fin k) {φ : L.BoundedFormulaω Empty m}
    (hφ : ⟨m, φ⟩ ∈ Φ) : ⟨k, φ.mapBound f⟩ ∈ Φ := h.2.2.2.2.2.2 f hφ

/-- Every positively fragment-closed tagged formula set is positive-primitive closed. -/
theorem IsPositivelyClosed.isPPClosed {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (h : IsPositivelyClosed Φ) : IsPPClosed Φ :=
  ⟨h.top_mem, h.atomic_mem, h.inf_mem, h.ex_mem, h.mapBound_mem⟩

/-- Every formation-closed fragment is positively fragment-closed on its underlying tagged set. -/
theorem Fragment.FormationClosed.isPositivelyClosed {A : Fragment L} (hA : A.FormationClosed) :
    IsPositivelyClosed (A : Set (Σ n, L.BoundedFormulaω Empty n)) :=
  ⟨hA.bot_mem, hA.top_mem, hA.atomic_mem, hA.inf_mem, hA.sup_mem, hA.ex_mem,
    fun f _ hφ ↦ hA.mapBound_mem f hφ⟩

/-- The **positive-primitive closure** $\mathrm{Cl}_{\mathrm{pp}}(G)$ of a tagged generating set
$G$: the smallest positive-primitive closed tagged set containing $G$. -/
@[expose] def ppClosure (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Set (Σ n, L.BoundedFormulaω Empty n) := ⋂₀ {Φ | IsPPClosed Φ ∧ G ⊆ Φ}

/-- Definitional unfolding of `ppClosure`. -/
theorem ppClosure_def (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    ppClosure G = ⋂₀ {Φ | IsPPClosed Φ ∧ G ⊆ Φ} := rfl

/-- Membership characterization for the positive-primitive closure `ppClosure G`. -/
@[grind =]
theorem mem_ppClosure_iff {G : Set (Σ n, L.BoundedFormulaω Empty n)}
    {p : Σ n, L.BoundedFormulaω Empty n} :
    p ∈ ppClosure G ↔
      ∀ Φ : Set (Σ n, L.BoundedFormulaω Empty n), IsPPClosed Φ → G ⊆ Φ → p ∈ Φ := by
  simp only [ppClosure_def, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]

/-- Every tagged generating set is contained in its positive-primitive closure. -/
theorem subset_ppClosure (G : Set (Σ n, L.BoundedFormulaω Empty n)) : G ⊆ ppClosure G :=
  fun _ hp ↦ mem_ppClosure_iff.2 fun _ _ hG ↦ hG hp

/-- The positive-primitive closure of any tagged set is positive-primitive closed. -/
theorem isPPClosed_ppClosure (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    IsPPClosed (ppClosure G) :=
  ⟨fun n ↦ mem_ppClosure_iff.2 fun _ hΦ _ ↦ hΦ.top_mem n,
    fun hφ ↦ mem_ppClosure_iff.2 fun _ hΦ _ ↦ hΦ.atomic_mem hφ,
    fun h₁ h₂ ↦ mem_ppClosure_iff.2 fun Φ hΦ hG ↦
      hΦ.inf_mem (mem_ppClosure_iff.1 h₁ Φ hΦ hG) (mem_ppClosure_iff.1 h₂ Φ hΦ hG),
    fun hφ ↦ mem_ppClosure_iff.2 fun Φ hΦ hG ↦ hΦ.ex_mem (mem_ppClosure_iff.1 hφ Φ hΦ hG),
    fun f _ hφ ↦ mem_ppClosure_iff.2 fun Φ hΦ hG ↦
      hΦ.mapBound_mem f (mem_ppClosure_iff.1 hφ Φ hΦ hG)⟩

/-- Minimality of `ppClosure`: `ppClosure G` is contained in every positive-primitive closed set
containing `G`. -/
theorem ppClosure_minimal {G Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hG : G ⊆ Φ) (hΦ : IsPPClosed Φ) : ppClosure G ⊆ Φ :=
  fun _ hp ↦ mem_ppClosure_iff.1 hp Φ hΦ hG

/-- Galois insertion equivalence for `ppClosure`: `ppClosure G ⊆ Φ ↔ G ⊆ Φ` whenever `Φ` is
positive-primitive closed. -/
theorem ppClosure_subset_iff {G Φ : Set (Σ n, L.BoundedFormulaω Empty n)} (hΦ : IsPPClosed Φ) :
    ppClosure G ⊆ Φ ↔ G ⊆ Φ := ⟨(subset_ppClosure G).trans, fun hG ↦ ppClosure_minimal hG hΦ⟩

/-- Monotonicity of `ppClosure`. -/
theorem ppClosure_mono {G₁ G₂ : Set (Σ n, L.BoundedFormulaω Empty n)} (h : G₁ ⊆ G₂) :
    ppClosure G₁ ⊆ ppClosure G₂ :=
  ppClosure_minimal (h.trans (subset_ppClosure G₂)) (isPPClosed_ppClosure G₂)

/-- Every positive-primitive closed set equals its own `ppClosure`. -/
theorem IsPPClosed.ppClosure_eq {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} (hΦ : IsPPClosed Φ) :
    ppClosure Φ = Φ :=
  Set.Subset.antisymm (ppClosure_minimal Set.Subset.rfl hΦ) (subset_ppClosure Φ)

/-- Idempotence of `ppClosure`. -/
@[simp] theorem ppClosure_idem (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    ppClosure (ppClosure G) = ppClosure G := (isPPClosed_ppClosure G).ppClosure_eq

/-- The **positive fragment closure** $\mathrm{Cl}_+(G)$ of a tagged generating set $G$: the
smallest positively fragment-closed tagged set containing $G$. -/
@[expose] def positiveClosure (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Set (Σ n, L.BoundedFormulaω Empty n) := ⋂₀ {Φ | IsPositivelyClosed Φ ∧ G ⊆ Φ}

/-- Definitional unfolding of `positiveClosure`. -/
theorem positiveClosure_def (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    positiveClosure G = ⋂₀ {Φ | IsPositivelyClosed Φ ∧ G ⊆ Φ} := rfl

/-- Membership characterization for the positive fragment closure `positiveClosure G`. -/
@[grind =]
theorem mem_positiveClosure_iff {G : Set (Σ n, L.BoundedFormulaω Empty n)}
    {p : Σ n, L.BoundedFormulaω Empty n} :
    p ∈ positiveClosure G ↔
      ∀ Φ : Set (Σ n, L.BoundedFormulaω Empty n), IsPositivelyClosed Φ → G ⊆ Φ → p ∈ Φ := by
  simp only [positiveClosure_def, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]

/-- Every tagged generating set is contained in its positive fragment closure. -/
theorem subset_positiveClosure (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    G ⊆ positiveClosure G := fun _ hp ↦ mem_positiveClosure_iff.2 fun _ _ hG ↦ hG hp

/-- The positive fragment closure of any tagged set is positively fragment-closed. -/
theorem isPositivelyClosed_positiveClosure (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    IsPositivelyClosed (positiveClosure G) :=
  ⟨fun n ↦ mem_positiveClosure_iff.2 fun _ hΦ _ ↦ hΦ.bot_mem n,
    fun n ↦ mem_positiveClosure_iff.2 fun _ hΦ _ ↦ hΦ.top_mem n,
    fun hφ ↦ mem_positiveClosure_iff.2 fun _ hΦ _ ↦ hΦ.atomic_mem hφ,
    fun h₁ h₂ ↦ mem_positiveClosure_iff.2 fun Φ hΦ hG ↦
      hΦ.inf_mem (mem_positiveClosure_iff.1 h₁ Φ hΦ hG) (mem_positiveClosure_iff.1 h₂ Φ hΦ hG),
    fun h₁ h₂ ↦ mem_positiveClosure_iff.2 fun Φ hΦ hG ↦
      hΦ.sup_mem (mem_positiveClosure_iff.1 h₁ Φ hΦ hG) (mem_positiveClosure_iff.1 h₂ Φ hΦ hG),
    fun hφ ↦ mem_positiveClosure_iff.2 fun Φ hΦ hG ↦
      hΦ.ex_mem (mem_positiveClosure_iff.1 hφ Φ hΦ hG),
    fun f _ hφ ↦ mem_positiveClosure_iff.2 fun Φ hΦ hG ↦
      hΦ.mapBound_mem f (mem_positiveClosure_iff.1 hφ Φ hΦ hG)⟩

/-- Minimality of `positiveClosure`: `positiveClosure G` is contained in every positively
fragment-closed set containing `G`. -/
theorem positiveClosure_minimal {G Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hG : G ⊆ Φ) (hΦ : IsPositivelyClosed Φ) : positiveClosure G ⊆ Φ :=
  fun _ hp ↦ mem_positiveClosure_iff.1 hp Φ hΦ hG

/-- Galois insertion equivalence for `positiveClosure`: `positiveClosure G ⊆ Φ ↔ G ⊆ Φ` whenever
`Φ` is positively fragment-closed. -/
theorem positiveClosure_subset_iff {G Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hΦ : IsPositivelyClosed Φ) : positiveClosure G ⊆ Φ ↔ G ⊆ Φ :=
  ⟨(subset_positiveClosure G).trans, fun hG ↦ positiveClosure_minimal hG hΦ⟩

/-- Monotonicity of `positiveClosure`. -/
theorem positiveClosure_mono {G₁ G₂ : Set (Σ n, L.BoundedFormulaω Empty n)} (h : G₁ ⊆ G₂) :
    positiveClosure G₁ ⊆ positiveClosure G₂ :=
  positiveClosure_minimal (h.trans (subset_positiveClosure G₂))
    (isPositivelyClosed_positiveClosure G₂)

/-- Every positively fragment-closed set equals its own `positiveClosure`. -/
theorem IsPositivelyClosed.positiveClosure_eq {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hΦ : IsPositivelyClosed Φ) : positiveClosure Φ = Φ :=
  Set.Subset.antisymm (positiveClosure_minimal Set.Subset.rfl hΦ) (subset_positiveClosure Φ)

/-- Idempotence of `positiveClosure`. -/
@[simp] theorem positiveClosure_idem (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    positiveClosure (positiveClosure G) = positiveClosure G :=
  (isPositivelyClosed_positiveClosure G).positiveClosure_eq

/-- The positive-primitive closure is always contained in the positive fragment closure. -/
theorem ppClosure_subset_positiveClosure (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    ppClosure G ⊆ positiveClosure G :=
  ppClosure_minimal (subset_positiveClosure G) (isPositivelyClosed_positiveClosure G).isPPClosed

private def positiveStep (X : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Set (Σ n, L.BoundedFormulaω Empty n) :=
  X ∪
    (⋃ n, Set.image2 (fun φ ψ ↦ (⟨n, φ ⊓ ψ⟩ : Σ n, L.BoundedFormulaω Empty n))
      (Sigma.mk n ⁻¹' X) (Sigma.mk n ⁻¹' X)) ∪
    (⋃ n, Set.image2 (fun φ ψ ↦ (⟨n, φ ⊔ ψ⟩ : Σ n, L.BoundedFormulaω Empty n))
      (Sigma.mk n ⁻¹' X) (Sigma.mk n ⁻¹' X)) ∪
    (⋃ n, (fun φ ↦ (⟨n, φ.ex⟩ : Σ n, L.BoundedFormulaω Empty n)) '' (Sigma.mk (n + 1) ⁻¹' X)) ∪
    ⋃ m, ⋃ k, ⋃ f : Fin m → Fin k,
      (fun φ ↦ (⟨k, φ.mapBound f⟩ : Σ n, L.BoundedFormulaω Empty n)) '' (Sigma.mk m ⁻¹' X)

private theorem subset_positiveStep (X : Set (Σ n, L.BoundedFormulaω Empty n)) :
    X ⊆ positiveStep X := fun _ hp ↦ Or.inl (Or.inl (Or.inl (Or.inl hp)))

private theorem positiveStep_countable {X : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hX : X.Countable) : (positiveStep X).Countable :=
  ((((hX.union (Set.countable_iUnion fun n ↦ (hX.preimage (sigma_mk_injective (i := n))).image2
        (hX.preimage (sigma_mk_injective (i := n))) _)).union
      (Set.countable_iUnion fun n ↦ (hX.preimage (sigma_mk_injective (i := n))).image2
        (hX.preimage (sigma_mk_injective (i := n))) _)).union
    (Set.countable_iUnion fun n ↦ (hX.preimage (sigma_mk_injective (i := n + 1))).image _)).union
    (Set.countable_iUnion fun m ↦ Set.countable_iUnion fun _ ↦
      Set.countable_iUnion fun _ ↦ (hX.preimage (sigma_mk_injective (i := m))).image _))

private def positiveStage (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    ℕ → Set (Σ n, L.BoundedFormulaω Empty n)
  | 0 => G ∪ {p | p.2.IsAtomic} ∪ (Set.range fun n ↦ ⟨n, ⊥⟩) ∪ (Set.range fun n ↦ ⟨n, ⊤⟩)
  | d + 1 => positiveStep (positiveStage G d)

private theorem positiveStage_mono (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Monotone (positiveStage G) :=
  monotone_nat_of_le_succ fun d ↦ subset_positiveStep (positiveStage G d)

private theorem positiveStage_countable [Countable (Σ l, L.Functions l)]
    [Countable (Σ l, L.Relations l)] {G : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hG : G.Countable) : ∀ d, (positiveStage G d).Countable
  | 0 => by
      have hat : {p : Σ n, L.BoundedFormulaω Empty n | p.2.IsAtomic} ⊆
          ⋃ n, Sigma.mk n '' {φ : L.BoundedFormulaω Empty n | φ.IsAtomic} :=
        fun p hp ↦ Set.mem_iUnion.2 ⟨p.1, p.2, hp, rfl⟩
      exact ((hG.union ((Set.countable_iUnion fun _ ↦
        BoundedFormulaInf.countable_setOf_isAtomic.image _).mono hat)).union
        (Set.countable_range _)).union (Set.countable_range _)
  | d + 1 => positiveStep_countable (positiveStage_countable hG d)

private theorem isPositivelyClosed_iUnion_positiveStage
    (G : Set (Σ n, L.BoundedFormulaω Empty n)) :
    IsPositivelyClosed (⋃ d, positiveStage G d) := by
  refine ⟨fun n ↦ Set.mem_iUnion.2 ⟨0, Or.inl (Or.inr ⟨n, rfl⟩)⟩,
    fun n ↦ Set.mem_iUnion.2 ⟨0, Or.inr ⟨n, rfl⟩⟩,
    fun hφ ↦ Set.mem_iUnion.2 ⟨0, Or.inl (Or.inl (Or.inr hφ))⟩,
    fun h₁ h₂ ↦ ?_, fun h₁ h₂ ↦ ?_, fun hφ ↦ ?_, fun f _ hφ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h₁; obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h₂
    exact Set.mem_iUnion.2 ⟨max i j + 1, Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2
      ⟨_, Set.mem_image2_of_mem (positiveStage_mono G (le_max_left i j) hi)
        (positiveStage_mono G (le_max_right i j) hj)⟩))))⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h₁; obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h₂
    exact Set.mem_iUnion.2 ⟨max i j + 1, Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2
      ⟨_, Set.mem_image2_of_mem (positiveStage_mono G (le_max_left i j) hi)
        (positiveStage_mono G (le_max_right i j) hj)⟩)))⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hφ
    exact Set.mem_iUnion.2 ⟨i + 1, Or.inl (Or.inr (Set.mem_iUnion.2 ⟨_, _, hi, rfl⟩))⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hφ
    exact Set.mem_iUnion.2 ⟨i + 1, Or.inr (Set.mem_iUnion.2 ⟨_,
      Set.mem_iUnion.2 ⟨_, Set.mem_iUnion.2 ⟨f, _, hi, rfl⟩⟩⟩)⟩

/-- **Countability of the positive fragment closure.** Over a signature with countably many
function and relation symbols, the positive fragment closure of a countable tagged set is
countable. -/
theorem countable_positiveClosure [Countable (Σ l, L.Functions l)]
    [Countable (Σ l, L.Relations l)] {G : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hG : G.Countable) : (positiveClosure G).Countable :=
  (Set.countable_iUnion (positiveStage_countable hG)).mono <|
    positiveClosure_minimal (fun _ hp ↦ Set.mem_iUnion.2 ⟨0, Or.inl (Or.inl (Or.inl hp))⟩)
      (isPositivelyClosed_iUnion_positiveStage G)

/-- **Countability of the positive-primitive closure.** Over a signature with countably many
function and relation symbols, the positive-primitive closure of a countable tagged set is
countable. -/
theorem countable_ppClosure [Countable (Σ l, L.Functions l)]
    [Countable (Σ l, L.Relations l)] {G : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hG : G.Countable) : (ppClosure G).Countable :=
  (countable_positiveClosure hG).mono (ppClosure_subset_positiveClosure G)

/-- Over a countable signature, the subformula-closed fragment generated by `positiveClosure G`
for a countable generating set `G` is countable. -/
theorem countable_generated_positiveClosure [Countable (Σ l, L.Functions l)]
    [Countable (Σ l, L.Relations l)] {G : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hG : G.Countable) :
    ((Fragment.generated (positiveClosure G) : Fragment L) :
      Set (Σ n, L.BoundedFormulaω Empty n)).Countable :=
  Fragment.generated_countable (countable_positiveClosure hG)

/-- The tagged set of all positive-primitive formulas is positive-primitive closed. -/
theorem isPPClosed_setOf_isPositivePrimitive :
    IsPPClosed {p : Σ n, L.BoundedFormulaω Empty n | p.2.IsPositivePrimitive} :=
  ⟨fun _ ↦ .top, fun hφ ↦ hφ.isBasic.isPositivePrimitive, fun h₁ h₂ ↦ .inf h₁ h₂,
    fun hφ ↦ .ex hφ, fun f _ hφ ↦ hφ.mapBound f⟩

/-- **Preservation of `IsPositivePrimitive` under `ppClosure`.** If every generator in `G` is
positive-primitive, then every formula in `ppClosure G` is positive-primitive. -/
theorem isPositivePrimitive_of_mem_ppClosure {G : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hG : ∀ p ∈ G, p.2.IsPositivePrimitive) {p : Σ n, L.BoundedFormulaω Empty n}
    (hp : p ∈ ppClosure G) : p.2.IsPositivePrimitive :=
  ppClosure_minimal (fun q hq ↦ hG q hq) isPPClosed_setOf_isPositivePrimitive hp

/-- For every nonzero ordinal $\beta \ge 1$, the tagged set of $\Sigma_\beta$ formulas is
positively fragment-closed. -/
theorem isPositivelyClosed_setOf_isSigma {β : Ordinal.{0}} (hβ : 1 ≤ β) :
    IsPositivelyClosed {p : Σ n, L.BoundedFormulaω Empty n | p.2.IsSigma β} :=
  ⟨fun _ ↦ .bot hβ, fun _ ↦ .top hβ, fun hφ ↦ by
      cases hφ with
      | equal t₁ t₂ => exact .equal hβ t₁ t₂
      | rel R ts => exact .rel hβ R ts,
    fun h₁ h₂ ↦ .inf h₁ h₂, fun h₁ h₂ ↦ .sup h₁ h₂, fun hφ ↦ .ex hφ, fun f _ hφ ↦ hφ.mapBound f⟩

/-- **Preservation of `IsSigma β` under `positiveClosure`.** For $\beta \ge 1$, if every generator
in `G` belongs to $\Sigma_\beta$, then every formula in `positiveClosure G` belongs to
$\Sigma_\beta$. -/
theorem isSigma_of_mem_positiveClosure {β : Ordinal.{0}} (hβ : 1 ≤ β)
    {G : Set (Σ n, L.BoundedFormulaω Empty n)} (hG : ∀ p ∈ G, p.2.IsSigma β)
    {p : Σ n, L.BoundedFormulaω Empty n} (hp : p ∈ positiveClosure G) : p.2.IsSigma β :=
  positiveClosure_minimal (fun q hq ↦ hG q hq) (isPositivelyClosed_setOf_isSigma hβ) hp

/-- For $\beta \ge 1$, if every generator in `G` belongs to $\Sigma_\beta$, then every formula in
`ppClosure G` belongs to $\Sigma_\beta$. -/
theorem isSigma_of_mem_ppClosure {β : Ordinal.{0}} (hβ : 1 ≤ β)
    {G : Set (Σ n, L.BoundedFormulaω Empty n)} (hG : ∀ p ∈ G, p.2.IsSigma β)
    {p : Σ n, L.BoundedFormulaω Empty n} (hp : p ∈ ppClosure G) : p.2.IsSigma β :=
  isSigma_of_mem_positiveClosure hβ hG (ppClosure_subset_positiveClosure G hp)

/-- **Preservation of `IsSigma1` under `positiveClosure`.** If every generator in `G` is a
$\Sigma_1$ formula, then every formula in `positiveClosure G` is a $\Sigma_1$ formula. -/
theorem isSigma1_of_mem_positiveClosure {G : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hG : ∀ p ∈ G, p.2.IsSigma1) {p : Σ n, L.BoundedFormulaω Empty n}
    (hp : p ∈ positiveClosure G) : p.2.IsSigma1 :=
  BoundedFormulaInf.isSigma_one_iff.1 <|
    isSigma_of_mem_positiveClosure le_rfl (fun q hq ↦ BoundedFormulaInf.isSigma_one_iff.2 (hG q hq))
      hp

/-- If every generator in `G` is a $\Sigma_1$ formula, then every formula in `ppClosure G` is a
$\Sigma_1$ formula. -/
theorem isSigma1_of_mem_ppClosure {G : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hG : ∀ p ∈ G, p.2.IsSigma1) {p : Σ n, L.BoundedFormulaω Empty n}
    (hp : p ∈ ppClosure G) : p.2.IsSigma1 :=
  isSigma1_of_mem_positiveClosure hG (ppClosure_subset_positiveClosure G hp)

/-- Non-tautology and strict separation witness for `IsPPClosed` and `IsPositivelyClosed`:
`∅` is not `IsPPClosed`, while `ppClosure ∅` is `IsPPClosed` yet not `IsPositivelyClosed`
because `(0, ⊥)` belongs to `positiveClosure ∅` and not to `ppClosure ∅`. -/
theorem not_isPPClosed_empty_and_not_isPositivelyClosed_ppClosure_empty :
    ¬ IsPPClosed (∅ : Set (Σ n, L.BoundedFormulaω Empty n)) ∧
    IsPPClosed (ppClosure (L := L) ∅) ∧ ¬ IsPositivelyClosed (ppClosure (L := L) ∅) :=
  ⟨fun h ↦ h.top_mem 0, isPPClosed_ppClosure ∅, fun h ↦
    BoundedFormulaInf.not_isPositivePrimitive_bot
      (isPositivePrimitive_of_mem_ppClosure (G := ∅) (fun _ hmem ↦ False.elim hmem) (h.bot_mem 0))⟩

/-- **Failure of $\Sigma_1$ equivalence for negated equality.** Over every signature $\mathcal{L}$,
free-variable type $\alpha$, and carrier universe $w$, the equality atom $x_0 = x_1$ lies in
`IsSigma1`, whereas no $\Sigma_1$ formula is semantically equivalent (`EquivTo` in universe $w$)
to $\neg(x_0 = x_1)$. -/
theorem not_exists_isSigma1_equivTo_not_equal {α : Type u'} :
    (BoundedFormulaInf.equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormulaω α 2).IsSigma1 ∧
    ¬ ∃ ψ : L.BoundedFormulaω α 2, ψ.IsSigma1 ∧
      BoundedFormulaInf.EquivTo.{u, v, 0, u', w}
        ((BoundedFormulaInf.equal (.var (.inr 0)) (.var (.inr 1)) :
          L.BoundedFormulaω α 2).not) ψ := by
  refine ⟨.equal _ _, fun ⟨ψ, hψ, heq⟩ ↦ ?_⟩
  let M₁ : Type w := ULift.{w} Bool
  let M₂ : Type w := PUnit.{w + 1}
  let _ : L.Structure M₁ := { funMap := fun _ _ ↦ ULift.up false, RelMap := fun _ _ ↦ False }
  let _ : L.Structure M₂ := { funMap := fun _ _ ↦ PUnit.unit, RelMap := fun _ _ ↦ False }
  let hom : M₁ →[L] M₂ :=
    { toFun := fun _ ↦ PUnit.unit, map_fun' := fun _ _ ↦ rfl, map_rel' := fun _ _ h ↦ h }
  let v₁ : α → M₁ := fun _ ↦ ULift.up false
  let xs₁ : Fin 2 → M₁ := Fin.cons (ULift.up false) (fun _ ↦ ULift.up true)
  have hreal₁ : ((BoundedFormulaInf.equal (.var (.inr 0)) (.var (.inr 1)) :
      L.BoundedFormulaω α 2).not).Realize v₁ xs₁ := by
    rw [BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_equal]
    simp only [Term.realize_var, Sum.elim_inr]; intro h; injection h with h'
    exact Bool.false_ne_true h'
  have hreal₂ : ((BoundedFormulaInf.equal (.var (.inr 0)) (.var (.inr 1)) :
      L.BoundedFormulaω α 2).not).Realize (hom ∘ v₁) (hom ∘ xs₁) :=
    (heq M₂ (hom ∘ v₁) (hom ∘ xs₁)).2 (hψ.realize_hom hom ((heq M₁ v₁ xs₁).1 hreal₁))
  rw [BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_equal] at hreal₂
  exact hreal₂ (Subsingleton.elim _ _)

/-- **Separation of `positiveClosure` from negation-closed `FormationClosed` fragments.**
The equality atom $(2, x_0 = x_1)$ belongs to `positiveClosure ∅` and `IsSigma1`, whereas its
negation $(2, \neg(x_0 = x_1))$ belongs to every `FormationClosed` fragment (in particular
`Fragment.formationClosure ∅`) yet does not belong to `positiveClosure ∅`. -/
theorem equal_mem_positiveClosure_and_not_equal_mem_formationClosure :
    (⟨2, BoundedFormulaInf.equal (.var (.inr 0)) (.var (.inr 1))⟩ :
      Σ n, L.BoundedFormulaω Empty n) ∈ positiveClosure ∅ ∧
    (⟨2, (BoundedFormulaInf.equal (.var (.inr 0)) (.var (.inr 1)) :
      L.BoundedFormulaω Empty 2).not⟩ :
      Σ n, L.BoundedFormulaω Empty n) ∈ Fragment.formationClosure ∅ ∧
    (⟨2, (BoundedFormulaInf.equal (.var (.inr 0)) (.var (.inr 1)) :
      L.BoundedFormulaω Empty 2).not⟩ :
      Σ n, L.BoundedFormulaω Empty n) ∉ positiveClosure ∅ :=
  ⟨(isPositivelyClosed_positiveClosure ∅).atomic_mem (.equal _ _),
    (Fragment.formationClosed_formationClosure ∅).not_mem_iff.2
      ((Fragment.formationClosed_formationClosure ∅).atomic_mem (.equal _ _)),
    fun hmem ↦ BoundedFormulaInf.not_isSigma1_not_equal
      (isSigma1_of_mem_positiveClosure (G := ∅) (fun _ h ↦ False.elim h) hmem)⟩

end PositiveClosures

/-! ### 2. Relativized transfinite positive hierarchy (`IsRelSigma`, `IsRelPi`) -/

namespace BoundedFormulaInf

section RelativizedHierarchy
variable {L : Language.{u, v}} {α : Type u'}

/-- The relativized transfinite positive $\Sigma_\beta(\Phi)$ hierarchy of
$\mathcal{L}_{\omega_1\omega}$ formulas over a tagged generator set $\Phi$, indexed by nonzero
ordinals $\beta \in \mathrm{Ordinal}_0$. -/
inductive IsRelSigma (Φ : Set (Σ n, L.BoundedFormulaω Empty n)) {α : Type u'} :
    Ordinal.{0} → ∀ {n : ℕ}, L.BoundedFormulaω α n → Prop
  /-- Falsum $\bot$ belongs to $\Sigma_\beta(\Phi)$ for $\beta \ge 1$. -/
  | bot {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} : IsRelSigma Φ β (⊥ : L.BoundedFormulaω α n)
  /-- Verum $\top$ belongs to $\Sigma_\beta(\Phi)$ for $\beta \ge 1$. -/
  | top {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} : IsRelSigma Φ β (⊤ : L.BoundedFormulaω α n)
  /-- Every equality atom belongs to $\Sigma_\beta(\Phi)$ for $\beta \ge 1$. -/
  | equal {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
      IsRelSigma Φ β (.equal t₁ t₂)
  /-- Every relational atom belongs to $\Sigma_\beta(\Phi)$ for $\beta \ge 1$. -/
  | rel {β : Ordinal.{0}} (hβ : 1 ≤ β) {n l : ℕ} (R : L.Relations l)
      (ts : Fin l → L.Term (α ⊕ Fin n)) : IsRelSigma Φ β (.rel R ts)
  /-- Every term-substituted instance of a generator in $\Phi$ belongs to $\Sigma_\beta(\Phi)$
  for $\beta \ge 1$. -/
  | memGenerator {β : Ordinal.{0}} (hβ : 1 ≤ β) {m n : ℕ} {θ : L.BoundedFormulaω Empty m}
      (hθ : (⟨m, θ⟩ : Σ k, L.BoundedFormulaω Empty k) ∈ Φ) (ts : Fin m → L.Term (α ⊕ Fin n)) :
      IsRelSigma Φ β
        (BoundedFormulaInf.substBounds ts (TauCeti.BoundedFormulaInf.subst θ Empty.elim))
  /-- Negating a $\Sigma_\gamma(\Phi)$ formula ($1 \le \gamma < \beta$) yields a
  $\Sigma_\beta(\Phi)$ formula. -/
  | neg {γ β : Ordinal.{0}} (hγ : 1 ≤ γ) (hγβ : γ < β) {n : ℕ} {φ : L.BoundedFormulaω α n} :
      IsRelSigma Φ γ φ → IsRelSigma Φ β φ.not
  /-- Binary conjunction preserves $\Sigma_\beta(\Phi)$. -/
  | inf {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsRelSigma Φ β φ → IsRelSigma Φ β ψ → IsRelSigma Φ β (φ ⊓ ψ)
  /-- Binary disjunction preserves $\Sigma_\beta(\Phi)$. -/
  | sup {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsRelSigma Φ β φ → IsRelSigma Φ β ψ → IsRelSigma Φ β (φ ⊔ ψ)
  /-- Countable disjunction preserves $\Sigma_\beta(\Phi)$ for $\beta \ge 1$. -/
  | iSup {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {φs : ℕ → L.BoundedFormulaω α n} :
      (∀ i, IsRelSigma Φ β (φs i)) → IsRelSigma Φ β (.iSup φs)
  /-- Existential quantification preserves $\Sigma_\beta(\Phi)$. -/
  | ex {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α (n + 1)} :
      IsRelSigma Φ β φ → IsRelSigma Φ β φ.ex
  /-- Cumulative upward monotonicity in the ordinal level. -/
  | mono {γ β : Ordinal.{0}} (hγβ : γ ≤ β) {n : ℕ} {φ : L.BoundedFormulaω α n} :
      IsRelSigma Φ γ φ → IsRelSigma Φ β φ

/-- The relativized transfinite positive $\Pi_\beta(\Phi)$ hierarchy of
$\mathcal{L}_{\omega_1\omega}$ formulas over a tagged generator set $\Phi$, indexed by nonzero
ordinals $\beta \in \mathrm{Ordinal}_0$. -/
inductive IsRelPi (Φ : Set (Σ n, L.BoundedFormulaω Empty n)) {α : Type u'} :
    Ordinal.{0} → ∀ {n : ℕ}, L.BoundedFormulaω α n → Prop
  /-- The negation of any $\Sigma_\beta(\Phi)$ formula belongs to $\Pi_\beta(\Phi)$. -/
  | negSigma {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n} :
      IsRelSigma Φ β φ → IsRelPi Φ β φ.not
  /-- Falsum $\bot$ belongs to $\Pi_\beta(\Phi)$ for $\beta \ge 1$. -/
  | bot {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} : IsRelPi Φ β (⊥ : L.BoundedFormulaω α n)
  /-- Verum $\top$ belongs to $\Pi_\beta(\Phi)$ for $\beta \ge 1$. -/
  | top {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} : IsRelPi Φ β (⊤ : L.BoundedFormulaω α n)
  /-- Implications between $\Sigma_\gamma(\Phi)$ formulas ($1 \le \gamma < \beta$) belong to
  $\Pi_\beta(\Phi)$. -/
  | impLower {γ β : Ordinal.{0}} (hγ : 1 ≤ γ) (hγβ : γ < β) {n : ℕ}
      {φ ψ : L.BoundedFormulaω α n} : IsRelSigma Φ γ φ → IsRelSigma Φ γ ψ → IsRelPi Φ β (φ.imp ψ)
  /-- Binary conjunction preserves $\Pi_\beta(\Phi)$. -/
  | inf {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsRelPi Φ β φ → IsRelPi Φ β ψ → IsRelPi Φ β (φ ⊓ ψ)
  /-- Binary disjunction preserves $\Pi_\beta(\Phi)$. -/
  | sup {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsRelPi Φ β φ → IsRelPi Φ β ψ → IsRelPi Φ β (φ ⊔ ψ)
  /-- Countable conjunction preserves $\Pi_\beta(\Phi)$ for $\beta \ge 1$. -/
  | iInf {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {φs : ℕ → L.BoundedFormulaω α n} :
      (∀ i, IsRelPi Φ β (φs i)) → IsRelPi Φ β (.iInf φs)
  /-- Universal quantification preserves $\Pi_\beta(\Phi)$. -/
  | all {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α (n + 1)} :
      IsRelPi Φ β φ → IsRelPi Φ β φ.all
  /-- Cumulative upward monotonicity in the ordinal level. -/
  | mono {γ β : Ordinal.{0}} (hγβ : γ ≤ β) {n : ℕ} {φ : L.BoundedFormulaω α n} :
      IsRelPi Φ γ φ → IsRelPi Φ β φ

/-- Every $\Sigma_\beta(\Phi)$ membership has ordinal level $1 \le \beta$. -/
theorem IsRelSigma.one_le {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}}
    {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsRelSigma Φ β) : 1 ≤ β := by
  induction h with
  | bot hβ | top hβ | equal hβ | rel hβ | memGenerator hβ | iSup hβ => exact hβ
  | neg hγ hγβ => exact hγ.trans hγβ.le
  | inf _ _ ih _ | sup _ _ ih _ | ex _ ih => exact ih
  | mono hγβ _ ih => exact ih.trans hγβ

/-- No formula belongs to $\Sigma_0(\Phi)$. -/
@[simp]
theorem not_isRelSigma_zero {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {n : ℕ}
    {φ : L.BoundedFormulaω α n} : ¬ φ.IsRelSigma Φ 0 := fun h ↦ not_le_of_gt zero_lt_one h.one_le

/-- Every $\Pi_\beta(\Phi)$ membership has ordinal level $1 \le \beta$. -/
theorem IsRelPi.one_le {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}}
    {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsRelPi Φ β) : 1 ≤ β := by
  induction h with
  | negSigma hφ => exact hφ.one_le | bot hβ | top hβ | iInf hβ => exact hβ
  | impLower hγ hγβ => exact hγ.trans hγβ.le
  | inf _ _ ih _ | sup _ _ ih _ | all _ ih => exact ih
  | mono hγβ _ ih => exact ih.trans hγβ

/-- No formula belongs to $\Pi_0(\Phi)$. -/
@[simp]
theorem not_isRelPi_zero {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {n : ℕ}
    {φ : L.BoundedFormulaω α n} : ¬ φ.IsRelPi Φ 0 := fun h ↦ not_le_of_gt zero_lt_one h.one_le

/-- Every bare $\Sigma_\beta$ formula belongs to $\Sigma_\beta(\Phi)$ for every $\Phi$. -/
theorem IsSigma.isRelSigma {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}}
    {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsSigma β) : φ.IsRelSigma Φ β := by
  induction h with
  | bot hβ => exact .bot hβ | top hβ => exact .top hβ
  | equal hβ t₁ t₂ => exact .equal hβ t₁ t₂ | rel hβ R ts => exact .rel hβ R ts
  | neg hγ hγβ _ ih => exact .neg hγ hγβ ih
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | iSup hβ _ ih => exact .iSup hβ ih | ex _ ih => exact .ex ih
  | mono hγβ _ ih => exact .mono hγβ ih

/-- Every bare $\Pi_\beta$ formula belongs to $\Pi_\beta(\Phi)$ for every $\Phi$. -/
theorem IsPi.isRelPi {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}}
    {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsPi β) : φ.IsRelPi Φ β := by
  induction h with
  | negSigma hφ => exact .negSigma hφ.isRelSigma
  | bot hβ => exact .bot hβ | top hβ => exact .top hβ
  | impLower hγ hγβ h₁ h₂ => exact .impLower hγ hγβ h₁.isRelSigma h₂.isRelSigma
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | iInf hβ _ ih => exact .iInf hβ ih | all _ ih => exact .all ih
  | mono hγβ _ ih => exact .mono hγβ ih

/-- At $\Phi = \emptyset$, $\Sigma_\beta(\emptyset)$ coincides with bare $\Sigma_\beta$. -/
@[simp, grind =] theorem isRelSigma_empty_iff {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} : φ.IsRelSigma ∅ β ↔ φ.IsSigma β := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isRelSigma⟩; induction h with
  | bot hβ => exact .bot hβ | top hβ => exact .top hβ
  | equal hβ t₁ t₂ => exact .equal hβ t₁ t₂ | rel hβ R ts => exact .rel hβ R ts
  | memGenerator _ hθ => exact hθ.elim | neg hγ hγβ _ ih => exact .neg hγ hγβ ih
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | iSup hβ _ ih => exact .iSup hβ ih | ex _ ih => exact .ex ih
  | mono hγβ _ ih => exact .mono hγβ ih

/-- At $\Phi = \emptyset$, $\Pi_\beta(\emptyset)$ coincides with bare $\Pi_\beta$. -/
@[simp, grind =] theorem isRelPi_empty_iff {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} : φ.IsRelPi ∅ β ↔ φ.IsPi β := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isRelPi⟩; induction h with
  | negSigma hφ => exact .negSigma (isRelSigma_empty_iff.1 hφ)
  | bot hβ => exact .bot hβ | top hβ => exact .top hβ
  | impLower hγ hγβ h₁ h₂ =>
    exact .impLower hγ hγβ (isRelSigma_empty_iff.1 h₁) (isRelSigma_empty_iff.1 h₂)
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | iInf hβ _ ih => exact .iInf hβ ih | all _ ih => exact .all ih
  | mono hγβ _ ih => exact .mono hγβ ih

/-- Monotonicity of `IsRelSigma` in the tagged generator set $\Phi$. -/
theorem IsRelSigma.mono_set {Φ Ψ : Set (Σ n, L.BoundedFormulaω Empty n)} (hΦΨ : Φ ⊆ Ψ)
    {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsRelSigma Φ β) :
    φ.IsRelSigma Ψ β := by
  induction h with
  | bot hβ => exact .bot hβ | top hβ => exact .top hβ
  | equal hβ t₁ t₂ => exact .equal hβ t₁ t₂ | rel hβ R ts => exact .rel hβ R ts
  | memGenerator hβ hθ ts => exact .memGenerator hβ (hΦΨ hθ) ts
  | neg hγ hγβ _ ih => exact .neg hγ hγβ ih
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | iSup hβ _ ih => exact .iSup hβ ih | ex _ ih => exact .ex ih
  | mono hγβ _ ih => exact .mono hγβ ih

/-- Monotonicity of `IsRelPi` in the tagged generator set $\Phi$. -/
theorem IsRelPi.mono_set {Φ Ψ : Set (Σ n, L.BoundedFormulaω Empty n)} (hΦΨ : Φ ⊆ Ψ)
    {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsRelPi Φ β) :
    φ.IsRelPi Ψ β := by
  induction h with
  | negSigma hφ => exact .negSigma (hφ.mono_set hΦΨ)
  | bot hβ => exact .bot hβ | top hβ => exact .top hβ
  | impLower hγ hγβ h₁ h₂ => exact .impLower hγ hγβ (h₁.mono_set hΦΨ) (h₂.mono_set hΦΨ)
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | iInf hβ _ ih => exact .iInf hβ ih | all _ ih => exact .all ih
  | mono hγβ _ ih => exact .mono hγβ ih

/-- Closure of `IsRelSigma` under bound-variable term substitution `substBounds`. -/
theorem IsRelSigma.substBounds {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}}
    {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) {φ : L.BoundedFormulaω α m}
    (h : φ.IsRelSigma Φ β) : (BoundedFormulaInf.substBounds σ φ).IsRelSigma Φ β := by
  induction h generalizing k with
  | bot hβ => rw [substBounds_bot]; exact .bot hβ | top hβ => rw [substBounds_top]; exact .top hβ
  | equal hβ => rw [substBounds_equal]; exact .equal hβ _ _
  | rel hβ => rw [substBounds_rel]; exact .rel hβ _ _
  | memGenerator hβ hθ ts => rw [substBounds_substBounds]; exact .memGenerator hβ hθ _
  | neg hγ hγβ _ ih => rw [substBounds_not]; exact .neg hγ hγβ (ih σ)
  | inf _ _ ih₁ ih₂ => rw [substBounds_inf]; exact .inf (ih₁ σ) (ih₂ σ)
  | sup _ _ ih₁ ih₂ => rw [substBounds_sup]; exact .sup (ih₁ σ) (ih₂ σ)
  | iSup hβ _ ih => rw [substBounds_iSup]; exact .iSup hβ fun i ↦ ih i σ
  | ex _ ih => rw [substBounds_ex]; exact .ex (ih _)
  | mono hγβ _ ih => exact .mono hγβ (ih σ)

/-- Closure of `IsRelPi` under bound-variable term substitution `substBounds`. -/
theorem IsRelPi.substBounds {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}}
    {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) {φ : L.BoundedFormulaω α m}
    (h : φ.IsRelPi Φ β) : (BoundedFormulaInf.substBounds σ φ).IsRelPi Φ β := by
  induction h generalizing k with
  | negSigma hφ => rw [substBounds_not]; exact .negSigma (hφ.substBounds σ)
  | bot hβ => rw [substBounds_bot]; exact .bot hβ | top hβ => rw [substBounds_top]; exact .top hβ
  | impLower hγ hγβ h₁ h₂ =>
    rw [substBounds_imp]; exact .impLower hγ hγβ (h₁.substBounds σ) (h₂.substBounds σ)
  | inf _ _ ih₁ ih₂ => rw [substBounds_inf]; exact .inf (ih₁ σ) (ih₂ σ)
  | sup _ _ ih₁ ih₂ => rw [substBounds_sup]; exact .sup (ih₁ σ) (ih₂ σ)
  | iInf hβ _ ih => rw [substBounds_iInf]; exact .iInf hβ fun i ↦ ih i σ
  | all _ ih => rw [substBounds_all]; exact .all (ih _)
  | mono hγβ _ ih => exact .mono hγβ (ih σ)

/-- Bound-variable relabeling `mapBound` preserves `IsRelSigma Φ β`. -/
theorem IsRelSigma.mapBound {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}}
    {m n : ℕ} (f : Fin m → Fin n) {φ : L.BoundedFormulaω α m} (h : φ.IsRelSigma Φ β) :
    (φ.mapBound f).IsRelSigma Φ β := by rw [mapBound_eq_substBounds]; exact h.substBounds _

/-- Bound-variable relabeling `mapBound` preserves `IsRelPi Φ β`. -/
theorem IsRelPi.mapBound {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}}
    {m n : ℕ} (f : Fin m → Fin n) {φ : L.BoundedFormulaω α m} (h : φ.IsRelPi Φ β) :
    (φ.mapBound f).IsRelPi Φ β := by rw [mapBound_eq_substBounds]; exact h.substBounds _

/-- Weakening bound-variable arity via `castLE` preserves `IsRelSigma Φ β`. -/
theorem IsRelSigma.castLE {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}}
    {m n : ℕ} (hmn : m ≤ n) {φ : L.BoundedFormulaω α m} (h : φ.IsRelSigma Φ β) :
    (φ.castLE hmn).IsRelSigma Φ β := by rw [castLE_def]; exact h.mapBound _

/-- Weakening bound-variable arity via `castLE` preserves `IsRelPi Φ β`. -/
theorem IsRelPi.castLE {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}}
    {m n : ℕ} (hmn : m ≤ n) {φ : L.BoundedFormulaω α m} (h : φ.IsRelPi Φ β) :
    (φ.castLE hmn).IsRelPi Φ β := by rw [castLE_def]; exact h.mapBound _

/-- **Relativized De Morgan negation duality (universe-polymorphic).** Every $\Pi_\beta(\Phi)$
formula admits a $\Sigma_\beta(\Phi)$ negation up to realization in every structure in universe
$w$, constructed uniformly from the syntax. -/
theorem IsRelPi.exists_isRelSigma_realize_not_iff
    {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} (h : φ.IsRelPi Φ β) :
    ∃ ψ : L.BoundedFormulaω α n, ψ.IsRelSigma Φ β ∧
      ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs := by
  induction h with
  | @negSigma _ _ φ₀ hφ =>
    exact ⟨φ₀, hφ, fun _ _ _ _ ↦ by simp only [realize_not, Classical.not_not]⟩
  | bot hβ =>
    exact ⟨⊤, .top hβ, fun _ _ _ _ ↦ by simp only [realize_top, realize_bot, not_false_eq_true]⟩
  | top hβ =>
    exact ⟨⊥, .bot hβ, fun _ _ _ _ ↦ by simp only [realize_bot, realize_top, not_true_eq_false]⟩
  | @impLower _ _ hγ hγβ _ φ₀ ψ₀ hφ hψ =>
    exact ⟨φ₀ ⊓ ψ₀.not, .inf (.mono hγβ.le hφ) (.neg hγ hγβ hψ), fun _ _ _ _ ↦ by
      simp only [realize_inf, realize_not, realize_imp, Classical.not_imp]⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁; obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂
    exact ⟨ψ₁ ⊔ ψ₂, .sup hψ₁ hψ₂, fun M _ v xs ↦ by
      rw [realize_sup, realize_inf, not_and_or, heq₁ M v xs, heq₂ M v xs]⟩
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁; obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂
    exact ⟨ψ₁ ⊓ ψ₂, .inf hψ₁ hψ₂, fun M _ v xs ↦ by
      rw [realize_inf, realize_sup, not_or, heq₁ M v xs, heq₂ M v xs]⟩
  | iInf hβ _ ih =>
    choose ψs hψs heqs using ih; refine ⟨.iSup ψs, .iSup hβ hψs, fun M _ v xs ↦ ?_⟩
    rw [realize_iSup, realize_iInf, not_forall]; exact exists_congr fun i ↦ heqs i M v xs
  | all _ ih =>
    obtain ⟨ψ, hψ, heq⟩ := ih; refine ⟨ψ.ex, .ex hψ, fun M _ v xs ↦ ?_⟩
    rw [realize_ex, realize_all, not_forall]; exact exists_congr fun y ↦ heq M v (Fin.snoc xs y)
  | mono hγβ _ ih => obtain ⟨ψ, hψ, heq⟩ := ih; exact ⟨ψ, .mono hγβ hψ, heq⟩

/-- Every $\Pi_\beta(\Phi)$ formula is `EquivTo` across universe $w$ the negation of a
$\Sigma_\beta(\Phi)$ formula. -/
theorem IsRelPi.exists_isRelSigma_not_equivTo
    {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} (h : φ.IsRelPi Φ β) :
    ∃ ψ : L.BoundedFormulaω α n, ψ.IsRelSigma Φ β ∧ EquivTo.{u, v, 0, u', w} φ ψ.not := by
  obtain ⟨ψ, hψ, heq⟩ := IsRelPi.exists_isRelSigma_realize_not_iff.{u, v, u', w} h
  exact ⟨ψ, hψ, fun M _ v xs ↦ by rw [realize_not, heq M v xs, Classical.not_not]⟩

/-- Non-vacuity and separation witness for `IsRelSigma`: $\neg(x_0 = x_1)$ belongs to
$\Sigma_1(\{(2, \neg(x_0 = x_1))\})$ yet does not belong to $\Sigma_1(\emptyset)$. -/
theorem isRelSigma_singleton_and_not_empty_not_equal :
    ((equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormulaω α 2).not).IsRelSigma
      {⟨2, (equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormulaω Empty 2).not⟩} 1 ∧
    ¬ ((equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormulaω α 2).not).IsRelSigma ∅ 1 := by
  refine ⟨?_, by rw [isRelSigma_empty_iff, isSigma_one_iff]; exact not_isSigma1_not_equal⟩
  have hgen := IsRelSigma.memGenerator (L := L)
    (Φ := {⟨2, (equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormulaω Empty 2).not⟩})
    (α := α) (le_rfl : (1 : Ordinal.{0}) ≤ 1)
    (Set.mem_singleton _) (fun i : Fin 2 ↦ (Term.var (Sum.inr i) : L.Term (α ⊕ Fin 2)))
  simpa only [substBounds_var, TauCeti.BoundedFormulaInf.subst_not,
    TauCeti.BoundedFormulaInf.subst_equal, Term.subst, Sum.elim_inr, Function.comp_apply]
    using hgen

end RelativizedHierarchy
end BoundedFormulaInf

/-! ### 3. Canonical model bijection and Morleyization complexity reduction -/

section ModelEquiv
variable {L : Language.{u, v}}

/-- **Canonical Model Bijection for Morleyization.** On any carrier `M : Type w`, canonical
expansion `morleyExpansion Φ M` and language reduct `(lhomMorleyize Φ).reduct M` form an explicit
mutually inverse equivalence between `L`-structures on `M` modeling `T` and `(morleyize L Φ)`-
structures on `M` modeling `(lhomMorleyize Φ).onTheoryω T ∪ definingTheory Φ`. -/
@[expose]
def morleyModelEquiv (Φ : Set (Σ n, L.BoundedFormulaω Empty n)) (T : L.Theoryω) (M : Type w) :
    {S : L.Structure M // @Theoryω.Model L T M S} ≃
      {S' : (morleyize L Φ).Structure M //
        @Theoryω.Model (morleyize L Φ)
          ((lhomMorleyize Φ).onTheoryω T ∪ definingTheory Φ) M S'} where
  toFun := fun ⟨S, hS⟩ ↦
    let _ : L.Structure M := S; let _ : (morleyize L Φ).Structure M := morleyExpansion Φ M
    ⟨morleyExpansion Φ M,
      Theoryω.model_union_iff.2 ⟨((lhomMorleyize Φ).onTheoryω_model T).2 hS, definingTheory_model⟩⟩
  invFun := fun ⟨S', hS'⟩ ↦
    let _ : (morleyize L Φ).Structure M := S'; let _ : L.Structure M := (lhomMorleyize Φ).reduct M
    ⟨(lhomMorleyize Φ).reduct M,
      ((lhomMorleyize Φ).onTheoryω_model T).1 (Theoryω.model_union_iff.1 hS').1⟩
  left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (@reduct_morleyExpansion L Φ M S)
  right_inv := fun ⟨S', hS'⟩ ↦ by
    let _ : (morleyize L Φ).Structure M := S'; let _ : L.Structure M := (lhomMorleyize Φ).reduct M
    exact Subtype.ext
      (eq_morleyExpansion_of_model_definingTheory S' (Theoryω.model_union_iff.1 hS').2).symm

/-- The underlying structure of `morleyModelEquiv Φ T M S` is the canonical Morley expansion
`morleyExpansion Φ M`. -/
@[simp, grind =]
theorem coe_morleyModelEquiv_apply (Φ : Set (Σ n, L.BoundedFormulaω Empty n))
    (T : L.Theoryω) (M : Type w) (S : {S : L.Structure M // @Theoryω.Model L T M S}) :
    (morleyModelEquiv Φ T M S).1 = @morleyExpansion L Φ M S.1 := rfl

/-- The underlying structure of `(morleyModelEquiv Φ T M).symm S'` is the language reduct along
`lhomMorleyize Φ`. -/
@[simp, grind =]
theorem coe_morleyModelEquiv_symm_apply (Φ : Set (Σ n, L.BoundedFormulaω Empty n))
    (T : L.Theoryω) (M : Type w)
    (S' : {S' : (morleyize L Φ).Structure M //
      @Theoryω.Model (morleyize L Φ) ((lhomMorleyize Φ).onTheoryω T ∪ definingTheory Φ) M S'}) :
    ((morleyModelEquiv Φ T M).symm S').1 =
      @LHom.reduct L (morleyize L Φ) (lhomMorleyize Φ) M S'.1 := rfl

end ModelEquiv

namespace BoundedFormulaInf
section ComplexityReduction
variable {L : Language.{u, v}} {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {α : Type u'} {n : ℕ}

/-- Syntactic back-translation `unMorleyize` commutes with binary conjunction `⊓`. -/
@[simp, grind =]
theorem unMorleyize_inf (φ ψ : (morleyize L Φ).BoundedFormulaω α n) :
    (φ ⊓ ψ).unMorleyize = φ.unMorleyize ⊓ ψ.unMorleyize := by
  rw [inf_def, inf_def, unMorleyize_not, unMorleyize_imp, unMorleyize_not]

/-- Syntactic back-translation `unMorleyize` commutes with binary disjunction `⊔`. -/
@[simp, grind =]
theorem unMorleyize_sup (φ ψ : (morleyize L Φ).BoundedFormulaω α n) :
    (φ ⊔ ψ).unMorleyize = φ.unMorleyize ⊔ ψ.unMorleyize := by
  rw [sup_def, sup_def, unMorleyize_imp, unMorleyize_not]

/-- Every formula of `morleyize L Φ` agrees with the $\mathcal{L}_\Phi$-lift of its syntactic
back-translation `unMorleyize` in every model of `definingTheory Φ` in any universe $w$. -/
theorem realize_iff_onBoundedFormulaInf_unMorleyize_of_model_definingTheory
    {M : Type w} [S' : (morleyize L Φ).Structure M] (hM : (definingTheory Φ).Model M)
    (ψ : (morleyize L Φ).BoundedFormulaω α n) (v : α → M) (xs : Fin n → M) :
    ψ.Realize v xs ↔ ((lhomMorleyize Φ).onBoundedFormulaInf ψ.unMorleyize).Realize v xs := by
  let S : L.Structure M := (lhomMorleyize Φ).reduct M
  have hexp := LHom.isExpansionOn_reduct (lhomMorleyize Φ) M
  have hS' : S' = @morleyExpansion L Φ M S :=
    @eq_morleyExpansion_of_model_definingTheory L Φ M S S' hexp hM
  have h₁ := @LHom.realize_onBoundedFormulaInf L (morleyize L Φ) ℕ α (lhomMorleyize Φ) M S S' hexp
    n ψ.unMorleyize v xs
  have h₂ := @BoundedFormulaInf.realize_unMorleyize L Φ α n M S ψ v xs
  exact (iff_of_eq (congrArg
    (fun inst ↦ @BoundedFormulaInf.Realize (morleyize L Φ) ℕ α M inst n ψ v xs) hS')).trans
    (h₂.symm.trans h₁.symm)

/-- Every formula `ψ` of `morleyize L Φ` is semantically equivalent modulo `definingTheory Φ`
across all models in universe $w$ to `(lhomMorleyize Φ).onBoundedFormulaInf ψ.unMorleyize`. -/
theorem equivModTheory_definingTheory_unMorleyize
    (ψ : (morleyize L Φ).BoundedFormulaω α n) :
    EquivModTheory.{u, max u v, 0, u', w} (definingTheory Φ) ψ
      ((lhomMorleyize Φ).onBoundedFormulaInf ψ.unMorleyize) := by
  rw [equivModTheory_theoryω_iff]; intro M _ hM v xs
  exact realize_iff_onBoundedFormulaInf_unMorleyize_of_model_definingTheory hM ψ v xs

/-- **Back-translation of bare $\Sigma_\beta$ formulas.** Every bare $\Sigma_\beta$ formula of
`morleyize L Φ` back-translates via `unMorleyize` to a relativized $\Sigma_\beta(\Phi)$ formula of
`L`. -/
theorem IsSigma.unMorleyize_isRelSigma {β : Ordinal.{0}}
    {ψ : (morleyize L Φ).BoundedFormulaω α n} (h : ψ.IsSigma β) :
    ψ.unMorleyize.IsRelSigma Φ β := by
  induction h with
  | bot hβ => rw [unMorleyize_bot]; exact .bot hβ | top hβ => rw [unMorleyize_top]; exact .top hβ
  | equal hβ => rw [unMorleyize_equal]; exact .equal hβ _ _
  | rel hβ R _ =>
    rcases R with R | ⟨θ, hθ⟩
    · rw [unMorleyize_rel_inl]; exact .rel hβ R _
    · rw [unMorleyize_rel_morleyRel hθ]; exact .memGenerator hβ hθ _
  | neg hγ hγβ _ ih => rw [unMorleyize_not]; exact .neg hγ hγβ ih
  | inf _ _ ih₁ ih₂ => rw [unMorleyize_inf]; exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => rw [unMorleyize_sup]; exact .sup ih₁ ih₂
  | iSup hβ _ ih => rw [unMorleyize_iSup]; exact .iSup hβ ih
  | ex _ ih => rw [unMorleyize_ex]; exact .ex ih | mono hγβ _ ih => exact .mono hγβ ih

/-- **Back-translation of bare $\Pi_\beta$ formulas.** Every bare $\Pi_\beta$ formula of
`morleyize L Φ` back-translates via `unMorleyize` to a relativized $\Pi_\beta(\Phi)$ formula of
`L`. -/
theorem IsPi.unMorleyize_isRelPi {β : Ordinal.{0}}
    {ψ : (morleyize L Φ).BoundedFormulaω α n} (h : ψ.IsPi β) :
    ψ.unMorleyize.IsRelPi Φ β := by
  induction h with
  | negSigma hψ => rw [unMorleyize_not]; exact .negSigma hψ.unMorleyize_isRelSigma
  | bot hβ => rw [unMorleyize_bot]; exact .bot hβ | top hβ => rw [unMorleyize_top]; exact .top hβ
  | impLower hγ hγβ h₁ h₂ =>
    rw [unMorleyize_imp]; exact .impLower hγ hγβ h₁.unMorleyize_isRelSigma h₂.unMorleyize_isRelSigma
  | inf _ _ ih₁ ih₂ => rw [unMorleyize_inf]; exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => rw [unMorleyize_sup]; exact .sup ih₁ ih₂
  | iInf hβ _ ih => rw [unMorleyize_iInf]; exact .iInf hβ ih
  | all _ ih => rw [unMorleyize_all]; exact .all ih | mono hγβ _ ih => exact .mono hγβ ih

private theorem exists_isSigma_unMorleyize_eq_aux {β : Ordinal.{0}}
    {φ : L.BoundedFormulaω α n} (h : φ.IsRelSigma Φ β) :
    ∃ ψ : (morleyize L Φ).BoundedFormulaω α n, ψ.IsSigma β ∧ ψ.unMorleyize = φ := by
  induction h with
  | bot hβ => exact ⟨⊥, .bot hβ, unMorleyize_bot⟩ | top hβ => exact ⟨⊤, .top hβ, unMorleyize_top⟩
  | equal hβ t₁ t₂ =>
    exact ⟨.equal ((lhomMorleyize Φ).onTerm t₁) ((lhomMorleyize Φ).onTerm t₂), .equal hβ _ _,
      by simp only [unMorleyize_equal, Term.unMorleyize_onTerm]⟩
  | rel hβ R ts =>
    exact ⟨.rel (Sum.inl R) (fun i ↦ (lhomMorleyize Φ).onTerm (ts i)), .rel hβ _ _,
      by simp only [unMorleyize_rel_inl, Term.unMorleyize_onTerm]⟩
  | memGenerator hβ hθ ts =>
    exact ⟨.rel (morleyRel _ hθ) (fun i ↦ (lhomMorleyize Φ).onTerm (ts i)), .rel hβ _ _,
      by simp only [unMorleyize_rel_morleyRel hθ, Term.unMorleyize_onTerm]⟩
  | neg hγ hγβ _ ih => obtain ⟨ψ, hψ, rfl⟩ := ih; exact ⟨ψ.not, .neg hγ hγβ hψ, unMorleyize_not ψ⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, rfl⟩ := ih₁; obtain ⟨ψ₂, hψ₂, rfl⟩ := ih₂
    exact ⟨ψ₁ ⊓ ψ₂, .inf hψ₁ hψ₂, unMorleyize_inf ψ₁ ψ₂⟩
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, rfl⟩ := ih₁; obtain ⟨ψ₂, hψ₂, rfl⟩ := ih₂
    exact ⟨ψ₁ ⊔ ψ₂, .sup hψ₁ hψ₂, unMorleyize_sup ψ₁ ψ₂⟩
  | iSup hβ _ ih =>
    choose ψs hψs heqs using ih
    exact ⟨.iSup ψs, .iSup hβ hψs, by simp only [unMorleyize_iSup, heqs]⟩
  | ex _ ih => obtain ⟨ψ, hψ, rfl⟩ := ih; exact ⟨ψ.ex, .ex hψ, unMorleyize_ex ψ⟩
  | mono hγβ _ ih => obtain ⟨ψ, hψ, heq⟩ := ih; exact ⟨ψ, .mono hγβ hψ, heq⟩

private theorem exists_isPi_unMorleyize_eq_aux {β : Ordinal.{0}}
    {φ : L.BoundedFormulaω α n} (h : φ.IsRelPi Φ β) :
    ∃ ψ : (morleyize L Φ).BoundedFormulaω α n, ψ.IsPi β ∧ ψ.unMorleyize = φ := by
  induction h with
  | negSigma hφ =>
    obtain ⟨ψ, hψ, rfl⟩ := exists_isSigma_unMorleyize_eq_aux hφ
    exact ⟨ψ.not, .negSigma hψ, unMorleyize_not ψ⟩
  | bot hβ => exact ⟨⊥, .bot hβ, unMorleyize_bot⟩ | top hβ => exact ⟨⊤, .top hβ, unMorleyize_top⟩
  | impLower hγ hγβ h₁ h₂ =>
    obtain ⟨ψ₁, hψ₁, rfl⟩ := exists_isSigma_unMorleyize_eq_aux h₁
    obtain ⟨ψ₂, hψ₂, rfl⟩ := exists_isSigma_unMorleyize_eq_aux h₂
    exact ⟨ψ₁.imp ψ₂, .impLower hγ hγβ hψ₁ hψ₂, unMorleyize_imp ψ₁ ψ₂⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, rfl⟩ := ih₁; obtain ⟨ψ₂, hψ₂, rfl⟩ := ih₂
    exact ⟨ψ₁ ⊓ ψ₂, .inf hψ₁ hψ₂, unMorleyize_inf ψ₁ ψ₂⟩
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, rfl⟩ := ih₁; obtain ⟨ψ₂, hψ₂, rfl⟩ := ih₂
    exact ⟨ψ₁ ⊔ ψ₂, .sup hψ₁ hψ₂, unMorleyize_sup ψ₁ ψ₂⟩
  | iInf hβ _ ih =>
    choose ψs hψs heqs using ih
    exact ⟨.iInf ψs, .iInf hβ hψs, by simp only [unMorleyize_iInf, heqs]⟩
  | all _ ih => obtain ⟨ψ, hψ, rfl⟩ := ih; exact ⟨ψ.all, .all hψ, unMorleyize_all ψ⟩
  | mono hγβ _ ih => obtain ⟨ψ, hψ, heq⟩ := ih; exact ⟨ψ, .mono hγβ hψ, heq⟩

/-- **Morleyization Complexity Reduction ($\Sigma_\beta$ case).** Every relativized
$\Sigma_\beta(\Phi)$ formula $\varphi$ of `L` lifts to a bare $\Sigma_\beta$ formula $\psi$ of
`morleyize L Φ` whose syntactic back-translation equals $\varphi$, agreeing with $\varphi$ in
every canonical expansion `morleyExpansion Φ M` and semantically equivalent modulo
`definingTheory Φ` across universe $w$ to `(lhomMorleyize Φ).onBoundedFormulaInf φ`. -/
theorem IsRelSigma.exists_isSigma_unMorleyize_eq {β : Ordinal.{0}}
    {φ : L.BoundedFormulaω α n} (h : φ.IsRelSigma Φ β) :
    ∃ ψ : (morleyize L Φ).BoundedFormulaω α n,
      ψ.IsSigma β ∧ ψ.unMorleyize = φ ∧
      (∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
        (let _ := morleyExpansion Φ M; ψ.Realize v xs) ↔ φ.Realize v xs) ∧
      EquivModTheory.{u, max u v, 0, u', w} (definingTheory Φ) ψ
        ((lhomMorleyize Φ).onBoundedFormulaInf φ) := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_isSigma_unMorleyize_eq_aux h
  exact ⟨ψ, hψ, rfl, fun M _ v xs ↦ (realize_unMorleyize ψ v xs).symm,
    equivModTheory_definingTheory_unMorleyize ψ⟩

/-- **Morleyization Complexity Reduction ($\Pi_\beta$ case).** Every relativized $\Pi_\beta(\Phi)$
formula $\varphi$ of `L` lifts to a bare $\Pi_\beta$ formula $\psi$ of `morleyize L Φ` whose
syntactic back-translation equals $\varphi$, agreeing with $\varphi$ in every canonical expansion
`morleyExpansion Φ M` and semantically equivalent modulo `definingTheory Φ` across universe $w$ to
`(lhomMorleyize Φ).onBoundedFormulaInf φ`. -/
theorem IsRelPi.exists_isPi_unMorleyize_eq {β : Ordinal.{0}}
    {φ : L.BoundedFormulaω α n} (h : φ.IsRelPi Φ β) :
    ∃ ψ : (morleyize L Φ).BoundedFormulaω α n,
      ψ.IsPi β ∧ ψ.unMorleyize = φ ∧
      (∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
        (let _ := morleyExpansion Φ M; ψ.Realize v xs) ↔ φ.Realize v xs) ∧
      EquivModTheory.{u, max u v, 0, u', w} (definingTheory Φ) ψ
        ((lhomMorleyize Φ).onBoundedFormulaInf φ) := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_isPi_unMorleyize_eq_aux h
  exact ⟨ψ, hψ, rfl, fun M _ v xs ↦ (realize_unMorleyize ψ v xs).symm,
    equivModTheory_definingTheory_unMorleyize ψ⟩

/-- Exact syntactic characterization of $\Sigma_\beta(\Phi)$ as back-translations of bare
$\Sigma_\beta$ formulas of `morleyize L Φ`. -/
theorem isRelSigma_iff_exists_isSigma_unMorleyize_eq {β : Ordinal.{0}}
    {φ : L.BoundedFormulaω α n} :
    φ.IsRelSigma Φ β ↔
      ∃ ψ : (morleyize L Φ).BoundedFormulaω α n, ψ.IsSigma β ∧ ψ.unMorleyize = φ :=
  ⟨exists_isSigma_unMorleyize_eq_aux, fun ⟨_, hψ, heq⟩ ↦ heq ▸ hψ.unMorleyize_isRelSigma⟩

/-- Exact syntactic characterization of $\Pi_\beta(\Phi)$ as back-translations of bare $\Pi_\beta$
formulas of `morleyize L Φ`. -/
theorem isRelPi_iff_exists_isPi_unMorleyize_eq {β : Ordinal.{0}}
    {φ : L.BoundedFormulaω α n} :
    φ.IsRelPi Φ β ↔
      ∃ ψ : (morleyize L Φ).BoundedFormulaω α n, ψ.IsPi β ∧ ψ.unMorleyize = φ :=
  ⟨exists_isPi_unMorleyize_eq_aux, fun ⟨_, hψ, heq⟩ ↦ heq ▸ hψ.unMorleyize_isRelPi⟩

end ComplexityReduction
end BoundedFormulaInf
end FirstOrder.Language
