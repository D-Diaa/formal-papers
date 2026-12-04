module

public import PaperLib.Logic.AlgebraicLogic.TermFilters
public import PaperLib.Logic.AlgebraicLogic.RingCounterexample
public import Mathlib.ModelTheory.Fraisse

import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.ModelTheory.Term.Substitution

/-!
# Algebraic Logic Bridge Theorems for Craig and Maehara Interpolation

This module proves the Blok–Pigozzi / Czelakowski / Maksimova–Font bridge theorems connecting
syntactic interpolation properties of an algebraizable sentential logic `S` with algebraic
amalgamation and relative congruence extension properties of its equivalent algebraic semantics
`K`, together with the commutative-ring counterexample separating Craig interpolation from
amalgamation (all proved under standard Lean axioms):

- `FirstOrder.Language.HasCraigInterpolation`, `HasFinitaryCraigInterpolation`,
  `HasMaeharaInterpolation`, `HasFinitaryMaeharaInterpolation`, `HasStrongAmalgamation`,
  `HasRelativeCEP`: Craig and Maehara interpolation, strong amalgamation (strengthening
  `FirstOrder.Language.Amalgamation`), and relative congruence extension (`RCEP`), with basic
  implications.
- `FirstOrder.Language.Term.exists_relabel_subtype_val_of_varFinset_subset`: factoring a term
  with variables in `Y : Set α` through `L.Term Y`.
- `HasAlgebraizingPair.hasCraigInterpolation_of_amalgamation`,
  `IsEquivAlgSemantics.hasCraigInterpolation_of_amalgamation`, and finitary variants:
  `AP → Craig`.
- `HasAlgebraizingPair.hasMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP`,
  `IsEquivAlgSemantics.hasMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP`,
  and finitary variants: `AP + RCEP → Maehara`.
- `HasAlgebraizingPair.conGenSetEquivAlg_rel_iff_exists_eqConseq`,
  `HasAlgebraizingPair.conGen_rel_iff_exists_eqConseq`,
  `HasAlgebraizingPair.hasRelativeCEP_of_hasMaeharaInterpolation`,
  `HasAlgebraizingPair.amalgamation_of_hasMaeharaInterpolation`, and
  `IsEquivAlgSemantics.hasMaeharaInterpolation_iff_amalgamation_and_hasRelativeCEP`:
  relative congruence compactness and the full equivalence `Maehara ↔ AP ∧ RCEP`.
- `commRingLogic_hasFinitaryCraigInterpolation`, `not_amalgamation_commRingClass`,
  `not_hasMaeharaInterpolation_commRingLogic`,
  `exists_isEquivAlgSemantics_craig_not_amalgamation`: commutative-ring separation of Craig
  interpolation from amalgamation and Maehara interpolation.
-/

public section

universe u v w w'

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### 1. Interpolation, Amalgamation, and Relative Congruence Extension Predicates -/

section Predicates

variable {L : Language.{u, v}}

/-- Craig interpolation property (without side premises) for a sentential logic `S`. -/
@[expose] def HasCraigInterpolation (S : SententialLogic L) : Prop :=
  ∀ (X₁ X₂ : Set ℕ) (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ),
    (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails Γ φ →
    ∃ P : Set (L.Term ℕ),
      (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧ S.EntailsSet Γ P ∧ S.entails P φ

/-- Definitional unfolding of `HasCraigInterpolation`. -/
theorem hasCraigInterpolation_def (S : SententialLogic L) :
    HasCraigInterpolation S = ∀ (X₁ X₂ : Set ℕ) (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ),
      (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails Γ φ →
      ∃ P : Set (L.Term ℕ),
        (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧ S.EntailsSet Γ P ∧ S.entails P φ := rfl

@[simp] theorem hasCraigInterpolation_iff {S : SententialLogic L} :
    HasCraigInterpolation S ↔ ∀ (X₁ X₂ : Set ℕ) (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ),
      (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails Γ φ →
      ∃ P : Set (L.Term ℕ), (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧
        S.EntailsSet Γ P ∧ S.entails P φ := Iff.rfl

/-- Finitary Craig interpolation property for `S`: the interpolant `P` can be chosen finite. -/
@[expose] def HasFinitaryCraigInterpolation (S : SententialLogic L) : Prop :=
  ∀ (X₁ X₂ : Set ℕ) (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ),
    (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails Γ φ →
    ∃ P : Set (L.Term ℕ), P.Finite ∧
      (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧ S.EntailsSet Γ P ∧ S.entails P φ

/-- Definitional unfolding of `HasFinitaryCraigInterpolation`. -/
theorem hasFinitaryCraigInterpolation_def (S : SententialLogic L) :
    HasFinitaryCraigInterpolation S = ∀ (X₁ X₂ : Set ℕ) (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ),
      (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails Γ φ →
      ∃ P : Set (L.Term ℕ), P.Finite ∧
        (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧ S.EntailsSet Γ P ∧ S.entails P φ := rfl

@[simp] theorem hasFinitaryCraigInterpolation_iff {S : SententialLogic L} :
    HasFinitaryCraigInterpolation S ↔ ∀ (X₁ X₂ : Set ℕ) (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ),
      (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails Γ φ →
      ∃ P : Set (L.Term ℕ), P.Finite ∧ (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧
        S.EntailsSet Γ P ∧ S.entails P φ := Iff.rfl

/-- Finitary Craig interpolation implies Craig interpolation. -/
theorem HasFinitaryCraigInterpolation.hasCraigInterpolation {S : SententialLogic L}
    (h : HasFinitaryCraigInterpolation S) : HasCraigInterpolation S :=
  fun X₁ X₂ Γ φ hΓ hφ hent ↦
    let ⟨P, _, hPvar, hΓP, hPφ⟩ := h X₁ X₂ Γ φ hΓ hφ hent; ⟨P, hPvar, hΓP, hPφ⟩

/-- For a finitary sentential logic `S`, Craig interpolation implies finitary Craig
interpolation. -/
theorem SententialLogic.IsFinitary.hasFinitaryCraigInterpolation_of_hasCraigInterpolation
    {S : SententialLogic L} (hfin : S.IsFinitary) (hcraig : HasCraigInterpolation S) :
    HasFinitaryCraigInterpolation S := by
  intro X₁ X₂ Γ φ hΓ hφ hent
  rcases hcraig X₁ X₂ Γ φ hΓ hφ hent with ⟨P, hPvar, hΓP, hPφ⟩
  rcases hfin hPφ with ⟨P₀, hP₀sub, hP₀φ⟩
  exact ⟨(P₀ : Set (L.Term ℕ)), P₀.finite_toSet,
    fun π hπ ↦ hPvar π (hP₀sub hπ), hΓP.mono_right hP₀sub, hP₀φ⟩

/-- Maehara (deductive) interpolation property with side premises `Ψ` for `S`. -/
@[expose] def HasMaeharaInterpolation (S : SententialLogic L) : Prop :=
  ∀ (X₁ X₂ : Set ℕ) (Γ Ψ : Set (L.Term ℕ)) (φ : L.Term ℕ),
    (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (∀ σ ∈ Ψ, (σ.varFinset : Set ℕ) ⊆ X₂) →
    (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails (Γ ∪ Ψ) φ →
    ∃ P : Set (L.Term ℕ),
      (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧ S.EntailsSet Γ P ∧ S.entails (P ∪ Ψ) φ

/-- Definitional unfolding of `HasMaeharaInterpolation`. -/
theorem hasMaeharaInterpolation_def (S : SententialLogic L) :
    HasMaeharaInterpolation S = ∀ (X₁ X₂ : Set ℕ) (Γ Ψ : Set (L.Term ℕ)) (φ : L.Term ℕ),
      (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (∀ σ ∈ Ψ, (σ.varFinset : Set ℕ) ⊆ X₂) →
      (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails (Γ ∪ Ψ) φ →
      ∃ P : Set (L.Term ℕ), (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧
        S.EntailsSet Γ P ∧ S.entails (P ∪ Ψ) φ := rfl

@[simp] theorem hasMaeharaInterpolation_iff {S : SententialLogic L} :
    HasMaeharaInterpolation S ↔ ∀ (X₁ X₂ : Set ℕ) (Γ Ψ : Set (L.Term ℕ)) (φ : L.Term ℕ),
      (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (∀ σ ∈ Ψ, (σ.varFinset : Set ℕ) ⊆ X₂) →
      (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails (Γ ∪ Ψ) φ →
      ∃ P : Set (L.Term ℕ), (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧
        S.EntailsSet Γ P ∧ S.entails (P ∪ Ψ) φ := Iff.rfl

/-- Maehara interpolation implies Craig interpolation (taking empty side premises). -/
theorem HasMaeharaInterpolation.hasCraigInterpolation {S : SententialLogic L}
    (h : HasMaeharaInterpolation S) : HasCraigInterpolation S := by
  intro X₁ X₂ Γ φ hΓ hφ hent
  rcases h X₁ X₂ Γ ∅ φ hΓ (fun _ hmem ↦ False.elim hmem) hφ (by simpa using hent) with
    ⟨P, hPvar, hΓP, hPφ⟩
  exact ⟨P, hPvar, hΓP, by simpa using hPφ⟩

/-- Finitary Maehara interpolation property for `S`: the interpolant `P` can be chosen finite. -/
@[expose] def HasFinitaryMaeharaInterpolation (S : SententialLogic L) : Prop :=
  ∀ (X₁ X₂ : Set ℕ) (Γ Ψ : Set (L.Term ℕ)) (φ : L.Term ℕ),
    (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (∀ σ ∈ Ψ, (σ.varFinset : Set ℕ) ⊆ X₂) →
    (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails (Γ ∪ Ψ) φ →
    ∃ P : Set (L.Term ℕ), P.Finite ∧
      (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧ S.EntailsSet Γ P ∧ S.entails (P ∪ Ψ) φ

/-- Definitional unfolding of `HasFinitaryMaeharaInterpolation`. -/
theorem hasFinitaryMaeharaInterpolation_def (S : SententialLogic L) :
    HasFinitaryMaeharaInterpolation S =
      ∀ (X₁ X₂ : Set ℕ) (Γ Ψ : Set (L.Term ℕ)) (φ : L.Term ℕ),
        (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (∀ σ ∈ Ψ, (σ.varFinset : Set ℕ) ⊆ X₂) →
        (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails (Γ ∪ Ψ) φ →
        ∃ P : Set (L.Term ℕ), P.Finite ∧ (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧
          S.EntailsSet Γ P ∧ S.entails (P ∪ Ψ) φ := rfl

@[simp] theorem hasFinitaryMaeharaInterpolation_iff {S : SententialLogic L} :
    HasFinitaryMaeharaInterpolation S ↔
      ∀ (X₁ X₂ : Set ℕ) (Γ Ψ : Set (L.Term ℕ)) (φ : L.Term ℕ),
        (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) → (∀ σ ∈ Ψ, (σ.varFinset : Set ℕ) ⊆ X₂) →
        (φ.varFinset : Set ℕ) ⊆ X₂ → S.entails (Γ ∪ Ψ) φ →
        ∃ P : Set (L.Term ℕ), P.Finite ∧ (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧
          S.EntailsSet Γ P ∧ S.entails (P ∪ Ψ) φ := Iff.rfl

/-- Finitary Maehara interpolation implies Maehara interpolation. -/
theorem HasFinitaryMaeharaInterpolation.hasMaeharaInterpolation {S : SententialLogic L}
    (h : HasFinitaryMaeharaInterpolation S) : HasMaeharaInterpolation S :=
  fun X₁ X₂ Γ Ψ φ hΓ hΨ hφ hent ↦
    let ⟨P, _, hPvar, hΓP, hPφ⟩ := h X₁ X₂ Γ Ψ φ hΓ hΨ hφ hent; ⟨P, hPvar, hΓP, hPφ⟩

/-- Finitary Maehara interpolation implies finitary Craig interpolation. -/
theorem HasFinitaryMaeharaInterpolation.hasFinitaryCraigInterpolation {S : SententialLogic L}
    (h : HasFinitaryMaeharaInterpolation S) : HasFinitaryCraigInterpolation S := by
  intro X₁ X₂ Γ φ hΓ hφ hent
  rcases h X₁ X₂ Γ ∅ φ hΓ (fun _ ↦ False.elim) hφ (by simpa using hent) with
    ⟨P, hPfin, hPvar, hΓP, hPφ⟩
  exact ⟨P, hPfin, hPvar, hΓP, by simpa using hPφ⟩

/-- For a finitary sentential logic `S`, Maehara interpolation implies finitary Maehara
interpolation. -/
theorem SententialLogic.IsFinitary.hasFinitaryMaeharaInterpolation_of_hasMaeharaInterpolation
    {S : SententialLogic L} (hfin : S.IsFinitary) (hmae : HasMaeharaInterpolation S) :
    HasFinitaryMaeharaInterpolation S := by
  classical
  intro X₁ X₂ Γ Ψ φ hΓ hΨ hφ hent
  rcases hmae X₁ X₂ Γ Ψ φ hΓ hΨ hφ hent with ⟨P, hPvar, hΓP, hPΨ⟩
  rcases hfin hPΨ with ⟨Δ₀, hΔ₀sub, hΔ₀φ⟩
  let P₀ : Finset (L.Term ℕ) := Δ₀.filter (· ∈ P)
  have hP₀sub : (P₀ : Set (L.Term ℕ)) ⊆ P := fun π hπ ↦ (Finset.mem_filter.mp hπ).2
  exact ⟨(P₀ : Set (L.Term ℕ)), P₀.finite_toSet, fun π hπ ↦ hPvar π (hP₀sub hπ),
    hΓP.mono_right hP₀sub, S.mono hΔ₀φ fun χ hχ ↦ (hΔ₀sub hχ).elim
      (fun hP ↦ Or.inl (Finset.mem_filter.mpr ⟨hχ, hP⟩)) Or.inr⟩

/-- Strong amalgamation property (`SAP`) for a class `K` of bundled `L`-structures. -/
@[expose] def HasStrongAmalgamation (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ (M N P : Bundled.{w} L.Structure) (MN : M ↪[L] N) (MP : M ↪[L] P),
    M ∈ K → N ∈ K → P ∈ K →
    ∃ (Q : Bundled.{w} L.Structure) (NQ : N ↪[L] Q) (PQ : P ↪[L] Q),
      Q ∈ K ∧ NQ.comp MN = PQ.comp MP ∧
      ∀ (a₁ : N) (a₂ : P), NQ a₁ = PQ a₂ → ∃ a₀ : M, MN a₀ = a₁ ∧ MP a₀ = a₂

/-- Definitional unfolding of `HasStrongAmalgamation`. -/
theorem hasStrongAmalgamation_def (K : Set (Bundled.{w} L.Structure)) :
    HasStrongAmalgamation K = ∀ (M N P : Bundled.{w} L.Structure)
      (MN : M ↪[L] N) (MP : M ↪[L] P), M ∈ K → N ∈ K → P ∈ K →
      ∃ (Q : Bundled.{w} L.Structure) (NQ : N ↪[L] Q) (PQ : P ↪[L] Q),
        Q ∈ K ∧ NQ.comp MN = PQ.comp MP ∧
        ∀ (a₁ : N) (a₂ : P), NQ a₁ = PQ a₂ → ∃ a₀ : M, MN a₀ = a₁ ∧ MP a₀ = a₂ := rfl

@[simp] theorem hasStrongAmalgamation_iff {K : Set (Bundled.{w} L.Structure)} :
    HasStrongAmalgamation K ↔ ∀ (M N P : Bundled.{w} L.Structure)
      (MN : M ↪[L] N) (MP : M ↪[L] P), M ∈ K → N ∈ K → P ∈ K →
      ∃ (Q : Bundled.{w} L.Structure) (NQ : N ↪[L] Q) (PQ : P ↪[L] Q),
        Q ∈ K ∧ NQ.comp MN = PQ.comp MP ∧
        ∀ (a₁ : N) (a₂ : P), NQ a₁ = PQ a₂ → ∃ a₀ : M, MN a₀ = a₁ ∧ MP a₀ = a₂ := Iff.rfl

/-- Strong amalgamation implies Mathlib's amalgamation property `Amalgamation`. -/
theorem HasStrongAmalgamation.amalgamation {K : Set (Bundled.{w} L.Structure)}
    (h : HasStrongAmalgamation K) : Amalgamation K :=
  fun M N P MN MP hM hN hP ↦
    let ⟨Q, NQ, PQ, hQ, hcomm, _⟩ := h M N P MN MP hM hN hP; ⟨Q, NQ, PQ, hQ, hcomm⟩

/-- Relative congruence extension property (`RCEP`) for a class `K` of bundled `L`-structures. -/
@[expose] def HasRelativeCEP (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ (A B : Bundled.{w} L.Structure), A ∈ K → B ∈ K →
    ∀ (f : A ↪[L] B) (θ : relCongruences K A),
      ∃ η : relCongruences K B, Congruence.comap f.toHom η.1 = θ.1

/-- Definitional unfolding of `HasRelativeCEP`. -/
theorem hasRelativeCEP_def (K : Set (Bundled.{w} L.Structure)) :
    HasRelativeCEP K = ∀ (A B : Bundled.{w} L.Structure), A ∈ K → B ∈ K →
      ∀ (f : A ↪[L] B) (θ : relCongruences K A),
        ∃ η : relCongruences K B, Congruence.comap f.toHom η.1 = θ.1 := rfl

@[simp] theorem hasRelativeCEP_iff {K : Set (Bundled.{w} L.Structure)} :
    HasRelativeCEP K ↔ ∀ (A B : Bundled.{w} L.Structure), A ∈ K → B ∈ K →
      ∀ (f : A ↪[L] B) (θ : relCongruences K A),
        ∃ η : relCongruences K B, Congruence.comap f.toHom η.1 = θ.1 := Iff.rfl

end Predicates

/-! ### 2. Term Relabelling Helper -/

section TermRelabelling

variable {L : Language.{u, v}}

private lemma varFinset_relabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : α → β) (t : L.Term α) : (t.relabel g).varFinset = t.varFinset.image g := by
  induction t with
  | var a => simp [Term.relabel]
  | func f ts ih =>
    ext b; simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, ih]
    exact ⟨fun ⟨i, a, ha, hb⟩ ↦ ⟨a, ⟨i, ha⟩, hb⟩, fun ⟨a, ⟨i, ha⟩, hb⟩ ↦ ⟨i, a, ha, hb⟩⟩

private lemma varFinset_relabel_subtype_val_subset {α : Type*} [DecidableEq α]
    {Y : Set α} (t : L.Term Y) : ((t.relabel Subtype.val).varFinset : Set α) ⊆ Y := by
  classical
  rw [varFinset_relabel]; rintro a ha
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨y, _, rfl⟩; exact y.2

private lemma realize_eq_of_varFinset {α M : Type*} [DecidableEq α] [L.Structure M]
    (t : L.Term α) {v₁ v₂ : α → M} (hv : ∀ a ∈ t.varFinset, v₁ a = v₂ a) :
    t.realize v₁ = t.realize v₂ := by
  induction t with
  | var a => exact hv a (by simp [Term.varFinset])
  | func f ts ih =>
    simp only [Term.realize_func]
    refine congrArg (Structure.funMap f) (funext fun i ↦ ih i fun a ha ↦ hv a ?_)
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, ha⟩

/-- Any term `t : L.Term α` whose occurring variables lie in `Y : Set α` factors through
`Term.relabel Subtype.val : L.Term Y → L.Term α`. -/
theorem Term.exists_relabel_subtype_val_of_varFinset_subset {α : Type*} [DecidableEq α]
    {Y : Set α} {t : L.Term α} (ht : (t.varFinset : Set α) ⊆ Y) :
    ∃ t' : L.Term Y, t'.relabel Subtype.val = t := by
  induction t with
  | var a => exact ⟨Term.var ⟨a, ht (by simp [Term.varFinset])⟩, rfl⟩
  | func f ts ih =>
    choose ts' hts' using fun i ↦ ih i fun a ha ↦ ht (by
      simp only [Term.varFinset, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ,
        Set.mem_iUnion]; exact ⟨i, trivial, ha⟩)
    exact ⟨Term.func f ts', by simp [Term.relabel, hts']⟩

end TermRelabelling

/-! ### 3. Amalgamation and Relative CEP Imply Interpolation -/

section AmalgamationToInterpolation

variable {L : Language.{u, v}}

private lemma phiCong_termFilter_ulift_mem {S : SententialLogic L}
    {K : Set (Bundled.{max u w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, max u w, max u w} K ⊆ K)
    {Y : Set ℕ} (Θ₀ : Set (L.Term Y)) :
    Bundled.of (c := L.Structure)
        (ULift.{w} (phiCong S Δ hpair.isCongruenceFormulas
          (DeductiveFilter.termFilter S Y Θ₀)).Quotient) ∈ K := by
  have hmem := hpair.phiCong_mem_equivAlgSemantics (DeductiveFilter.termFilter S Y Θ₀)
  exact hsub (equivAlgSemantics.mem_of_equiv hmem (Equiv.ulift L _).symm)

private noncomputable def termFilterRelabelEmbedding [L.IsAlgebraic]
    {Y₀ Y₁ : Set ℕ} (hinc : Y₀ ⊆ Y₁) {θ₀ : L.Congruence (L.Term Y₀)}
    {θ₁ : L.Congruence (L.Term Y₁)}
    (hcomap : Congruence.comap (Term.relabelHom (Set.inclusion hinc)) θ₁ = θ₀) :
    ULift.{w} θ₀.Quotient ↪[L] ULift.{w} θ₁.Quotient :=
  let jHom : θ₀.Quotient →[L] θ₁.Quotient :=
    θ₀.lift (θ₁.quotMk.comp (Term.relabelHom (Set.inclusion hinc))) fun x y hxy ↦ by
      rw [Congruence.ker_rel, Hom.comp_apply, Hom.comp_apply, θ₁.quotMk_eq_iff,
        ← Congruence.comap_rel (Term.relabelHom (Set.inclusion hinc)) θ₁, hcomap]
      exact hxy
  let hjInj : Function.Injective jHom := by
    rw [Congruence.injective_lift_iff]; ext x y
    rw [Congruence.ker_rel, Hom.comp_apply, Hom.comp_apply, θ₁.quotMk_eq_iff, ← hcomap]; rfl
  let fHom : ULift.{w} θ₀.Quotient →[L] ULift.{w} θ₁.Quotient :=
    ((Equiv.ulift L θ₁.Quotient).symm.toHom.comp jHom).comp
      (Equiv.ulift L θ₀.Quotient).toHom
  Embedding.ofInjective (f := fHom) fun _ _ hxy ↦
    (Equiv.ulift L θ₀.Quotient).injective
      (hjInj ((Equiv.ulift L θ₁.Quotient).symm.injective hxy))

private lemma termFilterRelabelEmbedding_up_quotMk [L.IsAlgebraic]
    {Y₀ Y₁ : Set ℕ} (hinc : Y₀ ⊆ Y₁) {θ₀ : L.Congruence (L.Term Y₀)}
    {θ₁ : L.Congruence (L.Term Y₁)}
    (hcomap : Congruence.comap (Term.relabelHom (Set.inclusion hinc)) θ₁ = θ₀)
    (t : L.Term Y₀) :
    termFilterRelabelEmbedding.{u, v, w} hinc hcomap (ULift.up (θ₀.quotMk t)) =
      ULift.up (θ₁.quotMk (t.relabel (Set.inclusion hinc))) := rfl

private lemma realize_relabel_amalgam {Y : Set ℕ} {Q D : Type*}
    [L.Structure Q] [L.Structure D] (h : ULift.{w} Q →[L] D) (qmk : L.Term Y →[L] Q)
    {v : ℕ → D} (hv : ∀ y : Y, v y.1 = h (ULift.up (qmk (Term.var y)))) (t : L.Term Y) :
    (t.relabel Subtype.val).realize v = h (ULift.up (qmk t)) :=
  Term.realize_relabel_eq_hom ((h.comp (Equiv.ulift L Q).symm.toHom).comp qmk) hv t

private lemma realize_subst_amalgam {Y : Set ℕ} {Q D : Type*}
    [L.Structure Q] [L.Structure D] (h : ULift.{w} Q →[L] D) (qmk : L.Term Y →[L] Q)
    {v : ℕ → D} (hv : ∀ y : Y, v y.1 = h (ULift.up (qmk (Term.var y))))
    (t : L.Term Y) (s : L.Term (Fin 1)) :
    (s.subst (fun _ ↦ t.relabel Subtype.val)).realize v =
      h (ULift.up (qmk (s.realize (fun _ ↦ t)))) := by
  let φ : L.Term Y →[L] D := (h.comp (Equiv.ulift L Q).symm.toHom).comp qmk
  rw [Term.realize_subst, (show (fun _ : Fin 1 ↦ (t.relabel Subtype.val).realize v) =
    φ ∘ (fun _ ↦ t) from funext fun _ ↦ realize_relabel_amalgam h qmk hv t),
    HomClass.realize_term φ]
  rfl

private lemma valuation_satisfies_applyEqTransSet_of_subset {S : SententialLogic L}
    {K : Set (Bundled.{max u w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hpair : HasAlgebraizingPair S K τ Δ) {Y : Set ℕ}
    {Θ : Set (L.Term Y)} {F : DeductiveFilter S (L.Term Y)} (hΘF : Θ ⊆ F)
    {D : Type*} [L.Structure D]
    (hhom : ULift.{w} (phiCong S Δ hpair.isCongruenceFormulas F).Quotient →[L] D)
    {v : ℕ → D}
    (hv : ∀ y : Y, v y.1 =
      hhom (ULift.up ((phiCong S Δ hpair.isCongruenceFormulas F).quotMk (Term.var y)))) :
    ∀ p ∈ applyEqTransSet τ (Term.relabel Subtype.val '' Θ),
      p.1.realize v = p.2.realize v := by
  intro p hp
  rcases mem_applyEqTransSet_iff.mp hp with ⟨_, ⟨γ', hγ', rfl⟩, hpγ⟩
  rcases mem_applyEqTrans_iff.mp hpγ with ⟨e, he, rfl⟩
  let θ := phiCong S Δ hpair.isCongruenceFormulas F
  have hγF : γ' ∈ hpair.psiFilter θ (hpair.phiCong_mem_equivAlgSemantics F) := by
    rw [hpair.psiFilter_phiCong F]; exact hΘF hγ'
  rw [substEq1_fst, substEq1_snd, realize_subst_amalgam hhom θ.quotMk hv γ' e.1,
    realize_subst_amalgam hhom θ.quotMk hv γ' e.2]
  exact congrArg (fun q ↦ hhom (ULift.up q))
    (θ.quotMk_eq_iff.mpr ((hpair.mem_psiFilter_iff.mp hγF) e he))

private lemma mem_termFilter_of_amalgam_satisfies {S : SententialLogic L}
    {K : Set (Bundled.{max u w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hpair : HasAlgebraizingPair S K τ Δ) {Y : Set ℕ}
    (Θ₀ : Set (L.Term Y)) {D : Type*} [L.Structure D]
    (hhom : ULift.{w} (phiCong S Δ hpair.isCongruenceFormulas
      (DeductiveFilter.termFilter S Y Θ₀)).Quotient →[L] D)
    (hinj : Function.Injective hhom) {v : ℕ → D}
    (hv : ∀ y : Y, v y.1 =
      hhom (ULift.up ((phiCong S Δ hpair.isCongruenceFormulas
        (DeductiveFilter.termFilter S Y Θ₀)).quotMk (Term.var y))))
    {φ' : L.Term Y}
    (hsat : ∀ p ∈ applyEqTrans τ (φ'.relabel Subtype.val), p.1.realize v = p.2.realize v) :
    S.entails (Term.relabel Subtype.val '' Θ₀) (φ'.relabel Subtype.val) := by
  let F := DeductiveFilter.termFilter S Y Θ₀
  let θ := phiCong S Δ hpair.isCongruenceFormulas F
  have hpsi : φ' ∈ hpair.psiFilter θ (hpair.phiCong_mem_equivAlgSemantics F) := by
    rw [hpair.mem_psiFilter_iff]; intro e he
    have heq := hsat (substEq1 e (φ'.relabel Subtype.val)) (mem_applyEqTrans_iff.mpr ⟨e, he, rfl⟩)
    rw [substEq1_fst, substEq1_snd, realize_subst_amalgam hhom θ.quotMk hv φ' e.1,
      realize_subst_amalgam hhom θ.quotMk hv φ' e.2] at heq
    exact θ.quotMk_eq_iff.mp (ULift.up.inj (hinj heq))
  rw [hpair.psiFilter_phiCong F] at hpsi
  exact (DeductiveFilter.mem_termFilter_iff).mp hpsi

private lemma relabel_preimage_image_eq {X : Set ℕ} {Γ : Set (L.Term ℕ)}
    (hΓ : ∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X) :
    Term.relabel (Subtype.val : X → ℕ) '' (Term.relabel Subtype.val ⁻¹' Γ) = Γ := by
  ext γ; refine ⟨by rintro ⟨γ', hγ', rfl⟩; exact hγ', fun hγ ↦ ?_⟩
  obtain ⟨γ', hγ'⟩ := Term.exists_relabel_subtype_val_of_varFinset_subset (hΓ γ hγ)
  exact ⟨γ', by simpa [hγ'] using hγ, hγ'⟩

private lemma amalgam_val_right_agree {X₁ X₂ : Set ℕ} [L.IsAlgebraic]
    (h₁ : X₁ ∩ X₂ ⊆ X₁) (h₂ : X₁ ∩ X₂ ⊆ X₂)
    {θ₀ : L.Congruence (L.Term (X₁ ∩ X₂ : Set ℕ))} {θ₁ : L.Congruence (L.Term X₁)}
    {θ₂ : L.Congruence (L.Term X₂)}
    (hcomap₁ : Congruence.comap (Term.relabelHom (Set.inclusion h₁)) θ₁ = θ₀)
    (hcomap₂ : Congruence.comap (Term.relabelHom (Set.inclusion h₂)) θ₂ = θ₀)
    {D : Type*} [L.Structure D]
    (g₁ : ULift.{w} θ₁.Quotient ↪[L] D) (g₂ : ULift.{w} θ₂.Quotient ↪[L] D)
    (hcomm : g₁.comp (termFilterRelabelEmbedding h₁ hcomap₁) =
      g₂.comp (termFilterRelabelEmbedding h₂ hcomap₂))
    (d₀ : D) (y : X₂) :
    (let _ := Classical.propDecidable;
      if hn₁ : y.1 ∈ X₁ then g₁ (ULift.up (θ₁.quotMk (Term.var ⟨y.1, hn₁⟩)))
      else if hn₂ : y.1 ∈ X₂ then g₂ (ULift.up (θ₂.quotMk (Term.var ⟨y.1, hn₂⟩)))
      else d₀) =
      g₂ (ULift.up (θ₂.quotMk (Term.var y))) := by
  classical
  by_cases hy₁ : y.1 ∈ X₁
  · simp only [hy₁, ↓reduceDIte]
    have hf₁ := termFilterRelabelEmbedding_up_quotMk.{u, v, w} h₁ hcomap₁
      (θ₀ := θ₀) (θ₁ := θ₁) (Term.var ⟨y.1, ⟨hy₁, y.2⟩⟩)
    have hf₂ := termFilterRelabelEmbedding_up_quotMk.{u, v, w} h₂ hcomap₂
      (θ₀ := θ₀) (θ₁ := θ₂) (Term.var ⟨y.1, ⟨hy₁, y.2⟩⟩)
    dsimp only [Term.relabel, Set.inclusion] at hf₁ hf₂; rw [← hf₁, ← hf₂]
    exact DFunLike.congr_fun hcomm (ULift.up (θ₀.quotMk (Term.var ⟨y.1, ⟨hy₁, y.2⟩⟩)))
  · simp [hy₁, y.2]

/-- **Amalgamation implies Craig interpolation (`AP → Craig`)**: if `S` has an algebraizing pair
`(τ, Δ)` over `K` closed under `equivAlgSemantics` and `K` has the amalgamation property, then `S`
has Craig interpolation. -/
theorem HasAlgebraizingPair.hasCraigInterpolation_of_amalgamation [L.IsAlgebraic]
    {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, max u w, max u w} K ⊆ K)
    (hAP : Amalgamation K) : HasCraigInterpolation S := by
  classical
  intro X₁ X₂ Γ φ hΓ hφ hent
  let h₁ : X₁ ∩ X₂ ⊆ X₁ := Set.inter_subset_left; let h₂ : X₁ ∩ X₂ ⊆ X₂ := Set.inter_subset_right
  let Θ₁ : Set (L.Term X₁) := Term.relabel Subtype.val ⁻¹' Γ
  have hΘ₁_img : Term.relabel Subtype.val '' Θ₁ = Γ := relabel_preimage_image_eq hΓ
  obtain ⟨φ', hφ'⟩ := Term.exists_relabel_subtype_val_of_varFinset_subset hφ
  let Γ₀ : Set (L.Term (X₁ ∩ X₂ : Set ℕ)) :=
    {χ | S.entails (Term.relabel Subtype.val '' Θ₁) (χ.relabel Subtype.val)}
  let hΔ := hpair.isCongruenceFormulas
  let θ₀ := phiCong S Δ hΔ (DeductiveFilter.termFilter S (X₁ ∩ X₂ : Set ℕ) Γ₀)
  let θ₁ := phiCong S Δ hΔ (DeductiveFilter.termFilter S X₁ Θ₁)
  let θ₂ := phiCong S Δ hΔ
    (DeductiveFilter.termFilter S X₂ (Term.relabel (Set.inclusion h₂) '' Γ₀))
  have hcomap₁ : Congruence.comap (Term.relabelHom (Set.inclusion h₁)) θ₁ = θ₀ := by
    rw [← phiCong_comap, DeductiveFilter.comap_relabelHom_termFilter_eq]
  have hcomap₂ : Congruence.comap (Term.relabelHom (Set.inclusion h₂)) θ₂ = θ₀ := by
    rw [← phiCong_comap, DeductiveFilter.comap_relabelHom_termFilter_image]
  rcases hAP (Bundled.of (c := L.Structure) (ULift.{w} θ₀.Quotient))
    (Bundled.of (c := L.Structure) (ULift.{w} θ₁.Quotient))
    (Bundled.of (c := L.Structure) (ULift.{w} θ₂.Quotient))
    (termFilterRelabelEmbedding h₁ hcomap₁) (termFilterRelabelEmbedding h₂ hcomap₂)
    (phiCong_termFilter_ulift_mem hpair hsub Γ₀) (phiCong_termFilter_ulift_mem hpair hsub Θ₁)
    (phiCong_termFilter_ulift_mem hpair hsub (Term.relabel (Set.inclusion h₂) '' Γ₀)) with
    ⟨D, g₁, g₂, hD, hcomm⟩
  let d₀ : D := g₂ (ULift.up (θ₂.quotMk φ'))
  let vD : ℕ → D := fun n ↦ if hn₁ : n ∈ X₁ then g₁ (ULift.up (θ₁.quotMk (Term.var ⟨n, hn₁⟩)))
    else if hn₂ : n ∈ X₂ then g₂ (ULift.up (θ₂.quotMk (Term.var ⟨n, hn₂⟩))) else d₀
  have hv₁ : ∀ y : X₁, vD y.1 = g₁ (ULift.up (θ₁.quotMk (Term.var y))) := fun y ↦ by
    simp [vD, y.2]
  have hv₂ : ∀ y : X₂, vD y.1 = g₂ (ULift.up (θ₂.quotMk (Term.var y))) := fun y ↦
    amalgam_val_right_agree h₁ h₂ hcomap₁ hcomap₂ g₁ g₂ hcomm d₀ y
  refine ⟨Term.relabel Subtype.val '' Γ₀,
    by rintro _ ⟨χ, _, rfl⟩; exact varFinset_relabel_subtype_val_subset χ,
    by rintro _ ⟨χ, hχ, rfl⟩; exact hΘ₁_img ▸ (hχ : S.entails (Term.relabel Subtype.val '' Θ₁) _),
    ?_⟩
  have hsatΓ : ∀ p ∈ applyEqTransSet τ Γ, p.1.realize vD = p.2.realize vD := by
    rw [← hΘ₁_img]
    exact valuation_satisfies_applyEqTransSet_of_subset hpair
      (DeductiveFilter.subset_termFilter S X₁ Θ₁) g₁.toHom hv₁
  have hsatφ : ∀ p ∈ applyEqTrans τ φ, p.1.realize vD = p.2.realize vD :=
    fun p hp ↦ ((hpair.alg1 Γ φ).mp hent) p hp D hD vD hsatΓ
  rw [← hφ'] at hsatφ
  have hentF₂ := mem_termFilter_of_amalgam_satisfies hpair
    (Term.relabel (Set.inclusion h₂) '' Γ₀) g₂.toHom g₂.injective hv₂ hsatφ
  have himg : Term.relabel Subtype.val '' (Term.relabel (Set.inclusion h₂) '' Γ₀) =
      Term.relabel Subtype.val '' Γ₀ := by
    rw [Set.image_image]; congr 1; funext χ; rw [Term.relabel_relabel]; rfl
  rwa [himg, hφ'] at hentF₂

/-- Finitary version of `AP → Craig` for finitary sentential logics. -/
theorem HasAlgebraizingPair.hasFinitaryCraigInterpolation_of_amalgamation [L.IsAlgebraic]
    {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hfin : S.IsFinitary) (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, max u w, max u w} K ⊆ K)
    (hAP : Amalgamation K) : HasFinitaryCraigInterpolation S :=
  hfin.hasFinitaryCraigInterpolation_of_hasCraigInterpolation
    (hpair.hasCraigInterpolation_of_amalgamation hsub hAP)

/-- **Amalgamation implies Craig interpolation** stated directly for the equivalent algebraic
semantics `K` of `S`. -/
theorem IsEquivAlgSemantics.hasCraigInterpolation_of_amalgamation [L.IsAlgebraic]
    {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    (hK : IsEquivAlgSemantics S K) (hAP : Amalgamation K) : HasCraigInterpolation S :=
  let ⟨_, _, hpair⟩ := hK.1
  hpair.hasCraigInterpolation_of_amalgamation hK.equivAlgSemantics_subset hAP

/-- Finitary version of `IsEquivAlgSemantics.hasCraigInterpolation_of_amalgamation`. -/
theorem IsEquivAlgSemantics.hasFinitaryCraigInterpolation_of_amalgamation [L.IsAlgebraic]
    {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    (hfin : S.IsFinitary) (hK : IsEquivAlgSemantics S K) (hAP : Amalgamation K) :
    HasFinitaryCraigInterpolation S :=
  hfin.hasFinitaryCraigInterpolation_of_hasCraigInterpolation
    (hK.hasCraigInterpolation_of_amalgamation hAP)

/-- **Amalgamation + RCEP imply Maehara interpolation (`AP + RCEP → Maehara`)**: if `S` has an
algebraizing pair `(τ, Δ)` over `K` closed under `equivAlgSemantics` and `K` satisfies both
`Amalgamation` and `HasRelativeCEP`, then `S` has Maehara interpolation. -/
theorem HasAlgebraizingPair.hasMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, max u w, max u w} K ⊆ K)
    (hAP : Amalgamation K) (hCEP : HasRelativeCEP K) :
    HasMaeharaInterpolation S := by
  classical
  intro X₁ X₂ Γ Ψ φ hΓ hΨ hφ hent
  let h₁ : X₁ ∩ X₂ ⊆ X₁ := Set.inter_subset_left; let h₂ : X₁ ∩ X₂ ⊆ X₂ := Set.inter_subset_right
  let Θ₁ : Set (L.Term X₁) := Term.relabel Subtype.val ⁻¹' Γ
  let Ψ' : Set (L.Term X₂) := Term.relabel Subtype.val ⁻¹' Ψ
  have hΘ₁_img : Term.relabel Subtype.val '' Θ₁ = Γ := relabel_preimage_image_eq hΓ
  have hΨ'_img : Term.relabel Subtype.val '' Ψ' = Ψ := relabel_preimage_image_eq hΨ
  obtain ⟨φ', hφ'⟩ := Term.exists_relabel_subtype_val_of_varFinset_subset hφ
  let Γ₀ : Set (L.Term (X₁ ∩ X₂ : Set ℕ)) :=
    {χ | S.entails (Term.relabel Subtype.val '' Θ₁) (χ.relabel Subtype.val)}
  let F₂' := DeductiveFilter.termFilter S X₂ (Term.relabel (Set.inclusion h₂) '' Γ₀ ∪ Ψ')
  let hΔ := hpair.isCongruenceFormulas
  let θ₀ := phiCong S Δ hΔ (DeductiveFilter.termFilter S (X₁ ∩ X₂ : Set ℕ) Γ₀)
  let θ₁ := phiCong S Δ hΔ (DeductiveFilter.termFilter S X₁ Θ₁)
  let θ₂ := phiCong S Δ hΔ
    (DeductiveFilter.termFilter S X₂ (Term.relabel (Set.inclusion h₂) '' Γ₀))
  let θ₂' := phiCong S Δ hΔ F₂'
  have hθ₂_le : θ₂ ≤ θ₂' :=
    phiCong_mono S Δ hΔ (DeductiveFilter.termFilter_mono S X₂ Set.subset_union_left)
  have hcomap₁ : Congruence.comap (Term.relabelHom (Set.inclusion h₁)) θ₁ = θ₀ := by
    rw [← phiCong_comap, DeductiveFilter.comap_relabelHom_termFilter_eq]
  have hcomap₂ : Congruence.comap (Term.relabelHom (Set.inclusion h₂)) θ₂ = θ₀ := by
    rw [← phiCong_comap, DeductiveFilter.comap_relabelHom_termFilter_image]
  let A₂ : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) (ULift.{w} θ₂.Quotient)
  have hA₂ : A₂ ∈ K :=
    phiCong_termFilter_ulift_mem hpair hsub (Term.relabel (Set.inclusion h₂) '' Γ₀)
  rcases hAP (Bundled.of (c := L.Structure) (ULift.{w} θ₀.Quotient))
    (Bundled.of (c := L.Structure) (ULift.{w} θ₁.Quotient)) A₂
    (termFilterRelabelEmbedding h₁ hcomap₁) (termFilterRelabelEmbedding h₂ hcomap₂)
    (phiCong_termFilter_ulift_mem hpair hsub Γ₀) (phiCong_termFilter_ulift_mem hpair hsub Θ₁)
    hA₂ with
    ⟨D, g₁, g₂, hD, hcomm⟩
  let e₂ : A₂ ≃[L] θ₂.Quotient := Equiv.ulift L θ₂.Quotient
  let η₂Base : L.Congruence A₂ := Congruence.comap e₂.toHom (Congruence.quotCongruence hθ₂_le)
  have hη₂Mem : Bundled.of (c := L.Structure) η₂Base.Quotient ∈ K :=
    hsub (equivAlgSemantics.mem_of_equiv (hpair.phiCong_mem_equivAlgSemantics F₂')
      ((Congruence.quotientQuotientEquiv hθ₂_le).comp
        (Congruence.quotientComapEquiv e₂ (Congruence.quotCongruence hθ₂_le))).symm)
  rcases hCEP A₂ D hA₂ hD g₂ ⟨η₂Base, hη₂Mem⟩ with ⟨ηD, hηD_comap⟩
  let E : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) ηD.1.Quotient
  let d₀ : D := g₂ (ULift.up (θ₂.quotMk φ'))
  let vD : ℕ → D := fun n ↦ if hn₁ : n ∈ X₁ then g₁ (ULift.up (θ₁.quotMk (Term.var ⟨n, hn₁⟩)))
    else if hn₂ : n ∈ X₂ then g₂ (ULift.up (θ₂.quotMk (Term.var ⟨n, hn₂⟩))) else d₀
  have hv₁ : ∀ y : X₁, vD y.1 = g₁ (ULift.up (θ₁.quotMk (Term.var y))) := fun y ↦ by
    simp [vD, y.2]
  have hv₂ : ∀ y : X₂, vD y.1 = g₂ (ULift.up (θ₂.quotMk (Term.var y))) := fun y ↦
    amalgam_val_right_agree h₁ h₂ hcomap₁ hcomap₂ g₁ g₂ hcomm d₀ y
  let P : Set (L.Term ℕ) := Term.relabel Subtype.val '' Γ₀
  refine ⟨P, by rintro _ ⟨χ, _, rfl⟩; exact varFinset_relabel_subtype_val_subset χ,
    by rintro _ ⟨χ, hχ, rfl⟩; exact hΘ₁_img ▸ (hχ : S.entails (Term.relabel Subtype.val '' Θ₁) _),
    ?_⟩
  let vE : ℕ → E := ηD.1.quotMk ∘ vD
  have hsatΓ_D : ∀ p ∈ applyEqTransSet τ Γ, p.1.realize vD = p.2.realize vD := by
    rw [← hΘ₁_img]
    exact valuation_satisfies_applyEqTransSet_of_subset hpair
      (DeductiveFilter.subset_termFilter S X₁ Θ₁) g₁.toHom hv₁
  have hsatΓ_E : ∀ p ∈ applyEqTransSet τ Γ, p.1.realize vE = p.2.realize vE := fun p hp ↦ by
    simp only [vE, ηD.1.realize_term_quotMk]; exact congrArg ηD.1.quotMk (hsatΓ_D p hp)
  let qHom : A₂ →[L] E := ηD.1.quotMk.comp g₂.toHom
  have hqHom_eq : ∀ t₁ t₂ : L.Term X₂,
      qHom (ULift.up (θ₂.quotMk t₁)) = qHom (ULift.up (θ₂.quotMk t₂)) ↔ θ₂' t₁ t₂ :=
    fun t₁ t₂ ↦ by
      change ηD.1.quotMk (g₂ (ULift.up (θ₂.quotMk t₁))) =
        ηD.1.quotMk (g₂ (ULift.up (θ₂.quotMk t₂))) ↔ θ₂' t₁ t₂
      rw [ηD.1.quotMk_eq_iff]
      change (Congruence.comap g₂.toHom ηD.1) _ _ ↔ θ₂' t₁ t₂
      rw [hηD_comap]; exact Congruence.quotCongruence_quotMk hθ₂_le t₁ t₂
  have hvE₂ : ∀ y : X₂, vE y.1 = qHom (ULift.up (θ₂.quotMk (Term.var y))) := fun y ↦ by
    simp [vE, qHom, hv₂ y]
  have hsatΨ_E : ∀ p ∈ applyEqTransSet τ Ψ, p.1.realize vE = p.2.realize vE := by
    rw [← hΨ'_img]; rintro p hp
    rcases mem_applyEqTransSet_iff.mp hp with ⟨_, ⟨σ', hσ', rfl⟩, hpσ⟩
    rcases mem_applyEqTrans_iff.mp hpσ with ⟨e, he, rfl⟩
    have hσ'psi : σ' ∈ hpair.psiFilter θ₂' (hpair.phiCong_mem_equivAlgSemantics F₂') := by
      rw [hpair.psiFilter_phiCong F₂']
      exact DeductiveFilter.subset_termFilter S X₂ _ (Or.inr hσ')
    rw [substEq1_fst, substEq1_snd, realize_subst_amalgam qHom θ₂.quotMk hvE₂ σ' e.1,
      realize_subst_amalgam qHom θ₂.quotMk hvE₂ σ' e.2]
    exact (hqHom_eq _ _).mpr ((hpair.mem_psiFilter_iff.mp hσ'psi) e he)
  have hsat_union : ∀ p ∈ applyEqTransSet τ (Γ ∪ Ψ), p.1.realize vE = p.2.realize vE := by
    rw [applyEqTransSet_union]; rintro p (hp | hp); exacts [hsatΓ_E p hp, hsatΨ_E p hp]
  have hsatφ : ∀ p ∈ applyEqTrans τ φ, p.1.realize vE = p.2.realize vE :=
    fun p hp ↦ ((hpair.alg1 (Γ ∪ Ψ) φ).mp hent) p hp E ηD.2 vE hsat_union
  rw [← hφ'] at hsatφ
  have hφ'psi : φ' ∈ hpair.psiFilter θ₂' (hpair.phiCong_mem_equivAlgSemantics F₂') := by
    rw [hpair.mem_psiFilter_iff]; intro e he
    have heq := hsatφ (substEq1 e (φ'.relabel Subtype.val))
      (mem_applyEqTrans_iff.mpr ⟨e, he, rfl⟩)
    rw [substEq1_fst, substEq1_snd, realize_subst_amalgam qHom θ₂.quotMk hvE₂ φ' e.1,
      realize_subst_amalgam qHom θ₂.quotMk hvE₂ φ' e.2] at heq
    exact (hqHom_eq _ _).mp heq
  rw [hpair.psiFilter_phiCong F₂'] at hφ'psi
  have hentF₂' := (DeductiveFilter.mem_termFilter_iff).mp hφ'psi
  have himg : Term.relabel Subtype.val '' (Term.relabel (Set.inclusion h₂) '' Γ₀ ∪ Ψ') =
      P ∪ Ψ := by
    rw [Set.image_union, Set.image_image, hΨ'_img]
    congr 1; ext χ; simp only [P, Set.mem_image, Term.relabel_relabel]; rfl
  rwa [himg, hφ'] at hentF₂'

/-- Finitary version of `AP + RCEP → Maehara` for finitary sentential logics. -/
theorem HasAlgebraizingPair.hasFinitaryMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hfin : S.IsFinitary) (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, max u w, max u w} K ⊆ K)
    (hAP : Amalgamation K) (hCEP : HasRelativeCEP K) :
    HasFinitaryMaeharaInterpolation S :=
  hfin.hasFinitaryMaeharaInterpolation_of_hasMaeharaInterpolation
    (hpair.hasMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP hsub hAP hCEP)

/-- **Amalgamation + RCEP imply Maehara interpolation** stated directly for the equivalent
algebraic semantics `K` of `S`. -/
theorem IsEquivAlgSemantics.hasMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    (hK : IsEquivAlgSemantics S K) (hAP : Amalgamation K) (hCEP : HasRelativeCEP K) :
    HasMaeharaInterpolation S :=
  let ⟨_, _, hpair⟩ := hK.1
  hpair.hasMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP
    hK.equivAlgSemantics_subset hAP hCEP

/-- Finitary version of
`IsEquivAlgSemantics.hasMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP`. -/
theorem IsEquivAlgSemantics.hasFinitaryMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    (hfin : S.IsFinitary) (hK : IsEquivAlgSemantics S K)
    (hAP : Amalgamation K) (hCEP : HasRelativeCEP K) :
    HasFinitaryMaeharaInterpolation S :=
  hfin.hasFinitaryMaeharaInterpolation_of_hasMaeharaInterpolation
    (hK.hasMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP hAP hCEP)

end AmalgamationToInterpolation

/-! ### 4. Relative Congruence Compactness, Maehara to AP ∧ RCEP, and Full Equivalence -/

section MaeharaToAmalgamationAndRCEP

variable {L : Language.{u, v}}

private lemma varFinset_subst_pairSubst_subset {X : Set ℕ} {α β : L.Term ℕ}
    (hα : (α.varFinset : Set ℕ) ⊆ X) (hβ : (β.varFinset : Set ℕ) ⊆ X) (δ : L.Term (Fin 2)) :
    ((δ.subst (pairSubst α β)).varFinset : Set ℕ) ⊆ X := by
  induction δ with
  | var i =>
    fin_cases i
    · simpa [Term.subst, pairSubst_zero] using hα
    · simpa [Term.subst, pairSubst_one] using hβ
  | func f ts ih =>
    intro n hn
    simp only [Term.subst, Term.varFinset, Finset.coe_biUnion, Finset.mem_coe,
      Finset.mem_univ, Set.mem_iUnion] at hn
    exact let ⟨i, _, hi⟩ := hn; ih i hi

private lemma nonempty_of_varFinset_eq_empty {α M : Type*} [DecidableEq α] [L.Structure M]
    (t : L.Term α) (ht : t.varFinset = ∅) : Nonempty M := by
  induction t with
  | var a =>
    have ha : a ∈ (Term.var a : L.Term α).varFinset := by simp [Term.varFinset]
    exact False.elim (Finset.notMem_empty a (ht ▸ ha))
  | func f ts ih =>
    rename_i n; cases n with
    | zero => exact ⟨Structure.funMap f Fin.elim0⟩
    | succ _ =>
      refine ih 0 (Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_)
      have hmem : a ∈ (Term.func f ts).varFinset := by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨0, ha⟩
      exact Finset.notMem_empty a (ht ▸ hmem)

private lemma eqConseq_of_conGenSetEquivAlg_term {K : Set (Bundled.{w} L.Structure)}
    {Θ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ}
    (hc : (relCongruences.conGenSetEquivAlg K (L.Term ℕ) Θ).1 e.1 e.2) : EqConseq K Θ e := by
  intro A hA v hv
  let φ : L.Term ℕ →[L] A := Term.evalHom v
  have hmem : Bundled.of (c := L.Structure) (Congruence.ker φ).Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, u} K :=
    equivAlgSemantics.mem_of_injective (subset_equivAlgSemantics K hA)
      (Congruence.kerLift φ) (Congruence.kerLift_injective φ)
  exact (relCongruences.conGenSetEquivAlg_le_iff (c := ⟨Congruence.ker φ, hmem⟩)).mpr hv hc

private lemma alg4_sat_pair {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hpair : HasAlgebraizingPair S K τ Δ) {A : Bundled.{w'} L.Structure}
    (hA : A ∈ _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K)
    {v : ℕ → A} {Θ : Set (L.Term ℕ × L.Term ℕ)} :
    (∀ p ∈ Θ, p.1.realize v = p.2.realize v) ↔
      ∀ q ∈ applyEqTransSet τ (applyFormTransSet Δ Θ), q.1.realize v = q.2.realize v := by
  refine ⟨fun hΘ q hq ↦ ?_, fun hτ p hp ↦ ?_⟩
  · rcases mem_applyEqTransSet_iff.mp hq with ⟨χ, hχ, hqχ⟩
    rcases mem_applyFormTransSet_iff.mp hχ with ⟨p, hp, hχp⟩
    exact (eqConseq_singleton_iff.mp ((mem_equivAlgSemantics_iff.mp hA) {p} q
      ((hpair.alg4 p).1 q (mem_applyEqTransSet_iff.mpr ⟨χ, hχp, hqχ⟩)))) v
      fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr]; exact hΘ p hp
  · refine (eqConseq_singleton_iff.mp ((mem_equivAlgSemantics_iff.mp hA)
      (applyEqTransSet τ (applyFormTrans Δ p.1 p.2)) p
      ((hpair.alg4 p).2 p (Set.mem_singleton p)))) v fun q hq ↦ ?_
    rcases mem_applyEqTransSet_iff.mp hq with ⟨χ, hχ, hqχ⟩
    exact hτ q (mem_applyEqTransSet_iff.mpr ⟨χ, mem_applyFormTransSet_iff.mpr ⟨p, hp, hχ⟩, hqχ⟩)

private lemma sat_applyEqTransSet_of_injective {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {P : Set (L.Term ℕ)} {X : Set ℕ} {A B : Type*} [L.Structure A] [L.Structure B]
    (f : A →[L] B) (hf : Function.Injective f) {vA : ℕ → A} {vB : ℕ → B}
    (hPvar : ∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X) (hagree : ∀ n ∈ X, vB n = f (vA n))
    (hsat : ∀ q ∈ applyEqTransSet τ P, q.1.realize vB = q.2.realize vB) :
    ∀ q ∈ applyEqTransSet τ P, q.1.realize vA = q.2.realize vA := by
  intro q hq
  rcases mem_applyEqTransSet_iff.mp hq with ⟨π, hπ, hqπ⟩
  rcases mem_applyEqTrans_iff.mp hqπ with ⟨e, he, rfl⟩
  have heq := hsat (substEq1 e π) (mem_applyEqTransSet_iff.mpr ⟨π, hπ, ⟨e, he, rfl⟩⟩)
  have hπeq : π.realize vB = f (π.realize vA) := by
    rw [← HomClass.realize_term f]
    exact realize_eq_of_varFinset π (v₁ := vB) (v₂ := f ∘ vA) fun n hn ↦ hagree n (hPvar π hπ hn)
  rw [substEq1_fst, substEq1_snd, Term.realize_subst, Term.realize_subst, hπeq] at heq
  change e.1.realize (f ∘ fun _ : Fin 1 ↦ π.realize vA) =
    e.2.realize (f ∘ fun _ : Fin 1 ↦ π.realize vA) at heq
  rw [HomClass.realize_term f, HomClass.realize_term f] at heq
  rw [substEq1_fst, substEq1_snd, Term.realize_subst, Term.realize_subst]; exact hf heq

private lemma sat_eq_of_entails_alg4 {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hpair : HasAlgebraizingPair S K τ Δ) {M : Bundled.{w} L.Structure} (hMK : M ∈ K)
    {P Ψ : Set (L.Term ℕ)} {i j : ℕ}
    (hPΨ : S.EntailsSet (P ∪ Ψ) (applyFormTrans Δ (.var i) (.var j)))
    {v : ℕ → M} (hv : ∀ q ∈ applyEqTransSet τ (P ∪ Ψ), q.1.realize v = q.2.realize v) :
    v i = v j :=
  ((alg4_sat_pair hpair (subset_equivAlgSemantics K hMK) (Θ := {(.var i, .var j)})).mpr
    fun q hq ↦ by
      rw [applyFormTransSet_singleton] at hq
      exact (hpair.hasAlgSemantics.entailsSet_iff).mp hPΨ q hq M hMK v hv)
    (.var i, .var j) (Set.mem_singleton _)

private lemma maehara_applyFormTrans {S : SententialLogic L} (hmae : HasMaeharaInterpolation S)
    {X₁ X₂ : Set ℕ} {Γ Ψ : Set (L.Term ℕ)} {Δ : Set (L.Term (Fin 2))} {i j : ℕ}
    (hΓ : ∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) (hΨ : ∀ σ ∈ Ψ, (σ.varFinset : Set ℕ) ⊆ X₂)
    (hi : i ∈ X₂) (hj : j ∈ X₂)
    (hent : S.EntailsSet (Γ ∪ Ψ) (applyFormTrans Δ (.var i) (.var j))) :
    ∃ P : Set (L.Term ℕ), (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧
      S.EntailsSet Γ P ∧ S.EntailsSet (P ∪ Ψ) (applyFormTrans Δ (.var i) (.var j)) := by
  classical
  have hstep : ∀ δ : Δ, ∃ P₀ : Set (L.Term ℕ),
      (∀ π ∈ P₀, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧ S.EntailsSet Γ P₀ ∧
      S.entails (P₀ ∪ Ψ) (δ.1.subst (pairSubst (.var i) (.var j))) := fun δ ↦
    hmae X₁ X₂ Γ Ψ _ hΓ hΨ (varFinset_subst_pairSubst_subset
      (by simpa [Term.varFinset] using hi) (by simpa [Term.varFinset] using hj) δ.1)
      (hent _ (mem_applyFormTrans_iff.mpr ⟨δ.1, δ.2, rfl⟩))
  choose P₀ hP₀var hP₀Γ hP₀Ψ using hstep
  refine ⟨⋃ δ : Δ, P₀ δ, fun π hπ ↦ let ⟨δ, hδ⟩ := Set.mem_iUnion.mp hπ; hP₀var δ π hδ,
    fun π hπ ↦ let ⟨δ, hδ⟩ := Set.mem_iUnion.mp hπ; hP₀Γ δ π hδ, fun χ hχ ↦ ?_⟩
  rcases mem_applyFormTrans_iff.mp hχ with ⟨δ, hδ, rfl⟩
  exact S.mono (hP₀Ψ ⟨δ, hδ⟩) (Set.union_subset_union_left Ψ (Set.subset_iUnion P₀ ⟨δ, hδ⟩))

/-- For a finitary sentential logic `S`, membership in `DeductiveFilter.filterGen S A X` is
witnessed by a finite subset `X₀ ⊆ X`. -/
theorem DeductiveFilter.mem_filterGen_iff_exists_finset {S : SententialLogic L}
    (hfin : S.IsFinitary) {A : Type w'} [L.Structure A] {X : Set A} {a : A} :
    a ∈ DeductiveFilter.filterGen S A X ↔
      ∃ X₀ : Finset A, (X₀ : Set A) ⊆ X ∧ a ∈ DeductiveFilter.filterGen S A (X₀ : Set A) := by
  classical
  refine ⟨fun ha ↦ ?_, fun ⟨X₀, hX₀, ha₀⟩ ↦ DeductiveFilter.filterGen_mono hX₀ ha₀⟩
  let FC : DeductiveFilter S A :=
    { carrier := ⋃ (X₀ : Finset A) (_ : (X₀ : Set A) ⊆ X),
        (DeductiveFilter.filterGen S A (X₀ : Set A) : Set A)
      closed' := fun {Γ φ} hΓφ v hv ↦ by
        rcases hfin hΓφ with ⟨Δ₀, hΔ₀sub, hΔ₀φ⟩
        have hmem : ∀ γ : Δ₀, ∃ X₀ : Finset A, (X₀ : Set A) ⊆ X ∧
            γ.1.realize v ∈ DeductiveFilter.filterGen S A (X₀ : Set A) := fun γ ↦ by
          rcases Set.mem_iUnion.mp (hv γ.1 (hΔ₀sub γ.2)) with ⟨X₀, hX₀⟩
          rcases Set.mem_iUnion.mp hX₀ with ⟨hsub, hcl⟩; exact ⟨X₀, hsub, hcl⟩
        choose F hFsub hFmem using hmem
        let U : Finset A := Δ₀.attach.biUnion F
        have hcl := (DeductiveFilter.filterGen S A (U : Set A)).closed hΔ₀φ v fun γ hγ ↦
          DeductiveFilter.filterGen_mono (fun x hx ↦ Finset.mem_coe.mpr
            (Finset.mem_biUnion.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, hx⟩)) (hFmem ⟨γ, hγ⟩)
        exact Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨fun x hx ↦
          let ⟨γ, _, hxγ⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx); hFsub γ hxγ, hcl⟩⟩ }
  have hX : X ⊆ (FC : Set A) := fun x hx ↦ Set.mem_iUnion.mpr ⟨{x}, Set.mem_iUnion.mpr
    ⟨by simpa using hx, DeductiveFilter.subset_filterGen (S := S) (({x} : Finset A) : Set A)
      (Finset.mem_coe.mpr (Finset.mem_singleton_self x))⟩⟩
  rcases Set.mem_iUnion.mp ((DeductiveFilter.filterGen_le_iff.mpr hX) ha) with ⟨X₀, hX₀⟩
  exact let ⟨hsub, hmem⟩ := Set.mem_iUnion.mp hX₀; ⟨X₀, hsub, hmem⟩

/-- Identification of `relCongruences.conGenSetEquivAlg K A R` with `Φ_A(Fg_S^A(Δ^A(R)))` on any
`L`-structure `A : Type w'`. -/
theorem HasAlgebraizingPair.conGenSetEquivAlg_eq_phiCong_filterGen
    {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hpair : HasAlgebraizingPair S K τ Δ) {A : Type w'} [L.Structure A] (R : Set (A × A)) :
    relCongruences.conGenSetEquivAlg K A R =
      hpair.filterEquivAlgOrderIso A (DeductiveFilter.filterGen S A
        (⋃ p ∈ R, (fun δ : L.Term (Fin 2) ↦
          δ.realize (fun i : Fin 2 ↦ if i.val = 0 then p.1 else p.2)) '' Δ)) := by
  let G : Set A := ⋃ p ∈ R, (fun δ : L.Term (Fin 2) ↦
    δ.realize (fun i : Fin 2 ↦ if i.val = 0 then p.1 else p.2)) '' Δ
  refine le_antisymm (relCongruences.conGenSetEquivAlg_le_iff.mpr fun p hp δ hδ ↦
    DeductiveFilter.subset_filterGen G
      (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, ⟨δ, hδ, rfl⟩⟩⟩)) (le_sInf fun c hc ↦ ?_)
  have hFc : DeductiveFilter.filterGen S A G ≤ (hpair.filterEquivAlgOrderIso A).symm c := by
    refine DeductiveFilter.filterGen_le_iff.mpr fun x hx ↦ ?_
    rcases Set.mem_iUnion.mp hx with ⟨p, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨hpR, ⟨δ, hδ, rfl⟩⟩
    have hcp : (phiCong S Δ hpair.isCongruenceFormulas (hpair.psiFilter c.1 c.2)).1 p.1 p.2 := by
      rw [hpair.phiCong_psiFilter c.2]; exact hc p.1 p.2 hpR
    exact (phiCong_rel S Δ hpair.isCongruenceFormulas (hpair.psiFilter c.1 c.2)).mp hcp δ hδ
  simpa only [OrderIso.apply_symm_apply] using
    (hpair.filterEquivAlgOrderIso A).map_rel_iff.mpr hFc

/-- Finite generation of `relCongruences.conGenSetEquivAlg K A R` when `S` is finitary and `Δ` is
finite. -/
theorem HasAlgebraizingPair.conGenSetEquivAlg_rel_iff_exists_finset
    {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hfin : S.IsFinitary) (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S K τ Δ)
    {A : Type w'} [L.Structure A] (R : Set (A × A)) (a b : A) :
    (relCongruences.conGenSetEquivAlg K A R).1 a b ↔
      ∃ R₀ : Finset (A × A), (R₀ : Set (A × A)) ⊆ R ∧
        (relCongruences.conGenSetEquivAlg K A (R₀ : Set (A × A))).1 a b := by
  classical
  refine ⟨fun hab ↦ ?_, fun ⟨R₀, hR₀sub, hab₀⟩ ↦ (relCongruences.conGenSetEquivAlg_le_iff.mpr
    fun p hp ↦ relCongruences.conGenSetEquivAlg_le_iff.mp le_rfl p (hR₀sub hp)) hab₀⟩
  rw [hpair.conGenSetEquivAlg_eq_phiCong_filterGen] at hab
  let G : Set A := ⋃ p ∈ R, (fun δ : L.Term (Fin 2) ↦
    δ.realize (fun i : Fin 2 ↦ if i.val = 0 then p.1 else p.2)) '' Δ
  have hδ : ∀ δ : hΔ.toFinset, ∃ X₀ : Finset A, (X₀ : Set A) ⊆ G ∧
      δ.1.realize (fun i : Fin 2 ↦ if i.val = 0 then a else b) ∈
        DeductiveFilter.filterGen S A (X₀ : Set A) := fun δ ↦
    (DeductiveFilter.mem_filterGen_iff_exists_finset hfin).mp (hab δ.1 (hΔ.mem_toFinset.mp δ.2))
  choose X₀ hX₀sub hX₀mem using hδ
  let U : Finset A := hΔ.toFinset.attach.biUnion X₀
  have hpairU : ∀ x : U, ∃ p ∈ R, ∃ δ ∈ Δ,
      δ.realize (fun i : Fin 2 ↦ if i.val = 0 then p.1 else p.2) = x.1 := fun x ↦ by
    have hxG : x.1 ∈ G := let ⟨δ, _, hxδ⟩ := Finset.mem_biUnion.mp x.2; hX₀sub δ hxδ
    rcases Set.mem_iUnion.mp hxG with ⟨p, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨hpR, ⟨δ, hδ, hdx⟩⟩; exact ⟨p, hpR, δ, hδ, hdx⟩
  choose pU hpUR δU hδU hpUeq using hpairU
  let R₀ : Finset (A × A) := U.attach.image pU
  refine ⟨R₀, ?_, ?_⟩
  · rintro p hp; rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨x, _, rfl⟩; exact hpUR x
  · rw [hpair.conGenSetEquivAlg_eq_phiCong_filterGen]; intro δ hδmem
    refine DeductiveFilter.filterGen_mono (fun x hx ↦ ?_)
      (hX₀mem ⟨δ, hΔ.mem_toFinset.mpr hδmem⟩)
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨⟨δ, hΔ.mem_toFinset.mpr hδmem⟩,
      Finset.mem_attach _ _, hx⟩
    exact Set.mem_iUnion.mpr ⟨pU ⟨x, hxU⟩, Set.mem_iUnion.mpr ⟨Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
      ⟨δU ⟨x, hxU⟩, hδU ⟨x, hxU⟩, hpUeq ⟨x, hxU⟩⟩⟩⟩

/-- Relative congruence generation in `K` coincides on underlying relations with
`relCongruences.conGenSetEquivAlg` when `equivAlgSemantics.{u, v, w, w} K ⊆ K`. -/
theorem relCongruences.conGen_val_eq_conGenSetEquivAlg {K : Set (Bundled.{w} L.Structure)}
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K ⊆ K)
    (A : Type w) [L.Structure A] (R : A → A → Prop) :
    (relCongruences.conGen hsub A R).1 =
      (relCongruences.conGenSetEquivAlg K A {p : A × A | R p.1 p.2}).1 := by
  let _ := relCongruences.completeLattice hsub A
  let cEq := relCongruences.conGenSetEquivAlg K A {p : A × A | R p.1 p.2}
  let cEqK : relCongruences (_root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K) A :=
    ⟨(relCongruences.conGen hsub A R).1,
      subset_equivAlgSemantics K (relCongruences.conGen hsub A R).2⟩
  exact le_antisymm ((relCongruences.conGen_le_iff (hsub := hsub) (c := ⟨cEq.1, hsub cEq.2⟩)).mpr
      fun x y hxy ↦ relCongruences.conGenSetEquivAlg_le_iff.mp le_rfl (x, y) hxy)
    ((relCongruences.conGenSetEquivAlg_le_iff (c := cEqK)).mpr fun p hp ↦
      (relCongruences.conGen_le_iff (hsub := hsub)).mp
        (le_refl (relCongruences.conGen hsub A R)) p.1 p.2 hp)

/-- **Relative congruence compactness (`d₀`)** for `relCongruences.conGenSetEquivAlg` on an
arbitrary `L`-structure `M : Type w'` when `S` is finitary and `Δ` is finite. -/
theorem HasAlgebraizingPair.conGenSetEquivAlg_rel_iff_exists_eqConseq [L.IsAlgebraic]
    {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hfin : S.IsFinitary) (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S K τ Δ)
    {M : Type w'} [L.Structure M] (R : Set (M × M)) (a b : M) :
    (relCongruences.conGenSetEquivAlg K M R).1 a b ↔
      ∃ (xs : ℕ → M) (Θ₀ : Finset (L.Term ℕ × L.Term ℕ)) (i j : ℕ),
        xs i = a ∧ xs j = b ∧
        (∀ p ∈ Θ₀, p.1.realize xs = p.2.realize xs ∨
          ∃ k₁ k₂, p = (.var k₁, .var k₂) ∧ (xs k₁, xs k₂) ∈ R) ∧
        EqConseq K (Θ₀ : Set (L.Term ℕ × L.Term ℕ)) (.var i, .var j) := by
  classical
  constructor
  · intro hab
    let D_M : Set (L.Term M × L.Term M) := {p | p.1.realize id = p.2.realize id}
    let R_M : Set (L.Term M × L.Term M) := {p | ∃ q ∈ R, p = (.var q.1, .var q.2)}
    let θ_M := relCongruences.conGenSetEquivAlg K (L.Term M) (D_M ∪ R_M)
    have hθ_ab : θ_M.1 (.var a) (.var b) := by
      have hθ_le : ∀ p ∈ D_M ∪ R_M, θ_M.1 p.1 p.2 :=
        relCongruences.conGenSetEquivAlg_le_iff.mp (le_refl θ_M)
      let ξ : L.Congruence M :=
        { toSetoid := ⟨fun m₁ m₂ ↦ θ_M.1 (.var m₁) (.var m₂),
            ⟨fun _ ↦ θ_M.1.refl _, fun h ↦ θ_M.1.symm h, fun h₁ h₂ ↦ θ_M.1.trans h₁ h₂⟩⟩
          fun_equiv' := fun {n} f {x y} h ↦ θ_M.1.trans
            (hθ_le (.var (Structure.funMap f x), .func f (fun i ↦ .var (x i)))
              (Or.inl (by simp [D_M])))
            (θ_M.1.trans (θ_M.1.fun_equiv f h)
              (hθ_le (.func f (fun i ↦ .var (y i)), .var (Structure.funMap f y))
                (Or.inl (by simp [D_M])))) }
      let ψ : M →[L] θ_M.1.Quotient :=
        { toFun := fun m ↦ θ_M.1.quotMk (.var m)
          map_fun' := fun {n} f x ↦ (θ_M.1.quotMk_eq_iff.mpr (hθ_le
            (.var (Structure.funMap f x), .func f (fun i ↦ .var (x i)))
            (Or.inl (by simp [D_M])))).trans (θ_M.1.quotMk.map_fun f (fun i ↦ .var (x i)))
          map_rel' := fun r ↦ isEmptyElim r }
      have hker : Congruence.ker ψ = ξ := Congruence.ext fun _ _ ↦ θ_M.1.quotMk_eq_iff
      have hξmem : Bundled.of (c := L.Structure) ξ.Quotient ∈
          _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K :=
        equivAlgSemantics.mem_of_injective θ_M.2 (ξ.lift ψ hker.symm.le)
          ((Congruence.injective_lift_iff hker.symm.le).mpr hker.symm)
      exact (relCongruences.conGenSetEquivAlg_le_iff (c := ⟨ξ, hξmem⟩)).mpr
        (fun p hp ↦ hθ_le _ (Or.inr ⟨p, hp, rfl⟩)) hab
    rcases (hpair.conGenSetEquivAlg_rel_iff_exists_finset hfin hΔ (D_M ∪ R_M)
      (.var a) (.var b)).mp hθ_ab with ⟨Ξ₀, hΞ₀sub, hΞ₀⟩
    let S_M : Finset M := {a, b} ∪ Ξ₀.biUnion fun p ↦ p.1.varFinset ∪ p.2.varFinset
    let eFin : S_M ≃ Fin S_M.card := S_M.equivFin
    let toNat : M → ℕ := fun m ↦ if hm : m ∈ S_M then (eFin ⟨m, hm⟩).1 else 0
    let xs : ℕ → M := fun k ↦ if hk : k < S_M.card then (eFin.symm ⟨k, hk⟩).1 else a
    have hxs_toNat : ∀ m ∈ S_M, xs (toNat m) = m := fun m hm ↦ by
      simp only [toNat, hm, ↓reduceDIte, xs, (eFin ⟨m, hm⟩).2]
      exact congrArg Subtype.val (eFin.symm_apply_apply ⟨m, hm⟩)
    let Θ₀ : Finset (L.Term ℕ × L.Term ℕ) := Ξ₀.image (relabelEq toNat)
    refine ⟨xs, Θ₀, toNat a, toNat b, hxs_toNat a (Finset.mem_union_left _ (by simp)),
      hxs_toNat b (Finset.mem_union_left _ (by simp)), fun q hq ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hq with ⟨p, hpΞ, rfl⟩
      have hpS₁ : ∀ m ∈ p.1.varFinset, m ∈ S_M := fun m hm ↦
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpΞ, Finset.mem_union_left _ hm⟩)
      have hpS₂ : ∀ m ∈ p.2.varFinset, m ∈ S_M := fun m hm ↦
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpΞ, Finset.mem_union_right _ hm⟩)
      rcases hΞ₀sub hpΞ with hpD | ⟨r, hrR, hrEq⟩
      · refine Or.inl ?_
        change (p.1.relabel toNat).realize xs = (p.2.relabel toNat).realize xs
        rw [Term.realize_relabel, Term.realize_relabel]
        exact (realize_eq_of_varFinset p.1 (v₁ := xs ∘ toNat) (v₂ := id)
          fun m hm ↦ hxs_toNat m (hpS₁ m hm)).trans (hpD.trans
          (realize_eq_of_varFinset p.2 (v₁ := xs ∘ toNat) (v₂ := id)
            fun m hm ↦ hxs_toNat m (hpS₂ m hm)).symm)
      · refine Or.inr ⟨toNat r.1, toNat r.2, by rw [hrEq]; rfl, ?_⟩
        rw [hxs_toNat r.1 (hpS₁ r.1 (by rw [hrEq]; simp [Term.varFinset])),
          hxs_toNat r.2 (hpS₂ r.2 (by rw [hrEq]; simp [Term.varFinset]))]
        exact hrR
    · refine eqConseq_of_conGenSetEquivAlg_term ?_
      let cℕ := relCongruences.conGenSetEquivAlg K (L.Term ℕ) (Θ₀ : Set (L.Term ℕ × L.Term ℕ))
      exact ((relCongruences.conGenSetEquivAlg_le_iff
          (c := relCongruences.comapEquivAlg K (Term.relabelHom toNat) cℕ)).mpr fun p hp ↦
        (relCongruences.conGenSetEquivAlg_le_iff.mp (le_refl cℕ)) (relabelEq toNat p)
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))) hΞ₀
  · rintro ⟨xs, Θ₀, i, j, rfl, rfl, hΘ₀, hEq⟩
    let η := relCongruences.conGenSetEquivAlg K M R
    let v : ℕ → η.1.Quotient := η.1.quotMk ∘ xs
    have hv : ∀ p ∈ (Θ₀ : Set (L.Term ℕ × L.Term ℕ)), p.1.realize v = p.2.realize v :=
      fun p hp ↦ by
        rcases hΘ₀ p hp with hpId | ⟨k₁, k₂, rfl, hkR⟩
        · simp only [v, η.1.realize_term_quotMk]; exact congrArg η.1.quotMk hpId
        · exact η.1.quotMk_eq_iff.mpr
            ((relCongruences.conGenSetEquivAlg_le_iff.mp (le_refl η)) (xs k₁, xs k₂) hkR)
    exact η.1.quotMk_eq_iff.mp ((eqConseq_singleton_iff.mp ((mem_equivAlgSemantics_iff.mp η.2)
      (Θ₀ : Set (L.Term ℕ × L.Term ℕ)) (.var i, .var j) hEq)) v hv)

/-- **Relative congruence compactness (`d₀`)** for `relCongruences.conGen hsub M R` on
`M : Type w` when `S` is finitary, `Δ` is finite, and
`equivAlgSemantics.{u, v, w, w} K ⊆ K`. -/
theorem HasAlgebraizingPair.conGen_rel_iff_exists_eqConseq [L.IsAlgebraic]
    {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hfin : S.IsFinitary) (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K ⊆ K)
    {M : Type w} [L.Structure M] (R : M → M → Prop) (a b : M) :
    (relCongruences.conGen hsub M R).1 a b ↔
      ∃ (xs : ℕ → M) (Θ₀ : Finset (L.Term ℕ × L.Term ℕ)) (i j : ℕ),
        xs i = a ∧ xs j = b ∧
        (∀ p ∈ Θ₀, p.1.realize xs = p.2.realize xs ∨
          ∃ k₁ k₂, p = (.var k₁, .var k₂) ∧ R (xs k₁) (xs k₂)) ∧
        EqConseq K (Θ₀ : Set (L.Term ℕ × L.Term ℕ)) (.var i, .var j) := by
  rw [relCongruences.conGen_val_eq_conGenSetEquivAlg]
  exact hpair.conGenSetEquivAlg_rel_iff_exists_eqConseq hfin hΔ {p : M × M | R p.1 p.2} a b

/-- **Maehara interpolation implies relative CEP (`Maehara → RCEP`)**: if `S` is finitary with an
algebraizing pair `(τ, Δ)` (`Δ` finite) over `K` closed under `equivAlgSemantics`, then
`HasMaeharaInterpolation S` implies `HasRelativeCEP K`. -/
theorem HasAlgebraizingPair.hasRelativeCEP_of_hasMaeharaInterpolation [L.IsAlgebraic]
    {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hfin : S.IsFinitary) (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K ⊆ K)
    (hmae : HasMaeharaInterpolation S) : HasRelativeCEP K := by
  classical
  intro A B hA hB f θ
  let R : B → B → Prop := fun b₁ b₂ ↦ ∃ a₁ a₂ : A, θ.1 a₁ a₂ ∧ f a₁ = b₁ ∧ f a₂ = b₂
  let η : relCongruences K B := relCongruences.conGen hsub B R
  refine ⟨η, Congruence.ext fun a₁ a₂ ↦ ⟨fun hη ↦ ?_, fun hθ ↦
    (relCongruences.conGen_le_iff (hsub := hsub)).mp
      (le_refl η) (f a₁) (f a₂) ⟨a₁, a₂, hθ, rfl, rfl⟩⟩⟩
  rcases (hpair.conGen_rel_iff_exists_eqConseq hfin hΔ hsub R (f a₁) (f a₂)).mp hη with
    ⟨xs, Θ₀, i, j, hxi, hxj, hΘ₀, hEq⟩
  let X₂ : Set ℕ := {n : ℕ | xs n ∈ Set.range f}
  let Θ_D := Θ₀.filter fun p ↦ p.1.realize xs = p.2.realize xs
  let Θ_R := Θ₀.filter fun p ↦ ¬ (p.1.realize xs = p.2.realize xs)
  let Γ := applyFormTransSet Δ (Θ_D : Set (L.Term ℕ × L.Term ℕ))
  let Ψ := applyFormTransSet Δ (Θ_R : Set (L.Term ℕ × L.Term ℕ))
  have hΘsub : (Θ₀ : Set (L.Term ℕ × L.Term ℕ)) ⊆ (Θ_D : Set _) ∪ (Θ_R : Set _) := fun p hp ↦ by
    by_cases hpId : p.1.realize xs = p.2.realize xs <;>
      simp [Θ_D, Θ_R, Finset.mem_coe.mp hp, hpId]
  have hEnt : S.EntailsSet (Γ ∪ Ψ) (applyFormTrans Δ (.var i) (.var j)) := by
    rw [← applyFormTransSet_union]; exact (hpair.alg2 _ (.var i, .var j)).mp (hEq.mono hΘsub)
  have hΨvar : ∀ σ ∈ Ψ, (σ.varFinset : Set ℕ) ⊆ X₂ := fun σ hσ ↦ by
    rcases mem_applyFormTransSet_iff.mp hσ with ⟨p, hp, hσp⟩
    rcases mem_applyFormTrans_iff.mp hσp with ⟨δ, _, rfl⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hpΘ₀, hpNotId⟩
    rcases hΘ₀ p hpΘ₀ with hpId | ⟨k₁, k₂, rfl, b₁, b₂, _, hb₁, hb₂⟩
    · exact False.elim (hpNotId hpId)
    · exact varFinset_subst_pairSubst_subset
        (by simpa [Term.varFinset, X₂] using ⟨b₁, hb₁⟩)
        (by simpa [Term.varFinset, X₂] using ⟨b₂, hb₂⟩) δ
  rcases maehara_applyFormTrans hmae (fun _ _ ↦ Set.subset_univ _) hΨvar ⟨a₁, hxi.symm⟩
    ⟨a₂, hxj.symm⟩ hEnt with ⟨P, hPvar, hΓP, hPΨ⟩
  have hxs_τP : ∀ q ∈ applyEqTransSet τ P, q.1.realize xs = q.2.realize xs := fun q hq ↦
    ((hpair.hasAlgSemantics.entailsSet_iff).mp hΓP) q hq B hB xs
      ((alg4_sat_pair hpair (subset_equivAlgSemantics K hB)).mp
        fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)
  let vA : ℕ → A := fun n ↦ if hn : n ∈ X₂ then Classical.choose hn else a₁
  have hvA_spec : ∀ n ∈ X₂, f (vA n) = xs n := fun n hn ↦ by
    simp only [vA, hn, ↓reduceDIte]; exact Classical.choose_spec hn
  have hvA_τP := sat_applyEqTransSet_of_injective f.toHom f.injective
    (fun π hπ ↦ Set.Subset.trans (hPvar π hπ) Set.inter_subset_right)
    (fun n hn ↦ (hvA_spec n hn).symm) hxs_τP
  let Q : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) θ.1.Quotient
  let vQ : ℕ → Q := θ.1.quotMk ∘ vA
  have hvQ_R : ∀ p ∈ (Θ_R : Set (L.Term ℕ × L.Term ℕ)), p.1.realize vQ = p.2.realize vQ :=
    fun p hp ↦ by
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hpΘ₀, hpNotId⟩
      rcases hΘ₀ p hpΘ₀ with hpId | ⟨k₁, k₂, rfl, b₁, b₂, hbθ, hb₁, hb₂⟩
      · exact False.elim (hpNotId hpId)
      · change θ.1.quotMk (vA k₁) = θ.1.quotMk (vA k₂)
        rw [f.injective ((hvA_spec k₁ ⟨b₁, hb₁⟩).trans hb₁.symm),
          f.injective ((hvA_spec k₂ ⟨b₂, hb₂⟩).trans hb₂.symm), θ.1.quotMk_eq_iff]
        exact hbθ
  have hvQ_τPΨ : ∀ q ∈ applyEqTransSet τ (P ∪ Ψ), q.1.realize vQ = q.2.realize vQ := by
    rw [applyEqTransSet_union]; rintro q (hq | hq)
    · simp only [vQ, θ.1.realize_term_quotMk]; exact congrArg θ.1.quotMk (hvA_τP q hq)
    · exact (alg4_sat_pair hpair (subset_equivAlgSemantics K θ.2)).mp hvQ_R q hq
  have hvQ_ij : vQ i = vQ j := sat_eq_of_entails_alg4 hpair θ.2 hPΨ hvQ_τPΨ
  change θ.1.quotMk (vA i) = θ.1.quotMk (vA j) at hvQ_ij
  rw [f.injective ((hvA_spec i ⟨a₁, hxi.symm⟩).trans hxi),
    f.injective ((hvA_spec j ⟨a₂, hxj.symm⟩).trans hxj), θ.1.quotMk_eq_iff] at hvQ_ij
  exact hvQ_ij

private lemma varFinset_applyFormTransSet_relabel_subset {B Q : Type*} [DecidableEq Q]
    {S_Q : Finset Q} {toNat : Q → ℕ} {κ : B → Q} {Δ : Set (L.Term (Fin 2))}
    {ΞB : Finset (L.Term Q × L.Term Q)}
    (hΞB : ∀ q ∈ ΞB, q.1.varFinset ⊆ S_Q ∧ q.2.varFinset ⊆ S_Q ∧
      ∃ t₁ t₂ : L.Term B, q = (t₁.relabel κ, t₂.relabel κ))
    {γ : L.Term ℕ} (hγ : γ ∈ applyFormTransSet Δ (relabelEq toNat '' (ΞB : Set _))) :
    (γ.varFinset : Set ℕ) ⊆ {n : ℕ | ∃ b : B, κ b ∈ S_Q ∧ toNat (κ b) = n} := by
  classical
  have hside : ∀ (s : L.Term Q) (t : L.Term B), s.varFinset ⊆ S_Q → s = t.relabel κ →
      ((s.relabel toNat).varFinset : Set ℕ) ⊆
        {n : ℕ | ∃ b : B, κ b ∈ S_Q ∧ toNat (κ b) = n} := fun s t hsS hs n hn ↦ by
    rw [hs, varFinset_relabel] at hn
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hn) with ⟨x, hx, rfl⟩
    have hxS : x ∈ S_Q := hsS (by rw [hs]; exact hx)
    rw [varFinset_relabel] at hx
    rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
    exact ⟨b, hxS, rfl⟩
  rcases mem_applyFormTransSet_iff.mp hγ with ⟨p, ⟨q, hq, rfl⟩, hγp⟩
  rcases mem_applyFormTrans_iff.mp hγp with ⟨δ, _, rfl⟩
  rcases hΞB q (Finset.mem_coe.mp hq) with ⟨hq₁, hq₂, t₁, t₂, hqeq⟩
  exact varFinset_subst_pairSubst_subset (hside q.1 t₁ hq₁ (congrArg Prod.fst hqeq))
    (hside q.2 t₂ hq₂ (congrArg Prod.snd hqeq)) δ

private lemma realize_relabel_toNat_pair {B Q : Type*} [DecidableEq Q]
    [L.Structure B] {S_Q : Finset Q} {toNat : Q → ℕ} {κ : B → Q} {v : ℕ → B}
    (hv : ∀ b : B, κ b ∈ S_Q → v (toNat (κ b)) = b) {q : L.Term Q × L.Term Q}
    (hq₁S : q.1.varFinset ⊆ S_Q) (hq₂S : q.2.varFinset ⊆ S_Q)
    {t₁ t₂ : L.Term B} (htId : t₁.realize id = t₂.realize id)
    (hq : q = (t₁.relabel κ, t₂.relabel κ)) :
    (q.1.relabel toNat).realize v = (q.2.relabel toNat).realize v := by
  classical
  have h1 : ∀ b ∈ t₁.varFinset, ((v ∘ toNat) ∘ κ) b = id b := fun b hb ↦ hv b <| hq₁S <| by
    rw [congrArg Prod.fst hq, varFinset_relabel]; exact Finset.mem_image_of_mem _ hb
  have h2 : ∀ b ∈ t₂.varFinset, ((v ∘ toNat) ∘ κ) b = id b := fun b hb ↦ hv b <| hq₂S <| by
    rw [congrArg Prod.snd hq, varFinset_relabel]; exact Finset.mem_image_of_mem _ hb
  rw [congrArg Prod.fst hq, congrArg Prod.snd hq, Term.realize_relabel, Term.realize_relabel,
    Term.realize_relabel, Term.realize_relabel]
  exact (realize_eq_of_varFinset t₁ h1).trans (htId.trans (realize_eq_of_varFinset t₂ h2).symm)

private lemma pushout_eval_injective {S : SententialLogic L}
    {K : Set (Bundled.{max u w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hfin : S.IsFinitary) (hΔ : Δ.Finite)
    (hpair : HasAlgebraizingPair S K τ Δ) (hmae : HasMaeharaInterpolation S)
    {A₀ B₁ B₂ : Bundled.{max u w} L.Structure} (hB₁ : B₁ ∈ K) (hB₂ : B₂ ∈ K)
    (fL : A₀ ↪[L] B₁) (fR : A₀ ↪[L] B₂) {Q : Type (max u w)}
    (κ₁ : B₁ → Q) (hκ₁ : Function.Injective κ₁) (κ₂ : B₂ → Q) (hκ₂ : Function.Injective κ₂)
    (hmatch : ∀ b₁ b₂, κ₁ b₁ = κ₂ b₂ → ∃ a₀ : A₀, fL a₀ = b₁ ∧ fR a₀ = b₂)
    (Ξ : Set (L.Term Q × L.Term Q))
    (hΞ : Ξ = {p | ∃ t₁ t₂ : L.Term B₁, t₁.realize id = t₂.realize id ∧
        p = (t₁.relabel κ₁, t₂.relabel κ₁)} ∪
      {p | ∃ t₁ t₂ : L.Term B₂, t₁.realize id = t₂.realize id ∧
        p = (t₁.relabel κ₂, t₂.relabel κ₂)})
    (a b : B₁)
    (hrel : (relCongruences.conGenSetEquivAlg K (L.Term Q) Ξ).1 (.var (κ₁ a)) (.var (κ₁ b))) :
    a = b := by
  classical
  let D₁ : Set (L.Term Q × L.Term Q) := {p | ∃ t₁ t₂ : L.Term B₁,
    t₁.realize id = t₂.realize id ∧ p = (t₁.relabel κ₁, t₂.relabel κ₁)}
  let D₂ : Set (L.Term Q × L.Term Q) := {p | ∃ t₁ t₂ : L.Term B₂,
    t₁.realize id = t₂.realize id ∧ p = (t₁.relabel κ₂, t₂.relabel κ₂)}
  rcases (hpair.conGenSetEquivAlg_rel_iff_exists_finset hfin hΔ Ξ (.var (κ₁ a)) (.var (κ₁ b))).mp
    hrel with ⟨Ξ₀, hΞ₀sub, hΞ₀⟩
  let S_Q : Finset Q := {κ₁ a, κ₁ b} ∪ Ξ₀.biUnion fun p ↦ p.1.varFinset ∪ p.2.varFinset
  let eFin : S_Q ≃ Fin S_Q.card := S_Q.equivFin
  let toNat : Q → ℕ := fun q ↦ if hq : q ∈ S_Q then (eFin ⟨q, hq⟩).1 else 0
  have htoNat_inj : ∀ q₁ ∈ S_Q, ∀ q₂ ∈ S_Q, toNat q₁ = toNat q₂ → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ heq; simp only [toNat, hq₁, ↓reduceDIte, hq₂] at heq
    exact congrArg Subtype.val (eFin.injective (Fin.ext heq))
  let Ξ₁ := Ξ₀.filter (· ∈ D₁); let Ξ₂ := Ξ₀.filter (· ∈ D₂)
  let Γ_eq : Set (L.Term ℕ × L.Term ℕ) := relabelEq toNat '' (Ξ₂ : Set _)
  let Ψ_eq : Set (L.Term ℕ × L.Term ℕ) := relabelEq toNat '' (Ξ₁ : Set _)
  let Θ₀ : Finset (L.Term ℕ × L.Term ℕ) := Ξ₀.image (relabelEq toNat)
  let i := toNat (κ₁ a); let j := toNat (κ₁ b)
  have hΘ_sub : (Θ₀ : Set (L.Term ℕ × L.Term ℕ)) ⊆ Γ_eq ∪ Ψ_eq := fun p hp ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨q, hq, rfl⟩
    rcases (hΞ ▸ hΞ₀sub hq) with hq₁ | hq₂
    · exact Or.inr ⟨q, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hq, hq₁⟩), rfl⟩
    · exact Or.inl ⟨q, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hq, hq₂⟩), rfl⟩
  have hEq : EqConseq K (Θ₀ : Set (L.Term ℕ × L.Term ℕ)) (.var i, .var j) := by
    refine eqConseq_of_conGenSetEquivAlg_term ?_
    let cℕ := relCongruences.conGenSetEquivAlg K (L.Term ℕ) (Θ₀ : Set (L.Term ℕ × L.Term ℕ))
    exact ((relCongruences.conGenSetEquivAlg_le_iff
        (c := relCongruences.comapEquivAlg K (Term.relabelHom toNat) cℕ)).mpr fun p hp ↦
      (relCongruences.conGenSetEquivAlg_le_iff.mp (le_refl cℕ)) (relabelEq toNat p)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))) hΞ₀
  let X_L : Set ℕ := {n : ℕ | ∃ b₂ : B₂, κ₂ b₂ ∈ S_Q ∧ toNat (κ₂ b₂) = n}
  let X_R : Set ℕ := {n : ℕ | ∃ b₁ : B₁, κ₁ b₁ ∈ S_Q ∧ toNat (κ₁ b₁) = n}
  have hqS : ∀ q ∈ Ξ₀, q.1.varFinset ⊆ S_Q ∧ q.2.varFinset ⊆ S_Q := fun q hq ↦
    ⟨fun _ hm ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_union_left _ hm⟩),
     fun _ hm ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_union_right _ hm⟩)⟩
  let Γ := applyFormTransSet Δ Γ_eq; let Ψ := applyFormTransSet Δ Ψ_eq
  have hΓvar : ∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X_L := fun _ hγ ↦
    varFinset_applyFormTransSet_relabel_subset (fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqΞ, t₁, t₂, _, hqeq⟩
      exact ⟨(hqS q hqΞ).1, (hqS q hqΞ).2, t₁, t₂, hqeq⟩) hγ
  have hΨvar : ∀ σ ∈ Ψ, (σ.varFinset : Set ℕ) ⊆ X_R := fun _ hσ ↦
    varFinset_applyFormTransSet_relabel_subset (fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqΞ, t₁, t₂, _, hqeq⟩
      exact ⟨(hqS q hqΞ).1, (hqS q hqΞ).2, t₁, t₂, hqeq⟩) hσ
  have haS : κ₁ a ∈ S_Q := Finset.mem_union_left _ (Finset.mem_insert_self (κ₁ a) _)
  have hbS : κ₁ b ∈ S_Q :=
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self (κ₁ b)))
  have hEnt : S.EntailsSet (Γ ∪ Ψ) (applyFormTrans Δ (.var i) (.var j)) := by
    rw [← applyFormTransSet_union]; exact (hpair.alg2 _ (.var i, .var j)).mp (hEq.mono hΘ_sub)
  rcases maehara_applyFormTrans hmae hΓvar hΨvar ⟨a, haS, rfl⟩ ⟨b, hbS, rfl⟩ hEnt with
    ⟨P, hPvar, hΓP, hPΨ⟩
  let v₁ : ℕ → B₁ := fun n ↦ if hn : n ∈ X_R then Classical.choose hn else a
  have hv₁_eq : ∀ b₁ : B₁, κ₁ b₁ ∈ S_Q → v₁ (toNat (κ₁ b₁)) = b₁ := fun b₁ hb₁S ↦ by
    have hn : toNat (κ₁ b₁) ∈ X_R := ⟨b₁, hb₁S, rfl⟩; simp only [v₁, hn, ↓reduceDIte]
    exact hκ₁ (htoNat_inj _ (Classical.choose_spec hn).1 _ hb₁S (Classical.choose_spec hn).2)
  have hv₁_τP : ∀ q ∈ applyEqTransSet τ P, q.1.realize v₁ = q.2.realize v₁ := by
    by_cases hPemp : P = ∅
    · subst hPemp; simp
    · obtain ⟨π₀, hπ₀⟩ := Set.nonempty_iff_ne_empty.mpr hPemp
      have hneA₀ : Nonempty A₀ := by
        by_cases hXLRe : (X_L ∩ X_R).Nonempty
        · rcases hXLRe with ⟨n, ⟨b₂, hb₂S, hb₂n⟩, ⟨b₁, hb₁S, hb₁n⟩⟩
          exact let ⟨a₀, _⟩ := hmatch b₁ b₂ (htoNat_inj _ hb₁S _ hb₂S (hb₁n.trans hb₂n.symm))
            ⟨a₀⟩
        · exact nonempty_of_varFinset_eq_empty π₀ (Finset.eq_empty_iff_forall_notMem.mpr
            fun n hn ↦ hXLRe ⟨n, hPvar π₀ hπ₀ hn⟩)
      let a₀_def : A₀ := Classical.choice hneA₀
      let v₀ : ℕ → A₀ := fun n ↦ if hn : n ∈ X_L ∩ X_R then
        Classical.choose (hmatch _ _ (htoNat_inj _ (Classical.choose_spec hn.2).1 _
          (Classical.choose_spec hn.1).1 ((Classical.choose_spec hn.2).2.trans
            (Classical.choose_spec hn.1).2.symm))) else a₀_def
      let v₂ : ℕ → B₂ := fun n ↦ if hn : n ∈ X_L then Classical.choose hn else fR a₀_def
      have hv₂_eq : ∀ b₂ : B₂, κ₂ b₂ ∈ S_Q → v₂ (toNat (κ₂ b₂)) = b₂ := fun b₂ hb₂S ↦ by
        have hn : toNat (κ₂ b₂) ∈ X_L := ⟨b₂, hb₂S, rfl⟩; simp only [v₂, hn, ↓reduceDIte]
        exact hκ₂ (htoNat_inj _ (Classical.choose_spec hn).1 _ hb₂S (Classical.choose_spec hn).2)
      have hv₂_Γ : ∀ p ∈ Γ_eq, p.1.realize v₂ = p.2.realize v₂ := by
        rintro _ ⟨q, hq, rfl⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hq) with ⟨hqΞ, t₁, t₂, htId, hqeq⟩
        exact realize_relabel_toNat_pair hv₂_eq (hqS q hqΞ).1 (hqS q hqΞ).2 htId hqeq
      have hv_match : ∀ n ∈ X_L ∩ X_R, v₁ n = fL (v₀ n) ∧ v₂ n = fR (v₀ n) := fun n hn ↦ by
        simp only [v₀, hn, ↓reduceDIte]
        have hspec := Classical.choose_spec (hmatch _ _ (htoNat_inj _
          (Classical.choose_spec hn.2).1 _ (Classical.choose_spec hn.1).1
          ((Classical.choose_spec hn.2).2.trans (Classical.choose_spec hn.1).2.symm)))
        exact ⟨(by simp [v₁, hn.2] : v₁ n = _).trans hspec.1.symm,
          (by simp [v₂, hn.1] : v₂ n = _).trans hspec.2.symm⟩
      have hv₀_τP := sat_applyEqTransSet_of_injective fR.toHom fR.injective hPvar
        (fun n hn ↦ (hv_match n hn).2) fun q hq ↦ ((hpair.hasAlgSemantics.entailsSet_iff).mp
          hΓP) q hq B₂ hB₂ v₂ ((alg4_sat_pair hpair (subset_equivAlgSemantics K hB₂)).mp hv₂_Γ)
      intro q hq
      rcases mem_applyEqTransSet_iff.mp hq with ⟨π, hπ, hqπ⟩
      rcases mem_applyEqTrans_iff.mp hqπ with ⟨e, he, rfl⟩
      have hπ_eq₁ : π.realize v₁ = fL (π.realize v₀) := by
        rw [← HomClass.realize_term fL]
        exact realize_eq_of_varFinset π (v₁ := v₁) (v₂ := fL ∘ v₀)
          fun n hn ↦ (hv_match n (hPvar π hπ hn)).1
      have heq₁ := congrArg fL (hv₀_τP (substEq1 e π)
        (mem_applyEqTransSet_iff.mpr ⟨π, hπ, ⟨e, he, rfl⟩⟩))
      rw [substEq1_fst, substEq1_snd, Term.realize_subst, Term.realize_subst, hπ_eq₁]
      rw [substEq1_fst, substEq1_snd, Term.realize_subst, Term.realize_subst] at heq₁
      change fL (e.1.realize (fun _ : Fin 1 ↦ π.realize v₀)) =
        fL (e.2.realize (fun _ : Fin 1 ↦ π.realize v₀)) at heq₁
      rw [← HomClass.realize_term fL, ← HomClass.realize_term fL] at heq₁; exact heq₁
  have hv₁_Ψeq : ∀ p ∈ Ψ_eq, p.1.realize v₁ = p.2.realize v₁ := by
    rintro _ ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hq) with ⟨hqΞ, t₁, t₂, htId, hqeq⟩
    exact realize_relabel_toNat_pair hv₁_eq (hqS q hqΞ).1 (hqS q hqΞ).2 htId hqeq
  have hv₁_τPΨ : ∀ q ∈ applyEqTransSet τ (P ∪ Ψ), q.1.realize v₁ = q.2.realize v₁ := by
    rw [applyEqTransSet_union]; rintro q (hq | hq)
    · exact hv₁_τP q hq
    · exact (alg4_sat_pair hpair (subset_equivAlgSemantics K hB₁)).mp hv₁_Ψeq q hq
  have hv₁_ij : v₁ i = v₁ j := sat_eq_of_entails_alg4 hpair hB₁ hPΨ hv₁_τPΨ
  rwa [hv₁_eq a haS, hv₁_eq b hbS] at hv₁_ij

/-- **Maehara interpolation implies amalgamation (`Maehara → AP`)**: if `S` is finitary with an
algebraizing pair `(τ, Δ)` (`Δ` finite) over `K : Set (Bundled.{max u w} L.Structure)` closed
under `equivAlgSemantics`, then `HasMaeharaInterpolation S` implies `Amalgamation K`. -/
theorem HasAlgebraizingPair.amalgamation_of_hasMaeharaInterpolation [L.IsAlgebraic]
    {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hfin : S.IsFinitary) (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, max u w, max u w} K ⊆ K)
    (hmae : HasMaeharaInterpolation S) : Amalgamation K := by
  classical
  intro A₀ A₁ A₂ f₁ f₂ _ h₁ h₂
  let Q : Type (max u w) := (A₀ ⊕ {b₁ : A₁ // b₁ ∉ Set.range f₁}) ⊕ {b₂ : A₂ // b₂ ∉ Set.range f₂}
  let ι₁ : A₁ → Q := fun a₁ ↦ if h : a₁ ∈ Set.range f₁
    then Sum.inl (Sum.inl (Classical.choose h)) else Sum.inl (Sum.inr ⟨a₁, h⟩)
  let ι₂ : A₂ → Q := fun a₂ ↦ if h : a₂ ∈ Set.range f₂
    then Sum.inl (Sum.inl (Classical.choose h)) else Sum.inr ⟨a₂, h⟩
  have hι₁_f₁ : ∀ a₀ : A₀, ι₁ (f₁ a₀) = Sum.inl (Sum.inl a₀) := fun a₀ ↦ by
    have h : f₁ a₀ ∈ Set.range f₁ := ⟨a₀, rfl⟩; simp only [ι₁, h, ↓reduceDIte]
    exact congrArg (Sum.inl ∘ Sum.inl) (f₁.injective (Classical.choose_spec h))
  have hι₂_f₂ : ∀ a₀ : A₀, ι₂ (f₂ a₀) = Sum.inl (Sum.inl a₀) := fun a₀ ↦ by
    have h : f₂ a₀ ∈ Set.range f₂ := ⟨a₀, rfl⟩; simp only [ι₂, h, ↓reduceDIte]
    exact congrArg (Sum.inl ∘ Sum.inl) (f₂.injective (Classical.choose_spec h))
  have hι₁_inj : Function.Injective ι₁ := fun x y hxy ↦ by
    by_cases hx : x ∈ Set.range f₁ <;> by_cases hy : y ∈ Set.range f₁ <;>
      simp only [ι₁, hx, hy, ↓reduceDIte] at hxy
    · rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, Sum.inl.inj (Sum.inl.inj hxy)]
    · cases Sum.inl.inj hxy
    · cases Sum.inl.inj hxy
    · exact congrArg Subtype.val (Sum.inr.inj (Sum.inl.inj hxy))
  have hι₂_inj : Function.Injective ι₂ := fun x y hxy ↦ by
    by_cases hx : x ∈ Set.range f₂ <;> by_cases hy : y ∈ Set.range f₂ <;>
      simp only [ι₂, hx, hy, ↓reduceDIte] at hxy
    · rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, Sum.inl.inj (Sum.inl.inj hxy)]
    · cases hxy
    · cases hxy
    · exact congrArg Subtype.val (Sum.inr.inj hxy)
  have hmatch₁₂ : ∀ (a₁ : A₁) (a₂ : A₂), ι₁ a₁ = ι₂ a₂ → ∃ a₀ : A₀, f₁ a₀ = a₁ ∧ f₂ a₀ = a₂ :=
    fun a₁ a₂ h ↦ by
      by_cases h₁r : a₁ ∈ Set.range f₁ <;> by_cases h₂r : a₂ ∈ Set.range f₂ <;>
        simp only [ι₁, ι₂, h₁r, h₂r, ↓reduceDIte] at h
      · exact ⟨Classical.choose h₁r, Classical.choose_spec h₁r,
          (Sum.inl.inj (Sum.inl.inj h)) ▸ Classical.choose_spec h₂r⟩
      · cases h
      · cases Sum.inl.inj h
      · cases h
  have hmatch₂₁ : ∀ (a₂ : A₂) (a₁ : A₁), ι₂ a₂ = ι₁ a₁ → ∃ a₀ : A₀, f₂ a₀ = a₂ ∧ f₁ a₀ = a₁ :=
    fun a₂ a₁ h ↦ let ⟨a₀, ha₁, ha₂⟩ := hmatch₁₂ a₁ a₂ h.symm; ⟨a₀, ha₂, ha₁⟩
  let D₁ : Set (L.Term Q × L.Term Q) := {p | ∃ t₁ t₂ : L.Term A₁,
    t₁.realize id = t₂.realize id ∧ p = (t₁.relabel ι₁, t₂.relabel ι₁)}
  let D₂ : Set (L.Term Q × L.Term Q) := {p | ∃ t₁ t₂ : L.Term A₂,
    t₁.realize id = t₂.realize id ∧ p = (t₁.relabel ι₂, t₂.relabel ι₂)}
  let θ := relCongruences.conGenSet hsub (L.Term Q) (D₁ ∪ D₂)
  let D : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) θ.1.Quotient
  have hθ_eq : θ.1 = (relCongruences.conGenSetEquivAlg K (L.Term Q) (D₁ ∪ D₂)).1 :=
    relCongruences.conGen_val_eq_conGenSetEquivAlg hsub (L.Term Q) _
  let mkHom : ∀ {B : Type (max u w)} [L.Structure B] (ι : B → Q),
      (∀ p, (∃ t₁ t₂ : L.Term B, t₁.realize id = t₂.realize id ∧
        p = (t₁.relabel ι, t₂.relabel ι)) → p ∈ D₁ ∪ D₂) → B →[L] D := fun ι hmem ↦
    { toFun := fun b ↦ θ.1.quotMk (.var (ι b))
      map_fun' := fun {n} fn x ↦ (θ.1.quotMk_eq_iff.mpr (((relCongruences.conGenSet_le_iff
        (hsub := hsub)).mp (le_refl θ)) _ (hmem _ ⟨.var (Structure.funMap fn x),
          .func fn (fun i ↦ .var (x i)), by simp, rfl⟩))).trans
        (θ.1.quotMk.map_fun fn (fun i ↦ .var (ι (x i))))
      map_rel' := fun r ↦ isEmptyElim r }
  let g₁Hom : A₁ →[L] D := mkHom ι₁ fun _ ↦ Or.inl
  let g₂Hom : A₂ →[L] D := mkHom ι₂ fun _ ↦ Or.inr
  have hg₁_inj : Function.Injective g₁Hom := fun a b hab ↦
    pushout_eval_injective hfin hΔ hpair hmae h₁ h₂ f₁ f₂ ι₁ hι₁_inj ι₂ hι₂_inj
      hmatch₁₂ (D₁ ∪ D₂) rfl a b (hθ_eq ▸ θ.1.quotMk_eq_iff.mp hab)
  have hg₂_inj : Function.Injective g₂Hom := fun a b hab ↦
    pushout_eval_injective hfin hΔ hpair hmae h₂ h₁ f₂ f₁ ι₂ hι₂_inj ι₁ hι₁_inj
      hmatch₂₁ (D₁ ∪ D₂) (Set.union_comm D₁ D₂) a b (hθ_eq ▸ θ.1.quotMk_eq_iff.mp hab)
  refine ⟨D, Embedding.ofInjective hg₁_inj, Embedding.ofInjective hg₂_inj, θ.2,
    Embedding.ext fun a₀ ↦ ?_⟩
  change θ.1.quotMk (.var (ι₁ (f₁ a₀))) = θ.1.quotMk (.var (ι₂ (f₂ a₀)))
  rw [hι₁_f₁ a₀, hι₂_f₂ a₀]

/-- For a finitary finitely equivalential logic `S` with an algebraizing pair `(τ, Δ)` over `K`,
there exists a finite congruence-formula subset `Δ' ⊆ Δ` such that `(τ, Δ')` is also an
algebraizing pair for `S` over `K`. -/
theorem HasAlgebraizingPair.exists_finite_delta_of_isFinitelyEquivalential
    {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hfin : S.IsFinitary) (hfeq : IsFinitelyEquivalential S)
    (hpair : HasAlgebraizingPair S K τ Δ) :
    ∃ Δ' ⊆ Δ, Δ'.Finite ∧ HasAlgebraizingPair S K τ Δ' := by
  rcases hfeq.exists_finite_subset_congruenceFormulas hfin hpair.isCongruenceFormulas with
    ⟨Δ', hΔ'sub, hΔ'fin, hinter, _⟩
  have hinterSet : ∀ Θ, S.Interderivable (applyFormTransSet Δ' Θ) (applyFormTransSet Δ Θ) :=
    fun Θ ↦
      ⟨fun _ hχ ↦ let ⟨e, he, hχe⟩ := mem_applyFormTransSet_iff.mp hχ
        S.mono ((hinter e.1 e.2).1 _ hχe) fun _ hξ ↦ mem_applyFormTransSet_iff.mpr ⟨e, he, hξ⟩,
       fun _ hχ ↦ let ⟨e, he, hχe⟩ := mem_applyFormTransSet_iff.mp hχ
        S.mono ((hinter e.1 e.2).2 _ hχe) fun _ hξ ↦ mem_applyFormTransSet_iff.mpr ⟨e, he, hξ⟩⟩
  refine ⟨Δ', hΔ'sub, hΔ'fin, HasAlgebraizingPair.of_alg2_alg3 (fun Θ e ↦ ?_)
    fun φ ↦ (hpair.alg3 φ).trans (hinterSet (applyEqTrans τ φ)).symm⟩
  rw [hpair.alg2 Θ e]
  exact ⟨fun h ↦ ((hinterSet Θ).1.trans h).trans (hinter e.1 e.2).2,
    fun h ↦ ((hinterSet Θ).2.trans h).trans (hinter e.1 e.2).1⟩

/-- **Full Bridge Equivalence (`Maehara ↔ AP ∧ RCEP`)** for a finitary sentential logic `S` with
an algebraizing pair `(τ, Δ)` (`Δ` finite) over `K` closed under `equivAlgSemantics`. -/
theorem HasAlgebraizingPair.hasMaeharaInterpolation_iff_amalgamation_and_hasRelativeCEP
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hfin : S.IsFinitary) (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, max u w, max u w} K ⊆ K) :
    HasMaeharaInterpolation S ↔ Amalgamation K ∧ HasRelativeCEP K :=
  ⟨fun hmae ↦ ⟨hpair.amalgamation_of_hasMaeharaInterpolation hfin hΔ hsub hmae,
      hpair.hasRelativeCEP_of_hasMaeharaInterpolation hfin hΔ hsub hmae⟩,
   fun ⟨hAP, hCEP⟩ ↦ hpair.hasMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP
      hsub hAP hCEP⟩

/-- Finitary version of the full bridge equivalence `FinitaryMaehara ↔ AP ∧ RCEP`. -/
theorem HasAlgebraizingPair.hasFinitaryMaeharaInterpolation_iff_amalgamation_and_hasRelativeCEP
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hfin : S.IsFinitary) (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, max u w, max u w} K ⊆ K) :
    HasFinitaryMaeharaInterpolation S ↔ Amalgamation K ∧ HasRelativeCEP K := by
  rw [← hpair.hasMaeharaInterpolation_iff_amalgamation_and_hasRelativeCEP hfin hΔ hsub]
  exact ⟨(·.hasMaeharaInterpolation),
    hfin.hasFinitaryMaeharaInterpolation_of_hasMaeharaInterpolation⟩

/-- **Full Bridge Equivalence (`Maehara ↔ AP ∧ RCEP`)** stated directly for a finitary, finitely
equivalential logic `S` and its equivalent algebraic semantics `K`. -/
theorem IsEquivAlgSemantics.hasMaeharaInterpolation_iff_amalgamation_and_hasRelativeCEP
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    (hfin : S.IsFinitary) (hfeq : IsFinitelyEquivalential S) (hK : IsEquivAlgSemantics S K) :
    HasMaeharaInterpolation S ↔ Amalgamation K ∧ HasRelativeCEP K := by
  rcases hK.1 with ⟨τ, Δ, hpair⟩
  rcases hpair.exists_finite_delta_of_isFinitelyEquivalential hfin hfeq with
    ⟨Δ', _, hΔ'fin, hpair'⟩
  exact hpair'.hasMaeharaInterpolation_iff_amalgamation_and_hasRelativeCEP
    hfin hΔ'fin hK.equivAlgSemantics_subset

/-- Finitary version of
`IsEquivAlgSemantics.hasMaeharaInterpolation_iff_amalgamation_and_hasRelativeCEP`. -/
theorem IsEquivAlgSemantics.hasFinitaryMaeharaInterpolation_iff_amalgamation_and_hasRelativeCEP
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    (hfin : S.IsFinitary) (hfeq : IsFinitelyEquivalential S) (hK : IsEquivAlgSemantics S K) :
    HasFinitaryMaeharaInterpolation S ↔ Amalgamation K ∧ HasRelativeCEP K := by
  rw [← hK.hasMaeharaInterpolation_iff_amalgamation_and_hasRelativeCEP hfin hfeq]
  exact ⟨(·.hasMaeharaInterpolation),
    hfin.hasFinitaryMaeharaInterpolation_of_hasMaeharaInterpolation⟩

end MaeharaToAmalgamationAndRCEP

/-! ### 5. Commutative-Ring Separation: Craig Interpolation Without Amalgamation -/

section SeparationCorollaries

/-- `commRingLogic` satisfies finitary Craig interpolation (without side premises). -/
theorem commRingLogic_hasFinitaryCraigInterpolation :
    HasFinitaryCraigInterpolation commRingLogic :=
  fun _ _ _ _ hΓ hφ hent ↦ commRingLogic_craig_property hΓ hφ hent

/-- `commRingLogic` satisfies Craig interpolation (without side premises). -/
theorem commRingLogic_hasCraigInterpolation : HasCraigInterpolation commRingLogic :=
  commRingLogic_hasFinitaryCraigInterpolation.hasCraigInterpolation

/-- `commRingClass.{w}` fails the amalgamation property (`AP`). -/
theorem not_amalgamation_commRingClass : ¬ Amalgamation commRingClass.{w} :=
  commRingClass_not_amalgamation.{w}

/-- `commRingLogic` fails Maehara interpolation (with side premises). -/
theorem not_hasMaeharaInterpolation_commRingLogic : ¬ HasMaeharaInterpolation commRingLogic :=
  fun h ↦ commRingLogic_not_maehara_property fun X₁ X₂ Γ Ψ φ _ hΓ hΨ hφ hent ↦
    h X₁ X₂ Γ Ψ φ hΓ hΨ hφ hent

/-- `commRingLogic` fails finitary Maehara interpolation (with side premises). -/
theorem not_hasFinitaryMaeharaInterpolation_commRingLogic :
    ¬ HasFinitaryMaeharaInterpolation commRingLogic :=
  fun h ↦ not_hasMaeharaInterpolation_commRingLogic h.hasMaeharaInterpolation

/-- **Counterexample to the converse of `AP → Craig`**: there exists a finitary algebraizable
sentential logic `S` with equivalent algebraic semantics `K` such that `S` has finitary Craig
interpolation while `K` fails the amalgamation property. -/
theorem exists_isEquivAlgSemantics_craig_not_amalgamation :
    ∃ (L : Language.{0, 0}) (S : SententialLogic L) (K : Set (Bundled.{w} L.Structure)),
      S.IsFinitary ∧ IsEquivAlgSemantics S K ∧
        HasFinitaryCraigInterpolation S ∧ ¬ Amalgamation K :=
  ⟨Language.ring, commRingLogic, commRingClass.{w}, isFinitary_commRingLogic,
    isEquivAlgSemantics_commRingLogic, commRingLogic_hasFinitaryCraigInterpolation,
    not_amalgamation_commRingClass⟩

end SeparationCorollaries

end FirstOrder.Language
