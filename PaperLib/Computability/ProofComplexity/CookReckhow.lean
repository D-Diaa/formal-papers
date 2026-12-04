module

public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition
public import PaperLib.Computability.Complexity.KarpReduction.Basic

/-!
# Cook--Reckhow Proof Systems and Polynomial Simulations

This module formalizes abstract proof maps (`ProofComplexity.IsAbstractProofMap`),
Cook--Reckhow proof systems (`ProofComplexity.IsCookReckhowProofMap`), unbounded and
polynomial-size simulations (`ProofComplexity.Simulates`, `ProofComplexity.PolySizeSimulates`,
`ProofComplexity.PolySizeEquiv`), and polynomial-time (`p`-) simulations and `p`-equivalence
(`ProofComplexity.PSimulates`, `ProofComplexity.PEquiv`) on binary proof maps `f : List Bool → α`,
together with their preorder and equivalence laws, polynomial proof-length bounds for
`p`-simulations, and a concrete non-vacuity witness. All results are proved under standard Lean
axioms.

## Main declarations

- `ProofComplexity.IsAbstractProofMap`, `ProofComplexity.IsCookReckhowProofMap`: soundness and
  completeness (`Set.range f = L`) and polynomial-time verifiability for proof maps `f : β → α`
  and `f : List Bool → α` (Cook 1975; Reckhow 1976).
- `ProofComplexity.Simulates`, `ProofComplexity.PolySizeSimulates`,
  `ProofComplexity.PolySizeEquiv`: unbounded simulation, polynomial-size simulation, and
  polynomial-size equivalence on proof maps.
- `ProofComplexity.PSimulates`, `ProofComplexity.PEquiv`: polynomial simulation (`p`-simulation)
  and `p`-equivalence on binary proof maps `List Bool → α`.
- `ProofComplexity.Simulates.refl`, `ProofComplexity.Simulates.trans`,
  `ProofComplexity.PolySizeSimulates.refl`, `ProofComplexity.PolySizeSimulates.trans`,
  `ProofComplexity.PolySizeSimulates.toSimulates`, `ProofComplexity.PolySizeEquiv.refl`,
  `ProofComplexity.PolySizeEquiv.symm`, `ProofComplexity.PolySizeEquiv.trans`,
  `ProofComplexity.PSimulates.refl`, `ProofComplexity.PSimulates.trans`,
  `ProofComplexity.PSimulates.toSimulates`, `ProofComplexity.PSimulates.exists_poly_length_bound`,
  `ProofComplexity.PSimulates.toPolySizeSimulates`, `ProofComplexity.PEquiv.refl`,
  `ProofComplexity.PEquiv.symm`, `ProofComplexity.PEquiv.trans`,
  `ProofComplexity.PEquiv.toPolySizeEquiv`: preorder, equivalence, and polynomial-length comparison
  theorems.
- `ProofComplexity.trivialTrueProofMap`, `ProofComplexity.exists_cookReckhowProofMap_pEquiv_self`:
  concrete non-vacuity witness for Cook--Reckhow proof systems.
-/

public section

namespace ProofComplexity

/-- A map `f : β → α` is an abstract proof system for a target language `L : Set α` when its
image equals `L`, i.e., `f` is sound (`∀ π, f π ∈ L`) and complete (`∀ x ∈ L, ∃ π, f π = x`). -/
@[expose] def IsAbstractProofMap {α : Type*} {β : Type*} (L : Set α) (f : β → α) : Prop :=
  (∀ π, f π ∈ L) ∧ ∀ x ∈ L, ∃ π, f π = x

/-- Definitional unfolding of `ProofComplexity.IsAbstractProofMap`. -/
theorem isAbstractProofMap_def {α : Type*} {β : Type*} (L : Set α) (f : β → α) :
    IsAbstractProofMap L f = ((∀ π, f π ∈ L) ∧ ∀ x ∈ L, ∃ π, f π = x) := rfl

/-- Characterization of `IsAbstractProofMap` via `Set.range f = L`. -/
@[simp, grind =] theorem isAbstractProofMap_iff_range {α : Type*} {β : Type*}
    {L : Set α} {f : β → α} :
    IsAbstractProofMap L f ↔ Set.range f = L := by
  rw [isAbstractProofMap_def, Set.ext_iff]
  exact ⟨fun ⟨hs, hc⟩ x ↦ ⟨by rintro ⟨π, rfl⟩; exact hs π, hc x⟩,
    fun h ↦ ⟨fun π ↦ (h (f π)).mp ⟨π, rfl⟩, fun x hx ↦ (h x).mpr hx⟩⟩

/-- A map `f : List Bool → α` is a Cook--Reckhow proof system for `L : Set α` relative to a
binary encoding `ea : α → List Bool` (Cook 1975; Reckhow 1976) when `f` is computable in
deterministic polynomial time and `Set.range f = L`. -/
@[expose] def IsCookReckhowProofMap {α : Type} (ea : α → List Bool) (L : Set α)
    (f : List Bool → α) : Prop :=
  Computability.ComputableInPolyTime (id : List Bool → List Bool) ea f ∧ IsAbstractProofMap L f

/-- Definitional unfolding of `ProofComplexity.IsCookReckhowProofMap`. -/
theorem isCookReckhowProofMap_def {α : Type} (ea : α → List Bool) (L : Set α)
    (f : List Bool → α) :
    IsCookReckhowProofMap ea L f =
      (Computability.ComputableInPolyTime (id : List Bool → List Bool) ea f ∧
        IsAbstractProofMap L f) := rfl

/-- Characterization of `IsCookReckhowProofMap` via polynomial-time computability and surjectivity
onto `L`. -/
@[simp, grind =] theorem isCookReckhowProofMap_iff {α : Type} {ea : α → List Bool}
    {L : Set α} {f : List Bool → α} :
    IsCookReckhowProofMap ea L f ↔
      Computability.ComputableInPolyTime (id : List Bool → List Bool) ea f ∧ Set.range f = L := by
  rw [isCookReckhowProofMap_def, isAbstractProofMap_iff_range]

/-- Unbounded simulation between proof maps `f₁ : β₁ → α` and `f₂ : β₂ → α`: `Simulates f₁ f₂`
(`f₁ ≤ f₂`) holds when some translation `h : β₁ → β₂` satisfies `f₂ (h π) = f₁ π` for all `π`.
-/
@[expose] def Simulates {α : Type*} {β₁ : Type*} {β₂ : Type*}
    (f₁ : β₁ → α) (f₂ : β₂ → α) : Prop :=
  ∃ h : β₁ → β₂, ∀ π, f₂ (h π) = f₁ π

/-- Definitional unfolding of `ProofComplexity.Simulates`. -/
theorem simulates_def {α : Type*} {β₁ : Type*} {β₂ : Type*}
    (f₁ : β₁ → α) (f₂ : β₂ → α) :
    Simulates f₁ f₂ = (∃ h : β₁ → β₂, ∀ π, f₂ (h π) = f₁ π) := rfl

/-- Equivalence characterization of `ProofComplexity.Simulates`. -/
@[simp, grind =] theorem simulates_iff {α : Type*} {β₁ : Type*} {β₂ : Type*}
    {f₁ : β₁ → α} {f₂ : β₂ → α} :
    Simulates f₁ f₂ ↔ ∃ h : β₁ → β₂, ∀ π, f₂ (h π) = f₁ π := Iff.rfl

/-- Polynomial-size simulation between proof maps `f₁ : β₁ → α` and `f₂ : β₂ → α` equipped with
proof-size measures `sz₁ : β₁ → ℕ` and `sz₂ : β₂ → ℕ`: `PolySizeSimulates sz₁ sz₂ f₁ f₂` holds
when there exist a translation `h : β₁ → β₂` and a polynomial `p : Polynomial ℕ` such that
`f₂ (h π) = f₁ π` and `sz₂ (h π) ≤ p.eval (sz₁ π)` for all `π`. -/
@[expose] def PolySizeSimulates {α : Type*} {β₁ : Type*} {β₂ : Type*}
    (sz₁ : β₁ → ℕ) (sz₂ : β₂ → ℕ) (f₁ : β₁ → α) (f₂ : β₂ → α) : Prop :=
  ∃ (h : β₁ → β₂) (p : Polynomial ℕ),
    (∀ π, f₂ (h π) = f₁ π) ∧ ∀ π, sz₂ (h π) ≤ p.eval (sz₁ π)

/-- Definitional unfolding of `ProofComplexity.PolySizeSimulates`. -/
theorem polySizeSimulates_def {α : Type*} {β₁ : Type*} {β₂ : Type*}
    (sz₁ : β₁ → ℕ) (sz₂ : β₂ → ℕ) (f₁ : β₁ → α) (f₂ : β₂ → α) :
    PolySizeSimulates sz₁ sz₂ f₁ f₂ =
      (∃ (h : β₁ → β₂) (p : Polynomial ℕ),
        (∀ π, f₂ (h π) = f₁ π) ∧ ∀ π, sz₂ (h π) ≤ p.eval (sz₁ π)) := rfl

/-- Equivalence characterization of `ProofComplexity.PolySizeSimulates`. -/
@[simp, grind =] theorem polySizeSimulates_iff {α : Type*} {β₁ : Type*} {β₂ : Type*}
    {sz₁ : β₁ → ℕ} {sz₂ : β₂ → ℕ} {f₁ : β₁ → α} {f₂ : β₂ → α} :
    PolySizeSimulates sz₁ sz₂ f₁ f₂ ↔
      ∃ (h : β₁ → β₂) (p : Polynomial ℕ),
        (∀ π, f₂ (h π) = f₁ π) ∧ ∀ π, sz₂ (h π) ≤ p.eval (sz₁ π) := Iff.rfl

/-- Mutual polynomial-size simulation equivalence between proof maps `f₁` and `f₂` relative to
size measures `sz₁ : β₁ → ℕ` and `sz₂ : β₂ → ℕ`. -/
@[expose] def PolySizeEquiv {α : Type*} {β₁ : Type*} {β₂ : Type*}
    (sz₁ : β₁ → ℕ) (sz₂ : β₂ → ℕ) (f₁ : β₁ → α) (f₂ : β₂ → α) : Prop :=
  PolySizeSimulates sz₁ sz₂ f₁ f₂ ∧ PolySizeSimulates sz₂ sz₁ f₂ f₁

/-- Definitional unfolding of `ProofComplexity.PolySizeEquiv`. -/
theorem polySizeEquiv_def {α : Type*} {β₁ : Type*} {β₂ : Type*}
    (sz₁ : β₁ → ℕ) (sz₂ : β₂ → ℕ) (f₁ : β₁ → α) (f₂ : β₂ → α) :
    PolySizeEquiv sz₁ sz₂ f₁ f₂ =
      (PolySizeSimulates sz₁ sz₂ f₁ f₂ ∧ PolySizeSimulates sz₂ sz₁ f₂ f₁) := rfl

/-- Equivalence characterization of `ProofComplexity.PolySizeEquiv`. -/
@[simp, grind =] theorem polySizeEquiv_iff {α : Type*} {β₁ : Type*} {β₂ : Type*}
    {sz₁ : β₁ → ℕ} {sz₂ : β₂ → ℕ} {f₁ : β₁ → α} {f₂ : β₂ → α} :
    PolySizeEquiv sz₁ sz₂ f₁ f₂ ↔
      PolySizeSimulates sz₁ sz₂ f₁ f₂ ∧ PolySizeSimulates sz₂ sz₁ f₂ f₁ := Iff.rfl

/-- Polynomial simulation (`p`-simulation; Cook 1975, Reckhow 1976, Krajíček--Pudlák 1989):
`PSimulates f₁ f₂` (`f₁ ≤_p f₂`) holds when there exists a deterministic polynomial-time
proof translation `h : List Bool → List Bool` satisfying `f₂ (h π) = f₁ π` for all `π`. -/
@[expose] def PSimulates {α : Type} (f₁ f₂ : List Bool → α) : Prop :=
  ∃ h : List Bool → List Bool,
    Computability.ComputableInPolyTime id id h ∧ ∀ π, f₂ (h π) = f₁ π

/-- Definitional unfolding of `ProofComplexity.PSimulates`. -/
theorem pSimulates_def {α : Type} (f₁ f₂ : List Bool → α) :
    PSimulates f₁ f₂ =
      (∃ h : List Bool → List Bool,
        Computability.ComputableInPolyTime id id h ∧ ∀ π, f₂ (h π) = f₁ π) := rfl

/-- Equivalence characterization of `ProofComplexity.PSimulates`. -/
@[simp, grind =] theorem pSimulates_iff {α : Type} {f₁ f₂ : List Bool → α} :
    PSimulates f₁ f₂ ↔
      ∃ h : List Bool → List Bool,
        Computability.ComputableInPolyTime id id h ∧ ∀ π, f₂ (h π) = f₁ π := Iff.rfl

/-- Polynomial equivalence (`p`-equivalence; `f₁ ≡_p f₂`): mutual polynomial simulation
`PSimulates f₁ f₂ ∧ PSimulates f₂ f₁` between binary proof maps. -/
@[expose] def PEquiv {α : Type} (f₁ f₂ : List Bool → α) : Prop :=
  PSimulates f₁ f₂ ∧ PSimulates f₂ f₁

/-- Definitional unfolding of `ProofComplexity.PEquiv`. -/
theorem pEquiv_def {α : Type} (f₁ f₂ : List Bool → α) :
    PEquiv f₁ f₂ = (PSimulates f₁ f₂ ∧ PSimulates f₂ f₁) := rfl

/-- Equivalence characterization of `ProofComplexity.PEquiv`. -/
@[simp, grind =] theorem pEquiv_iff {α : Type} {f₁ f₂ : List Bool → α} :
    PEquiv f₁ f₂ ↔ PSimulates f₁ f₂ ∧ PSimulates f₂ f₁ := Iff.rfl

/-- Reflexivity of unbounded simulation on proof maps. -/
theorem Simulates.refl {α : Type*} {β : Type*} (f : β → α) : Simulates f f :=
  ⟨id, fun _ ↦ rfl⟩

/-- Transitivity of unbounded simulation on proof maps. -/
theorem Simulates.trans {α : Type*} {β₁ : Type*} {β₂ : Type*} {β₃ : Type*}
    {f₁ : β₁ → α} {f₂ : β₂ → α} {f₃ : β₃ → α}
    (h₁₂ : Simulates f₁ f₂) (h₂₃ : Simulates f₂ f₃) : Simulates f₁ f₃ := by
  rcases h₁₂ with ⟨h₁, hv₁⟩
  rcases h₂₃ with ⟨h₂, hv₂⟩
  exact ⟨h₂ ∘ h₁, fun π ↦ by simp only [Function.comp_apply, hv₂, hv₁]⟩

/-- Reflexivity of polynomial-size simulation on proof maps. -/
theorem PolySizeSimulates.refl {α : Type*} {β : Type*} (sz : β → ℕ) (f : β → α) :
    PolySizeSimulates sz sz f f :=
  ⟨id, Polynomial.X, fun _ ↦ rfl, fun π ↦ by simp⟩

/-- Transitivity of polynomial-size simulation on proof maps, composing the witness translators
and bounding polynomials. -/
theorem PolySizeSimulates.trans {α : Type*} {β₁ : Type*} {β₂ : Type*} {β₃ : Type*}
    {sz₁ : β₁ → ℕ} {sz₂ : β₂ → ℕ} {sz₃ : β₃ → ℕ}
    {f₁ : β₁ → α} {f₂ : β₂ → α} {f₃ : β₃ → α}
    (h₁₂ : PolySizeSimulates sz₁ sz₂ f₁ f₂) (h₂₃ : PolySizeSimulates sz₂ sz₃ f₂ f₃) :
    PolySizeSimulates sz₁ sz₃ f₁ f₃ := by
  rcases h₁₂ with ⟨h₁, p₁, hv₁, hs₁⟩
  rcases h₂₃ with ⟨h₂, p₂, hv₂, hs₂⟩
  refine ⟨h₂ ∘ h₁, p₂.comp p₁, fun π ↦ by simp only [Function.comp_apply, hv₂, hv₁], fun π ↦ ?_⟩
  exact (hs₂ (h₁ π)).trans
    ((p₂.monotone_eval_nat (hs₁ π)).trans (by rw [Polynomial.eval_comp]))

/-- Every polynomial-size simulation forgets its size bound to yield an unbounded simulation. -/
theorem PolySizeSimulates.toSimulates {α : Type*} {β₁ : Type*} {β₂ : Type*}
    {sz₁ : β₁ → ℕ} {sz₂ : β₂ → ℕ} {f₁ : β₁ → α} {f₂ : β₂ → α}
    (h₁₂ : PolySizeSimulates sz₁ sz₂ f₁ f₂) : Simulates f₁ f₂ :=
  let ⟨h, _, hv, _⟩ := h₁₂
  ⟨h, hv⟩

/-- Reflexivity of polynomial-size equivalence on proof maps. -/
theorem PolySizeEquiv.refl {α : Type*} {β : Type*} (sz : β → ℕ) (f : β → α) :
    PolySizeEquiv sz sz f f :=
  ⟨PolySizeSimulates.refl sz f, PolySizeSimulates.refl sz f⟩

/-- Symmetry of polynomial-size equivalence on proof maps. -/
theorem PolySizeEquiv.symm {α : Type*} {β₁ : Type*} {β₂ : Type*}
    {sz₁ : β₁ → ℕ} {sz₂ : β₂ → ℕ} {f₁ : β₁ → α} {f₂ : β₂ → α}
    (h₁₂ : PolySizeEquiv sz₁ sz₂ f₁ f₂) : PolySizeEquiv sz₂ sz₁ f₂ f₁ :=
  ⟨h₁₂.2, h₁₂.1⟩

/-- Transitivity of polynomial-size equivalence on proof maps. -/
theorem PolySizeEquiv.trans {α : Type*} {β₁ : Type*} {β₂ : Type*} {β₃ : Type*}
    {sz₁ : β₁ → ℕ} {sz₂ : β₂ → ℕ} {sz₃ : β₃ → ℕ}
    {f₁ : β₁ → α} {f₂ : β₂ → α} {f₃ : β₃ → α}
    (h₁₂ : PolySizeEquiv sz₁ sz₂ f₁ f₂) (h₂₃ : PolySizeEquiv sz₂ sz₃ f₂ f₃) :
    PolySizeEquiv sz₁ sz₃ f₁ f₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Reflexivity of polynomial simulation (`p`-simulation) on binary proof maps. -/
theorem PSimulates.refl {α : Type} (f : List Bool → α) : PSimulates f f :=
  ⟨id, Computability.computableInPolyTime_id id, fun _ ↦ rfl⟩

/-- Transitivity of polynomial simulation (`p`-simulation) on binary proof maps, composing the
polynomial-time proof translators. -/
theorem PSimulates.trans {α : Type} {f₁ f₂ f₃ : List Bool → α}
    (h₁₂ : PSimulates f₁ f₂) (h₂₃ : PSimulates f₂ f₃) : PSimulates f₁ f₃ := by
  rcases h₁₂ with ⟨h₁, hp₁, hv₁⟩
  rcases h₂₃ with ⟨h₂, hp₂, hv₂⟩
  exact ⟨h₂ ∘ h₁, hp₁.comp hp₂, fun π ↦ by simp only [Function.comp_apply, hv₂, hv₁]⟩

/-- Every `p`-simulation between binary proof maps induces an unbounded simulation. -/
theorem PSimulates.toSimulates {α : Type} {f₁ f₂ : List Bool → α} (h₁₂ : PSimulates f₁ f₂) :
    Simulates f₁ f₂ :=
  let ⟨h, _, hv⟩ := h₁₂
  ⟨h, hv⟩

/-- Every `p`-simulation between binary proof maps admits a polynomial upper bound on translated
proof lengths in terms of input proof lengths. -/
theorem PSimulates.exists_poly_length_bound {α : Type} {f₁ f₂ : List Bool → α}
    (hsim : PSimulates f₁ f₂) :
    ∃ (h : List Bool → List Bool) (p : Polynomial ℕ),
      (∀ π, f₂ (h π) = f₁ π) ∧ ∀ π, (h π).length ≤ p.eval π.length := by
  rcases hsim with ⟨h, hp, hv⟩
  rcases hp.exists_output_length_poly with ⟨B, hB⟩
  exact ⟨h, B, hv, hB⟩

/-- Every `p`-simulation between binary proof maps induces a polynomial-size simulation with
respect to bit-length `List.length`. -/
theorem PSimulates.toPolySizeSimulates {α : Type} {f₁ f₂ : List Bool → α}
    (hsim : PSimulates f₁ f₂) :
    PolySizeSimulates List.length List.length f₁ f₂ :=
  hsim.exists_poly_length_bound

/-- Reflexivity of `p`-equivalence on binary proof maps. -/
theorem PEquiv.refl {α : Type} (f : List Bool → α) : PEquiv f f :=
  ⟨PSimulates.refl f, PSimulates.refl f⟩

/-- Symmetry of `p`-equivalence on binary proof maps. -/
theorem PEquiv.symm {α : Type} {f₁ f₂ : List Bool → α} (h₁₂ : PEquiv f₁ f₂) : PEquiv f₂ f₁ :=
  ⟨h₁₂.2, h₁₂.1⟩

/-- Transitivity of `p`-equivalence on binary proof maps. -/
theorem PEquiv.trans {α : Type} {f₁ f₂ f₃ : List Bool → α}
    (h₁₂ : PEquiv f₁ f₂) (h₂₃ : PEquiv f₂ f₃) : PEquiv f₁ f₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Every `p`-equivalence between binary proof maps induces a polynomial-size equivalence with
respect to `List.length`. -/
theorem PEquiv.toPolySizeEquiv {α : Type} {f₁ f₂ : List Bool → α} (heq : PEquiv f₁ f₂) :
    PolySizeEquiv List.length List.length f₁ f₂ :=
  ⟨heq.1.toPolySizeSimulates, heq.2.toPolySizeSimulates⟩

/-- Concrete Cook--Reckhow proof map for the singleton language `{true} : Set Bool` under
`Computability.encodeBool`, verifying every binary string to `true` in constant time. -/
@[expose] def trivialTrueProofMap : List Bool → Bool := fun _ ↦ true

/-- Definitional unfolding of `trivialTrueProofMap`. -/
theorem trivialTrueProofMap_def : trivialTrueProofMap = fun _ ↦ true := rfl

/-- Evaluation of `trivialTrueProofMap` on any binary string. -/
@[simp, grind =] theorem trivialTrueProofMap_apply (π : List Bool) :
    trivialTrueProofMap π = true := rfl

/-- `trivialTrueProofMap` is a Cook--Reckhow proof system for `{true} : Set Bool`. -/
theorem isCookReckhowProofMap_trivialTrueProofMap :
    IsCookReckhowProofMap Computability.encodeBool ({true} : Set Bool) trivialTrueProofMap :=
  ⟨Computability.computableInPolyTime_const id Computability.encodeBool true,
   fun _ ↦ Set.mem_singleton true,
   fun _ hx ↦ ⟨[], (Set.mem_singleton_iff.mp hx).symm⟩⟩

/-- Non-vacuity witness: there exists a Cook--Reckhow proof system for `{true} : Set Bool`
relative to `Computability.encodeBool` that is `p`-equivalent to itself. -/
theorem exists_cookReckhowProofMap_pEquiv_self :
    ∃ f : List Bool → Bool,
      IsCookReckhowProofMap Computability.encodeBool ({true} : Set Bool) f ∧ PEquiv f f :=
  ⟨trivialTrueProofMap, isCookReckhowProofMap_trivialTrueProofMap,
   PEquiv.refl trivialTrueProofMap⟩

end ProofComplexity
