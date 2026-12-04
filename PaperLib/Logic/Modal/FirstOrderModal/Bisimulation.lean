module

public import PaperLib.Logic.Modal.FirstOrderModal.Semantics

/-!
# Bisimulations, S5-Bisimulations, and Finite-Depth $k$-Bisimulations for $\mathsf{FOM}^1$

This module develops relational bisimulation theory for constant-domain one-variable first-order
modal logic ($\mathsf{FOM}^1$) over arbitrary universe-polymorphic predicate-symbol types
`P : Type u`, world types `Type wᵢ`, and object-domain types `Type wⱼ` under standard Lean axioms:

- **General $\sigma$-bisimulations (`FirstOrderModal.IsBisimulation`, `FirstOrderModal.Bisimilar`,
  `FirstOrderModal.FormulaEquiv`)**: relational zig-zag invariance across constant-domain Kripke
  structures on a signature $\sigma \subseteq P$, closure under identity, inverse, composition,
  binary/set/indexed unions, and signature restriction, the greatest $\sigma$-bisimulation theorem,
  universe-lifting invariance, and the soundness direction of bisimulation invariance
  (`IsBisimulation.satisfies_iff`, `Bisimilar.formulaEquiv`).
- **Factorized $\mathsf{S5}$-bisimulations (`FirstOrderModal.LitTypeEquiv`,
  `FirstOrderModal.IsS5Bisimulation`, `FirstOrderModal.S5Bisimilar`,
  `FirstOrderModal.WorldS5Bisimilar`, `FirstOrderModal.DomainS5Bisimilar`)**: pair-of-relations
  $(B_1, B_2)$ bisimulations between `S5Structure`s indexed by literal $\sigma$-types, world and
  domain bisimilarity equivalence relations, the maximal componentwise $\mathsf{S5}$-bisimulation,
  and the exact characterization `FirstOrderModal.s5Bisimilar_iff_bisimilar` equating
  $\sigma$-$\mathsf{S5}$-bisimilarity with general $\sigma$-bisimilarity on `toKripkeStructure`.
- **Finite-depth $k$-bisimulations (`FirstOrderModal.IsKBisimulation`,
  `FirstOrderModal.KBisimilar`, `FirstOrderModal.KFormulaEquiv`)**: graded $(k+1)$-level
  bisimulations invariant for all $\sigma$-formulas of modal depth at most $k$, closure under
  truncation `k' ≤ k`, and strict separation between $k$-bisimilarity and full bisimilarity.

## Main declarations

- `FirstOrderModal.IsBisimulation`, `FirstOrderModal.Bisimilar`,
  `FirstOrderModal.FormulaEquiv`, `FirstOrderModal.IsBisimulation.satisfies_iff`,
  `FirstOrderModal.Bisimilar.formulaEquiv`,
  `FirstOrderModal.isGreatest_isBisimulation_bisimilar`: general $\sigma$-bisimulations,
  bisimilarity, formula equivalence, and greatest-bisimulation theorem.
- `FirstOrderModal.LitTypeEquiv`, `FirstOrderModal.IsS5Bisimulation`,
  `FirstOrderModal.S5Bisimilar`, `FirstOrderModal.WorldS5Bisimilar`,
  `FirstOrderModal.DomainS5Bisimilar`, `FirstOrderModal.s5Bisimilar_iff_bisimilar`,
  `FirstOrderModal.isS5Bisimulation_world_domain`: factorized $\mathsf{S5}$-bisimulations,
  equivalence with general bisimilarity, and maximal $\mathsf{S5}$-bisimulation.
- `FirstOrderModal.IsKBisimulation`, `FirstOrderModal.KBisimilar`,
  `FirstOrderModal.KFormulaEquiv`,
  `FirstOrderModal.IsKBisimulation.satisfies_iff_of_modalDepth_le`,
  `FirstOrderModal.KBisimilar.kFormulaEquiv`, `FirstOrderModal.KBisimilar.mono`: finite-depth
  $k$-bisimulations and bounded-depth invariance.
-/

public section

universe v₁ v₂ v₃ v₄ u w₁ w₂ w₃ w₄ w₅ w₆ ι

namespace FirstOrderModal

section GeneralBisimulation

variable {P : Type u} {σ σ' : Set P}
variable {M₁ : KripkeStructure.{u, w₁, w₂} P}
variable {M₂ : KripkeStructure.{u, w₃, w₄} P}
variable {M₃ : KripkeStructure.{u, w₅, w₆} P}

/-- A binary relation `B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)` is a $\sigma$-bisimulation
between `M₁` and `M₂` when every related pair `((w₁, d₁), (w₂, d₂)) ∈ B` satisfies atomic
agreement on `σ`, world zig-zag conditions along `M₁.rel` and `M₂.rel`, and domain zig-zag
conditions across `M₁.D` and `M₂.D`. -/
def IsBisimulation (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P)
    (M₂ : KripkeStructure.{u, w₃, w₄} P)
    (B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)) : Prop :=
  ∀ w₁ d₁ w₂ d₂, ((w₁, d₁), (w₂, d₂)) ∈ B →
    (∀ p ∈ σ, d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p) ∧
    (∀ v₁, (w₁, v₁) ∈ M₁.rel → ∃ v₂, (w₂, v₂) ∈ M₂.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B) ∧
    (∀ v₂, (w₂, v₂) ∈ M₂.rel → ∃ v₁, (w₁, v₁) ∈ M₁.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B) ∧
    (∀ e₁, ∃ e₂, ((w₁, e₁), (w₂, e₂)) ∈ B) ∧
    (∀ e₂, ∃ e₁, ((w₁, e₁), (w₂, e₂)) ∈ B)

/-- Definitional expansion of `FirstOrderModal.IsBisimulation`. -/
lemma isBisimulation_def (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P)
    (M₂ : KripkeStructure.{u, w₃, w₄} P) (B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)) :
    IsBisimulation σ M₁ M₂ B =
      (∀ w₁ d₁ w₂ d₂, ((w₁, d₁), (w₂, d₂)) ∈ B →
        (∀ p ∈ σ, d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p) ∧
        (∀ v₁, (w₁, v₁) ∈ M₁.rel → ∃ v₂, (w₂, v₂) ∈ M₂.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B) ∧
        (∀ v₂, (w₂, v₂) ∈ M₂.rel → ∃ v₁, (w₁, v₁) ∈ M₁.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B) ∧
        (∀ e₁, ∃ e₂, ((w₁, e₁), (w₂, e₂)) ∈ B) ∧
        (∀ e₂, ∃ e₁, ((w₁, e₁), (w₂, e₂)) ∈ B)) := by rfl

/-- Unfolding characterization of `FirstOrderModal.IsBisimulation`. -/
@[simp, grind =]
theorem isBisimulation_iff {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)} :
    IsBisimulation σ M₁ M₂ B ↔
      ∀ w₁ d₁ w₂ d₂, ((w₁, d₁), (w₂, d₂)) ∈ B →
        (∀ p ∈ σ, d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p) ∧
        (∀ v₁, (w₁, v₁) ∈ M₁.rel → ∃ v₂, (w₂, v₂) ∈ M₂.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B) ∧
        (∀ v₂, (w₂, v₂) ∈ M₂.rel → ∃ v₁, (w₁, v₁) ∈ M₁.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B) ∧
        (∀ e₁, ∃ e₂, ((w₁, e₁), (w₂, e₂)) ∈ B) ∧
        (∀ e₂, ∃ e₁, ((w₁, e₁), (w₂, e₂)) ∈ B) := by rfl

/-- Atomic interpretation agreement for pairs related by a $\sigma$-bisimulation. -/
lemma IsBisimulation.interp_iff {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsBisimulation σ M₁ M₂ B) {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B) {p : P} (hp : p ∈ σ) :
    d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p :=
  ((isBisimulation_iff.mp hB) w₁ d₁ w₂ d₂ hmem).1 p hp

/-- Atomic satisfaction agreement for pairs related by a $\sigma$-bisimulation. -/
lemma IsBisimulation.atom_iff {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsBisimulation σ M₁ M₂ B) {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B) {p : P} (hp : p ∈ σ) :
    M₁.Satisfies w₁ d₁ (.atom p) ↔ M₂.Satisfies w₂ d₂ (.atom p) :=
  hB.interp_iff hmem hp

/-- World forth condition `(w)` of a $\sigma$-bisimulation. -/
lemma IsBisimulation.world_forth {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsBisimulation σ M₁ M₂ B) {w₁ v₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B) (hw : (w₁, v₁) ∈ M₁.rel) :
    ∃ v₂ : M₂.W, (w₂, v₂) ∈ M₂.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B :=
  ((isBisimulation_iff.mp hB) w₁ d₁ w₂ d₂ hmem).2.1 v₁ hw

/-- World back condition `(w)` of a $\sigma$-bisimulation. -/
lemma IsBisimulation.world_back {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsBisimulation σ M₁ M₂ B) {w₁ : M₁.W} {d₁ : M₁.D} {w₂ v₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B) (hw : (w₂, v₂) ∈ M₂.rel) :
    ∃ v₁ : M₁.W, (w₁, v₁) ∈ M₁.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B :=
  ((isBisimulation_iff.mp hB) w₁ d₁ w₂ d₂ hmem).2.2.1 v₂ hw

/-- Domain forth condition `(d)` of a $\sigma$-bisimulation. -/
lemma IsBisimulation.dom_forth {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsBisimulation σ M₁ M₂ B) {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B) (e₁ : M₁.D) :
    ∃ e₂ : M₂.D, ((w₁, e₁), (w₂, e₂)) ∈ B :=
  ((isBisimulation_iff.mp hB) w₁ d₁ w₂ d₂ hmem).2.2.2.1 e₁

/-- Domain back condition `(d)` of a $\sigma$-bisimulation. -/
lemma IsBisimulation.dom_back {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsBisimulation σ M₁ M₂ B) {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B) (e₂ : M₂.D) :
    ∃ e₁ : M₁.D, ((w₁, e₁), (w₂, e₂)) ∈ B :=
  ((isBisimulation_iff.mp hB) w₁ d₁ w₂ d₂ hmem).2.2.2.2 e₂

/-- The diagonal identity relation `SetRel.id` is a $\sigma$-bisimulation on `M`. -/
theorem isBisimulation_id (σ : Set P) (M : KripkeStructure.{u, w₁, w₂} P) :
    IsBisimulation σ M M SetRel.id := by
  rw [isBisimulation_iff]
  rintro w₁ d₁ w₂ d₂ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨fun _ _ ↦ Iff.rfl, fun v₁ hv ↦ ⟨v₁, hv, rfl⟩, fun v₂ hv ↦ ⟨v₂, hv, rfl⟩,
    fun e₁ ↦ ⟨e₁, rfl⟩, fun e₂ ↦ ⟨e₂, rfl⟩⟩

/-- Relational inverse `B.inv` of a $\sigma$-bisimulation is a $\sigma$-bisimulation. -/
theorem IsBisimulation.inv {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsBisimulation σ M₁ M₂ B) : IsBisimulation σ M₂ M₁ B.inv :=
  isBisimulation_iff.mpr fun _ _ _ _ h ↦
    ⟨fun _ hp ↦ (hB.interp_iff h hp).symm,
     fun _ hv ↦ let ⟨v₁, hv₁, h'⟩ := hB.world_back h hv; ⟨v₁, hv₁, h'⟩,
     fun _ hv ↦ let ⟨v₂, hv₂, h'⟩ := hB.world_forth h hv; ⟨v₂, hv₂, h'⟩,
     fun e₂ ↦ let ⟨e₁, h'⟩ := hB.dom_back h e₂; ⟨e₁, h'⟩,
     fun e₁ ↦ let ⟨e₂, h'⟩ := hB.dom_forth h e₁; ⟨e₂, h'⟩⟩

/-- Relational composition `B₁.comp B₂` of two $\sigma$-bisimulations is a
$\sigma$-bisimulation. -/
theorem IsBisimulation.comp {B₁ : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    {B₂ : SetRel (M₂.W × M₂.D) (M₃.W × M₃.D)}
    (h₁ : IsBisimulation σ M₁ M₂ B₁) (h₂ : IsBisimulation σ M₂ M₃ B₂) :
    IsBisimulation σ M₁ M₃ (B₁.comp B₂) := by
  rw [isBisimulation_iff]
  rintro w₁ d₁ w₃ d₃ ⟨⟨w₂, d₂⟩, h12, h23⟩
  refine ⟨fun p hp ↦ (h₁.interp_iff h12 hp).trans (h₂.interp_iff h23 hp),
    fun v₁ hv₁ ↦ let ⟨v₂, hv₂, h12'⟩ := h₁.world_forth h12 hv₁
      let ⟨v₃, hv₃, h23'⟩ := h₂.world_forth h23 hv₂; ⟨v₃, hv₃, ⟨(v₂, d₂), h12', h23'⟩⟩,
    fun v₃ hv₃ ↦ let ⟨v₂, hv₂, h23'⟩ := h₂.world_back h23 hv₃
      let ⟨v₁, hv₁, h12'⟩ := h₁.world_back h12 hv₂; ⟨v₁, hv₁, ⟨(v₂, d₂), h12', h23'⟩⟩,
    fun e₁ ↦ let ⟨e₂, h12'⟩ := h₁.dom_forth h12 e₁
      let ⟨e₃, h23'⟩ := h₂.dom_forth h23 e₂; ⟨e₃, ⟨(w₂, e₂), h12', h23'⟩⟩,
    fun e₃ ↦ let ⟨e₂, h23'⟩ := h₂.dom_back h23 e₃
      let ⟨e₁, h12'⟩ := h₁.dom_back h12 e₂; ⟨e₁, ⟨(w₂, e₂), h12', h23'⟩⟩⟩

/-- Binary union `B₁ ∪ B₂` of two $\sigma$-bisimulations between `M₁` and `M₂` is a
$\sigma$-bisimulation. -/
theorem IsBisimulation.union {B₁ B₂ : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (h₁ : IsBisimulation σ M₁ M₂ B₁) (h₂ : IsBisimulation σ M₁ M₂ B₂) :
    IsBisimulation σ M₁ M₂ (B₁ ∪ B₂) := by
  rw [isBisimulation_iff]
  rintro w₁ d₁ w₂ d₂ (h | h)
  · exact ⟨fun _ hp ↦ h₁.interp_iff h hp,
      fun _ hv ↦ let ⟨v₂, hv₂, h'⟩ := h₁.world_forth h hv; ⟨v₂, hv₂, Or.inl h'⟩,
      fun _ hv ↦ let ⟨v₁, hv₁, h'⟩ := h₁.world_back h hv; ⟨v₁, hv₁, Or.inl h'⟩,
      fun e₁ ↦ let ⟨e₂, h'⟩ := h₁.dom_forth h e₁; ⟨e₂, Or.inl h'⟩,
      fun e₂ ↦ let ⟨e₁, h'⟩ := h₁.dom_back h e₂; ⟨e₁, Or.inl h'⟩⟩
  · exact ⟨fun _ hp ↦ h₂.interp_iff h hp,
      fun _ hv ↦ let ⟨v₂, hv₂, h'⟩ := h₂.world_forth h hv; ⟨v₂, hv₂, Or.inr h'⟩,
      fun _ hv ↦ let ⟨v₁, hv₁, h'⟩ := h₂.world_back h hv; ⟨v₁, hv₁, Or.inr h'⟩,
      fun e₁ ↦ let ⟨e₂, h'⟩ := h₂.dom_forth h e₁; ⟨e₂, Or.inr h'⟩,
      fun e₂ ↦ let ⟨e₁, h'⟩ := h₂.dom_back h e₂; ⟨e₁, Or.inr h'⟩⟩

/-- Set-theoretic union `⋃₀ ℬ` of any family of $\sigma$-bisimulations is a
$\sigma$-bisimulation. -/
theorem isBisimulation_sUnion {ℬ : Set (SetRel (M₁.W × M₁.D) (M₂.W × M₂.D))}
    (hℬ : ∀ B ∈ ℬ, IsBisimulation σ M₁ M₂ B) : IsBisimulation σ M₁ M₂ (⋃₀ ℬ) := by
  rw [isBisimulation_iff]
  rintro w₁ d₁ w₂ d₂ ⟨B, hBℬ, hmem⟩
  have hB := hℬ B hBℬ
  exact ⟨fun _ hp ↦ hB.interp_iff hmem hp,
    fun _ hv ↦ let ⟨v₂, hv₂, h'⟩ := hB.world_forth hmem hv; ⟨v₂, hv₂, ⟨B, hBℬ, h'⟩⟩,
    fun _ hv ↦ let ⟨v₁, hv₁, h'⟩ := hB.world_back hmem hv; ⟨v₁, hv₁, ⟨B, hBℬ, h'⟩⟩,
    fun e₁ ↦ let ⟨e₂, h'⟩ := hB.dom_forth hmem e₁; ⟨e₂, ⟨B, hBℬ, h'⟩⟩,
    fun e₂ ↦ let ⟨e₁, h'⟩ := hB.dom_back hmem e₂; ⟨e₁, ⟨B, hBℬ, h'⟩⟩⟩

/-- Indexed union `⋃ i, B i` of any family of $\sigma$-bisimulations is a
$\sigma$-bisimulation. -/
theorem isBisimulation_iUnion {ι : Sort ι} {B : ι → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : ∀ i, IsBisimulation σ M₁ M₂ (B i)) : IsBisimulation σ M₁ M₂ (⋃ i, B i) :=
  isBisimulation_sUnion (by rintro _ ⟨i, rfl⟩; exact hB i)

/-- Signature monotonicity: a $\sigma$-bisimulation is also a $\sigma'$-bisimulation for any
subsignature $\sigma' \subseteq \sigma$. -/
theorem IsBisimulation.mono {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)} (hσ : σ' ⊆ σ)
    (hB : IsBisimulation σ M₁ M₂ B) : IsBisimulation σ' M₁ M₂ B :=
  isBisimulation_iff.mpr fun _ _ _ _ hmem ↦
    ⟨fun _ hp ↦ hB.interp_iff hmem (hσ hp), fun _ hv ↦ hB.world_forth hmem hv,
     fun _ hv ↦ hB.world_back hmem hv, fun e₁ ↦ hB.dom_forth hmem e₁,
     fun e₂ ↦ hB.dom_back hmem e₂⟩

/-- Bisimulation invariance of $\mathsf{FOM}^1$ satisfaction: pairs related by a
$\sigma$-bisimulation agree on every formula whose signature is contained in $\sigma$. -/
theorem IsBisimulation.satisfies_iff {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsBisimulation σ M₁ M₂ B) {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B) {φ : Formula P} (hφ : φ.sigSet ⊆ σ) :
    M₁.Satisfies w₁ d₁ φ ↔ M₂.Satisfies w₂ d₂ φ := by
  induction φ generalizing w₁ d₁ w₂ d₂ with
  | atom p => exact hB.atom_iff hmem (hφ rfl)
  | top => simp only [KripkeStructure.satisfies_iff, Formula.satisfies_top]
  | neg ψ ih => exact not_congr (ih hmem hφ)
  | and ψ χ ih₁ ih₂ =>
    exact and_congr (ih₁ hmem fun p hp ↦ hφ (Or.inl hp)) (ih₂ hmem fun p hp ↦ hφ (Or.inr hp))
  | ex ψ ih =>
    simp only [KripkeStructure.satisfies_iff, Formula.satisfies_ex]
    exact ⟨fun ⟨e₁, he₁⟩ ↦ let ⟨e₂, h'⟩ := hB.dom_forth hmem e₁; ⟨e₂, (ih h' hφ).mp he₁⟩,
      fun ⟨e₂, he₂⟩ ↦ let ⟨e₁, h'⟩ := hB.dom_back hmem e₂; ⟨e₁, (ih h' hφ).mpr he₂⟩⟩
  | dia ψ ih =>
    simp only [KripkeStructure.satisfies_iff, Formula.satisfies_dia]
    exact ⟨fun ⟨v₁, hv₁, hψ⟩ ↦
        let ⟨v₂, hv₂, h'⟩ := hB.world_forth hmem hv₁; ⟨v₂, hv₂, (ih h' hφ).mp hψ⟩,
      fun ⟨v₂, hv₂, hψ⟩ ↦
        let ⟨v₁, hv₁, h'⟩ := hB.world_back hmem hv₂; ⟨v₁, hv₁, (ih h' hφ).mpr hψ⟩⟩

/-- Pointed $\sigma$-bisimilarity $\mathfrak{M}_1, w_1, d_1 \sim_\sigma
\mathfrak{M}_2, w_2, d_2$. -/
def Bisimilar (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P) (w₁ : M₁.W) (d₁ : M₁.D)
    (M₂ : KripkeStructure.{u, w₃, w₄} P) (w₂ : M₂.W) (d₂ : M₂.D) : Prop :=
  ∃ B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D),
    IsBisimulation σ M₁ M₂ B ∧ ((w₁, d₁), (w₂, d₂)) ∈ B

/-- Definitional expansion of `FirstOrderModal.Bisimilar`. -/
lemma bisimilar_def (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P) (w₁ : M₁.W) (d₁ : M₁.D)
    (M₂ : KripkeStructure.{u, w₃, w₄} P) (w₂ : M₂.W) (d₂ : M₂.D) :
    Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ =
      ∃ B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D),
        IsBisimulation σ M₁ M₂ B ∧ ((w₁, d₁), (w₂, d₂)) ∈ B := by rfl

/-- Unfolding characterization of `FirstOrderModal.Bisimilar`. -/
@[simp, grind =]
theorem bisimilar_iff {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ ↔
      ∃ B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D),
        IsBisimulation σ M₁ M₂ B ∧ ((w₁, d₁), (w₂, d₂)) ∈ B := by rfl

/-- Pointed $\sigma$-formula equivalence $\mathfrak{M}_1, w_1, d_1 \equiv_\sigma
\mathfrak{M}_2, w_2, d_2$ asserting agreement on all $\sigma$-formulas. -/
def FormulaEquiv (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P) (w₁ : M₁.W) (d₁ : M₁.D)
    (M₂ : KripkeStructure.{u, w₃, w₄} P) (w₂ : M₂.W) (d₂ : M₂.D) : Prop :=
  ∀ φ : Formula P, φ.sigSet ⊆ σ → (M₁.Satisfies w₁ d₁ φ ↔ M₂.Satisfies w₂ d₂ φ)

/-- Definitional expansion of `FirstOrderModal.FormulaEquiv`. -/
lemma formulaEquiv_def (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P) (w₁ : M₁.W) (d₁ : M₁.D)
    (M₂ : KripkeStructure.{u, w₃, w₄} P) (w₂ : M₂.W) (d₂ : M₂.D) :
    FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ =
      ∀ φ : Formula P, φ.sigSet ⊆ σ → (M₁.Satisfies w₁ d₁ φ ↔ M₂.Satisfies w₂ d₂ φ) := by rfl

/-- Unfolding characterization of `FirstOrderModal.FormulaEquiv`. -/
@[simp, grind =]
theorem formulaEquiv_iff {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ ↔
      ∀ φ : Formula P, φ.sigSet ⊆ σ → (M₁.Satisfies w₁ d₁ φ ↔ M₂.Satisfies w₂ d₂ φ) := by rfl

/-- Soundness direction of bisimulation invariance: $\sigma$-bisimilarity implies
$\sigma$-formula equivalence across arbitrary constant-domain Kripke structures. -/
theorem Bisimilar.formulaEquiv {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) : FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  let ⟨_, hB, hmem⟩ := bisimilar_iff.mp h; fun _ hφ ↦ hB.satisfies_iff hmem hφ

/-- Reflexivity of `Bisimilar`. -/
theorem Bisimilar.refl (σ : Set P) (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W) (d : M.D) :
    Bisimilar σ M w d M w d := ⟨SetRel.id, isBisimulation_id σ M, rfl⟩

/-- Symmetry of `Bisimilar`. -/
theorem Bisimilar.symm {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) : Bisimilar σ M₂ w₂ d₂ M₁ w₁ d₁ :=
  let ⟨B, hB, hmem⟩ := bisimilar_iff.mp h; ⟨B.inv, hB.inv, hmem⟩

/-- Transitivity of `Bisimilar`. -/
theorem Bisimilar.trans {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    {w₃ : M₃.W} {d₃ : M₃.D}
    (h₁₂ : Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) (h₂₃ : Bisimilar σ M₂ w₂ d₂ M₃ w₃ d₃) :
    Bisimilar σ M₁ w₁ d₁ M₃ w₃ d₃ :=
  let ⟨B₁, hB₁, hmem₁⟩ := bisimilar_iff.mp h₁₂
  let ⟨B₂, hB₂, hmem₂⟩ := bisimilar_iff.mp h₂₃
  ⟨B₁.comp B₂, hB₁.comp hB₂, ⟨(w₂, d₂), hmem₁, hmem₂⟩⟩

/-- Signature monotonicity of `Bisimilar`. -/
theorem Bisimilar.mono {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} (hσ : σ' ⊆ σ)
    (h : Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) : Bisimilar σ' M₁ w₁ d₁ M₂ w₂ d₂ :=
  let ⟨B, hB, hmem⟩ := bisimilar_iff.mp h; ⟨B, hB.mono hσ, hmem⟩

/-- Reflexivity of `FormulaEquiv`. -/
theorem FormulaEquiv.refl (σ : Set P) (M : KripkeStructure.{u, w₁, w₂} P) (w : M.W) (d : M.D) :
    FormulaEquiv σ M w d M w d := fun _ _ ↦ Iff.rfl

/-- Symmetry of `FormulaEquiv`. -/
theorem FormulaEquiv.symm {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) : FormulaEquiv σ M₂ w₂ d₂ M₁ w₁ d₁ :=
  fun φ hφ ↦ (h φ hφ).symm

/-- Transitivity of `FormulaEquiv`. -/
theorem FormulaEquiv.trans {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    {w₃ : M₃.W} {d₃ : M₃.D}
    (h₁₂ : FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) (h₂₃ : FormulaEquiv σ M₂ w₂ d₂ M₃ w₃ d₃) :
    FormulaEquiv σ M₁ w₁ d₁ M₃ w₃ d₃ := fun φ hφ ↦ (h₁₂ φ hφ).trans (h₂₃ φ hφ)

/-- Signature monotonicity of `FormulaEquiv`. -/
theorem FormulaEquiv.mono {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} (hσ : σ' ⊆ σ)
    (h : FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) : FormulaEquiv σ' M₁ w₁ d₁ M₂ w₂ d₂ :=
  fun φ hφ ↦ h φ (Set.Subset.trans hφ hσ)

/-- The relation of pointed $\sigma$-bisimilarity is itself a $\sigma$-bisimulation. -/
theorem isBisimulation_bisimilar (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P)
    (M₂ : KripkeStructure.{u, w₃, w₄} P) :
    IsBisimulation σ M₁ M₂ {p | Bisimilar σ M₁ p.1.1 p.1.2 M₂ p.2.1 p.2.2} := by
  have heq : {p : (M₁.W × M₁.D) × (M₂.W × M₂.D) |
      Bisimilar σ M₁ p.1.1 p.1.2 M₂ p.2.1 p.2.2} =
      ⋃₀ {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D) | IsBisimulation σ M₁ M₂ B} := by
    ext ⟨⟨w₁, d₁⟩, ⟨w₂, d₂⟩⟩
    simp only [Set.mem_ofPred_eq, Set.mem_sUnion, bisimilar_iff]
  rw [heq]
  exact isBisimulation_sUnion fun _ hB ↦ hB

/-- Every $\sigma$-bisimulation between `M₁` and `M₂` is contained in pointed
$\sigma$-bisimilarity. -/
theorem IsBisimulation.subset_bisimilar {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsBisimulation σ M₁ M₂ B) :
    B ⊆ {p | Bisimilar σ M₁ p.1.1 p.1.2 M₂ p.2.1 p.2.2} :=
  fun _ hmem ↦ bisimilar_iff.mpr ⟨B, hB, hmem⟩

/-- Pointed $\sigma$-bisimilarity is the greatest $\sigma$-bisimulation between `M₁` and `M₂`
under inclusion. -/
theorem isGreatest_isBisimulation_bisimilar (σ : Set P)
    (M₁ : KripkeStructure.{u, w₁, w₂} P) (M₂ : KripkeStructure.{u, w₃, w₄} P) :
    IsGreatest {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D) | IsBisimulation σ M₁ M₂ B}
      {p | Bisimilar σ M₁ p.1.1 p.1.2 M₂ p.2.1 p.2.2} :=
  ⟨isBisimulation_bisimilar σ M₁ M₂, fun _ hB ↦ hB.subset_bisimilar⟩

/-- Any universe lift `M.ulift` is $\sigma$-bisimilar to `M` at matching points. -/
theorem bisimilar_ulift_self (σ : Set P) (M : KripkeStructure.{u, w₁, w₂} P)
    (w : M.W) (d : M.D) :
    Bisimilar σ (M.ulift.{v₁, v₂}) ⟨w⟩ ⟨d⟩ M w d := by
  let B : SetRel ((M.ulift.{v₁, v₂}).W × (M.ulift.{v₁, v₂}).D) (M.W × M.D) :=
    {p | p.1.1.down = p.2.1 ∧ p.1.2.down = p.2.2}
  refine bisimilar_iff.mpr ⟨B, ?_, rfl, rfl⟩
  rw [isBisimulation_iff]
  rintro ⟨w₁⟩ ⟨d₁⟩ w₂ d₂ ⟨hw, hd⟩
  dsimp only at hw hd; subst hw hd
  refine ⟨fun p _ ↦ KripkeStructure.mem_ulift_interp.{v₁, v₂} M ⟨w₁⟩ p ⟨d₁⟩,
    fun v₁ hv ↦ ⟨v₁.down, (KripkeStructure.mem_ulift_rel.{v₁, v₂} M ⟨w₁⟩ v₁).mp hv, rfl, rfl⟩,
    fun v₂ hv ↦ ⟨⟨v₂⟩, (KripkeStructure.mem_ulift_rel.{v₁, v₂} M ⟨w₁⟩ ⟨v₂⟩).mpr hv, rfl, rfl⟩,
    fun e₁ ↦ ⟨e₁.down, rfl, rfl⟩, fun e₂ ↦ ⟨⟨e₂⟩, rfl, rfl⟩⟩

/-- Universe lifting preserves $\sigma$-bisimilarity across two Kripke structures. -/
theorem Bisimilar.ulift {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) :
    Bisimilar σ (M₁.ulift.{v₁, v₂}) ⟨w₁⟩ ⟨d₁⟩ (M₂.ulift.{v₃, v₄}) ⟨w₂⟩ ⟨d₂⟩ :=
  (bisimilar_ulift_self σ M₁ w₁ d₁).trans (h.trans (bisimilar_ulift_self σ M₂ w₂ d₂).symm)

/-- Universe lifting preserves and reflects $\sigma$-bisimilarity. -/
theorem bisimilar_ulift_iff {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    Bisimilar σ (M₁.ulift.{v₁, v₂}) ⟨w₁⟩ ⟨d₁⟩ (M₂.ulift.{v₃, v₄}) ⟨w₂⟩ ⟨d₂⟩ ↔
      Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  ⟨fun h ↦ (bisimilar_ulift_self σ M₁ w₁ d₁).symm.trans
      (h.trans (bisimilar_ulift_self σ M₂ w₂ d₂)), Bisimilar.ulift⟩

end GeneralBisimulation

section S5Bisimulation

variable {P : Type u} {σ σ' : Set P}
variable {M₁ : S5Structure.{u, w₁, w₂} P}
variable {M₂ : S5Structure.{u, w₃, w₄} P}
variable {M₃ : S5Structure.{u, w₅, w₆} P}

/-- Literal $\sigma$-type equivalence $\ell^\sigma_{\mathfrak{M}_1}(w_1, d_1) =
\ell^\sigma_{\mathfrak{M}_2}(w_2, d_2)$ between pairs in two $\mathsf{S5}$-structures. -/
def LitTypeEquiv (σ : Set P) (M₁ : S5Structure.{u, w₁, w₂} P) (w₁ : M₁.W) (d₁ : M₁.D)
    (M₂ : S5Structure.{u, w₃, w₄} P) (w₂ : M₂.W) (d₂ : M₂.D) : Prop :=
  ∀ p ∈ σ, d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p

/-- Definitional expansion of `FirstOrderModal.LitTypeEquiv`. -/
lemma litTypeEquiv_def (σ : Set P) (M₁ : S5Structure.{u, w₁, w₂} P) (w₁ : M₁.W) (d₁ : M₁.D)
    (M₂ : S5Structure.{u, w₃, w₄} P) (w₂ : M₂.W) (d₂ : M₂.D) :
    LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ =
      ∀ p ∈ σ, d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p := by rfl

/-- Unfolding characterization of `FirstOrderModal.LitTypeEquiv`. -/
@[simp, grind =]
theorem litTypeEquiv_iff {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ ↔
      ∀ p ∈ σ, d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p := by rfl

/-- Characterization of `LitTypeEquiv` in terms of atomic `S5Structure.Satisfies`. -/
theorem litTypeEquiv_iff_satisfies_atom {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ ↔
      ∀ p ∈ σ, M₁.Satisfies w₁ d₁ (.atom p) ↔ M₂.Satisfies w₂ d₂ (.atom p) := by rfl

/-- Reflexivity of `LitTypeEquiv`. -/
theorem LitTypeEquiv.refl (σ : Set P) (M : S5Structure.{u, w₁, w₂} P) (w : M.W) (d : M.D) :
    LitTypeEquiv σ M w d M w d := fun _ _ ↦ Iff.rfl

/-- Symmetry of `LitTypeEquiv`. -/
theorem LitTypeEquiv.symm {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) : LitTypeEquiv σ M₂ w₂ d₂ M₁ w₁ d₁ :=
  fun p hp ↦ (h p hp).symm

/-- Transitivity of `LitTypeEquiv`. -/
theorem LitTypeEquiv.trans {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    {w₃ : M₃.W} {d₃ : M₃.D}
    (h₁₂ : LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) (h₂₃ : LitTypeEquiv σ M₂ w₂ d₂ M₃ w₃ d₃) :
    LitTypeEquiv σ M₁ w₁ d₁ M₃ w₃ d₃ := fun p hp ↦ (h₁₂ p hp).trans (h₂₃ p hp)

/-- Signature monotonicity of `LitTypeEquiv`. -/
theorem LitTypeEquiv.mono {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} (hσ : σ' ⊆ σ)
    (h : LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) : LitTypeEquiv σ' M₁ w₁ d₁ M₂ w₂ d₂ :=
  fun p hp ↦ h p (hσ hp)

/-- Factorized $\sigma$-$\mathsf{S5}$-bisimulation `(B₁, B₂)` between two $\mathsf{S5}$-structures
`M₁` and `M₂`, consisting of a world relation `B₁ : SetRel M₁.W M₂.W` and a domain relation
`B₂ : SetRel M₁.D M₂.D` satisfying conditions `(s5₁)` and `(s5₂)`. -/
def IsS5Bisimulation (σ : Set P) (M₁ : S5Structure.{u, w₁, w₂} P)
    (M₂ : S5Structure.{u, w₃, w₄} P) (B₁ : SetRel M₁.W M₂.W) (B₂ : SetRel M₁.D M₂.D) : Prop :=
  (∀ w₁ w₂, (w₁, w₂) ∈ B₁ →
    (∀ d₁, ∃ d₂, (d₁, d₂) ∈ B₂ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) ∧
    (∀ d₂, ∃ d₁, (d₁, d₂) ∈ B₂ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂)) ∧
  (∀ d₁ d₂, (d₁, d₂) ∈ B₂ →
    (∀ w₁, ∃ w₂, (w₁, w₂) ∈ B₁ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) ∧
    (∀ w₂, ∃ w₁, (w₁, w₂) ∈ B₁ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂))

/-- Definitional expansion of `FirstOrderModal.IsS5Bisimulation`. -/
lemma isS5Bisimulation_def (σ : Set P) (M₁ : S5Structure.{u, w₁, w₂} P)
    (M₂ : S5Structure.{u, w₃, w₄} P) (B₁ : SetRel M₁.W M₂.W) (B₂ : SetRel M₁.D M₂.D) :
    IsS5Bisimulation σ M₁ M₂ B₁ B₂ =
      ((∀ w₁ w₂, (w₁, w₂) ∈ B₁ →
        (∀ d₁, ∃ d₂, (d₁, d₂) ∈ B₂ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) ∧
        (∀ d₂, ∃ d₁, (d₁, d₂) ∈ B₂ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂)) ∧
      (∀ d₁ d₂, (d₁, d₂) ∈ B₂ →
        (∀ w₁, ∃ w₂, (w₁, w₂) ∈ B₁ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) ∧
        (∀ w₂, ∃ w₁, (w₁, w₂) ∈ B₁ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂))) := by rfl

/-- Unfolding characterization of `FirstOrderModal.IsS5Bisimulation`. -/
@[simp, grind =]
theorem isS5Bisimulation_iff {B₁ : SetRel M₁.W M₂.W} {B₂ : SetRel M₁.D M₂.D} :
    IsS5Bisimulation σ M₁ M₂ B₁ B₂ ↔
      (∀ w₁ w₂, (w₁, w₂) ∈ B₁ →
        (∀ d₁, ∃ d₂, (d₁, d₂) ∈ B₂ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) ∧
        (∀ d₂, ∃ d₁, (d₁, d₂) ∈ B₂ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂)) ∧
      (∀ d₁ d₂, (d₁, d₂) ∈ B₂ →
        (∀ w₁, ∃ w₂, (w₁, w₂) ∈ B₁ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) ∧
        (∀ w₂, ∃ w₁, (w₁, w₂) ∈ B₁ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂)) := by rfl

/-- Condition `(s5₁)` forth for `IsS5Bisimulation`. -/
lemma IsS5Bisimulation.s5₁_forth {B₁ : SetRel M₁.W M₂.W} {B₂ : SetRel M₁.D M₂.D}
    (hB : IsS5Bisimulation σ M₁ M₂ B₁ B₂) {w₁ : M₁.W} {w₂ : M₂.W}
    (hw : (w₁, w₂) ∈ B₁) (d₁ : M₁.D) :
    ∃ d₂ : M₂.D, (d₁, d₂) ∈ B₂ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  ((isS5Bisimulation_iff.mp hB).1 w₁ w₂ hw).1 d₁

/-- Condition `(s5₁)` back for `IsS5Bisimulation`. -/
lemma IsS5Bisimulation.s5₁_back {B₁ : SetRel M₁.W M₂.W} {B₂ : SetRel M₁.D M₂.D}
    (hB : IsS5Bisimulation σ M₁ M₂ B₁ B₂) {w₁ : M₁.W} {w₂ : M₂.W}
    (hw : (w₁, w₂) ∈ B₁) (d₂ : M₂.D) :
    ∃ d₁ : M₁.D, (d₁, d₂) ∈ B₂ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  ((isS5Bisimulation_iff.mp hB).1 w₁ w₂ hw).2 d₂

/-- Condition `(s5₂)` forth for `IsS5Bisimulation`. -/
lemma IsS5Bisimulation.s5₂_forth {B₁ : SetRel M₁.W M₂.W} {B₂ : SetRel M₁.D M₂.D}
    (hB : IsS5Bisimulation σ M₁ M₂ B₁ B₂) {d₁ : M₁.D} {d₂ : M₂.D}
    (hd : (d₁, d₂) ∈ B₂) (w₁ : M₁.W) :
    ∃ w₂ : M₂.W, (w₁, w₂) ∈ B₁ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  ((isS5Bisimulation_iff.mp hB).2 d₁ d₂ hd).1 w₁

/-- Condition `(s5₂)` back for `IsS5Bisimulation`. -/
lemma IsS5Bisimulation.s5₂_back {B₁ : SetRel M₁.W M₂.W} {B₂ : SetRel M₁.D M₂.D}
    (hB : IsS5Bisimulation σ M₁ M₂ B₁ B₂) {d₁ : M₁.D} {d₂ : M₂.D}
    (hd : (d₁, d₂) ∈ B₂) (w₂ : M₂.W) :
    ∃ w₁ : M₁.W, (w₁, w₂) ∈ B₁ ∧ LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  ((isS5Bisimulation_iff.mp hB).2 d₁ d₂ hd).2 w₂

/-- The pair of diagonal identity relations `(SetRel.id, SetRel.id)` is an
$\mathsf{S5}$-bisimulation on `M`. -/
theorem isS5Bisimulation_id (σ : Set P) (M : S5Structure.{u, w₁, w₂} P) :
    IsS5Bisimulation σ M M SetRel.id SetRel.id := by
  rw [isS5Bisimulation_iff]
  exact ⟨by rintro w₁ _ rfl; exact ⟨fun d₁ ↦ ⟨d₁, rfl, LitTypeEquiv.refl σ M w₁ d₁⟩,
        fun d₂ ↦ ⟨d₂, rfl, LitTypeEquiv.refl σ M w₁ d₂⟩⟩,
    by rintro d₁ _ rfl; exact ⟨fun w₁ ↦ ⟨w₁, rfl, LitTypeEquiv.refl σ M w₁ d₁⟩,
        fun w₂ ↦ ⟨w₂, rfl, LitTypeEquiv.refl σ M w₂ d₁⟩⟩⟩

/-- Relational inverse `(B₁.inv, B₂.inv)` of an $\mathsf{S5}$-bisimulation is an
$\mathsf{S5}$-bisimulation. -/
theorem IsS5Bisimulation.inv {B₁ : SetRel M₁.W M₂.W} {B₂ : SetRel M₁.D M₂.D}
    (hB : IsS5Bisimulation σ M₁ M₂ B₁ B₂) : IsS5Bisimulation σ M₂ M₁ B₁.inv B₂.inv :=
  isS5Bisimulation_iff.mpr ⟨fun _ _ hw ↦
      ⟨fun d₂ ↦ let ⟨d₁, hd, hl⟩ := hB.s5₁_back hw d₂; ⟨d₁, hd, hl.symm⟩,
       fun d₁ ↦ let ⟨d₂, hd, hl⟩ := hB.s5₁_forth hw d₁; ⟨d₂, hd, hl.symm⟩⟩,
    fun _ _ hd ↦
      ⟨fun w₂ ↦ let ⟨w₁, hw, hl⟩ := hB.s5₂_back hd w₂; ⟨w₁, hw, hl.symm⟩,
       fun w₁ ↦ let ⟨w₂, hw, hl⟩ := hB.s5₂_forth hd w₁; ⟨w₂, hw, hl.symm⟩⟩⟩

/-- Componentwise composition `(B₁.comp C₁, B₂.comp C₂)` of two $\mathsf{S5}$-bisimulations is
an $\mathsf{S5}$-bisimulation. -/
theorem IsS5Bisimulation.comp {B₁ : SetRel M₁.W M₂.W} {B₂ : SetRel M₁.D M₂.D}
    {C₁ : SetRel M₂.W M₃.W} {C₂ : SetRel M₂.D M₃.D}
    (hB : IsS5Bisimulation σ M₁ M₂ B₁ B₂) (hC : IsS5Bisimulation σ M₂ M₃ C₁ C₂) :
    IsS5Bisimulation σ M₁ M₃ (B₁.comp C₁) (B₂.comp C₂) := by
  rw [isS5Bisimulation_iff]
  refine ⟨by rintro w₁ w₃ ⟨w₂, hw₁₂, hw₂₃⟩; exact ⟨fun d₁ ↦
      let ⟨d₂, hd₁₂, hl₁₂⟩ := hB.s5₁_forth hw₁₂ d₁
      let ⟨d₃, hd₂₃, hl₂₃⟩ := hC.s5₁_forth hw₂₃ d₂
      ⟨d₃, ⟨d₂, hd₁₂, hd₂₃⟩, hl₁₂.trans hl₂₃⟩,
    fun d₃ ↦
      let ⟨d₂, hd₂₃, hl₂₃⟩ := hC.s5₁_back hw₂₃ d₃
      let ⟨d₁, hd₁₂, hl₁₂⟩ := hB.s5₁_back hw₁₂ d₂
      ⟨d₁, ⟨d₂, hd₁₂, hd₂₃⟩, hl₁₂.trans hl₂₃⟩⟩,
   by rintro d₁ d₃ ⟨d₂, hd₁₂, hd₂₃⟩; exact ⟨fun w₁ ↦
      let ⟨w₂, hw₁₂, hl₁₂⟩ := hB.s5₂_forth hd₁₂ w₁
      let ⟨w₃, hw₂₃, hl₂₃⟩ := hC.s5₂_forth hd₂₃ w₂
      ⟨w₃, ⟨w₂, hw₁₂, hw₂₃⟩, hl₁₂.trans hl₂₃⟩,
    fun w₃ ↦
      let ⟨w₂, hw₂₃, hl₂₃⟩ := hC.s5₂_back hd₂₃ w₃
      let ⟨w₁, hw₁₂, hl₁₂⟩ := hB.s5₂_back hd₁₂ w₂
      ⟨w₁, ⟨w₂, hw₁₂, hw₂₃⟩, hl₁₂.trans hl₂₃⟩⟩⟩

/-- Componentwise binary union of two $\mathsf{S5}$-bisimulations between `M₁` and `M₂` is an
$\mathsf{S5}$-bisimulation. -/
theorem IsS5Bisimulation.union {B₁ B₁' : SetRel M₁.W M₂.W} {B₂ B₂' : SetRel M₁.D M₂.D}
    (h : IsS5Bisimulation σ M₁ M₂ B₁ B₂) (h' : IsS5Bisimulation σ M₁ M₂ B₁' B₂') :
    IsS5Bisimulation σ M₁ M₂ (B₁ ∪ B₁') (B₂ ∪ B₂') := by
  rw [isS5Bisimulation_iff]
  refine ⟨?_, ?_⟩
  · rintro w₁ w₂ (hw | hw)
    · exact ⟨fun d₁ ↦ let ⟨d₂, hd, hl⟩ := h.s5₁_forth hw d₁; ⟨d₂, Or.inl hd, hl⟩,
        fun d₂ ↦ let ⟨d₁, hd, hl⟩ := h.s5₁_back hw d₂; ⟨d₁, Or.inl hd, hl⟩⟩
    · exact ⟨fun d₁ ↦ let ⟨d₂, hd, hl⟩ := h'.s5₁_forth hw d₁; ⟨d₂, Or.inr hd, hl⟩,
        fun d₂ ↦ let ⟨d₁, hd, hl⟩ := h'.s5₁_back hw d₂; ⟨d₁, Or.inr hd, hl⟩⟩
  · rintro d₁ d₂ (hd | hd)
    · exact ⟨fun w₁ ↦ let ⟨w₂, hw, hl⟩ := h.s5₂_forth hd w₁; ⟨w₂, Or.inl hw, hl⟩,
        fun w₂ ↦ let ⟨w₁, hw, hl⟩ := h.s5₂_back hd w₂; ⟨w₁, Or.inl hw, hl⟩⟩
    · exact ⟨fun w₁ ↦ let ⟨w₂, hw, hl⟩ := h'.s5₂_forth hd w₁; ⟨w₂, Or.inr hw, hl⟩,
        fun w₂ ↦ let ⟨w₁, hw, hl⟩ := h'.s5₂_back hd w₂; ⟨w₁, Or.inr hw, hl⟩⟩

/-- Componentwise indexed union `(⋃ i, B₁ i, ⋃ i, B₂ i)` of any family of
$\mathsf{S5}$-bisimulations is an $\mathsf{S5}$-bisimulation. -/
theorem isS5Bisimulation_iUnion {ι : Sort ι}
    {B₁ : ι → SetRel M₁.W M₂.W} {B₂ : ι → SetRel M₁.D M₂.D}
    (hB : ∀ i, IsS5Bisimulation σ M₁ M₂ (B₁ i) (B₂ i)) :
    IsS5Bisimulation σ M₁ M₂ (⋃ i, B₁ i) (⋃ i, B₂ i) := by
  rw [isS5Bisimulation_iff]
  refine ⟨fun w₁ w₂ hw ↦ ?_, fun d₁ d₂ hd ↦ ?_⟩
  · obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp hw
    exact ⟨fun d₁ ↦ let ⟨d₂, hdi, hl⟩ := (hB i).s5₁_forth hwi d₁
        ⟨d₂, Set.mem_iUnion.mpr ⟨i, hdi⟩, hl⟩,
      fun d₂ ↦ let ⟨d₁, hdi, hl⟩ := (hB i).s5₁_back hwi d₂
        ⟨d₁, Set.mem_iUnion.mpr ⟨i, hdi⟩, hl⟩⟩
  · obtain ⟨i, hdi⟩ := Set.mem_iUnion.mp hd
    exact ⟨fun w₁ ↦ let ⟨w₂, hwi, hl⟩ := (hB i).s5₂_forth hdi w₁
        ⟨w₂, Set.mem_iUnion.mpr ⟨i, hwi⟩, hl⟩,
      fun w₂ ↦ let ⟨w₁, hwi, hl⟩ := (hB i).s5₂_back hdi w₂
        ⟨w₁, Set.mem_iUnion.mpr ⟨i, hwi⟩, hl⟩⟩

/-- Signature monotonicity for `IsS5Bisimulation`. -/
theorem IsS5Bisimulation.mono {B₁ : SetRel M₁.W M₂.W} {B₂ : SetRel M₁.D M₂.D}
    (hσ : σ' ⊆ σ) (hB : IsS5Bisimulation σ M₁ M₂ B₁ B₂) :
    IsS5Bisimulation σ' M₁ M₂ B₁ B₂ :=
  isS5Bisimulation_iff.mpr ⟨fun _ _ hw ↦
      ⟨fun d₁ ↦ let ⟨d₂, hd, hl⟩ := hB.s5₁_forth hw d₁; ⟨d₂, hd, hl.mono hσ⟩,
       fun d₂ ↦ let ⟨d₁, hd, hl⟩ := hB.s5₁_back hw d₂; ⟨d₁, hd, hl.mono hσ⟩⟩,
    fun _ _ hd ↦
      ⟨fun w₁ ↦ let ⟨w₂, hw, hl⟩ := hB.s5₂_forth hd w₁; ⟨w₂, hw, hl.mono hσ⟩,
       fun w₂ ↦ let ⟨w₁, hw, hl⟩ := hB.s5₂_back hd w₂; ⟨w₁, hw, hl.mono hσ⟩⟩⟩

/-- Pointed $\sigma$-$\mathsf{S5}$-bisimilarity
$\mathfrak{M}_1, w_1, d_1 \sim_\sigma^{\mathsf{S5}} \mathfrak{M}_2, w_2, d_2$. -/
def S5Bisimilar (σ : Set P) (M₁ : S5Structure.{u, w₁, w₂} P) (w₁ : M₁.W) (d₁ : M₁.D)
    (M₂ : S5Structure.{u, w₃, w₄} P) (w₂ : M₂.W) (d₂ : M₂.D) : Prop :=
  ∃ (B₁ : SetRel M₁.W M₂.W) (B₂ : SetRel M₁.D M₂.D),
    IsS5Bisimulation σ M₁ M₂ B₁ B₂ ∧ (w₁, w₂) ∈ B₁ ∧ (d₁, d₂) ∈ B₂ ∧
      LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂

/-- Definitional expansion of `FirstOrderModal.S5Bisimilar`. -/
lemma s5Bisimilar_def (σ : Set P) (M₁ : S5Structure.{u, w₁, w₂} P) (w₁ : M₁.W) (d₁ : M₁.D)
    (M₂ : S5Structure.{u, w₃, w₄} P) (w₂ : M₂.W) (d₂ : M₂.D) :
    S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ =
      ∃ (B₁ : SetRel M₁.W M₂.W) (B₂ : SetRel M₁.D M₂.D),
        IsS5Bisimulation σ M₁ M₂ B₁ B₂ ∧ (w₁, w₂) ∈ B₁ ∧ (d₁, d₂) ∈ B₂ ∧
          LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ := by rfl

/-- Unfolding characterization of `FirstOrderModal.S5Bisimilar`. -/
@[simp, grind =]
theorem s5Bisimilar_iff {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ ↔
      ∃ (B₁ : SetRel M₁.W M₂.W) (B₂ : SetRel M₁.D M₂.D),
        IsS5Bisimulation σ M₁ M₂ B₁ B₂ ∧ (w₁, w₂) ∈ B₁ ∧ (d₁, d₂) ∈ B₂ ∧
          LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ := by rfl

/-- World-level $\sigma$-$\mathsf{S5}$-bisimilarity
$\mathfrak{M}_1, w_1 \sim_\sigma \mathfrak{M}_2, w_2$. -/
def WorldS5Bisimilar (σ : Set P) (M₁ : S5Structure.{u, w₁, w₂} P) (w₁ : M₁.W)
    (M₂ : S5Structure.{u, w₃, w₄} P) (w₂ : M₂.W) : Prop :=
  ∃ (B₁ : SetRel M₁.W M₂.W) (B₂ : SetRel M₁.D M₂.D),
    IsS5Bisimulation σ M₁ M₂ B₁ B₂ ∧ (w₁, w₂) ∈ B₁

/-- Definitional expansion of `FirstOrderModal.WorldS5Bisimilar`. -/
lemma worldS5Bisimilar_def (σ : Set P) (M₁ : S5Structure.{u, w₁, w₂} P) (w₁ : M₁.W)
    (M₂ : S5Structure.{u, w₃, w₄} P) (w₂ : M₂.W) :
    WorldS5Bisimilar σ M₁ w₁ M₂ w₂ =
      ∃ (B₁ : SetRel M₁.W M₂.W) (B₂ : SetRel M₁.D M₂.D),
        IsS5Bisimulation σ M₁ M₂ B₁ B₂ ∧ (w₁, w₂) ∈ B₁ := by rfl

/-- Unfolding characterization of `FirstOrderModal.WorldS5Bisimilar`. -/
@[simp, grind =]
theorem worldS5Bisimilar_iff {w₁ : M₁.W} {w₂ : M₂.W} :
    WorldS5Bisimilar σ M₁ w₁ M₂ w₂ ↔
      ∃ (B₁ : SetRel M₁.W M₂.W) (B₂ : SetRel M₁.D M₂.D),
        IsS5Bisimulation σ M₁ M₂ B₁ B₂ ∧ (w₁, w₂) ∈ B₁ := by rfl

/-- Domain-level $\sigma$-$\mathsf{S5}$-bisimilarity
$\mathfrak{M}_1, d_1 \sim_\sigma \mathfrak{M}_2, d_2$. -/
def DomainS5Bisimilar (σ : Set P) (M₁ : S5Structure.{u, w₁, w₂} P) (d₁ : M₁.D)
    (M₂ : S5Structure.{u, w₃, w₄} P) (d₂ : M₂.D) : Prop :=
  ∃ (B₁ : SetRel M₁.W M₂.W) (B₂ : SetRel M₁.D M₂.D),
    IsS5Bisimulation σ M₁ M₂ B₁ B₂ ∧ (d₁, d₂) ∈ B₂

/-- Definitional expansion of `FirstOrderModal.DomainS5Bisimilar`. -/
lemma domainS5Bisimilar_def (σ : Set P) (M₁ : S5Structure.{u, w₁, w₂} P) (d₁ : M₁.D)
    (M₂ : S5Structure.{u, w₃, w₄} P) (d₂ : M₂.D) :
    DomainS5Bisimilar σ M₁ d₁ M₂ d₂ =
      ∃ (B₁ : SetRel M₁.W M₂.W) (B₂ : SetRel M₁.D M₂.D),
        IsS5Bisimulation σ M₁ M₂ B₁ B₂ ∧ (d₁, d₂) ∈ B₂ := by rfl

/-- Unfolding characterization of `FirstOrderModal.DomainS5Bisimilar`. -/
@[simp, grind =]
theorem domainS5Bisimilar_iff {d₁ : M₁.D} {d₂ : M₂.D} :
    DomainS5Bisimilar σ M₁ d₁ M₂ d₂ ↔
      ∃ (B₁ : SetRel M₁.W M₂.W) (B₂ : SetRel M₁.D M₂.D),
        IsS5Bisimulation σ M₁ M₂ B₁ B₂ ∧ (d₁, d₂) ∈ B₂ := by rfl

/-- Characterization theorem equating factorized $\sigma$-$\mathsf{S5}$-bisimilarity
`S5Bisimilar` with general $\sigma$-bisimilarity `Bisimilar` on `toKripkeStructure`. -/
theorem s5Bisimilar_iff_bisimilar {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ ↔
      Bisimilar σ M₁.toKripkeStructure w₁ d₁ M₂.toKripkeStructure w₂ d₂ := by
  constructor
  · intro h
    obtain ⟨B₁, B₂, hB, hw, hd, hl⟩ := s5Bisimilar_iff.mp h
    let B : SetRel (M₁.toKripkeStructure.W × M₁.toKripkeStructure.D)
        (M₂.toKripkeStructure.W × M₂.toKripkeStructure.D) :=
      {p | (p.1.1, p.2.1) ∈ B₁ ∧ (p.1.2, p.2.2) ∈ B₂ ∧
        LitTypeEquiv σ M₁ p.1.1 p.1.2 M₂ p.2.1 p.2.2}
    refine bisimilar_iff.mpr ⟨B, isBisimulation_iff.mpr ?_, hw, hd, hl⟩
    rintro v₁ e₁ v₂ e₂ ⟨hv, he, hlv⟩
    exact ⟨fun p hp ↦ hlv p hp,
      fun u₁ _ ↦ let ⟨u₂, hu, hlu⟩ := hB.s5₂_forth he u₁; ⟨u₂, trivial, hu, he, hlu⟩,
      fun u₂ _ ↦ let ⟨u₁, hu, hlu⟩ := hB.s5₂_back he u₂; ⟨u₁, trivial, hu, he, hlu⟩,
      fun f₁ ↦ let ⟨f₂, hf, hlf⟩ := hB.s5₁_forth hv f₁; ⟨f₂, hv, hf, hlf⟩,
      fun f₂ ↦ let ⟨f₁, hf, hlf⟩ := hB.s5₁_back hv f₂; ⟨f₁, hv, hf, hlf⟩⟩
  · intro h
    obtain ⟨B, hB, hmem⟩ := bisimilar_iff.mp h
    let B₁ : SetRel M₁.W M₂.W := {p | ∃ e₁ e₂, ((p.1, e₁), (p.2, e₂)) ∈ B}
    let B₂ : SetRel M₁.D M₂.D := {p | ∃ v₁ v₂, ((v₁, p.1), (v₂, p.2)) ∈ B}
    refine s5Bisimilar_iff.mpr ⟨B₁, B₂, isS5Bisimulation_iff.mpr ⟨?_, ?_⟩,
      ⟨d₁, d₂, hmem⟩, ⟨w₁, w₂, hmem⟩, fun p hp ↦ hB.interp_iff hmem hp⟩
    · rintro v₁ v₂ ⟨e₁, e₂, hv⟩
      exact ⟨fun f₁ ↦ let ⟨f₂, hf⟩ := hB.dom_forth hv f₁
          ⟨f₂, ⟨v₁, v₂, hf⟩, fun p hp ↦ hB.interp_iff hf hp⟩,
        fun f₂ ↦ let ⟨f₁, hf⟩ := hB.dom_back hv f₂
          ⟨f₁, ⟨v₁, v₂, hf⟩, fun p hp ↦ hB.interp_iff hf hp⟩⟩
    · rintro e₁ e₂ ⟨v₁, v₂, he⟩
      exact ⟨fun u₁ ↦ let ⟨u₂, _, hu⟩ := hB.world_forth he (show (v₁, u₁) ∈
            M₁.toKripkeStructure.rel from trivial)
          ⟨u₂, ⟨e₁, e₂, hu⟩, fun p hp ↦ hB.interp_iff hu hp⟩,
        fun u₂ ↦ let ⟨u₁, _, hu⟩ := hB.world_back he (show (v₂, u₂) ∈
            M₂.toKripkeStructure.rel from trivial)
          ⟨u₁, ⟨e₁, e₂, hu⟩, fun p hp ↦ hB.interp_iff hu hp⟩⟩

/-- Invariance of $\mathsf{S5}$-satisfaction under $\sigma$-$\mathsf{S5}$-bisimilarity. -/
theorem S5Bisimilar.satisfies_iff {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) {φ : Formula P} (hφ : φ.sigSet ⊆ σ) :
    M₁.Satisfies w₁ d₁ φ ↔ M₂.Satisfies w₂ d₂ φ :=
  (s5Bisimilar_iff_bisimilar.mp h).formulaEquiv φ hφ

/-- Reflexivity of `S5Bisimilar`. -/
theorem S5Bisimilar.refl (σ : Set P) (M : S5Structure.{u, w₁, w₂} P) (w : M.W) (d : M.D) :
    S5Bisimilar σ M w d M w d :=
  s5Bisimilar_iff.mpr ⟨SetRel.id, SetRel.id, isS5Bisimulation_id σ M, rfl, rfl,
    LitTypeEquiv.refl σ M w d⟩

/-- Symmetry of `S5Bisimilar`. -/
theorem S5Bisimilar.symm {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) : S5Bisimilar σ M₂ w₂ d₂ M₁ w₁ d₁ :=
  let ⟨B₁, B₂, hB, hw, hd, hl⟩ := s5Bisimilar_iff.mp h
  s5Bisimilar_iff.mpr ⟨B₁.inv, B₂.inv, hB.inv, hw, hd, hl.symm⟩

/-- Transitivity of `S5Bisimilar`. -/
theorem S5Bisimilar.trans {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    {w₃ : M₃.W} {d₃ : M₃.D}
    (h₁₂ : S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) (h₂₃ : S5Bisimilar σ M₂ w₂ d₂ M₃ w₃ d₃) :
    S5Bisimilar σ M₁ w₁ d₁ M₃ w₃ d₃ :=
  let ⟨B₁, B₂, hB, hw₁₂, hd₁₂, hl₁₂⟩ := s5Bisimilar_iff.mp h₁₂
  let ⟨C₁, C₂, hC, hw₂₃, hd₂₃, hl₂₃⟩ := s5Bisimilar_iff.mp h₂₃
  s5Bisimilar_iff.mpr ⟨B₁.comp C₁, B₂.comp C₂, hB.comp hC, ⟨w₂, hw₁₂, hw₂₃⟩,
    ⟨d₂, hd₁₂, hd₂₃⟩, hl₁₂.trans hl₂₃⟩

/-- Signature monotonicity of `S5Bisimilar`. -/
theorem S5Bisimilar.mono {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} (hσ : σ' ⊆ σ)
    (h : S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) : S5Bisimilar σ' M₁ w₁ d₁ M₂ w₂ d₂ :=
  let ⟨B₁, B₂, hB, hw, hd, hl⟩ := s5Bisimilar_iff.mp h
  s5Bisimilar_iff.mpr ⟨B₁, B₂, hB.mono hσ, hw, hd, hl.mono hσ⟩

/-- Reflexivity of `WorldS5Bisimilar`. -/
theorem WorldS5Bisimilar.refl (σ : Set P) (M : S5Structure.{u, w₁, w₂} P) (w : M.W) :
    WorldS5Bisimilar σ M w M w :=
  worldS5Bisimilar_iff.mpr ⟨SetRel.id, SetRel.id, isS5Bisimulation_id σ M, rfl⟩

/-- Symmetry of `WorldS5Bisimilar`. -/
theorem WorldS5Bisimilar.symm {w₁ : M₁.W} {w₂ : M₂.W} (h : WorldS5Bisimilar σ M₁ w₁ M₂ w₂) :
    WorldS5Bisimilar σ M₂ w₂ M₁ w₁ :=
  let ⟨B₁, B₂, hB, hw⟩ := worldS5Bisimilar_iff.mp h
  worldS5Bisimilar_iff.mpr ⟨B₁.inv, B₂.inv, hB.inv, hw⟩

/-- Transitivity of `WorldS5Bisimilar`. -/
theorem WorldS5Bisimilar.trans {w₁ : M₁.W} {w₂ : M₂.W} {w₃ : M₃.W}
    (h₁₂ : WorldS5Bisimilar σ M₁ w₁ M₂ w₂) (h₂₃ : WorldS5Bisimilar σ M₂ w₂ M₃ w₃) :
    WorldS5Bisimilar σ M₁ w₁ M₃ w₃ :=
  let ⟨B₁, B₂, hB, hw₁₂⟩ := worldS5Bisimilar_iff.mp h₁₂
  let ⟨C₁, C₂, hC, hw₂₃⟩ := worldS5Bisimilar_iff.mp h₂₃
  worldS5Bisimilar_iff.mpr ⟨B₁.comp C₁, B₂.comp C₂, hB.comp hC, ⟨w₂, hw₁₂, hw₂₃⟩⟩

/-- Signature monotonicity of `WorldS5Bisimilar`. -/
theorem WorldS5Bisimilar.mono {w₁ : M₁.W} {w₂ : M₂.W} (hσ : σ' ⊆ σ)
    (h : WorldS5Bisimilar σ M₁ w₁ M₂ w₂) : WorldS5Bisimilar σ' M₁ w₁ M₂ w₂ :=
  let ⟨B₁, B₂, hB, hw⟩ := worldS5Bisimilar_iff.mp h
  worldS5Bisimilar_iff.mpr ⟨B₁, B₂, hB.mono hσ, hw⟩

/-- World bisimilarity yields matching $\sigma$-$\mathsf{S5}$-bisimilar domain elements (forth).
-/
theorem WorldS5Bisimilar.exists_dom_forth {w₁ : M₁.W} {w₂ : M₂.W}
    (hw : WorldS5Bisimilar σ M₁ w₁ M₂ w₂) (d₁ : M₁.D) :
    ∃ d₂ : M₂.D, S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  let ⟨B₁, B₂, hB, hwB⟩ := worldS5Bisimilar_iff.mp hw
  let ⟨d₂, hd, hl⟩ := hB.s5₁_forth hwB d₁
  ⟨d₂, s5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hwB, hd, hl⟩⟩

/-- World bisimilarity yields matching $\sigma$-$\mathsf{S5}$-bisimilar domain elements (back). -/
theorem WorldS5Bisimilar.exists_dom_back {w₁ : M₁.W} {w₂ : M₂.W}
    (hw : WorldS5Bisimilar σ M₁ w₁ M₂ w₂) (d₂ : M₂.D) :
    ∃ d₁ : M₁.D, S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  let ⟨B₁, B₂, hB, hwB⟩ := worldS5Bisimilar_iff.mp hw
  let ⟨d₁, hd, hl⟩ := hB.s5₁_back hwB d₂
  ⟨d₁, s5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hwB, hd, hl⟩⟩

/-- Reflexivity of `DomainS5Bisimilar`. -/
theorem DomainS5Bisimilar.refl (σ : Set P) (M : S5Structure.{u, w₁, w₂} P) (d : M.D) :
    DomainS5Bisimilar σ M d M d :=
  domainS5Bisimilar_iff.mpr ⟨SetRel.id, SetRel.id, isS5Bisimulation_id σ M, rfl⟩

/-- Symmetry of `DomainS5Bisimilar`. -/
theorem DomainS5Bisimilar.symm {d₁ : M₁.D} {d₂ : M₂.D} (h : DomainS5Bisimilar σ M₁ d₁ M₂ d₂) :
    DomainS5Bisimilar σ M₂ d₂ M₁ d₁ :=
  let ⟨B₁, B₂, hB, hd⟩ := domainS5Bisimilar_iff.mp h
  domainS5Bisimilar_iff.mpr ⟨B₁.inv, B₂.inv, hB.inv, hd⟩

/-- Transitivity of `DomainS5Bisimilar`. -/
theorem DomainS5Bisimilar.trans {d₁ : M₁.D} {d₂ : M₂.D} {d₃ : M₃.D}
    (h₁₂ : DomainS5Bisimilar σ M₁ d₁ M₂ d₂) (h₂₃ : DomainS5Bisimilar σ M₂ d₂ M₃ d₃) :
    DomainS5Bisimilar σ M₁ d₁ M₃ d₃ :=
  let ⟨B₁, B₂, hB, hd₁₂⟩ := domainS5Bisimilar_iff.mp h₁₂
  let ⟨C₁, C₂, hC, hd₂₃⟩ := domainS5Bisimilar_iff.mp h₂₃
  domainS5Bisimilar_iff.mpr ⟨B₁.comp C₁, B₂.comp C₂, hB.comp hC, ⟨d₂, hd₁₂, hd₂₃⟩⟩

/-- Signature monotonicity of `DomainS5Bisimilar`. -/
theorem DomainS5Bisimilar.mono {d₁ : M₁.D} {d₂ : M₂.D} (hσ : σ' ⊆ σ)
    (h : DomainS5Bisimilar σ M₁ d₁ M₂ d₂) : DomainS5Bisimilar σ' M₁ d₁ M₂ d₂ :=
  let ⟨B₁, B₂, hB, hd⟩ := domainS5Bisimilar_iff.mp h
  domainS5Bisimilar_iff.mpr ⟨B₁, B₂, hB.mono hσ, hd⟩

/-- Domain bisimilarity yields matching $\sigma$-$\mathsf{S5}$-bisimilar worlds (forth). -/
theorem DomainS5Bisimilar.exists_world_forth {d₁ : M₁.D} {d₂ : M₂.D}
    (hd : DomainS5Bisimilar σ M₁ d₁ M₂ d₂) (w₁ : M₁.W) :
    ∃ w₂ : M₂.W, S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  let ⟨B₁, B₂, hB, hdB⟩ := domainS5Bisimilar_iff.mp hd
  let ⟨w₂, hw, hl⟩ := hB.s5₂_forth hdB w₁
  ⟨w₂, s5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hw, hdB, hl⟩⟩

/-- Domain bisimilarity yields matching $\sigma$-$\mathsf{S5}$-bisimilar worlds (back). -/
theorem DomainS5Bisimilar.exists_world_back {d₁ : M₁.D} {d₂ : M₂.D}
    (hd : DomainS5Bisimilar σ M₁ d₁ M₂ d₂) (w₂ : M₂.W) :
    ∃ w₁ : M₁.W, S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  let ⟨B₁, B₂, hB, hdB⟩ := domainS5Bisimilar_iff.mp hd
  let ⟨w₁, hw, hl⟩ := hB.s5₂_back hdB w₂
  ⟨w₁, s5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hw, hdB, hl⟩⟩

/-- Componentwise `(WorldS5Bisimilar, DomainS5Bisimilar)` forms an $\mathsf{S5}$-bisimulation
between `M₁` and `M₂`. -/
theorem isS5Bisimulation_world_domain (σ : Set P)
    (M₁ : S5Structure.{u, w₁, w₂} P) (M₂ : S5Structure.{u, w₃, w₄} P) :
    IsS5Bisimulation σ M₁ M₂
      {p | WorldS5Bisimilar σ M₁ p.1 M₂ p.2}
      {p | DomainS5Bisimilar σ M₁ p.1 M₂ p.2} := by
  rw [isS5Bisimulation_iff]
  refine ⟨fun w₁ w₂ hw ↦ ?_, fun d₁ d₂ hd ↦ ?_⟩
  · obtain ⟨B₁, B₂, hB, hwB⟩ := worldS5Bisimilar_iff.mp hw
    exact ⟨fun d₁ ↦ let ⟨d₂, hd, hl⟩ := hB.s5₁_forth hwB d₁
        ⟨d₂, domainS5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hd⟩, hl⟩,
      fun d₂ ↦ let ⟨d₁, hd, hl⟩ := hB.s5₁_back hwB d₂
        ⟨d₁, domainS5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hd⟩, hl⟩⟩
  · obtain ⟨B₁, B₂, hB, hdB⟩ := domainS5Bisimilar_iff.mp hd
    exact ⟨fun w₁ ↦ let ⟨w₂, hw, hl⟩ := hB.s5₂_forth hdB w₁
        ⟨w₂, worldS5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hw⟩, hl⟩,
      fun w₂ ↦ let ⟨w₁, hw, hl⟩ := hB.s5₂_back hdB w₂
        ⟨w₁, worldS5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hw⟩, hl⟩⟩

/-- Maximality of `(WorldS5Bisimilar, DomainS5Bisimilar)`: every
$\sigma$-$\mathsf{S5}$-bisimulation `(B₁, B₂)` is componentwise contained in it. -/
theorem IsS5Bisimulation.subset_world_domain {B₁ : SetRel M₁.W M₂.W} {B₂ : SetRel M₁.D M₂.D}
    (hB : IsS5Bisimulation σ M₁ M₂ B₁ B₂) :
    B₁ ⊆ {p | WorldS5Bisimilar σ M₁ p.1 M₂ p.2} ∧
      B₂ ⊆ {p | DomainS5Bisimilar σ M₁ p.1 M₂ p.2} :=
  ⟨fun _ hw ↦ worldS5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hw⟩,
   fun _ hd ↦ domainS5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hd⟩⟩

/-- Pointed $\sigma$-$\mathsf{S5}$-bisimilarity factors into world bisimilarity, domain
bisimilarity, and literal $\sigma$-type equivalence. -/
theorem s5Bisimilar_iff_world_and_domain_and_litTypeEquiv
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ ↔
      WorldS5Bisimilar σ M₁ w₁ M₂ w₂ ∧ DomainS5Bisimilar σ M₁ d₁ M₂ d₂ ∧
        LitTypeEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  ⟨fun h ↦ let ⟨B₁, B₂, hB, hw, hd, hl⟩ := s5Bisimilar_iff.mp h
    ⟨worldS5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hw⟩,
     domainS5Bisimilar_iff.mpr ⟨B₁, B₂, hB, hd⟩, hl⟩,
   fun ⟨hw, hd, hl⟩ ↦
    s5Bisimilar_iff.mpr ⟨_, _, isS5Bisimulation_world_domain σ M₁ M₂, hw, hd, hl⟩⟩

/-- Universe lifting of an `S5Structure` preserves $\sigma$-$\mathsf{S5}$-bisimilarity. -/
theorem s5Bisimilar_ulift_self (σ : Set P) (M : S5Structure.{u, w₁, w₂} P)
    (w : M.W) (d : M.D) :
    S5Bisimilar σ (M.ulift.{v₁, v₂}) ⟨w⟩ ⟨d⟩ M w d :=
  s5Bisimilar_iff_bisimilar.mpr (bisimilar_ulift_self σ M.toKripkeStructure w d)

/-- Universe lifting preserves and reflects $\sigma$-$\mathsf{S5}$-bisimilarity. -/
theorem s5Bisimilar_ulift_iff {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    S5Bisimilar σ (M₁.ulift.{v₁, v₂}) ⟨w₁⟩ ⟨d₁⟩ (M₂.ulift.{v₃, v₄}) ⟨w₂⟩ ⟨d₂⟩ ↔
      S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ := by
  have h₁ : S5Bisimilar σ (M₁.ulift.{v₁, v₂}) ⟨w₁⟩ ⟨d₁⟩ (M₂.ulift.{v₃, v₄}) ⟨w₂⟩ ⟨d₂⟩ ↔
      Bisimilar σ (M₁.toKripkeStructure.ulift.{v₁, v₂}) ⟨w₁⟩ ⟨d₁⟩
        (M₂.toKripkeStructure.ulift.{v₃, v₄}) ⟨w₂⟩ ⟨d₂⟩ :=
    s5Bisimilar_iff_bisimilar
  exact h₁.trans (bisimilar_ulift_iff.trans s5Bisimilar_iff_bisimilar.symm)

end S5Bisimulation

section FiniteDepthKBisimulation

variable {P : Type u} {σ σ' : Set P}
variable {M₁ : KripkeStructure.{u, w₁, w₂} P}
variable {M₂ : KripkeStructure.{u, w₃, w₄} P}
variable {M₃ : KripkeStructure.{u, w₅, w₆} P}

/-- A finite-depth $\sigma$-$k$-bisimulation between `M₁` and `M₂` is a family
`B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)` satisfying atomic agreement on `σ` and
domain zig-zag conditions at every level `i`, and stepping world zig-zag conditions from level
`j.succ` down to `j.castSucc`. -/
def IsKBisimulation (k : ℕ) (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P)
    (M₂ : KripkeStructure.{u, w₃, w₄} P)
    (B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)) : Prop :=
  ∀ i w₁ d₁ w₂ d₂, ((w₁, d₁), (w₂, d₂)) ∈ B i →
    (∀ p ∈ σ, d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p) ∧
    (∀ e₁, ∃ e₂, ((w₁, e₁), (w₂, e₂)) ∈ B i) ∧
    (∀ e₂, ∃ e₁, ((w₁, e₁), (w₂, e₂)) ∈ B i) ∧
    (∀ j : Fin k, i = j.succ →
      (∀ v₁, (w₁, v₁) ∈ M₁.rel → ∃ v₂, (w₂, v₂) ∈ M₂.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B j.castSucc) ∧
      (∀ v₂, (w₂, v₂) ∈ M₂.rel → ∃ v₁, (w₁, v₁) ∈ M₁.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B j.castSucc))

/-- Definitional expansion of `FirstOrderModal.IsKBisimulation`. -/
lemma isKBisimulation_def (k : ℕ) (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P)
    (M₂ : KripkeStructure.{u, w₃, w₄} P)
    (B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)) :
    IsKBisimulation k σ M₁ M₂ B =
      (∀ i w₁ d₁ w₂ d₂, ((w₁, d₁), (w₂, d₂)) ∈ B i →
        (∀ p ∈ σ, d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p) ∧
        (∀ e₁, ∃ e₂, ((w₁, e₁), (w₂, e₂)) ∈ B i) ∧
        (∀ e₂, ∃ e₁, ((w₁, e₁), (w₂, e₂)) ∈ B i) ∧
        (∀ j : Fin k, i = j.succ →
          (∀ v₁, (w₁, v₁) ∈ M₁.rel →
            ∃ v₂, (w₂, v₂) ∈ M₂.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B j.castSucc) ∧
          (∀ v₂, (w₂, v₂) ∈ M₂.rel →
            ∃ v₁, (w₁, v₁) ∈ M₁.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B j.castSucc))) := by rfl

/-- Unfolding characterization of `FirstOrderModal.IsKBisimulation`. -/
@[simp, grind =]
theorem isKBisimulation_iff {k : ℕ}
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)} :
    IsKBisimulation k σ M₁ M₂ B ↔
      ∀ i w₁ d₁ w₂ d₂, ((w₁, d₁), (w₂, d₂)) ∈ B i →
        (∀ p ∈ σ, d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p) ∧
        (∀ e₁, ∃ e₂, ((w₁, e₁), (w₂, e₂)) ∈ B i) ∧
        (∀ e₂, ∃ e₁, ((w₁, e₁), (w₂, e₂)) ∈ B i) ∧
        (∀ j : Fin k, i = j.succ →
          (∀ v₁, (w₁, v₁) ∈ M₁.rel →
            ∃ v₂, (w₂, v₂) ∈ M₂.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B j.castSucc) ∧
          (∀ v₂, (w₂, v₂) ∈ M₂.rel →
            ∃ v₁, (w₁, v₁) ∈ M₁.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B j.castSucc)) := by rfl

/-- Atomic interpretation agreement at level `i` of a $k$-bisimulation. -/
lemma IsKBisimulation.interp_iff {k : ℕ}
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsKBisimulation k σ M₁ M₂ B) {i : Fin (k + 1)}
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B i) {p : P} (hp : p ∈ σ) :
    d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p :=
  ((isKBisimulation_iff.mp hB) i w₁ d₁ w₂ d₂ hmem).1 p hp

/-- Atomic satisfaction agreement at level `i` of a $k$-bisimulation. -/
lemma IsKBisimulation.atom_iff {k : ℕ}
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsKBisimulation k σ M₁ M₂ B) {i : Fin (k + 1)}
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B i) {p : P} (hp : p ∈ σ) :
    M₁.Satisfies w₁ d₁ (.atom p) ↔ M₂.Satisfies w₂ d₂ (.atom p) :=
  hB.interp_iff hmem hp

/-- Domain forth condition `(d)` at level `i` of a $k$-bisimulation. -/
lemma IsKBisimulation.dom_forth {k : ℕ}
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsKBisimulation k σ M₁ M₂ B) {i : Fin (k + 1)}
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B i) (e₁ : M₁.D) :
    ∃ e₂ : M₂.D, ((w₁, e₁), (w₂, e₂)) ∈ B i :=
  ((isKBisimulation_iff.mp hB) i w₁ d₁ w₂ d₂ hmem).2.1 e₁

/-- Domain back condition `(d)` at level `i` of a $k$-bisimulation. -/
lemma IsKBisimulation.dom_back {k : ℕ}
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsKBisimulation k σ M₁ M₂ B) {i : Fin (k + 1)}
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B i) (e₂ : M₂.D) :
    ∃ e₁ : M₁.D, ((w₁, e₁), (w₂, e₂)) ∈ B i :=
  ((isKBisimulation_iff.mp hB) i w₁ d₁ w₂ d₂ hmem).2.2.1 e₂

/-- World forth condition `(w')` stepping from level `j.succ` down to `j.castSucc`. -/
lemma IsKBisimulation.world_forth {k : ℕ}
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsKBisimulation k σ M₁ M₂ B) {j : Fin k}
    {w₁ v₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B j.succ) (hw : (w₁, v₁) ∈ M₁.rel) :
    ∃ v₂ : M₂.W, (w₂, v₂) ∈ M₂.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B j.castSucc :=
  (((isKBisimulation_iff.mp hB) j.succ w₁ d₁ w₂ d₂ hmem).2.2.2 j rfl).1 v₁ hw

/-- World back condition `(w')` stepping from level `j.succ` down to `j.castSucc`. -/
lemma IsKBisimulation.world_back {k : ℕ}
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsKBisimulation k σ M₁ M₂ B) {j : Fin k}
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ v₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B j.succ) (hw : (w₂, v₂) ∈ M₂.rel) :
    ∃ v₁ : M₁.W, (w₁, v₁) ∈ M₁.rel ∧ ((v₁, d₁), (v₂, d₂)) ∈ B j.castSucc :=
  (((isKBisimulation_iff.mp hB) j.succ w₁ d₁ w₂ d₂ hmem).2.2.2 j rfl).2 v₂ hw

/-- Every $\sigma$-bisimulation induces a constant $\sigma$-$k$-bisimulation for any
$k \in \mathbb{N}$. -/
theorem IsBisimulation.isKBisimulation (k : ℕ) {B : SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsBisimulation σ M₁ M₂ B) : IsKBisimulation k σ M₁ M₂ (fun _ ↦ B) :=
  isKBisimulation_iff.mpr fun _ _ _ _ _ h ↦
    ⟨fun _ hp ↦ hB.interp_iff h hp, fun e₁ ↦ hB.dom_forth h e₁, fun e₂ ↦ hB.dom_back h e₂,
     fun _ _ ↦ ⟨fun _ hw ↦ hB.world_forth h hw, fun _ hw ↦ hB.world_back h hw⟩⟩

/-- Constant diagonal family `fun _ ↦ SetRel.id` is a $\sigma$-$k$-bisimulation on `M`. -/
theorem isKBisimulation_id (k : ℕ) (σ : Set P) (M : KripkeStructure.{u, w₁, w₂} P) :
    IsKBisimulation k σ M M (fun _ ↦ SetRel.id) :=
  (isBisimulation_id σ M).isKBisimulation k

/-- Levelwise inverse `fun i ↦ (B i).inv` of a $\sigma$-$k$-bisimulation is a
$\sigma$-$k$-bisimulation. -/
theorem IsKBisimulation.inv {k : ℕ}
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsKBisimulation k σ M₁ M₂ B) :
    IsKBisimulation k σ M₂ M₁ (fun i ↦ (B i).inv) := by
  rw [isKBisimulation_iff]
  intro i w₂ d₂ w₁ d₁ h
  have h' : ((w₁, d₁), (w₂, d₂)) ∈ B i := h
  refine ⟨fun _ hp ↦ (hB.interp_iff h' hp).symm,
    fun e₂ ↦ let ⟨e₁, h''⟩ := hB.dom_back h' e₂; ⟨e₁, h''⟩,
    fun e₁ ↦ let ⟨e₂, h''⟩ := hB.dom_forth h' e₁; ⟨e₂, h''⟩, fun j hj ↦ ?_⟩
  subst hj
  exact ⟨fun _ hv ↦ let ⟨v₁, hv₁, h''⟩ := hB.world_back h' hv; ⟨v₁, hv₁, h''⟩,
    fun _ hv ↦ let ⟨v₂, hv₂, h''⟩ := hB.world_forth h' hv; ⟨v₂, hv₂, h''⟩⟩

/-- Levelwise relational composition of two $\sigma$-$k$-bisimulations is a
$\sigma$-$k$-bisimulation. -/
theorem IsKBisimulation.comp {k : ℕ}
    {B₁ : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    {B₂ : Fin (k + 1) → SetRel (M₂.W × M₂.D) (M₃.W × M₃.D)}
    (h₁ : IsKBisimulation k σ M₁ M₂ B₁) (h₂ : IsKBisimulation k σ M₂ M₃ B₂) :
    IsKBisimulation k σ M₁ M₃ (fun i ↦ (B₁ i).comp (B₂ i)) := by
  rw [isKBisimulation_iff]
  rintro i w₁ d₁ w₃ d₃ ⟨⟨w₂, d₂⟩, h12, h23⟩
  refine ⟨fun p hp ↦ (h₁.interp_iff h12 hp).trans (h₂.interp_iff h23 hp),
    fun e₁ ↦ let ⟨e₂, h12'⟩ := h₁.dom_forth h12 e₁
      let ⟨e₃, h23'⟩ := h₂.dom_forth h23 e₂; ⟨e₃, ⟨(w₂, e₂), h12', h23'⟩⟩,
    fun e₃ ↦ let ⟨e₂, h23'⟩ := h₂.dom_back h23 e₃
      let ⟨e₁, h12'⟩ := h₁.dom_back h12 e₂; ⟨e₁, ⟨(w₂, e₂), h12', h23'⟩⟩,
    fun j hj ↦ ?_⟩
  subst hj
  exact ⟨fun v₁ hv₁ ↦ let ⟨v₂, hv₂, h12'⟩ := h₁.world_forth h12 hv₁
      let ⟨v₃, hv₃, h23'⟩ := h₂.world_forth h23 hv₂; ⟨v₃, hv₃, ⟨(v₂, d₂), h12', h23'⟩⟩,
    fun v₃ hv₃ ↦ let ⟨v₂, hv₂, h23'⟩ := h₂.world_back h23 hv₃
      let ⟨v₁, hv₁, h12'⟩ := h₁.world_back h12 hv₂; ⟨v₁, hv₁, ⟨(v₂, d₂), h12', h23'⟩⟩⟩

/-- Levelwise binary union of two $\sigma$-$k$-bisimulations is a
$\sigma$-$k$-bisimulation. -/
theorem IsKBisimulation.union {k : ℕ}
    {B₁ B₂ : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (h₁ : IsKBisimulation k σ M₁ M₂ B₁) (h₂ : IsKBisimulation k σ M₁ M₂ B₂) :
    IsKBisimulation k σ M₁ M₂ (fun i ↦ B₁ i ∪ B₂ i) := by
  rw [isKBisimulation_iff]
  rintro i w₁ d₁ w₂ d₂ (h | h)
  · refine ⟨fun _ hp ↦ h₁.interp_iff h hp,
      fun e₁ ↦ let ⟨e₂, h'⟩ := h₁.dom_forth h e₁; ⟨e₂, Or.inl h'⟩,
      fun e₂ ↦ let ⟨e₁, h'⟩ := h₁.dom_back h e₂; ⟨e₁, Or.inl h'⟩, fun j hj ↦ ?_⟩
    subst hj; exact ⟨fun _ hv ↦ let ⟨v₂, hv₂, h'⟩ := h₁.world_forth h hv; ⟨v₂, hv₂, Or.inl h'⟩,
      fun _ hv ↦ let ⟨v₁, hv₁, h'⟩ := h₁.world_back h hv; ⟨v₁, hv₁, Or.inl h'⟩⟩
  · refine ⟨fun _ hp ↦ h₂.interp_iff h hp,
      fun e₁ ↦ let ⟨e₂, h'⟩ := h₂.dom_forth h e₁; ⟨e₂, Or.inr h'⟩,
      fun e₂ ↦ let ⟨e₁, h'⟩ := h₂.dom_back h e₂; ⟨e₁, Or.inr h'⟩, fun j hj ↦ ?_⟩
    subst hj; exact ⟨fun _ hv ↦ let ⟨v₂, hv₂, h'⟩ := h₂.world_forth h hv; ⟨v₂, hv₂, Or.inr h'⟩,
      fun _ hv ↦ let ⟨v₁, hv₁, h'⟩ := h₂.world_back h hv; ⟨v₁, hv₁, Or.inr h'⟩⟩

/-- Levelwise indexed union of any family of $\sigma$-$k$-bisimulations is a
$\sigma$-$k$-bisimulation. -/
theorem isKBisimulation_iUnion {ι : Sort ι} {k : ℕ}
    {B : ι → Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : ∀ s, IsKBisimulation k σ M₁ M₂ (B s)) :
    IsKBisimulation k σ M₁ M₂ (fun i ↦ ⋃ s, B s i) := by
  rw [isKBisimulation_iff]
  intro i w₁ d₁ w₂ d₂ hmem
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hmem
  refine ⟨fun _ hp ↦ (hB s).interp_iff hs hp,
    fun e₁ ↦ let ⟨e₂, h'⟩ := (hB s).dom_forth hs e₁; ⟨e₂, Set.mem_iUnion.mpr ⟨s, h'⟩⟩,
    fun e₂ ↦ let ⟨e₁, h'⟩ := (hB s).dom_back hs e₂; ⟨e₁, Set.mem_iUnion.mpr ⟨s, h'⟩⟩,
    fun j hj ↦ ?_⟩
  subst hj
  exact ⟨fun _ hv ↦ let ⟨v₂, hv₂, h'⟩ := (hB s).world_forth hs hv
      ⟨v₂, hv₂, Set.mem_iUnion.mpr ⟨s, h'⟩⟩,
    fun _ hv ↦ let ⟨v₁, hv₁, h'⟩ := (hB s).world_back hs hv
      ⟨v₁, hv₁, Set.mem_iUnion.mpr ⟨s, h'⟩⟩⟩

/-- Signature monotonicity for `IsKBisimulation`. -/
theorem IsKBisimulation.mono {k : ℕ}
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hσ : σ' ⊆ σ) (hB : IsKBisimulation k σ M₁ M₂ B) :
    IsKBisimulation k σ' M₁ M₂ B :=
  isKBisimulation_iff.mpr fun _ _ _ _ _ hmem ↦
    ⟨fun _ hp ↦ hB.interp_iff hmem (hσ hp), fun e₁ ↦ hB.dom_forth hmem e₁,
     fun e₂ ↦ hB.dom_back hmem e₂,
     fun _ hj ↦ ⟨fun _ hv ↦ hB.world_forth (hj ▸ hmem) hv,
       fun _ hv ↦ hB.world_back (hj ▸ hmem) hv⟩⟩

/-- Bottom truncation: restricting a $\sigma$-$k$-bisimulation to levels `0, ..., k'` for
`k' ≤ k` yields a $\sigma$-$k'$-bisimulation. -/
theorem IsKBisimulation.take {k k' : ℕ} (hk : k' ≤ k)
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsKBisimulation k σ M₁ M₂ B) :
    IsKBisimulation k' σ M₁ M₂
      (fun i ↦ B ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hk)⟩) := by
  rw [isKBisimulation_iff]
  intro i w₁ d₁ w₂ d₂ hmem
  refine ⟨fun _ hp ↦ hB.interp_iff hmem hp, fun e₁ ↦ hB.dom_forth hmem e₁,
    fun e₂ ↦ hB.dom_back hmem e₂, fun j hj ↦ ?_⟩
  let j' : Fin k := ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩
  have hmem' : ((w₁, d₁), (w₂, d₂)) ∈ B j'.succ :=
    (Fin.ext (by simp [j', hj]) :
      (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hk)⟩ : Fin (k + 1)) = j'.succ) ▸ hmem
  exact ⟨fun _ hv ↦ hB.world_forth hmem' hv, fun _ hv ↦ hB.world_back hmem' hv⟩

/-- Top-aligned shift truncation: restricting a $\sigma$-$k$-bisimulation to its top `k' + 1`
levels `i ↦ B (i + (k - k'))` for `k' ≤ k` yields a $\sigma$-$k'$-bisimulation agreeing with
`B` at the top level `Fin.last k'`. -/
theorem IsKBisimulation.shift {k k' : ℕ} (hk : k' ≤ k)
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsKBisimulation k σ M₁ M₂ B) :
    IsKBisimulation k' σ M₁ M₂ (fun i ↦ B ⟨i.1 + (k - k'), by omega⟩) := by
  rw [isKBisimulation_iff]
  intro i w₁ d₁ w₂ d₂ hmem
  refine ⟨fun _ hp ↦ hB.interp_iff hmem hp, fun e₁ ↦ hB.dom_forth hmem e₁,
    fun e₂ ↦ hB.dom_back hmem e₂, fun j hj ↦ ?_⟩
  let j' : Fin k := ⟨j.1 + (k - k'), by omega⟩
  have hmem' : ((w₁, d₁), (w₂, d₂)) ∈ B j'.succ :=
    (Fin.ext (by simp [j', hj]; omega) :
      (⟨i.1 + (k - k'), by omega⟩ : Fin (k + 1)) = j'.succ) ▸ hmem
  rw [show (⟨j.castSucc.1 + (k - k'), by omega⟩ : Fin (k + 1)) = j'.castSucc from
    Fin.ext (by simp [j'])]
  exact ⟨fun _ hv ↦ hB.world_forth hmem' hv, fun _ hv ↦ hB.world_back hmem' hv⟩

/-- Bounded-depth invariance: pairs related at level `i` of a $\sigma$-$k$-bisimulation agree
on all $\sigma$-formulas of modal depth at most `i.1`. -/
theorem IsKBisimulation.satisfies_iff_of_modalDepth_le {k : ℕ}
    {B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D)}
    (hB : IsKBisimulation k σ M₁ M₂ B) {i : Fin (k + 1)}
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hmem : ((w₁, d₁), (w₂, d₂)) ∈ B i) {φ : Formula P}
    (hσ : φ.sigSet ⊆ σ) (hd : φ.modalDepth ≤ i.1) :
    M₁.Satisfies w₁ d₁ φ ↔ M₂.Satisfies w₂ d₂ φ := by
  induction φ generalizing i w₁ d₁ w₂ d₂ with
  | atom p => exact hB.atom_iff hmem (hσ rfl)
  | top => simp only [KripkeStructure.satisfies_iff, Formula.satisfies_top]
  | neg ψ ih => exact not_congr (ih hmem hσ hd)
  | and ψ χ ih₁ ih₂ =>
    exact and_congr
      (ih₁ hmem (fun p hp ↦ hσ (Or.inl hp)) (le_trans (le_max_left _ _) hd))
      (ih₂ hmem (fun p hp ↦ hσ (Or.inr hp)) (le_trans (le_max_right _ _) hd))
  | ex ψ ih =>
    simp only [KripkeStructure.satisfies_iff, Formula.satisfies_ex]
    exact ⟨fun ⟨e₁, he₁⟩ ↦ let ⟨e₂, h'⟩ := hB.dom_forth hmem e₁; ⟨e₂, (ih h' hσ hd).mp he₁⟩,
      fun ⟨e₂, he₂⟩ ↦ let ⟨e₁, h'⟩ := hB.dom_back hmem e₂; ⟨e₁, (ih h' hσ hd).mpr he₂⟩⟩
  | dia ψ ih =>
    simp only [Formula.modalDepth_dia] at hd
    let j : Fin k := ⟨i.1 - 1, by omega⟩
    have hj : i = j.succ := Fin.ext (by simp [j]; omega)
    have hdj : ψ.modalDepth ≤ j.castSucc.1 := by simp [j]; omega
    have hmemj : ((w₁, d₁), (w₂, d₂)) ∈ B j.succ := hj ▸ hmem
    simp only [KripkeStructure.satisfies_iff, Formula.satisfies_dia]
    exact ⟨fun ⟨v₁, hv₁, hψ⟩ ↦
        let ⟨v₂, hv₂, h'⟩ := hB.world_forth hmemj hv₁; ⟨v₂, hv₂, (ih h' hσ hdj).mp hψ⟩,
      fun ⟨v₂, hv₂, hψ⟩ ↦
        let ⟨v₁, hv₁, h'⟩ := hB.world_back hmemj hv₂; ⟨v₁, hv₁, (ih h' hσ hdj).mpr hψ⟩⟩

/-- Pointed $\sigma$-$k$-bisimilarity $\mathfrak{M}_1, w_1, d_1 \sim_\sigma^k
\mathfrak{M}_2, w_2, d_2$. -/
def KBisimilar (k : ℕ) (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P)
    (w₁ : M₁.W) (d₁ : M₁.D) (M₂ : KripkeStructure.{u, w₃, w₄} P)
    (w₂ : M₂.W) (d₂ : M₂.D) : Prop :=
  ∃ B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D),
    IsKBisimulation k σ M₁ M₂ B ∧ ((w₁, d₁), (w₂, d₂)) ∈ B (Fin.last k)

/-- Definitional expansion of `FirstOrderModal.KBisimilar`. -/
lemma kBisimilar_def (k : ℕ) (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P)
    (w₁ : M₁.W) (d₁ : M₁.D) (M₂ : KripkeStructure.{u, w₃, w₄} P)
    (w₂ : M₂.W) (d₂ : M₂.D) :
    KBisimilar k σ M₁ w₁ d₁ M₂ w₂ d₂ =
      ∃ B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D),
        IsKBisimulation k σ M₁ M₂ B ∧ ((w₁, d₁), (w₂, d₂)) ∈ B (Fin.last k) := by rfl

/-- Unfolding characterization of `FirstOrderModal.KBisimilar`. -/
@[simp, grind =]
theorem kBisimilar_iff {k : ℕ} {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    KBisimilar k σ M₁ w₁ d₁ M₂ w₂ d₂ ↔
      ∃ B : Fin (k + 1) → SetRel (M₁.W × M₁.D) (M₂.W × M₂.D),
        IsKBisimulation k σ M₁ M₂ B ∧ ((w₁, d₁), (w₂, d₂)) ∈ B (Fin.last k) := by rfl

/-- Pointed depth-$k$ formula equivalence $\mathfrak{M}_1, w_1, d_1 \equiv_\sigma^k
\mathfrak{M}_2, w_2, d_2$ over all $\sigma$-formulas of modal depth at most $k$. -/
def KFormulaEquiv (k : ℕ) (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P)
    (w₁ : M₁.W) (d₁ : M₁.D) (M₂ : KripkeStructure.{u, w₃, w₄} P)
    (w₂ : M₂.W) (d₂ : M₂.D) : Prop :=
  ∀ φ : Formula P, φ.sigSet ⊆ σ → φ.modalDepth ≤ k →
    (M₁.Satisfies w₁ d₁ φ ↔ M₂.Satisfies w₂ d₂ φ)

/-- Definitional expansion of `FirstOrderModal.KFormulaEquiv`. -/
lemma kFormulaEquiv_def (k : ℕ) (σ : Set P) (M₁ : KripkeStructure.{u, w₁, w₂} P)
    (w₁ : M₁.W) (d₁ : M₁.D) (M₂ : KripkeStructure.{u, w₃, w₄} P)
    (w₂ : M₂.W) (d₂ : M₂.D) :
    KFormulaEquiv k σ M₁ w₁ d₁ M₂ w₂ d₂ =
      ∀ φ : Formula P, φ.sigSet ⊆ σ → φ.modalDepth ≤ k →
        (M₁.Satisfies w₁ d₁ φ ↔ M₂.Satisfies w₂ d₂ φ) := by rfl

/-- Unfolding characterization of `FirstOrderModal.KFormulaEquiv`. -/
@[simp, grind =]
theorem kFormulaEquiv_iff {k : ℕ} {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    KFormulaEquiv k σ M₁ w₁ d₁ M₂ w₂ d₂ ↔
      ∀ φ : Formula P, φ.sigSet ⊆ σ → φ.modalDepth ≤ k →
        (M₁.Satisfies w₁ d₁ φ ↔ M₂.Satisfies w₂ d₂ φ) := by rfl

/-- Soundness of $k$-bisimilarity: `KBisimilar` implies `KFormulaEquiv`. -/
theorem KBisimilar.kFormulaEquiv {k : ℕ} {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : KBisimilar k σ M₁ w₁ d₁ M₂ w₂ d₂) : KFormulaEquiv k σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  let ⟨_, hB, hmem⟩ := kBisimilar_iff.mp h
  fun _ hσ hd ↦ hB.satisfies_iff_of_modalDepth_le hmem hσ (by simpa using hd)

/-- Reflexivity of `KBisimilar`. -/
theorem KBisimilar.refl (k : ℕ) (σ : Set P) (M : KripkeStructure.{u, w₁, w₂} P)
    (w : M.W) (d : M.D) : KBisimilar k σ M w d M w d :=
  kBisimilar_iff.mpr ⟨fun _ ↦ SetRel.id, isKBisimulation_id k σ M, rfl⟩

/-- Symmetry of `KBisimilar`. -/
theorem KBisimilar.symm {k : ℕ} {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : KBisimilar k σ M₁ w₁ d₁ M₂ w₂ d₂) : KBisimilar k σ M₂ w₂ d₂ M₁ w₁ d₁ :=
  let ⟨B, hB, hmem⟩ := kBisimilar_iff.mp h
  kBisimilar_iff.mpr ⟨fun i ↦ (B i).inv, hB.inv, hmem⟩

/-- Transitivity of `KBisimilar`. -/
theorem KBisimilar.trans {k : ℕ} {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    {w₃ : M₃.W} {d₃ : M₃.D}
    (h₁₂ : KBisimilar k σ M₁ w₁ d₁ M₂ w₂ d₂) (h₂₃ : KBisimilar k σ M₂ w₂ d₂ M₃ w₃ d₃) :
    KBisimilar k σ M₁ w₁ d₁ M₃ w₃ d₃ :=
  let ⟨B₁, hB₁, hmem₁⟩ := kBisimilar_iff.mp h₁₂
  let ⟨B₂, hB₂, hmem₂⟩ := kBisimilar_iff.mp h₂₃
  kBisimilar_iff.mpr ⟨fun i ↦ (B₁ i).comp (B₂ i), hB₁.comp hB₂, ⟨(w₂, d₂), hmem₁, hmem₂⟩⟩

/-- Depth monotonicity: $k$-bisimilarity implies $k'$-bisimilarity for all `k' ≤ k`. -/
theorem KBisimilar.mono {k k' : ℕ} (hk : k' ≤ k)
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : KBisimilar k σ M₁ w₁ d₁ M₂ w₂ d₂) : KBisimilar k' σ M₁ w₁ d₁ M₂ w₂ d₂ := by
  obtain ⟨B, hB, hmem⟩ := kBisimilar_iff.mp h
  refine kBisimilar_iff.mpr ⟨fun i ↦ B ⟨i.1 + (k - k'), by omega⟩, hB.shift hk, ?_⟩
  have hlast : (⟨(Fin.last k').1 + (k - k'), by omega⟩ : Fin (k + 1)) = Fin.last k :=
    Fin.ext (by simp; omega)
  change ((w₁, d₁), (w₂, d₂)) ∈ B ⟨(Fin.last k').1 + (k - k'), by omega⟩
  rw [hlast]; exact hmem

/-- Signature monotonicity of `KBisimilar`. -/
theorem KBisimilar.mono_sig {k : ℕ} (hσ : σ' ⊆ σ)
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : KBisimilar k σ M₁ w₁ d₁ M₂ w₂ d₂) : KBisimilar k σ' M₁ w₁ d₁ M₂ w₂ d₂ :=
  let ⟨B, hB, hmem⟩ := kBisimilar_iff.mp h; kBisimilar_iff.mpr ⟨B, hB.mono hσ, hmem⟩

/-- Full $\sigma$-bisimilarity implies $\sigma$-$k$-bisimilarity for every $k \in \mathbb{N}$. -/
theorem Bisimilar.kBisimilar (k : ℕ) {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂) : KBisimilar k σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  let ⟨B, hB, hmem⟩ := bisimilar_iff.mp h
  kBisimilar_iff.mpr ⟨fun _ ↦ B, hB.isKBisimulation k, hmem⟩

/-- Reflexivity of `KFormulaEquiv`. -/
theorem KFormulaEquiv.refl (k : ℕ) (σ : Set P) (M : KripkeStructure.{u, w₁, w₂} P)
    (w : M.W) (d : M.D) : KFormulaEquiv k σ M w d M w d := fun _ _ _ ↦ Iff.rfl

/-- Symmetry of `KFormulaEquiv`. -/
theorem KFormulaEquiv.symm {k : ℕ} {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : KFormulaEquiv k σ M₁ w₁ d₁ M₂ w₂ d₂) : KFormulaEquiv k σ M₂ w₂ d₂ M₁ w₁ d₁ :=
  fun φ hσ hd ↦ (h φ hσ hd).symm

/-- Transitivity of `KFormulaEquiv`. -/
theorem KFormulaEquiv.trans {k : ℕ} {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    {w₃ : M₃.W} {d₃ : M₃.D}
    (h₁₂ : KFormulaEquiv k σ M₁ w₁ d₁ M₂ w₂ d₂) (h₂₃ : KFormulaEquiv k σ M₂ w₂ d₂ M₃ w₃ d₃) :
    KFormulaEquiv k σ M₁ w₁ d₁ M₃ w₃ d₃ := fun φ hσ hd ↦ (h₁₂ φ hσ hd).trans (h₂₃ φ hσ hd)

/-- Depth monotonicity of `KFormulaEquiv`. -/
theorem KFormulaEquiv.mono {k k' : ℕ} (hk : k' ≤ k)
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (h : KFormulaEquiv k σ M₁ w₁ d₁ M₂ w₂ d₂) : KFormulaEquiv k' σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  fun φ hσ hd ↦ h φ hσ (le_trans hd hk)

/-- Full formula equivalence equals depth-$k$ formula equivalence for all $k \in \mathbb{N}$. -/
theorem formulaEquiv_iff_forall_kFormulaEquiv
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D} :
    FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ ↔ ∀ k : ℕ, KFormulaEquiv k σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  ⟨fun h _ φ hσ _ ↦ h φ hσ, fun h φ hσ ↦ h φ.modalDepth φ hσ le_rfl⟩

end FiniteDepthKBisimulation

section Witnesses

private def iterDia {P : Type u} : ℕ → Formula P → Formula P
  | 0, φ => φ
  | n + 1, φ => .dia (iterDia n φ)

private lemma sigSet_iterDia_top {P : Type u} (n : ℕ) :
    (iterDia n (.top : Formula P)).sigSet = ∅ := by
  induction n with | zero => rfl | succ n ih => exact ih

private lemma modalDepth_iterDia_top {P : Type u} (n : ℕ) :
    (iterDia n (.top : Formula P)).modalDepth = n := by
  induction n with | zero => rfl | succ n ih => simp [iterDia, ih]

private def chainKripke (n : ℕ) : KripkeStructure.{0, 0, 0} ℕ where
  W := Fin (n + 1)
  D := PUnit
  nonemptyW := ⟨0⟩
  nonemptyD := ⟨PUnit.unit⟩
  rel := {p | p.1.1 + 1 = p.2.1}
  interp _ _ := ∅

private lemma satisfies_iterDia_top_chainKripke_iff (n m : ℕ) (a : Fin (n + 1)) :
    (chainKripke n).Satisfies a PUnit.unit (iterDia m (.top : Formula ℕ)) ↔ a.1 + m ≤ n := by
  induction m generalizing a with
  | zero =>
    change True ↔ a.1 + 0 ≤ n
    simp [Nat.le_of_lt_succ a.isLt]
  | succ m ih =>
    change (∃ b : Fin (n + 1), a.1 + 1 = b.1 ∧
      (chainKripke n).Satisfies b PUnit.unit (iterDia m (.top : Formula ℕ))) ↔
        a.1 + (m + 1) ≤ n
    exact ⟨fun ⟨b, hb, hs⟩ ↦ by have := (ih b).mp hs; omega,
      fun hle ↦ let b : Fin (n + 1) := ⟨a.1 + 1, by omega⟩
        ⟨b, rfl, (ih b).mpr (by simp [b]; omega)⟩⟩

/-- Positive non-vacuity witness: there exist non-isomorphic Kripke structures `M₁` (one world,
one domain element) and `M₂` (two worlds, two domain elements, differing on predicate `1`) that
are `{0}`-bisimilar. -/
theorem exists_nontrivial_bisimilar :
    ∃ (M₁ M₂ : KripkeStructure.{0, 0, 0} ℕ) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
      Bisimilar {0} M₁ w₁ d₁ M₂ w₂ d₂ ∧ ¬ M₁.Satisfies w₁ d₁ (.atom 1) ∧
        M₂.Satisfies w₂ d₂ (.atom 1) := by
  let M₁ : KripkeStructure.{0, 0, 0} ℕ :=
    { W := PUnit, D := PUnit, nonemptyW := ⟨PUnit.unit⟩, nonemptyD := ⟨PUnit.unit⟩,
      rel := Set.univ, interp := fun _ p ↦ if p = 0 then Set.univ else ∅ }
  let M₂ : KripkeStructure.{0, 0, 0} ℕ :=
    { W := Bool, D := Bool, nonemptyW := ⟨true⟩, nonemptyD := ⟨true⟩,
      rel := Set.univ, interp := fun _ _ ↦ Set.univ }
  refine ⟨M₁, M₂, PUnit.unit, PUnit.unit, true, true, ?_, by simp [M₁], by simp [M₂]⟩
  refine bisimilar_iff.mpr ⟨Set.univ, ?_, trivial⟩
  rw [isBisimulation_iff]; intro _ _ _ _ _
  refine ⟨fun p hp ↦ ?_, fun _ _ ↦ ⟨true, trivial, trivial⟩,
    fun _ _ ↦ ⟨PUnit.unit, trivial, trivial⟩,
    fun _ ↦ ⟨true, trivial⟩, fun _ ↦ ⟨PUnit.unit, trivial⟩⟩
  obtain rfl : p = 0 := hp; simp [M₁, M₂]

/-- Negative witness: there exist two structures agreeing on all `{0}`-atoms at `(w₁, d₁)` and
`(w₂, d₂)` that are not `{0}`-bisimilar (separated by existential quantifier $\exists x\, p_0(x)$).
-/
theorem exists_nontrivial_not_bisimilar :
    ∃ (M₁ M₂ : KripkeStructure.{0, 0, 0} ℕ) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
      (∀ p ∈ ({0} : Set ℕ), d₁ ∈ M₁.interp w₁ p ↔ d₂ ∈ M₂.interp w₂ p) ∧
        ¬ Bisimilar {0} M₁ w₁ d₁ M₂ w₂ d₂ := by
  let M₁ : KripkeStructure.{0, 0, 0} ℕ :=
    { W := PUnit, D := Bool, nonemptyW := ⟨PUnit.unit⟩, nonemptyD := ⟨false⟩,
      rel := ∅, interp := fun _ p ↦ if p = 0 then {true} else ∅ }
  let M₂ : KripkeStructure.{0, 0, 0} ℕ :=
    { W := PUnit, D := PUnit, nonemptyW := ⟨PUnit.unit⟩, nonemptyD := ⟨PUnit.unit⟩,
      rel := ∅, interp := fun _ _ ↦ ∅ }
  refine ⟨M₁, M₂, PUnit.unit, false, PUnit.unit, PUnit.unit,
    fun p hp ↦ by obtain rfl : p = 0 := hp; simp [M₁, M₂], fun hbis ↦ ?_⟩
  have heq := hbis.formulaEquiv (.ex (.atom 0)) (by simp)
  have h₂ := heq.mp (⟨true, by simp [M₁]⟩ : M₁.Satisfies PUnit.unit false (.ex (.atom 0)))
  simp [M₂] at h₂

/-- Positive non-vacuity witness for factorized $\mathsf{S5}$-bisimilarity across distinct
$\mathsf{S5}$-structures. -/
theorem exists_nontrivial_s5Bisimilar :
    ∃ (M₁ M₂ : S5Structure.{0, 0, 0} ℕ) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
      S5Bisimilar {0} M₁ w₁ d₁ M₂ w₂ d₂ ∧
        ¬ M₁.Satisfies w₁ d₁ (.atom 1) ∧ M₂.Satisfies w₂ d₂ (.atom 1) := by
  let M₁ : S5Structure.{0, 0, 0} ℕ :=
    { W := PUnit, D := Bool, nonemptyW := ⟨PUnit.unit⟩, nonemptyD := ⟨true⟩,
      interp := fun _ p ↦ if p = 0 then {true} else ∅ }
  let M₂ : S5Structure.{0, 0, 0} ℕ :=
    { W := Bool, D := Bool, nonemptyW := ⟨true⟩, nonemptyD := ⟨true⟩,
      interp := fun _ p ↦ if p = 0 then {true} else Set.univ }
  refine ⟨M₁, M₂, PUnit.unit, true, true, true, ?_, by simp [M₁], by simp [M₂]⟩
  refine s5Bisimilar_iff.mpr ⟨Set.univ, SetRel.id, ?_, trivial, rfl,
    fun p hp ↦ by obtain rfl : p = 0 := hp; simp [M₁, M₂]⟩
  rw [isS5Bisimulation_iff]
  refine ⟨fun _ _ _ ↦ ⟨fun d₁ ↦ ⟨d₁, rfl, ?_⟩, fun d₂ ↦ ⟨d₂, rfl, ?_⟩⟩,
      fun _ _ h ↦ ?_⟩ <;>
    try (intro p hp; obtain rfl : p = 0 := hp; simp [M₁, M₂])
  rcases h with rfl
  refine ⟨fun _ ↦ ⟨true, trivial, ?_⟩, fun _ ↦ ⟨PUnit.unit, trivial, ?_⟩⟩ <;>
    (intro p hp; obtain rfl : p = 0 := hp; simp [M₁, M₂])

/-- Separation witness for every depth `k : ℕ`: finite chains of lengths `k + 2` and `k + 1`
are `k`-bisimilar at their roots, yet neither `(k + 1)`-bisimilar nor bisimilar. -/
theorem exists_kBisimilar_not_succ_not_bisimilar (k : ℕ) :
    ∃ (M₁ M₂ : KripkeStructure.{0, 0, 0} ℕ) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
      KBisimilar k {0} M₁ w₁ d₁ M₂ w₂ d₂ ∧
        ¬ KBisimilar (k + 1) {0} M₁ w₁ d₁ M₂ w₂ d₂ ∧
        ¬ Bisimilar {0} M₁ w₁ d₁ M₂ w₂ d₂ := by
  refine ⟨chainKripke (k + 1), chainKripke k, (0 : Fin (k + 2)), PUnit.unit,
    (0 : Fin (k + 1)), PUnit.unit, ?_, ?_, ?_⟩
  · let B : Fin (k + 1) →
        SetRel ((chainKripke (k + 1)).W × (chainKripke (k + 1)).D)
          ((chainKripke k).W × (chainKripke k).D) :=
      fun i ↦ {p | p.1.1.1 = p.2.1.1 ∧ p.1.1.1 + i.1 ≤ k}
    refine kBisimilar_iff.mpr ⟨B, ?_, rfl, by simp⟩
    rw [isKBisimulation_iff]
    rintro i a _ b _ ⟨hab, hle⟩
    dsimp only at hab hle
    refine ⟨fun _ _ ↦ by dsimp [chainKripke]; rfl,
      fun _ ↦ ⟨PUnit.unit, hab, hle⟩, fun _ ↦ ⟨PUnit.unit, hab, hle⟩, fun j hj ↦ ?_⟩
    subst hj
    have hjle : a.1 + (j.1 + 1) ≤ k := hle
    refine ⟨fun v₁ hv₁ ↦ ?_, fun v₂ hv₂ ↦ ?_⟩
    · have hv₁' : a.1 + 1 = v₁.1 := hv₁
      let v₂ : Fin (k + 1) := ⟨b.1 + 1, by omega⟩
      exact ⟨v₂, rfl, by dsimp [v₂]; omega, by change v₁.1 + j.1 ≤ k; omega⟩
    · have hv₂' : b.1 + 1 = v₂.1 := hv₂
      let v₁ : Fin (k + 2) := ⟨a.1 + 1, by omega⟩
      exact ⟨v₁, rfl, by dsimp [v₁]; omega, by change v₁.1 + j.1 ≤ k; dsimp [v₁]; omega⟩
  · intro hkb
    have heq := hkb.kFormulaEquiv (iterDia (k + 1) .top)
      (by simp [sigSet_iterDia_top]) (by simp [modalDepth_iterDia_top])
    have h₂ := (satisfies_iterDia_top_chainKripke_iff k (k + 1) 0).mp
      (heq.mp ((satisfies_iterDia_top_chainKripke_iff (k + 1) (k + 1) 0).mpr (by simp)))
    dsimp at h₂; omega
  · intro hbis
    have heq := hbis.formulaEquiv (iterDia (k + 1) .top) (by simp [sigSet_iterDia_top])
    have h₂ := (satisfies_iterDia_top_chainKripke_iff k (k + 1) 0).mp
      (heq.mp ((satisfies_iterDia_top_chainKripke_iff (k + 1) (k + 1) 0).mpr (by simp)))
    dsimp at h₂; omega

/-- Concrete separation witness at depth `1`: there exist structures that are `1`-bisimilar
at `(w₁, d₁)` and `(w₂, d₂)` without being bisimilar. -/
theorem exists_nontrivial_kBisimilar_not_bisimilar :
    ∃ (M₁ M₂ : KripkeStructure.{0, 0, 0} ℕ) (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D),
      KBisimilar 1 {0} M₁ w₁ d₁ M₂ w₂ d₂ ∧ ¬ Bisimilar {0} M₁ w₁ d₁ M₂ w₂ d₂ :=
  let ⟨M₁, M₂, w₁, d₁, w₂, d₂, h₁, _, hnot⟩ := exists_kBisimilar_not_succ_not_bisimilar 1
  ⟨M₁, M₂, w₁, d₁, w₂, d₂, h₁, hnot⟩

end Witnesses

end FirstOrderModal
