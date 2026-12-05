module

public import PaperLib.ModelTheory.Classification.Stability
public import Mathlib.ModelTheory.Types

import PaperLib.ModelTheory.Stability.Categoricity.Basic
import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity

/-!
# Cardinal Stability Spectrum, $\omega$-Stability, and Superstability

Shelah's global cardinal stability theory for first-order theories and structures over arbitrary
languages, bridging cardinal stability to local formula stability (`Theory.IsStable`) and proving
via binary splitting trees that every $\omega$-stable theory is superstable.

## Main declarations

* `FirstOrder.Language.Theory.IsStableInPower`, `FirstOrder.Language.IsStableInPower`:
  stability of a first-order theory or structure in cardinal power $\kappa$.
* `FirstOrder.Language.Theory.stabilitySpectrum`, `FirstOrder.Language.stabilitySpectrum`:
  the cardinal stability spectrum $\{\kappa \ge \aleph_0 : T \text{ is } \kappa\text{-stable}\}$.
* `FirstOrder.Language.Theory.IsOmegaStable`, `FirstOrder.Language.IsOmegaStable`,
  `FirstOrder.Language.Theory.IsSuperstable`, `FirstOrder.Language.IsSuperstable`:
  $\omega$-stability and superstability of theories and structures.
* `FirstOrder.Language.ElementarilyEquivalent.stabilitySpectrum_eq`,
  `FirstOrder.Language.Equiv.stabilitySpectrum_eq`: invariance under elementary equivalence and
  first-order isomorphism.
* `FirstOrder.Language.IsStableInPower.of_finite`,
  `FirstOrder.Language.stabilitySpectrum_eq_Ici_of_finite`,
  `FirstOrder.Language.isStableInPower_empty`, `FirstOrder.Language.stabilitySpectrum_empty`:
  full infinite stability spectra `Set.Ici ℵ₀` for finite structures and pure sets.
* `FirstOrder.Language.restrictCompleteType`, `FirstOrder.Language.cutSeq`,
  `FirstOrder.Language.Theory.IsStableInPower.card_completeType_fin_le`,
  `FirstOrder.Language.Theory.HasOrderProperty.not_isStableInPower`,
  `FirstOrder.Language.Theory.IsStableInPower.isStable`:
  complete-type restriction, finite-tuple bounds, Dedekind-cut separation, and the Shelah bridge
  from cardinal stability to formula stability.
* `FirstOrder.Language.Theory.IsOmegaStable.isStableInPower`,
  `FirstOrder.Language.Theory.IsOmegaStable.isSuperstable`:
  stability of $\omega$-stable theories in all powers $\kappa \ge \max(\aleph_0, |\mathcal{L}|)$
  and superstability.
-/

@[expose] public section
universe u v u₁ u₂ w

namespace FirstOrder.Language
open Cardinal FirstOrder

/-! ### 1. Stability in Power, Stability Spectrum, $\omega$-Stability, and Superstability -/

section Definitions
/-- A first-order theory `T : L.Theory` is **stable in power `κ`** (or $\kappa$-stable) if for every
nonempty model `M : Type (max u v w)` of `T` and every parameter subset `A : Set M` with `#A ≤ κ`,
the space `(L[[A]].completeTheory M).CompleteType (Fin 1)` of complete $1$-types over `A` in `M` has
cardinality at most `κ`. -/
def Theory.IsStableInPower {L : Language.{u, v}} (T : L.Theory) (κ : Cardinal.{max u v w}) : Prop :=
  ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Set M),
    #A ≤ κ → #((L[[A]].completeTheory M).CompleteType (Fin 1)) ≤ κ

/-- Definitional equality for `FirstOrder.Language.Theory.IsStableInPower`. -/
theorem Theory.isStableInPower_def {L : Language.{u, v}} (T : L.Theory)
    (κ : Cardinal.{max u v w}) : T.IsStableInPower κ =
      (∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Set M),
        #A ≤ κ → #((L[[A]].completeTheory M).CompleteType (Fin 1)) ≤ κ) := rfl

/-- Unfolding characterization of `FirstOrder.Language.Theory.IsStableInPower`. -/
@[grind =] theorem Theory.isStableInPower_iff {L : Language.{u, v}} {T : L.Theory}
    {κ : Cardinal.{max u v w}} : T.IsStableInPower κ ↔
      ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Set M),
        #A ≤ κ → #((L[[A]].completeTheory M).CompleteType (Fin 1)) ≤ κ := Iff.rfl

/-- An `L`-structure `M₀` is **stable in power `κ`** if its complete theory `L.completeTheory M₀` is
stable in power `κ`. -/
def IsStableInPower (L : Language.{u, v}) (M₀ : Type*) [L.Structure M₀]
    (κ : Cardinal.{max u v w}) : Prop := (L.completeTheory M₀).IsStableInPower κ

/-- Definitional equality for `FirstOrder.Language.IsStableInPower`. -/
theorem isStableInPower_def (L : Language.{u, v}) (M₀ : Type*) [L.Structure M₀]
    (κ : Cardinal.{max u v w}) :
    L.IsStableInPower M₀ κ = (L.completeTheory M₀).IsStableInPower κ := rfl

/-- An `L`-structure `M₀` is stable in power `κ` if and only if `L.completeTheory M₀` is stable in
power `κ`. -/
@[simp, grind =] theorem isStableInPower_iff {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀]
    {κ : Cardinal.{max u v w}} :
    L.IsStableInPower M₀ κ ↔ (L.completeTheory M₀).IsStableInPower κ := Iff.rfl

/-- The **stability spectrum** of a theory `T : L.Theory` is the set of infinite cardinals `κ ≥ ℵ₀`
(in the symbol universe `max u v` of `L`) in which `T` is stable. -/
def Theory.stabilitySpectrum {L : Language.{u, v}} (T : L.Theory) : Set Cardinal.{max u v} :=
  {κ : Cardinal.{max u v} | ℵ₀ ≤ κ ∧ T.IsStableInPower.{u, v, 0} κ}

/-- Definitional equality for `FirstOrder.Language.Theory.stabilitySpectrum`. -/
theorem Theory.stabilitySpectrum_def {L : Language.{u, v}} (T : L.Theory) :
    T.stabilitySpectrum = {κ : Cardinal.{max u v} | ℵ₀ ≤ κ ∧ T.IsStableInPower.{u, v, 0} κ} := rfl

/-- Membership in `T.stabilitySpectrum` is equivalent to `ℵ₀ ≤ κ` and
`T.IsStableInPower.{u, v, 0} κ`. -/
@[simp, grind =] theorem Theory.mem_stabilitySpectrum_iff {L : Language.{u, v}} {T : L.Theory}
    {κ : Cardinal.{max u v}} :
    κ ∈ T.stabilitySpectrum ↔ ℵ₀ ≤ κ ∧ T.IsStableInPower.{u, v, 0} κ := Iff.rfl

/-- The **stability spectrum** of an `L`-structure `M₀` is the stability spectrum of its complete
theory `L.completeTheory M₀`. -/
def stabilitySpectrum (L : Language.{u, v}) (M₀ : Type*) [L.Structure M₀] :
    Set Cardinal.{max u v} := (L.completeTheory M₀).stabilitySpectrum

/-- Definitional equality for `FirstOrder.Language.stabilitySpectrum`. -/
theorem stabilitySpectrum_def (L : Language.{u, v}) (M₀ : Type*) [L.Structure M₀] :
    L.stabilitySpectrum M₀ = (L.completeTheory M₀).stabilitySpectrum := rfl

/-- Membership in `L.stabilitySpectrum M₀` is equivalent to `ℵ₀ ≤ κ` and
`L.IsStableInPower.{u, v, 0} M₀ κ`. -/
@[simp, grind =] theorem mem_stabilitySpectrum_iff {L : Language.{u, v}} {M₀ : Type*}
    [L.Structure M₀] {κ : Cardinal.{max u v}} :
    κ ∈ L.stabilitySpectrum M₀ ↔ ℵ₀ ≤ κ ∧ L.IsStableInPower.{u, v, 0} M₀ κ := Iff.rfl

/-- A first-order theory `T : L.Theory` is **$\omega$-stable** if it is stable in power `ℵ₀`. -/
def Theory.IsOmegaStable {L : Language.{u, v}} (T : L.Theory) : Prop :=
  T.IsStableInPower.{u, v, 0} (ℵ₀ : Cardinal.{max u v})

/-- Definitional equality for `FirstOrder.Language.Theory.IsOmegaStable`. -/
theorem Theory.isOmegaStable_def {L : Language.{u, v}} (T : L.Theory) :
    T.IsOmegaStable = T.IsStableInPower.{u, v, 0} (ℵ₀ : Cardinal.{max u v}) := rfl

/-- A theory `T` is $\omega$-stable if and only if it is stable in power `ℵ₀`. -/
@[simp, grind =] theorem Theory.isOmegaStable_iff {L : Language.{u, v}} {T : L.Theory} :
    T.IsOmegaStable ↔ T.IsStableInPower.{u, v, 0} (ℵ₀ : Cardinal.{max u v}) := Iff.rfl

/-- An `L`-structure `M₀` is **$\omega$-stable** if its complete theory `L.completeTheory M₀` is
$\omega$-stable. -/
def IsOmegaStable (L : Language.{u, v}) (M₀ : Type*) [L.Structure M₀] : Prop :=
  (L.completeTheory M₀).IsOmegaStable

/-- Definitional equality for `FirstOrder.Language.IsOmegaStable`. -/
theorem isOmegaStable_def (L : Language.{u, v}) (M₀ : Type*) [L.Structure M₀] :
    L.IsOmegaStable M₀ = (L.completeTheory M₀).IsOmegaStable := rfl

/-- An `L`-structure `M₀` is $\omega$-stable if and only if `L.completeTheory M₀` is
$\omega$-stable. -/
@[simp, grind =] theorem isOmegaStable_iff {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀] :
    L.IsOmegaStable M₀ ↔ (L.completeTheory M₀).IsOmegaStable := Iff.rfl

/-- A first-order theory `T : L.Theory` is **superstable** if there exists an infinite cardinal `μ₀
≥ ℵ₀` such that `T` is stable in power `κ` for every cardinal `κ ≥ μ₀`. -/
def Theory.IsSuperstable {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∃ μ₀ : Cardinal.{max u v}, ℵ₀ ≤ μ₀ ∧ ∀ κ ≥ μ₀, T.IsStableInPower.{u, v, 0} κ

/-- Definitional equality for `FirstOrder.Language.Theory.IsSuperstable`. -/
theorem Theory.isSuperstable_def {L : Language.{u, v}} (T : L.Theory) : T.IsSuperstable =
    (∃ μ₀ : Cardinal.{max u v}, ℵ₀ ≤ μ₀ ∧ ∀ κ ≥ μ₀, T.IsStableInPower.{u, v, 0} κ) := rfl

/-- Unfolding characterization of `FirstOrder.Language.Theory.IsSuperstable`. -/
@[grind =] theorem Theory.isSuperstable_iff {L : Language.{u, v}} {T : L.Theory} :
    T.IsSuperstable ↔
      ∃ μ₀ : Cardinal.{max u v}, ℵ₀ ≤ μ₀ ∧ ∀ κ ≥ μ₀, T.IsStableInPower.{u, v, 0} κ := Iff.rfl

/-- An `L`-structure `M₀` is **superstable** if its complete theory `L.completeTheory M₀` is
superstable. -/
def IsSuperstable (L : Language.{u, v}) (M₀ : Type*) [L.Structure M₀] : Prop :=
  (L.completeTheory M₀).IsSuperstable

/-- Definitional equality for `FirstOrder.Language.IsSuperstable`. -/
theorem isSuperstable_def (L : Language.{u, v}) (M₀ : Type*) [L.Structure M₀] :
    L.IsSuperstable M₀ = (L.completeTheory M₀).IsSuperstable := rfl

/-- An `L`-structure `M₀` is superstable if and only if `L.completeTheory M₀` is superstable. -/
@[simp, grind =] theorem isSuperstable_iff {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀] :
    L.IsSuperstable M₀ ↔ (L.completeTheory M₀).IsSuperstable := Iff.rfl

/-- A theory `T` is $\omega$-stable if and only if `ℵ₀` belongs to `T.stabilitySpectrum`. -/
theorem Theory.isOmegaStable_iff_aleph0_mem_stabilitySpectrum {L : Language.{u, v}}
    (T : L.Theory) : T.IsOmegaStable ↔ (ℵ₀ : Cardinal.{max u v}) ∈ T.stabilitySpectrum :=
  ⟨fun h ↦ ⟨le_rfl, h⟩, fun h ↦ h.2⟩

/-- An `L`-structure `M₀` is $\omega$-stable if and only if `ℵ₀` belongs to `L.stabilitySpectrum
M₀`. -/
theorem isOmegaStable_iff_aleph0_mem_stabilitySpectrum (L : Language.{u, v}) (M₀ : Type*)
    [L.Structure M₀] : L.IsOmegaStable M₀ ↔ (ℵ₀ : Cardinal.{max u v}) ∈ L.stabilitySpectrum M₀ :=
  ⟨fun h ↦ ⟨le_rfl, h⟩, fun h ↦ h.2⟩

/-- A theory `T` is superstable if and only if `T.stabilitySpectrum` contains an upper ray `Set.Ici
μ₀` for some `μ₀ ≥ ℵ₀`. -/
theorem Theory.isSuperstable_iff_exists_Ici_subset_stabilitySpectrum {L : Language.{u, v}}
    (T : L.Theory) : T.IsSuperstable ↔
      ∃ μ₀ : Cardinal.{max u v}, ℵ₀ ≤ μ₀ ∧ Set.Ici μ₀ ⊆ T.stabilitySpectrum := by
  refine ⟨fun ⟨μ₀, hμ₀, h⟩ ↦ ⟨μ₀, hμ₀, fun κ hκ ↦ ⟨hμ₀.trans hκ, h κ hκ⟩⟩, ?_⟩
  rintro ⟨μ₀, hμ₀, h⟩; exact ⟨μ₀, hμ₀, fun κ hκ ↦ (h hκ).2⟩

/-- An `L`-structure `M₀` is superstable if and only if `L.stabilitySpectrum M₀` contains an upper
ray `Set.Ici μ₀` for some `μ₀ ≥ ℵ₀`. -/
theorem isSuperstable_iff_exists_Ici_subset_stabilitySpectrum (L : Language.{u, v}) (M₀ : Type*)
    [L.Structure M₀] : L.IsSuperstable M₀ ↔
      ∃ μ₀ : Cardinal.{max u v}, ℵ₀ ≤ μ₀ ∧ Set.Ici μ₀ ⊆ L.stabilitySpectrum M₀ :=
  Theory.isSuperstable_iff_exists_Ici_subset_stabilitySpectrum (L.completeTheory M₀)

/-- Monotonicity of `Theory.IsStableInPower` along theory extensions `T₁ ⊆ T₂`. -/
theorem Theory.IsStableInPower.mono {L : Language.{u, v}} {T₁ T₂ : L.Theory} (hsub : T₁ ⊆ T₂)
    {κ : Cardinal.{max u v w}} (h : T₁.IsStableInPower.{u, v, w} κ) :
    T₂.IsStableInPower.{u, v, w} κ := by
  intro M _ _ hM A hA
  have _ : M ⊨ T₁ := Theory.Model.mono hM hsub
  exact h M A hA
end Definitions

/-! ### 2. Invariance, Finite Structures, and Pure-Set Spectra -/

section InvarianceFiniteAndPureSets
/-- Elementarily equivalent `L`-structures are stable in the same cardinal powers `κ`. -/
theorem ElementarilyEquivalent.isStableInPower_iff {L : Language.{u, v}} {M₁ M₂ : Type*}
    [L.Structure M₁] [L.Structure M₂] (h : M₁ ≅[L] M₂) (κ : Cardinal.{max u v w}) :
    L.IsStableInPower M₁ κ ↔ L.IsStableInPower M₂ κ := by
  simp only [IsStableInPower, h.completeTheory_eq]

/-- Elementarily equivalent `L`-structures have identical stability spectra. -/
theorem ElementarilyEquivalent.stabilitySpectrum_eq {L : Language.{u, v}} {M₁ M₂ : Type*}
    [L.Structure M₁] [L.Structure M₂] (h : M₁ ≅[L] M₂) :
    L.stabilitySpectrum M₁ = L.stabilitySpectrum M₂ := by
  simp only [stabilitySpectrum, h.completeTheory_eq]

/-- Elementarily equivalent `L`-structures have the same $\omega$-stability. -/
theorem ElementarilyEquivalent.isOmegaStable_iff {L : Language.{u, v}} {M₁ M₂ : Type*}
    [L.Structure M₁] [L.Structure M₂] (h : M₁ ≅[L] M₂) :
    L.IsOmegaStable M₁ ↔ L.IsOmegaStable M₂ := by
  simp only [IsOmegaStable, h.completeTheory_eq]

/-- Elementarily equivalent `L`-structures have the same superstability. -/
theorem ElementarilyEquivalent.isSuperstable_iff {L : Language.{u, v}} {M₁ M₂ : Type*}
    [L.Structure M₁] [L.Structure M₂] (h : M₁ ≅[L] M₂) :
    L.IsSuperstable M₁ ↔ L.IsSuperstable M₂ := by
  simp only [IsSuperstable, h.completeTheory_eq]

/-- First-order isomorphic `L`-structures are stable in the same cardinal powers `κ`. -/
theorem Equiv.isStableInPower_iff {L : Language.{u, v}} {M₁ M₂ : Type*}
    [L.Structure M₁] [L.Structure M₂] (e : M₁ ≃[L] M₂) (κ : Cardinal.{max u v w}) :
    L.IsStableInPower M₁ κ ↔ L.IsStableInPower M₂ κ :=
  e.toElementaryEmbedding.elementarilyEquivalent.isStableInPower_iff κ

/-- First-order isomorphic `L`-structures have identical stability spectra. -/
theorem Equiv.stabilitySpectrum_eq {L : Language.{u, v}} {M₁ M₂ : Type*}
    [L.Structure M₁] [L.Structure M₂] (e : M₁ ≃[L] M₂) :
    L.stabilitySpectrum M₁ = L.stabilitySpectrum M₂ :=
  e.toElementaryEmbedding.elementarilyEquivalent.stabilitySpectrum_eq

/-- First-order isomorphic `L`-structures have the same $\omega$-stability. -/
theorem Equiv.isOmegaStable_iff {L : Language.{u, v}} {M₁ M₂ : Type*}
    [L.Structure M₁] [L.Structure M₂] (e : M₁ ≃[L] M₂) :
    L.IsOmegaStable M₁ ↔ L.IsOmegaStable M₂ :=
  e.toElementaryEmbedding.elementarilyEquivalent.isOmegaStable_iff

/-- First-order isomorphic `L`-structures have the same superstability. -/
theorem Equiv.isSuperstable_iff {L : Language.{u, v}} {M₁ M₂ : Type*}
    [L.Structure M₁] [L.Structure M₂] (e : M₁ ≃[L] M₂) :
    L.IsSuperstable M₁ ↔ L.IsSuperstable M₂ :=
  e.toElementaryEmbedding.elementarilyEquivalent.isSuperstable_iff

private lemma exists_realize_iff_of_finset_completeType {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} [Finite α] (p : (L.completeTheory M).CompleteType α) (F : Finset (L.Formula α)) :
    ∃ v : α → M, ∀ ψ ∈ F, ψ.Realize v ↔ Formula.equivSentence ψ ∈ p := by
  classical
  let G : Finset (L.Formula α) := F.image fun ψ ↦ if Formula.equivSentence ψ ∈ p then ψ else ψ.not
  have hG (θ) (hθ : θ ∈ G) : Formula.equivSentence θ ∈ p := by
    rcases Finset.mem_image.mp hθ with ⟨ψ, _, rfl⟩; split_ifs with hm
    · exact hm
    · rw [Formula.equivSentence_not]; exact (p.not_mem_iff _).mpr hm
  have hex : ∃ v : α → M, ∀ θ ∈ G, θ.Realize v := by
    let σ : L.Sentence := Formula.iExs α ((Formula.iInf (fun θ : G ↦ θ.1)).relabel Sum.inr)
    by_contra hno
    have hMnot : M ⊨ σ.not := (Sentence.realize_not M).mpr fun h ↦ by
      rcases Formula.realize_iExs.mp h with ⟨v, hv⟩
      rw [Formula.realize_relabel, Formula.realize_iInf] at hv
      exact hno ⟨v, fun θ hθ ↦ by simpa using hv ⟨θ, hθ⟩⟩
    obtain ⟨N⟩ := p.isMaximal.1
    let _ : L.Structure N := (L.lhomWithConstants α).reduct N
    have _ : (L.lhomWithConstants α).IsExpansionOn N :=
      (L.lhomWithConstants α).isExpansionOn_reduct N
    have _ : (N : Type _) ⊨ L.completeTheory M :=
      (LHom.onTheory_model (L.lhomWithConstants α) _).mp (Theory.Model.mono N.is_model p.subset)
    have hNnot := (Sentence.realize_not (N : Type _)).mp
      ((L.realize_iff_of_model_completeTheory M N σ.not).mpr hMnot)
    refine hNnot (Formula.realize_iExs.mpr ⟨fun a ↦ (L.con a : N), ?_⟩)
    rw [Formula.realize_relabel, Formula.realize_iInf]; intro ⟨θ, hθ⟩
    simpa using (Formula.realize_equivSentence _ _).mp (N.is_model.realize_of_mem _ (hG θ hθ))
  obtain ⟨v, hv⟩ := hex; refine ⟨v, fun ψ hψ ↦ ?_⟩
  have hvψ := hv _ (Finset.mem_image_of_mem _ hψ); split_ifs at hvψ with hm
  · exact ⟨fun _ ↦ hm, fun _ ↦ hvψ⟩
  · exact ⟨fun h ↦ (Formula.realize_not.mp hvψ h).elim, fun h ↦ (hm h).elim⟩

private lemma surjective_typeOf_of_finite (L : Language) (M : Type*) [L.Structure M] [Nonempty M]
    [Finite M] {α : Type*} [Finite α] :
    Function.Surjective
      ((L.completeTheory M).typeOf : (α → M) → (L.completeTheory M).CompleteType α) := by
  classical
  cases nonempty_fintype (α → M)
  intro p; by_contra hno
  have hex : ∀ v : α → M, ∃ ψ : L.Formula α, Formula.equivSentence ψ ∈ p ∧ ¬ ψ.Realize v := by
    intro v
    have hnot : ¬ ∀ θ, θ ∈ (L.completeTheory M).typeOf v ↔ θ ∈ p :=
      fun h ↦ hno ⟨v, SetLike.ext h⟩
    push Not at hnot; obtain ⟨θ, hθ⟩ := hnot
    obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective θ
    rw [Theory.CompleteType.formula_mem_typeOf] at hθ
    rcases hθ with ⟨hv, hnp⟩ | ⟨hnv, hp⟩
    · refine ⟨ψ.not, ?_, by simpa using hv⟩
      rw [Formula.equivSentence_not]; exact (p.not_mem_iff _).mpr hnp
    · exact ⟨ψ, hp, hnv⟩
  choose ψ hψp hψv using hex
  obtain ⟨v, hv⟩ := exists_realize_iff_of_finset_completeType p (Finset.univ.image ψ)
  exact hψv v ((hv (ψ v) (Finset.mem_image_of_mem ψ (Finset.mem_univ v))).mpr (hψp v))

/-- Every finite `L`-structure `M₀` is stable in every infinite cardinal power `κ ≥ ℵ₀`. -/
theorem IsStableInPower.of_finite {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀] [Finite M₀]
    {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ) : L.IsStableInPower M₀ κ := by
  intro M _ _ _ A _
  have hEE : M₀ ≅[L] M := elementarilyEquivalent_iff.mpr fun σ ↦
    (L.realize_iff_of_model_completeTheory M₀ M σ).symm
  have _ : Finite M :=
    (PaperLib.FirstOrder.Language.ElementarilyEquivalent.finite_iff hEE).mp ‹Finite M₀›
  have _ : Finite ((L[[A]].completeTheory M).CompleteType (Fin 1)) :=
    Finite.of_surjective _ (surjective_typeOf_of_finite L[[A]] M)
  exact (Cardinal.lt_aleph0_of_finite _).le.trans hκ

/-- Every finite `L`-structure `M₀` is $\omega$-stable. -/
theorem IsOmegaStable.of_finite {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀] [Finite M₀] :
    L.IsOmegaStable M₀ := IsStableInPower.of_finite le_rfl

/-- Every finite `L`-structure `M₀` is superstable. -/
theorem IsSuperstable.of_finite {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀] [Finite M₀] :
    L.IsSuperstable M₀ := ⟨ℵ₀, le_rfl, fun _ hκ ↦ IsStableInPower.of_finite hκ⟩

/-- Every finite `L`-structure `M₀` has stability spectrum `Set.Ici ℵ₀`. -/
theorem stabilitySpectrum_eq_Ici_of_finite {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀]
    [Finite M₀] : L.stabilitySpectrum M₀ = Set.Ici ℵ₀ := by
  ext κ; exact ⟨fun h ↦ h.1, fun hκ ↦ ⟨hκ, IsStableInPower.of_finite hκ⟩⟩

private def eqConstFormula (L : Language) {M : Type*} {A : Set M} (a : A) :
    L[[A]].Formula (Fin 1) := Term.equal (Term.var 0) (L.con a).term

private lemma eq_typeOf_of_eqConstFormula_mem {L : Language} {M : Type*} [L.Structure M]
    [Nonempty M] {A : Set M} {p : (L[[A]].completeTheory M).CompleteType (Fin 1)} {a : A}
    (ha : Formula.equivSentence (eqConstFormula L a) ∈ p) :
    p = (L[[A]].completeTheory M).typeOf (fun _ : Fin 1 ↦ (a : M)) := by
  classical
  apply SetLike.ext; intro σ; obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
  obtain ⟨v, hv⟩ := exists_realize_iff_of_finset_completeType p {eqConstFormula L a, ψ}
  have hva : v 0 = (a : M) := by simpa [eqConstFormula] using (hv _ (by simp)).mpr ha
  have hv_eq : v = fun _ : Fin 1 ↦ (a : M) := funext fun i ↦ by rw [Fin.eq_zero i, hva]
  rw [← hv ψ (by simp), Theory.CompleteType.formula_mem_typeOf, hv_eq]

private lemma subsingleton_omitting_eqConstFormula_empty (M : Type w) [Language.empty.Structure M]
    (A : Set M) :
    Subsingleton {p : (Language.empty[[A]].completeTheory M).CompleteType (Fin 1) //
      ∀ a : A, Formula.equivSentence (eqConstFormula Language.empty a) ∉ p} := by
  classical
  refine ⟨fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ Subtype.ext (SetLike.ext fun σ ↦ ?_)⟩
  obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
  let P : Finset A := Finset.univ.image (elimConstantsParam ψ)
  let F : Finset (Language.empty[[A]].Formula (Fin 1)) :=
    insert ψ (P.image (eqConstFormula Language.empty))
  obtain ⟨v₁, hv₁⟩ := exists_realize_iff_of_finset_completeType p₁ F
  obtain ⟨v₂, hv₂⟩ := exists_realize_iff_of_finset_completeType p₂ F
  have hv_ne {p : (Language.empty[[A]].completeTheory M).CompleteType (Fin 1)}
      (hp : ∀ a : A, Formula.equivSentence (eqConstFormula Language.empty a) ∉ p)
      {v : Fin 1 → M} (hv : ∀ χ ∈ F, χ.Realize v ↔ Formula.equivSentence χ ∈ p)
      (s : Fin (elimConstantsArity ψ)) : v 0 ≠ (elimConstantsParam ψ s : M) := fun hEq ↦ by
    have hm : eqConstFormula Language.empty (elimConstantsParam ψ s) ∈ F :=
      Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
    exact hp _ ((hv _ hm).mp (by simpa [eqConstFormula] using hEq))
  let iso : M ≃[Language.empty] M :=
    { toEquiv := Equiv.swap (v₁ 0) (v₂ 0)
      map_fun' := fun f ↦ isEmptyElim f
      map_rel' := fun r ↦ isEmptyElim r }
  rw [← hv₁ ψ (Finset.mem_insert_self _ _), ← hv₂ ψ (Finset.mem_insert_self _ _),
    ← realize_elimConstantsFormula_iff ψ v₁, ← realize_elimConstantsFormula_iff ψ v₂,
    ← StrongHomClass.realize_formula iso (elimConstantsFormula ψ)]
  refine iff_of_eq (congrArg (elimConstantsFormula ψ).Realize (funext fun z ↦ ?_))
  cases z with
  | inl i =>
    change Equiv.swap (v₁ 0) (v₂ 0) (v₁ i) = v₂ i
    rw [Fin.eq_zero i]; exact Equiv.swap_apply_left (v₁ 0) (v₂ 0)
  | inr s =>
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm (hv_ne hp₁ hv₁ s)) (Ne.symm (hv_ne hp₂ hv₂ s))

/-- Over `Language.empty`, every theory `T : Language.empty.Theory` is stable in every infinite
cardinal power `κ ≥ ℵ₀`. -/
theorem Theory.isStableInPower_empty (T : Language.empty.Theory) {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) : T.IsStableInPower.{0, 0, w} κ := by
  classical
  intro M _ _ _ A hA
  let T₀ := Language.empty[[A]].completeTheory M
  let Omit := {p : T₀.CompleteType (Fin 1) //
    ∀ a : A, Formula.equivSentence (eqConstFormula Language.empty a) ∉ p}
  have hOmit : #Omit ≤ 1 :=
    Cardinal.le_one_iff_subsingleton.mpr (subsingleton_omitting_eqConstFormula_empty M A)
  have hsurj : Function.Surjective (Sum.elim
      (fun a : A ↦ T₀.typeOf (fun _ : Fin 1 ↦ (a : M)))
      (Subtype.val : Omit → T₀.CompleteType (Fin 1))) := fun p ↦ by
    by_cases hex : ∃ a : A, Formula.equivSentence (eqConstFormula Language.empty a) ∈ p
    · obtain ⟨a, ha⟩ := hex; exact ⟨Sum.inl a, (eq_typeOf_of_eqConstFormula_mem ha).symm⟩
    · push Not at hex; exact ⟨Sum.inr ⟨p, hex⟩, rfl⟩
  refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact (add_le_add hA (hOmit.trans (Cardinal.one_lt_aleph0.le.trans hκ))).trans
    (Cardinal.add_eq_left hκ le_rfl).le

/-- Over `Language.empty`, every structure `M₀` is stable in every infinite cardinal power `κ ≥ ℵ₀`.
-/
theorem isStableInPower_empty (M₀ : Type*) [Language.empty.Structure M₀] {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) : Language.empty.IsStableInPower.{0, 0, w} M₀ κ :=
  Theory.isStableInPower_empty (Language.empty.completeTheory M₀) hκ

/-- Over `Language.empty`, every structure `M₀` is $\omega$-stable. -/
theorem isOmegaStable_empty (M₀ : Type*) [Language.empty.Structure M₀] :
    Language.empty.IsOmegaStable M₀ := isStableInPower_empty M₀ le_rfl

/-- Over `Language.empty`, every structure `M₀` is superstable. -/
theorem isSuperstable_empty (M₀ : Type*) [Language.empty.Structure M₀] :
    Language.empty.IsSuperstable M₀ := ⟨ℵ₀, le_rfl, fun _ hκ ↦ isStableInPower_empty M₀ hκ⟩

/-- Over `Language.empty`, every structure `M₀` has stability spectrum `Set.Ici ℵ₀`. -/
theorem stabilitySpectrum_empty (M₀ : Type*) [Language.empty.Structure M₀] :
    Language.empty.stabilitySpectrum M₀ = Set.Ici ℵ₀ := by
  ext κ; exact ⟨fun h ↦ h.1, fun hκ ↦ ⟨hκ, isStableInPower_empty M₀ hκ⟩⟩

/-- Concrete nontrivial infinite witness: `ℤ` equipped with `Language.emptyStructure` is stable in
every infinite power `κ ≥ ℵ₀`. -/
theorem isStableInPower_empty_int {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) :
    @IsStableInPower.{0, 0, w} Language.empty ℤ Language.emptyStructure κ := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  exact isStableInPower_empty ℤ hκ

/-- Concrete nontrivial infinite witness: `ℤ` equipped with `Language.emptyStructure` is
$\omega$-stable. -/
theorem isOmegaStable_empty_int : @IsOmegaStable Language.empty ℤ Language.emptyStructure :=
  isStableInPower_empty_int le_rfl

/-- Concrete nontrivial infinite witness: `ℤ` equipped with `Language.emptyStructure` is
superstable. -/
theorem isSuperstable_empty_int : @IsSuperstable Language.empty ℤ Language.emptyStructure := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  exact isSuperstable_empty ℤ

/-- Concrete nontrivial infinite witness: `ℤ` equipped with `Language.emptyStructure` has stability
spectrum `Set.Ici ℵ₀`. -/
theorem stabilitySpectrum_empty_int :
    @stabilitySpectrum Language.empty ℤ Language.emptyStructure = Set.Ici ℵ₀ := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  exact stabilitySpectrum_empty ℤ
end InvarianceFiniteAndPureSets

/-! ### 3. Finite-Tuple Type Bounds, Dedekind Cuts, and Instability of the Order Property -/

section TupleTypeBoundAndOrderProperty
/-- Restriction of a complete `β`-type `q : T.CompleteType β` along a variable map `f : α → β`. -/
noncomputable def restrictCompleteType {L : Language} {T : L.Theory} {α β : Type*} (f : α → β)
    (q : T.CompleteType β) : T.CompleteType α :=
  T.typeOf ((T.exists_modelType_is_realized_in q).choose_spec.choose ∘ f)

/-- Definitional equality for `FirstOrder.Language.restrictCompleteType`. -/
theorem restrictCompleteType_def {L : Language} {T : L.Theory} {α β : Type*} (f : α → β)
    (q : T.CompleteType β) : restrictCompleteType f q =
      T.typeOf ((T.exists_modelType_is_realized_in q).choose_spec.choose ∘ f) := rfl

/-- A formula `ψ` belongs to `restrictCompleteType f q` if and only if `ψ.relabel f` belongs to
`q`. -/
@[simp, grind =] theorem formula_mem_restrictCompleteType {L : Language} {T : L.Theory}
    {α β : Type*} (f : α → β) (q : T.CompleteType β) (ψ : L.Formula α) :
    Formula.equivSentence ψ ∈ restrictCompleteType f q ↔
      Formula.equivSentence (ψ.relabel f) ∈ q := by
  have hv := (T.exists_modelType_is_realized_in q).choose_spec.choose_spec
  rw [restrictCompleteType, Theory.CompleteType.formula_mem_typeOf,
    ← Formula.realize_relabel, ← Theory.CompleteType.formula_mem_typeOf (T := T), hv]

private lemma realize_constantsVarsEquiv_symm {L : Language} {M : Type*} [L.Structure M]
    {α β : Type*} [Language.Structure L[[α]] M] [(L.lhomWithConstants α).IsExpansionOn M]
    (ψ : L.Formula (α ⊕ β)) (v : β → M) :
    Formula.Realize (BoundedFormula.constantsVarsEquiv.symm ψ) v ↔
      ψ.Realize (Sum.elim (fun a : α ↦ (L.con a : M)) v) := by
  simp [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]

private lemma model_completeTheory_of_realize_eq {L : Language} {N Q : Type*} [L.Structure N]
    [L.Structure Q] {I : Type*} (gN : I → N) (gQ : I → Q)
    (hagree : ∀ θ : L.Formula I, θ.Realize gQ ↔ θ.Realize gN)
    {B : Set N} (s : B → I) (hs : ∀ b : B, gN (s b) = (b : N)) :
    let _ : (constantsOn B).Structure Q := constantsOn.structure (fun b ↦ gQ (s b))
    Q ⊨ L[[B]].completeTheory N := by
  let _ : (constantsOn B).Structure Q := constantsOn.structure (fun b ↦ gQ (s b))
  have _ : (L.lhomWithConstants B).IsExpansionOn Q := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ⟨fun σ hσ ↦ ?_⟩; rw [Language.mem_completeTheory] at hσ
  obtain ⟨ψ, rfl⟩ := (@Formula.equivSentence L B).surjective σ
  rw [Formula.realize_equivSentence] at hσ ⊢
  have hN : (ψ.relabel s).Realize gN ↔ ψ.Realize (fun b : B ↦ (b : N)) := by
    rw [Formula.realize_relabel]; exact iff_of_eq (congrArg ψ.Realize (funext hs))
  have hQ : (ψ.relabel s).Realize gQ ↔ ψ.Realize (fun b : B ↦ (L.con b : Q)) := by
    rw [Formula.realize_relabel]; rfl
  exact hQ.mp ((hagree (ψ.relabel s)).mpr (hN.mpr hσ))

private lemma card_completeType_fiber_le {L : Language.{u, v}} {T : L.Theory}
    {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ) (hstab : T.IsStableInPower.{u, v, w} κ)
    (M : Type (max u v w)) [L.Structure M] [M ⊨ T] (A : Set M) (hA : #A ≤ κ)
    {m : ℕ} (p : (L[[A]].completeTheory M).CompleteType (Fin m)) :
    #{q : (L[[A]].completeTheory M).CompleteType (Fin (m + 1)) //
      restrictCompleteType Fin.castSucc q = p} ≤ κ := by
  classical
  obtain ⟨N₀, d, hd⟩ := (L[[A]].completeTheory M).exists_modelType_is_realized_in p
  let N : Type (max u v w) := N₀
  let _ : L.Structure N := (L.lhomWithConstants A).reduct N₀
  have _ : (L.lhomWithConstants A).IsExpansionOn N₀ :=
    (L.lhomWithConstants A).isExpansionOn_reduct N₀
  have _ : Nonempty N := N₀.nonempty'
  have _ : N ⊨ T := (LHom.onTheory_model (L.lhomWithConstants A) T).mp
    (Theory.Model.mono N₀.is_model (Theory.model_iff_subset_completeTheory.mp
      ((LHom.onTheory_model _ T).mpr inferInstance)))
  let gN : A ⊕ Fin m → N := Sum.elim (fun a ↦ (@Language.con L A a : N)) d
  let B : Set N := Set.range gN
  let s : B → A ⊕ Fin m := fun b ↦ b.2.choose
  have hs (b : B) : gN (s b) = (b : N) := b.2.choose_spec
  let u : A ⊕ Fin m → B := fun z ↦ ⟨gN z, z, rfl⟩
  let P := {q : (L[[A]].completeTheory M).CompleteType (Fin (m + 1)) //
    restrictCompleteType Fin.castSucc q = p}
  choose Q₀ vQ hvQ using fun r : P ↦ (L[[A]].completeTheory M).exists_modelType_is_realized_in r.1
  let Q (r : P) : Type (max u v w) := Q₀ r
  let _ (r : P) : L.Structure (Q r) := (L.lhomWithConstants A).reduct (Q₀ r)
  have _ (r : P) : (L.lhomWithConstants A).IsExpansionOn (Q₀ r) :=
    (L.lhomWithConstants A).isExpansionOn_reduct (Q₀ r)
  have _ (r : P) : Nonempty (Q r) := (Q₀ r).nonempty'
  let gQ (r : P) : A ⊕ Fin m → Q r :=
    Sum.elim (fun a ↦ (@Language.con L A a : Q r)) (fun i ↦ vQ r (Fin.castSucc i))
  have hagree (r : P) (θ : L.Formula (A ⊕ Fin m)) : θ.Realize (gQ r) ↔ θ.Realize gN := by
    let θA : L[[A]].Formula (Fin m) := BoundedFormula.constantsVarsEquiv.symm θ
    have hN : θ.Realize gN ↔ Formula.equivSentence θA ∈ p :=
      (realize_constantsVarsEquiv_symm θ d).symm.trans
        ((Theory.CompleteType.formula_mem_typeOf (T := L[[A]].completeTheory M)).symm.trans
          (by rw [hd]))
    have hQr : θ.Realize (gQ r) ↔ Formula.equivSentence (θA.relabel Fin.castSucc) ∈ r.1 :=
      (realize_constantsVarsEquiv_symm θ _).symm.trans (Formula.realize_relabel.symm.trans
        ((Theory.CompleteType.formula_mem_typeOf (T := L[[A]].completeTheory M)).symm.trans
          (by rw [hvQ r])))
    rw [hQr, ← formula_mem_restrictCompleteType, r.2, hN]
  have hQ_eq (r : P) (z : A ⊕ Fin m) : gQ r (s (u z)) = gQ r z := by
    have hN_eq : (Term.equal (Term.var (s (u z))) (Term.var z) : L.Formula _).Realize gN := by
      simp [u, hs]
    simpa using (hagree r _).mpr hN_eq
  let fType : P → (L[[B]].completeTheory N).CompleteType (Fin 1) := fun r ↦
    let _ : (constantsOn B).Structure (Q r) := constantsOn.structure (fun b ↦ gQ r (s b))
    have _ : Q r ⊨ L[[B]].completeTheory N :=
      model_completeTheory_of_realize_eq gN (gQ r) (hagree r) s hs
    (L[[B]].completeTheory N).typeOf (fun _ : Fin 1 ↦ vQ r (Fin.last m))
  have hinj : Function.Injective fType := fun r₁ r₂ hr ↦ Subtype.ext (SetLike.ext fun σ ↦ by
    obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
    let θ : L.Formula (A ⊕ Fin (m + 1)) := BoundedFormula.constantsVarsEquiv ψ
    let mapVar : A ⊕ Fin (m + 1) → B ⊕ Fin 1 := Sum.elim (fun a ↦ Sum.inl (u (Sum.inl a)))
      (Fin.lastCases (Sum.inr 0) (fun i ↦ Sum.inl (u (Sum.inr i))))
    let χ : L[[B]].Formula (Fin 1) := BoundedFormula.constantsVarsEquiv.symm (θ.relabel mapVar)
    have hiff (r : P) : Formula.equivSentence χ ∈ fType r ↔ Formula.equivSentence ψ ∈ r.1 := by
      let _ : (constantsOn B).Structure (Q r) := constantsOn.structure (fun b ↦ gQ r (s b))
      have _ : (L.lhomWithConstants B).IsExpansionOn (Q r) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      have _ : Q r ⊨ L[[B]].completeTheory N :=
        model_completeTheory_of_realize_eq gN (gQ r) (hagree r) s hs
      dsimp only [fType, χ]
      rw [Theory.CompleteType.formula_mem_typeOf, realize_constantsVarsEquiv_symm,
        Formula.realize_relabel, ← hvQ r, Theory.CompleteType.formula_mem_typeOf]
      have h2 := realize_constantsVarsEquiv_symm θ (vQ r)
      rw [BoundedFormula.constantsVarsEquiv.symm_apply_apply] at h2
      refine (iff_of_eq (congrArg θ.Realize ?_)).trans h2.symm
      have hcon (b : B) : (L.con b : Q r) = gQ r (s b) := rfl
      ext (a | i)
      · exact hQ_eq r (Sum.inl a)
      · exact i.lastCases (by simp [mapVar]) fun j ↦ by simp [mapVar, hcon, hQ_eq, gQ]
    rw [← hiff r₁, ← hiff r₂, hr])
  have hB : #B ≤ κ := by
    refine Cardinal.mk_range_le.trans ?_
    rw [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_natCast]
    simpa only [Cardinal.lift_id'.{max u v w, 0}] using
      (add_le_add hA (Cardinal.natCast_lt_aleph0.le.trans hκ)).trans
        (Cardinal.add_eq_left hκ le_rfl).le
  exact (Cardinal.mk_le_of_injective hinj).trans (hstab N B hB)

private lemma card_completeType_fin_zero_le_one {L : Language.{u, v}} (M : Type (max u v w))
    [L.Structure M] (A : Set M) : #((L[[A]].completeTheory M).CompleteType (Fin 0)) ≤ 1 := by
  refine Cardinal.le_one_iff_subsingleton.mpr ⟨fun p q ↦ SetLike.ext fun σ ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
  let χ : L[[A]].Sentence := ψ.relabel Fin.elim0
  have hmem (r : (L[[A]].completeTheory M).CompleteType (Fin 0)) :
      Formula.equivSentence ψ ∈ r ↔ M ⊨ χ := by
    obtain ⟨N, v, hv⟩ := (L[[A]].completeTheory M).exists_modelType_is_realized_in r
    rw [← hv, Theory.CompleteType.formula_mem_typeOf]
    have h2 : ψ.Realize v ↔ (N : Type _) ⊨ χ := by
      rw [Sentence.Realize, Formula.realize_relabel]
      exact iff_of_eq (congrArg ψ.Realize (funext fun i ↦ Fin.elim0 i))
    exact h2.trans (L[[A]].realize_iff_of_model_completeTheory M N χ)
  exact (hmem p).trans (hmem q).symm

/-- If `T` is stable in an infinite power `κ ≥ ℵ₀`, then in every model `M` of `T` and over every
parameter set `A : Set M` with `#A ≤ κ`, the space of complete `m`-types over `A` has cardinality at
most `κ`. -/
theorem Theory.IsStableInPower.card_completeType_fin_le {L : Language.{u, v}} {T : L.Theory}
    {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ) (hstab : T.IsStableInPower.{u, v, w} κ)
    (M : Type (max u v w)) [L.Structure M] [M ⊨ T] (A : Set M) (hA : #A ≤ κ)
    (m : ℕ) : #((L[[A]].completeTheory M).CompleteType (Fin m)) ≤ κ := by
  induction m with
  | zero =>
    exact (card_completeType_fin_zero_le_one M A).trans (Cardinal.one_lt_aleph0.le.trans hκ)
  | succ m ih =>
    let f := restrictCompleteType (T := L[[A]].completeTheory M)
      (Fin.castSucc : Fin m → Fin (m + 1))
    rw [Cardinal.mk_congr (Equiv.sigmaFiberEquiv f).symm, Cardinal.mk_sigma]
    refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
    have hiSup : (⨆ p, #{q // f q = p}) ≤ κ :=
      ciSup_le' fun p ↦ card_completeType_fiber_le hκ hstab M A hA p
    exact (mul_le_mul' ih hiSup).trans (Cardinal.mul_eq_self hκ).le

/-- If `M₀` is stable in an infinite power `κ ≥ ℵ₀`, then in every model `M` of `L.completeTheory
M₀` and over every `A : Set M` with `#A ≤ κ`, the space of complete `m`-types over `A` has
cardinality at most `κ`. -/
theorem IsStableInPower.card_completeType_fin_le {L : Language.{u, v}} {M₀ : Type*}
    [L.Structure M₀] {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ)
    (hstab : L.IsStableInPower.{u, v, w} M₀ κ) (M : Type (max u v w)) [L.Structure M]
    [M ⊨ L.completeTheory M₀] (A : Set M) (hA : #A ≤ κ) (m : ℕ) :
    #((L[[A]].completeTheory M).CompleteType (Fin m)) ≤ κ :=
  Theory.IsStableInPower.card_completeType_fin_le hκ hstab M A hA m

/-- Lexicographic binary cut sequence extending a proper initial-segment function `c.2 : Set.Iio c.1
→ Bool` by `false` at `c.1` and `true` strictly above `c.1`. -/
def cutSeq {I₀ : Type*} [LinearOrder I₀] (c : Σ i : I₀, (Set.Iio i → Bool)) : Lex (I₀ → Bool) :=
  toLex fun j ↦ if hj : j < c.1 then c.2 ⟨j, hj⟩ else if j = c.1 then false else true

/-- Definitional equality for `FirstOrder.Language.cutSeq`. -/
theorem cutSeq_def {I₀ : Type*} [LinearOrder I₀] (c : Σ i : I₀, (Set.Iio i → Bool)) :
    cutSeq c = toLex fun j ↦
      if hj : j < c.1 then c.2 ⟨j, hj⟩ else if j = c.1 then false else true := rfl

/-- Coordinate evaluation of the lexicographic binary cut sequence `FirstOrder.Language.cutSeq`. -/
@[simp, grind =] theorem cutSeq_apply {I₀ : Type*} [LinearOrder I₀]
    (c : Σ i : I₀, (Set.Iio i → Bool)) (j : I₀) : cutSeq c j =
      if hj : j < c.1 then c.2 ⟨j, hj⟩ else if j = c.1 then false else true := rfl

private lemma toLex_le_cutSeq_iff {I₀ : Type*} [LinearOrder I₀] [WellFoundedLT I₀]
    {i : I₀} {f : Set.Iio i → Bool} {g : I₀ → Bool} (hfg : ∀ j : Set.Iio i, g j.1 = f j) :
    toLex g ≤ cutSeq ⟨i, f⟩ ↔ g i = false := by
  rw [← not_lt]
  refine ⟨fun hnot ↦ ?_, fun hgi hlt ↦ ?_⟩
  · cases hgi : g i
    · rfl
    · exact (hnot ⟨i, fun j hj ↦ by simp [hj, hfg ⟨j, hj⟩],
        by simp [hgi]⟩).elim
  · rcases hlt with ⟨k, _, hk⟩
    rcases lt_trichotomy k i with hki | rfl | hik
    · simp [hki, hfg ⟨k, hki⟩] at hk
    · simp [hgi] at hk
    · have hne : k ≠ i := hik.ne'
      have hnlt : ¬ k < i := not_lt.mpr hik.le
      simp only [cutSeq_def, Pi.toLex_apply, hnlt, ↓reduceDIte, hne, ↓reduceIte] at hk
      exact not_lt_of_ge (Bool.le_true (g k)) hk

private lemma exists_cutSeq_sep {I₀ : Type*} [LinearOrder I₀] [WellFoundedLT I₀]
    {g₁ g₂ : I₀ → Bool} (hne : g₁ ≠ g₂) :
    ∃ c : Σ i : I₀, (Set.Iio i → Bool), (toLex g₁ ≤ cutSeq c) ≠ (toLex g₂ ≤ cutSeq c) := by
  classical
  let D : Set I₀ := {j : I₀ | g₁ j ≠ g₂ j}
  have hex : D.Nonempty := let ⟨j, hj⟩ := Function.ne_iff.mp hne; ⟨j, hj⟩
  let wf := wellFounded_lt (α := I₀)
  let i : I₀ := wf.min D hex
  have hi : g₁ i ≠ g₂ i := wf.min_mem D hex
  have hlt (j : Set.Iio i) : g₁ j.1 = g₂ j.1 :=
    Classical.not_not.mp fun h ↦ wf.not_lt_min D h j.2
  refine ⟨⟨i, fun j ↦ g₁ j.1⟩, ?_⟩
  rw [toLex_le_cutSeq_iff (fun _ ↦ rfl), toLex_le_cutSeq_iff (fun j ↦ (hlt j).symm)]
  intro hiff; cases hg₁ : g₁ i <;> cases hg₂ : g₂ i <;> simp_all

private lemma card_cutSeq_index_le {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) :
    ∃ (I₀ : Type w) (_ : LinearOrder I₀) (_ : WellFoundedLT I₀),
      κ < #(I₀ → Bool) ∧ #(Σ i : I₀, (Set.Iio i → Bool)) ≤ κ := by
  let S : Set Cardinal.{w} := {c | κ < 2 ^ c}
  have hSne : S.Nonempty := ⟨κ, Cardinal.cantor κ⟩
  let μ : Cardinal.{w} := sInf S
  have hμ_mem : κ < 2 ^ μ := csInf_mem hSne
  have hμ_le : μ ≤ κ := csInf_le' (Cardinal.cantor κ)
  let I₀ : Type w := μ.ord.ToType
  refine ⟨I₀, inferInstance, inferInstance, ?_, ?_⟩
  · simpa [I₀, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_ord_toType] using hμ_mem
  · rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
    have hiSup : (⨆ i : I₀, #(Set.Iio i → Bool)) ≤ κ := ciSup_le' fun i ↦ by
      have hlt : #(Set.Iio i) < μ := by simpa [I₀] using Cardinal.mk_Iio_lt i (by simp [I₀])
      have hnot : #(Set.Iio i) ∉ S := fun hm ↦ not_lt.mpr (csInf_le' hm) hlt
      simpa [S, not_lt, Cardinal.mk_arrow, Cardinal.mk_bool] using hnot
    calc
      #I₀ * (⨆ i : I₀, #(Set.Iio i → Bool)) ≤ μ * κ := by
        rw [Cardinal.mk_ord_toType]; exact mul_le_mul' le_rfl hiSup
      _ ≤ κ * κ := mul_le_mul' hμ_le le_rfl
      _ = κ := Cardinal.mul_eq_self hκ

private lemma exists_model_linearOrder_of_hasOrderProperty {L : Language.{u, v}} {T : L.Theory}
    {m n : ℕ} {φ : L.Formula (Fin m ⊕ Fin n)} (hOP : T.HasOrderProperty φ)
    (X : Type (max u v w)) [LinearOrder X] :
    ∃ (M : Type (max u v w)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
      (fA : X → Fin m → M) (fB : X → Fin n → M),
      ∀ x y : X, φ.Realize (Sum.elim (fA x) (fB y)) ↔ x ≤ y := by
  classical
  let C : Type (max u v w) := (X × Fin m) ⊕ (X × Fin n)
  let ψ : X × X → L.Formula C := fun q ↦
    φ.relabel (Sum.elim (fun r ↦ Sum.inl (q.1, r)) (fun s ↦ Sum.inr (q.2, s)))
  let σ : X × X → L[[C]].Sentence := fun q ↦
    if q.1 ≤ q.2 then Formula.equivSentence (ψ q) else (Formula.equivSentence (ψ q)).not
  let Tfin : Finset (X × X) → L[[C]].Theory := fun S ↦
    (L.lhomWithConstants C).onTheory T ∪ (σ '' (S : Set (X × X)))
  have hdir : Directed (· ⊆ ·) Tfin := fun S₁ S₂ ↦
    ⟨S₁ ∪ S₂, Set.union_subset_union_right _ (Set.image_mono Finset.subset_union_left),
      Set.union_subset_union_right _ (Set.image_mono Finset.subset_union_right)⟩
  have hsat : Theory.IsSatisfiable (⋃ S, Tfin S) := by
    rw [Theory.isSatisfiable_directed_union_iff hdir]; intro S
    let Sx : Finset X := S.image Prod.fst ∪ S.image Prod.snd
    let eX : Fin Sx.card ≃o Sx := Sx.orderIsoOfFin rfl
    obtain ⟨M₀, hStr₀, hNe₀, hMod₀, a, b, hab⟩ :=
      (Theory.hasOrderProperty_iff_forall_nat.mp hOP) (Sx.card + 1)
    let _ : L.Structure M₀ := hStr₀
    have _ : Nonempty M₀ := hNe₀
    have _ : M₀ ⊨ T := hMod₀
    let cMap : C → M₀ := Sum.elim
      (fun p ↦ if hx : p.1 ∈ Sx then a (eX.symm ⟨p.1, hx⟩).castSucc p.2
        else Classical.arbitrary M₀)
      (fun p ↦ if hy : p.1 ∈ Sx then b (eX.symm ⟨p.1, hy⟩).succ p.2
        else Classical.arbitrary M₀)
    let _ : (constantsOn C).Structure M₀ := constantsOn.structure cMap
    have _ : M₀ ⊨ Tfin S :=
      ((LHom.onTheory_model _ _).mpr inferInstance).union ⟨fun θ ⟨q, hq, hθ⟩ ↦ by
        subst hθ
        have hx : q.1 ∈ Sx := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hq)
        have hy : q.2 ∈ Sx := Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hq)
        have hrel : (ψ q).Realize cMap ↔ q.1 ≤ q.2 := by
          dsimp only [ψ, cMap]; rw [Formula.realize_relabel]
          have hcomp : Sum.elim
              (fun p : X × Fin m ↦ if h : p.1 ∈ Sx then a (eX.symm ⟨p.1, h⟩).castSucc p.2
                else Classical.arbitrary M₀)
              (fun p : X × Fin n ↦ if h : p.1 ∈ Sx then b (eX.symm ⟨p.1, h⟩).succ p.2
                else Classical.arbitrary M₀) ∘
              Sum.elim (fun r ↦ Sum.inl (q.1, r)) (fun s ↦ Sum.inr (q.2, s)) =
              Sum.elim (a (eX.symm ⟨q.1, hx⟩).castSucc) (b (eX.symm ⟨q.2, hy⟩).succ) := by
            ext (_ | _) <;> simp [hx, hy]
          rw [hcomp, hab, Fin.castSucc_lt_succ_iff, OrderIso.le_iff_le]; rfl
        dsimp only [σ]; split_ifs with hle
        · rw [Formula.realize_equivSentence]; exact hrel.mpr hle
        · refine (Sentence.realize_not M₀).mpr fun h ↦ hle (hrel.mp ?_)
          rwa [Formula.realize_equivSentence] at h⟩
    exact Theory.Model.isSatisfiable M₀
  obtain ⟨M⟩ := hsat
  let _ : L.Structure M := (L.lhomWithConstants C).reduct M
  have _ : (L.lhomWithConstants C).IsExpansionOn M :=
    (L.lhomWithConstants C).isExpansionOn_reduct M
  have hM_T : (M : Type (max u v w)) ⊨ T :=
    (LHom.onTheory_model (L.lhomWithConstants C) T).mp
      (Theory.Model.mono M.is_model (Set.subset_iUnion_of_subset ∅ Set.subset_union_left))
  refine ⟨M, inferInstance, M.nonempty', hM_T,
    fun x r ↦ (@Language.con L C (Sum.inl (x, r)) : M),
    fun y s ↦ (@Language.con L C (Sum.inr (y, s)) : M), fun x y ↦ ?_⟩
  have hσ : (M : Type (max u v w)) ⊨ σ (x, y) := M.is_model.realize_of_mem (σ (x, y))
    (Set.mem_iUnion.mpr ⟨{(x, y)}, Set.mem_union_right _
      ⟨(x, y), Finset.mem_singleton_self _, rfl⟩⟩)
  have hrel : (ψ (x, y)).Realize (fun c : C ↦ (@Language.con L C c : M)) ↔
      φ.Realize (Sum.elim (fun r ↦ (@Language.con L C (Sum.inl (x, r)) : M))
        (fun s ↦ (@Language.con L C (Sum.inr (y, s)) : M))) := by
    dsimp only [ψ]; rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (by ext (_ | _) <;> rfl))
  dsimp only [σ] at hσ; split_ifs at hσ with hle
  · rw [Formula.realize_equivSentence, hrel] at hσ; exact ⟨fun _ ↦ hle, fun _ ↦ hσ⟩
  · rw [Sentence.realize_not, Formula.realize_equivSentence, hrel] at hσ
    exact ⟨fun h ↦ (hσ h).elim, fun h ↦ (hle h).elim⟩

private lemma hasOrderProperty_fin_of_hasOrderProperty {L : Language.{u, v}} {T : L.Theory}
    {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)} (hOP : T.HasOrderProperty φ) :
    ∃ (m n : ℕ) (φ₀ : L.Formula (Fin m ⊕ Fin n)), T.HasOrderProperty φ₀ := by
  classical
  obtain ⟨M, hStr, hNe, hMod, a, b, hab⟩ := hOP
  let _ : L.Structure M := hStr
  have _ : Nonempty M := hNe
  have _ : M ⊨ T := hMod
  let SA : Finset α := φ.freeVarFinset.biUnion fun | Sum.inl x => {x} | Sum.inr _ => ∅
  let SB : Finset β := φ.freeVarFinset.biUnion fun | Sum.inl _ => ∅ | Sum.inr y => {y}
  let eA : SA ≃ Fin SA.card := SA.equivFin
  let eB : SB ≃ Fin SB.card := SB.equivFin
  let f : φ.freeVarFinset → Fin SA.card ⊕ Fin SB.card := fun
    | ⟨Sum.inl x, hx⟩ =>
      Sum.inl (eA ⟨x, Finset.mem_biUnion.mpr ⟨Sum.inl x, hx, Finset.mem_singleton_self x⟩⟩)
    | ⟨Sum.inr y, hy⟩ =>
      Sum.inr (eB ⟨y, Finset.mem_biUnion.mpr ⟨Sum.inr y, hy, Finset.mem_singleton_self y⟩⟩)
  refine ⟨SA.card, SB.card, φ.restrictFreeVar f, Theory.HasOrderProperty.of_model (M := M) ?_⟩
  refine ⟨fun i r ↦ a i (eA.symm r).1, fun j s ↦ b j (eB.symm s).1, fun i j ↦ ?_⟩
  refine (BoundedFormula.realize_restrictFreeVar (Sum.elim (a i) (b j)) ?_).trans (hab i j)
  rintro ⟨x | y, h⟩ <;> simp [f]

/-- **Dedekind-Cut Instability of the Order Property**: if a theory `T : L.Theory` gives a
partitioned formula `φ : L.Formula (α ⊕ β)` (over arbitrary variable index types `α` and `β`) the
order property, then `T` is unstable in every infinite cardinal power `κ ≥ ℵ₀`. -/
theorem Theory.HasOrderProperty.not_isStableInPower {L : Language.{u, v}} {T : L.Theory}
    {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)} (hOP : T.HasOrderProperty φ)
    {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ) : ¬ T.IsStableInPower.{u, v, w} κ := by
  intro hstab
  obtain ⟨m, n, φ₀, hOP₀⟩ := hasOrderProperty_fin_of_hasOrderProperty hOP
  obtain ⟨I₀, _, _, hgt, hleC⟩ := card_cutSeq_index_le hκ
  obtain ⟨M, _, _, _, fA, fB, hord⟩ :=
    exists_model_linearOrder_of_hasOrderProperty hOP₀ (Lex (I₀ → Bool))
  let Cuts := Σ i : I₀, (Set.Iio i → Bool)
  let A : Set M := Set.range fun p : Cuts × Fin n ↦ fB (cutSeq p.1) p.2
  have hA : #A ≤ κ := by
    refine Cardinal.mk_range_le.trans ?_
    rw [Cardinal.mk_prod, Cardinal.mk_fin, Cardinal.lift_natCast]
    simpa only [Cardinal.lift_id'.{max u v w, 0}] using
      (mul_le_mul' hleC (Cardinal.natCast_lt_aleph0.le.trans hκ)).trans (Cardinal.mul_eq_self hκ).le
  have hinj : Function.Injective
      (fun g : I₀ → Bool ↦ (L[[A]].completeTheory M).typeOf (fA (toLex g))) := by
    intro g₁ g₂ hg; by_contra hne
    obtain ⟨c, hsep⟩ := exists_cutSeq_sep hne
    let bA : Fin n → A := fun s ↦ ⟨fB (cutSeq c) s, ⟨(c, s), rfl⟩⟩
    let ψc : L[[A]].Formula (Fin m) :=
      BoundedFormula.constantsVarsEquiv.symm (φ₀.relabel (Sum.elim Sum.inr fun s ↦ Sum.inl (bA s)))
    have hmem (g : I₀ → Bool) :
        Formula.equivSentence ψc ∈ (L[[A]].completeTheory M).typeOf (fA (toLex g)) ↔
          toLex g ≤ cutSeq c := by
      rw [Theory.CompleteType.formula_mem_typeOf, realize_constantsVarsEquiv_symm,
        Formula.realize_relabel, ← hord (toLex g) (cutSeq c)]
      exact iff_of_eq (congrArg φ₀.Realize (by ext (_ | _) <;> rfl))
    exact hsep (propext ((hmem g₁).symm.trans (by rw [dsimp% hg, hmem g₂])))
  exact not_lt_of_ge ((Cardinal.mk_le_of_injective hinj).trans
    (hstab.card_completeType_fin_le hκ M A hA m)) hgt

/-- Any theory `T : L.Theory` giving some partitioned formula `φ` the order property has empty
stability spectrum. -/
theorem Theory.HasOrderProperty.stabilitySpectrum_eq_empty {L : Language.{u, v}} {T : L.Theory}
    {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)} (hOP : T.HasOrderProperty φ) :
    T.stabilitySpectrum = ∅ := by
  ext κ; exact ⟨fun h ↦ hOP.not_isStableInPower h.1 h.2, False.elim⟩

/-- Any theory `T : L.Theory` giving some partitioned formula `φ` the order property is not
$\omega$-stable. -/
theorem Theory.HasOrderProperty.not_isOmegaStable {L : Language.{u, v}} {T : L.Theory}
    {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)} (hOP : T.HasOrderProperty φ) :
    ¬ T.IsOmegaStable := hOP.not_isStableInPower le_rfl

/-- Any theory `T : L.Theory` giving some partitioned formula `φ` the order property is not
superstable. -/
theorem Theory.HasOrderProperty.not_isSuperstable {L : Language.{u, v}} {T : L.Theory}
    {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)} (hOP : T.HasOrderProperty φ) :
    ¬ T.IsSuperstable := by
  rintro ⟨μ₀, hμ₀, h⟩; exact hOP.not_isStableInPower hμ₀ (h μ₀ le_rfl)

/-- If a partitioned formula `φ : L.Formula (α ⊕ β)` has the infinite order property in a nonempty
`L`-structure `M₀`, then `M₀` is unstable in every infinite cardinal power `κ ≥ ℵ₀`. -/
theorem Formula.HasOrderPropertyIn.not_isStableInPower {L : Language.{u, v}} {M₀ : Type*}
    [L.Structure M₀] [Nonempty M₀] {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)}
    (hOP : φ.HasOrderPropertyIn M₀) {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ) :
    ¬ L.IsStableInPower.{u, v, w} M₀ κ :=
  (Theory.HasOrderProperty.of_model (T := L.completeTheory M₀) hOP).not_isStableInPower hκ

/-- If a partitioned formula `φ : L.Formula (α ⊕ β)` has the infinite order property in a nonempty
`L`-structure `M₀`, then `M₀` has empty stability spectrum. -/
theorem Formula.HasOrderPropertyIn.stabilitySpectrum_eq_empty {L : Language.{u, v}} {M₀ : Type*}
    [L.Structure M₀] [Nonempty M₀] {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)}
    (hOP : φ.HasOrderPropertyIn M₀) : L.stabilitySpectrum M₀ = ∅ :=
  (Theory.HasOrderProperty.of_model (T := L.completeTheory M₀) hOP).stabilitySpectrum_eq_empty

/-- **Shelah's Cardinal-to-Formula Stability Theorem**: any theory `T : L.Theory` that is stable in
some infinite cardinal power `κ ≥ ℵ₀` is stable (`Theory.IsStable`). -/
theorem Theory.IsStableInPower.isStable {L : Language.{u, v}} {T : L.Theory}
    {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ) (hstab : T.IsStableInPower.{u, v, w} κ) :
    T.IsStable := by
  rw [Theory.isStable_iff]; intro m n φ; rw [Theory.isStableFormula_iff]
  exact fun hOP ↦ hOP.not_isStableInPower hκ hstab

/-- Every $\omega$-stable theory `T : L.Theory` is a stable theory (`Theory.IsStable`). -/
theorem Theory.IsOmegaStable.isStable {L : Language.{u, v}} {T : L.Theory} (h : T.IsOmegaStable) :
    T.IsStable := Theory.IsStableInPower.isStable le_rfl h

/-- Every superstable theory `T : L.Theory` is a stable theory (`Theory.IsStable`). -/
theorem Theory.IsSuperstable.isStable {L : Language.{u, v}} {T : L.Theory} (h : T.IsSuperstable) :
    T.IsStable :=
  let ⟨μ₀, hμ₀, hstab⟩ := h; Theory.IsStableInPower.isStable hμ₀ (hstab μ₀ le_rfl)

/-- Every `L`-structure `M₀` that is stable in some infinite power `κ ≥ ℵ₀` has a stable complete
theory `(L.completeTheory M₀).IsStable`. -/
theorem IsStableInPower.isStable {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀]
    {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ) (hstab : L.IsStableInPower.{u, v, w} M₀ κ) :
    (L.completeTheory M₀).IsStable := Theory.IsStableInPower.isStable hκ hstab

/-- Every $\omega$-stable `L`-structure `M₀` has a stable complete theory. -/
theorem IsOmegaStable.isStable {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀]
    (h : L.IsOmegaStable M₀) : (L.completeTheory M₀).IsStable := Theory.IsOmegaStable.isStable h

/-- Every superstable `L`-structure `M₀` has a stable complete theory. -/
theorem IsSuperstable.isStable {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀]
    (h : L.IsSuperstable M₀) : (L.completeTheory M₀).IsStable := Theory.IsSuperstable.isStable h

private lemma hasOrderPropertyIn_leFormula_rat :
    @Formula.HasOrderPropertyIn Language.order Unit Unit leFormula ℚ
      (Language.orderStructure ℚ) := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  refine ⟨fun i _ ↦ (i : ℚ), fun j _ ↦ (j : ℚ) - 1, fun i j ↦ ?_⟩
  change (i : ℚ) ≤ (j : ℚ) - 1 ↔ i < j
  exact_mod_cast (show (i : ℤ) ≤ (j : ℤ) - 1 ↔ i < j by omega)

/-- Concrete nontrivial negative witness: `(ℚ, ≤)` equipped with `Language.orderStructure` is
unstable in every infinite cardinal power `κ ≥ ℵ₀`. -/
theorem not_isStableInPower_order_rat {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) :
    ¬ @IsStableInPower.{0, 0, w} Language.order ℚ (Language.orderStructure ℚ) κ := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  exact hasOrderPropertyIn_leFormula_rat.not_isStableInPower hκ

/-- Concrete nontrivial negative witness: `(ℚ, ≤)` equipped with `Language.orderStructure` has empty
stability spectrum. -/
theorem stabilitySpectrum_order_rat :
    @stabilitySpectrum Language.order ℚ (Language.orderStructure ℚ) = ∅ := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  exact hasOrderPropertyIn_leFormula_rat.stabilitySpectrum_eq_empty

/-- Concrete nontrivial negative witness: `(ℚ, ≤)` equipped with `Language.orderStructure` is not
$\omega$-stable. -/
theorem not_isOmegaStable_order_rat :
    ¬ @IsOmegaStable Language.order ℚ (Language.orderStructure ℚ) :=
  not_isStableInPower_order_rat le_rfl

/-- Concrete nontrivial negative witness: `(ℚ, ≤)` equipped with `Language.orderStructure` is not
superstable. -/
theorem not_isSuperstable_order_rat :
    ¬ @IsSuperstable Language.order ℚ (Language.orderStructure ℚ) := by
  rintro ⟨μ₀, hμ₀, h⟩; exact not_isStableInPower_order_rat hμ₀ (h μ₀ le_rfl)
end TupleTypeBoundAndOrderProperty

/-! ### 4. Binary Splitting Trees and Superstability of $\omega$-Stable Theories -/

section OmegaStableImpliesSuperstable
private lemma card_typeSentence_le {L : Language.{u, v}} {M : Type (max u v)}
    (B : Set M) {κ : Cardinal.{max u v}} (hκ₀ : ℵ₀ ≤ κ) (hκL : L.card ≤ κ) (hB : #B ≤ κ) :
    #(L[[B]][[Fin 1]].Sentence) ≤ κ := by
  have hinj : Function.Injective (fun σ : L[[B]][[Fin 1]].Sentence ↦
      (⟨0, σ⟩ : (n : ℕ) × L[[B]][[Fin 1]].BoundedFormula Empty n)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  refine (Cardinal.mk_le_of_injective hinj).trans (BoundedFormula.card_le.trans ?_)
  simp only [Cardinal.mk_empty, Cardinal.lift_zero, zero_add, Cardinal.lift_uzero, max_le_iff,
    Language.card_withConstants, Cardinal.mk_fin, Nat.cast_one, Cardinal.lift_one, Cardinal.lift_id]
  have h1 : (1 : Cardinal.{max u v}) ≤ κ := Cardinal.one_lt_aleph0.le.trans hκ₀
  have hLB : L.card + #B ≤ κ := (add_le_add hκL hB).trans (Cardinal.add_eq_left hκ₀ le_rfl).le
  exact ⟨hκ₀, (add_le_add hLB h1).trans (Cardinal.add_eq_left hκ₀ le_rfl).le⟩

private lemma exists_split_typeSentence {L : Language.{u, v}} {M : Type (max u v)}
    [L.Structure M] {B : Set M} {κ : Cardinal.{max u v}}
    (hκ₀ : ℵ₀ ≤ κ) (hform : #(L[[B]][[Fin 1]].Sentence) ≤ κ)
    {ψ : L[[B]][[Fin 1]].Sentence}
    (hbig : κ < #{p : (L[[B]].completeTheory M).CompleteType (Fin 1) // ψ ∈ p}) :
    ∃ φ : L[[B]][[Fin 1]].Sentence,
      κ < #{p : (L[[B]].completeTheory M).CompleteType (Fin 1) // ψ ⊓ φ ∈ p} ∧
      κ < #{p : (L[[B]].completeTheory M).CompleteType (Fin 1) // ψ ⊓ φ.not ∈ p} := by
  classical
  by_contra hno; push Not at hno
  let T₀ : L[[B]].Theory := L[[B]].completeTheory M
  let Pψ := {p : T₀.CompleteType (Fin 1) // ψ ∈ p}
  let smallPos : L[[B]][[Fin 1]].Sentence → Prop := fun φ ↦
    #{p : T₀.CompleteType (Fin 1) // ψ ⊓ φ ∈ p} ≤ κ
  let small : L[[B]][[Fin 1]].Sentence → L[[B]][[Fin 1]].Sentence := fun φ ↦
    if smallPos φ then φ else φ.not
  have hsmall (φ) : #{p : T₀.CompleteType (Fin 1) // ψ ⊓ small φ ∈ p} ≤ κ := by
    dsimp only [small]; split_ifs with h
    · exact h
    · exact hno φ (not_le.mp h)
  have hinf (p : T₀.CompleteType (Fin 1)) (a b) : a ⊓ b ∈ p ↔ a ∈ p ∧ b ∈ p :=
    Set.ext_iff.mp (@Theory.CompleteType.typesWith_inf _ T₀ (Fin 1) a b) p
  let Rem := {p : Pψ // ∀ φ, ψ ⊓ small φ ∉ p.1}
  have hRem : #Rem ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr
    ⟨fun ⟨⟨p₁, hp₁⟩, hr₁⟩ ⟨⟨p₂, hp₂⟩, hr₂⟩ ↦ by
      suffices p₁ = p₂ by cases this; rfl
      refine SetLike.ext fun φ ↦ ?_
      have hiff (p : T₀.CompleteType (Fin 1)) (hp : ψ ∈ p) (hr : ∀ χ, ψ ⊓ small χ ∉ p) :
          φ ∈ p ↔ ¬ smallPos φ := by
        have hns : small φ ∉ p := fun hs ↦ hr φ ((hinf p ψ (small φ)).mpr ⟨hp, hs⟩)
        dsimp only [small] at hns; split_ifs at hns with hpos
        · exact ⟨fun h ↦ (hns h).elim, fun hn ↦ (hn hpos).elim⟩
        · rw [Theory.CompleteType.not_mem_iff, not_not] at hns; exact ⟨fun _ ↦ hpos, fun _ ↦ hns⟩
      exact (hiff p₁ hp₁ hr₁).trans (hiff p₂ hp₂ hr₂).symm⟩
  have hsurj : Function.Surjective (Sum.elim (Subtype.val : Rem → Pψ)
      (fun x : Σ φ, {p : T₀.CompleteType (Fin 1) // ψ ⊓ small φ ∈ p} ↦
        ⟨x.2.1, ((hinf x.2.1 ψ (small x.1)).mp x.2.2).1⟩)) := fun ⟨p, hp⟩ ↦ by
    by_cases hall : ∀ φ, ψ ⊓ small φ ∉ p
    · exact ⟨Sum.inl ⟨⟨p, hp⟩, hall⟩, rfl⟩
    · push Not at hall; obtain ⟨φ, hφ⟩ := hall; exact ⟨Sum.inr ⟨φ, p, hφ⟩, rfl⟩
  have hle : #Pψ ≤ κ := (Cardinal.mk_le_of_surjective hsurj).trans (by
    rw [Cardinal.mk_sum, Cardinal.mk_sigma, Cardinal.lift_id, Cardinal.lift_id]
    exact (add_le_add (hRem.trans (Cardinal.one_lt_aleph0.le.trans hκ₀))
      ((Cardinal.sum_le_mk_mul_iSup _).trans ((mul_le_mul' hform (ciSup_le' hsmall)).trans
        (Cardinal.mul_eq_self hκ₀).le))).trans (Cardinal.add_eq_left hκ₀ le_rfl).le)
  exact not_lt_of_ge hle hbig

private lemma exists_completeType_extending_chain {L : Language} {M : Type*} [L.Structure M]
    [Nonempty M] {α : Type*} (ψ : ℕ → L.Formula α)
    (hfin : ∀ N : ℕ, ∃ v : α → M, ∀ n < N, (ψ n).Realize v) :
    ∃ p : (L.completeTheory M).CompleteType α, ∀ n : ℕ, Formula.equivSentence (ψ n) ∈ p := by
  let σ : ℕ → L[[α]].Sentence := fun n ↦ Formula.equivSentence (ψ n)
  have hne : ({p : (L.completeTheory M).CompleteType α | Set.range σ ⊆ ↑p}).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, Ne, Theory.CompleteType.setOfPred_subset_eq_empty_iff, not_not]
    let Tfin : ℕ → L[[α]].Theory := fun N ↦
      (L.lhomWithConstants α).onTheory (L.completeTheory M) ∪ (σ '' {n : ℕ | n < N})
    have hdir : Directed (· ⊆ ·) Tfin := fun N₁ N₂ ↦ ⟨max N₁ N₂,
      Set.union_subset_union_right _ (Set.image_mono fun _ h ↦
        lt_of_lt_of_le (Set.mem_ofPred.mp h) (le_max_left _ _)),
      Set.union_subset_union_right _ (Set.image_mono fun _ h ↦
        lt_of_lt_of_le (Set.mem_ofPred.mp h) (le_max_right _ _))⟩
    refine Theory.IsSatisfiable.mono ((Theory.isSatisfiable_directed_union_iff hdir).mpr fun N ↦ ?_)
      fun θ hθ ↦ hθ.elim (fun hT ↦ Set.mem_iUnion.mpr ⟨0, Set.mem_union_left _ hT⟩) fun ⟨n, h⟩ ↦
        h ▸ Set.mem_iUnion.mpr ⟨n + 1, Set.mem_union_right _ ⟨n, Nat.lt_succ_self n, rfl⟩⟩
    obtain ⟨v, hv⟩ := hfin N
    let _ : (constantsOn α).Structure M := constantsOn.structure v
    have _ : M ⊨ Tfin N := ((LHom.onTheory_model _ _).mpr inferInstance).union
      ⟨fun θ ⟨n, hn, hθ⟩ ↦ hθ ▸ (Formula.realize_equivSentence _ _).mpr (hv n hn)⟩
    exact Theory.Model.isSatisfiable M
  exact let ⟨p, hp⟩ := hne; ⟨p, fun n ↦ hp ⟨n, rfl⟩⟩

private lemma exists_splitting_tree_formulas {L : Language.{u, v}} {M : Type (max u v)}
    [L.Structure M] {B : Set M} {κ : Cardinal.{max u v}}
    (hκ₀ : ℵ₀ ≤ κ) (hκL : L.card ≤ κ) (hB : #B ≤ κ)
    (hgt : κ < #((L[[B]].completeTheory M).CompleteType (Fin 1))) :
    ∃ splitForm : (n : ℕ) → (Fin n → Bool) → L[[B]].Formula (Fin 1),
      ∀ (N : ℕ) (g : ℕ → Bool), ∃ p : (L[[B]].completeTheory M).CompleteType (Fin 1),
        ∀ n < N, Formula.equivSentence (if g n = false then splitForm n (fun i : Fin n ↦ g i.1)
          else (splitForm n (fun i : Fin n ↦ g i.1)).not) ∈ p := by
  classical
  let T₀ : L[[B]].Theory := L[[B]].completeTheory M
  have hform : #(L[[B]][[Fin 1]].Sentence) ≤ κ := card_typeSentence_le B hκ₀ hκL hB
  have hinf (p : T₀.CompleteType (Fin 1)) (a b) : a ⊓ b ∈ p ↔ a ∈ p ∧ b ∈ p :=
    Set.ext_iff.mp (@Theory.CompleteType.typesWith_inf _ T₀ (Fin 1) a b) p
  have htop : #{p : T₀.CompleteType (Fin 1) // (⊤ : L[[B]][[Fin 1]].Sentence) ∈ p} =
      #(T₀.CompleteType (Fin 1)) := Cardinal.mk_congr (Equiv.subtypeUnivEquiv fun p ↦
    (Set.ext_iff.mp (@Theory.CompleteType.typesWith_top _ T₀ (Fin 1)) p).mpr trivial)
  let tree : (n : ℕ) → (Fin n → Bool) →
      {ψ : L[[B]][[Fin 1]].Sentence // κ < #{p : T₀.CompleteType (Fin 1) // ψ ∈ p}} :=
    Nat.rec (fun _ ↦ ⟨⊤, htop.symm ▸ hgt⟩) fun n ih s ↦
      let prev := ih (s ∘ Fin.castSucc)
      let hsp := exists_split_typeSentence hκ₀ hform prev.2
      if s (Fin.last n) = false then ⟨prev.1 ⊓ hsp.choose, hsp.choose_spec.1⟩
      else ⟨prev.1 ⊓ hsp.choose.not, hsp.choose_spec.2⟩
  let splitSent (n : ℕ) (u : Fin n → Bool) :=
    (exists_split_typeSentence hκ₀ hform (tree n u).2).choose
  let splitForm (n : ℕ) (u : Fin n → Bool) : L[[B]].Formula (Fin 1) :=
    Formula.equivSentence.symm (splitSent n u)
  have hanc : ∀ (N : ℕ) (g : ℕ → Bool) (p : T₀.CompleteType (Fin 1)),
      (tree N (fun i : Fin N ↦ g i.1)).1 ∈ p → ∀ n < N, Formula.equivSentence
        (if g n = false then splitForm n (fun i : Fin n ↦ g i.1)
          else (splitForm n (fun i : Fin n ↦ g i.1)).not) ∈ p := by
    intro N g; induction N with
    | zero => intro _ _ _ hn; exact (Nat.not_lt_zero _ hn).elim
    | succ N ih =>
      intro p hp n hn
      have hstep : (tree (N + 1) (fun i : Fin (N + 1) ↦ g i.1)).1 =
          (tree N (fun i : Fin N ↦ g i.1)).1 ⊓ (if g N = false then
            splitSent N (fun i : Fin N ↦ g i.1)
          else (splitSent N (fun i : Fin N ↦ g i.1)).not) := by
        dsimp only [tree, splitSent]; simp only [Fin.val_last]; split_ifs <;> rfl
      rw [hstep, hinf] at hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact ih p hp.1 n hlt
      · dsimp only [splitForm]; split_ifs at hp ⊢ with hg
        · rw [Formula.equivSentence.apply_symm_apply]; exact hp.2
        · rw [Formula.equivSentence_not, Formula.equivSentence.apply_symm_apply]; exact hp.2
  refine ⟨splitForm, fun N g ↦ ?_⟩
  have hpos : 0 < #{p : T₀.CompleteType (Fin 1) // (tree N (fun i : Fin N ↦ g i.1)).1 ∈ p} :=
    (Cardinal.aleph0_pos.trans_le hκ₀).trans (tree N (fun i : Fin N ↦ g i.1)).2
  obtain ⟨p, hp⟩ := Cardinal.mk_ne_zero_iff.mp hpos.ne'
  exact ⟨p, hanc N g p hp⟩

/-- **Binary Splitting Tree Theorem**: every $\omega$-stable theory `T : L.Theory` is stable in
every cardinal power `κ ≥ max ℵ₀ L.card`. -/
theorem Theory.IsOmegaStable.isStableInPower {L : Language.{u, v}} {T : L.Theory}
    (hω : T.IsOmegaStable) {κ : Cardinal.{max u v}} (hκ : max ℵ₀ L.card ≤ κ) :
    T.IsStableInPower.{u, v, 0} κ := by
  classical
  intro M _ _ _ B hB
  have hκ₀ : ℵ₀ ≤ κ := (le_max_left _ _).trans hκ
  by_contra hgt
  obtain ⟨splitForm, htree⟩ :=
    exists_splitting_tree_formulas hκ₀ ((le_max_right _ _).trans hκ) hB (not_le.mp hgt)
  let NodeIdx := Σ (n : ℕ) (u : Fin n → Bool), Fin (elimConstantsArity (splitForm n u))
  let A : Set M := Set.range fun idx : NodeIdx ↦
    (elimConstantsParam (splitForm idx.1 idx.2.1) idx.2.2 : M)
  have _ : Countable A := Set.countable_range _
  have hA : #A ≤ ℵ₀ := Cardinal.mk_le_aleph0
  let formA (n : ℕ) (u : Fin n → Bool) : L[[A]].Formula (Fin 1) :=
    BoundedFormula.constantsVarsEquiv.symm
      ((elimConstantsFormula (splitForm n u)).relabel (Sum.elim Sum.inr fun j ↦
        Sum.inl ⟨(elimConstantsParam (splitForm n u) j : M), ⟨⟨n, u, j⟩, rfl⟩⟩))
  have hrealA (n : ℕ) (u : Fin n → Bool) (v : Fin 1 → M) :
      (formA n u).Realize v ↔ (splitForm n u).Realize v := by
    dsimp only [formA]; rw [realize_constantsVarsEquiv_symm, Formula.realize_relabel,
      ← realize_elimConstantsFormula_iff (splitForm n u) v]
    exact iff_of_eq (congrArg _ (by ext (_ | _) <;> rfl))
  choose pOf hpOf using fun g : ℕ → Bool ↦
    exists_completeType_extending_chain (M := M) (L := L[[A]])
      (fun n ↦ if g n = false then formA n (fun i : Fin n ↦ g i.1)
        else (formA n (fun i : Fin n ↦ g i.1)).not) fun N ↦ by
        obtain ⟨p, hp⟩ := htree N g
        let F := (Finset.range N).attach.image fun m ↦ splitForm m.1 (fun i : Fin m.1 ↦ g i.1)
        obtain ⟨v, hv⟩ := exists_realize_iff_of_finset_completeType p F
        refine ⟨v, fun n hn ↦ ?_⟩
        have hv_iff := (hrealA n (fun i : Fin n ↦ g i.1) v).trans (hv _
          (Finset.mem_image.mpr ⟨⟨n, Finset.mem_range.mpr hn⟩, Finset.mem_attach _ _, rfl⟩))
        have hanc := hp n hn; split_ifs at hanc ⊢ with hg
        · exact hv_iff.mpr hanc
        · rw [Formula.realize_not, hv_iff, ← Theory.CompleteType.not_mem_iff,
            ← Formula.equivSentence_not]
          exact hanc
  have hinj : Function.Injective (fun g : ULift.{max u v} (ℕ → Bool) ↦ pOf g.down) := by
    rintro ⟨g₁⟩ ⟨g₂⟩ hpg; dsimp only at hpg; congr 1; by_contra hne
    have hex : ∃ n, g₁ n ≠ g₂ n := Function.ne_iff.mp hne
    let n := Nat.find hex; have hn : g₁ n ≠ g₂ n := Nat.find_spec hex
    have hpre : (fun i : Fin n ↦ g₁ i.1) = (fun i : Fin n ↦ g₂ i.1) :=
      funext fun i ↦ Classical.not_not.mp (Nat.find_min hex i.2)
    have h₁ := hpOf g₁ n; have h₂ := hpOf g₂ n; rw [hpg, hpre] at h₁
    cases hg₁ : g₁ n <;> cases hg₂ : g₂ n <;> simp_all [Formula.equivSentence_not,
      Theory.CompleteType.not_mem_iff]
  have hle : (2 : Cardinal.{max u v}) ^ (ℵ₀ : Cardinal.{max u v}) ≤ ℵ₀ := by
    simpa [Cardinal.mk_uLift, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat] using
      (Cardinal.mk_le_of_injective hinj).trans (hω M A hA)
  exact not_lt_of_ge hle (Cardinal.cantor (ℵ₀ : Cardinal.{max u v}))

/-- Every $\omega$-stable `L`-structure `M₀` is stable in every cardinal power `κ ≥ max ℵ₀ L.card`.
-/
theorem IsOmegaStable.isStableInPower {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀]
    (hω : L.IsOmegaStable M₀) {κ : Cardinal.{max u v}} (hκ : max ℵ₀ L.card ≤ κ) :
    L.IsStableInPower.{u, v, 0} M₀ κ := Theory.IsOmegaStable.isStableInPower hω hκ

/-- Every $\omega$-stable theory `T : L.Theory` is superstable. -/
theorem Theory.IsOmegaStable.isSuperstable {L : Language.{u, v}} {T : L.Theory}
    (hω : T.IsOmegaStable) : T.IsSuperstable :=
  ⟨max ℵ₀ L.card, le_max_left _ _, fun _ hκ ↦ hω.isStableInPower hκ⟩

/-- Every $\omega$-stable `L`-structure `M₀` is superstable. -/
theorem IsOmegaStable.isSuperstable {L : Language.{u, v}} {M₀ : Type*} [L.Structure M₀]
    (h : L.IsOmegaStable M₀) : L.IsSuperstable M₀ := Theory.IsOmegaStable.isSuperstable h

/-! ### 5. Nontrivial Separation Witnesses -/
/-- Positive `[Nontrivial]` witness: there exists a nontrivial infinite `Language.empty`-structure
(`ℤ`) that is $\omega$-stable (and hence superstable and stable in every infinite power). -/
theorem exists_nontrivial_isOmegaStable :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Infinite M) (_ : Language.empty.Structure M),
      Language.empty.IsOmegaStable M :=
  ⟨ℤ, inferInstance, inferInstance, Language.emptyStructure, isOmegaStable_empty_int⟩

/-- Negative `[Nontrivial]` witness: there exists a nontrivial infinite `Language.order`-structure
(`ℚ`) that is not superstable (and hence not $\omega$-stable, with empty stability spectrum). -/
theorem exists_nontrivial_not_isSuperstable :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Infinite M) (_ : Language.order.Structure M),
      ¬ Language.order.IsSuperstable M :=
  ⟨ℚ, inferInstance, inferInstance, Language.orderStructure ℚ, not_isSuperstable_order_rat⟩
end OmegaStableImpliesSuperstable
end FirstOrder.Language
