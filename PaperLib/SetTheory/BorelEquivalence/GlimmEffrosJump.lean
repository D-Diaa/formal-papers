module

public import PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence
public import PaperLib.SetTheory.Descriptive.BorelHomomorphism
public import PaperLib.SetTheory.Descriptive.EOne
public import TauCeti.SetTheory.Descriptive.EZero

import PaperLib.SetTheory.Descriptive.GlimmEffros
import Mathlib.Dynamics.Transitive
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Bases
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.SetTheory.Descriptive.GenericErgodicity
import TauCeti.SetTheory.Descriptive.Silver
import TauCeti.Topology.Baire.KuratowskiUlam
import TauCeti.Topology.Baire.Perfect
import TauCeti.Topology.Instances.CantorSpace
import TauCeti.Topology.MetricSpace.Polish.Pi
import TauCeti.Topology.Perfect

/-!
# Silver's Dichotomy, Glimm–Effros `E₀` Generic Non-Smoothness, and the Friedman–Stanley Jump

This module develops (under standard Lean axioms) core descriptive set theory results on Borel
equivalence relations, reusing `Setoid.BorelStrictlyReducible` (`<_B`) from
`PaperLib.SetTheory.Descriptive.BorelHomomorphism`.

## Main definitions

- `PaperLib.SetTheory.BorelEquivalence.HasBorelTransversal`: existence of a measurable set meeting
  every equivalence class in a unique point.
- `PaperLib.SetTheory.BorelEquivalence.HasBorelSelector`: existence of a measurable class-invariant
  selector choosing a canonical representative in each equivalence class.
- `PaperLib.SetTheory.BorelEquivalence.HasBaireTransversal`: existence of a Baire-measurable
  transversal on a topological space.
- `PaperLib.SetTheory.BorelEquivalence.borelJump`: the Friedman–Stanley Borel jump `E⁺` on
  `ℕ → X`, equating sequences with the same set of represented `E`-classes.

## Main results

- `PaperLib.SetTheory.BorelEquivalence.countableBorelEquiv_smoothIffBorelSelector`: a countable
  Borel equivalence relation on a standard Borel space is smooth iff it has a Borel transversal iff
  it has a Borel selector.
- `PaperLib.SetTheory.BorelEquivalence.silver_dichotomy_smooth_or_cantor`: Silver's dichotomy for
  Borel equivalence relations on standard Borel spaces.
- `PaperLib.SetTheory.BorelEquivalence.not_hasBaireTransversal_eZero`: `TauCeti.eZero` admits no
  Baire-measurable transversal.
- `PaperLib.SetTheory.BorelEquivalence.harringtonKechrisLouveau_e0Generic_nonSmooth`: the bundled
  Harrington–Kechris–Louveau Glimm–Effros dichotomy and `E₀` generic non-smoothness.
- `PaperLib.SetTheory.BorelEquivalence.glimmEffros_continuousGroupAction_denseOrbit` and
  `PaperLib.SetTheory.BorelEquivalence.glimmEffros_continuousGroupAction_nonLocallyClosedOrbit`:
  non-smoothness and `E₀`-embeddability for continuous countable group actions with a dense or
  non-locally-closed orbit.
- `PaperLib.SetTheory.BorelEquivalence.not_borelReducible_borelJump_bot_of_isCountableBorel`:
  `(⊥ : Setoid (ℕ → Bool))⁺` does not Borel-reduce to any countable Borel equivalence relation.
- `PaperLib.SetTheory.BorelEquivalence.friedmanStanley_borelJump_strictIncrease` and
  `PaperLib.SetTheory.BorelEquivalence.friedmanStanley_borelJump_strictIncrease_of_isSmooth`:
  strict Borel reducibility increase `E <_B E⁺` for countable Borel and smooth equivalence
  relations with at least two classes, yielding `⊥_{2^ℕ} <_B E₀ <_B (⊥_{2^ℕ})⁺`.

## References

- H. Friedman and L. Stanley, *A Borel reducibility theory for classes of countable structures*,
  J. Symbolic Logic 54 (1989), 894–914.
- L. A. Harrington, A. S. Kechris, and A. Louveau, *A Glimm–Effros dichotomy for Borel equivalence
  relations*, J. Amer. Math. Soc. 3 (1990), 903–928.
- J. H. Silver, *Counting the number of equivalence classes of Borel and coanalytic equivalence
  relations*, Ann. Math. Logic 18 (1980), 1–28.
-/

open Cardinal Filter Function MeasureTheory Set TopologicalSpace Topology

public section

namespace PaperLib.SetTheory.BorelEquivalence

/-! ### 1. Core Definitions and API -/

section CoreDefs

variable {X : Type*} [MeasurableSpace X]

/-- `E` has a **Borel transversal** (`HasBorelTransversal E`) if there exists a measurable set
`T : Set X` meeting every `E`-equivalence class in a unique point. -/
@[expose]
def HasBorelTransversal (E : Setoid X) : Prop :=
  ∃ T : Set X, MeasurableSet T ∧ E.IsTransversal T

/-- Characterization of `HasBorelTransversal` in terms of a measurable transversal set. -/
theorem hasBorelTransversal_iff {E : Setoid X} :
    HasBorelTransversal E ↔ ∃ T : Set X, MeasurableSet T ∧ E.IsTransversal T := Iff.rfl

/-- `E` has a **Borel selector** (`HasBorelSelector E`) if there exists a measurable map
`σ : X → X` choosing a canonical `E`-equivalent representative in each equivalence class. -/
@[expose]
def HasBorelSelector (E : Setoid X) : Prop :=
  ∃ σ : X → X, Measurable σ ∧ (∀ x, E x (σ x)) ∧ ∀ x y, E x y → σ x = σ y

/-- Characterization of `HasBorelSelector` in terms of an `E`-invariant measurable selector map. -/
theorem hasBorelSelector_iff {E : Setoid X} :
    HasBorelSelector E ↔
      ∃ σ : X → X, Measurable σ ∧ (∀ x, E x (σ x)) ∧ ∀ x y, E x y → σ x = σ y := Iff.rfl

/-- An equivalence relation with a Borel selector Borel-reduces to equality on the ambient space. -/
theorem HasBorelSelector.borelReducible_bot {E : Setoid X} (h : HasBorelSelector E) :
    E.BorelReducible (⊥ : Setoid X) := by
  obtain ⟨σ, hσ_meas, hσ_rel, hσ_inv⟩ := h
  exact Setoid.borelReducible_iff.mpr ⟨σ, hσ_meas, fun x y ↦
    ⟨hσ_inv x y, fun hxy ↦ E.trans (hσ_rel x) (hxy ▸ E.symm (hσ_rel y))⟩⟩

/-- On a countably separated measurable space, existence of a Borel selector implies smoothness. -/
theorem HasBorelSelector.isSmooth [MeasurableSpace.CountablySeparated X] {E : Setoid X}
    (h : HasBorelSelector E) : E.IsSmooth :=
  h.borelReducible_bot.isSmooth (Setoid.isSmooth_bot_iff.mpr inferInstance)

/-- If the diagonal is measurable, the fixed-point set of a Borel selector is a Borel
transversal. -/
theorem HasBorelSelector.hasBorelTransversal [MeasurableEq X] {E : Setoid X}
    (h : HasBorelSelector E) : HasBorelTransversal E := by
  obtain ⟨σ, hσ_meas, hσ_rel, hσ_inv⟩ := h
  refine ⟨{x : X | σ x = x}, measurableSet_eq_fun hσ_meas measurable_id, fun x ↦ ?_⟩
  refine ⟨σ x, ⟨?_, hσ_rel x⟩, fun y ⟨hyT, hxy⟩ ↦ ?_⟩
  · change σ (σ x) = σ x
    exact hσ_inv (σ x) x (E.symm (hσ_rel x))
  · have hy_eq : σ y = y := hyT
    rw [← hy_eq]
    exact hσ_inv y x (E.symm hxy)

/-- On a standard Borel space, a Borel equivalence relation admitting a Borel transversal admits a
Borel selector. -/
theorem HasBorelTransversal.hasBorelSelector [StandardBorelSpace X] {E : Setoid X}
    (hT : HasBorelTransversal E) (hE : E.IsBorel) : HasBorelSelector E := by
  obtain ⟨T, hT_meas, hT_trans⟩ := hT
  obtain ⟨σ, hσ_meas, _, hσ_rel, hσ_inv⟩ := hT_trans.exists_borel_selector_of_isBorel hT_meas hE
  exact ⟨σ, hσ_meas, hσ_rel, hσ_inv⟩

/-- On a standard Borel space, a Borel equivalence relation admitting a Borel transversal is
smooth. -/
theorem HasBorelTransversal.isSmooth [StandardBorelSpace X] {E : Setoid X}
    (hT : HasBorelTransversal E) (hE : E.IsBorel) : E.IsSmooth :=
  (hT.hasBorelSelector hE).isSmooth

end CoreDefs

/-- Equality `(⊥ : Setoid X)` admits the full space `Set.univ` as a Borel transversal. -/
@[simp]
theorem hasBorelTransversal_bot (X : Type*) [MeasurableSpace X] :
    HasBorelTransversal (⊥ : Setoid X) :=
  ⟨Set.univ, MeasurableSet.univ, Setoid.isTransversal_bot_iff.mpr rfl⟩

/-- The indiscrete relation `(⊤ : Setoid X)` on a nonempty space with measurable singletons admits
a singleton Borel transversal. -/
@[simp]
theorem hasBorelTransversal_top {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Nonempty X] : HasBorelTransversal (⊤ : Setoid X) :=
  ⟨{Classical.arbitrary X}, measurableSet_singleton _,
    fun _ ↦ ⟨Classical.arbitrary X, ⟨rfl, trivial⟩, fun _ ⟨hy, _⟩ ↦ hy⟩⟩

/-- Equality `(⊥ : Setoid X)` admits the identity map as a Borel selector. -/
@[simp]
theorem hasBorelSelector_bot (X : Type*) [MeasurableSpace X] :
    HasBorelSelector (⊥ : Setoid X) :=
  ⟨id, measurable_id, fun _ ↦ rfl, fun _ _ h ↦ h⟩

/-- The indiscrete relation `(⊤ : Setoid X)` on a nonempty space admits a constant Borel
selector. -/
@[simp]
theorem hasBorelSelector_top {X : Type*} [MeasurableSpace X] [Nonempty X] :
    HasBorelSelector (⊤ : Setoid X) :=
  ⟨fun _ ↦ Classical.arbitrary X, measurable_const, fun _ ↦ trivial, fun _ _ _ ↦ rfl⟩

section BaireTransversalDefs

/-- `E` has a **Baire-measurable transversal** (`HasBaireTransversal E`) if there exists a set
`T : Set X` with the Baire property (`BaireMeasurableSet T`) meeting every `E`-equivalence class
in a unique point. -/
@[expose]
def HasBaireTransversal {X : Type*} [TopologicalSpace X] (E : Setoid X) : Prop :=
  ∃ T : Set X, BaireMeasurableSet T ∧ E.IsTransversal T

/-- Characterization of `HasBaireTransversal` in terms of a Baire-measurable transversal set. -/
theorem hasBaireTransversal_iff {X : Type*} [TopologicalSpace X] {E : Setoid X} :
    HasBaireTransversal E ↔ ∃ T : Set X, BaireMeasurableSet T ∧ E.IsTransversal T := Iff.rfl

/-- On a Borel topological space, every Borel transversal is a Baire-measurable transversal. -/
theorem HasBorelTransversal.hasBaireTransversal {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Setoid X} (h : HasBorelTransversal E) :
    HasBaireTransversal E :=
  let ⟨T, hT_meas, hT_trans⟩ := h
  ⟨T, hT_meas.baireMeasurableSet, hT_trans⟩

/-- Equality `(⊥ : Setoid X)` admits `Set.univ` as a Baire-measurable transversal. -/
@[simp]
theorem hasBaireTransversal_bot (X : Type*) [TopologicalSpace X] :
    HasBaireTransversal (⊥ : Setoid X) :=
  ⟨Set.univ, isOpen_univ.baireMeasurableSet, Setoid.isTransversal_bot_iff.mpr rfl⟩

/-- The indiscrete relation `(⊤ : Setoid X)` on a nonempty `T₁` space admits a singleton
Baire-measurable transversal. -/
@[simp]
theorem hasBaireTransversal_top (X : Type*) [TopologicalSpace X] [T1Space X] [Nonempty X] :
    HasBaireTransversal (⊤ : Setoid X) :=
  ⟨{Classical.arbitrary X}, (isClosed_singleton.isOpen_compl.baireMeasurableSet).of_compl,
    fun _ ↦ ⟨Classical.arbitrary X, ⟨rfl, trivial⟩, fun _ ⟨hy, _⟩ ↦ hy⟩⟩

end BaireTransversalDefs

section BorelJumpDefs

/-- The **Friedman–Stanley Borel jump** `borelJump E` (`E⁺`) on countable sequences `ℕ → X`:
two sequences `x, y : ℕ → X` are `borelJump E`-equivalent iff every `E`-class represented in `x`
is represented in `y`, and vice versa. -/
@[expose]
def borelJump {X : Type*} (E : Setoid X) : Setoid (ℕ → X) where
  r x y := (∀ i, ∃ j, E (x i) (y j)) ∧ (∀ j, ∃ i, E (x i) (y j))
  iseqv :=
    ⟨fun x ↦ ⟨fun i ↦ ⟨i, E.refl (x i)⟩, fun j ↦ ⟨j, E.refl (x j)⟩⟩,
     fun h ↦ ⟨fun i ↦ let ⟨j, hj⟩ := h.2 i; ⟨j, E.symm hj⟩,
              fun j ↦ let ⟨i, hi⟩ := h.1 j; ⟨i, E.symm hi⟩⟩,
     fun h₁ h₂ ↦
      ⟨fun i ↦ let ⟨j, hj⟩ := h₁.1 i; let ⟨k, hk⟩ := h₂.1 j; ⟨k, E.trans hj hk⟩,
       fun k ↦ let ⟨j, hj⟩ := h₂.2 k; let ⟨i, hi⟩ := h₁.2 j; ⟨i, E.trans hi hj⟩⟩⟩

/-- Unfolding characterization of the Friedman–Stanley Borel jump relation `borelJump E`. -/
theorem borelJump_iff {X : Type*} {E : Setoid X} {x y : ℕ → X} :
    borelJump E x y ↔ (∀ i, ∃ j, E (x i) (y j)) ∧ (∀ j, ∃ i, E (x i) (y j)) := Iff.rfl

/-- Two sequences are `borelJump E`-equivalent iff they represent the same set of `E`-classes. -/
theorem borelJump_iff_image_range_eq {X : Type*} {E : Setoid X} {x y : ℕ → X} :
    borelJump E x y ↔ Quotient.mk E '' Set.range x = Quotient.mk E '' Set.range y := by
  constructor
  · intro ⟨h1, h2⟩
    ext q
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨j, hj⟩ := h1 i
      exact ⟨y j, ⟨j, rfl⟩, (Quotient.sound hj).symm⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      obtain ⟨i, hi⟩ := h2 j
      exact ⟨x i, ⟨i, rfl⟩, Quotient.sound hi⟩
  · intro heq
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hmem : Quotient.mk E (x i) ∈ Quotient.mk E '' Set.range y := by
        rw [← heq]; exact ⟨x i, ⟨i, rfl⟩, rfl⟩
      obtain ⟨_, ⟨j, rfl⟩, hjb⟩ := hmem
      exact ⟨j, E.symm (Quotient.exact hjb)⟩
    · have hmem : Quotient.mk E (y j) ∈ Quotient.mk E '' Set.range x := by
        rw [heq]; exact ⟨y j, ⟨j, rfl⟩, rfl⟩
      obtain ⟨_, ⟨i, rfl⟩, hia⟩ := hmem
      exact ⟨i, Quotient.exact hia⟩

/-- Every equivalence relation `E` Borel-reduces to its Friedman–Stanley jump `borelJump E` via
constant sequences. -/
theorem borelReducible_borelJump {X : Type*} [MeasurableSpace X] (E : Setoid X) :
    E.BorelReducible (borelJump E) := by
  refine Setoid.borelReducible_iff.mpr
    ⟨fun x _ ↦ x, measurable_pi_iff.mpr fun _ ↦ measurable_id, fun x y ↦ ?_⟩
  simp only [borelJump_iff]
  exact ⟨fun hxy ↦ ⟨fun _ ↦ ⟨0, hxy⟩, fun _ ↦ ⟨0, hxy⟩⟩, fun ⟨h, _⟩ ↦ let ⟨_, hj⟩ := h 0; hj⟩

/-- Monotonicity of the Friedman–Stanley Borel jump under Borel reducibility. -/
theorem borelJump_mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} (h : E.BorelReducible F) :
    (borelJump E).BorelReducible (borelJump F) := by
  obtain ⟨f, hf_meas, hf_rel⟩ := Setoid.borelReducible_iff.mp h
  refine Setoid.borelReducible_iff.mpr
    ⟨fun x i ↦ f (x i), measurable_pi_iff.mpr fun i ↦ hf_meas.comp (measurable_pi_apply i),
     fun x y ↦ ?_⟩
  simp only [borelJump_iff]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨fun i ↦ let ⟨j, hj⟩ := h1 i; ⟨j, (hf_rel _ _).mp hj⟩,
           fun j ↦ let ⟨i, hi⟩ := h2 j; ⟨i, (hf_rel _ _).mp hi⟩⟩
  · exact ⟨fun i ↦ let ⟨j, hj⟩ := h1 i; ⟨j, (hf_rel _ _).mpr hj⟩,
           fun j ↦ let ⟨i, hi⟩ := h2 j; ⟨i, (hf_rel _ _).mpr hi⟩⟩

/-- The Friedman–Stanley Borel jump preserves Borel bireducibility. -/
theorem borelJump_bireducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} (h : E.BorelBireducible F) :
    (borelJump E).BorelBireducible (borelJump F) :=
  have h' := Setoid.borelBireducible_iff.mp h
  Setoid.borelBireducible_iff.mpr ⟨borelJump_mono h'.1, borelJump_mono h'.2⟩

/-- If the graph of `E` is measurable, then the graph of `borelJump E` is measurable. -/
@[measurability]
theorem measurableSet_borelJump {X : Type*} [MeasurableSpace X] {E : Setoid X}
    (hE : MeasurableSet {p : X × X | E p.1 p.2}) :
    MeasurableSet {p : (ℕ → X) × (ℕ → X) | borelJump E p.1 p.2} := by
  have heq : {p : (ℕ → X) × (ℕ → X) | borelJump E p.1 p.2} =
      (⋂ i : ℕ, ⋃ j : ℕ, {p : (ℕ → X) × (ℕ → X) | E (p.1 i) (p.2 j)}) ∩
      (⋂ j : ℕ, ⋃ i : ℕ, {p : (ℕ → X) × (ℕ → X) | E (p.1 i) (p.2 j)}) := by
    ext p; simp [borelJump_iff]
  rw [heq]
  have hm : ∀ i j : ℕ, Measurable fun p : (ℕ → X) × (ℕ → X) ↦ (p.1 i, p.2 j) := fun i j ↦
    ((measurable_pi_apply (X := fun _ : ℕ ↦ X) i).comp measurable_fst).prodMk
      ((measurable_pi_apply (X := fun _ : ℕ ↦ X) j).comp measurable_snd)
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun j ↦ hE.preimage (hm i j)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun i ↦ hE.preimage (hm i j))

/-- The Friedman–Stanley Borel jump of a Borel equivalence relation is Borel. -/
theorem isBorel_borelJump {X : Type*} [MeasurableSpace X] {E : Setoid X}
    (hE : E.IsBorel) : (borelJump E).IsBorel :=
  Setoid.isBorel_iff.mpr (measurableSet_borelJump (Setoid.isBorel_iff.mp hE))

/-- Explicit Borel reduction from `TauCeti.eZero` to `borelJump (⊥ : Setoid (ℕ → Bool))`
enumerating the `E₀`-class of `x` by flipping bits on each finite list `l : List ℕ`. -/
theorem borelReducible_eZero_borelJump_bot :
    TauCeti.eZero.BorelReducible (borelJump (⊥ : Setoid (ℕ → Bool))) := by
  let enum : (ℕ → Bool) → ℕ → (ℕ → Bool) := fun x n k ↦
    match (Encodable.decode n : Option (List ℕ)) with
    | some l => if k ∈ l then !x k else x k
    | none => x k
  have henum_meas : Measurable enum := by
    refine measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun k ↦ ?_
    cases hdec : (Encodable.decode n : Option (List ℕ)) with
    | none =>
      dsimp only [enum]
      rw [hdec]
      exact measurable_pi_apply (X := fun _ : ℕ ↦ Bool) k
    | some l =>
      dsimp only [enum]
      rw [hdec]
      by_cases hkl : k ∈ l
      · simp only [hkl, ↓reduceIte]
        exact (measurable_of_countable (fun b : Bool ↦ !b)).comp
          (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) k)
      · simp only [hkl, ↓reduceIte]
        exact measurable_pi_apply (X := fun _ : ℕ ↦ Bool) k
  have henum_range : ∀ x : ℕ → Bool, Set.range (enum x) = {y : ℕ → Bool | TauCeti.eZero x y} := by
    intro x; ext y; constructor
    · rintro ⟨n, rfl⟩
      change TauCeti.eZero x (enum x n)
      rw [TauCeti.eZero_iff_finite]
      cases hdec : (Encodable.decode n : Option (List ℕ)) with
      | none =>
        have he : {k | x k ≠ enum x n k} = ∅ := by
          ext k; dsimp only [mem_ofPred_eq, enum]; rw [hdec]; simp
        rw [he]; exact Set.finite_empty
      | some l =>
        refine l.finite_toSet.subset fun k hk ↦ ?_
        dsimp only [mem_ofPred_eq, enum] at hk; rw [hdec] at hk
        by_contra hkn
        exact hk (ite_eq_right_iff.mpr (fun h ↦ absurd h hkn)).symm
    · intro hxy
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (TauCeti.eZero_iff.mp hxy)
      let l : List ℕ := (List.range N).filter (fun k ↦ x k != y k)
      refine ⟨Encodable.encode l, funext fun k ↦ ?_⟩
      simp only [enum, Encodable.encodek]
      by_cases hkl : k ∈ l
      · have hne : x k ≠ y k := (by simpa [l] using hkl : k < N ∧ x k ≠ y k).2
        simp only [hkl, ↓reduceIte]; cases hx : x k <;> cases hy : y k <;> simp_all
      · simp only [hkl, ↓reduceIte]
        by_cases hkN : k < N
        · simpa [l, hkN] using hkl
        · exact hN k (Nat.le_of_not_lt hkN)
  refine Setoid.borelReducible_iff.mpr ⟨enum, henum_meas, fun x y ↦ ?_⟩
  rw [borelJump_iff_image_range_eq]
  constructor
  · intro hxy
    have hsets : Set.range (enum x) = Set.range (enum y) := by
      rw [henum_range x, henum_range y]; ext z
      exact ⟨fun hxz ↦ TauCeti.eZero.trans (TauCeti.eZero.symm hxy) hxz,
             fun hyz ↦ TauCeti.eZero.trans hxy hyz⟩
    rw [hsets]
  · intro himg
    have hx_in : Quotient.mk (⊥ : Setoid (ℕ → Bool)) (enum x (Encodable.encode ([] : List ℕ))) ∈
        Quotient.mk (⊥ : Setoid (ℕ → Bool)) '' Set.range (enum y) := by
      rw [← himg]; exact ⟨_, ⟨Encodable.encode ([] : List ℕ), rfl⟩, rfl⟩
    obtain ⟨z, ⟨n, rfl⟩, hz⟩ := hx_in
    have hzx : enum y n = enum x (Encodable.encode ([] : List ℕ)) := Quotient.exact hz
    have hx0 : enum x (Encodable.encode ([] : List ℕ)) = x := by ext k; simp [enum]
    have hmem : x ∈ Set.range (enum y) := ⟨n, hzx.trans hx0⟩
    rw [henum_range y] at hmem
    exact TauCeti.eZero.symm hmem

end BorelJumpDefs

/-! ### 2. Smoothness, Borel Transversals/Selectors, and Silver's Dichotomy -/

section SmoothAndSilver

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- A countable Borel equivalence relation on a standard Borel space is smooth iff it admits a
Borel transversal. -/
theorem isSmooth_iff_hasBorelTransversal {E : Setoid X} (hE : E.IsCountableBorel) :
    E.IsSmooth ↔ HasBorelTransversal E :=
  hE.isSmooth_iff_exists_borel_isTransversal

/-- A countable Borel equivalence relation on a standard Borel space is smooth iff it admits a
Borel selector. -/
theorem isSmooth_iff_hasBorelSelector {E : Setoid X} (hE : E.IsCountableBorel) :
    E.IsSmooth ↔ HasBorelSelector E :=
  ⟨fun hS ↦ hS.exists_borel_selector hE, fun hsel ↦ hsel.isSmooth⟩

/-- A Borel equivalence relation on a standard Borel space admits a Borel transversal iff it admits
a Borel selector. -/
theorem hasBorelTransversal_iff_hasBorelSelector {E : Setoid X} (hE : E.IsBorel) :
    HasBorelTransversal E ↔ HasBorelSelector E :=
  ⟨fun hT ↦ hT.hasBorelSelector hE, fun hsel ↦ hsel.hasBorelTransversal⟩

/-- **Smoothness characterization for countable Borel equivalence relations**:
a countable Borel equivalence relation on a standard Borel space is smooth iff it has a Borel
transversal iff it has a Borel selector. -/
theorem countableBorelEquiv_smoothIffBorelSelector {E : Setoid X} (hE : E.IsCountableBorel) :
    (E.IsSmooth ↔ HasBorelTransversal E) ∧ (E.IsSmooth ↔ HasBorelSelector E) :=
  ⟨isSmooth_iff_hasBorelTransversal hE, isSmooth_iff_hasBorelSelector hE⟩

/-- **Silver's Dichotomy consequence**: every Borel equivalence relation on a standard Borel space
either has countably many classes (and is smooth) or receives a Borel embedding (and reduction)
from equality on Cantor space `ℕ → Bool`. -/
theorem silver_dichotomy_smooth_or_cantor {E : Setoid X}
    (hE : MeasurableSet {p : X × X | E p.1 p.2}) :
    (Countable (Quotient E) ∧ E.IsSmooth) ∨
      ((⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E ∧
        (⊥ : Setoid (ℕ → Bool)).BorelReducible E) := by
  rcases Setoid.silver_dichotomy_standardBorel E hE with hcnt | ⟨f, hf_emb, hf_rel⟩
  · exact Or.inl ⟨hcnt, Setoid.isSmooth_of_countable_quotient fun x ↦
      hE.preimage (measurable_const.prodMk measurable_id)⟩
  · have hemb : (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E :=
      ⟨f, hf_emb.measurable, hf_emb.injective, fun a b ↦
        ⟨fun hab ↦ hab ▸ E.refl _, fun h ↦ by_contra fun hne ↦ hf_rel a b hne h⟩⟩
    exact Or.inr ⟨hemb, hemb.borelReducible⟩

/-- Every Borel equivalence relation on a standard Borel space either has countably many classes or
receives a Borel reduction from equality on Cantor space `ℕ → Bool`. -/
theorem silver_dichotomy_countable_quotient_or_cantor {E : Setoid X}
    (hE : MeasurableSet {p : X × X | E p.1 p.2}) :
    Countable (Quotient E) ∨ (⊥ : Setoid (ℕ → Bool)).BorelReducible E :=
  (silver_dichotomy_smooth_or_cantor hE).imp (fun h ↦ h.1) (fun h ↦ h.2)

end SmoothAndSilver

/-! ### 3. Harrington–Kechris–Louveau Glimm–Effros Dichotomy and `E₀` Generic Non-Smoothness -/

section GlimmEffrosAndBaire

private def flipFinset (F : Finset ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := if n ∈ F then !x n else x n
  invFun x n := if n ∈ F then !x n else x n
  left_inv x := funext fun n ↦ by dsimp only; split_ifs <;> simp
  right_inv x := funext fun n ↦ by dsimp only; split_ifs <;> simp
  continuous_toFun := continuous_pi fun n ↦ by
    by_cases hn : n ∈ F
    · simp only [hn, ↓reduceIte]
      exact (continuous_of_discreteTopology (f := fun b : Bool ↦ !b)).comp (continuous_apply n)
    · simp only [hn, ↓reduceIte]
      exact continuous_apply n
  continuous_invFun := continuous_pi fun n ↦ by
    by_cases hn : n ∈ F
    · simp only [hn, ↓reduceIte]
      exact (continuous_of_discreteTopology (f := fun b : Bool ↦ !b)).comp (continuous_apply n)
    · simp only [hn, ↓reduceIte]
      exact continuous_apply n

private lemma not_isMeagre_of_isOpen_nonempty {α : Type*} [TopologicalSpace α] [BaireSpace α]
    {U : Set α} (hU : IsOpen U) (hUne : U.Nonempty) : ¬ IsMeagre U := by
  intro hm
  obtain ⟨_, hxU, hxUc⟩ := (dense_of_mem_residual hm).inter_open_nonempty U hU hUne
  exact hxUc hxU

/-- **`E₀` admits no Baire-measurable transversal**: no Baire-measurable subset of Cantor space
`ℕ → Bool` meets every `E₀`-class in a unique point. -/
theorem not_hasBaireTransversal_eZero : ¬ HasBaireTransversal TauCeti.eZero := by
  rintro ⟨T, hT_baire, hT_trans⟩
  have huniv : (⋃ F : Finset ℕ, flipFinset F '' T) = Set.univ := by
    ext x; simp only [mem_univ, iff_true, mem_iUnion, mem_image]
    obtain ⟨y, hyT, hxy⟩ := (Setoid.isTransversal_iff.mp hT_trans x).exists
    let F : Finset ℕ := (TauCeti.eZero_iff_finite.mp hxy).toFinset
    refine ⟨F, y, hyT, funext fun n ↦ ?_⟩
    by_cases hnF : n ∈ F
    · have hne : x n ≠ y n := by simpa [F] using hnF
      cases hx : x n <;> cases hy : y n <;> simp_all [flipFinset]
    · have heq : x n = y n := by by_contra hne; exact hnF (by simpa [F] using hne)
      simp [flipFinset, hnF, heq]
  have hT_nonmeagre : ¬ IsMeagre T := by
    intro hTm
    have himg : ∀ F : Finset ℕ, IsMeagre (flipFinset F '' T) := fun F ↦ by
      have heq : flipFinset F '' T = flipFinset F ⁻¹' T := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          have hinv : flipFinset F (flipFinset F y) = y := (flipFinset F).left_inv y
          change flipFinset F (flipFinset F y) ∈ T
          rwa [hinv]
        · exact fun hx ↦ ⟨flipFinset F x, hx, (flipFinset F).apply_symm_apply x⟩
      rw [heq]; exact hTm.preimage_of_isOpenMap (flipFinset F).continuous (flipFinset F).isOpenMap
    exact not_isMeagre_of_isOpen_nonempty isOpen_univ Set.univ_nonempty
      (huniv ▸ isMeagre_iUnion himg)
  obtain ⟨U, hU_open, hTU⟩ := hT_baire.residualEq_isOpen
  have hU_ne : U.Nonempty := by
    by_contra hU_emp; rw [not_nonempty_iff_eq_empty] at hU_emp; subst hU_emp
    exact hT_nonmeagre (mem_of_superset hTU.mem_iff fun _ hx hxT ↦ hx.1 hxT)
  obtain ⟨z, hzU⟩ := hU_ne
  obtain ⟨-, ⟨a, k, rfl⟩, -, hakU⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open hzU hU_open
  let w : List Bool := (PiNat.res a k).reverse
  have hw_cyl : PiNat.wordCylinder w ⊆ U := by rwa [PiNat.wordCylinder_reverse_res]
  have hw_diff_meagre : IsMeagre (PiNat.wordCylinder w \ T) :=
    mem_of_superset hTU.mem_iff fun _ hx ⟨hxw, hxT⟩ ↦ hxT (hx.2 (hw_cyl hxw))
  let n : ℕ := w.length
  have hflip_cyl : PiNat.flipAt n ⁻¹' PiNat.wordCylinder w = PiNat.wordCylinder w := by
    ext x; simp only [mem_preimage, PiNat.mem_wordCylinder_iff]
    exact forall₂_congr fun i hi ↦ by rw [PiNat.flipAt_apply_of_ne (Nat.ne_of_lt hi)]
  have hflip_diff_meagre : IsMeagre (PiNat.wordCylinder w \ (PiNat.flipAt n ⁻¹' T)) := by
    rw [show PiNat.wordCylinder w \ (PiNat.flipAt n ⁻¹' T) =
        PiNat.flipAt n ⁻¹' (PiNat.wordCylinder w \ T) by rw [Set.preimage_sdiff, hflip_cyl]]
    exact hw_diff_meagre.preimage_of_isOpenMap
      (PiNat.flipAt n).continuous (PiNat.flipAt n).isOpenMap
  have hw_nonmeagre : ¬ IsMeagre (PiNat.wordCylinder w) :=
    not_isMeagre_of_isOpen_nonempty (PiNat.isOpen_wordCylinder w) (PiNat.wordCylinder_nonempty w)
  have hnot_sub : ¬ PiNat.wordCylinder w ⊆
      (PiNat.wordCylinder w \ T) ∪ (PiNat.wordCylinder w \ (PiNat.flipAt n ⁻¹' T)) :=
    fun hsub ↦ hw_nonmeagre ((hw_diff_meagre.union hflip_diff_meagre).mono hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨x, hxw, hx_notin⟩ := hnot_sub
  have hxT : x ∈ T := by by_contra hxn; exact hx_notin (Or.inl ⟨hxw, hxn⟩)
  have hfxT : PiNat.flipAt n x ∈ T := by by_contra hfxn; exact hx_notin (Or.inr ⟨hxw, hfxn⟩)
  have hbit := congrFun (hT_trans.eq_of_rel hfxT hxT (TauCeti.eZero_flipAt n x)) n
  rw [PiNat.flipAt_apply_self] at hbit
  exact Bool.not_ne_self (x n) hbit

/-- The Vitali equivalence relation `TauCeti.eZero` admits no Borel transversal. -/
theorem not_hasBorelTransversal_eZero : ¬ HasBorelTransversal TauCeti.eZero :=
  fun h ↦ not_hasBaireTransversal_eZero h.hasBaireTransversal

/-- The Vitali equivalence relation `TauCeti.eZero` admits no Borel selector. -/
theorem not_hasBorelSelector_eZero : ¬ HasBorelSelector TauCeti.eZero :=
  fun h ↦ not_hasBorelTransversal_eZero h.hasBorelTransversal

/-- **Harrington–Kechris–Louveau Glimm–Effros Dichotomy and `E₀` Generic Non-Smoothness**:
`TauCeti.eZero` is neither smooth nor admits a Baire-measurable transversal, and a countable Borel
equivalence relation `E` on a standard Borel space is smooth iff `TauCeti.eZero` does not Borel
reduce to `E`. -/
theorem harringtonKechrisLouveau_e0Generic_nonSmooth {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsCountableBorel) :
    ¬ TauCeti.eZero.IsSmooth ∧
      ¬ HasBaireTransversal TauCeti.eZero ∧
      (E.IsSmooth ↔ ¬ TauCeti.eZero.BorelReducible E) :=
  ⟨TauCeti.not_isSmooth_eZero, not_hasBaireTransversal_eZero,
   hE.isSmooth_iff_not_borelReducible_eZero⟩

/-- **Continuous countable group action orbit-closure dichotomy (dense-orbit case)**:
if a countable group `Γ` acts continuously on a nonempty perfect Polish space `X` with a dense
orbit, then the orbit equivalence relation is not smooth and `TauCeti.eZero` Borel-embeds
into it. -/
theorem glimmEffros_continuousGroupAction_denseOrbit {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [Nonempty X] [PerfectSpace X] [MeasurableSpace X] [BorelSpace X]
    {Γ : Type*} [Group Γ] [Countable Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (hdense : ∃ x₀ : X, Dense (MulAction.orbit Γ x₀)) :
    ¬ (MulAction.orbitRel Γ X).IsSmooth ∧
      TauCeti.eZero.BorelEmbeddable (MulAction.orbitRel Γ X) := by
  have : MulAction.IsTopologicallyTransitive Γ X := by
    refine ⟨fun {U V} hUo ⟨u, hu⟩ hVo ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := hdense
    obtain ⟨_, hyU, g₁, rfl⟩ := hx₀.inter_open_nonempty U hUo ⟨u, hu⟩
    obtain ⟨_, hzV, g₂, rfl⟩ := hx₀.inter_open_nonempty V hVo ⟨v, hv⟩
    refine ⟨g₂ * g₁⁻¹, g₂ • x₀, ⟨g₁ • x₀, hyU, ?_⟩, hzV⟩
    dsimp only; rw [mul_smul, inv_smul_smul]
  have hnot_smooth : ¬ (MulAction.orbitRel Γ X).IsSmooth := by
    rw [Setoid.isSmooth_iff_countablySeparated]
    refine Setoid.not_countablySeparated_quotient_of_isMeagre_or_mem_residual
      (MulAction.orbitRel Γ X) (fun x ↦ ?_) (fun s hs ↦ ?_)
    · have heq : {y : X | MulAction.orbitRel Γ X x y} = Set.range (fun g : Γ ↦ g • x) := by
        ext y; exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simp [← hg]⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simp [← hg]⟩⟩
      exact (heq ▸ Set.countable_range _).isMeagre
    · exact MulAction.isMeagre_or_mem_residual_of_orbitRel_invariant
        (measurableSet_quotient.1 hs).baireMeasurableSet
        (by rw [Set.image_preimage_eq s Quotient.mk_surjective])
  refine ⟨hnot_smooth, ?_⟩
  let ρ : Γ →* Equiv.Perm X := MulAction.toPermHom Γ X
  have hρ_rel : ∀ x y : X, MulAction.orbitRel Γ X x y ↔ ∃ g : Γ, ρ g x = y := fun x y ↦
    ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simp [ρ, ← hg]⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simp [ρ, ← hg]⟩⟩
  rcases Setoid.glimm_effros_dichotomy_of_continuous_groupAction ρ
      (fun g ↦ continuous_const_smul g) (MulAction.orbitRel Γ X) hρ_rel with
      hsm | ⟨f, hf_cont, hf_inj, hf_rel⟩
  · exact absurd hsm hnot_smooth
  · exact ⟨f, hf_cont.measurable, hf_inj, hf_rel⟩

/-- **Continuous countable group action orbit-closure dichotomy (non-locally-closed orbit)**:
if a countable group `Γ` acts continuously on a Polish space `X` and some orbit is not locally
closed, then the orbit equivalence relation is not smooth and `TauCeti.eZero` Borel-embeds
into it. -/
theorem glimmEffros_continuousGroupAction_nonLocallyClosedOrbit {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {Γ : Type*} [Group Γ] [Countable Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (hnlc : ∃ x₀ : X, ¬ IsLocallyClosed (MulAction.orbit Γ x₀)) :
    ¬ (MulAction.orbitRel Γ X).IsSmooth ∧
      TauCeti.eZero.BorelEmbeddable (MulAction.orbitRel Γ X) := by
  obtain ⟨x₀, hx₀⟩ := hnlc
  let F : Set X := closure (MulAction.orbit Γ x₀)
  let smulHomeo (g : Γ) : X ≃ₜ X :=
    { toFun := (g • ·), invFun := (g⁻¹ • ·), left_inv := inv_smul_smul g,
      right_inv := smul_inv_smul g, continuous_toFun := continuous_const_smul g,
      continuous_invFun := continuous_const_smul g⁻¹ }
  have hF_inv : ∀ (g : Γ) (z : X), z ∈ F → g • z ∈ F := fun g z hz ↦ by
    have himg : smulHomeo g '' MulAction.orbit Γ x₀ = MulAction.orbit Γ x₀ := by
      ext y; constructor
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨g * h, mul_smul g h x₀⟩
      · rintro ⟨h, rfl⟩; exact ⟨g⁻¹ • (h • x₀), ⟨g⁻¹ * h, mul_smul g⁻¹ h x₀⟩, smul_inv_smul g _⟩
    have hmem : g • z ∈ smulHomeo g '' F := ⟨z, hz, rfl⟩
    rwa [(smulHomeo g).image_closure, himg] at hmem
  have : PolishSpace F := isClosed_closure.polishSpace
  have : Nonempty F := ⟨⟨x₀, subset_closure (MulAction.mem_orbit_self x₀)⟩⟩
  let _instMul : MulAction Γ F :=
    { smul := fun g z ↦ ⟨g • z.1, hF_inv g z.1 z.2⟩
      one_smul := fun z ↦ Subtype.ext (one_smul Γ z.1)
      mul_smul := fun g h z ↦ Subtype.ext (mul_smul g h z.1) }
  have : ContinuousConstSMul Γ F :=
    ⟨fun g ↦ Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _⟩
  have : PerfectSpace F := by
    refine ⟨preperfect_iff_nhds.2 fun z _ V hV ↦ ?_⟩
    obtain ⟨W, hWV, hW_open, hzW⟩ := mem_nhds_iff.mp hV
    obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hW_open
    by_contra hno
    have hUF_eq : U ∩ F = {z.1} := by
      ext y; constructor
      · rintro ⟨hyU, hyF⟩; by_contra hyz
        exact hno ⟨⟨y, hyF⟩, ⟨hWV hyU, trivial⟩, fun heq ↦ hyz (congrArg Subtype.val heq)⟩
      · intro hy; rw [mem_singleton_iff.mp hy]; exact ⟨hzW, z.2⟩
    have hz_orb : z.1 ∈ MulAction.orbit Γ x₀ := by
      obtain ⟨y, hyU, hyorb⟩ := mem_closure_iff.mp z.2 U hU_open hzW
      have hyF : y ∈ U ∩ F := ⟨hyU, subset_closure hyorb⟩
      rw [hUF_eq, mem_singleton_iff] at hyF; rwa [← hyF]
    let W₀ : Set X := ⋃ g : Γ, smulHomeo g '' U
    have horb_eq : MulAction.orbit Γ x₀ = W₀ ∩ F := by
      ext y; constructor
      · intro hy
        obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hy
        obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp hz_orb
        refine ⟨mem_iUnion.mpr ⟨h * k⁻¹, z.1, hzW, ?_⟩, subset_closure hy⟩
        change (h * k⁻¹) • z.1 = h • x₀
        rw [mul_smul, ← hk, inv_smul_smul]
      · rintro ⟨hyW₀, hyF⟩
        obtain ⟨g, u, huU, rfl⟩ := mem_iUnion.mp hyW₀
        have huF : g⁻¹ • (smulHomeo g u) ∈ F := hF_inv g⁻¹ _ hyF
        change g⁻¹ • (g • u) ∈ F at huF; rw [inv_smul_smul] at huF
        have hu_eq : u ∈ U ∩ F := ⟨huU, huF⟩; rw [hUF_eq, mem_singleton_iff] at hu_eq
        subst hu_eq; obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp hz_orb
        exact MulAction.mem_orbit_iff.mpr ⟨g * k, by rw [mul_smul, hk]; rfl⟩
    exact hx₀ ⟨W₀, F, isOpen_iUnion fun g ↦ (smulHomeo g).isOpenMap U hU_open,
      isClosed_closure, horb_eq⟩
  have hdenseF : ∃ x₀F : F, Dense (MulAction.orbit Γ x₀F) := by
    refine ⟨⟨x₀, subset_closure (MulAction.mem_orbit_self x₀)⟩, dense_iff_inter_open.mpr ?_⟩
    intro V hV ⟨z, hzV⟩
    obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨_, hyU, g, rfl⟩ := mem_closure_iff.mp z.2 U hU_open hzV
    exact ⟨g • ⟨x₀, subset_closure (MulAction.mem_orbit_self x₀)⟩, hyU, ⟨g, rfl⟩⟩
  have ⟨_, hembF⟩ := glimmEffros_continuousGroupAction_denseOrbit hdenseF
  have hembFX : (MulAction.orbitRel Γ F).BorelEmbeddable (MulAction.orbitRel Γ X) :=
    ⟨Subtype.val, continuous_subtype_val.measurable, Subtype.val_injective, fun _ _ ↦
      ⟨fun ⟨g, hg⟩ ↦ ⟨g, congrArg Subtype.val hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩⟩
  have hemb : TauCeti.eZero.BorelEmbeddable (MulAction.orbitRel Γ X) := hembF.trans hembFX
  exact ⟨TauCeti.not_isSmooth_of_borelReducible_eZero hemb.borelReducible, hemb⟩

end GlimmEffrosAndBaire

/-! ### 4. Friedman–Stanley Borel Jump Theorem -/

section FriedmanStanley

private theorem cardinal_lt_borelJump_of_countable {X : Type*} (E : Setoid X)
    [Countable (Quotient E)] (h2 : ∃ x y : X, ¬ E x y) :
    #(Quotient E) < #(Quotient (borelJump E)) := by
  classical
  let Q := Quotient E
  have : Nontrivial Q := by
    obtain ⟨x, y, hxy⟩ := h2
    exact ⟨⟨Quotient.mk E x, Quotient.mk E y, fun h ↦ hxy (Quotient.exact h)⟩⟩
  let P := {S : Set Q // S.Nonempty}
  have hinj_P : ∃ ι : P → Quotient (borelJump E), Function.Injective ι := by
    have hex : ∀ S : P, ∃ x : ℕ → X, Quotient.mk E '' Set.range x = S.1 := fun S ↦ by
      obtain ⟨f, hf_surj⟩ := (Set.to_countable S.1).exists_surjective S.2
      refine ⟨fun n ↦ (f n).1.out, ?_⟩
      ext q; constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; rw [Quotient.out_eq]; exact (f n).2
      · intro hq; obtain ⟨n, hn⟩ := hf_surj ⟨q, hq⟩
        exact ⟨(f n).1.out, ⟨n, rfl⟩, by rw [Quotient.out_eq, congrArg Subtype.val hn]⟩
    choose seq hseq using hex
    refine ⟨fun S ↦ Quotient.mk (borelJump E) (seq S), fun S₁ S₂ heq ↦ Subtype.ext ?_⟩
    have hrel : borelJump E (seq S₁) (seq S₂) := Quotient.exact heq
    rw [borelJump_iff_image_range_eq, hseq S₁, hseq S₂] at hrel; exact hrel
  obtain ⟨ι, hι⟩ := hinj_P
  suffices hlt : #Q < #P from hlt.trans_le (Cardinal.mk_le_of_injective hι)
  cases finite_or_infinite Q with
  | inl hfin =>
    have : Fintype Q := Fintype.ofFinite Q
    let Pfin := {S : Finset Q // S.Nonempty}
    have hcard_Q : 2 ≤ Fintype.card Q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    have hpow : Fintype.card Q < 2 ^ Fintype.card Q - 1 := by
      have hpow2 : ∀ n : ℕ, 2 ≤ n → n + 1 < 2 ^ n := fun n hn ↦ by
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ k hk ih => have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
      have := hpow2 (Fintype.card Q) hcard_Q; omega
    have hcard_Pfin : Fintype.card Pfin = 2 ^ Fintype.card Q - 1 := by
      have hbij : Fintype.card (Pfin ⊕ Unit) = Fintype.card (Finset Q) := by
        refine Fintype.card_congr
          { toFun := fun x : Pfin ⊕ Unit ↦ match x with | Sum.inl S => S.1 | Sum.inr () => ∅
            invFun := fun S ↦ if h : S.Nonempty then Sum.inl ⟨S, h⟩ else Sum.inr ()
            left_inv := fun x ↦ by cases x with | inl S => simp [S.2] | inr _ => simp
            right_inv := fun S ↦ by
              dsimp only; split_ifs with h
              · rfl
              · exact (Finset.not_nonempty_iff_eq_empty.mp h).symm }
      rw [Fintype.card_sum, Fintype.card_punit, Fintype.card_finset] at hbij
      omega
    have h1 : #Q < #Pfin := by
      rw [Cardinal.mk_fintype, Cardinal.mk_fintype, hcard_Pfin]; exact Nat.cast_lt.mpr hpow
    have hinj_fin : Function.Injective (fun S : Pfin ↦ (⟨(S.1 : Set Q), S.2⟩ : P)) :=
      fun _ _ h ↦ Subtype.ext (Finset.coe_injective (congrArg Subtype.val h))
    exact h1.trans_le (Cardinal.mk_le_of_injective hinj_fin)
  | inr hinf =>
    have hcantor : #Q < #(Set Q) := by simpa only [Cardinal.mk_set] using Cardinal.cantor #Q
    have heq_sum : (P ⊕ PUnit) ≃ Set Q :=
      { toFun := fun x : P ⊕ PUnit ↦ match x with | Sum.inl S => S.1 | Sum.inr _ => ∅
        invFun := fun S ↦ if h : S.Nonempty then Sum.inl ⟨S, h⟩ else Sum.inr PUnit.unit
        left_inv := fun x ↦ by
          cases x with
          | inl S =>
            dsimp only
            split_ifs with h
            · rfl
            · exact absurd S.2 h
          | inr u => simp
        right_inv := fun S ↦ by
          dsimp only; split_ifs with h
          · rfl
          · exact (Set.not_nonempty_iff_eq_empty.mp h).symm }
    have hsum : #P + 1 = #(Set Q) := by
      have h := Cardinal.mk_congr heq_sum
      rwa [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_id, Cardinal.lift_id] at h
    have : Infinite P := Infinite.of_injective (fun q : Q ↦ (⟨{q}, Set.singleton_nonempty q⟩ : P))
      fun _ _ h ↦ Set.singleton_injective (congrArg Subtype.val h)
    rw [Cardinal.add_one_of_aleph0_le (Cardinal.aleph0_le_mk P)] at hsum
    exact hsum ▸ hcantor

/-- For any smooth Borel equivalence relation `E` on a standard Borel space with at least two
classes, `E` is strictly Borel reducible to `borelJump E`. -/
theorem friedmanStanley_borelJump_strictIncrease_of_isSmooth {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsSmooth) (h2 : ∃ x y : X, ¬ E x y) :
    E.BorelStrictlyReducible (borelJump E) := by
  refine Setoid.borelStrictlyReducible_iff.mpr ⟨borelReducible_borelJump E, fun hred ↦ ?_⟩
  by_cases hcnt : Countable (Quotient E)
  · exact (cardinal_lt_borelJump_of_countable E h2).not_ge hred.mk_quotient_le
  · have hbotE : (⊥ : Setoid (ℕ → Bool)).BorelReducible E :=
      (Setoid.borelReducible_bot_iff_not_countable_quotient E hE.measurableSet_setOf).mpr hcnt
    exact TauCeti.not_isSmooth_of_borelReducible_eZero
      ((borelReducible_eZero_borelJump_bot.trans (borelJump_mono hbotE)).trans hred) hE

private abbrev CantorSeqSpace := ℕ → (ℕ → Bool)

private abbrev PermNat :=
  { p : (ℕ → ℕ) × (ℕ → ℕ) // p.1 ∘ p.2 = id ∧ p.2 ∘ p.1 = id }

private lemma isClosed_permNat :
    IsClosed { p : (ℕ → ℕ) × (ℕ → ℕ) | p.1 ∘ p.2 = id ∧ p.2 ∘ p.1 = id } := by
  have hcomp : ∀ n : ℕ, Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ p.1 (p.2 n)) := fun n ↦ by
    rw [continuous_discrete_rng]; intro k
    have heq : (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ p.1 (p.2 n)) ⁻¹' {k} =
        ⋃ m : ℕ, {p : (ℕ → ℕ) × (ℕ → ℕ) | p.2 n = m} ∩
          {p : (ℕ → ℕ) × (ℕ → ℕ) | p.1 m = k} := by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨p.2 n, rfl, h⟩, fun ⟨_, hm1, hm2⟩ ↦ hm1 ▸ hm2⟩
    rw [heq]; refine isOpen_iUnion fun m ↦ ?_
    exact ((isOpen_discrete {m}).preimage
        ((continuous_apply n : Continuous fun f : ℕ → ℕ ↦ f n).comp continuous_snd)).inter
      ((isOpen_discrete {k}).preimage
        ((continuous_apply m : Continuous fun f : ℕ → ℕ ↦ f m).comp continuous_fst))
  have heq : { p : (ℕ → ℕ) × (ℕ → ℕ) | p.1 ∘ p.2 = id ∧ p.2 ∘ p.1 = id } =
      (⋂ n : ℕ, {p : (ℕ → ℕ) × (ℕ → ℕ) | p.1 (p.2 n) = n}) ∩
      (⋂ n : ℕ, {p : (ℕ → ℕ) × (ℕ → ℕ) | p.2 (p.1 n) = n}) := by ext p; simp [funext_iff]
  rw [heq]
  exact (isClosed_iInter fun n ↦ isClosed_eq (hcomp n) continuous_const).inter
    (isClosed_iInter fun n ↦ isClosed_eq ((hcomp n).comp continuous_swap) continuous_const)

private lemma polishSpace_permNat : PolishSpace PermNat := isClosed_permNat.polishSpace

private def permNatAct (π : PermNat) (y : CantorSeqSpace) : CantorSeqSpace := fun k ↦ y (π.1.1 k)

private lemma continuous_permNatAct :
    Continuous (fun p : PermNat × CantorSeqSpace ↦ permNatAct p.1 p.2) := by
  refine continuous_pi fun k ↦ ?_
  rw [continuous_def]; intro W hW
  have heq : (fun p : PermNat × CantorSeqSpace ↦ permNatAct p.1 p.2 k) ⁻¹' W =
      ⋃ m : ℕ, {p : PermNat × CantorSeqSpace | p.1.1.1 k = m} ∩
        {p : PermNat × CantorSeqSpace | p.2 m ∈ W} := by
    ext p; simp only [mem_preimage, permNatAct, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨p.1.1.1 k, rfl, h⟩, fun ⟨_, hm1, hm2⟩ ↦ hm1 ▸ hm2⟩
  rw [heq]; refine isOpen_iUnion fun m ↦ ?_
  exact ((isOpen_discrete {m}).preimage
      ((continuous_apply k : Continuous fun f : ℕ → ℕ ↦ f k).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))).inter
    (hW.preimage
      ((continuous_apply m : Continuous fun f : ℕ → ℕ → Bool ↦ f m).comp continuous_snd))

private def permNatLeftMul (σ : Equiv.Perm ℕ) (π : PermNat) : PermNat :=
  ⟨(fun n ↦ σ (π.1.1 n), fun n ↦ π.1.2 (σ⁻¹ n)),
   funext fun n ↦ by
     change σ ((π.1.1 ∘ π.1.2) (σ⁻¹ n)) = n
     rw [π.2.1]; simp,
   funext fun n ↦ by
     change π.1.2 (σ⁻¹ (σ (π.1.1 n))) = n
     rw [Equiv.Perm.inv_def, σ.symm_apply_apply]
     exact congrFun π.2.2 n⟩

private def permNatLeftMulHomeo (σ : Equiv.Perm ℕ) : PermNat ≃ₜ PermNat where
  toFun := permNatLeftMul σ
  invFun := permNatLeftMul σ⁻¹
  left_inv π := Subtype.ext (Prod.ext (funext fun n ↦ by simp [permNatLeftMul])
    (funext fun n ↦ by simp [permNatLeftMul]))
  right_inv π := Subtype.ext (Prod.ext (funext fun n ↦ by simp [permNatLeftMul])
    (funext fun n ↦ by simp [permNatLeftMul]))
  continuous_toFun := Continuous.subtype_mk (Continuous.prodMk
    (continuous_pi fun n ↦ (continuous_of_discreteTopology (f := fun k ↦ σ k)).comp
      ((continuous_apply n : Continuous fun f : ℕ → ℕ ↦ f n).comp
        (continuous_fst.comp continuous_subtype_val)))
    (continuous_pi fun n ↦ (continuous_apply (σ⁻¹ n) : Continuous fun f : ℕ → ℕ ↦ f (σ⁻¹ n)).comp
      (continuous_snd.comp continuous_subtype_val))) _
  continuous_invFun := Continuous.subtype_mk (Continuous.prodMk
    (continuous_pi fun n ↦ (continuous_of_discreteTopology (f := fun k ↦ σ⁻¹ k)).comp
      ((continuous_apply n : Continuous fun f : ℕ → ℕ ↦ f n).comp
        (continuous_fst.comp continuous_subtype_val)))
    (continuous_pi fun n ↦ (continuous_apply (σ n) : Continuous fun f : ℕ → ℕ ↦ f (σ n)).comp
      (continuous_snd.comp continuous_subtype_val))) _

private def permActHomeo (σ : Equiv.Perm ℕ) : CantorSeqSpace ≃ₜ CantorSeqSpace where
  toFun y k := y (σ k)
  invFun y k := y (σ⁻¹ k)
  left_inv y := funext fun k ↦ by simp
  right_inv y := funext fun k ↦ by simp
  continuous_toFun := continuous_pi fun k ↦ continuous_apply (σ k)
  continuous_invFun := continuous_pi fun k ↦ continuous_apply (σ⁻¹ k)

private def FinSupportPerm :=
  { σ : Equiv.Perm ℕ // ∀ᶠ n in Filter.atTop, σ n = n }

private instance : Group FinSupportPerm where
  mul σ τ := ⟨σ.1 * τ.1, by
    filter_upwards [σ.2, τ.2] with n hσ hτ
    simp only [Equiv.Perm.mul_apply, hτ, hσ]⟩
  one := ⟨1, Eventually.of_forall fun _ ↦ rfl⟩
  inv σ := ⟨σ.1⁻¹, by
    filter_upwards [σ.2] with n hσ
    exact Equiv.Perm.inv_eq_iff_eq.mpr hσ.symm⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)

private instance : Countable FinSupportPerm := by
  classical
  have hex : ∀ σ : FinSupportPerm, ∃ N : ℕ, ∀ n ≥ N, σ.1 n = n :=
    fun σ ↦ Filter.eventually_atTop.mp σ.2
  let bound (σ : FinSupportPerm) : ℕ := Nat.find (hex σ)
  have hbound : ∀ (σ : FinSupportPerm) {n : ℕ}, bound σ ≤ n → σ.1 n = n :=
    fun σ {n} hn ↦ Nat.find_spec (hex σ) n hn
  let enc (σ : FinSupportPerm) : List ℕ := List.ofFn fun i : Fin (bound σ) ↦ σ.1 i.1
  refine Function.Injective.countable (f := enc) fun σ₁ σ₂ heq ↦ ?_
  have hlen : bound σ₁ = bound σ₂ := by
    have := congrArg List.length heq
    simpa [enc] using this
  refine Subtype.ext (Equiv.Perm.ext fun n ↦ ?_)
  by_cases hn : n < bound σ₁
  · have hget := congrArg (fun l : List ℕ ↦ l[n]?) heq
    have hn2 : n < bound σ₂ := hlen ▸ hn
    simpa [enc, hn, hn2] using hget
  · have hn1 : bound σ₁ ≤ n := Nat.le_of_not_lt hn
    have hn2 : bound σ₂ ≤ n := hlen ▸ hn1
    exact (hbound σ₁ hn1).trans (hbound σ₂ hn2).symm

private instance : MulAction FinSupportPerm CantorSeqSpace where
  smul σ y := fun k ↦ y (σ.1⁻¹ k)
  one_smul _ := rfl
  mul_smul σ τ y := funext fun k ↦ by
    change y ((σ.1 * τ.1)⁻¹ k) = y (τ.1⁻¹ (σ.1⁻¹ k))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

private instance : ContinuousConstSMul FinSupportPerm CantorSeqSpace :=
  ⟨fun σ ↦ continuous_pi fun k ↦ continuous_apply (σ.1⁻¹ k)⟩

private instance : MulAction.IsTopologicallyTransitive FinSupportPerm CantorSeqSpace := by
  refine ⟨fun {U V} hUo ⟨u, hu⟩ hVo ⟨v, hv⟩ ↦ ?_⟩
  rw [isOpen_pi_iff] at hUo hVo
  obtain ⟨I, wU, hwU, hIU⟩ := hUo u hu
  obtain ⟨J, wV, hwV, hJV⟩ := hVo v hv
  let N : ℕ := max (I.sup id + 1) (J.sup id + 1)
  have hIN : ∀ i ∈ I, i < N := fun i hi ↦
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).trans_le (le_max_left _ _)
  have hJN : ∀ j ∈ J, j < N := fun j hj ↦
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)).trans_le (le_max_right _ _)
  let swapFn (n : ℕ) : ℕ := if n < N then n + N else if n < 2 * N then n - N else n
  have hswap_inv : Function.Involutive swapFn := fun n ↦ by
    dsimp only [swapFn]
    by_cases h1 : n < N
    · have h1' : ¬ n + N < N := by omega
      have h2' : n + N < 2 * N := by omega
      simp [h1, h1', h2']
    · by_cases h2 : n < 2 * N
      · have h1' : n - N < N := by omega
        simp only [h1, h2, ↓reduceIte, h1']; omega
      · simp [h1, h2]
  let σ₀ : Equiv.Perm ℕ := ⟨swapFn, swapFn, hswap_inv, hswap_inv⟩
  let σ : FinSupportPerm := ⟨σ₀, Filter.eventually_atTop.mpr ⟨2 * N, fun n hn ↦ by
    have h1 : ¬ n < N := by omega
    have h2 : ¬ n < 2 * N := by omega
    change swapFn n = n; simp only [swapFn, h1, h2, ↓reduceIte]⟩⟩
  let y : CantorSeqSpace := fun k ↦ if k < N then u k else if k < 2 * N then v (k - N) else u k
  have hyU : y ∈ U := hIU fun i hi ↦ by simpa [y, hIN i hi] using (hwU i hi).2
  have hσyV : σ • y ∈ V := hJV fun j hj ↦ by
    have hjN := hJN j hj
    have hσ_val : σ.1⁻¹ j = j + N := by
      change swapFn j = j + N; simp only [swapFn, hjN, ↓reduceIte]
    have h1 : ¬ j + N < N := by omega
    have h2 : j + N < 2 * N := by omega
    change y (σ.1⁻¹ j) ∈ wV j; rw [hσ_val]; simpa [y, h1, h2] using (hwV j hj).2
  exact ⟨σ, σ • y, ⟨y, hyU, rfl⟩, hσyV⟩

private def splitTail (M : ℕ) : CantorSeqSpace ≃ₜ (Fin M → (ℕ → Bool)) × CantorSeqSpace where
  toFun y := (fun i ↦ y i.1, fun n ↦ y (n + M))
  invFun p n := if h : n < M then p.1 ⟨n, h⟩ else p.2 (n - M)
  left_inv y := funext fun n ↦ by
    dsimp only; split_ifs with h
    · rfl
    · rw [Nat.sub_add_cancel (Nat.le_of_not_lt h)]
  right_inv p := Prod.ext (funext fun i ↦ by simp [i.2])
    (funext fun n ↦ by
      dsimp only
      split_ifs with hn
      · omega
      · exact congrArg p.2 (Nat.add_sub_cancel n M))
  continuous_toFun := Continuous.prodMk (continuous_pi fun i ↦ continuous_apply i.1)
    (continuous_pi fun n ↦ continuous_apply (n + M))
  continuous_invFun := continuous_pi fun n ↦ by
    by_cases hn : n < M
    · simp only [hn, ↓reduceDIte]
      exact (continuous_apply (⟨n, hn⟩ : Fin M) :
        Continuous fun f : Fin M → ℕ → Bool ↦ f ⟨n, hn⟩).comp
        (continuous_fst : Continuous fun p : (Fin M → ℕ → Bool) × CantorSeqSpace ↦ p.1)
    · simp only [hn, ↓reduceDIte]
      exact (continuous_apply (n - M) :
        Continuous fun f : ℕ → ℕ → Bool ↦ f (n - M)).comp
        (continuous_snd : Continuous fun p : (Fin M → ℕ → Bool) × CantorSeqSpace ↦ p.2)

private def shiftPerm (M : ℕ) (σ : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun n := if n < M then n else σ (n - M) + M
  invFun n := if n < M then n else σ⁻¹ (n - M) + M
  left_inv n := by
    dsimp only; split_ifs with h1 h2
    · rfl
    · omega
    · rw [Nat.add_sub_cancel, Equiv.Perm.inv_def, σ.symm_apply_apply]
      exact Nat.sub_add_cancel (Nat.le_of_not_lt h1)
  right_inv n := by
    dsimp only; split_ifs with h1 h2
    · rfl
    · omega
    · rw [Nat.add_sub_cancel, Equiv.Perm.inv_def, σ.apply_symm_apply]
      exact Nat.sub_add_cancel (Nat.le_of_not_lt h1)

private lemma exists_comeagre_const_of_finSupportPerm_invariant
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : CantorSeqSpace → X) (hh_meas : Measurable h)
    {D_tail : Set CantorSeqSpace} (hD : D_tail ∈ residual CantorSeqSpace)
    (hinv : ∀ t ∈ D_tail, ∀ σ : FinSupportPerm, h (σ • t) = h t) :
    ∃ S₁ ∈ residual CantorSeqSpace, ∀ t₁ ∈ S₁, ∀ t₂ ∈ S₁, h t₁ = h t₂ := by
  let actHomeo (σ : FinSupportPerm) : CantorSeqSpace ≃ₜ CantorSeqSpace :=
    { toFun := (σ • ·), invFun := (σ⁻¹ • ·), left_inv := fun t ↦ inv_smul_smul σ t,
      right_inv := fun t ↦ smul_inv_smul σ t, continuous_toFun := continuous_const_smul σ,
      continuous_invFun := continuous_const_smul σ⁻¹ }
  let S₀ : Set CantorSeqSpace := ⋂ σ : FinSupportPerm, (actHomeo σ) ⁻¹' D_tail
  have hS₀_res : S₀ ∈ residual CantorSeqSpace := countable_iInter_mem.mpr fun σ ↦
    tendsto_residual_of_isOpenMap (actHomeo σ).continuous (actHomeo σ).isOpenMap hD
  have hS₀_sub : S₀ ⊆ D_tail := fun t ht ↦ by
    have ht1 := mem_iInter.mp ht (1 : FinSupportPerm)
    simpa [actHomeo] using ht1
  have hS₀_inv : ∀ σ : FinSupportPerm, ∀ t ∈ S₀, σ • t ∈ S₀ := fun σ t ht ↦
    mem_iInter.mpr fun τ ↦ by
      change τ • (σ • t) ∈ D_tail
      rw [← mul_smul]
      exact mem_iInter.mp ht (τ * σ)
  let A (B : Set X) : Set CantorSeqSpace := S₀ ∩ h ⁻¹' B
  have hA_dich : ∀ B ∈ TopologicalSpace.countableBasis X,
      IsMeagre (A B) ∨ A B ∈ residual CantorSeqSpace := fun B hB ↦ by
    have hB_meas : MeasurableSet B :=
      (TopologicalSpace.isOpen_of_mem_countableBasis hB).measurableSet
    have hA_baire : BaireMeasurableSet (A B) :=
      (BaireMeasurableSet.of_mem_residual hS₀_res).inter
        (hB_meas.preimage hh_meas).baireMeasurableSet
    have hA_inv : Quotient.mk (MulAction.orbitRel FinSupportPerm CantorSeqSpace) ⁻¹'
        (Quotient.mk (MulAction.orbitRel FinSupportPerm CantorSeqSpace) '' A B) = A B := by
      ext t₂; constructor
      · rintro ⟨t₁, ⟨ht₁S₀, ht₁B⟩, ht₁₂⟩
        obtain ⟨σ, hσ⟩ := Quotient.exact ht₁₂
        rw [show t₂ = σ⁻¹ • t₁ by rw [← hσ, inv_smul_smul]]
        refine ⟨hS₀_inv σ⁻¹ t₁ ht₁S₀, ?_⟩
        change h (σ⁻¹ • t₁) ∈ B
        rwa [hinv t₁ (hS₀_sub ht₁S₀) σ⁻¹]
      · exact fun ht₂ ↦ Set.subset_preimage_image _ _ ht₂
    exact MulAction.isMeagre_or_mem_residual_of_orbitRel_invariant hA_baire hA_inv
  classical
  let choiceSet (B : Set X) : Set CantorSeqSpace :=
    if A B ∈ residual CantorSeqSpace then A B else (A B)ᶜ
  have hchoice_res : ∀ B ∈ TopologicalSpace.countableBasis X,
      choiceSet B ∈ residual CantorSeqSpace := fun B hB ↦ by
    dsimp only [choiceSet]; split_ifs with hres
    · exact hres
    · exact (hA_dich B hB).resolve_right hres
  let S₁ : Set CantorSeqSpace := S₀ ∩ ⋂ B ∈ TopologicalSpace.countableBasis X, choiceSet B
  have hS₁_res : S₁ ∈ residual CantorSeqSpace :=
    Filter.inter_mem hS₀_res
      ((countable_bInter_mem (TopologicalSpace.countable_countableBasis X)).mpr hchoice_res)
  refine ⟨S₁, hS₁_res, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  by_contra hne
  obtain ⟨B, hB_mem, ht₁B, hB_sub⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open
    hne isClosed_singleton.isOpen_compl
  have ht₁_ch : t₁ ∈ choiceSet B := mem_iInter₂.mp ht₁.2 B hB_mem
  have ht₂_ch : t₂ ∈ choiceSet B := mem_iInter₂.mp ht₂.2 B hB_mem
  dsimp only [choiceSet] at ht₁_ch ht₂_ch
  split_ifs at ht₁_ch ht₂_ch with hres
  · exact hB_sub ht₂_ch.2 rfl
  · exact ht₁_ch ⟨ht₁.1, ht₁B⟩

private lemma exists_comeagre_shift_invariant_in_box
    {X : Type*}
    (f h_fn : CantorSeqSpace → X)
    {M : ℕ} {U : Set PermNat} {V : Set CantorSeqSpace}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_inv : ∀ σ : Equiv.Perm ℕ, (∀ i < M, σ i = i) → ∀ π, permNatLeftMul σ π ∈ U ↔ π ∈ U)
    (hV_inv : ∀ σ : Equiv.Perm ℕ, (∀ i < M, σ i = i) → ∀ y, permActHomeo σ y ∈ V ↔ y ∈ V)
    {A₀ : Set (PermNat × CantorSeqSpace)}
    (hA₀_res : (U ×ˢ V)ᶜ ∪ A₀ ∈ residual (PermNat × CantorSeqSpace))
    (hA₀_eq : ∀ π y, (π, y) ∈ A₀ → f (permNatAct π y) = h_fn y) :
    ∃ D_good : Set CantorSeqSpace, (Vᶜ ∪ D_good) ∈ residual CantorSeqSpace ∧
      ∀ y ∈ D_good, ∀ σ : FinSupportPerm, (∀ i < M, σ.1 i = i) →
        h_fn (permActHomeo σ.1 y) = h_fn y := by
  have : PolishSpace PermNat := polishSpace_permNat
  let D : Set CantorSeqSpace := { y ∈ V | ∀ᵇ π : PermNat, π ∈ U → (π, y) ∈ A₀ }
  have hVD_res : Vᶜ ∪ D ∈ residual CantorSeqSpace := by
    filter_upwards [TauCeti.eventually_eventually_right_of_mem_residual hA₀_res] with y hy
    by_cases hyV : y ∈ V
    · refine Or.inr ⟨hyV, ?_⟩
      filter_upwards [hy] with π hπ hπU
      exact hπ.resolve_left (fun hnot ↦ hnot ⟨hπU, hyV⟩)
    · exact Or.inl hyV
  let FixM := { σ : FinSupportPerm // ∀ i < M, σ.1 i = i }
  let D_good : Set CantorSeqSpace := D ∩ ⋂ σ : FixM, permActHomeo σ.1.1 ⁻¹' D
  have hVD_good_res : Vᶜ ∪ D_good ∈ residual CantorSeqSpace := by
    have hinter : ⋂ σ : FixM, (Vᶜ ∪ permActHomeo σ.1.1 ⁻¹' D) ∈ residual CantorSeqSpace :=
      countable_iInter_mem.mpr fun σ ↦ by
        filter_upwards [tendsto_residual_of_isOpenMap (permActHomeo σ.1.1).continuous
          (permActHomeo σ.1.1).isOpenMap hVD_res] with y hy
        exact hy.imp (fun hyV hyV' ↦ hyV ((hV_inv σ.1.1 σ.2 y).mpr hyV')) id
    filter_upwards [hVD_res, hinter] with y hy1 hy2
    by_cases hyV : y ∈ V
    · exact Or.inr ⟨hy1.resolve_left (by simp [hyV]), mem_iInter.mpr fun σ ↦
        (mem_iInter.mp hy2 σ).resolve_left (by simp [hyV])⟩
    · exact Or.inl hyV
  refine ⟨D_good, hVD_good_res, fun y hy σ hσM ↦ ?_⟩
  have hyD : y ∈ D := hy.1
  have hσyD : permActHomeo σ.1 y ∈ D := mem_iInter.mp hy.2 ⟨σ, hσM⟩
  have hσinvM : ∀ i < M, σ.1⁻¹ i = i := fun i hi ↦
    Equiv.Perm.inv_eq_iff_eq.mpr (hσM i hi).symm
  have h_res1 : Uᶜ ∪ {π : PermNat | (π, y) ∈ A₀} ∈ residual PermNat := by
    filter_upwards [hyD.2] with π hπ
    exact by_cases (fun hπU ↦ Or.inr (hπ hπU)) Or.inl
  have h_res2_base : Uᶜ ∪ {π' : PermNat | (π', permActHomeo σ.1 y) ∈ A₀} ∈ residual PermNat := by
    filter_upwards [hσyD.2] with π' hπ'
    exact by_cases (fun hπU ↦ Or.inr (hπ' hπU)) Or.inl
  have h_res2 : Uᶜ ∪ {π : PermNat | (permNatLeftMul σ.1⁻¹ π, permActHomeo σ.1 y) ∈ A₀} ∈
      residual PermNat := by
    filter_upwards [tendsto_residual_of_isOpenMap (permNatLeftMulHomeo σ.1⁻¹).continuous
      (permNatLeftMulHomeo σ.1⁻¹).isOpenMap h_res2_base] with π hπ
    change permNatLeftMul σ.1⁻¹ π ∉ U ∨ (permNatLeftMul σ.1⁻¹ π, permActHomeo σ.1 y) ∈ A₀ at hπ
    rcases hπ with hnotU | hmem
    · exact Or.inl fun hπU ↦ hnotU ((hU_inv σ.1⁻¹ hσinvM π).mpr hπU)
    · exact Or.inr hmem
  obtain ⟨π, hπU, h1, h2⟩ :=
    (dense_of_mem_residual (Filter.inter_mem h_res1 h_res2)).inter_open_nonempty U hU_open hU_ne
  have hcancel : permNatAct (permNatLeftMul σ.1⁻¹ π) (permActHomeo σ.1 y) = permNatAct π y := by
    ext k j; simp [permNatAct, permNatLeftMul, permActHomeo]
  have eq1 := hA₀_eq π y (h1.resolve_left (by simp [hπU]))
  have eq2 := hA₀_eq (permNatLeftMul σ.1⁻¹ π) (permActHomeo σ.1 y) (h2.resolve_left (by simp [hπU]))
  rw [hcancel] at eq2
  exact eq2.symm.trans eq1

/-- **Friedman–Stanley No-Reduction Theorem**: the Borel jump `(⊥ : Setoid (ℕ → Bool))⁺`
is never Borel reducible to any countable Borel equivalence relation on a standard Borel space. -/
theorem not_borelReducible_borelJump_bot_of_isCountableBorel {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsCountableBorel) :
    ¬ (borelJump (⊥ : Setoid (ℕ → Bool))).BorelReducible E := by
  intro hred
  obtain ⟨f, hf_meas, hf_rel⟩ := Setoid.borelReducible_iff.mp hred
  obtain ⟨g, _, hg_meas, hg_rel⟩ := hE.exists_measurable_generators_id
  have : PolishSpace PermNat := polishSpace_permNat
  have : BorelSpace (PermNat × CantorSeqSpace) := Prod.borelSpace
  have : Nonempty PermNat := ⟨⟨(id, id), rfl, rfl⟩⟩
  let := upgradeStandardBorel X
  have : BorelSpace X := ⟨eq_borel_upgradeStandardBorel X⟩
  let A : ℕ → Set (PermNat × CantorSeqSpace) :=
    fun n ↦ { p | f (permNatAct p.1 p.2) = g n (f p.2) }
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    measurableSet_eq_fun (hf_meas.comp continuous_permNatAct.measurable)
      ((hg_meas n).comp (hf_meas.comp measurable_snd))
  have hA_univ : (⋃ n : ℕ, A n) = Set.univ := by
    ext ⟨π, y⟩
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, A]
    have hjump : borelJump (⊥ : Setoid (ℕ → Bool)) y (permNatAct π y) := by
      refine borelJump_iff.mpr ⟨fun i ↦ ⟨π.1.2 i, ?_⟩, fun j ↦ ⟨π.1.1 j, rfl⟩⟩
      exact congrArg y (congrFun π.2.1 i).symm
    obtain ⟨n, hn⟩ := (hg_rel (f y) (f (permNatAct π y))).mp
      ((hf_rel y (permNatAct π y)).mp hjump)
    exact ⟨n, hn.symm⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ¬ IsMeagre (A n₀) := by
    by_contra h_all; push Not at h_all
    exact not_isMeagre_of_isOpen_nonempty isOpen_univ Set.univ_nonempty
      (hA_univ ▸ isMeagre_iUnion h_all)
  obtain ⟨O, hO_open, hAO⟩ := (hA_meas n₀).baireMeasurableSet.residualEq_isOpen
  have hO_ne : O.Nonempty := by
    by_contra hO_emp; rw [not_nonempty_iff_eq_empty] at hO_emp; subst hO_emp
    exact hn₀ (mem_of_superset hAO.mem_iff fun p hp hpA ↦ hp.1 hpA)
  obtain ⟨⟨π₀, y₀⟩, hO_mem⟩ := hO_ne
  rw [isOpen_prod_iff] at hO_open
  obtain ⟨U₀, V₀, hU₀_open, hV₀_open, hπ₀U₀, hy₀V₀, hUV_sub⟩ := hO_open π₀ y₀ hO_mem
  obtain ⟨U_amb, hU_amb_open, rfl⟩ := isOpen_induced_iff.mp hU₀_open
  rw [isOpen_prod_iff] at hU_amb_open
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hπ₁, hπ₂, hU₁₂_sub⟩ := hU_amb_open π₀.1.1 π₀.1.2 hπ₀U₀
  rw [isOpen_pi_iff] at hU₁_open hU₂_open hV₀_open
  obtain ⟨I₁, w₁, hw₁, hI₁⟩ := hU₁_open π₀.1.1 hπ₁
  obtain ⟨I₂, w₂, hw₂, hI₂⟩ := hU₂_open π₀.1.2 hπ₂
  obtain ⟨J, wV, hwV, hJV⟩ := hV₀_open y₀ hy₀V₀
  let k : ℕ := max (I₁.sup id + 1) (I₂.sup id + 1)
  let m : ℕ := J.sup id + 1
  let U : Set PermNat := { π : PermNat | ∀ i < k, π.1.1 i = π₀.1.1 i ∧ π.1.2 i = π₀.1.2 i }
  let W' : ℕ → Set (ℕ → Bool) := fun j ↦ if j ∈ J then wV j else Set.univ
  let V : Set CantorSeqSpace := { y : CantorSeqSpace | ∀ j < m, y j ∈ W' j }
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin k,
        ({π : PermNat | π.1.1 i.1 = π₀.1.1 i.1} ∩
          {π : PermNat | π.1.2 i.1 = π₀.1.2 i.1}) := by ext π; simp [U, Fin.forall_iff]
    rw [heq]; refine isOpen_iInter_of_finite fun i ↦ ?_
    exact ((isOpen_discrete {π₀.1.1 i.1}).preimage
        ((continuous_apply i.1 : Continuous fun f : ℕ → ℕ ↦ f i.1).comp
          (continuous_fst.comp continuous_subtype_val))).inter
      ((isOpen_discrete {π₀.1.2 i.1}).preimage
        ((continuous_apply i.1 : Continuous fun f : ℕ → ℕ ↦ f i.1).comp
          (continuous_snd.comp continuous_subtype_val)))
  have hW'_open : ∀ j : ℕ, IsOpen (W' j) ∧ y₀ j ∈ W' j := fun j ↦ by
    dsimp only [W']; split_ifs with hj
    · exact hwV j hj
    · exact ⟨isOpen_univ, mem_univ _⟩
  have hV_open : IsOpen V := by
    have heq : V = ⋂ j : Fin m, {y : CantorSeqSpace | y j.1 ∈ W' j.1} := by
      ext y; simp [V, Fin.forall_iff]
    rw [heq]; exact isOpen_iInter_of_finite fun j ↦ (hW'_open j.1).1.preimage (continuous_apply j.1)
  have hU_sub : U ⊆ Subtype.val ⁻¹' U_amb := fun π hπ ↦
    hU₁₂_sub ⟨hI₁ fun i hi ↦ by
      rw [(hπ i ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).trans_le
        (le_max_left _ _))).1]; exact (hw₁ i hi).2,
      hI₂ fun i hi ↦ by
        rw [(hπ i ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).trans_le
          (le_max_right _ _))).2]; exact (hw₂ i hi).2⟩
  have hV_sub : V ⊆ V₀ := fun y hy ↦ hJV fun j hj ↦ by
    have hj' : j ∈ J := Finset.mem_coe.mp hj
    have hyj : y j ∈ if j ∈ J then wV j else Set.univ :=
      hy j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj'))
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd hj' h] at hyj
  let M : ℕ := max k (max m (max ((Finset.range k).sup π₀.1.1 + 1)
    ((Finset.range k).sup π₀.1.2 + 1)))
  have hkM : k ≤ M := le_max_left _ _
  have hmM : m ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hπ₁M : ∀ i < k, π₀.1.1 i < M := fun i hi ↦
    (Nat.lt_succ_of_le (Finset.le_sup (f := π₀.1.1) (Finset.mem_range.mpr hi))).trans_le
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hU_inv : ∀ σ : Equiv.Perm ℕ, (∀ i < M, σ i = i) →
      ∀ π : PermNat, permNatLeftMul σ π ∈ U ↔ π ∈ U := fun σ hσM π ↦ by
    have hσinvM : ∀ i < M, σ⁻¹ i = i := fun i hi ↦
      Equiv.Perm.inv_eq_iff_eq.mpr (hσM i hi).symm
    refine forall₂_congr fun i hik ↦ ?_
    dsimp only [permNatLeftMul]
    rw [hσinvM i (hik.trans_le hkM)]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
    · have h1' := congrArg (fun k ↦ σ⁻¹ k) h1
      rw [Equiv.Perm.inv_def, σ.symm_apply_apply, ← Equiv.Perm.inv_def,
        hσinvM _ (hπ₁M i hik)] at h1'
      exact h1'
    · rw [h1, hσM _ (hπ₁M i hik)]
  have hV_inv : ∀ σ : Equiv.Perm ℕ, (∀ i < M, σ i = i) →
      ∀ y : CantorSeqSpace, permActHomeo σ y ∈ V ↔ y ∈ V := fun σ hσM y ↦
    forall₂_congr fun j hjm ↦ by
      change y (σ j) ∈ W' j ↔ y j ∈ W' j
      rw [hσM j (hjm.trans_le hmM)]
  have hA_res : (U ×ˢ V)ᶜ ∪ A n₀ ∈ residual (PermNat × CantorSeqSpace) := by
    refine mem_of_superset hAO.symm.mem_iff fun p hp ↦ ?_
    by_cases hpO : p ∈ O
    · exact Or.inr (hp.mp hpO)
    · exact Or.inl fun hpUV ↦ hpO (hUV_sub ⟨hU_sub hpUV.1, hV_sub hpUV.2⟩)
  let h_fn : CantorSeqSpace → X := fun y ↦ g n₀ (f y)
  obtain ⟨D_good, hD_good_res, hD_good_inv⟩ :=
    exists_comeagre_shift_invariant_in_box f h_fn hU_open ⟨π₀, fun _ _ ↦ ⟨rfl, rfl⟩⟩
      hU_inv hV_inv hA_res (fun _ _ hmem ↦ hmem)
  let V_head : Set (Fin M → (ℕ → Bool)) :=
    { head | ∀ (j : ℕ) (hj : j < m), head ⟨j, hj.trans_le hmM⟩ ∈ W' j }
  have hV_head_open : IsOpen V_head := by
    have heq : V_head = ⋂ j : Fin m,
        { head : Fin M → (ℕ → Bool) | head ⟨j.1, j.2.trans_le hmM⟩ ∈ W' j.1 } := by
      ext head; simp [V_head, Fin.forall_iff]
    rw [heq]; exact isOpen_iInter_of_finite fun j ↦
      (hW'_open j.1).1.preimage (continuous_apply (⟨j.1, j.2.trans_le hmM⟩ : Fin M) :
        Continuous fun head : Fin M → ℕ → Bool ↦ head ⟨j.1, j.2.trans_le hmM⟩)
  have hsplit_res : (V_head ×ˢ Set.univ)ᶜ ∪ (splitTail M) '' D_good ∈
      residual ((Fin M → (ℕ → Bool)) × CantorSeqSpace) := by
    filter_upwards [tendsto_residual_of_isOpenMap (splitTail M).symm.continuous
      (splitTail M).symm.isOpenMap hD_good_res] with p hp
    rcases hp with hpV | hpD
    · exact Or.inl fun ⟨hpH, _⟩ ↦ hpV fun j hj ↦ by
        simpa [splitTail, hj.trans_le hmM] using hpH j hj
    · exact Or.inr ⟨(splitTail M).symm p, hpD, (splitTail M).apply_symm_apply p⟩
  obtain ⟨v_head, hv_head, hv_tail⟩ := (dense_of_mem_residual
    (TauCeti.eventually_eventually_left_of_mem_residual hsplit_res)).inter_open_nonempty
      V_head hV_head_open ⟨(splitTail M y₀).1, fun j _ ↦ (hW'_open j).2⟩
  let joinFn : CantorSeqSpace → CantorSeqSpace := fun t ↦ (splitTail M).symm (v_head, t)
  let D_tail : Set CantorSeqSpace := { t | joinFn t ∈ D_good }
  have hD_tail_res : D_tail ∈ residual CantorSeqSpace := by
    filter_upwards [hv_tail] with t ht
    rcases ht with hnot | ⟨y, hyD, hy_eq⟩
    · exact False.elim (hnot ⟨hv_head, mem_univ _⟩)
    · have hy_join : y = joinFn t := by simpa [joinFn] using congrArg (splitTail M).symm hy_eq
      change joinFn t ∈ D_good
      rwa [← hy_join]
  let φ : CantorSeqSpace → X := fun t ↦ h_fn (joinFn t)
  have hφ_meas : Measurable φ := (hg_meas n₀).comp (hf_meas.comp
    ((splitTail M).symm.continuous.measurable.comp (measurable_const.prodMk measurable_id)))
  have hφ_inv : ∀ t ∈ D_tail, ∀ σ : FinSupportPerm, φ (σ • t) = φ t := fun t ht σ ↦ by
    let σ'₀ : Equiv.Perm ℕ := shiftPerm M σ.1⁻¹
    have hσ'₀_fin : ∀ᶠ n in Filter.atTop, σ'₀ n = n := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (σ⁻¹).2
      refine Filter.eventually_atTop.mpr ⟨M + N, fun n hn ↦ ?_⟩
      have h1 : ¬ n < M := by omega
      have hinv_eq : σ.1⁻¹ (n - M) = n - M := hN (n - M) (by omega)
      change (if n < M then n else σ.1⁻¹ (n - M) + M) = n
      simp only [h1, ↓reduceIte, hinv_eq]; omega
    let σ' : FinSupportPerm := ⟨σ'₀, hσ'₀_fin⟩
    have hσ'_fix : ∀ i < M, σ'.1 i = i := fun i hi ↦ by
      change (if i < M then i else σ.1⁻¹ (i - M) + M) = i; simp [hi]
    have hjoin_apply : ∀ (u : CantorSeqSpace) (n : ℕ),
        joinFn u n = if h : n < M then v_head ⟨n, h⟩ else u (n - M) := fun _ _ ↦ rfl
    have hact_eq : permActHomeo σ'.1 (joinFn t) = joinFn (σ • t) := by
      funext n
      change joinFn t (σ'₀ n) = joinFn (σ • t) n
      rw [hjoin_apply, hjoin_apply]
      by_cases hn : n < M
      · have hσn : σ'₀ n = n := by
          change (if n < M then n else σ.1⁻¹ (n - M) + M) = n; simp [hn]
        simp only [hσn, hn, ↓reduceDIte]
      · have hσn : σ'₀ n = σ.1⁻¹ (n - M) + M := by
          change (if n < M then n else σ.1⁻¹ (n - M) + M) = _; simp [hn]
        have hnot : ¬ σ.1⁻¹ (n - M) + M < M := by omega
        simp only [hσn, hnot, hn, ↓reduceDIte, Nat.add_sub_cancel]; rfl
    have h_eq := hD_good_inv (joinFn t) ht σ' hσ'_fix
    rwa [hact_eq] at h_eq
  obtain ⟨S₁, hS₁_res, hS₁_const⟩ :=
    exists_comeagre_const_of_finSupportPerm_invariant φ hφ_meas hD_tail_res hφ_inv
  obtain ⟨t₁, ht₁S₁⟩ := (dense_of_mem_residual hS₁_res).nonempty
  let C : Set (ℕ → Bool) := Set.range v_head ∪ Set.range t₁
  have hpre_meagre : IsMeagre ((fun t : CantorSeqSpace ↦ t 0) ⁻¹' C) :=
    ((Set.countable_range v_head).union (Set.countable_range t₁)).isMeagre.preimage_of_isOpenMap
      (continuous_apply 0) (isOpenMap_eval 0)
  obtain ⟨t₂, ht₂S₁, ht₂_avoid⟩ :=
    (dense_of_mem_residual (Filter.inter_mem hS₁_res (hpre_meagre : {t | t 0 ∉ C} ∈ _))).nonempty
  have h1 : E (f (joinFn t₁)) (φ t₁) := (hg_rel _ _).mpr ⟨n₀, rfl⟩
  have h2 : E (f (joinFn t₂)) (φ t₂) := (hg_rel _ _).mpr ⟨n₀, rfl⟩
  rw [hS₁_const t₁ ht₁S₁ t₂ ht₂S₁] at h1
  have hE₁₂ : E (f (joinFn t₁)) (f (joinFn t₂)) := E.trans h1 (E.symm h2)
  obtain ⟨i, hi⟩ := (borelJump_iff.mp ((hf_rel (joinFn t₁) (joinFn t₂)).mpr hE₁₂)).2 M
  rw [show joinFn t₂ M = t₂ 0 by simp [joinFn, splitTail]] at hi
  refine ht₂_avoid (hi ▸ ?_)
  by_cases hiM : i < M
  · exact Or.inl ⟨⟨i, hiM⟩, by simp [joinFn, splitTail, hiM]⟩
  · exact Or.inr ⟨i - M, by simp [joinFn, splitTail, hiM]⟩

/-- **Friedman–Stanley Borel Jump Strict Increase Theorem**: for every countable Borel equivalence
relation `E` on a standard Borel space with at least two equivalence classes, `E` is strictly Borel
reducible to its Friedman–Stanley Borel jump `borelJump E` (`E <_B E⁺`). -/
theorem friedmanStanley_borelJump_strictIncrease {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsCountableBorel) (h2 : ∃ x y : X, ¬ E x y) :
    E.BorelStrictlyReducible (borelJump E) := by
  refine Setoid.borelStrictlyReducible_iff.mpr ⟨borelReducible_borelJump E, fun hred ↦ ?_⟩
  by_cases hcnt : Countable (Quotient E)
  · exact (cardinal_lt_borelJump_of_countable E h2).not_ge hred.mk_quotient_le
  · have hbotE : (⊥ : Setoid (ℕ → Bool)).BorelReducible E :=
      (Setoid.borelReducible_bot_iff_not_countable_quotient E hE.measurableSet_graph).mpr hcnt
    exact not_borelReducible_borelJump_bot_of_isCountableBorel hE
      ((borelJump_mono hbotE).trans hred)

/-- `TauCeti.eZero` is strictly Borel reducible to the Borel jump of equality on Cantor space. -/
theorem strictBorelReducible_eZero_borelJump_bot :
    TauCeti.eZero.BorelStrictlyReducible (borelJump (⊥ : Setoid (ℕ → Bool))) :=
  Setoid.borelStrictlyReducible_iff.mpr
    ⟨borelReducible_eZero_borelJump_bot,
     not_borelReducible_borelJump_bot_of_isCountableBorel TauCeti.instIsCountableBorelEZero⟩

/-- Equality on Cantor space is strictly Borel reducible to its Friedman–Stanley Borel jump. -/
theorem strictBorelReducible_bot_borelJump_bot :
    (⊥ : Setoid (ℕ → Bool)).BorelStrictlyReducible (borelJump (⊥ : Setoid (ℕ → Bool))) :=
  Setoid.borelStrictlyReducible_bot_eZero.trans strictBorelReducible_eZero_borelJump_bot

/-- The Friedman–Stanley Borel jump `(⊥ : Setoid (ℕ → Bool))⁺` is not smooth. -/
theorem not_isSmooth_borelJump_bot :
    ¬ (borelJump (⊥ : Setoid (ℕ → Bool))).IsSmooth :=
  TauCeti.not_isSmooth_of_borelReducible_eZero borelReducible_eZero_borelJump_bot

end FriedmanStanley

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

-- Non-vacuity witness for `Setoid.BorelStrictlyReducible`: equality on `Bool` is strictly Borel
-- reducible to equality on `ℤ`.
example : (⊥ : Setoid Bool).BorelStrictlyReducible (⊥ : Setoid ℤ) := by
  refine Setoid.borelStrictlyReducible_iff.mpr
    ⟨Setoid.borelReducible_iff.mpr ⟨fun b ↦ if b then (1 : ℤ) else 0,
      measurable_of_countable _, fun b₁ b₂ ↦ ?_⟩, fun hred ↦ ?_⟩
  · cases b₁ <;> cases b₂ <;> simp
  · have hinf : Infinite (Quotient (⊥ : Setoid ℤ)) :=
      Infinite.of_injective (Quotient.mk (⊥ : Setoid ℤ)) fun a b h ↦ Quotient.exact h
    have hfin : Finite (Quotient (⊥ : Setoid Bool)) :=
      Finite.of_surjective (Quotient.mk (⊥ : Setoid Bool)) Quotient.mk_surjective
    exact ((Cardinal.lt_aleph0_of_finite _).trans_le (Cardinal.aleph0_le_mk _)).not_ge
      hred.mk_quotient_le

-- Non-vacuity witnesses for `HasBorelTransversal`, `HasBorelSelector`, and `HasBaireTransversal`
-- on indiscrete relations (`⊤`) and on non-degenerate `≥ 2`-class relations (`⊥` on Cantor space).
example :
    HasBorelTransversal (⊤ : Setoid ℤ) ∧
      HasBorelSelector (⊤ : Setoid ℤ) ∧
      HasBaireTransversal (⊤ : Setoid ℝ) ∧
      HasBorelTransversal (⊥ : Setoid (ℕ → Bool)) ∧
      HasBorelSelector (⊥ : Setoid (ℕ → Bool)) ∧
      HasBaireTransversal (⊥ : Setoid (ℕ → Bool)) :=
  ⟨hasBorelTransversal_top, hasBorelSelector_top, hasBaireTransversal_top ℝ,
   hasBorelTransversal_bot (ℕ → Bool), hasBorelSelector_bot (ℕ → Bool),
   hasBaireTransversal_bot (ℕ → Bool)⟩

-- Non-vacuity witnesses for `borelJump` on `Bool`: separating distinct and equivalent pairs,
-- plus strict increase on `(⊥ : Setoid Bool)`.
example :
    borelJump (⊥ : Setoid Bool) (fun n ↦ decide (n = 0)) (fun n ↦ decide (n ≠ 0)) ∧
      ¬ borelJump (⊥ : Setoid Bool) (fun _ ↦ false) (fun n ↦ decide (n = 0)) ∧
      (⊥ : Setoid Bool).BorelStrictlyReducible (borelJump (⊥ : Setoid Bool)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [borelJump_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hi : i = 0
      · exact ⟨1, by simp [hi]⟩
      · exact ⟨0, by simp [hi]⟩
    · by_cases hj : j = 0
      · exact ⟨1, by simp [hj]⟩
      · exact ⟨0, by simp [hj]⟩
  · intro h
    obtain ⟨j, hj⟩ := (borelJump_iff.mp h).2 0
    simp at hj
  · exact friedmanStanley_borelJump_strictIncrease_of_isSmooth
      (Setoid.isSmooth_bot_iff.mpr inferInstance) ⟨false, true, Bool.false_ne_true⟩

end NonVacuityWitnesses

end PaperLib.SetTheory.BorelEquivalence
