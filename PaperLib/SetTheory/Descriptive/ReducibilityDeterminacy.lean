module

public import PaperLib.SetTheory.Descriptive.Defs
public import PaperLib.SetTheory.Descriptive.GlimmEffros
public import PaperLib.SetTheory.Descriptive.PolishGroupBaire
public import PaperLib.SetTheory.Descriptive.PrunedTreeDeterminacy
public import TauCeti.SetTheory.Descriptive.BorelReducibility
public import TauCeti.SetTheory.Descriptive.EZero

import PaperLib.Topology.Baire.TransfiniteBorel
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.SetTheory.Descriptive.ClosedEquivalence
import TauCeti.Topology.Baire.Perfect
import TauCeti.Topology.Instances.CantorSpace
import TauCeti.Topology.MetricSpace.Polish.Pi
import TauCeti.Topology.Perfect

/-!
# Borel Reducibility, Tail Equivalence $E_0$, and the Glimm–Effros Dichotomy

Formalization of Borel reducibility on binary relations, the canonical nonsmooth hyperfinite
equivalence relation $E_0$ on Cantor space `ℕ → Bool`, generic ergodicity of $E_0$, and
unconditional Glimm–Effros dichotomies under standard Lean axioms:
1. **Binary-relation Borel reducibility API**: `Descriptive.eZero`, `Descriptive.BorelReducible`,
   `Descriptive.BorelBireducible`, `Descriptive.StrictBorelReducible` with `_def` /
   `@[simp, grind =]` `_iff` lemmas, preorder/equivalence lemmas, and bridges to
   `Setoid.BorelReducible` / `Setoid.BorelBireducible`.
2. **Properties of $E_0$ and strict reducibility $\mathrm{id}_{2^{\mathbb{N}}} <_B E_0$**:
   $E_0$ is $F_\sigma$ (`Descriptive.isBorelSigma_two_eZero`, countable union of closed relations
   `Descriptive.exists_isClosed_iUnion_eq_eZero`), Borel, countable, hyperfinite, generically
   ergodic (`Descriptive.genericErgodicity_eZero`), receives a continuous injective reduction from
   equality on `ℕ → Bool`, is nonsmooth (`¬ TauCeti.eZero.IsSmooth`,
   `¬ Descriptive.BorelReducible Descriptive.eZero Eq`), and satisfies
   `Descriptive.strictBorelReducible_eq_eZero`.
3. **Unconditional Glimm–Effros Dichotomies & Sharpness Witnesses**:
   mutual exclusivity (`Setoid.not_isSmooth_and_exists_isEmbedding_eZero`,
   `Setoid.not_isSmooth_and_borelReducible_eZero`), continuous countable group action and
   countable-Borel dichotomies, unconditional base cases (`Setoid.isSmooth_of_isClosed`,
   `TauCeti.eZero`), and sharp hypothesis-necessity witnesses (`Descriptive.bernsteinEquiv`,
   `Descriptive.eZeroInvariantBernstein`).
-/

public section

open Cardinal Filter Function MeasureTheory Set TopologicalSpace Topology

namespace Descriptive

section BorelReducibilityRelations

/-- Eventual equality `E₀` on Cantor space `ℕ → Bool`, as a binary relation. -/
@[expose]
def eZero (x y : ℕ → Bool) : Prop :=
  TauCeti.eZero x y

/-- Definitional unfolding of `Descriptive.eZero`. -/
lemma eZero_def : eZero = fun x y ↦ TauCeti.eZero x y :=
  rfl

/-- Characterization of `Descriptive.eZero` via eventual coordinate agreement. -/
@[simp, grind =]
lemma eZero_iff {x y : ℕ → Bool} : eZero x y ↔ ∃ N : ℕ, ∀ n, N ≤ n → x n = y n :=
  TauCeti.eZero_iff.trans eventually_atTop

/-- Characterization of `Descriptive.eZero` using `n ≥ N`. -/
lemma eZero_iff_ge {x y : ℕ → Bool} : eZero x y ↔ ∃ N : ℕ, ∀ n ≥ N, x n = y n :=
  eZero_iff

/-- Equivalence between `Descriptive.eZero` and `TauCeti.eZero`. -/
lemma eZero_iff_tauCeti {x y : ℕ → Bool} : eZero x y ↔ TauCeti.eZero x y :=
  Iff.rfl

/-- A binary relation `E : X → X → Prop` is **Borel reducible** to `F : Y → Y → Prop` if there
exists a Borel-measurable map `f : X → Y` reducing `E` to `F`. -/
@[expose]
def BorelReducible {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂)

/-- Definitional unfolding of `Descriptive.BorelReducible`. -/
lemma borelReducible_def {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) :
    BorelReducible E F =
      ∃ f : X → Y, Measurable f ∧ ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂) :=
  rfl

/-- Characterization of `Descriptive.BorelReducible`. -/
@[simp, grind =]
lemma borelReducible_iff {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : X → X → Prop} {F : Y → Y → Prop} :
    BorelReducible E F ↔
      ∃ f : X → Y, Measurable f ∧ ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂) :=
  Iff.rfl

/-- `Descriptive.BorelReducible` is reflexive. -/
@[refl]
theorem borelReducible_refl {X : Type*} [MeasurableSpace X] (E : X → X → Prop) :
    BorelReducible E E :=
  ⟨id, measurable_id, fun _ _ ↦ Iff.rfl⟩

/-- Reflexivity shorthand for `Descriptive.BorelReducible`. -/
theorem BorelReducible.rfl {X : Type*} [MeasurableSpace X] {E : X → X → Prop} :
    BorelReducible E E :=
  borelReducible_refl E

/-- `Descriptive.BorelReducible` is transitive. -/
@[trans]
theorem BorelReducible.trans {X : Type*} {Y : Type*} {Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {E : X → X → Prop} {F : Y → Y → Prop} {G : Z → Z → Prop}
    (hEF : BorelReducible E F) (hFG : BorelReducible F G) :
    BorelReducible E G := by
  obtain ⟨f, hf, hfE⟩ := hEF
  obtain ⟨g, hg, hgF⟩ := hFG
  exact ⟨g ∘ f, hg.comp hf, fun x₁ x₂ ↦ (hfE x₁ x₂).trans (hgF (f x₁) (f x₂))⟩

/-- Bridge between `Setoid.BorelReducible` and `Descriptive.BorelReducible`. -/
theorem setoid_borelReducible_iff {X : Type*} {Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (E : Setoid X) (F : Setoid Y) :
    E.BorelReducible F ↔ BorelReducible E F :=
  Setoid.borelReducible_iff.trans borelReducible_iff.symm

/-- Bridge between equality relations `Eq` and discrete setoids `⊥` under Borel reducibility. -/
theorem borelReducible_eq_iff_bot {X : Type*} {Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] :
    BorelReducible (Eq : X → X → Prop) (Eq : Y → Y → Prop) ↔
      (⊥ : Setoid X).BorelReducible (⊥ : Setoid Y) := by
  rw [borelReducible_iff, Setoid.borelReducible_iff]
  rfl

/-- Two binary relations `E` and `F` are **Borel bireducible** if each is Borel reducible to the
other. -/
@[expose]
def BorelBireducible {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  BorelReducible E F ∧ BorelReducible F E

/-- Definitional unfolding of `Descriptive.BorelBireducible`. -/
lemma borelBireducible_def {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) :
    BorelBireducible E F = (BorelReducible E F ∧ BorelReducible F E) :=
  rfl

/-- Characterization of `Descriptive.BorelBireducible`. -/
@[simp, grind =]
lemma borelBireducible_iff {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : X → X → Prop} {F : Y → Y → Prop} :
    BorelBireducible E F ↔ BorelReducible E F ∧ BorelReducible F E :=
  Iff.rfl

/-- `Descriptive.BorelBireducible` is reflexive. -/
@[refl]
theorem borelBireducible_refl {X : Type*} [MeasurableSpace X] (E : X → X → Prop) :
    BorelBireducible E E :=
  ⟨borelReducible_refl E, borelReducible_refl E⟩

/-- Reflexivity shorthand for `Descriptive.BorelBireducible`. -/
theorem BorelBireducible.rfl {X : Type*} [MeasurableSpace X] {E : X → X → Prop} :
    BorelBireducible E E :=
  borelBireducible_refl E

/-- `Descriptive.BorelBireducible` is symmetric. -/
@[symm]
theorem BorelBireducible.symm {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : X → X → Prop} {F : Y → Y → Prop} (h : BorelBireducible E F) :
    BorelBireducible F E :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for `Descriptive.BorelBireducible`. -/
theorem borelBireducible_comm {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) :
    BorelBireducible E F ↔ BorelBireducible F E :=
  ⟨BorelBireducible.symm, BorelBireducible.symm⟩

/-- `Descriptive.BorelBireducible` is transitive. -/
@[trans]
theorem BorelBireducible.trans {X : Type*} {Y : Type*} {Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {E : X → X → Prop} {F : Y → Y → Prop} {G : Z → Z → Prop}
    (hEF : BorelBireducible E F) (hFG : BorelBireducible F G) :
    BorelBireducible E G :=
  ⟨hEF.1.trans hFG.1, hFG.2.trans hEF.2⟩

/-- Bridge between `Setoid.BorelBireducible` and `Descriptive.BorelBireducible`. -/
theorem setoid_borelBireducible_iff {X : Type*} {Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (E : Setoid X) (F : Setoid Y) :
    E.BorelBireducible F ↔ BorelBireducible E F :=
  Setoid.borelBireducible_iff.trans
    ((and_congr (setoid_borelReducible_iff E F)
      (setoid_borelReducible_iff F E)).trans borelBireducible_iff.symm)

/-- `E` is **strictly Borel reducible** to `F` (`StrictBorelReducible E F`) if `E` is Borel
reducible to `F` while `F` is not Borel reducible to `E`. -/
@[expose]
def StrictBorelReducible {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  BorelReducible E F ∧ ¬ BorelReducible F E

/-- Definitional unfolding of `Descriptive.StrictBorelReducible`. -/
lemma strictBorelReducible_def {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) :
    StrictBorelReducible E F = (BorelReducible E F ∧ ¬ BorelReducible F E) :=
  rfl

/-- Characterization of `Descriptive.StrictBorelReducible`. -/
@[simp, grind =]
lemma strictBorelReducible_iff {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : X → X → Prop} {F : Y → Y → Prop} :
    StrictBorelReducible E F ↔ BorelReducible E F ∧ ¬ BorelReducible F E :=
  Iff.rfl

/-- `Descriptive.StrictBorelReducible` is irreflexive. -/
theorem strictBorelReducible_irrefl {X : Type*} [MeasurableSpace X] (E : X → X → Prop) :
    ¬ StrictBorelReducible E E :=
  fun h ↦ h.2 h.1

/-- `Descriptive.StrictBorelReducible` is asymmetric. -/
theorem StrictBorelReducible.asymm {X : Type*} {Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {E : X → X → Prop} {F : Y → Y → Prop}
    (h : StrictBorelReducible E F) : ¬ StrictBorelReducible F E :=
  fun h' ↦ h.2 h'.1

/-- `Descriptive.StrictBorelReducible` is transitive. -/
@[trans]
theorem StrictBorelReducible.trans {X : Type*} {Y : Type*} {Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {E : X → X → Prop} {F : Y → Y → Prop} {G : Z → Z → Prop}
    (hEF : StrictBorelReducible E F) (hFG : StrictBorelReducible F G) :
    StrictBorelReducible E G :=
  ⟨hEF.1.trans hFG.1, fun hGE ↦ hEF.2 (hFG.1.trans hGE)⟩

end BorelReducibilityRelations

section EZeroProperties

/-- Stage-`N` agreement relation `E_{0,N} = {(x, y) | ∀ n ≥ N, x n = y n}` on Cantor space. -/
@[expose]
def eZeroStageRel (N : ℕ) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {p | ∀ n, N ≤ n → p.1 n = p.2 n}

/-- Definitional unfolding of `Descriptive.eZeroStageRel`. -/
lemma eZeroStageRel_def (N : ℕ) :
    eZeroStageRel N = {p : (ℕ → Bool) × (ℕ → Bool) | ∀ n, N ≤ n → p.1 n = p.2 n} :=
  rfl

/-- Membership characterization of `Descriptive.eZeroStageRel`. -/
@[simp, grind =]
lemma mem_eZeroStageRel_iff {N : ℕ} {p : (ℕ → Bool) × (ℕ → Bool)} :
    p ∈ eZeroStageRel N ↔ ∀ n, N ≤ n → p.1 n = p.2 n :=
  Iff.rfl

/-- Each stage relation `E_{0,N}` is closed in `(ℕ → Bool) × (ℕ → Bool)`. -/
theorem isClosed_eZeroStageRel (N : ℕ) : IsClosed (eZeroStageRel N) := by
  have heq : eZeroStageRel N =
      ⋂ (n : ℕ) (_ : N ≤ n), {p : (ℕ → Bool) × (ℕ → Bool) | p.1 n = p.2 n} := by
    ext p
    simp
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply n).comp continuous_fst)
      ((continuous_apply n).comp continuous_snd)

/-- The graph of `E₀` is the countable union of the closed stage relations `E_{0,N}`. -/
theorem iUnion_eZeroStageRel :
    (⋃ N : ℕ, eZeroStageRel N) = {p : (ℕ → Bool) × (ℕ → Bool) | eZero p.1 p.2} := by
  ext p
  simp [eZero_iff]

/-- The graph of `E₀` is a countable union of closed subsets of `(ℕ → Bool) × (ℕ → Bool)`. -/
theorem exists_isClosed_iUnion_eq_eZero :
    ∃ F : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)),
      (∀ N : ℕ, IsClosed (F N)) ∧
        {p : (ℕ → Bool) × (ℕ → Bool) | eZero p.1 p.2} = ⋃ N : ℕ, F N :=
  ⟨eZeroStageRel, isClosed_eZeroStageRel, iUnion_eZeroStageRel.symm⟩

/-- The graph of `E₀` belongs to the boldface Borel class `IsBorelSigma 2` ($F_\sigma$). -/
theorem isBorelSigma_two_eZero :
    IsBorelSigma 2 {p : (ℕ → Bool) × (ℕ → Bool) | eZero p.1 p.2} :=
  isBorelSigma_iff.mpr (TopologicalSpace.isBorelSigma_two_of_exists_isClosed
    exists_isClosed_iUnion_eq_eZero)

/-- The graph of `E₀` is Borel measurable in `(ℕ → Bool) × (ℕ → Bool)`. -/
theorem measurableSet_eZero :
    MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | eZero p.1 p.2} :=
  TauCeti.measurableSet_eZero

/-- `TauCeti.eZero` is a Borel equivalence relation (`Setoid.IsBorel`). -/
theorem isBorel_eZero : TauCeti.eZero.IsBorel :=
  Setoid.isBorel_eZero

/-- Every `E₀`-equivalence class is countable. -/
theorem countable_setOf_eZero (x : ℕ → Bool) :
    {y : ℕ → Bool | eZero x y}.Countable :=
  TauCeti.countable_setOf_eZero x

/-- `TauCeti.eZero` is a countable Borel equivalence relation (`Setoid.IsCountableBorel`). -/
theorem isCountableBorel_eZero : TauCeti.eZero.IsCountableBorel :=
  (Setoid.isCountableBorel_iff _).mpr ⟨Setoid.isBorel_eZero, TauCeti.countable_setOf_eZero⟩

/-- `TauCeti.eZero` is a hyperfinite Borel equivalence relation (`Setoid.IsHyperfiniteBorel`). -/
theorem isHyperfiniteBorel_eZero : TauCeti.eZero.IsHyperfiniteBorel :=
  Setoid.isHyperfiniteBorel_eZero

/-- **Generic Ergodicity of `E₀` (Baire-measurable maps)**: every Baire-measurable, `E₀`-invariant
map `f : (ℕ → Bool) → (ℕ → Bool)` is constant on a comeager (`∈ residual (ℕ → Bool)`) subset of
Cantor space. -/
theorem genericErgodicity_eZero {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf_bm : ∀ U : Set (ℕ → Bool), IsOpen U → BaireMeasurableSet (f ⁻¹' U))
    (hf_inv : ∀ ⦃x y : ℕ → Bool⦄, eZero x y → f x = f y) :
    ∃ z : ℕ → Bool, f ⁻¹' {z} ∈ residual (ℕ → Bool) := by
  classical
  let A : ℕ → Set (ℕ → Bool) := fun n ↦ {x : ℕ → Bool | f x n = true}
  have hA_bm : ∀ n : ℕ, BaireMeasurableSet (A n) := fun n ↦ by
    have hpre : BaireMeasurableSet (f ⁻¹' ((fun y : ℕ → Bool ↦ y n) ⁻¹' {true})) :=
      hf_bm ((fun y : ℕ → Bool ↦ y n) ⁻¹' {true})
        ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply n))
    simpa [A, preimage] using hpre
  have hA_inv : ∀ n : ℕ,
      Quotient.mk TauCeti.eZero ⁻¹' (Quotient.mk TauCeti.eZero '' A n) = A n := fun n ↦ by
    refine subset_antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨x, hxA, hxy⟩
    have hfx : f x = f y := hf_inv (Quotient.exact hxy)
    change f y n = true
    rw [← hfx]
    exact hxA
  let z : ℕ → Bool := fun n ↦ decide (A n ∈ residual (ℕ → Bool))
  let B : ℕ → Set (ℕ → Bool) := fun n ↦
    if A n ∈ residual (ℕ → Bool) then A n else (A n)ᶜ
  have hB_res : ∀ n : ℕ, B n ∈ residual (ℕ → Bool) := fun n ↦ by
    rcases TauCeti.isMeagre_or_mem_residual_of_eZero_invariant (hA_bm n) (hA_inv n) with hm | hr
    · by_cases hres : A n ∈ residual (ℕ → Bool)
      · simp [B, hres]
      · simpa [B, hres, IsMeagre] using hm
    · simp [B, hr]
  have hinter_res : (⋂ n : ℕ, B n) ∈ residual (ℕ → Bool) :=
    countable_iInter_mem.mpr hB_res
  have hinter_eq : (⋂ n : ℕ, B n) = f ⁻¹' {z} := by
    ext x
    simp only [mem_iInter, mem_preimage, mem_singleton_iff, funext_iff]
    refine forall_congr' fun n ↦ ?_
    by_cases hres : A n ∈ residual (ℕ → Bool)
    · simp [B, z, A, hres]
    · cases hfx : f x n <;> simp [B, z, A, hres, hfx]
  exact ⟨z, hinter_eq ▸ hinter_res⟩

/-- **Generic Ergodicity of `E₀` (Borel maps)**: every Borel-measurable, `E₀`-invariant map
`f : (ℕ → Bool) → (ℕ → Bool)` is constant on a comeager subset of Cantor space. -/
theorem genericErgodicity_eZero_of_measurable {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : Measurable f) (hf_inv : ∀ ⦃x y : ℕ → Bool⦄, eZero x y → f x = f y) :
    ∃ z : ℕ → Bool, f ⁻¹' {z} ∈ residual (ℕ → Bool) :=
  genericErgodicity_eZero (fun _ hU ↦ (hU.measurableSet.preimage hf).baireMeasurableSet) hf_inv

/-- There exists a continuous, injective map `ι : (ℕ → Bool) → (ℕ → Bool)` reducing equality `Eq`
to `Descriptive.eZero`. -/
theorem exists_continuous_injective_reduction_eq_eZero :
    ∃ ι : (ℕ → Bool) → (ℕ → Bool),
      Continuous ι ∧ Injective ι ∧ ∀ x y : ℕ → Bool, x = y ↔ eZero (ι x) (ι y) := by
  refine ⟨fun x n ↦ x (Nat.unpair n).1, continuous_pi fun _ ↦ continuous_apply _,
    fun x y hxy ↦ funext fun m ↦ ?_, fun x y ↦ ⟨fun h ↦ h ▸ TauCeti.eZero.refl _, fun h ↦ ?_⟩⟩
  · simpa using congrFun hxy (Nat.pair m 0)
  · ext m
    have ht : Tendsto (Nat.pair m) atTop atTop :=
      tendsto_atTop_mono (Nat.right_le_pair m) tendsto_id
    obtain ⟨k, hk⟩ := (ht.eventually (TauCeti.eZero_iff.1 h)).exists
    simpa using hk

/-- Equality on Cantor space `ℕ → Bool` is Borel reducible to `Descriptive.eZero`. -/
theorem borelReducible_eq_eZero :
    BorelReducible (Eq : (ℕ → Bool) → (ℕ → Bool) → Prop) eZero := by
  obtain ⟨ι, hcont, _, hred⟩ := exists_continuous_injective_reduction_eq_eZero
  exact ⟨ι, hcont.measurable, hred⟩

/-- `Descriptive.eZero` is NOT Borel reducible to equality `Eq` on Cantor space `ℕ → Bool`
(proved directly via generic ergodicity of `E₀` and Baire category). -/
theorem not_borelReducible_eZero_eq :
    ¬ BorelReducible eZero (Eq : (ℕ → Bool) → (ℕ → Bool) → Prop) := by
  rintro ⟨f, hf_meas, hf_red⟩
  obtain ⟨z, hz_res⟩ :=
    genericErgodicity_eZero_of_measurable hf_meas fun x y hxy ↦ (hf_red x y).mp hxy
  obtain ⟨x₀, hx₀⟩ := (dense_of_mem_residual hz_res).nonempty
  have hsub : f ⁻¹' {z} ⊆ {y : ℕ → Bool | eZero x₀ y} := fun y hy ↦
    (hf_red x₀ y).mpr (hx₀.trans hy.symm)
  exact not_isMeagre_of_mem_residual hz_res ((countable_setOf_eZero x₀).isMeagre.mono hsub)

/-- `TauCeti.eZero` is not smooth (`¬ TauCeti.eZero.IsSmooth`). -/
theorem not_isSmooth_eZero : ¬ TauCeti.eZero.IsSmooth :=
  TauCeti.not_isSmooth_eZero

/-- **Litmus #4b**: equality on Cantor space `ℕ → Bool` is strictly Borel reducible to
`Descriptive.eZero` (`Eq <_B E₀`). -/
theorem strictBorelReducible_eq_eZero :
    StrictBorelReducible (Eq : (ℕ → Bool) → (ℕ → Bool) → Prop) eZero :=
  ⟨borelReducible_eq_eZero, not_borelReducible_eZero_eq⟩

end EZeroProperties

end Descriptive

namespace Setoid

section GlimmEffrosMutualExclusivityAndBase

/-- **Mutual exclusivity (topological embedding form)**: no equivalence relation `E` on a
topological Borel space `X` can be both smooth and admit a topological embedding from
`TauCeti.eZero`. -/
theorem not_isSmooth_and_exists_isEmbedding_eZero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : Setoid X) :
    ¬ (E.IsSmooth ∧ ∃ g : (ℕ → Bool) → X, Topology.IsEmbedding g ∧
      ∀ u v : ℕ → Bool, TauCeti.eZero u v ↔ E (g u) (g v)) := by
  rintro ⟨hsm, g, hg_emb, hg_rel⟩
  exact TauCeti.not_isSmooth_of_borelReducible_eZero
    (borelReducible_iff.mpr ⟨g, hg_emb.continuous.measurable, hg_rel⟩) hsm

/-- **Mutual exclusivity (Borel reducibility form)**: no equivalence relation `E` on a measurable
space `X` can be both smooth and receive a Borel reduction from `TauCeti.eZero`. -/
theorem not_isSmooth_and_borelReducible_eZero {X : Type*} [MeasurableSpace X] (E : Setoid X) :
    ¬ (E.IsSmooth ∧ TauCeti.eZero.BorelReducible E) :=
  fun ⟨hsm, hred⟩ ↦ TauCeti.not_isSmooth_of_borelReducible_eZero hred hsm

/-- Any equivalence relation admitting a topological embedding from `TauCeti.eZero` is not
smooth. -/
theorem not_isSmooth_of_exists_isEmbedding_eZero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Setoid X}
    (h : ∃ g : (ℕ → Bool) → X, Topology.IsEmbedding g ∧
      ∀ u v : ℕ → Bool, TauCeti.eZero u v ↔ E (g u) (g v)) :
    ¬ E.IsSmooth :=
  fun hsm ↦ E.not_isSmooth_and_exists_isEmbedding_eZero ⟨hsm, h⟩

/-- **Glimm–Effros Dichotomy for Continuous Countable Group Actions (XOR embedding form)**: for
any continuous action of a countable group `Γ` on a Polish space `X` generating `E`, either `E` is
smooth or `TauCeti.eZero` embeds continuously into `E`, and not both. -/
theorem glimm_effros_dichotomy_of_continuous_groupAction_xor {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {Γ : Type*} [Group Γ] [Countable Γ]
    (ρ : Γ →* Equiv.Perm X) (hcont : ∀ g : Γ, Continuous (ρ g))
    (E : Setoid X) (hE : ∀ x y : X, E x y ↔ ∃ g : Γ, ρ g x = y) :
    Xor E.IsSmooth
      (∃ g : (ℕ → Bool) → X, Topology.IsEmbedding g ∧
        ∀ u v : ℕ → Bool, TauCeti.eZero u v ↔ E (g u) (g v)) := by
  rcases glimm_effros_dichotomy_of_continuous_groupAction ρ hcont E hE with hsm | ⟨g, hc, hi, hr⟩
  · exact Or.inl ⟨hsm, fun hg ↦ E.not_isSmooth_and_exists_isEmbedding_eZero ⟨hsm, hg⟩⟩
  · have hg : ∃ g : (ℕ → Bool) → X, Topology.IsEmbedding g ∧
        ∀ u v : ℕ → Bool, TauCeti.eZero u v ↔ E (g u) (g v) :=
      ⟨g, (hc.isClosedEmbedding hi).isEmbedding, hr⟩
    exact Or.inr ⟨hg, E.not_isSmooth_of_exists_isEmbedding_eZero hg⟩

/-- **Countable-Borel Glimm–Effros Dichotomy on Standard Borel Spaces (XOR form)**: every
countable Borel equivalence relation `E` on a standard Borel space `X` satisfies either
`E.IsSmooth` or `TauCeti.eZero.BorelReducible E`, and not both. -/
theorem IsCountableBorel.glimm_effros_borelReducible_xor {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsCountableBorel) :
    Xor E.IsSmooth (TauCeti.eZero.BorelReducible E) := by
  rcases hE.glimm_effros_dichotomy with hsm | ⟨f, hfm, _, hfr⟩
  · exact Or.inl ⟨hsm, fun hred ↦ E.not_isSmooth_and_borelReducible_eZero ⟨hsm, hred⟩⟩
  · have hred : TauCeti.eZero.BorelReducible E := borelReducible_iff.mpr ⟨f, hfm, hfr⟩
    exact Or.inr ⟨hred, TauCeti.not_isSmooth_of_borelReducible_eZero hred⟩

/-- Unconditional base case: every closed equivalence relation `E` on a Polish space `X` is smooth
and admits no topological embedding from `TauCeti.eZero`. -/
theorem isSmooth_and_not_exists_isEmbedding_eZero_of_isClosed {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (E : Setoid X)
    (hE : IsClosed {p : X × X | E p.1 p.2}) :
    E.IsSmooth ∧
      ¬ ∃ g : (ℕ → Bool) → X, Topology.IsEmbedding g ∧
        ∀ u v : ℕ → Bool, TauCeti.eZero u v ↔ E (g u) (g v) := by
  obtain ⟨hsm, hno⟩ := E.isSmooth_and_not_borelReducible_eZero_of_isClosed hE
  exact ⟨hsm, fun ⟨g, hg_emb, hg_rel⟩ ↦ hno ⟨g, hg_emb.continuous.measurable, hg_emb.injective,
    hg_rel⟩⟩

end GlimmEffrosMutualExclusivityAndBase

end Setoid

namespace Descriptive

section GlimmEffrosWitnesses

/-- Unconditional smooth positive witness on Cantor space `ℕ → Bool`: equality
`(⊥ : Setoid (ℕ → Bool))` is closed, smooth, and admits no topological embedding from
`TauCeti.eZero`. -/
theorem eZero_smooth_witness_bot :
    (⊥ : Setoid (ℕ → Bool)).IsSmooth ∧
      ¬ ∃ g : (ℕ → Bool) → (ℕ → Bool), Topology.IsEmbedding g ∧
        ∀ u v : ℕ → Bool, TauCeti.eZero u v ↔ g u = g v := by
  have hcl : IsClosed {p : (ℕ → Bool) × (ℕ → Bool) | (⊥ : Setoid (ℕ → Bool)) p.1 p.2} :=
    isClosed_diagonal
  simpa using (⊥ : Setoid (ℕ → Bool)).isSmooth_and_not_exists_isEmbedding_eZero_of_isClosed hcl

/-- Unconditional nonsmooth positive witness on Cantor space `ℕ → Bool`: `TauCeti.eZero` is Borel,
not smooth, and embeds into itself via `id : (ℕ → Bool) → (ℕ → Bool)`. -/
theorem eZero_nonsmooth_embedding_witness :
    TauCeti.eZero.IsBorel ∧ ¬ TauCeti.eZero.IsSmooth ∧
      ∃ g : (ℕ → Bool) → (ℕ → Bool), Topology.IsEmbedding g ∧
        ∀ u v : ℕ → Bool, TauCeti.eZero u v ↔ TauCeti.eZero (g u) (g v) :=
  ⟨isBorel_eZero, not_isSmooth_eZero, ⟨id, Topology.IsEmbedding.id, fun _ _ ↦ Iff.rfl⟩⟩

/-- Unconditional sharpness witness (dropping Borelness): `Descriptive.bernsteinEquiv` on `ℝ` is
not Borel, not smooth, and admits no topological embedding from `TauCeti.eZero`. -/
theorem bernsteinEquiv_sharpness_witness :
    ¬ bernsteinEquiv.IsBorel ∧ ¬ bernsteinEquiv.IsSmooth ∧
      ¬ ∃ g : (ℕ → Bool) → ℝ, Topology.IsEmbedding g ∧
        ∀ u v : ℕ → Bool, TauCeti.eZero u v ↔ bernsteinEquiv (g u) (g v) := by
  obtain ⟨hns, hno⟩ := bernsteinEquiv_not_isSmooth_and_not_exists_injective_borelReduction_eZero
  exact ⟨not_isBorel_bernsteinEquiv, hns,
    fun ⟨g, hg_emb, hg_rel⟩ ↦ hno ⟨g, hg_emb.continuous.measurable, hg_emb.injective, hg_rel⟩⟩

/-- Unconditional sharpness witness (dropping Polish / StandardBorel): `TauCeti.eZero` restricted
to `Descriptive.eZeroInvariantBernstein` is countable Borel, not smooth, and admits no Borel
reduction from `TauCeti.eZero`. -/
theorem eZeroInvariantBernstein_sharpness_witness :
    (TauCeti.eZero.comap (Subtype.val : eZeroInvariantBernstein → ℕ → Bool)).IsCountableBorel ∧
      ¬ (TauCeti.eZero.comap (Subtype.val : eZeroInvariantBernstein → ℕ → Bool)).IsSmooth ∧
      ¬ TauCeti.eZero.BorelReducible
        (TauCeti.eZero.comap (Subtype.val : eZeroInvariantBernstein → ℕ → Bool)) := by
  refine ⟨isCountableBorel_eZero_subtype_eZeroInvariantBernstein,
    not_isSmooth_eZero_subtype_eZeroInvariantBernstein, fun hred ↦ ?_⟩
  obtain ⟨f, hf_meas, hf_rel⟩ := Setoid.borelReducible_iff.mp hred
  let g : (ℕ → Bool) → (ℕ → Bool) := Subtype.val ∘ f
  have hg_meas : Measurable g := measurable_subtype_coe.comp hf_meas
  by_cases hcnt : (range g).Countable
  · let φ : Quotient TauCeti.eZero → Quotient.mk TauCeti.eZero '' range g :=
      Quotient.lift
        (fun x ↦ ⟨Quotient.mk TauCeti.eZero (g x), mem_image_of_mem _ (mem_range_self x)⟩)
        fun x y hxy ↦ Subtype.ext (Quotient.sound ((hf_rel x y).mp hxy))
    have hφ_inj : Injective φ := by
      intro a b hab
      induction a using Quotient.ind with
      | _ x =>
        induction b using Quotient.ind with
        | _ y =>
          have hmk : Quotient.mk TauCeti.eZero (g x) = Quotient.mk TauCeti.eZero (g y) :=
            congrArg Subtype.val hab
          exact Quotient.sound ((hf_rel x y).mpr (Quotient.exact (s := TauCeti.eZero) hmk))
    have hq_cnt : Countable (Quotient TauCeti.eZero) :=
      @Injective.countable _ _ (hcnt.image (Quotient.mk TauCeti.eZero)).to_subtype φ hφ_inj
    have hle : #(Quotient TauCeti.eZero) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hq_cnt
    rw [TauCeti.mk_quotient_eZero] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  · have hgraph : AnalyticSet {p : (ℕ → Bool) × (ℕ → Bool) | g p.1 = p.2} :=
      (measurableSet_eq_fun (hg_meas.comp measurable_fst) measurable_snd).analyticSet
    have hrange_ana : AnalyticSet (range g) := by
      rw [show range g = Prod.snd '' {p : (ℕ → Bool) × (ℕ → Bool) | g p.1 = p.2} by
        ext y; simp [eq_comm]]
      exact hgraph.image_snd
    obtain ⟨h, hh_rng, hh_cont, hh_inj⟩ :=
      hrange_ana.exists_nat_bool_injection_of_not_countable hcnt
    have hclosed : IsClosed (range h) := (hh_cont.isClosedEmbedding hh_inj).isClosed_range
    have hsub : range h ⊆ eZeroInvariantBernstein := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨x, hx⟩ := hh_rng (mem_range_self a)
      exact hx ▸ (f x).2
    have hunc : ¬ (range h).Countable := fun hcnt_h ↦ by
      have huniv : (Set.univ : Set (ℕ → Bool)).Countable :=
        (mapsTo_image h Set.univ).countable_of_injOn hh_inj.injOn (by simpa using hcnt_h)
      have hle : #(ℕ → Bool) ≤ Cardinal.aleph0 := by simpa using huniv.le_aleph0
      simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_uzero,
        Cardinal.two_power_aleph0] at hle
      exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
    exact hunc (isBernsteinSet_eZeroInvariantBernstein.countable_of_isClosed_of_subset hclosed hsub)

end GlimmEffrosWitnesses

end Descriptive
