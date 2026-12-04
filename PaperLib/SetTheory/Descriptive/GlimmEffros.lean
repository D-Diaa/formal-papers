module

public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import PaperLib.SetTheory.Descriptive.EOne

import PaperLib.SetTheory.Descriptive.FeldmanMoore
import PaperLib.SetTheory.Descriptive.TotallyImperfect
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Free
import TauCeti.SetTheory.Descriptive.ClosedEquivalence
import TauCeti.SetTheory.Descriptive.EZero
import TauCeti.SetTheory.Descriptive.PerfectSet
import TauCeti.Topology.Baire.Perfect
import TauCeti.Topology.MetricSpace.Polish.Pi
import TauCeti.Topology.Perfect

/-!
# The Harrington–Kechris–Louveau Glimm–Effros Dichotomy

This module proves in $\mathrm{ZFC}$ (formalized under standard Lean axioms) the **Glimm–Effros
dichotomy** for continuous actions of
countable groups by homeomorphisms on Polish spaces
(`Setoid.glimm_effros_dichotomy_of_continuous_groupAction`) and, via the Feldman–Moore theorem and
Becker–Kechris Polish topology realization (`PaperLib.SetTheory.Descriptive.FeldmanMoore`), for
countable Borel equivalence relations on standard Borel spaces
(`Setoid.IsCountableBorel.glimm_effros_dichotomy`), along with reducibility, embeddability, and
Polish-space corollaries, base cases, and hypothesis-sharpness counterexamples.

## Main declarations

- `Setoid.isSmooth_of_countable_quotient_isBorel`,
  `Setoid.isSmooth_and_not_borelReducible_eZero_of_isClosed`,
  `Setoid.exists_injective_borelReduction_eZero_self`,
  `Setoid.not_isSmooth_of_exists_injective_borelReduction_eZero`: base cases and easy direction.
- `Descriptive.bernsteinEquiv`, `Descriptive.not_isBorel_bernsteinEquiv`,
  `Descriptive.bernsteinEquiv_not_isSmooth_and_not_exists_injective_borelReduction_eZero`:
  Borelness-sharpness counterexample on `ℝ`.
- `Descriptive.exists_eZeroInvariant_isBernsteinSet`, `Descriptive.eZeroInvariantBernstein`,
  `Descriptive.eZeroInvariantBernstein_invariant`,
  `Descriptive.isBernsteinSet_eZeroInvariantBernstein`,
  `Descriptive.isCountableBorel_eZero_subtype_eZeroInvariantBernstein`,
  `Descriptive.not_isSmooth_eZero_subtype_eZeroInvariantBernstein`,
  `Descriptive.not_exists_measurable_injective_eZeroInvariantBernstein`,
  `Descriptive.eZero_subtype_eZeroInvariantBernstein_sharpness`:
  standard-Borelness-sharpness counterexample on `ℕ → Bool`.
- `Setoid.glimm_effros_dichotomy_of_continuous_groupAction`: continuous group-action dichotomy.
- `Setoid.IsCountableBorel.glimm_effros_dichotomy` and corollaries
  (`not_isSmooth_iff_exists_injective_borelReduction_eZero`,
  `isSmooth_iff_not_exists_injective_borelReduction_eZero`,
  `not_isSmooth_iff_borelEmbeddable_eZero`, `not_isSmooth_implies_borelReducible_eZero`,
  `not_isSmooth_iff_borelReducible_eZero`, `isSmooth_iff_not_borelReducible_eZero`,
  `borelReducible_eZero_iff_exists_injective_borelReduction_eZero`,
  `exists_measurableEmbedding_eZero_of_not_isSmooth`, `glimm_effros_dichotomy_polish`).
-/

@[expose] public section

open Cardinal Filter Function MeasureTheory Set TopologicalSpace

namespace Setoid

/-! ### Base cases (under standard Lean axioms) and the easy half of Glimm–Effros -/

section BaseCases

/-- Base case (under standard Lean axioms): every Borel equivalence relation with countably many
classes on a
measurable space is smooth. -/
theorem isSmooth_of_countable_quotient_isBorel {X : Type*} [MeasurableSpace X] (E : Setoid X)
    [Countable (Quotient E)] (hE : E.IsBorel) : E.IsSmooth :=
  isSmooth_of_countable_quotient fun x ↦ hE.measurableSet_equivClass x

/-- Base case (under standard Lean axioms): every closed equivalence relation on a Polish space with
its Borel
σ-algebra is smooth and receives no injective Borel reduction from `TauCeti.eZero`. -/
theorem isSmooth_and_not_borelReducible_eZero_of_isClosed {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (E : Setoid X)
    (hE : IsClosed {p : X × X | E p.1 p.2}) :
    E.IsSmooth ∧
      ¬ ∃ f : (ℕ → Bool) → X, Measurable f ∧ Injective f ∧
        ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ E (f a) (f b) := by
  have hsm : E.IsSmooth := E.isSmooth_of_isClosed hE
  refine ⟨hsm, fun ⟨f, hf, _, hfE⟩ ↦ ?_⟩
  exact TauCeti.not_isSmooth_of_borelReducible_eZero
    (borelReducible_iff.mpr ⟨f, hf, hfE⟩) hsm

/-- Base case (under standard Lean axioms): `TauCeti.eZero` is Borel, non-smooth, and admits an
injective Borel
reduction from `TauCeti.eZero` via `id`. -/
theorem exists_injective_borelReduction_eZero_self :
    TauCeti.eZero.IsBorel ∧ ¬ TauCeti.eZero.IsSmooth ∧
      ∃ f : (ℕ → Bool) → (ℕ → Bool), Measurable f ∧ Injective f ∧
        ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ TauCeti.eZero (f a) (f b) :=
  ⟨isBorel_eZero, TauCeti.not_isSmooth_eZero,
    ⟨id, measurable_id, injective_id, fun _ _ ↦ Iff.rfl⟩⟩

/-- Under standard Lean axioms, easy half of Glimm–Effros: any equivalence relation admitting an
injective Borel
reduction from `TauCeti.eZero` is not smooth. -/
theorem not_isSmooth_of_exists_injective_borelReduction_eZero {X : Type*} [MeasurableSpace X]
    {E : Setoid X}
    (h : ∃ f : (ℕ → Bool) → X, Measurable f ∧ Injective f ∧
      ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ E (f a) (f b)) :
    ¬ E.IsSmooth := by
  obtain ⟨f, hf, _, hfE⟩ := h
  exact TauCeti.not_isSmooth_of_borelReducible_eZero (borelReducible_iff.mpr ⟨f, hf, hfE⟩)

end BaseCases

end Setoid

namespace Descriptive

/-! ### Sharpness (under standard Lean axioms) counterexample 1: Borelness cannot be dropped -/

section BorelnessSharpness

/-- Equivalence relation on `ℝ` with two classes: `bernsteinSetReal` and its complement. -/
def bernsteinEquiv : Setoid ℝ where
  r x y := x ∈ bernsteinSetReal ↔ y ∈ bernsteinSetReal
  iseqv := ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definitional unfolding of `Descriptive.bernsteinEquiv`. -/
lemma bernsteinEquiv_def :
    bernsteinEquiv =
      { r := fun x y : ℝ ↦ (x ∈ bernsteinSetReal ↔ y ∈ bernsteinSetReal)
        iseqv := ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ } := rfl

/-- Relational characterization of `Descriptive.bernsteinEquiv`. -/
@[simp, grind =]
lemma bernsteinEquiv_rel {x y : ℝ} :
    bernsteinEquiv x y ↔ (x ∈ bernsteinSetReal ↔ y ∈ bernsteinSetReal) := Iff.rfl

/-- `Descriptive.bernsteinEquiv` is not Borel on `ℝ`. -/
theorem not_isBorel_bernsteinEquiv : ¬ bernsteinEquiv.IsBorel := by
  intro hB
  obtain ⟨x, _, hx⟩ := isBernsteinSet_bernsteinSetReal.inter_nonempty isClosed_univ (by
    intro hc
    have hle : #(univ : Set ℝ) ≤ ℵ₀ := hc.le_aleph0
    rw [Cardinal.mk_univ, Cardinal.mk_real] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum)
  have hcls : {y : ℝ | bernsteinEquiv x y} = bernsteinSetReal := by
    ext y
    simp only [mem_ofPred_eq, bernsteinEquiv_rel, hx, true_iff]
  have hmeas : MeasurableSet bernsteinSetReal := hcls ▸ hB.measurableSet_equivClass x
  exact isBernsteinSet_bernsteinSetReal.not_measurableSet hmeas

/-- `Descriptive.bernsteinEquiv` is not smooth on `ℝ`. -/
theorem not_isSmooth_bernsteinEquiv : ¬ bernsteinEquiv.IsSmooth :=
  fun hsm ↦ not_isBorel_bernsteinEquiv hsm.isBorel

/-- `Quotient bernsteinEquiv` is finite (hence countable), as it embeds into `Bool`. -/
theorem countable_quotient_bernsteinEquiv : Countable (Quotient bernsteinEquiv) := by
  classical
  let φ : Quotient bernsteinEquiv → Bool :=
    Quotient.lift (fun x : ℝ ↦ decide (x ∈ bernsteinSetReal)) fun _ _ h ↦ by
      rw [bernsteinEquiv_rel.mp h]
  have hφ : Injective φ := by
    intro a b hab
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact Quotient.sound (bernsteinEquiv_rel.mpr (decide_eq_decide.mp hab))
  exact hφ.countable

/-- `TauCeti.eZero` is not Borel reducible to `Descriptive.bernsteinEquiv`. -/
theorem not_borelReducible_eZero_bernsteinEquiv :
    ¬ TauCeti.eZero.BorelReducible bernsteinEquiv := by
  intro hred
  have hle : #(Quotient TauCeti.eZero) ≤ #(Quotient bernsteinEquiv) := hred.mk_quotient_le
  have hcnt : #(Quotient bernsteinEquiv) ≤ ℵ₀ :=
    Cardinal.mk_le_aleph0_iff.mpr countable_quotient_bernsteinEquiv
  rw [TauCeti.mk_quotient_eZero] at hle
  exact not_lt_of_ge (hle.trans hcnt) Cardinal.aleph0_lt_continuum

/-- Sharpness (under standard Lean axioms) counterexample (dropping Borelness): on the standard
  Borel
space `ℝ`,
`Descriptive.bernsteinEquiv` satisfies neither disjunct of the Glimm–Effros dichotomy. -/
theorem bernsteinEquiv_not_isSmooth_and_not_exists_injective_borelReduction_eZero :
    ¬ bernsteinEquiv.IsSmooth ∧
      ¬ ∃ f : (ℕ → Bool) → ℝ, Measurable f ∧ Injective f ∧
        ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ bernsteinEquiv (f a) (f b) :=
  ⟨not_isSmooth_bernsteinEquiv, fun ⟨f, hf, _, hfE⟩ ↦
    not_borelReducible_eZero_bernsteinEquiv (Setoid.borelReducible_iff.mpr ⟨f, hf, hfE⟩)⟩

end BorelnessSharpness

/-! ### Sharpness (under standard Lean axioms) counterexample 2: `StandardBorelSpace` cannot be
dropped -/

section StandardBorelSharpness

private lemma card_perfCantor_le :
    #{P : Set (ℕ → Bool) // Perfect P ∧ P.Nonempty} ≤ #(Cardinal.continuum.{0}.ord.ToType) := by
  let Perf := {P : Set (ℕ → Bool) // Perfect P ∧ P.Nonempty}
  have hinj : Injective
      (fun P : Perf ↦ (⟨P.1, P.2.1.closed⟩ : {F : Set (ℕ → Bool) | IsClosed F})) :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun s : {F : Set (ℕ → Bool) | IsClosed F} ↦ s.1) h)
  rw [Cardinal.mk_ord_toType 𝔠]
  exact (Cardinal.mk_le_of_injective hinj).trans (card_isClosed_le_continuum (ℕ → Bool))

private noncomputable def enumPerfCantor :
    Cardinal.continuum.{0}.ord.ToType → {P : Set (ℕ → Bool) // Perfect P ∧ P.Nonempty} :=
  let _ : Nonempty {P : Set (ℕ → Bool) // Perfect P ∧ P.Nonempty} :=
    ⟨⟨univ, PerfectSpace.univ_perfect (ℕ → Bool), univ_nonempty⟩⟩
  Function.invFun ((Cardinal.le_def _ _).mp card_perfCantor_le).some

private lemma surjective_enumPerfCantor : Function.Surjective enumPerfCantor :=
  let _ : Nonempty {P : Set (ℕ → Bool) // Perfect P ∧ P.Nonempty} :=
    ⟨⟨univ, PerfectSpace.univ_perfect (ℕ → Bool), univ_nonempty⟩⟩
  Function.invFun_surjective ((Cardinal.le_def _ _).mp card_perfCantor_le).some.injective

private def eZeroAvoidSet {α : Cardinal.continuum.{0}.ord.ToType}
    (prev : {β : Cardinal.continuum.{0}.ord.ToType // β < α} → (ℕ → Bool) × (ℕ → Bool)) :
    Set (ℕ → Bool) :=
  ⋃ β : {β : Cardinal.continuum.{0}.ord.ToType // β < α},
    ({z : ℕ → Bool | TauCeti.eZero (prev β).1 z} ∪ {z : ℕ → Bool | TauCeti.eZero (prev β).2 z})

private lemma card_eZeroAvoidSet_lt {α : Cardinal.continuum.{0}.ord.ToType}
    (prev : {β : Cardinal.continuum.{0}.ord.ToType // β < α} → (ℕ → Bool) × (ℕ → Bool)) :
    #(eZeroAvoidSet prev) < 𝔠 := by
  let ι := {β : Cardinal.continuum.{0}.ord.ToType // β < α}
  have hterm : ∀ β : ι,
      #({z : ℕ → Bool | TauCeti.eZero (prev β).1 z} ∪
        {z : ℕ → Bool | TauCeti.eZero (prev β).2 z} : Set (ℕ → Bool)) ≤ ℵ₀ := fun β ↦
    ((TauCeti.countable_setOf_eZero (prev β).1).union
      (TauCeti.countable_setOf_eZero (prev β).2)).le_aleph0
  have hle : #(eZeroAvoidSet prev) ≤ #ι * ℵ₀ := (Cardinal.mk_iUnion_le_sum_mk).trans
    ((Cardinal.sum_le_sum _ _ hterm).trans_eq (Cardinal.sum_const' ι ℵ₀))
  exact hle.trans_lt (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum
    (card_Iio_continuum_ord_toType_lt α) Cardinal.aleph0_lt_continuum)

private lemma exists_pair_sdiff_eZeroAvoidSet (α : Cardinal.continuum.{0}.ord.ToType)
    (prev : {β : Cardinal.continuum.{0}.ord.ToType // β < α} → (ℕ → Bool) × (ℕ → Bool)) :
    ∃ p : (ℕ → Bool) × (ℕ → Bool),
      p.1 ∈ (enumPerfCantor α).1 \ eZeroAvoidSet prev ∧
      p.2 ∈ (enumPerfCantor α).1 \ eZeroAvoidSet prev ∧
      ¬ TauCeti.eZero p.1 p.2 := by
  let P := (enumPerfCantor α).1
  have hP_card : 𝔠 ≤ #P := (enumPerfCantor α).2.1.continuum_le_mk (enumPerfCantor α).2.2
  have hA_card : #(eZeroAvoidSet prev) < 𝔠 := card_eZeroAvoidSet_lt prev
  have hne : ∀ A : Set (ℕ → Bool), #A < 𝔠 → (P \ A).Nonempty := fun A hA ↦ by
    by_contra h
    rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact not_lt_of_ge hP_card ((Cardinal.mk_le_mk_of_subset h).trans_lt hA)
  obtain ⟨x, hxP, hxA⟩ := hne _ hA_card
  obtain ⟨y, hyP, hyA2⟩ := hne (eZeroAvoidSet prev ∪ {z : ℕ → Bool | TauCeti.eZero x z})
    ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hA_card
      ((TauCeti.countable_setOf_eZero x).le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)))
  exact ⟨(x, y), ⟨hxP, hxA⟩, ⟨hyP, fun h ↦ hyA2 (Or.inl h)⟩, fun h ↦ hyA2 (Or.inr h)⟩

/-- Under standard Lean axioms, existence of an `eZero`-invariant Bernstein subset of Cantor space
`ℕ → Bool`. -/
theorem exists_eZeroInvariant_isBernsteinSet :
    ∃ B : Set (ℕ → Bool),
      (∀ ⦃x y : ℕ → Bool⦄, x ∈ B → TauCeti.eZero x y → y ∈ B) ∧ IsBernsteinSet B := by
  let step (α : Cardinal.continuum.{0}.ord.ToType)
      (prev : ∀ β : Cardinal.continuum.{0}.ord.ToType, β < α → (ℕ → Bool) × (ℕ → Bool)) :
      (ℕ → Bool) × (ℕ → Bool) :=
    (exists_pair_sdiff_eZeroAvoidSet α fun β ↦ prev β.1 β.2).choose
  let pairs := WellFoundedLT.fix step
  have hspec : ∀ α : Cardinal.continuum.{0}.ord.ToType,
      (pairs α).1 ∈ (enumPerfCantor α).1 \
          eZeroAvoidSet (fun β : {β // β < α} ↦ pairs β.1) ∧
        (pairs α).2 ∈ (enumPerfCantor α).1 \
          eZeroAvoidSet (fun β : {β // β < α} ↦ pairs β.1) ∧
        ¬ TauCeti.eZero (pairs α).1 (pairs α).2 := fun α ↦ by
    dsimp only [pairs]; rw [WellFoundedLT.fix_eq step α]
    exact (exists_pair_sdiff_eZeroAvoidSet α _).choose_spec
  let B : Set (ℕ → Bool) :=
    ⋃ α : Cardinal.continuum.{0}.ord.ToType, {z : ℕ → Bool | TauCeti.eZero (pairs α).1 z}
  refine ⟨B, fun x y hx hxy ↦ ?_, isBernsteinSet_iff_perfect.mpr fun P hP hne ↦ ?_⟩
  · obtain ⟨α, hα⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨α, TauCeti.eZero.trans hα hxy⟩
  · obtain ⟨α, hα⟩ := surjective_enumPerfCantor ⟨P, hP, hne⟩
    have hP_eq : (enumPerfCantor α).1 = P := congrArg Subtype.val hα
    refine ⟨⟨(pairs α).1, hP_eq ▸ (hspec α).1.1, mem_iUnion.mpr ⟨α, TauCeti.eZero.refl _⟩⟩,
      ⟨(pairs α).2, hP_eq ▸ (hspec α).2.1.1, fun hmem ↦ ?_⟩⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.mp hmem
    rcases lt_trichotomy β α with hlt | rfl | hgt
    · exact (hspec α).2.1.2 (mem_iUnion.mpr ⟨⟨β, hlt⟩, Or.inl hβ⟩)
    · exact (hspec β).2.2 hβ
    · exact (hspec β).1.2 (mem_iUnion.mpr ⟨⟨α, hgt⟩, Or.inr (TauCeti.eZero.symm hβ)⟩)

/-- An `eZero`-invariant Bernstein subset of Cantor space `ℕ → Bool`. -/
noncomputable def eZeroInvariantBernstein : Set (ℕ → Bool) :=
  exists_eZeroInvariant_isBernsteinSet.choose

/-- Definitional unfolding of `Descriptive.eZeroInvariantBernstein`. -/
lemma eZeroInvariantBernstein_def :
    eZeroInvariantBernstein = exists_eZeroInvariant_isBernsteinSet.choose := rfl

/-- `Descriptive.eZeroInvariantBernstein` is saturated under `TauCeti.eZero`. -/
theorem eZeroInvariantBernstein_invariant {x y : ℕ → Bool}
    (hx : x ∈ eZeroInvariantBernstein) (hxy : TauCeti.eZero x y) :
    y ∈ eZeroInvariantBernstein :=
  exists_eZeroInvariant_isBernsteinSet.choose_spec.1 hx hxy

/-- `Descriptive.eZeroInvariantBernstein` is a Bernstein set in Cantor space `ℕ → Bool`. -/
theorem isBernsteinSet_eZeroInvariantBernstein : IsBernsteinSet eZeroInvariantBernstein :=
  exists_eZeroInvariant_isBernsteinSet.choose_spec.2

/-- Restricting `TauCeti.eZero` to `Descriptive.eZeroInvariantBernstein` (with the subspace Borel
σ-algebra) produces a countable Borel equivalence relation. -/
theorem isCountableBorel_eZero_subtype_eZeroInvariantBernstein :
    (TauCeti.eZero.comap (Subtype.val : eZeroInvariantBernstein → ℕ → Bool)).IsCountableBorel :=
  ((Setoid.isCountableBorel_iff _).mpr
    ⟨Setoid.isBorel_eZero, TauCeti.countable_setOf_eZero⟩).subtype eZeroInvariantBernstein

private def finsetFlip (s : Finset ℕ) (x : ℕ → Bool) (m : ℕ) : Bool :=
  if m ∈ s then !x m else x m

private lemma continuous_finsetFlip (s : Finset ℕ) : Continuous (finsetFlip s) :=
  continuous_pi fun m ↦ by
    by_cases hm : m ∈ s
    · simp only [finsetFlip, hm, ↓reduceIte]
      exact continuous_of_discreteTopology.comp (continuous_apply m)
    · simp only [finsetFlip, hm, ↓reduceIte]
      exact continuous_apply m

private lemma eZero_finsetFlip (s : Finset ℕ) (x : ℕ → Bool) :
    TauCeti.eZero x (finsetFlip s x) := by
  rw [TauCeti.eZero_iff_finite]
  refine s.finite_toSet.subset fun m hm ↦ ?_
  by_contra hms
  have hms' : m ∉ s := hms
  exact hm (by simp [finsetFlip, hms'])

private lemma exists_finsetFlip_eq_of_eZero {x y : ℕ → Bool} (h : TauCeti.eZero x y) :
    ∃ s : Finset ℕ, finsetFlip s x = y := by
  rw [TauCeti.eZero_iff_finite] at h
  refine ⟨h.toFinset, funext fun m ↦ ?_⟩
  by_cases hm : x m = y m
  · simp [finsetFlip, show m ∉ h.toFinset by simpa using hm, hm]
  · have hmem : m ∈ h.toFinset := by simpa using hm
    cases hx : x m <;> cases hy : y m <;> simp_all [finsetFlip]

/-- On the non-standard subspace `Descriptive.eZeroInvariantBernstein` of `ℕ → Bool`, the
countable Borel equivalence relation `TauCeti.eZero` restricted to `eZeroInvariantBernstein` is NOT
smooth. -/
theorem not_isSmooth_eZero_subtype_eZeroInvariantBernstein :
    ¬ (TauCeti.eZero.comap (Subtype.val : eZeroInvariantBernstein → ℕ → Bool)).IsSmooth := by
  intro hsm
  obtain ⟨f, hf_meas, hf_red⟩ := Setoid.isSmooth_iff.mp hsm
  have hcoord : ∀ n : ℕ, ∃ T : Set (ℕ → Bool), MeasurableSet T ∧
      ∀ x : eZeroInvariantBernstein, x.1 ∈ T ↔ f x n = true := fun n ↦ by
    obtain ⟨T, hT, hTeq⟩ := MeasurableSpace.measurableSet_comap.mp
      (((measurable_pi_apply n).comp hf_meas) (measurableSet_singleton true))
    exact ⟨T, hT, fun x ↦ by simpa using Set.ext_iff.mp hTeq x⟩
  choose T hT_meas hT_iff using hcoord
  let S : ℕ → Set (ℕ → Bool) := fun n ↦ ⋂ s : Finset ℕ, finsetFlip s ⁻¹' T n
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    MeasurableSet.iInter fun s ↦ (hT_meas n).preimage (continuous_finsetFlip s).measurable
  have hS_inv : ∀ n : ℕ,
      Quotient.mk TauCeti.eZero ⁻¹' (Quotient.mk TauCeti.eZero '' S n) = S n := fun n ↦ by
    refine subset_antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨x, hxS, hxy⟩
    rw [mem_iInter] at hxS ⊢
    intro s
    obtain ⟨t, ht⟩ := exists_finsetFlip_eq_of_eZero
      (TauCeti.eZero.trans (Quotient.exact hxy) (eZero_finsetFlip s y))
    simpa [mem_preimage, ht] using hxS t
  have hS_agree : ∀ (n : ℕ) (x : eZeroInvariantBernstein),
      x.1 ∈ S n ↔ x.1 ∈ T n := fun n x ↦ by
    refine ⟨fun hxS ↦ ?_, fun hxT ↦ mem_iInter.mpr fun s ↦ ?_⟩
    · have h0 := mem_iInter.mp hxS ∅
      rwa [mem_preimage, show finsetFlip ∅ x.1 = x.1 from funext fun _ ↦ rfl] at h0
    · have hy_mem : finsetFlip s x.1 ∈ eZeroInvariantBernstein :=
        eZeroInvariantBernstein_invariant x.2 (eZero_finsetFlip s x.1)
      have heq := (hf_red x ⟨finsetFlip s x.1, hy_mem⟩).mp (eZero_finsetFlip s x.1)
      exact (hT_iff n ⟨finsetFlip s x.1, hy_mem⟩).mpr (congr_fun heq n ▸ (hT_iff n x).mp hxT)
  let piece : ℕ → Set (ℕ → Bool) := fun n ↦
    @ite _ (S n ∈ residual (ℕ → Bool)) (Classical.propDecidable _) (S n) (S n)ᶜ
  have hpiece_meagre : ∀ n : ℕ, IsMeagre (piece n)ᶜ := fun n ↦ by
    rcases TauCeti.isMeagre_or_mem_residual_of_eZero_invariant (hS_meas n).baireMeasurableSet
        (hS_inv n) with hm | hr
    · by_cases hres : S n ∈ residual (ℕ → Bool)
      · exfalso
        have hSc : IsMeagre (S n)ᶜ := by simpa only [IsMeagre, compl_compl] using hres
        exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
          ((hm.union hSc).mono fun z _ ↦ em (z ∈ S n))
      · simpa [piece, hres, IsMeagre] using hm
    · simp only [piece, hr, ↓reduceIte]; simpa only [IsMeagre, compl_compl] using hr
  let R : Set (ℕ → Bool) := ⋂ n : ℕ, piece n
  have hR_res : R ∈ residual (ℕ → Bool) := by
    have hRc : IsMeagre Rᶜ := by
      rw [show Rᶜ = ⋃ n : ℕ, (piece n)ᶜ by simp [R, compl_iInter]]
      exact isMeagre_iUnion hpiece_meagre
    rwa [IsMeagre, compl_compl] at hRc
  obtain ⟨F₁, hF₁R, hF₁c, hF₁nc⟩ :=
    exists_isClosed_not_countable_subset_inter_of_mem_residual isOpen_univ univ_nonempty hR_res
  obtain ⟨x, hxF₁, hxB⟩ :=
    isBernsteinSet_eZeroInvariantBernstein.inter_nonempty hF₁c hF₁nc
  obtain ⟨F₂, hF₂R, hF₂c, hF₂nc⟩ := exists_isClosed_not_countable_subset_inter_of_mem_residual
    isOpen_univ univ_nonempty
    (Filter.inter_mem hR_res (TauCeti.countable_setOf_eZero x).isMeagre)
  obtain ⟨y, hyF₂, hyB⟩ :=
    isBernsteinSet_eZeroInvariantBernstein.inter_nonempty hF₂c hF₂nc
  have hf_eq : f ⟨x, hxB⟩ = f ⟨y, hyB⟩ := by
    ext n
    have hx_p := mem_iInter.mp (hF₁R hxF₁).2 n
    have hy_p := mem_iInter.mp (hF₂R hyF₂).2.1 n
    have hS_iff : x ∈ S n ↔ y ∈ S n := by
      dsimp only [piece] at hx_p hy_p; split_ifs at hx_p hy_p <;> simp_all
    have hT_eq : x ∈ T n ↔ y ∈ T n :=
      (hS_agree n ⟨x, hxB⟩).symm.trans (hS_iff.trans (hS_agree n ⟨y, hyB⟩))
    have hf_iff : f ⟨x, hxB⟩ n = true ↔ f ⟨y, hyB⟩ n = true :=
      (hT_iff n ⟨x, hxB⟩).symm.trans (hT_eq.trans (hT_iff n ⟨y, hyB⟩))
    cases hfx : f ⟨x, hxB⟩ n <;> cases hfy : f ⟨y, hyB⟩ n <;> simp_all
  exact (hF₂R hyF₂).2.2 ((hf_red ⟨x, hxB⟩ ⟨y, hyB⟩).mpr hf_eq)

/-- No injective measurable map from Cantor space `ℕ → Bool` into
`Descriptive.eZeroInvariantBernstein` exists (by Lusin–Souslin, Souslin's perfect set theorem, and
total imperfection). -/
theorem not_exists_measurable_injective_eZeroInvariantBernstein :
    ¬ ∃ f : (ℕ → Bool) → eZeroInvariantBernstein, Measurable f ∧ Injective f := by
  rintro ⟨f, hf_meas, hf_inj⟩
  let g : (ℕ → Bool) → (ℕ → Bool) := Subtype.val ∘ f
  have hg_inj : Injective g := Subtype.val_injective.comp hf_inj
  have hrange_ana : AnalyticSet (range g) :=
    ((measurable_subtype_coe.comp hf_meas).measurableEmbedding
      hg_inj).measurableSet_range.analyticSet
  have hrange_unc : ¬ (range g).Countable := fun hcnt ↦ by
    have huniv : (univ : Set (ℕ → Bool)).Countable :=
      (mapsTo_image g univ).countable_of_injOn hg_inj.injOn (by simpa using hcnt)
    have hle : #(ℕ → Bool) ≤ ℵ₀ := by simpa using huniv.le_aleph0
    simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_uzero,
      Cardinal.two_power_aleph0] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  obtain ⟨h, hh_range, hh_cont, hh_inj⟩ :=
    hrange_ana.exists_nat_bool_injection_of_not_countable hrange_unc
  have hcant : (⊥ : Setoid (ℕ → Bool)).HasCantorAntichainOn eZeroInvariantBernstein :=
    Setoid.hasCantorAntichainOn_iff.mpr ⟨h, hh_cont, fun a ↦ by
      obtain ⟨x, hx⟩ := hh_range (mem_range_self a); exact hx ▸ (f x).2,
      fun a b hab hbot ↦ hab (hh_inj hbot)⟩
  obtain ⟨P, hP, hne, hPB, _⟩ := Setoid.hasPerfectAntichainOn_iff.mp hcant.hasPerfectAntichainOn
  exact not_countable_of_perfect_nonempty hP hne
    (isBernsteinSet_eZeroInvariantBernstein.countable_of_isClosed_of_subset hP.closed hPB)

/-- Sharpness (under standard Lean axioms) counterexample (dropping `[StandardBorelSpace X]`): on
  the
subspace
`Descriptive.eZeroInvariantBernstein` of Cantor space `ℕ → Bool`, the countable Borel equivalence
relation `TauCeti.eZero` restricted to `Descriptive.eZeroInvariantBernstein` is neither smooth nor
receives an injective Borel reduction from `TauCeti.eZero`. -/
theorem eZero_subtype_eZeroInvariantBernstein_sharpness :
    (TauCeti.eZero.comap (Subtype.val : eZeroInvariantBernstein → ℕ → Bool)).IsCountableBorel ∧
      ¬ (TauCeti.eZero.comap (Subtype.val : eZeroInvariantBernstein → ℕ → Bool)).IsSmooth ∧
      ¬ ∃ f : (ℕ → Bool) → eZeroInvariantBernstein, Measurable f ∧ Injective f ∧
        ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔
          (TauCeti.eZero.comap (Subtype.val : eZeroInvariantBernstein → ℕ → Bool)) (f a) (f b) :=
  ⟨isCountableBorel_eZero_subtype_eZeroInvariantBernstein,
    not_isSmooth_eZero_subtype_eZeroInvariantBernstein,
    fun ⟨f, hf, hinj, _⟩ ↦ not_exists_measurable_injective_eZeroInvariantBernstein ⟨f, hf, hinj⟩⟩

end StandardBorelSharpness

end Descriptive

namespace Setoid

/-! ### Glimm–Effros dichotomy for continuous countable group actions (in Lean with standard
axioms) -/

section ContinuousGroupAction

private lemma isSmooth_of_continuous_groupAction_isolated {X Γ : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group Γ] (ρ : Γ →* Equiv.Perm X) (hcont : ∀ g : Γ, Continuous (ρ g))
    (E : Setoid X) (hE : ∀ x y : X, E x y ↔ ∃ g : Γ, ρ g x = y)
    (hiso : ∀ x : X, ∃ U : Set X, IsOpen U ∧ U ∩ closure {y : X | E x y} = {x}) :
    E.IsSmooth := by
  classical
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis X
  let Φ : X → (ℕ → Bool) := fun x n ↦ decide (∃ g : Γ, ρ g x ∈ B n)
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun n ↦ by
    have hopen : IsOpen {x : X | ∃ g : Γ, ρ g x ∈ B n} := by
      rw [show {x : X | ∃ g : Γ, ρ g x ∈ B n} = ⋃ g : Γ, (ρ g) ⁻¹' B n by ext x; simp]
      exact isOpen_iUnion fun g ↦ (hB.isOpen ⟨n, rfl⟩).preimage (hcont g)
    rw [show (fun x : X ↦ Φ x n) =
        fun x ↦ if x ∈ {x : X | ∃ g : Γ, ρ g x ∈ B n} then true else false by ext x; simp [Φ]]
    exact Measurable.ite hopen.measurableSet measurable_const measurable_const
  refine isSmooth_iff.mpr ⟨Φ, hΦ_meas, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩⟩
  · obtain ⟨h, rfl⟩ := (hE x y).mp hxy
    ext n; simp only [Φ, decide_eq_decide]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g * h⁻¹, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g * h, ?_⟩⟩
    · rwa [← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    · rw [map_mul, Equiv.Perm.mul_apply]; exact hg
  · obtain ⟨U, hU_open, hU_eq⟩ := hiso x
    have hxU : x ∈ U := (hU_eq.symm ▸ mem_singleton x : x ∈ U ∩ closure {z : X | E x z}).1
    obtain ⟨_, ⟨n, rfl⟩, hxn, hnU⟩ := hB.exists_subset_of_mem_open hxU hU_open
    have hΦy : Φ y n = true := (congr_fun hxy n) ▸ decide_eq_true ⟨1, by simpa using hxn⟩
    obtain ⟨g, hg⟩ := decide_eq_true_eq.mp hΦy
    have hgy_cls : ρ g y ∈ closure {z : X | E x z} := mem_closure_iff.mpr fun W hW hgyW ↦ by
      obtain ⟨_, ⟨m, rfl⟩, hgm, hmW⟩ := hB.exists_subset_of_mem_open hgyW hW
      have hΦxm : Φ x m = true := (congr_fun hxy m) ▸ decide_eq_true ⟨g, hgm⟩
      obtain ⟨h, hh⟩ := decide_eq_true_eq.mp hΦxm
      exact ⟨ρ h x, hmW hh, (hE x (ρ h x)).mpr ⟨h, rfl⟩⟩
    have hmem : ρ g y ∈ U ∩ closure {z : X | E x z} := ⟨hnU hg, hgy_cls⟩
    rw [hU_eq, mem_singleton_iff] at hmem
    exact E.symm ((hE y x).mpr ⟨g, hmem⟩)

private lemma perm_image_closure {F Γ : Type*} [TopologicalSpace F] [Group Γ]
    (σ : Γ →* Equiv.Perm F) (hσ : ∀ g, Continuous (σ g)) (g : Γ) (s : Set F) :
    σ g '' closure s = closure (σ g '' s) :=
  Homeomorph.image_closure
    { toEquiv := σ g
      continuous_toFun := hσ g
      continuous_invFun := by
        change Continuous (⇑(σ g)⁻¹); rw [← map_inv]; exact hσ g⁻¹ } s

private lemma perm_mul_image {F Γ : Type*} [Group Γ] (σ : Γ →* Equiv.Perm F)
    (a b : Γ) (s : Set F) : σ (a * b) '' s = σ a '' (σ b '' s) := by
  rw [← image_comp]
  exact congrArg (· '' s)
    (funext fun x ↦ by rw [Function.comp_apply, map_mul, Equiv.Perm.mul_apply])

private def wordProd {Γ : Type*} [Group Γ] :
    ∀ {n : ℕ}, (Fin n → Γ) → (Fin n → Bool) → Γ
  | 0, _, _ => 1
  | n + 1, γ, s =>
    wordProd (γ ∘ Fin.castSucc) (s ∘ Fin.castSucc) *
      (if s (Fin.last n) then γ (Fin.last n) else 1)

private def prefixProd {Γ : Type*} [Group Γ] (γ : ℕ → Γ) (a : ℕ → Bool) : ℕ → Γ
  | 0 => 1
  | n + 1 => prefixProd γ a n * (if a n then γ n else 1)

private def tailProd {Γ : Type*} [Group Γ] (γ : ℕ → Γ) (a : ℕ → Bool) (N : ℕ) : ℕ → Γ
  | 0 => 1
  | k + 1 => tailProd γ a N k * (if a (N + k) then γ (N + k) else 1)

private lemma prefixProd_eq_wordProd {Γ : Type*} [Group Γ] (γ : ℕ → Γ) (a : ℕ → Bool)
    (n : ℕ) :
    prefixProd γ a n = wordProd (fun i : Fin n ↦ γ i.1) (fun i : Fin n ↦ a i.1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixProd, wordProd, Fin.val_last]; rw [ih]; rfl

private lemma prefixProd_add {Γ : Type*} [Group Γ] (γ : ℕ → Γ) (a : ℕ → Bool) (N k : ℕ) :
    prefixProd γ a (N + k) = prefixProd γ a N * tailProd γ a N k := by
  induction k with
  | zero => simp [tailProd]
  | succ k ih => rw [← add_assoc, prefixProd, tailProd, ih, mul_assoc]

private lemma tailProd_eq_of_forall_ge {Γ : Type*} [Group Γ] (γ : ℕ → Γ) {a b : ℕ → Bool}
    {N : ℕ} (h : ∀ m, N ≤ m → a m = b m) (k : ℕ) :
    tailProd γ a N k = tailProd γ b N k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tailProd, ih, h (N + k) (Nat.le_add_right N k)]

private lemma exists_pos_radius_forall {F ι : Type*} [MetricSpace F] [Finite ι]
    (w₀ : F) (P : ι → Set F) (hP : ∀ i, P i ∈ nhds w₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, Metric.closedBall w₀ r ⊆ P i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, fun i ↦ IsEmpty.elim h i⟩
  | inr _ =>
    have hδ : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall w₀ δ ⊆ P i := fun i ↦ by
      obtain ⟨r, hr, hrP⟩ := Metric.mem_nhds_iff.mp (hP i)
      exact ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrP⟩
    choose δ hδ_pos hδ_sub using hδ
    let := Fintype.ofFinite ι
    let r := Finset.univ.inf' Finset.univ_nonempty δ
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty δ
    exact ⟨r, by dsimp only [r]; rw [hi₀]; exact hδ_pos i₀, fun i ↦
      (Metric.closedBall_subset_closedBall (Finset.inf'_le δ (Finset.mem_univ i))).trans
        (hδ_sub i)⟩

private lemma finite_avoidance_of_no_isolated {F : Type*} [MetricSpace F]
    (hnoiso : ∀ z : F, ∀ V : Set F, IsOpen V → V ≠ {z})
    {V : Set F} (hV_open : IsOpen V) (hV_ne : V.Nonempty) (P : Finset F) :
    (V \ ↑P).Nonempty := by
  classical
  by_contra h
  rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  obtain ⟨z, hzV⟩ := hV_ne
  have hsing : V \ ↑(P.erase z) = {z} := by
    ext w
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_erase, not_and, mem_singleton_iff]
    refine ⟨fun ⟨hwV, hw⟩ ↦ by_contra fun hne ↦ hw hne (h hwV), fun hwu ↦ ?_⟩
    subst hwu; exact ⟨hzV, fun hne _ ↦ hne rfl⟩
  exact hnoiso z (V \ ↑(P.erase z)) (hV_open.sdiff (P.erase z).finite_toSet.isClosed) hsing

private def StepProp {F Γ : Type*} [MetricSpace F] [Group Γ]
    (σ : Γ →* Equiv.Perm F) (δ : ℕ → Γ) (n : ℕ) (V : Set F) (γ : Fin n → Γ)
    (W : Set F) (g : Γ) : Prop :=
  closure W ⊆ V ∧ σ g '' closure W ⊆ V ∧ Disjoint (closure W) (σ g '' closure W) ∧
  (∀ s : Fin n → Bool,
    (∀ x ∈ σ (wordProd γ s) '' closure W, ∀ y ∈ σ (wordProd γ s) '' closure W,
      dist x y ≤ (1 / 2 : ℝ) ^ (n + 1)) ∧
    (∀ x ∈ σ (wordProd γ s * g) '' closure W, ∀ y ∈ σ (wordProd γ s * g) '' closure W,
      dist x y ≤ (1 / 2 : ℝ) ^ (n + 1))) ∧
  (∀ (k : Fin (n + 1)) (s t : Fin n → Bool),
    Disjoint (σ (δ k) '' (σ (wordProd γ s) '' closure W))
      (σ (wordProd γ t * g) '' closure W) ∧
    Disjoint (σ (δ k) '' (σ (wordProd γ t * g) '' closure W))
      (σ (wordProd γ s) '' closure W))

private lemma step_cantorScheme {F Γ : Type*} [MetricSpace F] [Group Γ]
    (σ : Γ →* Equiv.Perm F) (hσ : ∀ g, Continuous (σ g)) (x₀ : F)
    (hdense : Dense {z : F | ∃ g : Γ, σ g x₀ = z})
    (hnoiso : ∀ z : F, ∀ V : Set F, IsOpen V → V ≠ {z}) (δ : ℕ → Γ)
    (n : ℕ) (V : Set F) (hV_open : IsOpen V) (hV_ne : V.Nonempty) (γ : Fin n → Γ) :
    ∃ (W : Set F) (g : Γ), IsOpen W ∧ W.Nonempty ∧ StepProp σ δ n V γ W g := by
  classical
  obtain ⟨w₀, hw₀V, ⟨g₀, hg₀⟩⟩ := hdense.inter_open_nonempty V hV_open hV_ne
  have hdense_w₀ : Dense {z : F | ∃ g : Γ, σ g w₀ = z} := by
    have heq : {z : F | ∃ g : Γ, σ g w₀ = z} = {z : F | ∃ g : Γ, σ g x₀ = z} := Set.ext fun z ↦
      ⟨fun ⟨g, hg⟩ ↦ ⟨g * g₀, by rwa [map_mul, Equiv.Perm.mul_apply, hg₀]⟩,
       fun ⟨g, hg⟩ ↦ ⟨g * g₀⁻¹, by
         rwa [← hg₀, ← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]⟩⟩
    rw [heq]; exact hdense
  let S : Finset Γ := insert 1
    ((Finset.univ.image fun p : Fin (n + 1) × (Fin n → Bool) × (Fin n → Bool) ↦
        (wordProd γ p.2.2)⁻¹ * δ p.1 * wordProd γ p.2.1) ∪
      (Finset.univ.image fun p : Fin (n + 1) × (Fin n → Bool) × (Fin n → Bool) ↦
        (wordProd γ p.2.2)⁻¹ * (δ p.1)⁻¹ * wordProd γ p.2.1))
  let P : Finset F := S.image fun h ↦ σ h w₀
  obtain ⟨y, ⟨hyV, hyP⟩, ⟨g, rfl⟩⟩ := hdense_w₀.inter_open_nonempty (V \ ↑P)
    (hV_open.sdiff P.finite_toSet.isClosed) (finite_avoidance_of_no_isolated hnoiso hV_open hV_ne P)
  have hne_S : ∀ h ∈ S, σ g w₀ ≠ σ h w₀ := fun h hh heq ↦
    hyP (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨h, hh, heq.symm⟩))
  let Cond := Bool ⊕ ((Fin n → Bool) × Bool) ⊕ (S × Bool)
  let condSet : Cond → Set F
    | Sum.inl false => V
    | Sum.inl true => (σ g) ⁻¹' V
    | Sum.inr (Sum.inl (s, b)) =>
      let h := wordProd γ s * (if b then g else 1)
      (σ h) ⁻¹' Metric.ball (σ h w₀) ((1 / 2 : ℝ) ^ (n + 2))
    | Sum.inr (Sum.inr (h, b)) =>
      let u := if b then g else h.1
      (σ u) ⁻¹' Metric.ball (σ u w₀) (dist (σ g w₀) (σ h.1 w₀) / 3)
  obtain ⟨r, hr, hsub⟩ := exists_pos_radius_forall w₀ condSet fun i ↦ by
    rcases i with (⟨⟩ | ⟨⟩) | ⟨s, b⟩ | ⟨⟨h, hh⟩, ⟨⟩ | ⟨⟩⟩
    · exact hV_open.mem_nhds hw₀V
    · exact (hσ g).continuousAt.preimage_mem_nhds (hV_open.mem_nhds hyV)
    · exact (hσ _).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
    · exact (hσ h).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ (div_pos (dist_pos.mpr (hne_S h hh)) (by norm_num)))
    · exact (hσ g).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ (div_pos (dist_pos.mpr (hne_S h hh)) (by norm_num)))
  let W : Set F := Metric.ball w₀ r
  have hcls : ∀ i, closure W ⊆ condSet i := fun i ↦
    Metric.closure_ball_subset_closedBall.trans (hsub i)
  have hdiam : ∀ (s : Fin n → Bool) (b : Bool),
      ∀ x ∈ σ (wordProd γ s * (if b then g else 1)) '' closure W,
      ∀ y ∈ σ (wordProd γ s * (if b then g else 1)) '' closure W,
        dist x y ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rintro s b _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    have hsub' := hcls (Sum.inr (Sum.inl (s, b)))
    have hd1 : dist (σ _ x₁) (σ _ w₀) < (1 / 2 : ℝ) ^ (n + 2) := Metric.mem_ball.mp (hsub' hx₁)
    have hd2 : dist (σ _ w₀) (σ _ x₂) < (1 / 2 : ℝ) ^ (n + 2) :=
      (dist_comm _ _).trans_lt (Metric.mem_ball.mp (hsub' hx₂))
    calc dist (σ _ x₁) (σ _ x₂)
        ≤ dist (σ _ x₁) (σ _ w₀) + dist (σ _ w₀) (σ _ x₂) := dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) := le_of_lt (add_lt_add hd1 hd2)
      _ = (1 / 2 : ℝ) ^ (n + 1) := by ring
  have hdisj_S : ∀ h ∈ S, Disjoint (σ g '' closure W) (σ h '' closure W) := fun h hh ↦ by
    rw [Set.disjoint_left]
    rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx_eq⟩
    have hd1 : dist (σ g w₀) (σ g x₁) < dist (σ g w₀) (σ h w₀) / 3 := by
      rw [dist_comm]; exact Metric.mem_ball.mp (hcls (Sum.inr (Sum.inr (⟨h, hh⟩, true))) hx₁)
    have hd2 : dist (σ h x₂) (σ h w₀) < dist (σ g w₀) (σ h w₀) / 3 :=
      Metric.mem_ball.mp (hcls (Sum.inr (Sum.inr (⟨h, hh⟩, false))) hx₂)
    have htri : dist (σ g w₀) (σ h w₀) ≤
        dist (σ g w₀) (σ g x₁) + dist (σ h x₂) (σ h w₀) :=
      (dist_triangle (σ g w₀) (σ g x₁) (σ h w₀)).trans_eq (by rw [hx_eq])
    have hpos : 0 < dist (σ g w₀) (σ h w₀) := dist_pos.mpr (hne_S h hh)
    linarith
  have hdisj_mul : ∀ (a b c : Γ), Disjoint (σ b '' closure W) (σ c '' closure W) →
      Disjoint (σ (a * b) '' closure W) (σ (a * c) '' closure W) := fun a b c hbc ↦ by
    rw [perm_mul_image, perm_mul_image, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact Set.disjoint_left.mp hbc hx (((σ a).injective hyx) ▸ hy)
  refine ⟨W, g, Metric.isOpen_ball, Metric.nonempty_ball.mpr hr, hcls (Sum.inl false),
    image_subset_iff.mpr (hcls (Sum.inl true)),
    by simpa using (hdisj_S 1 (Finset.mem_insert_self 1 _)).symm,
    fun s ↦ ⟨by simpa using hdiam s false, by simpa using hdiam s true⟩, fun k s t ↦ ?_⟩
  have hS1 : (wordProd γ t)⁻¹ * δ k * wordProd γ s ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨k, s, t⟩, Finset.mem_univ _, rfl⟩))
  have hS2 : (wordProd γ t)⁻¹ * (δ k)⁻¹ * wordProd γ s ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨k, s, t⟩, Finset.mem_univ _, rfl⟩))
  refine ⟨?_, ?_⟩
  · have hd := (hdisj_mul (wordProd γ t) g ((wordProd γ t)⁻¹ * δ k * wordProd γ s)
      (hdisj_S _ hS1)).symm
    rwa [show wordProd γ t * ((wordProd γ t)⁻¹ * δ k * wordProd γ s) = δ k * wordProd γ s by
      group, perm_mul_image] at hd
  · have hd := hdisj_mul (δ k * wordProd γ t) g
      ((wordProd γ t)⁻¹ * (δ k)⁻¹ * wordProd γ s) (hdisj_S _ hS2)
    rwa [show δ k * wordProd γ t * g = δ k * (wordProd γ t * g) by group,
      show δ k * wordProd γ t * ((wordProd γ t)⁻¹ * (δ k)⁻¹ * wordProd γ s) =
        wordProd γ s by group, perm_mul_image] at hd

section CantorScheme

variable {F Γ : Type*} [MetricSpace F] [Group Γ]
  (σ : Γ →* Equiv.Perm F) (hσ : ∀ g, Continuous (σ g)) (x₀ : F)
  (hdense : Dense {z : F | ∃ g : Γ, σ g x₀ = z})
  (hnoiso : ∀ z : F, ∀ V : Set F, IsOpen V → V ≠ {z}) (δ : ℕ → Γ)

private noncomputable def cantorState :
    ∀ n : ℕ, { p : Set F × (Fin n → Γ) // IsOpen p.1 ∧ p.1.Nonempty }
  | 0 => ⟨(Metric.ball x₀ (1 / 2), Fin.elim0), Metric.isOpen_ball,
      Metric.nonempty_ball.mpr (by norm_num)⟩
  | n + 1 =>
    let prev := cantorState n
    let hex := step_cantorScheme σ hσ x₀ hdense hnoiso δ n prev.1.1 prev.2.1 prev.2.2 prev.1.2
    ⟨(hex.choose, Fin.snoc (α := fun _ ↦ Γ) prev.1.2 hex.choose_spec.choose),
      hex.choose_spec.choose_spec.1, hex.choose_spec.choose_spec.2.1⟩

private noncomputable def cantorV (n : ℕ) : Set F :=
  (cantorState σ hσ x₀ hdense hnoiso δ n).1.1

private noncomputable def cantorGammaFin (n : ℕ) : Fin n → Γ :=
  (cantorState σ hσ x₀ hdense hnoiso δ n).1.2

private noncomputable def cantorGamma (n : ℕ) : Γ :=
  cantorGammaFin σ hσ x₀ hdense hnoiso δ (n + 1) (Fin.last n)

private lemma cantorGammaFin_eq (n : ℕ) :
    cantorGammaFin σ hσ x₀ hdense hnoiso δ n =
      fun i : Fin n ↦ cantorGamma σ hσ x₀ hdense hnoiso δ i.1 := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    have hsnoc : cantorGammaFin σ hσ x₀ hdense hnoiso δ (n + 1) =
        Fin.snoc (α := fun _ ↦ Γ) (cantorGammaFin σ hσ x₀ hdense hnoiso δ n)
          (cantorGamma σ hσ x₀ hdense hnoiso δ n) := by
      simp [cantorGamma, cantorGammaFin, cantorState, Fin.snoc_last]
    rw [hsnoc]; ext i
    induction i using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast j => simp [Fin.snoc_castSucc, ih]

private lemma cantorStep_spec (n : ℕ) :
    StepProp σ δ n (cantorV σ hσ x₀ hdense hnoiso δ n)
      (cantorGammaFin σ hσ x₀ hdense hnoiso δ n)
      (cantorV σ hσ x₀ hdense hnoiso δ (n + 1))
      (cantorGamma σ hσ x₀ hdense hnoiso δ n) := by
  let prev := cantorState σ hσ x₀ hdense hnoiso δ n
  let hex := step_cantorScheme σ hσ x₀ hdense hnoiso δ n prev.1.1 prev.2.1 prev.2.2 prev.1.2
  have hg : cantorGamma σ hσ x₀ hdense hnoiso δ n = hex.choose_spec.choose := by
    simp [cantorGamma, cantorGammaFin, cantorState, Fin.snoc_last]
  rw [hg]
  exact hex.choose_spec.choose_spec.2.2

private noncomputable def cantorCell (a : ℕ → Bool) (n : ℕ) : Set F :=
  σ (prefixProd (cantorGamma σ hσ x₀ hdense hnoiso δ) a n) ''
    closure (cantorV σ hσ x₀ hdense hnoiso δ n)

private lemma cantorCell_antitone (a : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    cantorCell σ hσ x₀ hdense hnoiso δ a n ⊆
      cantorCell σ hσ x₀ hdense hnoiso δ a m := by
  induction hmn with
  | refl => exact Subset.rfl
  | @step k _ ih =>
    refine Subset.trans ?_ ih
    dsimp only [cantorCell]; rw [prefixProd, perm_mul_image]
    refine image_mono ?_
    have hsp := cantorStep_spec σ hσ x₀ hdense hnoiso δ k
    cases ha : a k
    · simp only [Bool.false_eq_true, ↓reduceIte, map_one, Equiv.Perm.coe_one, image_id]
      exact hsp.1.trans subset_closure
    · simp only [↓reduceIte]; exact hsp.2.1.trans subset_closure

private lemma cantorCell_diam (a : ℕ → Bool) (n : ℕ) :
    ∀ x ∈ cantorCell σ hσ x₀ hdense hnoiso δ a n,
    ∀ y ∈ cantorCell σ hσ x₀ hdense hnoiso δ a n, dist x y ≤ (1 / 2 : ℝ) ^ n := by
  cases n with
  | zero =>
    intro x hx y hy
    have h0 : cantorCell σ hσ x₀ hdense hnoiso δ a 0 = closure (Metric.ball x₀ (1 / 2)) := by
      simp [cantorCell, prefixProd, cantorV, cantorState]
    rw [h0] at hx hy
    have hx' := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
    have hy' := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy)
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hx' hy'
      _ = (1 / 2 : ℝ) ^ 0 := by norm_num
  | succ n =>
    dsimp only [cantorCell]
    rw [prefixProd, prefixProd_eq_wordProd, ← cantorGammaFin_eq]
    have hsp := (cantorStep_spec σ hσ x₀ hdense hnoiso δ n).2.2.2.1 (fun i : Fin n ↦ a i.1)
    cases ha : a n
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]; exact hsp.1
    · simp only [↓reduceIte]; exact hsp.2

private lemma exists_cantorLimitMap [CompleteSpace F] :
    ∃ f : (ℕ → Bool) → F, Continuous f ∧ Injective f ∧
      ∀ a n, f a ∈ cantorCell σ hσ x₀ hdense hnoiso δ a n := by
  classical
  let γSeq := cantorGamma σ hσ x₀ hdense hnoiso δ
  let pick (a : ℕ → Bool) (n : ℕ) : F :=
    σ (prefixProd γSeq a n) (cantorState σ hσ x₀ hdense hnoiso δ n).2.2.some
  have hmem : ∀ a k, pick a k ∈ cantorCell σ hσ x₀ hdense hnoiso δ a k := fun a k ↦
    ⟨_, subset_closure (cantorState σ hσ x₀ hdense hnoiso δ k).2.2.some_mem, rfl⟩
  have hcauchy : ∀ a, CauchySeq (pick a) := fun a ↦ Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨N, fun m hm n hn ↦ (cantorCell_diam σ hσ x₀ hdense hnoiso δ a N _
      (cantorCell_antitone σ hσ x₀ hdense hnoiso δ a hm (hmem a m)) _
      (cantorCell_antitone σ hσ x₀ hdense hnoiso δ a hn (hmem a n))).trans_lt hN⟩
  let f : (ℕ → Bool) → F := fun a ↦ (cauchySeq_tendsto_of_complete (hcauchy a)).choose
  have hf_mem : ∀ a n, f a ∈ cantorCell σ hσ x₀ hdense hnoiso δ a n := fun a n ↦ by
    have hclosed : IsClosed (cantorCell σ hσ x₀ hdense hnoiso δ a n) := by
      dsimp only [cantorCell]; rw [perm_image_closure σ hσ]; exact isClosed_closure
    exact hclosed.mem_of_tendsto (cauchySeq_tendsto_of_complete (hcauchy a)).choose_spec
      (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦
        cantorCell_antitone σ hσ x₀ hdense hnoiso δ a hm (hmem a m)⟩)
  refine ⟨f, continuous_iff_continuousAt.mpr fun a ↦ ?_, fun a b hfab ↦ ?_, hf_mem⟩
  · change Tendsto f (nhds a) (nhds (f a))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hnhds : {b : ℕ → Bool | ∀ i : Fin N, b i.1 = a i.1} ∈ nhds a := by
      rw [show {b : ℕ → Bool | ∀ i : Fin N, b i.1 = a i.1} =
          ⋂ i : Fin N, (fun b : ℕ → Bool ↦ b i.1) ⁻¹' {a i.1} by ext b; simp]
      exact Filter.iInter_mem.mpr fun i ↦
        (continuous_apply i.1).continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl)
    refine Filter.mem_of_superset hnhds fun b hb ↦ ?_
    have hcell : cantorCell σ hσ x₀ hdense hnoiso δ b N =
        cantorCell σ hσ x₀ hdense hnoiso δ a N := by
      dsimp only [cantorCell]
      rw [prefixProd_eq_wordProd, prefixProd_eq_wordProd,
        show (fun i : Fin N ↦ b i.1) = fun i : Fin N ↦ a i.1 from funext fun i ↦ hb i]
    exact (cantorCell_diam σ hσ x₀ hdense hnoiso δ a N _ (hcell ▸ hf_mem b N) _
      (hf_mem a N)).trans_lt hN
  · by_contra hne
    have hex : ∃ n, a n ≠ b n := Function.ne_iff.mp hne
    let n := Nat.find hex
    have hpre : prefixProd γSeq a n = prefixProd γSeq b n := by
      rw [prefixProd_eq_wordProd, prefixProd_eq_wordProd]
      exact congrArg _ (funext fun i ↦ by_contra fun hne' ↦ Nat.find_min hex i.2 hne')
    have hfa := hf_mem a (n + 1); have hfb := hf_mem b (n + 1)
    dsimp only [cantorCell] at hfa hfb; rw [prefixProd] at hfa hfb; rw [← hpre] at hfb
    have hdisj : Disjoint
        (σ (prefixProd γSeq a n) '' closure (cantorV σ hσ x₀ hdense hnoiso δ (n + 1)))
        (σ (prefixProd γSeq a n * γSeq n) ''
          closure (cantorV σ hσ x₀ hdense hnoiso δ (n + 1))) := by
      rw [perm_mul_image, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact Set.disjoint_left.mp (cantorStep_spec σ hσ x₀ hdense hnoiso δ n).2.2.1
        hx (((σ _).injective hyx) ▸ hy)
    cases ha : a n <;> cases hb : b n
    · exact Nat.find_spec hex (ha.trans hb.symm)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, mul_one] at hfa
      simp only [hb, ↓reduceIte] at hfb; exact Set.disjoint_left.mp hdisj hfa (hfab ▸ hfb)
    · simp only [ha, ↓reduceIte] at hfa
      simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_one] at hfb
      exact Set.disjoint_left.mp hdisj hfb (hfab ▸ hfa)
    · exact Nat.find_spec hex (ha.trans hb.symm)

end CantorScheme

private lemma exists_continuous_cantor_eZero_of_dense_orbit {F Γ : Type*}
    [MetricSpace F] [CompleteSpace F] [Group Γ] [Countable Γ]
    (σ : Γ →* Equiv.Perm F) (hσ : ∀ g, Continuous (σ g)) (x₀ : F)
    (hdense : Dense {z : F | ∃ g : Γ, σ g x₀ = z})
    (hnoiso : ∀ z : F, ∀ V : Set F, IsOpen V → V ≠ {z}) :
    ∃ f : (ℕ → Bool) → F, Continuous f ∧ Injective f ∧
      ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ ∃ g : Γ, σ g (f a) = f b := by
  have : Nonempty Γ := ⟨1⟩
  obtain ⟨δ, hδ⟩ := exists_surjective_nat Γ
  let γSeq := cantorGamma σ hσ x₀ hdense hnoiso δ
  obtain ⟨f, hf_cont, hf_inj, hf_mem⟩ := exists_cantorLimitMap σ hσ x₀ hdense hnoiso δ
  refine ⟨f, hf_cont, hf_inj, fun a b ↦ ⟨fun hab ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (TauCeti.eZero_iff.mp hab)
    let g := prefixProd γSeq b N * (prefixProd γSeq a N)⁻¹
    refine ⟨g, eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      dist_nonneg)⟩
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow : (1 / 2 : ℝ) ^ (N + k) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left k N)
    have hfa := hf_mem a (N + k)
    dsimp only [cantorCell] at hfa; rw [prefixProd_add] at hfa
    have hσg_fa : σ g (f a) ∈ cantorCell σ hσ x₀ hdense hnoiso δ b (N + k) := by
      dsimp only [cantorCell]
      rw [prefixProd_add, ← tailProd_eq_of_forall_ge γSeq hN k]
      obtain ⟨z, hz, hza⟩ := hfa
      refine ⟨z, hz, ?_⟩
      rw [← hza, ← Equiv.Perm.mul_apply, ← map_mul]; congr 2; dsimp only [g, γSeq]; group
    have hle :=
      cantorCell_diam σ hσ x₀ hdense hnoiso δ b (N + k) _ hσg_fa _ (hf_mem b (N + k))
    linarith
  · by_contra hnot
    rw [TauCeti.eZero_iff, Filter.eventually_atTop] at hnot; push Not at hnot
    obtain ⟨k, hk⟩ := hδ g
    obtain ⟨n, hkn, hn_ne⟩ := hnot k
    have hfa := hf_mem a (n + 1); have hfb := hf_mem b (n + 1)
    dsimp only [cantorCell] at hfa hfb
    rw [prefixProd, prefixProd_eq_wordProd, ← cantorGammaFin_eq] at hfa hfb
    have hdisj :=
      (cantorStep_spec σ hσ x₀ hdense hnoiso δ n).2.2.2.2 ⟨k, Nat.lt_succ_of_le hkn⟩
    cases ha : a n <;> cases hb : b n
    · exact hn_ne (ha.trans hb.symm)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, mul_one] at hfa
      simp only [hb, ↓reduceIte] at hfb
      exact Set.disjoint_left.mp (hdisj (fun i ↦ a i.1) (fun i ↦ b i.1)).1
        ⟨f a, hfa, hk ▸ hg⟩ hfb
    · simp only [ha, ↓reduceIte] at hfa
      simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_one] at hfb
      exact Set.disjoint_left.mp (hdisj (fun i ↦ b i.1) (fun i ↦ a i.1)).2
        ⟨f a, hfa, hk ▸ hg⟩ hfb
    · exact hn_ne (ha.trans hb.symm)

/-- **Glimm–Effros Dichotomy for Continuous Group Actions (in $\mathrm{ZFC}$, formalized in standard
Lean axioms)**: for any
continuous action `ρ : Γ →* Equiv.Perm X` of a countable group `Γ` on a Polish space `X`
generating an equivalence relation `E`, either `E` is smooth (`E.IsSmooth`) or else `TauCeti.eZero`
reduces to `E` via a continuous injective map `f : (ℕ → Bool) → X`. -/
theorem glimm_effros_dichotomy_of_continuous_groupAction {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {Γ : Type*} [Group Γ] [Countable Γ]
    (ρ : Γ →* Equiv.Perm X) (hcont : ∀ g : Γ, Continuous (ρ g))
    (E : Setoid X) (hE : ∀ x y : X, E x y ↔ ∃ g : Γ, ρ g x = y) :
    E.IsSmooth ∨
      ∃ f : (ℕ → Bool) → X, Continuous f ∧ Injective f ∧
        ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ E (f a) (f b) := by
  by_cases hX : IsEmpty X
  · exact Or.inl
      (isSmooth_iff.mpr ⟨isEmptyElim, measurable_of_countable _, fun x ↦ isEmptyElim x⟩)
  rw [not_isEmpty_iff] at hX
  by_cases hiso : ∀ x : X, ∃ U : Set X, IsOpen U ∧ U ∩ closure {y : X | E x y} = {x}
  · exact Or.inl (isSmooth_of_continuous_groupAction_isolated ρ hcont E hE hiso)
  push Not at hiso
  obtain ⟨x₀, hx₀⟩ := hiso
  let F : Set X := closure {y : X | E x₀ y}
  have : PolishSpace F := isClosed_closure.polishSpace
  let := TopologicalSpace.upgradeIsCompletelyMetrizable F
  have hF_inv : ∀ g : Γ, ∀ z ∈ F, ρ g z ∈ F := fun g z hz ↦ by
    have himg : ρ g '' {y : X | E x₀ y} = {y : X | E x₀ y} := Set.ext fun y ↦
      ⟨fun ⟨w, hw, hwy⟩ ↦ let ⟨h, hw⟩ := (hE x₀ w).mp hw
        (hE x₀ y).mpr ⟨g * h, by rw [map_mul, Equiv.Perm.mul_apply, hw, hwy]⟩,
       fun hy ↦ let ⟨h, hy⟩ := (hE x₀ y).mp hy
        ⟨ρ g⁻¹ y, (hE x₀ _).mpr ⟨g⁻¹ * h, by rw [map_mul, Equiv.Perm.mul_apply, hy]⟩, by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
          rfl⟩⟩
    have hmem : ρ g z ∈ ρ g '' F := ⟨z, hz, rfl⟩
    rwa [perm_image_closure ρ hcont g {y : X | E x₀ y}, himg] at hmem
  let σ : Γ →* Equiv.Perm F :=
    { toFun := fun g ↦
        ⟨fun z ↦ ⟨ρ g z.1, hF_inv g z.1 z.2⟩, fun z ↦ ⟨ρ g⁻¹ z.1, hF_inv g⁻¹ z.1 z.2⟩,
         fun z ↦ Subtype.ext (by
           change ρ g⁻¹ (ρ g z.1) = z.1
           rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl),
         fun z ↦ Subtype.ext (by
           change ρ g (ρ g⁻¹ z.1) = z.1
           rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)⟩
      map_one' := by ext z; simp
      map_mul' := fun g₁ g₂ ↦ by ext z; simp [Equiv.Perm.mul_apply] }
  have hσ_cont : ∀ g : Γ, Continuous (σ g) := fun g ↦
    Continuous.subtype_mk ((hcont g).comp continuous_subtype_val) _
  let x₀F : F := ⟨x₀, subset_closure (E.refl x₀)⟩
  have hdense : Dense {z : F | ∃ g : Γ, σ g x₀F = z} :=
    dense_iff_inter_open.mpr fun V hV ⟨z, hz⟩ ↦ by
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨y, hyU, hyE⟩ := mem_closure_iff.mp z.2 U hU hz
    obtain ⟨g, rfl⟩ := (hE x₀ y).mp hyE
    exact ⟨σ g x₀F, hyU, ⟨g, rfl⟩⟩
  have hnoiso : ∀ z : F, ∀ V : Set F, IsOpen V → V ≠ {z} := fun z V hV_open hV_eq ↦ by
    obtain ⟨w, hwV, ⟨g, hg⟩⟩ :=
      hdense.inter_open_nonempty V hV_open (hV_eq ▸ singleton_nonempty z)
    have hzg : σ g x₀F = z := hg.trans (by rwa [hV_eq, mem_singleton_iff] at hwV)
    have hpre : (σ g) ⁻¹' V = {x₀F} := by
      ext u; rw [mem_preimage, hV_eq, mem_singleton_iff, mem_singleton_iff, ← hzg]
      exact (σ g).injective.eq_iff
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (hpre ▸ hV_open.preimage (hσ_cont g))
    refine hx₀ U hU_open (Set.ext fun y ↦ ⟨fun ⟨hyU, hyF⟩ ↦ ?_, fun hy ↦ ?_⟩)
    · have hmem : (⟨y, hyF⟩ : F) ∈ Subtype.val ⁻¹' U := hyU
      rw [hU_eq, mem_singleton_iff] at hmem; exact congrArg Subtype.val hmem
    · subst hy
      have hmem : x₀F ∈ ({x₀F} : Set F) := rfl
      rw [← hU_eq] at hmem; exact ⟨hmem, x₀F.2⟩
  obtain ⟨fF, hfF_cont, hfF_inj, hfF_rel⟩ :=
    exists_continuous_cantor_eZero_of_dense_orbit σ hσ_cont x₀F hdense hnoiso
  refine Or.inr ⟨Subtype.val ∘ fF, continuous_subtype_val.comp hfF_cont,
    Subtype.val_injective.comp hfF_inj, fun a b ↦ (hfF_rel a b).trans ?_⟩
  exact ⟨fun ⟨g, hg⟩ ↦ (hE _ _).mpr ⟨g, congrArg Subtype.val hg⟩,
    fun h ↦ let ⟨g, hg⟩ := (hE _ _).mp h; ⟨g, Subtype.ext hg⟩⟩

end ContinuousGroupAction

/-! ### Glimm–Effros dichotomy for countable Borel equivalence relations (in Lean with standard
axioms) -/

section CountableBorelGlimmEffros

/-- **Glimm–Effros Dichotomy for Countable Borel Equivalence Relations (in $\mathrm{ZFC}$,
formalized under standard Lean axioms)**:
every countable Borel equivalence relation `E` on a standard Borel space `X` is either smooth
(`E.IsSmooth`) or admits an injective Borel reduction from `TauCeti.eZero`. -/
theorem IsCountableBorel.glimm_effros_dichotomy {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsCountableBorel) :
    E.IsSmooth ∨
      ∃ f : (ℕ → Bool) → X, Measurable f ∧ Injective f ∧
        ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ E (f a) (f b) := by
  obtain ⟨τ, ρ, _, hτ_borel, hρ_cont, hρ_rel⟩ :=
    hE.exists_polishSpace_continuous_freeGroup_action
  let := τ; have : BorelSpace X := ⟨hτ_borel⟩
  exact (glimm_effros_dichotomy_of_continuous_groupAction ρ hρ_cont E hρ_rel).imp_right
    fun ⟨f, hc, hi, hr⟩ ↦ ⟨f, hc.measurable, hi, hr⟩

/-- A countable Borel equivalence relation on a standard Borel space is non-smooth iff it admits
an injective Borel reduction from `TauCeti.eZero`. -/
theorem IsCountableBorel.not_isSmooth_iff_exists_injective_borelReduction_eZero
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}
    (hE : E.IsCountableBorel) :
    ¬ E.IsSmooth ↔
      ∃ f : (ℕ → Bool) → X, Measurable f ∧ Injective f ∧
        ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ E (f a) (f b) :=
  ⟨fun hns ↦ hE.glimm_effros_dichotomy.resolve_left hns,
    not_isSmooth_of_exists_injective_borelReduction_eZero⟩

/-- A countable Borel equivalence relation on a standard Borel space is smooth iff it admits no
injective Borel reduction from `TauCeti.eZero`. -/
theorem IsCountableBorel.isSmooth_iff_not_exists_injective_borelReduction_eZero
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}
    (hE : E.IsCountableBorel) :
    E.IsSmooth ↔
      ¬ ∃ f : (ℕ → Bool) → X, Measurable f ∧ Injective f ∧
        ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ E (f a) (f b) :=
  (not_iff_comm.mp hE.not_isSmooth_iff_exists_injective_borelReduction_eZero).symm

/-- A countable Borel equivalence relation on a standard Borel space is non-smooth iff
`TauCeti.eZero` Borel-embeds into it (`TauCeti.eZero.BorelEmbeddable E`). -/
theorem IsCountableBorel.not_isSmooth_iff_borelEmbeddable_eZero
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}
    (hE : E.IsCountableBorel) :
    ¬ E.IsSmooth ↔ TauCeti.eZero.BorelEmbeddable E :=
  hE.not_isSmooth_iff_exists_injective_borelReduction_eZero.trans borelEmbeddable_iff.symm

/-- A non-smooth countable Borel equivalence relation on a standard Borel space receives a Borel
reduction from `TauCeti.eZero`. -/
theorem IsCountableBorel.not_isSmooth_implies_borelReducible_eZero
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}
    (hE : E.IsCountableBorel) (hns : ¬ E.IsSmooth) : TauCeti.eZero.BorelReducible E :=
  (hE.not_isSmooth_iff_borelEmbeddable_eZero.mp hns).borelReducible

/-- A countable Borel equivalence relation on a standard Borel space is non-smooth iff
`TauCeti.eZero` is Borel reducible to it. -/
theorem IsCountableBorel.not_isSmooth_iff_borelReducible_eZero
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}
    (hE : E.IsCountableBorel) :
    ¬ E.IsSmooth ↔ TauCeti.eZero.BorelReducible E :=
  ⟨hE.not_isSmooth_implies_borelReducible_eZero, TauCeti.not_isSmooth_of_borelReducible_eZero⟩

/-- A countable Borel equivalence relation on a standard Borel space is smooth iff
`TauCeti.eZero` is not Borel reducible to it. -/
theorem IsCountableBorel.isSmooth_iff_not_borelReducible_eZero
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}
    (hE : E.IsCountableBorel) :
    E.IsSmooth ↔ ¬ TauCeti.eZero.BorelReducible E :=
  (not_iff_comm.mp hE.not_isSmooth_iff_borelReducible_eZero).symm

/-- For a countable Borel equivalence relation on a standard Borel space, `TauCeti.eZero` is Borel
reducible to `E` iff `TauCeti.eZero` admits an injective Borel reduction to `E`. -/
theorem IsCountableBorel.borelReducible_eZero_iff_exists_injective_borelReduction_eZero
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}
    (hE : E.IsCountableBorel) :
    TauCeti.eZero.BorelReducible E ↔
      ∃ f : (ℕ → Bool) → X, Measurable f ∧ Injective f ∧
        ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ E (f a) (f b) :=
  hE.not_isSmooth_iff_borelReducible_eZero.symm.trans
    hE.not_isSmooth_iff_exists_injective_borelReduction_eZero

/-- A non-smooth countable Borel equivalence relation on a standard Borel space receives a reduction
from `TauCeti.eZero` via a `MeasurableEmbedding`. -/
theorem IsCountableBorel.exists_measurableEmbedding_eZero_of_not_isSmooth
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}
    (hE : E.IsCountableBorel) (hns : ¬ E.IsSmooth) :
    ∃ f : (ℕ → Bool) → X, MeasurableEmbedding f ∧
      ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ E (f a) (f b) :=
  let ⟨f, hfm, hfi, hfE⟩ := hE.not_isSmooth_iff_exists_injective_borelReduction_eZero.mp hns
  ⟨f, hfm.measurableEmbedding hfi, hfE⟩

/-- **The Glimm–Effros Dichotomy on Polish spaces**: every countable Borel equivalence relation on
a Polish space with its Borel σ-algebra is either smooth or admits an injective Borel reduction
from `TauCeti.eZero`. -/
theorem IsCountableBorel.glimm_effros_dichotomy_polish
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Setoid X} (hE : E.IsCountableBorel) :
    E.IsSmooth ∨
      ∃ f : (ℕ → Bool) → X, Measurable f ∧ Injective f ∧
        ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ E (f a) (f b) :=
  hE.glimm_effros_dichotomy

end CountableBorelGlimmEffros

end Setoid
