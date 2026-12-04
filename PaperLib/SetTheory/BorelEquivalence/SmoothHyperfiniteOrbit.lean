/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Universal.RelationAlgebra.Basic
public import PaperLib.SetTheory.BorelEquivalence.BorelReducibilityBridge
public import PaperLib.SetTheory.Descriptive.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic

import PaperLib.SetTheory.BorelEquivalence.HyperfiniteFeldmanMoore
import PaperLib.SetTheory.Descriptive.BorelHomomorphism
import PaperLib.SetTheory.Descriptive.FeldmanMoore
import PaperLib.SetTheory.Descriptive.GlimmEffros
import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence
import PaperLib.SetTheory.Descriptive.ShiftTailEquivalence
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.SetTheory.Descriptive.ClosedEquivalence

/-!
# Borel Reducibility Preorder, Smoothness, $E_0$, Disjoint Unions, and Feldman–Moore

This module complements `TauCeti.SetTheory.Descriptive` and `PaperLib.SetTheory.Descriptive`
under standard Lean axioms:

1. **Borel reducibility preorder and smoothness characterizations**:
   strict order relation `setoidBorelReduciblePreorder_lt` for the canonical preorder
   `setoidBorelReduciblePreorder` on `Setoid X`, same-universe quotient equicardinality
   (`borelBireducible_mk_quotient_eq`), invariance of smoothness under bireducibility
   (`isSmooth_iff_of_borelBireducible`), reducibility to equality on `ℝ`
   (`isSmooth_iff_borelReducible_bot_real`), and the Polish Borel smoothness unification summary
   (`isSmooth_unification_summary`).
2. **Eventual equality `E₀`, explicit closed finite stages, and generic ergodicity**:
   coordinate-tail characterization `eZero_iff_exists`, explicit finite Borel exhaustion stages
   `eZeroStage` with closed graphs, coin-flip Baire zero–one law `eZero_baireZeroOne_of_invariant`,
   and generic ergodicity for Borel maps into countably separated spaces
   (`eZero_genericErgodicity_map_countablySeparated`, `eZero_genericErgodicity_baireCategory`).
3. **Hyperfinite Borel closure under sigma types and binary sums**:
   `isHyperfiniteBorel_bot`, `isHyperfiniteBorel_iff_exists_increasing_finiteBorel`,
   `eZero_hyperfinite_nonSmooth`, `isHyperfiniteBorel_iff_of_borelBireducible`, disjoint-union
   equivalence relations `sigmaEquiv` and `RelationAlgebra.sumSetoid`, and Borel, countable-Borel,
   and hyperfinite Borel closure (`isBorel_sigmaEquiv`, `isCountableBorel_sigmaEquiv`,
   `isHyperfiniteBorel_sigma`, `isBorel_sumSetoid`, `isCountableBorel_sumSetoid`,
   `isHyperfiniteBorel_sumSetoid`).
4. **Feldman–Moore and Polish realization summary**:
   `feldmanMoore_countableBorel_groupOrbit`, combining involution-generated countable subgroups of
   `X ≃ᵐ X`, Borel `FreeGroup ℕ` permutation actions, and compatible Polish topologies making the
   action continuous.

## Main definitions

* `PaperLib.SetTheory.BorelEquivalence.eZeroStage`: `n`-th finite stage of `TauCeti.eZero` given
  by coordinate agreement for `k ≥ n`.
* `PaperLib.SetTheory.BorelEquivalence.sigmaEquiv`: disjoint-union equivalence relation on
  `Σ i : ι, X' i`.

## Main results

* `PaperLib.SetTheory.BorelEquivalence.setoidBorelReduciblePreorder_lt`,
  `PaperLib.SetTheory.BorelEquivalence.borelBireducible_mk_quotient_eq`,
  `PaperLib.SetTheory.BorelEquivalence.isSmooth_iff_of_borelBireducible`,
  `PaperLib.SetTheory.BorelEquivalence.isSmooth_iff_borelReducible_bot_real`,
  `PaperLib.SetTheory.BorelEquivalence.isSmooth_unification_summary`: Borel reducibility and
  smoothness API.
* `PaperLib.SetTheory.BorelEquivalence.hasFiniteBorelExhaustion_eZero`,
  `PaperLib.SetTheory.BorelEquivalence.eZero_baireZeroOne_of_invariant`,
  `PaperLib.SetTheory.BorelEquivalence.eZero_genericErgodicity_map_countablySeparated`,
  `PaperLib.SetTheory.BorelEquivalence.eZero_genericErgodicity_baireCategory`,
  `PaperLib.SetTheory.BorelEquivalence.eZero_hyperfinite_nonSmooth`: exhaustion, generic
  ergodicity, and non-smoothness of `TauCeti.eZero`.
* `PaperLib.SetTheory.BorelEquivalence.isBorel_sigmaEquiv`,
  `PaperLib.SetTheory.BorelEquivalence.isCountableBorel_sigmaEquiv`,
  `PaperLib.SetTheory.BorelEquivalence.isHyperfiniteBorel_sigma`,
  `PaperLib.SetTheory.BorelEquivalence.isBorel_sumSetoid`,
  `PaperLib.SetTheory.BorelEquivalence.isCountableBorel_sumSetoid`,
  `PaperLib.SetTheory.BorelEquivalence.isHyperfiniteBorel_sumSetoid`: Borel, countable-Borel,
  and hyperfinite closure under countable sigma disjoint unions and binary sums.
* `PaperLib.SetTheory.BorelEquivalence.feldmanMoore_countableBorel_groupOrbit`: combined
  Feldman–Moore involution-subgroup, `FreeGroup ℕ`, and Polish continuous realization.

## Implementation notes

`PaperLib.Dynamics.OrbitEquivalence.EssentiallyFree` (which defines `Setoid.disjointSum`) cannot
be co-imported with `PaperLib.SetTheory.Descriptive.EOne` (imported via
`BorelReducibilityBridge`, `FeldmanMoore`, `GlimmEffros`, and `ShiftTailEquivalence`) due to a
shared declaration name `Setoid.IsCountableBorel.exists_measurable_generators_id`; accordingly,
`sigmaEquiv` provides the self-contained sigma disjoint-union equivalence relation in this import
cone.

## References

* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Springer-Verlag, New York, Sections 8.F, 15.6, 18.B, ISBN 0-387-94374-9.
* S. Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, 2009, Chapters 5–7.
* J. Feldman and C. C. Moore, *Ergodic equivalence relations, cohomology, and von Neumann
  algebras. I*, Trans. Amer. Math. Soc. **234** (1977), 289–324, Theorem 1.

## Tags

descriptive set theory, Borel reducibility, smooth equivalence relation, hyperfinite,
Feldman-Moore, generic ergodicity
-/

open Cardinal Filter Function MeasureTheory PiNat Set Topology

public section

namespace PaperLib.SetTheory.BorelEquivalence

universe u v

/-! ### 1. Borel Reducibility Preorder and Smoothness Characterizations -/

section ReducibilityAndSmoothness

/-- Strict order relation of `setoidBorelReduciblePreorder`. -/
theorem setoidBorelReduciblePreorder_lt (X : Type*) [MeasurableSpace X] (E F : Setoid X) :
    (setoidBorelReduciblePreorder X).lt E F ↔ E.BorelReducible F ∧ ¬ F.BorelReducible E :=
  Iff.rfl

/-- Borel-bireducible equivalence relations on measurable spaces in the same universe have
equicardinal quotients. -/
theorem borelBireducible_mk_quotient_eq {X : Type u} {Y : Type u} [MeasurableSpace X]
    [MeasurableSpace Y] {E : Setoid X} {F : Setoid Y} (h : E.BorelBireducible F) :
    #(Quotient E) = #(Quotient F) :=
  le_antisymm (Setoid.borelBireducible_iff.mp h).1.mk_quotient_le
    (Setoid.borelBireducible_iff.mp h).2.mk_quotient_le

/-- Smoothness (`Setoid.IsSmooth`) is invariant under Borel bireducibility. -/
theorem isSmooth_iff_of_borelBireducible {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] {E : Setoid X} {F : Setoid Y} (h : E.BorelBireducible F) :
    E.IsSmooth ↔ F.IsSmooth :=
  ⟨fun hE ↦ (Setoid.borelBireducible_iff.mp h).2.isSmooth hE,
    fun hF ↦ (Setoid.borelBireducible_iff.mp h).1.isSmooth hF⟩

/-- An equivalence relation `E : Setoid X` is smooth if and only if it is Borel reducible to
equality `(⊥ : Setoid ℝ)` on `ℝ`. -/
theorem isSmooth_iff_borelReducible_bot_real {X : Type u} [MeasurableSpace X] (E : Setoid X) :
    E.IsSmooth ↔ E.BorelReducible (⊥ : Setoid ℝ) :=
  Setoid.isSmooth_iff_borelReducible_bot (Set.countable_univ_iff.not.mp Cardinal.not_countable_real)

/-- Unified smoothness characterizations for an equivalence relation `E : Setoid X` on a Polish
Borel space. -/
theorem isSmooth_unification_summary {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : Setoid X) :
    (E.IsSmooth ↔ E.BorelReducible (⊥ : Setoid (ℕ → Bool))) ∧
    (E.IsSmooth ↔ E.BorelReducible (⊥ : Setoid ℝ)) ∧
    (E.IsSmooth ↔ MeasurableSpace.CountablySeparated (Quotient E)) ∧
    (IsClosed {p : X × X | E p.1 p.2} → E.IsSmooth) ∧
    (Countable (Quotient E) → (∀ x : X, MeasurableSet {y : X | E x y}) → E.IsSmooth) :=
  ⟨Setoid.isSmooth_def, isSmooth_iff_borelReducible_bot_real E,
    Setoid.isSmooth_iff_countablySeparated, fun h ↦ Setoid.isSmooth_of_isClosed E h,
    fun _ h ↦ Setoid.isSmooth_of_countable_quotient h⟩

end ReducibilityAndSmoothness

/-! ### 2. Eventual Equality `E₀`, Exhaustion, and Generic Ergodicity -/

section EventualEqualityE0

/-- Two sequences `x, y : ℕ → Bool` are `TauCeti.eZero`-equivalent if and only if there exists
`N : ℕ` beyond which they agree at every coordinate. -/
theorem eZero_iff_exists {x y : ℕ → Bool} :
    TauCeti.eZero x y ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x n = y n := by
  rw [TauCeti.eZero_iff, Filter.eventually_atTop]

/-- The `n`-th finite stage of `TauCeti.eZero`: coordinate agreement at all `k ≥ n`. -/
def eZeroStage (n : ℕ) : Setoid (ℕ → Bool) where
  r := fun x y ↦ ∀ k : ℕ, n ≤ k → x k = y k
  iseqv :=
    { refl := fun _ _ _ ↦ rfl
      symm := fun h k hk ↦ (h k hk).symm
      trans := fun h₁ h₂ k hk ↦ (h₁ k hk).trans (h₂ k hk) }

/-- Characterization of `eZeroStage n`: `x` and `y` agree at all coordinates `k ≥ n`. -/
theorem eZeroStage_iff {n : ℕ} {x y : ℕ → Bool} :
    eZeroStage n x y ↔ ∀ k : ℕ, n ≤ k → x k = y k := Iff.rfl

/-- At stage `0`, `eZeroStage 0` coincides with equality on `ℕ → Bool`. -/
@[simp]
theorem eZeroStage_zero_iff {x y : ℕ → Bool} : eZeroStage 0 x y ↔ x = y := by
  simp [eZeroStage_iff, funext_iff]

/-- Stage `0` of `eZeroStage` equals `(⊥ : Setoid (ℕ → Bool))`. -/
theorem eZeroStage_zero_eq_bot : eZeroStage 0 = ⊥ :=
  Setoid.ext fun _ _ ↦ eZeroStage_zero_iff

/-- The finite stages `eZeroStage` are monotone in `n`. -/
theorem eZeroStage_mono : Monotone eZeroStage := by
  intro m n hmn x y hxy k hk
  exact hxy k (hmn.trans hk)

/-- Every finite stage `eZeroStage n` is a subrelation of `TauCeti.eZero`. -/
theorem eZeroStage_le_eZero (n : ℕ) : eZeroStage n ≤ TauCeti.eZero := fun _ _ hxy ↦
  eZero_iff_exists.mpr ⟨n, hxy⟩

/-- Flipping coordinate `n` preserves the `m`-th stage whenever `n < m`. -/
theorem eZeroStage_flipAt {n m : ℕ} (hnm : n < m) (x : ℕ → Bool) :
    eZeroStage m (PiNat.flipAt n x) x := fun _ hk ↦
  PiNat.flipAt_apply_of_ne (Nat.ne_of_gt (lt_of_lt_of_le hnm hk)) x

/-- The graph of `eZeroStage n` is closed in `(ℕ → Bool) × (ℕ → Bool)`. -/
theorem isClosed_eZeroStage (n : ℕ) :
    IsClosed {p : (ℕ → Bool) × (ℕ → Bool) | eZeroStage n p.1 p.2} := by
  have heq : {p : (ℕ → Bool) × (ℕ → Bool) | eZeroStage n p.1 p.2} =
      ⋂ k : ℕ, ⋂ (_ : n ≤ k), {p : (ℕ → Bool) × (ℕ → Bool) | p.1 k = p.2 k} := by
    ext ⟨x, y⟩
    simp [eZeroStage_iff]
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply k).comp continuous_fst)
      ((continuous_apply k).comp continuous_snd)

/-- Each stage `eZeroStage n` is a finite Borel equivalence relation on `ℕ → Bool`. -/
theorem isFiniteBorel_eZeroStage (n : ℕ) : (eZeroStage n).IsFiniteBorel := by
  refine Setoid.isFiniteBorel_iff.mpr ⟨(isClosed_eZeroStage n).measurableSet, fun x ↦ ?_⟩
  let g : (Fin n → Bool) → (ℕ → Bool) := fun f m ↦ if h : m < n then f ⟨m, h⟩ else x m
  refine (Set.finite_range g).subset fun y hy ↦ ?_
  refine ⟨fun i ↦ y i.1, funext fun m ↦ ?_⟩
  dsimp [g]
  split_ifs with hm
  · rfl
  · exact hy m (Nat.le_of_not_lt hm)

/-- The sequence `eZeroStage` forms a finite Borel exhaustion of `TauCeti.eZero`. -/
theorem hasFiniteBorelExhaustion_eZero :
    TauCeti.eZero.HasFiniteBorelExhaustion eZeroStage :=
  Setoid.hasFiniteBorelExhaustion_iff.mpr
    ⟨isFiniteBorel_eZeroStage, eZeroStage_mono, fun _ _ ↦ eZero_iff_exists⟩

/-- **Baire-Category Zero–One Law for `E₀`**: every `TauCeti.eZero`-invariant Baire-measurable
subset of Cantor space is meagre or comeagre. -/
theorem eZero_baireZeroOne_of_invariant {B : Set (ℕ → Bool)} (hB : BaireMeasurableSet B)
    (hinv : ∀ ⦃x y : ℕ → Bool⦄, TauCeti.eZero x y → (x ∈ B ↔ y ∈ B)) :
    IsMeagre B ∨ B ∈ residual (ℕ → Bool) := by
  refine TauCeti.isMeagre_or_mem_residual_of_eZero_invariant hB ?_
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (hinv (Quotient.exact hyx)).mp hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- **Generic Ergodicity of `E₀` for Borel Maps into Countably Separated Spaces**: every
measurable `TauCeti.eZero`-invariant map `f : (ℕ → Bool) → Z` into a countably separated
measurable space `Z` is constant on a comeagre subset of Cantor space. -/
theorem eZero_genericErgodicity_map_countablySeparated {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablySeparated Z] {f : (ℕ → Bool) → Z} (hf : Measurable f)
    (hinv : ∀ ⦃x y : ℕ → Bool⦄, TauCeti.eZero x y → f x = f y) :
    ∃ z : Z, f ⁻¹' {z} ∈ residual (ℕ → Bool) := by
  obtain ⟨S, hSc, hSm, hS⟩ := exists_countable_separating Z MeasurableSet Set.univ
  have hpiece : ∀ s ∈ S,
      ∃ B : Set (ℕ → Bool), B ∈ residual (ℕ → Bool) ∧
        ((∀ x ∈ B, f x ∈ s) ∨ (∀ x ∈ B, f x ∉ s)) := by
    intro s hs
    have hpre_bm : BaireMeasurableSet (f ⁻¹' s) := (hf (hSm s hs)).baireMeasurableSet
    have hpre_inv : ∀ ⦃x y : ℕ → Bool⦄, TauCeti.eZero x y →
        (x ∈ f ⁻¹' s ↔ y ∈ f ⁻¹' s) := fun x y hxy ↦ by
      simp [hinv hxy]
    rcases eZero_baireZeroOne_of_invariant hpre_bm hpre_inv with hm | hr
    · exact ⟨(f ⁻¹' s)ᶜ, hm, Or.inr fun x hx ↦ hx⟩
    · exact ⟨f ⁻¹' s, hr, Or.inl fun x hx ↦ hx⟩
  choose B hB_res hB_const using hpiece
  let C : Set (ℕ → Bool) := ⋂ s : {s : Set Z // s ∈ S}, B s.1 s.2
  have hC_res : C ∈ residual (ℕ → Bool) := by
    have : Countable {s : Set Z // s ∈ S} := hSc.to_subtype
    exact countable_iInter_mem.mpr fun s ↦ hB_res s.1 s.2
  obtain ⟨x₀, hx₀⟩ := (dense_of_mem_residual hC_res).nonempty
  refine ⟨f x₀, Filter.mem_of_superset hC_res fun x hx ↦ ?_⟩
  refine hS _ (Set.mem_univ _) _ (Set.mem_univ _) fun s hs ↦ ?_
  have hx₀s : x₀ ∈ B s hs := (Set.mem_iInter.mp hx₀) ⟨s, hs⟩
  have hxs : x ∈ B s hs := (Set.mem_iInter.mp hx) ⟨s, hs⟩
  rcases hB_const s hs with h_in | h_out
  · exact iff_of_true (h_in x hxs) (h_in x₀ hx₀s)
  · exact iff_of_false (h_out x hxs) (h_out x₀ hx₀s)

/-- **Baire-Category Zero–One Law and Generic Ergodicity of `E₀`**: combines the zero–one law
for `TauCeti.eZero`-invariant Baire-measurable sets with generic ergodicity for Borel maps into
countably separated measurable spaces. -/
theorem eZero_genericErgodicity_baireCategory :
    (∀ B : Set (ℕ → Bool), BaireMeasurableSet B →
      (∀ ⦃x y : ℕ → Bool⦄, TauCeti.eZero x y → (x ∈ B ↔ y ∈ B)) →
      IsMeagre B ∨ B ∈ residual (ℕ → Bool)) ∧
    (∀ {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
      {f : (ℕ → Bool) → Z}, Measurable f →
      (∀ ⦃x y : ℕ → Bool⦄, TauCeti.eZero x y → f x = f y) →
      ∃ z : Z, f ⁻¹' {z} ∈ residual (ℕ → Bool)) :=
  ⟨fun _ hB hinv ↦ eZero_baireZeroOne_of_invariant hB hinv,
    fun hf hinv ↦ eZero_genericErgodicity_map_countablySeparated hf hinv⟩

end EventualEqualityE0

/-! ### 3. Hyperfiniteness, Disjoint Unions, and Binary Sums -/

section HyperfiniteSummary

/-- In any measurable space with measurable diagonal, equality `(⊥ : Setoid X)` is hyperfinite
Borel. -/
theorem isHyperfiniteBorel_bot {X : Type u} [MeasurableSpace X] [MeasurableEq X] :
    (⊥ : Setoid X).IsHyperfiniteBorel :=
  Setoid.isFiniteBorel_bot.isHyperfiniteBorel

/-- Characterization of `Setoid.IsHyperfiniteBorel` via an increasing sequence of finite Borel
equivalence relations. -/
theorem isHyperfiniteBorel_iff_exists_increasing_finiteBorel {X : Type u} [MeasurableSpace X]
    {E : Setoid X} :
    E.IsHyperfiniteBorel ↔
      ∃ F : ℕ → Setoid X, (∀ n : ℕ, (F n).IsFiniteBorel) ∧ Monotone F ∧
        ∀ x y : X, E x y ↔ ∃ n : ℕ, F n x y :=
  Setoid.isHyperfiniteBorel_iff_exists_hasFiniteBorelExhaustion.trans <|
    exists_congr fun _ ↦ Setoid.hasFiniteBorelExhaustion_iff

/-- **Eventual Equality `E₀` is Hyperfinite, Countable Borel, Aperiodic, and Non-Smooth**. -/
theorem eZero_hyperfinite_nonSmooth :
    TauCeti.eZero.IsHyperfiniteBorel ∧
    TauCeti.eZero.IsCountableBorel ∧
    (∀ x : ℕ → Bool, {y : ℕ → Bool | TauCeti.eZero x y}.Infinite) ∧
    ¬ TauCeti.eZero.IsSmooth :=
  ⟨hasFiniteBorelExhaustion_eZero.isHyperfiniteBorel,
    TauCeti.instIsCountableBorelEZero,
    Setoid.isAperiodic_eZero,
    TauCeti.not_isSmooth_eZero⟩

/-- Hyperfinite Borelness is invariant under Borel bireducibility between countable Borel
equivalence relations on standard Borel spaces. -/
theorem isHyperfiniteBorel_iff_of_borelBireducible {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {E : Setoid X} {F : Setoid Y} (hE : E.IsCountableBorel) (hF : F.IsCountableBorel)
    (hbi : E.BorelBireducible F) :
    E.IsHyperfiniteBorel ↔ F.IsHyperfiniteBorel :=
  ⟨fun hE_hyp ↦ Setoid.BorelReducible.isHyperfiniteBorel hF
      (Setoid.borelBireducible_iff.mp hbi).2 hE_hyp,
    fun hF_hyp ↦ Setoid.BorelReducible.isHyperfiniteBorel hE
      (Setoid.borelBireducible_iff.mp hbi).1 hF_hyp⟩

end HyperfiniteSummary

section DisjointUnion

/-- Disjoint union equivalence relation on a sigma type `Σ i : ι, X' i`. -/
def sigmaEquiv {ι : Type u} {X' : ι → Type v} (E : ∀ i : ι, Setoid (X' i)) :
    Setoid (Σ i : ι, X' i) where
  r := fun a b ↦ ∃ h : a.1 = b.1, E b.1 (h ▸ a.2) b.2
  iseqv :=
    { refl := fun a ↦ ⟨rfl, (E a.1).refl a.2⟩
      symm := by
        rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, hxy⟩
        dsimp only at h
        subst h
        exact ⟨rfl, (E i).symm hxy⟩
      trans := by
        rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨h₁, hxy⟩ ⟨h₂, hyz⟩
        dsimp only at h₁ h₂
        subst h₁
        subst h₂
        exact ⟨rfl, (E i).trans hxy hyz⟩ }

/-- Characterization of `sigmaEquiv E`. -/
theorem sigmaEquiv_iff {ι : Type u} {X' : ι → Type v} {E : ∀ i : ι, Setoid (X' i)}
    {a b : Σ i : ι, X' i} :
    sigmaEquiv E a b ↔ ∃ h : a.1 = b.1, E b.1 (h ▸ a.2) b.2 := Iff.rfl

/-- Fiberwise characterization of `sigmaEquiv E`. -/
@[simp]
theorem sigmaEquiv_iff_same {ι : Type u} {X' : ι → Type v} {E : ∀ i : ι, Setoid (X' i)}
    {i : ι} {x y : X' i} :
    sigmaEquiv E ⟨i, x⟩ ⟨i, y⟩ ↔ E i x y :=
  ⟨fun ⟨h, hxy⟩ ↦ by cases h; exact hxy, fun hxy ↦ ⟨rfl, hxy⟩⟩

/-- Equivalent pairs under `sigmaEquiv E` lie in the same fiber. -/
theorem sigmaEquiv_fst_eq {ι : Type u} {X' : ι → Type v} {E : ∀ i : ι, Setoid (X' i)}
    {a b : Σ i : ι, X' i} (h : sigmaEquiv E a b) : a.1 = b.1 :=
  h.1

/-- Elements in distinct fibers are never `sigmaEquiv E`-equivalent. -/
theorem not_sigmaEquiv_of_ne {ι : Type u} {X' : ι → Type v} {E : ∀ i : ι, Setoid (X' i)}
    {a b : Σ i : ι, X' i} (h : a.1 ≠ b.1) : ¬ sigmaEquiv E a b :=
  fun hab ↦ h hab.1

private lemma measurable_sigmaMk {ι : Type u} {X' : ι → Type v}
    [m : ∀ i, MeasurableSpace (X' i)] (i : ι) :
    Measurable (Sigma.mk i : X' i → Sigma X') :=
  measurable_iff_le_map.mpr (iInf_le (fun j : ι ↦ (m j).map (Sigma.mk j)) i)

private lemma measurableSet_sigma_image {ι : Type u} {X' : ι → Type v}
    [∀ i, MeasurableSpace (X' i)] (i : ι) {s : Set (X' i)} (hs : MeasurableSet s) :
    MeasurableSet ((Sigma.mk i : X' i → Sigma X') '' s) := by
  classical
  rw [MeasurableSpace.measurableSet_iInf]
  intro j
  change MeasurableSet (Sigma.mk j ⁻¹' ((Sigma.mk i : X' i → Sigma X') '' s))
  by_cases hji : j = i
  · subst hji
    have heq : Sigma.mk j ⁻¹' ((Sigma.mk j : X' j → Sigma X') '' s) = s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Sigma.mk.injEq, heq_eq_eq, true_and]
      exact ⟨fun ⟨_, hx', he⟩ ↦ he ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [heq]
    exact hs
  · have heq : Sigma.mk j ⁻¹' ((Sigma.mk i : X' i → Sigma X') '' s) = ∅ := by
      ext x
      simp [Ne.symm hji]
    rw [heq]
    exact MeasurableSet.empty

private lemma measurableEmbedding_sigmaMk {ι : Type u} {X' : ι → Type v}
    [∀ i, MeasurableSpace (X' i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk i : X' i → Sigma X') :=
  ⟨sigma_mk_injective, measurable_sigmaMk i, fun _ hs ↦ measurableSet_sigma_image i hs⟩

/-- Borelness of `sigmaEquiv E` for a countable family of Borel equivalence relations. -/
theorem isBorel_sigmaEquiv {ι : Type u} [Countable ι] {X' : ι → Type v}
    [∀ i, MeasurableSpace (X' i)] {E : ∀ i : ι, Setoid (X' i)}
    (hE : ∀ i : ι, (E i).IsBorel) :
    (sigmaEquiv E).IsBorel := by
  have hgraph : {p : (Σ i, X' i) × (Σ i, X' i) | sigmaEquiv E p.1 p.2} =
      ⋃ i : ι, Prod.map (Sigma.mk i) (Sigma.mk i) '' {q : X' i × X' i | E i q.1 q.2} := by
    ext ⟨⟨i, x⟩, ⟨j, y⟩⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Prod.exists, Prod.map_apply]
    constructor
    · rintro ⟨h, hxy⟩
      dsimp only at h
      subst h
      exact ⟨i, x, y, hxy, rfl⟩
    · rintro ⟨k, x', y', hx'y', hmk⟩
      rcases Prod.ext_iff.mp hmk with ⟨h1, h2⟩
      have hki : k = i := congrArg Sigma.fst h1
      subst hki
      have hkj : k = j := congrArg Sigma.fst h2
      subst hkj
      have hx' : x' = x := eq_of_heq (Sigma.ext_iff.mp h1).2
      have hy' : y' = y := eq_of_heq (Sigma.ext_iff.mp h2).2
      subst hx'
      subst hy'
      exact ⟨rfl, hx'y'⟩
  rw [Setoid.isBorel_iff, hgraph]
  refine MeasurableSet.iUnion fun i ↦ ?_
  have hemb :=
    (measurableEmbedding_sigmaMk (X' := X') i).prodMap (measurableEmbedding_sigmaMk (X' := X') i)
  exact hemb.measurableSet_image.mpr (hE i).measurableSet_setOf

/-- Countable Borelness of `sigmaEquiv E` for a countable family of countable Borel equivalence
relations. -/
theorem isCountableBorel_sigmaEquiv {ι : Type u} [Countable ι] {X' : ι → Type v}
    [∀ i, MeasurableSpace (X' i)] {E : ∀ i : ι, Setoid (X' i)}
    (hE : ∀ i : ι, (E i).IsCountableBorel) :
    (sigmaEquiv E).IsCountableBorel := by
  refine (Setoid.isCountableBorel_iff _).mpr
    ⟨isBorel_sigmaEquiv fun i ↦ (hE i).isBorel, fun ⟨i, x⟩ ↦ ?_⟩
  have hcls : {b : Σ j, X' j | sigmaEquiv E ⟨i, x⟩ b} =
      Sigma.mk i '' {y : X' i | E i x y} := by
    ext ⟨j, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h, hxy⟩
      dsimp only at h
      subst h
      exact ⟨y, hxy, rfl⟩
    · rintro ⟨y', hy', hmk⟩
      have hij : i = j := congrArg Sigma.fst hmk
      subst hij
      have hy'' : y' = y := eq_of_heq (Sigma.ext_iff.mp hmk).2
      subst hy''
      exact ⟨rfl, hy'⟩
  rw [hcls]
  exact ((hE i).countable_equivClass x).image (Sigma.mk i)

/-- **Countable Disjoint Union Closure of Hyperfiniteness on Sigma Types**: if `ι` is countable and
each `E i` on `X' i` is hyperfinite Borel, then `sigmaEquiv E` on `Σ i : ι, X' i` is hyperfinite
Borel. -/
theorem isHyperfiniteBorel_sigma {ι : Type u} [Countable ι] {X' : ι → Type v}
    [∀ i, MeasurableSpace (X' i)] {E : ∀ i : ι, Setoid (X' i)}
    (hE : ∀ i : ι, (E i).IsHyperfiniteBorel) :
    (sigmaEquiv E).IsHyperfiniteBorel := by
  let S : ι → Set (Sigma X') := fun i ↦ Set.range (Sigma.mk i : X' i → Sigma X')
  refine Setoid.IsHyperfiniteBorel.of_countable_disjoint_cover (S := S)
    (fun i ↦ (measurableEmbedding_sigmaMk i).measurableSet_range) ?_
    (fun ⟨i, x⟩ ↦ ⟨i, x, rfl⟩) ?_ ?_
  · intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hij (congrArg Sigma.fst hy).symm
  · rintro i ⟨j, x⟩ ⟨k, y⟩ ⟨x', hx'⟩ ⟨hjk, _⟩
    dsimp only at hjk
    have hij : i = j := congrArg Sigma.fst hx'
    rw [hij, hjk]
    exact ⟨y, rfl⟩
  · intro i
    let e : Set.range (Sigma.mk i : X' i → Sigma X') ≃ᵐ X' i :=
      (measurableEmbedding_sigmaMk (X' := X') i).equivRange.symm
    refine (Setoid.isHyperfiniteBorel_iff_of_measurableEquiv e ?_).mpr (hE i)
    rintro ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, rfl⟩⟩
    simp [e, Setoid.comap_rel]

private lemma measurableEmbedding_inl {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ measurableSet_inl_image.mpr hs⟩

private lemma measurableEmbedding_inr {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ measurableSet_inr_image.mpr hs⟩

/-- Borelness of `RelationAlgebra.sumSetoid E F` for Borel equivalence relations `E` and `F`. -/
theorem isBorel_sumSetoid {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} (hE : E.IsBorel) (hF : F.IsBorel) :
    (RelationAlgebra.sumSetoid E F).IsBorel := by
  have hgraph : {p : (X ⊕ Y) × (X ⊕ Y) | RelationAlgebra.sumSetoid E F p.1 p.2} =
      (Prod.map Sum.inl Sum.inl '' {q : X × X | E q.1 q.2}) ∪
        (Prod.map Sum.inr Sum.inr '' {q : Y × Y | F q.1 q.2}) := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp
  rw [Setoid.isBorel_iff, hgraph]
  have hinl := (measurableEmbedding_inl (X := X) (Y := Y)).prodMap
    (measurableEmbedding_inl (X := X) (Y := Y))
  have hinr := (measurableEmbedding_inr (X := X) (Y := Y)).prodMap
    (measurableEmbedding_inr (X := X) (Y := Y))
  exact (hinl.measurableSet_image.mpr hE.measurableSet_setOf).union
    (hinr.measurableSet_image.mpr hF.measurableSet_setOf)

/-- Countable Borelness of `RelationAlgebra.sumSetoid E F` for countable Borel equivalence
relations `E` and `F`. -/
theorem isCountableBorel_sumSetoid {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] {E : Setoid X} {F : Setoid Y}
    (hE : E.IsCountableBorel) (hF : F.IsCountableBorel) :
    (RelationAlgebra.sumSetoid E F).IsCountableBorel := by
  refine (Setoid.isCountableBorel_iff _).mpr ⟨isBorel_sumSetoid hE.isBorel hF.isBorel, fun a ↦ ?_⟩
  cases a with
  | inl x =>
    have hcls : {b : X ⊕ Y | RelationAlgebra.sumSetoid E F (Sum.inl x) b} =
        Sum.inl '' {x' : X | E x x'} := by
      ext b; cases b <;> simp
    rw [hcls]
    exact (hE.countable_equivClass x).image Sum.inl
  | inr y =>
    have hcls : {b : X ⊕ Y | RelationAlgebra.sumSetoid E F (Sum.inr y) b} =
        Sum.inr '' {y' : Y | F y y'} := by
      ext b; cases b <;> simp
    rw [hcls]
    exact (hF.countable_equivClass y).image Sum.inr

/-- Binary disjoint-union closure of hyperfinite Borel equivalence relations on `X ⊕ Y`. -/
theorem isHyperfiniteBorel_sumSetoid {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] {E : Setoid X} {F : Setoid Y}
    (hE : E.IsHyperfiniteBorel) (hF : F.IsHyperfiniteBorel) :
    (RelationAlgebra.sumSetoid E F).IsHyperfiniteBorel := by
  let S : Bool → Set (X ⊕ Y) := fun b ↦ match b with
    | true => Set.range Sum.inl
    | false => Set.range Sum.inr
  refine Setoid.IsHyperfiniteBorel.of_countable_disjoint_cover (S := S) ?_ ?_ ?_ ?_ ?_
  · intro b
    cases b
    · exact measurableSet_range_inr
    · exact measurableSet_range_inl
  · intro b₁ b₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    cases b₁ <;> cases b₂ <;> simp_all only [ne_eq, not_true_eq_false, S]
    · rintro _ ⟨y, rfl⟩ ⟨x, hxy⟩; cases hxy
    · rintro _ ⟨x, rfl⟩ ⟨y, hxy⟩; cases hxy
  · rintro (x | y)
    · exact ⟨true, x, rfl⟩
    · exact ⟨false, y, rfl⟩
  · rintro b a c ha hac
    cases b
    · rcases ha with ⟨y, rfl⟩
      cases c
      · exact ((RelationAlgebra.sumSetoid_inr_inl E F y _).mp hac).elim
      · exact ⟨_, rfl⟩
    · rcases ha with ⟨x, rfl⟩
      cases c
      · exact ⟨_, rfl⟩
      · exact ((RelationAlgebra.sumSetoid_inl_inr E F x _).mp hac).elim
  · intro b
    cases b
    · refine (Setoid.isHyperfiniteBorel_iff_of_measurableEquiv
        (MeasurableEquiv.Set.rangeInr (α := X) (β := Y)) ?_).mpr hF
      rintro ⟨_, ⟨y₁, rfl⟩⟩ ⟨_, ⟨y₂, rfl⟩⟩
      rfl
    · refine (Setoid.isHyperfiniteBorel_iff_of_measurableEquiv
        (MeasurableEquiv.Set.rangeInl (α := X) (β := Y)) ?_).mpr hE
      rintro ⟨_, ⟨x₁, rfl⟩⟩ ⟨_, ⟨x₂, rfl⟩⟩
      rfl

end DisjointUnion

/-! ### 4. Feldman–Moore Representation and Polish Topology Realization -/

section FeldmanMooreAndPolish

/-- **Feldman–Moore Theorem and Polish Topology Realization**: every countable Borel equivalence
relation `E` on a standard Borel space `X` is realized by:
(a) the orbit equivalence relation of a countable subgroup `Γ ≤ (X ≃ᵐ X)` generated by Borel
    involutions;
(b) the orbit equivalence relation of a Borel action `ρ : FreeGroup ℕ →* Equiv.Perm X`; and
(c) a compatible Polish topology `τ` inducing the Borel σ-algebra `‹MeasurableSpace X› = @borel X τ`
    for which every `ρ g` acts continuously (hence as a `τ`-homeomorphism). -/
theorem feldmanMoore_countableBorel_groupOrbit {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsCountableBorel) :
    (∃ (Γ : Subgroup (X ≃ᵐ X)) (S : ℕ → X ≃ᵐ X),
      Countable Γ ∧ (∀ k : ℕ, S k * S k = 1) ∧ Γ = Subgroup.closure (Set.range S) ∧
      ∀ x y : X, E x y ↔ ∃ g ∈ Γ, g x = y) ∧
    (∃ ρ : FreeGroup ℕ →* Equiv.Perm X,
      (∀ g : FreeGroup ℕ, Measurable (ρ g)) ∧
      ∀ x y : X, E x y ↔ ∃ g : FreeGroup ℕ, ρ g x = y) ∧
    (∃ (τ : TopologicalSpace X) (ρ : FreeGroup ℕ →* Equiv.Perm X),
      @PolishSpace X τ ∧ ‹MeasurableSpace X› = @borel X τ ∧
      (∀ g : FreeGroup ℕ, @Continuous X X τ τ (ρ g)) ∧
      ∀ x y : X, E x y ↔ ∃ g : FreeGroup ℕ, ρ g x = y) :=
  ⟨exists_countable_subgroup_involution_orbit hE,
    hE.exists_borel_freeGroup_action,
    hE.exists_polishSpace_continuous_freeGroup_action⟩

end FeldmanMooreAndPolish

/-! ### 5. Non-Vacuity and Separation Benchmarks -/

-- Equality `(⊥ : Setoid ℕ)` is finite Borel, countable Borel, hyperfinite, smooth, and not
-- aperiodic.
example :
    (⊥ : Setoid ℕ).IsFiniteBorel ∧
    (⊥ : Setoid ℕ).IsCountableBorel ∧
    (⊥ : Setoid ℕ).IsHyperfiniteBorel ∧
    (⊥ : Setoid ℕ).IsSmooth ∧
    ¬ ∀ x : ℕ, {y : ℕ | (⊥ : Setoid ℕ) x y}.Infinite := by
  have hfin : (⊥ : Setoid ℕ).IsFiniteBorel := Setoid.isFiniteBorel_bot
  refine ⟨hfin, hfin.isCountableBorel, isHyperfiniteBorel_bot,
    Setoid.isSmooth_bot_iff.mpr inferInstance, fun h ↦ ?_⟩
  have h0 : ({y : ℕ | (⊥ : Setoid ℕ) 0 y}).Finite := by simp
  exact (h 0) h0

-- Parity congruence `Descriptive.paritySetoid` on `ℕ` is smooth, countable Borel, hyperfinite,
-- and aperiodic, yet not finite Borel.
example :
    Descriptive.paritySetoid.IsSmooth ∧
    Descriptive.paritySetoid.IsCountableBorel ∧
    Descriptive.paritySetoid.IsHyperfiniteBorel ∧
    (∀ n : ℕ, {m : ℕ | Descriptive.paritySetoid n m}.Infinite) ∧
    ¬ Descriptive.paritySetoid.IsFiniteBorel := by
  refine ⟨Descriptive.isSmooth_paritySetoid, Descriptive.isCountableBorel_paritySetoid,
    Descriptive.isHyperfiniteBorel_paritySetoid, fun n ↦ ?_,
    Descriptive.not_isFiniteBorel_paritySetoid⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ n + 2 * k)
    (fun k₁ k₂ hk ↦ by dsimp only at hk; omega) (fun k ↦ ?_)
  rw [Set.mem_ofPred_eq, Descriptive.paritySetoid_rel]
  omega

-- Eventual equality `TauCeti.eZero` and Vitali `TauCeti.vitaliRel` separate hyperfinite countable
-- Borel equivalence relations from smooth equivalence relations.
example :
    (TauCeti.eZero.IsHyperfiniteBorel ∧ ¬ TauCeti.eZero.IsSmooth) ∧
    (TauCeti.vitaliRel.IsHyperfiniteBorel ∧ ¬ TauCeti.vitaliRel.IsSmooth) ∧
    TauCeti.eZero.BorelBireducible TauCeti.vitaliRel :=
  ⟨⟨hasFiniteBorelExhaustion_eZero.isHyperfiniteBorel, TauCeti.not_isSmooth_eZero⟩,
    ⟨isHyperfiniteBorel_vitaliRel, TauCeti.not_isSmooth_vitaliRel⟩,
    eZero_borelBireducible_vitaliRel⟩

-- The total relation `(⊤ : Setoid ℝ)` is Borel and smooth, yet not countable Borel, not
-- hyperfinite, and not realizable by any countable group action.
example :
    (⊤ : Setoid ℝ).IsBorel ∧
    (⊤ : Setoid ℝ).IsSmooth ∧
    ¬ (⊤ : Setoid ℝ).IsCountableBorel ∧
    ¬ (⊤ : Setoid ℝ).IsHyperfiniteBorel ∧
    ∀ {Γ : Type*} [Group Γ] [Countable Γ] (ρ : Γ →* Equiv.Perm ℝ),
      ¬ ∀ x y : ℝ, (⊤ : Setoid ℝ) x y ↔ ∃ g : Γ, ρ g x = y := by
  have hsm : (⊤ : Setoid ℝ).IsSmooth :=
    Setoid.isSmooth_iff.mpr ⟨fun _ _ ↦ false, measurable_const, fun _ _ ↦ by simp⟩
  have hncnt : ¬ (⊤ : Setoid ℝ).IsCountableBorel := by
    intro h
    have hcnt : ({y : ℝ | (⊤ : Setoid ℝ) 0 y}).Countable := h.countable_equivClass 0
    have huniv : ({y : ℝ | (⊤ : Setoid ℝ) 0 y}) = Set.univ := by ext y; simp
    exact Cardinal.not_countable_real (huniv ▸ hcnt)
  exact ⟨Setoid.isBorel_top, hsm, hncnt, fun h ↦ hncnt h.isCountableBorel,
    fun ρ ↦ Descriptive.not_exists_countable_group_action_top_real ρ⟩

-- There exists a non-Borel, non-smooth equivalence relation on `ℝ` with countable (two-element)
-- quotient.
example : ∃ E : Setoid ℝ, Countable (Quotient E) ∧ ¬ E.IsBorel ∧ ¬ E.IsSmooth :=
  ⟨Descriptive.bernsteinEquiv, Descriptive.countable_quotient_bernsteinEquiv,
    Descriptive.not_isBorel_bernsteinEquiv, Descriptive.not_isSmooth_bernsteinEquiv⟩

-- Strict Borel reducibility chain `(⊥ : Setoid Bool) <_B (⊥ : Setoid (Fin 3)) <_B
-- (⊥ : Setoid ℕ) <_B (⊥ : Setoid (ℕ → Bool)) <_B TauCeti.eZero`.
example :
    (⊥ : Setoid Bool).BorelStrictlyReducible (⊥ : Setoid (Fin 3)) ∧
    (⊥ : Setoid (Fin 3)).BorelStrictlyReducible (⊥ : Setoid ℕ) ∧
    (⊥ : Setoid ℕ).BorelStrictlyReducible (⊥ : Setoid (ℕ → Bool)) ∧
    (⊥ : Setoid (ℕ → Bool)).BorelStrictlyReducible TauCeti.eZero := by
  have h12 : (⊥ : Setoid Bool).BorelStrictlyReducible (⊥ : Setoid (Fin 3)) := by
    refine Setoid.borelStrictlyReducible_iff.mpr ⟨?_, fun h ↦ ?_⟩
    · refine Setoid.borelReducible_bot_bot_iff.mpr
        ⟨fun b ↦ if b then 1 else 0, measurable_of_countable _, fun a b hab ↦ ?_⟩
      cases a <;> cases b <;> simp_all
    · obtain ⟨f, _, hf_inj⟩ := Setoid.borelReducible_bot_bot_iff.mp h
      have hcard := Fintype.card_le_of_injective f hf_inj
      simp at hcard
  have h2n : (⊥ : Setoid (Fin 3)).BorelStrictlyReducible (⊥ : Setoid ℕ) := by
    refine Setoid.borelStrictlyReducible_iff.mpr ⟨?_, fun h ↦ ?_⟩
    · exact Setoid.borelReducible_bot_bot_iff.mpr
        ⟨Fin.val, measurable_of_countable _, Fin.val_injective⟩
    · obtain ⟨f, _, hf_inj⟩ := Setoid.borelReducible_bot_bot_iff.mp h
      have hfin : Finite ℕ := Finite.of_injective f hf_inj
      exact not_finite ℕ
  have hnc : (⊥ : Setoid ℕ).BorelStrictlyReducible (⊥ : Setoid (ℕ → Bool)) := by
    refine Setoid.borelStrictlyReducible_iff.mpr ⟨?_, fun h ↦ ?_⟩
    · exact Setoid.borelReducible_bot_bot_iff.mpr
        ⟨fun n k ↦ decide (k = n), measurable_of_countable _, fun m n hmn ↦
          of_decide_eq_true (by simpa using congrFun hmn m)⟩
    · obtain ⟨f, _, hf_inj⟩ := Setoid.borelReducible_bot_bot_iff.mp h
      let g := Function.invFun f
      let d : ℕ → Bool := fun n ↦ !(g n n)
      have hself : g (f d) (f d) = d (f d) :=
        congrFun (Function.leftInverse_invFun hf_inj d) (f d)
      exact Bool.not_ne_self (g (f d) (f d)) (by simpa [d] using hself.symm)
  exact ⟨h12, h2n, hnc, Setoid.borelStrictlyReducible_bot_eZero⟩

-- Non-vacuity of `sigmaEquiv` and `RelationAlgebra.sumSetoid` hyperfiniteness.
example :
    (sigmaEquiv (fun _ : ℕ ↦ (⊥ : Setoid ℕ))).IsHyperfiniteBorel ∧
    (RelationAlgebra.sumSetoid (⊥ : Setoid ℕ) TauCeti.eZero).IsHyperfiniteBorel :=
  ⟨isHyperfiniteBorel_sigma fun _ ↦ isHyperfiniteBorel_bot,
    isHyperfiniteBorel_sumSetoid isHyperfiniteBorel_bot
      hasFiniteBorelExhaustion_eZero.isHyperfiniteBorel⟩

end PaperLib.SetTheory.BorelEquivalence
