module

public import PaperLib.SetTheory.BorelEquivalence.GlimmEffrosJump
public import PaperLib.SetTheory.BorelEquivalence.HyperfiniteFeldmanMoore
public import PaperLib.SetTheory.Descriptive.BorelHomomorphism
public import Mathlib.Data.List.TFAE
public import Mathlib.GroupTheory.FreeGroup.Basic

import PaperLib.Dynamics.OrbitEquivalence.AperiodicBorelBratteli
import PaperLib.SetTheory.Descriptive.Defs
import PaperLib.SetTheory.Descriptive.EOne
import PaperLib.SetTheory.Descriptive.FeldmanMoore
import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence
import PaperLib.SetTheory.Descriptive.Hypersmooth
import PaperLib.SetTheory.Descriptive.LusinNovikov
import PaperLib.SetTheory.Descriptive.ShiftTailEquivalence
import PaperLib.SetTheory.Descriptive.ZetaOrder
import TauCeti.SetTheory.Descriptive.BorelReducibility
import TauCeti.SetTheory.Descriptive.EZero
import TauCeti.SetTheory.Descriptive.Vitali
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Countable Borel Equivalence, Feldman--Moore, Hyperfiniteness, and the Friedman--Stanley Jump

This module establishes foundational results in invariant descriptive set theory on standard Borel
spaces under standard Lean axioms, building on `borelJump`, `intOrbitSetoid`, `TauCeti.eZero`,
`TauCeti.vitaliRel`, `Descriptive.cantorShiftTailSetoid`, `Descriptive.eZeroNat`, and the
Feldman--Moore and $\zeta$-order infrastructure.

## Main definitions

None; this module builds directly on the Friedman--Stanley Borel jump `borelJump` (from
`PaperLib.SetTheory.BorelEquivalence.GlimmEffrosJump`) and the $\mathbb{Z}$-orbit equivalence
relation `intOrbitSetoid` (from `PaperLib.SetTheory.BorelEquivalence.HyperfiniteFeldmanMoore`).

## Main results

- `eZeroNat_borelReducible_borelJump_eZero`: Borel reduction
  `Descriptive.eZeroNat ≤_B borelJump TauCeti.eZero` ($E_0^{\mathbb{N}} \le_B E_0^+$).
- `isCountableBorel_of_borel_group_action`: every orbit equivalence relation of a countable group
  acting by Borel permutations on a standard Borel space is countable Borel.
- `feldmanMoore_countableBorelEquiv_groupOrbit`: five-way `List.TFAE` Feldman--Moore
  characterization of countable Borel equivalence relations via Borel involutions, Borel and
  continuous `FreeGroup ℕ` actions, and countable subgroups of `X ≃ᵐ X`.
- `isHyperfiniteBorel_iff_exists_intOrbitSetoid`,
  `exists_intOrbitSetoid_iff_isCountableBorel_and_borelReducible_eZero`,
  `isHyperfiniteBorel_iff_isCountableBorel_and_borelReducible_eZero`, and
  `isHyperfinite_zAction_unionFinite_equiv`: Dougherty--Jackson--Kechris / Weiss equivalence
  between hyperfinite Borel equivalence relations, Borel $\mathbb{Z}$-actions, and countable Borel
  relations reducible to `TauCeti.eZero`.
- `isBorel_borelJump_eZero`, `not_isHyperfiniteBorel_borelJump_eZero`, and
  `borelJump_strictlyAbove_hyperfinite`: `borelJump TauCeti.eZero` is Borel, not hyperfinite
  Borel, and strictly above every hyperfinite Borel equivalence relation under `<_B`.

## References

- Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics,
  Vol. 156, Springer, 1995, DOI: 10.1007/978-1-4612-4190-4.
- Vladimir Kanovei, *Borel Equivalence Relations: Structure and Classification*, University
  Lecture Series, Vol. 44, American Mathematical Society, 2008, DOI: 10.1090/ulect/044.
- Jacob Feldman and Calvin C. Moore, *Ergodic equivalence relations, cohomology, and von Neumann
  algebras. I*, Trans. Amer. Math. Soc. 234 (1977), 289--324,
  DOI: 10.1090/s0002-9947-1977-0578656-4.
- Randall Dougherty, Stephen Jackson, and Alexander S. Kechris, *The structure of hyperfinite
  Borel equivalence relations*, Trans. Amer. Math. Soc. 341 (1994), 193--225,
  DOI: 10.1090/s0002-9947-1994-1149121-0.
- Harvey Friedman and Lee Stanley, *A Borel reducibility theory for classes of countable
  structures*, J. Symbolic Logic 54 (1989), 894--914.
-/

open Filter Function MeasureTheory Set

public section

namespace PaperLib.SetTheory.BorelEquivalence

universe u

section FriedmanStanleyJump

private def tagCantorSeq (i : ℕ) (u : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ if n % 2 = 0 then decide ((Nat.unpair (n / 2)).1 = i) else u (n / 2)

private lemma eZero_tagCantorSeq_iff {i j : ℕ} {u v : ℕ → Bool} :
    TauCeti.eZero (tagCantorSeq i u) (tagCantorSeq j v) ↔ i = j ∧ TauCeti.eZero u v := by
  rw [TauCeti.eZero_iff_finite, TauCeti.eZero_iff_finite]
  constructor
  · intro hfin
    have hij : i = j := by
      by_contra hne
      let g : ℕ → ℕ := fun a ↦ 2 * Nat.pair i a
      have hginj : Injective g := fun a b hab ↦ by
        have h1 : Nat.pair i a = Nat.pair i b := by dsimp only [g] at hab; omega
        have h2 := congrArg Nat.unpair h1
        simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
        exact h2.2
      have hsub : Set.range g ⊆ {n : ℕ | tagCantorSeq i u n ≠ tagCantorSeq j v n} := by
        rintro _ ⟨a, rfl⟩; simp [g, tagCantorSeq, hne]
      exact (Set.infinite_range_of_injective hginj).mono hsub hfin
    subst hij
    refine ⟨rfl, ?_⟩
    let h : ℕ → ℕ := fun m ↦ 2 * m + 1
    have hhinj : Injective h := fun a b hab ↦ by dsimp only [h] at hab; omega
    refine (hfin.preimage hhinj.injOn).subset fun m hm ↦ ?_
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simpa [h, tagCantorSeq, hmod, hdiv] using hm
  · rintro ⟨rfl, hfin⟩
    let h : ℕ → ℕ := fun m ↦ 2 * m + 1
    refine (hfin.image h).subset fun n hn ↦ ?_
    by_cases heven : n % 2 = 0
    · exfalso; simp [tagCantorSeq, heven] at hn
    · refine ⟨n / 2, ?_, by dsimp only [h]; omega⟩
      simpa [tagCantorSeq, heven] using hn

/-- The countable power `Descriptive.eZeroNat` ($E_0^{\mathbb{N}}$) Borel-reduces to the
Friedman--Stanley jump `borelJump TauCeti.eZero` ($E_0^+$). -/
theorem eZeroNat_borelReducible_borelJump_eZero :
    Descriptive.eZeroNat.BorelReducible (borelJump TauCeti.eZero) := by
  let Φ : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool) := fun z i ↦ tagCantorSeq i (z i)
  have hΦ_meas : Measurable Φ := by
    rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro n
    by_cases heven : n % 2 = 0
    · have hconst : (fun z : ℕ → ℕ → Bool ↦ Φ z i n) =
          fun _ ↦ decide ((Nat.unpair (n / 2)).1 = i) := by
        ext z; simp [Φ, tagCantorSeq, heven]
      rw [hconst]; exact measurable_const
    · have hproj : (fun z : ℕ → ℕ → Bool ↦ Φ z i n) = fun z ↦ z i (n / 2) := by
        ext z; simp [Φ, tagCantorSeq, heven]
      rw [hproj]; exact (measurable_pi_apply (n / 2)).comp (measurable_pi_apply i)
  refine Setoid.borelReducible_iff.mpr ⟨Φ, hΦ_meas, fun x y ↦ ?_⟩
  rw [Descriptive.eZeroNat_rel, borelJump_iff]
  constructor
  · intro h
    exact ⟨fun m ↦ ⟨m, eZero_tagCantorSeq_iff.mpr ⟨rfl, h m⟩⟩,
      fun n ↦ ⟨n, eZero_tagCantorSeq_iff.mpr ⟨rfl, h n⟩⟩⟩
  · rintro ⟨h1, _⟩ i
    obtain ⟨n, hn⟩ := h1 i; obtain ⟨rfl, he0⟩ := eZero_tagCantorSeq_iff.mp hn; exact he0

end FriedmanStanleyJump

section FeldmanMooreCharacterization

/-- Any equivalence relation on a standard Borel space generated by a Borel action of a countable
group is countable Borel. -/
theorem isCountableBorel_of_borel_group_action {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] {Γ : Type*} [Group Γ] [Countable Γ] {E : Setoid X}
    (ρ : Γ →* Equiv.Perm X) (hmeas : ∀ g : Γ, Measurable (ρ g))
    (horb : ∀ x y : X, E x y ↔ ∃ g : Γ, ρ g x = y) : E.IsCountableBorel := by
  rw [Setoid.isCountableBorel_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · have hgraph : {p : X × X | E p.1 p.2} = ⋃ g : Γ, {p : X × X | ρ g p.1 = p.2} := by
      ext ⟨x, y⟩; simp [horb]
    rw [hgraph]
    exact MeasurableSet.iUnion fun g ↦
      ((hmeas g).comp measurable_fst).measurableSet_eq_of_standardBorel measurable_snd
  · have hcls : {y : X | E x y} = Set.range (fun g : Γ ↦ ρ g x) := by
      ext y; simp [horb]
    rw [hcls]; exact Set.countable_range _

private lemma continuous_measurable_of_eq_borel {X : Type*} {m : MeasurableSpace X}
    (τ : TopologicalSpace X) (hbor : m = @borel X τ) (f : X → X)
    (hf : @Continuous X X τ τ f) : @Measurable X X m m f := by
  subst hbor
  let _ : TopologicalSpace X := τ
  let _ : MeasurableSpace X := @borel X τ
  have _ : BorelSpace X := ⟨rfl⟩
  exact hf.measurable

/-- **Feldman--Moore Characterization**: on a standard Borel space `X`, the following are
equivalent for an equivalence relation `E : Setoid X`:
1. `E` is countable Borel (`E.IsCountableBorel`);
2. `E` is generated by a countable family of Borel involutions;
3. `E` is the orbit equivalence relation of a Borel action of `FreeGroup ℕ` by permutations;
4. `E` is the orbit equivalence relation of a countable subgroup of `X ≃ᵐ X` generated by
   countably many involutions;
5. `E` admits a compatible Polish topology realizing the same Borel σ-algebra in which
   `FreeGroup ℕ` acts by homeomorphisms with orbits equal to `E`-classes. -/
theorem feldmanMoore_countableBorelEquiv_groupOrbit {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] (E : Setoid X) :
    List.TFAE
      [ E.IsCountableBorel,
        ∃ τ : ℕ → X → X, (∀ k, Measurable (τ k)) ∧ (∀ k, Function.Involutive (τ k)) ∧
          (∀ k x, E x (τ k x)) ∧ (∀ x y, E x y ↔ x = y ∨ ∃ k, τ k x = y),
        ∃ ρ : FreeGroup ℕ →* Equiv.Perm X,
          (∀ g, Measurable (ρ g)) ∧ ∀ x y, E x y ↔ ∃ g, ρ g x = y,
        ∃ (Γ : Subgroup (X ≃ᵐ X)) (S : ℕ → X ≃ᵐ X),
          Countable Γ ∧ (∀ k : ℕ, S k * S k = 1) ∧ Γ = Subgroup.closure (Set.range S) ∧
          ∀ x y : X, E x y ↔ ∃ g ∈ Γ, g x = y,
        ∃ (τ : TopologicalSpace X) (ρ : FreeGroup ℕ →* Equiv.Perm X),
          @PolishSpace X τ ∧ ‹MeasurableSpace X› = @borel X τ ∧
          (∀ g, @Continuous X X τ τ (ρ g)) ∧ ∀ x y, E x y ↔ ∃ g, ρ g x = y ] := by
  tfae_have 1 → 2 := fun hE ↦ hE.exists_countable_borel_involutions
  tfae_have 1 → 3 := fun hE ↦ hE.exists_borel_freeGroup_action
  tfae_have 1 → 4 := fun hE ↦ exists_countable_subgroup_involution_orbit hE
  tfae_have 1 → 5 := fun hE ↦ hE.exists_polishSpace_continuous_freeGroup_action
  tfae_have 2 → 1 := by
    rintro ⟨τ, hτ_meas, _, _, hτ_iff⟩
    rw [Setoid.isCountableBorel_iff]
    refine ⟨?_, fun x ↦ ?_⟩
    · have hgraph : {p : X × X | E p.1 p.2} =
          {p : X × X | p.1 = p.2} ∪ ⋃ k : ℕ, {p : X × X | τ k p.1 = p.2} := by
        ext ⟨x, y⟩; simp [hτ_iff]
      rw [hgraph]
      refine (measurable_fst.measurableSet_eq_of_standardBorel measurable_snd).union ?_
      exact MeasurableSet.iUnion fun k ↦
        ((hτ_meas k).comp measurable_fst).measurableSet_eq_of_standardBorel measurable_snd
    · have hcls : {y : X | E x y} = {x} ∪ Set.range (fun k : ℕ ↦ τ k x) := by
        ext y; simp [hτ_iff, eq_comm]
      rw [hcls]; exact (Set.countable_singleton x).union (Set.countable_range _)
  tfae_have 3 → 1 := by
    rintro ⟨ρ, hρ_meas, hρ_orb⟩
    have hsurj : Function.Surjective (FreeGroup.mk : List (ℕ × Bool) → FreeGroup ℕ) :=
      Quot.exists_rep
    have : Countable (FreeGroup ℕ) := hsurj.countable
    exact isCountableBorel_of_borel_group_action ρ hρ_meas hρ_orb
  tfae_have 4 → 1 := by
    rintro ⟨Γ, _, hΓ_cnt, _, _, horb⟩
    rw [Setoid.isCountableBorel_iff]
    refine ⟨?_, fun x ↦ ?_⟩
    · have hgraph : {p : X × X | E p.1 p.2} = ⋃ g : Γ, {p : X × X | g.1 p.1 = p.2} := by
        ext ⟨x, y⟩; simp [horb]
      rw [hgraph]
      exact MeasurableSet.iUnion fun g ↦
        (g.1.measurable.comp measurable_fst).measurableSet_eq_of_standardBorel measurable_snd
    · have hcls : {y : X | E x y} = Set.range (fun g : Γ ↦ g.1 x) := by
        ext y; simp [horb]
      rw [hcls]; exact Set.countable_range _
  tfae_have 5 → 3 := by
    rintro ⟨τ, ρ, _, hbor, hcont, horb⟩
    exact ⟨ρ, fun g ↦ continuous_measurable_of_eq_borel τ hbor (ρ g) (hcont g), horb⟩
  tfae_finish

end FeldmanMooreCharacterization

section HyperfiniteZActionEquivalence

private lemma measurable_into_countable {A β : Type*} [MeasurableSpace A] [MeasurableSpace β]
    [Countable β] {f : A → β}
    (hf : ∀ b : β, MeasurableSet (f ⁻¹' {b})) : Measurable f := fun s _ ↦ by
  rw [← Set.biUnion_preimage_singleton f s]
  exact MeasurableSet.biUnion s.to_countable fun b _ ↦ hf b

private lemma measurable_of_borel_graph {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {f : X → Y}
    (hgraph : MeasurableSet {p : X × Y | p.2 = f p.1}) : Measurable f := by
  let R : Set (X × Y) := {p : X × Y | p.2 = f p.1}
  have hM : ∀ x : X, (Descriptive.verticalSection R x).encard ≤ (1 : ℕ) := fun x ↦ by
    have hvs : Descriptive.verticalSection R x = {f x} := by
      ext y; rw [Descriptive.mem_verticalSection]; simp [R]
    rw [hvs, Set.encard_singleton, Nat.cast_one]
  have hsel : f = Descriptive.borelSectionSelector R := by
    ext x
    have hmem := Descriptive.borelSectionSelector_mem_verticalSection (R :=
      R) hM ⟨(x, f x), rfl, rfl⟩
    exact (Descriptive.mem_verticalSection.mp hmem).symm
  rw [hsel]; exact hgraph.measurable_borelSectionSelector hM

private lemma zpow_add_one_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℤ) (x : X) :
    (T ^ (n + 1)) x = T ((T ^ n) x) := by
  rw [add_comm n 1, zpow_add, zpow_one, MeasurableEquiv.mul_apply]

private lemma zpow_sub_one_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℤ) (x : X) :
    (T ^ (n - 1)) x = T.symm ((T ^ n) x) := by
  rw [sub_eq_add_neg, add_comm n (-1), zpow_add, zpow_neg_one, MeasurableEquiv.mul_apply,
    MeasurableEquiv.inv_eq_symm]

private noncomputable def glueMeasurableEquiv {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) (e₁ : s ≃ᵐ s) (e₂ : (sᶜ : Set X) ≃ᵐ (sᶜ : Set X)) : X ≃ᵐ X where
  toFun x := by classical exact if hx : x ∈ s then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
  invFun x := by classical exact if hx : x ∈ s then (e₁.symm ⟨x, hx⟩).1 else (e₂.symm ⟨x, hx⟩).1
  left_inv x := by
    classical
    by_cases hx : x ∈ s
    · have hmem : (e₁ ⟨x, hx⟩).1 ∈ s := (e₁ ⟨x, hx⟩).2; simp [hx, hmem]
    · have hmem : (e₂ ⟨x, hx⟩).1 ∉ s := (e₂ ⟨x, hx⟩).2; simp [hx, hmem]
  right_inv x := by
    classical
    by_cases hx : x ∈ s
    · have hmem : (e₁.symm ⟨x, hx⟩).1 ∈ s := (e₁.symm ⟨x, hx⟩).2; simp [hx, hmem]
    · have hmem : (e₂.symm ⟨x, hx⟩).1 ∉ s := (e₂.symm ⟨x, hx⟩).2; simp [hx, hmem]
  measurable_toFun := by
    classical
    exact Measurable.dite (f := fun z : s ↦ (e₁ z).1)
      (g := fun z : (sᶜ : Set X) ↦ (e₂ z).1)
      (measurable_subtype_coe.comp e₁.measurable) (measurable_subtype_coe.comp e₂.measurable) hs
  measurable_invFun := by
    classical
    exact Measurable.dite (f := fun z : s ↦ (e₁.symm z).1)
      (g := fun z : (sᶜ : Set X) ↦ (e₂.symm z).1)
      (measurable_subtype_coe.comp e₁.symm.measurable)
      (measurable_subtype_coe.comp e₂.symm.measurable) hs

private lemma glueMeasurableEquiv_zpow_mem {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) (e₁ : s ≃ᵐ s) (e₂ : (sᶜ : Set X) ≃ᵐ (sᶜ : Set X)) :
    ∀ (k : ℤ) (x : s), ((glueMeasurableEquiv hs e₁ e₂ ^ k) x.1) = ((e₁ ^ k) x).1 := by
  intro k; induction k using Int.induction_on with
  | zero => intro x; simp [MeasurableEquiv.one_apply]
  | succ n ih =>
    intro x; rw [zpow_add_one_apply, zpow_add_one_apply, ih x]
    dsimp [glueMeasurableEquiv]
    rw [dite_eq_left_of_eq_true (eq_true ((e₁ ^ (n : ℤ)) x).2)]
  | pred n ih =>
    intro x; rw [zpow_sub_one_apply, zpow_sub_one_apply, ih x]
    dsimp [glueMeasurableEquiv]
    rw [dite_eq_left_of_eq_true (eq_true ((e₁ ^ (-(n : ℤ))) x).2)]

private lemma glueMeasurableEquiv_zpow_notMem {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) (e₁ : s ≃ᵐ s) (e₂ : (sᶜ : Set X) ≃ᵐ (sᶜ : Set X)) :
    ∀ (k : ℤ) (x : (sᶜ : Set X)),
      ((glueMeasurableEquiv hs e₁ e₂ ^ k) x.1) = ((e₂ ^ k) x).1 := by
  intro k; induction k using Int.induction_on with
  | zero => intro x; simp [MeasurableEquiv.one_apply]
  | succ n ih =>
    intro x; rw [zpow_add_one_apply, zpow_add_one_apply, ih x]
    dsimp [glueMeasurableEquiv]
    rw [dite_eq_right_of_eq_false (eq_false ((e₂ ^ (n : ℤ)) x).2)]
  | pred n ih =>
    intro x; rw [zpow_sub_one_apply, zpow_sub_one_apply, ih x]
    dsimp [glueMeasurableEquiv]
    rw [dite_eq_right_of_eq_false (eq_false ((e₂ ^ (-(n : ℤ))) x).2)]

private lemma measurableSet_finiteClass {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE : E.IsCountableBorel) :
    MeasurableSet {x : X | {y : X | E x y}.Finite} := by
  classical
  obtain ⟨g, _, hg_meas, hg_rel⟩ := hE.exists_measurable_generators_id
  have heq : {x : X | {y : X | E x y}.Finite} =
      ⋃ N : ℕ, ⋂ k : ℕ, ⋃ j ∈ Finset.range (N + 1), {x : X | g k x = g j x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_range]
    constructor
    · intro hfin
      have hsub : ∀ y ∈ hfin.toFinset, ∃ j : ℕ, g j x = y := fun y hy ↦
        (hg_rel x y).mp (hfin.mem_toFinset.mp hy)
      choose idx hidx using hsub
      let N : ℕ := hfin.toFinset.attach.sup fun y ↦ idx y.1 y.2
      refine ⟨N, fun k ↦ ?_⟩
      have hgk : g k x ∈ hfin.toFinset := hfin.mem_toFinset.mpr ((hg_rel x (g k x)).mpr ⟨k, rfl⟩)
      refine ⟨idx (g k x) hgk, Nat.lt_succ_of_le ?_, (hidx (g k x) hgk).symm⟩
      exact Finset.le_sup (f := fun y : {y // y ∈ hfin.toFinset} ↦ idx y.1 y.2)
        (Finset.mem_attach _ ⟨g k x, hgk⟩)
    · rintro ⟨N, hN⟩
      refine ((Finset.range (N + 1)).finite_toSet.image (fun j ↦ g j x)).subset ?_
      intro y hy; obtain ⟨k, rfl⟩ := (hg_rel x y).mp hy; obtain ⟨j, hj, hkj⟩ := hN k
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr hj), hkj.symm⟩
  rw [heq]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦
    Finset.measurableSet_biUnion _ fun j _ ↦
      (hg_meas k).measurableSet_eq_of_standardBorel (hg_meas j)

section FiniteCyclicShiftHelpers

private noncomputable def finCls {Y : Type u} {E : Setoid Y}
    (hfin : ∀ x : Y, {y : Y | E x y}.Finite) (x : Y) : Finset Y :=
  (hfin x).toFinset

private lemma mem_finCls {Y : Type u} {E : Setoid Y}
    {hfin : ∀ x : Y, {y : Y | E x y}.Finite} {x z : Y} :
    z ∈ finCls hfin x ↔ E x z :=
  (hfin x).mem_toFinset

private lemma finCls_nonempty {Y : Type u} {E : Setoid Y}
    (hfin : ∀ x : Y, {y : Y | E x y}.Finite) (x : Y) : (finCls hfin x).Nonempty :=
  ⟨x, mem_finCls.mpr (E.refl x)⟩

private lemma finCls_eq_of_rel {Y : Type u} {E : Setoid Y}
    {hfin : ∀ x : Y, {y : Y | E x y}.Finite} {x y : Y} (hxy : E x y) :
    finCls hfin x = finCls hfin y := by
  ext z; simp only [mem_finCls]; exact ⟨fun h ↦ E.trans (E.symm hxy) h, fun h ↦ E.trans hxy h⟩

private noncomputable def finCycleNext {Y : Type u} [LinearOrder Y] {E : Setoid Y}
    (hfin : ∀ x : Y, {y : Y | E x y}.Finite) (x : Y) : Y := by
  classical
  exact if h : ((finCls hfin x).filter (fun z ↦ x < z)).Nonempty then
    ((finCls hfin x).filter (fun z ↦ x < z)).min' h
  else (finCls hfin x).min' (finCls_nonempty hfin x)

private noncomputable def finCyclePrev {Y : Type u} [LinearOrder Y] {E : Setoid Y}
    (hfin : ∀ x : Y, {y : Y | E x y}.Finite) (y : Y) : Y := by
  classical
  exact if h : ((finCls hfin y).filter (fun z ↦ z < y)).Nonempty then
    ((finCls hfin y).filter (fun z ↦ z < y)).max' h
  else (finCls hfin y).max' (finCls_nonempty hfin y)

private lemma finCycleNext_rel {Y : Type u} [LinearOrder Y] {E : Setoid Y}
    (hfin : ∀ x : Y, {y : Y | E x y}.Finite) (x : Y) : E x (finCycleNext hfin x) := by
  classical
  dsimp only [finCycleNext]; split_ifs with h
  · exact mem_finCls.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact mem_finCls.mp (Finset.min'_mem _ (finCls_nonempty hfin x))

private lemma finCyclePrev_rel {Y : Type u} [LinearOrder Y] {E : Setoid Y}
    (hfin : ∀ x : Y, {y : Y | E x y}.Finite) (y : Y) : E y (finCyclePrev hfin y) := by
  classical
  dsimp only [finCyclePrev]; split_ifs with h
  · exact mem_finCls.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · exact mem_finCls.mp (Finset.max'_mem _ (finCls_nonempty hfin y))

private lemma finCyclePrev_finCycleNext {Y : Type u} [LinearOrder Y] {E : Setoid Y}
    (hfin : ∀ x : Y, {y : Y | E x y}.Finite) (x : Y) :
    finCyclePrev hfin (finCycleNext hfin x) = x := by
  classical
  have hce : finCls hfin (finCycleNext hfin x) = finCls hfin x :=
    (finCls_eq_of_rel (finCycleNext_rel hfin x)).symm
  by_cases h : ((finCls hfin x).filter (fun z ↦ x < z)).Nonempty
  · have hnx : finCycleNext hfin x = ((finCls hfin x).filter (fun z ↦ x < z)).min' h :=
      dite_eq_left_of_eq_true (eq_true h)
    have hxlt : x < finCycleNext hfin x :=
      hnx ▸ (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    have hne_prev : ((finCls hfin (finCycleNext hfin x)).filter
        (fun z ↦ z < finCycleNext hfin x)).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨mem_finCls.mpr (E.symm (finCycleNext_rel hfin x)), hxlt⟩⟩
    rw [show finCyclePrev hfin (finCycleNext hfin x) =
      ((finCls hfin (finCycleNext hfin x)).filter (fun z ↦ z < finCycleNext hfin x)).max'
        hne_prev from dite_eq_left_of_eq_true (eq_true hne_prev)]
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun z hz ↦ ?_
      rw [Finset.mem_filter, hce] at hz; by_contra hzx
      have hmin_le : finCycleNext hfin x ≤ z :=
        hnx ▸ Finset.min'_le _ z (Finset.mem_filter.mpr ⟨hz.1, lt_of_not_ge hzx⟩)
      exact not_lt_of_ge hmin_le hz.2
    · exact Finset.le_max' _ _
        (Finset.mem_filter.mpr ⟨mem_finCls.mpr (E.symm (finCycleNext_rel hfin x)), hxlt⟩)
  · have hnx : finCycleNext hfin x = (finCls hfin x).min' (finCls_nonempty hfin x) :=
      dite_eq_right_of_eq_false (eq_false h)
    have hmax : ∀ z ∈ finCls hfin x, z ≤ x := fun z hz ↦ by
      by_contra hlt; exact h ⟨z, Finset.mem_filter.mpr ⟨hz, lt_of_not_ge hlt⟩⟩
    have hnot_prev : ¬ ((finCls hfin (finCycleNext hfin x)).filter
        (fun z ↦ z < finCycleNext hfin x)).Nonempty := by
      rintro ⟨z, hz⟩; rw [Finset.mem_filter, hce] at hz
      have hmin_le : finCycleNext hfin x ≤ z := hnx ▸ Finset.min'_le _ z hz.1
      exact not_lt_of_ge hmin_le hz.2
    rw [show finCyclePrev hfin (finCycleNext hfin x) =
      (finCls hfin (finCycleNext hfin x)).max' (finCls_nonempty hfin (finCycleNext hfin x)) from
      dite_eq_right_of_eq_false (eq_false hnot_prev)]
    exact le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ hmax z (hce ▸ hz))
      (Finset.le_max' _ _ (mem_finCls.mpr (E.symm (finCycleNext_rel hfin x))))

private lemma finCycleNext_finCyclePrev {Y : Type u} [LinearOrder Y] {E : Setoid Y}
    (hfin : ∀ x : Y, {y : Y | E x y}.Finite) (y : Y) :
    finCycleNext hfin (finCyclePrev hfin y) = y := by
  classical
  have hce : finCls hfin (finCyclePrev hfin y) = finCls hfin y :=
    (finCls_eq_of_rel (finCyclePrev_rel hfin y)).symm
  by_cases h : ((finCls hfin y).filter (fun z ↦ z < y)).Nonempty
  · have hpy : finCyclePrev hfin y = ((finCls hfin y).filter (fun z ↦ z < y)).max' h :=
      dite_eq_left_of_eq_true (eq_true h)
    have hlt_y : finCyclePrev hfin y < y :=
      hpy ▸ (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
    have hne_next : ((finCls hfin (finCyclePrev hfin y)).filter
        (fun z ↦ finCyclePrev hfin y < z)).Nonempty :=
      ⟨y, Finset.mem_filter.mpr ⟨mem_finCls.mpr (E.symm (finCyclePrev_rel hfin y)), hlt_y⟩⟩
    rw [show finCycleNext hfin (finCyclePrev hfin y) =
      ((finCls hfin (finCyclePrev hfin y)).filter (fun z ↦ finCyclePrev hfin y < z)).min'
        hne_next from dite_eq_left_of_eq_true (eq_true hne_next)]
    apply le_antisymm
    · exact Finset.min'_le _ _
        (Finset.mem_filter.mpr ⟨mem_finCls.mpr (E.symm (finCyclePrev_rel hfin y)), hlt_y⟩)
    · refine Finset.le_min' _ _ _ fun z hz ↦ ?_
      rw [Finset.mem_filter, hce] at hz; by_contra hyz
      have hlt_zy : z < y := lt_of_not_ge hyz
      have hle_max : z ≤ ((finCls hfin y).filter (fun w ↦ w < y)).max' h :=
        Finset.le_max' _ z (Finset.mem_filter.mpr ⟨hz.1, hlt_zy⟩)
      rw [← hpy] at hle_max
      exact not_lt_of_ge hle_max hz.2
  · have hpy : finCyclePrev hfin y = (finCls hfin y).max' (finCls_nonempty hfin y) :=
      dite_eq_right_of_eq_false (eq_false h)
    have hmin : ∀ z ∈ finCls hfin y, y ≤ z := fun z hz ↦ by
      by_contra hlt; exact h ⟨z, Finset.mem_filter.mpr ⟨hz, lt_of_not_ge hlt⟩⟩
    have hnot_next : ¬ ((finCls hfin (finCyclePrev hfin y)).filter
        (fun z ↦ finCyclePrev hfin y < z)).Nonempty := by
      rintro ⟨z, hz⟩; rw [Finset.mem_filter, hce] at hz
      have hle_max : z ≤ finCyclePrev hfin y := hpy ▸ Finset.le_max' _ z hz.1
      exact not_lt_of_ge hle_max hz.2
    rw [show finCycleNext hfin (finCyclePrev hfin y) =
      (finCls hfin (finCyclePrev hfin y)).min' (finCls_nonempty hfin (finCyclePrev hfin y)) from
      dite_eq_right_of_eq_false (eq_false hnot_next)]
    exact le_antisymm (Finset.min'_le _ _ (mem_finCls.mpr (E.symm (finCyclePrev_rel hfin y))))
      (Finset.le_min' _ _ _ fun z hz ↦ hmin z (hce ▸ hz))

private lemma finCycleNext_iterate_of_le {Y : Type u} [LinearOrder Y] {E : Setoid Y}
    (hfin : ∀ x : Y, {y : Y | E x y}.Finite) :
    ∀ (n : ℕ) (a b : Y), E a b → a ≤ b →
      ((finCls hfin a).filter (fun w ↦ a ≤ w ∧ w < b)).card = n →
      ∃ m : ℕ, ((finCycleNext hfin)^[m]) a = b := by
  classical
  intro n
  induction n with
  | zero =>
    intro a b _ hab hcard; refine ⟨0, ?_⟩; by_contra hne
    have hpos : 0 < ((finCls hfin a).filter (fun w ↦ a ≤ w ∧ w < b)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨mem_finCls.mpr (E.refl a), le_rfl,
        lt_of_le_of_ne hab hne⟩⟩
    omega
  | succ n ih =>
    intro a b hab_rel hab_le hcard
    have hne : a ≠ b := by
      rintro rfl
      have he : ((finCls hfin a).filter (fun w ↦ a ≤ w ∧ w < a)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ ⟨h1, h2⟩; exact not_lt_of_ge h1 h2
      omega
    have hlt : a < b := lt_of_le_of_ne hab_le hne
    have hex : ((finCls hfin a).filter (fun z ↦ a < z)).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨mem_finCls.mpr hab_rel, hlt⟩⟩
    have hna_eq : finCycleNext hfin a = ((finCls hfin a).filter (fun z ↦ a < z)).min' hex :=
      dite_eq_left_of_eq_true (eq_true hex)
    have hna_gt : a < finCycleNext hfin a :=
      hna_eq ▸ (Finset.mem_filter.mp (Finset.min'_mem _ hex)).2
    have hna_le : finCycleNext hfin a ≤ b := hna_eq ▸ Finset.min'_le _ b
      (Finset.mem_filter.mpr ⟨mem_finCls.mpr hab_rel, hlt⟩)
    have hfilter_eq : (finCls hfin (finCycleNext hfin a)).filter
        (fun w ↦ finCycleNext hfin a ≤ w ∧ w < b) =
        ((finCls hfin a).filter (fun w ↦ a ≤ w ∧ w < b)).erase a := by
      rw [finCls_eq_of_rel (finCycleNext_rel hfin a)]
      ext w; simp only [Finset.mem_filter, Finset.mem_erase, mem_finCls]
      constructor
      · rintro ⟨hw, hna_w, hwb⟩
        have hlt_aw : a < w := lt_of_lt_of_le hna_gt hna_w
        exact ⟨ne_of_gt hlt_aw, hw, le_of_lt hlt_aw, hwb⟩
      · rintro ⟨hne_w, hw, haw, hwb⟩
        refine ⟨hw, ?_, hwb⟩
        have hle : ((finCls hfin a).filter (fun z ↦ a < z)).min' hex ≤ w :=
          Finset.min'_le _ w (Finset.mem_filter.mpr
            ⟨mem_finCls.mpr (E.trans (finCycleNext_rel hfin a) hw),
              lt_of_le_of_ne haw hne_w.symm⟩)
        rwa [← hna_eq] at hle
    have ha_mem : a ∈ (finCls hfin a).filter (fun w ↦ a ≤ w ∧ w < b) :=
      Finset.mem_filter.mpr ⟨mem_finCls.mpr (E.refl a), le_rfl, hlt⟩
    have hcard' : ((finCls hfin (finCycleNext hfin a)).filter
        (fun w ↦ finCycleNext hfin a ≤ w ∧ w < b)).card = n := by
      rw [hfilter_eq, Finset.card_erase_of_mem ha_mem, hcard]; rfl
    obtain ⟨m, hm⟩ := ih (finCycleNext hfin a) b
      (E.trans (E.symm (finCycleNext_rel hfin a)) hab_rel) hna_le hcard'
    exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩

end FiniteCyclicShiftHelpers

private lemma finiteBorel_exists_intOrbitSetoid {Y : Type u} [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {E : Setoid Y} (hE : E.IsFiniteBorel) :
    ∃ T : Y ≃ᵐ Y, E = intOrbitSetoid T := by
  classical
  let _ : LinearOrder Y := Descriptive.borelLinearOrder Y
  obtain ⟨g, _, hg_meas, hg_rel⟩ := hE.isCountableBorel.exists_measurable_generators_id
  let next : Y → Y := finCycleNext hE.finite_equivClass
  let prev : Y → Y := finCyclePrev hE.finite_equivClass
  have hnext_rel : ∀ x : Y, E x (next x) := finCycleNext_rel hE.finite_equivClass
  have hprev_rel : ∀ y : Y, E y (prev y) := finCyclePrev_rel hE.finite_equivClass
  have hleft_inv : LeftInverse prev next := finCyclePrev_finCycleNext hE.finite_equivClass
  have hright_inv : RightInverse prev next := finCycleNext_finCyclePrev hE.finite_equivClass
  let G : Set (Y × Y) := {p : Y × Y |
    E p.1 p.2 ∧
      ((Descriptive.BorelLT p.1 p.2 ∧
          ∀ k : ℕ, Descriptive.BorelLT p.1 (g k p.1) → Descriptive.BorelLE p.2 (g k p.1)) ∨
       ((∀ k : ℕ, Descriptive.BorelLE (g k p.1) p.1) ∧
          ∀ k : ℕ, Descriptive.BorelLE p.2 (g k p.1)))}
  have hG_meas : MeasurableSet G := by
    have hlt_gk : ∀ k : ℕ, MeasurableSet {p : Y × Y | Descriptive.BorelLT p.1 (g k p.1)} :=
      fun k ↦ measurable_fst.measurableSet_borelLT ((hg_meas k).comp measurable_fst)
    have hle_gk1 : ∀ k : ℕ, MeasurableSet {p : Y × Y | Descriptive.BorelLE p.2 (g k p.1)} :=
      fun k ↦ measurable_snd.measurableSet_borelLE ((hg_meas k).comp measurable_fst)
    have hle_gk2 : ∀ k : ℕ, MeasurableSet {p : Y × Y | Descriptive.BorelLE (g k p.1) p.1} :=
      fun k ↦ ((hg_meas k).comp measurable_fst).measurableSet_borelLE measurable_fst
    have hG_eq : G = {p : Y × Y | E p.1 p.2} ∩
        (({p : Y × Y | Descriptive.BorelLT p.1 p.2} ∩
            ⋂ k : ℕ, ({p : Y × Y | Descriptive.BorelLT p.1 (g k p.1)}ᶜ ∪
              {p : Y × Y | Descriptive.BorelLE p.2 (g k p.1)})) ∪
         ((⋂ k : ℕ, {p : Y × Y | Descriptive.BorelLE (g k p.1) p.1}) ∩
            (⋂ k : ℕ, {p : Y × Y | Descriptive.BorelLE p.2 (g k p.1)}))) := by
      ext ⟨x, y⟩; simp [G, imp_iff_not_or]
    rw [hG_eq]
    exact hE.isBorel.measurableSet_setOf.inter
      ((Descriptive.measurableSet_borelLT.inter
        (MeasurableSet.iInter fun k ↦ (hlt_gk k).compl.union (hle_gk1 k))).union
        ((MeasurableSet.iInter hle_gk2).inter (MeasurableSet.iInter hle_gk1)))
  have hG_iff : ∀ x y : Y, (x, y) ∈ G ↔ y = next x := fun x y ↦ by
    constructor
    · rintro ⟨hxy, ⟨hxlt, hmin⟩ | ⟨hmax, hmin⟩⟩
      · have hex : ((finCls hE.finite_equivClass x).filter (fun z ↦ x < z)).Nonempty :=
          ⟨y, Finset.mem_filter.mpr ⟨mem_finCls.mpr hxy, Descriptive.borelLT_iff.mp hxlt⟩⟩
        have hnx_eq : next x =
            ((finCls hE.finite_equivClass x).filter (fun z ↦ x < z)).min' hex :=
          dite_eq_left_of_eq_true (eq_true hex)
        have hxlt_nx : x < next x :=
          hnx_eq ▸ (Finset.mem_filter.mp (Finset.min'_mem _ hex)).2
        obtain ⟨k, hgk⟩ := (hg_rel x (next x)).mp (hnext_rel x)
        have h1 : y ≤ next x := by
          rw [← hgk]; exact Descriptive.borelLE_iff.mp
            (hmin k (Descriptive.borelLT_iff.mpr (hgk ▸ hxlt_nx)))
        have h2 : next x ≤ y := hnx_eq ▸ Finset.min'_le _ y
          (Finset.mem_filter.mpr ⟨mem_finCls.mpr hxy, Descriptive.borelLT_iff.mp hxlt⟩)
        exact le_antisymm h1 h2
      · have hno : ¬ ((finCls hE.finite_equivClass x).filter (fun z ↦ x < z)).Nonempty := by
          rintro ⟨z, hz⟩; rw [Finset.mem_filter, mem_finCls] at hz
          obtain ⟨k, hgk⟩ := (hg_rel x z).mp hz.1
          have hle := Descriptive.borelLE_iff.mp (hmax k); rw [hgk] at hle
          exact not_lt_of_ge hle hz.2
        have hnx_eq : next x =
            (finCls hE.finite_equivClass x).min' (finCls_nonempty hE.finite_equivClass x) :=
          dite_eq_right_of_eq_false (eq_false hno)
        obtain ⟨k₁, hgk₁⟩ := (hg_rel x (next x)).mp (hnext_rel x)
        have h1 : y ≤ next x := by rw [← hgk₁]; exact Descriptive.borelLE_iff.mp (hmin k₁)
        have h2 : next x ≤ y := hnx_eq ▸ Finset.min'_le _ y (mem_finCls.mpr hxy)
        exact le_antisymm h1 h2
    · rintro rfl; refine ⟨hnext_rel x, ?_⟩
      by_cases h : ((finCls hE.finite_equivClass x).filter (fun z ↦ x < z)).Nonempty
      · left
        have hnx_eq : next x =
            ((finCls hE.finite_equivClass x).filter (fun z ↦ x < z)).min' h :=
          dite_eq_left_of_eq_true (eq_true h)
        refine ⟨Descriptive.borelLT_iff.mpr
            (hnx_eq ▸ (Finset.mem_filter.mp (Finset.min'_mem _ h)).2), fun k hk ↦ ?_⟩
        exact Descriptive.borelLE_iff.mpr (hnx_eq ▸ Finset.min'_le _ (g k x)
          (Finset.mem_filter.mpr ⟨mem_finCls.mpr ((hg_rel x (g k x)).mpr ⟨k, rfl⟩),
            Descriptive.borelLT_iff.mp hk⟩))
      · right
        have hnx_eq : next x =
            (finCls hE.finite_equivClass x).min' (finCls_nonempty hE.finite_equivClass x) :=
          dite_eq_right_of_eq_false (eq_false h)
        refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
        · by_contra hnot; have hlt := Descriptive.not_borelLE.mp hnot
          exact h ⟨g k x, Finset.mem_filter.mpr
            ⟨mem_finCls.mpr ((hg_rel x (g k x)).mpr ⟨k, rfl⟩), Descriptive.borelLT_iff.mp hlt⟩⟩
        · exact Descriptive.borelLE_iff.mpr (hnx_eq ▸ Finset.min'_le _ (g k x)
            (mem_finCls.mpr ((hg_rel x (g k x)).mpr ⟨k, rfl⟩)))
  have hnext_meas : Measurable next := measurable_of_borel_graph (by
    have heq : {p : Y × Y | p.2 = next p.1} = G := by ext ⟨x, y⟩; exact (hG_iff x y).symm
    rw [heq]; exact hG_meas)
  have hprev_meas : Measurable prev := measurable_of_borel_graph (by
    have heq : {p : Y × Y | p.2 = prev p.1} = Prod.swap ⁻¹' G := by
      ext ⟨y, x⟩; change x = prev y ↔ (x, y) ∈ G; rw [hG_iff]
      exact ⟨fun h ↦ h ▸ (hright_inv y).symm, fun h ↦ h ▸ (hleft_inv x).symm⟩
    rw [heq]; exact hG_meas.preimage measurable_swap)
  let T : Y ≃ᵐ Y :=
    { toFun := next, invFun := prev, left_inv := hleft_inv, right_inv := hright_inv,
      measurable_toFun := hnext_meas, measurable_invFun := hprev_meas }
  refine ⟨T, Setoid.ext fun x y ↦ ⟨fun hxy ↦ ?_, ?_⟩⟩
  · have hnat_zpow : ∀ (m : ℕ) (z : Y), (T ^ (m : ℤ)) z = (next^[m]) z := fun m ↦ by
      induction m with
      | zero => intro z; simp [MeasurableEquiv.one_apply]
      | succ m ih =>
        intro z; rw [Nat.cast_succ, zpow_add_one_apply, ih, Function.iterate_succ_apply']; rfl
    rcases le_total x y with hxy_le | hyx_le
    · obtain ⟨m, hm⟩ := finCycleNext_iterate_of_le hE.finite_equivClass _ x y hxy hxy_le rfl
      exact ⟨(m : ℤ), by rw [hnat_zpow, hm]⟩
    · obtain ⟨m, hm⟩ := finCycleNext_iterate_of_le hE.finite_equivClass _ y x
        (E.symm hxy) hyx_le rfl
      refine ⟨-(m : ℤ), ?_⟩
      calc (T ^ (-(m : ℤ))) x = (T ^ (-(m : ℤ))) ((T ^ (m : ℤ)) y) := by rw [hnat_zpow, hm]
        _ = y := by
          rw [← MeasurableEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
            MeasurableEquiv.one_apply]
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on generalizing x with
    | zero => rw [zpow_zero, MeasurableEquiv.one_apply]
    | succ n ih =>
      rw [zpow_add_one_apply]
      exact E.trans (ih x) (hnext_rel _)
    | pred n ih =>
      rw [zpow_sub_one_apply]
      exact E.trans (ih x) (hprev_rel _)

private lemma aperiodicHyperfinite_exists_intOrbitSetoid {Z : Type u} [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {E : Setoid Z} (hE : E.IsHyperfiniteBorel)
    (hAp : E.IsAperiodic) : ∃ T : Z ≃ᵐ Z, E = intOrbitSetoid T := by
  classical
  obtain ⟨lt, hlt⟩ := hE.exists_borel_zetaOrder hAp
  obtain ⟨g, _, hg_meas, hg_rel⟩ := hE.isCountableBorel.exists_measurable_generators_id
  let succ : Z → Z := fun x ↦ Classical.choose (hlt.exists_succ x)
  let pred : Z → Z := fun y ↦ Classical.choose (hlt.exists_pred y)
  have hsucc_spec : ∀ x : Z, E x (succ x) ∧ lt x (succ x) ∧ ∀ z : Z, lt x z → ¬ lt z (succ x) :=
    fun x ↦ Classical.choose_spec (hlt.exists_succ x)
  have hpred_spec : ∀ y : Z, E y (pred y) ∧ lt (pred y) y ∧ ∀ z : Z, lt z y → ¬ lt (pred y) z :=
    fun y ↦ Classical.choose_spec (hlt.exists_pred y)
  let G : Set (Z × Z) := {p : Z × Z | E p.1 p.2 ∧ lt p.1 p.2 ∧ ∀ z : Z, lt p.1 z → ¬ lt z p.2}
  have hG_uniq_r : ∀ {x y₁ y₂ : Z}, (x, y₁) ∈ G → (x, y₂) ∈ G → y₁ = y₂ :=
    fun {x y₁ y₂} h1 h2 ↦ by
      rcases hlt.trichotomy (E.trans (E.symm h1.1) h2.1) with h12 | rfl | h21
      · exact (h2.2.2 y₁ h1.2.1 h12).elim
      · rfl
      · exact (h1.2.2 y₂ h2.2.1 h21).elim
  have hG_uniq_l : ∀ {x₁ x₂ y : Z}, (x₁, y) ∈ G → (x₂, y) ∈ G → x₁ = x₂ :=
    fun {x₁ x₂ y} h1 h2 ↦ by
      rcases hlt.trichotomy (E.trans h1.1 (E.symm h2.1)) with h12 | rfl | h21
      · exact (h1.2.2 x₂ h12 h2.2.1).elim
      · rfl
      · exact (h2.2.2 x₁ h21 h1.2.1).elim
  have hG_iff : ∀ x y : Z, (x, y) ∈ G ↔ y = succ x := fun x y ↦
    ⟨fun h ↦ hG_uniq_r h (hsucc_spec x), fun h ↦ h ▸ hsucc_spec x⟩
  have hpred_mem_G : ∀ y : Z, (pred y, y) ∈ G := fun y ↦ by
    obtain ⟨hp_rel, hp_lt, hp_min⟩ := hpred_spec y
    exact ⟨E.symm hp_rel, hp_lt, fun z hlt_pz hlt_zy ↦ hp_min z hlt_zy hlt_pz⟩
  have hleft_inv : LeftInverse pred succ := fun x ↦ hG_uniq_l (hpred_mem_G (succ x)) (hsucc_spec x)
  have hright_inv : RightInverse pred succ :=
    fun y ↦ hG_uniq_r (hsucc_spec (pred y)) (hpred_mem_G y)
  have hG_meas : MeasurableSet G := by
    have heq : G = {p : Z × Z | E p.1 p.2} ∩ {p : Z × Z | lt p.1 p.2} ∩
        ⋂ k : ℕ, ({p : Z × Z | lt p.1 (g k p.1)}ᶜ ∪ {p : Z × Z | lt (g k p.1) p.2}ᶜ) := by
      ext ⟨x, y⟩; simp only [G, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_compl_iff]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun k ↦ not_or_of_imp (h3 (g k x))⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun z hxz hzy ↦ ?_⟩⟩
      obtain ⟨k, rfl⟩ := (hg_rel x z).mp (hlt.rel_equiv hxz)
      rcases h3 k with h | h <;> exact h (by assumption)
    rw [heq]
    have hlt_gk1 : ∀ k : ℕ, MeasurableSet {p : Z × Z | lt p.1 (g k p.1)} := fun k ↦
      (measurable_fst.prodMk ((hg_meas k).comp measurable_fst)) hlt.measurableSet_rel
    have hlt_gk2 : ∀ k : ℕ, MeasurableSet {p : Z × Z | lt (g k p.1) p.2} := fun k ↦
      (((hg_meas k).comp measurable_fst).prodMk measurable_snd) hlt.measurableSet_rel
    exact (hE.isBorel.measurableSet_setOf.inter hlt.measurableSet_rel).inter
      (MeasurableSet.iInter fun k ↦ (hlt_gk1 k).compl.union (hlt_gk2 k).compl)
  have hsucc_meas : Measurable succ := measurable_of_borel_graph (by
    have heq : {p : Z × Z | p.2 = succ p.1} = G := by ext ⟨x, y⟩; exact (hG_iff x y).symm
    rw [heq]; exact hG_meas)
  have hpred_meas : Measurable pred := measurable_of_borel_graph (by
    have heq : {p : Z × Z | p.2 = pred p.1} = Prod.swap ⁻¹' G := by
      ext ⟨y, x⟩; change x = pred y ↔ (x, y) ∈ G
      exact ⟨fun h ↦ h ▸ hpred_mem_G y, fun h ↦ hG_uniq_l h (hpred_mem_G y)⟩
    rw [heq]; exact hG_meas.preimage measurable_swap)
  let T : Z ≃ᵐ Z :=
    { toFun := succ, invFun := pred, left_inv := hleft_inv, right_inv := hright_inv,
      measurable_toFun := hsucc_meas, measurable_invFun := hpred_meas }
  refine ⟨T, Setoid.ext fun x y ↦ ⟨fun hxy ↦ ?_, ?_⟩⟩
  · obtain ⟨e, he⟩ := hlt.exists_equiv_int x
    have he_succ : ∀ w : {z : Z // E x z},
        e ⟨succ w.1, E.trans w.2 (hsucc_spec w.1).1⟩ = e w + 1 := fun w ↦ by
      have hlt_w := (he w ⟨succ w.1, E.trans w.2 (hsucc_spec w.1).1⟩).mp (hsucc_spec w.1).2.1
      apply le_antisymm
      · by_contra hgt
        have hlt1 : e w < e (e.symm (e w + 1)) := by rw [e.apply_symm_apply]; omega
        have hlt2 : e (e.symm (e w + 1)) < e ⟨succ w.1, E.trans w.2 (hsucc_spec w.1).1⟩ := by
          rw [e.apply_symm_apply]; omega
        exact (hsucc_spec w.1).2.2 (e.symm (e w + 1)).1 ((he _ _).mpr hlt1) ((he _ _).mpr hlt2)
      · omega
    have hE_zpow : ∀ (k : ℤ), E x ((T ^ k) x) := fun k ↦ by
      induction k using Int.induction_on with
      | zero => rw [zpow_zero, MeasurableEquiv.one_apply]
      | succ n ih =>
        rw [zpow_add_one_apply]
        exact E.trans ih (hsucc_spec _).1
      | pred n ih =>
        rw [zpow_sub_one_apply]
        exact E.trans ih (hpred_spec _).1
    have he_zpow : ∀ k : ℤ, e ⟨(T ^ k) x, hE_zpow k⟩ = e ⟨x, E.refl x⟩ + k := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp [MeasurableEquiv.one_apply]
      | succ n ih =>
        have hstep := he_succ ⟨(T ^ (n : ℤ)) x, hE_zpow n⟩
        have hsub : (⟨(T ^ ((n : ℤ) + 1)) x, hE_zpow ((n : ℤ) + 1)⟩ : {z : Z // E x z}) =
            ⟨succ ((T ^ (n : ℤ)) x), E.trans (hE_zpow n) (hsucc_spec _).1⟩ :=
          Subtype.ext (zpow_add_one_apply T (n : ℤ) x)
        rw [hsub, hstep, ih]; ring
      | pred n ih =>
        have hprev_eq : succ ((T ^ (-(n : ℤ) - 1)) x) = (T ^ (-(n : ℤ))) x := by
          rw [zpow_sub_one_apply]; exact hright_inv ((T ^ (-(n : ℤ))) x)
        have hstep := he_succ ⟨(T ^ (-(n : ℤ) - 1)) x, hE_zpow (-(n : ℤ) - 1)⟩
        have hsub : (⟨succ ((T ^ (-(n : ℤ) - 1)) x),
            E.trans (hE_zpow (-(n : ℤ) - 1)) (hsucc_spec _).1⟩ : {z : Z // E x z}) =
            ⟨(T ^ (-(n : ℤ))) x, hE_zpow (-(n : ℤ))⟩ := Subtype.ext hprev_eq
        rw [hsub, ih] at hstep; omega
    let k : ℤ := e ⟨y, hxy⟩ - e ⟨x, E.refl x⟩
    have heq_sub : (⟨(T ^ k) x, hE_zpow k⟩ : {z : Z // E x z}) = ⟨y, hxy⟩ :=
      e.injective (by rw [he_zpow]; dsimp only [k]; ring)
    exact ⟨k, congrArg Subtype.val heq_sub⟩
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on generalizing x with
    | zero => rw [zpow_zero, MeasurableEquiv.one_apply]
    | succ n ih =>
      rw [zpow_add_one_apply]
      exact E.trans (ih x) (hsucc_spec _).1
    | pred n ih =>
      rw [zpow_sub_one_apply]
      exact E.trans (ih x) (hpred_spec _).1

private lemma zpow_natCast_eq_iterate {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ)
    (x : X) : (T ^ (n : ℤ)) x = (T : X → X)^[n] x := by
  induction n generalizing x with
  | zero => simp [MeasurableEquiv.one_apply]
  | succ n ih =>
    rw [Nat.cast_succ, zpow_add, zpow_one, MeasurableEquiv.mul_apply,
      Function.iterate_succ_apply, ih]

private lemma zpow_neg_natCast_eq_iterate_symm {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (n : ℕ) (x : X) : (T ^ (-(n : ℤ))) x = (T.symm : X → X)^[n] x := by
  induction n generalizing x with
  | zero => simp [MeasurableEquiv.one_apply]
  | succ n ih =>
    rw [Nat.cast_succ, neg_add, zpow_add, zpow_neg_one, MeasurableEquiv.mul_apply,
      MeasurableEquiv.inv_eq_symm, Function.iterate_succ_apply, ih]

private lemma aperiodicZAction_borelReducible_eZero {A : Type u} [MeasurableSpace A]
    [StandardBorelSpace A] (T : A ≃ᵐ A)
    (haper : ∀ x : A, ∀ n : ℕ, 0 < n → (T : A → A)^[n] x ≠ x) :
    (intOrbitSetoid T).BorelReducible TauCeti.eZero := by
  classical
  obtain ⟨M, _, hM_anti, hM_meas, hM_fwd, hM_bwd, hM_empty⟩ :=
    Dynamics.exists_nested_vanishing_complete_sections T haper
  have hnotReal : ¬ Countable ℝ := fun h ↦ Cardinal.not_countable_real (@Set.countable_univ ℝ h)
  let φ : A → (ℕ → Bool) :=
    (PolishSpace.measurableEquivNatBoolOfNotCountable hnotReal) ∘ embeddingReal A
  have hφ_meas : Measurable φ :=
    (PolishSpace.measurableEquivNatBoolOfNotCountable hnotReal).measurable.comp
      (measurable_embeddingReal A)
  have hφ_inj : Injective φ :=
    (PolishSpace.measurableEquivNatBoolOfNotCountable hnotReal).injective.comp
      (measurableEmbedding_embeddingReal A).injective
  have hbwd_hit : ∀ (n : ℕ) (x : A), ∃ k : ℕ, (T ^ (-(k : ℤ))) x ∈ M n := fun n x ↦
    let ⟨k, _, hk⟩ := hM_bwd n x; ⟨k, by rwa [zpow_neg_natCast_eq_iterate_symm]⟩
  have hfwd_hit : ∀ (n : ℕ) (x : A), ∃ k : ℕ, 1 ≤ k ∧ (T ^ (k : ℤ)) x ∈ M n := fun n x ↦
    let ⟨k, hk1, hk⟩ := hM_fwd n x; ⟨k, hk1, by rwa [zpow_natCast_eq_iterate]⟩
  let c : ℕ → A → ℕ := fun n x ↦ Nat.find (hbwd_hit n x)
  let b : ℕ → A → A := fun n x ↦ (T ^ (-(c n x : ℤ))) x
  let L_raw : ℕ → A → ℕ := fun n z ↦ Nat.find (hfwd_hit n z)
  let L : ℕ → A → ℕ := fun n x ↦ L_raw n (b n x)
  have hc_mem : ∀ n x, b n x ∈ M n := fun n x ↦ Nat.find_spec (hbwd_hit n x)
  have hc_min : ∀ n x {r : ℕ}, r < c n x → (T ^ (-(r : ℤ))) x ∉ M n := fun n x r hr ↦
    Nat.find_min (hbwd_hit n x) hr
  have hc_le_of : ∀ {n : ℕ} {x : A} {k : ℕ}, (T ^ (-(k : ℤ))) x ∈ M n → c n x ≤ k :=
    fun h ↦ Nat.find_min' _ h
  have hc_mono : ∀ n x, c n x ≤ c (n + 1) x := fun n x ↦
    hc_le_of (hM_anti (Nat.le_succ n) (hc_mem (n + 1) x))
  have hc_le_mono : ∀ x {a b0 : ℕ}, a ≤ b0 → c a x ≤ c b0 x := fun x {a b0} hab ↦
    monotone_nat_of_le_succ (fun k ↦ hc_mono k x) hab
  have hL_pos : ∀ n x, 1 ≤ L n x := fun n x ↦ (Nat.find_spec (hfwd_hit n (b n x))).1
  have hc_lt_L : ∀ n x, c n x < L n x := fun n x ↦ by
    by_contra hge; have hle : L n x ≤ c n x := Nat.le_of_not_gt hge
    have hmem : (T ^ (-((c n x - L n x : ℕ) : ℤ))) x ∈ M n := by
      have heq : -((c n x - L n x : ℕ) : ℤ) = (L n x : ℤ) + -(c n x : ℤ) := by omega
      rw [heq, zpow_add, MeasurableEquiv.mul_apply]; exact (Nat.find_spec (hfwd_hit n (b n x))).2
    exact hc_min n x (Nat.sub_lt_of_pos_le (hL_pos n x) hle) hmem
  have hc_meas : ∀ n : ℕ, Measurable (c n) := fun n ↦
    measurable_into_countable fun k ↦ by
      have heq : c n ⁻¹' {k} =
          ((T ^ (-(k : ℤ))) ⁻¹' M n) ∩ ⋂ r < k, ((T ^ (-(r : ℤ))) ⁻¹' M n)ᶜ := by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
        refine ⟨fun h ↦ ⟨h ▸ hc_mem n x, fun r hr ↦ hc_min n x (h ▸ hr)⟩, fun ⟨hk, hmin⟩ ↦ ?_⟩
        exact le_antisymm (hc_le_of hk) (by
          by_contra hlt; exact hmin (c n x) (Nat.lt_of_not_ge hlt) (hc_mem n x))
      rw [heq]; exact ((T ^ (-(k : ℤ))).measurable (hM_meas n)).inter
        (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
          ((T ^ (-(r : ℤ))).measurable (hM_meas n)).compl)
  have hb_meas : ∀ n : ℕ, Measurable (b n) := fun n S hS ↦ by
    have heq : b n ⁻¹' S = ⋃ k : ℕ, (c n ⁻¹' {k} ∩ (T ^ (-(k : ℤ))) ⁻¹' S) := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ ⟨c n x, rfl, hx⟩, fun ⟨k, hk, hx⟩ ↦ by simpa [b, hk] using hx⟩
    rw [heq]; exact MeasurableSet.iUnion fun k ↦
      ((hc_meas n) (measurableSet_singleton k)).inter ((T ^ (-(k : ℤ))).measurable hS)
  have hLraw_meas : ∀ n : ℕ, Measurable (L_raw n) := fun n ↦
    measurable_into_countable fun k ↦ by
      have heq : L_raw n ⁻¹' {k} = if hk : 1 ≤ k then
          ((T ^ (k : ℤ)) ⁻¹' M n) ∩ ⋂ r ∈ Finset.Ico 1 k, ((T ^ (r : ℤ)) ⁻¹' M n)ᶜ else ∅ := by
        ext z; by_cases hk : 1 ≤ k
        · simp only [hk, ↓reduceDIte, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
            Set.mem_iInter, Finset.mem_Ico, Set.mem_compl_iff]
          refine ⟨fun h ↦ ⟨h ▸ (Nat.find_spec (hfwd_hit n z)).2, fun r ⟨hr1, hrk⟩ hr_mem ↦ ?_⟩,
            fun ⟨hk_mem, hmin⟩ ↦ le_antisymm (Nat.find_min' (hfwd_hit n z) ⟨hk, hk_mem⟩) (by
              by_contra hlt; have hspec := Nat.find_spec (hfwd_hit n z)
              exact hmin (L_raw n z) ⟨hspec.1, Nat.lt_of_not_ge hlt⟩ hspec.2)⟩
          have hrlt : r < L_raw n z := h ▸ hrk
          exact Nat.find_min (hfwd_hit n z) hrlt ⟨hr1, hr_mem⟩
        · simp only [hk, ↓reduceDIte, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          intro h; exact hk (h ▸ (Nat.find_spec (hfwd_hit n z)).1)
      rw [heq]; split_ifs with hk
      · exact ((T ^ (k : ℤ)).measurable (hM_meas n)).inter
          (Finset.measurableSet_biInter _ fun r _ ↦ ((T ^ (r : ℤ)).measurable (hM_meas n)).compl)
      · exact MeasurableSet.empty
  have hL_meas : ∀ n : ℕ, Measurable (L n) := fun n ↦ (hLraw_meas n).comp (hb_meas n)
  let code : A → ℕ → ℕ := fun x n ↦
    Encodable.encode
      (n, List.ofFn (fun j : Fin (L n x) ↦
        List.ofFn (fun i : Fin n ↦ φ ((T ^ (j.1 : ℤ)) (b n x)) i.1)), c (n + 1) x - c n x)
  have hcode_meas : Measurable code := by
    rw [measurable_pi_iff]; intro n; refine measurable_into_countable fun m ↦ ?_
    let g : ℕ → ℕ → A → ℕ := fun L0 d0 x ↦
      Encodable.encode
        (n, List.ofFn (fun j : Fin L0 ↦
          List.ofFn (fun i : Fin n ↦ φ ((T ^ (j.1 : ℤ)) (b n x)) i.1)), d0)
    have hg_meas : ∀ L0 d0 : ℕ, Measurable (g L0 d0) := fun L0 d0 ↦ by
      have heval : Measurable (fun (x : A) (j : Fin L0) (i : Fin n) ↦
          φ ((T ^ (j.1 : ℤ)) (b n x)) i.1) := by
        rw [measurable_pi_iff]; intro j; rw [measurable_pi_iff]; intro i
        exact (measurable_pi_apply i.1).comp
          (hφ_meas.comp (((T ^ (j.1 : ℤ)).measurable).comp (hb_meas n)))
      exact (measurable_of_countable fun arr : Fin L0 → Fin n → Bool ↦
        Encodable.encode (n, List.ofFn (fun j : Fin L0 ↦ List.ofFn (fun i : Fin n ↦ arr j i)),
          d0)).comp
        heval
    have heq : (fun x : A ↦ code x n) ⁻¹' {m} = ⋃ L0 : ℕ, ⋃ d0 : ℕ,
          (L n ⁻¹' {L0}) ∩ ((fun x ↦ c (n + 1) x - c n x) ⁻¹' {d0}) ∩ (g L0 d0 ⁻¹' {m}) := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx; exact ⟨L n x, c (n + 1) x - c n x, ⟨rfl, rfl⟩, hx⟩
      · rintro ⟨L0, d0, ⟨hL0, hd0⟩, hx⟩; subst hL0; subst hd0; exact hx
    rw [heq]; exact MeasurableSet.iUnion fun L0 ↦ MeasurableSet.iUnion fun d0 ↦
      ((hL_meas n (measurableSet_singleton L0)).inter
        (((hc_meas (n + 1)).sub (hc_meas n)) (measurableSet_singleton d0))).inter
        ((hg_meas L0 d0) (measurableSet_singleton m))
  have hred_nat : (intOrbitSetoid T).BorelReducible (Descriptive.eventualEqSetoid ℕ) := by
    refine Setoid.borelReducible_iff.mpr ⟨code, hcode_meas, fun x y ↦ ?_⟩
    rw [Descriptive.eventualEqSetoid_iff_exists]; constructor
    · have hfwd_step : ∀ (u v : A) (m : ℕ), (T ^ (m : ℤ)) u = v →
          ∃ N : ℕ, ∀ n ≥ N, code u n = code v n := fun u v m huv ↦ by
        have h_hit_n : ∀ j ∈ Finset.Icc 1 m, ∃ nj : ℕ, (T ^ (j : ℤ)) u ∉ M nj := fun j _ ↦ by
          by_contra hmem; push Not at hmem
          exact Set.notMem_empty _ (hM_empty ▸ Set.mem_iInter.mpr hmem)
        choose fn hfn using h_hit_n
        let N : ℕ := (Finset.Icc 1 m).attach.sup fun j ↦ fn j.1 j.2
        have hnot_mem : ∀ n ≥ N, ∀ j : ℕ, 1 ≤ j → j ≤ m → (T ^ (j : ℤ)) u ∉ M n :=
          fun n hn j hj1 hjm hmem ↦ hfn j (Finset.mem_Icc.mpr ⟨hj1, hjm⟩)
            (hM_anti (le_trans (Finset.le_sup (f := fun j : {j // j ∈ Finset.Icc 1 m} ↦
              fn j.1 j.2) (Finset.mem_attach _ ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjm⟩⟩)) hn) hmem)
        have hc_shift : ∀ n ≥ N, c n v = m + c n u := fun n hn ↦ by
          apply le_antisymm
          · apply hc_le_of; rw [← huv, ← MeasurableEquiv.mul_apply, ← zpow_add]
            have heq_z : -((m + c n u : ℕ) : ℤ) + (m : ℤ) = -(c n u : ℤ) := by omega
            rw [heq_z]; exact hc_mem n u
          · by_contra hlt; have hlt' : c n v < m + c n u := Nat.lt_of_not_ge hlt
            by_cases hvm : c n v < m
            · have hspec : (T ^ (-(c n v : ℤ))) ((T ^ (m : ℤ)) u) ∈ M n := huv ▸ hc_mem n v
              rw [← MeasurableEquiv.mul_apply, ← zpow_add] at hspec
              have heq_z : -((c n v : ℕ) : ℤ) + (m : ℤ) = ((m - c n v : ℕ) : ℤ) := by omega
              rw [heq_z] at hspec
              exact hnot_mem n hn (m - c n v) (by omega) (by omega) hspec
            · have hm_le : m ≤ c n v := Nat.le_of_not_lt hvm
              have hspec : (T ^ (-(c n v : ℤ))) ((T ^ (m : ℤ)) u) ∈ M n := huv ▸ hc_mem n v
              rw [← MeasurableEquiv.mul_apply, ← zpow_add] at hspec
              have heq_z : -((c n v : ℕ) : ℤ) + (m : ℤ) = -((c n v - m : ℕ) : ℤ) := by omega
              rw [heq_z] at hspec
              exact hc_min n u (by omega) hspec
        refine ⟨N, fun n hn ↦ ?_⟩
        have hb_eq : b n v = b n u := by
          dsimp only [b]; rw [hc_shift n hn, ← huv, ← MeasurableEquiv.mul_apply, ← zpow_add]
          have heq_z : -((m + c n u : ℕ) : ℤ) + (m : ℤ) = -(c n u : ℤ) := by omega
          rw [heq_z]
        have hL_eq : L n v = L n u := by dsimp only [L]; rw [hb_eq]
        have hd_eq : c (n + 1) v - c n v = c (n + 1) u - c n u := by
          rw [hc_shift (n + 1) (Nat.le_succ_of_le hn), hc_shift n hn]; omega
        dsimp only [code]; rw [hb_eq, hd_eq]; congr 2; rw [hL_eq]
      rintro ⟨k, hk⟩; rcases le_or_gt 0 k with hnonneg | hneg
      · exact hfwd_step x y k.toNat (by rwa [Int.toNat_of_nonneg hnonneg])
      · obtain ⟨N, hN⟩ := hfwd_step y x (-k).toNat (by
          rw [Int.toNat_of_nonneg (by omega), ← hk, ← MeasurableEquiv.mul_apply, ← zpow_add,
            neg_add_cancel, zpow_zero, MeasurableEquiv.one_apply])
        exact ⟨N, fun n hn ↦ (hN n hn).symm⟩
    · rintro ⟨N, hN⟩
      have hdata : ∀ n ≥ N, L n x = L n y ∧
          (∀ j : ℕ, j < L n x → ∀ i : ℕ, i < n →
            φ ((T ^ (j : ℤ)) (b n x)) i = φ ((T ^ (j : ℤ)) (b n y)) i) ∧
          c (n + 1) x - c n x = c (n + 1) y - c n y := fun n hn ↦ by
        have hdec := Encodable.encode_injective (hN n hn)
        have hrow : List.ofFn (fun j : Fin (L n x) ↦
            List.ofFn (fun i : Fin n ↦ φ ((T ^ (j.1 : ℤ)) (b n x)) i.1)) =
            List.ofFn (fun j : Fin (L n y) ↦
              List.ofFn (fun i : Fin n ↦ φ ((T ^ (j.1 : ℤ)) (b n y)) i.1)) :=
          (Prod.ext_iff.mp (Prod.ext_iff.mp hdec).2).1
        have hlen : L n x = L n y := by simpa [List.length_ofFn] using congrArg List.length hrow
        refine ⟨hlen, fun j hj i hi ↦ ?_, (Prod.ext_iff.mp (Prod.ext_iff.mp hdec).2).2⟩
        have hget1 := congrArg (fun ls : List (List Bool) ↦ ls[j]?) hrow
        have hjy : j < L n y := hlen ▸ hj
        simp only [List.getElem?_ofFn, hj, hjy, ↓reduceDIte, Option.some.injEq] at hget1
        simpa [List.getElem?_ofFn, hi] using congrArg (fun ls : List Bool ↦ ls[i]?) hget1
      have hdiff_eq : ∀ n ≥ N, c n x - c N x = c n y - c N y := fun n hn ↦ by
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have h1 := hc_mono m x; have h2 := hc_mono m y
          have h0x := hc_le_mono x hm; have h0y := hc_le_mono y hm
          have hd := (hdata m hm).2.2; omega
      have hφ_eq : φ (b N x) = φ (b N y) := by
        ext i; let n := max N (i + 1)
        have hnN : N ≤ n := le_max_left _ _
        have hni : i < n := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)
        let j : ℕ := c n x - c N x
        have hj_lt : j < L n x := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hc_lt_L n x)
        have hj_y : j = c n y - c N y := hdiff_eq n hnN
        have h0x := hc_le_mono x hnN; have h0y := hc_le_mono y hnN
        have hbx : (T ^ (j : ℤ)) (b n x) = b N x := by
          dsimp only [b, j]; rw [← MeasurableEquiv.mul_apply, ← zpow_add]
          have heq_z : ((c n x - c N x : ℕ) : ℤ) + -(c n x : ℤ) = -(c N x : ℤ) := by omega
          rw [heq_z]
        have hby : (T ^ (j : ℤ)) (b n y) = b N y := by
          dsimp only [b]; rw [hj_y, ← MeasurableEquiv.mul_apply, ← zpow_add]
          have heq_z : ((c n y - c N y : ℕ) : ℤ) + -(c n y : ℤ) = -(c N y : ℤ) := by omega
          rw [heq_z]
        have hbit := (hdata n hnN).2.1 j hj_lt i hni; rwa [hbx, hby] at hbit
      have hb_eq : b N x = b N y := hφ_inj hφ_eq
      have h1 : intOrbitSetoid T x (b N x) := ⟨-(c N x : ℤ), rfl⟩
      have h2 : intOrbitSetoid T y (b N y) := ⟨-(c N y : ℤ), rfl⟩
      rw [hb_eq] at h1
      exact (intOrbitSetoid T).trans h1 ((intOrbitSetoid T).symm h2)
  exact hred_nat.trans Descriptive.eventualEqSetoid_nat_borelReducible_eZero

private lemma borelReducible_eZero_of_invariant_split {X : Type u} [MeasurableSpace X]
    {E : Setoid X} {P : Set X} (hP_meas : MeasurableSet P)
    (hP_inv : ∀ ⦃x y : X⦄, E x y → (x ∈ P ↔ y ∈ P))
    (hP_red : (E.comap (Subtype.val : P → X)).BorelReducible TauCeti.eZero)
    (hA_red : (E.comap (Subtype.val : (Pᶜ : Set X) → X)).BorelReducible TauCeti.eZero) :
    E.BorelReducible TauCeti.eZero := by
  classical
  obtain ⟨rP, hrP_meas, hrP_red⟩ := Setoid.borelReducible_iff.mp hP_red
  obtain ⟨rA, hrA_meas, hrA_red⟩ := Setoid.borelReducible_iff.mp hA_red
  let r : X → (ℕ → Bool) := fun x n ↦
    if n % 2 = 0 then (if x ∈ P then true else false)
    else if hx : x ∈ P then rP ⟨x, hx⟩ (n / 2) else rA ⟨x, hx⟩ (n / 2)
  have hr_meas : Measurable r := by
    rw [measurable_pi_iff]; intro n
    by_cases heven : n % 2 = 0
    · have hfn : (fun x : X ↦ r x n) = fun x ↦ if x ∈ P then true else false := by
        ext x; simp [r, heven]
      rw [hfn]; exact Measurable.ite hP_meas measurable_const measurable_const
    · have hfn : (fun x : X ↦ r x n) = fun x ↦
          if hx : x ∈ P then rP ⟨x, hx⟩ (n / 2) else rA ⟨x, hx⟩ (n / 2) := by
        ext x; simp [r, heven]
      rw [hfn]; exact Measurable.dite
        (f := fun z : P ↦ rP z (n / 2)) (g := fun z : (Pᶜ : Set X) ↦ rA z (n / 2))
        ((measurable_pi_apply (n / 2)).comp hrP_meas)
        ((measurable_pi_apply (n / 2)).comp hrA_meas) hP_meas
  refine Setoid.borelReducible_iff.mpr ⟨r, hr_meas, fun x y ↦ ?_⟩
  have hodd_fin : ∀ {f₁ f₂ : ℕ → Bool} {hx : x ∈ P ↔ y ∈ P},
      (∀ n, n % 2 ≠ 0 → (r x n = f₁ (n / 2) ∧ r y n = f₂ (n / 2))) →
      (TauCeti.eZero f₁ f₂ ↔ {n : ℕ | r x n ≠ r y n}.Finite) := fun {f₁ f₂ hx} hodd ↦ by
    rw [TauCeti.eZero_iff_finite]; constructor
    · intro hfin; refine (hfin.image (fun k ↦ 2 * k + 1)).subset fun n hn ↦ ?_
      by_cases heven : n % 2 = 0
      · exfalso; simp [r, heven, hx] at hn
      · obtain ⟨hrx, hry⟩ := hodd n heven
        change r x n ≠ r y n at hn
        rw [hrx, hry] at hn
        exact ⟨n / 2, hn, by dsimp only; omega⟩
    · intro hre; let h : ℕ → ℕ := fun k ↦ 2 * k + 1
      have hhinj : Injective h := fun a b hab ↦ by dsimp only [h] at hab; omega
      refine (hre.preimage hhinj.injOn).subset fun k hk ↦ ?_
      have hmod1 : h k % 2 ≠ 0 := by dsimp only [h]; omega
      have hdiv1 : h k / 2 = k := by dsimp only [h]; omega
      obtain ⟨hrx, hry⟩ := hodd (h k) hmod1
      rw [Set.mem_preimage, Set.mem_ofPred_eq, hrx, hry, hdiv1]; exact hk
  constructor
  · intro hxy
    have hiff := hP_inv hxy
    by_cases hx : x ∈ P
    · have hy : y ∈ P := hiff.mp hx
      refine TauCeti.eZero_iff_finite.mpr ((hodd_fin (f₁ := rP ⟨x, hx⟩) (f₂ := rP ⟨y, hy⟩)
        (hx := hiff) fun n hn ↦ by simp [r, hn, hx, hy]).mp ?_)
      exact (hrP_red ⟨x, hx⟩ ⟨y, hy⟩).mp hxy
    · have hy : y ∉ P := (not_congr hiff).mp hx
      refine TauCeti.eZero_iff_finite.mpr ((hodd_fin (f₁ := rA ⟨x, hx⟩) (f₂ := rA ⟨y, hy⟩)
        (hx := hiff) fun n hn ↦ by simp [r, hn, hx, hy]).mp ?_)
      exact (hrA_red ⟨x, hx⟩ ⟨y, hy⟩).mp hxy
  · intro hre
    have hre' := TauCeti.eZero_iff_finite.mp hre
    have hiff : x ∈ P ↔ y ∈ P := by
      by_contra hneq
      let g : ℕ → ℕ := fun k ↦ 2 * k
      have hginj : Injective g := fun a b hab ↦ by dsimp only [g] at hab; omega
      have hsub : Set.range g ⊆ {n : ℕ | r x n ≠ r y n} := by
        rintro _ ⟨k, rfl⟩
        have hmod0 : g k % 2 = 0 := by dsimp only [g]; omega
        by_cases hx : x ∈ P
        · have hy : y ∉ P := fun hy ↦ hneq (iff_of_true hx hy)
          simp [r, hmod0, hx, hy]
        · have hy : y ∈ P := by_contra fun hy ↦ hneq (iff_of_false hx hy)
          simp [r, hmod0, hx, hy]
      exact (Set.infinite_range_of_injective hginj).mono hsub hre'
    by_cases hx : x ∈ P
    · have hy : y ∈ P := hiff.mp hx
      exact (hrP_red ⟨x, hx⟩ ⟨y, hy⟩).mpr ((hodd_fin (f₁ := rP ⟨x, hx⟩) (f₂ := rP ⟨y, hy⟩)
        (hx := hiff) fun n hn ↦ by simp [r, hn, hx, hy]).mpr hre')
    · have hy : y ∉ P := (not_congr hiff).mp hx
      exact (hrA_red ⟨x, hx⟩ ⟨y, hy⟩).mpr ((hodd_fin (f₁ := rA ⟨x, hx⟩) (f₂ := rA ⟨y, hy⟩)
        (hx := hiff) fun n hn ↦ by simp [r, hn, hx, hy]).mpr hre')

/-- **Hyperfinite = $\mathbb{Z}$-action Equivalence (Dougherty--Jackson--Kechris / Weiss)**:
every equivalence relation `E : Setoid X` on a standard Borel space `X` is hyperfinite Borel
(`E.IsHyperfiniteBorel`) if and only if it is the orbit equivalence relation of a Borel
automorphism `T : X ≃ᵐ X`. -/
theorem isHyperfiniteBorel_iff_exists_intOrbitSetoid {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] (E : Setoid X) :
    E.IsHyperfiniteBorel ↔ ∃ T : X ≃ᵐ X, E = intOrbitSetoid T := by
  constructor
  · intro hE
    by_cases hX : Nonempty X
    · let X_fin : Set X := {x : X | {y : X | E x y}.Finite}
      have hX_fin_meas : MeasurableSet X_fin := measurableSet_finiteClass hE.isCountableBorel
      have hX_fin_inv : ∀ ⦃x y : X⦄, E x y → (x ∈ X_fin ↔ y ∈ X_fin) := fun x y hxy ↦ by
        have heq : {z : X | E x z} = {z : X | E y z} := by
          ext z; exact ⟨fun h ↦ E.trans (E.symm hxy) h, fun h ↦ E.trans hxy h⟩
        simp only [X_fin, Set.mem_ofPred_eq, heq]
      have hT_fin_ex : ∃ T_fin : X_fin ≃ᵐ X_fin,
          E.comap (Subtype.val : X_fin → X) = intOrbitSetoid T_fin := by
        by_cases hne : Nonempty X_fin
        · have : StandardBorelSpace X_fin := MeasurableSet.standardBorel hX_fin_meas
          exact finiteBorel_exists_intOrbitSetoid (by
            rw [Setoid.isFiniteBorel_iff]
            exact ⟨hE.isBorel.subtype X_fin, fun x ↦ x.2.preimage Subtype.coe_injective.injOn⟩)
        · have hEmpty : IsEmpty X_fin := not_nonempty_iff.mp hne
          exact ⟨MeasurableEquiv.refl X_fin, Setoid.ext fun x _ ↦ (hEmpty.false x).elim⟩
      have hT_ap_ex : ∃ T_ap : (X_finᶜ : Set X) ≃ᵐ (X_finᶜ : Set X),
          E.comap (Subtype.val : (X_finᶜ : Set X) → X) = intOrbitSetoid T_ap := by
        by_cases hne : Nonempty (X_finᶜ : Set X)
        · have : StandardBorelSpace (X_finᶜ : Set X) :=
          MeasurableSet.standardBorel hX_fin_meas.compl
          have hE_ap : (E.comap (Subtype.val : (X_finᶜ : Set X) → X)).IsAperiodic := by
            rw [Setoid.isAperiodic_iff_not_finite]; intro x hfin
            refine x.2 ((hfin.image Subtype.val).subset fun y hy ↦ ?_)
            exact ⟨⟨y, fun hyf ↦ x.2 ((hX_fin_inv hy).mpr hyf)⟩, hy, rfl⟩
          exact aperiodicHyperfinite_exists_intOrbitSetoid (hE.subtype (X_finᶜ)) hE_ap
        · have hEmpty : IsEmpty (X_finᶜ : Set X) := not_nonempty_iff.mp hne
          exact ⟨MeasurableEquiv.refl _, Setoid.ext fun x _ ↦ (hEmpty.false x).elim⟩
      obtain ⟨T_fin, hT_fin⟩ := hT_fin_ex; obtain ⟨T_ap, hT_ap⟩ := hT_ap_ex
      let T : X ≃ᵐ X := glueMeasurableEquiv hX_fin_meas T_fin T_ap
      refine ⟨T, Setoid.ext fun x y ↦ ?_⟩
      by_cases hx : x ∈ X_fin
      · constructor
        · intro hxy; have hy : y ∈ X_fin := (hX_fin_inv hxy).mp hx
          have hrel : (E.comap (Subtype.val : X_fin → X)) ⟨x, hx⟩ ⟨y, hy⟩ := hxy
          rw [hT_fin, intOrbitSetoid_iff] at hrel; obtain ⟨k, hk⟩ := hrel
          exact ⟨k, by rw [glueMeasurableEquiv_zpow_mem hX_fin_meas T_fin T_ap k ⟨x, hx⟩, hk]⟩
        · rintro ⟨k, rfl⟩
          have heq := glueMeasurableEquiv_zpow_mem hX_fin_meas T_fin T_ap k ⟨x, hx⟩
          have hrel : intOrbitSetoid T_fin ⟨x, hx⟩ ((T_fin ^ k) ⟨x, hx⟩) := ⟨k, rfl⟩
          rw [← hT_fin] at hrel; exact heq.symm ▸ hrel
      · constructor
        · intro hxy; have hy : y ∉ X_fin := (not_congr (hX_fin_inv hxy)).mp hx
          have hrel : (E.comap (Subtype.val : (X_finᶜ : Set X) → X)) ⟨x, hx⟩ ⟨y, hy⟩ := hxy
          rw [hT_ap, intOrbitSetoid_iff] at hrel; obtain ⟨k, hk⟩ := hrel
          exact ⟨k, by rw [glueMeasurableEquiv_zpow_notMem hX_fin_meas T_fin T_ap k ⟨x, hx⟩, hk]⟩
        · rintro ⟨k, rfl⟩
          have heq := glueMeasurableEquiv_zpow_notMem hX_fin_meas T_fin T_ap k ⟨x, hx⟩
          have hrel : intOrbitSetoid T_ap ⟨x, hx⟩ ((T_ap ^ k) ⟨x, hx⟩) := ⟨k, rfl⟩
          rw [← hT_ap] at hrel; exact heq.symm ▸ hrel
    · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
      exact ⟨MeasurableEquiv.refl X, Setoid.ext fun x _ ↦ (hEmpty.false x).elim⟩
  · rintro ⟨T, rfl⟩; exact isHyperfiniteBorel_intOrbitSetoid T

/-- Every orbit equivalence relation `intOrbitSetoid T` of a Borel automorphism `T : X ≃ᵐ X` on a
standard Borel space `X` is countable Borel and Borel reducible to `TauCeti.eZero` (and
conversely). -/
theorem exists_intOrbitSetoid_iff_isCountableBorel_and_borelReducible_eZero {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X) :
    (∃ T : X ≃ᵐ X, E = intOrbitSetoid T) ↔
      E.IsCountableBorel ∧ E.BorelReducible TauCeti.eZero := by
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨isCountableBorel_intOrbitSetoid T, ?_⟩
    by_cases hX : Nonempty X
    · classical
      let P : Set X := ⋃ n : ℕ, ⋃ (_ : 0 < n), {x : X | (T ^ (n : ℤ)) x = x}
      have hP_meas : MeasurableSet P := MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
        (T ^ (n : ℤ)).measurable.measurableSet_eq_of_standardBorel measurable_id
      have hP_inv : ∀ ⦃x y : X⦄, intOrbitSetoid T x y → (x ∈ P ↔ y ∈ P) := by
        have hdir : ∀ ⦃x y : X⦄, intOrbitSetoid T x y → x ∈ P → y ∈ P := fun x y ⟨k, hk⟩ hx ↦ by
          obtain ⟨n, hn0, hfix⟩ : ∃ n : ℕ, 0 < n ∧ (T ^ (n : ℤ)) x = x := by simpa [P] using hx
          refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn0, ?_⟩⟩
          change (T ^ (n : ℤ)) y = y
          rw [← hk, ← MeasurableEquiv.mul_apply, ← zpow_add, add_comm, zpow_add,
            MeasurableEquiv.mul_apply, hfix]
        exact fun _ _ hxy ↦ ⟨hdir hxy, hdir ((intOrbitSetoid T).symm hxy)⟩
      have hP_red : ((intOrbitSetoid T).comap (Subtype.val : P →
        X)).BorelReducible TauCeti.eZero := by
        have : StandardBorelSpace P := MeasurableSet.standardBorel hP_meas
        refine Setoid.IsFiniteBorel.borelReducible_eZero (by
          rw [Setoid.isFiniteBorel_iff]
          refine ⟨((isCountableBorel_intOrbitSetoid T).isBorel.subtype P), fun x ↦ ?_⟩
          obtain ⟨n, hn0, hfix⟩ : ∃ n : ℕ, 0 < n ∧ (T ^ (n : ℤ)) x.1 = x.1 := by simpa [P] using x.2
          have hmul_fix : ∀ q : ℤ, (T ^ (q * (n : ℤ))) x.1 = x.1 := fun q ↦ by
            induction q using Int.induction_on with
            | zero => simp [MeasurableEquiv.one_apply]
            | succ m ih =>
              rw [add_mul, one_mul, add_comm, zpow_add, MeasurableEquiv.mul_apply, ih, hfix]
            | pred m ih =>
              rw [sub_mul, one_mul,
                show -(m : ℤ) * (n : ℤ) - (n : ℤ) = -(n : ℤ) + -(m : ℤ) * (n : ℤ) by ring,
                zpow_add, MeasurableEquiv.mul_apply, ih]
              calc (T ^ (-(n : ℤ))) x.1 = (T ^ (-(n : ℤ))) ((T ^ (n : ℤ)) x.1) := by rw [hfix]
                _ = x.1 := by
                  rw [← MeasurableEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
                    MeasurableEquiv.one_apply]
          have hsub : Subtype.val '' {y : P | intOrbitSetoid T x.1 y.1} ⊆
              (fun r : ℕ ↦ (T ^ (r : ℤ)) x.1) '' (Finset.range n : Set ℕ) := by
            rintro _ ⟨y, ⟨k, hk⟩, rfl⟩
            have hmod0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
            have hmodlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (by omega)
            set r : ℕ := (k % (n : ℤ)).toNat
            have hr : (r : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hmod0
            have hdecomp : k = (r : ℤ) + (k / (n : ℤ)) * (n : ℤ) := by
              rw [hr]; have := Int.mul_ediv_add_emod k (n : ℤ); linarith
            exact ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
              by rw [← hk, hdecomp, zpow_add, MeasurableEquiv.mul_apply, hmul_fix]⟩
          exact (((Finset.finite_toSet _).image _).subset hsub).of_finite_image
            Subtype.val_injective.injOn)
      have hA_red :
          ((intOrbitSetoid T).comap (Subtype.val : (Pᶜ : Set X) → X)).BorelReducible
            TauCeti.eZero := by
        by_cases hne : Nonempty (Pᶜ : Set X)
        · have : StandardBorelSpace (Pᶜ : Set X) := MeasurableSet.standardBorel hP_meas.compl
          let TA : (Pᶜ : Set X) ≃ᵐ (Pᶜ : Set X) :=
            { toFun := fun x ↦ ⟨T x.1, (not_congr (hP_inv ⟨1, by rw [zpow_one]⟩)).mp x.2⟩
              invFun := fun x ↦ ⟨T.symm x.1, (not_congr (hP_inv ⟨-1, by
                rw [zpow_neg_one, MeasurableEquiv.inv_eq_symm]⟩)).mp x.2⟩
              left_inv := fun x ↦ Subtype.ext (T.symm_apply_apply x.1)
              right_inv := fun x ↦ Subtype.ext (T.apply_symm_apply x.1)
              measurable_toFun := (T.measurable.comp measurable_subtype_coe).subtype_mk
              measurable_invFun := (T.symm.measurable.comp measurable_subtype_coe).subtype_mk }
          have hTA_zpow : ∀ (k : ℤ) (x : (Pᶜ : Set X)), ((TA ^ k) x).1 = (T ^ k) x.1 := fun k ↦ by
            induction k using Int.induction_on with
            | zero => intro x; simp [MeasurableEquiv.one_apply]
            | succ n ih =>
              intro x; rw [zpow_add, zpow_one, zpow_add, zpow_one, MeasurableEquiv.mul_apply,
                MeasurableEquiv.mul_apply]; exact ih (TA x)
            | pred n ih =>
              intro x; rw [zpow_sub, zpow_one, zpow_sub, zpow_one, MeasurableEquiv.mul_apply,
                MeasurableEquiv.mul_apply, MeasurableEquiv.inv_eq_symm, MeasurableEquiv.inv_eq_symm]
              exact ih (TA.symm x)
          have hTA_aper : ∀ x : (Pᶜ : Set X), ∀ n : ℕ, 0 < n → (TA : _ → _)^[n] x ≠ x :=
            fun x n hn hfix ↦ by
              have hval : (T ^ (n : ℤ)) x.1 = x.1 := by
                rw [← hTA_zpow n x, zpow_natCast_eq_iterate, hfix]
              exact x.2 (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, hval⟩⟩)
          have hEq : (intOrbitSetoid T).comap (Subtype.val : (Pᶜ : Set X) → X) =
              intOrbitSetoid TA :=
            Setoid.ext fun x y ↦ ⟨fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext (by rw [hTA_zpow, hk])⟩,
              fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hTA_zpow, hk]⟩⟩
          rw [hEq]; exact aperiodicZAction_borelReducible_eZero TA hTA_aper
        · have hEmpty : IsEmpty (Pᶜ : Set X) := not_nonempty_iff.mp hne
          exact Setoid.borelReducible_iff.mpr ⟨fun x ↦ (hEmpty.false x).elim,
            fun _ _ ↦ by convert MeasurableSet.empty; ext x; exact (hEmpty.false x).elim,
            fun x _ ↦ (hEmpty.false x).elim⟩
      exact borelReducible_eZero_of_invariant_split hP_meas hP_inv hP_red hA_red
    · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
      exact Setoid.borelReducible_iff.mpr ⟨fun x ↦ (hEmpty.false x).elim,
        fun _ _ ↦ by convert MeasurableSet.empty; ext x; exact (hEmpty.false x).elim,
        fun x _ ↦ (hEmpty.false x).elim⟩
  · rintro ⟨hcnt, hred⟩
    exact (isHyperfiniteBorel_iff_exists_intOrbitSetoid E).mp
      (hred.isHyperfiniteBorel hcnt Setoid.isHyperfiniteBorel_eZero)

/-- Every hyperfinite Borel equivalence relation on a standard Borel space is countable Borel and
Borel reducible to `TauCeti.eZero`, and conversely. -/
theorem isHyperfiniteBorel_iff_isCountableBorel_and_borelReducible_eZero {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X) :
    E.IsHyperfiniteBorel ↔ E.IsCountableBorel ∧ E.BorelReducible TauCeti.eZero :=
  (isHyperfiniteBorel_iff_exists_intOrbitSetoid E).trans
    (exists_intOrbitSetoid_iff_isCountableBorel_and_borelReducible_eZero E)

/-- **Dougherty--Jackson--Kechris / Weiss Equivalence**: on a standard Borel space `X`, the
following are equivalent for `E : Setoid X`:
1. `E` is hyperfinite Borel (`E.IsHyperfiniteBorel`);
2. `E` is the orbit equivalence relation of a Borel automorphism `T : X ≃ᵐ X`;
3. `E` is countable Borel and Borel reducible to `TauCeti.eZero`. -/
theorem isHyperfinite_zAction_unionFinite_equiv {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] (E : Setoid X) :
    List.TFAE
      [ E.IsHyperfiniteBorel,
        ∃ T : X ≃ᵐ X, E = intOrbitSetoid T,
        E.IsCountableBorel ∧ E.BorelReducible TauCeti.eZero ] := by
  tfae_have 1 ↔ 2 := isHyperfiniteBorel_iff_exists_intOrbitSetoid E
  tfae_have 2 ↔ 3 := exists_intOrbitSetoid_iff_isCountableBorel_and_borelReducible_eZero E
  tfae_finish

end HyperfiniteZActionEquivalence

section JumpStrictlyAboveHyperfinite

/-- The Friedman--Stanley jump `borelJump TauCeti.eZero` ($E_0^+$) is Borel on
`ℕ → (ℕ → Bool)`. -/
theorem isBorel_borelJump_eZero :
    (borelJump TauCeti.eZero).IsBorel :=
  isBorel_borelJump Setoid.isBorel_eZero

/-- The Friedman--Stanley jump `borelJump TauCeti.eZero` ($E_0^+$) is NOT hyperfinite Borel. -/
theorem not_isHyperfiniteBorel_borelJump_eZero :
    ¬ (borelJump TauCeti.eZero).IsHyperfiniteBorel := by
  intro hHyp
  have hred : (borelJump TauCeti.eZero).BorelReducible TauCeti.eZero :=
    ((isHyperfiniteBorel_iff_isCountableBorel_and_borelReducible_eZero
      (borelJump TauCeti.eZero)).mp hHyp).2
  exact Descriptive.not_borelReducible_eZeroNat_eZero
    (eZeroNat_borelReducible_borelJump_eZero.trans hred)

/-- Every hyperfinite Borel equivalence relation on a standard Borel space `X` is strictly Borel
reducible to `borelJump TauCeti.eZero`, while `borelJump TauCeti.eZero` itself is Borel and
non-hyperfinite. -/
theorem borelJump_strictlyAbove_hyperfinite {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] (E : Setoid X) :
    (borelJump TauCeti.eZero).IsBorel ∧
    ¬ (borelJump TauCeti.eZero).IsHyperfiniteBorel ∧
    (E.IsHyperfiniteBorel → E.BorelStrictlyReducible (borelJump TauCeti.eZero)) := by
  refine ⟨isBorel_borelJump_eZero, not_isHyperfiniteBorel_borelJump_eZero, fun hE ↦ ?_⟩
  have hE_e0 : E.BorelReducible TauCeti.eZero :=
    ((isHyperfiniteBorel_iff_isCountableBorel_and_borelReducible_eZero E).mp hE).2
  rw [Setoid.borelStrictlyReducible_iff]
  refine ⟨hE_e0.trans
      (Descriptive.borelReducible_eZero_eZeroNat.trans eZeroNat_borelReducible_borelJump_eZero),
    fun hback ↦ ?_⟩
  exact Descriptive.not_borelReducible_eZeroNat_eZero
    (eZeroNat_borelReducible_borelJump_eZero.trans (hback.trans hE_e0))

end JumpStrictlyAboveHyperfinite

section Witnesses

-- **Joint Positive & Negative Sharpness Witnesses**:
-- 1. `TauCeti.eZero`, `TauCeti.vitaliRel`, and `Descriptive.cantorShiftTailSetoid` are all
--    hyperfinite Borel, mutually Borel bireducible, non-smooth, and strictly Borel reducible to
--    `borelJump TauCeti.eZero`;
-- 2. `(⊥ : Setoid (ℕ → Bool))` is smooth, not aperiodic, and strictly Borel below `TauCeti.eZero`;
-- 3. `(⊤ : Setoid ℝ)` is neither countable Borel nor hyperfinite Borel.
example :
    (TauCeti.eZero.IsHyperfiniteBorel ∧
      TauCeti.vitaliRel.IsHyperfiniteBorel ∧
      Descriptive.cantorShiftTailSetoid.IsHyperfiniteBorel) ∧
    (TauCeti.eZero.BorelBireducible TauCeti.vitaliRel ∧
      TauCeti.vitaliRel.BorelBireducible Descriptive.cantorShiftTailSetoid ∧
      Descriptive.cantorShiftTailSetoid.BorelBireducible TauCeti.eZero) ∧
    (¬ TauCeti.eZero.IsSmooth ∧
      ¬ TauCeti.vitaliRel.IsSmooth ∧
      ¬ Descriptive.cantorShiftTailSetoid.IsSmooth) ∧
    (TauCeti.eZero.BorelStrictlyReducible (borelJump TauCeti.eZero) ∧
      TauCeti.vitaliRel.BorelStrictlyReducible (borelJump TauCeti.eZero) ∧
      Descriptive.cantorShiftTailSetoid.BorelStrictlyReducible (borelJump TauCeti.eZero)) ∧
    ((⊥ : Setoid (ℕ → Bool)).IsSmooth ∧
      ¬ (⊥ : Setoid (ℕ → Bool)).IsAperiodic ∧
      (⊥ : Setoid (ℕ → Bool)).BorelStrictlyReducible TauCeti.eZero) ∧
    (¬ (⊤ : Setoid ℝ).IsCountableBorel ∧
      ¬ (⊤ : Setoid ℝ).IsHyperfiniteBorel) := by
  have he0_strict :=
    (borelJump_strictlyAbove_hyperfinite TauCeti.eZero).2.2
      Setoid.isHyperfiniteBorel_eZero
  have hv_strict :=
    (borelJump_strictlyAbove_hyperfinite TauCeti.vitaliRel).2.2
      isHyperfiniteBorel_vitaliRel
  have hshift_strict :=
    (borelJump_strictlyAbove_hyperfinite Descriptive.cantorShiftTailSetoid).2.2
      Descriptive.isHyperfiniteBorel_cantorShiftTailSetoid
  refine ⟨⟨Setoid.isHyperfiniteBorel_eZero, isHyperfiniteBorel_vitaliRel,
      Descriptive.isHyperfiniteBorel_cantorShiftTailSetoid⟩,
    ⟨eZero_borelBireducible_vitaliRel,
      eZero_borelBireducible_vitaliRel.symm.trans
        Descriptive.cantorShiftTailSetoid_borelBireducible_eZero.symm,
      Descriptive.cantorShiftTailSetoid_borelBireducible_eZero⟩,
    ⟨TauCeti.not_isSmooth_eZero, TauCeti.not_isSmooth_vitaliRel,
      Descriptive.not_isSmooth_cantorShiftTailSetoid⟩,
    ⟨he0_strict, hv_strict, hshift_strict⟩,
    ⟨Setoid.isSmooth_def.mpr (Setoid.BorelReducible.refl _), Setoid.not_isAperiodic_bot,
      Setoid.borelStrictlyReducible_bot_eZero⟩,
    ⟨Setoid.not_isCountableBorel_top_real, fun h ↦
      Setoid.not_isCountableBorel_top_real h.isCountableBorel⟩⟩

end Witnesses

end PaperLib.SetTheory.BorelEquivalence

end
