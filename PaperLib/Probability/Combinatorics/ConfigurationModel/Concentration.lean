module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.SimpleProb
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Configuration Model: Switching Concentration, Alternating Components, and Regular Simplicity

This module develops Wormald's switching concentration inequality for uniform pairings and the
Bollobás configuration model, the exact harmonic expectation for connected components of the union
of two pairings (and hence of `2`-regular configuration graphs), degree-`≤ 1` simplicity and the
`1`-regular pushforward bridge, and the explicit regular-degree simplicity lower bound:

1. **2-switch adjacency (`SimpleGraph.AreSwitchAdjacent`)**: two permutations `σ, σ'` on `α` are
   2-switch adjacent if two distinct pairs `(u₁, u₂)` and `(v₁, v₂)` of `σ` are re-paired as
   `(u₁, v₁)` and `(u₂, v₂)` in `σ'` with all other elements unchanged. On pairings, 2-switch
   adjacency is symmetric, irreflexive, realized by `SimpleGraph.switchPairing`, and characterized
   via unordered `Sym2` pair replacement.
2. **Switching concentration inequality**: any real-valued functional `X` on `Equiv.Perm α` that is
   `c`-Lipschitz under `AreSwitchAdjacent` on pairings concentrates sub-Gaussianly under
   `uniformPairingMeasure α` (`P(|X - E[X]| ≥ t) ≤ 2 * exp (-t^2 / (2 * |α| * c^2))`), proved by
   inductive fiber-peeling of the centered exponential moment generating function, with immediate
   corollaries for `configPairingMeasure d` and regular `configPairingMeasure (fun _ ↦ d)`.
3. **Involution graph, alternating components, and `d = 1, 2` bridges**: for any pairing `α₀` on a
   finite type of cardinality `2 * m`, the expected number of connected components of
   `involutionGraph α₀ ⊔ involutionGraph σ` under `uniformPairingMeasure α` equals the odd harmonic
   sum `∑ k ∈ Finset.range m, 1 / (2 * k + 1) ≤ 1 + Real.log m` (`1 ≤ m`). Contracting vertex stub
   pairs yields the exact component expectation for `configPairingMeasure (fun _ : V ↦ 2)`, while
   for `d ≤ 1` every pairing is simple and `involutionGraph` pushes `uniformPairingMeasure V`
   forward to `uniformPrescribedDegreeMeasure (fun _ : V ↦ 1)`.
4. **Regular-degree simplicity lower bound**: for `1 ≤ d` on nonempty `V`,
   `configLambda (fun _ : V ↦ d) = (d - 1) / 2`, and whenever `Even (|V| * d)` and
   `10000 * d ^ 3 ≤ |V|`,
   `Real.exp (-d ^ 2 / 4) ≤ (configPairingMeasure (fun _ : V ↦ d)).real {σ | IsSimplePairing σ}`.
5. **Non-vacuity witnesses**: explicit `[Nontrivial]` witnesses on `Fin 4` verifying
   `AreSwitchAdjacent`, strictly positive and sub-Gaussianly bounded tail mass, and the exact
   harmonic component expectation `4 / 3`.

## Main declarations

- `SimpleGraph.AreSwitchAdjacent`, `SimpleGraph.areSwitchAdjacent_def`,
  `SimpleGraph.areSwitchAdjacent_iff`, `SimpleGraph.AreSwitchAdjacent.isPairing_right`,
  `SimpleGraph.AreSwitchAdjacent.symm`, `SimpleGraph.IsPairing.not_areSwitchAdjacent_self`,
  `SimpleGraph.IsPairing.areSwitchAdjacent_switchPairing`,
  `SimpleGraph.IsPairing.areSwitchAdjacent_or_eq_iff`.
- `SimpleGraph.uniformPairingMeasure_real_abs_sub_integral_ge_le`,
  `SimpleGraph.configPairingMeasure_real_abs_sub_integral_ge_le`,
  `SimpleGraph.configPairingMeasure_real_abs_sub_integral_ge_le_const`.
- `SimpleGraph.involutionGraph`, `SimpleGraph.involutionGraph_def`,
  `SimpleGraph.involutionGraph_adj`, `SimpleGraph.IsPairing.involutionGraph_adj`,
  `SimpleGraph.IsPairing.degree_involutionGraph`,
  `SimpleGraph.integral_card_connectedComponent_involutionGraph_sup`,
  `SimpleGraph.integral_card_connectedComponent_pairingToSimpleGraph_two`,
  `SimpleGraph.sum_inv_two_mul_add_one_le`, `SimpleGraph.IsPairing.isSimplePairing_of_le_one`,
  `SimpleGraph.bijOn_involutionGraph_isPairing`,
  `SimpleGraph.map_involutionGraph_uniformPairingMeasure_eq`.
- `SimpleGraph.configLambda_const`,
  `SimpleGraph.configPairingMeasure_real_isSimplePairing_const_ge`.
- `SimpleGraph.exists_nontrivial_areSwitchAdjacent_witness`,
  `SimpleGraph.exists_nontrivial_concentration_and_harmonic_witness`.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

/-! ### 1. 2-switch adjacency on permutations and pairings -/

section SwitchAdjacency

/-- Two permutations `σ, σ' : Equiv.Perm α` are *2-switch adjacent* if there exist elements
`u₁, u₂, v₁, v₂ : α` with `u₁ ≠ v₁` and `u₁ ≠ v₂` such that `σ u₁ = u₂`, `σ v₁ = v₂`,
`σ' u₁ = v₁`, `σ' v₁ = u₁`, `σ' u₂ = v₂`, `σ' v₂ = u₂`, and `σ' z = σ z` for every
`z ∉ {u₁, u₂, v₁, v₂}`. -/
def AreSwitchAdjacent {α : Type*} (σ σ' : Equiv.Perm α) : Prop :=
  ∃ u₁ u₂ v₁ v₂ : α,
    u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ σ u₁ = u₂ ∧ σ v₁ = v₂ ∧
      σ' u₁ = v₁ ∧ σ' v₁ = u₁ ∧ σ' u₂ = v₂ ∧ σ' v₂ = u₂ ∧
      ∀ z, z ≠ u₁ → z ≠ u₂ → z ≠ v₁ → z ≠ v₂ → σ' z = σ z

/-- Definitional equality for `SimpleGraph.AreSwitchAdjacent`. -/
theorem areSwitchAdjacent_def {α : Type*} (σ σ' : Equiv.Perm α) :
    AreSwitchAdjacent σ σ' =
      (∃ u₁ u₂ v₁ v₂ : α,
        u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ σ u₁ = u₂ ∧ σ v₁ = v₂ ∧
          σ' u₁ = v₁ ∧ σ' v₁ = u₁ ∧ σ' u₂ = v₂ ∧ σ' v₂ = u₂ ∧
          ∀ z, z ≠ u₁ → z ≠ u₂ → z ≠ v₁ → z ≠ v₂ → σ' z = σ z) :=
  rfl

@[simp, grind =]
theorem areSwitchAdjacent_iff {α : Type*} {σ σ' : Equiv.Perm α} :
    AreSwitchAdjacent σ σ' ↔
      ∃ u₁ u₂ v₁ v₂ : α,
        u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ σ u₁ = u₂ ∧ σ v₁ = v₂ ∧
          σ' u₁ = v₁ ∧ σ' v₁ = u₁ ∧ σ' u₂ = v₂ ∧ σ' v₂ = u₂ ∧
          ∀ z, z ≠ u₁ → z ≠ u₂ → z ≠ v₁ → z ≠ v₂ → σ' z = σ z :=
  Iff.rfl

/-- Decidability of `SimpleGraph.AreSwitchAdjacent` on finite types with decidable equality. -/
instance instDecidableAreSwitchAdjacent {α : Type*} [Fintype α] [DecidableEq α]
    (σ σ' : Equiv.Perm α) : Decidable (AreSwitchAdjacent σ σ') :=
  inferInstanceAs <| Decidable
    (∃ u₁ u₂ v₁ v₂ : α,
      u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ σ u₁ = u₂ ∧ σ v₁ = v₂ ∧
        σ' u₁ = v₁ ∧ σ' v₁ = u₁ ∧ σ' u₂ = v₂ ∧ σ' v₂ = u₂ ∧
        ∀ z, z ≠ u₁ → z ≠ u₂ → z ≠ v₁ → z ≠ v₂ → σ' z = σ z)

private lemma pairwise_ne_of_isPairing_pairs {α : Type*} {σ : Equiv.Perm α} (hσ : IsPairing σ)
    {u₁ u₂ v₁ v₂ : α} (hu : σ u₁ = u₂) (hv : σ v₁ = v₂)
    (hne₁ : u₁ ≠ v₁) (hne₂ : u₁ ≠ v₂) :
    u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ :=
  ⟨fun h ↦ hσ.apply_ne u₁ (hu.trans h.symm),
    fun h ↦ hσ.apply_ne v₁ (hv.trans h.symm),
    fun h ↦ hne₂ ((hσ.apply_eq_iff.mp hu).symm.trans (congrArg σ h |>.trans hv)),
    fun h ↦ hne₁ (σ.injective (hu.trans (h.trans hv.symm)))⟩

/-- Any permutation 2-switch adjacent to a pairing is itself a pairing. -/
theorem AreSwitchAdjacent.isPairing_right {α : Type*} {σ σ' : Equiv.Perm α}
    (h : AreSwitchAdjacent σ σ') (hσ : IsPairing σ) :
    IsPairing σ' := by
  rcases h with ⟨u₁, u₂, v₁, v₂, hne₁, hne₂, hu, hv, hσ'u₁, hσ'v₁, hσ'u₂, hσ'v₂, hoth⟩
  rcases pairwise_ne_of_isPairing_pairs hσ hu hv hne₁ hne₂ with ⟨_, _, _, hu₂v₂⟩
  rw [isPairing_iff]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases h1 : z = u₁
    · rw [h1, hσ'u₁, hσ'v₁]
    · by_cases h2 : z = u₂
      · rw [h2, hσ'u₂, hσ'v₂]
      · by_cases h3 : z = v₁
        · rw [h3, hσ'v₁, hσ'u₁]
        · by_cases h4 : z = v₂
          · rw [h4, hσ'v₂, hσ'u₂]
          · have hw1 : σ z ≠ u₁ := fun hw ↦ h2 (σ.injective (hw ▸ (hσ.apply_eq_iff.mp hu).symm))
            have hw2 : σ z ≠ u₂ := fun hw ↦ h1 (σ.injective (hw.trans hu.symm))
            have hw3 : σ z ≠ v₁ := fun hw ↦ h4 (σ.injective (hw ▸ (hσ.apply_eq_iff.mp hv).symm))
            have hw4 : σ z ≠ v₂ := fun hw ↦ h3 (σ.injective (hw.trans hv.symm))
            rw [hoth z h1 h2 h3 h4, hoth (σ z) hw1 hw2 hw3 hw4, hσ.apply_apply]
  · by_cases h1 : z = u₁
    · rw [h1, hσ'u₁]; exact hne₁.symm
    · by_cases h2 : z = u₂
      · rw [h2, hσ'u₂]; exact hu₂v₂.symm
      · by_cases h3 : z = v₁
        · rw [h3, hσ'v₁]; exact hne₁
        · by_cases h4 : z = v₂
          · rw [h4, hσ'v₂]; exact hu₂v₂
          · rw [hoth z h1 h2 h3 h4]; exact hσ.apply_ne z

/-- Symmetry of `SimpleGraph.AreSwitchAdjacent` when the left permutation is a pairing. -/
theorem AreSwitchAdjacent.symm {α : Type*} {σ σ' : Equiv.Perm α}
    (h : AreSwitchAdjacent σ σ') (hσ : IsPairing σ) :
    AreSwitchAdjacent σ' σ := by
  rcases h with ⟨u₁, u₂, v₁, v₂, hne₁, hne₂, hu, hv, hσ'u₁, _, hσ'u₂, _, hoth⟩
  rcases pairwise_ne_of_isPairing_pairs hσ hu hv hne₁ hne₂ with ⟨hu₁₂, _, _, _⟩
  exact ⟨u₁, v₁, u₂, v₂, hu₁₂, hne₂, hσ'u₁, hσ'u₂, hu, hσ.apply_eq_iff.mp hu, hv,
    hσ.apply_eq_iff.mp hv, fun z h1 h2 h3 h4 ↦ (hoth z h1 h3 h2 h4).symm⟩

/-- No pairing is 2-switch adjacent to itself. -/
theorem IsPairing.not_areSwitchAdjacent_self {α : Type*} {σ : Equiv.Perm α}
    (hσ : IsPairing σ) : ¬ AreSwitchAdjacent σ σ := by
  rintro ⟨u₁, u₂, v₁, v₂, _, hne₂, hu, hv, hσu₁, _, _, _, _⟩
  exact hne₂ ((hσ.apply_eq_iff.mp hu).symm.trans ((hu.symm.trans hσu₁) ▸ hv))

/-- Applying `SimpleGraph.switchPairing σ u₂ v₁` to two disjoint pairs `σ u₁ = u₂` and `σ v₁ = v₂`
produces a pairing 2-switch adjacent to `σ`. -/
theorem IsPairing.areSwitchAdjacent_switchPairing {α : Type*} [DecidableEq α]
    {σ : Equiv.Perm α} (hσ : IsPairing σ) {u₁ u₂ v₁ v₂ : α}
    (hu : σ u₁ = u₂) (hv : σ v₁ = v₂) (hne₁ : u₁ ≠ v₁) (hne₂ : u₁ ≠ v₂) :
    AreSwitchAdjacent σ (switchPairing σ u₂ v₁) := by
  rcases pairwise_ne_of_isPairing_pairs hσ hu hv hne₁ hne₂ with ⟨hu₁₂, hv₁₂, _, hu₂v₂⟩
  exact ⟨u₁, u₂, v₁, v₂, hne₁, hne₂, hu, hv,
    switchPairing_apply_fst hu hu₁₂ hne₁,
    switchPairing_apply_snd (hσ.apply_eq_iff.mp hu) hu₁₂ hne₁,
    switchPairing_apply_thd hv hu₂v₂.symm hv₁₂.symm,
    switchPairing_apply_fth (hσ.apply_eq_iff.mp hv) hu₂v₂.symm hv₁₂.symm,
    fun _ h1 h2 h3 h4 ↦ switchPairing_apply_other hσ hu hv h1 h2 h3 h4⟩

private lemma mem_sym2_pairing_iff {α : Type*} {τ : Equiv.Perm α} (hτ : IsPairing τ) {a b : α} :
    s(a, b) ∈ {e : Sym2 α | ∃ x, e = s(x, τ x)} ↔ τ a = b := by
  simp only [Set.mem_ofPred_eq, Sym2.eq_iff]
  refine ⟨?_, fun h ↦ ⟨a, Or.inl ⟨rfl, h.symm⟩⟩⟩
  rintro ⟨x, ⟨rfl, rfl⟩ | ⟨ha, hb⟩⟩
  · rfl
  · rw [ha, hb, hτ.apply_apply x]

/-- Unordered-pair characterization of 2-switch adjacency on a nonempty type: two pairings `σ` and
`σ'` satisfy `AreSwitchAdjacent σ σ' ∨ σ = σ'` if and only if the unordered pair set of `σ'` is
obtained from that of `σ` by replacing two pairs `{s(u₁, u₂), s(v₁, v₂)}` of `σ` with
`{s(u₁, v₁), s(u₂, v₂)}`. -/
theorem IsPairing.areSwitchAdjacent_or_eq_iff {α : Type*} [Nonempty α]
    {σ σ' : Equiv.Perm α} (hσ : IsPairing σ) (hσ' : IsPairing σ') :
    AreSwitchAdjacent σ σ' ∨ σ = σ' ↔
      ∃ u₁ u₂ v₁ v₂ : α,
        σ u₁ = u₂ ∧ σ v₁ = v₂ ∧
          {e : Sym2 α | ∃ x, e = s(x, σ' x)} =
            ({e | ∃ x, e = s(x, σ x)} \ {s(u₁, u₂), s(v₁, v₂)}) ∪ {s(u₁, v₁), s(u₂, v₂)} := by
  constructor
  · rintro (hadj | rfl)
    · rcases hadj with ⟨u₁, u₂, v₁, v₂, hne₁, hne₂, hu, hv, hσ'u₁, hσ'v₁, hσ'u₂, hσ'v₂, hoth⟩
      rcases pairwise_ne_of_isPairing_pairs hσ hu hv hne₁ hne₂ with ⟨hu₁₂, hv₁₂, hu₂v₁, hu₂v₂⟩
      have hu' := hσ.apply_eq_iff.mp hu
      have hv' := hσ.apply_eq_iff.mp hv
      refine ⟨u₁, u₂, v₁, v₂, hu, hv, ?_⟩
      ext e
      induction e using Sym2.ind with | _ a b =>
      rw [mem_sym2_pairing_iff hσ']
      simp only [Set.mem_union, Set.mem_sdiff, mem_sym2_pairing_iff hσ, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff]
      by_cases ha1 : a = u₁
      · subst ha1; rw [hσ'u₁, hu]; grind
      · by_cases ha2 : a = u₂
        · subst ha2; rw [hσ'u₂, hu']; grind
        · by_cases ha3 : a = v₁
          · subst ha3; rw [hσ'v₁, hv]; grind
          · by_cases ha4 : a = v₂
            · subst ha4; rw [hσ'v₂, hv']; grind
            · rw [hoth a ha1 ha2 ha3 ha4]; grind
    · obtain ⟨u₀⟩ := ‹Nonempty α›
      refine ⟨u₀, σ u₀, σ u₀, u₀, rfl, hσ.apply_apply u₀, ?_⟩
      rw [show ({s(u₀, σ u₀), s(σ u₀, u₀)} : Set (Sym2 α)) = {s(u₀, σ u₀)} by
        rw [Sym2.eq_swap (a := σ u₀), Set.pair_eq_singleton],
        Set.sdiff_union_self, Set.union_eq_self_of_subset_right
          (Set.singleton_subset_iff.mpr ((mem_sym2_pairing_iff hσ).mpr rfl))]
  · rintro ⟨u₁, u₂, v₁, v₂, hu, hv, hset⟩
    have hσ'u₁ : σ' u₁ = v₁ := (mem_sym2_pairing_iff hσ').mp
      (hset ▸ Set.mem_union_right _ (Set.mem_insert _ _))
    have hσ'u₂ : σ' u₂ = v₂ := (mem_sym2_pairing_iff hσ').mp
      (hset ▸ Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl))
    have hne₁ : u₁ ≠ v₁ := fun h ↦ hσ'.apply_ne u₁ (hσ'u₁.trans h.symm)
    by_cases hne₂ : u₁ = v₂
    · right
      have hv₁ : v₁ = u₂ := (hσ.apply_eq_iff.mp hv).symm.trans (hne₂ ▸ hu)
      have hpair1 : ({s(u₁, u₂), s(v₁, v₂)} : Set (Sym2 α)) = {s(u₁, u₂)} := by
        rw [← hne₂, hv₁, Sym2.eq_swap (a := u₂), Set.pair_eq_singleton]
      have hpair2 : ({s(u₁, v₁), s(u₂, v₂)} : Set (Sym2 α)) = {s(u₁, u₂)} := by
        rw [← hne₂, hv₁, Sym2.eq_swap (a := u₂), Set.pair_eq_singleton]
      have hsame : {e : Sym2 α | ∃ y, e = s(y, σ' y)} = {e : Sym2 α | ∃ y, e = s(y, σ y)} := by
        rw [hset, hpair1, hpair2, Set.sdiff_union_self, Set.union_eq_self_of_subset_right
          (Set.singleton_subset_iff.mpr ((mem_sym2_pairing_iff hσ).mpr hu))]
      ext x
      symm
      rw [← mem_sym2_pairing_iff hσ', hsame, mem_sym2_pairing_iff hσ]
    · left
      refine ⟨u₁, u₂, v₁, v₂, hne₁, hne₂, hu, hv, hσ'u₁, hσ'.apply_eq_iff.mp hσ'u₁, hσ'u₂,
        hσ'.apply_eq_iff.mp hσ'u₂, fun z hz₁ hz₂ hz₃ hz₄ ↦ ?_⟩
      rw [← mem_sym2_pairing_iff hσ', hset]
      refine Set.mem_union_left _ ⟨(mem_sym2_pairing_iff hσ).mpr rfl, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
      rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)) <;>
        [exact hz₁ h1; exact hz₂ h1; exact hz₃ h1; exact hz₄ h1]

end SwitchAdjacency

/-! ### 2. Wormald's switching concentration inequality -/

section SwitchingConcentration

private def twoSwap {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    Equiv.Perm {x : α // x ∈ ({a, b} : Finset α)} where
  toFun x := if x.1 = a then ⟨b, by simp⟩ else ⟨a, by simp⟩
  invFun x := if x.1 = a then ⟨b, by simp⟩ else ⟨a, by simp⟩
  left_inv x := Subtype.ext <| by
    rcases Finset.mem_insert.mp x.2 with h | h <;> simp_all [hab.symm]
  right_inv x := Subtype.ext <| by
    rcases Finset.mem_insert.mp x.2 with h | h <;> simp_all [hab.symm]

private lemma isPairing_twoSwap {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    IsPairing (twoSwap hab) := by
  rw [isPairing_iff]
  refine ⟨fun x ↦ (twoSwap hab).left_inv x, fun x heq ↦ ?_⟩
  have hval := congrArg Subtype.val heq
  rcases Finset.mem_insert.mp x.2 with h | h
  · simp [twoSwap, h, hab.symm] at hval
  · simp [twoSwap, Finset.mem_singleton.mp h, hab, hab.symm] at hval

private lemma preserves_pair_of_apply_eq {α : Type*} [DecidableEq α]
    {τ : Equiv.Perm α} (hτ : IsPairing τ) {a b : α} (hτa : τ a = b) (z : α) :
    τ z ∈ ({a, b} : Finset α) ↔ z ∈ ({a, b} : Finset α) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · right; exact τ.injective (h.trans (hτ.apply_eq_iff.mp hτa).symm)
    · left; exact τ.injective (h.trans hτa.symm)
  · rintro (rfl | rfl)
    · exact Or.inr hτa
    · exact Or.inl (hτ.apply_eq_iff.mp hτa)

private lemma isPairing_restrictPairingOnCompl_pair {α : Type*} [DecidableEq α]
    {τ : Equiv.Perm α} (hτ : IsPairing τ) {a b : α} (hab : a ≠ b) (hτa : τ a = b) :
    IsPairing (restrictPairingOnCompl ({a, b} : Finset α) τ) :=
  (bijOn_restrictPairingOnCompl (S := ({a, b} : Finset α)) (isPairing_twoSwap hab)).mapsTo
    ⟨hτ, fun z ↦ by
      rcases Finset.mem_insert.mp z.2 with h | h
      · simp [twoSwap, h, hτa]
      · simp [twoSwap, Finset.mem_singleton.mp h, hab.symm, hτ.apply_eq_iff.mp hτa]⟩

private lemma filter_pairingFinset_apply_eq {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) :
    (pairingFinset α).filter (fun σ ↦ σ a = b) =
      (pairingFinset α).filter
        (fun σ ↦ ∀ x : {x : α // x ∈ ({a, b} : Finset α)}, σ x.1 = (twoSwap hab x).1) := by
  ext σ
  simp only [Finset.mem_filter, mem_pairingFinset]
  refine ⟨fun ⟨hσ, hσa⟩ ↦ ⟨hσ, fun x ↦ ?_⟩, fun ⟨hσ, hall⟩ ↦ ⟨hσ, ?_⟩⟩
  · rcases Finset.mem_insert.mp x.2 with h | h
    · simp [twoSwap, h, hσa]
    · simp [twoSwap, Finset.mem_singleton.mp h, hab.symm, hσ.apply_eq_iff.mp hσa]
  · simpa [twoSwap] using hall ⟨a, by simp⟩

/-- Bijection rewriting a sum over the fiber `{σ ∈ pairingFinset α | σ a = b}` as a sum over
`pairingFinset {x : α // x ∉ ({a, b} : Finset α)}` via `extendPairing`. -/
private lemma sum_pairingFinset_filter_apply_eq {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] {a b : α} (hab : a ≠ b) (f : Equiv.Perm α → M) :
    ∑ σ ∈ (pairingFinset α).filter (fun σ ↦ σ a = b), f σ =
      ∑ τ ∈ pairingFinset {x : α // x ∉ ({a, b} : Finset α)},
        f (extendPairing {a, b} (twoSwap hab) τ) := by
  rw [filter_pairingFinset_apply_eq hab]
  have hbij := bijOn_restrictPairingOnCompl (S := ({a, b} : Finset α)) (isPairing_twoSwap hab)
  symm
  refine Finset.sum_bij (fun τ _ ↦ extendPairing {a, b} (twoSwap hab) τ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro τ hτ
    exact Finset.mem_filter.mpr
      ⟨mem_pairingFinset.mpr
        ((isPairing_extendPairing_iff _ _).mpr ⟨isPairing_twoSwap hab, mem_pairingFinset.mp hτ⟩),
        fun x ↦ extendPairing_apply_of_mem _ _ x.2⟩
  · intro τ₁ _ τ₂ _ hEq
    have h := congrArg (restrictPairingOnCompl ({a, b} : Finset α)) hEq
    rwa [restrictPairingOnCompl_extendPairing, restrictPairingOnCompl_extendPairing] at h
  · intro σ hσ
    simp only [Finset.mem_filter, mem_pairingFinset] at hσ
    refine ⟨restrictPairingOnCompl {a, b} σ, mem_pairingFinset.mpr (hbij.mapsTo hσ), ?_⟩
    apply hbij.injOn
    · exact ⟨(isPairing_extendPairing_iff _ _).mpr ⟨isPairing_twoSwap hab, hbij.mapsTo hσ⟩,
        fun x ↦ extendPairing_apply_of_mem _ _ x.2⟩
    · exact hσ
    · exact restrictPairingOnCompl_extendPairing {a, b} (twoSwap hab) _

private lemma card_pairingFinset_filter_apply_eq {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) :
    #((pairingFinset α).filter (fun σ ↦ σ a = b)) =
      #(pairingFinset {x : α // x ∉ ({a, b} : Finset α)}) := by
  rw [filter_pairingFinset_apply_eq hab,
    card_pairingFinset_filter_agreesOn (isPairing_twoSwap hab)]

private lemma areSwitchAdjacent_extendPairing {α : Type*} [DecidableEq α]
    (S : Finset α) (ρ : Equiv.Perm {x : α // x ∈ S})
    {τ τ' : Equiv.Perm {x : α // x ∉ S}} (h : AreSwitchAdjacent τ τ') :
    AreSwitchAdjacent (extendPairing S ρ τ) (extendPairing S ρ τ') := by
  rcases h with ⟨u₁, u₂, v₁, v₂, hne₁, hne₂, hu, hv, hτ'u₁, hτ'v₁, hτ'u₂, hτ'v₂, hoth⟩
  refine ⟨u₁.1, u₂.1, v₁.1, v₂.1,
    fun h ↦ hne₁ (Subtype.ext h), fun h ↦ hne₂ (Subtype.ext h),
    (extendPairing_apply_of_not_mem ρ τ u₁.2).trans (congrArg Subtype.val hu),
    (extendPairing_apply_of_not_mem ρ τ v₁.2).trans (congrArg Subtype.val hv),
    (extendPairing_apply_of_not_mem ρ τ' u₁.2).trans (congrArg Subtype.val hτ'u₁),
    (extendPairing_apply_of_not_mem ρ τ' v₁.2).trans (congrArg Subtype.val hτ'v₁),
    (extendPairing_apply_of_not_mem ρ τ' u₂.2).trans (congrArg Subtype.val hτ'u₂),
    (extendPairing_apply_of_not_mem ρ τ' v₂.2).trans (congrArg Subtype.val hτ'v₂),
    fun z h1 h2 h3 h4 ↦ ?_⟩
  by_cases hz : z ∈ S
  · rw [extendPairing_apply_of_mem ρ τ' hz, extendPairing_apply_of_mem ρ τ hz]
  · rw [extendPairing_apply_of_not_mem ρ τ' hz, extendPairing_apply_of_not_mem ρ τ hz]
    exact congrArg Subtype.val <| hoth ⟨z, hz⟩
      (fun h ↦ h1 (congrArg Subtype.val h))
      (fun h ↦ h2 (congrArg Subtype.val h))
      (fun h ↦ h3 (congrArg Subtype.val h))
      (fun h ↦ h4 (congrArg Subtype.val h))

/-- Hoeffding symmetrization bound for a finite family with pairwise differences at most `c`:
`∑ y ∈ A, exp (θ * (g y - μ)) ≤ #A * exp (θ ^ 2 * c ^ 2 / 2)`. -/
private lemma sum_exp_sub_mean_le_exp_sq {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    {g : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : ∀ y ∈ A, ∀ z ∈ A, |g y - g z| ≤ c) (θ : ℝ) :
    ∑ y ∈ A, Real.exp (θ * (g y - (∑ z ∈ A, g z) / (#A : ℝ))) ≤
      (#A : ℝ) * Real.exp (θ ^ 2 * c ^ 2 / 2) := by
  set n : ℝ := (#A : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr hA.card_pos
  set μ : ℝ := (∑ z ∈ A, g z) / n
  have hsum_zero : ∑ z ∈ A, (-θ * (g z - μ)) = 0 := by
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hμ : (#A : ℝ) * μ = ∑ z ∈ A, g z := mul_div_cancel₀ _ hn.ne'
    rw [hμ, sub_self, mul_zero]
  have hjensen : Real.exp (-θ * μ) ≤ (∑ z ∈ A, Real.exp (-θ * g z)) / n := by
    have h1 : n ≤ (∑ z ∈ A, Real.exp (-θ * g z)) * Real.exp (θ * μ) := by
      calc n = ∑ z ∈ A, (-θ * (g z - μ) + 1) := by
            rw [Finset.sum_add_distrib, hsum_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
              mul_one]
        _ ≤ ∑ z ∈ A, Real.exp (-θ * (g z - μ)) :=
            Finset.sum_le_sum fun z _ ↦ Real.add_one_le_exp _
        _ = (∑ z ∈ A, Real.exp (-θ * g z)) * Real.exp (θ * μ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [← Real.exp_add]; ring_nf
    rw [le_div_iff₀ hn]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-θ * μ)).le
    have hzero : θ * μ + -θ * μ = 0 := by ring
    rwa [mul_assoc, ← Real.exp_add, hzero, Real.exp_zero, mul_one, mul_comm] at hmul
  have hlhs : ∑ y ∈ A, Real.exp (θ * (g y - μ)) ≤
      (∑ y ∈ A, ∑ z ∈ A, Real.exp (θ * (g y - g z))) / n := by
    calc ∑ y ∈ A, Real.exp (θ * (g y - μ))
        = (∑ y ∈ A, Real.exp (θ * g y)) * Real.exp (-θ * μ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Real.exp_add]; ring_nf
      _ ≤ (∑ y ∈ A, Real.exp (θ * g y)) * ((∑ z ∈ A, Real.exp (-θ * g z)) / n) :=
          mul_le_mul_of_nonneg_left hjensen (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      _ = (∑ y ∈ A, ∑ z ∈ A, Real.exp (θ * (g y - g z))) / n := by
          rw [mul_div_assoc', Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← Real.exp_add]; ring_nf
  have hsymm : ∑ y ∈ A, ∑ z ∈ A, Real.exp (θ * (g y - g z)) =
      ∑ y ∈ A, ∑ z ∈ A, Real.cosh (θ * (g y - g z)) := by
    have hswap : ∑ y ∈ A, ∑ z ∈ A, Real.exp (-(θ * (g y - g z))) =
        ∑ y ∈ A, ∑ z ∈ A, Real.exp (θ * (g y - g z)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      ring_nf
    have h2 : 2 * ∑ y ∈ A, ∑ z ∈ A, Real.cosh (θ * (g y - g z)) =
        2 * ∑ y ∈ A, ∑ z ∈ A, Real.exp (θ * (g y - g z)) := by
      calc 2 * ∑ y ∈ A, ∑ z ∈ A, Real.cosh (θ * (g y - g z))
          = ∑ y ∈ A, ∑ z ∈ A, (Real.exp (θ * (g y - g z)) + Real.exp (-(θ * (g y - g z)))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Real.cosh_eq]; ring
        _ = (∑ y ∈ A, ∑ z ∈ A, Real.exp (θ * (g y - g z))) +
              ∑ y ∈ A, ∑ z ∈ A, Real.exp (-(θ * (g y - g z))) := by
            simp_rw [Finset.sum_add_distrib]
        _ = 2 * ∑ y ∈ A, ∑ z ∈ A, Real.exp (θ * (g y - g z)) := by
            rw [hswap]; ring
    linarith
  have hcosh_ub : ∀ y ∈ A, ∀ z ∈ A,
      Real.cosh (θ * (g y - g z)) ≤ Real.exp (θ ^ 2 * c ^ 2 / 2) := fun y hy z hz ↦ by
    have habs : |θ * (g y - g z)| ≤ |θ * c| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hg y hy z hz) (abs_nonneg θ)
    calc Real.cosh (θ * (g y - g z))
        ≤ Real.cosh (θ * c) := Real.cosh_le_cosh.mpr habs
      _ ≤ Real.exp ((θ * c) ^ 2 / 2) := Real.cosh_le_exp_half_sq (θ * c)
      _ = Real.exp (θ ^ 2 * c ^ 2 / 2) := by ring_nf
  have hdbl : ∑ y ∈ A, ∑ z ∈ A, Real.cosh (θ * (g y - g z)) ≤
      n ^ 2 * Real.exp (θ ^ 2 * c ^ 2 / 2) := by
    calc ∑ y ∈ A, ∑ z ∈ A, Real.cosh (θ * (g y - g z))
        ≤ ∑ _y ∈ A, ∑ _z ∈ A, Real.exp (θ ^ 2 * c ^ 2 / 2) :=
          Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun z hz ↦ hcosh_ub y hy z hz
      _ = n ^ 2 * Real.exp (θ ^ 2 * c ^ 2 / 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul, n]; ring
  refine hlhs.trans ?_
  rw [hsymm, div_le_iff₀ hn]
  linarith

/-- Between any two fibers `{σ ∈ pairingFinset β | σ u₁ = y}` and `{σ | σ u₁ = z}` (`y, z ≠ u₁`),
the fiber sums of a `c`-switch-Lipschitz functional differ by at most `N * c`. -/
private lemma abs_sum_fiber_sub_le {β : Type*} [Fintype β] [DecidableEq β]
    {X : Equiv.Perm β → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hLip : ∀ σ σ', IsPairing σ → IsPairing σ' → AreSwitchAdjacent σ σ' → |X σ - X σ'| ≤ c)
    {u₁ y z : β} (hu₁y : u₁ ≠ y) (hu₁z : u₁ ≠ z) :
    |(∑ σ ∈ (pairingFinset β).filter (fun σ ↦ σ u₁ = y), X σ) -
        ∑ σ ∈ (pairingFinset β).filter (fun σ ↦ σ u₁ = z), X σ| ≤
      (#((pairingFinset β).filter (fun σ ↦ σ u₁ = y)) : ℝ) * c := by
  by_cases hyz : y = z
  · subst hyz
    rw [sub_self, abs_zero]
    positivity
  · set Fy := (pairingFinset β).filter (fun σ ↦ σ u₁ = y)
    set Fz := (pairingFinset β).filter (fun σ ↦ σ u₁ = z)
    have hbij : ∑ σ ∈ Fz, X σ = ∑ σ ∈ Fy, X (switchPairing σ y z) := by
      symm
      refine Finset.sum_bij (fun σ _ ↦ switchPairing σ y z) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro σ hσ
        rcases Finset.mem_filter.mp hσ with ⟨hσP, hσu⟩
        have hσp := mem_pairingFinset.mp hσP
        exact Finset.mem_filter.mpr ⟨mem_pairingFinset.mpr (isPairing_switchPairing hσp y z),
          switchPairing_apply_fst hσu hu₁y hu₁z⟩
      · intro σ₁ _ σ₂ _ hEq
        have h := congrArg (fun τ ↦ switchPairing τ y z) hEq
        rwa [switchPairing_involution, switchPairing_involution] at h
      · intro τ hτ
        rcases Finset.mem_filter.mp hτ with ⟨hτP, hτu⟩
        have hτp := mem_pairingFinset.mp hτP
        have hswap_eq : switchPairing τ y z = switchPairing τ z y := by
          rw [switchPairing_def, switchPairing_def, Equiv.swap_comm]
        refine ⟨switchPairing τ y z, ?_, switchPairing_involution τ y z⟩
        rw [hswap_eq]
        exact Finset.mem_filter.mpr ⟨mem_pairingFinset.mpr (isPairing_switchPairing hτp z y),
          switchPairing_apply_fst hτu hu₁z hu₁y⟩
    rw [hbij, ← Finset.sum_sub_distrib]
    calc |∑ σ ∈ Fy, (X σ - X (switchPairing σ y z))|
        ≤ ∑ σ ∈ Fy, |X σ - X (switchPairing σ y z)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ ∈ Fy, c := by
          refine Finset.sum_le_sum fun σ hσ ↦ ?_
          rcases Finset.mem_filter.mp hσ with ⟨hσP, hσu⟩
          have hσp := mem_pairingFinset.mp hσP
          have hu₁_ne_σz : u₁ ≠ σ z := fun h ↦
            hyz (hσu.symm.trans (by rw [h, hσp.apply_apply]))
          exact hLip σ (switchPairing σ y z) hσp (isPairing_switchPairing hσp y z)
            (hσp.areSwitchAdjacent_switchPairing hσu rfl hu₁z hu₁_ne_σz)
      _ = (#Fy : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Inductive centered MGF bound on `pairingFinset β` for `Fintype.card β = 2 * m`. -/
private lemma sum_exp_mul_sub_mean_pairingFinset_le :
    ∀ (m : ℕ) {β : Type*} [Fintype β] [DecidableEq β],
      Fintype.card β = 2 * m →
      ∀ {X : Equiv.Perm β → ℝ} {c : ℝ}, 0 ≤ c →
      (∀ σ σ', IsPairing σ → IsPairing σ' → AreSwitchAdjacent σ σ' → |X σ - X σ'| ≤ c) →
      ∀ θ : ℝ,
      ∑ σ ∈ pairingFinset β,
          Real.exp (θ * (X σ - (∑ τ ∈ pairingFinset β, X τ) / (#(pairingFinset β) : ℝ))) ≤
        (#(pairingFinset β) : ℝ) * Real.exp ((m : ℝ) * θ ^ 2 * c ^ 2 / 2)
  | 0, β, _, _, hcard, X, c, _, _, θ => by
    have hP1 : #(pairingFinset β) = 1 := by
      simpa using card_pairingFinset (α := β) hcard
    obtain ⟨σ₀, hσ₀⟩ := Finset.card_eq_one.mp hP1
    rw [hσ₀]
    simp
  | m + 1, β, _, _, hcard, X, c, hc, hLip, θ => by
    obtain ⟨u₁⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card β)
    set P := pairingFinset β
    set A : Finset β := Finset.univ.erase u₁
    have hA_card : #A = 2 * m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, hcard]
      omega
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    set N : ℕ := (2 * m - 1)‼
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    have hmaps : Set.MapsTo (fun σ : Equiv.Perm β ↦ σ u₁) (P : Set (Equiv.Perm β)) (A : Set β) :=
      fun σ hσ ↦ Finset.mem_erase.mpr ⟨(mem_pairingFinset.mp hσ).apply_ne u₁, Finset.mem_univ _⟩
    have hcompl_card : ∀ y ∈ A, Fintype.card {x : β // x ∉ ({u₁, y} : Finset β)} = 2 * m := by
      intro y hy
      have hu₁y : u₁ ≠ y := (Finset.mem_erase.mp hy).1.symm
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, Finset.card_pair hu₁y]
      omega
    have hfib_card : ∀ y ∈ A, #(P.filter (fun σ ↦ σ u₁ = y)) = N := by
      intro y hy
      have hu₁y : u₁ ≠ y := (Finset.mem_erase.mp hy).1.symm
      rw [card_pairingFinset_filter_apply_eq hu₁y, card_pairingFinset (hcompl_card y hy)]
    have hP_card : (#P : ℝ) = (#A : ℝ) * (N : ℝ) := by
      have h1 : #P = ∑ y ∈ A, #(P.filter (fun σ ↦ σ u₁ = y)) :=
        Finset.card_eq_sum_card_fiberwise hmaps
      rw [h1, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, Nat.cast_mul]
    let g : β → ℝ := fun y ↦ (∑ σ ∈ P.filter (fun σ ↦ σ u₁ = y), X σ) / (N : ℝ)
    have hμ_eq : (∑ τ ∈ P, X τ) / (#P : ℝ) = (∑ y ∈ A, g y) / (#A : ℝ) := by
      have hsumX : ∑ τ ∈ P, X τ = ∑ y ∈ A, ∑ σ ∈ P.filter (fun σ ↦ σ u₁ = y), X σ :=
        (Finset.sum_fiberwise_of_maps_to hmaps X).symm
      rw [hsumX, hP_card]
      simp only [g, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev]
      ring
    have hwithin : ∀ y ∈ A,
        ∑ σ ∈ P.filter (fun σ ↦ σ u₁ = y), Real.exp (θ * (X σ - g y)) ≤
          (N : ℝ) * Real.exp ((m : ℝ) * θ ^ 2 * c ^ 2 / 2) := by
      intro y hy
      have hu₁y : u₁ ≠ y := (Finset.mem_erase.mp hy).1.symm
      let extY := extendPairing ({u₁, y} : Finset β) (twoSwap hu₁y)
      have hcard_sub : #(pairingFinset {x : β // x ∉ ({u₁, y} : Finset β)}) = N :=
        card_pairingFinset (hcompl_card y hy)
      have hg_eq : g y =
          (∑ τ ∈ pairingFinset {x : β // x ∉ ({u₁, y} : Finset β)}, X (extY τ)) /
            (#(pairingFinset {x : β // x ∉ ({u₁, y} : Finset β)}) : ℝ) := by
        simp only [g, P, extY, hcard_sub]
        rw [sum_pairingFinset_filter_apply_eq hu₁y]
      rw [sum_pairingFinset_filter_apply_eq hu₁y, hg_eq, ← hcard_sub]
      refine sum_exp_mul_sub_mean_pairingFinset_le m (hcompl_card y hy) hc
        (fun τ τ' hτ hτ' hadj ↦ ?_) θ
      exact hLip (extY τ) (extY τ')
        ((isPairing_extendPairing_iff _ _).mpr ⟨isPairing_twoSwap hu₁y, hτ⟩)
        ((isPairing_extendPairing_iff _ _).mpr ⟨isPairing_twoSwap hu₁y, hτ'⟩)
        (areSwitchAdjacent_extendPairing _ _ hadj)
    have hbetween_lip : ∀ y ∈ A, ∀ z ∈ A, |g y - g z| ≤ c := by
      intro y hy z hz
      have hu₁y : u₁ ≠ y := (Finset.mem_erase.mp hy).1.symm
      have hu₁z : u₁ ≠ z := (Finset.mem_erase.mp hz).1.symm
      have hsum_diff := abs_sum_fiber_sub_le hc hLip hu₁y hu₁z
      rw [hfib_card y hy] at hsum_diff
      simp only [g]
      rw [← sub_div, abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos, mul_comm]
      exact hsum_diff
    set μ := (∑ τ ∈ P, X τ) / (#P : ℝ)
    have hsplit : ∑ σ ∈ P, Real.exp (θ * (X σ - μ)) =
        ∑ y ∈ A, Real.exp (θ * (g y - μ)) *
          ∑ σ ∈ P.filter (fun σ ↦ σ u₁ = y), Real.exp (θ * (X σ - g y)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Real.exp_add]; ring_nf
    calc ∑ σ ∈ P, Real.exp (θ * (X σ - μ))
        = ∑ y ∈ A, Real.exp (θ * (g y - μ)) *
            ∑ σ ∈ P.filter (fun σ ↦ σ u₁ = y), Real.exp (θ * (X σ - g y)) := hsplit
      _ ≤ ∑ y ∈ A, Real.exp (θ * (g y - μ)) *
            ((N : ℝ) * Real.exp ((m : ℝ) * θ ^ 2 * c ^ 2 / 2)) :=
          Finset.sum_le_sum fun y hy ↦
            mul_le_mul_of_nonneg_left (hwithin y hy) (Real.exp_pos _).le
      _ = (∑ y ∈ A, Real.exp (θ * (g y - (∑ z ∈ A, g z) / (#A : ℝ)))) *
            ((N : ℝ) * Real.exp ((m : ℝ) * θ ^ 2 * c ^ 2 / 2)) := by
          rw [← Finset.sum_mul, hμ_eq]
      _ ≤ ((#A : ℝ) * Real.exp (θ ^ 2 * c ^ 2 / 2)) *
            ((N : ℝ) * Real.exp ((m : ℝ) * θ ^ 2 * c ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right
            (sum_exp_sub_mean_le_exp_sq hA_ne hc hbetween_lip θ) (by positivity)
      _ = (#P : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * θ ^ 2 * c ^ 2 / 2) := by
          rw [hP_card, mul_mul_mul_comm, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
          congr 2; ring

private lemma card_filter_le_exp_of_sum_exp_le {Ω : Type*} {P : Finset Ω} {Y : Ω → ℝ}
    {m c t : ℝ} (hm : 0 < m) (hc : 0 < c) (ht : 0 ≤ t)
    (hmgf : ∀ θ : ℝ, ∑ σ ∈ P, Real.exp (θ * Y σ) ≤ (#P : ℝ) * Real.exp (m * θ ^ 2 * c ^ 2 / 2)) :
    (#(P.filter fun σ ↦ t ≤ Y σ) : ℝ) ≤ (#P : ℝ) * Real.exp (-t ^ 2 / (2 * m * c ^ 2)) := by
  set θ : ℝ := t / (m * c ^ 2)
  have hθ_nn : 0 ≤ θ := by positivity
  have hexp_arg : m * θ ^ 2 * c ^ 2 / 2 - θ * t = -t ^ 2 / (2 * m * c ^ 2) := by
    simp only [θ]
    have hm0 : m ≠ 0 := hm.ne'
    have hc0 : c ≠ 0 := hc.ne'
    field_simp [hm0, hc0]; ring
  have h1 : (#(P.filter fun σ ↦ t ≤ Y σ) : ℝ) * Real.exp (θ * t) ≤
      (#P : ℝ) * Real.exp (m * θ ^ 2 * c ^ 2 / 2) := by
    calc (#(P.filter fun σ ↦ t ≤ Y σ) : ℝ) * Real.exp (θ * t)
        = ∑ _σ ∈ P.filter (fun σ ↦ t ≤ Y σ), Real.exp (θ * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ P.filter (fun σ ↦ t ≤ Y σ), Real.exp (θ * Y σ) :=
          Finset.sum_le_sum fun σ hσ ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hσ).2 hθ_nn)
      _ ≤ ∑ σ ∈ P, Real.exp (θ * Y σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ (Real.exp_pos _).le
      _ ≤ (#P : ℝ) * Real.exp (m * θ ^ 2 * c ^ 2 / 2) := hmgf θ
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(θ * t))).le
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, hexp_arg] at hmul

/-- **Wormald's switching concentration inequality on uniform pairings**: for any nonempty finite
type `α`, `0 < c`, `0 ≤ t`, and `X : Equiv.Perm α → ℝ` that is `c`-Lipschitz under
`AreSwitchAdjacent` on pairings,
`(uniformPairingMeasure α).real {σ | t ≤ |X σ - ∫ τ, X τ ∂uniformPairingMeasure α|} ≤`
`2 * Real.exp (-t ^ 2 / (2 * (Fintype.card α : ℝ) * c ^ 2))`. -/
theorem uniformPairingMeasure_real_abs_sub_integral_ge_le
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    {X : Equiv.Perm α → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hLip : ∀ σ σ', IsPairing σ → IsPairing σ' → AreSwitchAdjacent σ σ' → |X σ - X σ'| ≤ c) :
    (uniformPairingMeasure α).real
        {σ | t ≤ |X σ - ∫ τ, X τ ∂uniformPairingMeasure α|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (Fintype.card α : ℝ) * c ^ 2)) := by
  classical
  by_cases heven : Even (Fintype.card α)
  · obtain ⟨m, hm⟩ := heven
    have hcard : Fintype.card α = 2 * m := by omega
    have hm_pos : 1 ≤ m := by
      have hpos : 0 < Fintype.card α := Fintype.card_pos
      omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    set P := pairingFinset α
    have hP_pos : (0 : ℝ) < #P := by
      rw [card_pairingFinset hcard]
      exact Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    set μ : ℝ := ∫ τ, X τ ∂uniformPairingMeasure α
    have hμ : μ = (∑ τ ∈ P, X τ) / (#P : ℝ) := by
      simp only [μ]
      rw [uniformPairingMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul, inv_mul_eq_div]
    have hprob : (uniformPairingMeasure α).real {σ | t ≤ |X σ - μ|} =
        (#(P.filter fun σ ↦ t ≤ |X σ - μ|) : ℝ) / (#P : ℝ) := by
      have hset : ({σ : Equiv.Perm α | t ≤ |X σ - μ|} : Set (Equiv.Perm α)) =
          ((Finset.univ.filter fun σ : Equiv.Perm α ↦ t ≤ |X σ - μ| :
            Finset (Equiv.Perm α)) : Set (Equiv.Perm α)) := by ext σ; simp
      have hinter : P ∩ Finset.univ.filter (fun σ : Equiv.Perm α ↦ t ≤ |X σ - μ|) =
          P.filter (fun σ ↦ t ≤ |X σ - μ|) := by ext σ; simp
      rw [measureReal_def, uniformPairingMeasure_def, hset,
        ProbabilityTheory.uniformOn_apply_finset, hinter, ENNReal.toReal_div,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    have htail_pos : (#(P.filter fun σ ↦ t ≤ X σ - μ) : ℝ) ≤
        (#P : ℝ) * Real.exp (-t ^ 2 / (2 * (m : ℝ) * c ^ 2)) :=
      card_filter_le_exp_of_sum_exp_le hmR hc ht fun θ ↦ by
        rw [hμ]
        exact sum_exp_mul_sub_mean_pairingFinset_le m hcard hc.le hLip θ
    have htail_neg : (#(P.filter fun σ ↦ t ≤ -(X σ - μ)) : ℝ) ≤
        (#P : ℝ) * Real.exp (-t ^ 2 / (2 * (m : ℝ) * c ^ 2)) :=
      card_filter_le_exp_of_sum_exp_le hmR hc ht fun θ ↦ by
        have h := sum_exp_mul_sub_mean_pairingFinset_le m hcard hc.le hLip (-θ)
        rw [neg_sq] at h
        simpa only [hμ, neg_mul_comm, mul_neg] using h
    have hcov : P.filter (fun σ ↦ t ≤ |X σ - μ|) ⊆
        P.filter (fun σ ↦ t ≤ X σ - μ) ∪ P.filter (fun σ ↦ t ≤ -(X σ - μ)) := by
      intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσP, habs⟩
      rcases le_abs.mp habs with hpos | hneg
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hσP, hpos⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hσP, hneg⟩)
    have hcard_le : (#(P.filter fun σ ↦ t ≤ |X σ - μ|) : ℝ) ≤
        (#(P.filter fun σ ↦ t ≤ X σ - μ) : ℝ) + (#(P.filter fun σ ↦ t ≤ -(X σ - μ)) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hexp_mono : Real.exp (-t ^ 2 / (2 * (m : ℝ) * c ^ 2)) ≤
        Real.exp (-t ^ 2 / (2 * (Fintype.card α : ℝ) * c ^ 2)) := by
      apply Real.exp_le_exp.mpr
      rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
      simp only [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)
    rw [hprob, div_le_iff₀ hP_pos]
    calc (#(P.filter fun σ ↦ t ≤ |X σ - μ|) : ℝ)
        ≤ (#(P.filter fun σ ↦ t ≤ X σ - μ) : ℝ) +
            (#(P.filter fun σ ↦ t ≤ -(X σ - μ)) : ℝ) := hcard_le
      _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (m : ℝ) * c ^ 2)) * (#P : ℝ) := by linarith
      _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (Fintype.card α : ℝ) * c ^ 2)) * (#P : ℝ) := by gcongr
  · have hodd : Odd (Fintype.card α) := Nat.not_even_iff_odd.mp heven
    have hemp : pairingFinset α = ∅ := Finset.card_eq_zero.mp (card_pairingFinset_of_odd hodd)
    rw [uniformPairingMeasure_def, hemp, Finset.coe_empty, ProbabilityTheory.uniformOn_empty_meas]
    simp only [measureReal_def, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]
    positivity

/-- **Switching concentration inequality for the Bollobás configuration model**: for any degree
sequence `d : V → ℕ` with `1 ≤ ∑ v, d v`, `0 < c`, `0 ≤ t`, and `X : Equiv.Perm (HalfEdge d) → ℝ`
that is `c`-Lipschitz under `AreSwitchAdjacent` on pairings,
`(configPairingMeasure d).real {σ | t ≤ |X σ - ∫ τ, X τ ∂configPairingMeasure d|} ≤`
`2 * Real.exp (-t ^ 2 / (2 * (∑ v, d v) * c ^ 2))`. -/
theorem configPairingMeasure_real_abs_sub_integral_ge_le
    (V : Type*) [Fintype V] [DecidableEq V] {d : V → ℕ}
    [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))]
    (hL : 1 ≤ ∑ v : V, d v)
    {X : Equiv.Perm (HalfEdge d) → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hLip : ∀ σ σ', IsPairing σ → IsPairing σ' → AreSwitchAdjacent σ σ' → |X σ - X σ'| ≤ c) :
    (configPairingMeasure d).real
        {σ | t ≤ |X σ - ∫ τ, X τ ∂configPairingMeasure d|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((∑ v : V, d v : ℕ) : ℝ) * c ^ 2)) := by
  have : Nonempty (HalfEdge d) :=
    Fintype.card_pos_iff.mp (by rw [card_halfEdge]; omega)
  rw [configPairingMeasure_eq_uniformPairingMeasure]
  simpa only [card_halfEdge] using
    uniformPairingMeasure_real_abs_sub_integral_ge_le (HalfEdge d) hc ht hLip

/-- **Switching concentration inequality for the `d`-regular configuration model**: on a nonempty
finite vertex type `V` with `1 ≤ d`, `0 < c`, and `0 ≤ t`, any `c`-switch-Lipschitz functional `X`
on `Equiv.Perm (HalfEdge (fun _ : V ↦ d))` satisfies
`(configPairingMeasure (fun _ : V ↦ d)).real {σ | t ≤ |X σ - E[X]|} ≤`
`2 * Real.exp (-t ^ 2 / (2 * |V| * d * c ^ 2))`. -/
theorem configPairingMeasure_real_abs_sub_integral_ge_le_const
    (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}
    [MeasurableSpace (Equiv.Perm (HalfEdge (fun _ : V ↦ d)))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge (fun _ : V ↦ d)))]
    (hd : 1 ≤ d)
    {X : Equiv.Perm (HalfEdge (fun _ : V ↦ d)) → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hLip : ∀ σ σ', IsPairing σ → IsPairing σ' → AreSwitchAdjacent σ σ' → |X σ - X σ'| ≤ c) :
    (configPairingMeasure (fun _ : V ↦ d)).real
        {σ | t ≤ |X σ - ∫ τ, X τ ∂configPairingMeasure (fun _ : V ↦ d)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (Fintype.card V : ℝ) * (d : ℝ) * c ^ 2)) := by
  have hsum : ∑ _v : V, d = Fintype.card V * d := by simp
  have hL : 1 ≤ ∑ _v : V, d := by
    rw [hsum]
    exact Nat.mul_pos Fintype.card_pos hd
  have h := configPairingMeasure_real_abs_sub_integral_ge_le V hL hc ht hLip
  rwa [hsum, Nat.cast_mul, ← mul_assoc] at h

end SwitchingConcentration

/-! ### 3. Involution graph, harmonic component expectation, and `d = 1, 2` bridges -/

section InvolutionGraphAndComponents

/-- The simple graph on `α` induced by a permutation `σ : Equiv.Perm α`, where distinct elements
`x ≠ y` are adjacent iff `σ x = y` or `σ y = x`. -/
def involutionGraph {α : Type*} (σ : Equiv.Perm α) : SimpleGraph α where
  Adj x y := x ≠ y ∧ (σ x = y ∨ σ y = x)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional equality for `SimpleGraph.involutionGraph`. -/
theorem involutionGraph_def {α : Type*} (σ : Equiv.Perm α) :
    involutionGraph σ =
      { Adj := fun x y ↦ x ≠ y ∧ (σ x = y ∨ σ y = x)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

@[simp, grind =]
theorem involutionGraph_adj {α : Type*} (σ : Equiv.Perm α) (x y : α) :
    (involutionGraph σ).Adj x y ↔ x ≠ y ∧ (σ x = y ∨ σ y = x) :=
  Iff.rfl

/-- Decidable adjacency on `SimpleGraph.involutionGraph` when `α` has decidable equality. -/
instance instDecidableRelInvolutionGraph {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) :
    DecidableRel (involutionGraph σ).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (σ x = y ∨ σ y = x)))

/-- For a pairing `σ`, `x` and `y` are adjacent in `involutionGraph σ` iff `σ x = y`. -/
theorem IsPairing.involutionGraph_adj {α : Type*} {σ : Equiv.Perm α}
    (hσ : IsPairing σ) {x y : α} :
    (involutionGraph σ).Adj x y ↔ σ x = y := by
  rw [SimpleGraph.involutionGraph_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id (fun hyx ↦ hσ.apply_eq_iff.mpr hyx),
    fun h ↦ ⟨fun hxy ↦ hσ.apply_ne x (h.trans hxy.symm), Or.inl h⟩⟩

/-- Every vertex in the involution graph of a pairing on a finite type has degree `1`. -/
theorem IsPairing.degree_involutionGraph {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (hσ : IsPairing σ) (x : α) :
    (involutionGraph σ).degree x = 1 := by
  have hnb : (involutionGraph σ).neighborFinset x = {σ x} := by
    ext y
    simp only [mem_neighborFinset, hσ.involutionGraph_adj, Finset.mem_singleton, eq_comm]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma walk_eq_of_adj {V β : Type*} {G : SimpleGraph V} (f : V → β)
    (hadj : ∀ u v, G.Adj u v → f u = f v) {u v : V} (p : G.Walk u v) : f u = f v := by
  induction p with
  | nil => rfl
  | @cons a b _ h _ ih => exact (hadj a b h).trans ih

private def connectedComponentLiftOfAdj {V β : Type*} {G : SimpleGraph V} (f : V → β)
    (hadj : ∀ u v, G.Adj u v → f u = f v) : G.ConnectedComponent → β :=
  ConnectedComponent.lift f fun _ _ p _ ↦ walk_eq_of_adj f hadj p

@[simp]
private lemma connectedComponentLiftOfAdj_mk {V β : Type*} {G : SimpleGraph V} (f : V → β)
    (hadj : ∀ u v, G.Adj u v → f u = f v) (v : V) :
    connectedComponentLiftOfAdj f hadj (G.connectedComponentMk v) = f v :=
  rfl

/-- Equivalence of connected components in the isolated 2-cycle case `σ x₁ = x₀ = α₀ x₁`. -/
private noncomputable def connectedComponentEquivIsolated {α : Type*} [DecidableEq α]
    {α₀ σ : Equiv.Perm α} (hα₀ : IsPairing α₀) (hσ : IsPairing σ)
    {x₁ x₀ : α} (hx₀ : α₀ x₁ = x₀) (hσx₁ : σ x₁ = x₀) :
    (involutionGraph (restrictPairingOnCompl ({x₁, x₀} : Finset α) α₀) ⊔
        involutionGraph (restrictPairingOnCompl ({x₁, x₀} : Finset α) σ)).ConnectedComponent ⊕
      Unit ≃
    (involutionGraph α₀ ⊔ involutionGraph σ).ConnectedComponent := by
  set S : Finset α := {x₁, x₀}
  have hx₁₀ : x₁ ≠ x₀ := fun h ↦ hα₀.apply_ne x₁ (hx₀.trans h.symm)
  have hpres_α₀ := preserves_pair_of_apply_eq hα₀ hx₀
  have hpres_σ := preserves_pair_of_apply_eq hσ hσx₁
  set α₀' := restrictPairingOnCompl S α₀
  set τ := restrictPairingOnCompl S σ
  have hα₀' : IsPairing α₀' := isPairing_restrictPairingOnCompl_pair hα₀ hx₁₀ hx₀
  have hτ : IsPairing τ := isPairing_restrictPairingOnCompl_pair hσ hx₁₀ hσx₁
  set G := involutionGraph α₀ ⊔ involutionGraph σ
  set G' := involutionGraph α₀' ⊔ involutionGraph τ
  let fwdG' : G'.ConnectedComponent → G.ConnectedComponent :=
    connectedComponentLiftOfAdj (fun u ↦ G.connectedComponentMk u.1) fun u v hadj ↦ by
      apply ConnectedComponent.eq.mpr
      apply Adj.reachable
      simp only [G', G, sup_adj, hα₀'.involutionGraph_adj, hτ.involutionGraph_adj,
        hα₀.involutionGraph_adj, hσ.involutionGraph_adj] at hadj ⊢
      rcases hadj with h | h
      · left
        have hv := congrArg Subtype.val h
        rwa [restrictPairingOnCompl_apply hpres_α₀] at hv
      · right
        have hv := congrArg Subtype.val h
        rwa [restrictPairingOnCompl_apply hpres_σ] at hv
  let invFun : G.ConnectedComponent → G'.ConnectedComponent ⊕ Unit :=
    connectedComponentLiftOfAdj
      (fun z ↦ if hz : z ∈ S then Sum.inr () else Sum.inl (G'.connectedComponentMk ⟨z, hz⟩))
      fun a b hadj ↦ by
        simp only [G, sup_adj, hα₀.involutionGraph_adj, hσ.involutionGraph_adj] at hadj
        by_cases ha : a ∈ S
        · have hb : b ∈ S := by
            rcases hadj with rfl | rfl
            · exact (hpres_α₀ a).mpr ha
            · exact (hpres_σ a).mpr ha
          simp [ha, hb]
        · have hb : b ∉ S := by
            rcases hadj with rfl | rfl
            · exact mt (hpres_α₀ a).mp ha
            · exact mt (hpres_σ a).mp ha
          simp only [ha, hb, ↓reduceDIte, Sum.inl.injEq, ConnectedComponent.eq]
          apply Adj.reachable
          simp only [G', sup_adj, hα₀'.involutionGraph_adj, hτ.involutionGraph_adj]
          rcases hadj with h | h
          · left; apply Subtype.ext; rw [restrictPairingOnCompl_apply hpres_α₀, h]
          · right; apply Subtype.ext; rw [restrictPairingOnCompl_apply hpres_σ, h]
  refine
    { toFun := Sum.elim fwdG' (fun _ ↦ G.connectedComponentMk x₁)
      invFun := invFun
      left_inv := by
        rintro (c | ⟨⟩)
        · induction c using ConnectedComponent.ind with | _ u => simp [fwdG', invFun, u.2]
        · have hx₁S : x₁ ∈ S := by simp [S]
          simp [invFun, hx₁S]
      right_inv := fun c ↦ by
        induction c using ConnectedComponent.ind with | _ z =>
        by_cases hz : z ∈ S
        · simp only [invFun, connectedComponentLiftOfAdj_mk, hz, ↓reduceDIte, Sum.elim_inr]
          rcases Finset.mem_insert.mp hz with rfl | hz₀
          · rfl
          · rw [Finset.mem_singleton.mp hz₀]
            exact ConnectedComponent.eq.mpr
              (Adj.reachable (Or.inl (hα₀.involutionGraph_adj.mpr hx₀)))
        · simp [invFun, fwdG', hz] }

/-- Equivalence of connected components in the path-contraction case `σ x₁ = y` (`y ∉ {x₁, x₀}`). -/
private noncomputable def connectedComponentEquivContract {α : Type*} [DecidableEq α]
    {α₀ σ : Equiv.Perm α} (hα₀ : IsPairing α₀) (hσ : IsPairing σ)
    {x₁ x₀ y : α} (hx₀ : α₀ x₁ = x₀) (hσx₁ : σ x₁ = y)
    (hx₁y : x₁ ≠ y) (hyx₀ : y ≠ x₀) :
    (involutionGraph
        (restrictPairingOnCompl ({x₁, y} : Finset α) (switchPairing α₀ x₁ (α₀ y))) ⊔
      involutionGraph (restrictPairingOnCompl ({x₁, y} : Finset α) σ)).ConnectedComponent ≃
    (involutionGraph α₀ ⊔ involutionGraph σ).ConnectedComponent := by
  set z₀ := α₀ y
  have hx₀x₁ : α₀ x₀ = x₁ := hα₀.apply_eq_iff.mp hx₀
  have hz₀y : α₀ z₀ = y := hα₀.apply_eq_iff.mp rfl
  have hx₁x₀ : x₁ ≠ x₀ := fun h ↦ hα₀.apply_ne x₁ (hx₀.trans h.symm)
  have hyz₀ : y ≠ z₀ := (hα₀.apply_ne y).symm
  have hz₀x₁ : z₀ ≠ x₁ := fun h ↦ hyx₀ (hz₀y.symm.trans (congrArg α₀ h |>.trans hx₀))
  have hz₀x₀ : z₀ ≠ x₀ := fun h ↦ hx₁y.symm (α₀.injective (h.trans hx₀.symm))
  set S : Finset α := {x₁, y}
  have hx₀S : x₀ ∉ S := by simp [S, hx₁x₀.symm, hyx₀.symm]
  have hz₀S : z₀ ∉ S := by simp [S, hz₀x₁, hyz₀.symm]
  set α₁ := switchPairing α₀ x₁ z₀
  have hα₁ : IsPairing α₁ := isPairing_switchPairing hα₀ x₁ z₀
  have hα₁_x₀ : α₁ x₀ = z₀ := switchPairing_apply_fst hx₀x₁ hx₁x₀.symm hz₀x₀.symm
  have hα₁_z₀ : α₁ z₀ = x₀ := switchPairing_apply_snd hx₀ hx₁x₀.symm hz₀x₀.symm
  have hα₁_x₁ : α₁ x₁ = y := switchPairing_apply_thd hz₀y hx₁y.symm hyz₀
  have hpres_α₁ := preserves_pair_of_apply_eq hα₁ hα₁_x₁
  have hpres_σ := preserves_pair_of_apply_eq hσ hσx₁
  set α₀' := restrictPairingOnCompl S α₁
  set τ := restrictPairingOnCompl S σ
  have hα₀' : IsPairing α₀' := isPairing_restrictPairingOnCompl_pair hα₁ hx₁y hα₁_x₁
  have hτ : IsPairing τ := isPairing_restrictPairingOnCompl_pair hσ hx₁y hσx₁
  set G := involutionGraph α₀ ⊔ involutionGraph σ
  set G' := involutionGraph α₀' ⊔ involutionGraph τ
  have hadj_x₀x₁ : G.Adj x₀ x₁ := Or.inl (hα₀.involutionGraph_adj.mpr hx₀x₁)
  have hadj_x₁y : G.Adj x₁ y := Or.inr (hσ.involutionGraph_adj.mpr hσx₁)
  have hadj_yz₀ : G.Adj y z₀ := Or.inl (hα₀.involutionGraph_adj.mpr rfl)
  have hreach_x₀z₀ : G.Reachable x₀ z₀ :=
    hadj_x₀x₁.reachable.trans (hadj_x₁y.reachable.trans hadj_yz₀.reachable)
  have hadj_G'_x₀z₀ : G'.Adj ⟨x₀, hx₀S⟩ ⟨z₀, hz₀S⟩ := by
    simp only [G', sup_adj, hα₀'.involutionGraph_adj]
    exact Or.inl (Subtype.ext ((restrictPairingOnCompl_apply hpres_α₁ _).trans hα₁_x₀))
  let toFun : G'.ConnectedComponent → G.ConnectedComponent :=
    connectedComponentLiftOfAdj (fun u ↦ G.connectedComponentMk u.1) fun u v hadj ↦ by
      apply ConnectedComponent.eq.mpr
      simp only [G', sup_adj, hα₀'.involutionGraph_adj, hτ.involutionGraph_adj] at hadj
      rcases hadj with h | h
      · have hv := congrArg Subtype.val h
        rw [restrictPairingOnCompl_apply hpres_α₁] at hv
        by_cases hu_x₀ : u.1 = x₀
        · rw [hu_x₀] at hv ⊢; rw [← hv, hα₁_x₀]; exact hreach_x₀z₀
        · by_cases hu_z₀ : u.1 = z₀
          · rw [hu_z₀] at hv ⊢; rw [← hv, hα₁_z₀]; exact hreach_x₀z₀.symm
          · have hu_ne : u.1 ≠ x₁ ∧ u.1 ≠ y := by simpa [S, not_or] using u.2
            have hoth : α₁ u.1 = α₀ u.1 :=
              switchPairing_apply_other hα₀ hx₀x₁ hz₀y hu_x₀ hu_ne.1 hu_z₀ hu_ne.2
            apply Adj.reachable
            simp only [G, sup_adj, hα₀.involutionGraph_adj]
            exact Or.inl (hoth.symm.trans hv)
      · have hv := congrArg Subtype.val h
        rw [restrictPairingOnCompl_apply hpres_σ] at hv
        apply Adj.reachable
        simp only [G, sup_adj, hσ.involutionGraph_adj]
        exact Or.inr hv
  let invMap : α → G'.ConnectedComponent := fun w ↦
    if hw : w ∈ S then G'.connectedComponentMk ⟨x₀, hx₀S⟩
    else G'.connectedComponentMk ⟨w, hw⟩
  have hx₁S : x₁ ∈ S := by simp [S]
  have hyS : y ∈ S := by simp [S]
  let invFun : G.ConnectedComponent → G'.ConnectedComponent :=
    connectedComponentLiftOfAdj invMap fun a b hadj ↦ by
      simp only [G, sup_adj, hα₀.involutionGraph_adj, hσ.involutionGraph_adj] at hadj
      rcases hadj with hab | hab
      · rw [← hab]
        by_cases ha1 : a = x₁
        · rw [ha1, hx₀]; simp [invMap, hx₁S, hx₀S]
        · by_cases ha2 : a = x₀
          · rw [ha2, hx₀x₁]; simp [invMap, hx₀S, hx₁S]
          · by_cases ha3 : a = y
            · rw [ha3]
              change invMap y = invMap z₀
              simp only [invMap, hyS, hz₀S, ↓reduceDIte]
              exact ConnectedComponent.eq.mpr hadj_G'_x₀z₀.reachable
            · by_cases ha4 : a = z₀
              · rw [ha4, hz₀y]; simp only [invMap, hz₀S, hyS, ↓reduceDIte]
                exact ConnectedComponent.eq.mpr hadj_G'_x₀z₀.symm.reachable
              · have haS : a ∉ S := by
                  simp [S, Finset.mem_insert, Finset.mem_singleton, ha1, ha3]
                have hbS : α₀ a ∉ S := by
                  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h ↦ ha2 (α₀.injective (h.trans hx₀x₁.symm)),
                    fun h ↦ ha4 (α₀.injective (h.trans hz₀y.symm))⟩
                simp only [invMap, haS, hbS, ↓reduceDIte, ConnectedComponent.eq]
                apply Adj.reachable
                simp only [G', sup_adj, hα₀'.involutionGraph_adj]
                left; apply Subtype.ext
                rw [restrictPairingOnCompl_apply hpres_α₁]
                exact switchPairing_apply_other hα₀ hx₀x₁ hz₀y ha2 ha1 ha4 ha3
      · rw [← hab]
        by_cases haS : a ∈ S
        · have hbS : σ a ∈ S := (hpres_σ a).mpr haS
          simp [invMap, haS, hbS]
        · have hbS : σ a ∉ S := mt (hpres_σ a).mp haS
          simp only [invMap, haS, hbS, ↓reduceDIte, ConnectedComponent.eq]
          apply Adj.reachable
          simp only [G', sup_adj, hτ.involutionGraph_adj]
          right; apply Subtype.ext
          exact restrictPairingOnCompl_apply hpres_σ ⟨a, haS⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun c ↦ by
        induction c using ConnectedComponent.ind with | _ u =>
        simp [toFun, invFun, invMap, u.2]
      right_inv := fun c ↦ by
        induction c using ConnectedComponent.ind with | _ w =>
        by_cases hw : w ∈ S
        · simp only [invFun, toFun, invMap, connectedComponentLiftOfAdj_mk, hw, ↓reduceDIte]
          apply ConnectedComponent.eq.mpr
          rcases Finset.mem_insert.mp hw with rfl | hwy
          · exact hadj_x₀x₁.reachable
          · rw [Finset.mem_singleton.mp hwy]
            exact hadj_x₀x₁.reachable.trans hadj_x₁y.reachable
        · simp [invFun, toFun, invMap, hw] }

/-- Inductive finite-sum formula for component counts over `pairingFinset α`. -/
private lemma sum_card_connectedComponent_involutionGraph_sup :
    ∀ (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α],
      Fintype.card α = 2 * m →
      ∀ {α₀ : Equiv.Perm α}, IsPairing α₀ →
      ∑ σ ∈ pairingFinset α,
          (Fintype.card (involutionGraph α₀ ⊔ involutionGraph σ).ConnectedComponent : ℝ) =
        (#(pairingFinset α) : ℝ) * ∑ k ∈ Finset.range m, (1 : ℝ) / (2 * (k : ℝ) + 1)
  | 0, α, _, _, hcard, α₀, _ => by
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    simp
  | m + 1, α, _, _, hcard, α₀, hα₀ => by
    obtain ⟨x₁⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    set x₀ := α₀ x₁
    have hx₁₀ : x₁ ≠ x₀ := (hα₀.apply_ne x₁).symm
    set P := pairingFinset α
    set A : Finset α := Finset.univ.erase x₁
    have hx₀_mem : x₀ ∈ A := Finset.mem_erase.mpr ⟨hx₁₀.symm, Finset.mem_univ _⟩
    set B : Finset α := A.erase x₀
    have hB_card : #B = 2 * m := by
      rw [Finset.card_erase_of_mem hx₀_mem, Finset.card_erase_of_mem (Finset.mem_univ x₁),
        Finset.card_univ, hcard]
      omega
    set N : ℕ := (2 * m - 1)‼
    set H : ℝ := ∑ k ∈ Finset.range m, (1 : ℝ) / (2 * (k : ℝ) + 1)
    have hmaps : Set.MapsTo (fun σ : Equiv.Perm α ↦ σ x₁) (P : Set (Equiv.Perm α)) (A : Set α) :=
      fun σ hσ ↦ Finset.mem_erase.mpr ⟨(mem_pairingFinset.mp hσ).apply_ne x₁, Finset.mem_univ _⟩
    have hP_card : (#P : ℝ) = (2 * (m : ℝ) + 1) * (N : ℝ) := by
      have hfib : ∀ y ∈ A, #(P.filter fun σ ↦ σ x₁ = y) = N := fun y hy ↦ by
        have hxy : x₁ ≠ y := (Finset.mem_erase.mp hy).1.symm
        rw [card_pairingFinset_filter_apply_eq hxy]
        exact card_pairingFinset (by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, Finset.card_pair hxy]; omega)
      have hA_card : #A = 2 * m + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hcard]; omega
      have h1 : #P = (2 * m + 1) * N := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
          Finset.sum_const, smul_eq_mul, hA_card]
      rw [h1]; push_cast; ring
    let compCard : Equiv.Perm α → ℝ := fun σ ↦
      (Fintype.card (involutionGraph α₀ ⊔ involutionGraph σ).ConnectedComponent : ℝ)
    -- Case 1: Fiber `y = x₀`
    have hcase1 : ∑ σ ∈ P.filter (fun σ ↦ σ x₁ = x₀), compCard σ = (N : ℝ) * (1 + H) := by
      have hcompl₀ : Fintype.card {z : α // z ∉ ({x₁, x₀} : Finset α)} = 2 * m := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, Finset.card_pair hx₁₀]
        omega
      have hcard_sub₀ : #(pairingFinset {z : α // z ∉ ({x₁, x₀} : Finset α)}) = N :=
        card_pairingFinset hcompl₀
      set α₀' := restrictPairingOnCompl ({x₁, x₀} : Finset α) α₀
      have hα₀' : IsPairing α₀' := isPairing_restrictPairingOnCompl_pair hα₀ hx₁₀ rfl
      have hfib_eq : ∀ σ ∈ P.filter (fun σ ↦ σ x₁ = x₀),
          compCard σ =
            (Fintype.card
              (involutionGraph α₀' ⊔
                involutionGraph (restrictPairingOnCompl ({x₁, x₀} : Finset α) σ)
                ).ConnectedComponent : ℝ) + 1 := by
        intro σ hσ
        rcases Finset.mem_filter.mp hσ with ⟨hσP, hσx₁⟩
        have heq := Fintype.card_congr
          (connectedComponentEquivIsolated hα₀ (mem_pairingFinset.mp hσP) rfl hσx₁)
        rw [Fintype.card_sum, Fintype.card_unit] at heq
        dsimp only [compCard]
        exact_mod_cast heq.symm
      rw [Finset.sum_congr rfl hfib_eq, sum_pairingFinset_filter_apply_eq hx₁₀]
      simp only [restrictPairingOnCompl_extendPairing, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      have hih := sum_card_connectedComponent_involutionGraph_sup m hcompl₀ hα₀'
      rw [hih, hcard_sub₀]; ring
    -- Case 2: Fibers `y ∈ B = (univ.erase x₁).erase x₀`
    have hcase2 : ∀ y ∈ B, ∑ σ ∈ P.filter (fun σ ↦ σ x₁ = y), compCard σ = (N : ℝ) * H := by
      intro y hy
      have hyx₀ : y ≠ x₀ := (Finset.mem_erase.mp hy).1
      have hx₁y : x₁ ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1.symm
      have hcomply : Fintype.card {z : α // z ∉ ({x₁, y} : Finset α)} = 2 * m := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, Finset.card_pair hx₁y]
        omega
      have hcard_suby : #(pairingFinset {z : α // z ∉ ({x₁, y} : Finset α)}) = N :=
        card_pairingFinset hcomply
      set z₀ := α₀ y
      have hyz₀ : y ≠ z₀ := (hα₀.apply_ne y).symm
      set α₁ := switchPairing α₀ x₁ z₀
      have hα₁ : IsPairing α₁ := isPairing_switchPairing hα₀ x₁ z₀
      have hα₁_x₁ : α₁ x₁ = y :=
        switchPairing_apply_thd (hα₀.apply_eq_iff.mp rfl) hx₁y.symm hyz₀
      set α₀' := restrictPairingOnCompl ({x₁, y} : Finset α) α₁
      have hα₀' : IsPairing α₀' := isPairing_restrictPairingOnCompl_pair hα₁ hx₁y hα₁_x₁
      have hfib_eq : ∀ σ ∈ P.filter (fun σ ↦ σ x₁ = y),
          compCard σ =
            (Fintype.card
              (involutionGraph α₀' ⊔
                involutionGraph (restrictPairingOnCompl ({x₁, y} : Finset α) σ)
                ).ConnectedComponent : ℝ) := by
        intro σ hσ
        rcases Finset.mem_filter.mp hσ with ⟨hσP, hσx₁⟩
        have heq := Fintype.card_congr
          (connectedComponentEquivContract hα₀ (mem_pairingFinset.mp hσP) rfl hσx₁ hx₁y hyx₀)
        dsimp only [compCard]
        exact_mod_cast heq.symm
      rw [Finset.sum_congr rfl hfib_eq, sum_pairingFinset_filter_apply_eq hx₁y]
      simp only [restrictPairingOnCompl_extendPairing]
      have hih := sum_card_connectedComponent_involutionGraph_sup m hcomply hα₀'
      rwa [hcard_suby] at hih
    -- Combine all `2 * m + 1` fibers
    rw [← Finset.sum_fiberwise_of_maps_to hmaps compCard,
      ← Finset.add_sum_erase _ _ hx₀_mem, hcase1, Finset.sum_congr rfl hcase2,
      Finset.sum_const, nsmul_eq_mul, hB_card, Nat.cast_mul, Nat.cast_ofNat,
      Finset.sum_range_succ, hP_card]
    have hpos_odd : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos_odd]; ring

/-- **Exact harmonic expectation for alternating pairing components**: on any finite type `α` with
`Fintype.card α = 2 * m` and any fixed pairing `α₀`, the expected number of connected components of
`involutionGraph α₀ ⊔ involutionGraph σ` under `uniformPairingMeasure α` equals
`∑ k ∈ Finset.range m, 1 / (2 * k + 1)`. -/
theorem integral_card_connectedComponent_involutionGraph_sup
    (α : Type*) [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    {m : ℕ} (hcard : Fintype.card α = 2 * m) {α₀ : Equiv.Perm α} (hα₀ : IsPairing α₀) :
    ∫ σ, (Fintype.card (involutionGraph α₀ ⊔ involutionGraph σ).ConnectedComponent : ℝ)
        ∂uniformPairingMeasure α =
      ∑ k ∈ Finset.range m, (1 : ℝ) / (2 * (k : ℝ) + 1) := by
  have hP_pos : (0 : ℝ) < #(pairingFinset α) := by
    rw [card_pairingFinset hcard]
    exact Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  rw [uniformPairingMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul,
    sum_card_connectedComponent_involutionGraph_sup m hcard hα₀,
    inv_mul_cancel_left₀ hP_pos.ne']

private def stubFlipPairing (V : Type*) : Equiv.Perm (HalfEdge (fun _ : V ↦ 2)) where
  toFun x := ⟨x.1, if x.2 = 0 then 1 else 0⟩
  invFun x := ⟨x.1, if x.2 = 0 then 1 else 0⟩
  left_inv x := by rcases x with ⟨v, i⟩; fin_cases i <;> simp
  right_inv x := by rcases x with ⟨v, i⟩; fin_cases i <;> simp

private lemma isPairing_stubFlipPairing (V : Type*) : IsPairing (stubFlipPairing V) := by
  rw [isPairing_iff]
  refine ⟨fun x ↦ (stubFlipPairing V).left_inv x, fun ⟨v, i⟩ h ↦ ?_⟩
  have hi := eq_of_heq (Sigma.ext_iff.mp h).2
  fin_cases i <;> simp [stubFlipPairing] at hi

/-- Connected-component equivalence between
`involutionGraph (stubFlipPairing V) ⊔ involutionGraph σ` on `HalfEdge (fun _ : V ↦ 2)` and
`pairingToSimpleGraph σ` on `V` for every pairing `σ`. -/
private noncomputable def connectedComponentEquivPairingToSimpleGraphTwo {V : Type*}
    {σ : Equiv.Perm (HalfEdge (fun _ : V ↦ 2))} (hσ : IsPairing σ) :
    (involutionGraph (stubFlipPairing V) ⊔ involutionGraph σ).ConnectedComponent ≃
      (pairingToSimpleGraph σ).ConnectedComponent := by
  have hα₀ : IsPairing (stubFlipPairing V) := isPairing_stubFlipPairing V
  set H := involutionGraph (stubFlipPairing V) ⊔ involutionGraph σ
  set G := pairingToSimpleGraph σ
  have hstub_eq : ∀ (v : V) (i : Fin 2),
      H.connectedComponentMk ⟨v, i⟩ = H.connectedComponentMk ⟨v, 0⟩ := by
    intro v i
    fin_cases i
    · rfl
    · apply ConnectedComponent.eq.mpr
      apply Adj.reachable
      simp only [H, sup_adj, hα₀.involutionGraph_adj]
      exact Or.inl rfl
  let toFun : H.ConnectedComponent → G.ConnectedComponent :=
    connectedComponentLiftOfAdj (fun x ↦ G.connectedComponentMk x.1) fun x y hadj ↦ by
      apply ConnectedComponent.eq.mpr
      simp only [H, sup_adj, hα₀.involutionGraph_adj, hσ.involutionGraph_adj] at hadj
      rcases hadj with rfl | rfl
      · exact Reachable.rfl
      · by_cases hxy : x.1 = (σ x).1
        · rw [hxy]
        · apply Adj.reachable
          rw [hσ.pairingToSimpleGraph_adj]
          exact ⟨hxy, x.2, rfl⟩
  let invFun : G.ConnectedComponent → H.ConnectedComponent :=
    connectedComponentLiftOfAdj (fun v ↦ H.connectedComponentMk ⟨v, 0⟩) fun u v hadj ↦ by
      obtain ⟨_, i, hi⟩ := hσ.pairingToSimpleGraph_adj.mp hadj
      let j : Fin 2 := (σ ⟨u, i⟩).2
      have hpair : σ ⟨u, i⟩ = ⟨v, j⟩ := Sigma.ext hi HEq.rfl
      have hadj_H : H.Adj ⟨u, i⟩ ⟨v, j⟩ := by
        simp only [H, sup_adj, hσ.involutionGraph_adj]
        exact Or.inr hpair
      rw [← hstub_eq u i, ← hstub_eq v j]
      exact ConnectedComponent.eq.mpr hadj_H.reachable
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun c ↦ by
        induction c using ConnectedComponent.ind with | _ x =>
        rcases x with ⟨v, i⟩
        simp [toFun, invFun, hstub_eq v i]
      right_inv := fun c ↦ by
        induction c using ConnectedComponent.ind with | _ v =>
        simp [toFun, invFun] }

/-- **Exact harmonic expectation for connected components of the `2`-regular configuration model**:
for any finite vertex type `V`, the expected number of connected components of
`pairingToSimpleGraph σ` under `configPairingMeasure (fun _ : V ↦ 2)` equals
`∑ k ∈ Finset.range (Fintype.card V), 1 / (2 * k + 1)`. -/
theorem integral_card_connectedComponent_pairingToSimpleGraph_two
    (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm (HalfEdge (fun _ : V ↦ 2)))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge (fun _ : V ↦ 2)))] :
    ∫ σ, (Fintype.card (pairingToSimpleGraph σ).ConnectedComponent : ℝ)
        ∂configPairingMeasure (fun _ : V ↦ 2) =
      ∑ k ∈ Finset.range (Fintype.card V), (1 : ℝ) / (2 * (k : ℝ) + 1) := by
  have hcard : Fintype.card (HalfEdge (fun _ : V ↦ 2)) = 2 * Fintype.card V := by
    rw [card_halfEdge]
    simp [mul_comm]
  rw [configPairingMeasure_eq_uniformPairingMeasure,
    ← integral_card_connectedComponent_involutionGraph_sup (HalfEdge (fun _ : V ↦ 2)) hcard
      (isPairing_stubFlipPairing V),
    uniformPairingMeasure_def, Finset.integral_uniformOn_finset, Finset.integral_uniformOn_finset]
  congr 1
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have heq := Fintype.card_congr
    (connectedComponentEquivPairingToSimpleGraphTwo (mem_pairingFinset.mp hσ))
  exact_mod_cast heq.symm

/-- **Logarithmic upper bound on the odd harmonic sum**: for every `1 ≤ m`,
`∑ k ∈ Finset.range m, 1 / (2 * k + 1) ≤ 1 + Real.log m`. -/
theorem sum_inv_two_mul_add_one_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range m, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ 1 + Real.log (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne',
      show (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) by field_simp; ring] at hlog
    have hstep : (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have h1 : (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one hk1_pos (by linarith)
      linarith
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith

/-- Whenever every vertex has prescribed degree at most `1`, every pairing on `HalfEdge d` is
automatically a simple pairing (free of self-loops and parallel edges). -/
theorem IsPairing.isSimplePairing_of_le_one {V : Type*} {d : V → ℕ}
    {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) (hd : ∀ v : V, d v ≤ 1) :
    IsSimplePairing σ := by
  have hsub : ∀ x y : HalfEdge d, x.1 = y.1 → x = y := by
    intro ⟨u, i⟩ ⟨v, j⟩ huv
    dsimp only at huv
    subst huv
    have hi : i.1 < 1 := lt_of_lt_of_le i.isLt (hd u)
    have hj : j.1 < 1 := lt_of_lt_of_le j.isLt (hd u)
    have hij : i = j := Fin.ext (by omega)
    subst hij
    rfl
  rw [isSimplePairing_iff]
  exact ⟨hσ, fun x hx ↦ hσ.apply_ne x (hsub (σ x) x hx), fun x y hx _ ↦ hsub x y hx⟩

/-- On a finite vertex type `V`, `involutionGraph` restricts to a bijection from pairings on `V`
onto `1`-regular simple graphs `prescribedDegreeSet (fun _ : V ↦ 1)`. -/
theorem bijOn_involutionGraph_isPairing {V : Type*} [Finite V] :
    Set.BijOn involutionGraph
      {σ : Equiv.Perm V | IsPairing σ}
      (prescribedDegreeSet (fun _ : V ↦ 1)) := by
  classical
  have := Fintype.ofFinite V
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    exact mem_prescribedDegreeSet_iff_degree.mpr (hσ.degree_involutionGraph)
  · intro σ₁ hσ₁ σ₂ hσ₂ hEq
    ext v
    have hadj : (involutionGraph σ₁).Adj v (σ₁ v) := hσ₁.involutionGraph_adj.mpr rfl
    rw [hEq, hσ₂.involutionGraph_adj] at hadj
    exact hadj.symm
  · intro G hG
    have hdeg : ∀ v : V, G.degree v = 1 := mem_prescribedDegreeSet_iff_degree.mp hG
    have hex : ∀ v : V, ∃ u : V, G.neighborFinset v = {u} := fun v ↦
      Finset.card_eq_one.mp (by rw [card_neighborFinset_eq_degree, hdeg v])
    choose f hf using hex
    have hadj_f : ∀ v u : V, G.Adj v u ↔ f v = u := fun v u ↦ by
      rw [← mem_neighborFinset, hf v, Finset.mem_singleton, eq_comm]
    have hinv_f : ∀ v : V, f (f v) = v := fun v ↦
      (hadj_f (f v) v).mp (((hadj_f v (f v)).mpr rfl).symm)
    let σ : Equiv.Perm V := ⟨f, f, hinv_f, hinv_f⟩
    have hσ : IsPairing σ :=
      isPairing_iff.mpr ⟨hinv_f, fun v hv ↦ G.loopless.irrefl v ((hadj_f v v).mpr hv)⟩
    refine ⟨σ, hσ, ?_⟩
    ext u v
    exact (hσ.involutionGraph_adj).trans (hadj_f u v).symm

/-- Pushing forward `uniformPairingMeasure V` along `involutionGraph` yields the uniform `1`-regular
simple graph measure `uniformPrescribedDegreeMeasure (fun _ : V ↦ 1)`. -/
theorem map_involutionGraph_uniformPairingMeasure_eq
    (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)] :
    (uniformPairingMeasure V).map involutionGraph =
      uniformPrescribedDegreeMeasure (fun _ : V ↦ 1) := by
  have hset : (pairingFinset V : Set (Equiv.Perm V)) = {σ : Equiv.Perm V | IsPairing σ} := by
    ext σ; simp
  rw [uniformPairingMeasure_def, hset, uniformPrescribedDegreeMeasure_def]
  exact bijOn_involutionGraph_isPairing.map_uniformOn

end InvolutionGraphAndComponents

/-! ### 4. Regular-degree simplicity parameter and non-asymptotic lower bound -/

section RegularSimplicity

/-- For the constant degree sequence `fun _ : V ↦ d` on a nonempty finite vertex type `V` with
`1 ≤ d`, the McKay–Wormald parameter `configLambda` equals `(d - 1) / 2`. -/
theorem configLambda_const {V : Type*} [Fintype V] [Nonempty V] {d : ℕ} (hd : 1 ≤ d) :
    configLambda (fun _ : V ↦ d) = ((d : ℝ) - 1) / 2 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [configLambda_def, degFactorialTwo_def]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_mul, Nat.cast_sub hd,
    Nat.cast_one]
  field_simp [hn, hd0]

/-- **Non-asymptotic simplicity lower bound for the `d`-regular configuration model**: on any finite
vertex type `V` and any `d : ℕ` with `Even (Fintype.card V * d)` and
`10000 * d ^ 3 ≤ Fintype.card V`,
`Real.exp (-d ^ 2 / 4) ≤ (configPairingMeasure (fun _ : V ↦ d)).real {σ | IsSimplePairing σ}`. -/
theorem configPairingMeasure_real_isSimplePairing_const_ge
    (V : Type*) [Fintype V] [DecidableEq V] {d : ℕ}
    [MeasurableSpace (Equiv.Perm (HalfEdge (fun _ : V ↦ d)))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge (fun _ : V ↦ d)))]
    (heven : Even (Fintype.card V * d))
    (hL : 10000 * d ^ 3 ≤ Fintype.card V) :
    Real.exp (-(d : ℝ) ^ 2 / 4) ≤
      (configPairingMeasure (fun _ : V ↦ d)).real {σ | IsSimplePairing σ} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hsup0 : Finset.univ.sup (fun _ : V ↦ 0) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)
    rw [configPairingMeasure_real_isSimplePairing_of_sup_eq_zero hsup0]
    norm_num
  · have hd1 : 1 ≤ d := hd_pos
    have hcard_pos : 0 < Fintype.card V := by
      have : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd_pos
      omega
    have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
    have hsup : Finset.univ.sup (fun _ : V ↦ d) = d :=
      Finset.sup_const Finset.univ_nonempty d
    have hsum : ∑ _v : V, d = Fintype.card V * d := by simp
    have heven_sum : Even (∑ _v : V, d) := hsum ▸ heven
    have hL4 : 10000 * (Finset.univ.sup (fun _ : V ↦ d)) ^ 4 ≤ ∑ _v : V, d := by
      rw [hsup, hsum, show 10000 * d ^ 4 = (10000 * d ^ 3) * d by ring]
      exact Nat.mul_le_mul_right d hL
    have hlo := (configPairingMeasure_real_isSimplePairing_bounds (fun _ : V ↦ d) heven_sum hL4).1
    refine (Real.exp_le_exp.mpr ?_).trans hlo
    rw [configLambda_const hd1, hsup, hsum, Nat.cast_mul]
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hnR : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hcard_pos
    have hLR : 10000 * (d : ℝ) ^ 3 ≤ Fintype.card V := by exact_mod_cast hL
    have herr : 1200 * (d : ℝ) ^ 4 / ((Fintype.card V : ℝ) * (d : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (mul_pos hnR hdR)]
      nlinarith
    linarith [show -(((d : ℝ) - 1) / 2) - (((d : ℝ) - 1) / 2) ^ 2 = -(d : ℝ) ^ 2 / 4 + 1 / 4 by
      ring]

end RegularSimplicity

/-! ### 5. Non-vacuity witnesses on `[Nontrivial]` carriers -/

section NonVacuity

/-- Explicit `[Nontrivial]` witness on `Fin 4` exhibiting two distinct pairings that are 2-switch
adjacent, together with irreflexivity `¬ AreSwitchAdjacent σ₀ σ₀`. -/
theorem exists_nontrivial_areSwitchAdjacent_witness :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α)
      (σ₀ σ₁ : Equiv.Perm α),
      IsPairing σ₀ ∧ IsPairing σ₁ ∧ σ₀ ≠ σ₁ ∧
      AreSwitchAdjacent σ₀ σ₁ ∧ ¬ AreSwitchAdjacent σ₀ σ₀ := by
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hσ₀ : IsPairing σ₀ := by decide
  let σ₁ : Equiv.Perm (Fin 4) := switchPairing σ₀ 1 2
  have hadj : AreSwitchAdjacent σ₀ σ₁ :=
    hσ₀.areSwitchAdjacent_switchPairing (u₁ := 0) (u₂ := 1) (v₁ := 2) (v₂ := 3)
      (by decide) (by decide) (by decide) (by decide)
  have hne : σ₀ ≠ σ₁ := fun h ↦ by
    have h0 : σ₀ 0 = σ₁ 0 := congrArg (fun τ : Equiv.Perm (Fin 4) ↦ τ 0) h
    revert h0; decide
  exact ⟨Fin 4, inferInstance, inferInstance, inferInstance, σ₀, σ₁,
    hσ₀, hadj.isPairing_right hσ₀, hne, hadj, hσ₀.not_areSwitchAdjacent_self⟩

/-- Explicit `[Nontrivial]` witness on `Fin 4` simultaneously verifying:
1. the exact harmonic expectation `4 / 3` for
   `Fintype.card (involutionGraph α₀ ⊔ involutionGraph σ).ConnectedComponent` under
   `uniformPairingMeasure (Fin 4)`, and
2. strictly positive tail probability bounded above by Wormald's switching concentration inequality
   for the `1`-switch-Lipschitz edge indicator `X σ = if σ 0 = 1 then 1 else 0` at `t = 1 / 2`. -/
theorem exists_nontrivial_concentration_and_harmonic_witness :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α)
      (_ : MeasurableSpace (Equiv.Perm α)) (_ : MeasurableSingletonClass (Equiv.Perm α))
      (α₀ : Equiv.Perm α) (X : Equiv.Perm α → ℝ),
      IsPairing α₀ ∧
      ∫ σ, (Fintype.card (involutionGraph α₀ ⊔ involutionGraph σ).ConnectedComponent : ℝ)
        ∂uniformPairingMeasure α = 4 / 3 ∧
      (∀ σ σ', IsPairing σ → IsPairing σ' → AreSwitchAdjacent σ σ' → |X σ - X σ'| ≤ 1) ∧
      0 < (uniformPairingMeasure α).real
        {σ | 1 / 2 ≤ |X σ - ∫ τ, X τ ∂uniformPairingMeasure α|} ∧
      (uniformPairingMeasure α).real
        {σ | 1 / 2 ≤ |X σ - ∫ τ, X τ ∂uniformPairingMeasure α|} ≤
        2 * Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * (Fintype.card α : ℝ) * 1 ^ 2)) := by
  let α := Fin 4
  let _ : MeasurableSpace (Equiv.Perm α) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm α) := ⟨fun _ ↦ trivial⟩
  let α₀ : Equiv.Perm α := Equiv.swap 0 1 * Equiv.swap 2 3
  have hα₀ : IsPairing α₀ := by decide
  have hcard : Fintype.card α = 2 * 2 := by decide
  have hharm : ∫ σ, (Fintype.card (involutionGraph α₀ ⊔ involutionGraph σ).ConnectedComponent : ℝ)
      ∂uniformPairingMeasure α = 4 / 3 := by
    rw [integral_card_connectedComponent_involutionGraph_sup α hcard hα₀]
    norm_num [Finset.sum_range_succ]
  let X : Equiv.Perm α → ℝ := fun σ ↦ if σ 0 = 1 then 1 else 0
  have hLip : ∀ σ σ', IsPairing σ → IsPairing σ' → AreSwitchAdjacent σ σ' → |X σ - X σ'| ≤ 1 := by
    intro σ σ' _ _ _
    dsimp only [X]
    split_ifs <;> norm_num
  have hconc := uniformPairingMeasure_real_abs_sub_integral_ge_le α (X := X)
    (c := 1) (t := 1 / 2) zero_lt_one (by norm_num) hLip
  have hintX : ∫ τ, X τ ∂uniformPairingMeasure α = 1 / 3 := by
    have hind : X = Set.indicator {σ : Equiv.Perm α | σ 0 = 1} 1 := by
      funext σ; by_cases h : σ 0 = 1 <;> simp [X, h]
    rw [hind, integral_indicator_one (Set.toFinite _).measurableSet,
      uniformPairingMeasure_real_pair (by decide : (0 : α) ≠ 1) ⟨2, rfl⟩]
    simp [α]
    norm_num
  have hXα₀ : X α₀ = 1 := ite_eq_left (by decide : α₀ 0 = 1)
  have hpos : 0 < (uniformPairingMeasure α).real
      {σ | 1 / 2 ≤ |X σ - ∫ τ, X τ ∂uniformPairingMeasure α|} := by
    have hmem : α₀ ∈ {σ : Equiv.Perm α |
        1 / 2 ≤ |X σ - ∫ τ, X τ ∂uniformPairingMeasure α|} := by
      simp only [Set.mem_ofPred_eq, hintX, hXα₀]
      norm_num
    have hsing : (0 : ℝ) < (uniformPairingMeasure α).real {α₀} := by
      rw [measureReal_def, uniformPairingMeasure_singleton, ite_eq_left hα₀,
        card_pairingFinset hcard]
      norm_num [Nat.doubleFactorial]
    exact hsing.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hmem)
      (by simp [uniformPairingMeasure_def]))
  exact ⟨α, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    α₀, X, hα₀, hharm, hLip, hpos, hconc⟩

end NonVacuity

end SimpleGraph
