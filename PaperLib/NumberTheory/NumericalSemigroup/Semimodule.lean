module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Semimodules of Numerical Semigroups, Colength Trees, Syzygies, and Truncation Bounds

This module develops the theory of `Γ`-semimodules (ideals) `Δ ⊆ Γ` of an additive submonoid
`Γ : AddSubmonoid ℕ`, building directly on `TauCeti.NumberTheory.NumericalSemigroup.Basic`:

1. **Semimodules**: `AddSubmonoid.IsSemimodule`, bundled `AddSubmonoid.Semimodule Γ` with
   `SetLike`, `PartialOrder`, `Semimodule.top Γ`, `Semimodule.maxIdeal Γ`, and `Semimodule.bot Γ`.
2. **Minimal module generators**: `AddSubmonoid.minimalModuleGenerators`, unique minimal
   generation, residue injectivity modulo `Γ.numericalMultiplicity`, finiteness, and the bound
   `|𝒢_Γ(Δ)| ≤ m(Γ)`.
3. **Colength strata, Frobenius insertion, generator erasure, and the colength tree**:
   `AddSubmonoid.moduleColength`, `AddSubmonoid.colengthSemimodules`,
   `AddSubmonoid.moduleFrobenius`, `AddSubmonoid.insertModuleFrobenius`,
   `AddSubmonoid.eraseModuleMinGen`, colength shift lemmas, inverse parent-child identities,
   finiteness of every colength stratum, iteration to `Semimodule.maxIdeal Γ`, and the rooted
   tree property `SimpleGraph.IsTree (semimoduleTreeGraph Γ)` up to `Γ.numericalConductor`.
4. **Module syzygies and effective truncation bound**: `AddSubmonoid.moduleSyzygy`,
   `AddSubmonoid.effectiveTruncBound`, diameter bound `γ_max - γ_min ≤ c(Γ) - 1`, Frobenius
   colength bound `F_Γ(Δ) ≤ (ℓ - 1) m(Γ) + (c(Γ) - 1)`, and the effective generator bound
   `γ ≤ (c(Γ) - 1)(m(Γ) + 2)` for all `1 ≤ ℓ ≤ c(Γ)`.

## Main declarations

- `AddSubmonoid.IsSemimodule`, `AddSubmonoid.isSemimodule_iff`, `AddSubmonoid.Semimodule`,
  `AddSubmonoid.Semimodule.top`, `AddSubmonoid.Semimodule.maxIdeal`,
  `AddSubmonoid.Semimodule.bot`: `Γ`-semimodules and canonical ideals.
- `AddSubmonoid.minimalModuleGenerators`, `AddSubmonoid.mem_minimalModuleGenerators_iff`,
  `AddSubmonoid.exists_minimalModuleGenerators_add_mem`,
  `AddSubmonoid.minimalModuleGenerators_unique`,
  `AddSubmonoid.injOn_mod_numericalMultiplicity_minimalModuleGenerators`,
  `AddSubmonoid.finite_minimalModuleGenerators`,
  `AddSubmonoid.ncard_minimalModuleGenerators_le_numericalMultiplicity`: minimal module generators
  and the multiplicity bound.
- `AddSubmonoid.moduleColength`, `AddSubmonoid.colengthSemimodules`,
  `AddSubmonoid.moduleFrobenius`, `AddSubmonoid.insertModuleFrobenius`,
  `AddSubmonoid.eraseModuleMinGen`, `AddSubmonoid.mem_colengthSemimodules_eraseModuleMinGen`,
  `AddSubmonoid.mem_colengthSemimodules_insertModuleFrobenius`,
  `AddSubmonoid.moduleFrobenius_mem_minimalModuleGenerators_insertModuleFrobenius`,
  `AddSubmonoid.eraseModuleMinGen_insertModuleFrobenius`,
  `AddSubmonoid.exists_eraseModuleMinGen_eq`, `AddSubmonoid.colengthSemimodules_zero`,
  `AddSubmonoid.colengthSemimodules_one`, `AddSubmonoid.finite_colengthSemimodules`,
  `AddSubmonoid.iterate_insertModuleFrobenius_eq_maxIdeal`, `AddSubmonoid.semimoduleTreeGraph`,
  `AddSubmonoid.isTree_semimoduleTreeGraph`: colength stratification and tree structure.
- `AddSubmonoid.moduleSyzygy`, `AddSubmonoid.effectiveTruncBound`,
  `AddSubmonoid.minimalModuleGenerators_sub_le`, `AddSubmonoid.moduleFrobenius_le_effective`,
  `AddSubmonoid.minimalModuleGenerators_le_effectiveTruncBound`: syzygy module and effective
  generator truncation bound.
-/

@[expose] public section

namespace AddSubmonoid

private lemma ncard_Iio_nat (n : ℕ) : (Set.Iio n).ncard = n := by
  have hcoe : (Finset.range n : Set ℕ) = Set.Iio n := Finset.coe_range n
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]

private lemma ncard_Iic_nat (n : ℕ) : (Set.Iic n).ncard = n + 1 := by
  have hcoe : (Finset.range (n + 1) : Set ℕ) = Set.Iic n := by
    ext x
    simp
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]

private lemma numericalConductor_pos {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : 0 < S.numericalConductor :=
  Nat.pos_of_ne_zero ((numericalConductor_eq_zero_iff hS).not.mpr hne)

section SemimoduleDefinitions

/-- A subset `Δ ⊆ Γ` is a `Γ`-semimodule (ideal of `Γ`) if `Δ ⊆ Γ` and `d + g ∈ Δ` whenever
`d ∈ Δ` and `g ∈ Γ`. -/
def IsSemimodule (Γ : AddSubmonoid ℕ) (Δ : Set ℕ) : Prop :=
  Δ ⊆ (Γ : Set ℕ) ∧ ∀ d ∈ Δ, ∀ g ∈ Γ, d + g ∈ Δ

/-- Definitional unfolding of `AddSubmonoid.IsSemimodule`. -/
theorem isSemimodule_def (Γ : AddSubmonoid ℕ) (Δ : Set ℕ) :
    Γ.IsSemimodule Δ ↔ Δ ⊆ (Γ : Set ℕ) ∧ ∀ d ∈ Δ, ∀ g ∈ Γ, d + g ∈ Δ :=
  Iff.rfl

/-- Membership characterization of `AddSubmonoid.IsSemimodule`. -/
@[grind =]
theorem isSemimodule_iff {Γ : AddSubmonoid ℕ} {Δ : Set ℕ} :
    Γ.IsSemimodule Δ ↔ Δ ⊆ (Γ : Set ℕ) ∧ ∀ d ∈ Δ, ∀ g ∈ Γ, d + g ∈ Δ :=
  Iff.rfl

/-- Every `Γ : AddSubmonoid ℕ` is a `Γ`-semimodule over itself. -/
theorem isSemimodule_self (Γ : AddSubmonoid ℕ) : Γ.IsSemimodule (Γ : Set ℕ) :=
  ⟨Set.Subset.rfl, fun _ hd _ hg ↦ Γ.add_mem hd hg⟩

/-- The positive elements `(Γ : Set ℕ) \ {0}` form a `Γ`-semimodule. -/
theorem isSemimodule_diff_zero (Γ : AddSubmonoid ℕ) : Γ.IsSemimodule ((Γ : Set ℕ) \ {0}) :=
  ⟨Set.sdiff_subset, fun d hd g hg ↦
    ⟨Γ.add_mem hd.1 hg, fun h0 ↦ by
      simp only [Set.mem_singleton_iff, Nat.add_eq_zero_iff] at h0
      exact hd.2 (by simp [h0.1])⟩⟩

/-- A bundled `Γ`-semimodule (ideal) inside an additive submonoid `Γ : AddSubmonoid ℕ`. -/
@[ext]
structure Semimodule (Γ : AddSubmonoid ℕ) where
  /-- The underlying set of natural numbers of the `Γ`-semimodule. -/
  carrier : Set ℕ
  /-- Every element of the `Γ`-semimodule belongs to `Γ`. -/
  subset_semigroup' : carrier ⊆ (Γ : Set ℕ)
  /-- Closure under translation by elements of `Γ`. -/
  add_mem' : ∀ {d g : ℕ}, d ∈ carrier → g ∈ Γ → d + g ∈ carrier

instance (Γ : AddSubmonoid ℕ) : SetLike (Semimodule Γ) ℕ where
  coe := Semimodule.carrier
  coe_injective p q h := by
    cases p
    cases q
    congr

namespace Semimodule

variable {Γ : AddSubmonoid ℕ}

/-- The carrier of a bundled `Semimodule Γ` satisfies `Γ.IsSemimodule`. -/
theorem isSemimodule (Δ : Semimodule Γ) : Γ.IsSemimodule (Δ : Set ℕ) :=
  ⟨Δ.subset_semigroup', fun _ hd _ hg ↦ Δ.add_mem' hd hg⟩

/-- Every element of a `Semimodule Γ` lies in `Γ`. -/
theorem subset_semigroup (Δ : Semimodule Γ) : (Δ : Set ℕ) ⊆ (Γ : Set ℕ) :=
  Δ.subset_semigroup'

/-- Adding an element of `Γ` preserves membership in `Δ : Semimodule Γ`. -/
theorem add_mem (Δ : Semimodule Γ) {d g : ℕ} (hd : d ∈ Δ) (hg : g ∈ Γ) : d + g ∈ Δ :=
  Δ.add_mem' hd hg

/-- The unit `Γ`-semimodule with carrier `Γ`. -/
def top (Γ : AddSubmonoid ℕ) : Semimodule Γ where
  carrier := (Γ : Set ℕ)
  subset_semigroup' := Set.Subset.rfl
  add_mem' hd hg := Γ.add_mem hd hg

/-- The underlying set of `Semimodule.top Γ` is `(Γ : Set ℕ)`. -/
@[simp, grind =]
theorem coe_top (Γ : AddSubmonoid ℕ) : (Semimodule.top Γ : Set ℕ) = (Γ : Set ℕ) :=
  rfl

/-- An element belongs to `Semimodule.top Γ` if and only if it belongs to `Γ`. -/
@[simp, grind =]
theorem mem_top {Γ : AddSubmonoid ℕ} {n : ℕ} : n ∈ Semimodule.top Γ ↔ n ∈ Γ :=
  Iff.rfl

/-- The maximal ideal `(Γ : Set ℕ) \ {0}` of `Γ` as a `Semimodule Γ`. -/
def maxIdeal (Γ : AddSubmonoid ℕ) : Semimodule Γ where
  carrier := (Γ : Set ℕ) \ {0}
  subset_semigroup' := Set.sdiff_subset
  add_mem' hd hg := ⟨Γ.add_mem hd.1 hg, fun h0 ↦ by
    simp only [Set.mem_singleton_iff, Nat.add_eq_zero_iff] at h0
    exact hd.2 (by simp [h0.1])⟩

/-- The underlying set of `Semimodule.maxIdeal Γ` is `(Γ : Set ℕ) \ {0}`. -/
@[simp, grind =]
theorem coe_maxIdeal (Γ : AddSubmonoid ℕ) :
    (Semimodule.maxIdeal Γ : Set ℕ) = (Γ : Set ℕ) \ {0} :=
  rfl

/-- An element belongs to `Semimodule.maxIdeal Γ` if and only if it is a positive member of `Γ`. -/
@[simp, grind =]
theorem mem_maxIdeal_iff {Γ : AddSubmonoid ℕ} {n : ℕ} :
    n ∈ Semimodule.maxIdeal Γ ↔ n ∈ Γ ∧ n ≠ 0 :=
  Iff.rfl

/-- The empty `Γ`-semimodule with carrier `∅`. -/
def bot (Γ : AddSubmonoid ℕ) : Semimodule Γ where
  carrier := ∅
  subset_semigroup' := Set.empty_subset _
  add_mem' hd := False.elim hd

/-- The underlying set of `Semimodule.bot Γ` is `∅`. -/
@[simp, grind =]
theorem coe_bot (Γ : AddSubmonoid ℕ) : (Semimodule.bot Γ : Set ℕ) = ∅ :=
  rfl

/-- No natural number belongs to `Semimodule.bot Γ`. -/
@[simp]
theorem notMem_bot {Γ : AddSubmonoid ℕ} {n : ℕ} : n ∉ Semimodule.bot Γ :=
  id

end Semimodule

end SemimoduleDefinitions

section MinimalModuleGenerators

variable {Γ : AddSubmonoid ℕ}

/-- The minimal module generating set `𝒢_Γ(Δ)` of `Δ : Semimodule Γ`, consisting of all
`x ∈ Δ` that cannot be written as `y + g` with `y ∈ Δ`, `g ∈ Γ`, and `0 < g`. -/
def minimalModuleGenerators (Δ : Semimodule Γ) : Set ℕ :=
  {x ∈ (Δ : Set ℕ) | ∀ y ∈ Δ, ∀ g ∈ Γ, 0 < g → y + g ≠ x}

/-- Definitional unfolding of `AddSubmonoid.minimalModuleGenerators`. -/
theorem minimalModuleGenerators_def (Δ : Semimodule Γ) :
    minimalModuleGenerators Δ = {x ∈ (Δ : Set ℕ) | ∀ y ∈ Δ, ∀ g ∈ Γ, 0 < g → y + g ≠ x} :=
  rfl

/-- Membership characterization of `AddSubmonoid.minimalModuleGenerators`. -/
@[simp, grind =]
theorem mem_minimalModuleGenerators_iff {Δ : Semimodule Γ} {x : ℕ} :
    x ∈ minimalModuleGenerators Δ ↔ x ∈ Δ ∧ ∀ y ∈ Δ, ∀ g ∈ Γ, 0 < g → y + g ≠ x :=
  Iff.rfl

/-- Every minimal module generator of `Δ` belongs to `Δ`. -/
theorem minimalModuleGenerators_subset (Δ : Semimodule Γ) :
    minimalModuleGenerators Δ ⊆ (Δ : Set ℕ) :=
  fun _ hx ↦ hx.1

/-- The unique minimal module generator of `Semimodule.top Γ` is `0`. -/
@[simp]
theorem minimalModuleGenerators_top (Γ : AddSubmonoid ℕ) :
    minimalModuleGenerators (Semimodule.top Γ) = {0} := by
  ext x
  simp only [mem_minimalModuleGenerators_iff, Semimodule.mem_top, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxΓ, hmin⟩ ↦ ?_, fun hx0 ↦ ⟨hx0 ▸ Γ.zero_mem, fun y _ g _ hg ↦ by omega⟩⟩
  by_contra hx0
  exact hmin 0 Γ.zero_mem x hxΓ (Nat.pos_of_ne_zero hx0) (zero_add x)

/-- The minimal module generators of `Semimodule.maxIdeal Γ` are precisely the positive
elements of `Γ` that cannot be decomposed as a sum of two positive elements of `Γ`. -/
theorem mem_minimalModuleGenerators_maxIdeal_iff {Γ : AddSubmonoid ℕ} {x : ℕ} :
    x ∈ minimalModuleGenerators (Semimodule.maxIdeal Γ) ↔
      x ∈ Γ ∧ 0 < x ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, 0 < a → 0 < b → x ≠ a + b := by
  simp only [mem_minimalModuleGenerators_iff, Semimodule.mem_maxIdeal_iff]
  constructor
  · rintro ⟨⟨hxΓ, hx0⟩, hmin⟩
    refine ⟨hxΓ, Nat.pos_of_ne_zero hx0, fun a ha b hb hapos hbpos hab ↦ ?_⟩
    exact hmin a ⟨ha, hapos.ne'⟩ b hb hbpos hab.symm
  · rintro ⟨hxΓ, hxpos, hmin⟩
    refine ⟨⟨hxΓ, hxpos.ne'⟩, fun y ⟨hyΓ, hy0⟩ g hg hgpos hyg ↦ ?_⟩
    exact hmin y hyΓ g hg (Nat.pos_of_ne_zero hy0) hgpos hyg.symm

/-- Every element `d ∈ Δ` can be decomposed as `γ + g` for some minimal module generator
`γ ∈ minimalModuleGenerators Δ` and some `g ∈ Γ`. -/
theorem exists_minimalModuleGenerators_add_mem {Δ : Semimodule Γ} {d : ℕ} (hd : d ∈ Δ) :
    ∃ γ ∈ minimalModuleGenerators Δ, ∃ g ∈ Γ, d = γ + g := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hmin : d ∈ minimalModuleGenerators Δ
    · exact ⟨d, hmin, 0, Γ.zero_mem, (add_zero d).symm⟩
    · rw [mem_minimalModuleGenerators_iff] at hmin
      push Not at hmin
      obtain ⟨y, hyΔ, g, hgΓ, hgpos, hyg⟩ := hmin hd
      obtain ⟨γ, hγ, g', hg'Γ, rfl⟩ := ih y (by omega) hyΔ
      exact ⟨γ, hγ, g' + g, Γ.add_mem hg'Γ hgΓ, by omega⟩

/-- Any subset `G ⊆ Δ` that generates `Δ` over `Γ` contains `minimalModuleGenerators Δ`. -/
theorem minimalModuleGenerators_subset_of_generates {Δ : Semimodule Γ} {G : Set ℕ}
    (hGsub : G ⊆ (Δ : Set ℕ)) (hGgen : ∀ d ∈ Δ, ∃ γ ∈ G, ∃ g ∈ Γ, d = γ + g) :
    minimalModuleGenerators Δ ⊆ G := by
  intro x hx
  obtain ⟨γ, hγG, g, hgΓ, hxg⟩ := hGgen x hx.1
  rcases eq_or_ne g 0 with rfl | hg0
  · simpa [hxg] using hγG
  · exact (hx.2 γ (hGsub hγG) g hgΓ (Nat.pos_of_ne_zero hg0) hxg.symm).elim

/-- Uniqueness of the minimal module generating set: any minimal `Γ`-generating subset `G ⊆ Δ`
equals `minimalModuleGenerators Δ`. -/
theorem minimalModuleGenerators_unique {Δ : Semimodule Γ} {G : Set ℕ}
    (hGsub : G ⊆ (Δ : Set ℕ)) (hGgen : ∀ d ∈ Δ, ∃ γ ∈ G, ∃ g ∈ Γ, d = γ + g)
    (hGmin : ∀ G' ⊆ G, (∀ d ∈ Δ, ∃ γ ∈ G', ∃ g ∈ Γ, d = γ + g) → G' = G) :
    G = minimalModuleGenerators Δ :=
  (hGmin (minimalModuleGenerators Δ) (minimalModuleGenerators_subset_of_generates hGsub hGgen)
    (fun _ hd ↦ exists_minimalModuleGenerators_add_mem hd)).symm

/-- Distinct minimal module generators of `Δ` have distinct residues modulo every positive
element `m ∈ Γ`. -/
theorem injOn_mod_of_mem_minimalModuleGenerators (Δ : Semimodule Γ) {m : ℕ}
    (hmΓ : m ∈ Γ) (hmpos : 0 < m) :
    Set.InjOn (· % m) (minimalModuleGenerators Δ) := by
  intro a ha b hb hmod
  dsimp only at hmod
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha hmod.symm (by omega)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    let q := b / m - a / m
    have ha_eq : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
    have hb_eq : b = m * (b / m) + b % m := (Nat.div_add_mod b m).symm
    have hq_lt : a / m < b / m := by
      by_contra hnot
      have hle_q : b / m ≤ a / m := by omega
      have hmul_le : m * (b / m) ≤ m * (a / m) := Nat.mul_le_mul_left m hle_q
      omega
    have hqpos : 0 < q := by omega
    have hbm : a + q * m = b := by
      have hmul : q * m = m * (b / m) - m * (a / m) := by
        dsimp [q]
        rw [mul_comm, Nat.mul_sub_left_distrib]
      omega
    have hqmΓ : q * m ∈ Γ := by
      simpa [smul_eq_mul] using nsmul_mem hmΓ q
    exact hb.2 a ha.1 (q * m) hqmΓ (Nat.mul_pos hqpos hmpos) hbm

/-- Distinct minimal module generators of `Δ` have distinct residues modulo
`Γ.numericalMultiplicity` when `Γ` is a numerical semigroup. -/
theorem injOn_mod_numericalMultiplicity_minimalModuleGenerators
    (hΓ : Γ.IsNumericalSemigroup) (Δ : Semimodule Γ) :
    Set.InjOn (· % Γ.numericalMultiplicity) (minimalModuleGenerators Δ) :=
  injOn_mod_of_mem_minimalModuleGenerators Δ (numericalMultiplicity_mem hΓ)
    (numericalMultiplicity_pos hΓ)

/-- Every `Γ`-semimodule `Δ` has finitely many minimal module generators. -/
theorem finite_minimalModuleGenerators (Δ : Semimodule Γ) :
    (minimalModuleGenerators Δ).Finite := by
  by_cases hpos : ∃ m ∈ Γ, 0 < m
  · obtain ⟨m, hmΓ, hmpos⟩ := hpos
    exact Set.Finite.of_finite_image
      ((Set.finite_lt_nat m).subset fun _ ⟨x, _, hxm⟩ ↦ hxm ▸ Nat.mod_lt x hmpos)
      (injOn_mod_of_mem_minimalModuleGenerators Δ hmΓ hmpos)
  · push Not at hpos
    have hsub : minimalModuleGenerators Δ ⊆ {0} := by
      intro x hx
      have hxΓ : x ∈ Γ := Δ.subset_semigroup hx.1
      have hx0 : x = 0 := by
        by_contra hne
        exact absurd (Nat.pos_of_ne_zero hne) (not_lt.mpr (hpos x hxΓ))
      simp [hx0]
    exact (Set.finite_singleton 0).subset hsub

/-- The number of minimal module generators of any `Γ`-semimodule `Δ` is at most
`Γ.numericalMultiplicity` when `Γ` is a numerical semigroup. -/
theorem ncard_minimalModuleGenerators_le_numericalMultiplicity
    (hΓ : Γ.IsNumericalSemigroup) (Δ : Semimodule Γ) :
    (minimalModuleGenerators Δ).ncard ≤ Γ.numericalMultiplicity := by
  have hmpos : 0 < Γ.numericalMultiplicity := numericalMultiplicity_pos hΓ
  have hmaps : Set.MapsTo (· % Γ.numericalMultiplicity)
      (minimalModuleGenerators Δ) (Set.Iio Γ.numericalMultiplicity) :=
    fun n _ ↦ Nat.mod_lt n hmpos
  have hle := Set.ncard_le_ncard_of_injOn (· % Γ.numericalMultiplicity) hmaps
    (injOn_mod_numericalMultiplicity_minimalModuleGenerators hΓ Δ)
    (Set.finite_lt_nat Γ.numericalMultiplicity)
  rwa [ncard_Iio_nat] at hle

end MinimalModuleGenerators

section ColengthFrobeniusAndTree

variable {Γ : AddSubmonoid ℕ}

/-- The colength `ℓ(Δ) = #(Γ \ Δ)` of a `Γ`-semimodule `Δ`. -/
noncomputable def moduleColength (Δ : Semimodule Γ) : ℕ :=
  ((Γ : Set ℕ) \ (Δ : Set ℕ)).ncard

/-- Definitional unfolding of `AddSubmonoid.moduleColength`. -/
theorem moduleColength_def (Δ : Semimodule Γ) :
    moduleColength Δ = ((Γ : Set ℕ) \ (Δ : Set ℕ)).ncard :=
  rfl

/-- The unit `Γ`-semimodule `Semimodule.top Γ` has colength `0`. -/
@[simp]
theorem moduleColength_top (Γ : AddSubmonoid ℕ) :
    moduleColength (Semimodule.top Γ) = 0 := by
  simp [moduleColength]

/-- The maximal ideal `Semimodule.maxIdeal Γ` has colength `1`. -/
@[simp]
theorem moduleColength_maxIdeal (Γ : AddSubmonoid ℕ) :
    moduleColength (Semimodule.maxIdeal Γ) = 1 := by
  have hdiff : (Γ : Set ℕ) \ (Semimodule.maxIdeal Γ : Set ℕ) = {0} := by
    ext x
    simp only [Set.mem_sdiff, SetLike.mem_coe, Semimodule.mem_maxIdeal_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun hx0 ↦ ⟨hx0 ▸ Γ.zero_mem, fun ⟨_, h0⟩ ↦ h0 hx0⟩⟩
    by_contra hx0
    exact hnot ⟨‹x ∈ Γ›, hx0⟩
  rw [moduleColength_def, hdiff, Set.ncard_singleton]

/-- The stratum of all `Γ`-semimodules of colength `ℓ`. -/
def colengthSemimodules (Γ : AddSubmonoid ℕ) (ℓ : ℕ) : Set (Semimodule Γ) :=
  {Δ | moduleColength Δ = ℓ}

/-- Definitional unfolding of `AddSubmonoid.colengthSemimodules`. -/
theorem colengthSemimodules_def (Γ : AddSubmonoid ℕ) (ℓ : ℕ) :
    colengthSemimodules Γ ℓ = {Δ | moduleColength Δ = ℓ} :=
  rfl

/-- Membership characterization of `AddSubmonoid.colengthSemimodules`. -/
@[simp, grind =]
theorem mem_colengthSemimodules_iff {Γ : AddSubmonoid ℕ} {ℓ : ℕ} {Δ : Semimodule Γ} :
    Δ ∈ colengthSemimodules Γ ℓ ↔ moduleColength Δ = ℓ :=
  Iff.rfl

/-- `Semimodule.maxIdeal Γ` belongs to `colengthSemimodules Γ 1`. -/
theorem mem_colengthSemimodules_maxIdeal (Γ : AddSubmonoid ℕ) :
    Semimodule.maxIdeal Γ ∈ colengthSemimodules Γ 1 :=
  moduleColength_maxIdeal Γ

/-- The Frobenius number `F_Γ(Δ) = sup (Γ \ Δ)` of a `Γ`-semimodule `Δ` (defaulting to `0`
when `Γ \ Δ` is empty or unbounded). -/
noncomputable def moduleFrobenius (Δ : Semimodule Γ) : ℕ :=
  sSup ((Γ : Set ℕ) \ (Δ : Set ℕ))

/-- Definitional unfolding of `AddSubmonoid.moduleFrobenius`. -/
theorem moduleFrobenius_def (Δ : Semimodule Γ) :
    moduleFrobenius Δ = sSup ((Γ : Set ℕ) \ (Δ : Set ℕ)) :=
  rfl

/-- The unit `Γ`-semimodule `Semimodule.top Γ` has Frobenius number `0`. -/
@[simp]
theorem moduleFrobenius_top (Γ : AddSubmonoid ℕ) :
    moduleFrobenius (Semimodule.top Γ) = 0 := by
  simp [moduleFrobenius]

private lemma finite_diff_of_nonempty (hΓ : Γ.IsNumericalSemigroup) {Δ : Semimodule Γ}
    (hne : (Δ : Set ℕ).Nonempty) :
    ((Γ : Set ℕ) \ (Δ : Set ℕ)).Finite := by
  obtain ⟨d, hdΔ⟩ := hne
  refine (Set.finite_lt_nat (d + Γ.numericalConductor)).subset fun x ⟨hxΓ, hxΔ⟩ ↦ ?_
  change x < d + Γ.numericalConductor
  by_contra hge
  have hsubΓ : x - d ∈ Γ := mem_of_numericalConductor_le hΓ (by omega)
  have heq : d + (x - d) = x := by omega
  exact hxΔ (heq ▸ Δ.add_mem hdΔ hsubΓ)

private lemma infinite_semigroup (hΓ : Γ.IsNumericalSemigroup) : (Γ : Set ℕ).Infinite := by
  intro hfin
  have huniv : (Set.univ : Set ℕ).Finite := by
    rw [← Set.union_compl_self (Γ : Set ℕ)]
    exact hfin.union ((isNumericalSemigroup_def Γ).mp hΓ)
  exact Set.infinite_univ huniv

private lemma nonempty_of_moduleColength_pos (hΓ : Γ.IsNumericalSemigroup) {Δ : Semimodule Γ}
    (hpos : 0 < moduleColength Δ) :
    (Δ : Set ℕ).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  have hdiff : (Γ : Set ℕ) \ (Δ : Set ℕ) = (Γ : Set ℕ) := by
    rw [hemp, Set.sdiff_empty]
  have h0 : moduleColength Δ = 0 := by
    rw [moduleColength_def, hdiff]
    exact Set.Infinite.ncard (infinite_semigroup hΓ)
  omega

/-- For a proper nonempty `Γ`-semimodule `Δ` of a numerical semigroup `Γ`, `moduleFrobenius Δ`
belongs to `(Γ : Set ℕ) \ (Δ : Set ℕ)`. -/
theorem moduleFrobenius_mem_diff (hΓ : Γ.IsNumericalSemigroup) {Δ : Semimodule Γ}
    (hne : (Δ : Set ℕ).Nonempty) (htop : Δ ≠ Semimodule.top Γ) :
    moduleFrobenius Δ ∈ (Γ : Set ℕ) \ (Δ : Set ℕ) := by
  have hfin : ((Γ : Set ℕ) \ (Δ : Set ℕ)).Finite := finite_diff_of_nonempty hΓ hne
  have hdiff_ne : ((Γ : Set ℕ) \ (Δ : Set ℕ)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    apply htop
    apply SetLike.ext
    intro x
    rw [Semimodule.mem_top]
    refine ⟨fun hx ↦ Δ.subset_semigroup hx, fun hxΓ ↦ ?_⟩
    by_contra hxΔ
    have hxmem : x ∈ (Γ : Set ℕ) \ (Δ : Set ℕ) := ⟨hxΓ, hxΔ⟩
    rw [hemp] at hxmem
    exact hxmem
  exact Nat.sSup_mem hdiff_ne hfin.bddAbove

/-- For a proper nonempty `Γ`-semimodule `Δ` of a numerical semigroup `Γ`, `moduleFrobenius Δ`
is not in `Δ`. -/
theorem moduleFrobenius_notMem (hΓ : Γ.IsNumericalSemigroup) {Δ : Semimodule Γ}
    (hne : (Δ : Set ℕ).Nonempty) (htop : Δ ≠ Semimodule.top Γ) :
    moduleFrobenius Δ ∉ Δ :=
  (moduleFrobenius_mem_diff hΓ hne htop).2

/-- For a proper nonempty `Γ`-semimodule `Δ` of a numerical semigroup `Γ`, `moduleFrobenius Δ`
belongs to `Γ`. -/
theorem moduleFrobenius_mem (hΓ : Γ.IsNumericalSemigroup) {Δ : Semimodule Γ}
    (hne : (Δ : Set ℕ).Nonempty) (htop : Δ ≠ Semimodule.top Γ) :
    moduleFrobenius Δ ∈ Γ :=
  (moduleFrobenius_mem_diff hΓ hne htop).1

/-- Every element of `Γ \ Δ` is at most `moduleFrobenius Δ`. -/
theorem le_moduleFrobenius (hΓ : Γ.IsNumericalSemigroup) {Δ : Semimodule Γ}
    (hne : (Δ : Set ℕ).Nonempty) {x : ℕ} (hxΓ : x ∈ Γ) (hxΔ : x ∉ Δ) :
    x ≤ moduleFrobenius Δ :=
  le_csSup (finite_diff_of_nonempty hΓ hne).bddAbove ⟨hxΓ, hxΔ⟩

/-- Every element of `Γ` strictly greater than `moduleFrobenius Δ` belongs to `Δ`. -/
theorem mem_of_moduleFrobenius_lt (hΓ : Γ.IsNumericalSemigroup) {Δ : Semimodule Γ}
    (hne : (Δ : Set ℕ).Nonempty) {x : ℕ} (hxΓ : x ∈ Γ) (hlt : moduleFrobenius Δ < x) :
    x ∈ Δ := by
  by_contra hxΔ
  exact not_lt_of_ge (le_moduleFrobenius hΓ hne hxΓ hxΔ) hlt

private lemma isSemimodule_insert_moduleFrobenius (hΓ : Γ.IsNumericalSemigroup)
    {Δ : Semimodule Γ} (hne : (Δ : Set ℕ).Nonempty) (htop : Δ ≠ Semimodule.top Γ) :
    Γ.IsSemimodule (insert (moduleFrobenius Δ) (Δ : Set ℕ)) := by
  refine ⟨Set.insert_subset (moduleFrobenius_mem hΓ hne htop) Δ.subset_semigroup, ?_⟩
  rintro d (rfl | hdΔ) g hgΓ
  · rcases eq_or_ne g 0 with rfl | hg0
    · simp
    · apply Or.inr
      exact mem_of_moduleFrobenius_lt hΓ hne
        (Γ.add_mem (moduleFrobenius_mem hΓ hne htop) hgΓ) (by omega)
  · exact Or.inr (Δ.add_mem hdΔ hgΓ)

/-- Parent map on `Γ`-semimodules: inserts `moduleFrobenius Δ` into `Δ` when `Γ` is a numerical
semigroup, `Δ ≠ Semimodule.top Γ`, and `insert (moduleFrobenius Δ) Δ` is a `Γ`-semimodule
(equivalently `Δ` is nonempty), and returns `Δ` otherwise. -/
noncomputable def insertModuleFrobenius (Δ : Semimodule Γ) : Semimodule Γ := by
  classical
  exact if h : Γ.IsNumericalSemigroup ∧ Δ ≠ Semimodule.top Γ ∧
      Γ.IsSemimodule (insert (moduleFrobenius Δ) (Δ : Set ℕ)) then
    ⟨insert (moduleFrobenius Δ) (Δ : Set ℕ), h.2.2.1, fun hd hg ↦ h.2.2.2 _ hd _ hg⟩
  else Δ

/-- Definitional unfolding of `AddSubmonoid.insertModuleFrobenius`. -/
theorem insertModuleFrobenius_def (Δ : Semimodule Γ) :
    insertModuleFrobenius Δ =
      by
        classical
        exact if h : Γ.IsNumericalSemigroup ∧ Δ ≠ Semimodule.top Γ ∧
            Γ.IsSemimodule (insert (moduleFrobenius Δ) (Δ : Set ℕ)) then
          ⟨insert (moduleFrobenius Δ) (Δ : Set ℕ), h.2.2.1, fun hd hg ↦ h.2.2.2 _ hd _ hg⟩
        else Δ :=
  rfl

/-- On any proper nonempty `Γ`-semimodule `Δ` of a numerical semigroup `Γ`,
`insertModuleFrobenius Δ` adjoins `moduleFrobenius Δ` to `Δ`. -/
theorem coe_insertModuleFrobenius (hΓ : Γ.IsNumericalSemigroup) {Δ : Semimodule Γ}
    (hne : (Δ : Set ℕ).Nonempty) (htop : Δ ≠ Semimodule.top Γ) :
    (insertModuleFrobenius Δ : Set ℕ) = insert (moduleFrobenius Δ) (Δ : Set ℕ) := by
  have hsem := isSemimodule_insert_moduleFrobenius hΓ hne htop
  rw [insertModuleFrobenius]
  split_ifs with h
  · rfl
  · exact (h ⟨hΓ, htop, hsem⟩).elim

/-- Membership characterization of `insertModuleFrobenius Δ` for proper nonempty `Δ`. -/
theorem mem_insertModuleFrobenius_iff (hΓ : Γ.IsNumericalSemigroup) {Δ : Semimodule Γ}
    (hne : (Δ : Set ℕ).Nonempty) (htop : Δ ≠ Semimodule.top Γ) {x : ℕ} :
    x ∈ insertModuleFrobenius Δ ↔ x = moduleFrobenius Δ ∨ x ∈ Δ := by
  rw [← SetLike.mem_coe, coe_insertModuleFrobenius hΓ hne htop, Set.mem_insert_iff, SetLike.mem_coe]

/-- `insertModuleFrobenius` fixes `Semimodule.top Γ`. -/
@[simp]
theorem insertModuleFrobenius_top (Γ : AddSubmonoid ℕ) :
    insertModuleFrobenius (Semimodule.top Γ) = Semimodule.top Γ := by
  rw [insertModuleFrobenius]
  split_ifs with h
  · exact (h.2.1 rfl).elim
  · rfl

/-- Child map on `Γ`-semimodules: removes `x` from `Δ` when `x ∈ minimalModuleGenerators Δ`,
and returns `Δ` otherwise. -/
noncomputable def eraseModuleMinGen (Δ : Semimodule Γ) (x : ℕ) : Semimodule Γ := by
  classical
  exact if hx : x ∈ minimalModuleGenerators Δ then
    ⟨(Δ : Set ℕ) \ {x}, Set.sdiff_subset.trans Δ.subset_semigroup, fun {d g} hd hg ↦
      ⟨Δ.add_mem hd.1 hg, fun heq ↦ by
        rcases eq_or_ne g 0 with rfl | hg0
        · exact hd.2 (by simpa using heq)
        · exact hx.2 d hd.1 g hg (Nat.pos_of_ne_zero hg0) heq⟩⟩
  else Δ

/-- Definitional unfolding of `AddSubmonoid.eraseModuleMinGen`. -/
theorem eraseModuleMinGen_def (Δ : Semimodule Γ) (x : ℕ) :
    eraseModuleMinGen Δ x =
      by
        classical
        exact if hx : x ∈ minimalModuleGenerators Δ then
          ⟨(Δ : Set ℕ) \ {x}, Set.sdiff_subset.trans Δ.subset_semigroup, fun {d g} hd hg ↦
            ⟨Δ.add_mem hd.1 hg, fun heq ↦ by
              rcases eq_or_ne g 0 with rfl | hg0
              · exact hd.2 (by simpa using heq)
              · exact hx.2 d hd.1 g hg (Nat.pos_of_ne_zero hg0) heq⟩⟩
        else Δ :=
  rfl

/-- Removing a minimal module generator `x` deletes `x` from the carrier of `Δ`. -/
theorem coe_eraseModuleMinGen_of_mem {Δ : Semimodule Γ} {x : ℕ}
    (hx : x ∈ minimalModuleGenerators Δ) :
    (eraseModuleMinGen Δ x : Set ℕ) = (Δ : Set ℕ) \ {x} := by
  rw [eraseModuleMinGen]
  cases Classical.propDecidable (x ∈ minimalModuleGenerators Δ) with
  | isTrue _ => rfl
  | isFalse hnot => exact (hnot hx).elim

/-- Erasing an element outside `minimalModuleGenerators Δ` leaves `Δ` unchanged. -/
theorem eraseModuleMinGen_of_notMem {Δ : Semimodule Γ} {x : ℕ}
    (hx : x ∉ minimalModuleGenerators Δ) :
    eraseModuleMinGen Δ x = Δ := by
  rw [eraseModuleMinGen]
  cases Classical.propDecidable (x ∈ minimalModuleGenerators Δ) with
  | isTrue hmem => exact (hx hmem).elim
  | isFalse _ => rfl

/-- Membership characterization of `AddSubmonoid.eraseModuleMinGen`. -/
theorem mem_eraseModuleMinGen_iff {Δ : Semimodule Γ} {x y : ℕ} :
    y ∈ eraseModuleMinGen Δ x ↔ y ∈ Δ ∧ (x ∈ minimalModuleGenerators Δ → y ≠ x) := by
  by_cases hx : x ∈ minimalModuleGenerators Δ
  · rw [← SetLike.mem_coe, coe_eraseModuleMinGen_of_mem hx, Set.mem_sdiff, Set.mem_singleton_iff,
      SetLike.mem_coe]
    exact ⟨fun ⟨hy, hyx⟩ ↦ ⟨hy, fun _ ↦ hyx⟩, fun ⟨hy, hyx⟩ ↦ ⟨hy, hyx hx⟩⟩
  · rw [eraseModuleMinGen_of_notMem hx]
    exact ⟨fun hy ↦ ⟨hy, fun h ↦ (hx h).elim⟩, fun ⟨hy, _⟩ ↦ hy⟩

/-- Erasing a minimal module generator increases colength by `1`. -/
theorem mem_colengthSemimodules_eraseModuleMinGen (hΓ : Γ.IsNumericalSemigroup)
    {ℓ : ℕ} {Δ : Semimodule Γ} (hΔ : Δ ∈ colengthSemimodules Γ ℓ)
    {x : ℕ} (hx : x ∈ minimalModuleGenerators Δ) :
    eraseModuleMinGen Δ x ∈ colengthSemimodules Γ (ℓ + 1) := by
  rw [mem_colengthSemimodules_iff, moduleColength_def, coe_eraseModuleMinGen_of_mem hx]
  have hxΔ : x ∈ Δ := hx.1
  have hxΓ : x ∈ Γ := Δ.subset_semigroup hxΔ
  have hdiff : (Γ : Set ℕ) \ ((Δ : Set ℕ) \ {x}) = insert x ((Γ : Set ℕ) \ (Δ : Set ℕ)) := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨hyΓ, hnot⟩
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hyΓ, fun hyΔ ↦ hnot ⟨hyΔ, hyx⟩⟩
    · rintro (rfl | ⟨hyΓ, hyΔ⟩)
      · exact ⟨hxΓ, fun ⟨_, hne⟩ ↦ hne rfl⟩
      · exact ⟨hyΓ, fun ⟨hyΔ', _⟩ ↦ hyΔ hyΔ'⟩
  have hfin : ((Γ : Set ℕ) \ (Δ : Set ℕ)).Finite :=
    finite_diff_of_nonempty hΓ ⟨x, hxΔ⟩
  have hx_notMem : x ∉ (Γ : Set ℕ) \ (Δ : Set ℕ) := fun h ↦ h.2 hxΔ
  rw [hdiff, Set.ncard_insert_of_notMem hx_notMem hfin]
  have hcol : ((Γ : Set ℕ) \ (Δ : Set ℕ)).ncard = ℓ := hΔ
  omega

private lemma nonempty_and_ne_top_of_mem_colength_succ (hΓ : Γ.IsNumericalSemigroup)
    {ℓ : ℕ} {Δ : Semimodule Γ} (hΔ : Δ ∈ colengthSemimodules Γ (ℓ + 1)) :
    (Δ : Set ℕ).Nonempty ∧ Δ ≠ Semimodule.top Γ := by
  have hcol : moduleColength Δ = ℓ + 1 := hΔ
  refine ⟨nonempty_of_moduleColength_pos hΓ (by omega), ?_⟩
  rintro rfl
  simp at hcol

/-- Inserting `moduleFrobenius Δ` decreases colength from `ℓ + 1` to `ℓ`. -/
theorem mem_colengthSemimodules_insertModuleFrobenius (hΓ : Γ.IsNumericalSemigroup)
    {ℓ : ℕ} {Δ : Semimodule Γ} (hΔ : Δ ∈ colengthSemimodules Γ (ℓ + 1)) :
    insertModuleFrobenius Δ ∈ colengthSemimodules Γ ℓ := by
  obtain ⟨hne, htop⟩ := nonempty_and_ne_top_of_mem_colength_succ hΓ hΔ
  rw [mem_colengthSemimodules_iff, moduleColength_def, coe_insertModuleFrobenius hΓ hne htop]
  have hfrob : moduleFrobenius Δ ∈ (Γ : Set ℕ) \ (Δ : Set ℕ) :=
    moduleFrobenius_mem_diff hΓ hne htop
  have hfin : ((Γ : Set ℕ) \ (Δ : Set ℕ)).Finite := finite_diff_of_nonempty hΓ hne
  have hdiff : (Γ : Set ℕ) \ insert (moduleFrobenius Δ) (Δ : Set ℕ) =
      ((Γ : Set ℕ) \ (Δ : Set ℕ)) \ {moduleFrobenius Δ} := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hdiff, Set.ncard_sdiff_singleton_of_mem hfrob]
  have hcol : ((Γ : Set ℕ) \ (Δ : Set ℕ)).ncard = ℓ + 1 := hΔ
  omega

/-- For `Δ` of positive colength `ℓ + 1`, `moduleFrobenius Δ` is a minimal module generator of
`insertModuleFrobenius Δ`. -/
theorem moduleFrobenius_mem_minimalModuleGenerators_insertModuleFrobenius
    (hΓ : Γ.IsNumericalSemigroup) {ℓ : ℕ} {Δ : Semimodule Γ}
    (hΔ : Δ ∈ colengthSemimodules Γ (ℓ + 1)) :
    moduleFrobenius Δ ∈ minimalModuleGenerators (insertModuleFrobenius Δ) := by
  obtain ⟨hne, htop⟩ := nonempty_and_ne_top_of_mem_colength_succ hΓ hΔ
  rw [mem_minimalModuleGenerators_iff, mem_insertModuleFrobenius_iff hΓ hne htop]
  refine ⟨Or.inl rfl, fun y hy g hgΓ hgpos hyg ↦ ?_⟩
  rw [mem_insertModuleFrobenius_iff hΓ hne htop] at hy
  rcases hy with rfl | hyΔ
  · omega
  · exact moduleFrobenius_notMem hΓ hne htop (hyg ▸ Δ.add_mem hyΔ hgΓ)

/-- Erasing `moduleFrobenius Δ` from `insertModuleFrobenius Δ` recovers `Δ`. -/
theorem eraseModuleMinGen_insertModuleFrobenius (hΓ : Γ.IsNumericalSemigroup)
    {ℓ : ℕ} {Δ : Semimodule Γ} (hΔ : Δ ∈ colengthSemimodules Γ (ℓ + 1)) :
    eraseModuleMinGen (insertModuleFrobenius Δ) (moduleFrobenius Δ) = Δ := by
  obtain ⟨hne, htop⟩ := nonempty_and_ne_top_of_mem_colength_succ hΓ hΔ
  have hmin := moduleFrobenius_mem_minimalModuleGenerators_insertModuleFrobenius hΓ hΔ
  apply SetLike.ext
  intro x
  rw [mem_eraseModuleMinGen_iff, mem_insertModuleFrobenius_iff hΓ hne htop]
  refine ⟨fun ⟨hx, hne_f⟩ ↦ hx.resolve_left (hne_f hmin), fun hxΔ ↦ ⟨Or.inr hxΔ, fun _ hxf ↦ ?_⟩⟩
  exact moduleFrobenius_notMem hΓ hne htop (hxf ▸ hxΔ)

/-- Every `Γ`-semimodule `Δ` of colength `ℓ + 1` arises as `eraseModuleMinGen Δ' x` for some
`Δ'` of colength `ℓ` and some `x ∈ minimalModuleGenerators Δ'`. -/
theorem exists_eraseModuleMinGen_eq (hΓ : Γ.IsNumericalSemigroup)
    {ℓ : ℕ} {Δ : Semimodule Γ} (hΔ : Δ ∈ colengthSemimodules Γ (ℓ + 1)) :
    ∃ Δ' ∈ colengthSemimodules Γ ℓ, ∃ x ∈ minimalModuleGenerators Δ',
      eraseModuleMinGen Δ' x = Δ :=
  ⟨insertModuleFrobenius Δ, mem_colengthSemimodules_insertModuleFrobenius hΓ hΔ,
    moduleFrobenius Δ, moduleFrobenius_mem_minimalModuleGenerators_insertModuleFrobenius hΓ hΔ,
    eraseModuleMinGen_insertModuleFrobenius hΓ hΔ⟩

/-- For a numerical semigroup `Γ`, `colengthSemimodules Γ 0` consists of `Semimodule.top Γ`
together with the empty semimodule `Semimodule.bot Γ`. -/
theorem colengthSemimodules_zero_eq_pair (hΓ : Γ.IsNumericalSemigroup) :
    colengthSemimodules Γ 0 = {Semimodule.top Γ, Semimodule.bot Γ} := by
  ext Δ
  simp only [mem_colengthSemimodules_iff, moduleColength_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h0
    rcases (Δ : Set ℕ).eq_empty_or_nonempty with hemp | hne
    · right
      exact SetLike.coe_injective hemp
    · left
      have hfin := finite_diff_of_nonempty hΓ hne
      have hdiff_empty : (Γ : Set ℕ) \ (Δ : Set ℕ) = ∅ :=
        (Set.ncard_eq_zero hfin).mp h0
      apply SetLike.ext
      intro x
      rw [Semimodule.mem_top]
      refine ⟨fun hx ↦ Δ.subset_semigroup hx, fun hxΓ ↦ ?_⟩
      by_contra hxΔ
      have hxmem : x ∈ (Γ : Set ℕ) \ (Δ : Set ℕ) := ⟨hxΓ, hxΔ⟩
      rw [hdiff_empty] at hxmem
      exact hxmem
  · rintro (rfl | rfl)
    · simp
    · simp only [Semimodule.coe_bot, Set.sdiff_empty]
      exact Set.Infinite.ncard (infinite_semigroup hΓ)

/-- For a numerical semigroup `Γ`, the nonempty `Γ`-semimodules of colength `0` form the
singleton `{Semimodule.top Γ}`. -/
theorem colengthSemimodules_zero (hΓ : Γ.IsNumericalSemigroup) :
    {Δ ∈ colengthSemimodules Γ 0 | (Δ : Set ℕ).Nonempty} = {Semimodule.top Γ} := by
  ext Δ
  change Δ ∈ colengthSemimodules Γ 0 ∧ (Δ : Set ℕ).Nonempty ↔ Δ = Semimodule.top Γ
  simp only [colengthSemimodules_zero_eq_pair hΓ, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hne⟩
    · rfl
    · simp at hne
  · rintro rfl
    exact ⟨Or.inl rfl, ⟨0, Γ.zero_mem⟩⟩

/-- For a numerical semigroup `Γ`, the unique `Γ`-semimodule of colength `1` is
`Semimodule.maxIdeal Γ`. -/
theorem colengthSemimodules_one (_hΓ : Γ.IsNumericalSemigroup) :
    colengthSemimodules Γ 1 = {Semimodule.maxIdeal Γ} := by
  ext Δ
  simp only [mem_colengthSemimodules_iff, moduleColength_def, Set.mem_singleton_iff]
  constructor
  · intro h1
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
    have ha_mem : a ∈ (Γ : Set ℕ) \ (Δ : Set ℕ) := by
      rw [ha]
      exact Set.mem_singleton a
    have ha0 : a = 0 := by
      by_contra ha_ne
      have h0_not_diff : 0 ∉ (Γ : Set ℕ) \ (Δ : Set ℕ) := by
        rw [ha, Set.mem_singleton_iff]
        exact Ne.symm ha_ne
      have h0Δ : 0 ∈ Δ := by
        by_contra h0_not
        exact h0_not_diff ⟨Γ.zero_mem, h0_not⟩
      have haΔ : a ∈ Δ := zero_add a ▸ Δ.add_mem h0Δ ha_mem.1
      exact ha_mem.2 haΔ
    subst ha0
    apply SetLike.ext
    intro x
    rw [Semimodule.mem_maxIdeal_iff]
    constructor
    · intro hxΔ
      refine ⟨Δ.subset_semigroup hxΔ, ?_⟩
      rintro rfl
      exact ha_mem.2 hxΔ
    · rintro ⟨hxΓ, hx0⟩
      by_contra hxΔ
      have hx_diff : x ∈ (Γ : Set ℕ) \ (Δ : Set ℕ) := ⟨hxΓ, hxΔ⟩
      rw [ha, Set.mem_singleton_iff] at hx_diff
      exact hx0 hx_diff
  · rintro rfl
    exact moduleColength_maxIdeal Γ

/-- Every colength stratum `colengthSemimodules Γ ℓ` of a numerical semigroup `Γ` is finite. -/
theorem finite_colengthSemimodules (hΓ : Γ.IsNumericalSemigroup) (ℓ : ℕ) :
    (colengthSemimodules Γ ℓ).Finite := by
  induction ℓ with
  | zero =>
    rw [colengthSemimodules_zero_eq_pair hΓ]
    exact (Set.finite_singleton _).insert _
  | succ ℓ ih =>
    have hsub : colengthSemimodules Γ (ℓ + 1) ⊆
        ⋃ Δ' ∈ colengthSemimodules Γ ℓ,
          (fun x ↦ eraseModuleMinGen Δ' x) '' minimalModuleGenerators Δ' := by
      intro Δ hΔ
      obtain ⟨Δ', hΔ', x, hx, rfl⟩ := exists_eraseModuleMinGen_eq hΓ hΔ
      exact Set.mem_biUnion hΔ' ⟨x, hx, rfl⟩
    exact (ih.biUnion fun Δ' _ ↦ (finite_minimalModuleGenerators Δ').image _).subset hsub

/-- Iterating `insertModuleFrobenius` `ℓ - 1` times on any `Γ`-semimodule of colength `ℓ ≥ 1`
reaches `Semimodule.maxIdeal Γ`. -/
theorem iterate_insertModuleFrobenius_eq_maxIdeal (hΓ : Γ.IsNumericalSemigroup)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Δ : Semimodule Γ} (hΔ : Δ ∈ colengthSemimodules Γ ℓ) :
    (insertModuleFrobenius^[ℓ - 1]) Δ = Semimodule.maxIdeal Γ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  rw [Nat.add_sub_cancel_left]
  induction k generalizing Δ with
  | zero =>
    have hΔ1 : Δ ∈ colengthSemimodules Γ 1 := by simpa using hΔ
    rw [colengthSemimodules_one hΓ, Set.mem_singleton_iff] at hΔ1
    simpa using hΔ1
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h' : Δ ∈ colengthSemimodules Γ ((1 + k) + 1) := by
      have h1 : (1 + k) + 1 = 1 + (k + 1) := by omega
      rwa [h1]
    exact ih (by omega) (mem_colengthSemimodules_insertModuleFrobenius hΓ h')

/-- The vertex type of the colength tree of `Γ`-semimodules for colengths `1 ≤ ℓ ≤ c(Γ)`. -/
abbrev SemimoduleTreeVertex (Γ : AddSubmonoid ℕ) : Type :=
  Σ ℓ : Set.Icc 1 Γ.numericalConductor, colengthSemimodules Γ ℓ

/-- The parent-child graph on `Γ`-semimodules of colengths `1 ≤ ℓ ≤ c(Γ)`, joining `Δ` at
colength `ℓ + 1` to `insertModuleFrobenius Δ` at colength `ℓ`. -/
noncomputable def semimoduleTreeGraph (Γ : AddSubmonoid ℕ) :
    SimpleGraph (Σ ℓ : Set.Icc 1 Γ.numericalConductor, colengthSemimodules Γ ℓ) where
  Adj u v :=
    (v.1.1 + 1 = u.1.1 ∧ v.2.1 = insertModuleFrobenius u.2.1) ∨
    (u.1.1 + 1 = v.1.1 ∧ u.2.1 = insertModuleFrobenius v.2.1)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

/-- Adjacency characterization for `AddSubmonoid.semimoduleTreeGraph`. -/
theorem semimoduleTreeGraph_adj_iff (Γ : AddSubmonoid ℕ)
    (u v : Σ ℓ : Set.Icc 1 Γ.numericalConductor, colengthSemimodules Γ ℓ) :
    (semimoduleTreeGraph Γ).Adj u v ↔
      (v.1.1 + 1 = u.1.1 ∧ v.2.1 = insertModuleFrobenius u.2.1) ∨
      (u.1.1 + 1 = v.1.1 ∧ u.2.1 = insertModuleFrobenius v.2.1) :=
  Iff.rfl

private noncomputable def semimoduleTreeParent (hΓ : Γ.IsNumericalSemigroup)
    (v : SemimoduleTreeVertex Γ) : SemimoduleTreeVertex Γ :=
  if h : 2 ≤ v.1.1 then
    ⟨⟨v.1.1 - 1, ⟨by omega, by have := v.1.2.2; omega⟩⟩,
      ⟨insertModuleFrobenius v.2.1, by
        have hv : v.2.1 ∈ colengthSemimodules Γ ((v.1.1 - 1) + 1) := by
          have heq : (v.1.1 - 1) + 1 = v.1.1 := by omega
          rw [heq]
          exact v.2.2
        exact mem_colengthSemimodules_insertModuleFrobenius hΓ hv⟩⟩
  else v

private lemma adj_semimoduleTreeParent (hΓ : Γ.IsNumericalSemigroup)
    {v : SemimoduleTreeVertex Γ} (hv : 2 ≤ v.1.1) :
    (semimoduleTreeGraph Γ).Adj v (semimoduleTreeParent hΓ v) := by
  simp only [semimoduleTreeParent, hv, ↓reduceDIte, semimoduleTreeGraph_adj_iff]
  exact Or.inl ⟨by omega, trivial⟩

private lemma eq_root_of_level_one (hΓ : Γ.IsNumericalSemigroup)
    (hne : Γ ≠ ⊤) (v : SemimoduleTreeVertex Γ) (hv : v.1.1 = 1) :
    v = ⟨⟨1, ⟨le_rfl, numericalConductor_pos hΓ hne⟩⟩,
      ⟨Semimodule.maxIdeal Γ, mem_colengthSemimodules_maxIdeal Γ⟩⟩ := by
  rcases v with ⟨⟨ℓ, hℓ⟩, ⟨Δ, hΔ⟩⟩
  dsimp at hv
  subst hv
  have hΔ1 : Δ = Semimodule.maxIdeal Γ := by
    rw [colengthSemimodules_one hΓ, Set.mem_singleton_iff] at hΔ
    exact hΔ
  subst hΔ1
  rfl

/-- For any proper numerical semigroup `Γ ≠ ⊤`, `semimoduleTreeGraph Γ` is a finite tree
rooted at `Semimodule.maxIdeal Γ`. -/
theorem isTree_semimoduleTreeGraph (hΓ : Γ.IsNumericalSemigroup) (hne : Γ ≠ ⊤) :
    SimpleGraph.IsTree (semimoduleTreeGraph Γ) := by
  classical
  have : Finite (Set.Icc 1 Γ.numericalConductor) :=
    (Set.finite_Icc 1 Γ.numericalConductor).to_subtype
  have : ∀ ℓ : Set.Icc 1 Γ.numericalConductor, Finite (colengthSemimodules Γ ℓ) :=
    fun ℓ ↦ (finite_colengthSemimodules hΓ ℓ).to_subtype
  let root : SemimoduleTreeVertex Γ :=
    ⟨⟨1, ⟨le_rfl, numericalConductor_pos hΓ hne⟩⟩,
      ⟨Semimodule.maxIdeal Γ, mem_colengthSemimodules_maxIdeal Γ⟩⟩
  have : Nonempty (SemimoduleTreeVertex Γ) := ⟨root⟩
  have hreach : ∀ k (v : SemimoduleTreeVertex Γ), v.1.1 = k + 1 →
      (semimoduleTreeGraph Γ).Reachable v root := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [eq_root_of_level_one hΓ hne v hv]
    | succ k ih =>
      intro v hv
      have hv2 : 2 ≤ v.1.1 := by omega
      have hadj := adj_semimoduleTreeParent hΓ hv2
      have hp_lvl : (semimoduleTreeParent hΓ v).1.1 = k + 1 := by
        simp only [semimoduleTreeParent, hv2, ↓reduceDIte]
        omega
      exact hadj.reachable.trans (ih _ hp_lvl)
  have hconn : (semimoduleTreeGraph Γ).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hu1 : 1 ≤ u.1.1 := u.1.2.1
    have hv1 : 1 ≤ v.1.1 := v.1.2.1
    exact (hreach (u.1.1 - 1) u (by omega)).trans (hreach (v.1.1 - 1) v (by omega)).symm
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let nonRoot : Set (SemimoduleTreeVertex Γ) := {v | v ≠ root}
  have hbij : Set.BijOn (fun v ↦ s(v, semimoduleTreeParent hΓ v))
      nonRoot (semimoduleTreeGraph Γ).edgeSet := by
    refine ⟨fun v hv ↦ ?_, fun v hv w hw heq ↦ ?_, fun e he ↦ ?_⟩
    · have hv2 : 2 ≤ v.1.1 := by
        have hv1 : 1 ≤ v.1.1 := v.1.2.1
        by_contra hlt
        exact hv (eq_root_of_level_one hΓ hne v (by omega))
      exact adj_semimoduleTreeParent hΓ hv2
    · have hv2 : 2 ≤ v.1.1 := by
        have hv1 : 1 ≤ v.1.1 := v.1.2.1
        by_contra hlt
        exact hv (eq_root_of_level_one hΓ hne v (by omega))
      have hw2 : 2 ≤ w.1.1 := by
        have hw1 : 1 ≤ w.1.1 := w.1.2.1
        by_contra hlt
        exact hw (eq_root_of_level_one hΓ hne w (by omega))
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨hvw, hwv⟩
      · rfl
      · exfalso
        have h1 : (semimoduleTreeParent hΓ w).1.1 + 1 = w.1.1 := by
          simp only [semimoduleTreeParent, hw2, ↓reduceDIte]; omega
        have h2 : (semimoduleTreeParent hΓ v).1.1 + 1 = v.1.1 := by
          simp only [semimoduleTreeParent, hv2, ↓reduceDIte]; omega
        rw [← hvw] at h1
        rw [hwv] at h2
        omega
    · induction e using Sym2.ind with
      | _ u w =>
        rw [SimpleGraph.mem_edgeSet, semimoduleTreeGraph_adj_iff] at he
        rcases he with ⟨hlvl, hpar⟩ | ⟨hlvl, hpar⟩
        · have hw1 : 1 ≤ w.1.1 := w.1.2.1
          have hu2 : 2 ≤ u.1.1 := by omega
          have hu_ne : u ≠ root := by
            intro huroot
            have : u.1.1 = 1 := congrArg (fun x ↦ x.1.1) huroot
            omega
          have hpw : semimoduleTreeParent hΓ u = w := by
            simp only [semimoduleTreeParent, hu2, ↓reduceDIte]
            rcases w with ⟨⟨ℓw, hℓw⟩, ⟨Δw, hΔw⟩⟩
            have hu1 : 1 ≤ u.1.1 := u.1.2.1
            dsimp at hlvl hu1
            have hℓ_eq : u.1.1 - 1 = ℓw := by omega
            subst hℓ_eq
            refine Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext ?_))
            dsimp at hpar
            exact hpar.symm
          refine ⟨u, hu_ne, ?_⟩
          dsimp only
          rw [hpw, Sym2.eq_swap]
        · have hu1 : 1 ≤ u.1.1 := u.1.2.1
          have hw2 : 2 ≤ w.1.1 := by omega
          have hw_ne : w ≠ root := by
            intro hwroot
            have : w.1.1 = 1 := congrArg (fun x ↦ x.1.1) hwroot
            omega
          have hpu : semimoduleTreeParent hΓ w = u := by
            simp only [semimoduleTreeParent, hw2, ↓reduceDIte]
            rcases u with ⟨⟨ℓu, hℓu⟩, ⟨Δu, hΔu⟩⟩
            have hw1 : 1 ≤ w.1.1 := w.1.2.1
            dsimp at hlvl hw1
            have hℓ_eq : w.1.1 - 1 = ℓu := by omega
            subst hℓ_eq
            refine Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext ?_))
            dsimp at hpar
            exact hpar.symm
          refine ⟨w, hw_ne, ?_⟩
          dsimp only
          rw [hpu, Sym2.eq_swap]
  have hcard_edge : Nat.card (semimoduleTreeGraph Γ).edgeSet = nonRoot.ncard := by
    rw [Nat.card_coe_set_eq]
    exact (hbij.ncard_eq).symm
  have huniv : insert root nonRoot = Set.univ := by
    ext x
    simp [nonRoot, em]
  have hnot_mem : root ∉ nonRoot := by simp [nonRoot]
  have hcard_univ : Nat.card (SemimoduleTreeVertex Γ) = nonRoot.ncard + 1 := by
    rw [← Set.ncard_univ, ← huniv, Set.ncard_insert_of_notMem hnot_mem (Set.toFinite nonRoot)]
  have hgoal : Nat.card (SemimoduleTreeVertex Γ) =
      Nat.card (semimoduleTreeGraph Γ).edgeSet + 1 := by
    omega
  exact hgoal.symm

end ColengthFrobeniusAndTree

section SyzygiesAndTruncation

variable {Γ : AddSubmonoid ℕ}

/-- The first syzygy `Γ`-semimodule of `Δ`, consisting of all `σ ∈ Δ` admitting two distinct
presentations `σ = γ₁ + b₁ = γ₂ + b₂` with `γ₁ ≠ γ₂` in `minimalModuleGenerators Δ` and
`b₁, b₂ ∈ Γ`. -/
def moduleSyzygy (Δ : Semimodule Γ) : Semimodule Γ where
  carrier := {σ : ℕ | σ ∈ Δ ∧ ∃ γ₁ ∈ minimalModuleGenerators Δ,
    ∃ γ₂ ∈ minimalModuleGenerators Δ, γ₁ ≠ γ₂ ∧ ∃ b₁ ∈ Γ, ∃ b₂ ∈ Γ,
    σ = γ₁ + b₁ ∧ σ = γ₂ + b₂}
  subset_semigroup' _ hσ := Δ.subset_semigroup hσ.1
  add_mem' {σ g} hσ hg := by
    obtain ⟨hσΔ, γ₁, hγ₁, γ₂, hγ₂, hne, b₁, hb₁, b₂, hb₂, h1, h2⟩ := hσ
    exact ⟨Δ.add_mem hσΔ hg, γ₁, hγ₁, γ₂, hγ₂, hne, b₁ + g, Γ.add_mem hb₁ hg,
      b₂ + g, Γ.add_mem hb₂ hg, by omega, by omega⟩

/-- Definitional unfolding of `AddSubmonoid.moduleSyzygy`. -/
theorem moduleSyzygy_def (Δ : Semimodule Γ) :
    (moduleSyzygy Δ : Set ℕ) = {σ : ℕ | σ ∈ Δ ∧ ∃ γ₁ ∈ minimalModuleGenerators Δ,
      ∃ γ₂ ∈ minimalModuleGenerators Δ, γ₁ ≠ γ₂ ∧ ∃ b₁ ∈ Γ, ∃ b₂ ∈ Γ,
      σ = γ₁ + b₁ ∧ σ = γ₂ + b₂} :=
  rfl

/-- Membership characterization of `AddSubmonoid.moduleSyzygy`. -/
@[simp, grind =]
theorem mem_moduleSyzygy_iff {Δ : Semimodule Γ} {σ : ℕ} :
    σ ∈ moduleSyzygy Δ ↔ σ ∈ Δ ∧ ∃ γ₁ ∈ minimalModuleGenerators Δ,
      ∃ γ₂ ∈ minimalModuleGenerators Δ, γ₁ ≠ γ₂ ∧ ∃ b₁ ∈ Γ, ∃ b₂ ∈ Γ,
      σ = γ₁ + b₁ ∧ σ = γ₂ + b₂ :=
  Iff.rfl

/-- Every syzygy element belongs to `Δ`. -/
theorem moduleSyzygy_subset (Δ : Semimodule Γ) :
    (moduleSyzygy Δ : Set ℕ) ⊆ (Δ : Set ℕ) :=
  fun _ hσ ↦ hσ.1

/-- Every syzygy element is strictly positive. -/
theorem pos_of_mem_moduleSyzygy {Δ : Semimodule Γ} {σ : ℕ} (hσ : σ ∈ moduleSyzygy Δ) :
    0 < σ := by
  obtain ⟨_, γ₁, hγ₁, γ₂, hγ₂, hne, b₁, hb₁, b₂, hb₂, h1, h2⟩ := hσ
  rcases eq_or_ne b₁ 0 with rfl | hb₁0
  · rcases eq_or_ne b₂ 0 with rfl | hb₂0
    · exact (hne (by omega)).elim
    · exact (hγ₁.2 γ₂ hγ₂.1 b₂ hb₂ (Nat.pos_of_ne_zero hb₂0) (by omega)).elim
  · omega

/-- Every minimal generator of `moduleSyzygy Δ` exceeds some minimal generator of `Δ` by at
most `Γ.numericalMultiplicity + (Γ.numericalConductor - 1)`. -/
theorem minimalModuleGenerators_moduleSyzygy_le (hΓ : Γ.IsNumericalSemigroup)
    (hne : Γ ≠ ⊤) (Δ : Semimodule Γ) {σ : ℕ}
    (hσ : σ ∈ minimalModuleGenerators (moduleSyzygy Δ)) :
    ∃ γ ∈ minimalModuleGenerators Δ,
      σ ≤ γ + Γ.numericalMultiplicity + (Γ.numericalConductor - 1) := by
  obtain ⟨⟨_, γ₁, hγ₁, γ₂, hγ₂, hneγ, b₁, hb₁, b₂, hb₂, h1, h2⟩, hmin⟩ := hσ
  let m := Γ.numericalMultiplicity
  let c := Γ.numericalConductor
  have hc1 : 1 ≤ c := numericalConductor_pos hΓ hne
  have hm_mem : m ∈ Γ := numericalMultiplicity_mem hΓ
  have hm_pos : 0 < m := numericalMultiplicity_pos hΓ
  by_cases hb1_le : b₁ ≤ m + (c - 1)
  · exact ⟨γ₁, hγ₁, by omega⟩
  · by_cases hb2_le : b₂ ≤ m + (c - 1)
    · exact ⟨γ₂, hγ₂, by omega⟩
    · exfalso
      have hb1_sub : b₁ - m ∈ Γ := mem_of_numericalConductor_le hΓ (by omega)
      have hb2_sub : b₂ - m ∈ Γ := mem_of_numericalConductor_le hΓ (by omega)
      have hsyz_sub : σ - m ∈ moduleSyzygy Δ := by
        refine ⟨?_, γ₁, hγ₁, γ₂, hγ₂, hneγ, b₁ - m, hb1_sub, b₂ - m, hb2_sub,
          by omega, by omega⟩
        have heq : γ₁ + (b₁ - m) = σ - m := by omega
        exact heq ▸ Δ.add_mem hγ₁.1 hb1_sub
      exact hmin (σ - m) hsyz_sub m hm_mem hm_pos (by omega)

/-- The effective truncation bound `(c(Γ) - 1)(m(Γ) + 2)` for minimal module generators of
`Γ`-semimodules of colength at most `c(Γ)`. -/
noncomputable def effectiveTruncBound (Γ : AddSubmonoid ℕ) : ℕ :=
  (Γ.numericalConductor - 1) * (Γ.numericalMultiplicity + 2)

/-- Definitional unfolding of `AddSubmonoid.effectiveTruncBound`. -/
theorem effectiveTruncBound_def (Γ : AddSubmonoid ℕ) :
    effectiveTruncBound Γ = (Γ.numericalConductor - 1) * (Γ.numericalMultiplicity + 2) :=
  rfl

/-- Diameter bound on minimal module generators: for any proper numerical semigroup `Γ ≠ ⊤`
and any `γ₁, γ₂ ∈ minimalModuleGenerators Δ`, `γ₁ - γ₂ ≤ Γ.numericalConductor - 1`. -/
theorem minimalModuleGenerators_sub_le (hΓ : Γ.IsNumericalSemigroup) (hne : Γ ≠ ⊤)
    (Δ : Semimodule Γ) {γ₁ γ₂ : ℕ}
    (hγ₁ : γ₁ ∈ minimalModuleGenerators Δ) (hγ₂ : γ₂ ∈ minimalModuleGenerators Δ) :
    γ₁ - γ₂ ≤ Γ.numericalConductor - 1 := by
  have hc1 : 1 ≤ Γ.numericalConductor := numericalConductor_pos hΓ hne
  by_contra hgt
  have hge : Γ.numericalConductor ≤ γ₁ - γ₂ := by omega
  have hgΓ : γ₁ - γ₂ ∈ Γ := mem_of_numericalConductor_le hΓ hge
  exact hγ₁.2 γ₂ hγ₂.1 (γ₁ - γ₂) hgΓ (by omega) (by omega)

private lemma numericalMultiplicity_le_numericalConductor (hΓ : Γ.IsNumericalSemigroup)
    (hne : Γ ≠ ⊤) :
    Γ.numericalMultiplicity ≤ Γ.numericalConductor :=
  numericalMultiplicity_le (mem_of_numericalConductor_le hΓ le_rfl)
    (numericalConductor_pos hΓ hne)

/-- Effective Frobenius bound along colength strata: for every `1 ≤ ℓ` and
`Δ ∈ colengthSemimodules Γ ℓ`, `moduleFrobenius Δ ≤ (ℓ - 1) * m(Γ) + (c(Γ) - 1)`. -/
theorem moduleFrobenius_le_effective (hΓ : Γ.IsNumericalSemigroup)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Δ : Semimodule Γ} (hΔ : Δ ∈ colengthSemimodules Γ ℓ) :
    moduleFrobenius Δ ≤ (ℓ - 1) * Γ.numericalMultiplicity + (Γ.numericalConductor - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  rw [Nat.add_sub_cancel_left]
  induction k generalizing Δ with
  | zero =>
    have hΔ1 : Δ ∈ colengthSemimodules Γ 1 := by simpa using hΔ
    rw [colengthSemimodules_one hΓ, Set.mem_singleton_iff] at hΔ1
    subst hΔ1
    have hdiff : (Γ : Set ℕ) \ (Semimodule.maxIdeal Γ : Set ℕ) = {0} := by
      ext x
      simp only [Set.mem_sdiff, SetLike.mem_coe, Semimodule.mem_maxIdeal_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun hx0 ↦ ⟨hx0 ▸ Γ.zero_mem, fun ⟨_, h0⟩ ↦ h0 hx0⟩⟩
      by_contra hx0
      exact hnot ⟨‹x ∈ Γ›, hx0⟩
    rw [moduleFrobenius_def, hdiff, csSup_singleton]
    omega
  | succ k ih =>
    have hΔ' : Δ ∈ colengthSemimodules Γ ((1 + k) + 1) := by
      have h1 : (1 + k) + 1 = 1 + (k + 1) := by omega
      rwa [h1]
    obtain ⟨hne, htop⟩ := nonempty_and_ne_top_of_mem_colength_succ hΓ hΔ'
    have hih := ih (by omega) (mem_colengthSemimodules_insertModuleFrobenius hΓ hΔ')
    let m := Γ.numericalMultiplicity
    let c := Γ.numericalConductor
    let f := moduleFrobenius Δ
    have hm_mem : m ∈ Γ := numericalMultiplicity_mem hΓ
    have hm_pos : 0 < m := numericalMultiplicity_pos hΓ
    by_cases hfm : f < m
    · by_cases hΓtop : Γ = ⊤
      · subst hΓtop
        simp [m] at hfm
        omega
      · have hmc : m ≤ c := numericalMultiplicity_le_numericalConductor hΓ hΓtop
        have h1 : f ≤ c - 1 := by omega
        have h2 : Γ.numericalConductor - 1 ≤
            (k + 1) * Γ.numericalMultiplicity + (Γ.numericalConductor - 1) :=
          Nat.le_add_left _ _
        exact h1.trans h2
    · have hy_notΔ : f - m ∉ Δ := by
        intro hyΔ
        have heq : (f - m) + m = f := by omega
        have hmemΔ : f ∈ Δ := heq ▸ Δ.add_mem hyΔ hm_mem
        exact moduleFrobenius_notMem hΓ hne htop hmemΔ
      by_cases hyΓ : f - m ∈ Γ
      · have hy_diff : f - m ∈ (Γ : Set ℕ) \ (insertModuleFrobenius Δ : Set ℕ) := by
          rw [Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe,
            mem_insertModuleFrobenius_iff hΓ hne htop]
          exact ⟨hyΓ, fun h ↦ by
            rcases h with h1 | h2
            · omega
            · exact hy_notΔ h2⟩
        have hpar_ne : ((insertModuleFrobenius Δ : Semimodule Γ) : Set ℕ).Nonempty := by
          rw [coe_insertModuleFrobenius hΓ hne htop]
          exact ⟨f, Set.mem_insert _ _⟩
        have hy_le : f - m ≤ moduleFrobenius (insertModuleFrobenius Δ) :=
          le_moduleFrobenius hΓ hpar_ne hy_diff.1 hy_diff.2
        have hstep : k * Γ.numericalMultiplicity + (Γ.numericalConductor - 1) +
            Γ.numericalMultiplicity =
            (k + 1) * Γ.numericalMultiplicity + (Γ.numericalConductor - 1) := by
          ring
        dsimp only [f, m, c] at hy_le ⊢
        omega
      · have hy_lt_c : f - m < c := by
          by_contra hge
          exact hyΓ (mem_of_numericalConductor_le hΓ (by omega))
        have hstep : Γ.numericalMultiplicity + (Γ.numericalConductor - 1) ≤
            (k + 1) * Γ.numericalMultiplicity + (Γ.numericalConductor - 1) := by
          have h1 : 1 * Γ.numericalMultiplicity ≤ (k + 1) * Γ.numericalMultiplicity :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        dsimp only [f, m, c] at hy_lt_c ⊢
        omega

private lemma two_le_numericalConductor (hΓ : Γ.IsNumericalSemigroup) (hne : Γ ≠ ⊤) :
    2 ≤ Γ.numericalConductor := by
  have hc1 : 1 ≤ Γ.numericalConductor := numericalConductor_pos hΓ hne
  by_contra hlt
  have hc_eq : Γ.numericalConductor = 1 := by omega
  apply hne
  ext n
  simp only [mem_top, iff_true]
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Γ.zero_mem
  · exact mem_of_numericalConductor_le hΓ (by omega)

private lemma exists_mem_of_colength_le (hΓ : Γ.IsNumericalSemigroup)
    {ℓ : ℕ} {Δ : Semimodule Γ} (hne : (Δ : Set ℕ).Nonempty)
    (hΔ : Δ ∈ colengthSemimodules Γ ℓ) :
    ∃ k ≤ ℓ, k * Γ.numericalMultiplicity ∈ Δ := by
  let m := Γ.numericalMultiplicity
  have hm_mem : m ∈ Γ := numericalMultiplicity_mem hΓ
  have hm_pos : 0 < m := numericalMultiplicity_pos hΓ
  by_contra hall
  push Not at hall
  have hmaps : Set.MapsTo (fun k ↦ k * m) (Set.Iic ℓ) ((Γ : Set ℕ) \ (Δ : Set ℕ)) := by
    intro k hk
    rw [Set.mem_Iic] at hk
    refine ⟨?_, hall k hk⟩
    simpa [smul_eq_mul] using nsmul_mem hm_mem k
  have hinj : Set.InjOn (fun k ↦ k * m) (Set.Iic ℓ) :=
    fun _ _ _ _ hab ↦ Nat.eq_of_mul_eq_mul_right hm_pos hab
  have hfin := finite_diff_of_nonempty hΓ hne
  have hle := Set.ncard_le_ncard_of_injOn (fun k ↦ k * m) hmaps hinj hfin
  rw [ncard_Iic_nat] at hle
  have hcol : ((Γ : Set ℕ) \ (Δ : Set ℕ)).ncard = ℓ := hΔ
  omega

/-- **Effective truncation bound**: for any proper numerical semigroup `Γ ≠ ⊤`, any
`1 ≤ ℓ ≤ Γ.numericalConductor`, any `Δ ∈ colengthSemimodules Γ ℓ`, and any minimal module
generator `γ ∈ minimalModuleGenerators Δ`, we have `γ ≤ effectiveTruncBound Γ`. -/
theorem minimalModuleGenerators_le_effectiveTruncBound (hΓ : Γ.IsNumericalSemigroup)
    (hne : Γ ≠ ⊤) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓc : ℓ ≤ Γ.numericalConductor)
    {Δ : Semimodule Γ} (hΔ : Δ ∈ colengthSemimodules Γ ℓ)
    {γ : ℕ} (hγ : γ ∈ minimalModuleGenerators Δ) :
    γ ≤ effectiveTruncBound Γ := by
  let m := Γ.numericalMultiplicity
  let c := Γ.numericalConductor
  have hc2 : 2 ≤ c := two_le_numericalConductor hΓ hne
  have hmc : m ≤ c := numericalMultiplicity_le_numericalConductor hΓ hne
  have hcolΔ : moduleColength Δ = ℓ := hΔ
  have hneΔ : (Δ : Set ℕ).Nonempty := nonempty_of_moduleColength_pos hΓ (by omega)
  rw [effectiveTruncBound_def]
  rcases lt_or_eq_of_le hmc with hlt | heq
  · obtain ⟨k, hkℓ, hkmΔ⟩ := exists_mem_of_colength_le hΓ hneΔ hΔ
    obtain ⟨γ₀, hγ₀, g, _, hdecomp⟩ := exists_minimalModuleGenerators_add_mem hkmΔ
    have hdiff := minimalModuleGenerators_sub_le hΓ hne Δ hγ hγ₀
    have hkm_le : k * m ≤ c * m := Nat.mul_le_mul_right m (hkℓ.trans hℓc)
    have hexpand : (c - 1) * (m + 2) = (c - 1) * m + 2 * (c - 1) := by ring
    have hcm_eq : c * m = (c - 1) * m + m := by
      have : c = (c - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    dsimp [m, c] at hlt hdiff hkm_le hexpand hcm_eq ⊢
    omega
  · have h0_notΔ : 0 ∉ Δ := by
      intro h0Δ
      have htop : Δ = Semimodule.top Γ := by
        apply SetLike.ext
        intro x
        rw [Semimodule.mem_top]
        refine ⟨fun hx ↦ Δ.subset_semigroup hx, fun hxΓ ↦ ?_⟩
        exact zero_add x ▸ Δ.add_mem h0Δ hxΓ
      subst htop
      simp at hΔ
      omega
    have hex_Ico : ∃ i ∈ Set.Ico c (c + ℓ), i ∈ Δ := by
      by_contra hall
      push Not at hall
      have hsub : insert 0 (Set.Ico c (c + ℓ)) ⊆ (Γ : Set ℕ) \ (Δ : Set ℕ) := by
        rintro x (rfl | hx)
        · exact ⟨Γ.zero_mem, h0_notΔ⟩
        · rw [Set.mem_Ico] at hx
          exact ⟨mem_of_numericalConductor_le hΓ hx.1, hall x hx⟩
      have h0_not_Ico : (0 : ℕ) ∉ Set.Ico c (c + ℓ) := by
        simp only [Set.mem_Ico]
        omega
      have hfin_Ico : (Set.Ico c (c + ℓ)).Finite := Set.finite_Ico c (c + ℓ)
      have hncard_Ico : (Set.Ico c (c + ℓ)).ncard = ℓ := by
        have hcoe : (Finset.Ico c (c + ℓ) : Set ℕ) = Set.Ico c (c + ℓ) := Finset.coe_Ico c (c + ℓ)
        rw [← hcoe, Set.ncard_coe_finset, Nat.card_Ico]
        omega
      have hle := Set.ncard_le_ncard hsub (finite_diff_of_nonempty hΓ hneΔ)
      rw [Set.ncard_insert_of_notMem h0_not_Ico hfin_Ico, hncard_Ico] at hle
      have hcol : ((Γ : Set ℕ) \ (Δ : Set ℕ)).ncard = ℓ := hΔ
      omega
    obtain ⟨d, hd_Ico, hdΔ⟩ := hex_Ico
    rw [Set.mem_Ico] at hd_Ico
    obtain ⟨γ₀, hγ₀, _, _, hdecomp⟩ := exists_minimalModuleGenerators_add_mem hdΔ
    have hdiff := minimalModuleGenerators_sub_le hΓ hne Δ hγ hγ₀
    have hquad : 3 * c - 2 ≤ (c - 1) * (c + 2) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hc2
      rw [hk]
      have hmul : (2 + k - 1) * (2 + k + 2) = (k + 1) * (k + 4) := by
        congr 1 <;> omega
      have hsub : 3 * (2 + k) - 2 = 3 * k + 4 := by omega
      rw [hmul, hsub]
      nlinarith
    have hbound_eq : (Γ.numericalConductor - 1) * (Γ.numericalMultiplicity + 2) =
        (Γ.numericalConductor - 1) * (Γ.numericalConductor + 2) := by
      dsimp only [m, c] at heq
      rw [heq]
    dsimp only [m, c] at hc2 hd_Ico hdiff hquad
    omega

end SyzygiesAndTruncation

section ConcreteSemimoduleExamples

private def cuspSemigroup : AddSubmonoid ℕ :=
  closure ({2, 3} : Set ℕ)

private lemma mem_cuspSemigroup_iff {n : ℕ} : n ∈ cuspSemigroup ↔ n ≠ 1 := by
  rw [cuspSemigroup, mem_closure_pair]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨a, b, rfl⟩
    omega
  · intro hn1
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, 0, by omega⟩
    · exact ⟨k - 1, 1, by omega⟩

private lemma isNumericalSemigroup_cuspSemigroup : cuspSemigroup.IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr ⟨2, fun _ hn ↦ mem_cuspSemigroup_iff.mpr (by omega)⟩

private lemma conductor_cuspSemigroup : cuspSemigroup.numericalConductor = 2 := by
  have hF : cuspSemigroup.numericalFrobenius = (1 : ℕ) := by
    rw [numericalFrobenius_eq_natCast_iff]
    exact ⟨by simp [mem_cuspSemigroup_iff], fun k hk ↦ mem_cuspSemigroup_iff.mpr (by omega)⟩
  have h1 := numericalFrobenius_add_one cuspSemigroup
  rw [hF] at h1
  omega

private lemma multiplicity_cuspSemigroup : cuspSemigroup.numericalMultiplicity = 2 := by
  apply le_antisymm
  · exact numericalMultiplicity_le (mem_cuspSemigroup_iff.mpr (by decide)) (by decide)
  · have hpos := numericalMultiplicity_pos isNumericalSemigroup_cuspSemigroup
    have hmem := numericalMultiplicity_mem isNumericalSemigroup_cuspSemigroup
    rw [mem_cuspSemigroup_iff] at hmem
    omega

private lemma minimalModuleGenerators_maxIdeal_cusp :
    minimalModuleGenerators (Semimodule.maxIdeal cuspSemigroup) = {2, 3} := by
  ext x
  simp only [mem_minimalModuleGenerators_iff, Semimodule.mem_maxIdeal_iff,
    mem_cuspSemigroup_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx1, hx0⟩, hmin⟩
    by_contra hnot
    have hx4 : 4 ≤ x := by omega
    exact hmin 2 ⟨by decide, by decide⟩ (x - 2) (by omega) (by omega) (by omega)
  · rintro (rfl | rfl)
    · refine ⟨⟨by decide, by decide⟩, fun y ⟨hy1, hy0⟩ g hg1 hgpos hyg ↦ ?_⟩
      omega
    · refine ⟨⟨by decide, by decide⟩, fun y ⟨hy1, hy0⟩ g hg1 hgpos hyg ↦ ?_⟩
      omega

/-- The effective truncation bound for `⟨2, 3⟩` is `(2 - 1) * (2 + 2) = 4`. -/
example : effectiveTruncBound cuspSemigroup = 4 := by
  rw [effectiveTruncBound_def, conductor_cuspSemigroup, multiplicity_cuspSemigroup]

/-- The minimal module generators of the maximal ideal of `⟨2, 3⟩` are `{2, 3}`. -/
example : minimalModuleGenerators (Semimodule.maxIdeal cuspSemigroup) = {2, 3} :=
  minimalModuleGenerators_maxIdeal_cusp

/-- The syzygy module of the maximal ideal of `⟨2, 3⟩` contains `5 = 2 + 3 = 3 + 2`. -/
example : 5 ∈ moduleSyzygy (Semimodule.maxIdeal cuspSemigroup) := by
  rw [mem_moduleSyzygy_iff, minimalModuleGenerators_maxIdeal_cusp]
  exact ⟨⟨mem_cuspSemigroup_iff.mpr (by decide), by decide⟩,
    2, by simp, 3, by simp, by decide,
    3, mem_cuspSemigroup_iff.mpr (by decide),
    2, mem_cuspSemigroup_iff.mpr (by decide), rfl, rfl⟩

end ConcreteSemimoduleExamples

end AddSubmonoid
