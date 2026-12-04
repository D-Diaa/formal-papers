module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Invariant Systems of Representatives and Orbit-Coset Inequalities

This module develops Klyachko–Luneva's group-action symmetrization theory for systems of
representatives via B. H. Neumann's coset-covering theorems (`Mathlib.GroupTheory.CosetCover`),
alongside the weighted single-function orbit-covering inequality:

1. **Invariant families and systems of representatives**: `PaperLib.MulAction.IsInvariantFamily`,
   `PaperLib.MulAction.IsSystemOfRep`, `PaperLib.MulAction.IsInvariantSystemOfRep`,
   `PaperLib.MulAction.IsMinCardSystemOfRep`, `PaperLib.MulAction.IsMinCardInvariantSystemOfRep`,
   and `PaperLib.MulAction.maxCard` with complete `_def`/`_iff` APIs.
2. **Orbit-covering inequality and weighted orbit inequality**:
   `PaperLib.MulAction.one_le_sum_orbit_ncard_inter_div` (and its `Fin n`-indexed form
   `PaperLib.MulAction.one_le_sum_fin_orbit_ncard_inter_div`), proving
   `1 ≤ ∑ i, |F ∩ V_i| * |X ∩ V_i| / |V_i|` (with `1 / ∞ = 0`), together with the weighted
   single-function inequality `PaperLib.MulAction.one_le_sum_orbit_weighted` and its transitive
   specialization `PaperLib.MulAction.natCard_le_card_mul_sum_of_isPretransitive`.
3. **Explicit orbit-union symmetrization and extremal orbit equalities**:
   `PaperLib.MulAction.explicitInvariantRep`,
   `PaperLib.MulAction.exists_invariantSystemOfRep_ncard_le` (Klyachko–Luneva symmetrization
   theorem), `PaperLib.MulAction.finite_orbit_of_inter_isMinCardSystemOfRep`,
   `PaperLib.MulAction.ncard_orbit_eq_maxCard_mul_inter_of_eq`,
   `PaperLib.MulAction.sUnion_subset_orbits_of_eq`, and
   `PaperLib.MulAction.exists_subset_orbit_of_eq`.
4. **Concrete non-vacuity and sharpness witnesses**: an equality-attainment witness on `Fin 3` and
   a private infinite-orbit witness on `ℤ ⊕ Unit`.

## Main declarations

- `PaperLib.MulAction.IsInvariantFamily`, `PaperLib.MulAction.IsSystemOfRep`,
  `PaperLib.MulAction.IsInvariantSystemOfRep`, `PaperLib.MulAction.IsMinCardSystemOfRep`,
  `PaperLib.MulAction.IsMinCardInvariantSystemOfRep`, `PaperLib.MulAction.maxCard`.
- `PaperLib.MulAction.one_le_sum_orbit_ncard_inter_div`,
  `PaperLib.MulAction.one_le_sum_fin_orbit_ncard_inter_div`,
  `PaperLib.MulAction.one_le_sum_orbit_weighted`,
  `PaperLib.MulAction.natCard_le_card_mul_sum_of_isPretransitive`.
- `PaperLib.MulAction.explicitInvariantRep`, `PaperLib.MulAction.smul_explicitInvariantRep`,
  `PaperLib.MulAction.explicitInvariantRep_finite`,
  `PaperLib.MulAction.ncard_explicitInvariantRep_inter_orbit_le`,
  `PaperLib.MulAction.ncard_explicitInvariantRep_le`,
  `PaperLib.MulAction.isSystemOfRep_explicitInvariantRep`,
  `PaperLib.MulAction.exists_invariantSystemOfRep_ncard_le`.
- `PaperLib.MulAction.finite_orbit_of_inter_isMinCardSystemOfRep`,
  `PaperLib.MulAction.ncard_orbit_eq_maxCard_mul_inter_of_eq`,
  `PaperLib.MulAction.sUnion_subset_orbits_of_eq`,
  `PaperLib.MulAction.exists_subset_orbit_of_eq`.
- `PaperLib.MulAction.exists_sharp_invariantSystemOfRep_fin_three`.
-/

public section

open scoped Pointwise

namespace PaperLib.MulAction

open _root_.MulAction

/-! ### 1. Invariant Families and Systems of Representatives -/

section Defs

variable (G : Type*) [Group G] {U : Type*} [MulAction G U]

private lemma orbMk_eq_iff {u v : U} :
    (Quotient.mk (orbitRel G U) u : orbitRel.Quotient G U) = Quotient.mk (orbitRel G U) v ↔
      ∃ g : G, g • v = u :=
  Quotient.eq.trans orbitRel_apply

private lemma mem_orbit_orbMk_iff {u : U} {ω : orbitRel.Quotient G U} :
    u ∈ ω.orbit ↔ (Quotient.mk (orbitRel G U) u : orbitRel.Quotient G U) = ω :=
  orbitRel.Quotient.mem_orbit

private lemma orbMk_smul (g : G) (u : U) :
    (Quotient.mk (orbitRel G U) (g • u) : orbitRel.Quotient G U) =
      Quotient.mk (orbitRel G U) u :=
  Quotient.sound (orbitRel_apply.mpr ⟨g, rfl⟩)

/-- A family `ℱ : Set (Set U)` is `G`-invariant if `g • F ∈ ℱ` for every `F ∈ ℱ` and `g : G`. -/
def IsInvariantFamily (ℱ : Set (Set U)) : Prop :=
  ∀ F ∈ ℱ, ∀ g : G, g • F ∈ ℱ

/-- Definitional expansion of `PaperLib.MulAction.IsInvariantFamily`. -/
theorem isInvariantFamily_def (ℱ : Set (Set U)) :
    IsInvariantFamily G ℱ = ∀ F ∈ ℱ, ∀ g : G, g • F ∈ ℱ := by rfl

/-- Characterization of `PaperLib.MulAction.IsInvariantFamily`. -/
@[grind =]
theorem isInvariantFamily_iff {ℱ : Set (Set U)} :
    IsInvariantFamily G ℱ ↔ ∀ F ∈ ℱ, ∀ g : G, g • F ∈ ℱ := Iff.rfl

variable {G}

/-- A set `X : Set U` is a system of representatives for `ℱ : Set (Set U)` if `X ∩ F` is nonempty
for every `F ∈ ℱ`. -/
def IsSystemOfRep (ℱ : Set (Set U)) (X : Set U) : Prop :=
  ∀ F ∈ ℱ, (X ∩ F).Nonempty

/-- Definitional expansion of `PaperLib.MulAction.IsSystemOfRep`. -/
theorem isSystemOfRep_def (ℱ : Set (Set U)) (X : Set U) :
    IsSystemOfRep ℱ X = ∀ F ∈ ℱ, (X ∩ F).Nonempty := by rfl

/-- Characterization of `PaperLib.MulAction.IsSystemOfRep`. -/
@[grind =]
theorem isSystemOfRep_iff {ℱ : Set (Set U)} {X : Set U} :
    IsSystemOfRep ℱ X ↔ ∀ F ∈ ℱ, (X ∩ F).Nonempty := Iff.rfl

variable (G)

/-- A set `Y : Set U` is a `G`-invariant system of representatives for `ℱ` if `g • Y = Y` for all
`g : G` and `Y` meets every `F ∈ ℱ`. -/
def IsInvariantSystemOfRep (ℱ : Set (Set U)) (Y : Set U) : Prop :=
  (∀ g : G, g • Y = Y) ∧ IsSystemOfRep ℱ Y

/-- Definitional expansion of `PaperLib.MulAction.IsInvariantSystemOfRep`. -/
theorem isInvariantSystemOfRep_def (ℱ : Set (Set U)) (Y : Set U) :
    IsInvariantSystemOfRep G ℱ Y = ((∀ g : G, g • Y = Y) ∧ IsSystemOfRep ℱ Y) := by rfl

/-- Characterization of `PaperLib.MulAction.IsInvariantSystemOfRep`. -/
@[grind =]
theorem isInvariantSystemOfRep_iff {ℱ : Set (Set U)} {Y : Set U} :
    IsInvariantSystemOfRep G ℱ Y ↔ (∀ g : G, g • Y = Y) ∧ IsSystemOfRep ℱ Y := Iff.rfl

/-- A set `Y : Set U` is `G`-invariant (`∀ g : G, g • Y = Y`) iff it is closed under `g • ·`. -/
theorem forall_smul_set_eq_iff {Y : Set U} :
    (∀ g : G, g • Y = Y) ↔ ∀ (g : G) {y : U}, y ∈ Y → g • y ∈ Y := by
  constructor
  · intro h g y hy
    rw [← h g]
    exact Set.smul_mem_smul_set hy
  · intro h g
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact h g hx
    · intro hy
      refine ⟨g⁻¹ • y, h g⁻¹ hy, smul_inv_smul g y⟩

/-- A `G`-invariant set `Y` is a union of the `G`-orbits it meets. -/
theorem eq_biUnion_orbit_of_smul_eq {Y : Set U} (hY : ∀ g : G, g • Y = Y) :
    Y = ⋃ ω ∈ {ω : orbitRel.Quotient G U | (Y ∩ ω.orbit).Nonempty}, ω.orbit := by
  have hmem := (forall_smul_set_eq_iff G).mp hY
  ext y
  constructor
  · intro hy
    refine Set.mem_iUnion₂.mpr ⟨Quotient.mk (orbitRel G U) y,
      ⟨y, hy, (mem_orbit_orbMk_iff G).mpr rfl⟩, (mem_orbit_orbMk_iff G).mpr rfl⟩
  · intro hy
    rcases Set.mem_iUnion₂.mp hy with ⟨ω, ⟨z, hzY, hzω⟩, hyω⟩
    have hq : (Quotient.mk (orbitRel G U) y : orbitRel.Quotient G U) =
        Quotient.mk (orbitRel G U) z :=
      ((mem_orbit_orbMk_iff G).mp hyω).trans ((mem_orbit_orbMk_iff G).mp hzω).symm
    obtain ⟨g, rfl⟩ := (orbMk_eq_iff G).mp hq
    exact hmem g hzY

variable {G}

/-- A finite system of representatives `X` has minimum cardinality for `ℱ` if no finite system of
representatives `X'` has strictly smaller cardinality. -/
def IsMinCardSystemOfRep (ℱ : Set (Set U)) (X : Set U) : Prop :=
  IsSystemOfRep ℱ X ∧ X.Finite ∧ ∀ X' : Set U, IsSystemOfRep ℱ X' → X'.Finite → X.ncard ≤ X'.ncard

/-- Definitional expansion of `PaperLib.MulAction.IsMinCardSystemOfRep`. -/
theorem isMinCardSystemOfRep_def (ℱ : Set (Set U)) (X : Set U) :
    IsMinCardSystemOfRep ℱ X =
      (IsSystemOfRep ℱ X ∧ X.Finite ∧
        ∀ X' : Set U, IsSystemOfRep ℱ X' → X'.Finite → X.ncard ≤ X'.ncard) := by rfl

/-- Characterization of `PaperLib.MulAction.IsMinCardSystemOfRep`. -/
@[grind =]
theorem isMinCardSystemOfRep_iff {ℱ : Set (Set U)} {X : Set U} :
    IsMinCardSystemOfRep ℱ X ↔
      IsSystemOfRep ℱ X ∧ X.Finite ∧
        ∀ X' : Set U, IsSystemOfRep ℱ X' → X'.Finite → X.ncard ≤ X'.ncard := Iff.rfl

variable (G)

/-- A finite `G`-invariant system of representatives `Y` has minimum cardinality among finite
`G`-invariant systems of representatives for `ℱ`. -/
def IsMinCardInvariantSystemOfRep (ℱ : Set (Set U)) (Y : Set U) : Prop :=
  IsInvariantSystemOfRep G ℱ Y ∧ Y.Finite ∧
    ∀ Y' : Set U, IsInvariantSystemOfRep G ℱ Y' → Y'.Finite → Y.ncard ≤ Y'.ncard

/-- Definitional expansion of `PaperLib.MulAction.IsMinCardInvariantSystemOfRep`. -/
theorem isMinCardInvariantSystemOfRep_def (ℱ : Set (Set U)) (Y : Set U) :
    IsMinCardInvariantSystemOfRep G ℱ Y =
      (IsInvariantSystemOfRep G ℱ Y ∧ Y.Finite ∧
        ∀ Y' : Set U, IsInvariantSystemOfRep G ℱ Y' → Y'.Finite → Y.ncard ≤ Y'.ncard) := by rfl

/-- Characterization of `PaperLib.MulAction.IsMinCardInvariantSystemOfRep`. -/
@[grind =]
theorem isMinCardInvariantSystemOfRep_iff {ℱ : Set (Set U)} {Y : Set U} :
    IsMinCardInvariantSystemOfRep G ℱ Y ↔
      IsInvariantSystemOfRep G ℱ Y ∧ Y.Finite ∧
        ∀ Y' : Set U, IsInvariantSystemOfRep G ℱ Y' → Y'.Finite → Y.ncard ≤ Y'.ncard := Iff.rfl

variable {G}

/-- The supremum `sSup (Set.ncard '' ℱ)` of cardinalities of sets in `ℱ` (equal to `0` when `ℱ` is
empty or unbounded). -/
noncomputable def maxCard (ℱ : Set (Set U)) : ℕ :=
  sSup (Set.ncard '' ℱ)

/-- Definitional expansion of `PaperLib.MulAction.maxCard`. -/
theorem maxCard_def (ℱ : Set (Set U)) : maxCard ℱ = sSup (Set.ncard '' ℱ) := by rfl

/-- When cardinalities in `ℱ` are bounded above by `B`, every `F ∈ ℱ` satisfies
`F.ncard ≤ maxCard ℱ`. -/
theorem ncard_le_maxCard {ℱ : Set (Set U)} {B : ℕ} (hbdd : ∀ F ∈ ℱ, F.ncard ≤ B)
    {F : Set U} (hF : F ∈ ℱ) : F.ncard ≤ maxCard ℱ := by
  refine le_csSup ⟨B, ?_⟩ ⟨F, hF, rfl⟩
  rintro n ⟨F', hF', rfl⟩
  exact hbdd F' hF'

/-- If `ℱ` is nonempty and every member has cardinality at most `B`, then `maxCard ℱ` is attained
by some `F ∈ ℱ`. -/
theorem exists_ncard_eq_maxCard {ℱ : Set (Set U)} (hne : ℱ.Nonempty) {B : ℕ}
    (hbdd : ∀ F ∈ ℱ, F.ncard ≤ B) : ∃ F ∈ ℱ, F.ncard = maxCard ℱ := by
  have hne_im : (Set.ncard '' ℱ).Nonempty := hne.image Set.ncard
  have hbdd_im : BddAbove (Set.ncard '' ℱ) := ⟨B, by rintro n ⟨F, hF, rfl⟩; exact hbdd F hF⟩
  obtain ⟨F, hF, hFcard⟩ := Nat.sSup_mem hne_im hbdd_im
  exact ⟨F, hF, hFcard⟩

end Defs

/-! ### 2. Orbit-Covering Inequality and Weighted Orbit Inequality -/

section OrbitInequalities

private lemma finite_iUnion_finite_orbits (G : Type*) [Group G] {U : Type*} [MulAction G U]
    {X : Set U} (hX_fin : X.Finite) :
    (⋃ ω ∈ {ω : orbitRel.Quotient G U |
        (X ∩ ω.orbit).Nonempty ∧ ω.orbit.Finite}, ω.orbit).Finite := by
  classical
  have hsub : {ω : orbitRel.Quotient G U | (X ∩ ω.orbit).Nonempty ∧ ω.orbit.Finite} ⊆
      (fun x ↦ (Quotient.mk (orbitRel G U) x : orbitRel.Quotient G U)) '' X := by
    rintro ω ⟨⟨x, hx, hxω⟩, _⟩
    exact ⟨x, hx, (mem_orbit_orbMk_iff G).mp hxω⟩
  refine ((hX_fin.image _).subset hsub).biUnion fun _ hω ↦ hω.2

variable {G : Type*} [Group G] {U : Type*} [MulAction G U]

private lemma stabilizer_index_eq_natCard_orbit (u : U) :
    (stabilizer G u).index =
      Nat.card (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) u)) := by
  rw [Subgroup.index, orbitRel.Quotient.orbit_mk]
  exact (Nat.card_congr (orbitEquivQuotientStabilizer G u)).symm

private lemma ncard_biUnion_orbit_inter {A : Set U} (hA : A.Finite)
    (S : Finset (orbitRel.Quotient G U))
    (hS : ∀ a ∈ A, (Quotient.mk (orbitRel G U) a : orbitRel.Quotient G U) ∈ S) :
    A.ncard = ∑ ω ∈ S, (A ∩ ω.orbit).ncard := by
  classical
  let q : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  let A_fs : Finset U := hA.toFinset
  have hA_eq : A_fs = S.biUnion (fun ω ↦ A_fs.filter (fun a ↦ q a = ω)) := by
    ext a
    simp only [A_fs, hA.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ha ↦ ⟨q a, hS a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ ↦ ha⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (orbitRel.Quotient G U))
      (fun ω ↦ A_fs.filter (fun a ↦ q a = ω)) := by
    intro ω₁ _ ω₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hne (((Finset.mem_filter.mp ha₁).2).symm.trans (Finset.mem_filter.mp ha₂).2)
  have hcard : A_fs.card = ∑ ω ∈ S, (A_fs.filter (fun a ↦ q a = ω)).card := by
    conv_lhs => rw [hA_eq, Finset.card_biUnion hdisj]
  rw [← Set.ncard_coe_finset A_fs, Set.Finite.coe_toFinset] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, A_fs, hA.mem_toFinset,
    Set.mem_inter_iff, mem_orbit_orbMk_iff G, q]

/-- **Klyachko–Luneva Orbit-Covering Inequality**: if `ℱ` is a `G`-invariant family of subsets of
`U`, `X` is a finite system of representatives for `ℱ`, `F ∈ ℱ` is finite, and `S` is a finset of
`G`-orbits containing every orbit meeting `F`, then
`1 ≤ ∑ ω ∈ S, |F ∩ ω| * |X ∩ ω| / |ω|`, where `1 / ∞ = 0` (`Nat.card ω.orbit = 0`). -/
theorem one_le_sum_orbit_ncard_inter_div {ℱ : Set (Set U)} (hinv : IsInvariantFamily G ℱ)
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsSystemOfRep ℱ X) {F : Set U} (hF : F ∈ ℱ)
    (hF_fin : F.Finite) (S : Finset (orbitRel.Quotient G U))
    (hS : ∀ f ∈ F, (Quotient.mk (orbitRel G U) f : orbitRel.Quotient G U) ∈ S) :
    (1 : ℚ) ≤ ∑ ω ∈ S,
      ((F ∩ ω.orbit).ncard : ℚ) * ((X ∩ ω.orbit).ncard : ℚ) / (Nat.card ω.orbit : ℚ) := by
  classical
  let q : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  let F_fs : Finset U := hF_fin.toFinset
  let X_fs : Finset U := hX_fin.toFinset
  let P : Finset (U × U) := (F_fs ×ˢ X_fs).filter (fun p ↦ q p.1 = q p.2)
  have hcov : ⋃ p ∈ P, (if h : ∃ g : G, g • p.1 = p.2 then h.choose else (1 : G)) •
      (stabilizer G p.1 : Set G) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    obtain ⟨x, hxX, hxgF⟩ := hX_rep (g • F) (hinv F hF g)
    obtain ⟨f, hfF, rfl⟩ := Set.mem_smul_set.mp hxgF
    have hq : q f = q (g • f) := (orbMk_smul G g f).symm
    have hp : (f, g • f) ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hF_fin.mem_toFinset.mpr hfF, hX_fin.mem_toFinset.mpr hxX⟩, hq⟩
    refine Set.mem_iUnion₂.mpr ⟨(f, g • f), hp, ?_⟩
    have hex : ∃ g₀ : G, g₀ • f = g • f := ⟨g, rfl⟩
    rw [dite_eq_left hex, Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, smul_eq_mul,
      mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hex.choose_spec]
  have hineq := Subgroup.one_le_sum_inv_index_of_leftCoset_cover hcov
  have hsum_eq : ∑ p ∈ P, ((stabilizer G p.1).index : ℚ)⁻¹ =
      ∑ ω ∈ S, ((F ∩ ω.orbit).ncard : ℚ) * ((X ∩ ω.orbit).ncard : ℚ) /
        (Nat.card ω.orbit : ℚ) := by
    have hrewrite : ∑ p ∈ P, ((stabilizer G p.1).index : ℚ)⁻¹ =
        ∑ p ∈ P, (Nat.card (q p.1).orbit : ℚ)⁻¹ :=
      Finset.sum_congr rfl fun p _ ↦ by rw [stabilizer_index_eq_natCard_orbit]
    have hmaps : Set.MapsTo (fun p : U × U ↦ q p.1) P S := fun p hp ↦
      hS p.1 (hF_fin.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    rw [hrewrite, ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun p ↦ (Nat.card (q p.1).orbit : ℚ)⁻¹)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hfib : P.filter (fun p ↦ q p.1 = ω) =
        F_fs.filter (fun f ↦ q f = ω) ×ˢ X_fs.filter (fun x ↦ q x = ω) := by
      ext ⟨f, x⟩
      simp only [P, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hf, hx⟩, hqx⟩, hqw⟩
        exact ⟨⟨hf, hqw⟩, ⟨hx, hqx.symm.trans hqw⟩⟩
      · rintro ⟨⟨hf, hqw⟩, ⟨hx, hqxw⟩⟩
        exact ⟨⟨⟨hf, hx⟩, hqw.trans hqxw.symm⟩, hqw⟩
    have hconst : ∑ p ∈ P.filter (fun p ↦ q p.1 = ω), (Nat.card (q p.1).orbit : ℚ)⁻¹ =
        ∑ _p ∈ P.filter (fun p ↦ q p.1 = ω), (Nat.card ω.orbit : ℚ)⁻¹ :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, hfib, nsmul_eq_mul, Finset.card_product]
    have hFcard : (F_fs.filter (fun f ↦ q f = ω)).card = (F ∩ ω.orbit).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext f
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_orbit_orbMk_iff G,
        F_fs, q, Set.Finite.mem_toFinset]
    have hXcard : (X_fs.filter (fun x ↦ q x = ω)).card = (X ∩ ω.orbit).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_orbit_orbMk_iff G,
        X_fs, q, Set.Finite.mem_toFinset]
    rw [hFcard, hXcard, Nat.cast_mul, div_eq_mul_inv]
  linarith

/-- `Fin n`-indexed form of the Klyachko–Luneva orbit-covering inequality matching a family of
pairwise distinct orbits `V : Fin n → orbitRel.Quotient G U` meeting `F`. -/
theorem one_le_sum_fin_orbit_ncard_inter_div {ℱ : Set (Set U)} (hinv : IsInvariantFamily G ℱ)
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsSystemOfRep ℱ X) {F : Set U} (hF : F ∈ ℱ)
    (hF_fin : F.Finite) {n : ℕ} (V : Fin n → orbitRel.Quotient G U)
    (hV_inj : Function.Injective V) (hV_cov : ∀ f ∈ F, ∃ i : Fin n, f ∈ (V i).orbit) :
    (1 : ℚ) ≤ ∑ i : Fin n,
      ((F ∩ (V i).orbit).ncard : ℚ) * ((X ∩ (V i).orbit).ncard : ℚ) /
        (Nat.card (V i).orbit : ℚ) := by
  classical
  let S : Finset (orbitRel.Quotient G U) := Finset.univ.image V
  have hineq := one_le_sum_orbit_ncard_inter_div hinv hX_fin hX_rep hF hF_fin S fun f hf ↦ by
    obtain ⟨i, hi⟩ := hV_cov f hf
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ((mem_orbit_orbMk_iff G).mp hi).symm⟩
  simpa [S, Finset.sum_image (fun i _ j _ hij ↦ hV_inj hij)] using hineq

private lemma normal_ker_finiteIndex_of_finite_invariant {U₁ : Set U} (hU₁_fin : U₁.Finite)
    (hU₁_inv : ∀ g : G, g • U₁ = U₁) :
    (⨅ u ∈ hU₁_fin.toFinset, stabilizer G u).FiniteIndex := by
  classical
  have hfin_idx : ∀ u ∈ hU₁_fin.toFinset, (stabilizer G u).FiniteIndex := fun u hu ↦ by
    have huU₁ : u ∈ U₁ := hU₁_fin.mem_toFinset.mp hu
    have horb_sub : orbit G u ⊆ U₁ := by
      rintro _ ⟨g, rfl⟩
      rw [← hU₁_inv g]
      exact Set.smul_mem_smul_set huU₁
    have : Finite (orbit G u) := (hU₁_fin.subset horb_sub).to_subtype
    have : Finite (G ⧸ stabilizer G u) :=
      Finite.of_equiv (orbit G u) (orbitEquivQuotientStabilizer G u)
    exact Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finiteIndex_iInf' (stabilizer G) hfin_idx

private lemma restrict_weighted_rep_to_finite_orbits [DecidableEq U] (X : Finset U) (f : U → ℚ)
    (hf_supp : (Function.support f).Finite) (hf_rep : ∀ g : G, (1 : ℚ) ≤ ∑ x ∈ X, f (g • x)) :
    let U₁ : Set U := ⋃ ω ∈ {ω : orbitRel.Quotient G U |
        ((X : Set U) ∩ ω.orbit).Nonempty ∧ ω.orbit.Finite}, ω.orbit
    let hU₁_fin : U₁.Finite := finite_iUnion_finite_orbits G X.finite_toSet
    ∀ g : G, (1 : ℚ) ≤ ∑ x ∈ X.filter (fun x ↦ x ∈ hU₁_fin.toFinset), f (g • x) := by
  classical
  intro U₁ hU₁_fin g₀
  have hU₁_inv : ∀ g : G, g • U₁ = U₁ :=
    (forall_smul_set_eq_iff G).mpr fun g' y hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨ω, hω, hyω⟩
      refine Set.mem_iUnion₂.mpr ⟨ω, hω, (mem_orbit_orbMk_iff G).mpr ?_⟩
      rw [orbMk_smul]
      exact (mem_orbit_orbMk_iff G).mp hyω
  let N : Subgroup G := ⨅ u ∈ hU₁_fin.toFinset, stabilizer G u
  have hN_fi : N.FiniteIndex := normal_ker_finiteIndex_of_finite_invariant hU₁_fin hU₁_inv
  let X₁ : Finset U := X.filter (fun x ↦ x ∈ hU₁_fin.toFinset)
  by_contra! hlt
  let X₂ : Finset U := X.filter (fun x ↦ x ∉ hU₁_fin.toFinset)
  let S₂ : Finset U := hf_supp.toFinset.filter (fun u ↦ u ∉ hU₁_fin.toFinset)
  let pairs : Finset (U × U) := (X₂ ×ˢ S₂).filter (fun p ↦ ∃ g : G, g • p.1 = p.2)
  have hsub_coset : g₀ • (N : Set G) ⊆ ⋃ p ∈ pairs,
      (if h : ∃ g : G, g • p.1 = p.2 then h.choose else (1 : G)) •
        (stabilizer G p.1 : Set G) := by
    intro h hh
    rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, smul_eq_mul] at hh
    let n : G := g₀⁻¹ * h
    have hnN : n ∈ N := hh
    have hgn : g₀ * n = h := mul_inv_cancel_left g₀ h
    rw [← hgn]
    have hconst : ∑ x ∈ X₁, f ((g₀ * n) • x) = ∑ x ∈ X₁, f (g₀ • x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxU₁ : x ∈ hU₁_fin.toFinset := (Finset.mem_filter.mp hx).2
      have hN_le : N ≤ stabilizer G x := iInf₂_le x hxU₁
      have hnx : n • x = x := hN_le hnN
      rw [mul_smul, hnx]
    have htot := hf_rep (g₀ * n)
    have hsplit : ∑ x ∈ X, f ((g₀ * n) • x) =
        ∑ x ∈ X₁, f ((g₀ * n) • x) + ∑ x ∈ X₂, f ((g₀ * n) • x) := by
      simpa [X₁, X₂] using (Finset.sum_filter_add_sum_filter_not X
        (fun x ↦ x ∈ hU₁_fin.toFinset) (fun x ↦ f ((g₀ * n) • x))).symm
    have hX₂_pos : 0 < ∑ x ∈ X₂, f ((g₀ * n) • x) := by linarith
    obtain ⟨x, hxX₂, hfx_pos⟩ : ∃ x ∈ X₂, 0 < f ((g₀ * n) • x) := by
      by_contra! hzero
      have : ∑ x ∈ X₂, f ((g₀ * n) • x) ≤ 0 := Finset.sum_nonpos fun x hx ↦ hzero x hx
      linarith
    have hsupp_mem : (g₀ * n) • x ∈ hf_supp.toFinset :=
      hf_supp.mem_toFinset.mpr (Function.mem_support.mpr hfx_pos.ne')
    have hx_notU₁ : x ∉ U₁ := fun hxU₁ ↦
      (Finset.mem_filter.mp hxX₂).2 (hU₁_fin.mem_toFinset.mpr hxU₁)
    have hgnx_notU₁ : (g₀ * n) • x ∉ U₁ := by
      intro hmem
      have : (g₀ * n)⁻¹ • ((g₀ * n) • x) ∈ U₁ := by
        rw [← hU₁_inv (g₀ * n)⁻¹]
        exact Set.smul_mem_smul_set hmem
      rw [inv_smul_smul] at this
      exact hx_notU₁ this
    have hp_mem : (x, (g₀ * n) • x) ∈ pairs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX₂, ?_⟩, ⟨g₀ * n, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨hsupp_mem, fun hc ↦ hgnx_notU₁ (hU₁_fin.mem_toFinset.mp hc)⟩
    refine Set.mem_iUnion₂.mpr ⟨(x, (g₀ * n) • x), hp_mem, ?_⟩
    have hex : ∃ g : G, g • x = (g₀ * n) • x := ⟨g₀ * n, rfl⟩
    rw [dite_eq_left hex, Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, smul_eq_mul,
      mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hex.choose_spec]
  have hinf_idx : ∀ p ∈ pairs, ¬ (stabilizer G p.1).FiniteIndex := by
    intro p hp hfi
    have hp_x : p.1 ∈ X := (Finset.mem_filter.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp hp).1).1).1
    have hp_notU₁ : p.1 ∉ hU₁_fin.toFinset := (Finset.mem_filter.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp hp).1).1).2
    have horb_fin : (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) p.1)).Finite := by
      rw [orbitRel.Quotient.orbit_mk]
      have : Finite (G ⧸ stabilizer G p.1) := Subgroup.finite_quotient_of_finiteIndex
      have : Finite (orbit G p.1) :=
        Finite.of_equiv (G ⧸ stabilizer G p.1) (orbitEquivQuotientStabilizer G p.1).symm
      exact Set.toFinite _
    apply hp_notU₁
    rw [hU₁_fin.mem_toFinset]
    exact Set.mem_iUnion₂.mpr ⟨Quotient.mk (orbitRel G U) p.1,
      ⟨⟨p.1, hp_x, (mem_orbit_orbMk_iff G).mpr rfl⟩, horb_fin⟩,
      (mem_orbit_orbMk_iff G).mpr rfl⟩
  let Q := G ⧸ N
  have hQ_fin : Fintype Q := Subgroup.fintypeOfIndexNeZero hN_fi.index_ne_zero
  let Q_other : Finset Q := Finset.univ.filter (· ≠ (g₀ : Q))
  let I : Type _ := Q_other ⊕ pairs
  let gCov : I → G := fun
    | Sum.inl qk => qk.1.out
    | Sum.inr p => if h : ∃ g : G, g • p.1.1 = p.1.2 then h.choose else 1
  let HCov : I → Subgroup G := fun
    | Sum.inl _ => N
    | Sum.inr p => stabilizer G p.1.1
  have hcov_all : ⋃ i ∈ (Finset.univ : Finset I), gCov i • (HCov i : Set G) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    by_cases hg : (g : Q) = (g₀ : Q)
    · have hg_coset : g ∈ g₀ • (N : Set G) := by
        rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, smul_eq_mul, ← QuotientGroup.eq]
        exact hg.symm
      obtain ⟨p, hp, hmem⟩ := Set.mem_iUnion₂.mp (hsub_coset hg_coset)
      exact Set.mem_iUnion₂.mpr ⟨Sum.inr ⟨p, hp⟩, Finset.mem_univ _, hmem⟩
    · refine Set.mem_iUnion₂.mpr ⟨Sum.inl ⟨(g : Q), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hg⟩⟩, Finset.mem_univ _, ?_⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, smul_eq_mul,
        ← QuotientGroup.eq, QuotientGroup.out_eq']
  have hfilt := Subgroup.leftCoset_cover_filter_FiniteIndex hcov_all
  obtain ⟨i, hi, hg₀_mem⟩ := Set.mem_iUnion₂.mp (Set.eq_univ_iff_forall.mp hfilt g₀)
  rcases Finset.mem_filter.mp hi with ⟨_, hfi⟩
  rcases i with ⟨qk, hqk⟩ | ⟨p, hp⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, smul_eq_mul,
      ← QuotientGroup.eq, QuotientGroup.out_eq'] at hg₀_mem
    exact (Finset.mem_filter.mp hqk).2 hg₀_mem
  · exact hinf_idx p hp hfi

private lemma average_weighted_over_finite_quotient (N : Subgroup G)
    [Fintype (G ⧸ N)] (f : U → ℚ) {x : U}
    (horb_fin : (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) x)).Finite)
    (hN_le : N ≤ stabilizer G x) :
    ∑ gq : G ⧸ N, f (gq.out • x) =
      ((Fintype.card (G ⧸ N) : ℚ) /
        (Nat.card (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) x)) : ℚ)) *
        ∑ᶠ u : (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) x)), f u := by
  classical
  let qx : orbitRel.Quotient G U := Quotient.mk (orbitRel G U) x
  let ψ : (G ⧸ N) → qx.orbit := fun gq ↦ Quotient.liftOn' gq
    (fun g : G ↦ (⟨g • x, (mem_orbit_orbMk_iff G).mpr (orbMk_smul G g x)⟩ : qx.orbit))
    fun g₁ g₂ h₁₂ ↦ Subtype.ext <| by
      have hmem : g₁⁻¹ * g₂ ∈ stabilizer G x := hN_le (QuotientGroup.leftRel_apply.mp h₁₂)
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hmem
      exact hmem.symm
  have hψ_mk : ∀ g : G, (ψ (g : G ⧸ N)).1 = g • x := fun _ ↦ rfl
  have hψ_out : ∀ gq : G ⧸ N, gq.out • x = (ψ gq).1 := fun gq ↦ by
    have hq : gq = ((gq.out : G) : G ⧸ N) := (QuotientGroup.out_eq' gq).symm
    conv_rhs => rw [hq]
    rfl
  have hsum_eq : ∑ gq : G ⧸ N, f (gq.out • x) = ∑ gq : G ⧸ N, f (ψ gq).1 :=
    Finset.sum_congr rfl fun gq _ ↦ by rw [hψ_out]
  let u₀ : qx.orbit := ⟨x, (mem_orbit_orbMk_iff G).mpr rfl⟩
  let c : ℕ := (Finset.univ.filter (fun gq : G ⧸ N ↦ ψ gq = u₀)).card
  have hFintype_orb : Fintype qx.orbit := horb_fin.fintype
  have hfib_card : ∀ u : qx.orbit,
      (Finset.univ.filter (fun gq : G ⧸ N ↦ ψ gq = u)).card = c := by
    intro ⟨u, hu⟩
    obtain ⟨g₀, rfl⟩ := (orbMk_eq_iff G).mp ((mem_orbit_orbMk_iff G).mp hu)
    let σ : (G ⧸ N) ≃ (G ⧸ N) := (_root_.MulAction.toPerm g₀ : Equiv.Perm (G ⧸ N))
    refine Finset.card_bij (fun gq _ ↦ σ⁻¹ gq) ?_ ?_ ?_
    · intro gq hgq
      rw [Finset.mem_filter] at hgq ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gq
      have hinv_smul : σ⁻¹ (g : G ⧸ N) = ((g₀⁻¹ * g : G) : G ⧸ N) := rfl
      rw [hinv_smul]
      ext
      rw [hψ_mk (g₀⁻¹ * g), mul_smul]
      exact inv_smul_eq_iff.mpr (congrArg Subtype.val hgq.2)
    · intro a _ b _ hab
      exact σ.symm.injective hab
    · intro gq hgq
      rw [Finset.mem_filter] at hgq
      refine ⟨σ gq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply gq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gq
      have hsmul : σ (g : G ⧸ N) = ((g₀ * g : G) : G ⧸ N) := rfl
      rw [hsmul]
      ext
      rw [hψ_mk (g₀ * g), mul_smul]
      exact congrArg (g₀ • ·) (congrArg Subtype.val hgq.2)
  have hcard_Q : Fintype.card (G ⧸ N) = Nat.card qx.orbit * c := by
    have h1 : (Finset.univ : Finset (G ⧸ N)).card =
        ∑ u : qx.orbit, (Finset.univ.filter (fun gq : G ⧸ N ↦ ψ gq = u)).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_univ] at h1
    rw [h1]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
  have horb_pos : (0 : ℚ) < Nat.card qx.orbit := by
    have : Nonempty qx.orbit := ⟨u₀⟩
    exact_mod_cast Nat.card_pos (α := qx.orbit)
  have hc_eq : (c : ℚ) = (Fintype.card (G ⧸ N) : ℚ) / (Nat.card qx.orbit : ℚ) := by
    have hq_nat : (Fintype.card (G ⧸ N) : ℚ) = (Nat.card qx.orbit : ℚ) * (c : ℚ) := by
      exact_mod_cast hcard_Q
    rw [hq_nat, mul_div_cancel_left₀ _ horb_pos.ne']
  let S_Q : Finset (G ⧸ N) := Finset.univ
  let S_O : Finset qx.orbit := Finset.univ
  have hmaps : Set.MapsTo ψ S_Q S_O := fun _ _ ↦ Finset.mem_univ _
  rw [hsum_eq, ← Finset.sum_fiberwise_of_maps_to hmaps (fun gq ↦ f (ψ gq).1)]
  have hsum_u : ∑ u ∈ S_O, ∑ gq ∈ S_Q.filter (fun gq : G ⧸ N ↦ ψ gq = u), f (ψ gq).1 =
      ∑ u ∈ S_O, (c : ℚ) * f u.1 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcon : ∑ gq ∈ S_Q.filter (fun gq : G ⧸ N ↦ ψ gq = u), f (ψ gq).1 =
        ∑ _gq ∈ S_Q.filter (fun gq : G ⧸ N ↦ ψ gq = u), f u.1 :=
      Finset.sum_congr rfl fun gq hgq ↦ by rw [(Finset.mem_filter.mp hgq).2]
    rw [hcon, Finset.sum_const, hfib_card u, nsmul_eq_mul]
  rw [hsum_u, ← Finset.mul_sum, hc_eq, finsum_eq_sum_of_fintype]

/-- **Weighted Orbit Inequality**: if `X : Finset U` and `f : U → ℚ` is a finitely supported
nonnegative function satisfying `1 ≤ ∑ x ∈ X, f (g • x)` for every `g : G`, then summing the
orbit weights against `|(X : Set U) ∩ ω.orbit| / |ω|` over any finset `S` containing the finite
orbits meeting `X` yields at least `1`. -/
theorem one_le_sum_orbit_weighted (X : Finset U) (f : U → ℚ) (hf_nonneg : ∀ u, 0 ≤ f u)
    (hf_supp : (Function.support f).Finite) (hf_rep : ∀ g : G, (1 : ℚ) ≤ ∑ x ∈ X, f (g • x))
    (S : Finset (orbitRel.Quotient G U))
    (hS : ∀ x ∈ X, (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) x)).Finite →
      (Quotient.mk (orbitRel G U) x : orbitRel.Quotient G U) ∈ S) :
    (1 : ℚ) ≤ ∑ ω ∈ S,
      ((((X : Set U) ∩ ω.orbit).ncard : ℚ) / (Nat.card ω.orbit : ℚ)) *
        ∑ᶠ u : ω.orbit, f u := by
  classical
  let q : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  let U₁ : Set U := ⋃ ω ∈ {ω : orbitRel.Quotient G U |
      ((X : Set U) ∩ ω.orbit).Nonempty ∧ ω.orbit.Finite}, ω.orbit
  have hU₁_fin : U₁.Finite := finite_iUnion_finite_orbits G X.finite_toSet
  have hU₁_inv : ∀ g : G, g • U₁ = U₁ :=
    (forall_smul_set_eq_iff G).mpr fun g' y hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨ω, hω, hyω⟩
      refine Set.mem_iUnion₂.mpr ⟨ω, hω, (mem_orbit_orbMk_iff G).mpr ?_⟩
      rw [orbMk_smul]
      exact (mem_orbit_orbMk_iff G).mp hyω
  let N : Subgroup G := ⨅ u ∈ hU₁_fin.toFinset, stabilizer G u
  have hN_fi : N.FiniteIndex := normal_ker_finiteIndex_of_finite_invariant hU₁_fin hU₁_inv
  let X₁ : Finset U := X.filter (fun x ↦ x ∈ hU₁_fin.toFinset)
  have hX₁_rep : ∀ g : G, (1 : ℚ) ≤ ∑ x ∈ X₁, f (g • x) :=
    restrict_weighted_rep_to_finite_orbits X f hf_supp hf_rep
  let Q := G ⧸ N
  have hQ_fin : Fintype Q := Subgroup.fintypeOfIndexNeZero hN_fi.index_ne_zero
  have hQ_sum : (Fintype.card Q : ℚ) ≤ ∑ x ∈ X₁, ∑ gq : Q, f (gq.out • x) := by
    rw [Finset.sum_comm]
    calc (Fintype.card Q : ℚ) = ∑ _gq : Q, (1 : ℚ) := by simp
      _ ≤ ∑ gq : Q, ∑ x ∈ X₁, f (gq.out • x) := Finset.sum_le_sum fun gq _ ↦ hX₁_rep gq.out
  have hterm : ∀ x ∈ X₁, ∑ gq : Q, f (gq.out • x) =
      ((Fintype.card Q : ℚ) / (Nat.card (q x).orbit : ℚ)) * ∑ᶠ u : (q x).orbit, f u := by
    intro x hx
    have hxU₁ : x ∈ U₁ := hU₁_fin.mem_toFinset.mp (Finset.mem_filter.mp hx).2
    have horb_fin : (q x).orbit.Finite := by
      refine hU₁_fin.subset fun y hy ↦ ?_
      obtain ⟨g, rfl⟩ := (orbMk_eq_iff G).mp ((mem_orbit_orbMk_iff G).mp hy)
      rw [← hU₁_inv g]
      exact Set.smul_mem_smul_set hxU₁
    have hN_le : N ≤ stabilizer G x := iInf₂_le x (hU₁_fin.mem_toFinset.mpr hxU₁)
    exact average_weighted_over_finite_quotient N f horb_fin hN_le
  have hQ_pos : (0 : ℚ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hmaps : Set.MapsTo q X₁ S := by
    intro x hx
    refine hS x (Finset.mem_filter.mp hx).1 ?_
    have hxU₁ : x ∈ U₁ := hU₁_fin.mem_toFinset.mp (Finset.mem_filter.mp hx).2
    refine hU₁_fin.subset fun y hy ↦ ?_
    obtain ⟨g, rfl⟩ := (orbMk_eq_iff G).mp ((mem_orbit_orbMk_iff G).mp hy)
    rw [← hU₁_inv g]
    exact Set.smul_mem_smul_set hxU₁
  have hX₁_bound : ∑ x ∈ X₁,
      ((Fintype.card Q : ℚ) / (Nat.card (q x).orbit : ℚ)) *
        ∑ᶠ u : (q x).orbit, f u ≤
      (Fintype.card Q : ℚ) * ∑ ω ∈ S,
        ((((X : Set U) ∩ ω.orbit).ncard : ℚ) / (Nat.card ω.orbit : ℚ)) *
          ∑ᶠ u : ω.orbit, f u := by
    have hX₁_sum : ∑ x ∈ X₁,
        ((Fintype.card Q : ℚ) / (Nat.card (q x).orbit : ℚ)) *
          ∑ᶠ u : (q x).orbit, f u =
        (Fintype.card Q : ℚ) * ∑ x ∈ X₁,
          ((Nat.card (q x).orbit : ℚ)⁻¹ * ∑ᶠ u : (q x).orbit, f u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [div_eq_mul_inv, mul_assoc]
    rw [hX₁_sum]
    refine mul_le_mul_of_nonneg_left ?_ hQ_pos.le
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun x ↦ (Nat.card (q x).orbit : ℚ)⁻¹ * ∑ᶠ u : (q x).orbit, f u)]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hcon : ∑ x ∈ X₁.filter (fun x ↦ q x = ω),
        ((Nat.card (q x).orbit : ℚ)⁻¹ * ∑ᶠ u : (q x).orbit, f u) =
        (((X₁.filter (fun x ↦ q x = ω)).card : ℚ) / (Nat.card ω.orbit : ℚ)) *
          ∑ᶠ u : ω.orbit, f u := by
      have hc : ∑ x ∈ X₁.filter (fun x ↦ q x = ω),
          ((Nat.card (q x).orbit : ℚ)⁻¹ * ∑ᶠ u : (q x).orbit, f u) =
          ∑ _x ∈ X₁.filter (fun x ↦ q x = ω),
            ((Nat.card ω.orbit : ℚ)⁻¹ * ∑ᶠ u : ω.orbit, f u) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]
    rw [hcon]
    have hXcard : (X.filter (fun x ↦ q x = ω)).card = ((X : Set U) ∩ ω.orbit).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_inter_iff,
        mem_orbit_orbMk_iff G, q]
    have hcard_le : (X₁.filter (fun x ↦ q x = ω)).card ≤ ((X : Set U) ∩ ω.orbit).ncard := by
      rw [← hXcard]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hnonneg_sum : 0 ≤ ∑ᶠ u : ω.orbit, f u := finsum_nonneg fun u ↦ hf_nonneg u.1
    have hnonneg_div : 0 ≤ (Nat.card ω.orbit : ℚ)⁻¹ * ∑ᶠ u : ω.orbit, f u := by positivity
    rw [div_eq_mul_inv, mul_assoc, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hnonneg_div
  have hcomb : (Fintype.card Q : ℚ) ≤
      (Fintype.card Q : ℚ) * ∑ ω ∈ S,
        ((((X : Set U) ∩ ω.orbit).ncard : ℚ) / (Nat.card ω.orbit : ℚ)) *
          ∑ᶠ u : ω.orbit, f u :=
    hQ_sum.trans ((Finset.sum_congr rfl hterm).le.trans hX₁_bound)
  exact le_of_mul_le_mul_left (by rwa [mul_one]) hQ_pos

/-- **Single-Orbit (Transitive) Weighted Symmetrization Bound**: if `G` acts transitively on
a finite set `U` and `f : U → ℚ` is nonnegative with `1 ≤ ∑ x ∈ X, f (g • x)` for all `g : G`,
then `|U| ≤ |X| * ∑ u : U, f u`. -/
theorem natCard_le_card_mul_sum_of_isPretransitive [IsPretransitive G U] [Fintype U]
    (X : Finset U) (f : U → ℚ) (hf_nonneg : ∀ u, 0 ≤ f u)
    (hf_rep : ∀ g : G, (1 : ℚ) ≤ ∑ x ∈ X, f (g • x)) :
    (Fintype.card U : ℚ) ≤ (X.card : ℚ) * ∑ u : U, f u := by
  classical
  rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
  · simp [Fintype.card_eq_zero]
  have hne : Nonempty U := ⟨u₀⟩
  let ω₀ : orbitRel.Quotient G U := Quotient.mk (orbitRel G U) u₀
  have hω₀_univ : ω₀.orbit = Set.univ := by
    change orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) u₀) = Set.univ
    rw [orbitRel.Quotient.orbit_mk]
    exact orbit_eq_univ G u₀
  have hS : ∀ x ∈ X,
      (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) x)).Finite →
      (Quotient.mk (orbitRel G U) x : orbitRel.Quotient G U) ∈ ({ω₀} : Finset _) :=
    fun x _ _ ↦ by
      rw [Finset.mem_singleton]
      exact (orbMk_eq_iff G).mpr (exists_smul_eq G u₀ x)
  have hineq := one_le_sum_orbit_weighted X f hf_nonneg (Set.toFinite _) hf_rep {ω₀} hS
  rw [Finset.sum_singleton] at hineq
  have hcard_le : ((X : Set U) ∩ ω₀.orbit).ncard ≤ X.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard Set.inter_subset_left X.finite_toSet
  have hnatCard : Nat.card ω₀.orbit = Fintype.card U := by
    rw [hω₀_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hfinsum : ∑ᶠ u : ω₀.orbit, f u = ∑ u : U, f u := by
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_bij (fun u _ ↦ u.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun u _ ↦ ⟨⟨u, hω₀_univ ▸ Set.mem_univ u⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hnatCard, hfinsum] at hineq
  have hU_pos : (0 : ℚ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (1 : ℚ) ≤ ((X.card : ℚ) / (Fintype.card U : ℚ)) * ∑ u : U, f u := by
    refine hineq.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun u _ ↦ hf_nonneg u))
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hU_pos.le
  calc (Fintype.card U : ℚ) = (Fintype.card U : ℚ) * 1 := (mul_one _).symm
    _ ≤ (Fintype.card U : ℚ) * (((X.card : ℚ) / (Fintype.card U : ℚ)) * ∑ u : U, f u) :=
      mul_le_mul_of_nonneg_left h1 hU_pos.le
    _ = (X.card : ℚ) * ∑ u : U, f u := by rw [← mul_assoc, mul_div_cancel₀ _ hU_pos.ne']

end OrbitInequalities

/-! ### 3. Explicit Orbit-Union Symmetrization and Extremal Equalities -/

section Symmetrization

/-- The explicit `G`-invariant orbit union attached to a threshold `M : ℕ` and set `X : Set U`:
the union of all finite `G`-orbits `ω` satisfying `|ω| ≤ M * |X ∩ ω|`. -/
def explicitInvariantRep (G : Type*) [Group G] {U : Type*} [MulAction G U]
    (M : ℕ) (X : Set U) : Set U :=
  ⋃ (ω : orbitRel.Quotient G U)
    (_ : ω.orbit.Finite ∧ Nat.card ω.orbit ≤ M * (X ∩ ω.orbit).ncard), ω.orbit

/-- Definitional expansion of `PaperLib.MulAction.explicitInvariantRep`. -/
theorem explicitInvariantRep_def (G : Type*) [Group G] {U : Type*} [MulAction G U]
    (M : ℕ) (X : Set U) :
    explicitInvariantRep G M X =
      ⋃ (ω : orbitRel.Quotient G U)
        (_ : ω.orbit.Finite ∧ Nat.card ω.orbit ≤ M * (X ∩ ω.orbit).ncard), ω.orbit := by rfl

variable {G : Type*} [Group G] {U : Type*} [MulAction G U]

/-- Membership characterization for `PaperLib.MulAction.explicitInvariantRep`. -/
@[grind =]
theorem mem_explicitInvariantRep_iff {M : ℕ} {X : Set U} {u : U} :
    u ∈ explicitInvariantRep G M X ↔
      (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) u)).Finite ∧
        Nat.card (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) u)) ≤
          M * (X ∩ orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) u)).ncard := by
  simp only [explicitInvariantRep, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ω, hcond, huω⟩
    have hq : (Quotient.mk (orbitRel G U) u : orbitRel.Quotient G U) = ω :=
      (mem_orbit_orbMk_iff G).mp huω
    rwa [hq]
  · intro hcond
    exact ⟨Quotient.mk (orbitRel G U) u, hcond, (mem_orbit_orbMk_iff G).mpr rfl⟩

/-- `PaperLib.MulAction.explicitInvariantRep G M X` is `G`-invariant. -/
@[simp, grind =]
theorem smul_explicitInvariantRep (M : ℕ) (X : Set U) (g : G) :
    g • explicitInvariantRep G M X = explicitInvariantRep G M X := by
  refine ((forall_smul_set_eq_iff G).mpr fun g' u hu ↦ ?_) g
  rw [mem_explicitInvariantRep_iff] at hu ⊢
  simpa [orbMk_smul] using hu

/-- On any orbit `ω`, `explicitInvariantRep G M X ∩ ω.orbit` is empty or `ω.orbit` itself, and
always has cardinality at most `M * (X ∩ ω.orbit).ncard`. -/
theorem ncard_explicitInvariantRep_inter_orbit_le (M : ℕ) (X : Set U)
    (ω : orbitRel.Quotient G U) :
    (explicitInvariantRep G M X ∩ ω.orbit).ncard ≤ M * (X ∩ ω.orbit).ncard := by
  by_cases hcond : ω.orbit.Finite ∧ Nat.card ω.orbit ≤ M * (X ∩ ω.orbit).ncard
  · have hinter : explicitInvariantRep G M X ∩ ω.orbit = ω.orbit := by
      ext u
      simp only [Set.mem_inter_iff, and_iff_right_iff_imp]
      intro hu
      rw [mem_explicitInvariantRep_iff, (mem_orbit_orbMk_iff G).mp hu]
      exact hcond
    rw [hinter, Set.ncard_def]
    exact hcond.2
  · have hinter : explicitInvariantRep G M X ∩ ω.orbit = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hcu hu
      rw [mem_explicitInvariantRep_iff, (mem_orbit_orbMk_iff G).mp hu] at hcu
      exact hcond hcu
    simp [hinter]

private lemma mem_image_q_of_mem_explicitInvariantRep {M : ℕ} {X : Set U}
    (hX_fin : X.Finite) {u : U} (hu : u ∈ explicitInvariantRep G M X) :
    ∃ x ∈ X, (Quotient.mk (orbitRel G U) x : orbitRel.Quotient G U) =
      Quotient.mk (orbitRel G U) u := by
  rw [mem_explicitInvariantRep_iff] at hu
  have hpos : 0 < Nat.card (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) u)) := by
    have : Finite (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) u)) := hu.1.to_subtype
    have : Nonempty (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) u)) :=
      (orbitRel.Quotient.nonempty_orbit _).to_subtype
    exact Nat.card_pos
  have hX_pos : 0 < (X ∩ (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) u))).ncard := by
    by_contra! hzero
    have hzero' : (X ∩ (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) u))).ncard = 0 :=
      Nat.le_zero.mp hzero
    have hcard_le :
        Nat.card (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) u)) ≤ 0 := by
      have h2 := hu.2
      rwa [hzero', mul_zero] at h2
    omega
  obtain ⟨x, hxX, hxu⟩ := (Set.ncard_pos (hX_fin.inter_of_left _)).mp hX_pos
  exact ⟨x, hxX, (mem_orbit_orbMk_iff G).mp hxu⟩

/-- For finite `X`, `explicitInvariantRep G M X` is finite. -/
theorem explicitInvariantRep_finite (M : ℕ) {X : Set U} (hX_fin : X.Finite) :
    (explicitInvariantRep G M X).Finite := by
  classical
  let q : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  have hsub : explicitInvariantRep G M X ⊆
      ⋃ ω ∈ (q '' X),
        ⋃ (_ : ω.orbit.Finite ∧ Nat.card ω.orbit ≤ M * (X ∩ ω.orbit).ncard), ω.orbit := by
    intro u hu
    obtain ⟨x, hxX, hxq⟩ := mem_image_q_of_mem_explicitInvariantRep hX_fin hu
    rw [mem_explicitInvariantRep_iff] at hu
    exact Set.mem_iUnion₂.mpr ⟨q u, ⟨x, hxX, hxq⟩,
      Set.mem_iUnion.mpr ⟨hu, (mem_orbit_orbMk_iff G).mpr rfl⟩⟩
  refine ((hX_fin.image _).biUnion fun ω _ ↦ ?_).subset hsub
  exact Set.finite_iUnion fun hcond ↦ hcond.1

/-- For finite `X`, `|(explicitInvariantRep G M X)| ≤ M * |X|`. -/
theorem ncard_explicitInvariantRep_le (M : ℕ) {X : Set U} (hX_fin : X.Finite) :
    (explicitInvariantRep G M X).ncard ≤ M * X.ncard := by
  classical
  let q : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  let Y := explicitInvariantRep G M X
  have hY_fin : Y.Finite := explicitInvariantRep_finite M hX_fin
  let S : Finset (orbitRel.Quotient G U) := hX_fin.toFinset.image q
  have hY_cov : ∀ u ∈ Y, q u ∈ S := by
    intro u hu
    obtain ⟨x, hxX, hxq⟩ := mem_image_q_of_mem_explicitInvariantRep hX_fin hu
    exact Finset.mem_image.mpr ⟨x, hX_fin.mem_toFinset.mpr hxX, hxq⟩
  have hX_cov : ∀ x ∈ X, q x ∈ S := fun x hx ↦
    Finset.mem_image_of_mem q (hX_fin.mem_toFinset.mpr hx)
  rw [ncard_biUnion_orbit_inter hY_fin S hY_cov, ncard_biUnion_orbit_inter hX_fin S hX_cov,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun ω _ ↦ ncard_explicitInvariantRep_inter_orbit_le M X ω

/-- If `ℱ` is `G`-invariant, `X` is a finite system of representatives for `ℱ`, and every `F ∈ ℱ`
is finite of cardinality at most `M`, then `explicitInvariantRep G M X` is a system of
representatives for `ℱ`. -/
theorem isSystemOfRep_explicitInvariantRep {ℱ : Set (Set U)} (hinv : IsInvariantFamily G ℱ)
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsSystemOfRep ℱ X) {M : ℕ}
    (hbdd : ∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ M) :
    IsSystemOfRep ℱ (explicitInvariantRep G M X) := by
  intro F hF
  classical
  let q : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  have hF_fin : F.Finite := (hbdd F hF).1
  have hF_card : F.ncard ≤ M := (hbdd F hF).2
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  let S : Finset (orbitRel.Quotient G U) := hF_fin.toFinset.image q
  have hineq := one_le_sum_orbit_ncard_inter_div hinv hX_fin hX_rep hF hF_fin S fun f hf ↦
    Finset.mem_image_of_mem q (hF_fin.mem_toFinset.mpr hf)
  have hM_pos : 0 < M := by
    obtain ⟨x, _, hxF⟩ := hX_rep F hF
    exact lt_of_lt_of_le ((Set.ncard_pos hF_fin).mpr ⟨x, hxF⟩) hF_card
  have hS_ne : S.Nonempty := by
    obtain ⟨x, _, hxF⟩ := hX_rep F hF
    exact ⟨q x, Finset.mem_image_of_mem q (hF_fin.mem_toFinset.mpr hxF)⟩
  have hlt : ∀ ω ∈ S,
      ((F ∩ ω.orbit).ncard : ℚ) * ((X ∩ ω.orbit).ncard : ℚ) / (Nat.card ω.orbit : ℚ) <
        ((F ∩ ω.orbit).ncard : ℚ) / (M : ℚ) := by
    intro ω hω
    obtain ⟨f, hf, hfq⟩ := Finset.mem_image.mp hω
    have hfF : f ∈ F := hF_fin.mem_toFinset.mp hf
    have hFω_pos : (0 : ℚ) < ((F ∩ ω.orbit).ncard : ℚ) := by
      have hfω : f ∈ F ∩ ω.orbit := ⟨hfF, (mem_orbit_orbMk_iff G).mpr hfq⟩
      exact_mod_cast (Set.ncard_pos (hF_fin.inter_of_left _)).mpr ⟨f, hfω⟩
    have hnot : ¬ (ω.orbit.Finite ∧ Nat.card ω.orbit ≤ M * (X ∩ ω.orbit).ncard) := by
      intro hcond
      have hfY : f ∈ explicitInvariantRep G M X := by
        rw [mem_explicitInvariantRep_iff]
        change (q f).orbit.Finite ∧ Nat.card (q f).orbit ≤ M * (X ∩ (q f).orbit).ncard
        rw [hfq]
        exact hcond
      have hne : (explicitInvariantRep G M X ∩ F).Nonempty := ⟨f, hfY, hfF⟩
      rw [hdisj] at hne
      exact hne.ne_empty rfl
    by_cases horb_fin : ω.orbit.Finite
    · have hlt_nat : M * (X ∩ ω.orbit).ncard < Nat.card ω.orbit := by
        by_contra! hle
        exact hnot ⟨horb_fin, hle⟩
      have horb_pos : (0 : ℚ) < Nat.card ω.orbit := by
        have : Finite ω.orbit := horb_fin.to_subtype
        have : Nonempty ω.orbit := (orbitRel.Quotient.nonempty_orbit _).to_subtype
        exact_mod_cast Nat.card_pos (α := ω.orbit)
      have hM_q_pos : (0 : ℚ) < M := Nat.cast_pos.mpr hM_pos
      have hlt_q : (M : ℚ) * ((X ∩ ω.orbit).ncard : ℚ) < (Nat.card ω.orbit : ℚ) := by
        exact_mod_cast hlt_nat
      have hratio : ((X ∩ ω.orbit).ncard : ℚ) / (Nat.card ω.orbit : ℚ) < 1 / (M : ℚ) := by
        rw [div_lt_div_iff₀ horb_pos hM_q_pos, one_mul, mul_comm]
        exact hlt_q
      calc ((F ∩ ω.orbit).ncard : ℚ) * ((X ∩ ω.orbit).ncard : ℚ) / (Nat.card ω.orbit : ℚ)
          = ((F ∩ ω.orbit).ncard : ℚ) *
              (((X ∩ ω.orbit).ncard : ℚ) / (Nat.card ω.orbit : ℚ)) := mul_div_assoc _ _ _
        _ < ((F ∩ ω.orbit).ncard : ℚ) * (1 / (M : ℚ)) := mul_lt_mul_of_pos_left hratio hFω_pos
        _ = ((F ∩ ω.orbit).ncard : ℚ) / (M : ℚ) := mul_one_div _ _
    · have hinf : Nat.card ω.orbit = 0 := Set.Infinite.card_eq_zero horb_fin
      rw [hinf, Nat.cast_zero, div_zero]
      exact div_pos hFω_pos (Nat.cast_pos.mpr hM_pos)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hS_ne hlt
  have hsum_F : ∑ ω ∈ S, ((F ∩ ω.orbit).ncard : ℚ) / (M : ℚ) = (F.ncard : ℚ) / (M : ℚ) := by
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast (ncard_biUnion_orbit_inter hF_fin S fun f hf ↦
      Finset.mem_image_of_mem q (hF_fin.mem_toFinset.mpr hf)).symm
  have hle_one : (F.ncard : ℚ) / (M : ℚ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hM_pos)]
    exact_mod_cast hF_card
  linarith

/-- Klyachko–Luneva symmetrization theorem: if `ℱ` is a `G`-invariant family of finite subsets of
`U` with uniformly bounded cardinalities and `X` is a finite system of representatives for `ℱ`, then
there exists a finite `G`-invariant system of representatives `Y` satisfying
`Y.ncard ≤ X.ncard * maxCard ℱ`. -/
theorem exists_invariantSystemOfRep_ncard_le {ℱ : Set (Set U)} (hinv : IsInvariantFamily G ℱ)
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsSystemOfRep ℱ X)
    (hbdd : ∃ B : ℕ, ∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ B) :
    ∃ Y : Set U, IsInvariantSystemOfRep G ℱ Y ∧ Y.Finite ∧ Y.ncard ≤ X.ncard * maxCard ℱ := by
  obtain ⟨B, hB⟩ := hbdd
  let M := maxCard ℱ
  refine ⟨explicitInvariantRep G M X, ⟨smul_explicitInvariantRep M X,
    isSystemOfRep_explicitInvariantRep hinv hX_fin hX_rep fun F hF ↦
      ⟨(hB F hF).1, ncard_le_maxCard (fun F' hF' ↦ (hB F' hF').2) hF⟩⟩,
    explicitInvariantRep_finite M hX_fin, ?_⟩
  simpa [Nat.mul_comm] using ncard_explicitInvariantRep_le M hX_fin

/-! ### 4. Extremal Orbit Properties -/

/-- Every `G`-orbit meeting a minimum-cardinality finite system of representatives `X` for a
`G`-invariant family `ℱ` of finite subsets is finite. -/
theorem finite_orbit_of_inter_isMinCardSystemOfRep {ℱ : Set (Set U)}
    (hinv : IsInvariantFamily G ℱ) (hfin : ∀ F ∈ ℱ, F.Finite) {X : Set U}
    (hX : IsMinCardSystemOfRep ℱ X) {ω : orbitRel.Quotient G U}
    (hω : (X ∩ ω.orbit).Nonempty) : ω.orbit.Finite := by
  classical
  let q : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  by_contra hinf
  let X' : Set U := X \ ω.orbit
  have hX'_fin : X'.Finite := hX.2.1.sdiff
  have hX'_rep : IsSystemOfRep ℱ X' := by
    intro F hF
    have hF_fin : F.Finite := hfin F hF
    let F_fs : Finset U := hF_fin.toFinset
    let X_fs : Finset U := hX.2.1.toFinset
    let P : Finset (U × U) := (F_fs ×ˢ X_fs).filter (fun p ↦ q p.1 = q p.2)
    let gCov : U × U → G := fun p ↦ if h : ∃ g : G, g • p.1 = p.2 then h.choose else 1
    let HCov : U × U → Subgroup G := fun p ↦ stabilizer G p.1
    have hcov : ⋃ p ∈ P, gCov p • (HCov p : Set G) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
      obtain ⟨x, hxX, hxgF⟩ := hX.1 (g • F) (hinv F hF g)
      obtain ⟨f, hfF, rfl⟩ := Set.mem_smul_set.mp hxgF
      have hq : q f = q (g • f) := (orbMk_smul G g f).symm
      have hp : (f, g • f) ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hF_fin.mem_toFinset.mpr hfF,
          hX.2.1.mem_toFinset.mpr hxX⟩, hq⟩
      refine Set.mem_iUnion₂.mpr ⟨(f, g • f), hp, ?_⟩
      have hex : ∃ g₀ : G, g₀ • f = g • f := ⟨g, rfl⟩
      simp only [gCov, HCov, dite_eq_left hex, Set.mem_smul_set_iff_inv_smul_mem,
        SetLike.mem_coe, smul_eq_mul, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff,
        hex.choose_spec]
    have hfilt := Subgroup.leftCoset_cover_filter_FiniteIndex hcov
    obtain ⟨p, hp, h1_mem⟩ := Set.mem_iUnion₂.mp (Set.eq_univ_iff_forall.mp hfilt (1 : G))
    obtain ⟨hpP, hfi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_prod, hpq⟩ := Finset.mem_filter.mp hpP
    obtain ⟨hfF, hxX⟩ := Finset.mem_product.mp hp_prod
    have hex : ∃ g : G, g • p.1 = p.2 := (orbMk_eq_iff G).mp hpq.symm
    have hp12 : p.1 = p.2 := by
      simp only [gCov, HCov, dite_eq_left hex, Set.mem_smul_set_iff_inv_smul_mem,
        SetLike.mem_coe, smul_eq_mul, mem_stabilizer_iff, mul_one] at h1_mem
      have hstep : (hex.choose)⁻¹ • p.1 = p.1 := by simpa [inv_smul_eq_iff] using h1_mem
      exact (inv_smul_eq_iff.mp hstep).trans hex.choose_spec
    have horb_fin : (q p.2).orbit.Finite := by
      rw [← hpq]
      change (orbitRel.Quotient.orbit (Quotient.mk (orbitRel G U) p.1)).Finite
      rw [orbitRel.Quotient.orbit_mk]
      have : Finite (G ⧸ stabilizer G p.1) := Subgroup.finite_quotient_of_finiteIndex (H := HCov p)
      have : Finite (orbit G p.1) :=
        Finite.of_equiv (G ⧸ stabilizer G p.1) (orbitEquivQuotientStabilizer G p.1).symm
      exact Set.toFinite _
    have hp2_not : p.2 ∉ ω.orbit := by
      intro hmem
      have hq : q p.2 = ω := (mem_orbit_orbMk_iff G).mp hmem
      exact hinf (hq ▸ horb_fin)
    exact ⟨p.2, ⟨hX.2.1.mem_toFinset.mp hxX, hp2_not⟩, hp12 ▸ hF_fin.mem_toFinset.mp hfF⟩
  have hle := hX.2.2 X' hX'_rep hX'_fin
  obtain ⟨x₀, hx₀X, hx₀ω⟩ := hω
  have hssub : X' ⊂ X := ⟨Set.sdiff_subset, fun hsub ↦ (hsub hx₀X).2 hx₀ω⟩
  have hlt := Set.ncard_lt_ncard hssub hX.2.1
  omega

/-- Under extremal equality `|Y| = |X| * maxCard ℱ` between minimum systems `X` and `Y`, every
orbit `ω` meeting `X` satisfies `|ω| = maxCard ℱ * |X ∩ ω|`. -/
theorem ncard_orbit_eq_maxCard_mul_inter_of_eq {ℱ : Set (Set U)}
    (hinv : IsInvariantFamily G ℱ) (hbdd : ∃ B : ℕ, ∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ B)
    {X Y : Set U} (hX : IsMinCardSystemOfRep ℱ X) (hY : IsMinCardInvariantSystemOfRep G ℱ Y)
    (hY_eq : Y.ncard = X.ncard * maxCard ℱ) {ω : orbitRel.Quotient G U}
    (hω : (X ∩ ω.orbit).Nonempty) :
    ω.orbit.ncard = maxCard ℱ * (X ∩ ω.orbit).ncard := by
  classical
  let q : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  obtain ⟨B, hB⟩ := hbdd
  let M := maxCard ℱ
  let Y' := explicitInvariantRep G M X
  have hY'_inv : IsInvariantSystemOfRep G ℱ Y' :=
    ⟨smul_explicitInvariantRep M X, isSystemOfRep_explicitInvariantRep hinv hX.2.1 hX.1
      fun F hF ↦ ⟨(hB F hF).1, ncard_le_maxCard (fun F' hF' ↦ (hB F' hF').2) hF⟩⟩
  have hY'_fin : Y'.Finite := explicitInvariantRep_finite M hX.2.1
  have hY_le_Y' : Y.ncard ≤ Y'.ncard := hY.2.2 Y' hY'_inv hY'_fin
  let S : Finset (orbitRel.Quotient G U) := hX.2.1.toFinset.image q
  have hωS : ω ∈ S := by
    obtain ⟨x, hxX, hxω⟩ := hω
    exact Finset.mem_image.mpr ⟨x, hX.2.1.mem_toFinset.mpr hxX, (mem_orbit_orbMk_iff G).mp hxω⟩
  have hY'_cov : ∀ u ∈ Y', q u ∈ S := by
    intro u hu
    obtain ⟨x, hxX, hxq⟩ := mem_image_q_of_mem_explicitInvariantRep hX.2.1 hu
    exact Finset.mem_image.mpr ⟨x, hX.2.1.mem_toFinset.mpr hxX, hxq⟩
  have hX_cov : ∀ x ∈ X, q x ∈ S := fun x hx ↦
    Finset.mem_image_of_mem q (hX.2.1.mem_toFinset.mpr hx)
  have hsum_Y' : Y'.ncard = ∑ ω' ∈ S, (Y' ∩ ω'.orbit).ncard :=
    ncard_biUnion_orbit_inter hY'_fin S hY'_cov
  have hsum_X : M * X.ncard = ∑ ω' ∈ S, M * (X ∩ ω'.orbit).ncard := by
    rw [ncard_biUnion_orbit_inter hX.2.1 S hX_cov, Finset.mul_sum]
  have hsum_le : ∑ ω' ∈ S, (Y' ∩ ω'.orbit).ncard ≤ ∑ ω' ∈ S, M * (X ∩ ω'.orbit).ncard :=
    Finset.sum_le_sum fun ω' _ ↦ ncard_explicitInvariantRep_inter_orbit_le M X ω'
  have hsum_ge : ∑ ω' ∈ S, M * (X ∩ ω'.orbit).ncard ≤ ∑ ω' ∈ S, (Y' ∩ ω'.orbit).ncard := by
    rw [← hsum_Y', ← hsum_X, Nat.mul_comm M X.ncard]
    exact hY_eq ▸ hY_le_Y'
  have hterm_eq : (Y' ∩ ω.orbit).ncard = M * (X ∩ ω.orbit).ncard := by
    by_contra hne
    have hlt : (Y' ∩ ω.orbit).ncard < M * (X ∩ ω.orbit).ncard :=
      lt_of_le_of_ne (ncard_explicitInvariantRep_inter_orbit_le M X ω) hne
    have hsum_lt : ∑ ω' ∈ S, (Y' ∩ ω'.orbit).ncard < ∑ ω' ∈ S, M * (X ∩ ω'.orbit).ncard :=
      Finset.sum_lt_sum (fun ω' _ ↦ ncard_explicitInvariantRep_inter_orbit_le M X ω')
        ⟨ω, hωS, hlt⟩
    omega
  have hM_pos : 0 < M := by
    obtain ⟨x₀, hx₀X, _⟩ := hω
    by_cases hℱ_ne : ℱ.Nonempty
    · obtain ⟨F, hF⟩ := hℱ_ne
      obtain ⟨_, _, hyF⟩ := hX.1 F hF
      exact lt_of_lt_of_le ((Set.ncard_pos (hB F hF).1).mpr ⟨_, hyF⟩)
        (ncard_le_maxCard (fun F' hF' ↦ (hB F' hF').2) hF)
    · rw [Set.not_nonempty_iff_eq_empty] at hℱ_ne
      subst hℱ_ne
      have hX_empty : X.ncard = 0 := by
        have hle := hX.2.2 ∅ (fun _ h ↦ False.elim h) Set.finite_empty
        simpa using hle
      rw [(Set.ncard_eq_zero hX.2.1).mp hX_empty] at hx₀X
      exact False.elim hx₀X
  have hXω_pos : 0 < (X ∩ ω.orbit).ncard := (Set.ncard_pos (hX.2.1.inter_of_left _)).mpr hω
  have hY'ω_pos : 0 < (Y' ∩ ω.orbit).ncard := by
    rw [hterm_eq]
    exact Nat.mul_pos hM_pos hXω_pos
  obtain ⟨u, huY', huω⟩ := (Set.ncard_pos (hY'_fin.inter_of_left _)).mp hY'ω_pos
  rw [mem_explicitInvariantRep_iff] at huY'
  have hqu : (Quotient.mk (orbitRel G U) u : orbitRel.Quotient G U) = ω :=
    (mem_orbit_orbMk_iff G).mp huω
  rw [hqu] at huY'
  have hinter_eq : Y' ∩ ω.orbit = ω.orbit := by
    ext v
    simp only [Set.mem_inter_iff, and_iff_right_iff_imp]
    intro hv
    rw [mem_explicitInvariantRep_iff, (mem_orbit_orbMk_iff G).mp hv]
    exact huY'
  rwa [hinter_eq] at hterm_eq

/-- Under extremal equality `|Y| = |X| * maxCard ℱ`, every `F ∈ ℱ` is contained in the union of the
`G`-orbits meeting `X`. -/
theorem sUnion_subset_orbits_of_eq {ℱ : Set (Set U)} (hinv : IsInvariantFamily G ℱ)
    (hbdd : ∃ B : ℕ, ∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ B) {X Y : Set U}
    (hX : IsMinCardSystemOfRep ℱ X) (hY : IsMinCardInvariantSystemOfRep G ℱ Y)
    (hY_eq : Y.ncard = X.ncard * maxCard ℱ) :
    ⋃₀ ℱ ⊆ ⋃ ω ∈ {ω : orbitRel.Quotient G U | (X ∩ ω.orbit).Nonempty}, ω.orbit := by
  classical
  let q : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  rintro f ⟨F, hF, hfF⟩
  obtain ⟨B, hB⟩ := hbdd
  have hF_fin : F.Finite := (hB F hF).1
  have hF_le : F.ncard ≤ maxCard ℱ := ncard_le_maxCard (fun F' hF' ↦ (hB F' hF').2) hF
  let S_X : Finset (orbitRel.Quotient G U) := hX.2.1.toFinset.image q
  let S : Finset (orbitRel.Quotient G U) := S_X ∪ hF_fin.toFinset.image q
  have hineq := one_le_sum_orbit_ncard_inter_div hinv hX.2.1 hX.1 hF hF_fin S fun v hv ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem q (hF_fin.mem_toFinset.mpr hv))
  have hM_pos : 0 < maxCard ℱ := by
    obtain ⟨_, _, hyF⟩ := hX.1 F hF
    exact lt_of_lt_of_le ((Set.ncard_pos hF_fin).mpr ⟨_, hyF⟩) hF_le
  have hM_q_pos : (0 : ℚ) < maxCard ℱ := Nat.cast_pos.mpr hM_pos
  have hsplit : ∑ ω ∈ S, ((F ∩ ω.orbit).ncard : ℚ) * ((X ∩ ω.orbit).ncard : ℚ) /
        (Nat.card ω.orbit : ℚ) =
      ∑ ω ∈ S_X, ((F ∩ ω.orbit).ncard : ℚ) / (maxCard ℱ : ℚ) := by
    rw [← Finset.sum_subset Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun ω hω ↦ ?_
      obtain ⟨x, hxX, hxq⟩ := Finset.mem_image.mp hω
      have hω_ne : (X ∩ ω.orbit).Nonempty :=
        ⟨x, hX.2.1.mem_toFinset.mp hxX, (mem_orbit_orbMk_iff G).mpr hxq⟩
      have horb_fin : ω.orbit.Finite :=
        finite_orbit_of_inter_isMinCardSystemOfRep hinv (fun F' hF' ↦ (hB F' hF').1) hX hω_ne
      have heq_nat := ncard_orbit_eq_maxCard_mul_inter_of_eq hinv ⟨B, hB⟩ hX hY hY_eq hω_ne
      have hnat : Nat.card ω.orbit = ω.orbit.ncard := rfl
      rw [hnat, heq_nat, Nat.cast_mul]
      have hXω_pos : (0 : ℚ) < ((X ∩ ω.orbit).ncard : ℚ) :=
        Nat.cast_pos.mpr ((Set.ncard_pos (hX.2.1.inter_of_left _)).mpr hω_ne)
      rw [mul_div_mul_right _ _ hXω_pos.ne']
    · intro ω _ hnot
      have hXω_empty : (X ∩ ω.orbit).ncard = 0 := by
        rw [Set.ncard_eq_zero (hX.2.1.inter_of_left _), Set.eq_empty_iff_forall_notMem]
        rintro x ⟨hxX, hxω⟩
        exact hnot (Finset.mem_image.mpr ⟨x, hX.2.1.mem_toFinset.mpr hxX,
          (mem_orbit_orbMk_iff G).mp hxω⟩)
      simp [hXω_empty]
  rw [hsplit, ← Finset.sum_div, one_le_div hM_q_pos] at hineq
  let F_in : Set U := F ∩ ⋃ ω ∈ S_X, ω.orbit
  have hF_in_fin : F_in.Finite := hF_fin.inter_of_left _
  have hF_in_eq : F_in.ncard = ∑ ω ∈ S_X, (F ∩ ω.orbit).ncard := by
    have hdisj : Set.PairwiseDisjoint (S_X : Set (orbitRel.Quotient G U))
        (fun ω ↦ (hF_fin.inter_of_left ω.orbit).toFinset) := by
      intro ω₁ _ ω₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      rw [Set.Finite.mem_toFinset] at hu₁ hu₂
      exact hne (((mem_orbit_orbMk_iff G).mp hu₁.2).symm.trans ((mem_orbit_orbMk_iff G).mp hu₂.2))
    have hFin_eq : hF_in_fin.toFinset =
        S_X.biUnion (fun ω ↦ (hF_fin.inter_of_left ω.orbit).toFinset) := by
      ext u
      simp only [F_in, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_iUnion,
        Finset.mem_biUnion, exists_prop]
      tauto
    have hc1 : F_in.ncard = hF_in_fin.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hc2 : ∑ ω ∈ S_X, (F ∩ ω.orbit).ncard =
        ∑ ω ∈ S_X, (hF_fin.inter_of_left ω.orbit).toFinset.card := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hc1, hc2, hFin_eq, Finset.card_biUnion hdisj]
  have hineq_nat : maxCard ℱ ≤ F_in.ncard := by
    rw [hF_in_eq]
    exact_mod_cast hineq
  have hF_in_eq_F : F_in = F := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega) hF_fin
  have hf_in : f ∈ ⋃ ω ∈ S_X, ω.orbit := (hF_in_eq_F ▸ hfF).2
  rcases Set.mem_iUnion₂.mp hf_in with ⟨ω, hωS, hfω⟩
  obtain ⟨x, hxX, hxq⟩ := Finset.mem_image.mp hωS
  exact Set.mem_iUnion₂.mpr ⟨ω, ⟨x, hX.2.1.mem_toFinset.mp hxX, (mem_orbit_orbMk_iff G).mpr hxq⟩,
    hfω⟩

/-- Under extremal equality `|Y| = |X| * maxCard ℱ`, for every `G`-orbit `ω₀` meeting `X`, there
exists `F ∈ ℱ` contained in `ω₀.orbit`. -/
theorem exists_subset_orbit_of_eq {ℱ : Set (Set U)} (hinv : IsInvariantFamily G ℱ)
    (hbdd : ∃ B : ℕ, ∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ B) {X Y : Set U}
    (hX : IsMinCardSystemOfRep ℱ X) (hY : IsMinCardInvariantSystemOfRep G ℱ Y)
    (hY_eq : Y.ncard = X.ncard * maxCard ℱ) {ω₀ : orbitRel.Quotient G U}
    (hω₀ : (X ∩ ω₀.orbit).Nonempty) : ∃ F ∈ ℱ, F ⊆ ω₀.orbit := by
  classical
  let q : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  obtain ⟨B, hB⟩ := hbdd
  by_contra hno
  push Not at hno
  let S_X : Finset (orbitRel.Quotient G U) := hX.2.1.toFinset.image q
  let Y' : Set U := ⋃ ω ∈ S_X.erase ω₀, ω.orbit
  have hω₀_S : ω₀ ∈ S_X := by
    obtain ⟨x, hxX, hxω⟩ := hω₀
    exact Finset.mem_image.mpr ⟨x, hX.2.1.mem_toFinset.mpr hxX, (mem_orbit_orbMk_iff G).mp hxω⟩
  have hω_fin : ∀ ω ∈ S_X, ω.orbit.Finite := fun ω hω ↦ by
    obtain ⟨x, hxX, hxq⟩ := Finset.mem_image.mp hω
    exact finite_orbit_of_inter_isMinCardSystemOfRep hinv (fun F hF ↦ (hB F hF).1) hX
      ⟨x, hX.2.1.mem_toFinset.mp hxX, (mem_orbit_orbMk_iff G).mpr hxq⟩
  have hY'_fin : Y'.Finite :=
    Finset.finite_toSet _ |>.biUnion fun ω hω ↦ hω_fin ω (Finset.mem_of_mem_erase hω)
  have hY'_inv : IsInvariantSystemOfRep G ℱ Y' := by
    constructor
    · refine (forall_smul_set_eq_iff G).mpr fun g y hy ↦ ?_
      rcases Set.mem_iUnion₂.mp hy with ⟨ω, hω, hyω⟩
      exact Set.mem_iUnion₂.mpr ⟨ω, hω, (mem_orbit_orbMk_iff G).mpr
        ((orbMk_smul G g y).trans ((mem_orbit_orbMk_iff G).mp hyω))⟩
    · intro F hF
      obtain ⟨f, hfF, hf_not⟩ := Set.not_subset.mp (hno F hF)
      have hf_cov := sUnion_subset_orbits_of_eq hinv ⟨B, hB⟩ hX hY hY_eq ⟨F, hF, hfF⟩
      rcases Set.mem_iUnion₂.mp hf_cov with ⟨ω, ⟨x, hxX, hxω⟩, hfω⟩
      have hωS : ω ∈ S_X :=
        Finset.mem_image.mpr ⟨x, hX.2.1.mem_toFinset.mpr hxX, (mem_orbit_orbMk_iff G).mp hxω⟩
      have hne : ω ≠ ω₀ := fun h ↦ hf_not (h ▸ hfω)
      exact ⟨f, Set.mem_iUnion₂.mpr ⟨ω, Finset.mem_erase.mpr ⟨hne, hωS⟩, hfω⟩, hfF⟩
  have hY_le := hY.2.2 Y' hY'_inv hY'_fin
  have hY'_cov : ∀ y ∈ Y', q y ∈ S_X.erase ω₀ := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨ω, hω, hyω⟩
    have hqy : q y = ω := (mem_orbit_orbMk_iff G).mp hyω
    rwa [hqy]
  have hY'_card : Y'.ncard = ∑ ω ∈ S_X.erase ω₀, ω.orbit.ncard := by
    rw [ncard_biUnion_orbit_inter hY'_fin (S_X.erase ω₀) hY'_cov]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    congr 1
    exact Set.inter_eq_right.mpr (Set.subset_biUnion_of_mem hω)
  have hω₀_pos : 0 < ω₀.orbit.ncard :=
    (Set.ncard_pos (hω_fin ω₀ hω₀_S)).mpr (orbitRel.Quotient.nonempty_orbit ω₀)
  have hsum_all : ∑ ω ∈ S_X, ω.orbit.ncard = X.ncard * maxCard ℱ := by
    have h1 : ∀ ω ∈ S_X, ω.orbit.ncard = maxCard ℱ * (X ∩ ω.orbit).ncard := by
      intro ω hω
      obtain ⟨x, hxX, hxq⟩ := Finset.mem_image.mp hω
      exact ncard_orbit_eq_maxCard_mul_inter_of_eq hinv ⟨B, hB⟩ hX hY hY_eq
        ⟨x, hX.2.1.mem_toFinset.mp hxX, (mem_orbit_orbMk_iff G).mpr hxq⟩
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
      ← ncard_biUnion_orbit_inter hX.2.1 S_X fun x hx ↦
        Finset.mem_image_of_mem q (hX.2.1.mem_toFinset.mpr hx), Nat.mul_comm]
  have hlt : Y'.ncard < Y.ncard := by
    rw [hY'_card, hY_eq, ← hsum_all, ← Finset.add_sum_erase S_X (fun ω ↦ ω.orbit.ncard) hω₀_S]
    omega
  omega

end Symmetrization

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Sharpness witness on `Fin 3`**: under `Equiv.Perm (Fin 3)` acting on `Fin 3` and the
invariant family of 2-element subsets, `{0, 1}` is a minimum system of representatives of size `2`,
`Set.univ` is a minimum invariant system of size `3`, and `maxCard` is `2`. -/
theorem exists_sharp_invariantSystemOfRep_fin_three :
    ∃ ℱ : Set (Set (Fin 3)),
      IsInvariantFamily (Equiv.Perm (Fin 3)) ℱ ∧
      IsMinCardSystemOfRep ℱ ({0, 1} : Set (Fin 3)) ∧
      IsMinCardInvariantSystemOfRep (Equiv.Perm (Fin 3)) ℱ Set.univ ∧
      ({0, 1} : Set (Fin 3)).ncard = 2 ∧
      (Set.univ : Set (Fin 3)).ncard = 3 ∧
      maxCard ℱ = 2 := by
  let ℱ : Set (Set (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
  refine ⟨ℱ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF g
    have hcard : (g • F).ncard = 2 := by
      have hinj : Function.Injective (fun x : Fin 3 ↦ g • x) := g.injective
      change ((fun x : Fin 3 ↦ g • x) '' F).ncard = 2
      rw [Set.ncard_image_of_injective _ hinj]
      rcases hF with rfl | rfl | rfl <;> rw [Set.ncard_pair (by decide)]
    have hmem : ∀ S : Set (Fin 3), S.ncard = 2 → S ∈ ℱ := by
      intro S hS
      have hsub : S.Finite := Set.toFinite S
      have hlt : ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
        by_contra! hsub1
        have hss : S.Subsingleton := fun a ha b hb ↦ hsub1 a ha b hb
        have : S.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hss
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := hlt
      have hpair : ({a, b} : Set (Fin 3)) = S := Set.eq_of_subset_of_ncard_le
        (fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
        (by rw [hS, Set.ncard_pair hab]) hsub
      rw [← hpair]
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        (simp only [ℱ, Set.mem_insert_iff, Set.mem_singleton_iff];
          first | left; rfl | right; left; rfl | right; right; rfl |
            (rw [Set.pair_comm]; first | left; rfl | right; left; rfl | right; right; rfl))
    exact hmem _ hcard
  · refine ⟨fun F hF ↦ ?_, Set.toFinite _, fun X' hX' hX'f ↦ ?_⟩
    · rcases hF with rfl | rfl | rfl
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨1, by simp, by simp⟩
    · rw [Set.ncard_pair (by decide)]
      by_contra! hlt
      have h1 : X'.ncard ≤ 1 := by omega
      have hsub1 : X'.Subsingleton := (Set.ncard_le_one hX'f).mp h1
      rcases Set.subsingleton_iff_eq_empty_or_singleton.mp hsub1 with rfl | ⟨x, rfl⟩
      · obtain ⟨_, hmem, _⟩ := hX' {0, 1} (Or.inl rfl)
        exact hmem
      · fin_cases x
        · obtain ⟨z, hz1, hz2⟩ := hX' {1, 2} (Or.inr (Or.inr rfl))
          simp_all
        · obtain ⟨z, hz1, hz2⟩ := hX' {0, 2} (Or.inr (Or.inl rfl))
          simp_all
        · obtain ⟨z, hz1, hz2⟩ := hX' {0, 1} (Or.inl rfl)
          simp_all
  · refine ⟨⟨fun g ↦ ?_, fun F hF ↦ ?_⟩, Set.toFinite _, fun Y' hY' hY'f ↦ ?_⟩
    · ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨g⁻¹ • x, trivial, smul_inv_smul g x⟩⟩
    · rcases hF with rfl | rfl | rfl
      · exact ⟨0, trivial, by simp⟩
      · exact ⟨0, trivial, by simp⟩
      · exact ⟨1, trivial, by simp⟩
    · obtain ⟨y, hy, _⟩ := hY'.2 {0, 1} (Or.inl rfl)
      have huniv : Y' = Set.univ := by
        ext z
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        rw [← hY'.1 (Equiv.swap y z)]
        exact ⟨y, hy, by simp⟩
      rw [huniv]
  · exact Set.ncard_pair (by decide)
  · simp [Set.ncard_univ]
  · rw [maxCard_def]
    have him : Set.ncard '' ℱ = {2} := by
      ext n
      simp only [Set.mem_image, ℱ, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨F, rfl | rfl | rfl, rfl⟩ <;> exact Set.ncard_pair (by decide)
      · intro hn
        rw [hn]
        exact ⟨{0, 1}, Or.inl rfl, Set.ncard_pair (by decide)⟩
    rw [him, csSup_singleton]

private inductive IntPlusUnit
  | inl : ℤ → IntPlusUnit
  | inr : IntPlusUnit
  deriving DecidableEq

private def intPlusUnitSmul (g : Multiplicative ℤ) : IntPlusUnit → IntPlusUnit
  | .inl z => .inl (Multiplicative.toAdd g + z)
  | .inr => .inr

@[instance_reducible]
private def intPlusUnitAction : MulAction (Multiplicative ℤ) IntPlusUnit where
  smul := intPlusUnitSmul
  one_smul x := by
    cases x with
    | inl z => exact congrArg IntPlusUnit.inl (zero_add z)
    | inr => rfl
  mul_smul g₁ g₂ x := by
    cases x with
    | inl z => exact congrArg IntPlusUnit.inl (add_assoc _ _ _)
    | inr => rfl

attribute [local instance] intPlusUnitAction

/-- **Infinite-orbit witness**: under the translation action of `Multiplicative ℤ` on `ℤ ⊕ Unit`
fixing the extra point, the family `{{inl z, inr} | z : ℤ}` has an infinite orbit while every
orbit meeting the minimum representative `{inr}` is finite by
`finite_orbit_of_inter_isMinCardSystemOfRep`. -/
private theorem exists_infinite_orbit_systemOfRep_witness :
    ∃ (G : Type) (_ : Group G) (U : Type) (_ : MulAction G U) (ℱ : Set (Set U))
      (X : Set U),
      IsInvariantFamily G ℱ ∧ (∀ F ∈ ℱ, F.Finite) ∧ IsMinCardSystemOfRep ℱ X ∧
        (∃ u : U, ¬ (orbit G u).Finite) ∧
        ∀ ω : orbitRel.Quotient G U, (X ∩ ω.orbit).Nonempty → ω.orbit.Finite := by
  let ℱ : Set (Set IntPlusUnit) := {S | ∃ z : ℤ, S = {IntPlusUnit.inl z, IntPlusUnit.inr}}
  let X : Set IntPlusUnit := {IntPlusUnit.inr}
  have hinv : IsInvariantFamily (Multiplicative ℤ) ℱ := by
    rintro F ⟨z, rfl⟩ g
    refine ⟨Multiplicative.toAdd g + z, ?_⟩
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    cases x with
    | inl w =>
      change intPlusUnitSmul g⁻¹ (.inl w) ∈ ({IntPlusUnit.inl z, IntPlusUnit.inr} : Set _) ↔
        IntPlusUnit.inl w ∈
          ({IntPlusUnit.inl (Multiplicative.toAdd g + z), IntPlusUnit.inr} : Set _)
      simp only [intPlusUnitSmul, toAdd_inv, Set.mem_insert_iff, Set.mem_singleton_iff,
        reduceCtorEq, or_false, IntPlusUnit.inl.injEq]
      omega
    | inr =>
      change intPlusUnitSmul g⁻¹ .inr ∈ ({IntPlusUnit.inl z, IntPlusUnit.inr} : Set _) ↔
        IntPlusUnit.inr ∈ ({IntPlusUnit.inl (Multiplicative.toAdd g + z), IntPlusUnit.inr} : Set _)
      simp [intPlusUnitSmul]
  have hfin : ∀ F ∈ ℱ, F.Finite := by
    rintro F ⟨z, rfl⟩
    exact Set.toFinite _
  have hX : IsMinCardSystemOfRep ℱ X := by
    refine ⟨?_, Set.toFinite _, fun X' hX' hX'f ↦ ?_⟩
    · rintro F ⟨z, rfl⟩
      exact ⟨IntPlusUnit.inr, by simp [X], by simp⟩
    · obtain ⟨x, hxX', _⟩ := hX' {IntPlusUnit.inl 0, IntPlusUnit.inr} ⟨0, rfl⟩
      rw [Set.ncard_singleton]
      exact (Set.ncard_pos hX'f).mpr ⟨x, hxX'⟩
  refine ⟨Multiplicative ℤ, inferInstance, IntPlusUnit, inferInstance, ℱ, X,
    hinv, hfin, hX, ?_, ?_⟩
  · refine ⟨IntPlusUnit.inl 0, ?_⟩
    have hinj : Function.Injective (fun n : ℤ ↦
        (Multiplicative.ofAdd n : Multiplicative ℤ) • IntPlusUnit.inl 0) := fun a b hab ↦ by
      change intPlusUnitSmul (Multiplicative.ofAdd a) (.inl 0) =
        intPlusUnitSmul (Multiplicative.ofAdd b) (.inl 0) at hab
      simpa [intPlusUnitSmul] using hab
    exact Set.infinite_of_injective_forall_mem hinj fun n ↦ ⟨Multiplicative.ofAdd n, rfl⟩
  · intro ω hω
    exact finite_orbit_of_inter_isMinCardSystemOfRep hinv hfin hX hω

end Witnesses

end PaperLib.MulAction
