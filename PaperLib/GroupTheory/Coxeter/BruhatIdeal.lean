/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Coxeter.TitsSystem.Chamber
public import TauCeti.GroupTheory.Coxeter.LongestElement

/-!
# Bruhat Order Ideals, Dual Thickenings, Slim-Fat Dichotomy, and Chamber Thickenings

In a Coxeter system $(W, S)$ (`CoxeterSystem`), lower sets for the strong Bruhat order
(`CoxeterSystem.BruhatLE`)—frequently called *thickenings* in the geometry of flag varieties and
spherical buildings—govern unions of Schubert varieties, opposite Schubert cells, and dynamical
attracting/repelling neighborhoods on flag spaces $G / B$.

This module develops the general theory of Bruhat order ideals in arbitrary Coxeter groups,
longest-element duality, slim/fat/balanced ideals, and $G$-equivariant chamber thickenings in
Tits systems (`TauCeti.TitsSystem`):

1. **Bruhat order ideals**: `PaperLib.CoxeterSystem.IsBruhatIdeal`, closure under unions,
   intersections, and group inversion (`PaperLib.CoxeterSystem.IsBruhatIdeal.inv_image`),
   principal ideals `PaperLib.CoxeterSystem.principalBruhatIdeal`, and length-bounded ideals
   `PaperLib.CoxeterSystem.lengthBruhatIdeal` (with the decomposition
   `lengthBruhatIdeal cs k = ⋃ (w : W) (_ : cs.length w ≤ k), principalBruhatIdeal cs w`).
2. **Longest-element duality and slim/fat ideals**: `PaperLib.CoxeterSystem.longestDual`
   ($w^\vee = w_0 w$), the canonical complementary dual Bruhat ideal
   `PaperLib.CoxeterSystem.dualBruhatIdeal` ($\Theta^* = (w_0 \cdot \Theta)^{\mathrm{c}}$),
   `PaperLib.CoxeterSystem.IsSlimBruhatIdeal`, `PaperLib.CoxeterSystem.IsFatBruhatIdeal`, and
   `PaperLib.CoxeterSystem.IsBalancedBruhatIdeal`, together with involutivity of `dualBruhatIdeal`,
   equivalences $\Theta \subseteq \Theta^*$, $\Theta^* \subseteq \Theta$, and $\Theta = \Theta^*$
   with slim/fat/balanced ideals, the half-length slimness theorem
   (`PaperLib.CoxeterSystem.isSlimBruhatIdeal_principal_of_two_mul_lt`), the universal slimness
   dichotomy between $w$ and $w_0 w$ when $w_0 \ne 1$
   (`PaperLib.CoxeterSystem.isSlimBruhatIdeal_principal_or_longestDual`), and complementary
   length disjointness
   (`PaperLib.CoxeterSystem.disjoint_lengthBruhatIdeal_smul_principal`).
3. **Tits-system chamber Schubert cells and thickenings**:
   `PaperLib.TitsSystem.chamberSchubertCell`, `PaperLib.TitsSystem.chamberThickening`,
   `PaperLib.TitsSystem.chamberSchubertSet`, `PaperLib.TitsSystem.chamberDimThickening`,
   `PaperLib.TitsSystem.chamberOppositeSet`, `PaperLib.TitsSystem.setThickening`, and
   `PaperLib.TitsSystem.IsAntipodalChamberSet`, with $G$-equivariance, disjoint cell partition
   of $G / B$, gallery-ball characterization, full building-level pairwise disjointness of slim
   thickenings over antipodal chamber sets
   (`PaperLib.TitsSystem.IsAntipodalChamberSet.disjoint_chamberThickening_of_isSlim`), and
   apartment trace disjointness
   (`PaperLib.TitsSystem.disjoint_preimage_apartmentEmbedding_chamberThickening_of_isSlim`).

## Main declarations

* `PaperLib.CoxeterSystem.IsBruhatIdeal`: downward-closed subsets under `CoxeterSystem.BruhatLE`.
* `PaperLib.CoxeterSystem.principalBruhatIdeal`, `PaperLib.CoxeterSystem.lengthBruhatIdeal`:
  principal and length-bounded Bruhat ideals.
* `PaperLib.CoxeterSystem.longestDual`, `PaperLib.CoxeterSystem.dualBruhatIdeal`:
  longest-element dual element and complementary dual Bruhat ideal `(w₀ • Θ)ᶜ`.
* `PaperLib.CoxeterSystem.IsSlimBruhatIdeal`, `PaperLib.CoxeterSystem.IsFatBruhatIdeal`,
  `PaperLib.CoxeterSystem.IsBalancedBruhatIdeal`: slim, fat, and balanced Bruhat ideals.
* `PaperLib.CoxeterSystem.dualBruhatIdeal_dualBruhatIdeal`,
  `PaperLib.CoxeterSystem.isSlimBruhatIdeal_iff_subset_dualBruhatIdeal`,
  `PaperLib.CoxeterSystem.isFatBruhatIdeal_iff_dualBruhatIdeal_subset`,
  `PaperLib.CoxeterSystem.isBalancedBruhatIdeal_iff_eq_dualBruhatIdeal`:
  involutivity and dual-inclusion characterizations of slim, fat, and balanced ideals.
* `PaperLib.CoxeterSystem.isSlimBruhatIdeal_principal_of_two_mul_lt`: principal ideals of length
  strictly below $\ell(w_0) / 2$ are slim.
* `PaperLib.CoxeterSystem.isSlimBruhatIdeal_principal_or_longestDual`: for $w_0 \ne 1$, every
  $w \in W$ has either $\mathrm{Th}_w$ or $\mathrm{Th}_{w_0 w}$ slim.
* `PaperLib.TitsSystem.chamberSchubertCell`, `PaperLib.TitsSystem.chamberThickening`,
  `PaperLib.TitsSystem.chamberSchubertSet`, `PaperLib.TitsSystem.chamberDimThickening`,
  `PaperLib.TitsSystem.chamberOppositeSet`, `PaperLib.TitsSystem.setThickening`: Tits chamber
  Schubert cells, thickenings, opposite loci, and subset thickenings.
* `PaperLib.TitsSystem.IsAntipodalChamberSet.disjoint_chamberThickening_of_isSlim`: slim
  thickenings of distinct chambers in an antipodal set are disjoint in `G ⧸ T.subgroupB`.
-/

public section

open Set
open scoped Pointwise

namespace PaperLib.CoxeterSystem

section BruhatIdeals

variable {B W : Type*} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)

/-- A subset `Θ ⊆ W` is a **Bruhat order ideal** (or *thickening* in `W`) if it is downward closed
with respect to the strong Bruhat order `cs.BruhatLE`. -/
def IsBruhatIdeal (Θ : Set W) : Prop :=
  ∀ ⦃v : W⦄, v ∈ Θ → ∀ ⦃u : W⦄, cs.BruhatLE u v → u ∈ Θ

theorem isBruhatIdeal_def (Θ : Set W) :
    IsBruhatIdeal cs Θ = ∀ ⦃v : W⦄, v ∈ Θ → ∀ ⦃u : W⦄, cs.BruhatLE u v → u ∈ Θ := by rfl

theorem isBruhatIdeal_iff {Θ : Set W} :
    IsBruhatIdeal cs Θ ↔ ∀ ⦃v : W⦄, v ∈ Θ → ∀ ⦃u : W⦄, cs.BruhatLE u v → u ∈ Θ := by rfl

/-- The **principal Bruhat ideal** (`w`-thickening) `{u ∈ W | u ≤ w}` generated by `w ∈ W`. -/
def principalBruhatIdeal (w : W) : Set W :=
  {u : W | cs.BruhatLE u w}

theorem principalBruhatIdeal_def (w : W) :
    principalBruhatIdeal cs w = {u : W | cs.BruhatLE u w} := by rfl

@[simp]
theorem mem_principalBruhatIdeal_iff {w u : W} :
    u ∈ principalBruhatIdeal cs w ↔ cs.BruhatLE u w := by rfl

/-- The **length-bounded Bruhat ideal** (`k`-dimensional thickening) `{u ∈ W | ℓ(u) ≤ k}`. -/
def lengthBruhatIdeal (k : ℕ) : Set W :=
  {u : W | cs.length u ≤ k}

theorem lengthBruhatIdeal_def (k : ℕ) :
    lengthBruhatIdeal cs k = {u : W | cs.length u ≤ k} := by rfl

@[simp]
theorem mem_lengthBruhatIdeal_iff {k : ℕ} {u : W} :
    u ∈ lengthBruhatIdeal cs k ↔ cs.length u ≤ k := by rfl

/-- The empty set is a Bruhat order ideal. -/
@[simp]
theorem isBruhatIdeal_empty : IsBruhatIdeal cs (∅ : Set W) :=
  fun _ hv _ _ ↦ hv

/-- The whole group `Set.univ` is a Bruhat order ideal. -/
@[simp]
theorem isBruhatIdeal_univ : IsBruhatIdeal cs (Set.univ : Set W) :=
  fun _ _ _ _ ↦ trivial

/-- Every nonempty Bruhat order ideal contains `1`. -/
theorem IsBruhatIdeal.one_mem {cs : CoxeterSystem M W} {Θ : Set W}
    (hΘ : IsBruhatIdeal cs Θ) (hne : Θ.Nonempty) : (1 : W) ∈ Θ := by
  obtain ⟨v, hv⟩ := hne
  exact hΘ hv (cs.one_bruhatLE v)

/-- Binary union of Bruhat order ideals is a Bruhat order ideal. -/
theorem IsBruhatIdeal.union {cs : CoxeterSystem M W} {Θ₁ Θ₂ : Set W}
    (h₁ : IsBruhatIdeal cs Θ₁) (h₂ : IsBruhatIdeal cs Θ₂) :
    IsBruhatIdeal cs (Θ₁ ∪ Θ₂) := by
  rintro v (hv | hv) u huv
  · exact Or.inl (h₁ hv huv)
  · exact Or.inr (h₂ hv huv)

/-- Binary intersection of Bruhat order ideals is a Bruhat order ideal. -/
theorem IsBruhatIdeal.inter {cs : CoxeterSystem M W} {Θ₁ Θ₂ : Set W}
    (h₁ : IsBruhatIdeal cs Θ₁) (h₂ : IsBruhatIdeal cs Θ₂) :
    IsBruhatIdeal cs (Θ₁ ∩ Θ₂) :=
  fun _ hv _ huv ↦ ⟨h₁ hv.1 huv, h₂ hv.2 huv⟩

/-- Arbitrary indexed union of Bruhat order ideals is a Bruhat order ideal. -/
theorem isBruhatIdeal_iUnion {ι : Sort*} {Θ : ι → Set W}
    (hΘ : ∀ i, IsBruhatIdeal cs (Θ i)) :
    IsBruhatIdeal cs (⋃ i, Θ i) := by
  intro v hv u huv
  obtain ⟨i, hi⟩ := mem_iUnion.mp hv
  exact mem_iUnion.mpr ⟨i, hΘ i hi huv⟩

/-- Group inversion preserves Bruhat order ideals (`Θ⁻¹`). -/
theorem IsBruhatIdeal.inv_image {cs : CoxeterSystem M W} {Θ : Set W}
    (hΘ : IsBruhatIdeal cs Θ) : IsBruhatIdeal cs ((·⁻¹) '' Θ) := by
  rintro _ ⟨v, hv, rfl⟩ u huv
  refine ⟨u⁻¹, hΘ hv ?_, inv_inv u⟩
  simpa using huv.inv

/-- Every principal Bruhat ideal `principalBruhatIdeal cs w` is a Bruhat order ideal. -/
theorem isBruhatIdeal_principalBruhatIdeal (w : W) :
    IsBruhatIdeal cs (principalBruhatIdeal cs w) :=
  fun _ hv _ huv ↦ huv.trans hv

/-- Monotonicity of principal Bruhat ideals:
`u ≤ w ↔ principalBruhatIdeal cs u ⊆ principalBruhatIdeal cs w`. -/
@[simp]
theorem principalBruhatIdeal_subset_iff {u w : W} :
    principalBruhatIdeal cs u ⊆ principalBruhatIdeal cs w ↔ cs.BruhatLE u w :=
  ⟨fun h ↦ h (cs.bruhatLE_refl u), fun huw _ hxu ↦ hxu.trans huw⟩

/-- At `1`, the principal Bruhat ideal is `{1}`. -/
@[simp]
theorem principalBruhatIdeal_one : principalBruhatIdeal cs (1 : W) = {1} := by
  ext u
  simp

/-- Inversion of a principal Bruhat ideal equals the principal Bruhat ideal of `w⁻¹`. -/
theorem inv_image_principalBruhatIdeal (w : W) :
    (·⁻¹) '' principalBruhatIdeal cs w = principalBruhatIdeal cs w⁻¹ := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv.inv
  · intro hu
    refine ⟨u⁻¹, ?_, inv_inv u⟩
    simpa using hu.inv

/-- Every length-bounded subset `lengthBruhatIdeal cs k` is a Bruhat order ideal. -/
theorem isBruhatIdeal_lengthBruhatIdeal (k : ℕ) :
    IsBruhatIdeal cs (lengthBruhatIdeal cs k) :=
  fun _ hv _ huv ↦ huv.length_le.trans hv

/-- At length `0`, `lengthBruhatIdeal cs 0` is `{1}`. -/
@[simp]
theorem lengthBruhatIdeal_zero : lengthBruhatIdeal cs 0 = {1} := by
  ext u
  simp [cs.length_eq_zero_iff]

/-- `lengthBruhatIdeal cs k` equals the union of `principalBruhatIdeal cs w` over `ℓ(w) ≤ k`. -/
theorem biUnion_principalBruhatIdeal_eq_lengthBruhatIdeal (k : ℕ) :
    (⋃ (w : W) (_ : cs.length w ≤ k), principalBruhatIdeal cs w) = lengthBruhatIdeal cs k := by
  ext u
  simp only [mem_iUnion, mem_principalBruhatIdeal_iff, mem_lengthBruhatIdeal_iff]
  exact ⟨fun ⟨w, hw, huw⟩ ↦ huw.length_le.trans hw, fun hu ↦ ⟨u, hu, cs.bruhatLE_refl u⟩⟩

/-- Every Bruhat order ideal equals the union of the principal ideals of its elements. -/
theorem IsBruhatIdeal.biUnion_principalBruhatIdeal {cs : CoxeterSystem M W} {Θ : Set W}
    (hΘ : IsBruhatIdeal cs Θ) :
    (⋃ w ∈ Θ, principalBruhatIdeal cs w) = Θ := by
  ext u
  simp only [mem_iUnion, mem_principalBruhatIdeal_iff]
  exact ⟨fun ⟨w, hw, huw⟩ ↦ hΘ hw huw, fun hu ↦ ⟨u, hu, cs.bruhatLE_refl u⟩⟩

/-- **Longest-element dual** $w^\vee := w_0 w$ of $w \in W$ with respect to a reference element
`w₀ : W`. -/
def longestDual (w₀ w : W) : W :=
  w₀ * w

theorem longestDual_def (w₀ w : W) : longestDual w₀ w = w₀ * w := by rfl

@[simp]
theorem longestDual_apply (w₀ w : W) : longestDual w₀ w = w₀ * w := by rfl

/-- The canonical complementary **dual Bruhat ideal** `Θ* = (w₀ • Θ)ᶜ` of `Θ ⊆ W` with respect
to `w₀ : W`. -/
def dualBruhatIdeal (w₀ : W) (Θ : Set W) : Set W :=
  (w₀ • Θ)ᶜ

theorem dualBruhatIdeal_def (w₀ : W) (Θ : Set W) :
    dualBruhatIdeal w₀ Θ = (w₀ • Θ)ᶜ := by rfl

@[simp]
theorem mem_dualBruhatIdeal_iff {w₀ : W} {Θ : Set W} {u : W} :
    u ∈ dualBruhatIdeal w₀ Θ ↔ w₀⁻¹ * u ∉ Θ := by
  simp [dualBruhatIdeal, Set.mem_smul_set_iff_inv_smul_mem]

/-- The dual of `∅` is `Set.univ`. -/
@[simp]
theorem dualBruhatIdeal_empty (w₀ : W) :
    dualBruhatIdeal w₀ (∅ : Set W) = Set.univ := by
  simp [dualBruhatIdeal]

/-- The dual of `Set.univ` is `∅`. -/
@[simp]
theorem dualBruhatIdeal_univ (w₀ : W) :
    dualBruhatIdeal w₀ (Set.univ : Set W) = ∅ := by
  ext u
  simp

/-- Dualization reverses inclusion of subsets. -/
theorem dualBruhatIdeal_antitone {w₀ : W} {Θ₁ Θ₂ : Set W} (h : Θ₁ ⊆ Θ₂) :
    dualBruhatIdeal w₀ Θ₂ ⊆ dualBruhatIdeal w₀ Θ₁ :=
  fun _ hu hmem ↦ hu (Set.smul_set_mono h hmem)

/-- Dualization turns unions into intersections. -/
theorem dualBruhatIdeal_union (w₀ : W) (Θ₁ Θ₂ : Set W) :
    dualBruhatIdeal w₀ (Θ₁ ∪ Θ₂) = dualBruhatIdeal w₀ Θ₁ ∩ dualBruhatIdeal w₀ Θ₂ := by
  ext u
  simp [not_or]

/-- Dualization turns intersections into unions. -/
theorem dualBruhatIdeal_inter (w₀ : W) (Θ₁ Θ₂ : Set W) :
    dualBruhatIdeal w₀ (Θ₁ ∩ Θ₂) = dualBruhatIdeal w₀ Θ₁ ∪ dualBruhatIdeal w₀ Θ₂ := by
  ext u
  simp only [mem_dualBruhatIdeal_iff, mem_inter_iff, mem_union]
  tauto

/-- The dual of a singleton `{w}` is `({w₀ * w})ᶜ`. -/
@[simp]
theorem dualBruhatIdeal_singleton (w₀ w : W) :
    dualBruhatIdeal w₀ ({w} : Set W) = ({w₀ * w} : Set W)ᶜ := by
  ext u
  simp [eq_inv_mul_iff_mul_eq, eq_comm]

/-- A Bruhat ideal `Θ ⊆ W` is **slim** (with respect to `w₀`) if `Θ` is disjoint from `w₀ • Θ`. -/
def IsSlimBruhatIdeal (w₀ : W) (Θ : Set W) : Prop :=
  IsBruhatIdeal cs Θ ∧ Disjoint Θ (w₀ • Θ)

theorem isSlimBruhatIdeal_def (w₀ : W) (Θ : Set W) :
    IsSlimBruhatIdeal cs w₀ Θ = (IsBruhatIdeal cs Θ ∧ Disjoint Θ (w₀ • Θ)) := by rfl

theorem isSlimBruhatIdeal_iff {w₀ : W} {Θ : Set W} :
    IsSlimBruhatIdeal cs w₀ Θ ↔ IsBruhatIdeal cs Θ ∧ Disjoint Θ (w₀ • Θ) := by rfl

/-- A Bruhat ideal `Θ ⊆ W` is **fat** (with respect to `w₀`) if `Θ ∪ (w₀ • Θ) = Set.univ`. -/
def IsFatBruhatIdeal (w₀ : W) (Θ : Set W) : Prop :=
  IsBruhatIdeal cs Θ ∧ Θ ∪ w₀ • Θ = Set.univ

theorem isFatBruhatIdeal_def (w₀ : W) (Θ : Set W) :
    IsFatBruhatIdeal cs w₀ Θ = (IsBruhatIdeal cs Θ ∧ Θ ∪ w₀ • Θ = Set.univ) := by rfl

theorem isFatBruhatIdeal_iff {w₀ : W} {Θ : Set W} :
    IsFatBruhatIdeal cs w₀ Θ ↔ IsBruhatIdeal cs Θ ∧ Θ ∪ w₀ • Θ = Set.univ := by rfl

/-- A Bruhat ideal `Θ ⊆ W` is **balanced** (with respect to `w₀`) if it is both slim and fat. -/
def IsBalancedBruhatIdeal (w₀ : W) (Θ : Set W) : Prop :=
  IsSlimBruhatIdeal cs w₀ Θ ∧ IsFatBruhatIdeal cs w₀ Θ

theorem isBalancedBruhatIdeal_def (w₀ : W) (Θ : Set W) :
    IsBalancedBruhatIdeal cs w₀ Θ =
      (IsSlimBruhatIdeal cs w₀ Θ ∧ IsFatBruhatIdeal cs w₀ Θ) := by rfl

theorem isBalancedBruhatIdeal_iff {w₀ : W} {Θ : Set W} :
    IsBalancedBruhatIdeal cs w₀ Θ ↔
      IsSlimBruhatIdeal cs w₀ Θ ∧ IsFatBruhatIdeal cs w₀ Θ := by rfl

/-- A Bruhat ideal `Θ` is slim iff `Θ ⊆ Θ*`. -/
theorem isSlimBruhatIdeal_iff_subset_dualBruhatIdeal {w₀ : W} {Θ : Set W} :
    IsSlimBruhatIdeal cs w₀ Θ ↔ IsBruhatIdeal cs Θ ∧ Θ ⊆ dualBruhatIdeal w₀ Θ := by
  rw [isSlimBruhatIdeal_iff, dualBruhatIdeal_def, Set.disjoint_left]
  rfl

/-- A Bruhat ideal `Θ` is fat iff `Θ* ⊆ Θ`. -/
theorem isFatBruhatIdeal_iff_dualBruhatIdeal_subset {w₀ : W} {Θ : Set W} :
    IsFatBruhatIdeal cs w₀ Θ ↔ IsBruhatIdeal cs Θ ∧ dualBruhatIdeal w₀ Θ ⊆ Θ := by
  rw [isFatBruhatIdeal_iff, dualBruhatIdeal_def, Set.compl_subset_iff_union, Set.union_comm]

/-- A Bruhat ideal `Θ` is balanced iff it equals its dual `Θ = Θ*`. -/
theorem isBalancedBruhatIdeal_iff_eq_dualBruhatIdeal {w₀ : W} {Θ : Set W} :
    IsBalancedBruhatIdeal cs w₀ Θ ↔ IsBruhatIdeal cs Θ ∧ Θ = dualBruhatIdeal w₀ Θ := by
  rw [isBalancedBruhatIdeal_iff, isSlimBruhatIdeal_iff_subset_dualBruhatIdeal,
    isFatBruhatIdeal_iff_dualBruhatIdeal_subset, Set.Subset.antisymm_iff]
  tauto

end BruhatIdeals

section IsLongest

variable {B W : Type*} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {w₀ : W}

/-- Membership characterization of `dualBruhatIdeal w₀ Θ` when `w₀` is the longest element
(`w₀⁻¹ = w₀`). -/
theorem mem_dualBruhatIdeal_iff_of_isLongest (hw₀ : cs.IsLongest w₀) {Θ : Set W} {u : W} :
    u ∈ dualBruhatIdeal w₀ Θ ↔ w₀ * u ∉ Θ := by
  rw [mem_dualBruhatIdeal_iff, hw₀.inv_eq]

/-- **Involutivity of dual Bruhat ideals**: when `w₀` is the longest element, `(Θ*)* = Θ`. -/
theorem dualBruhatIdeal_dualBruhatIdeal (hw₀ : cs.IsLongest w₀) (Θ : Set W) :
    dualBruhatIdeal w₀ (dualBruhatIdeal w₀ Θ) = Θ := by
  ext u
  simp [hw₀.inv_eq, hw₀.mul_mul_cancel_left]

/-- Under `IsLongest w₀`, `Θ*` is a Bruhat order ideal if and only if `Θ` is a Bruhat order
ideal. -/
theorem isBruhatIdeal_dualBruhatIdeal_iff (hw₀ : cs.IsLongest w₀) {Θ : Set W} :
    IsBruhatIdeal cs (dualBruhatIdeal w₀ Θ) ↔ IsBruhatIdeal cs Θ := by
  constructor
  · intro h v hv u huv
    by_contra hu
    have hu' : w₀ * u ∈ dualBruhatIdeal w₀ Θ := by
      rw [mem_dualBruhatIdeal_iff_of_isLongest hw₀, hw₀.mul_mul_cancel_left]
      exact hu
    have hv' : w₀ * v ∈ dualBruhatIdeal w₀ Θ :=
      h hu' (hw₀.bruhatLE_mul_left_iff.mpr huv)
    rw [mem_dualBruhatIdeal_iff_of_isLongest hw₀, hw₀.mul_mul_cancel_left] at hv'
    exact hv' hv
  · intro h v hv u huv hmem
    rw [mem_dualBruhatIdeal_iff_of_isLongest hw₀] at hv
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, hw₀.inv_eq] at hmem
    exact hv (h hmem (hw₀.bruhatLE_mul_left_iff.mpr huv))

/-- If `Θ` is a Bruhat ideal and `w₀` is the longest element, then `dualBruhatIdeal w₀ Θ` is a
Bruhat order ideal. -/
theorem IsBruhatIdeal.dualBruhatIdeal (hw₀ : cs.IsLongest w₀) {Θ : Set W}
    (hΘ : IsBruhatIdeal cs Θ) : IsBruhatIdeal cs (dualBruhatIdeal w₀ Θ) :=
  (isBruhatIdeal_dualBruhatIdeal_iff hw₀).mpr hΘ

/-- The dual of a principal Bruhat ideal `principalBruhatIdeal cs w` is
`{u : W | ¬ cs.BruhatLE (w₀ * w) u}`. -/
theorem dualBruhatIdeal_principalBruhatIdeal (hw₀ : cs.IsLongest w₀) (w : W) :
    dualBruhatIdeal w₀ (principalBruhatIdeal cs w) = {u : W | ¬ cs.BruhatLE (w₀ * w) u} := by
  ext u
  rw [mem_dualBruhatIdeal_iff_of_isLongest hw₀, mem_principalBruhatIdeal_iff, Set.mem_ofPred_eq]
  rw [← hw₀.bruhatLE_mul_left_iff, hw₀.mul_mul_cancel_left]

/-- Length of the longest-element dual: `ℓ(w₀ * w) = ℓ(w₀) - ℓ(w)`. -/
theorem length_longestDual (hw₀ : cs.IsLongest w₀) (w : W) :
    cs.length (longestDual w₀ w) = cs.length w₀ - cs.length w := by
  have h := hw₀.length_mul_left_add_length w
  rw [longestDual_apply]
  omega

/-- Applying `longestDual w₀` twice returns `w`. -/
theorem longestDual_longestDual (hw₀ : cs.IsLongest w₀) (w : W) :
    longestDual w₀ (longestDual w₀ w) = w :=
  hw₀.mul_mul_cancel_left w

/-- **Half-length slimness theorem**: if `2 * ℓ(w) < ℓ(w₀)`, then the principal Bruhat ideal
`principalBruhatIdeal cs w` is slim. -/
theorem isSlimBruhatIdeal_principal_of_two_mul_lt (hw₀ : cs.IsLongest w₀) {w : W}
    (hlt : 2 * cs.length w < cs.length w₀) :
    IsSlimBruhatIdeal cs w₀ (principalBruhatIdeal cs w) := by
  refine ⟨isBruhatIdeal_principalBruhatIdeal cs w, Set.disjoint_left.mpr ?_⟩
  rintro u hu ⟨v, hv, rfl⟩
  have hlen_u : cs.length (w₀ * v) ≤ cs.length w := hu.length_le
  have hlen_v : cs.length v ≤ cs.length w := hv.length_le
  have hsum := hw₀.length_mul_left_add_length v
  omega

/-- **Universal slimness dichotomy**: when the longest element satisfies `w₀ ≠ 1`, for every
`w ∈ W` either `principalBruhatIdeal cs w` or `principalBruhatIdeal cs (w₀ * w)` is slim. -/
theorem isSlimBruhatIdeal_principal_or_longestDual (hw₀ : cs.IsLongest w₀) (hne : w₀ ≠ 1)
    (w : W) :
    IsSlimBruhatIdeal cs w₀ (principalBruhatIdeal cs w) ∨
      IsSlimBruhatIdeal cs w₀ (principalBruhatIdeal cs (w₀ * w)) := by
  have hw_sum := hw₀.length_mul_left_add_length w
  by_cases h1 : 2 * cs.length w < cs.length w₀
  · exact Or.inl (isSlimBruhatIdeal_principal_of_two_mul_lt hw₀ h1)
  by_cases h2 : 2 * cs.length (w₀ * w) < cs.length w₀
  · exact Or.inr (isSlimBruhatIdeal_principal_of_two_mul_lt hw₀ h2)
  left
  have hmid : 2 * cs.length w = cs.length w₀ := by omega
  refine ⟨isBruhatIdeal_principalBruhatIdeal cs w, Set.disjoint_left.mpr ?_⟩
  rintro u hu ⟨v, hv, rfl⟩
  have hlen_u : cs.length (w₀ * v) ≤ cs.length w := hu.length_le
  have hlen_v : cs.length v ≤ cs.length w := hv.length_le
  have hsum := hw₀.length_mul_left_add_length v
  have heq_u : cs.length (w₀ * v) = cs.length w := by omega
  have heq_v : cs.length v = cs.length w := by omega
  have hu_eq : w₀ * v = w := by
    by_contra hne_u
    exact (hu.length_lt_of_ne hne_u).ne heq_u
  have hv_eq : v = w := by
    by_contra hne_v
    exact (hv.length_lt_of_ne hne_v).ne heq_v
  rw [hv_eq] at hu_eq
  exact hne (mul_right_cancel (hu_eq.trans (one_mul w).symm))

/-- **Complementary length disjointness**: if `ℓ(w) = k` and `k < ℓ(w₀)`, then
`lengthBruhatIdeal cs (ℓ(w₀) - 1 - k)` is disjoint from `w₀ • principalBruhatIdeal cs w`. -/
theorem disjoint_lengthBruhatIdeal_smul_principal (hw₀ : cs.IsLongest w₀) {w : W}
    (hlt : cs.length w < cs.length w₀) :
    Disjoint (lengthBruhatIdeal cs (cs.length w₀ - 1 - cs.length w))
      (w₀ • principalBruhatIdeal cs w) := by
  refine Set.disjoint_left.mpr ?_
  rintro u hu ⟨v, hv, rfl⟩
  have hlen_u : cs.length (w₀ * v) ≤ cs.length w₀ - 1 - cs.length w := hu
  have hlen_v : cs.length v ≤ cs.length w := hv.length_le
  have hsum := hw₀.length_mul_left_add_length v
  omega

/-- When `ℓ(w₀) = 2 * m + 1` is odd, `lengthBruhatIdeal cs m` is a balanced Bruhat ideal. -/
theorem isBalancedBruhatIdeal_lengthBruhatIdeal_of_odd (hw₀ : cs.IsLongest w₀) {m : ℕ}
    (hodd : cs.length w₀ = 2 * m + 1) :
    IsBalancedBruhatIdeal cs w₀ (lengthBruhatIdeal cs m) := by
  have hslim : IsSlimBruhatIdeal cs w₀ (lengthBruhatIdeal cs m) := by
    refine ⟨isBruhatIdeal_lengthBruhatIdeal cs m, Set.disjoint_left.mpr ?_⟩
    rintro u hu ⟨v, hv, rfl⟩
    have hsum := hw₀.length_mul_left_add_length v
    have hu' : cs.length (w₀ * v) ≤ m := hu
    have hv' : cs.length v ≤ m := hv
    omega
  have hfat : IsFatBruhatIdeal cs w₀ (lengthBruhatIdeal cs m) := by
    refine ⟨isBruhatIdeal_lengthBruhatIdeal cs m, Set.eq_univ_iff_forall.mpr fun u ↦ ?_⟩
    by_cases hu : cs.length u ≤ m
    · exact Or.inl hu
    · refine Or.inr ⟨w₀ * u, ?_, hw₀.mul_mul_cancel_left u⟩
      have hsum := hw₀.length_mul_left_add_length u
      simp only [mem_lengthBruhatIdeal_iff] at hu ⊢
      omega
  exact ⟨hslim, hfat⟩

end IsLongest

end PaperLib.CoxeterSystem

namespace PaperLib.TitsSystem

open TauCeti

section ChamberThickenings

variable {G : Type*} [Group G] (T : TitsSystem G)

/-- The **Schubert cell** $S_w(x) = \{y \in G / B \mid \mathrm{pos}(x, y) = w\}$ based at a chamber
`x : G ⧸ T.subgroupB`. -/
def chamberSchubertCell (x : G ⧸ T.subgroupB) (w : T.WeylGroup) : Set (G ⧸ T.subgroupB) :=
  {y : G ⧸ T.subgroupB | weylDist T x y = w}

theorem chamberSchubertCell_def (x : G ⧸ T.subgroupB) (w : T.WeylGroup) :
    chamberSchubertCell T x w = {y : G ⧸ T.subgroupB | weylDist T x y = w} := by rfl

@[simp]
theorem mem_chamberSchubertCell_iff {x y : G ⧸ T.subgroupB} {w : T.WeylGroup} :
    y ∈ chamberSchubertCell T x w ↔ weylDist T x y = w := by rfl

/-- The **chamber thickening** $\mathrm{Th}_\Theta(x) = \{y \in G / B \mid \mathrm{pos}(x, y) \in
\Theta\}$ of `x` along a Weyl subset `Θ ⊆ W`. -/
def chamberThickening (x : G ⧸ T.subgroupB) (Θ : Set T.WeylGroup) : Set (G ⧸ T.subgroupB) :=
  {y : G ⧸ T.subgroupB | weylDist T x y ∈ Θ}

theorem chamberThickening_def (x : G ⧸ T.subgroupB) (Θ : Set T.WeylGroup) :
    chamberThickening T x Θ = {y : G ⧸ T.subgroupB | weylDist T x y ∈ Θ} := by rfl

@[simp]
theorem mem_chamberThickening_iff {x y : G ⧸ T.subgroupB} {Θ : Set T.WeylGroup} :
    y ∈ chamberThickening T x Θ ↔ weylDist T x y ∈ Θ := by rfl

/-- The **$w$-thickening (Schubert locus)** $\mathrm{Th}_w(x) = \{y \in G / B \mid
\mathrm{pos}(x, y) \le w\}$ based at `x`. -/
noncomputable def chamberSchubertSet (x : G ⧸ T.subgroupB) (w : T.WeylGroup) :
    Set (G ⧸ T.subgroupB) :=
  chamberThickening T x (PaperLib.CoxeterSystem.principalBruhatIdeal T.coxeterSystem w)

theorem chamberSchubertSet_def (x : G ⧸ T.subgroupB) (w : T.WeylGroup) :
    chamberSchubertSet T x w =
      chamberThickening T x (PaperLib.CoxeterSystem.principalBruhatIdeal T.coxeterSystem w) := by
  rfl

@[simp]
theorem mem_chamberSchubertSet_iff {x y : G ⧸ T.subgroupB} {w : T.WeylGroup} :
    y ∈ chamberSchubertSet T x w ↔ T.coxeterSystem.BruhatLE (weylDist T x y) w := by rfl

/-- The **$m$-dimensional thickening** $\mathrm{Th}^m(x) = \{y \in G / B \mid D(x, y) \le m\}$ of a
chamber `x`. -/
noncomputable def chamberDimThickening (x : G ⧸ T.subgroupB) (m : ℕ) :
    Set (G ⧸ T.subgroupB) :=
  chamberThickening T x (PaperLib.CoxeterSystem.lengthBruhatIdeal T.coxeterSystem m)

theorem chamberDimThickening_def (x : G ⧸ T.subgroupB) (m : ℕ) :
    chamberDimThickening T x m =
      chamberThickening T x (PaperLib.CoxeterSystem.lengthBruhatIdeal T.coxeterSystem m) := by rfl

@[simp]
theorem mem_chamberDimThickening_iff {x y : G ⧸ T.subgroupB} {m : ℕ} :
    y ∈ chamberDimThickening T x m ↔ galleryDist T x y ≤ m := by
  simp [chamberDimThickening, galleryDist_def T]

/-- The **opposite (open Schubert) cell** $\mathrm{Opp}(x) = S_{w_0}(x)$ of chambers opposite to
`x` with respect to `w₀ : T.WeylGroup`. -/
def chamberOppositeSet (w₀ : T.WeylGroup) (x : G ⧸ T.subgroupB) : Set (G ⧸ T.subgroupB) :=
  chamberSchubertCell T x w₀

theorem chamberOppositeSet_def (w₀ : T.WeylGroup) (x : G ⧸ T.subgroupB) :
    chamberOppositeSet T w₀ x = chamberSchubertCell T x w₀ := by rfl

@[simp]
theorem mem_chamberOppositeSet_iff {w₀ : T.WeylGroup} {x y : G ⧸ T.subgroupB} :
    y ∈ chamberOppositeSet T w₀ x ↔ weylDist T x y = w₀ := by rfl

/-- The **thickening of a subset** `S ⊆ G ⧸ T.subgroupB` along `Θ ⊆ W`:
$\mathrm{Th}_\Theta(S) = \bigcup_{x \in S} \mathrm{Th}_\Theta(x)$. -/
def setThickening (Θ : Set T.WeylGroup) (S : Set (G ⧸ T.subgroupB)) : Set (G ⧸ T.subgroupB) :=
  ⋃ x ∈ S, chamberThickening T x Θ

theorem setThickening_def (Θ : Set T.WeylGroup) (S : Set (G ⧸ T.subgroupB)) :
    setThickening T Θ S = ⋃ x ∈ S, chamberThickening T x Θ := by rfl

theorem mem_setThickening_iff {Θ : Set T.WeylGroup} {S : Set (G ⧸ T.subgroupB)}
    {y : G ⧸ T.subgroupB} :
    y ∈ setThickening T Θ S ↔ ∃ x ∈ S, weylDist T x y ∈ Θ := by
  simp [setThickening]

/-- A subset `Λ ⊆ G ⧸ T.subgroupB` is **antipodal** (with respect to `w₀`) if any two distinct
chambers in `Λ` are opposite (`weylDist T x y = w₀`). -/
def IsAntipodalChamberSet (w₀ : T.WeylGroup) (Λ : Set (G ⧸ T.subgroupB)) : Prop :=
  ∀ ⦃x : G ⧸ T.subgroupB⦄, x ∈ Λ → ∀ ⦃y : G ⧸ T.subgroupB⦄, y ∈ Λ → x ≠ y →
    y ∈ chamberOppositeSet T w₀ x

theorem isAntipodalChamberSet_def (w₀ : T.WeylGroup) (Λ : Set (G ⧸ T.subgroupB)) :
    IsAntipodalChamberSet T w₀ Λ =
      (∀ ⦃x : G ⧸ T.subgroupB⦄, x ∈ Λ → ∀ ⦃y : G ⧸ T.subgroupB⦄, y ∈ Λ → x ≠ y →
        y ∈ chamberOppositeSet T w₀ x) := by rfl

theorem isAntipodalChamberSet_iff {w₀ : T.WeylGroup} {Λ : Set (G ⧸ T.subgroupB)} :
    IsAntipodalChamberSet T w₀ Λ ↔
      ∀ ⦃x : G ⧸ T.subgroupB⦄, x ∈ Λ → ∀ ⦃y : G ⧸ T.subgroupB⦄, y ∈ Λ → x ≠ y →
        weylDist T x y = w₀ := by rfl

/-- At `w = 1`, the Schubert cell `S_1(x)` and Schubert set `Th_1(x)` both equal `{x}`. -/
@[simp]
theorem chamberSchubertCell_one (x : G ⧸ T.subgroupB) :
    chamberSchubertCell T x 1 = {x} := by
  ext y
  simp [weylDist_eq_one_iff T, eq_comm]

@[simp]
theorem chamberSchubertSet_one (x : G ⧸ T.subgroupB) :
    chamberSchubertSet T x 1 = {x} := by
  ext y
  simp [weylDist_eq_one_iff T, eq_comm]

@[simp]
theorem chamberDimThickening_zero (x : G ⧸ T.subgroupB) :
    chamberDimThickening T x 0 = {x} := by
  ext y
  simp [galleryDist_eq_zero_iff T, eq_comm]

/-- Monotonicity of `chamberSchubertSet T x w` in `w` under `BruhatLE`. -/
theorem chamberSchubertSet_mono (x : G ⧸ T.subgroupB) {u w : T.WeylGroup}
    (huw : T.coxeterSystem.BruhatLE u w) :
    chamberSchubertSet T x u ⊆ chamberSchubertSet T x w :=
  fun _ hy ↦ hy.trans huw

/-- `G`-equivariance of Schubert cells: `g • S_w(x) = S_w(g • x)`. -/
@[simp]
theorem smul_chamberSchubertCell (g : G) (x : G ⧸ T.subgroupB) (w : T.WeylGroup) :
    g • chamberSchubertCell T x w = chamberSchubertCell T (g • x) w := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [weylDist_smul T] using hz
  · intro hy
    rw [mem_chamberSchubertCell_iff] at hy
    refine ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩
    rw [mem_chamberSchubertCell_iff]
    have h := weylDist_smul T g⁻¹ (g • x) y
    rwa [inv_smul_smul, hy] at h

/-- `G`-equivariance of chamber thickenings: `g • Th_Θ(x) = Th_Θ(g • x)`. -/
@[simp]
theorem smul_chamberThickening (g : G) (x : G ⧸ T.subgroupB) (Θ : Set T.WeylGroup) :
    g • chamberThickening T x Θ = chamberThickening T (g • x) Θ := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [weylDist_smul T] using hz
  · intro hy
    rw [mem_chamberThickening_iff] at hy
    refine ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩
    rw [mem_chamberThickening_iff]
    have h := weylDist_smul T g⁻¹ (g • x) y
    rw [inv_smul_smul] at h
    rwa [h]

/-- `G`-equivariance of `chamberSchubertSet`. -/
@[simp]
theorem smul_chamberSchubertSet (g : G) (x : G ⧸ T.subgroupB) (w : T.WeylGroup) :
    g • chamberSchubertSet T x w = chamberSchubertSet T (g • x) w :=
  smul_chamberThickening T g x _

/-- `G`-equivariance of `chamberDimThickening`. -/
@[simp]
theorem smul_chamberDimThickening (g : G) (x : G ⧸ T.subgroupB) (m : ℕ) :
    g • chamberDimThickening T x m = chamberDimThickening T (g • x) m :=
  smul_chamberThickening T g x _

/-- Distinct Weyl elements determine disjoint Schubert cells `S_w(x)`. -/
theorem pairwise_disjoint_chamberSchubertCell (x : G ⧸ T.subgroupB) :
    Pairwise (Function.onFun Disjoint (chamberSchubertCell T x)) := by
  intro u v huv
  refine Set.disjoint_left.mpr fun y hyu hyv ↦ huv ?_
  rw [mem_chamberSchubertCell_iff] at hyu hyv
  exact hyu.symm.trans hyv

/-- The Schubert cells `S_w(x)` cover `G ⧸ T.subgroupB`. -/
theorem iUnion_chamberSchubertCell_eq_univ (x : G ⧸ T.subgroupB) :
    (⋃ w : T.WeylGroup, chamberSchubertCell T x w) = Set.univ := by
  ext y
  simp

/-- Symmetry of dimensional thickenings: `y ∈ Th^m(x) ↔ x ∈ Th^m(y)` via symmetry of
`galleryDist`. -/
theorem mem_chamberDimThickening_comm {x y : G ⧸ T.subgroupB} {m : ℕ} :
    y ∈ chamberDimThickening T x m ↔ x ∈ chamberDimThickening T y m := by
  simp [galleryDist_comm T]

/-- A chamber `y` lies in the `m`-dimensional thickening of `S` iff `S ∩ Th^m(y)` is nonempty. -/
theorem mem_setThickening_lengthBruhatIdeal_iff {S : Set (G ⧸ T.subgroupB)} {m : ℕ}
    {y : G ⧸ T.subgroupB} :
    y ∈ setThickening T (PaperLib.CoxeterSystem.lengthBruhatIdeal T.coxeterSystem m) S ↔
      (S ∩ chamberDimThickening T y m).Nonempty := by
  simp only [mem_setThickening_iff, PaperLib.CoxeterSystem.mem_lengthBruhatIdeal_iff,
    Set.Nonempty, mem_inter_iff, mem_chamberDimThickening_iff, ← galleryDist_def T]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hyx⟩ ↦ ⟨x, hx, ?_⟩⟩
  · rwa [galleryDist_comm T]
  · rwa [galleryDist_comm T]

/-- Complement of the opposite locus `Opp(x)` when `ℓ(w₀) = n + 1`: a chamber is non-opposite to `x`
iff it lies in `Th^n(x)`. -/
theorem compl_chamberOppositeSet_eq_chamberDimThickening {w₀ : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) {n : ℕ} (hlen : T.coxeterSystem.length w₀ = n + 1)
    (x : G ⧸ T.subgroupB) :
    (chamberOppositeSet T w₀ x)ᶜ = chamberDimThickening T x n := by
  ext y
  simp only [mem_compl_iff, mem_chamberOppositeSet_iff, mem_chamberDimThickening_iff,
    galleryDist_def T]
  constructor
  · intro hne
    have hle : T.coxeterSystem.BruhatLE (weylDist T x y) w₀ := hw₀.bruhatLE _
    have hlt := hle.length_lt_of_ne hne
    omega
  · intro hle heq
    rw [heq, hlen] at hle
    omega

/-- **Disjointness of dimensional thickenings over an antipodal set**: for `2 * k < ℓ(w₀)`,
`Th^k(x)` and `Th^k(y)` are disjoint for all distinct chambers `x, y` in an antipodal set `Λ`. -/
theorem IsAntipodalChamberSet.disjoint_chamberDimThickening {T : TitsSystem G} {w₀ : T.WeylGroup}
    {Λ : Set (G ⧸ T.subgroupB)} (hΛ : IsAntipodalChamberSet T w₀ Λ) {k : ℕ}
    (hk : 2 * k < T.coxeterSystem.length w₀) {x y : G ⧸ T.subgroupB}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hne : x ≠ y) :
    Disjoint (chamberDimThickening T x k) (chamberDimThickening T y k) := by
  refine Set.disjoint_left.mpr fun z hxz hyz ↦ ?_
  have hxy : weylDist T x y = w₀ := hΛ hx hy hne
  have htri : galleryDist T x y ≤ galleryDist T x z + galleryDist T z y :=
    galleryDist_triangle T x z y
  rw [galleryDist_def T x y, hxy] at htri
  rw [mem_chamberDimThickening_iff] at hxz hyz
  rw [galleryDist_comm T z y] at htri
  omega

private lemma mem_bruhatCell_mul_bruhatCell_exists_bruhatLE
    (k : ℕ) : ∀ (u w : T.WeylGroup) (_ : T.coxeterSystem.length u = k) {g : G},
      g ∈ T.bruhatCell u * T.bruhatCell w →
      ∃ u' : T.WeylGroup, T.coxeterSystem.BruhatLE u' u ∧ g ∈ T.bruhatCell (u' * w) := by
  induction k with
  | zero =>
    intro u w hu g hg
    have hu1 : u = 1 := T.coxeterSystem.length_eq_zero_iff.mp hu
    subst hu1
    have hmul : T.bruhatCell 1 * T.bruhatCell w = T.bruhatCell (1 * w) :=
      bruhatCell_mul_bruhatCell_of_length_eq T (by simp)
    rw [hmul] at hg
    exact ⟨1, T.coxeterSystem.bruhatLE_refl 1, hg⟩
  | succ k ih =>
    intro u w hu g hg
    obtain ⟨ω, hω, hu_prod⟩ := T.coxeterSystem.exists_isReduced u
    cases ω with
    | nil =>
      rw [T.coxeterSystem.wordProd_nil] at hu_prod
      subst hu_prod
      simp at hu
    | cons s τ =>
      have hτ : T.coxeterSystem.IsReduced τ := by
        simpa using hω.drop 1
      let u₁ : T.WeylGroup := T.coxeterSystem.wordProd τ
      have hu_eq : T.coxeterSystem.simple s * u₁ = u := by
        rw [hu_prod, T.coxeterSystem.wordProd_cons]
      have hlen_u₁ : T.coxeterSystem.length u₁ = k := by
        have hlen_ω : T.coxeterSystem.length u = (s :: τ).length := by
          rw [hu_prod]; exact hω
        have hlen_τ : T.coxeterSystem.length u₁ = τ.length := hτ
        simp only [List.length_cons] at hlen_ω
        omega
      have hnotdesc : ¬ T.coxeterSystem.IsLeftDescent u₁ s := by
        rw [T.coxeterSystem.isLeftDescent_iff, hu_eq]
        omega
      have hstep : T.coxeterSystem.BruhatStep u₁ u := by
        rw [← hu_eq]
        exact T.coxeterSystem.bruhatStep_simple_mul s (by rw [hu_eq]; omega)
      have hlen_add : T.coxeterSystem.length u =
          T.coxeterSystem.length (T.coxeterSystem.simple s) + T.coxeterSystem.length u₁ := by
        rw [T.coxeterSystem.length_simple, hlen_u₁, hu]
        omega
      have hcell : T.bruhatCell u =
          T.bruhatCell (T.coxeterSystem.simple s) * T.bruhatCell u₁ := by
        conv_lhs => rw [← hu_eq]
        exact (bruhatCell_mul_bruhatCell_of_length_eq T (by rw [hu_eq]; exact hlen_add)).symm
      rw [hcell, mul_assoc] at hg
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨u', hu'le, hb'⟩ := ih u₁ w hlen_u₁ hb
      have hab : a * b ∈ T.bruhatCell (s : T.WeylGroup) * T.bruhatCell (u' * w) := by
        refine Set.mem_mul.mpr ⟨a, ?_, b, hb', rfl⟩
        simpa [T.coxeterSystem_simple] using ha
      have hsub := T.bruhatCell_mul_subset_union_of_mem_simple s.property (u' * w) hab
      rcases hsub with h1 | h2
      · refine ⟨(s : T.WeylGroup) * u', ?_, by simpa [mul_assoc] using h1⟩
        rw [← hu_eq, ← T.coxeterSystem_simple s]
        by_cases hds : T.coxeterSystem.IsLeftDescent u' s
        · have hle1 : T.coxeterSystem.BruhatLE (T.coxeterSystem.simple s * u') u' :=
            (T.coxeterSystem.bruhatLE_refl u').simple_mul_of_isLeftDescent s hds
          exact hle1.trans (hu'le.trans (by rw [hu_eq]; exact hstep.bruhatLE))
        · exact hu'le.simple_mul_of_not_isLeftDescent s hnotdesc
      · exact ⟨u', hu'le.trans hstep.bruhatLE, h2⟩

/-- **Building-level disjointness of slim thickenings over an antipodal set**:
if `Λ ⊆ G ⧸ T.subgroupB` is `w₀`-antipodal and `Θ ⊆ W` is a slim Bruhat ideal with respect to `w₀`,
then `chamberThickening T x Θ` and `chamberThickening T y Θ` are disjoint for all distinct
`x, y ∈ Λ`. -/
theorem IsAntipodalChamberSet.disjoint_chamberThickening_of_isSlim
    {T : TitsSystem G} {w₀ : T.WeylGroup} {Λ : Set (G ⧸ T.subgroupB)}
    (hΛ : IsAntipodalChamberSet T w₀ Λ) {Θ : Set T.WeylGroup}
    (hslim : PaperLib.CoxeterSystem.IsSlimBruhatIdeal T.coxeterSystem w₀ Θ)
    {x y : G ⧸ T.subgroupB} (hx : x ∈ Λ) (hy : y ∈ Λ) (hne : x ≠ y) :
    Disjoint (chamberThickening T x Θ) (chamberThickening T y Θ) := by
  refine Set.disjoint_left.mpr fun z hxz hyz ↦ ?_
  have hxy : weylDist T x y = w₀ := hΛ hx hy hne
  rw [mem_chamberThickening_iff] at hxz hyz
  obtain ⟨gx, rfl⟩ := Quotient.exists_rep x
  obtain ⟨gy, rfl⟩ := Quotient.exists_rep y
  obtain ⟨gz, rfl⟩ := Quotient.exists_rep z
  set u := weylDist T (gx : G ⧸ T.subgroupB) (gz : G ⧸ T.subgroupB)
  set v := weylDist T (gy : G ⧸ T.subgroupB) (gz : G ⧸ T.subgroupB)
  have hgx_gz : gx⁻¹ * gz ∈ T.bruhatCell u := mem_bruhatCell_weylDist T gx gz
  have hgz_gy : gz⁻¹ * gy ∈ T.bruhatCell v⁻¹ := by
    rw [← weylDist_symm T (gy : G ⧸ T.subgroupB) (gz : G ⧸ T.subgroupB)]
    exact mem_bruhatCell_weylDist T gz gy
  have hmul : gx⁻¹ * gy ∈ T.bruhatCell u * T.bruhatCell v⁻¹ := by
    refine Set.mem_mul.mpr ⟨gx⁻¹ * gz, hgx_gz, gz⁻¹ * gy, hgz_gy, ?_⟩
    group
  obtain ⟨u', hu'le, hu'cell⟩ :=
    mem_bruhatCell_mul_bruhatCell_exists_bruhatLE T (T.coxeterSystem.length u) u v⁻¹ rfl hmul
  have hw₀cell : gx⁻¹ * gy ∈ T.bruhatCell w₀ := by
    rw [← hxy]
    exact mem_bruhatCell_weylDist T gx gy
  have hw₀eq : w₀ = u' * v⁻¹ :=
    (T.existsUnique_mem_bruhatCell (gx⁻¹ * gy)).unique hw₀cell hu'cell
  have hu'eq : w₀ * v = u' := by
    rw [hw₀eq, mul_assoc, inv_mul_cancel, mul_one]
  have hu'mem : u' ∈ Θ := hslim.1 hxz hu'le
  exact hslim.2.le_bot ⟨hu'mem, ⟨v, hyz, hu'eq⟩⟩

/-- Inside the standard apartment, any slim Bruhat ideal `Θ` produces disjoint apartment traces
around opposite chambers `apartmentEmbedding T 1` and `apartmentEmbedding T w₀`. -/
theorem disjoint_preimage_apartmentEmbedding_chamberThickening_of_isSlim
    {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀) {Θ : Set T.WeylGroup}
    (hslim : PaperLib.CoxeterSystem.IsSlimBruhatIdeal T.coxeterSystem w₀ Θ) :
    Disjoint (apartmentEmbedding T ⁻¹' chamberThickening T (apartmentEmbedding T 1) Θ)
      (apartmentEmbedding T ⁻¹' chamberThickening T (apartmentEmbedding T w₀) Θ) := by
  refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
  simp only [mem_preimage, mem_chamberThickening_iff,
    weylDist_apartmentEmbedding T, inv_one, one_mul, hw₀.inv_eq] at hu₁ hu₂
  exact hslim.2.le_bot ⟨hu₁, ⟨w₀ * u, hu₂, hw₀.mul_mul_cancel_left u⟩⟩

end ChamberThickenings

end PaperLib.TitsSystem

namespace PaperLib

open TauCeti

/-- Non-degenerate witness on `glTitsSystem ℚ 1`: `lengthBruhatIdeal 0 = {1}` is balanced (hence
slim and fat), `principalBruhatIdeal s₀ = Set.univ` is not slim, and the antipodal chamber pair
`{1·B, s₀·B}` in `GL₂(ℚ) / B` has nonempty disjoint slim thickenings. -/
example :
    let _ : Nontrivial ℚˣ := ⟨⟨1, -1, by decide⟩⟩
    let T := glTitsSystem ℚ 1
    let cs := T.coxeterSystem
    let w₀ : T.WeylGroup := (glTitsSystemSimple ℚ 1 0 : T.WeylGroup)
    let Λ : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.subgroupB) :=
      {PaperLib.TitsSystem.apartmentEmbedding T 1,
        PaperLib.TitsSystem.apartmentEmbedding T w₀}
    cs.IsLongest w₀ ∧
      PaperLib.CoxeterSystem.IsBalancedBruhatIdeal cs w₀
        (PaperLib.CoxeterSystem.lengthBruhatIdeal cs 0) ∧
      ¬ PaperLib.CoxeterSystem.IsSlimBruhatIdeal cs w₀
        (PaperLib.CoxeterSystem.principalBruhatIdeal cs w₀) ∧
      PaperLib.TitsSystem.IsAntipodalChamberSet T w₀ Λ ∧
      Disjoint
        (PaperLib.TitsSystem.chamberThickening T (PaperLib.TitsSystem.apartmentEmbedding T 1)
          (PaperLib.CoxeterSystem.lengthBruhatIdeal cs 0))
        (PaperLib.TitsSystem.chamberThickening T (PaperLib.TitsSystem.apartmentEmbedding T w₀)
          (PaperLib.CoxeterSystem.lengthBruhatIdeal cs 0)) := by
  let _ : Nontrivial ℚˣ := ⟨⟨1, -1, by decide⟩⟩
  set T := glTitsSystem ℚ 1
  set cs := T.coxeterSystem
  set s₀ := glTitsSystemSimple ℚ 1 0
  set w₀ : T.WeylGroup := (s₀ : T.WeylGroup)
  set Λ : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.subgroupB) :=
    {PaperLib.TitsSystem.apartmentEmbedding T 1,
      PaperLib.TitsSystem.apartmentEmbedding T w₀}
  let e := glTitsSystemWeylGroupMulEquivPerm ℚ 1
  have hew₀ : e w₀ = Equiv.swap 0 1 := by
    simp [e, w₀, s₀, coe_glTitsSystemSimple, glTitsSystemWeylGroupMulEquivPerm_simpleRep]
  have hw₀_cases : ∀ u : T.WeylGroup, u = 1 ∨ u = w₀ := by
    intro u
    have hperm : ∀ p : Equiv.Perm (Fin 2), p = 1 ∨ p = Equiv.swap 0 1 := by decide
    rcases hperm (e u) with h1 | h2
    · exact Or.inl (e.injective (h1.trans (map_one e).symm))
    · exact Or.inr (e.injective (h2.trans hew₀.symm))
  have hsq : w₀ * w₀ = 1 := T.simple_mul_simple_self s₀.property
  have hne : w₀ ≠ 1 := T.simple_ne_one s₀.property
  have hlen : cs.length w₀ = 1 := by
    have h : w₀ = cs.simple s₀ := (T.coxeterSystem_simple s₀).symm
    rw [h, cs.length_simple]
  have hw₀ : cs.IsLongest w₀ := by
    rw [cs.isLongest_iff]
    intro u
    rcases hw₀_cases u with rfl | rfl
    · simp [hlen]
    · simp [hsq, hlen]
  have hbal : PaperLib.CoxeterSystem.IsBalancedBruhatIdeal cs w₀
      (PaperLib.CoxeterSystem.lengthBruhatIdeal cs 0) :=
    PaperLib.CoxeterSystem.isBalancedBruhatIdeal_lengthBruhatIdeal_of_odd hw₀ (m := 0)
      (by omega)
  have hnot : ¬ PaperLib.CoxeterSystem.IsSlimBruhatIdeal cs w₀
      (PaperLib.CoxeterSystem.principalBruhatIdeal cs w₀) := by
    intro hslim
    have h1 : w₀ ∈ PaperLib.CoxeterSystem.principalBruhatIdeal cs w₀ := cs.bruhatLE_refl w₀
    have h2 : w₀ ∈ w₀ • PaperLib.CoxeterSystem.principalBruhatIdeal cs w₀ :=
      ⟨1, cs.one_bruhatLE w₀, mul_one w₀⟩
    exact hslim.2.le_bot ⟨h1, h2⟩
  have hΛ : PaperLib.TitsSystem.IsAntipodalChamberSet T w₀ Λ := by
    intro x hx y hy hxy
    simp only [Λ, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · rw [PaperLib.TitsSystem.mem_chamberOppositeSet_iff,
        PaperLib.TitsSystem.weylDist_apartmentEmbedding, inv_one, one_mul]
    · rw [PaperLib.TitsSystem.mem_chamberOppositeSet_iff,
        PaperLib.TitsSystem.weylDist_apartmentEmbedding, hw₀.inv_eq, mul_one]
    · exact (hxy rfl).elim
  have hne_ch : PaperLib.TitsSystem.apartmentEmbedding T 1 ≠
      PaperLib.TitsSystem.apartmentEmbedding T w₀ := by
    intro heq
    exact hne ((PaperLib.TitsSystem.apartmentEmbedding T).injective heq.symm)
  refine ⟨hw₀, hbal, hnot, hΛ, ?_⟩
  exact hΛ.disjoint_chamberThickening_of_isSlim hbal.1
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) hne_ch

end PaperLib
