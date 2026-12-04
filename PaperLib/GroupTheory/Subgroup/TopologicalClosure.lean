/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Data.Int.Interval

/-!
# Tail Power Density, Polish/Baire Property, and Abelianity in Cyclic Subgroup Closures

This module develops the topological-group theory of discrete and non-discrete subgroups and
topological closures of cyclic subgroups:

1. **Identity-neighborhood criteria (`Subgroup`)**: characterizations of discrete and non-discrete
   subgroups of topological groups via neighborhoods of `1`, upward monotonicity, preservation under
   topological closure, and infinite local intersection in `T1Space` groups.
2. **Polish and Baire closure theorems (`Subgroup`)**: `Subgroup.polishSpace_topologicalClosure`
   and `Subgroup.baireSpace_topologicalClosure` for closed subgroups of Polish topological groups.
3. **Tail power density (`Subgroup`)**: in a `T1Space` topological group, if `Subgroup.zpowers γ`
   is non-discrete, then for every `n₀ : ℕ` the closure of `{γ ^ n | n₀ ≤ n}` equals the full
   closure of `Subgroup.zpowers γ` and is dense in `(Subgroup.zpowers γ).topologicalClosure`
   (together with a discrete `Multiplicative ℤ` sharpness witness).
4. **Abelianity of cyclic closures (`Subgroup`)**: in a Hausdorff (`T2Space`) topological group,
   any two elements in `(Subgroup.zpowers γ).topologicalClosure` commute.

## Main declarations

- `Subgroup.discreteTopology_subgroup_iff_isOpen_singleton_one`,
  `Subgroup.discreteTopology_iff_exists_nhds_one`, `Subgroup.not_discreteTopology_iff`,
  `Subgroup.not_discreteTopology_of_le`, `Subgroup.not_discreteTopology_topologicalClosure`,
  `Subgroup.not_discreteTopology_topologicalClosure_zpowers`,
  `Subgroup.infinite_inter_of_not_discreteTopology`.
- `Subgroup.polishSpace_topologicalClosure`, `Subgroup.baireSpace_topologicalClosure`.
- `Subgroup.closure_image_pow_Ici_eq_closure_zpowers`,
  `Subgroup.closure_range_pow_eq_closure_zpowers`,
  `Subgroup.dense_powers_ge_topologicalClosure_zpowers`,
  `Subgroup.powTopologicalClosureZpowers`, `Subgroup.powTopologicalClosureZpowers_def`,
  `Subgroup.coe_powTopologicalClosureZpowers`,
  `Subgroup.dense_image_powTopologicalClosureZpowers_Ici`,
  `Subgroup.closure_image_pow_Ici_ne_closure_zpowers_multiplicative_int`.
- `Subgroup.commute_of_mem_topologicalClosure_zpowers_mem`,
  `Subgroup.commute_of_mem_topologicalClosure_zpowers`.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Subgroup

section SubgroupDiscreteness

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A subgroup `H` of a topological group `G` carries the discrete subspace topology if and only if
the identity singleton `{(1 : ↥H)}` is open in `↥H`. -/
theorem discreteTopology_subgroup_iff_isOpen_singleton_one (H : Subgroup G) :
    DiscreteTopology ↥H ↔ IsOpen ({(1 : ↥H)} : Set ↥H) :=
  discreteTopology_iff_isOpen_singleton_one (G := ↥H)

/-- A subgroup `H` of a topological group `G` is discrete if and only if some neighborhood of `1`
in `G` meets `H` solely at `1`. -/
theorem discreteTopology_iff_exists_nhds_one (H : Subgroup G) :
    DiscreteTopology ↥H ↔ ∃ U ∈ 𝓝 (1 : G), ∀ h ∈ H, h ∈ U → h = 1 := by
  rw [discreteTopology_subgroup_iff_isOpen_singleton_one, isOpen_induced_iff]
  constructor
  · rintro ⟨U, hUopen, hUeq⟩
    have h1U : (1 : G) ∈ U := by
      have hmem : (1 : ↥H) ∈ (Subtype.val : ↥H → G) ⁻¹' U := by simp [hUeq]
      exact hmem
    refine ⟨U, hUopen.mem_nhds h1U, fun h hhH hhU ↦ ?_⟩
    have hmem : (⟨h, hhH⟩ : ↥H) ∈ ({(1 : ↥H)} : Set ↥H) := by
      rw [← hUeq]
      exact hhU
    exact congrArg Subtype.val hmem
  · rintro ⟨U, hU, hU1⟩
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, h1V⟩
    refine ⟨V, hVopen, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr h1V)⟩
    rintro ⟨h, hhH⟩ hhV
    exact Set.mem_singleton_iff.mpr (Subtype.ext (hU1 h hhH (hVU hhV)))

/-- A subgroup `H` of a topological group `G` is non-discrete if and only if every neighborhood of
`1` in `G` contains a nontrivial element of `H`. -/
theorem not_discreteTopology_iff (H : Subgroup G) :
    ¬ DiscreteTopology ↥H ↔ ∀ U ∈ 𝓝 (1 : G), ∃ h ∈ H, h ∈ U ∧ h ≠ 1 := by
  rw [discreteTopology_iff_exists_nhds_one]
  push Not
  rfl

/-- Non-discreteness passes upward to larger subgroups `H ≤ K`. -/
theorem not_discreteTopology_of_le {H K : Subgroup G} (hHK : H ≤ K)
    (hH : ¬ DiscreteTopology ↥H) : ¬ DiscreteTopology ↥K := by
  rw [not_discreteTopology_iff] at hH ⊢
  intro U hU
  obtain ⟨h, hhH, hhU, hh1⟩ := hH U hU
  exact ⟨h, hHK hhH, hhU, hh1⟩

/-- If a subgroup `H` of a topological group is non-discrete, then its topological closure
`H.topologicalClosure` is also non-discrete. -/
theorem not_discreteTopology_topologicalClosure {H : Subgroup G}
    (hH : ¬ DiscreteTopology ↥H) : ¬ DiscreteTopology ↥H.topologicalClosure :=
  not_discreteTopology_of_le H.le_topologicalClosure hH

/-- If the cyclic subgroup `Subgroup.zpowers γ` is non-discrete, then its topological closure
`(Subgroup.zpowers γ).topologicalClosure` is also non-discrete. -/
theorem not_discreteTopology_topologicalClosure_zpowers {γ : G}
    (hγ : ¬ DiscreteTopology ↥(Subgroup.zpowers γ)) :
    ¬ DiscreteTopology ↥(Subgroup.zpowers γ).topologicalClosure :=
  not_discreteTopology_topologicalClosure hγ

/-- In a `T1Space` topological group `G`, if `H : Subgroup G` is non-discrete, then every
neighborhood of `1` in `G` meets `H` in an infinite set. -/
theorem infinite_inter_of_not_discreteTopology [T1Space G] {H : Subgroup G}
    (hH : ¬ DiscreteTopology ↥H) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    (U ∩ (H : Set G)).Infinite := by
  intro hfin
  let F : Set G := (U ∩ (H : Set G)) \ {1}
  have hF_closed : IsClosed F := (hfin.subset Set.sdiff_subset).isClosed
  have h1F : (1 : G) ∈ Fᶜ := by simp [F]
  have hV : U ∩ Fᶜ ∈ 𝓝 (1 : G) := Filter.inter_mem hU (hF_closed.isOpen_compl.mem_nhds h1F)
  obtain ⟨h, hhH, ⟨hhU, hhFc⟩, hh1⟩ := (not_discreteTopology_iff H).mp hH _ hV
  exact hhFc ⟨⟨hhU, hhH⟩, hh1⟩

end SubgroupDiscreteness

section PolishAndBaire

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The topological closure `H.topologicalClosure` of a subgroup `H` of a Polish topological group
`G` is a Polish space in the subspace topology. -/
theorem polishSpace_topologicalClosure (H : Subgroup G) : PolishSpace ↥H.topologicalClosure :=
  IsClosed.polishSpace H.isClosed_topologicalClosure

/-- The topological closure `H.topologicalClosure` of a subgroup `H` of a Polish topological group
`G` is a Baire space in the subspace topology. -/
theorem baireSpace_topologicalClosure (H : Subgroup G) : BaireSpace ↥H.topologicalClosure :=
  let _ : PolishSpace ↥H.topologicalClosure := polishSpace_topologicalClosure H
  BaireSpace.of_completelyPseudoMetrizable

end PolishAndBaire

section TailPowerDensity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]

/-- **Tail power density in non-discrete cyclic closures**: in a `T1Space` topological group `G`,
if `Subgroup.zpowers γ` is non-discrete, then for every cutoff `n₀ : ℕ` the closure of the natural
power tail `(fun n : ℕ ↦ γ ^ n) '' Set.Ici n₀` equals the full closure of `Subgroup.zpowers γ`. -/
theorem closure_image_pow_Ici_eq_closure_zpowers {γ : G}
    (hγ : ¬ DiscreteTopology ↥(Subgroup.zpowers γ)) (n₀ : ℕ) :
    _root_.closure ((fun n : ℕ ↦ γ ^ n) '' Set.Ici n₀) =
      _root_.closure (Subgroup.zpowers γ : Set G) := by
  apply Set.Subset.antisymm
  · refine _root_.closure_mono ?_
    rintro _ ⟨n, -, rfl⟩
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers γ) n
  · refine _root_.closure_minimal ?_ isClosed_closure
    intro x hx
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [mem_closure_iff]
    intro W hW hγm
    rcases le_or_gt (n₀ : ℤ) m with hle | hlt
    · let k : ℕ := m.toNat
      have hm_nonneg : 0 ≤ m := le_trans (Nat.cast_nonneg n₀) hle
      have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
      have hk_ge : n₀ ≤ k := by omega
      have hpow : γ ^ k = γ ^ m := by rw [← zpow_natCast, hk_eq]
      exact ⟨γ ^ k, hpow.symm ▸ hγm, k, hk_ge, rfl⟩
    · let N : ℤ := (n₀ : ℤ) - m
      let U' : Set G := (· * γ ^ m) ⁻¹' W
      have hU'_open : IsOpen U' := hW.preimage (continuous_mul_const (γ ^ m))
      have h1U' : (1 : G) ∈ U' := by
        change (1 : G) * γ ^ m ∈ W
        simpa using hγm
      have hU'_nhds : U' ∈ 𝓝 (1 : G) := hU'_open.mem_nhds h1U'
      have hU'inv_nhds : U'⁻¹ ∈ 𝓝 (1 : G) := by
        have hopen_inv : IsOpen (U'⁻¹) := hU'_open.preimage continuous_inv
        have h1_inv : (1 : G) ∈ U'⁻¹ := by simpa using h1U'
        exact hopen_inv.mem_nhds h1_inv
      let U'' : Set G := U' ∩ U'⁻¹
      have hU''_nhds : U'' ∈ 𝓝 (1 : G) := Filter.inter_mem hU'_nhds hU'inv_nhds
      let F : Set G := (fun k : ℤ ↦ γ ^ k) '' Set.Ioo (-N) N
      have hF_fin : F.Finite := (Set.finite_Ioo (-N) N).image _
      have hinf : (U'' ∩ (Subgroup.zpowers γ : Set G)).Infinite :=
        infinite_inter_of_not_discreteTopology hγ hU''_nhds
      obtain ⟨y, ⟨⟨hyU', hyU'inv⟩, hyZ⟩, hyF⟩ := (hinf.sdiff hF_fin).nonempty
      obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyZ
      have hr_out : ¬ (-N < r ∧ r < N) := fun hmem ↦ hyF ⟨r, hmem, rfl⟩
      rcases le_or_gt N r with hNr | hrN
      · have hrm_ge : (n₀ : ℤ) ≤ r + m := by omega
        let k : ℕ := (r + m).toNat
        have hk_eq : (k : ℤ) = r + m :=
          Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg n₀) hrm_ge)
        have hk_ge : n₀ ≤ k := by omega
        have hkW : γ ^ k ∈ W := by
          have hmulW : γ ^ r * γ ^ m ∈ W := hyU'
          rwa [← zpow_add, ← hk_eq, zpow_natCast] at hmulW
        exact ⟨γ ^ k, hkW, k, hk_ge, rfl⟩
      · have hr_le : r ≤ -N := by omega
        have hrm_ge : (n₀ : ℤ) ≤ -r + m := by omega
        let k : ℕ := (-r + m).toNat
        have hk_eq : (k : ℤ) = -r + m :=
          Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg n₀) hrm_ge)
        have hk_ge : n₀ ≤ k := by omega
        have hkW : γ ^ k ∈ W := by
          have hinv_mem : (γ ^ r)⁻¹ ∈ U' := Set.mem_inv.mp hyU'inv
          have hmulW : (γ ^ r)⁻¹ * γ ^ m ∈ W := hinv_mem
          rwa [← zpow_neg, ← zpow_add, ← hk_eq, zpow_natCast] at hmulW
        exact ⟨γ ^ k, hkW, k, hk_ge, rfl⟩

/-- Specializing `Subgroup.closure_image_pow_Ici_eq_closure_zpowers` to `n₀ = 0`: the closure of all
natural powers `{γ ^ n | n : ℕ}` equals the closure of `Subgroup.zpowers γ`. -/
theorem closure_range_pow_eq_closure_zpowers {γ : G}
    (hγ : ¬ DiscreteTopology ↥(Subgroup.zpowers γ)) :
    _root_.closure (Set.range fun n : ℕ ↦ γ ^ n) =
      _root_.closure (Subgroup.zpowers γ : Set G) := by
  simpa using closure_image_pow_Ici_eq_closure_zpowers hγ 0

/-- In the subspace topology on `(Subgroup.zpowers γ).topologicalClosure`, the set of natural powers
`γ ^ n` with `n₀ ≤ n` is dense whenever `Subgroup.zpowers γ` is non-discrete in a `T1Space`
topological group. -/
theorem dense_powers_ge_topologicalClosure_zpowers {γ : G}
    (hγ : ¬ DiscreteTopology ↥(Subgroup.zpowers γ)) (n₀ : ℕ) :
    Dense {x : ↥(Subgroup.zpowers γ).topologicalClosure | ∃ n : ℕ, n₀ ≤ n ∧ x.1 = γ ^ n} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨⟨x, hx⟩, hxU⟩
  rcases isOpen_induced_iff.mp hU with ⟨W, hWopen, rfl⟩
  have hx_cl : x ∈ _root_.closure ((fun n : ℕ ↦ γ ^ n) '' Set.Ici n₀) := by
    rw [closure_image_pow_Ici_eq_closure_zpowers hγ n₀]
    exact hx
  rcases mem_closure_iff.mp hx_cl W hWopen hxU with ⟨_, ⟨hyW, n, hn, rfl⟩⟩
  refine ⟨⟨γ ^ n, Subgroup.le_topologicalClosure _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers γ) n)⟩,
    hyW, n, hn, rfl⟩

omit [T1Space G] in
/-- The canonical sequence `n ↦ γ ^ n` valued in `(Subgroup.zpowers γ).topologicalClosure`. -/
def powTopologicalClosureZpowers (γ : G) (n : ℕ) :
    ↥(Subgroup.zpowers γ).topologicalClosure :=
  ⟨γ ^ n, Subgroup.le_topologicalClosure _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers γ) n)⟩

omit [T1Space G] in
/-- Definitional formula for `Subgroup.powTopologicalClosureZpowers`. -/
theorem powTopologicalClosureZpowers_def (γ : G) (n : ℕ) :
    powTopologicalClosureZpowers γ n =
      ⟨γ ^ n,
        Subgroup.le_topologicalClosure _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers γ) n)⟩ := by
  rfl

omit [T1Space G] in
@[simp, grind =]
theorem coe_powTopologicalClosureZpowers (γ : G) (n : ℕ) :
    (powTopologicalClosureZpowers γ n : G) = γ ^ n := by
  rfl

/-- Every tail `(fun n : ℕ ↦ powTopologicalClosureZpowers γ n) '' Set.Ici n₀` is dense in
`(Subgroup.zpowers γ).topologicalClosure` when `Subgroup.zpowers γ` is non-discrete. -/
theorem dense_image_powTopologicalClosureZpowers_Ici {γ : G}
    (hγ : ¬ DiscreteTopology ↥(Subgroup.zpowers γ)) (n₀ : ℕ) :
    Dense ((powTopologicalClosureZpowers γ) '' Set.Ici n₀) := by
  convert dense_powers_ge_topologicalClosure_zpowers hγ n₀ using 1
  ext x
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, hxeq⟩
    refine ⟨n, hn, Subtype.ext ?_⟩
    exact hxeq.symm

end TailPowerDensity

section SharpnessAndCommutativity

/-- Sharpness witness for `Subgroup.closure_image_pow_Ici_eq_closure_zpowers`: in the discrete
topological group `Multiplicative ℤ` (equipped with `⊥`), `γ = Multiplicative.ofAdd 1` generates a
discrete cyclic subgroup, and the tail `{γ ^ n | 1 ≤ n}` is closed and misses `1`, so its closure
is strictly smaller than `_root_.closure (Subgroup.zpowers γ)`. -/
theorem closure_image_pow_Ici_ne_closure_zpowers_multiplicative_int :
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
    let _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
    let _ : IsTopologicalGroup (Multiplicative ℤ) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let γ : Multiplicative ℤ := Multiplicative.ofAdd 1
    DiscreteTopology ↥(Subgroup.zpowers γ) ∧
      _root_.closure ((fun n : ℕ ↦ γ ^ n) '' Set.Ici 1) ≠
        _root_.closure (Subgroup.zpowers γ : Set _) := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  let _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  let _ : IsTopologicalGroup (Multiplicative ℤ) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let γ : Multiplicative ℤ := Multiplicative.ofAdd 1
  refine ⟨inferInstance, fun hEq ↦ ?_⟩
  have h1_rhs : (1 : Multiplicative ℤ) ∈
      _root_.closure (Subgroup.zpowers γ : Set (Multiplicative ℤ)) :=
    _root_.subset_closure (one_mem _)
  rw [← hEq, closure_eq_iff_isClosed.mpr (isClosed_discrete _)] at h1_rhs
  rcases h1_rhs with ⟨n, hn, hn1⟩
  have h1 : 1 ≤ n := hn
  have hval : (n : ℤ) = 0 := by
    have hpow : γ ^ n = Multiplicative.ofAdd (n : ℤ) := by
      simp [γ, ← ofAdd_nsmul]
    change γ ^ n = 1 at hn1
    rw [hpow] at hn1
    exact Multiplicative.ofAdd.injective hn1
  omega

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- In a Hausdorff (`T2Space`) topological group, any two elements in the topological closure of a
cyclic subgroup `Subgroup.zpowers γ` commute. -/
theorem commute_of_mem_topologicalClosure_zpowers_mem {γ x y : G}
    (hx : x ∈ (Subgroup.zpowers γ).topologicalClosure)
    (hy : y ∈ (Subgroup.zpowers γ).topologicalClosure) :
    Commute x y := by
  have hx_zpow : ∀ g ∈ Subgroup.zpowers γ, x * g = g * x := by
    intro g hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hcl : IsClosed {u : G | u * γ ^ k = γ ^ k * u} :=
      isClosed_eq (continuous_mul_const (γ ^ k)) (continuous_const_mul (γ ^ k))
    refine _root_.closure_minimal (fun u hu ↦ ?_) hcl hx
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    change γ ^ m * γ ^ k = γ ^ k * γ ^ m
    rw [← zpow_add, ← zpow_add, add_comm]
  have hcl_y : IsClosed {v : G | x * v = v * x} :=
    isClosed_eq (continuous_const_mul x) (continuous_mul_const x)
  exact _root_.closure_minimal (fun g hg ↦ hx_zpow g hg) hcl_y hy

/-- In a Hausdorff (`T2Space`) topological group, every element in the topological closure of
`Subgroup.zpowers γ` commutes with `γ`. -/
theorem commute_of_mem_topologicalClosure_zpowers {γ ω : G}
    (hω : ω ∈ (Subgroup.zpowers γ).topologicalClosure) :
    Commute ω γ :=
  commute_of_mem_topologicalClosure_zpowers_mem hω
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers γ))

end SharpnessAndCommutativity

end Subgroup
