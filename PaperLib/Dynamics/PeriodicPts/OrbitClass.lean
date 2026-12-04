/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
public import PaperLib.Dynamics.Topological.Embedding
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Setoid.Partition

/-!
# Orbit Classes, Cycles, and Preperiodic-Divergent Trichotomy for Discrete Dynamical Systems

This module develops the orbit-equivalence and cycle decomposition theory for discrete dynamical
systems `f : X → X`, together with the preperiodic-divergent trichotomy on normed spaces whose
norm-bounded subsets are finite (including integer lattices `Fin d → ℤ` equipped with the
supremum norm):

1. **Tail-equivalence and orbit classes**: `Dynamics.orbitRel`, `Dynamics.orbitSetoid`,
   `Dynamics.irreducibleOrbitClass`, `Dynamics.IsOrbitClass`, `Dynamics.IsReducibleOrbitClass`, and
   `Dynamics.IsIrreducibleOrbitClass`, including the characterization
   `IsOrbitClass f V ↔ f ⁻¹' V = V`, equivalence between irreducibility and single
   `orbitRel`-equivalence classes, and the countable partition of a countable state space into
   irreducible orbit classes.
2. **Cycles and attracting versus isolated behavior**: `Dynamics.forwardOrbit`, `Dynamics.IsCycle`,
   `Dynamics.IsAttractingCycle`, `Dynamics.IsIsolatedCycle`, and `Dynamics.IsPreperiodicInto`,
   establishing finiteness of cycles, exact cardinality `Ω.ncard = Function.minimalPeriod f x`,
   bijectivity of `f` on `Ω`, invariance `Ω ⊆ f ⁻¹' Ω`, and uniqueness of a cycle inside any
   irreducible orbit class.
3. **Divergent trajectories and trichotomy on proper discrete spaces**: `Dynamics.IsDivergentPt`,
   `Dynamics.IsDivergentOrbit`, `Dynamics.IsAttractingOrbitClass`, `Dynamics.IsIsolatedOrbitClass`,
   and `Dynamics.IsDivergentOrbitClass`, proving the dichotomy between `singlePreperiodicSet` and
   `IsDivergentPt` when closed balls are finite, the exact three-way classification of irreducible
   orbit classes, and concrete specialization to `Fin d → ℤ`.

## Main declarations

* `Dynamics.orbitRel`, `Dynamics.orbitSetoid`: grand-orbit tail-equivalence
  `∃ m n, f^[m] x = f^[n] y`.
* `Dynamics.irreducibleOrbitClass`: the equivalence class `{y | orbitRel f x y}`.
* `Dynamics.IsOrbitClass`, `Dynamics.isOrbitClass_iff_preimage_eq`: unions of irreducible orbit
  classes, characterized by `f ⁻¹' V = V`.
* `Dynamics.IsReducibleOrbitClass`, `Dynamics.IsIrreducibleOrbitClass`,
  `Dynamics.isIrreducibleOrbitClass_iff_exists_eq`: reducible vs. irreducible orbit classes.
* `Dynamics.IsCycle`, `Dynamics.IsCycle.finite`, `Dynamics.IsCycle.minimalPeriod_eq_ncard`,
  `Dynamics.IsCycle.bijOn`: finite periodic cycles and their structural properties.
* `Dynamics.IsAttractingCycle`, `Dynamics.IsIsolatedCycle`, `Dynamics.IsPreperiodicInto`: attracting
  and isolated cycles and basin membership.
* `Dynamics.IsDivergentPt`, `Dynamics.IsDivergentOrbit`,
  `Dynamics.mem_singlePreperiodicSet_or_isDivergentPt`: norm divergence when bounded sets are
  finite.
* `Dynamics.IsAttractingOrbitClass`, `Dynamics.IsIsolatedOrbitClass`,
  `Dynamics.IsDivergentOrbitClass`, `Dynamics.irreducibleOrbitClass_trichotomy`,
  `Dynamics.point_orbit_trichotomy`: complete three-way classification of irreducible orbit classes
  and individual trajectories, specialized to `Fin d → ℤ` via `Dynamics.finite_norm_le_intPi`.
-/

public section

open Filter Function Set

namespace Dynamics

section General

variable {X : Type*}

/-- Grand-orbit (tail) equivalence relation: `orbitRel f x y` holds when some forward iterate of `x`
coincides with some forward iterate of `y`. -/
def orbitRel (f : X → X) (x y : X) : Prop :=
  ∃ m n : ℕ, (f^[m]) x = (f^[n]) y

@[simp]
theorem orbitRel_iff (f : X → X) (x y : X) :
    orbitRel f x y ↔ ∃ m n : ℕ, (f^[m]) x = (f^[n]) y :=
  Iff.rfl

/-- Reflexivity of `orbitRel f`. -/
theorem orbitRel_refl (f : X → X) (x : X) : orbitRel f x x :=
  ⟨0, 0, rfl⟩

/-- Symmetry of `orbitRel f`. -/
theorem orbitRel_symm {f : X → X} {x y : X} (h : orbitRel f x y) : orbitRel f y x :=
  let ⟨m, n, hmn⟩ := h
  ⟨n, m, hmn.symm⟩

/-- Transitivity of `orbitRel f`. -/
theorem orbitRel_trans {f : X → X} {x y z : X}
    (hxy : orbitRel f x y) (hyz : orbitRel f y z) : orbitRel f x z := by
  rcases hxy with ⟨m₁, n₁, h₁⟩
  rcases hyz with ⟨m₂, n₂, h₂⟩
  refine ⟨m₂ + m₁, n₁ + n₂, ?_⟩
  rw [Function.iterate_add_apply, h₁, ← Function.iterate_add_apply, Nat.add_comm m₂ n₁,
    Function.iterate_add_apply, h₂, ← Function.iterate_add_apply]

/-- `orbitRel f` is an equivalence relation on `X`. -/
theorem equivalence_orbitRel (f : X → X) : Equivalence (orbitRel f) :=
  ⟨orbitRel_refl f, orbitRel_symm, orbitRel_trans⟩

/-- The setoid on `X` induced by grand-orbit tail equivalence under `f`. -/
def orbitSetoid (f : X → X) : Setoid X where
  r := orbitRel f
  iseqv := equivalence_orbitRel f

@[simp]
theorem orbitSetoid_rel_iff (f : X → X) (x y : X) :
    (orbitSetoid f).r x y ↔ orbitRel f x y :=
  Iff.rfl

/-- Every point `x` is tail-equivalent to `f x`. -/
theorem orbitRel_apply_self (f : X → X) (x : X) : orbitRel f x (f x) :=
  ⟨1, 0, rfl⟩

/-- Every point `x` is tail-equivalent to all of its iterates `f^[n] x`. -/
theorem orbitRel_iterate_self (f : X → X) (x : X) (n : ℕ) : orbitRel f x ((f^[n]) x) :=
  ⟨n, 0, rfl⟩

/-- The equivalence class of `x` under `orbitRel f`. -/
def irreducibleOrbitClass (f : X → X) (x : X) : Set X :=
  {y : X | orbitRel f x y}

@[simp]
theorem mem_irreducibleOrbitClass_iff (f : X → X) (x y : X) :
    y ∈ irreducibleOrbitClass f x ↔ orbitRel f x y :=
  Iff.rfl

/-- Every point lies in its own `irreducibleOrbitClass`. -/
theorem self_mem_irreducibleOrbitClass (f : X → X) (x : X) :
    x ∈ irreducibleOrbitClass f x :=
  orbitRel_refl f x

/-- Every equivalence class `irreducibleOrbitClass f x` is nonempty. -/
theorem irreducibleOrbitClass_nonempty (f : X → X) (x : X) :
    (irreducibleOrbitClass f x).Nonempty :=
  ⟨x, self_mem_irreducibleOrbitClass f x⟩

/-- Two equivalence classes `irreducibleOrbitClass f x` and `irreducibleOrbitClass f y` coincide
if and only if `orbitRel f x y`. -/
theorem irreducibleOrbitClass_eq_iff (f : X → X) (x y : X) :
    irreducibleOrbitClass f x = irreducibleOrbitClass f y ↔ orbitRel f x y := by
  constructor
  · intro h
    have hy : y ∈ irreducibleOrbitClass f x := h ▸ self_mem_irreducibleOrbitClass f y
    exact hy
  · intro hxy
    ext z
    simp only [mem_irreducibleOrbitClass_iff]
    exact ⟨orbitRel_trans (orbitRel_symm hxy), orbitRel_trans hxy⟩

/-- Each `irreducibleOrbitClass f x` equals its full preimage under `f`. -/
theorem preimage_irreducibleOrbitClass (f : X → X) (x : X) :
    f ⁻¹' irreducibleOrbitClass f x = irreducibleOrbitClass f x := by
  ext y
  simp only [mem_preimage, mem_irreducibleOrbitClass_iff]
  exact ⟨fun h ↦ orbitRel_trans h (orbitRel_symm (orbitRel_apply_self f y)),
    fun h ↦ orbitRel_trans h (orbitRel_apply_self f y)⟩

/-- A subset `V ⊆ X` is an orbit class of `f` if it is a union of equivalence classes of
`orbitRel f` (equivalently, saturated under `orbitRel f`). -/
def IsOrbitClass (f : X → X) (V : Set X) : Prop :=
  ∃ S : Set X, V = ⋃ x ∈ S, irreducibleOrbitClass f x

/-- `IsOrbitClass f V` holds if and only if `V` is saturated with respect to `orbitRel f`. -/
theorem isOrbitClass_iff_saturated (f : X → X) (V : Set X) :
    IsOrbitClass f V ↔ ∀ ⦃x y : X⦄, x ∈ V → orbitRel f x y → y ∈ V := by
  constructor
  · rintro ⟨S, rfl⟩ x y hx hxy
    rcases mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
    exact mem_iUnion₂.mpr ⟨s, hs, orbitRel_trans hxs hxy⟩
  · intro hsat
    refine ⟨V, Subset.antisymm ?_ ?_⟩
    · intro x hx
      exact mem_iUnion₂.mpr ⟨x, hx, orbitRel_refl f x⟩
    · rintro y hy
      rcases mem_iUnion₂.mp hy with ⟨x, hx, hxy⟩
      exact hsat hx hxy

/-- Every equivalence class `irreducibleOrbitClass f x` is an orbit class of `f`. -/
theorem isOrbitClass_irreducibleOrbitClass (f : X → X) (x : X) :
    IsOrbitClass f (irreducibleOrbitClass f x) :=
  ⟨{x}, by simp⟩

/-- A set `V ⊆ X` is an orbit class of `f` if and only if `f ⁻¹' V = V`. -/
theorem isOrbitClass_iff_preimage_eq (f : X → X) (V : Set X) :
    IsOrbitClass f V ↔ f ⁻¹' V = V := by
  rw [isOrbitClass_iff_saturated]
  constructor
  · intro hsat
    ext x
    simp only [mem_preimage]
    exact ⟨fun hfx ↦ hsat hfx (orbitRel_symm (orbitRel_apply_self f x)),
      fun hx ↦ hsat hx (orbitRel_apply_self f x)⟩
  · intro hpre x y hx hxy
    have hiter : ∀ k : ℕ, ∀ z : X, (f^[k]) z ∈ V ↔ z ∈ V := by
      intro k
      induction k with
      | zero => intro z; simp
      | succ k ih =>
        intro z
        rw [Function.iterate_succ_apply, ih, ← mem_preimage, hpre]
    rcases hxy with ⟨m, n, hmn⟩
    have hmx : (f^[m]) x ∈ V := (hiter m x).mpr hx
    rw [hmn] at hmx
    exact (hiter n y).mp hmx

/-- An orbit class `V` is reducible when it can be expressed as a union of two or more distinct
nonempty orbit classes. -/
def IsReducibleOrbitClass (f : X → X) (V : Set X) : Prop :=
  IsOrbitClass f V ∧
    ∃ C : Set (Set X), 2 ≤ C.ncard ∧ (∀ W ∈ C, IsOrbitClass f W ∧ W.Nonempty) ∧ V = ⋃₀ C

/-- An orbit class `V` is irreducible when it is nonempty and not reducible. -/
def IsIrreducibleOrbitClass (f : X → X) (V : Set X) : Prop :=
  IsOrbitClass f V ∧ V.Nonempty ∧ ¬ IsReducibleOrbitClass f V

/-- The irreducible orbit classes of `f` are precisely the equivalence classes
`irreducibleOrbitClass f x`. -/
theorem isIrreducibleOrbitClass_iff_exists_eq (f : X → X) (V : Set X) :
    IsIrreducibleOrbitClass f V ↔ ∃ x : X, V = irreducibleOrbitClass f x := by
  constructor
  · rintro ⟨hV, ⟨x, hx⟩, hnotred⟩
    refine ⟨x, ?_⟩
    have hsub : irreducibleOrbitClass f x ⊆ V := by
      intro y hxy
      exact (isOrbitClass_iff_saturated f V).mp hV hx hxy
    by_contra hne
    have hdiff_ne : (V \ irreducibleOrbitClass f x).Nonempty := by
      rcases Set.not_subset.mp (fun hv ↦ hne (Subset.antisymm hv hsub)) with ⟨z, hzV, hzx⟩
      exact ⟨z, hzV, hzx⟩
    have hdiff_orb : IsOrbitClass f (V \ irreducibleOrbitClass f x) := by
      rw [isOrbitClass_iff_preimage_eq] at hV ⊢
      rw [preimage_sdiff, hV, preimage_irreducibleOrbitClass]
    apply hnotred
    refine ⟨hV, {irreducibleOrbitClass f x, V \ irreducibleOrbitClass f x}, ?_, ?_, ?_⟩
    · have hne_sets : irreducibleOrbitClass f x ≠ V \ irreducibleOrbitClass f x := by
        intro heq
        have hx_mem : x ∈ V \ irreducibleOrbitClass f x :=
          heq ▸ self_mem_irreducibleOrbitClass f x
        exact hx_mem.2 (self_mem_irreducibleOrbitClass f x)
      rw [Set.ncard_pair hne_sets]
    · rintro W (rfl | rfl)
      · exact ⟨isOrbitClass_irreducibleOrbitClass f x, irreducibleOrbitClass_nonempty f x⟩
      · exact ⟨hdiff_orb, hdiff_ne⟩
    · rw [sUnion_insert, sUnion_singleton, union_sdiff_cancel hsub]
  · rintro ⟨x, rfl⟩
    refine ⟨isOrbitClass_irreducibleOrbitClass f x, irreducibleOrbitClass_nonempty f x, ?_⟩
    rintro ⟨_, C, hcard, hC, hU⟩
    have hsub : C ⊆ {irreducibleOrbitClass f x} := by
      intro W hW
      rcases (hC W hW).2 with ⟨w, hwW⟩
      have hwX : w ∈ irreducibleOrbitClass f x := hU ▸ mem_sUnion.mpr ⟨W, hW, hwW⟩
      rw [mem_singleton_iff]
      apply Subset.antisymm
      · intro z hzW
        exact hU ▸ mem_sUnion.mpr ⟨W, hW, hzW⟩
      · intro z hxz
        have hwz : orbitRel f w z := orbitRel_trans (orbitRel_symm hwX) hxz
        exact (isOrbitClass_iff_saturated f W).mp (hC W hW).1 hwW hwz
    have hle : C.ncard ≤ ({irreducibleOrbitClass f x} : Set (Set X)).ncard :=
      Set.ncard_le_ncard hsub (finite_singleton _)
    rw [ncard_singleton] at hle
    omega

/-- The collection of irreducible orbit classes forms a partition of `X`, and is countable whenever
`X` is countable. -/
theorem irreducibleOrbitClasses_partition (f : X → X) :
    Setoid.IsPartition {V : Set X | IsIrreducibleOrbitClass f V} ∧
      (Countable X → {V : Set X | IsIrreducibleOrbitClass f V}.Countable) := by
  have heq : {V : Set X | IsIrreducibleOrbitClass f V} = Set.range (irreducibleOrbitClass f) := by
    ext V
    simp only [mem_ofPred_eq, isIrreducibleOrbitClass_iff_exists_eq, mem_range, eq_comm]
  constructor
  · refine ⟨?_, fun x ↦ ⟨irreducibleOrbitClass f x, ?_, ?_⟩⟩
    · rw [heq, mem_range]
      rintro ⟨x, h0⟩
      exact (irreducibleOrbitClass_nonempty f x).ne_empty h0
    · exact ⟨(heq ▸ mem_range_self x), self_mem_irreducibleOrbitClass f x⟩
    · rintro V ⟨hV, hxV⟩
      rw [heq] at hV
      rcases hV with ⟨y, rfl⟩
      exact (irreducibleOrbitClass_eq_iff f y x).mpr hxV
  · intro _
    rw [heq]
    exact Set.countable_range (irreducibleOrbitClass f)

/-! ### Cycles, Attracting Cycles, Isolated Cycles, and Preperiodicity -/

/-- A subset `Ω ⊆ X` is a cycle of `f` if `Ω = forwardOrbit f x` for some periodic point
`x ∈ Ω`. -/
def IsCycle (f : X → X) (Ω : Set X) : Prop :=
  ∃ x ∈ Ω, x ∈ periodicPts f ∧ Ω = forwardOrbit f x

/-- The forward orbit of any periodic point is a cycle. -/
theorem isCycle_forwardOrbit_of_mem_periodicPts {f : X → X} {x : X} (hx : x ∈ periodicPts f) :
    IsCycle f (forwardOrbit f x) :=
  ⟨x, mem_forwardOrbit_self f x, hx, rfl⟩

/-- Every cycle is nonempty. -/
theorem IsCycle.nonempty {f : X → X} {Ω : Set X} (hΩ : IsCycle f Ω) : Ω.Nonempty := by
  rcases hΩ with ⟨x, hxΩ, _, _⟩
  exact ⟨x, hxΩ⟩

private lemma forwardOrbit_eq_image_Iio_minimalPeriod {f : X → X} {x : X}
    (hx : x ∈ periodicPts f) :
    forwardOrbit f x = (fun k : ℕ ↦ (f^[k]) x) '' Set.Iio (minimalPeriod f x) := by
  have hp : 0 < minimalPeriod f x := minimalPeriod_pos_of_mem_periodicPts hx
  have hper : IsPeriodicPt f (minimalPeriod f x) x := isPeriodicPt_minimalPeriod f x
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only
    refine ⟨n % minimalPeriod f x, Nat.mod_lt n hp, ?_⟩
    dsimp only
    have hdiv : n = minimalPeriod f x * (n / minimalPeriod f x) + n % minimalPeriod f x :=
      (Nat.div_add_mod n (minimalPeriod f x)).symm
    conv_rhs => rw [hdiv, Nat.add_comm, Function.iterate_add_apply,
      (hper.mul_const (n / minimalPeriod f x)).eq]
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

private lemma injOn_iterate_Iio_minimalPeriod {f : X → X} {x : X} (hx : x ∈ periodicPts f) :
    Set.InjOn (fun k : ℕ ↦ (f^[k]) x) (Set.Iio (minimalPeriod f x)) := by
  intro i hi j hj hij
  dsimp only at hij
  simp only [mem_Iio] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hd : 0 < j - i := Nat.sub_pos_of_lt hlt
    have hper_xi : IsPeriodicPt f (j - i) ((f^[i]) x) := by
      change (f^[j - i]) ((f^[i]) x) = (f^[i]) x
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hij]
    have hmin_le : minimalPeriod f ((f^[i]) x) ≤ j - i := hper_xi.minimalPeriod_le hd
    rw [minimalPeriod_apply_iterate hx i] at hmin_le
    omega
  · rfl
  · exfalso
    have hd : 0 < i - j := Nat.sub_pos_of_lt hgt
    have hper_xj : IsPeriodicPt f (i - j) ((f^[j]) x) := by
      change (f^[i - j]) ((f^[j]) x) = (f^[j]) x
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hij.symm]
    have hmin_le : minimalPeriod f ((f^[j]) x) ≤ i - j := hper_xj.minimalPeriod_le hd
    rw [minimalPeriod_apply_iterate hx j] at hmin_le
    omega

/-- Every cycle of `f` is a finite set. -/
theorem IsCycle.finite {f : X → X} {Ω : Set X} (hΩ : IsCycle f Ω) : Ω.Finite := by
  rcases hΩ with ⟨x, _, hx, rfl⟩
  rw [forwardOrbit_eq_image_Iio_minimalPeriod hx]
  exact (Set.finite_lt_nat (minimalPeriod f x)).image _

/-- Every element of a cycle `Ω` of `f` is a periodic point of `f`. -/
theorem IsCycle.mem_periodicPts {f : X → X} {Ω : Set X} (hΩ : IsCycle f Ω)
    {y : X} (hy : y ∈ Ω) : y ∈ periodicPts f := by
  rcases hΩ with ⟨x, _, hx, rfl⟩
  rcases hy with ⟨n, rfl⟩
  rw [Function.mem_periodicPts] at hx ⊢
  rcases hx with ⟨p, hp, hxp⟩
  exact ⟨p, hp, hxp.apply_iterate n⟩

/-- Every element `y` of a cycle `Ω` has minimal period equal to the cardinality `Ω.ncard`. -/
theorem IsCycle.minimalPeriod_eq_ncard {f : X → X} {Ω : Set X} (hΩ : IsCycle f Ω)
    {y : X} (hy : y ∈ Ω) : minimalPeriod f y = Ω.ncard := by
  classical
  rcases hΩ with ⟨x, _, hx, rfl⟩
  rcases hy with ⟨m, rfl⟩
  dsimp only
  rw [minimalPeriod_apply_iterate hx m]
  have heq : forwardOrbit f x = ↑((Finset.range (minimalPeriod f x)).image fun k ↦ (f^[k]) x) := by
    rw [forwardOrbit_eq_image_Iio_minimalPeriod hx, Finset.coe_image, Finset.coe_range]
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
  simpa only [Finset.coe_range] using injOn_iterate_Iio_minimalPeriod hx

/-- If `y` belongs to a cycle `Ω`, then `Ω = forwardOrbit f y`. -/
theorem IsCycle.eq_forwardOrbit_of_mem {f : X → X} {Ω : Set X} (hΩ : IsCycle f Ω)
    {y : X} (hy : y ∈ Ω) : Ω = forwardOrbit f y := by
  rcases hΩ with ⟨x, _, hx, rfl⟩
  rcases hy with ⟨m, rfl⟩
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only
    rcases Function.mem_periodicPts.mp hx with ⟨p, hp, hxp⟩
    refine ⟨p * (m + 1) - m + n, ?_⟩
    dsimp only
    have hmle : m ≤ p * (m + 1) := by nlinarith
    rw [← Function.iterate_add_apply, Nat.add_right_comm, Nat.sub_add_cancel hmle,
      Nat.add_comm, Function.iterate_add_apply, (hxp.mul_const (m + 1)).eq]
  · rintro ⟨k, rfl⟩
    dsimp only
    exact ⟨k + m, Function.iterate_add_apply f k m x⟩

/-- The restriction of `f` to any cycle `Ω` is a bijection from `Ω` onto `Ω`. -/
theorem IsCycle.bijOn {f : X → X} {Ω : Set X} (hΩ : IsCycle f Ω) : BijOn f Ω Ω := by
  rcases hΩ with ⟨x, _, hx, rfl⟩
  have hmaps : MapsTo f (forwardOrbit f x) (forwardOrbit f x) := mapsTo_forwardOrbit f x
  have hsurj : SurjOn f (forwardOrbit f x) (forwardOrbit f x) := by
    rintro y ⟨n, rfl⟩
    dsimp only
    rcases Function.mem_periodicPts.mp hx with ⟨p, hp, hxp⟩
    refine ⟨(f^[n + (p - 1)]) x, ⟨n + (p - 1), rfl⟩, ?_⟩
    rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.add_assoc,
      Nat.sub_add_cancel hp, Function.iterate_add_apply, hxp.eq]
  have hinj : InjOn f (forwardOrbit f x) := by
    rcases Function.mem_periodicPts.mp hx with ⟨p, hp, hxp⟩
    intro u hu v hv huv
    have hper_u : (f^[p]) u = u := by
      rcases hu with ⟨m, rfl⟩
      exact (hxp.apply_iterate m).eq
    have hper_v : (f^[p]) v = v := by
      rcases hv with ⟨k, rfl⟩
      exact (hxp.apply_iterate k).eq
    have hit : (f^[p - 1]) (f u) = (f^[p - 1]) (f v) := congrArg (f^[p - 1]) huv
    rwa [← Function.iterate_succ_apply f (p - 1) u, ← Function.iterate_succ_apply f (p - 1) v,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hper_u, hper_v] at hit
  exact ⟨hmaps, hinj, hsurj⟩

/-- Every cycle `Ω` satisfies `Ω ⊆ f ⁻¹' Ω`. -/
theorem IsCycle.subset_preimage {f : X → X} {Ω : Set X} (hΩ : IsCycle f Ω) :
    Ω ⊆ f ⁻¹' Ω :=
  hΩ.bijOn.mapsTo

/-- Every cycle `Ω` is invariant under arbitrary forward iterates `f^[n]`. -/
theorem IsCycle.iterate_mem_of_mem {f : X → X} {Ω : Set X} (hΩ : IsCycle f Ω)
    {y : X} (hy : y ∈ Ω) (n : ℕ) : (f^[n]) y ∈ Ω := by
  rw [hΩ.eq_forwardOrbit_of_mem hy]
  exact iterate_mem_forwardOrbit f y n

/-- A cycle `Ω` is attracting if there exists a point outside `Ω` mapped into `Ω` by `f`. -/
def IsAttractingCycle (f : X → X) (Ω : Set X) : Prop :=
  IsCycle f Ω ∧ (f ⁻¹' Ω \ Ω).Nonempty

/-- A cycle `Ω` is isolated (repelling) if `f ⁻¹' Ω = Ω`. -/
def IsIsolatedCycle (f : X → X) (Ω : Set X) : Prop :=
  IsCycle f Ω ∧ f ⁻¹' Ω = Ω

/-- For any cycle `Ω`, either there exists `x ∉ Ω` with `f x ∈ Ω` (so `Ω` is attracting) or
`f ⁻¹' Ω = Ω` (so `Ω` is isolated), and the two cases are mutually exclusive. -/
theorem IsCycle.attracting_or_isolated {f : X → X} {Ω : Set X} (hΩ : IsCycle f Ω) :
    ((∃ x ∉ Ω, f x ∈ Ω) ∨ f ⁻¹' Ω = Ω) ∧ ¬ (IsAttractingCycle f Ω ∧ IsIsolatedCycle f Ω) := by
  constructor
  · by_cases h : (f ⁻¹' Ω \ Ω).Nonempty
    · rcases h with ⟨x, hx_pre, hx_not⟩
      exact Or.inl ⟨x, hx_not, hx_pre⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      exact Or.inr (Subset.antisymm h hΩ.subset_preimage)
  · rintro ⟨⟨_, ⟨x, hx_pre, hx_not⟩⟩, ⟨_, hpre_eq⟩⟩
    rw [hpre_eq] at hx_pre
    exact hx_not hx_pre

/-- A point `x` is pre-periodic into a set `Ω` under `f` if some forward iterate of `x` lies in
`Ω`. -/
def IsPreperiodicInto (f : X → X) (Ω : Set X) (x : X) : Prop :=
  ∃ n : ℕ, (f^[n]) x ∈ Ω

@[simp]
theorem isPreperiodicInto_iff (f : X → X) (Ω : Set X) (x : X) :
    IsPreperiodicInto f Ω x ↔ ∃ n : ℕ, (f^[n]) x ∈ Ω :=
  Iff.rfl

/-- `x` lies in `singlePreperiodicSet f` if and only if `x` is pre-periodic into some cycle of
`f`. -/
theorem mem_singlePreperiodicSet_iff_exists_cycle (f : X → X) (x : X) :
    x ∈ singlePreperiodicSet f ↔ ∃ Ω : Set X, IsCycle f Ω ∧ IsPreperiodicInto f Ω x := by
  rw [mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨forwardOrbit f ((f^[m]) x), isCycle_forwardOrbit_of_mem_periodicPts hm,
      m, mem_forwardOrbit_self f ((f^[m]) x)⟩
  · rintro ⟨Ω, hΩ, n, hn⟩
    exact ⟨n, hΩ.mem_periodicPts hn⟩

/-- At most one cycle can lie inside a single irreducible orbit class. -/
theorem eq_of_isCycle_subset_irreducibleOrbitClass {f : X → X} {x : X} {Ω₁ Ω₂ : Set X}
    (hΩ₁ : IsCycle f Ω₁) (hΩ₂ : IsCycle f Ω₂)
    (hsub₁ : Ω₁ ⊆ irreducibleOrbitClass f x) (hsub₂ : Ω₂ ⊆ irreducibleOrbitClass f x) :
    Ω₁ = Ω₂ := by
  rcases hΩ₁.nonempty with ⟨y₁, hy₁⟩
  rcases hΩ₂.nonempty with ⟨y₂, hy₂⟩
  have hrel : orbitRel f y₁ y₂ :=
    orbitRel_trans (orbitRel_symm (hsub₁ hy₁)) (hsub₂ hy₂)
  rcases hrel with ⟨m, n, hmn⟩
  have hz₁ : (f^[m]) y₁ ∈ Ω₁ := hΩ₁.iterate_mem_of_mem hy₁ m
  have hz₂ : (f^[m]) y₁ ∈ Ω₂ := hmn ▸ hΩ₂.iterate_mem_of_mem hy₂ n
  rw [hΩ₁.eq_forwardOrbit_of_mem hz₁, hΩ₂.eq_forwardOrbit_of_mem hz₂]

end General

section NormedDivergence

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A point `x ∈ E` is divergent under `f : E → E` if `‖f^[n] x‖ → +∞` as `n → ∞`. -/
def IsDivergentPt (f : E → E) (x : E) : Prop :=
  Tendsto (fun n : ℕ ↦ ‖(f^[n]) x‖) atTop atTop

@[simp]
theorem isDivergentPt_iff (f : E → E) (x : E) :
    IsDivergentPt f x ↔ Tendsto (fun n : ℕ ↦ ‖(f^[n]) x‖) atTop atTop :=
  Iff.rfl

/-- A set `γ ⊆ E` is a divergent trajectory (divergent orbit) of `f` if `γ = forwardOrbit f x` for
some divergent point `x`. -/
def IsDivergentOrbit (f : E → E) (γ : Set E) : Prop :=
  ∃ x : E, IsDivergentPt f x ∧ γ = forwardOrbit f x

/-- No point can be simultaneously pre-periodic and divergent under `f`. -/
theorem not_mem_singlePreperiodicSet_and_isDivergentPt (f : E → E) (x : E) :
    ¬ (x ∈ singlePreperiodicSet f ∧ IsDivergentPt f x) := by
  rintro ⟨hpre, hdiv⟩
  have hfin : (Set.range (fun n : ℕ ↦ ‖(f^[n]) x‖)).Finite := by
    have hr : Set.range (fun n : ℕ ↦ ‖(f^[n]) x‖) =
        Norm.norm '' Set.range (fun n : ℕ ↦ (f^[n]) x) := by
      ext r; simp
    rw [hr]
    exact ((mem_singlePreperiodicSet_iff_finite_range f x).mp hpre).image Norm.norm
  rcases hfin.bddAbove with ⟨B, hB⟩
  rcases (tendsto_atTop.mp hdiv (B + 1)).exists with ⟨n, hn⟩
  have hle : ‖(f^[n]) x‖ ≤ B := hB ⟨n, rfl⟩
  linarith

/-- If every closed norm-ball `{y : E | ‖y‖ ≤ R}` is finite, then every `x : E` is either
pre-periodic or divergent under `f`. -/
theorem mem_singlePreperiodicSet_or_isDivergentPt
    (hfin : ∀ R : ℝ, {y : E | ‖y‖ ≤ R}.Finite) (f : E → E) (x : E) :
    x ∈ singlePreperiodicSet f ∨ IsDivergentPt f x := by
  by_cases hpre : x ∈ singlePreperiodicSet f
  · exact Or.inl hpre
  · refine Or.inr (tendsto_atTop.mpr fun R ↦ ?_)
    have hinj : Function.Injective (fun n : ℕ ↦ (f^[n]) x) := by
      intro m n hmn
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exfalso
        exact hpre ((mem_singlePreperiodicSet_iff f x).mpr ⟨m, n, hlt, hmn⟩)
      · rfl
      · exfalso
        exact hpre ((mem_singlePreperiodicSet_iff f x).mpr ⟨n, m, hgt, hmn.symm⟩)
    have hfin_pre : {n : ℕ | ‖(f^[n]) x‖ ≤ R}.Finite :=
      (hfin R).preimage hinj.injOn
    rcases hfin_pre.bddAbove with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hn_le : n ≤ N := hN (le_of_lt hnot)
    omega

/-- Divergence is invariant under grand-orbit tail equivalence `orbitRel f`. -/
theorem isDivergentPt_of_orbitRel {f : E → E} {x y : E}
    (hxy : orbitRel f x y) (hx : IsDivergentPt f x) : IsDivergentPt f y := by
  rcases hxy with ⟨m, n, hmn⟩
  rw [IsDivergentPt, tendsto_atTop] at hx ⊢
  intro R
  rcases eventually_atTop.mp (hx R) with ⟨N, hN⟩
  refine eventually_atTop.mpr ⟨N + n, fun k hk ↦ ?_⟩
  have hsplit : k = (k - n) + n := (Nat.sub_add_cancel (by omega)).symm
  rw [hsplit, Function.iterate_add_apply, ← hmn, ← Function.iterate_add_apply]
  exact hN (k - n + m) (by omega)

/-- An orbit class `V` is attracting if it contains an attracting cycle of `f`. -/
def IsAttractingOrbitClass (f : E → E) (V : Set E) : Prop :=
  IsOrbitClass f V ∧ ∃ Ω ⊆ V, IsAttractingCycle f Ω

/-- An orbit class `V` is isolated if it contains an isolated cycle of `f`. -/
def IsIsolatedOrbitClass (f : E → E) (V : Set E) : Prop :=
  IsOrbitClass f V ∧ ∃ Ω ⊆ V, IsIsolatedCycle f Ω

/-- An orbit class `V` is divergent if it contains a divergent trajectory of `f`. -/
def IsDivergentOrbitClass (f : E → E) (V : Set E) : Prop :=
  IsOrbitClass f V ∧ ∃ γ ⊆ V, IsDivergentOrbit f γ

/-- Exact three-way classification of an irreducible orbit class `V` on a space with finite
norm-bounded subsets: exactly one of (1) attracting with a unique attracting cycle `Ω ⊂ V`
attracting all `x ∈ V`, (2) isolated with `V` itself an isolated cycle, or (3) divergent with every
`x ∈ V` divergent. -/
theorem irreducibleOrbitClass_trichotomy
    (hfin : ∀ R : ℝ, {y : E | ‖y‖ ≤ R}.Finite) (f : E → E) {V : Set E}
    (hV : IsIrreducibleOrbitClass f V) :
    ((IsAttractingOrbitClass f V ∧
        ∃! Ω : Set E, Ω ⊂ V ∧ IsAttractingCycle f Ω ∧ ∀ x ∈ V, IsPreperiodicInto f Ω x) ∨
      (IsIsolatedOrbitClass f V ∧ IsIsolatedCycle f V) ∨
      (IsDivergentOrbitClass f V ∧ ∀ x ∈ V, IsDivergentPt f x)) ∧
      ¬ (IsAttractingOrbitClass f V ∧ IsIsolatedOrbitClass f V) ∧
      ¬ (IsAttractingOrbitClass f V ∧ IsDivergentOrbitClass f V) ∧
      ¬ (IsIsolatedOrbitClass f V ∧ IsDivergentOrbitClass f V) := by
  rcases (isIrreducibleOrbitClass_iff_exists_eq f V).mp hV with ⟨x₀, rfl⟩
  have horb : IsOrbitClass f (irreducibleOrbitClass f x₀) :=
    isOrbitClass_irreducibleOrbitClass f x₀
  have hexcl_ai : ¬ (IsAttractingOrbitClass f (irreducibleOrbitClass f x₀) ∧
      IsIsolatedOrbitClass f (irreducibleOrbitClass f x₀)) := by
    rintro ⟨⟨_, Ω₁, hsub₁, hattr₁⟩, ⟨_, Ω₂, hsub₂, hiso₂⟩⟩
    have heq : Ω₁ = Ω₂ :=
      eq_of_isCycle_subset_irreducibleOrbitClass hattr₁.1 hiso₂.1 hsub₁ hsub₂
    subst heq
    exact (hattr₁.1.attracting_or_isolated).2 ⟨hattr₁, hiso₂⟩
  have hexcl_ad : ¬ (IsAttractingOrbitClass f (irreducibleOrbitClass f x₀) ∧
      IsDivergentOrbitClass f (irreducibleOrbitClass f x₀)) := by
    rintro ⟨⟨_, Ω, hsubΩ, hattr⟩, ⟨_, γ, hsubγ, y, hydiv, rfl⟩⟩
    rcases hattr.1.nonempty with ⟨w, hwΩ⟩
    have hyV : y ∈ irreducibleOrbitClass f x₀ := hsubγ (mem_forwardOrbit_self f y)
    have hwV : w ∈ irreducibleOrbitClass f x₀ := hsubΩ hwΩ
    have hwdiv : IsDivergentPt f w :=
      isDivergentPt_of_orbitRel (orbitRel_trans (orbitRel_symm hyV) hwV) hydiv
    have hwpre : w ∈ singlePreperiodicSet f :=
      periodicPts_subset_singlePreperiodicSet f (hattr.1.mem_periodicPts hwΩ)
    exact not_mem_singlePreperiodicSet_and_isDivergentPt f w ⟨hwpre, hwdiv⟩
  have hexcl_id : ¬ (IsIsolatedOrbitClass f (irreducibleOrbitClass f x₀) ∧
      IsDivergentOrbitClass f (irreducibleOrbitClass f x₀)) := by
    rintro ⟨⟨_, Ω, hsubΩ, hiso⟩, ⟨_, γ, hsubγ, y, hydiv, rfl⟩⟩
    rcases hiso.1.nonempty with ⟨w, hwΩ⟩
    have hyV : y ∈ irreducibleOrbitClass f x₀ := hsubγ (mem_forwardOrbit_self f y)
    have hwV : w ∈ irreducibleOrbitClass f x₀ := hsubΩ hwΩ
    have hwdiv : IsDivergentPt f w :=
      isDivergentPt_of_orbitRel (orbitRel_trans (orbitRel_symm hyV) hwV) hydiv
    have hwpre : w ∈ singlePreperiodicSet f :=
      periodicPts_subset_singlePreperiodicSet f (hiso.1.mem_periodicPts hwΩ)
    exact not_mem_singlePreperiodicSet_and_isDivergentPt f w ⟨hwpre, hwdiv⟩
  refine ⟨?_, hexcl_ai, hexcl_ad, hexcl_id⟩
  rcases mem_singlePreperiodicSet_or_isDivergentPt hfin f x₀ with hpre | hdiv
  · rcases (mem_singlePreperiodicSet_iff_exists_cycle f x₀).mp hpre with ⟨Ω, hΩ, m₀, hm₀⟩
    have hΩsub : Ω ⊆ irreducibleOrbitClass f x₀ := by
      rw [hΩ.eq_forwardOrbit_of_mem hm₀]
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [← Function.iterate_add_apply]
      exact orbitRel_iterate_self f x₀ (k + m₀)
    have hall_into : ∀ x ∈ irreducibleOrbitClass f x₀, IsPreperiodicInto f Ω x := by
      intro x hx
      rcases hx with ⟨a, b, hab⟩
      refine ⟨m₀ + b, ?_⟩
      rw [Function.iterate_add_apply, ← hab, ← Function.iterate_add_apply,
        Nat.add_comm m₀ a, Function.iterate_add_apply]
      exact hΩ.iterate_mem_of_mem hm₀ a
    rcases (hΩ.attracting_or_isolated).1 with ⟨z, hz_not, hfz⟩ | hpre_eq
    · left
      have hattr : IsAttractingCycle f Ω := ⟨hΩ, ⟨z, hfz, hz_not⟩⟩
      have hzV : z ∈ irreducibleOrbitClass f x₀ := by
        have hfzV : f z ∈ irreducibleOrbitClass f x₀ := hΩsub hfz
        rwa [← mem_preimage, preimage_irreducibleOrbitClass] at hfzV
      have hssub : Ω ⊂ irreducibleOrbitClass f x₀ :=
        ⟨hΩsub, fun hsup ↦ hz_not (hsup hzV)⟩
      refine ⟨⟨horb, Ω, hΩsub, hattr⟩, ⟨Ω, ⟨hssub, hattr, hall_into⟩, ?_⟩⟩
      rintro Ω' ⟨hssub', hattr', _⟩
      exact eq_of_isCycle_subset_irreducibleOrbitClass hattr'.1 hΩ hssub'.subset hΩsub
    · right; left
      have hiso : IsIsolatedCycle f Ω := ⟨hΩ, hpre_eq⟩
      have hΩorb : IsOrbitClass f Ω := (isOrbitClass_iff_preimage_eq f Ω).mpr hpre_eq
      have hΩeq : Ω = irreducibleOrbitClass f x₀ := by
        apply Subset.antisymm hΩsub
        rcases hΩ.nonempty with ⟨w, hwΩ⟩
        intro y hyV
        have hwy : orbitRel f w y := orbitRel_trans (orbitRel_symm (hΩsub hwΩ)) hyV
        exact (isOrbitClass_iff_saturated f Ω).mp hΩorb hwΩ hwy
      exact ⟨⟨horb, Ω, hΩsub, hiso⟩, hΩeq ▸ hiso⟩
  · right; right
    have hall_div : ∀ x ∈ irreducibleOrbitClass f x₀, IsDivergentPt f x :=
      fun x hx ↦ isDivergentPt_of_orbitRel hx hdiv
    have hforb_sub : forwardOrbit f x₀ ⊆ irreducibleOrbitClass f x₀ := by
      rintro _ ⟨k, rfl⟩
      exact orbitRel_iterate_self f x₀ k
    exact ⟨⟨horb, forwardOrbit f x₀, hforb_sub, x₀, hdiv, rfl⟩, hall_div⟩

/-- Point-level dynamical trichotomy on a space with finite norm-bounded subsets: for every `x : E`,
exactly one of the following holds:
1. `x` belongs to an isolated cycle of `f`;
2. `x` is pre-periodic into an attracting cycle of `f`;
3. `x` has a divergent trajectory under `f`. -/
theorem point_orbit_trichotomy
    (hfin : ∀ R : ℝ, {y : E | ‖y‖ ≤ R}.Finite) (f : E → E) (x : E) :
    let P₁ := ∃ Ω : Set E, IsIsolatedCycle f Ω ∧ x ∈ Ω
    let P₂ := ∃ Ω : Set E, IsAttractingCycle f Ω ∧ IsPreperiodicInto f Ω x
    let P₃ := IsDivergentPt f x
    (P₁ ∨ P₂ ∨ P₃) ∧ ¬ (P₁ ∧ P₂) ∧ ¬ (P₁ ∧ P₃) ∧ ¬ (P₂ ∧ P₃) := by
  intro P₁ P₂ P₃
  have hnot12 : ¬ (P₁ ∧ P₂) := by
    rintro ⟨⟨Ω₁, hiso₁, hx₁⟩, ⟨Ω₂, hattr₂, n, hxn₂⟩⟩
    have hsub₁ : Ω₁ ⊆ irreducibleOrbitClass f x := by
      rw [hiso₁.1.eq_forwardOrbit_of_mem hx₁]
      rintro _ ⟨k, rfl⟩
      exact orbitRel_iterate_self f x k
    have hsub₂ : Ω₂ ⊆ irreducibleOrbitClass f x := by
      rw [hattr₂.1.eq_forwardOrbit_of_mem hxn₂]
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [← Function.iterate_add_apply]
      exact orbitRel_iterate_self f x (k + n)
    have heq : Ω₁ = Ω₂ :=
      eq_of_isCycle_subset_irreducibleOrbitClass hiso₁.1 hattr₂.1 hsub₁ hsub₂
    subst heq
    exact (hiso₁.1.attracting_or_isolated).2 ⟨hattr₂, hiso₁⟩
  have hnot13 : ¬ (P₁ ∧ P₃) := by
    rintro ⟨⟨Ω, hiso, hx⟩, hdiv⟩
    exact not_mem_singlePreperiodicSet_and_isDivergentPt f x
      ⟨periodicPts_subset_singlePreperiodicSet f (hiso.1.mem_periodicPts hx), hdiv⟩
  have hnot23 : ¬ (P₂ ∧ P₃) := by
    rintro ⟨⟨Ω, hattr, hinto⟩, hdiv⟩
    exact not_mem_singlePreperiodicSet_and_isDivergentPt f x
      ⟨(mem_singlePreperiodicSet_iff_exists_cycle f x).mpr ⟨Ω, hattr.1, hinto⟩, hdiv⟩
  refine ⟨?_, hnot12, hnot13, hnot23⟩
  have hV : IsIrreducibleOrbitClass f (irreducibleOrbitClass f x) :=
    (isIrreducibleOrbitClass_iff_exists_eq f _).mpr ⟨x, rfl⟩
  rcases (irreducibleOrbitClass_trichotomy hfin f hV).1 with
      ⟨_, Ω, ⟨_, hattr, hall⟩, _⟩ | ⟨_, hiso⟩ | ⟨_, hall_div⟩
  · exact Or.inr (Or.inl ⟨Ω, hattr, hall x (self_mem_irreducibleOrbitClass f x)⟩)
  · exact Or.inl ⟨irreducibleOrbitClass f x, hiso, self_mem_irreducibleOrbitClass f x⟩
  · exact Or.inr (Or.inr (hall_div x (self_mem_irreducibleOrbitClass f x)))

end NormedDivergence

section IntegerLattice

/-- In the integer lattice `Fin d → ℤ` equipped with the supremum norm, every norm-bounded subset
`{y : Fin d → ℤ | ‖y‖ ≤ R}` is finite. -/
theorem finite_norm_le_intPi (d : ℕ) (R : ℝ) :
    {y : Fin d → ℤ | ‖y‖ ≤ R}.Finite := by
  by_cases hR : R < 0
  · have hempty : {y : Fin d → ℤ | ‖y‖ ≤ R} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      have h0 : (0 : ℝ) ≤ ‖y‖ := norm_nonneg y
      linarith
    rw [hempty]
    exact Set.finite_empty
  · push Not at hR
    let M : ℤ := ⌊R⌋ + 1
    have hsub : {y : Fin d → ℤ | ‖y‖ ≤ R} ⊆ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-M) M) := by
      intro y hy i _
      have hi : ‖y i‖ ≤ R := (norm_le_pi_norm y i).trans hy
      rw [Int.norm_eq_abs] at hi
      have hlt : |(y i : ℝ)| < (M : ℝ) := by
        have hfl : R < (⌊R⌋ : ℝ) + 1 := Int.lt_floor_add_one R
        simpa [M] using lt_of_le_of_lt hi hfl
      rw [abs_lt] at hlt
      exact ⟨le_of_lt (by exact_mod_cast hlt.1), le_of_lt (by exact_mod_cast hlt.2)⟩
    exact (Set.Finite.pi fun _ ↦ Set.finite_Icc (-M) M).subset hsub

end IntegerLattice

end Dynamics
