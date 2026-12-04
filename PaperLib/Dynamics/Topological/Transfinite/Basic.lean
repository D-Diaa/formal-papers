module

public import Mathlib.Algebra.Group.End
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Data.Set.Countable

/-!
# Foundations for Transfinite Topological Dynamics

This module develops basic concepts for sequences of self-maps $(f_n)_{n \in \mathbb{N}}$ on a
space $X$ converging finitely to a map $f \colon X \to X$:

1. **Finite convergence and equicontinuity**: `Dynamics.IsFinitelyConvergent`
   ($\forall x,\, \exists N,\, \forall n > N,\, f_n(x) = f(x)$), finite-iterate convergence, and
   asymptotic equicontinuity predicates `Dynamics.IsSeqEquicontinuousAt` and
   `Dynamics.IsStronglySeqEquicontinuousAt`.
2. **Orbits and asymptotic hitting order**: positive forward orbits `Dynamics.mapOrbit`, two-sided
   bijection orbits `Dynamics.fullOrbit`, all-index orbit union `Dynamics.allOrbits`, set-theoretic
   limit-inferior orbit `Dynamics.asymptoticOrbit`, and strict hitting-time orders
   `Dynamics.orbitLt`, `Dynamics.asymptoticLt`, and `Dynamics.asymptoticLe`, together with
   countability and strict-order proofs.
3. **Extended-real set distance**: `Dynamics.setInfEDist` via `Metric.infEDist`, handling empty
   sets as $\infty$ without truncated defaults.
4. **Concrete separation witnesses**: an explicit finitely convergent sequence on $[0, 1]$
   witnessing strict inclusion of the limit-map orbit inside the asymptotic orbit and strict
   asymptotic ordering above every finite iterate.

## Main declarations

- `Dynamics.IsFinitelyConvergent`, `Dynamics.IsFinitelyConvergent.iterate`: pointwise finite
  convergence and closure under finite iteration.
- `Dynamics.mapOrbit`, `Dynamics.fullOrbit`, `Dynamics.allOrbits`, `Dynamics.asymptoticOrbit`:
  positive orbits, bi-infinite orbits, union of approximant orbits, and limit-inferior orbits.
- `Dynamics.orbitLt`, `Dynamics.asymptoticLt`, `Dynamics.asymptoticLe`: finite and asymptotic
  first-hitting orders, with `Dynamics.isStrictOrder_orbitLt` and
  `Dynamics.isStrictOrder_asymptoticLt`.
- `Dynamics.setInfEDist`: extended-real distance between subsets of a pseudo-emetric space.
- `Dynamics.IsSeqEquicontinuousAt`, `Dynamics.IsStronglySeqEquicontinuousAt`: sequential
  equicontinuity at a point.
- `Dynamics.exists_isFinitelyConvergent_strict_asymptoticOrbit_Icc`: non-trivial witness on
  `Set.Icc (0 : ℝ) 1`.
-/

public section

open Filter Function Metric Set
open scoped ENNReal Topology

namespace Dynamics

section FiniteConvergence

variable {X : Type*}

/-- A sequence of maps `seq : ℕ → X → X` is *finitely convergent* to `f : X → X` if every
point `x : X` satisfies `seq n x = f x` for all sufficiently large `n`. -/
def IsFinitelyConvergent (seq : ℕ → X → X) (f : X → X) : Prop :=
  ∀ x : X, ∃ N : ℕ, ∀ n : ℕ, N < n → seq n x = f x

/-- Definitional unfolding of `Dynamics.IsFinitelyConvergent`. -/
lemma isFinitelyConvergent_def (seq : ℕ → X → X) (f : X → X) :
    IsFinitelyConvergent seq f = (∀ x : X, ∃ N : ℕ, ∀ n : ℕ, N < n → seq n x = f x) := by
  rfl

/-- Characterization of `Dynamics.IsFinitelyConvergent`. -/
lemma isFinitelyConvergent_iff {seq : ℕ → X → X} {f : X → X} :
    IsFinitelyConvergent seq f ↔ ∀ x : X, ∃ N : ℕ, ∀ n : ℕ, N < n → seq n x = f x := by
  rfl

/-- Filter characterization of finite convergence via `Filter.atTop`. -/
lemma isFinitelyConvergent_iff_eventually {seq : ℕ → X → X} {f : X → X} :
    IsFinitelyConvergent seq f ↔ ∀ x : X, ∀ᶠ n : ℕ in atTop, seq n x = f x := by
  simp only [isFinitelyConvergent_iff, eventually_atTop]
  constructor
  · intro h x
    obtain ⟨N, hN⟩ := h x
    exact ⟨N + 1, fun n hn ↦ hN n (by omega)⟩
  · intro h x
    obtain ⟨N, hN⟩ := h x
    exact ⟨N, fun n hn ↦ hN n hn.le⟩

/-- Finite convergence is preserved under fixed finite iteration. -/
theorem IsFinitelyConvergent.iterate {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) (k : ℕ) :
    IsFinitelyConvergent (fun n x ↦ (seq n)^[k] x) (f^[k]) := by
  rw [isFinitelyConvergent_iff_eventually] at h ⊢
  induction k with
  | zero =>
    intro x
    exact Eventually.of_forall fun _ ↦ rfl
  | succ k ih =>
    intro x
    filter_upwards [h x, ih (f x)] with n hn hnk
    rw [iterate_succ_apply, iterate_succ_apply, hn, hnk]

/-- A sequence of maps `seq : ℕ → X → X` is *sequentially equicontinuous* at `x` (eventually in
`n`) if for every `ε > 0` there exist `N` and `δ > 0` such that `dist x y < δ` implies
`dist (seq n x) (seq n y) < ε` for all `n > N`. -/
def IsSeqEquicontinuousAt [PseudoMetricSpace X] (seq : ℕ → X → X) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, N < n → ∀ y : X, dist x y < δ → dist (seq n x) (seq n y) < ε

/-- Definitional unfolding of `Dynamics.IsSeqEquicontinuousAt`. -/
lemma isSeqEquicontinuousAt_def [PseudoMetricSpace X] (seq : ℕ → X → X) (x : X) :
    IsSeqEquicontinuousAt seq x =
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
        ∀ n : ℕ, N < n → ∀ y : X, dist x y < δ → dist (seq n x) (seq n y) < ε) := by
  rfl

/-- Characterization of `Dynamics.IsSeqEquicontinuousAt`. -/
lemma isSeqEquicontinuousAt_iff [PseudoMetricSpace X] {seq : ℕ → X → X} {x : X} :
    IsSeqEquicontinuousAt seq x ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
        ∀ n : ℕ, N < n → ∀ y : X, dist x y < δ → dist (seq n x) (seq n y) < ε := by
  rfl

/-- A sequence of maps `seq : ℕ → X → X` is *strongly sequentially equicontinuous* at `x` if every
iterate sequence `n ↦ (seq n)^[k]` is equicontinuous at `x`. -/
def IsStronglySeqEquicontinuousAt [PseudoMetricSpace X] (seq : ℕ → X → X) (x : X) : Prop :=
  ∀ k : ℕ, IsSeqEquicontinuousAt (fun n y ↦ (seq n)^[k] y) x

/-- Definitional unfolding of `Dynamics.IsStronglySeqEquicontinuousAt`. -/
lemma isStronglySeqEquicontinuousAt_def [PseudoMetricSpace X] (seq : ℕ → X → X) (x : X) :
    IsStronglySeqEquicontinuousAt seq x =
      (∀ k : ℕ, IsSeqEquicontinuousAt (fun n y ↦ (seq n)^[k] y) x) := by
  rfl

/-- Characterization of `Dynamics.IsStronglySeqEquicontinuousAt`. -/
lemma isStronglySeqEquicontinuousAt_iff [PseudoMetricSpace X] {seq : ℕ → X → X} {x : X} :
    IsStronglySeqEquicontinuousAt seq x ↔
      ∀ k : ℕ, IsSeqEquicontinuousAt (fun n y ↦ (seq n)^[k] y) x := by
  rfl

/-- Strong sequential equicontinuity at `x` is equivalent to sequential equicontinuity of all
positive iterates `1 ≤ k`. -/
lemma isStronglySeqEquicontinuousAt_iff_pos [PseudoMetricSpace X] {seq : ℕ → X → X} {x : X} :
    IsStronglySeqEquicontinuousAt seq x ↔
      ∀ k : ℕ, 1 ≤ k → IsSeqEquicontinuousAt (fun n y ↦ (seq n)^[k] y) x := by
  constructor
  · intro h k _
    exact h k
  · intro h k
    rcases k with _ | k
    · intro ε hε
      exact ⟨0, ε, hε, fun _ _ _ hy ↦ hy⟩
    · exact h (k + 1) (Nat.succ_pos k)

end FiniteConvergence

section Orbits

variable {X : Type*}

/-- The strictly positive forward orbit `{f^[k] x | 1 ≤ k}` of `x` under `f : X → X`. -/
def mapOrbit (f : X → X) (x : X) : Set X :=
  {y : X | ∃ k : ℕ, 1 ≤ k ∧ f^[k] x = y}

/-- Definitional unfolding of `Dynamics.mapOrbit`. -/
lemma mapOrbit_def (f : X → X) (x : X) :
    mapOrbit f x = {y : X | ∃ k : ℕ, 1 ≤ k ∧ f^[k] x = y} := by
  rfl

/-- Membership criterion for `Dynamics.mapOrbit`. -/
@[simp]
lemma mem_mapOrbit_iff {f : X → X} {x y : X} :
    y ∈ mapOrbit f x ↔ ∃ k : ℕ, 1 ≤ k ∧ f^[k] x = y := by
  rfl

/-- The first iterate `f x` belongs to `Dynamics.mapOrbit f x`. -/
lemma map_mem_mapOrbit (f : X → X) (x : X) : f x ∈ mapOrbit f x :=
  ⟨1, le_rfl, rfl⟩

/-- Every positive iterate `f^[k] x` (`1 ≤ k`) belongs to `Dynamics.mapOrbit f x`. -/
lemma iterate_mem_mapOrbit {f : X → X} {x : X} {k : ℕ} (hk : 1 ≤ k) :
    f^[k] x ∈ mapOrbit f x :=
  ⟨k, hk, rfl⟩

/-- If `y` lies in `mapOrbit f x`, then `mapOrbit f y ⊆ mapOrbit f x`. -/
lemma mapOrbit_subset_of_mem {f : X → X} {x y : X} (hy : y ∈ mapOrbit f x) :
    mapOrbit f y ⊆ mapOrbit f x := by
  rintro z ⟨m, hm, rfl⟩
  rcases hy with ⟨k, hk, rfl⟩
  refine ⟨m + k, by omega, ?_⟩
  exact Function.iterate_add_apply f m k x

/-- The positive forward orbit `Dynamics.mapOrbit f x` is countable. -/
theorem countable_mapOrbit (f : X → X) (x : X) : (mapOrbit f x).Countable := by
  have hsub : mapOrbit f x ⊆ range (fun k : ℕ ↦ f^[k] x) := by
    rintro y ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  exact (countable_range _).mono hsub

/-- The two-sided orbit `{(h ^ k) x | k : ℤ}` of `x` under a bijection `h : Equiv.Perm X`. -/
def fullOrbit (h : Equiv.Perm X) (x : X) : Set X :=
  {y : X | ∃ k : ℤ, (h ^ k) x = y}

/-- Definitional unfolding of `Dynamics.fullOrbit`. -/
lemma fullOrbit_def (h : Equiv.Perm X) (x : X) :
    fullOrbit h x = {y : X | ∃ k : ℤ, (h ^ k) x = y} := by
  rfl

/-- Membership criterion for `Dynamics.fullOrbit`. -/
@[simp]
lemma mem_fullOrbit_iff {h : Equiv.Perm X} {x y : X} :
    y ∈ fullOrbit h x ↔ ∃ k : ℤ, (h ^ k) x = y := by
  rfl

/-- Every point lies in its own two-sided orbit. -/
lemma mem_fullOrbit_self (h : Equiv.Perm X) (x : X) : x ∈ fullOrbit h x :=
  ⟨0, by simp⟩

/-- The positive orbit of a bijection is contained in its two-sided orbit. -/
lemma mapOrbit_subset_fullOrbit (h : Equiv.Perm X) (x : X) :
    mapOrbit h x ⊆ fullOrbit h x := by
  rintro y ⟨k, _, rfl⟩
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]

/-- The two-sided orbit `Dynamics.fullOrbit h x` is countable. -/
theorem countable_fullOrbit (h : Equiv.Perm X) (x : X) : (fullOrbit h x).Countable := by
  have hsub : fullOrbit h x ⊆ range (fun k : ℤ ↦ (h ^ k) x) := by
    rintro y ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  exact (countable_range _).mono hsub

/-- The union of all approximant positive orbits `⋃ n, mapOrbit (seq n) x`. -/
def allOrbits (seq : ℕ → X → X) (x : X) : Set X :=
  ⋃ n : ℕ, mapOrbit (seq n) x

/-- Definitional unfolding of `Dynamics.allOrbits`. -/
lemma allOrbits_def (seq : ℕ → X → X) (x : X) :
    allOrbits seq x = ⋃ n : ℕ, mapOrbit (seq n) x := by
  rfl

/-- Membership criterion for `Dynamics.allOrbits`. -/
@[simp]
lemma mem_allOrbits_iff {seq : ℕ → X → X} {x y : X} :
    y ∈ allOrbits seq x ↔ ∃ n : ℕ, y ∈ mapOrbit (seq n) x := by
  rw [allOrbits_def, mem_iUnion]

/-- The union `Dynamics.allOrbits seq x` of all approximant orbits is countable. -/
theorem countable_allOrbits (seq : ℕ → X → X) (x : X) : (allOrbits seq x).Countable :=
  countable_iUnion fun n ↦ countable_mapOrbit (seq n) x

/-- The asymptotic orbit `𝒪_∞(x) = liminf_{n → ∞} mapOrbit (seq n) x` of points appearing in all
sufficiently large approximant positive orbits. -/
def asymptoticOrbit (seq : ℕ → X → X) (x : X) : Set X :=
  liminf (fun n : ℕ ↦ mapOrbit (seq n) x) atTop

/-- Definitional unfolding of `Dynamics.asymptoticOrbit`. -/
lemma asymptoticOrbit_def (seq : ℕ → X → X) (x : X) :
    asymptoticOrbit seq x = liminf (fun n : ℕ ↦ mapOrbit (seq n) x) atTop := by
  rfl

/-- Filter characterization of `Dynamics.asymptoticOrbit`. -/
lemma mem_asymptoticOrbit_iff {seq : ℕ → X → X} {x y : X} :
    y ∈ asymptoticOrbit seq x ↔ ∀ᶠ n : ℕ in atTop, y ∈ mapOrbit (seq n) x := by
  rw [asymptoticOrbit_def]
  exact Filter.mem_liminf_iff_eventually_mem

/-- Explicit tail characterization of `Dynamics.asymptoticOrbit`. -/
lemma mem_asymptoticOrbit_iff_exists {seq : ℕ → X → X} {x y : X} :
    y ∈ asymptoticOrbit seq x ↔ ∃ N : ℕ, ∀ n : ℕ, N < n → y ∈ mapOrbit (seq n) x := by
  rw [mem_asymptoticOrbit_iff, eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ hN n hn.le⟩
  · rintro ⟨N, hN⟩
    exact ⟨N + 1, fun n hn ↦ hN n (by omega)⟩

/-- Every element of the asymptotic orbit lies in `Dynamics.allOrbits seq x`. -/
lemma asymptoticOrbit_subset_allOrbits (seq : ℕ → X → X) (x : X) :
    asymptoticOrbit seq x ⊆ allOrbits seq x := by
  intro y hy
  obtain ⟨N, hN⟩ := mem_asymptoticOrbit_iff_exists.mp hy
  exact mem_allOrbits_iff.mpr ⟨N + 1, hN (N + 1) (Nat.lt_succ_self N)⟩

/-- The asymptotic orbit `Dynamics.asymptoticOrbit seq x` is countable. -/
theorem countable_asymptoticOrbit (seq : ℕ → X → X) (x : X) :
    (asymptoticOrbit seq x).Countable :=
  (countable_allOrbits seq x).mono (asymptoticOrbit_subset_allOrbits seq x)

/-- If `seq` converges finitely to `f`, then the positive `f`-orbit of `x` is contained in its
asymptotic orbit. -/
theorem mapOrbit_subset_asymptoticOrbit {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) (x : X) :
    mapOrbit f x ⊆ asymptoticOrbit seq x := by
  rintro y ⟨k, hk, rfl⟩
  rw [mem_asymptoticOrbit_iff]
  have hiter := (isFinitelyConvergent_iff_eventually.mp (h.iterate k)) x
  filter_upwards [hiter] with n hn
  exact ⟨k, hk, hn⟩

end Orbits

section HittingOrder

variable {X : Type*}

/-- Strict first-hitting order on `Dynamics.mapOrbit f x`: `orbitLt f x y z` holds iff both
`y, z ∈ mapOrbit f x` and `f^[k] x = y` for some `1 ≤ k` before `z` is ever visited at any index
`1 ≤ j ≤ k`. Equivalently, `y` has strictly smaller first hitting time than `z`. -/
def orbitLt (f : X → X) (x y z : X) : Prop :=
  y ∈ mapOrbit f x ∧ z ∈ mapOrbit f x ∧
    ∃ k : ℕ, 1 ≤ k ∧ f^[k] x = y ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → f^[j] x ≠ z

/-- Definitional unfolding of `Dynamics.orbitLt`. -/
lemma orbitLt_def (f : X → X) (x y z : X) :
    orbitLt f x y z =
      (y ∈ mapOrbit f x ∧ z ∈ mapOrbit f x ∧
        ∃ k : ℕ, 1 ≤ k ∧ f^[k] x = y ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → f^[j] x ≠ z) := by
  rfl

/-- Characterization of `Dynamics.orbitLt`. -/
lemma orbitLt_iff {f : X → X} {x y z : X} :
    orbitLt f x y z ↔
      y ∈ mapOrbit f x ∧ z ∈ mapOrbit f x ∧
        ∃ k : ℕ, 1 ≤ k ∧ f^[k] x = y ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → f^[j] x ≠ z := by
  rfl

/-- `Dynamics.orbitLt f x` is irreflexive. -/
theorem orbitLt_irrefl (f : X → X) (x y : X) : ¬ orbitLt f x y y := by
  rintro ⟨_, _, k, hk, hky, hno⟩
  exact hno k hk le_rfl hky

/-- Points ordered by `Dynamics.orbitLt f x` are distinct. -/
lemma orbitLt_ne {f : X → X} {x y z : X} (h : orbitLt f x y z) : y ≠ z := by
  rintro rfl
  exact orbitLt_irrefl f x y h

/-- `Dynamics.orbitLt f x` is transitive. -/
theorem orbitLt_trans {f : X → X} {x y z w : X}
    (hyz : orbitLt f x y z) (hzw : orbitLt f x z w) : orbitLt f x y w := by
  rw [orbitLt_iff] at hyz hzw ⊢
  rcases hyz with ⟨hy, _, k₁, hk₁, hky, hnoz⟩
  rcases hzw with ⟨_, hw, k₂, hk₂, hkz, hnow⟩
  refine ⟨hy, hw, k₁, hk₁, hky, fun j hj1 hjle ↦ hnow j hj1 (hjle.trans ?_)⟩
  by_contra! hlt
  exact hnoz k₂ hk₂ hlt.le hkz

/-- `Dynamics.orbitLt f x` is a strict partial order on `X`. -/
theorem isStrictOrder_orbitLt (f : X → X) (x : X) : IsStrictOrder X (orbitLt f x) where
  irrefl := orbitLt_irrefl f x
  trans _ _ _ := orbitLt_trans

/-- Trichotomy of `Dynamics.orbitLt f x` on `Dynamics.mapOrbit f x`. -/
theorem orbitLt_trichotomy {f : X → X} {x y z : X}
    (hy : y ∈ mapOrbit f x) (hz : z ∈ mapOrbit f x) :
    y = z ∨ orbitLt f x y z ∨ orbitLt f x z y := by
  classical
  have hy' : ∃ k : ℕ, 1 ≤ k ∧ f^[k] x = y := hy
  have hz' : ∃ k : ℕ, 1 ≤ k ∧ f^[k] x = z := hz
  let ky := Nat.find hy'
  let kz := Nat.find hz'
  have hky : 1 ≤ ky ∧ f^[ky] x = y := Nat.find_spec hy'
  have hkz : 1 ≤ kz ∧ f^[kz] x = z := Nat.find_spec hz'
  rcases lt_trichotomy ky kz with hlt | heq | hgt
  · right
    left
    refine ⟨hy, hz, ky, hky.1, hky.2, fun j hj1 hjle hjeq ↦ ?_⟩
    have hle := Nat.find_min' hz' ⟨hj1, hjeq⟩
    omega
  · left
    rw [← hky.2, ← hkz.2, heq]
  · right
    right
    refine ⟨hz, hy, kz, hkz.1, hkz.2, fun j hj1 hjle hjeq ↦ ?_⟩
    have hle := Nat.find_min' hy' ⟨hj1, hjeq⟩
    omega

/-- Any element `z ≠ f x` of `mapOrbit f x` satisfies `orbitLt f x (f x) z`. -/
theorem map_orbitLt_of_ne {f : X → X} {x z : X} (hz : z ∈ mapOrbit f x) (hne : z ≠ f x) :
    orbitLt f x (f x) z := by
  refine ⟨map_mem_mapOrbit f x, hz, 1, le_rfl, rfl, fun j hj1 hjle ↦ ?_⟩
  have hj : j = 1 := Nat.le_antisymm hjle hj1
  subst hj
  exact hne.symm

/-- Asymptotic hitting order on `Dynamics.asymptoticOrbit seq x`: `asymptoticLt seq x y z` holds
iff `y, z ∈ asymptoticOrbit seq x` and `orbitLt (seq n) x y z` for all sufficiently large `n`. -/
def asymptoticLt (seq : ℕ → X → X) (x y z : X) : Prop :=
  y ∈ asymptoticOrbit seq x ∧ z ∈ asymptoticOrbit seq x ∧
    ∃ N : ℕ, ∀ n : ℕ, N < n → orbitLt (seq n) x y z

/-- Definitional unfolding of `Dynamics.asymptoticLt`. -/
lemma asymptoticLt_def (seq : ℕ → X → X) (x y z : X) :
    asymptoticLt seq x y z =
      (y ∈ asymptoticOrbit seq x ∧ z ∈ asymptoticOrbit seq x ∧
        ∃ N : ℕ, ∀ n : ℕ, N < n → orbitLt (seq n) x y z) := by
  rfl

/-- Characterization of `Dynamics.asymptoticLt`. -/
lemma asymptoticLt_iff {seq : ℕ → X → X} {x y z : X} :
    asymptoticLt seq x y z ↔
      y ∈ asymptoticOrbit seq x ∧ z ∈ asymptoticOrbit seq x ∧
        ∃ N : ℕ, ∀ n : ℕ, N < n → orbitLt (seq n) x y z := by
  rfl

/-- Filter characterization of `Dynamics.asymptoticLt`. -/
lemma asymptoticLt_iff_eventually {seq : ℕ → X → X} {x y z : X} :
    asymptoticLt seq x y z ↔
      y ∈ asymptoticOrbit seq x ∧ z ∈ asymptoticOrbit seq x ∧
        ∀ᶠ n : ℕ in atTop, orbitLt (seq n) x y z := by
  simp only [asymptoticLt_iff, eventually_atTop]
  constructor
  · rintro ⟨hy, hz, N, hN⟩
    exact ⟨hy, hz, N + 1, fun n hn ↦ hN n (by omega)⟩
  · rintro ⟨hy, hz, N, hN⟩
    exact ⟨hy, hz, N, fun n hn ↦ hN n hn.le⟩

/-- `Dynamics.asymptoticLt seq x` is irreflexive. -/
theorem asymptoticLt_irrefl (seq : ℕ → X → X) (x y : X) : ¬ asymptoticLt seq x y y := by
  rintro ⟨_, _, N, hN⟩
  exact orbitLt_irrefl (seq (N + 1)) x y (hN (N + 1) (Nat.lt_succ_self N))

/-- Points ordered by `Dynamics.asymptoticLt seq x` are distinct. -/
lemma asymptoticLt_ne {seq : ℕ → X → X} {x y z : X} (h : asymptoticLt seq x y z) : y ≠ z := by
  rintro rfl
  exact asymptoticLt_irrefl seq x y h

/-- `Dynamics.asymptoticLt seq x` is transitive. -/
theorem asymptoticLt_trans {seq : ℕ → X → X} {x y z w : X}
    (hyz : asymptoticLt seq x y z) (hzw : asymptoticLt seq x z w) :
    asymptoticLt seq x y w := by
  rw [asymptoticLt_iff] at hyz hzw ⊢
  rcases hyz with ⟨hy, _, N₁, hN₁⟩
  rcases hzw with ⟨_, hw, N₂, hN₂⟩
  refine ⟨hy, hw, max N₁ N₂, fun n hn ↦ ?_⟩
  exact orbitLt_trans (hN₁ n ((le_max_left _ _).trans_lt hn))
    (hN₂ n ((le_max_right _ _).trans_lt hn))

/-- `Dynamics.asymptoticLt seq x` is a strict partial order on `X`. -/
theorem isStrictOrder_asymptoticLt (seq : ℕ → X → X) (x : X) :
    IsStrictOrder X (asymptoticLt seq x) where
  irrefl := asymptoticLt_irrefl seq x
  trans _ _ _ := asymptoticLt_trans

/-- If `seq` converges finitely to `f`, then `f x` precedes every other element of
`asymptoticOrbit seq x` in `Dynamics.asymptoticLt seq x`. -/
theorem asymptoticLt_of_isFinitelyConvergent {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {x z : X} (hz : z ∈ asymptoticOrbit seq x) (hne : z ≠ f x) :
    asymptoticLt seq x (f x) z := by
  rw [asymptoticLt_iff_eventually]
  refine ⟨mapOrbit_subset_asymptoticOrbit h x (map_mem_mapOrbit f x), hz, ?_⟩
  have hfx := (isFinitelyConvergent_iff_eventually.mp h) x
  have hzm := mem_asymptoticOrbit_iff.mp hz
  filter_upwards [hfx, hzm] with n hfn hzn
  rw [← hfn] at hne ⊢
  exact map_orbitLt_of_ne hzn hne

/-- Non-strict asymptotic order `y ≤_∞ z`, defined as `asymptoticLt seq x y z ∨ y = z`. -/
def asymptoticLe (seq : ℕ → X → X) (x y z : X) : Prop :=
  asymptoticLt seq x y z ∨ y = z

/-- Definitional unfolding of `Dynamics.asymptoticLe`. -/
lemma asymptoticLe_def (seq : ℕ → X → X) (x y z : X) :
    asymptoticLe seq x y z = (asymptoticLt seq x y z ∨ y = z) := by
  rfl

/-- Characterization of `Dynamics.asymptoticLe`. -/
@[simp]
lemma asymptoticLe_iff {seq : ℕ → X → X} {x y z : X} :
    asymptoticLe seq x y z ↔ asymptoticLt seq x y z ∨ y = z := by
  rfl

/-- Reflexivity of `Dynamics.asymptoticLe`. -/
lemma asymptoticLe_refl (seq : ℕ → X → X) (x y : X) : asymptoticLe seq x y y :=
  Or.inr rfl

/-- Transitivity of `Dynamics.asymptoticLe`. -/
theorem asymptoticLe_trans {seq : ℕ → X → X} {x y z w : X}
    (hyz : asymptoticLe seq x y z) (hzw : asymptoticLe seq x z w) :
    asymptoticLe seq x y w := by
  rw [asymptoticLe_iff] at hyz hzw ⊢
  rcases hyz with hyz | rfl
  · rcases hzw with hzw | rfl
    · exact Or.inl (asymptoticLt_trans hyz hzw)
    · exact Or.inl hyz
  · exact hzw

/-- Antisymmetry of `Dynamics.asymptoticLe`. -/
theorem asymptoticLe_antisymm {seq : ℕ → X → X} {x y z : X}
    (hyz : asymptoticLe seq x y z) (hzy : asymptoticLe seq x z y) : y = z := by
  rw [asymptoticLe_iff] at hyz hzy
  rcases hyz with hyz | rfl
  · rcases hzy with hzy | rfl
    · exact False.elim (asymptoticLt_irrefl seq x y (asymptoticLt_trans hyz hzy))
    · rfl
  · rfl

/-- From `asymptoticLe seq x y z` and `y ≠ z`, deduce `asymptoticLt seq x y z`. -/
lemma asymptoticLt_of_le_of_ne {seq : ℕ → X → X} {x y z : X}
    (hle : asymptoticLe seq x y z) (hne : y ≠ z) : asymptoticLt seq x y z :=
  hle.resolve_right hne

end HittingOrder

section SetDistance

variable {X : Type*} [PseudoEMetricSpace X]

/-- Extended-real distance `d(A, B) = ⨅ x ∈ A, infEDist x B` between subsets of a pseudo-emetric
space, returning `⊤` whenever either `A` or `B` is empty. -/
noncomputable def setInfEDist (A B : Set X) : ℝ≥0∞ :=
  ⨅ x ∈ A, Metric.infEDist x B

/-- Definitional unfolding of `Dynamics.setInfEDist`. -/
lemma setInfEDist_def (A B : Set X) :
    setInfEDist A B = ⨅ x ∈ A, Metric.infEDist x B := by
  rfl

/-- `Dynamics.setInfEDist ∅ B` equals `⊤`. -/
@[simp]
lemma setInfEDist_empty_left (B : Set X) : setInfEDist (∅ : Set X) B = ⊤ := by
  simp [setInfEDist_def]

/-- `Dynamics.setInfEDist A ∅` equals `⊤`. -/
@[simp]
lemma setInfEDist_empty_right (A : Set X) : setInfEDist A (∅ : Set X) = ⊤ := by
  simp [setInfEDist_def]

/-- Lower bound on `Dynamics.setInfEDist` by pointwise `Metric.infEDist`. -/
lemma setInfEDist_le_infEDist {A B : Set X} {x : X} (hx : x ∈ A) :
    setInfEDist A B ≤ Metric.infEDist x B := by
  rw [setInfEDist_def]
  exact biInf_le (fun z ↦ Metric.infEDist z B) hx

/-- Upper bound `Dynamics.setInfEDist A B ≤ edist x y` for `x ∈ A` and `y ∈ B`. -/
lemma setInfEDist_le_edist {A B : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ B) :
    setInfEDist A B ≤ edist x y :=
  (setInfEDist_le_infEDist hx).trans (Metric.infEDist_le_edist_of_mem hy)

/-- Characterization of strict upper bounds on `Dynamics.setInfEDist`. -/
lemma setInfEDist_lt_iff {A B : Set X} {r : ℝ≥0∞} :
    setInfEDist A B < r ↔ ∃ x ∈ A, ∃ y ∈ B, edist x y < r := by
  simp only [setInfEDist_def, iInf_lt_iff, Metric.infEDist_lt_iff, exists_prop]

/-- Characterization of lower bounds on `Dynamics.setInfEDist`. -/
lemma le_setInfEDist_iff {A B : Set X} {r : ℝ≥0∞} :
    r ≤ setInfEDist A B ↔ ∀ x ∈ A, ∀ y ∈ B, r ≤ edist x y := by
  simp only [setInfEDist_def, le_iInf_iff, Metric.le_infEDist]

/-- Symmetry of `Dynamics.setInfEDist`. -/
theorem setInfEDist_comm (A B : Set X) : setInfEDist A B = setInfEDist B A := by
  refine le_antisymm ?_ ?_ <;> rw [le_setInfEDist_iff]
  · intro x hx y hy
    rw [edist_comm]
    exact setInfEDist_le_edist hy hx
  · intro y hy x hx
    rw [edist_comm]
    exact setInfEDist_le_edist hx hy

/-- Specialization of `Dynamics.setInfEDist` to a singleton on the left. -/
@[simp]
lemma setInfEDist_singleton_left (x : X) (B : Set X) :
    setInfEDist {x} B = Metric.infEDist x B := by
  simp [setInfEDist_def]

/-- Specialization of `Dynamics.setInfEDist` to a singleton on the right. -/
@[simp]
lemma setInfEDist_singleton_right (A : Set X) (y : X) :
    setInfEDist A {y} = Metric.infEDist y A := by
  rw [setInfEDist_comm, setInfEDist_singleton_left]

/-- Antitonicity of `Dynamics.setInfEDist` in the left argument. -/
lemma setInfEDist_mono_left {A₁ A₂ B : Set X} (h : A₁ ⊆ A₂) :
    setInfEDist A₂ B ≤ setInfEDist A₁ B :=
  le_setInfEDist_iff.mpr fun _ hx _ hy ↦ setInfEDist_le_edist (h hx) hy

/-- Antitonicity of `Dynamics.setInfEDist` in the right argument. -/
lemma setInfEDist_mono_right {A B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    setInfEDist A B₂ ≤ setInfEDist A B₁ :=
  le_setInfEDist_iff.mpr fun _ hx _ hy ↦ setInfEDist_le_edist hx (h hy)

end SetDistance

section SetDistanceMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- In a pseudo-metric space, `Dynamics.setInfEDist A B` is finite whenever both `A` and `B` are
nonempty. -/
lemma setInfEDist_ne_top {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    setInfEDist A B ≠ ⊤ := by
  rcases hA with ⟨x, hx⟩
  exact ne_top_of_le_ne_top (Metric.infEDist_ne_top hB) (setInfEDist_le_infEDist hx)

/-- In a pseudo-metric space, `Dynamics.setInfEDist A B = ⊤` if and only if either `A` or `B` is
empty. -/
@[simp]
lemma setInfEDist_eq_top_iff {A B : Set X} :
    setInfEDist A B = ⊤ ↔ A = ∅ ∨ B = ∅ := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  simp [hA.ne_empty, hB.ne_empty, setInfEDist_ne_top hA hB]

end SetDistanceMetric

section Witnesses

/-- Concrete witness on `[0, 1]`: there exist a continuous map `f : Set.Icc (0 : ℝ) 1 → ...`,
a sequence `seq` finitely convergent to `f`, and points `x₀, y` such that `y ∉ mapOrbit f x₀`,
`y ∈ asymptoticOrbit seq x₀`, and `asymptoticLt seq x₀ z y` for every `z ∈ mapOrbit f x₀`. -/
theorem exists_isFinitelyConvergent_strict_asymptoticOrbit_Icc :
    ∃ (seq : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (x₀ y : Set.Icc (0 : ℝ) 1),
      Continuous f ∧ IsFinitelyConvergent seq f ∧
        y ∉ mapOrbit f x₀ ∧ y ∈ asymptoticOrbit seq x₀ ∧
        ∀ z ∈ mapOrbit f x₀, asymptoticLt seq x₀ z y := by
  classical
  let I := Set.Icc (0 : ℝ) 1
  let f : I → I := fun x ↦ ⟨x.1 / 2, by have := x.2; constructor <;> linarith [this.1, this.2]⟩
  let x₀ : I := ⟨1, by constructor <;> norm_num⟩
  let halfPow : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hf_iter : ∀ k : ℕ, (f^[k] x₀).1 = halfPow k := by
    intro k
    induction k with
    | zero => simp [x₀, halfPow]
    | succ k ih =>
      rw [Function.iterate_succ_apply', show halfPow (k + 1) = halfPow k / 2 by
        simp [halfPow, pow_succ]; ring]
      dsimp [f]
      rw [ih]
  let seq : ℕ → I → I := fun n x ↦
    if x.1 = halfPow (n + 1) then x₀ else f x
  have hconv : IsFinitelyConvergent seq f := by
    intro x
    rcases le_or_gt x.1 0 with hx0 | hxpos
    · refine ⟨0, fun n _ ↦ ?_⟩
      have hpos : 0 < halfPow (n + 1) := by positivity
      dsimp only [seq]
      split_ifs with heq
      · exact absurd heq (hx0.trans_lt hpos).ne
      · rfl
    · have htend : Tendsto halfPow atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hxpos)).exists_forall_of_atTop
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt : halfPow (n + 1) < x.1 := hN (n + 1) (by omega)
      dsimp only [seq]
      split_ifs with heq
      · exact absurd heq hlt.ne'
      · rfl
  have hprefix : ∀ n m : ℕ, m ≤ n + 1 → (seq n)^[m] x₀ = f^[m] x₀ := by
    intro n m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      have hlt : halfPow (n + 1) < halfPow m :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hne : (f^[m] x₀).1 ≠ halfPow (n + 1) := by rw [hf_iter]; exact hlt.ne'
      dsimp only [seq]
      split_ifs with heq
      · exact absurd heq hne
      · rfl
  have hx₀_hit : ∀ n : ℕ, (seq n)^[n + 2] x₀ = x₀ := by
    intro n
    rw [Function.iterate_succ_apply', hprefix n (n + 1) le_rfl]
    dsimp only [seq]
    split_ifs with heq
    · rfl
    · exact absurd (hf_iter (n + 1)) heq
  have hx₀_mem : x₀ ∈ asymptoticOrbit seq x₀ := by
    rw [mem_asymptoticOrbit_iff_exists]
    exact ⟨0, fun n _ ↦ ⟨n + 2, by omega, hx₀_hit n⟩⟩
  refine ⟨seq, f, x₀, x₀, Continuous.subtype_mk (continuous_subtype_val.div_const 2) _,
    hconv, ?_, hx₀_mem, ?_⟩
  · rintro ⟨k, hk, hkeq⟩
    have hval := congrArg Subtype.val hkeq
    rw [hf_iter] at hval
    have hlt : halfPow k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact hlt.ne hval
  · rintro z ⟨k, hk, rfl⟩
    have hz_mem : f^[k] x₀ ∈ asymptoticOrbit seq x₀ :=
      mapOrbit_subset_asymptoticOrbit hconv x₀ (iterate_mem_mapOrbit hk)
    refine ⟨hz_mem, hx₀_mem, k, fun n hn ↦ ?_⟩
    refine ⟨⟨k, hk, hprefix n k (by omega)⟩, ⟨n + 2, by omega, hx₀_hit n⟩, k, hk,
      hprefix n k (by omega), fun j hj1 hjle hjeq ↦ ?_⟩
    rw [hprefix n j (by omega)] at hjeq
    have hval := congrArg Subtype.val hjeq
    rw [hf_iter] at hval
    have hlt : halfPow j < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact hlt.ne hval

end Witnesses

end Dynamics
