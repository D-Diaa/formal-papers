module

public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# n-Valued Dynamics and Growth Functions

This file develops the theory of `n`-valued dynamical systems `T : X → Sym X n` on an arbitrary
state space `X` (not necessarily an `n`-valued group), their `k`-step iterates `T.iter`, finite
and marked growth functions `T.growth` and `T.markedGrowth`, polynomial and exponential growth
regimes with separation (`HasExponentialGrowth → ¬ HasPolynomialGrowth`), the canonical bridge
from an `n`-valued group `X` via left and right multiplication dynamics (`leftMulDynamics`,
`leftMulGrowth`), isomorphism invariance of growth, and concrete polynomial and exponential
witnesses.

## Main definitions

* `PaperLib.Group.NValuedDynamics`: bundled `n`-valued transition map `X → Sym X n` with
  `FunLike` instance.
* `PaperLib.Group.NValuedDynamics.iter`: the `k`-fold iterate `T.iter x k : Sym X (n ^ k)`.
* `PaperLib.Group.NValuedDynamics.growthFinset`, `PaperLib.Group.NValuedDynamics.growth`,
  `PaperLib.Group.NValuedDynamics.markedGrowthFinset`,
  `PaperLib.Group.NValuedDynamics.markedGrowth`: reachable `k`-ball finsets and growth functions
  `ξ_x(k) = |⋃_{i=0}^k T^i(x)|`.
* `PaperLib.Group.NValuedDynamics.HasPolynomialGrowth`,
  `PaperLib.Group.NValuedDynamics.HasExponentialGrowth`: polynomial and exponential growth
  predicates.
* `PaperLib.Group.NValuedGroup.leftMulDynamics`, `PaperLib.Group.NValuedGroup.rightMulDynamics`,
  `PaperLib.Group.NValuedGroup.leftMulGrowthFinset`, `PaperLib.Group.NValuedGroup.leftMulGrowth`:
  group multiplication dynamics and associated growth functions.
* `PaperLib.Group.NValuedDynamics.binaryTreeDynamics`: canonical `2`-valued binary-tree dynamics
  on `ℕ` exhibiting exponential growth.

## Main results

* `PaperLib.Group.NValuedDynamics.bind_iter_add`, `PaperLib.Group.NValuedDynamics.mem_iter_add`,
  and `PaperLib.Group.NValuedDynamics.map_iter_of_semiconj`: Chapman–Kolmogorov additivity and
  semiconjugacy invariance of iterates.
* `PaperLib.Group.NValuedDynamics.growth_mono`, `PaperLib.Group.NValuedDynamics.growth_le_geom`,
  `PaperLib.Group.NValuedDynamics.growth_map_le_of_semiconj`,
  `PaperLib.Group.NValuedDynamics.markedGrowth_le_growth_add_one`, and
  `PaperLib.Group.NValuedDynamics.growth_le_markedGrowth_add_one`: monotonicity, geometric upper
  bounds, semiconjugacy monotonicity, and marked-point comparison.
* `PaperLib.Group.NValuedDynamics.HasExponentialGrowth.not_hasPolynomialGrowth`: separation
  between exponential and polynomial growth regimes.
* `PaperLib.Group.NValuedGroup.leftMulDynamics_iter_one`,
  `PaperLib.Group.NValuedGroup.leftMulGrowth_map_le`, and
  `PaperLib.Group.NValuedGroupEquiv.growth_congr`: group-dynamics power identity, homomorphism
  monotonicity, and isomorphism invariance.
* `PaperLib.Group.NValuedGroup.natTwoValued_leftMulGrowth`,
  `PaperLib.Group.NValuedGroup.boolTwoValued_leftMulGrowth`, and
  `PaperLib.Group.NValuedDynamics.binaryTreeDynamics_hasExponentialGrowth`: exact polynomial and
  exponential growth benchmarks.

## References

* V. M. Buchstaber and S. P. Novikov, *Formal groups, power systems and Adams operators*,
  Mat. Sb. (N.S.) **84 (126)** (1971), 81–118; English transl. Math. USSR-Sb. **13** (1971),
  80–116, DOI `10.1070/sm1971v013n01abeh001030`.
* V. M. Buchstaber, *n-valued groups: theory and applications*, Moscow Math. J. **6** (2006),
  57–84, DOI `10.17323/1609-4514-2006-6-1-57-84`.
* V. M. Buchstaber and A. P. Veselov, *Conway topograph, PGL₂(ℤ)-dynamics and two-valued
  groups*, Russian Math. Surveys (2019), DOI `10.1070/rm9886`.
-/

public section

open scoped PaperLib.Sym

namespace PaperLib.Group

section DynamicsCore

/-- An `n`-valued dynamics on a state space `X` is a map `X → Sym X n`. -/
structure NValuedDynamics (X : Type*) (n : ℕ) where
  /-- The single-step `n`-valued transition map. -/
  step : X → Sym X n

namespace NValuedDynamics

/-- `FunLike` instance for `NValuedDynamics`. -/
instance instFunLike {X : Type*} {n : ℕ} : FunLike (NValuedDynamics X n) X (Sym X n) where
  coe := NValuedDynamics.step
  coe_injective T₁ T₂ h := by
    cases T₁
    cases T₂
    congr

variable {X Y : Type*} {n : ℕ}

/-- Extensionality for `NValuedDynamics`. -/
@[ext]
theorem ext {T₁ T₂ : NValuedDynamics X n} (h : ∀ x : X, T₁ x = T₂ x) : T₁ = T₂ :=
  DFunLike.ext T₁ T₂ h

/-- Coercing `NValuedDynamics.mk` applies its underlying function. -/
@[simp]
theorem coe_mk (f : X → Sym X n) : ⇑(NValuedDynamics.mk f) = f :=
  rfl

/-- Underlying `step` field equals function coercion. -/
@[simp]
theorem step_eq_coe (T : NValuedDynamics X n) : T.step = ⇑T :=
  rfl

/-- The identity `1`-valued dynamics sending every state `x` to `[x]`. -/
def id (X : Type*) : NValuedDynamics X 1 where
  step := Sym.oneEquiv

/-- Evaluation of `NValuedDynamics.id`. -/
@[simp]
theorem id_apply (x : X) : id X x = Sym.oneEquiv x := by
  rfl

/-- The `k`-th iterate `T^k(x) ∈ Sym X (n ^ k)` of an `n`-valued dynamics `T` at `x`.
At `k = 0`, it is the singleton `[x]`; at `k + 1`, `T` is applied to each state in `T^k(x)`. -/
def iter (T : NValuedDynamics X n) (x : X) : (k : ℕ) → Sym X (n ^ k)
  | 0 => Sym.cast (Nat.pow_zero n).symm (Sym.oneEquiv x)
  | k + 1 => Sym.cast (Nat.pow_succ n k).symm (PaperLib.Sym.bind (T.iter x k) T)

/-- Base case `k = 0` for `NValuedDynamics.iter`. -/
theorem iter_zero (T : NValuedDynamics X n) (x : X) :
    T.iter x 0 = Sym.cast (Nat.pow_zero n).symm (Sym.oneEquiv x) := by
  rfl

/-- Inductive step `k + 1` for `NValuedDynamics.iter`. -/
theorem iter_succ (T : NValuedDynamics X n) (x : X) (k : ℕ) :
    T.iter x (k + 1) = Sym.cast (Nat.pow_succ n k).symm (PaperLib.Sym.bind (T.iter x k) T) := by
  rfl

/-- Membership in `T.iter x 0` characterizes equality with `x`. -/
@[simp]
theorem mem_iter_zero {T : NValuedDynamics X n} {x y : X} :
    y ∈ T.iter x 0 ↔ y = x := by
  rw [iter_zero, Sym.mem_cast, ← Sym.mem_coe, Sym.oneEquiv_apply]
  simp

/-- The first iterate `T.iter x 1` agrees with `T x` up to `Nat.pow_one`. -/
theorem iter_one (T : NValuedDynamics X n) (x : X) :
    T.iter x 1 = Sym.cast (Nat.pow_one n).symm (T x) := by
  apply Sym.ext
  rw [iter_succ, iter_zero, Sym.coe_cast, Sym.coe_cast, PaperLib.Sym.coe_bind, Sym.coe_cast,
    Sym.oneEquiv_apply]
  simp

/-- Membership in `T.iter x 1` agrees with membership in `T x`. -/
@[simp]
theorem mem_iter_one {T : NValuedDynamics X n} {x y : X} :
    y ∈ T.iter x 1 ↔ y ∈ T x := by
  rw [iter_one, Sym.mem_cast]

/-- Membership in `T.iter x (k + 1)` holds iff `y ∈ T z` for some `z ∈ T.iter x k`. -/
theorem mem_iter_succ {T : NValuedDynamics X n} {x y : X} {k : ℕ} :
    y ∈ T.iter x (k + 1) ↔ ∃ z ∈ T.iter x k, y ∈ T z := by
  simp [iter_succ]

/-- Chapman–Kolmogorov identity for `NValuedDynamics.iter` in `Sym X (n ^ j * n ^ k)`. -/
theorem bind_iter_add (T : NValuedDynamics X n) (x : X) (j k : ℕ) :
    PaperLib.Sym.bind (T.iter x j) (fun y ↦ T.iter y k) =
      Sym.cast (Nat.pow_add n j k) (T.iter x (j + k)) := by
  induction k with
  | zero =>
    apply Sym.ext
    simp only [iter_zero, PaperLib.Sym.coe_bind, Sym.coe_cast, Sym.oneEquiv_apply, Nat.add_zero]
    exact (Multiset.bind_singleton ((T.iter x j : Sym X (n ^ j)) : Multiset X)
      (fun a ↦ a)).trans (Multiset.map_id _)
  | succ k ih =>
    have ih_coe := congrArg Sym.toMultiset ih
    apply Sym.ext
    simp only [iter_succ, PaperLib.Sym.coe_bind, Sym.coe_cast] at ih_coe ⊢
    rw [← Multiset.bind_assoc, ih_coe, ← Nat.add_assoc]
    rw [iter_succ, Sym.coe_cast, PaperLib.Sym.coe_bind]

/-- Additive membership characterization for iterates of an `n`-valued dynamics. -/
theorem mem_iter_add {T : NValuedDynamics X n} {x z : X} {j k : ℕ} :
    z ∈ T.iter x (j + k) ↔ ∃ y ∈ T.iter x j, z ∈ T.iter y k := by
  have hmem := congrArg (fun s : Sym X (n ^ j * n ^ k) ↦ z ∈ s) (bind_iter_add T x j k)
  simp only [Sym.mem_cast, PaperLib.Sym.mem_bind] at hmem
  exact hmem.symm.to_iff

/-- Membership in `T.iter x (k + 1)` decomposed at the initial step `T x`. -/
theorem mem_iter_succ_start {T : NValuedDynamics X n} {x y : X} {k : ℕ} :
    y ∈ T.iter x (k + 1) ↔ ∃ z ∈ T x, y ∈ T.iter z k := by
  rw [Nat.add_comm k 1, mem_iter_add]
  simp only [mem_iter_one]

/-- Semiconjugate maps commute with taking `k`-th iterates. -/
theorem map_iter_of_semiconj (f : X → Y) (T₁ : NValuedDynamics X n) (T₂ : NValuedDynamics Y n)
    (hsem : ∀ x : X, T₂ (f x) = (T₁ x).map f) (x : X) (k : ℕ) :
    (T₁.iter x k).map f = T₂.iter (f x) k := by
  induction k with
  | zero =>
    apply Sym.ext
    rw [iter_zero, iter_zero, PaperLib.Sym.map_cast, Sym.coe_cast, Sym.coe_cast, Sym.coe_map,
      Sym.oneEquiv_apply, Sym.oneEquiv_apply, Sym.coe_mk, Sym.coe_mk, Multiset.map_singleton]
  | succ k ih =>
    have ih_coe := congrArg Sym.toMultiset ih
    apply Sym.ext
    simp only [iter_succ, PaperLib.Sym.map_cast, Sym.coe_cast, Sym.coe_map,
      PaperLib.Sym.coe_bind] at ih_coe ⊢
    rw [Multiset.map_bind]
    have hmap : ((T₁.iter x k : Multiset X).bind fun z ↦
        Multiset.map f (T₁ z : Multiset X)) =
        ((T₁.iter x k : Multiset X).bind fun z ↦ (T₂ (f z) : Multiset Y)) :=
      Multiset.bind_congr fun z _ ↦ (congrArg Sym.toMultiset (hsem z)).symm
    rw [hmap, ← Multiset.bind_map (↑(T₁.iter x k)) (fun a ↦ (T₂ a : Multiset Y)) f, ih_coe]

/-- Forward image membership under a semiconjugacy of `n`-valued dynamics. -/
theorem mem_iter_map_of_semiconj (f : X → Y) (T₁ : NValuedDynamics X n)
    (T₂ : NValuedDynamics Y n) (hsem : ∀ x : X, T₂ (f x) = (T₁ x).map f)
    {x a : X} {k : ℕ} (ha : a ∈ T₁.iter x k) : f a ∈ T₂.iter (f x) k := by
  rw [← map_iter_of_semiconj f T₁ T₂ hsem]
  exact Sym.mem_map.2 ⟨a, ha, rfl⟩

end NValuedDynamics

end DynamicsCore

section GrowthFunctions

namespace NValuedDynamics

variable {X Y : Type*} {n : ℕ}

/-- The finite set of states reachable from `x` in at most `k` steps of `T`. -/
noncomputable def growthFinset (T : NValuedDynamics X n) (x : X) (k : ℕ) : Finset X := by
  classical
  exact (Finset.range (k + 1)).biUnion fun i ↦ (T.iter x i : Multiset X).toFinset

/-- Membership in `T.growthFinset x k`. -/
@[simp]
theorem mem_growthFinset {T : NValuedDynamics X n} {x y : X} {k : ℕ} :
    y ∈ T.growthFinset x k ↔ ∃ i ≤ k, y ∈ T.iter x i := by
  classical
  simp [growthFinset]

/-- The growth function `ξ_x(k)` of an `n`-valued dynamics `T` at `x`: the number of distinct
states in `⋃_{i=0}^k T^i(x)`. -/
noncomputable def growth (T : NValuedDynamics X n) (x : X) (k : ℕ) : ℕ :=
  (T.growthFinset x k).card

/-- `T.growth x k` equals `Set.ncard` of the reachable state set `{y | ∃ i ≤ k, y ∈ T.iter x i}`. -/
theorem growth_eq_ncard (T : NValuedDynamics X n) (x : X) (k : ℕ) :
    T.growth x k = {y : X | ∃ i ≤ k, y ∈ T.iter x i}.ncard := by
  have hset : (T.growthFinset x k : Set X) = {y : X | ∃ i ≤ k, y ∈ T.iter x i} := by
    ext y
    simp
  rw [← hset, Set.ncard_coe_finset]
  rfl

/-- At `k = 0`, `T.growthFinset x 0` is `{x}`. -/
@[simp]
theorem growthFinset_zero (T : NValuedDynamics X n) (x : X) :
    T.growthFinset x 0 = {x} := by
  ext y
  simp only [mem_growthFinset, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi, hyi⟩ ↦ mem_iter_zero.1 (Nat.le_zero.1 hi ▸ hyi),
    fun hy ↦ ⟨0, le_rfl, mem_iter_zero.2 hy⟩⟩

/-- At `k = 0`, the growth function evaluates to `1`. -/
@[simp]
theorem growth_zero (T : NValuedDynamics X n) (x : X) :
    T.growth x 0 = 1 := by
  simp [growth]

/-- The starting state `x` always belongs to `T.growthFinset x k`. -/
theorem self_mem_growthFinset (T : NValuedDynamics X n) (x : X) (k : ℕ) :
    x ∈ T.growthFinset x k :=
  mem_growthFinset.2 ⟨0, Nat.zero_le k, mem_iter_zero.2 rfl⟩

/-- The growth function is always at least `1`. -/
theorem one_le_growth (T : NValuedDynamics X n) (x : X) (k : ℕ) :
    1 ≤ T.growth x k :=
  Finset.card_pos.2 ⟨x, T.self_mem_growthFinset x k⟩

/-- Monotonicity of `T.growthFinset x` with respect to `k`. -/
theorem growthFinset_mono (T : NValuedDynamics X n) (x : X) :
    Monotone (T.growthFinset x) := by
  intro j k hjk y hy
  obtain ⟨i, hij, hyi⟩ := mem_growthFinset.1 hy
  exact mem_growthFinset.2 ⟨i, hij.trans hjk, hyi⟩

/-- Monotonicity of the growth function `T.growth x`. -/
theorem growth_mono (T : NValuedDynamics X n) (x : X) :
    Monotone (T.growth x) :=
  fun _ _ hjk ↦ Finset.card_le_card (T.growthFinset_mono x hjk)

/-- Trivial geometric upper bound: `T.growth x k ≤ ∑ i ∈ range (k + 1), n ^ i`. -/
theorem growth_le_geom (T : NValuedDynamics X n) (x : X) (k : ℕ) :
    T.growth x k ≤ ∑ i ∈ Finset.range (k + 1), n ^ i := by
  classical
  unfold growth growthFinset
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact (Multiset.toFinset_card_le _).trans_eq (Sym.card_coe (s := T.iter x i))

/-- Every `1`-valued dynamical system has at most linear growth `T.growth x k ≤ k + 1`. -/
theorem growth_le_succ_of_one (T : NValuedDynamics X 1) (x : X) (k : ℕ) :
    T.growth x k ≤ k + 1 := by
  simpa using T.growth_le_geom x k

/-- In any finite state space, `T.growth x k` is bounded above by `Fintype.card X`. -/
theorem growth_le_card_of_fintype [Fintype X] (T : NValuedDynamics X n) (x : X) (k : ℕ) :
    T.growth x k ≤ Fintype.card X :=
  Finset.card_le_univ _

/-- Image of `growthFinset` under a semiconjugacy `f` equals `growthFinset` in the target. -/
theorem growthFinset_map_of_semiconj (f : X → Y) (T₁ : NValuedDynamics X n)
    (T₂ : NValuedDynamics Y n) (hsem : ∀ x : X, T₂ (f x) = (T₁ x).map f)
    (x : X) (k : ℕ) [DecidableEq Y] :
    T₂.growthFinset (f x) k = (T₁.growthFinset x k).image f := by
  ext y
  simp only [mem_growthFinset, Finset.mem_image]
  constructor
  · rintro ⟨i, hik, hy⟩
    rw [← map_iter_of_semiconj f T₁ T₂ hsem] at hy
    obtain ⟨a, ha, rfl⟩ := Sym.mem_map.1 hy
    exact ⟨a, ⟨i, hik, ha⟩, rfl⟩
  · rintro ⟨a, ⟨i, hik, ha⟩, rfl⟩
    exact ⟨i, hik, mem_iter_map_of_semiconj f T₁ T₂ hsem ha⟩

/-- A semiconjugacy cannot increase the growth function. -/
theorem growth_map_le_of_semiconj (f : X → Y) (T₁ : NValuedDynamics X n)
    (T₂ : NValuedDynamics Y n) (hsem : ∀ x : X, T₂ (f x) = (T₁ x).map f)
    (x : X) (k : ℕ) :
    T₂.growth (f x) k ≤ T₁.growth x k := by
  classical
  rw [growth, growthFinset_map_of_semiconj f T₁ T₂ hsem]
  exact Finset.card_image_le

/-- An injective semiconjugacy (in particular, a conjugacy) preserves the growth function. -/
theorem growth_map_of_semiconj_injective (f : X → Y) (hf : Function.Injective f)
    (T₁ : NValuedDynamics X n) (T₂ : NValuedDynamics Y n)
    (hsem : ∀ x : X, T₂ (f x) = (T₁ x).map f) (x : X) (k : ℕ) :
    T₂.growth (f x) k = T₁.growth x k := by
  classical
  rw [growth, growthFinset_map_of_semiconj f T₁ T₂ hsem]
  exact Finset.card_image_of_injective _ hf

/-- Marked-point variant `{base} ∪ T(x) ∪ T^2(x) ∪ ... ∪ T^k(x)` of the `k`-step reachable set. -/
noncomputable def markedGrowthFinset (T : NValuedDynamics X n) (base x : X) (k : ℕ) :
    Finset X := by
  classical
  exact insert base ((Finset.Icc 1 k).biUnion fun i ↦ (T.iter x i : Multiset X).toFinset)

/-- Membership in `T.markedGrowthFinset base x k`. -/
@[simp]
theorem mem_markedGrowthFinset {T : NValuedDynamics X n} {base x y : X} {k : ℕ} :
    y ∈ T.markedGrowthFinset base x k ↔
      y = base ∨ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ y ∈ T.iter x i := by
  classical
  simp [markedGrowthFinset, Finset.mem_Icc, and_assoc]

/-- Marked growth function `k ↦ |{base} ∪ T(x) ∪ ... ∪ T^k(x)|`. -/
noncomputable def markedGrowth (T : NValuedDynamics X n) (base x : X) (k : ℕ) : ℕ :=
  (T.markedGrowthFinset base x k).card

/-- When the marked point equals the starting point `x`, `markedGrowthFinset` coincides with
`growthFinset`. -/
@[simp]
theorem markedGrowthFinset_self (T : NValuedDynamics X n) (x : X) (k : ℕ) :
    T.markedGrowthFinset x x k = T.growthFinset x k := by
  ext y
  simp only [mem_markedGrowthFinset, mem_growthFinset]
  constructor
  · rintro (rfl | ⟨i, -, hik, hyi⟩)
    · exact ⟨0, Nat.zero_le k, mem_iter_zero.2 rfl⟩
    · exact ⟨i, hik, hyi⟩
  · rintro ⟨i, hik, hyi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact Or.inl (mem_iter_zero.1 hyi)
    · exact Or.inr ⟨i, hipos, hik, hyi⟩

/-- When the marked point equals the starting point `x`, `markedGrowth` equals `growth`. -/
@[simp]
theorem markedGrowth_self (T : NValuedDynamics X n) (x : X) (k : ℕ) :
    T.markedGrowth x x k = T.growth x k := by
  simp [markedGrowth, growth]

/-- At `k = 0`, `T.markedGrowth base x 0 = 1`. -/
@[simp]
theorem markedGrowth_zero (T : NValuedDynamics X n) (base x : X) :
    T.markedGrowth base x 0 = 1 := by
  classical
  have h0 : T.markedGrowthFinset base x 0 = {base} := by
    ext y
    simp
  rw [markedGrowth, h0, Finset.card_singleton]

/-- Monotonicity of `T.markedGrowth base x`. -/
theorem markedGrowth_mono (T : NValuedDynamics X n) (base x : X) :
    Monotone (T.markedGrowth base x) := by
  intro j k hjk
  refine Finset.card_le_card fun y hy ↦ ?_
  rw [mem_markedGrowthFinset] at hy ⊢
  rcases hy with rfl | ⟨i, hi1, hij, hyi⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, hi1, hij.trans hjk, hyi⟩

/-- Switching the basepoint in `markedGrowth` adds at most `1` relative to `growth`. -/
theorem markedGrowth_le_growth_add_one (T : NValuedDynamics X n) (base x : X) (k : ℕ) :
    T.markedGrowth base x k ≤ T.growth x k + 1 := by
  classical
  have hsub : T.markedGrowthFinset base x k ⊆ insert base (T.growthFinset x k) := by
    intro y hy
    rw [mem_markedGrowthFinset] at hy
    rcases hy with rfl | ⟨i, -, hik, hyi⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_growthFinset.2 ⟨i, hik, hyi⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Conversely, `growth` exceeds `markedGrowth` by at most `1`. -/
theorem growth_le_markedGrowth_add_one (T : NValuedDynamics X n) (base x : X) (k : ℕ) :
    T.growth x k ≤ T.markedGrowth base x k + 1 := by
  classical
  have hsub : T.growthFinset x k ⊆ insert x (T.markedGrowthFinset base x k) := by
    intro y hy
    obtain ⟨i, hik, hyi⟩ := mem_growthFinset.1 hy
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [mem_iter_zero.1 hyi]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_markedGrowthFinset.2 (Or.inr ⟨i, hipos, hik, hyi⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

end NValuedDynamics

end GrowthFunctions

section GrowthRegimes

namespace NValuedDynamics

/-- A sequence `f : ℕ → ℕ` has polynomial growth if it is bounded above by `C * (k + 1) ^ d` for
some constants `C d : ℕ` across all `k : ℕ`. -/
def HasPolynomialGrowth (f : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ k : ℕ, f k ≤ C * (k + 1) ^ d

/-- Definitional unfolding of `HasPolynomialGrowth`. -/
theorem hasPolynomialGrowth_def (f : ℕ → ℕ) :
    HasPolynomialGrowth f = ∃ C d : ℕ, ∀ k : ℕ, f k ≤ C * (k + 1) ^ d := by
  rfl

/-- Characterization of `HasPolynomialGrowth`. -/
theorem hasPolynomialGrowth_iff (f : ℕ → ℕ) :
    HasPolynomialGrowth f ↔ ∃ C d : ℕ, ∀ k : ℕ, f k ≤ C * (k + 1) ^ d := by
  rfl

/-- Equivalence between `HasPolynomialGrowth` and polynomial bounds `f k ≤ C * (k + 1) ^ d`
with positive real constant `C : ℝ`. -/
theorem hasPolynomialGrowth_iff_real (f : ℕ → ℕ) :
    HasPolynomialGrowth f ↔
      ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ k : ℕ, (f k : ℝ) ≤ C * ((k : ℝ) + 1) ^ d := by
  constructor
  · rintro ⟨C, d, h⟩
    refine ⟨max (C : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), d, fun k ↦ ?_⟩
    have hnat : (f k : ℝ) ≤ (C : ℝ) * ((k : ℝ) + 1) ^ d := by exact_mod_cast h k
    have hpow : 0 ≤ ((k : ℝ) + 1) ^ d := pow_nonneg (by positivity) d
    exact hnat.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  · rintro ⟨C, _, d, h⟩
    obtain ⟨M, hCM⟩ := exists_nat_ge C
    refine ⟨M, d, fun k ↦ ?_⟩
    have hreal : (f k : ℝ) ≤ ((M * (k + 1) ^ d : ℕ) : ℝ) := by
      calc (f k : ℝ) ≤ C * ((k : ℝ) + 1) ^ d := h k
        _ ≤ (M : ℝ) * ((k : ℝ) + 1) ^ d :=
          mul_le_mul_of_nonneg_right hCM (pow_nonneg (by positivity) d)
        _ = ((M * (k + 1) ^ d : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hreal

/-- Equivalence between `HasPolynomialGrowth` and polynomial bounds `f k ≤ C * k ^ d` for
`k ≥ 1`. -/
theorem hasPolynomialGrowth_iff_one_le (f : ℕ → ℕ) :
    HasPolynomialGrowth f ↔ ∃ C d : ℕ, ∀ k : ℕ, 1 ≤ k → f k ≤ C * k ^ d := by
  constructor
  · rintro ⟨C, d, h⟩
    refine ⟨C * 2 ^ d, d, fun k hk ↦ ?_⟩
    calc f k ≤ C * (k + 1) ^ d := h k
      _ ≤ C * (2 * k) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
      _ = C * 2 ^ d * k ^ d := by rw [mul_pow, ← mul_assoc]
  · rintro ⟨C, d, h⟩
    refine ⟨max C (f 0), d, fun k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · calc f k ≤ C * k ^ d := h k hk
        _ ≤ max C (f 0) * (k + 1) ^ d :=
          Nat.mul_le_mul (le_max_left C (f 0)) (Nat.pow_le_pow_left (Nat.le_succ k) d)

/-- Pointwise domination preserves polynomial growth. -/
theorem hasPolynomialGrowth_of_le {f g : ℕ → ℕ} (hfg : ∀ k : ℕ, f k ≤ g k)
    (hg : HasPolynomialGrowth g) : HasPolynomialGrowth f := by
  obtain ⟨C, d, h⟩ := hg
  exact ⟨C, d, fun k ↦ (hfg k).trans (h k)⟩

/-- Any bounded sequence has polynomial growth. -/
theorem hasPolynomialGrowth_of_bounded {f : ℕ → ℕ} (h : ∃ B : ℕ, ∀ k : ℕ, f k ≤ B) :
    HasPolynomialGrowth f := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, 0, fun k ↦ by simpa using hB k⟩

/-- Constant sequences have polynomial growth. -/
theorem hasPolynomialGrowth_const (c : ℕ) : HasPolynomialGrowth (fun _ : ℕ ↦ c) :=
  hasPolynomialGrowth_of_bounded ⟨c, fun _ ↦ le_rfl⟩

/-- Linear growth `k ↦ k + 1` is polynomial. -/
theorem hasPolynomialGrowth_linear : HasPolynomialGrowth (fun k : ℕ ↦ k + 1) :=
  ⟨1, 1, fun k ↦ by simp⟩

/-- Power sequences `k ↦ (k + 1) ^ d` have polynomial growth. -/
theorem hasPolynomialGrowth_add_one_pow (d : ℕ) :
    HasPolynomialGrowth (fun k : ℕ ↦ (k + 1) ^ d) :=
  ⟨1, d, fun k ↦ by simp⟩

/-- A sequence `f : ℕ → ℕ` has exponential growth if there exist a base `b : ℝ` with `1 < b`,
a positive constant `c : ℝ`, and `N : ℕ` such that `c * b ^ k ≤ f k` for all `k ≥ N`. -/
def HasExponentialGrowth (f : ℕ → ℕ) : Prop :=
  ∃ b : ℝ, 1 < b ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → c * b ^ k ≤ (f k : ℝ)

/-- Definitional unfolding of `HasExponentialGrowth`. -/
theorem hasExponentialGrowth_def (f : ℕ → ℕ) :
    HasExponentialGrowth f =
      ∃ b : ℝ, 1 < b ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → c * b ^ k ≤ (f k : ℝ) := by
  rfl

/-- Characterization of `HasExponentialGrowth`. -/
theorem hasExponentialGrowth_iff (f : ℕ → ℕ) :
    HasExponentialGrowth f ↔
      ∃ b : ℝ, 1 < b ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → c * b ^ k ≤ (f k : ℝ) := by
  rfl

/-- Natural-number exponential lower bounds with base `b ≥ 2` imply `HasExponentialGrowth`. -/
theorem hasExponentialGrowth_of_nat_base {f : ℕ → ℕ} {b : ℕ} (hb : 2 ≤ b) (c N : ℕ)
    (hc : 0 < c) (h : ∀ k : ℕ, N ≤ k → c * b ^ k ≤ f k) :
    HasExponentialGrowth f := by
  refine ⟨(b : ℝ), by exact_mod_cast (by omega : 1 < b), (c : ℝ), by exact_mod_cast hc, N,
    fun k hk ↦ ?_⟩
  exact_mod_cast h k hk

/-- Monotonicity of `HasExponentialGrowth` under eventual dominance. -/
theorem hasExponentialGrowth_of_le {f g : ℕ → ℕ} (hfg : ∃ N₀ : ℕ, ∀ k : ℕ, N₀ ≤ k → f k ≤ g k)
    (hf : HasExponentialGrowth f) : HasExponentialGrowth g := by
  obtain ⟨N₀, hle⟩ := hfg
  obtain ⟨b, hb, c, hc, N₁, hExp⟩ := hf
  refine ⟨b, hb, c, hc, max N₀ N₁, fun k hk ↦ ?_⟩
  have h1 : c * b ^ k ≤ (f k : ℝ) := hExp k ((le_max_right N₀ N₁).trans hk)
  have h2 : (f k : ℝ) ≤ (g k : ℝ) := by exact_mod_cast hle k ((le_max_left N₀ N₁).trans hk)
  exact h1.trans h2

/-- The canonical exponential sequence `k ↦ 2 ^ k` has exponential growth. -/
theorem hasExponentialGrowth_two_pow : HasExponentialGrowth (fun k : ℕ ↦ 2 ^ k) :=
  hasExponentialGrowth_of_nat_base (b := 2) le_rfl 1 0 Nat.one_pos fun k _ ↦ by simp

/-- Helper Bernoulli inequality `1 + k * x ≤ (1 + x) ^ k` for nonnegative `x : ℝ`. -/
private theorem one_add_mul_le_pow_real {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    1 + (k : ℝ) * x ≤ (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1x : 0 ≤ 1 + x := by linarith
    have hk : 0 ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    calc 1 + ((k : ℝ) + 1) * x ≤ 1 + ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 :=
        le_add_of_nonneg_right hk
      _ = (1 + (k : ℝ) * x) * (1 + x) := by ring
      _ ≤ (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih h1x

/-- Exponential growth strictly precludes polynomial growth. -/
theorem HasExponentialGrowth.not_hasPolynomialGrowth {f : ℕ → ℕ}
    (hf : HasExponentialGrowth f) : ¬ HasPolynomialGrowth f := by
  intro hp
  obtain ⟨b, hb, c, hc, N, hExp⟩ := hf
  obtain ⟨C, d, hPoly⟩ := hp
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  obtain ⟨m, hm⟩ := Archimedean.arch (1 : ℝ) hb1
  let m' : ℕ := max m 1
  have hm'_pos : 1 ≤ m' := le_max_right m 1
  have hm'b : (2 : ℝ) ≤ b ^ m' := by
    have h1 : (1 : ℝ) ≤ (m' : ℝ) * (b - 1) := by
      have hm_le : (m : ℝ) ≤ (m' : ℝ) := by exact_mod_cast le_max_left m 1
      have hm_real : (1 : ℝ) ≤ (m : ℝ) * (b - 1) := by simpa [nsmul_eq_mul] using hm
      exact hm_real.trans (mul_le_mul_of_nonneg_right hm_le hb1.le)
    have hbern := one_add_mul_le_pow_real hb1.le m'
    have h1b : 1 + (b - 1) = b := by ring
    rw [h1b] at hbern
    linarith
  let K : ℕ := C * (m' + 1) ^ d
  obtain ⟨M, hM⟩ := Archimedean.arch (K : ℝ) hc
  let M' : ℕ := M + 1
  have hKM' : (K : ℝ) < (M' : ℝ) * c := by
    have hM_real : (K : ℝ) ≤ (M : ℝ) * c := by simpa [nsmul_eq_mul] using hM
    have hM_lt : (M : ℝ) * c < (M' : ℝ) * c := by
      rw [Nat.cast_succ]
      linarith
    exact hM_real.trans_lt hM_lt
  let u : ℕ := M' * (2 * (d + 1)) ^ d + N + 1
  have hu_pos : 1 ≤ u := by omega
  let t : ℕ := (d + 1) * u
  let k : ℕ := m' * t
  have hNk : N ≤ k := by
    have hNu : N ≤ u := by omega
    have hut : u ≤ t := Nat.le_mul_of_pos_left u (Nat.succ_pos d)
    have htk : t ≤ k := Nat.le_mul_of_pos_left t hm'_pos
    exact hNu.trans (hut.trans htk)
  have ht_le : t + 1 ≤ 2 * (d + 1) * u := by
    have h1u : 1 ≤ (d + 1) * u := Nat.mul_pos (Nat.succ_pos d) hu_pos
    calc t + 1 = (d + 1) * u + 1 := rfl
      _ ≤ (d + 1) * u + (d + 1) * u := Nat.add_le_add_left h1u _
      _ = 2 * (d + 1) * u := by ring
  have hpoly_nat : f k ≤ K * (2 * (d + 1)) ^ d * u ^ d := by
    have hmt : m' * t + 1 ≤ (m' + 1) * (t + 1) := by nlinarith
    calc f k ≤ C * (m' * t + 1) ^ d := hPoly k
      _ ≤ C * ((m' + 1) * (t + 1)) ^ d :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hmt d)
      _ = K * (t + 1) ^ d := by dsimp only [K]; rw [mul_pow, ← mul_assoc]
      _ ≤ K * (2 * (d + 1) * u) ^ d :=
        Nat.mul_le_mul_left K (Nat.pow_le_pow_left ht_le d)
      _ = K * (2 * (d + 1)) ^ d * u ^ d := by rw [mul_pow, ← mul_assoc]
  have hpoly_real : (f k : ℝ) < c * (u : ℝ) ^ (d + 1) := by
    have hcast : (f k : ℝ) ≤ (K : ℝ) * ((2 * (d + 1) : ℕ) : ℝ) ^ d * (u : ℝ) ^ d := by
      exact_mod_cast hpoly_nat
    have : (0 : ℝ) < (u : ℝ) ^ d := pow_pos (by exact_mod_cast hu_pos) d
    have : (0 : ℝ) < ((2 * (d + 1) : ℕ) : ℝ) ^ d := by
      exact_mod_cast Nat.pow_pos (Nat.mul_pos (by decide) (Nat.succ_pos d)) (n := d)
    have hstep1 : (K : ℝ) * ((2 * (d + 1) : ℕ) : ℝ) ^ d * (u : ℝ) ^ d <
        ((M' : ℝ) * c) * ((2 * (d + 1) : ℕ) : ℝ) ^ d * (u : ℝ) ^ d := by
      gcongr
    have hMu : (M' : ℝ) * ((2 * (d + 1) : ℕ) : ℝ) ^ d ≤ (u : ℝ) := by
      exact_mod_cast (by omega : M' * (2 * (d + 1)) ^ d ≤ u)
    have hstep2 : ((M' : ℝ) * c) * ((2 * (d + 1) : ℕ) : ℝ) ^ d * (u : ℝ) ^ d ≤
        c * (u : ℝ) * (u : ℝ) ^ d := by
      calc ((M' : ℝ) * c) * ((2 * (d + 1) : ℕ) : ℝ) ^ d * (u : ℝ) ^ d
          = c * ((M' : ℝ) * ((2 * (d + 1) : ℕ) : ℝ) ^ d) * (u : ℝ) ^ d := by ring
        _ ≤ c * (u : ℝ) * (u : ℝ) ^ d := by gcongr
    have hstep3 : c * (u : ℝ) * (u : ℝ) ^ d = c * (u : ℝ) ^ (d + 1) := by
      rw [pow_succ', mul_assoc]
    exact hcast.trans_lt (hstep1.trans_le (hstep2.trans_eq hstep3))
  have hexp_real : c * (u : ℝ) ^ (d + 1) ≤ (f k : ℝ) := by
    have hu2 : (u : ℝ) ≤ (2 : ℝ) ^ u := by exact_mod_cast u.lt_two_pow_self.le
    have hpow_u : (u : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ t := by
      calc (u : ℝ) ^ (d + 1) ≤ ((2 : ℝ) ^ u) ^ (d + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg u) hu2 (d + 1)
        _ = (2 : ℝ) ^ t := by rw [← pow_mul, mul_comm u (d + 1)]
    have h2t : (2 : ℝ) ^ t ≤ b ^ k := by
      calc (2 : ℝ) ^ t ≤ (b ^ m') ^ t := pow_le_pow_left₀ (by norm_num) hm'b t
        _ = b ^ k := by rw [← pow_mul]
    calc c * (u : ℝ) ^ (d + 1) ≤ c * b ^ k :=
        mul_le_mul_of_nonneg_left (hpow_u.trans h2t) hc.le
      _ ≤ (f k : ℝ) := hExp k hNk
  exact hpoly_real.not_ge hexp_real

/-- Polynomial growth strictly precludes exponential growth. -/
theorem HasPolynomialGrowth.not_hasExponentialGrowth {f : ℕ → ℕ}
    (hp : HasPolynomialGrowth f) : ¬ HasExponentialGrowth f :=
  fun he ↦ he.not_hasPolynomialGrowth hp

/-- The exponential sequence `k ↦ 2 ^ k` does not have polynomial growth. -/
theorem not_hasPolynomialGrowth_two_pow : ¬ HasPolynomialGrowth (fun k : ℕ ↦ 2 ^ k) :=
  hasExponentialGrowth_two_pow.not_hasPolynomialGrowth

end NValuedDynamics

end GrowthRegimes

section GroupDynamics

namespace NValuedGroup

variable {X Y : Type*} {n : ℕ} [NValuedGroup X n] [NValuedGroup Y n]

/-- Left multiplication by `g : X` as an `n`-valued dynamics `y ↦ nvMul g y` on `X`. -/
def leftMulDynamics (g : X) : NValuedDynamics X n where
  step y := nvMul g y

/-- Right multiplication by `g : X` as an `n`-valued dynamics `y ↦ nvMul y g` on `X`. -/
def rightMulDynamics (g : X) : NValuedDynamics X n where
  step y := nvMul y g

/-- Evaluation of `leftMulDynamics g`. -/
@[simp]
theorem leftMulDynamics_apply (g y : X) :
    leftMulDynamics (n := n) g y = nvMul g y := by
  rfl

/-- Evaluation of `rightMulDynamics g`. -/
@[simp]
theorem rightMulDynamics_apply (g y : X) :
    rightMulDynamics (n := n) g y = nvMul y g := by
  rfl

/-- The `k`-th iterate of `leftMulDynamics g` starting from `one n` equals `nvPow g k`. -/
theorem leftMulDynamics_iter_one (g : X) (k : ℕ) :
    (leftMulDynamics (n := n) g).iter (one n) k = nvPow g k := by
  induction k with
  | zero => rw [NValuedDynamics.iter_zero, nvPow_zero]
  | succ k ih =>
    rw [NValuedDynamics.iter_succ, ih, nvPow_succ_left]
    rfl

/-- The `k`-th iterate of `rightMulDynamics g` starting from `one n` equals `nvPow g k`. -/
theorem rightMulDynamics_iter_one (g : X) (k : ℕ) :
    (rightMulDynamics (n := n) g).iter (one n) k = nvPow g k := by
  induction k with
  | zero => rw [NValuedDynamics.iter_zero, nvPow_zero]
  | succ k ih =>
    rw [NValuedDynamics.iter_succ, ih, nvPow_succ]
    rfl

/-- Membership in `(leftMulDynamics g).iter x k` expressed via `nvPow g k`. -/
theorem mem_leftMulDynamics_iter {g x y : X} {k : ℕ} :
    y ∈ (leftMulDynamics (n := n) g).iter x k ↔
      ∃ w ∈ nvPow (n := n) g k, y ∈ nvMul (n := n) w x := by
  induction k generalizing y with
  | zero =>
    simp only [NValuedDynamics.mem_iter_zero, mem_nvPow_zero, exists_eq_left, mem_one_nvMul]
  | succ k ih =>
    rw [NValuedDynamics.mem_iter_succ]
    constructor
    · rintro ⟨z, hz, hy⟩
      obtain ⟨w, hw, hzw⟩ := ih.1 hz
      have hassoc := congrArg (fun s : Sym X (n * n) ↦ y ∈ s) (nvMul_assoc (n := n) g w x)
      simp only [PaperLib.Sym.mem_bind] at hassoc
      obtain ⟨t, ht, hyt⟩ := (iff_of_eq hassoc).1 ⟨z, hzw, hy⟩
      exact ⟨t, mem_nvPow_succ_left.2 ⟨w, hw, ht⟩, hyt⟩
    · rintro ⟨t, ht, hyt⟩
      obtain ⟨w, hw, hgt⟩ := mem_nvPow_succ_left.1 ht
      have hassoc := congrArg (fun s : Sym X (n * n) ↦ y ∈ s) (nvMul_assoc (n := n) g w x)
      simp only [PaperLib.Sym.mem_bind] at hassoc
      obtain ⟨z, hzw, hy⟩ := (iff_of_eq hassoc).2 ⟨t, hgt, hyt⟩
      exact ⟨z, ih.2 ⟨w, hw, hzw⟩, hy⟩

/-- The finite set of elements appearing in `nvPow g i` for `0 ≤ i ≤ k`. -/
noncomputable def leftMulGrowthFinset (g : X) (k : ℕ) : Finset X :=
  (leftMulDynamics (n := n) g).growthFinset (one n) k

/-- Membership in `leftMulGrowthFinset g k`. -/
@[simp]
theorem mem_leftMulGrowthFinset {g y : X} {k : ℕ} :
    y ∈ leftMulGrowthFinset (n := n) g k ↔ ∃ i ≤ k, y ∈ nvPow (n := n) g i := by
  simp [leftMulGrowthFinset, leftMulDynamics_iter_one]

/-- The growth function `ξ_g(k) = |⋃_{i=0}^k g^i|` associated with an element `g` in an
`n`-valued group `X`. -/
noncomputable def leftMulGrowth (g : X) (k : ℕ) : ℕ :=
  (leftMulDynamics (n := n) g).growth (one n) k

/-- `leftMulGrowth g k` equals `Set.ncard` of `{y | ∃ i ≤ k, y ∈ nvPow g i}`. -/
theorem leftMulGrowth_eq_ncard (g : X) (k : ℕ) :
    leftMulGrowth (n := n) g k = {y : X | ∃ i ≤ k, y ∈ nvPow (n := n) g i}.ncard := by
  simp only [leftMulGrowth, NValuedDynamics.growth_eq_ncard, leftMulDynamics_iter_one]

/-- At `k = 0`, `leftMulGrowthFinset g 0 = {one n}`. -/
@[simp]
theorem leftMulGrowthFinset_zero (g : X) :
    leftMulGrowthFinset (n := n) g 0 = {one n} := by
  simp [leftMulGrowthFinset]

/-- At `k = 0`, `leftMulGrowth g 0 = 1`. -/
@[simp]
theorem leftMulGrowth_zero (g : X) :
    leftMulGrowth (n := n) g 0 = 1 :=
  (leftMulDynamics (n := n) g).growth_zero (one n)

/-- The identity element has constant growth `1`. -/
@[simp]
theorem leftMulGrowth_one_elem (k : ℕ) :
    leftMulGrowth (n := n) (one (X := X) n) k = 1 := by
  have hpow : ∀ i : ℕ, ∀ y : X, y ∈ nvPow (n := n) (one n) i → y = one n := by
    intro i
    induction i with
    | zero =>
      intro y hy
      exact mem_nvPow_zero.1 hy
    | succ i ih =>
      intro y hy
      obtain ⟨z, hz, hyz⟩ := mem_nvPow_succ.1 hy
      have hz1 := ih z hz
      subst hz1
      simp only [one_nvMul, Sym.mem_replicate] at hyz
      exact hyz.2
  have hset : leftMulGrowthFinset (n := n) (one (X := X) n) k = {one (X := X) n} := by
    ext y
    simp only [mem_leftMulGrowthFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨i, -, hyi⟩
      exact hpow i y hyi
    · rintro rfl
      exact ⟨0, Nat.zero_le k, mem_nvPow_zero.2 rfl⟩
  unfold leftMulGrowth NValuedDynamics.growth
  change (leftMulGrowthFinset (n := n) (one (X := X) n) k).card = 1
  rw [hset, Finset.card_singleton]

/-- Monotonicity of `leftMulGrowth g` in `k`. -/
theorem leftMulGrowth_mono (g : X) : Monotone (leftMulGrowth (n := n) g) :=
  (leftMulDynamics (n := n) g).growth_mono (one n)

/-- `leftMulGrowth g k` is always at least `1`. -/
theorem one_le_leftMulGrowth (g : X) (k : ℕ) : 1 ≤ leftMulGrowth (n := n) g k :=
  (leftMulDynamics (n := n) g).one_le_growth (one n) k

/-- Geometric upper bound on `leftMulGrowth g k`. -/
theorem leftMulGrowth_le_geom (g : X) (k : ℕ) :
    leftMulGrowth (n := n) g k ≤ ∑ i ∈ Finset.range (k + 1), n ^ i :=
  (leftMulDynamics (n := n) g).growth_le_geom (one n) k

/-- In any finite `n`-valued group, `leftMulGrowth g k ≤ Fintype.card X`. -/
theorem leftMulGrowth_le_card_of_fintype [Fintype X] (g : X) (k : ℕ) :
    leftMulGrowth (n := n) g k ≤ Fintype.card X :=
  (leftMulDynamics (n := n) g).growth_le_card_of_fintype (one n) k

/-- In any finite `n`-valued group, every element has polynomial (in fact bounded) growth. -/
theorem hasPolynomialGrowth_leftMulGrowth_of_finite [Finite X] (g : X) :
    NValuedDynamics.HasPolynomialGrowth (leftMulGrowth (n := n) g) := by
  have := Fintype.ofFinite X
  exact NValuedDynamics.hasPolynomialGrowth_of_bounded
    ⟨Fintype.card X, fun k ↦ leftMulGrowth_le_card_of_fintype g k⟩

/-- Homomorphisms of `n`-valued groups cannot increase `leftMulGrowth`. -/
theorem leftMulGrowth_map_le (f : NValuedGroupHom X Y n) (g : X) (k : ℕ) :
    leftMulGrowth (n := n) (f g) k ≤ leftMulGrowth (n := n) g k := by
  change (leftMulDynamics (n := n) (f g)).growth (one n) k ≤
    (leftMulDynamics (n := n) g).growth (one n) k
  rw [← f.map_one]
  exact NValuedDynamics.growth_map_le_of_semiconj f
    (leftMulDynamics (n := n) g) (leftMulDynamics (n := n) (f g))
    (fun x ↦ f.map_nvMul g x) (one n) k

/-- Injective homomorphisms of `n`-valued groups preserve `leftMulGrowth`. -/
theorem leftMulGrowth_map_of_injective (f : NValuedGroupHom X Y n)
    (hf : Function.Injective f) (g : X) (k : ℕ) :
    leftMulGrowth (n := n) (f g) k = leftMulGrowth (n := n) g k := by
  change (leftMulDynamics (n := n) (f g)).growth (one n) k =
    (leftMulDynamics (n := n) g).growth (one n) k
  rw [← f.map_one]
  exact NValuedDynamics.growth_map_of_semiconj_injective f hf
    (leftMulDynamics (n := n) g) (leftMulDynamics (n := n) (f g))
    (fun x ↦ f.map_nvMul g x) (one n) k

end NValuedGroup

/-- Isomorphisms of `n`-valued groups preserve `leftMulGrowth`. -/
theorem NValuedGroupEquiv.growth_congr {X Y : Type*} {n : ℕ}
    [NValuedGroup X n] [NValuedGroup Y n] (e : NValuedGroupEquiv X Y n) (g : X) (k : ℕ) :
    NValuedGroup.leftMulGrowth (n := n) (e g) k = NValuedGroup.leftMulGrowth (n := n) g k := by
  have hinj : Function.Injective e.toNValuedGroupHom := fun a b hab ↦ by
    simp only [NValuedGroupEquiv.toNValuedGroupHom_apply] at hab
    exact EquivLike.injective e hab
  rw [← e.toNValuedGroupHom_apply]
  exact NValuedGroup.leftMulGrowth_map_of_injective e.toNValuedGroupHom hinj g k

end GroupDynamics

section Witnesses

namespace NValuedGroup

/-- In `natTwoValued`, every element in `nvPow 1 k` is bounded above by `k`. -/
private theorem le_of_mem_nvPow_one_natTwoValued :
    ∀ k y : ℕ, y ∈ @nvPow ℕ 2 natTwoValued 1 k → y ≤ k
  | 0, y, hy => by
    rw [@mem_nvPow_zero ℕ 2 natTwoValued] at hy
    subst hy
    exact le_rfl
  | k + 1, y, hy => by
    rw [@mem_nvPow_succ ℕ 2 natTwoValued] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    have hzk := le_of_mem_nvPow_one_natTwoValued k z hz
    simp only [natTwoValued_nvMul, Sym.mem_cons, Sym.notMem_nil, or_false] at hyz
    omega

/-- In `natTwoValued`, the reachable finset at step `k` from `1` is `Finset.range (k + 1)`. -/
theorem natTwoValued_leftMulGrowthFinset (k : ℕ) :
    @leftMulGrowthFinset ℕ 2 natTwoValued 1 k = Finset.range (k + 1) := by
  ext y
  rw [@mem_leftMulGrowthFinset ℕ 2 natTwoValued, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i, hik, hyi⟩
    exact (le_of_mem_nvPow_one_natTwoValued i y hyi).trans hik
  · intro hyk
    rcases Nat.eq_zero_or_pos y with rfl | hypos
    · exact ⟨0, Nat.zero_le k, (@mem_nvPow_zero ℕ 2 natTwoValued).2 rfl⟩
    · exact ⟨y, hyk, mem_nvPow_one_natTwoValued y hypos⟩

/-- In `natTwoValued`, the growth function at `1` is linear: `ξ_1(k) = k + 1`. -/
theorem natTwoValued_leftMulGrowth (k : ℕ) :
    @leftMulGrowth ℕ 2 natTwoValued 1 k = k + 1 := by
  change (@leftMulGrowthFinset ℕ 2 natTwoValued 1 k).card = k + 1
  rw [natTwoValued_leftMulGrowthFinset, Finset.card_range]

/-- The 2-valued group `natTwoValued` has polynomial (linear) growth at generator `1`. -/
theorem natTwoValued_hasPolynomialGrowth :
    NValuedDynamics.HasPolynomialGrowth (@leftMulGrowth ℕ 2 natTwoValued 1) := by
  have h : (@leftMulGrowth ℕ 2 natTwoValued 1) = fun k : ℕ ↦ k + 1 :=
    funext natTwoValued_leftMulGrowth
  rw [h]
  exact NValuedDynamics.hasPolynomialGrowth_linear

/-- In `boolTwoValued`, the growth function at `true` equals `1` at `k = 0` and `2` for `k ≥ 1`. -/
theorem boolTwoValued_leftMulGrowth (k : ℕ) :
    @leftMulGrowth Bool 2 boolTwoValued true k = if k = 0 then 1 else 2 := by
  cases k with
  | zero =>
    simp [@leftMulGrowth_zero Bool 2 boolTwoValued]
  | succ k =>
    have hset : @leftMulGrowthFinset Bool 2 boolTwoValued true (k + 1) = Finset.univ := by
      ext b
      simp only [Finset.mem_univ, iff_true]
      rw [@mem_leftMulGrowthFinset Bool 2 boolTwoValued]
      cases b with
      | false =>
        exact ⟨0, Nat.zero_le _, (@mem_nvPow_zero Bool 2 boolTwoValued).2 rfl⟩
      | true =>
        exact ⟨1, Nat.succ_le_succ (Nat.zero_le k), (@mem_nvPow_one Bool 2 boolTwoValued).2 rfl⟩
    change (@leftMulGrowthFinset Bool 2 boolTwoValued true (k + 1)).card = _
    rw [hset, Finset.card_univ, Fintype.card_bool]
    simp

end NValuedGroup

namespace NValuedDynamics

/-- A genuine non-group 2-valued dynamics on `ℕ` sending `x` to `[2 * x, 2 * x + 1]`. -/
def binaryTreeDynamics : NValuedDynamics ℕ 2 where
  step x := (2 * x) ::ₛ (2 * x + 1) ::ₛ Sym.nil

/-- Evaluation of `binaryTreeDynamics`. -/
@[simp]
theorem binaryTreeDynamics_apply (x : ℕ) :
    binaryTreeDynamics x = (2 * x) ::ₛ (2 * x + 1) ::ₛ Sym.nil := by
  rfl

/-- At step `k`, `binaryTreeDynamics.iter 1 k` visits precisely `[2 ^ k, 2 ^ (k + 1))`. -/
theorem mem_binaryTreeDynamics_iter_one (k y : ℕ) :
    y ∈ binaryTreeDynamics.iter 1 k ↔ 2 ^ k ≤ y ∧ y < 2 ^ (k + 1) := by
  induction k generalizing y with
  | zero =>
    rw [mem_iter_zero]
    omega
  | succ k ih =>
    rw [mem_iter_succ]
    constructor
    · rintro ⟨z, hz, hyz⟩
      obtain ⟨hz1, hz2⟩ := (ih z).1 hz
      simp only [binaryTreeDynamics_apply, Sym.mem_cons, Sym.notMem_nil, or_false] at hyz
      rw [pow_succ 2 (k + 1)]
      omega
    · intro ⟨hy1, hy2⟩
      refine ⟨y / 2, (ih (y / 2)).2 ⟨by omega, ?_⟩, ?_⟩
      · rw [pow_succ 2 (k + 1)] at hy2
        omega
      · simp only [binaryTreeDynamics_apply, Sym.mem_cons, Sym.notMem_nil, or_false]
        omega

/-- The reachable finset of `binaryTreeDynamics` at `1` up to step `k` is
`Finset.Ico 1 (2 ^ (k + 1))`. -/
theorem binaryTreeDynamics_growthFinset (k : ℕ) :
    binaryTreeDynamics.growthFinset 1 k = Finset.Ico 1 (2 ^ (k + 1)) := by
  ext y
  rw [mem_growthFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hik, hyi⟩
    rw [mem_binaryTreeDynamics_iter_one] at hyi
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have h2 : 2 ^ (i + 1) ≤ 2 ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hik)
    omega
  · intro ⟨hy1, hy2⟩
    have hex : ∀ m : ℕ, y < 2 ^ (m + 1) → ∃ i ≤ m, 2 ^ i ≤ y ∧ y < 2 ^ (i + 1) := by
      intro m
      induction m with
      | zero =>
        intro hm
        exact ⟨0, le_rfl, hy1, hm⟩
      | succ m ih =>
        intro hm
        by_cases hlt : y < 2 ^ (m + 1)
        · obtain ⟨i, him, hlo, hhi⟩ := ih hlt
          exact ⟨i, him.trans (Nat.le_succ m), hlo, hhi⟩
        · exact ⟨m + 1, le_rfl, Nat.not_lt.1 hlt, hm⟩
    obtain ⟨i, hik, hlo, hhi⟩ := hex k hy2
    exact ⟨i, hik, (mem_binaryTreeDynamics_iter_one i y).2 ⟨hlo, hhi⟩⟩

/-- Exact growth formula for `binaryTreeDynamics` starting at `1`:
`binaryTreeDynamics.growth 1 k = 2 ^ (k + 1) - 1`. -/
theorem binaryTreeDynamics_growth (k : ℕ) :
    binaryTreeDynamics.growth 1 k = 2 ^ (k + 1) - 1 := by
  change (binaryTreeDynamics.growthFinset 1 k).card = 2 ^ (k + 1) - 1
  rw [binaryTreeDynamics_growthFinset, Nat.card_Ico]

/-- The 2-valued dynamics `binaryTreeDynamics` has exponential growth starting from `1`. -/
theorem binaryTreeDynamics_hasExponentialGrowth :
    HasExponentialGrowth (binaryTreeDynamics.growth 1) := by
  refine hasExponentialGrowth_of_nat_base (b := 2) le_rfl 1 0 Nat.one_pos fun k _ ↦ ?_
  rw [binaryTreeDynamics_growth, one_mul, pow_succ']
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- The 2-valued dynamics `binaryTreeDynamics` does not have polynomial growth from `1`. -/
theorem binaryTreeDynamics_not_hasPolynomialGrowth :
    ¬ HasPolynomialGrowth (binaryTreeDynamics.growth 1) :=
  binaryTreeDynamics_hasExponentialGrowth.not_hasPolynomialGrowth

end NValuedDynamics

end Witnesses

end PaperLib.Group
