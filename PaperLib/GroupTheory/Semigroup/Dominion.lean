module

public import PaperLib.GroupTheory.Semigroup.OrderTransformation

import Mathlib.Data.Finsupp.Basic

/-!
# Semigroup Dominions, Isbell's Zigzag Theorem, and Closed Subsemigroups

This module develops the theory of semigroup dominions, closed and saturated subsemigroups,
Isbell's Zigzag Theorem, absolute closure of groups, and closure of order-preserving
transformation monoids:

1. **Dominions, closedness, and saturation (`Semigroup.dominion`)**:
   `Semigroup.dominion U` as the subsemigroup of elements `d ∈ S` on which every pair of
   semigroup homomorphisms `f, g : S →ₙ* T` agreeing on `U` must agree (`eq_of_mem_dominion`
   for arbitrary target universe `T : Type v`), `IsClosedSubsemigroup`, `IsSaturatedSubsemigroup`,
   `IsAbsolutelyClosed`, monotonicity, idempotence (`dominion_dominion`), homomorphism transfer
   (`Subsemigroup.map_dominion_le`), and `MulEquiv` invariance (`MulEquiv.map_dominion`).
2. **Zigzags and Isbell's Zigzag Theorem**:
   `Semigroup.Zigzag`, `Semigroup.IsZigzag`, forward soundness (`IsZigzag.mem_dominion`), and
   `Semigroup.mem_dominion_iff_isZigzag` (`d ∈ dominion U ↔ d ∈ U ∨ IsZigzag U d`), proved via the
   universal bimodule derivation on `S × (WithOne S ⊗_U WithOne S →₀ ℤ)` and alternating-step
   minimization.
3. **Applications**:
   - `Semigroup.Group.isAbsolutelyClosed`: every group is absolutely closed (`Isbell 1966`).
   - `Semigroup.isClosedSubsemigroup_orderPreserving`: for any linear order `X`, the
     order-preserving transformation monoid `Semigroup.orderPreserving X` is closed in
     `(Function.End X)ᵐᵒᵖ`.
4. **Concrete `[Nontrivial]` and sharpness witnesses**:
   closure of the even subgroup in `Multiplicative ℤ`
   (`isClosedSubsemigroup_even_multiplicative_int`), non-closure of the nonnegative subsemigroup
   in `Multiplicative ℤ` (`dominion_nonneg_multiplicative_int_eq_top`), and non-closure of the
   order-decreasing submonoid on `Fin 3` (`not_isClosedSubsemigroup_orderDecreasing_fin3`).

## Main declarations

- `Semigroup.dominion`, `Semigroup.IsClosedSubsemigroup`, `Semigroup.IsSaturatedSubsemigroup`,
  `Semigroup.IsAbsolutelyClosed`, `Semigroup.eq_of_mem_dominion`, `Semigroup.dominion_mono`,
  `Semigroup.dominion_dominion`, `Subsemigroup.map_dominion_le`, `MulEquiv.map_dominion`.
- `Semigroup.Zigzag`, `Semigroup.IsZigzag`, `Semigroup.Zigzag.hom_eq`,
  `Semigroup.IsZigzag.mem_dominion`, `Semigroup.mem_dominion_iff_isZigzag`.
- `Semigroup.Group.isAbsolutelyClosed`, `Semigroup.isClosedSubsemigroup_orderPreserving`.
- `Semigroup.dominion_nonneg_multiplicative_int_eq_top`,
  `Semigroup.not_isClosedSubsemigroup_orderDecreasing_fin3`,
  `Semigroup.isClosedSubsemigroup_even_multiplicative_int`: concrete and sharpness witnesses.
-/

@[expose] public section

universe u v

namespace Semigroup

/-! ### 1. Semigroup Dominions, Closed Subsemigroups, and Basic API -/

section DominionBasic

/-- The dominion $\mathrm{Dom}_S(U)$ of a subsemigroup `U` in `S`: the set of elements `d ∈ S`
on which every pair of semigroup homomorphisms `f, g : S →ₙ* T` agreeing on `U` must agree. -/
def dominion {S : Type u} [Semigroup S] (U : Subsemigroup S) : Subsemigroup S where
  carrier :=
    {d : S | ∀ (T : Type u) [Semigroup T] (f g : S →ₙ* T), (∀ u ∈ U, f u = g u) → f d = g d}
  mul_mem' {a b} ha hb T _ f g hfg := by
    rw [map_mul, map_mul, ha T f g hfg, hb T f g hfg]

/-- Definitional unfolding of `Semigroup.dominion`. -/
lemma dominion_def {S : Type u} [Semigroup S] (U : Subsemigroup S) :
    (dominion U : Set S) =
      {d : S | ∀ (T : Type u) [Semigroup T] (f g : S →ₙ* T), (∀ u ∈ U, f u = g u) → f d = g d} :=
  rfl

/-- Membership characterization for `Semigroup.dominion`. -/
@[simp, grind =] theorem mem_dominion_iff {S : Type u} [Semigroup S] {U : Subsemigroup S}
    {d : S} :
    d ∈ dominion U ↔
      ∀ (T : Type u) [Semigroup T] (f g : S →ₙ* T), (∀ u ∈ U, f u = g u) → f d = g d :=
  Iff.rfl

/-- Every element of `U` lies in `dominion U`. -/
theorem le_dominion {S : Type u} [Semigroup S] (U : Subsemigroup S) : U ≤ dominion U := by
  intro _ hu _ _ f g hfg
  exact hfg _ hu

/-- Membership in `U` implies membership in `dominion U`. -/
theorem mem_dominion_of_mem {S : Type u} [Semigroup S] {U : Subsemigroup S} {u : S}
    (hu : u ∈ U) : u ∈ dominion U :=
  le_dominion U hu

/-- Dominions are monotone under subsemigroup inclusion. -/
theorem dominion_mono {S : Type u} [Semigroup S] {U V : Subsemigroup S} (hUV : U ≤ V) :
    dominion U ≤ dominion V :=
  fun _ hd T _ f g hfg ↦ hd T f g fun u hu ↦ hfg u (hUV hu)

/-- Applying `dominion` twice yields the same subsemigroup. -/
@[simp, grind =] theorem dominion_dominion {S : Type u} [Semigroup S] (U : Subsemigroup S) :
    dominion (dominion U) = dominion U := by
  refine le_antisymm (fun d hd T inst f g hfg ↦ @hd T inst f g fun v hv ↦ @hv T inst f g hfg)
    (le_dominion (dominion U))

/-- The dominion of `⊤` is `⊤`. -/
@[simp, grind =] theorem dominion_top {S : Type u} [Semigroup S] :
    dominion (⊤ : Subsemigroup S) = ⊤ :=
  top_unique (le_dominion ⊤)

/-- The dominion of `⊥` is `⊥`. -/
@[simp, grind =] theorem dominion_bot {S : Type u} [Semigroup S] :
    dominion (⊥ : Subsemigroup S) = ⊥ := by
  refine eq_bot_iff.mpr fun d hd ↦ ?_
  let f : S →ₙ* WithZero S :=
    { toFun := fun s ↦ (s : WithZero S)
      map_mul' := fun _ _ ↦ rfl }
  let g : S →ₙ* WithZero S :=
    { toFun := fun _ ↦ (0 : WithZero S)
      map_mul' := fun _ _ ↦ (zero_mul (0 : WithZero S)).symm }
  have hfg : ∀ u ∈ (⊥ : Subsemigroup S), f u = g u :=
    fun _ hu ↦ absurd hu Subsemigroup.notMem_bot
  exact absurd (hd (WithZero S) f g hfg) WithZero.coe_ne_zero

/-- A subsemigroup `U ≤ S` is *closed in `S`* if `dominion U = U`. -/
def IsClosedSubsemigroup {S : Type u} [Semigroup S] (U : Subsemigroup S) : Prop :=
  dominion U = U

/-- Definitional unfolding of `Semigroup.IsClosedSubsemigroup`. -/
lemma isClosedSubsemigroup_def {S : Type u} [Semigroup S] (U : Subsemigroup S) :
    IsClosedSubsemigroup U = (dominion U = U) :=
  rfl

/-- Characterization of `Semigroup.IsClosedSubsemigroup`. -/
@[simp, grind =] theorem isClosedSubsemigroup_iff {S : Type u} [Semigroup S]
    {U : Subsemigroup S} :
    IsClosedSubsemigroup U ↔ dominion U ≤ U :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (le_dominion U)⟩

/-- A subsemigroup `U ≤ S` is *saturated in `S`* if `dominion U ≠ ⊤`. -/
def IsSaturatedSubsemigroup {S : Type u} [Semigroup S] (U : Subsemigroup S) : Prop :=
  dominion U ≠ ⊤

/-- Definitional unfolding of `Semigroup.IsSaturatedSubsemigroup`. -/
lemma isSaturatedSubsemigroup_def {S : Type u} [Semigroup S] (U : Subsemigroup S) :
    IsSaturatedSubsemigroup U = (dominion U ≠ ⊤) :=
  rfl

/-- Characterization of `Semigroup.IsSaturatedSubsemigroup`. -/
@[simp, grind =] theorem isSaturatedSubsemigroup_iff {S : Type u} [Semigroup S]
    {U : Subsemigroup S} :
    IsSaturatedSubsemigroup U ↔ dominion U < ⊤ :=
  lt_top_iff_ne_top.symm

/-- A semigroup `U` is *absolutely closed* if its image under every injective homomorphism
`f : U →ₙ* S` into an oversemigroup `S` is closed in `S`. -/
def IsAbsolutelyClosed (U : Type u) [Semigroup U] : Prop :=
  ∀ (S : Type u) [Semigroup S] (f : U →ₙ* S),
    Function.Injective f → IsClosedSubsemigroup (Subsemigroup.map f ⊤)

/-- Definitional unfolding of `Semigroup.IsAbsolutelyClosed`. -/
lemma isAbsolutelyClosed_def (U : Type u) [Semigroup U] :
    IsAbsolutelyClosed U = ∀ (S : Type u) [Semigroup S] (f : U →ₙ* S),
      Function.Injective f → IsClosedSubsemigroup (Subsemigroup.map f ⊤) :=
  rfl

/-- Characterization of `Semigroup.IsAbsolutelyClosed`. -/
@[simp, grind =] theorem isAbsolutelyClosed_iff {U : Type u} [Semigroup U] :
    IsAbsolutelyClosed U ↔ ∀ (S : Type u) [Semigroup S] (f : U →ₙ* S),
      Function.Injective f → IsClosedSubsemigroup (Subsemigroup.map f ⊤) :=
  Iff.rfl

/-- `dominion U` is always closed in `S`. -/
theorem isClosedSubsemigroup_dominion {S : Type u} [Semigroup S] (U : Subsemigroup S) :
    IsClosedSubsemigroup (dominion U) :=
  dominion_dominion U

end DominionBasic

/-! ### 2. Zigzags and Isbell's Zigzag Theorem -/

section ZigzagsAndIsbell

/-- An Isbell zigzag of length `m ≥ 1` in `S` over a subsemigroup `U` with value `d`,
recording spine elements `u 0, ..., u (2 * m) ∈ U` and outer factors `x 0, ..., x (m - 1)`
and `y 0, ..., y (m - 1)` in `S`. -/
structure Zigzag {S : Type u} [Semigroup S] (U : Subsemigroup S) (d : S) : Type u where
  /-- The length `m ≥ 1` of the zigzag. -/
  length : ℕ
  /-- Positivity of the length `m ≥ 1`. -/
  length_pos : 0 < length
  /-- Spine elements `u₀, u₁, ..., u_{2m}` in `S`. -/
  u : Fin (2 * length + 1) → S
  /-- Left factors `x₀, ..., x_{m-1}` in `S`. -/
  x : Fin length → S
  /-- Right factors `y₀, ..., y_{m-1}` in `S`. -/
  y : Fin length → S
  /-- Every spine element lies in `U`. -/
  u_mem : ∀ i : Fin (2 * length + 1), u i ∈ U
  /-- Initial factorization `d = u₀ * y₀`. -/
  eq_start : d = u ⟨0, Nat.zero_lt_succ _⟩ * y ⟨0, length_pos⟩
  /-- First spine step `u₀ = x₀ * u₁`. -/
  eq_u0 : u ⟨0, Nat.zero_lt_succ _⟩ = x ⟨0, length_pos⟩ * u ⟨1, by omega⟩
  /-- Rightward zigzag steps `u_{2i+1} * y_i = u_{2i+2} * y_{i+1}`. -/
  eq_right : ∀ i : ℕ, (hi : i + 1 < length) →
    u ⟨2 * i + 1, by omega⟩ * y ⟨i, by omega⟩ =
      u ⟨2 * i + 2, by omega⟩ * y ⟨i + 1, hi⟩
  /-- Leftward zigzag steps `x_i * u_{2i+2} = x_{i+1} * u_{2i+3}`. -/
  eq_left : ∀ i : ℕ, (hi : i + 1 < length) →
    x ⟨i, by omega⟩ * u ⟨2 * i + 2, by omega⟩ =
      x ⟨i + 1, hi⟩ * u ⟨2 * i + 3, by omega⟩
  /-- Terminal rightward equation `u_{2m-1} * y_{m-1} = u_{2m}`. -/
  eq_right_end :
    u ⟨2 * (length - 1) + 1, by have := length_pos; omega⟩ *
      y ⟨length - 1, Nat.sub_lt length_pos zero_lt_one⟩ =
    u ⟨2 * length, by omega⟩
  /-- Terminal factorization `x_{m-1} * u_{2m} = d`. -/
  eq_end :
    x ⟨length - 1, Nat.sub_lt length_pos zero_lt_one⟩ * u ⟨2 * length, by omega⟩ = d

/-- Existence of a zigzag in `S` over `U` with value `d`. -/
def IsZigzag {S : Type u} [Semigroup S] (U : Subsemigroup S) (d : S) : Prop :=
  Nonempty (Zigzag U d)

/-- Definitional unfolding of `Semigroup.IsZigzag`. -/
lemma isZigzag_def {S : Type u} [Semigroup S] (U : Subsemigroup S) (d : S) :
    IsZigzag U d = Nonempty (Zigzag U d) :=
  rfl

/-- Characterization of `Semigroup.IsZigzag`. -/
@[simp, grind =] theorem isZigzag_iff {S : Type u} [Semigroup S] {U : Subsemigroup S} {d : S} :
    IsZigzag U d ↔ Nonempty (Zigzag U d) :=
  Iff.rfl

private lemma zigzag_prefix_eq {S : Type*} [Semigroup S] {U : Subsemigroup S} {d : S}
    (z : Zigzag U d) : ∀ i : ℕ, (hi : i < z.length) →
      z.x ⟨i, hi⟩ * z.u ⟨2 * i + 1, by omega⟩ * z.y ⟨i, hi⟩ = d
  | 0, hi => by
    calc z.x ⟨0, hi⟩ * z.u ⟨1, by omega⟩ * z.y ⟨0, hi⟩
        = z.u ⟨0, Nat.zero_lt_succ _⟩ * z.y ⟨0, z.length_pos⟩ := by
          rw [← z.eq_u0]
      _ = d := z.eq_start.symm
  | i + 1, hi => by
    have hi0 : i < z.length := Nat.lt_of_succ_lt hi
    calc z.x ⟨i + 1, hi⟩ * z.u ⟨2 * (i + 1) + 1, by omega⟩ * z.y ⟨i + 1, hi⟩
        = (z.x ⟨i + 1, hi⟩ * z.u ⟨2 * i + 3, by omega⟩) * z.y ⟨i + 1, hi⟩ := rfl
      _ = (z.x ⟨i, hi0⟩ * z.u ⟨2 * i + 2, by omega⟩) * z.y ⟨i + 1, hi⟩ := by
          rw [← z.eq_left i hi]
      _ = z.x ⟨i, hi0⟩ * (z.u ⟨2 * i + 2, by omega⟩ * z.y ⟨i + 1, hi⟩) := mul_assoc _ _ _
      _ = z.x ⟨i, hi0⟩ * (z.u ⟨2 * i + 1, by omega⟩ * z.y ⟨i, hi0⟩) := by
          rw [← z.eq_right i hi]
      _ = z.x ⟨i, hi0⟩ * z.u ⟨2 * i + 1, by omega⟩ * z.y ⟨i, hi0⟩ := (mul_assoc _ _ _).symm
      _ = d := zigzag_prefix_eq z i hi0

private lemma zigzag_hom_eq_aux {S : Type*} {T : Type*} [Semigroup S] [Semigroup T]
    {U : Subsemigroup S} {d : S} (z : Zigzag U d) (f g : S →ₙ* T)
    (hfg : ∀ u ∈ U, f u = g u) :
    ∀ i : ℕ, (hi : i < z.length) →
      g (z.x ⟨i, hi⟩) * f (z.u ⟨2 * i + 1, by omega⟩ * z.y ⟨i, hi⟩) = f d
  | 0, hi => by
    have hu0 : f (z.u ⟨0, Nat.zero_lt_succ _⟩) = g (z.u ⟨0, Nat.zero_lt_succ _⟩) :=
      hfg _ (z.u_mem _)
    have hu1 : f (z.u ⟨1, by omega⟩) = g (z.u ⟨1, by omega⟩) :=
      hfg _ (z.u_mem _)
    calc g (z.x ⟨0, hi⟩) * f (z.u ⟨1, by omega⟩ * z.y ⟨0, hi⟩)
        = g (z.x ⟨0, hi⟩) * f (z.u ⟨1, by omega⟩) * f (z.y ⟨0, hi⟩) := by
          rw [map_mul, mul_assoc]
      _ = (g (z.x ⟨0, hi⟩) * g (z.u ⟨1, by omega⟩)) * f (z.y ⟨0, hi⟩) := by rw [hu1]
      _ = g (z.u ⟨0, Nat.zero_lt_succ _⟩) * f (z.y ⟨0, hi⟩) := by rw [← map_mul, ← z.eq_u0]
      _ = f (z.u ⟨0, Nat.zero_lt_succ _⟩) * f (z.y ⟨0, hi⟩) := by rw [hu0]
      _ = f d := by rw [← map_mul, ← z.eq_start]
  | i + 1, hi => by
    have hi0 : i < z.length := Nat.lt_of_succ_lt hi
    have hu2 : f (z.u ⟨2 * i + 2, by omega⟩) = g (z.u ⟨2 * i + 2, by omega⟩) :=
      hfg _ (z.u_mem _)
    have hu3 : f (z.u ⟨2 * i + 3, by omega⟩) = g (z.u ⟨2 * i + 3, by omega⟩) :=
      hfg _ (z.u_mem _)
    calc g (z.x ⟨i + 1, hi⟩) * f (z.u ⟨2 * (i + 1) + 1, by omega⟩ * z.y ⟨i + 1, hi⟩)
        = (g (z.x ⟨i + 1, hi⟩) * f (z.u ⟨2 * i + 3, by omega⟩)) * f (z.y ⟨i + 1, hi⟩) := by
          rw [map_mul, mul_assoc]; rfl
      _ = (g (z.x ⟨i + 1, hi⟩) * g (z.u ⟨2 * i + 3, by omega⟩)) * f (z.y ⟨i + 1, hi⟩) := by
          rw [hu3]
      _ = (g (z.x ⟨i, hi0⟩) * g (z.u ⟨2 * i + 2, by omega⟩)) * f (z.y ⟨i + 1, hi⟩) := by
          rw [← map_mul, ← z.eq_left i hi, map_mul]
      _ = g (z.x ⟨i, hi0⟩) * (f (z.u ⟨2 * i + 2, by omega⟩) * f (z.y ⟨i + 1, hi⟩)) := by
          rw [← hu2, mul_assoc]
      _ = g (z.x ⟨i, hi0⟩) * f (z.u ⟨2 * i + 1, by omega⟩ * z.y ⟨i, hi0⟩) := by
          rw [← map_mul, ← z.eq_right i hi]
      _ = f d := zigzag_hom_eq_aux z f g hfg i hi0

/-- Any element admitting a zigzag over `U` satisfies `f d = g d` for every pair of homomorphisms
`f, g : S →ₙ* T` into any semigroup `T : Type v` agreeing on `U`. -/
theorem Zigzag.hom_eq {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    {U : Subsemigroup S} {d : S} (z : Zigzag U d) (f g : S →ₙ* T)
    (hfg : ∀ u ∈ U, f u = g u) : f d = g d := by
  let m1 := z.length - 1
  have hm1 : m1 < z.length := Nat.sub_lt z.length_pos zero_lt_one
  have heq := zigzag_hom_eq_aux z f g hfg m1 hm1
  have hu_end : f (z.u ⟨2 * z.length, by omega⟩) = g (z.u ⟨2 * z.length, by omega⟩) :=
    hfg _ (z.u_mem _)
  calc f d = g (z.x ⟨m1, hm1⟩) * f (z.u ⟨2 * m1 + 1, by omega⟩ * z.y ⟨m1, hm1⟩) := heq.symm
    _ = g (z.x ⟨m1, hm1⟩) * f (z.u ⟨2 * z.length, by omega⟩) := by rw [z.eq_right_end]
    _ = g (z.x ⟨m1, hm1⟩) * g (z.u ⟨2 * z.length, by omega⟩) := by rw [hu_end]
    _ = g d := by rw [← map_mul, z.eq_end]

/-- Any element admitting a zigzag over `U` lies in `dominion U`. -/
theorem IsZigzag.mem_dominion {S : Type u} [Semigroup S] {U : Subsemigroup S} {d : S}
    (hz : IsZigzag U d) : d ∈ dominion U := by
  intro T _ f g hfg
  exact hz.some.hom_eq f g hfg

/-! #### Bimodule Tensor Construction for the Converse of Isbell's Zigzag Theorem -/

section IsbellConverse

private def moveR {S : Type u} [Semigroup S] (U : Subsemigroup S)
    (p q : WithOne S × WithOne S) : Prop :=
  ∃ (a b : WithOne S) (u : S), u ∈ U ∧ p = (a, (u : WithOne S) * b) ∧ q = (a * (u : WithOne S), b)

private def moveL {S : Type u} [Semigroup S] (U : Subsemigroup S)
    (p q : WithOne S × WithOne S) : Prop :=
  moveR U q p

private def tensorEqv {S : Type u} [Semigroup S] (U : Subsemigroup S)
    (p q : WithOne S × WithOne S) : Prop :=
  Relation.EqvGen (moveR U) p q

private def tensorSetoid {S : Type u} [Semigroup S] (U : Subsemigroup S) :
    Setoid (WithOne S × WithOne S) :=
  ⟨tensorEqv U, Relation.EqvGen.is_equivalence _⟩

private lemma moveR_left_mul {S : Type u} [Semigroup S] (U : Subsemigroup S) (s : S)
    {p q : WithOne S × WithOne S} (h : moveR U p q) :
    moveR U ((s : WithOne S) * p.1, p.2) ((s : WithOne S) * q.1, q.2) := by
  rcases h with ⟨a, b, u, hu, hp, hq⟩
  subst hp hq
  exact ⟨(s : WithOne S) * a, b, u, hu, rfl, Prod.ext (mul_assoc _ _ _).symm rfl⟩

private lemma moveR_right_mul {S : Type u} [Semigroup S] (U : Subsemigroup S) (s : S)
    {p q : WithOne S × WithOne S} (h : moveR U p q) :
    moveR U (p.1, p.2 * (s : WithOne S)) (q.1, q.2 * (s : WithOne S)) := by
  rcases h with ⟨a, b, u, hu, hp, hq⟩
  subst hp hq
  exact ⟨a, b * (s : WithOne S), u, hu, Prod.ext rfl (mul_assoc _ _ _), rfl⟩

private def tensorLeft {S : Type u} [Semigroup S] (U : Subsemigroup S) (s : S)
    (q : Quotient (tensorSetoid U)) : Quotient (tensorSetoid U) :=
  Quotient.liftOn q (fun p ↦ Quotient.mk (tensorSetoid U) ((s : WithOne S) * p.1, p.2))
    fun _ _ h ↦ Quotient.sound <| by
      change Relation.EqvGen (moveR U) _ _ at h
      induction h with
      | rel _ _ hr => exact Relation.EqvGen.rel _ _ (moveR_left_mul U s hr)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private def tensorRight {S : Type u} [Semigroup S] (U : Subsemigroup S) (s : S)
    (q : Quotient (tensorSetoid U)) : Quotient (tensorSetoid U) :=
  Quotient.liftOn q (fun p ↦ Quotient.mk (tensorSetoid U) (p.1, p.2 * (s : WithOne S)))
    fun _ _ h ↦ Quotient.sound <| by
      change Relation.EqvGen (moveR U) _ _ at h
      induction h with
      | rel _ _ hr => exact Relation.EqvGen.rel _ _ (moveR_right_mul U s hr)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma tensorLeft_comp {S : Type u} [Semigroup S] (U : Subsemigroup S) (a b : S) :
    tensorLeft U a ∘ tensorLeft U b = tensorLeft U (a * b) := funext fun q ↦
  Quotient.inductionOn q fun ⟨p₁, p₂⟩ ↦ congrArg (Quotient.mk _)
    (Prod.ext (by rw [WithOne.coe_mul, mul_assoc]) rfl)

private lemma tensorRight_comp {S : Type u} [Semigroup S] (U : Subsemigroup S) (a b : S) :
    tensorRight U b ∘ tensorRight U a = tensorRight U (a * b) := funext fun q ↦
  Quotient.inductionOn q fun ⟨p₁, p₂⟩ ↦ congrArg (Quotient.mk _)
    (Prod.ext rfl (by rw [WithOne.coe_mul, ← mul_assoc]))

private lemma tensorLeft_tensorRight {S : Type u} [Semigroup S] (U : Subsemigroup S) (a b : S) :
    tensorLeft U a ∘ tensorRight U b = tensorRight U b ∘ tensorLeft U a := funext fun q ↦
  Quotient.inductionOn q fun _ ↦ rfl

@[ext]
private structure SemidirectBimodule (S : Type u) [Semigroup S] (U : Subsemigroup S) : Type u where
  fst : S
  snd : Quotient (tensorSetoid U) →₀ ℤ

private noncomputable instance instSemigroupSemidirectBimodule {S : Type u} [Semigroup S]
    (U : Subsemigroup S) : Semigroup (SemidirectBimodule S U) where
  mul x y := ⟨x.1 * y.1,
    Finsupp.mapDomain (tensorLeft U x.1) y.2 + Finsupp.mapDomain (tensorRight U y.1) x.2⟩
  mul_assoc x y z := by
    ext : 1
    · exact mul_assoc x.1 y.1 z.1
    · change Finsupp.mapDomain (tensorLeft U (x.1 * y.1)) z.2 +
          Finsupp.mapDomain (tensorRight U z.1)
            (Finsupp.mapDomain (tensorLeft U x.1) y.2 + Finsupp.mapDomain (tensorRight U y.1) x.2) =
        Finsupp.mapDomain (tensorLeft U x.1)
          (Finsupp.mapDomain (tensorLeft U y.1) z.2 + Finsupp.mapDomain (tensorRight U z.1) y.2) +
          Finsupp.mapDomain (tensorRight U (y.1 * z.1)) x.2
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add,
        ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp,
        tensorLeft_comp, ← tensorLeft_tensorRight, tensorRight_comp, add_assoc]
      congr 1
      rw [Finsupp.mapDomain_comp]

private lemma mem_dominion_imp_tensorEqv {S : Type u} [Semigroup S] {U : Subsemigroup S}
    {d : S} (hd : d ∈ dominion U) :
    tensorEqv U (1, (d : WithOne S)) ((d : WithOne S), 1) := by
  let f : S →ₙ* SemidirectBimodule S U :=
    { toFun := fun s ↦ ⟨s, 0⟩
      map_mul' := fun a b ↦ by
        change (⟨a * b, 0⟩ : SemidirectBimodule S U) =
          ⟨a * b, Finsupp.mapDomain _ 0 + Finsupp.mapDomain _ 0⟩
        simp only [Finsupp.mapDomain_zero, add_zero] }
  let δ : S → (Quotient (tensorSetoid U) →₀ ℤ) := fun s ↦
    Finsupp.single (Quotient.mk (tensorSetoid U) ((s : WithOne S), 1)) 1 -
      Finsupp.single (Quotient.mk (tensorSetoid U) (1, (s : WithOne S))) 1
  let g : S →ₙ* SemidirectBimodule S U :=
    { toFun := fun s ↦ ⟨s, δ s⟩
      map_mul' := fun a b ↦ by
        change (⟨a * b, δ (a * b)⟩ : SemidirectBimodule S U) =
          ⟨a * b, Finsupp.mapDomain (tensorLeft U a) (δ b) +
            Finsupp.mapDomain (tensorRight U b) (δ a)⟩
        congr 1
        dsimp only [δ]
        simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
        change Finsupp.single (Quotient.mk _ (((a * b : S) : WithOne S), 1)) 1 -
            Finsupp.single (Quotient.mk _ (1, ((a * b : S) : WithOne S))) 1 =
          (Finsupp.single (Quotient.mk _ ((a : WithOne S) * (b : WithOne S), 1)) 1 -
            Finsupp.single (Quotient.mk _ ((a : WithOne S) * 1, (b : WithOne S))) 1) +
          (Finsupp.single (Quotient.mk _ ((a : WithOne S), 1 * (b : WithOne S))) 1 -
            Finsupp.single (Quotient.mk _ (1, (a : WithOne S) * (b : WithOne S))) 1)
        simp only [mul_one, one_mul, WithOne.coe_mul, sub_add_sub_cancel] }
  have hfg : ∀ u ∈ U, f u = g u := fun u hu ↦ by
    change (⟨u, 0⟩ : SemidirectBimodule S U) = ⟨u, δ u⟩
    congr 1
    dsimp only [δ]
    have hrel : moveR U (1, (u : WithOne S)) ((u : WithOne S), 1) :=
      ⟨1, 1, u, hu, by rw [mul_one], by rw [one_mul]⟩
    have hq : Quotient.mk (tensorSetoid U) ((u : WithOne S), 1) =
        Quotient.mk (tensorSetoid U) (1, (u : WithOne S)) :=
      (Quotient.sound (Relation.EqvGen.rel _ _ hrel)).symm
    rw [hq, sub_self]
  have hfd : f d = g d := hd (SemidirectBimodule S U) f g hfg
  have hδ : δ d = 0 := (congrArg SemidirectBimodule.snd hfd).symm
  have hsingle : Finsupp.single (Quotient.mk (tensorSetoid U) ((d : WithOne S), 1)) (1 : ℤ) =
      Finsupp.single (Quotient.mk (tensorSetoid U) (1, (d : WithOne S))) 1 :=
    sub_eq_zero.mp hδ
  have heval := congrArg (fun φ : Quotient (tensorSetoid U) →₀ ℤ ↦
    φ (Quotient.mk (tensorSetoid U) (1, (d : WithOne S)))) hsingle
  have hmk : Quotient.mk (tensorSetoid U) (1, (d : WithOne S)) =
      Quotient.mk (tensorSetoid U) ((d : WithOne S), 1) := by
    by_contra hne
    rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same] at heval
    omega
  exact Quotient.exact hmk

private lemma moveR_trans {S : Type u} [Semigroup S] {U : Subsemigroup S}
    {p q r : WithOne S × WithOne S} (h₁ : moveR U p q) (h₂ : moveR U q r) :
    moveR U p r := by
  rcases h₁ with ⟨a₁, b₁, u₁, hu₁, rfl, hq₁⟩
  rcases h₂ with ⟨a₂, b₂, u₂, hu₂, hq₂, rfl⟩
  have ha : a₂ = a₁ * (u₁ : WithOne S) := congrArg Prod.fst (hq₂.symm.trans hq₁)
  have hb : b₁ = (u₂ : WithOne S) * b₂ := congrArg Prod.snd (hq₁.symm.trans hq₂)
  refine ⟨a₁, b₂, u₁ * u₂, U.mul_mem hu₁ hu₂, ?_, ?_⟩
  · rw [hb, WithOne.coe_mul, mul_assoc]
  · rw [ha, WithOne.coe_mul, mul_assoc]

private lemma moveL_trans {S : Type u} [Semigroup S] {U : Subsemigroup S}
    {p q r : WithOne S × WithOne S} (h₁ : moveL U p q) (h₂ : moveL U q r) :
    moveL U p r :=
  moveR_trans h₂ h₁

private lemma not_moveL_one_left {S : Type u} [Semigroup S] (U : Subsemigroup S)
    (d : S) (q : WithOne S × WithOne S) : ¬ moveL U (1, (d : WithOne S)) q := by
  rintro ⟨a, b, u, _, _, hq⟩
  have h1 : (1 : WithOne S) = a * (u : WithOne S) := congrArg Prod.fst hq
  cases a with
  | one => rw [one_mul] at h1; exact WithOne.coe_ne_one h1.symm
  | coe s => rw [← WithOne.coe_mul] at h1; exact WithOne.coe_ne_one h1.symm

private lemma not_moveL_one_right {S : Type u} [Semigroup S] (U : Subsemigroup S)
    (d : S) (p : WithOne S × WithOne S) : ¬ moveL U p ((d : WithOne S), 1) := by
  rintro ⟨a, b, u, _, hp, _⟩
  have h1 : (1 : WithOne S) = (u : WithOne S) * b := congrArg Prod.snd hp
  cases b with
  | one => rw [mul_one] at h1; exact WithOne.coe_ne_one h1.symm
  | coe s => rw [← WithOne.coe_mul] at h1; exact WithOne.coe_ne_one h1.symm

private inductive ChainStep {S : Type u} [Semigroup S] (U : Subsemigroup S) :
    ℕ → WithOne S × WithOne S → WithOne S × WithOne S → Prop
  | zero (p : WithOne S × WithOne S) : ChainStep U 0 p p
  | succ {n : ℕ} {p q r : WithOne S × WithOne S} :
      (moveR U p q ∨ moveL U p q) → ChainStep U n q r → ChainStep U (n + 1) p r

private lemma reflTransGen_symm {S : Type u} [Semigroup S] {U : Subsemigroup S}
    {a b : WithOne S × WithOne S}
    (hrt : Relation.ReflTransGen (fun x y ↦ moveR U x y ∨ moveL U x y) a b) :
    Relation.ReflTransGen (fun x y ↦ moveR U x y ∨ moveL U x y) b a := by
  induction hrt with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih' =>
    have hs : moveR U _ _ ∨ moveL U _ _ := hstep.elim Or.inr Or.inl
    exact Relation.ReflTransGen.head hs ih'

private lemma reflTransGen_of_tensorEqv {S : Type u} [Semigroup S] {U : Subsemigroup S} :
    ∀ {a b : WithOne S × WithOne S}, Relation.EqvGen (moveR U) a b →
      Relation.ReflTransGen (fun x y ↦ moveR U x y ∨ moveL U x y) a b
  | _, _, Relation.EqvGen.rel _ _ hr => Relation.ReflTransGen.single (Or.inl hr)
  | _, _, Relation.EqvGen.refl _ => Relation.ReflTransGen.refl
  | _, _, Relation.EqvGen.symm _ _ h => reflTransGen_symm (reflTransGen_of_tensorEqv h)
  | _, _, Relation.EqvGen.trans _ _ _ h1 h2 =>
      (reflTransGen_of_tensorEqv h1).trans (reflTransGen_of_tensorEqv h2)

private lemma chainStep_of_reflTransGen {S : Type u} [Semigroup S] {U : Subsemigroup S}
    {p q : WithOne S × WithOne S}
    (hrt : Relation.ReflTransGen (fun x y ↦ moveR U x y ∨ moveL U x y) p q) :
    ∃ n : ℕ, ChainStep U n p q := by
  have hcomp : ∀ {k : ℕ} {x y z : WithOne S × WithOne S},
      ChainStep U k x y → (moveR U y z ∨ moveL U y z) → ChainStep U (k + 1) x z := by
    intro k x y z hxy hyz
    induction hxy with
    | zero _ => exact ChainStep.succ hyz (ChainStep.zero z)
    | succ hxy1 _ ihs => exact ChainStep.succ hxy1 (ihs hyz)
  induction hrt with
  | refl => exact ⟨0, ChainStep.zero _⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, hcomp hn hbc⟩

private lemma exists_chainStep_of_tensorEqv {S : Type u} [Semigroup S] {U : Subsemigroup S}
    {p q : WithOne S × WithOne S} (h : tensorEqv U p q) :
    ∃ n : ℕ, ChainStep U n p q :=
  chainStep_of_reflTransGen (reflTransGen_of_tensorEqv h)

private structure OneZigzag {S : Type u} [Semigroup S] (U : Subsemigroup S) (d : S) : Type u where
  length : ℕ
  length_pos : 0 < length
  u : Fin (2 * length + 1) → S
  x : Fin length → WithOne S
  y : Fin length → WithOne S
  u_mem : ∀ i, u i ∈ U
  eq_start : (d : WithOne S) = (u ⟨0, Nat.zero_lt_succ _⟩ : WithOne S) * y ⟨0, length_pos⟩
  eq_u0 : (u ⟨0, Nat.zero_lt_succ _⟩ : WithOne S) = x ⟨0, length_pos⟩ * u ⟨1, by omega⟩
  eq_right : ∀ i : ℕ, (hi : i + 1 < length) →
    (u ⟨2 * i + 1, by omega⟩ : WithOne S) * y ⟨i, by omega⟩ =
      (u ⟨2 * i + 2, by omega⟩ : WithOne S) * y ⟨i + 1, hi⟩
  eq_left : ∀ i : ℕ, (hi : i + 1 < length) →
    x ⟨i, by omega⟩ * (u ⟨2 * i + 2, by omega⟩ : WithOne S) =
      x ⟨i + 1, hi⟩ * (u ⟨2 * i + 3, by omega⟩ : WithOne S)
  eq_right_end :
    (u ⟨2 * (length - 1) + 1, by have := length_pos; omega⟩ : WithOne S) *
      y ⟨length - 1, Nat.sub_lt length_pos zero_lt_one⟩ =
    (u ⟨2 * length, by omega⟩ : WithOne S)
  eq_end :
    x ⟨length - 1, Nat.sub_lt length_pos zero_lt_one⟩ *
      (u ⟨2 * length, by omega⟩ : WithOne S) = (d : WithOne S)

private inductive AltChain {S : Type u} [Semigroup S] (U : Subsemigroup S) :
    ℕ → WithOne S × WithOne S → WithOne S × WithOne S → Prop
  | base {p q : WithOne S × WithOne S} : moveR U p q → AltChain U 0 p q
  | step {n : ℕ} {p q r s : WithOne S × WithOne S} :
      moveR U p q → moveL U q r → AltChain U n r s → AltChain U (n + 1) p s

private lemma chain_odd_alt {S : Type u} [Semigroup S] {U : Subsemigroup S} :
    ∀ (n : ℕ) {p q : WithOne S × WithOne S},
      ChainStep U n p q →
      p ≠ q →
      (∀ {p₁} {k : ℕ}, n = k + 1 → moveL U p p₁ → ChainStep U k p₁ q → False) →
      (∀ k < n, ¬ ChainStep U k p q) →
      (∀ r, ¬ moveL U r q) →
      ∃ m : ℕ, n = 2 * m + 1 ∧ AltChain U m p q
  | 0, _, _, hc, hpq, _, _, _ => by
    cases hc
    exact (hpq rfl).elim
  | 1, _, _, hc, _, hnotL, _, _ => by
    rcases hc with _ | ⟨hstep, hrest⟩
    cases hrest
    rcases hstep with hR | hL
    · exact ⟨0, rfl, AltChain.base hR⟩
    · exact (hnotL rfl hL (ChainStep.zero _)).elim
  | 2, _, _, hc, _, hnotL, hmin, hnq => by
    rcases hc with _ | ⟨h1, hrest1⟩
    rcases hrest1 with _ | ⟨h2, hrest2⟩
    cases hrest2
    rcases h1 with hR1 | hL1
    · rcases h2 with hR2 | hL2
      · exact (hmin 1 (by omega)
          (ChainStep.succ (Or.inl (moveR_trans hR1 hR2)) (ChainStep.zero _))).elim
      · exact (hnq _ hL2).elim
    · exact (hnotL rfl hL1 (ChainStep.succ h2 (ChainStep.zero _))).elim
  | n + 3, p, q, hc, _, hnotL, hmin, hnq => by
    rcases hc with _ | ⟨h1, hrest1⟩
    rcases hrest1 with _ | ⟨h2, hrest2⟩
    rcases h1 with hR1 | hL1
    · rcases h2 with hR2 | hL2
      · exact (hmin (n + 2) (by omega) (ChainStep.succ (Or.inl (moveR_trans hR1 hR2)) hrest2)).elim
      · rcases hrest2 with _ | ⟨h3, hrest3⟩
        rename_i p₁ p₂ p₃
        rcases h3 with hR3 | hL3
        · have hp₂q : p₂ ≠ q := by
            intro h
            subst h
            exact hmin 2 (by omega)
              (ChainStep.succ (Or.inl hR1) (ChainStep.succ (Or.inr hL2) (ChainStep.zero _)))
          have hnotL₂ : ∀ {p' : WithOne S × WithOne S} {k : ℕ},
              n + 1 = k + 1 → moveL U p₂ p' → ChainStep U k p' q → False := by
            intro p' k hk hLp' hck
            exact hmin (k + 2) (by omega)
              (ChainStep.succ (Or.inl hR1) (ChainStep.succ (Or.inr (moveL_trans hL2 hLp')) hck))
          have hmin₂ : ∀ k < n + 1, ¬ ChainStep U k p₂ q := fun k hk hck ↦
            hmin (k + 2) (by omega)
              (ChainStep.succ (Or.inl hR1) (ChainStep.succ (Or.inr hL2) hck))
          obtain ⟨m, hm, halt⟩ :=
            chain_odd_alt (n + 1) (ChainStep.succ (Or.inl hR3) hrest3) hp₂q hnotL₂ hmin₂ hnq
          exact ⟨m + 1, by omega, AltChain.step hR1 hL2 halt⟩
        · exact (hmin (n + 2) (by omega)
            (ChainStep.succ (Or.inl hR1)
              (ChainStep.succ (Or.inr (moveL_trans hL2 hL3)) hrest3))).elim
    · exact (hnotL rfl hL1 (ChainStep.succ h2 hrest2)).elim

private structure AltTail {S : Type u} [Semigroup S] (U : Subsemigroup S)
    (d : S) (k : ℕ) (x : WithOne S) (y : WithOne S) (u₀ : S) : Type u where
  u : Fin (2 * k + 2) → S
  xSeq : Fin (k + 1) → WithOne S
  ySeq : Fin (k + 1) → WithOne S
  u_mem : ∀ j, u j ∈ U
  u_zero : u ⟨0, Nat.zero_lt_succ _⟩ = u₀
  x_zero : xSeq ⟨0, Nat.zero_lt_succ _⟩ = x
  y_zero : ySeq ⟨0, Nat.zero_lt_succ _⟩ = y
  eq_right : ∀ j : ℕ, (hj : j < k) →
    (u ⟨2 * j, by omega⟩ : WithOne S) * ySeq ⟨j, by omega⟩ =
      (u ⟨2 * j + 1, by omega⟩ : WithOne S) * ySeq ⟨j + 1, by omega⟩
  eq_left : ∀ j : ℕ, (hj : j < k) →
    xSeq ⟨j, by omega⟩ * (u ⟨2 * j + 1, by omega⟩ : WithOne S) =
      xSeq ⟨j + 1, by omega⟩ * (u ⟨2 * j + 2, by omega⟩ : WithOne S)
  eq_right_end :
    (u ⟨2 * k, by omega⟩ : WithOne S) * ySeq ⟨k, Nat.lt_succ_self k⟩ =
      (u ⟨2 * k + 1, by omega⟩ : WithOne S)
  eq_end :
    xSeq ⟨k, Nat.lt_succ_self k⟩ * (u ⟨2 * k + 1, by omega⟩ : WithOne S) = (d : WithOne S)

private lemma altTail_of_altChain {S : Type u} [Semigroup S] {U : Subsemigroup S} {d : S} :
    ∀ (k : ℕ) {x y : WithOne S} {u₀ : S}, u₀ ∈ U →
      AltChain U k (x, (u₀ : WithOne S) * y) ((d : WithOne S), 1) →
      Nonempty (AltTail U d k x y u₀)
  | 0, x, y, u₀, hu₀, AltChain.base hR => by
    rcases hR with ⟨a, b, u_end, hu_end, hp, hq⟩
    have hax : a = x := (congrArg Prod.fst hp).symm
    have hy : (u₀ : WithOne S) * y = (u_end : WithOne S) * b := congrArg Prod.snd hp
    have hb : b = 1 := (congrArg Prod.snd hq).symm
    have hd : a * (u_end : WithOne S) = (d : WithOne S) := (congrArg Prod.fst hq).symm
    rw [hb, mul_one] at hy
    rw [hax] at hd
    refine ⟨{
      u := fun i ↦ if i.1 = 0 then u₀ else u_end
      xSeq := fun _ ↦ x
      ySeq := fun _ ↦ y
      u_mem := fun i ↦ by
        by_cases h : i.1 = 0
        · simp only [h, ↓reduceIte]; exact hu₀
        · simp only [h, ↓reduceIte]; exact hu_end
      u_zero := rfl
      x_zero := rfl
      y_zero := rfl
      eq_right := fun _ hj ↦ (Nat.not_lt_zero _ hj).elim
      eq_left := fun _ hj ↦ (Nat.not_lt_zero _ hj).elim
      eq_right_end := hy
      eq_end := hd
    }⟩
  | k + 1, x, y, u₀, hu₀, AltChain.step hR hL halt => by
    rcases hR with ⟨a₁, b₁, u_even, hu_even, hp₁, hq₁⟩
    rcases hL with ⟨a₂, b₂, u_odd, hu_odd, hq₂, hq₁'⟩
    have ha₁ : a₁ = x := (congrArg Prod.fst hp₁).symm
    have hy_step : (u₀ : WithOne S) * y = (u_even : WithOne S) * b₁ := congrArg Prod.snd hp₁
    have hq_eq : (a₁ * (u_even : WithOne S), b₁) = (a₂ * (u_odd : WithOne S), b₂) :=
      hq₁.symm.trans hq₁'
    have hx_step : x * (u_even : WithOne S) = a₂ * (u_odd : WithOne S) := by
      rw [← ha₁]; exact congrArg Prod.fst hq_eq
    have hb_eq : b₁ = b₂ := congrArg Prod.snd hq_eq
    rw [← hb_eq] at hq₂
    rw [hq₂] at halt
    obtain ⟨tail⟩ := altTail_of_altChain k hu_odd halt
    refine ⟨{
      u := Fin.cons u₀ (Fin.cons u_even tail.u)
      xSeq := Fin.cons x tail.xSeq
      ySeq := Fin.cons y tail.ySeq
      u_mem := fun i ↦ Fin.cases hu₀ (fun j ↦ Fin.cases hu_even tail.u_mem j) i
      u_zero := rfl
      x_zero := rfl
      y_zero := rfl
      eq_right := fun j hj ↦ by
        rcases j with _ | j
        · change (u₀ : WithOne S) * y = (u_even : WithOne S) * tail.ySeq ⟨0, Nat.zero_lt_succ k⟩
          rw [tail.y_zero]
          exact hy_step
        · exact tail.eq_right j (Nat.succ_lt_succ_iff.mp hj)
      eq_left := fun j hj ↦ by
        rcases j with _ | j
        · change x * (u_even : WithOne S) =
            tail.xSeq ⟨0, Nat.zero_lt_succ k⟩ * (tail.u ⟨0, Nat.zero_lt_succ _⟩ : WithOne S)
          rw [tail.x_zero, tail.u_zero]
          exact hx_step
        · exact tail.eq_left j (Nat.succ_lt_succ_iff.mp hj)
      eq_right_end := tail.eq_right_end
      eq_end := tail.eq_end
    }⟩

private lemma oneZigzag_of_altChain {S : Type u} [Semigroup S] {U : Subsemigroup S} {d : S}
    (hdU : d ∉ U) :
    ∀ {m : ℕ}, AltChain U m (1, (d : WithOne S)) ((d : WithOne S), 1) →
      Nonempty (OneZigzag U d)
  | 0, AltChain.base hR => by
    rcases hR with ⟨a, b, u₀, hu₀, hp, hq⟩
    have ha : a = 1 := (congrArg Prod.fst hp).symm
    have hb : b = 1 := (congrArg Prod.snd hq).symm
    have hd : (d : WithOne S) = (u₀ : WithOne S) * b := congrArg Prod.snd hp
    rw [hb, mul_one] at hd
    exact (hdU (WithOne.coe_injective hd ▸ hu₀)).elim
  | k + 1, AltChain.step hR hL halt => by
    rcases hR with ⟨a₁, y₀, u₀, hu₀, hp₁, hq₁⟩
    rcases hL with ⟨x₀, b₂, u₁, hu₁, hq₂, hq₁'⟩
    have ha₁ : a₁ = 1 := (congrArg Prod.fst hp₁).symm
    have hd_start : (d : WithOne S) = (u₀ : WithOne S) * y₀ := congrArg Prod.snd hp₁
    have hq_eq : (a₁ * (u₀ : WithOne S), y₀) = (x₀ * (u₁ : WithOne S), b₂) :=
      hq₁.symm.trans hq₁'
    have hu₀_eq : (u₀ : WithOne S) = x₀ * (u₁ : WithOne S) := by
      have h := congrArg Prod.fst hq_eq
      rwa [ha₁, one_mul] at h
    have hb₂ : y₀ = b₂ := congrArg Prod.snd hq_eq
    rw [← hb₂] at hq₂
    rw [hq₂] at halt
    obtain ⟨tail⟩ := altTail_of_altChain k hu₁ halt
    refine ⟨{
      length := k + 1
      length_pos := Nat.zero_lt_succ k
      u := Fin.cons u₀ tail.u
      x := tail.xSeq
      y := tail.ySeq
      u_mem := fun i ↦ Fin.cases hu₀ tail.u_mem i
      eq_start := by
        change (d : WithOne S) = (u₀ : WithOne S) * tail.ySeq ⟨0, Nat.zero_lt_succ k⟩
        rw [tail.y_zero]
        exact hd_start
      eq_u0 := by
        change (u₀ : WithOne S) = tail.xSeq ⟨0, Nat.zero_lt_succ k⟩ *
          (tail.u ⟨0, Nat.zero_lt_succ _⟩ : WithOne S)
        rw [tail.x_zero, tail.u_zero]
        exact hu₀_eq
      eq_right := fun i hi ↦ tail.eq_right i (Nat.succ_lt_succ_iff.mp hi)
      eq_left := fun i hi ↦ tail.eq_left i (Nat.succ_lt_succ_iff.mp hi)
      eq_right_end := tail.eq_right_end
      eq_end := tail.eq_end
    }⟩

private lemma oneZigzag_prefix_eq {S : Type*} [Semigroup S] {U : Subsemigroup S} {d : S}
    (oz : OneZigzag U d) : ∀ i : ℕ, (hi : i < oz.length) →
      oz.x ⟨i, hi⟩ * (oz.u ⟨2 * i + 1, by omega⟩ : WithOne S) * oz.y ⟨i, hi⟩ = (d : WithOne S)
  | 0, hi => by
    calc oz.x ⟨0, hi⟩ * (oz.u ⟨1, by omega⟩ : WithOne S) * oz.y ⟨0, hi⟩
        = (oz.u ⟨0, Nat.zero_lt_succ _⟩ : WithOne S) * oz.y ⟨0, oz.length_pos⟩ := by
          rw [← oz.eq_u0]
      _ = (d : WithOne S) := oz.eq_start.symm
  | i + 1, hi => by
    have hi0 : i < oz.length := Nat.lt_of_succ_lt hi
    calc oz.x ⟨i + 1, hi⟩ * (oz.u ⟨2 * (i + 1) + 1, by omega⟩ : WithOne S) * oz.y ⟨i + 1, hi⟩
        = (oz.x ⟨i + 1, hi⟩ * (oz.u ⟨2 * i + 3, by omega⟩ : WithOne S)) * oz.y ⟨i + 1, hi⟩ := rfl
      _ = (oz.x ⟨i, hi0⟩ * (oz.u ⟨2 * i + 2, by omega⟩ : WithOne S)) * oz.y ⟨i + 1, hi⟩ := by
          rw [← oz.eq_left i hi]
      _ = oz.x ⟨i, hi0⟩ * ((oz.u ⟨2 * i + 2, by omega⟩ : WithOne S) * oz.y ⟨i + 1, hi⟩) :=
          mul_assoc _ _ _
      _ = oz.x ⟨i, hi0⟩ * ((oz.u ⟨2 * i + 1, by omega⟩ : WithOne S) * oz.y ⟨i, hi0⟩) := by
          rw [← oz.eq_right i hi]
      _ = oz.x ⟨i, hi0⟩ * (oz.u ⟨2 * i + 1, by omega⟩ : WithOne S) * oz.y ⟨i, hi0⟩ :=
          (mul_assoc _ _ _).symm
      _ = (d : WithOne S) := oneZigzag_prefix_eq oz i hi0

private lemma OneZigzag.u_eq {S : Type u} [Semigroup S] {U : Subsemigroup S} {d : S}
    (oz : OneZigzag U d) {i j : Fin (2 * oz.length + 1)} (h : i.1 = j.1) : oz.u i = oz.u j :=
  congrArg oz.u (Fin.ext h)

private lemma OneZigzag.x_eq {S : Type u} [Semigroup S] {U : Subsemigroup S} {d : S}
    (oz : OneZigzag U d) {i j : Fin oz.length} (h : i.1 = j.1) : oz.x i = oz.x j :=
  congrArg oz.x (Fin.ext h)

private lemma OneZigzag.y_eq {S : Type u} [Semigroup S] {U : Subsemigroup S} {d : S}
    (oz : OneZigzag U d) {i j : Fin oz.length} (h : i.1 = j.1) : oz.y i = oz.y j :=
  congrArg oz.y (Fin.ext h)

private def oneZigzagDropPrefix {S : Type u} [Semigroup S] {U : Subsemigroup S} {d : S}
    (oz : OneZigzag U d) (r : ℕ) (hr : r < oz.length)
    (hstart : (d : WithOne S) = (oz.u ⟨2 * r, by omega⟩ : WithOne S) * oz.y ⟨r, hr⟩)
    (hu0 : (oz.u ⟨2 * r, by omega⟩ : WithOne S) =
      oz.x ⟨r, hr⟩ * (oz.u ⟨2 * r + 1, by omega⟩ : WithOne S)) :
    OneZigzag U d where
  length := oz.length - r
  length_pos := Nat.sub_pos_of_lt hr
  u i := oz.u ⟨2 * r + i.1, by omega⟩
  x i := oz.x ⟨r + i.1, by omega⟩
  y i := oz.y ⟨r + i.1, by omega⟩
  u_mem _ := oz.u_mem _
  eq_start := hstart
  eq_u0 := hu0
  eq_right i hi := by
    dsimp only
    rw [oz.u_eq (i := ⟨2 * r + (2 * i + 1), by omega⟩) (j := ⟨2 * (r + i) + 1, by omega⟩)
          (by dsimp only; omega),
        oz.u_eq (i := ⟨2 * r + (2 * i + 2), by omega⟩) (j := ⟨2 * (r + i) + 2, by omega⟩)
          (by dsimp only; omega),
        oz.y_eq (i := ⟨r + (i + 1), by omega⟩) (j := ⟨r + i + 1, by omega⟩)
          (by dsimp only; omega)]
    exact oz.eq_right (r + i) (by omega)
  eq_left i hi := by
    dsimp only
    rw [oz.u_eq (i := ⟨2 * r + (2 * i + 2), by omega⟩) (j := ⟨2 * (r + i) + 2, by omega⟩)
          (by dsimp only; omega),
        oz.x_eq (i := ⟨r + (i + 1), by omega⟩) (j := ⟨r + i + 1, by omega⟩)
          (by dsimp only; omega),
        oz.u_eq (i := ⟨2 * r + (2 * i + 3), by omega⟩) (j := ⟨2 * (r + i) + 3, by omega⟩)
          (by dsimp only; omega)]
    exact oz.eq_left (r + i) (by omega)
  eq_right_end := by
    dsimp only
    rw [oz.u_eq (i := ⟨2 * r + (2 * (oz.length - r - 1) + 1), by omega⟩)
          (j := ⟨2 * (oz.length - 1) + 1, by omega⟩) (by dsimp only; omega),
        oz.y_eq (i := ⟨r + (oz.length - r - 1), by omega⟩)
          (j := ⟨oz.length - 1, by omega⟩) (by dsimp only; omega),
        oz.u_eq (i := ⟨2 * r + 2 * (oz.length - r), by omega⟩)
          (j := ⟨2 * oz.length, by omega⟩) (by dsimp only; omega)]
    exact oz.eq_right_end
  eq_end := by
    dsimp only
    rw [oz.x_eq (i := ⟨r + (oz.length - r - 1), by omega⟩)
          (j := ⟨oz.length - 1, by omega⟩) (by dsimp only; omega),
        oz.u_eq (i := ⟨2 * r + 2 * (oz.length - r), by omega⟩)
          (j := ⟨2 * oz.length, by omega⟩) (by dsimp only; omega)]
    exact oz.eq_end

private def oneZigzagTakePrefix {S : Type u} [Semigroup S] {U : Subsemigroup S} {d : S}
    (oz : OneZigzag U d) (s : ℕ) (hs : 0 < s) (hslt : s < oz.length)
    (hy : oz.y ⟨s, hslt⟩ = 1) :
    OneZigzag U d where
  length := s
  length_pos := hs
  u i := oz.u ⟨i.1, by omega⟩
  x i := oz.x ⟨i.1, by omega⟩
  y i := oz.y ⟨i.1, by omega⟩
  u_mem _ := oz.u_mem _
  eq_start := oz.eq_start
  eq_u0 := oz.eq_u0
  eq_right i hi := oz.eq_right i (by omega)
  eq_left i hi := oz.eq_left i (by omega)
  eq_right_end := by
    dsimp only
    let k := s - 1
    have hsk : k + 1 = s := Nat.sub_add_cancel hs
    have h1 := oz.eq_right k (by omega)
    have hy1 : oz.y ⟨k + 1, by omega⟩ = 1 := by
      rw [oz.y_eq (i := ⟨k + 1, by omega⟩) (j := ⟨s, hslt⟩) hsk]
      exact hy
    rw [hy1, mul_one] at h1
    rw [oz.u_eq (i := ⟨2 * (s - 1) + 1, by omega⟩) (j := ⟨2 * k + 1, by omega⟩) rfl,
        oz.y_eq (i := ⟨s - 1, by omega⟩) (j := ⟨k, by omega⟩) rfl,
        oz.u_eq (i := ⟨2 * s, by omega⟩) (j := ⟨2 * k + 2, by omega⟩) (by dsimp only; omega)]
    exact h1
  eq_end := by
    dsimp only
    let k := s - 1
    have hsk : k + 1 = s := Nat.sub_add_cancel hs
    have h1 := oz.eq_left k (by omega)
    have h2 := oneZigzag_prefix_eq oz s hslt
    rw [hy, mul_one] at h2
    rw [oz.x_eq (i := ⟨s - 1, by omega⟩) (j := ⟨k, by omega⟩) rfl,
        oz.u_eq (i := ⟨2 * s, by omega⟩) (j := ⟨2 * k + 2, by omega⟩) (by dsimp only; omega),
        h1,
        oz.x_eq (i := ⟨k + 1, by omega⟩) (j := ⟨s, hslt⟩) hsk,
        oz.u_eq (i := ⟨2 * k + 3, by omega⟩) (j := ⟨2 * s + 1, by omega⟩) (by dsimp only; omega)]
    exact h2

private lemma isZigzag_of_oneZigzag {S : Type u} [Semigroup S] {U : Subsemigroup S} {d : S}
    (hdU : d ∉ U) :
    ∀ (m : ℕ) (oz : OneZigzag U d), oz.length = m → IsZigzag U d := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro oz hm
    by_cases hx : ∀ i : Fin oz.length, oz.x i ≠ 1
    · by_cases hy : ∀ i : Fin oz.length, oz.y i ≠ 1
      · refine ⟨{
          length := oz.length
          length_pos := oz.length_pos
          u := oz.u
          x := fun i ↦ (oz.x i).unone (hx i)
          y := fun i ↦ (oz.y i).unone (hy i)
          u_mem := oz.u_mem
          eq_start := WithOne.coe_injective <| by
            rw [WithOne.coe_mul, WithOne.coe_unone (hy _)]
            exact oz.eq_start
          eq_u0 := WithOne.coe_injective <| by
            rw [WithOne.coe_mul, WithOne.coe_unone (hx _)]
            exact oz.eq_u0
          eq_right := fun i hi ↦ WithOne.coe_injective <| by
            rw [WithOne.coe_mul, WithOne.coe_mul, WithOne.coe_unone (hy _),
              WithOne.coe_unone (hy _)]
            exact oz.eq_right i hi
          eq_left := fun i hi ↦ WithOne.coe_injective <| by
            rw [WithOne.coe_mul, WithOne.coe_mul, WithOne.coe_unone (hx _),
              WithOne.coe_unone (hx _)]
            exact oz.eq_left i hi
          eq_right_end := WithOne.coe_injective <| by
            rw [WithOne.coe_mul, WithOne.coe_unone (hy _)]
            exact oz.eq_right_end
          eq_end := WithOne.coe_injective <| by
            rw [WithOne.coe_mul, WithOne.coe_unone (hx _)]
            exact oz.eq_end
        }⟩
      · push Not at hy
        obtain ⟨⟨s, hslt⟩, hys⟩ := hy
        by_cases hs0 : s = 0
        · subst hs0
          have hp := oneZigzag_prefix_eq oz 0 hslt
          rw [hys, mul_one, ← oz.eq_u0] at hp
          exact (hdU (WithOne.coe_injective hp ▸ oz.u_mem _)).elim
        · exact ih s (by omega)
            (oneZigzagTakePrefix oz s (Nat.pos_of_ne_zero hs0) hslt hys) rfl
    · push Not at hx
      obtain ⟨⟨r, hrlt⟩, hxr⟩ := hx
      by_cases hrend : r + 1 = oz.length
      · have hend := oz.eq_end
        have hxr' : oz.x ⟨oz.length - 1, Nat.sub_lt oz.length_pos zero_lt_one⟩ = 1 := by
          rw [oz.x_eq (i := ⟨oz.length - 1, _⟩) (j := ⟨r, hrlt⟩) (by dsimp only; omega)]
          exact hxr
        rw [hxr', one_mul] at hend
        exact (hdU (WithOne.coe_injective hend ▸ oz.u_mem _)).elim
      · rcases r with _ | j
        · have hu01 : (oz.u ⟨0, Nat.zero_lt_succ _⟩ : WithOne S) =
              (oz.u ⟨1, by omega⟩ : WithOne S) := by
            rw [oz.eq_u0, hxr, one_mul]
          have hstart1 : (d : WithOne S) =
              (oz.u ⟨2, by omega⟩ : WithOne S) * oz.y ⟨1, by omega⟩ := by
            rw [oz.eq_start, hu01, oz.eq_right 0 (by omega)]
          have hu23 : (oz.u ⟨2, by omega⟩ : WithOne S) =
              oz.x ⟨1, by omega⟩ * (oz.u ⟨3, by omega⟩ : WithOne S) := by
            have h := oz.eq_left 0 (by omega)
            rwa [hxr, one_mul] at h
          exact ih (oz.length - 1) (by have := oz.length_pos; omega)
            (oneZigzagDropPrefix oz 1 (by omega) hstart1 hu23) rfl
        · have hstart2 : (d : WithOne S) =
              (oz.u ⟨2 * (j + 2), by omega⟩ : WithOne S) * oz.y ⟨j + 2, by omega⟩ := by
            have hp := oneZigzag_prefix_eq oz j (by omega)
            have hl := oz.eq_left j (by omega)
            rw [hxr, one_mul] at hl
            have hr := oz.eq_right (j + 1) (by omega)
            calc (d : WithOne S)
                = oz.x ⟨j, by omega⟩ *
                    ((oz.u ⟨2 * j + 1, by omega⟩ : WithOne S) * oz.y ⟨j, by omega⟩) := by
                  rw [← mul_assoc]; exact hp.symm
              _ = (oz.x ⟨j, by omega⟩ * (oz.u ⟨2 * j + 2, by omega⟩ : WithOne S)) *
                    oz.y ⟨j + 1, by omega⟩ := by
                  rw [oz.eq_right j (by omega), ← mul_assoc]
              _ = (oz.u ⟨2 * (j + 1) + 1, by omega⟩ : WithOne S) *
                    oz.y ⟨j + 1, by omega⟩ := by
                  rw [hl, oz.u_eq (i := ⟨2 * j + 3, by omega⟩)
                    (j := ⟨2 * (j + 1) + 1, by omega⟩) (by dsimp only; omega)]
              _ = (oz.u ⟨2 * (j + 2), by omega⟩ : WithOne S) * oz.y ⟨j + 2, by omega⟩ := by
                  rw [hr, oz.u_eq (i := ⟨2 * (j + 1) + 2, by omega⟩)
                    (j := ⟨2 * (j + 2), by omega⟩) (by dsimp only; omega),
                    oz.y_eq (i := ⟨j + 1 + 1, by omega⟩) (j := ⟨j + 2, by omega⟩) rfl]
          have hu_next : (oz.u ⟨2 * (j + 2), by omega⟩ : WithOne S) =
              oz.x ⟨j + 2, by omega⟩ * (oz.u ⟨2 * (j + 2) + 1, by omega⟩ : WithOne S) := by
            have hl := oz.eq_left (j + 1) (by omega)
            rw [hxr, one_mul] at hl
            rw [oz.u_eq (i := ⟨2 * (j + 2), by omega⟩)
                  (j := ⟨2 * (j + 1) + 2, by omega⟩) (by dsimp only; omega),
                hl,
                oz.x_eq (i := ⟨j + 1 + 1, by omega⟩) (j := ⟨j + 2, by omega⟩) rfl,
                oz.u_eq (i := ⟨2 * (j + 1) + 3, by omega⟩)
                  (j := ⟨2 * (j + 2) + 1, by omega⟩) (by dsimp only; omega)]
          exact ih (oz.length - (j + 2)) (by have := oz.length_pos; omega)
            (oneZigzagDropPrefix oz (j + 2) (by omega) hstart2 hu_next) rfl

end IsbellConverse

/-- **Isbell's Zigzag Theorem**: an element `d ∈ S` lies in `dominion U` if and only if `d ∈ U`
or `d` admits a zigzag over `U` in `S`. -/
theorem mem_dominion_iff_isZigzag {S : Type u} [Semigroup S] {U : Subsemigroup S} {d : S} :
    d ∈ dominion U ↔ d ∈ U ∨ IsZigzag U d := by
  constructor
  · intro hd
    by_cases hdU : d ∈ U
    · exact Or.inl hdU
    · right
      classical
      have hex : ∃ n : ℕ, ChainStep U n (1, (d : WithOne S)) ((d : WithOne S), 1) :=
        exists_chainStep_of_tensorEqv (mem_dominion_imp_tensorEqv hd)
      let n := Nat.find hex
      have hchain : ChainStep U n (1, (d : WithOne S)) ((d : WithOne S), 1) := Nat.find_spec hex
      have hmin : ∀ k < n, ¬ ChainStep U k (1, (d : WithOne S)) ((d : WithOne S), 1) :=
        fun k hk ↦ Nat.find_min hex hk
      have hpq : (1, (d : WithOne S)) ≠ ((d : WithOne S), 1) :=
        fun h ↦ WithOne.one_ne_coe (congrArg Prod.fst h)
      have hnotL : ∀ {p₁ : WithOne S × WithOne S} {k : ℕ},
          n = k + 1 → moveL U (1, (d : WithOne S)) p₁ →
          ChainStep U k p₁ ((d : WithOne S), 1) → False :=
        fun _ hL _ ↦ not_moveL_one_left U d _ hL
      obtain ⟨m, _, halt⟩ :=
        chain_odd_alt n hchain hpq hnotL hmin (not_moveL_one_right U d)
      obtain ⟨oz⟩ := oneZigzag_of_altChain hdU halt
      exact isZigzag_of_oneZigzag hdU oz.length oz rfl
  · rintro (hdU | hz)
    · exact mem_dominion_of_mem hdU
    · exact hz.mem_dominion

/-- Elements in `dominion U` are equalized by every pair of semigroup homomorphisms
`f, g : S →ₙ* T` into an arbitrary semigroup `T : Type v` that agree on `U`. -/
theorem eq_of_mem_dominion {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    {U : Subsemigroup S} {d : S} (hd : d ∈ dominion U) (f g : S →ₙ* T)
    (hfg : ∀ u ∈ U, f u = g u) : f d = g d := by
  rcases mem_dominion_iff_isZigzag.mp hd with hdU | hz
  · exact hfg d hdU
  · obtain ⟨z⟩ := hz
    exact z.hom_eq f g hfg

end ZigzagsAndIsbell

end Semigroup

namespace Subsemigroup

open Semigroup

/-- Semigroup homomorphisms map dominions into the dominion of the image. -/
theorem map_dominion_le {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (φ : S →ₙ* T) (U : Subsemigroup S) :
    Subsemigroup.map φ (dominion U) ≤ dominion (Subsemigroup.map φ U) := by
  rintro _ ⟨d, hd, rfl⟩
  rw [mem_dominion_iff]
  intro R _ f g hfg
  exact eq_of_mem_dominion hd (f.comp φ) (g.comp φ) fun u hu ↦
    hfg (φ u) (Subsemigroup.mem_map_of_mem φ hu)

end Subsemigroup

namespace MulEquiv

open Semigroup

/-- Multiplicative equivalences commute with `Semigroup.dominion`. -/
@[simp] theorem map_dominion {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (U : Subsemigroup S) :
    Subsemigroup.map (e : S →ₙ* T) (dominion U) = dominion (Subsemigroup.map (e : S →ₙ* T) U) := by
  refine le_antisymm (Subsemigroup.map_dominion_le (e : S →ₙ* T) U) fun y hy ↦ ?_
  have h1 : e.symm y ∈
      Subsemigroup.map (e.symm : T →ₙ* S) (dominion (Subsemigroup.map (e : S →ₙ* T) U)) :=
    Subsemigroup.mem_map_of_mem (e.symm : T →ₙ* S) hy
  have h2 := Subsemigroup.map_dominion_le (e.symm : T →ₙ* S) (Subsemigroup.map (e : S →ₙ* T) U) h1
  have hmap : Subsemigroup.map (e.symm : T →ₙ* S) (Subsemigroup.map (e : S →ₙ* T) U) = U := by
    ext x
    change (∃ z, (∃ w ∈ U, e w = z) ∧ e.symm z = x) ↔ x ∈ U
    refine ⟨?_, fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rwa [e.symm_apply_apply]
  rw [hmap] at h2
  exact ⟨e.symm y, h2, e.apply_symm_apply y⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsClosedSubsemigroup`. -/
theorem isClosedSubsemigroup_map_iff {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (U : Subsemigroup S) :
    IsClosedSubsemigroup (Subsemigroup.map (e : S →ₙ* T) U) ↔ IsClosedSubsemigroup U := by
  rw [IsClosedSubsemigroup, IsClosedSubsemigroup, ← e.map_dominion]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg _ h⟩
  ext x
  have hx := SetLike.ext_iff.mp h (e x)
  change (∃ y ∈ dominion U, e y = e x) ↔ (∃ y ∈ U, e y = e x) at hx
  simpa only [e.injective.eq_iff, exists_eq_right] using hx

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsSaturatedSubsemigroup`. -/
theorem isSaturatedSubsemigroup_map_iff {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (U : Subsemigroup S) :
    IsSaturatedSubsemigroup (Subsemigroup.map (e : S →ₙ* T) U) ↔ IsSaturatedSubsemigroup U := by
  rw [IsSaturatedSubsemigroup, IsSaturatedSubsemigroup, ← e.map_dominion]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x
    simp only [Subsemigroup.mem_top, iff_true]
    have hx : e x ∈ Subsemigroup.map (e : S →ₙ* T) (dominion U) := by rw [h]; trivial
    rcases Subsemigroup.mem_map.mp hx with ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy
  · rw [h]
    ext y
    simp only [Subsemigroup.mem_map, Subsemigroup.mem_top, true_and, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩

end MulEquiv

namespace Semigroup

/-! ### 3. Absolute Closure of Groups and Closure of Order-Preserving Transformations -/

section Applications

/-- Every group is an absolutely closed semigroup (`Isbell 1966`): any injective semigroup
homomorphism `f : G →ₙ* S` from a group `G` into a semigroup `S` has closed image. -/
theorem Group.isAbsolutelyClosed (G : Type u) [Group G] : IsAbsolutelyClosed G := by
  intro S _ f _
  rw [isClosedSubsemigroup_iff]
  intro d hd
  rcases mem_dominion_iff_isZigzag.mp hd with hdU | hz
  · exact hdU
  · obtain ⟨z⟩ := hz
    choose g hg using fun i : Fin (2 * z.length + 1) ↦
      (Subsemigroup.mem_map.mp (z.u_mem i))
    have hprefix : ∀ i : ℕ, (hi : i < z.length) →
        ∃ a : G, z.x ⟨i, hi⟩ * f (g ⟨2 * i + 1, by omega⟩) = f a := by
      intro i
      induction i with
      | zero =>
        intro hi
        refine ⟨g ⟨0, Nat.zero_lt_succ _⟩, ?_⟩
        rw [(hg ⟨1, by omega⟩).2, ← z.eq_u0, (hg ⟨0, Nat.zero_lt_succ _⟩).2]
      | succ i ih =>
        intro hi
        obtain ⟨a, ha⟩ := ih (Nat.lt_of_succ_lt hi)
        let b1 := g ⟨2 * i + 1, by omega⟩
        let b2 := g ⟨2 * i + 2, by omega⟩
        refine ⟨a * (b1⁻¹ * b2), ?_⟩
        have hidx : z.u ⟨2 * (i + 1) + 1, by omega⟩ = z.u ⟨2 * i + 3, by omega⟩ := rfl
        calc z.x ⟨i + 1, hi⟩ * f (g ⟨2 * (i + 1) + 1, by omega⟩)
            = z.x ⟨i + 1, hi⟩ * z.u ⟨2 * i + 3, by omega⟩ := by
              rw [(hg ⟨2 * (i + 1) + 1, by omega⟩).2, hidx]
          _ = z.x ⟨i, Nat.lt_of_succ_lt hi⟩ * z.u ⟨2 * i + 2, by omega⟩ :=
              (z.eq_left i hi).symm
          _ = z.x ⟨i, Nat.lt_of_succ_lt hi⟩ * f (b1 * (b1⁻¹ * b2)) := by
              rw [mul_inv_cancel_left]; rw [(hg ⟨2 * i + 2, by omega⟩).2]
          _ = (z.x ⟨i, Nat.lt_of_succ_lt hi⟩ * f b1) * f (b1⁻¹ * b2) := by
              rw [map_mul, ← mul_assoc]
          _ = f a * f (b1⁻¹ * b2) := by rw [ha]
          _ = f (a * (b1⁻¹ * b2)) := (map_mul f _ _).symm
    let m1 := z.length - 1
    have hm1 : m1 < z.length := Nat.sub_lt z.length_pos zero_lt_one
    obtain ⟨a, ha⟩ := hprefix m1 hm1
    let b := g ⟨2 * m1 + 1, by omega⟩
    let c := g ⟨2 * z.length, by omega⟩
    refine Subsemigroup.mem_map.mpr ⟨a * b⁻¹ * c, Subsemigroup.mem_top _, ?_⟩
    have hbc : f b * z.y ⟨m1, hm1⟩ = f c := by
      rw [(hg ⟨2 * m1 + 1, by omega⟩).2, (hg ⟨2 * z.length, by omega⟩).2]
      exact z.eq_right_end
    calc f (a * b⁻¹ * c)
        = f (a * b⁻¹) * f c := map_mul f _ _
      _ = f (a * b⁻¹) * (f b * z.y ⟨m1, hm1⟩) := by rw [hbc]
      _ = (f (a * b⁻¹) * f b) * z.y ⟨m1, hm1⟩ := (mul_assoc _ _ _).symm
      _ = f ((a * b⁻¹) * b) * z.y ⟨m1, hm1⟩ := by rw [← map_mul f]
      _ = f a * z.y ⟨m1, hm1⟩ := by rw [inv_mul_cancel_right]
      _ = (z.x ⟨m1, hm1⟩ * f b) * z.y ⟨m1, hm1⟩ := by rw [ha]
      _ = z.x ⟨m1, hm1⟩ * (z.u ⟨2 * m1 + 1, by omega⟩ * z.y ⟨m1, hm1⟩) := by
          rw [mul_assoc, (hg ⟨2 * m1 + 1, by omega⟩).2]
      _ = z.x ⟨m1, hm1⟩ * z.u ⟨2 * z.length, by omega⟩ := by rw [z.eq_right_end]
      _ = d := z.eq_end

/-- For any linearly ordered set `X`, the order-preserving transformation monoid
`Semigroup.orderPreserving X` is closed as a subsemigroup of `(Function.End X)ᵐᵒᵖ`. -/
theorem isClosedSubsemigroup_orderPreserving (X : Type u) [LinearOrder X] :
    IsClosedSubsemigroup (orderPreserving X).toSubsemigroup := by
  rw [isClosedSubsemigroup_iff]
  intro d hd
  by_cases hdU : d ∈ (orderPreserving X).toSubsemigroup
  · exact hdU
  · exfalso
    obtain ⟨z⟩ := (mem_dominion_iff_isZigzag.mp hd).resolve_left hdU
    have hnotmon : ¬ ∀ ⦃a b : X⦄, a ≤ b → d.unop a ≤ d.unop b := hdU
    push Not at hnotmon
    obtain ⟨a, b, hab, hba⟩ := hnotmon
    have hx_lt : ∀ i : ℕ, (hi : i < z.length) →
        (z.x ⟨i, hi⟩).unop a < (z.x ⟨i, hi⟩).unop b := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hu0_mon : Monotone (z.u ⟨0, Nat.zero_lt_succ _⟩).unop :=
          z.u_mem ⟨0, Nat.zero_lt_succ _⟩
        have hu0_le : (z.u ⟨0, Nat.zero_lt_succ _⟩).unop a ≤
            (z.u ⟨0, Nat.zero_lt_succ _⟩).unop b := hu0_mon hab
        have hu0_ne : (z.u ⟨0, Nat.zero_lt_succ _⟩).unop a ≠
            (z.u ⟨0, Nat.zero_lt_succ _⟩).unop b := by
          intro heq
          have hd_eq : d.unop a = d.unop b := by
            have hs1 := congrArg (fun α : (Function.End X)ᵐᵒᵖ ↦ α.unop a) z.eq_start
            have hs2 := congrArg (fun α : (Function.End X)ᵐᵒᵖ ↦ α.unop b) z.eq_start
            change d.unop a = (z.y ⟨0, z.length_pos⟩).unop
              ((z.u ⟨0, Nat.zero_lt_succ _⟩).unop a) at hs1
            change d.unop b = (z.y ⟨0, z.length_pos⟩).unop
              ((z.u ⟨0, Nat.zero_lt_succ _⟩).unop b) at hs2
            rw [hs1, hs2, heq]
          exact ne_of_gt hba hd_eq
        have hu0_lt : (z.u ⟨0, Nat.zero_lt_succ _⟩).unop a <
            (z.u ⟨0, Nat.zero_lt_succ _⟩).unop b := lt_of_le_of_ne hu0_le hu0_ne
        have hu1_lt : (z.u ⟨1, by omega⟩).unop ((z.x ⟨0, hi⟩).unop a) <
            (z.u ⟨1, by omega⟩).unop ((z.x ⟨0, hi⟩).unop b) := by
          have h1 := congrArg (fun α : (Function.End X)ᵐᵒᵖ ↦ α.unop a) z.eq_u0
          have h2 := congrArg (fun α : (Function.End X)ᵐᵒᵖ ↦ α.unop b) z.eq_u0
          change (z.u ⟨0, Nat.zero_lt_succ _⟩).unop a =
            (z.u ⟨1, by omega⟩).unop ((z.x ⟨0, z.length_pos⟩).unop a) at h1
          change (z.u ⟨0, Nat.zero_lt_succ _⟩).unop b =
            (z.u ⟨1, by omega⟩).unop ((z.x ⟨0, z.length_pos⟩).unop b) at h2
          rwa [← h1, ← h2]
        have hu1_mon : Monotone (z.u ⟨1, by omega⟩).unop := z.u_mem ⟨1, by omega⟩
        by_contra hle
        push Not at hle
        exact not_le_of_gt hu1_lt (hu1_mon hle)
      | succ i ih =>
        intro hi
        have hxi_le : (z.x ⟨i, Nat.lt_of_succ_lt hi⟩).unop a ≤
            (z.x ⟨i, Nat.lt_of_succ_lt hi⟩).unop b :=
          le_of_lt (ih (Nat.lt_of_succ_lt hi))
        have hu2_mon : Monotone (z.u ⟨2 * i + 2, by omega⟩).unop :=
          z.u_mem ⟨2 * i + 2, by omega⟩
        have hu3_le : (z.u ⟨2 * i + 3, by omega⟩).unop ((z.x ⟨i + 1, hi⟩).unop a) ≤
            (z.u ⟨2 * i + 3, by omega⟩).unop ((z.x ⟨i + 1, hi⟩).unop b) := by
          have hl1 := congrArg (fun α : (Function.End X)ᵐᵒᵖ ↦ α.unop a) (z.eq_left i hi)
          have hl2 := congrArg (fun α : (Function.End X)ᵐᵒᵖ ↦ α.unop b) (z.eq_left i hi)
          change (z.u ⟨2 * i + 2, by omega⟩).unop ((z.x ⟨i, Nat.lt_of_succ_lt hi⟩).unop a) =
            (z.u ⟨2 * i + 3, by omega⟩).unop ((z.x ⟨i + 1, hi⟩).unop a) at hl1
          change (z.u ⟨2 * i + 2, by omega⟩).unop ((z.x ⟨i, Nat.lt_of_succ_lt hi⟩).unop b) =
            (z.u ⟨2 * i + 3, by omega⟩).unop ((z.x ⟨i + 1, hi⟩).unop b) at hl2
          rw [← hl1, ← hl2]
          exact hu2_mon hxi_le
        have hu3_ne : (z.u ⟨2 * i + 3, by omega⟩).unop ((z.x ⟨i + 1, hi⟩).unop a) ≠
            (z.u ⟨2 * i + 3, by omega⟩).unop ((z.x ⟨i + 1, hi⟩).unop b) := by
          intro heq
          have hd_eq : d.unop a = d.unop b := by
            have hp1 := congrArg (fun α : (Function.End X)ᵐᵒᵖ ↦ α.unop a)
              (zigzag_prefix_eq z (i + 1) hi)
            have hp2 := congrArg (fun α : (Function.End X)ᵐᵒᵖ ↦ α.unop b)
              (zigzag_prefix_eq z (i + 1) hi)
            change (z.y ⟨i + 1, hi⟩).unop
              ((z.u ⟨2 * (i + 1) + 1, by omega⟩).unop ((z.x ⟨i + 1, hi⟩).unop a)) = d.unop a at hp1
            change (z.y ⟨i + 1, hi⟩).unop
              ((z.u ⟨2 * (i + 1) + 1, by omega⟩).unop ((z.x ⟨i + 1, hi⟩).unop b)) = d.unop b at hp2
            rw [← hp1, ← hp2]
            exact congrArg (z.y ⟨i + 1, hi⟩).unop heq
          exact ne_of_gt hba hd_eq
        have hu3_lt : (z.u ⟨2 * i + 3, by omega⟩).unop ((z.x ⟨i + 1, hi⟩).unop a) <
            (z.u ⟨2 * i + 3, by omega⟩).unop ((z.x ⟨i + 1, hi⟩).unop b) :=
          lt_of_le_of_ne hu3_le hu3_ne
        have hu3_mon : Monotone (z.u ⟨2 * i + 3, by omega⟩).unop :=
          z.u_mem ⟨2 * i + 3, by omega⟩
        by_contra hle
        push Not at hle
        exact not_le_of_gt hu3_lt (hu3_mon hle)
    let m1 := z.length - 1
    have hm1 : m1 < z.length := Nat.sub_lt z.length_pos zero_lt_one
    have hxm1_le : (z.x ⟨m1, hm1⟩).unop a ≤ (z.x ⟨m1, hm1⟩).unop b :=
      le_of_lt (hx_lt m1 hm1)
    have hu_end_mon : Monotone (z.u ⟨2 * z.length, by omega⟩).unop :=
      z.u_mem ⟨2 * z.length, by omega⟩
    have hd_le : d.unop a ≤ d.unop b := by
      have he1 := congrArg (fun α : (Function.End X)ᵐᵒᵖ ↦ α.unop a) z.eq_end
      have he2 := congrArg (fun α : (Function.End X)ᵐᵒᵖ ↦ α.unop b) z.eq_end
      change (z.u ⟨2 * z.length, by omega⟩).unop ((z.x ⟨m1, hm1⟩).unop a) = d.unop a at he1
      change (z.u ⟨2 * z.length, by omega⟩).unop ((z.x ⟨m1, hm1⟩).unop b) = d.unop b at he2
      rw [← he1, ← he2]
      exact hu_end_mon hxm1_le
    exact not_le_of_gt hba hd_le

end Applications

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- In `Multiplicative ℤ` (the additive group of integers written multiplicatively), the
subsemigroup of nonnegative elements has dominion equal to `⊤`, showing that neither finiteness nor
von Neumann regularity can be omitted from closure/saturation theorems. -/
theorem dominion_nonneg_multiplicative_int_eq_top :
    dominion
      { carrier := {x : Multiplicative ℤ | 0 ≤ Multiplicative.toAdd x}
        mul_mem' := fun {a b} ha hb ↦ by
          change 0 ≤ Multiplicative.toAdd (a * b)
          rw [toAdd_mul]
          exact add_nonneg ha hb } = ⊤ := by
  let U : Subsemigroup (Multiplicative ℤ) :=
    { carrier := {x : Multiplicative ℤ | 0 ≤ Multiplicative.toAdd x}
      mul_mem' := fun {a b} ha hb ↦ by
        change 0 ≤ Multiplicative.toAdd (a * b)
        rw [toAdd_mul]
        exact add_nonneg ha hb }
  change dominion U = ⊤
  refine eq_top_iff.mpr fun d _ ↦ ?_
  let m : ℤ := Multiplicative.toAdd d
  let k : ℕ := (-m).toNat
  have hkm : 0 ≤ (k : ℤ) + m := by omega
  have hd_mem : d ∈ dominion U := IsZigzag.mem_dominion ⟨{
    length := 1
    length_pos := zero_lt_one
    u := ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (k : ℤ),
      Multiplicative.ofAdd ((k : ℤ) + m)]
    x := ![Multiplicative.ofAdd (-(k : ℤ))]
    y := ![Multiplicative.ofAdd m]
    u_mem := fun i ↦ by
      match i with
      | ⟨0, _⟩ => change (0 : ℤ) ≤ 0; exact le_rfl
      | ⟨1, _⟩ => exact Int.natCast_nonneg k
      | ⟨2, _⟩ => exact hkm
    eq_start := by
      change d = Multiplicative.ofAdd 0 * Multiplicative.ofAdd m
      rw [← ofAdd_add, zero_add, ofAdd_toAdd]
    eq_u0 := by
      change Multiplicative.ofAdd 0 =
        Multiplicative.ofAdd (-(k : ℤ)) * Multiplicative.ofAdd (k : ℤ)
      rw [← ofAdd_add, neg_add_cancel]
    eq_right := fun _ hi ↦ by omega
    eq_left := fun _ hi ↦ by omega
    eq_right_end := by
      change Multiplicative.ofAdd (k : ℤ) * Multiplicative.ofAdd m =
        Multiplicative.ofAdd ((k : ℤ) + m)
      rw [← ofAdd_add]
    eq_end := by
      change Multiplicative.ofAdd (-(k : ℤ)) * Multiplicative.ofAdd ((k : ℤ) + m) = d
      rw [← ofAdd_add, neg_add_cancel_left, ofAdd_toAdd]
  }⟩
  exact hd_mem

/-- On the three-element chain `Fin 3`, the submonoid of order-decreasing monotone
transformations `{α ∈ O(Fin 3) | ∀ x, α(x) ≤ x}` is not closed in `O(Fin 3)` (nor in
`(Function.End (Fin 3))ᵐᵒᵖ`): the monotone map `(0, 2, 2)` lies in its dominion via a length-$1$
zigzag. -/
theorem not_isClosedSubsemigroup_orderDecreasing_fin3 :
    ¬ IsClosedSubsemigroup
      ({ carrier := {α : orderPreserving (Fin 3) | ∀ x : Fin 3, α.1.unop x ≤ x}
         mul_mem' := fun {α _} hα hβ x ↦ le_trans (hβ (α.1.unop x)) (hα x) } :
        Subsemigroup (orderPreserving (Fin 3))) := by
  intro hclosed
  let u0 : orderPreserving (Fin 3) :=
    ⟨MulOpposite.op ![0, 1, 1], fun x y h ↦ by revert x y h; decide⟩
  let u1 : orderPreserving (Fin 3) :=
    ⟨MulOpposite.op ![0, 0, 1], fun x y h ↦ by revert x y h; decide⟩
  let u2 : orderPreserving (Fin 3) :=
    ⟨MulOpposite.op ![0, 0, 2], fun x y h ↦ by revert x y h; decide⟩
  let d : orderPreserving (Fin 3) :=
    ⟨MulOpposite.op ![0, 2, 2], fun x y h ↦ by revert x y h; decide⟩
  have hd_mem : d ∈ dominion
      ({ carrier := {α : orderPreserving (Fin 3) | ∀ x : Fin 3, α.1.unop x ≤ x}
         mul_mem' := fun {α _} hα hβ x ↦ le_trans (hβ (α.1.unop x)) (hα x) } :
        Subsemigroup (orderPreserving (Fin 3))) := IsZigzag.mem_dominion ⟨{
    length := 1
    length_pos := zero_lt_one
    u := ![u0, u1, u2]
    x := ![d]
    y := ![d]
    u_mem := fun i ↦ by
      fin_cases i <;> intro x <;> fin_cases x <;> decide
    eq_start := Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ by fin_cases x <;> rfl))
    eq_u0 := Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ by fin_cases x <;> rfl))
    eq_right := fun _ hi ↦ by omega
    eq_left := fun _ hi ↦ by omega
    eq_right_end :=
      Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ by fin_cases x <;> rfl))
    eq_end := Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ by fin_cases x <;> rfl))
  }⟩
  have hdU : d ∈
      ({ carrier := {α : orderPreserving (Fin 3) | ∀ x : Fin 3, α.1.unop x ≤ x}
         mul_mem' := fun {α _} hα hβ x ↦ le_trans (hβ (α.1.unop x)) (hα x) } :
        Subsemigroup (orderPreserving (Fin 3))) := by
    rw [← hclosed]; exact hd_mem
  exact absurd (hdU 1) (by decide)

/-- The subsemigroup of even elements in `Multiplicative ℤ` is closed in `Multiplicative ℤ`,
illustrating `Semigroup.Group.isAbsolutelyClosed` on a nontrivial infinite group. -/
theorem isClosedSubsemigroup_even_multiplicative_int :
    IsClosedSubsemigroup
      ({ carrier := {x : Multiplicative ℤ | Even (Multiplicative.toAdd x)}
         mul_mem' := fun {a b} ha hb ↦ by
           change Even (Multiplicative.toAdd (a * b))
           rw [toAdd_mul]
           exact ha.add hb } :
        Subsemigroup (Multiplicative ℤ)) := by
  let φ : Multiplicative ℤ →ₙ* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (2 * Multiplicative.toAdd x)
      map_mul' := fun a b ↦ by
        change Multiplicative.ofAdd (2 * (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
          Multiplicative.ofAdd (2 * Multiplicative.toAdd a + 2 * Multiplicative.toAdd b)
        rw [mul_add] }
  have hinj : Function.Injective φ := fun a b h ↦ by
    have h1 := congrArg Multiplicative.toAdd h
    change 2 * Multiplicative.toAdd a = 2 * Multiplicative.toAdd b at h1
    exact Multiplicative.toAdd.injective (by omega)
  have hmap : Subsemigroup.map φ ⊤ =
      ({ carrier := {x : Multiplicative ℤ | Even (Multiplicative.toAdd x)}
         mul_mem' := fun {a b} ha hb ↦ by
           change Even (Multiplicative.toAdd (a * b))
           rw [toAdd_mul]
           exact ha.add hb } :
        Subsemigroup (Multiplicative ℤ)) := by
    ext x
    change (∃ y ∈ (⊤ : Subsemigroup (Multiplicative ℤ)), φ y = x) ↔
      Even (Multiplicative.toAdd x)
    simp only [Subsemigroup.mem_top, true_and, even_iff_exists_two_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨Multiplicative.toAdd y, rfl⟩
    · rintro ⟨k, hk⟩
      refine ⟨Multiplicative.ofAdd k, ?_⟩
      apply Multiplicative.toAdd.injective
      change 2 * Multiplicative.toAdd (Multiplicative.ofAdd k) = Multiplicative.toAdd x
      rw [toAdd_ofAdd]
      omega
  rw [← hmap]
  exact Group.isAbsolutelyClosed (Multiplicative ℤ) (Multiplicative ℤ) φ hinj

end Witnesses

end Semigroup
