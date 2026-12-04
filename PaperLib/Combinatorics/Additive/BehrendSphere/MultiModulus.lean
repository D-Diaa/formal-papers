module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Modulus Behrend Spheres, Product Roth Supermultiplicativity, and Cap-Set Amplification

This module develops three-term progression-free constructions and quantitative Roth lower bounds on
finite multi-modulus discrete tori `MultiTorus m := ∀ i : ι, ZMod (m i)` (Behrend, *Proc. Nat. Acad.
Sci. U.S.A.* 32 (1946), 331–332, and Tao and Vu, *Additive Combinatorics*, Cambridge University
Press, 2006, §10.2).

1. **Product Supermultiplicativity and Half-Modulus Lifting**:
   Cartesian product lifting `piFinsetLift S := Fintype.piFinset S` yields
   `∏ i : ι, addRothNumber (S i) ≤ addRothNumber (Fintype.piFinset S)`, and wrap-around-free
   half-interval embedding gives
   `∏ i : ι, rothNumberNat ((m i + 1) / 2) ≤ addRothNumber (Finset.univ : Finset (MultiTorus m))`.

2. **Direct Joint Euclidean Sphere Lifting (`torusHalfBox`, `torusSphere`, `torusSphereZMod`)**:
   Embedding the `r`-dimensional sphere inside `torusHalfBox m` into `∀ i : Fin r, ZMod (m i)`
   avoids coordinate wrap-around (`2 * x i < m i`) and preserves `ThreeAPFree` by strict convexity
   (`threeAPFree_torusSphereZMod`), giving `exists_torusSphereZMod_card_ge` by pigeonhole.

3. **Cauchy–Schwarz Square-Root Inequality and Multi-Modulus Behrend Lower Bounds**:
   Combining `sum_sqrt_le_sqrt_card_mul_sum` with `Behrend.roth_lower_bound` yields
   `multiModulus_behrend_lower_bound`, `multiModulus_behrend_full_lower_bound`, and
   `multiModulus_behrend_lower_bound_odd`.

4. **High-Rank Cap-Set Improvement and Characteristic-Two Sharpness**:
   The nine-point cap `capSetDim3` (`#capSetDim3 = 9 > 2 ^ 3`) yields strict supermultiplicativity
   and `9 ^ k ≤ addRothNumber (Finset.univ : Finset (Fin (3 * k) → ZMod 3))`, whereas `m i = 2`
   collapses identically to `1` (`addRothNumber_univ_zmod_two`) and
   `exists_fullBoxSphere_not_threeAPFree` proves sharpness of the `< (m i + 1) / 2` bound.

## Main declarations

* `MultiTorus`, `multiTorus_def`, `piFinsetLift`, `piFinsetLift_def`,
  `prod_addRothNumber_le_piFinset`, `prod_rothNumberNat_half_le_addRothNumber`.
* `torusHalfBox`, `torusSphere`, `torusSphereZMod`, `threeAPFree_torusSphereZMod`,
  `exists_torusSphereZMod_card_ge`.
* `sum_sqrt_le_sqrt_card_mul_sum`, `multiModulus_behrend_lower_bound`,
  `multiModulus_behrend_lower_bound_odd`.
* `capSetDim3`, `nine_pow_le_addRothNumber_dim_three_mul`, `addRothNumber_univ_zmod_two`,
  `exists_fullBoxSphere_not_threeAPFree`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive.MultiModulus

/-! ### 1. Multi-Modulus Discrete Tori and Product Supermultiplicativity -/

section MultiTorusAndProduct

/-- The multi-modulus discrete torus `∏ i : ι, ZMod (m i)` associated to an indexed modulus family
`m : ι → ℕ`. -/
abbrev MultiTorus {ι : Type*} (m : ι → ℕ) : Type _ :=
  ∀ i : ι, ZMod (m i)

/-- Definitional unfolding of `MultiTorus`. -/
theorem multiTorus_def {ι : Type*} (m : ι → ℕ) :
    MultiTorus m = (∀ i : ι, ZMod (m i)) :=
  rfl

/-- The cardinality of the finite multi-modulus torus `MultiTorus m` is the product `∏ i, m i`. -/
theorem card_multiTorus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] :
    Fintype.card (MultiTorus m) = ∏ i : ι, m i := by
  simp

/-- The cardinality of `Finset.univ` on `MultiTorus m` equals `∏ i, m i`. -/
theorem card_univ_multiTorus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] :
    #(Finset.univ : Finset (MultiTorus m)) = ∏ i : ι, m i := by
  rw [Finset.card_univ, card_multiTorus]

/-- Coordinatewise `Finset` Cartesian product lift sending a family `S : ∀ i, Finset (α i)` to the
finite set of dependent functions `f : ∀ i, α i` with `f i ∈ S i` for every `i`. -/
def piFinsetLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} (S : ∀ i, Finset (α i)) : Finset (∀ i, α i) :=
  Fintype.piFinset S

/-- Definitional unfolding of `piFinsetLift`. -/
theorem piFinsetLift_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} (S : ∀ i, Finset (α i)) :
    piFinsetLift S = Fintype.piFinset S :=
  rfl

/-- Membership in `piFinsetLift S` holds if and only if each coordinate belongs to `S i`. -/
@[simp]
theorem mem_piFinsetLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} {S : ∀ i, Finset (α i)} {f : ∀ i, α i} :
    f ∈ piFinsetLift S ↔ ∀ i, f i ∈ S i :=
  Fintype.mem_piFinset

/-- The cardinality of `piFinsetLift S` is the product of the coordinate cardinalities. -/
@[simp]
theorem card_piFinsetLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} (S : ∀ i, Finset (α i)) :
    #(piFinsetLift S) = ∏ i : ι, #(S i) :=
  Fintype.card_piFinset S

/-- Lifting `Finset.univ` in every coordinate produces `Finset.univ` on the dependent product. -/
@[simp]
theorem piFinsetLift_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] :
    piFinsetLift (fun i : ι ↦ (Finset.univ : Finset (α i))) = Finset.univ :=
  Fintype.piFinset_univ

/-- Coordinatewise inclusion implies inclusion of `piFinsetLift`. -/
theorem piFinsetLift_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} {S T : ∀ i, Finset (α i)} (h : ∀ i, S i ⊆ T i) :
    piFinsetLift S ⊆ piFinsetLift T := by
  intro f hf
  rw [mem_piFinsetLift] at hf ⊢
  exact fun i ↦ h i (hf i)

/-- Coordinatewise `ThreeAPFree` finite sets lift to a `ThreeAPFree` product `piFinsetLift`. -/
theorem threeAPFree_piFinsetLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ι → Type*} [∀ i, AddMonoid (G i)] {T : ∀ i, Finset (G i)}
    (hT : ∀ i, ThreeAPFree (T i : Set (G i))) :
    ThreeAPFree (piFinsetLift T : Set (∀ i, G i)) := by
  intro a ha b hb c hc habc
  rw [Finset.mem_coe, mem_piFinsetLift] at ha hb hc
  exact funext fun i ↦ hT i (ha i) (hb i) (hc i) (congrFun habc i)

/-- **Finite-product supermultiplicativity of `addRothNumber`**: for any finite family of additive
commutative monoids `G : ι → Type*` and finite subsets `S : ∀ i, Finset (G i)`, the Roth number of
`Fintype.piFinset S` is at least the product of the coordinate Roth numbers. -/
theorem prod_addRothNumber_le_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ι → Type*} [∀ i, DecidableEq (G i)] [∀ i, AddCommMonoid (G i)]
    (S : ∀ i, Finset (G i)) :
    ∏ i : ι, addRothNumber (S i) ≤ addRothNumber (Fintype.piFinset S) := by
  choose T hT_sub hT_card hT_free using fun i : ι ↦ addRothNumber_spec (S i)
  have hP_free : ThreeAPFree (Fintype.piFinset T : Set (∀ i, G i)) := by
    rw [← piFinsetLift_def]
    exact threeAPFree_piFinsetLift hT_free
  have hP_sub : Fintype.piFinset T ⊆ Fintype.piFinset S := by
    rw [← piFinsetLift_def, ← piFinsetLift_def]
    exact piFinsetLift_subset hT_sub
  calc
    ∏ i : ι, addRothNumber (S i) = ∏ i : ι, #(T i) :=
      Finset.prod_congr rfl fun i _ ↦ (hT_card i).symm
    _ = #(Fintype.piFinset T) := (Fintype.card_piFinset T).symm
    _ ≤ addRothNumber (Fintype.piFinset S) := hP_free.le_addRothNumber hP_sub

/-- Product supermultiplicativity of `addRothNumber` phrased directly for `piFinsetLift`. -/
theorem prod_addRothNumber_le_piFinsetLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ι → Type*} [∀ i, DecidableEq (G i)] [∀ i, AddCommMonoid (G i)]
    (S : ∀ i, Finset (G i)) :
    ∏ i : ι, addRothNumber (S i) ≤ addRothNumber (piFinsetLift S) :=
  prod_addRothNumber_le_piFinset S

/-- Supermultiplicativity of `addRothNumber` across `Finset.univ` on a finite product of finite
additive commutative monoids. -/
theorem prod_addRothNumber_univ_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ι → Type*} [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] [∀ i, AddCommMonoid (G i)] :
    ∏ i : ι, addRothNumber (Finset.univ : Finset (G i)) ≤
      addRothNumber (Finset.univ : Finset (∀ i, G i)) := by
  have h := prod_addRothNumber_le_piFinset (fun i : ι ↦ (Finset.univ : Finset (G i)))
  rwa [Fintype.piFinset_univ] at h

/-- Supermultiplicativity of `addRothNumber` across `Finset.univ` on `∀ i : ι, ZMod (m i)`. -/
theorem prod_addRothNumber_zmod_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] :
    ∏ i : ι, addRothNumber (Finset.univ : Finset (ZMod (m i))) ≤
      addRothNumber (Finset.univ : Finset (∀ i : ι, ZMod (m i))) :=
  prod_addRothNumber_univ_le

/-- Supermultiplicativity of `addRothNumber` stated directly on `MultiTorus m`. -/
theorem prod_addRothNumber_le_multiTorus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] :
    ∏ i : ι, addRothNumber (Finset.univ : Finset (ZMod (m i))) ≤
      addRothNumber (Finset.univ : Finset (MultiTorus m)) :=
  prod_addRothNumber_univ_le

/-- Natural-number casting `ℕ → ZMod m` is injective on `{x : ℕ | x < m}`. -/
private lemma natCast_eq_iff_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a : ZMod m) = (b : ZMod m) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg Nat.cast h⟩
  have hval : (a : ZMod m).val = (b : ZMod m).val := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval

/-- Embedding a `ThreeAPFree` subset of `Finset.range ((m + 1) / 2)` into `ZMod m` via `Nat.cast`
preserves cardinality and `ThreeAPFree` because sums of two elements below `(m + 1) / 2` are
strictly less than `m` and therefore incur no modular wrap-around. -/
theorem rothNumberNat_half_le_addRothNumber_zmod (m : ℕ) [NeZero m] :
    rothNumberNat ((m + 1) / 2) ≤ addRothNumber (Finset.univ : Finset (ZMod m)) := by
  obtain ⟨t, ht_sub, ht_card, ht_free⟩ := rothNumberNat_spec ((m + 1) / 2)
  let tZ : Finset (ZMod m) := t.image (fun x : ℕ ↦ (x : ZMod m))
  have hinj : (t : Set ℕ).InjOn (fun x : ℕ ↦ (x : ZMod m)) := by
    intro a ha b hb hab
    have ha_half : a < (m + 1) / 2 := Finset.mem_range.mp (ht_sub ha)
    have hb_half : b < (m + 1) / 2 := Finset.mem_range.mp (ht_sub hb)
    exact (natCast_eq_iff_of_lt (by omega) (by omega)).mp hab
  have hfree : ThreeAPFree (tZ : Set (ZMod m)) := by
    intro x hx y hy z hz hxyz
    rw [Finset.mem_coe, Finset.mem_image] at hx hy hz
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    rcases hz with ⟨c, hc, rfl⟩
    have ha_half : a < (m + 1) / 2 := Finset.mem_range.mp (ht_sub ha)
    have hb_half : b < (m + 1) / 2 := Finset.mem_range.mp (ht_sub hb)
    have hc_half : c < (m + 1) / 2 := Finset.mem_range.mp (ht_sub hc)
    have hcast : ((a + c : ℕ) : ZMod m) = ((b + b : ℕ) : ZMod m) := by
      simpa only [Nat.cast_add] using hxyz
    have hnat : a + c = b + b := (natCast_eq_iff_of_lt (by omega) (by omega)).mp hcast
    exact congrArg Nat.cast (ht_free ha hb hc hnat)
  calc
    rothNumberNat ((m + 1) / 2) = #t := ht_card.symm
    _ = #tZ := (Finset.card_image_of_injOn hinj).symm
    _ ≤ addRothNumber (Finset.univ : Finset (ZMod m)) :=
      hfree.le_addRothNumber (Finset.subset_univ tZ)

/-- **Multi-modulus half-interval product bound**: on `∀ i : ι, ZMod (m i)`, the Roth number of
`Finset.univ` is bounded below by `∏ i : ι, rothNumberNat ((m i + 1) / 2)`. -/
theorem prod_rothNumberNat_half_le_addRothNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] :
    ∏ i : ι, rothNumberNat ((m i + 1) / 2) ≤
      addRothNumber (Finset.univ : Finset (∀ i : ι, ZMod (m i))) :=
  (Finset.prod_le_prod fun i _ ↦ rothNumberNat_half_le_addRothNumber_zmod (m i)).trans
    (prod_addRothNumber_zmod_le m)

end MultiTorusAndProduct

/-! ### 2. Direct Joint Euclidean Sphere Lifting into Multi-Modulus Tori -/

section JointTorusSphere

/-- The integer half-box `∏ i : Fin r, {0, ..., (m i + 1) / 2 - 1}` inside `Fin r → ℕ` whose
elements embed into `∀ i : Fin r, ZMod (m i)` without pairwise modular wrap-around. -/
def torusHalfBox {r : ℕ} (m : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range ((m i + 1) / 2)

/-- Definitional unfolding of `torusHalfBox`. -/
theorem torusHalfBox_def {r : ℕ} (m : Fin r → ℕ) :
    torusHalfBox m = Fintype.piFinset fun i ↦ Finset.range ((m i + 1) / 2) :=
  rfl

/-- Membership in `torusHalfBox m` holds iff each coordinate is strictly below `(m i + 1) / 2`. -/
@[simp]
theorem mem_torusHalfBox {r : ℕ} {m : Fin r → ℕ} {x : Fin r → ℕ} :
    x ∈ torusHalfBox m ↔ ∀ i, x i < (m i + 1) / 2 := by
  simp [torusHalfBox, Fintype.mem_piFinset, Finset.mem_range]

/-- The cardinality of `torusHalfBox m` equals `∏ i : Fin r, ((m i + 1) / 2)`. -/
@[simp]
theorem card_torusHalfBox {r : ℕ} (m : Fin r → ℕ) :
    #(torusHalfBox m) = ∏ i : Fin r, ((m i + 1) / 2) := by
  simp [torusHalfBox, Fintype.card_piFinset, Finset.card_range]

/-- Every point `x ∈ torusHalfBox m` has squared Euclidean norm bounded by
`∑ i : Fin r, ((m i + 1) / 2 - 1) ^ 2`. -/
theorem sum_sq_le_of_mem_torusHalfBox {r : ℕ} {m : Fin r → ℕ} {x : Fin r → ℕ}
    (hx : x ∈ torusHalfBox m) :
    ∑ i : Fin r, x i ^ 2 ≤ ∑ i : Fin r, ((m i + 1) / 2 - 1) ^ 2 := by
  rw [mem_torusHalfBox] at hx
  exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (hx i)) 2

/-- The discrete Euclidean sphere slice of squared radius `R` inside `torusHalfBox m`. -/
def torusSphere {r : ℕ} (m : Fin r → ℕ) (R : ℕ) : Finset (Fin r → ℕ) :=
  (torusHalfBox m).filter (fun x ↦ ∑ i, x i ^ 2 = R)

/-- Definitional unfolding of `torusSphere`. -/
theorem torusSphere_def {r : ℕ} (m : Fin r → ℕ) (R : ℕ) :
    torusSphere m R = (torusHalfBox m).filter (fun x ↦ ∑ i, x i ^ 2 = R) :=
  rfl

/-- Membership in `torusSphere m R` holds iff `x ∈ torusHalfBox m` and `∑ i, x i ^ 2 = R`. -/
@[simp]
theorem mem_torusSphere {r : ℕ} {m : Fin r → ℕ} {R : ℕ} {x : Fin r → ℕ} :
    x ∈ torusSphere m R ↔ x ∈ torusHalfBox m ∧ ∑ i, x i ^ 2 = R :=
  Finset.mem_filter

/-- Every `torusSphere m R` is contained in `torusHalfBox m`. -/
theorem torusSphere_subset_torusHalfBox {r : ℕ} (m : Fin r → ℕ) (R : ℕ) :
    torusSphere m R ⊆ torusHalfBox m :=
  Finset.filter_subset _ _

/-- **Strict convexity on the integer sphere**: `torusSphere m R` contains no nontrivial three-term
arithmetic progression in `Fin r → ℕ`. -/
theorem threeAPFree_torusSphere {r : ℕ} (m : Fin r → ℕ) (R : ℕ) :
    ThreeAPFree (torusSphere m R : Set (Fin r → ℕ)) := by
  intro x hx y hy z hz hxyz
  rw [Finset.mem_coe, mem_torusSphere] at hx hy hz
  have hx_sq : ∑ i : Fin r, (x i : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast hx.2
  have hy_sq : ∑ i : Fin r, (y i : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast hy.2
  have hz_sq : ∑ i : Fin r, (z i : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast hz.2
  have hmid : ∀ i : Fin r, (x i : ℤ) + (z i : ℤ) = 2 * (y i : ℤ) := by
    intro i
    have hi : x i + z i = y i + y i := congrFun hxyz i
    omega
  have hpara : ∑ i : Fin r, ((x i : ℤ) - (z i : ℤ)) ^ 2 = 0 := by
    have hpoint : ∀ i : Fin r,
        ((x i : ℤ) - (z i : ℤ)) ^ 2 =
          2 * (x i : ℤ) ^ 2 + 2 * (z i : ℤ) ^ 2 - 4 * (y i : ℤ) ^ 2 := by
      intro i
      have hi := hmid i
      calc
        ((x i : ℤ) - (z i : ℤ)) ^ 2
            = 2 * (x i : ℤ) ^ 2 + 2 * (z i : ℤ) ^ 2 - ((x i : ℤ) + (z i : ℤ)) ^ 2 := by ring
        _ = 2 * (x i : ℤ) ^ 2 + 2 * (z i : ℤ) ^ 2 - (2 * (y i : ℤ)) ^ 2 := by rw [hi]
        _ = 2 * (x i : ℤ) ^ 2 + 2 * (z i : ℤ) ^ 2 - 4 * (y i : ℤ) ^ 2 := by ring
    calc
      ∑ i : Fin r, ((x i : ℤ) - (z i : ℤ)) ^ 2
          = ∑ i : Fin r, (2 * (x i : ℤ) ^ 2 + 2 * (z i : ℤ) ^ 2 - 4 * (y i : ℤ) ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ hpoint i
      _ = 2 * (∑ i : Fin r, (x i : ℤ) ^ 2) + 2 * (∑ i : Fin r, (z i : ℤ) ^ 2) -
            4 * (∑ i : Fin r, (y i : ℤ) ^ 2) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * (R : ℤ) + 2 * (R : ℤ) - 4 * (R : ℤ) := by rw [hx_sq, hy_sq, hz_sq]
      _ = 0 := by ring
  have hall_zero : ∀ i ∈ (Finset.univ : Finset (Fin r)), ((x i : ℤ) - (z i : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hpara
  funext i
  have hsub_zero : (x i : ℤ) - (z i : ℤ) = 0 :=
    sq_eq_zero_iff.mp (hall_zero i (Finset.mem_univ i))
  have hi := hmid i
  omega

/-- Coordinatewise modular image of `torusSphere m R` inside the multi-modulus torus
`∀ i : Fin r, ZMod (m i)`. -/
def torusSphereZMod {r : ℕ} (m : Fin r → ℕ) (R : ℕ) : Finset (∀ i : Fin r, ZMod (m i)) :=
  (torusSphere m R).image (fun x i ↦ (x i : ZMod (m i)))

/-- Definitional unfolding of `torusSphereZMod`. -/
theorem torusSphereZMod_def {r : ℕ} (m : Fin r → ℕ) (R : ℕ) :
    torusSphereZMod m R = (torusSphere m R).image (fun x i ↦ (x i : ZMod (m i))) :=
  rfl

/-- Membership characterization for `torusSphereZMod m R`. -/
@[simp]
theorem mem_torusSphereZMod {r : ℕ} {m : Fin r → ℕ} {R : ℕ}
    {y : ∀ i : Fin r, ZMod (m i)} :
    y ∈ torusSphereZMod m R ↔ ∃ x ∈ torusSphere m R, (fun i ↦ (x i : ZMod (m i))) = y :=
  Finset.mem_image

/-- Coordinatewise `Nat.cast` into `∀ i : Fin r, ZMod (m i)` is injective on `torusHalfBox m`. -/
theorem injOn_natCast_torusHalfBox {r : ℕ} (m : Fin r → ℕ) :
    (torusHalfBox m : Set (Fin r → ℕ)).InjOn (fun x i ↦ (x i : ZMod (m i))) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_torusHalfBox] at hx hy
  funext i
  have hxi := hx i
  have hyi := hy i
  exact (natCast_eq_iff_of_lt (by omega) (by omega)).mp (congrFun hxy i)

/-- Because coordinatewise `Nat.cast` is injective on `torusHalfBox m`, `torusSphereZMod m R` has
the exact same cardinality as `torusSphere m R`. -/
@[simp]
theorem card_torusSphereZMod {r : ℕ} (m : Fin r → ℕ) (R : ℕ) :
    #(torusSphereZMod m R) = #(torusSphere m R) :=
  Finset.card_image_of_injOn
    ((injOn_natCast_torusHalfBox m).mono (torusSphere_subset_torusHalfBox m R))

/-- **Wrap-around-free joint sphere theorem**: for any modulus vector `m : Fin r → ℕ` and squared
radius `R : ℕ`, the lifted joint sphere `torusSphereZMod m R` is `ThreeAPFree` in
`∀ i : Fin r, ZMod (m i)`. -/
theorem threeAPFree_torusSphereZMod {r : ℕ} (m : Fin r → ℕ) (R : ℕ) :
    ThreeAPFree (torusSphereZMod m R : Set (∀ i : Fin r, ZMod (m i))) := by
  intro a ha b hb c hc habc
  rw [Finset.mem_coe, mem_torusSphereZMod] at ha hb hc
  rcases ha with ⟨x, hx, rfl⟩
  rcases hb with ⟨y, hy, rfl⟩
  rcases hc with ⟨z, hz, rfl⟩
  have hx_box : ∀ i, x i < (m i + 1) / 2 := mem_torusHalfBox.mp (mem_torusSphere.mp hx).1
  have hy_box : ∀ i, y i < (m i + 1) / 2 := mem_torusHalfBox.mp (mem_torusSphere.mp hy).1
  have hz_box : ∀ i, z i < (m i + 1) / 2 := mem_torusHalfBox.mp (mem_torusSphere.mp hz).1
  have hnat_ap : x + z = y + y := by
    funext i
    have h1 := hx_box i
    have h2 := hy_box i
    have h3 := hz_box i
    have hcoord : ((x i + z i : ℕ) : ZMod (m i)) = ((y i + y i : ℕ) : ZMod (m i)) := by
      simpa only [Pi.add_apply, Nat.cast_add] using congrFun habc i
    change x i + z i = y i + y i
    exact (natCast_eq_iff_of_lt (by omega) (by omega)).mp hcoord
  rw [threeAPFree_torusSphere m R hx hy hz hnat_ap]

/-- Every joint sphere `torusSphereZMod m R` gives a direct lower bound on `addRothNumber` of
`Finset.univ` in `∀ i : Fin r, ZMod (m i)`. -/
theorem card_torusSphereZMod_le_addRothNumber {r : ℕ} (m : Fin r → ℕ) [∀ i, NeZero (m i)]
    (R : ℕ) :
    #(torusSphereZMod m R) ≤
      addRothNumber (Finset.univ : Finset (∀ i : Fin r, ZMod (m i))) :=
  (threeAPFree_torusSphereZMod m R).le_addRothNumber (Finset.subset_univ _)

/-- **Joint Multi-Modulus Sphere Pigeonhole Bound**: for any positive moduli `m : Fin r → ℕ`
(`[∀ i, NeZero (m i)]`), there exists a squared radius
`R ≤ ∑ i : Fin r, ((m i + 1) / 2 - 1) ^ 2` whose joint torus sphere `torusSphereZMod m R` has
cardinality at least `(∏ i, ((m i + 1) / 2)) / ((∑ i, ((m i + 1) / 2 - 1) ^ 2) + 1)` and bounded
above by `addRothNumber Finset.univ`. -/
theorem exists_torusSphereZMod_card_ge {r : ℕ} (m : Fin r → ℕ) [∀ i, NeZero (m i)] :
    ∃ R ≤ ∑ i : Fin r, ((m i + 1) / 2 - 1) ^ 2,
      (∏ i : Fin r, (((m i + 1) / 2 : ℕ) : ℝ)) /
          ((∑ i : Fin r, ((((m i + 1) / 2 : ℕ) : ℝ) - 1) ^ 2) + 1) ≤
        (#(torusSphereZMod m R) : ℝ) ∧
      #(torusSphereZMod m R) ≤
        addRothNumber (Finset.univ : Finset (∀ i : Fin r, ZMod (m i))) := by
  let Rmax : ℕ := ∑ i : Fin r, ((m i + 1) / 2 - 1) ^ 2
  have hRmax_cast :
      (Rmax : ℝ) = ∑ i : Fin r, ((((m i + 1) / 2 : ℕ) : ℝ) - 1) ^ 2 := by
    dsimp only [Rmax]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm_pos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (m i))
    have hhalf_pos : 1 ≤ (m i + 1) / 2 := by omega
    rw [Nat.cast_pow, Nat.cast_sub hhalf_pos, Nat.cast_one]
  have hmaps : ∀ x ∈ torusHalfBox m, ∑ i : Fin r, x i ^ 2 ∈ Finset.range (Rmax + 1) :=
    fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (sum_sq_le_of_mem_torusHalfBox hx))
  have hmul :
      #(Finset.range (Rmax + 1)) •
          ((∏ i : Fin r, (((m i + 1) / 2 : ℕ) : ℝ)) / ((Rmax : ℝ) + 1)) ≤
        (#(torusHalfBox m) : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel₀ _ (by positivity), card_torusHalfBox, Nat.cast_prod]
  obtain ⟨R, hR_mem, hR_card⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps Finset.nonempty_range_add_one hmul
  refine ⟨R, Nat.lt_succ_iff.mp (Finset.mem_range.mp hR_mem), ?_, ?_⟩
  · rwa [← hRmax_cast, card_torusSphereZMod]
  · exact card_torusSphereZMod_le_addRothNumber m R

/-- Direct real-valued pigeonhole bound for `addRothNumber` of `∀ i : Fin r, ZMod (m i)` obtained
from `exists_torusSphereZMod_card_ge`. -/
theorem torusSphere_pigeonhole_le_addRothNumber {r : ℕ} (m : Fin r → ℕ) [∀ i, NeZero (m i)] :
    (∏ i : Fin r, (((m i + 1) / 2 : ℕ) : ℝ)) /
        ((∑ i : Fin r, ((((m i + 1) / 2 : ℕ) : ℝ) - 1) ^ 2) + 1) ≤
      (addRothNumber (Finset.univ : Finset (∀ i : Fin r, ZMod (m i))) : ℝ) := by
  obtain ⟨R, -, hge, hle⟩ := exists_torusSphereZMod_card_ge m
  exact hge.trans (Nat.cast_le.mpr hle)

end JointTorusSphere

/-! ### 3. Cauchy–Schwarz Square-Root Inequality and Multi-Modulus Behrend Bounds -/

section CauchySchwarzBehrend

/-- Finite real Cauchy–Schwarz inequality against the all-ones vector:
`(∑ i : ι, g i) ^ 2 ≤ |ι| * ∑ i : ι, g i ^ 2`. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∑ i : ι, g i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (g i - g j)
  have hexpand :
      ∑ i : ι, ∑ j : ι, (g i - g j) ^ 2 =
        2 * ((Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2) - 2 * (∑ i : ι, g i) ^ 2 := by
    have hinner : ∀ i : ι,
        ∑ j : ι, (g i - g j) ^ 2 =
          (Fintype.card ι : ℝ) * g i ^ 2 + (∑ j : ι, g j ^ 2) -
            2 * g i * (∑ j : ι, g j) := by
      intro i
      calc
        ∑ j : ι, (g i - g j) ^ 2
            = ∑ j : ι, (g i ^ 2 + g j ^ 2 - 2 * g i * g j) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ _j : ι, g i ^ 2) + (∑ j : ι, g j ^ 2) - ∑ j : ι, 2 * g i * g j := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = (Fintype.card ι : ℝ) * g i ^ 2 + (∑ j : ι, g j ^ 2) -
              2 * g i * (∑ j : ι, g j) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    calc
      ∑ i : ι, ∑ j : ι, (g i - g j) ^ 2
          = ∑ i : ι, ((Fintype.card ι : ℝ) * g i ^ 2 + (∑ j : ι, g j ^ 2) -
              2 * g i * (∑ j : ι, g j)) :=
            Finset.sum_congr rfl fun i _ ↦ hinner i
      _ = (∑ i : ι, (Fintype.card ι : ℝ) * g i ^ 2) + (∑ _i : ι, ∑ j : ι, g j ^ 2) -
            ∑ i : ι, 2 * g i * (∑ j : ι, g j) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (Fintype.card ι : ℝ) * (∑ i : ι, g i ^ 2) +
            (Fintype.card ι : ℝ) * (∑ j : ι, g j ^ 2) -
            (∑ i : ι, 2 * g i) * (∑ j : ι, g j) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.sum_mul]
      _ = 2 * ((Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2) - 2 * (∑ i : ι, g i) ^ 2 := by
            rw [← Finset.mul_sum]
            ring
  linarith

/-- **Cauchy–Schwarz Square-Root Sum Lemma**: for any nonnegative real family `f : ι → ℝ`,
`∑ i : ι, √(f i) ≤ √|ι| * √(∑ i : ι, f i)`. -/
theorem sum_sqrt_le_sqrt_card_mul_sum {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : ι, Real.sqrt (f i) ≤
      Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (∑ i : ι, f i) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg (Fintype.card ι))]
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := sq_sum_le_card_mul_sum_sq (fun i : ι ↦ Real.sqrt (f i))
  have hsq : ∑ i : ι, (Real.sqrt (f i)) ^ 2 = ∑ i : ι, f i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hf i)
  rwa [hsq] at hcs

/-- **Multi-Modulus Behrend Lower Bound**: for any finite index type `ι` and moduli `m : ι → ℕ` with
`2 ≤ m i` for all `i`, setting `halfProd := ∏ i : ι, (m i + 1) / 2`, the Roth number of
`∀ i : ι, ZMod (m i)` satisfies
`halfProd * exp (-4 * √|ι| * √(log halfProd)) ≤ addRothNumber Finset.univ`. -/
theorem multiModulus_behrend_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ∀ i, 2 ≤ m i) :
    let halfProd : ℕ := ∏ i : ι, (m i + 1) / 2
    (halfProd : ℝ) *
        Real.exp (-4 * Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (Real.log (halfProd : ℝ))) ≤
      (addRothNumber (Finset.univ : Finset (∀ i : ι, ZMod (m i))) : ℝ) := by
  intro halfProd
  let d : ι → ℕ := fun i ↦ (m i + 1) / 2
  have hd_one : ∀ i : ι, 1 ≤ d i := fun i ↦ by
    have hmi := hm i
    dsimp only [d]
    omega
  have hd_pos_real : ∀ i : ι, (d i : ℝ) ≠ 0 := fun i ↦ by
    have h1 : (1 : ℝ) ≤ (d i : ℝ) := Nat.one_le_cast.mpr (hd_one i)
    linarith
  have hlog_nonneg : ∀ i : ι, 0 ≤ Real.log (d i : ℝ) :=
    fun i ↦ Real.log_nonneg (Nat.one_le_cast.mpr (hd_one i))
  have hcast_hp : (halfProd : ℝ) = ∏ i : ι, (d i : ℝ) := Nat.cast_prod _ _
  have hlog_sum : ∑ i : ι, Real.log (d i : ℝ) = Real.log (halfProd : ℝ) := by
    rw [hcast_hp, Real.log_prod (fun i _ ↦ hd_pos_real i)]
  have hcs := sum_sqrt_le_sqrt_card_mul_sum (fun i : ι ↦ Real.log (d i : ℝ)) hlog_nonneg
  rw [hlog_sum] at hcs
  have hexp_le :
      Real.exp (-4 * Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (Real.log (halfProd : ℝ))) ≤
        ∏ i : ι, Real.exp (-4 * Real.sqrt (Real.log (d i : ℝ))) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    rw [← Finset.mul_sum]
    linarith
  have hprod_behrend :
      (halfProd : ℝ) * ∏ i : ι, Real.exp (-4 * Real.sqrt (Real.log (d i : ℝ))) ≤
        ∏ i : ι, (rothNumberNat (d i) : ℝ) := by
    rw [hcast_hp, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ Behrend.roth_lower_bound)
  calc
    (halfProd : ℝ) *
        Real.exp (-4 * Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (Real.log (halfProd : ℝ)))
        ≤ (halfProd : ℝ) * ∏ i : ι, Real.exp (-4 * Real.sqrt (Real.log (d i : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg halfProd)
    _ ≤ ∏ i : ι, (rothNumberNat (d i) : ℝ) := hprod_behrend
    _ = ((∏ i : ι, rothNumberNat (d i) : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
    _ ≤ (addRothNumber (Finset.univ : Finset (∀ i : ι, ZMod (m i))) : ℝ) :=
          Nat.cast_le.mpr (prod_rothNumberNat_half_le_addRothNumber m)

/-- Strengthened large-`N` Behrend lower bound retaining the factor of `e = exp 1` inside the
subexponential estimate: for all `4096 ≤ N`,
`exp 1 * N * exp (-4 * √(log N)) ≤ rothNumberNat N`. -/
private lemma exp_one_mul_behrend_le_rothNumberNat {N : ℕ} (hN : 4096 ≤ N) :
    Real.exp 1 * (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤
      (rothNumberNat N : ℝ) := by
  let n : ℕ := Behrend.nValue N
  let x : ℝ := Real.sqrt (Real.log (N : ℝ))
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hlog_pos
  have hx_sq : x ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt hlog_pos.le
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Behrend.nValue_pos (by omega))
  have hn3 : 3 ≤ n := Behrend.three_le_nValue (by omega)
  have hd_pos : 0 < Behrend.dValue N := Behrend.dValue_pos (by omega)
  have hn_le_x1 : (n : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
  have hn_le_expx : (n : ℝ) ≤ Real.exp x := hn_le_x1.trans (Real.add_one_le_exp x)
  have hdiv_le_x : Real.log (N : ℝ) / (n : ℝ) ≤ x := by
    rw [div_le_iff₀ hn_pos, ← hx_sq, sq]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil x) hx_pos.le
  have hexp_chain :
      (n : ℝ) * (Real.exp 1 * (N : ℝ) * Real.exp (-4 * x)) ≤
        Real.exp (((n - 2 : ℕ) : ℝ) * (Real.log (N : ℝ) / (n : ℝ) - 1)) := by
    have hlhs :
        (n : ℝ) * (Real.exp 1 * (N : ℝ) * Real.exp (-4 * x)) ≤
          Real.exp (Real.log (N : ℝ) + 1 - 3 * x) := by
      calc
        (n : ℝ) * (Real.exp 1 * (N : ℝ) * Real.exp (-4 * x))
            = (n : ℝ) * (Real.exp 1 * Real.exp (Real.log (N : ℝ)) * Real.exp (-4 * x)) := by
              rw [Real.exp_log hN_pos]
        _ ≤ Real.exp x * (Real.exp 1 * Real.exp (Real.log (N : ℝ)) * Real.exp (-4 * x)) :=
              mul_le_mul_of_nonneg_right hn_le_expx (by positivity)
        _ = Real.exp (Real.log (N : ℝ) + 1 - 3 * x) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              exact congrArg Real.exp (by ring)
    refine hlhs.trans (Real.exp_le_exp.mpr ?_)
    have hrhs_alg :
        ((n - 2 : ℕ) : ℝ) * (Real.log (N : ℝ) / (n : ℝ) - 1) =
          Real.log (N : ℝ) - 2 * (Real.log (N : ℝ) / (n : ℝ)) + 2 - (n : ℝ) := by
      rw [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
      ring
    rw [hrhs_alg]
    linarith
  have hrpow_id :
      Real.exp (((n - 2 : ℕ) : ℝ) * (Real.log (N : ℝ) / (n : ℝ) - 1)) =
        ((N : ℝ) ^ (n : ℝ)⁻¹ / Real.exp 1) ^ (n - 2) := by
    rw [Real.exp_nat_mul, Real.exp_sub, div_eq_mul_inv (Real.log (N : ℝ)),
      ← Real.rpow_def_of_pos hN_pos]
  have hstep1 :
      Real.exp 1 * (N : ℝ) * Real.exp (-4 * x) ≤
        ((N : ℝ) ^ (n : ℝ)⁻¹ / Real.exp 1) ^ (n - 2) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos, mul_comm _ (n : ℝ), ← hrpow_id]
    exact hexp_chain
  have hstep2 :
      ((N : ℝ) ^ (n : ℝ)⁻¹ / Real.exp 1) ^ (n - 2) / (n : ℝ) ≤
        ((Behrend.dValue N : ℝ) ^ (n - 2) / (n : ℝ)) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Behrend.bound hN).le (n - 2)) hn_pos.le
  have hstep3 :
      ((Behrend.dValue N : ℝ) ^ (n - 2) / (n : ℝ)) ≤ (rothNumberNat N : ℝ) :=
    (Behrend.bound_aux hd_pos.ne' (by omega)).trans
      (Nat.cast_le.mpr (rothNumberNat.mono (Behrend.le_N (by omega))))
  exact hstep1.trans (hstep2.trans hstep3)

/-- The Roth number of `1` equals `1`. -/
private lemma rothNumberNat_one : rothNumberNat 1 = 1 := by
  rw [rothNumberNat_def]
  have hrng : Finset.range 1 = {0} := by decide
  rw [hrng, addRothNumber_singleton]

/-- Single-factor full-modulus Behrend estimate: for every `1 ≤ m`, absorbing the factor of
`2 < exp 1` into Behrend's `-4 * √(log N)` slack yields
`m * exp (-4 * √(log m)) ≤ rothNumberNat ((m + 1) / 2)`. -/
theorem mul_exp_neg_four_sqrt_log_le_rothNumberNat_half {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) ≤
      (rothNumberNat ((m + 1) / 2) : ℝ) := by
  obtain rfl | hm2 := eq_or_lt_of_le hm
  · simp [rothNumberNat_one]
  obtain hsmall | hlarge := lt_or_ge m 8192
  · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
    have hlog_lt16 : Real.log (m : ℝ) < 16 := by
      have h1 : Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ (13 : ℕ)) :=
        Real.log_le_log hm_pos (by exact_mod_cast (show m ≤ 2 ^ 13 by omega))
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      linarith [Real.log_two_lt_d9]
    have hsqrt_lt4 : Real.sqrt (Real.log (m : ℝ)) < 4 := by
      have hlt : Real.sqrt (Real.log (m : ℝ)) < Real.sqrt (4 ^ 2) :=
        Real.sqrt_lt_sqrt hlog_pos.le (by linarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] at hlt
    have hexp_le_one : (m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) ≤ 1 := by
      calc
        (m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ)))
            = Real.exp (Real.log (m : ℝ)) * Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) := by
              rw [Real.exp_log hm_pos]
        _ = Real.exp (Real.log (m : ℝ) + (-4 * Real.sqrt (Real.log (m : ℝ)))) :=
              (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := by
              refine Real.exp_le_exp.mpr ?_
              have hsq : (Real.sqrt (Real.log (m : ℝ))) ^ 2 = Real.log (m : ℝ) :=
                Real.sq_sqrt hlog_pos.le
              have hsqrt_pos : 0 < Real.sqrt (Real.log (m : ℝ)) := Real.sqrt_pos.mpr hlog_pos
              nlinarith
        _ = 1 := Real.exp_zero
    have hone_le : (1 : ℝ) ≤ (rothNumberNat ((m + 1) / 2) : ℝ) := by
      have hroth1 : 1 ≤ rothNumberNat ((m + 1) / 2) := by
        rw [← rothNumberNat_one]
        exact rothNumberNat.mono (by omega)
      exact_mod_cast hroth1
    exact hexp_le_one.trans hone_le
  · let N : ℕ := (m + 1) / 2
    have hN : 4096 ≤ N := by
      dsimp only [N]
      omega
    have hm_le_eN : (m : ℝ) ≤ Real.exp 1 * (N : ℝ) := by
      have hm_nat : m ≤ 2 * N := by
        dsimp only [N]
        omega
      have hm_le_2N : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm_nat
      have he2 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hexp_le :
        Real.exp (-4 * Real.sqrt (Real.log (m : ℝ))) ≤
          Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN_nat : N ≤ m := by
        dsimp only [N]
        omega
      have hN_le_m : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hN_nat
      have hsqrt : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (m : ℝ)) :=
        Real.sqrt_le_sqrt (Real.log_le_log hN_pos hN_le_m)
      linarith
    exact (mul_le_mul hm_le_eN hexp_le (Real.exp_pos _).le (by positivity)).trans
      (exp_one_mul_behrend_le_rothNumberNat hN)

/-- **Full-Modulus Multi-Factor Behrend Bound**: combining `sum_sqrt_le_sqrt_card_mul_sum` with
`mul_exp_neg_four_sqrt_log_le_rothNumberNat_half` yields a constant-free lower bound directly in
terms of the full group order `∏ i : ι, m i`. -/
theorem multiModulus_behrend_full_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] :
    (∏ i : ι, (m i : ℝ)) *
        Real.exp (-4 * Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (Real.log (∏ i : ι, (m i : ℝ)))) ≤
      (addRothNumber (Finset.univ : Finset (∀ i : ι, ZMod (m i))) : ℝ) := by
  have hm1 : ∀ i : ι, 1 ≤ m i := fun i ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne (m i))
  have hm_ne : ∀ i : ι, (m i : ℝ) ≠ 0 := fun i ↦ by
    have h1 : (1 : ℝ) ≤ (m i : ℝ) := Nat.one_le_cast.mpr (hm1 i)
    linarith
  have hlog_nonneg : ∀ i : ι, 0 ≤ Real.log (m i : ℝ) :=
    fun i ↦ Real.log_nonneg (Nat.one_le_cast.mpr (hm1 i))
  have hcs := sum_sqrt_le_sqrt_card_mul_sum (fun i : ι ↦ Real.log (m i : ℝ)) hlog_nonneg
  rw [← Real.log_prod (fun i _ ↦ hm_ne i)] at hcs
  have hexp_le :
      Real.exp (-4 * Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (Real.log (∏ i : ι, (m i : ℝ)))) ≤
        ∏ i : ι, Real.exp (-4 * Real.sqrt (Real.log (m i : ℝ))) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    rw [← Finset.mul_sum]
    linarith
  calc
    (∏ i : ι, (m i : ℝ)) *
        Real.exp (-4 * Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (Real.log (∏ i : ι, (m i : ℝ))))
        ≤ (∏ i : ι, (m i : ℝ)) * ∏ i : ι, Real.exp (-4 * Real.sqrt (Real.log (m i : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (m i))
    _ = ∏ i : ι, ((m i : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (m i : ℝ)))) :=
          (Finset.prod_mul_distrib).symm
    _ ≤ ∏ i : ι, (rothNumberNat ((m i + 1) / 2) : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ ↦ by positivity)
            (fun i _ ↦ mul_exp_neg_four_sqrt_log_le_rothNumberNat_half (hm1 i))
    _ = ((∏ i : ι, rothNumberNat ((m i + 1) / 2) : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
    _ ≤ (addRothNumber (Finset.univ : Finset (∀ i : ι, ZMod (m i))) : ℝ) :=
          Nat.cast_le.mpr (prod_rothNumberNat_half_le_addRothNumber m)

/-- Half-density corollary of `multiModulus_behrend_full_lower_bound` valid for all moduli
`m i ≥ 2`, trading `halfProd` for `(1 / 2) ^ |ι| * ∏ i, m i`. -/
theorem multiModulus_behrend_half_pow_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ∀ i, 2 ≤ m i) :
    ((1 / 2 : ℝ) ^ Fintype.card ι) * (∏ i : ι, (m i : ℝ)) *
        Real.exp (-4 * Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (Real.log (∏ i : ι, (m i : ℝ)))) ≤
      (addRothNumber (Finset.univ : Finset (∀ i : ι, ZMod (m i))) : ℝ) := by
  have hpow : (1 / 2 : ℝ) ^ Fintype.card ι ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnonneg :
      0 ≤ (∏ i : ι, (m i : ℝ)) *
        Real.exp (-4 * Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (Real.log (∏ i : ι, (m i : ℝ)))) := by
    refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Real.exp_pos _).le
    have hmi := hm i
    positivity
  rw [mul_assoc]
  refine le_trans ?_ (multiModulus_behrend_full_lower_bound m)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hnonneg

/-- **Odd-Moduli Multi-Modulus Behrend Bound**: for odd moduli `m : ι → ℕ` satisfying `3 ≤ m i` for
every `i : ι`, one has
`(2 / 3) ^ |ι| * (∏ i, m i) * exp (-4 * √|ι| * √(log (∏ i, m i))) ≤ addRothNumber Finset.univ`. -/
theorem multiModulus_behrend_lower_bound_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hodd : ∀ i, Odd (m i)) (hm : ∀ i, 3 ≤ m i) :
    ((2 / 3 : ℝ) ^ Fintype.card ι) * (∏ i : ι, (m i : ℝ)) *
        Real.exp (-4 * Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (Real.log (∏ i : ι, (m i : ℝ)))) ≤
      (addRothNumber (Finset.univ : Finset (∀ i : ι, ZMod (m i))) : ℝ) := by
  have hodd_half : ∀ i : ι, 2 * ((m i + 1) / 2) = m i + 1 := fun i ↦ by
    rcases hodd i with ⟨k, hk⟩
    have hmi := hm i
    omega
  have hpow : (2 / 3 : ℝ) ^ Fintype.card ι ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnonneg :
      0 ≤ (∏ i : ι, (m i : ℝ)) *
        Real.exp (-4 * Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (Real.log (∏ i : ι, (m i : ℝ)))) := by
    refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Real.exp_pos _).le
    have hhalf := hodd_half i
    positivity
  rw [mul_assoc]
  refine le_trans ?_ (multiModulus_behrend_full_lower_bound m)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hnonneg

end CauchySchwarzBehrend

/-! ### 4. High-Rank Cap-Set Amplification over Naive Products -/

section CapSetAmplification

/-- Directional monotonicity of `addRothNumber Finset.univ` along an additive equivalence. -/
private lemma addRothNumber_univ_le_of_addEquiv {A B : Type*}
    [Fintype A] [DecidableEq A] [AddCommMonoid A]
    [Fintype B] [DecidableEq B] [AddCommMonoid B]
    (e : A ≃+ B) :
    addRothNumber (Finset.univ : Finset A) ≤ addRothNumber (Finset.univ : Finset B) := by
  obtain ⟨t, -, ht_card, ht_free⟩ := addRothNumber_spec (Finset.univ : Finset A)
  let tB : Finset B := t.map e.toEquiv.toEmbedding
  have hfree : ThreeAPFree (tB : Set B) := by
    intro x hx y hy z hz hxyz
    rw [Finset.mem_coe, Finset.mem_map] at hx hy hz
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    rcases hz with ⟨c, hc, rfl⟩
    change e a + e c = e b + e b at hxyz
    rw [← map_add, ← map_add] at hxyz
    exact congrArg e (ht_free ha hb hc (e.injective hxyz))
  calc
    addRothNumber (Finset.univ : Finset A) = #t := ht_card.symm
    _ = #tB := (Finset.card_map _).symm
    _ ≤ addRothNumber (Finset.univ : Finset B) := hfree.le_addRothNumber (Finset.subset_univ tB)

/-- Additive isomorphism invariance of `addRothNumber` on `Finset.univ`. -/
theorem addRothNumber_univ_eq_of_addEquiv {A B : Type*}
    [Fintype A] [DecidableEq A] [AddCommMonoid A]
    [Fintype B] [DecidableEq B] [AddCommMonoid B]
    (e : A ≃+ B) :
    addRothNumber (Finset.univ : Finset A) = addRothNumber (Finset.univ : Finset B) :=
  le_antisymm (addRothNumber_univ_le_of_addEquiv e) (addRothNumber_univ_le_of_addEquiv e.symm)

/-- Coordinate block-flattening additive equivalence `(Fin k → Fin d → G) ≃+ (Fin (d * k) → G)`. -/
private def blockFlattenAddEquiv (d k : ℕ) (G : Type*) [AddCommMonoid G] :
    (Fin k → Fin d → G) ≃+ (Fin (d * k) → G) where
  toFun f idx := f (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1
  invFun g j i := g (finProdFinEquiv (i, j))
  left_inv f := by
    funext j i
    simp only [Equiv.symm_apply_apply]
  right_inv g := by
    funext idx
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  map_add' _ _ := rfl

/-- **Block-power amplification of `addRothNumber`**: for any finite additive commutative monoid
`G` and dimensions `d k : ℕ`, grouping `d * k` coordinates into `k` blocks of length `d` gives
`(addRothNumber (Finset.univ : Finset (Fin d → G))) ^ k ≤
  addRothNumber (Finset.univ : Finset (Fin (d * k) → G))`. -/
theorem pow_addRothNumber_univ_le_mul_dim {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommMonoid G] (d k : ℕ) :
    (addRothNumber (Finset.univ : Finset (Fin d → G))) ^ k ≤
      addRothNumber (Finset.univ : Finset (Fin (d * k) → G)) := by
  rw [← addRothNumber_univ_eq_of_addEquiv (blockFlattenAddEquiv d k G)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    prod_addRothNumber_univ_le (ι := Fin k) (G := fun _ ↦ Fin d → G)

/-- Explicit nine-element progression-free cap set in `Fin 3 → ZMod 3` (consisting of four points
`{0, 1}^2 × {0}`, four points `{(0, 0, 1), (0, 1, 1), (1, 2, 1), (2, 2, 1)}`, and `(1, 2, 2)`),
strictly beating the naive Cartesian product `{0, 1}^3` of size `2 ^ 3 = 8`. -/
def capSetDim3 : Finset (Fin 3 → ZMod 3) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0],
   ![0, 0, 1], ![0, 1, 1], ![1, 2, 1], ![2, 2, 1], ![1, 2, 2]}

/-- Definitional unfolding of `capSetDim3`. -/
theorem capSetDim3_def :
    capSetDim3 =
      {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0],
       ![0, 0, 1], ![0, 1, 1], ![1, 2, 1], ![2, 2, 1], ![1, 2, 2]} :=
  rfl

/-- The explicit cap set `capSetDim3` has cardinality `9`. -/
@[simp]
theorem card_capSetDim3 : #capSetDim3 = 9 := by decide

/-- The origin `0` belongs to `capSetDim3`. -/
theorem zero_mem_capSetDim3 : (0 : Fin 3 → ZMod 3) ∈ capSetDim3 := by decide

/-- `capSetDim3` contains no nontrivial three-term arithmetic progression in `Fin 3 → ZMod 3`. -/
theorem threeAPFree_capSetDim3 : ThreeAPFree (capSetDim3 : Set (Fin 3 → ZMod 3)) := by decide

/-- In dimension `3`, `addRothNumber` of `Fin 3 → ZMod 3` is at least `9`. -/
theorem nine_le_addRothNumber_dim3 :
    9 ≤ addRothNumber (Finset.univ : Finset (Fin 3 → ZMod 3)) := by
  calc
    9 = #capSetDim3 := card_capSetDim3.symm
    _ ≤ addRothNumber (Finset.univ : Finset (Fin 3 → ZMod 3)) :=
      threeAPFree_capSetDim3.le_addRothNumber (Finset.subset_univ capSetDim3)

/-- The one-dimensional Roth number of `ZMod 3` equals `2`. -/
@[scoped simp]
theorem addRothNumber_zmod_three :
    addRothNumber (Finset.univ : Finset (ZMod 3)) = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, -, ht_card, ht_free⟩ := addRothNumber_spec (Finset.univ : Finset (ZMod 3))
    rw [← ht_card]
    have hle3 : #t ≤ 3 :=
      (Finset.card_le_univ t).trans_eq (by decide : #(Finset.univ : Finset (ZMod 3)) = 3)
    by_contra hgt
    have ht_univ : t = Finset.univ := Finset.eq_univ_of_card t (by simpa using (by omega : #t = 3))
    rw [ht_univ] at ht_free
    exact (by decide : ¬ ThreeAPFree ((Finset.univ : Finset (ZMod 3)) : Set (ZMod 3))) ht_free
  · let pair01 : Finset (ZMod 3) := {0, 1}
    have hcard : #pair01 = 2 := by decide
    have hfree : ThreeAPFree (pair01 : Set (ZMod 3)) := by decide
    calc
      2 = #pair01 := hcard.symm
      _ ≤ addRothNumber (Finset.univ : Finset (ZMod 3)) :=
        hfree.le_addRothNumber (Finset.subset_univ pair01)

/-- **Strict supermultiplicativity in `Fin 3 → ZMod 3`**: the three-fold product of the coordinate
Roth numbers equals `2 ^ 3 = 8`, which is strictly smaller than `addRothNumber` of
`Fin 3 → ZMod 3` (`≥ 9`). -/
theorem strict_supermultiplicativity_dim3_zmod3 :
    ∏ _i : Fin 3, addRothNumber (Finset.univ : Finset (ZMod 3)) <
      addRothNumber (Finset.univ : Finset (Fin 3 → ZMod 3)) := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, addRothNumber_zmod_three]
  exact lt_of_lt_of_le (by norm_num : 2 ^ 3 < 9) nine_le_addRothNumber_dim3

/-- **Block cap-set amplification**: for every `k : ℕ`, grouping `3 * k` coordinates into `k`
blocks of size `3` yields `9 ^ k ≤ addRothNumber (Finset.univ : Finset (Fin (3 * k) → ZMod 3))`. -/
theorem nine_pow_le_addRothNumber_dim_three_mul (k : ℕ) :
    9 ^ k ≤ addRothNumber (Finset.univ : Finset (Fin (3 * k) → ZMod 3)) :=
  (Nat.pow_le_pow_left nine_le_addRothNumber_dim3 k).trans (pow_addRothNumber_univ_le_mul_dim 3 k)

/-- For every `1 ≤ k`, the block-amplified cap set in `Fin (3 * k) → ZMod 3` strictly improves on
the naive product lower bound `8 ^ k = (2 ^ 3) ^ k`. -/
theorem eight_pow_lt_addRothNumber_dim_three_mul {k : ℕ} (hk : 1 ≤ k) :
    8 ^ k < addRothNumber (Finset.univ : Finset (Fin (3 * k) → ZMod 3)) :=
  lt_of_lt_of_le (Nat.pow_lt_pow_left (by norm_num : 8 < 9) (by omega))
    (nine_pow_le_addRothNumber_dim_three_mul k)

end CapSetAmplification

/-! ### 5. Characteristic-Two Collapse, Wrap-Around Sharpness, and Concrete Witnesses -/

section SharpnessAndWitnesses

/-- At modulus `m i = 2`, the wrap-around-free half-box `torusHalfBox (fun _ : Fin r ↦ 2)`
collapses to the singleton `{0}`. -/
@[simp]
theorem torusHalfBox_two (r : ℕ) :
    torusHalfBox (fun _ : Fin r ↦ 2) = {0} := by
  ext x
  rw [mem_torusHalfBox, Finset.mem_singleton, funext_iff]
  constructor
  · intro hx i
    have hi : x i < (2 + 1) / 2 := hx i
    simpa only [Pi.zero_apply] using (by omega : x i = 0)
  · intro hx i
    rw [hx i, Pi.zero_apply]
    omega

/-- At modulus `m i = 2` and squared radius `0`, `torusSphere` equals `{0}`. -/
@[simp]
theorem torusSphere_two_zero (r : ℕ) :
    torusSphere (fun _ : Fin r ↦ 2) 0 = {0} := by
  ext x
  rw [mem_torusSphere, torusHalfBox_two, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, fun hx ↦ ?_⟩
  subst hx
  simp

/-- At modulus `m i = 2` and any nonzero radius `R ≠ 0`, `torusSphere` is empty. -/
theorem torusSphere_two_of_ne_zero (r : ℕ) {R : ℕ} (hR : R ≠ 0) :
    torusSphere (fun _ : Fin r ↦ 2) R = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_torusSphere, torusHalfBox_two, Finset.mem_singleton] at hx
  rcases hx with ⟨rfl, hsum⟩
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hsum
  exact hR hsum.symm

/-- At modulus `m i = 2` and squared radius `0`, `torusSphereZMod` equals `{0}`. -/
@[simp]
theorem torusSphereZMod_two_zero (r : ℕ) :
    torusSphereZMod (fun _ : Fin r ↦ 2) 0 = {0} := by
  rw [torusSphereZMod_def, torusSphere_two_zero, Finset.image_singleton]
  congr 1

/-- Every `ThreeAPFree` subset of a Boolean vector group `ι → ZMod 2` has at most one element,
because any two elements `a, b` satisfy `a + a = 0 = b + b`. -/
theorem threeAPFree_subsingleton_zmod_two {ι : Type*} {s : Set (ι → ZMod 2)}
    (hs : ThreeAPFree s) :
    s.Subsingleton := by
  intro a ha b hb
  have hdouble : a + a = b + b := by
    funext i
    have h2 : ∀ u : ZMod 2, u + u = 0 := by decide
    simp only [Pi.add_apply, h2]
  exact hs ha hb ha hdouble

/-- **Characteristic-two collapse**: for every rank `r : ℕ`, the Roth number of `Fin r → ZMod 2`
equals `1`, demonstrating that no nontrivial progression-free growth is possible when `m i = 2`. -/
@[scoped simp]
theorem addRothNumber_univ_zmod_two (r : ℕ) :
    addRothNumber (Finset.univ : Finset (Fin r → ZMod 2)) = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, -, ht_card, ht_free⟩ := addRothNumber_spec (Finset.univ : Finset (Fin r → ZMod 2))
    rw [← ht_card]
    exact Finset.card_le_one.mpr fun a ha b hb ↦ threeAPFree_subsingleton_zmod_two ht_free ha hb
  · have hfree : ThreeAPFree (({0} : Finset (Fin r → ZMod 2)) : Set (Fin r → ZMod 2)) := by
      rw [Finset.coe_singleton]
      exact threeAPFree_singleton 0
    calc
      1 = #({0} : Finset (Fin r → ZMod 2)) := (Finset.card_singleton 0).symm
      _ ≤ addRothNumber (Finset.univ : Finset (Fin r → ZMod 2)) :=
        hfree.le_addRothNumber (Finset.subset_univ _)

/-- Characteristic-two Roth collapse stated on `MultiTorus (fun _ : Fin r ↦ 2)`. -/
theorem addRothNumber_univ_multiTorus_two (r : ℕ) :
    addRothNumber (Finset.univ : Finset (MultiTorus (fun _ : Fin r ↦ 2))) = 1 :=
  addRothNumber_univ_zmod_two r

/-- Refutation witness at `m i = 2`: for every rank `r : ℕ`, `Fin r → ZMod 2` contains no
two-element `ThreeAPFree` subset (`¬ (2 ≤ addRothNumber Finset.univ)`). -/
theorem not_two_le_addRothNumber_univ_zmod_two (r : ℕ) :
    ¬ (2 ≤ addRothNumber (Finset.univ : Finset (Fin r → ZMod 2))) := by
  rw [addRothNumber_univ_zmod_two]
  omega

/-- Exact equality witness for `multiModulus_behrend_lower_bound` at `m i = 2`: both the Behrend
half-product lower bound and `addRothNumber` evaluate identically to `1` for every `r : ℕ`. -/
theorem multiModulus_behrend_sharp_at_two (r : ℕ) :
    let m : Fin r → ℕ := fun _ ↦ 2
    let halfProd : ℕ := ∏ i : Fin r, (m i + 1) / 2
    (halfProd : ℝ) *
        Real.exp (-4 * Real.sqrt (Fintype.card (Fin r) : ℝ) *
          Real.sqrt (Real.log (halfProd : ℝ))) = 1 ∧
      (addRothNumber (Finset.univ : Finset (∀ i : Fin r, ZMod (m i))) : ℝ) = 1 := by
  intro m halfProd
  have hhp : halfProd = 1 := by simp [halfProd, m]
  exact ⟨by simp [hhp], by simp [m, addRothNumber_univ_zmod_two]⟩

/-- **Sharpness of the half-box bound `x i < (m i + 1) / 2`**: in `{0, 1, 2}^3` (allowing full
coordinates `< 3` rather than `< (3 + 1) / 2 = 2`), the sphere `x_0^2 + x_1^2 + x_2^2 = 5` contains
`{(0, 1, 2), (1, 2, 0), (2, 0, 1)}`, whose modular image in `Fin 3 → ZMod 3` fails to be
`ThreeAPFree` due to coordinate wrap-around (`(0, 1, 2) + (2, 0, 1) = 2 * (1, 2, 0)` mod `3`). -/
theorem exists_fullBoxSphere_not_threeAPFree :
    ∃ S : Finset (Fin 3 → ℕ),
      (∀ x ∈ S, (∀ i, x i < 3) ∧ ∑ i : Fin 3, x i ^ 2 = 5) ∧
      ¬ ThreeAPFree ((S.image (fun x i ↦ (x i : ZMod 3)) : Finset (Fin 3 → ZMod 3)) :
        Set (Fin 3 → ZMod 3)) := by
  refine ⟨{![0, 1, 2], ![1, 2, 0], ![2, 0, 1]}, ?_, by decide⟩
  decide

/-- Concrete cardinality witness for `MultiTorus` on moduli `(3, 5)` (`2 * i + 3` on `Fin 2`). -/
theorem card_multiTorus_three_five :
    Fintype.card (MultiTorus (fun i : Fin 2 ↦ 2 * i.val + 3)) = 15 := by
  rw [card_multiTorus]
  decide

/-- Concrete cardinality witness for `MultiTorus` on moduli `(3, 5, 7)` (`2 * i + 3` on `Fin 3`). -/
theorem card_multiTorus_three_five_seven :
    Fintype.card (MultiTorus (fun i : Fin 3 ↦ 2 * i.val + 3)) = 105 := by
  rw [card_multiTorus]
  decide

/-- Concrete cardinality witness for `piFinsetLift` on `Fin 2 → ℕ`. -/
theorem card_piFinsetLift_finTwo_pair :
    #(piFinsetLift (fun i : Fin 2 ↦ Finset.range (i.val + 2))) = 6 := by decide

/-- Concrete `ThreeAPFree` witness for `piFinsetLift` on `{0, 1} × {0, 1} ⊆ Fin 2 → ZMod 3`. -/
theorem threeAPFree_piFinsetLift_finTwo_binary :
    ThreeAPFree
      (piFinsetLift (fun _ : Fin 2 ↦ ({0, 1} : Finset (ZMod 3))) : Set (Fin 2 → ZMod 3)) :=
  threeAPFree_piFinsetLift fun _ ↦ by decide

/-- Concrete cardinality witness for `torusHalfBox` at `m = ![5, 7]`, yielding `3 * 4 = 12`. -/
theorem card_torusHalfBox_five_seven : #(torusHalfBox ![5, 7]) = 12 := by decide

/-- The zero vector belongs to `torusHalfBox m` whenever every modulus is positive. -/
theorem zero_mem_torusHalfBox {r : ℕ} (m : Fin r → ℕ) [∀ i, NeZero (m i)] :
    (0 : Fin r → ℕ) ∈ torusHalfBox m := by
  rw [mem_torusHalfBox]
  intro i
  have hm_pos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (m i))
  simp only [Pi.zero_apply]
  omega

/-- Concrete witness for `torusSphere` at `m = ![5, 5]`, `R = 1` (`{(1, 0), (0, 1)}`). -/
theorem card_torusSphere_five_five_one : #(torusSphere ![5, 5] 1) = 2 := by decide

/-- Concrete witness for `torusSphere` at `m = ![7, 7]`, `R = 5` (`{(1, 2), (2, 1)}`). -/
theorem card_torusSphere_seven_seven_five : #(torusSphere ![7, 7] 5) = 2 := by decide

/-- Concrete witness for `torusSphereZMod` at `m = ![5, 5]` and `R = 1`. -/
theorem card_torusSphereZMod_five_five_one :
    #(torusSphereZMod ![5, 5] 1) = 2 ∧
      ThreeAPFree (torusSphereZMod ![5, 5] 1 : Set (∀ i : Fin 2, ZMod (![5, 5] i))) :=
  ⟨by rw [card_torusSphereZMod, card_torusSphere_five_five_one],
    threeAPFree_torusSphereZMod ![5, 5] 1⟩

/-- Concrete witness for `torusSphereZMod` at `m = ![7, 7]` and `R = 5`. -/
theorem card_torusSphereZMod_seven_seven_five :
    #(torusSphereZMod ![7, 7] 5) = 2 ∧
      ThreeAPFree (torusSphereZMod ![7, 7] 5 : Set (∀ i : Fin 2, ZMod (![7, 7] i))) :=
  ⟨by rw [card_torusSphereZMod, card_torusSphere_seven_seven_five],
    threeAPFree_torusSphereZMod ![7, 7] 5⟩

end SharpnessAndWitnesses

end Additive.MultiModulus
