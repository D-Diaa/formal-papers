module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Behrend Spheres and Translation-Invariant Three-Variable Equations

This module develops the Behrend–Ruzsa theory for positive-integer-weighted three-variable linear
equations `p • x + q • z = (p + q) • y` (Behrend 1946, *Proc. Nat. Acad. Sci. U.S.A.* 32,
331–332, Ruzsa 1993, *Studia Sci. Math. Hungar.* 28, 139–157, and Tao & Vu 2006, *Additive
Combinatorics*, Cambridge University Press, §10.2 & Exercise 10.2.2) atop Mathlib's `ThreeAPFree`,
`addRothNumber`, `Behrend.box`, `Behrend.sphere`, and `Behrend.map`.

## Main declarations

* `Additive.WeightedRoth.WeightedThreeFree`, `Additive.WeightedRoth.weightedThreeFree_def`,
  `Additive.WeightedRoth.weightedThreeFree_one_one_iff_threeAPFree`,
  `Additive.WeightedRoth.weightedThreeFree_one_one_iff_eq_ends`,
  `Additive.WeightedRoth.nsmul_two_injective_zmod_of_odd`.
* `Additive.WeightedRoth.weightedRothNumber`, `Additive.WeightedRoth.weightedRothNumber_def`,
  `Additive.WeightedRoth.weightedRothNumber_le`,
  `Additive.WeightedRoth.weightedRothNumber_spec`,
  `Additive.WeightedRoth.weightedRothNumber_one_one_eq_addRothNumber`.
* `Additive.WeightedRoth.barycentric_sq_identity_coord`,
  `Additive.WeightedRoth.barycentric_quadratic_identity`,
  `Additive.WeightedRoth.weightedThreeFree_int_sphere`,
  `Additive.WeightedRoth.weightedThreeFree_behrendSphere`,
  `Additive.WeightedRoth.signed_digits_eq_zero_of_sum_eq_zero`.
* `Additive.WeightedRoth.weightedBase`, `Additive.WeightedRoth.weightedBehrendSet`,
  `Additive.WeightedRoth.weightedThreeFree_weightedBehrendSet`,
  `Additive.WeightedRoth.weightedBehrendSet_spec`.
* `Additive.WeightedRoth.weightedBehrendConst`,
  `Additive.WeightedRoth.exists_weightedBehrendSet_lower_bound`,
  `Additive.WeightedRoth.exists_weightedThreeFree_subset_Icc`,
  `Additive.WeightedRoth.weightedRothNumber_Icc_lower_bound`,
  `Additive.WeightedRoth.exists_rpow_weightedThreeFree_subset_Icc`.
* `Additive.WeightedRoth.ruzsaResidueProg`,
  `Additive.WeightedRoth.exists_linear_density_solution_free_of_add_ne`,
  `Additive.WeightedRoth.solution_free_iff_empty_of_add_eq`,
  `Additive.WeightedRoth.not_weightedThreeFree_subcritical_base`,
  `Additive.WeightedRoth.not_weightedThreeFree_subcritical_base_two_one`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive.WeightedRoth

/-! ### 1. Weighted Three-Free Sets and Structural Invariance -/

section WeightedThreeFree

variable {M : Type*} [AddCommMonoid M]

/-- A subset `S` of `M` is `(p, q)`-weighted three-free if every solution in `S` to
`p • x + q • z = (p + q) • y` is trivial (`x = y` and `z = y`). -/
def WeightedThreeFree (p q : ℕ) (S : Set M) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → p • x + q • z = (p + q) • y → x = y ∧ z = y

/-- Definitional unfolding of `WeightedThreeFree`. -/
theorem weightedThreeFree_def (p q : ℕ) (S : Set M) :
    WeightedThreeFree p q S =
      (∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S →
        p • x + q • z = (p + q) • y → x = y ∧ z = y) := rfl

/-- Equivalence characterization of `WeightedThreeFree`. -/
theorem weightedThreeFree_iff {p q : ℕ} {S : Set M} :
    WeightedThreeFree p q S ↔
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S →
        p • x + q • z = (p + q) • y → x = y ∧ z = y := Iff.rfl

/-- Decidability of `WeightedThreeFree p q` on finite subsets coerced to `Set M`. -/
scoped instance instDecidableWeightedThreeFree [DecidableEq M] {p q : ℕ} {s : Finset M} :
    Decidable (WeightedThreeFree p q (s : Set M)) :=
  decidable_of_iff
    (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, p • x + q • z = (p + q) • y → x = y ∧ z = y) Iff.rfl

/-- The empty set is `(p, q)`-weighted three-free for all `p, q : ℕ`. -/
@[simp]
theorem weightedThreeFree_empty (p q : ℕ) : WeightedThreeFree p q (∅ : Set M) :=
  fun _ hx ↦ hx.elim

/-- Every subsingleton set is `(p, q)`-weighted three-free. -/
theorem WeightedThreeFree.of_subsingleton {p q : ℕ} {S : Set M} (hS : S.Subsingleton) :
    WeightedThreeFree p q S :=
  fun _ hx _ hy _ hz _ ↦ ⟨hS hx hy, hS hz hy⟩

/-- Every singleton `{a}` is `(p, q)`-weighted three-free for all `p, q : ℕ`. -/
@[simp]
theorem weightedThreeFree_singleton (p q : ℕ) (a : M) : WeightedThreeFree p q ({a} : Set M) :=
  WeightedThreeFree.of_subsingleton Set.subsingleton_singleton

/-- `WeightedThreeFree` is hereditary under passing to subsets. -/
theorem WeightedThreeFree.mono {p q : ℕ} {S T : Set M} (hTS : T ⊆ S)
    (hS : WeightedThreeFree p q S) : WeightedThreeFree p q T :=
  fun _ hx _ hy _ hz heq ↦ hS (hTS hx) (hTS hy) (hTS hz) heq

/-- Symmetry of `WeightedThreeFree` under swapping `p` and `q`. -/
theorem WeightedThreeFree.symm {p q : ℕ} {S : Set M} (hS : WeightedThreeFree p q S) :
    WeightedThreeFree q p S := by
  intro x hx y hy z hz heq
  have hswap : p • z + q • x = (p + q) • y := by rw [add_comm (p • z) (q • x), heq, add_comm p q]
  exact (hS hz hy hx hswap).symm

/-- `WeightedThreeFree p q S` holds if and only if `WeightedThreeFree q p S` holds. -/
theorem weightedThreeFree_comm {p q : ℕ} {S : Set M} :
    WeightedThreeFree p q S ↔ WeightedThreeFree q p S :=
  ⟨WeightedThreeFree.symm, WeightedThreeFree.symm⟩

/-- `WeightedThreeFree` is closed under Cartesian products of sets. -/
theorem WeightedThreeFree.prod {N : Type*} [AddCommMonoid N] {p q : ℕ} {S : Set M} {T : Set N}
    (hS : WeightedThreeFree p q S) (hT : WeightedThreeFree p q T) :
    WeightedThreeFree p q (S ×ˢ T) := by
  intro x hx y hy z hz heq
  obtain ⟨hx1, hz1⟩ := hS hx.1 hy.1 hz.1 (congr_arg Prod.fst heq)
  obtain ⟨hx2, hz2⟩ := hT hx.2 hy.2 hz.2 (congr_arg Prod.snd heq)
  exact ⟨Prod.ext hx1 hx2, Prod.ext hz1 hz2⟩

/-- `WeightedThreeFree` is reflected along additive monoid homomorphisms injective on `S`. -/
theorem WeightedThreeFree.of_image {N : Type*} [AddCommMonoid N] {p q : ℕ} {S : Set M}
    (f : M →+ N) (hinj : S.InjOn f) (himg : WeightedThreeFree p q (f '' S)) :
    WeightedThreeFree p q S := by
  intro x hx y hy z hz heq
  have hf_eq : p • f x + q • f z = (p + q) • f y := by
    rw [← map_nsmul, ← map_nsmul, ← map_add, heq, map_nsmul]
  obtain ⟨hfx, hfz⟩ :=
    himg (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy) (Set.mem_image_of_mem f hz) hf_eq
  exact ⟨hinj hx hy hfx, hinj hz hy hfz⟩

/-- Forward dilation invariance `x ↦ k • x` of `WeightedThreeFree` when `k • ·` is injective. -/
theorem WeightedThreeFree.image_nsmul {p q k : ℕ} {S : Set M}
    (hk : Function.Injective (fun x : M ↦ k • x)) (hS : WeightedThreeFree p q S) :
    WeightedThreeFree p q ((fun x ↦ k • x) '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ heq
  have hscale : k • (p • x + q • z) = k • ((p + q) • y) := by
    calc k • (p • x + q • z) = p • (k • x) + q • (k • z) := by
            rw [nsmul_add, ← mul_nsmul, ← mul_nsmul, ← mul_nsmul, ← mul_nsmul,
              mul_comm k p, mul_comm k q]
      _ = k • ((p + q) • y) := by rw [heq, ← mul_nsmul, ← mul_nsmul, mul_comm (p + q) k]
  obtain ⟨rfl, rfl⟩ := hS hx hy hz (hk hscale)
  exact ⟨rfl, rfl⟩

/-- Exact dilation invariance `x ↦ k • x` of `WeightedThreeFree` when `k • ·` is injective. -/
theorem weightedThreeFree_image_nsmul_iff {p q k : ℕ} {S : Set M}
    (hk : Function.Injective (fun x : M ↦ k • x)) :
    WeightedThreeFree p q ((fun x ↦ k • x) '' S) ↔ WeightedThreeFree p q S := by
  refine ⟨fun himg ↦ ?_, WeightedThreeFree.image_nsmul hk⟩
  let fk : M →+ M :=
    { toFun := fun x ↦ k • x, map_zero' := nsmul_zero k, map_add' := fun a b ↦ nsmul_add a b k }
  exact WeightedThreeFree.of_image fk hk.injOn himg

/-- Forward translation invariance `x ↦ c + x` of `WeightedThreeFree` in cancellative monoids. -/
theorem WeightedThreeFree.image_add_left [IsCancelAdd M] {p q : ℕ} {S : Set M} (c : M)
    (hS : WeightedThreeFree p q S) : WeightedThreeFree p q ((fun x ↦ c + x) '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ heq
  have hlin : (p + q) • c + (p • x + q • z) = (p + q) • c + (p + q) • y := by
    calc (p + q) • c + (p • x + q • z) = p • (c + x) + q • (c + z) := by
            rw [add_nsmul, nsmul_add, nsmul_add]
            abel
      _ = (p + q) • c + (p + q) • y := by rw [heq, nsmul_add]
  obtain ⟨rfl, rfl⟩ := hS hx hy hz (add_left_cancel hlin)
  exact ⟨rfl, rfl⟩

/-- Exact translation invariance `x ↦ c + x` of `WeightedThreeFree` in cancellative monoids. -/
@[simp]
theorem weightedThreeFree_image_add_left [IsCancelAdd M] (p q : ℕ) (c : M) (S : Set M) :
    WeightedThreeFree p q ((fun x ↦ c + x) '' S) ↔ WeightedThreeFree p q S := by
  refine ⟨fun himg x hx y hy z hz heq ↦ ?_, WeightedThreeFree.image_add_left c⟩
  have hshift : p • (c + x) + q • (c + z) = (p + q) • (c + y) := by
    calc p • (c + x) + q • (c + z) = (p + q) • c + (p • x + q • z) := by
            rw [add_nsmul, nsmul_add, nsmul_add]
            abel
      _ = (p + q) • (c + y) := by rw [heq, nsmul_add]
  obtain ⟨hcx, hcz⟩ := himg (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
    (Set.mem_image_of_mem _ hz) hshift
  exact ⟨add_left_cancel hcx, add_left_cancel hcz⟩

/-- Exact right-translation invariance `x ↦ x + c` of `WeightedThreeFree`. -/
@[simp]
theorem weightedThreeFree_image_add_right [IsCancelAdd M] (p q : ℕ) (c : M) (S : Set M) :
    WeightedThreeFree p q ((fun x ↦ x + c) '' S) ↔ WeightedThreeFree p q S := by
  have hfun : (fun x : M ↦ x + c) = (fun x : M ↦ c + x) := funext fun x ↦ add_comm x c
  rw [hfun]
  exact weightedThreeFree_image_add_left p q c S

/-- Combined affine invariance `x ↦ c + k • x` on cancellative monoids when `k • ·` is injective. -/
theorem weightedThreeFree_image_affine_iff [IsCancelAdd M] {p q k : ℕ} (c : M) {S : Set M}
    (hk : Function.Injective (fun x : M ↦ k • x)) :
    WeightedThreeFree p q ((fun x ↦ c + k • x) '' S) ↔ WeightedThreeFree p q S := by
  have hcomp :
      ((fun x : M ↦ c + k • x) '' S) = ((fun y : M ↦ c + y) '' ((fun x : M ↦ k • x) '' S)) := by
    rw [Set.image_image]
  rw [hcomp, weightedThreeFree_image_add_left, weightedThreeFree_image_nsmul_iff hk]

/-- Nonzero dilation invariance `x ↦ k • x` of `WeightedThreeFree` on `ℕ`. -/
theorem weightedThreeFree_image_nsmul_nat_iff {p q k : ℕ} (hk : k ≠ 0) (S : Set ℕ) :
    WeightedThreeFree p q ((fun x : ℕ ↦ k • x) '' S) ↔ WeightedThreeFree p q S :=
  weightedThreeFree_image_nsmul_iff fun _ _ h ↦ mul_left_cancel₀ hk h

/-- Nonzero dilation invariance `x ↦ k • x` of `WeightedThreeFree` on `ℤ`. -/
theorem weightedThreeFree_image_nsmul_int_iff {p q k : ℕ} (hk : k ≠ 0) (S : Set ℤ) :
    WeightedThreeFree p q ((fun x : ℤ ↦ k • x) '' S) ↔ WeightedThreeFree p q S := by
  refine weightedThreeFree_image_nsmul_iff fun a b h ↦ ?_
  simp only [nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk) h

end WeightedThreeFree

/-! ### 2. Bridge at `(p, q) = (1, 1)` and Weighted Roth Numbers -/

section Bridge

/-- On any additive commutative monoid, `WeightedThreeFree 1 1 S` implies `ThreeAPFree S`. -/
theorem WeightedThreeFree.threeAPFree {M : Type*} [AddCommMonoid M] {S : Set M}
    (hS : WeightedThreeFree 1 1 S) : ThreeAPFree S := by
  intro a ha b hb c hc habc
  have heq : (1 : ℕ) • a + (1 : ℕ) • c = (1 + 1) • b := by
    simpa only [add_nsmul, one_nsmul] using habc
  exact (hS ha hb hc heq).1

/-- **Bridge at `(p, q) = (1, 1)`**: on any cancellative additive commutative monoid `M` (including
`ℕ`, `ℤ`, `ℝ`, `Fin n → ℕ`, and `ZMod m`), `WeightedThreeFree 1 1 S ↔ ThreeAPFree S`. -/
theorem weightedThreeFree_one_one_iff_threeAPFree {M : Type*} [AddCommMonoid M] [IsCancelAdd M]
    {S : Set M} : WeightedThreeFree 1 1 S ↔ ThreeAPFree S := by
  refine ⟨WeightedThreeFree.threeAPFree, fun hS x hx y hy z hz heq ↦ ?_⟩
  have habc : x + z = y + y := by simpa only [add_nsmul, one_nsmul] using heq
  have hxy : x = y := hS hx hy hz habc
  rw [hxy] at habc
  exact ⟨hxy, add_left_cancel habc⟩

/-- Endpoint-equality characterization at `(p, q) = (1, 1)` when `2 • ·` is injective. -/
theorem weightedThreeFree_one_one_iff_eq_ends {M : Type*} [AddCommMonoid M]
    (h2 : Function.Injective (fun x : M ↦ (2 : ℕ) • x)) {S : Set M} :
    WeightedThreeFree 1 1 S ↔
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x + z = y + y → x = z := by
  refine ⟨fun hS x hx y hy z hz habc ↦ ?_, fun hend x hx y hy z hz heq ↦ ?_⟩
  · have heq : (1 : ℕ) • x + (1 : ℕ) • z = (1 + 1) • y := by
      simpa only [add_nsmul, one_nsmul] using habc
    obtain ⟨hxy, hzy⟩ := hS hx hy hz heq
    exact hxy.trans hzy.symm
  · have habc : x + z = y + y := by simpa only [add_nsmul, one_nsmul] using heq
    have hxz : x = z := hend hx hy hz habc
    have h2eq : (2 : ℕ) • x = (2 : ℕ) • y := by rw [two_nsmul, two_nsmul, ← habc, hxz]
    have hxy : x = y := h2 h2eq
    exact ⟨hxy, hxz.symm.trans hxy⟩

/-- Specialization of the `(1, 1)` bridge to `ℕ`. -/
theorem weightedThreeFree_one_one_nat_iff (S : Set ℕ) :
    WeightedThreeFree 1 1 S ↔ ThreeAPFree S := weightedThreeFree_one_one_iff_threeAPFree

/-- Specialization of the `(1, 1)` bridge to `ℤ`. -/
theorem weightedThreeFree_one_one_int_iff (S : Set ℤ) :
    WeightedThreeFree 1 1 S ↔ ThreeAPFree S := weightedThreeFree_one_one_iff_threeAPFree

/-- Specialization of the `(1, 1)` bridge to `ℝ`. -/
theorem weightedThreeFree_one_one_real_iff (S : Set ℝ) :
    WeightedThreeFree 1 1 S ↔ ThreeAPFree S := weightedThreeFree_one_one_iff_threeAPFree

/-- Specialization of the `(1, 1)` bridge to `Fin n → ℕ`. -/
theorem weightedThreeFree_one_one_pi_nat_iff {n : ℕ} (S : Set (Fin n → ℕ)) :
    WeightedThreeFree 1 1 S ↔ ThreeAPFree S := weightedThreeFree_one_one_iff_threeAPFree

/-- On any odd-modulus residue ring `ZMod m`, doubling `x ↦ 2 • x` is injective. -/
theorem nsmul_two_injective_zmod_of_odd {m : ℕ} (hm : Odd m) :
    Function.Injective (fun x : ZMod m ↦ (2 : ℕ) • x) := by
  obtain ⟨t, rfl⟩ := hm
  intro x y hxy
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hxy
  have hinv : ((t + 1 : ℕ) : ZMod (2 * t + 1)) * 2 = 1 := by
    have hcast :
        ((t + 1 : ℕ) : ZMod (2 * t + 1)) * 2 = ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) + 1 := by
      push_cast
      ring
    rw [hcast, ZMod.natCast_self, zero_add]
  calc x = (((t + 1 : ℕ) : ZMod (2 * t + 1)) * 2) * x := by rw [hinv, one_mul]
    _ = ((t + 1 : ℕ) : ZMod (2 * t + 1)) * (2 * y) := by rw [mul_assoc, hxy]
    _ = y := by rw [← mul_assoc, hinv, one_mul]

/-- On odd-order `ZMod m`, both `ThreeAPFree S` and endpoint equality `x + z = y + y → x = z`
coincide with `WeightedThreeFree 1 1 S`. -/
theorem weightedThreeFree_one_one_zmod_iff_eq_ends {m : ℕ} (hm : Odd m) (S : Set (ZMod m)) :
    WeightedThreeFree 1 1 S ↔
      (ThreeAPFree S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x + z = y + y → x = z) := by
  rw [← weightedThreeFree_one_one_iff_threeAPFree]
  rw [← weightedThreeFree_one_one_iff_eq_ends (nsmul_two_injective_zmod_of_odd hm)]
  exact ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩

/-- Sharpness of `2 • ·`-injectivity: in `ZMod 2`, `Set.univ` satisfies `x + z = y + y → x = z`,
yet fails `WeightedThreeFree 1 1` via `0 + 0 = 1 + 1`. -/
theorem not_eq_ends_iff_weightedThreeFree_zmod_two :
    (∀ x ∈ (Set.univ : Set (ZMod 2)), ∀ y ∈ (Set.univ : Set (ZMod 2)),
      ∀ z ∈ (Set.univ : Set (ZMod 2)), x + z = y + y → x = z) ∧
    ¬ WeightedThreeFree 1 1 (Set.univ : Set (ZMod 2)) := by
  have hend : ∀ x y z : ZMod 2, x + z = y + y → x = z := by decide
  refine ⟨fun x _ y _ z _ habc ↦ hend x y z habc, fun hfree ↦ ?_⟩
  have h01 : (1 : ℕ) • (0 : ZMod 2) + (1 : ℕ) • (0 : ZMod 2) = (1 + 1) • (1 : ZMod 2) := by
    decide
  exact absurd (hfree (Set.mem_univ 0) (Set.mem_univ 1) (Set.mem_univ 0) h01).1 (by decide)

end Bridge

section WeightedRothNumber

variable {M : Type*} [AddCommMonoid M] [DecidableEq M]

/-- The `(p, q)`-weighted Roth number of `s`: the largest cardinality `m ≤ #s` of a subset `t ⊆ s`
satisfying `WeightedThreeFree p q (t : Set M)`. -/
def weightedRothNumber (p q : ℕ) (s : Finset M) : ℕ :=
  Nat.findGreatest (fun m ↦ ∃ t ⊆ s, #t = m ∧ WeightedThreeFree p q (t : Set M)) #s

/-- Definitional unfolding of `weightedRothNumber`. -/
theorem weightedRothNumber_def (p q : ℕ) (s : Finset M) :
    weightedRothNumber p q s =
      Nat.findGreatest (fun m ↦ ∃ t ⊆ s, #t = m ∧ WeightedThreeFree p q (t : Set M)) #s := rfl

/-- `weightedRothNumber p q s` never exceeds `#s`. -/
theorem weightedRothNumber_le (p q : ℕ) (s : Finset M) : weightedRothNumber p q s ≤ #s :=
  Nat.findGreatest_le #s

/-- Attainment witness for `weightedRothNumber p q s`. -/
theorem weightedRothNumber_spec (p q : ℕ) (s : Finset M) :
    ∃ t ⊆ s, #t = weightedRothNumber p q s ∧ WeightedThreeFree p q (t : Set M) :=
  Nat.findGreatest_spec (P := fun m ↦ ∃ t ⊆ s, #t = m ∧ WeightedThreeFree p q (t : Set M))
    (Nat.zero_le #s) ⟨∅, empty_subset s, card_empty, by
      rw [coe_empty]
      exact weightedThreeFree_empty p q⟩

/-- Every `(p, q)`-weighted three-free subset `t ⊆ s` satisfies `#t ≤ weightedRothNumber p q s`. -/
theorem WeightedThreeFree.le_weightedRothNumber {p q : ℕ} {t s : Finset M}
    (ht : WeightedThreeFree p q (t : Set M)) (hts : t ⊆ s) : #t ≤ weightedRothNumber p q s :=
  Nat.le_findGreatest (card_le_card hts) ⟨t, hts, rfl, ht⟩

/-- If `s` itself is `(p, q)`-weighted three-free, then `weightedRothNumber p q s = #s`. -/
theorem WeightedThreeFree.weightedRothNumber_eq {p q : ℕ} {s : Finset M}
    (hs : WeightedThreeFree p q (s : Set M)) : weightedRothNumber p q s = #s :=
  (weightedRothNumber_le p q s).antisymm (hs.le_weightedRothNumber Subset.rfl)

/-- The weighted Roth number of `∅` is `0`. -/
@[simp]
theorem weightedRothNumber_empty (p q : ℕ) : weightedRothNumber p q (∅ : Finset M) = 0 :=
  Nat.eq_zero_of_le_zero ((weightedRothNumber_le p q ∅).trans card_empty.le)

/-- The weighted Roth number of `{a}` is `1`. -/
@[simp]
theorem weightedRothNumber_singleton (p q : ℕ) (a : M) :
    weightedRothNumber p q ({a} : Finset M) = 1 := by
  have hfree : WeightedThreeFree p q (({a} : Finset M) : Set M) := by
    rw [coe_singleton]
    exact weightedThreeFree_singleton p q a
  rw [hfree.weightedRothNumber_eq, card_singleton]

/-- Monotonicity of `weightedRothNumber` under finset inclusion. -/
theorem weightedRothNumber_mono {p q : ℕ} {s₁ s₂ : Finset M} (h : s₁ ⊆ s₂) :
    weightedRothNumber p q s₁ ≤ weightedRothNumber p q s₂ := by
  obtain ⟨t, hts₁, hcard, ht⟩ := weightedRothNumber_spec p q s₁
  rw [← hcard]
  exact ht.le_weightedRothNumber (hts₁.trans h)

/-- Symmetry of `weightedRothNumber` in `p` and `q`. -/
theorem weightedRothNumber_comm (p q : ℕ) (s : Finset M) :
    weightedRothNumber p q s = weightedRothNumber q p s := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, hts, hcard, ht⟩ := weightedRothNumber_spec p q s
    rw [← hcard]
    exact ht.symm.le_weightedRothNumber hts
  · obtain ⟨t, hts, hcard, ht⟩ := weightedRothNumber_spec q p s
    rw [← hcard]
    exact ht.symm.le_weightedRothNumber hts

/-- Subadditivity of `weightedRothNumber` under finset union. -/
theorem weightedRothNumber_union_le (p q : ℕ) (s₁ s₂ : Finset M) :
    weightedRothNumber p q (s₁ ∪ s₂) ≤
      weightedRothNumber p q s₁ + weightedRothNumber p q s₂ := by
  obtain ⟨t, htu, hcard, ht⟩ := weightedRothNumber_spec p q (s₁ ∪ s₂)
  have ht1 : #(t ∩ s₁) ≤ weightedRothNumber p q s₁ := by
    refine WeightedThreeFree.le_weightedRothNumber ?_ inter_subset_right
    rw [coe_inter]
    exact ht.mono Set.inter_subset_left
  have ht2 : #(t ∩ s₂) ≤ weightedRothNumber p q s₂ := by
    refine WeightedThreeFree.le_weightedRothNumber ?_ inter_subset_right
    rw [coe_inter]
    exact ht.mono Set.inter_subset_left
  calc weightedRothNumber p q (s₁ ∪ s₂) = #(t ∩ s₁ ∪ t ∩ s₂) := by
          rw [← hcard, ← inter_union_distrib_left, inter_eq_left.mpr htu]
    _ ≤ #(t ∩ s₁) + #(t ∩ s₂) := card_union_le (t ∩ s₁) (t ∩ s₂)
    _ ≤ weightedRothNumber p q s₁ + weightedRothNumber p q s₂ := Nat.add_le_add ht1 ht2

/-- Translation invariance of `weightedRothNumber` along `addLeftEmbedding c`. -/
@[simp]
theorem weightedRothNumber_map_add_left [IsCancelAdd M] (p q : ℕ) (c : M) (s : Finset M) :
    weightedRothNumber p q (s.map (addLeftEmbedding c)) = weightedRothNumber p q s := by
  have hfun : (⇑(addLeftEmbedding c) : M → M) = fun x ↦ c + x := rfl
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hus, hcard, hu⟩ := weightedRothNumber_spec p q (s.map (addLeftEmbedding c))
    obtain ⟨v, hvs, rfl⟩ := subset_map_iff.mp hus
    rw [← hcard, v.card_map]
    rw [coe_map, hfun] at hu
    exact ((weightedThreeFree_image_add_left p q c (v : Set M)).mp hu).le_weightedRothNumber hvs
  · obtain ⟨u, hus, hcard, hu⟩ := weightedRothNumber_spec p q s
    have hmap : WeightedThreeFree p q ((u.map (addLeftEmbedding c) : Finset M) : Set M) := by
      rw [coe_map, hfun]
      exact (weightedThreeFree_image_add_left p q c (u : Set M)).mpr hu
    rw [← hcard, ← u.card_map (addLeftEmbedding c)]
    exact hmap.le_weightedRothNumber (map_subset_map.mpr hus)

/-- On any cancellative additive commutative monoid, `weightedRothNumber 1 1 s = addRothNumber s`.
-/
theorem weightedRothNumber_one_one_eq_addRothNumber_of_isCancelAdd [IsCancelAdd M]
    (s : Finset M) : weightedRothNumber 1 1 s = addRothNumber s := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, hts, hcard, ht⟩ := weightedRothNumber_spec 1 1 s
    rw [← hcard]
    exact ht.threeAPFree.le_addRothNumber hts
  · obtain ⟨t, hts, hcard, ht⟩ := addRothNumber_spec s
    rw [← hcard]
    exact (weightedThreeFree_one_one_iff_threeAPFree.mpr ht).le_weightedRothNumber hts

/-- On `ℕ`, `weightedRothNumber 1 1 s` equals Mathlib's `addRothNumber s`. -/
@[simp]
theorem weightedRothNumber_one_one_eq_addRothNumber (s : Finset ℕ) :
    weightedRothNumber 1 1 s = addRothNumber s :=
  weightedRothNumber_one_one_eq_addRothNumber_of_isCancelAdd s

end WeightedRothNumber

/-! ### 3. Barycentric Quadratic Identity and Carry-Free Base `(p + q) * (d - 1) + 1` -/

section WeightedSphereAndBase

/-- Coordinatewise barycentric quadratic identity over any commutative ring `R`: whenever
`P * a + Q * c = (P + Q) * b`, `(P + Q) * (P * a ^ 2 + Q * c ^ 2 - (P + Q) * b ^ 2) =
P * Q * (a - c) ^ 2`. -/
theorem barycentric_sq_identity_coord {R : Type*} [CommRing R] {P Q a b c : R}
    (h : P * a + Q * c = (P + Q) * b) :
    (P + Q) * (P * a ^ 2 + Q * c ^ 2 - (P + Q) * b ^ 2) = P * Q * (a - c) ^ 2 := by
  linear_combination ((P * a + Q * c) + (P + Q) * b) * h

/-- **Exact barycentric quadratic identity on `Fin n → ℤ`**: whenever `p • x + q • z = (p + q) • y`
in `Fin n → ℤ`, `(p + q : ℤ) * ((p : ℤ) * ∑ i, x i ^ 2 + (q : ℤ) * ∑ i, z i ^ 2 -
(p + q : ℤ) * ∑ i, y i ^ 2) = (p : ℤ) * (q : ℤ) * ∑ i, (x i - z i) ^ 2`. -/
theorem barycentric_quadratic_identity {n p q : ℕ} {x y z : Fin n → ℤ}
    (h : p • x + q • z = (p + q) • y) :
    (p + q : ℤ) *
        ((p : ℤ) * ∑ i, x i ^ 2 + (q : ℤ) * ∑ i, z i ^ 2 - (p + q : ℤ) * ∑ i, y i ^ 2) =
      (p : ℤ) * (q : ℤ) * ∑ i, (x i - z i) ^ 2 := by
  have hcoord : ∀ i : Fin n, (p : ℤ) * x i + (q : ℤ) * z i = ((p : ℤ) + (q : ℤ)) * y i := by
    intro i
    have hi := congr_fun h i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply] at hi
    simpa only [nsmul_eq_mul, Nat.cast_add] using hi
  calc (p + q : ℤ) *
        ((p : ℤ) * ∑ i, x i ^ 2 + (q : ℤ) * ∑ i, z i ^ 2 - (p + q : ℤ) * ∑ i, y i ^ 2)
      = ∑ i : Fin n, ((p : ℤ) + (q : ℤ)) *
          ((p : ℤ) * x i ^ 2 + (q : ℤ) * z i ^ 2 - ((p : ℤ) + (q : ℤ)) * y i ^ 2) := by
          rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    _ = ∑ i : Fin n, (p : ℤ) * (q : ℤ) * (x i - z i) ^ 2 :=
          sum_congr rfl fun i _ ↦ barycentric_sq_identity_coord (hcoord i)
    _ = (p : ℤ) * (q : ℤ) * ∑ i, (x i - z i) ^ 2 := (mul_sum univ _ _).symm

/-- For all `1 ≤ p`, `1 ≤ q`, `n : ℕ`, and `r : ℤ`, the integer Euclidean sphere
`{x : Fin n → ℤ | ∑ i, x i ^ 2 = r}` satisfies `WeightedThreeFree p q`. -/
theorem weightedThreeFree_int_sphere {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (r : ℤ) :
    WeightedThreeFree p q {x : Fin n → ℤ | ∑ i, x i ^ 2 = r} := by
  intro x hx y hy z hz heq
  have hquad := barycentric_quadratic_identity heq
  rw [hx, hy, hz] at hquad
  have hlhs : (p + q : ℤ) * ((p : ℤ) * r + (q : ℤ) * r - (p + q : ℤ) * r) = 0 := by ring
  rw [hlhs] at hquad
  have hpq_pos : (0 : ℤ) < (p : ℤ) * (q : ℤ) := by exact_mod_cast Nat.mul_pos hp hq
  have hsum_zero : ∑ i : Fin n, (x i - z i) ^ 2 = 0 :=
    (mul_eq_zero.mp hquad.symm).resolve_left hpq_pos.ne'
  have hxz : x = z := funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i (mem_univ i)))
  subst hxz
  have hxy : x = y := by
    funext i
    have hi := congr_fun heq i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply] at hi
    simp only [nsmul_eq_mul, Nat.cast_add] at hi
    have hsum_pos : (0 : ℤ) < (p : ℤ) + (q : ℤ) := by omega
    exact mul_left_cancel₀ hsum_pos.ne' (by linarith)
  exact ⟨hxy, hxy⟩

/-- **Weighted strict convexity of `Behrend.sphere`**: for all `1 ≤ p`, `1 ≤ q`, and `n d k : ℕ`,
`(Behrend.sphere n d k : Set (Fin n → ℕ))` satisfies `WeightedThreeFree p q`. -/
theorem weightedThreeFree_behrendSphere {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (n d k : ℕ) :
    WeightedThreeFree p q (Behrend.sphere n d k : Set (Fin n → ℕ)) := by
  let castHom : (Fin n → ℕ) →+ (Fin n → ℤ) :=
    { toFun := fun v i ↦ (v i : ℤ)
      map_zero' := funext fun _ ↦ Nat.cast_zero
      map_add' := fun u v ↦ funext fun i ↦ Nat.cast_add (u i) (v i) }
  have hinj : Function.Injective castHom := fun _ _ huv ↦
    funext fun i ↦ Int.ofNat.inj (congr_fun huv i)
  refine WeightedThreeFree.of_image castHom hinj.injOn ((weightedThreeFree_int_sphere hp hq k).mono
    ?_)
  rintro _ ⟨v, hv, rfl⟩
  change ∑ i : Fin n, (v i : ℤ) ^ 2 = (k : ℤ)
  exact_mod_cast (mem_filter.mp hv).2

/-- Carry-free uniqueness of signed base-`B` expansions: if `|c j| < B` for all `j : Fin n` and
`∑ j : Fin n, c j * (B : ℤ) ^ (j : ℕ) = 0`, then `c j = 0` for all `j : Fin n`. -/
theorem signed_digits_eq_zero_of_sum_eq_zero :
    ∀ {n B : ℕ} {c : Fin n → ℤ},
      (∀ j : Fin n, |c j| < (B : ℤ)) → ∑ j : Fin n, c j * (B : ℤ) ^ (j : ℕ) = 0 →
        ∀ j : Fin n, c j = 0
  | 0, _, _, _, _, j => j.elim0
  | n + 1, B, c, hc, hsum, j => by
    rw [Fin.sum_univ_succ] at hsum
    have hpull : ∑ i : Fin n, c i.succ * (B : ℤ) ^ (i.val + 1) =
        (B : ℤ) * ∑ i : Fin n, c i.succ * (B : ℤ) ^ i.val := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at hsum
    rw [hpull] at hsum
    have hc0 : c 0 = 0 := by
      set q₀ : ℤ := -∑ i : Fin n, c i.succ * (B : ℤ) ^ i.val
      have hdiv : c 0 = (B : ℤ) * q₀ := by
        dsimp only [q₀]
        linarith
      by_contra hne
      have hq_ne : q₀ ≠ 0 := fun hq0 ↦ hne (by rw [hdiv, hq0, mul_zero])
      have habs : (B : ℤ) ≤ |c 0| := by
        rw [hdiv, abs_mul, abs_of_nonneg (Nat.cast_nonneg B)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg B) (Int.one_le_abs hq_ne)
      linarith [hc 0]
    have hB_pos : (0 : ℤ) < (B : ℤ) := lt_of_le_of_lt (abs_nonneg (c 0)) (hc 0)
    have htail : ∑ i : Fin n, c i.succ * (B : ℤ) ^ i.val = 0 := by
      rw [hc0, zero_add] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hB_pos.ne'
    exact Fin.cases hc0 (fun i ↦ signed_digits_eq_zero_of_sum_eq_zero (fun m ↦ hc m.succ) htail i) j

/-- The sharp carry-free radix `(p + q) * (d - 1) + 1` for encoding `Behrend.sphere n d k`. -/
def weightedBase (p q d : ℕ) : ℕ := (p + q) * (d - 1) + 1

/-- Definitional unfolding of `weightedBase`. -/
theorem weightedBase_def (p q d : ℕ) : weightedBase p q d = (p + q) * (d - 1) + 1 := rfl

/-- At `d = 0`, `weightedBase p q 0 = 1`. -/
@[simp]
theorem weightedBase_zero_right (p q : ℕ) : weightedBase p q 0 = 1 := by simp [weightedBase]

/-- At `d = 1`, `weightedBase p q 1 = 1`. -/
@[simp]
theorem weightedBase_one_right (p q : ℕ) : weightedBase p q 1 = 1 := by simp [weightedBase]

/-- Symmetry of `weightedBase` in `p` and `q`. -/
theorem weightedBase_comm (p q d : ℕ) : weightedBase p q d = weightedBase q p d := by
  simp [weightedBase, add_comm]

/-- `weightedBase p q d` is always at least `1`. -/
theorem one_le_weightedBase (p q d : ℕ) : 1 ≤ weightedBase p q d :=
  Nat.le_add_left 1 ((p + q) * (d - 1))

/-- Whenever `1 ≤ p + q`, `d ≤ weightedBase p q d`. -/
theorem le_weightedBase {p q d : ℕ} (hpq : 1 ≤ p + q) : d ≤ weightedBase p q d := by
  rw [weightedBase_def]
  obtain rfl | hd := d.eq_zero_or_pos
  · omega
  · have hmul : 1 * (d - 1) ≤ (p + q) * (d - 1) := Nat.mul_le_mul_right (d - 1) hpq
    omega

/-- Whenever `1 ≤ p + q` and `1 ≤ d`, `weightedBase p q d ≤ (p + q) * d`. -/
theorem weightedBase_le_add_mul {p q d : ℕ} (hpq : 1 ≤ p + q) (hd : 1 ≤ d) :
    weightedBase p q d ≤ (p + q) * d := by
  rw [weightedBase_def]
  calc (p + q) * (d - 1) + 1 ≤ (p + q) * (d - 1) + (p + q) * 1 := by
          rw [mul_one]
          exact Nat.add_le_add_left hpq _
    _ = (p + q) * d := by rw [← Nat.mul_add, Nat.sub_add_cancel hd]

/-- At equal unit weights `(1, 1)` and `1 ≤ d`, `weightedBase 1 1 d = 2 * d - 1`. -/
theorem weightedBase_one_one {d : ℕ} (hd : 1 ≤ d) : weightedBase 1 1 d = 2 * d - 1 := by
  rw [weightedBase_def]
  omega

/-- At weights `(2, 1)` and `1 ≤ d`, `weightedBase 2 1 d = 3 * d - 2`. -/
theorem weightedBase_two_one {d : ℕ} (hd : 1 ≤ d) : weightedBase 2 1 d = 3 * d - 2 := by
  rw [weightedBase_def]
  omega

/-- Concrete evaluation `weightedBase 2 1 2 = 4`. -/
@[simp]
theorem weightedBase_two_one_two : weightedBase 2 1 2 = 4 := rfl

private lemma one_add_sum_sub_one_mul_pow {B : ℕ} (hB : 1 ≤ B) :
    ∀ n : ℕ, 1 + ∑ j ∈ Finset.range n, (B - 1) * B ^ j = B ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, one_add_sum_sub_one_mul_pow hB n]
    have hBeq : B = (B - 1) + 1 := (Nat.sub_add_cancel hB).symm
    calc B ^ n + (B - 1) * B ^ n = ((B - 1) + 1) * B ^ n := by ring
      _ = B ^ (n + 1) := by rw [← hBeq, ← pow_succ']

/-- The encoded weighted Behrend sphere inside `Finset.Icc 1 (weightedBase p q d ^ n)`, mapping
`Behrend.sphere n d k` via `x ↦ 1 + Behrend.map (weightedBase p q d) x`. -/
def weightedBehrendSet (p q n d k : ℕ) : Finset ℕ :=
  (Behrend.sphere n d k).image (fun x ↦ 1 + Behrend.map (weightedBase p q d) x)

/-- Definitional unfolding of `weightedBehrendSet`. -/
theorem weightedBehrendSet_def (p q n d k : ℕ) :
    weightedBehrendSet p q n d k =
      (Behrend.sphere n d k).image (fun x ↦ 1 + Behrend.map (weightedBase p q d) x) := rfl

/-- At `d = 0` in dimension `n + 1`, `weightedBehrendSet p q (n + 1) 0 k = ∅`. -/
@[simp]
theorem weightedBehrendSet_zero_right (p q n k : ℕ) :
    weightedBehrendSet p q (n + 1) 0 k = ∅ := by simp [weightedBehrendSet]

/-- At `(n, d, k) = (1, 1, 0)`, `weightedBehrendSet p q 1 1 0 = {1}`. -/
theorem weightedBehrendSet_one_one_zero (p q : ℕ) : weightedBehrendSet p q 1 1 0 = {1} := by
  have hsphere : Behrend.sphere 1 1 0 = {0} := by
    ext v
    simp only [Behrend.sphere, mem_filter, Behrend.mem_box, mem_singleton]
    refine ⟨fun hv ↦ funext fun i ↦ ?_, fun hv ↦ ?_⟩
    · rw [Pi.zero_apply]
      exact Nat.lt_one_iff.mp (hv.1 i)
    · subst hv
      exact ⟨fun _ ↦ Nat.zero_lt_one, by simp⟩
  rw [weightedBehrendSet_def, hsphere, image_singleton, map_zero, add_zero]

/-- Cardinality of `weightedBehrendSet p q 1 1 0`. -/
@[simp]
theorem card_weightedBehrendSet_one_one_zero (p q : ℕ) :
    #(weightedBehrendSet p q 1 1 0) = 1 := by
  rw [weightedBehrendSet_one_one_zero, card_singleton]

/-- Every element of `weightedBehrendSet p q n d k` lies in
`Finset.Icc 1 (weightedBase p q d ^ n)` whenever `1 ≤ p` and `1 ≤ q`. -/
theorem weightedBehrendSet_subset_Icc {p q n d k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    weightedBehrendSet p q n d k ⊆ Finset.Icc 1 (weightedBase p q d ^ n) := by
  intro m hm
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
  rw [Finset.mem_Icc]
  refine ⟨Nat.le_add_right 1 _, ?_⟩
  set B : ℕ := weightedBase p q d
  have hB1 : 1 ≤ B := one_le_weightedBase p q d
  have hdB : d ≤ B := le_weightedBase (by omega)
  have hx_box : ∀ i : Fin n, x i < d := Behrend.mem_box.mp (Behrend.sphere_subset_box hx)
  have hmap_le : Behrend.map B x ≤ ∑ j ∈ Finset.range n, (B - 1) * B ^ j := by
    rw [Behrend.map_apply, ← Fin.sum_univ_eq_sum_range (fun j ↦ (B - 1) * B ^ j)]
    refine sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (B ^ (i : ℕ)) ?_
    have hlt : x i < B := lt_of_lt_of_le (hx_box i) hdB
    omega
  have hgeom := one_add_sum_sub_one_mul_pow hB1 n
  omega

/-- Injectivity of the shifted base-`weightedBase p q d` map yields
`#(weightedBehrendSet p q n d k) = #(Behrend.sphere n d k)` whenever `1 ≤ p` and `1 ≤ q`. -/
theorem card_weightedBehrendSet {p q n d k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    #(weightedBehrendSet p q n d k) = #(Behrend.sphere n d k) := by
  rw [weightedBehrendSet_def]
  refine card_image_of_injOn fun x hx y hy hxy ↦ ?_
  have hdB : d ≤ weightedBase p q d := le_weightedBase (by omega)
  have hxB : ∀ i : Fin n, x i < weightedBase p q d := fun i ↦
    lt_of_lt_of_le (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i) hdB
  have hyB : ∀ i : Fin n, y i < weightedBase p q d := fun i ↦
    lt_of_lt_of_le (Behrend.mem_box.mp (Behrend.sphere_subset_box hy) i) hdB
  exact Behrend.map_injOn hxB hyB (Nat.add_left_cancel hxy)

/-- **`WeightedThreeFree` Image Theorem**: for `1 ≤ p`, `1 ≤ q`, and `1 ≤ d`, the encoded integer
set `weightedBehrendSet p q n d k` satisfies `WeightedThreeFree p q`. -/
theorem weightedThreeFree_weightedBehrendSet {p q n d k : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    WeightedThreeFree p q (weightedBehrendSet p q n d k : Set ℕ) := by
  rintro u hu v hv w hw huvw
  rw [mem_coe, weightedBehrendSet_def, mem_image] at hu hv hw
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  obtain ⟨z, hz, rfl⟩ := hw
  set B : ℕ := weightedBase p q d
  have hmap_eq : p * Behrend.map B x + q * Behrend.map B z = (p + q) * Behrend.map B y := by
    simp only [smul_eq_mul] at huvw
    have hlhs : p * (1 + Behrend.map B x) + q * (1 + Behrend.map B z) =
        (p + q) + (p * Behrend.map B x + q * Behrend.map B z) := by ring
    have hrhs : (p + q) * (1 + Behrend.map B y) = (p + q) + (p + q) * Behrend.map B y := by ring
    rw [hlhs, hrhs] at huvw
    exact Nat.add_left_cancel huvw
  let c : Fin n → ℤ :=
    fun j ↦ (p : ℤ) * (x j : ℤ) + (q : ℤ) * (z j : ℤ) - (p + q : ℤ) * (y j : ℤ)
  have hc_sum : ∑ j : Fin n, c j * (B : ℤ) ^ (j : ℕ) = 0 := by
    have hcast : (p : ℤ) * (Behrend.map B x : ℤ) + (q : ℤ) * (Behrend.map B z : ℤ) =
        ((p : ℤ) + (q : ℤ)) * (Behrend.map B y : ℤ) := by exact_mod_cast hmap_eq
    simp only [Behrend.map_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] at hcast
    calc ∑ j : Fin n, c j * (B : ℤ) ^ (j : ℕ)
        = (p : ℤ) * ∑ j : Fin n, (x j : ℤ) * (B : ℤ) ^ (j : ℕ) +
            (q : ℤ) * ∑ j : Fin n, (z j : ℤ) * (B : ℤ) ^ (j : ℕ) -
            ((p : ℤ) + (q : ℤ)) * ∑ j : Fin n, (y j : ℤ) * (B : ℤ) ^ (j : ℕ) := by
            rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
            refine sum_congr rfl fun j _ ↦ ?_
            dsimp only [c]
            ring
      _ = 0 := by linarith
  have hc_lt : ∀ j : Fin n, |c j| < (B : ℤ) := by
    intro j
    have hxj : (x j : ℤ) ≤ (d : ℤ) - 1 := by
      have hlt := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) j
      omega
    have hyj : (y j : ℤ) ≤ (d : ℤ) - 1 := by
      have hlt := Behrend.mem_box.mp (Behrend.sphere_subset_box hy) j
      omega
    have hzj : (z j : ℤ) ≤ (d : ℤ) - 1 := by
      have hlt := Behrend.mem_box.mp (Behrend.sphere_subset_box hz) j
      omega
    have hBeq : (B : ℤ) = ((p : ℤ) + (q : ℤ)) * ((d : ℤ) - 1) + 1 := by
      dsimp only [B]
      rw [weightedBase_def]
      push_cast [hd]
      ring
    rw [abs_lt]
    dsimp only [c]
    refine ⟨?_, ?_⟩
    · have h0 : 0 ≤ (p : ℤ) * (x j : ℤ) + (q : ℤ) * (z j : ℤ) := by positivity
      have hy_le := mul_le_mul_of_nonneg_left hyj (show (0 : ℤ) ≤ (p : ℤ) + (q : ℤ) by positivity)
      linarith
    · have hp_le := mul_le_mul_of_nonneg_left hxj (Nat.cast_nonneg p)
      have hq_le := mul_le_mul_of_nonneg_left hzj (Nat.cast_nonneg q)
      have hy0 : 0 ≤ ((p : ℤ) + (q : ℤ)) * (y j : ℤ) := by positivity
      linarith
  have hc_zero := signed_digits_eq_zero_of_sum_eq_zero hc_lt hc_sum
  have hvec_eq : p • x + q • z = (p + q) • y := by
    funext j
    have hj := hc_zero j
    dsimp only [c] at hj
    have hjZ : (p : ℤ) * (x j : ℤ) + (q : ℤ) * (z j : ℤ) = ((p : ℤ) + (q : ℤ)) * (y j : ℤ) := by
      linarith
    have hjN : p * x j + q * z j = (p + q) * y j := by exact_mod_cast hjZ
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hjN
  obtain ⟨rfl, rfl⟩ := weightedThreeFree_behrendSphere hp hq n d k hx hy hz hvec_eq
  exact ⟨rfl, rfl⟩

/-- Combined specification of `weightedBehrendSet p q n d k` for `1 ≤ p`, `1 ≤ q`, and `1 ≤ d`. -/
theorem weightedBehrendSet_spec {p q n d k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    weightedBehrendSet p q n d k ⊆ Finset.Icc 1 (weightedBase p q d ^ n) ∧
    #(weightedBehrendSet p q n d k) = #(Behrend.sphere n d k) ∧
    WeightedThreeFree p q (weightedBehrendSet p q n d k : Set ℕ) :=
  ⟨weightedBehrendSet_subset_Icc hp hq, card_weightedBehrendSet hp hq,
    weightedThreeFree_weightedBehrendSet hp hq hd⟩

/-- Implicit sphere lower bound on `weightedRothNumber p q (Finset.Icc 1 N)`. -/
theorem card_sphere_le_weightedRothNumber_Icc {p q n d k N : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d) (hN : weightedBase p q d ^ n ≤ N) :
    #(Behrend.sphere n d k) ≤ weightedRothNumber p q (Finset.Icc 1 N) := by
  rw [← card_weightedBehrendSet hp hq]
  exact (weightedThreeFree_weightedBehrendSet hp hq hd).le_weightedRothNumber
    ((weightedBehrendSet_subset_Icc hp hq).trans (Finset.Icc_subset_Icc_right hN))

end WeightedSphereAndBase

/-! ### 4. Quantitative Ruzsa–Behrend Lower Bound for Arbitrary Positive Weights -/

section QuantitativeLowerBound

/-- Explicit positive exponent constant `Real.log (2 * (p + q + 1)) + 5` governing the quantitative
Ruzsa–Behrend lower bound for `p • x + q • z = (p + q) • y`. -/
noncomputable def weightedBehrendConst (p q : ℕ) : ℝ :=
  Real.log (2 * ((p : ℝ) + (q : ℝ) + 1)) + 5

/-- Definitional unfolding of `weightedBehrendConst`. -/
theorem weightedBehrendConst_def (p q : ℕ) :
    weightedBehrendConst p q = Real.log (2 * ((p : ℝ) + (q : ℝ) + 1)) + 5 := rfl

/-- `weightedBehrendConst p q` is always at least `5`. -/
theorem five_le_weightedBehrendConst (p q : ℕ) : 5 ≤ weightedBehrendConst p q := by
  rw [weightedBehrendConst_def]
  have hlog : 0 ≤ Real.log (2 * ((p : ℝ) + (q : ℝ) + 1)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q])
  linarith

/-- Strict positivity of `weightedBehrendConst p q` for all `p, q : ℕ`. -/
theorem weightedBehrendConst_pos (p q : ℕ) : 0 < weightedBehrendConst p q :=
  lt_of_lt_of_le (by norm_num) (five_le_weightedBehrendConst p q)

/-- Symmetry of `weightedBehrendConst` in `p` and `q`. -/
theorem weightedBehrendConst_comm (p q : ℕ) :
    weightedBehrendConst p q = weightedBehrendConst q p := by
  rw [weightedBehrendConst_def, weightedBehrendConst_def]
  congr 2
  ring

private lemma one_le_log_two_mul_add {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    1 ≤ Real.log (2 * ((p : ℝ) + (q : ℝ) + 1)) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog := Real.log_le_log (Real.exp_pos 1)
    (show Real.exp 1 ≤ 2 * ((p : ℝ) + (q : ℝ) + 1) by linarith [Real.exp_one_lt_d9])
  rwa [Real.log_exp] at hlog

private lemma weighted_behrend_analytic_step {m d n N : ℕ} {M₀ L : ℝ}
    (hm : 2 ≤ m) (hL_nonneg : 0 ≤ L) (hexpL : Real.exp L = (N : ℝ))
    (hM₀_log : Real.log (2 * (m : ℝ)) ≤ M₀) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hn_le : (n : ℝ) ≤ Real.sqrt L) (hsqrt_le : Real.sqrt L ≤ 2 * (n : ℝ))
    (hd_pos : (0 : ℝ) < (d : ℝ)) (hd_le : (d : ℝ) ≤ Real.exp (L / (n : ℝ)) / (m : ℝ))
    (hd_ge : Real.exp (L / (n : ℝ)) / (m : ℝ) / 2 ≤ (d : ℝ)) :
    (N : ℝ) * Real.exp (-(M₀ + 5) * Real.sqrt L) ≤
      ((d ^ n : ℕ) : ℝ) / ((n * d ^ 2 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hnum : (N : ℝ) * Real.exp (-M₀ * Real.sqrt L) ≤ (d : ℝ) ^ n := by
    have h2m_pow : (2 * (m : ℝ)) ^ n = Real.exp ((n : ℝ) * Real.log (2 * (m : ℝ))) := by
      rw [Real.exp_nat_mul, Real.exp_log h2m_pos]
    have hexp_ge : -M₀ * Real.sqrt L ≤ -(n : ℝ) * Real.log (2 * (m : ℝ)) := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hlog_nonneg : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
      have hprod := mul_le_mul hn_le hM₀_log hlog_nonneg (Real.sqrt_nonneg L)
      linarith
    calc (N : ℝ) * Real.exp (-M₀ * Real.sqrt L)
        ≤ (N : ℝ) * Real.exp (-(n : ℝ) * Real.log (2 * (m : ℝ))) := by gcongr
      _ = Real.exp L * (Real.exp ((n : ℝ) * Real.log (2 * (m : ℝ))))⁻¹ := by
            rw [hexpL, neg_mul, Real.exp_neg]
      _ = (Real.exp (L / (n : ℝ))) ^ n / (2 * (m : ℝ)) ^ n := by
            rw [← h2m_pow, ← div_eq_mul_inv, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne']
      _ = (Real.exp (L / (n : ℝ)) / (m : ℝ) / 2) ^ n := by
            rw [← div_pow, div_div, mul_comm (m : ℝ) 2]
      _ ≤ (d : ℝ) ^ n := by gcongr
  have hden : (n : ℝ) * (d : ℝ) ^ 2 ≤ Real.exp (5 * Real.sqrt L) := by
    have hn_exp : (n : ℝ) ≤ Real.exp (Real.sqrt L) := by
      linarith [Real.add_one_le_exp (Real.sqrt L)]
    have hd_le_exp : (d : ℝ) ≤ Real.exp (L / (n : ℝ)) := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
      exact hd_le.trans ((div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one hm1).trans_eq
        (div_one _))
    have h2Ln : 2 * (L / (n : ℝ)) ≤ 4 * Real.sqrt L := by
      rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have hL_sq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_nonneg).symm
      calc 2 * L = 2 * (Real.sqrt L * Real.sqrt L) := congr_arg (2 * ·) hL_sq
        _ = (2 * Real.sqrt L) * Real.sqrt L := by ring
        _ ≤ (2 * Real.sqrt L) * (2 * (n : ℝ)) := by gcongr
        _ = 4 * Real.sqrt L * (n : ℝ) := by ring
    have hd_sq : (d : ℝ) ^ 2 ≤ Real.exp (4 * Real.sqrt L) := by
      calc (d : ℝ) ^ 2 ≤ (Real.exp (L / (n : ℝ))) ^ 2 := by gcongr
        _ = Real.exp (2 * (L / (n : ℝ))) := by
              rw [← Real.exp_nat_mul]
              norm_num
        _ ≤ Real.exp (4 * Real.sqrt L) := Real.exp_le_exp.mpr h2Ln
    calc (n : ℝ) * (d : ℝ) ^ 2 ≤ Real.exp (Real.sqrt L) * Real.exp (4 * Real.sqrt L) :=
          mul_le_mul hn_exp hd_sq (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (5 * Real.sqrt L) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hden_pos : (0 : ℝ) < (n : ℝ) * (d : ℝ) ^ 2 := by positivity
  push_cast
  calc (N : ℝ) * Real.exp (-(M₀ + 5) * Real.sqrt L)
      = (N : ℝ) * Real.exp (-M₀ * Real.sqrt L) * (Real.exp (5 * Real.sqrt L))⁻¹ := by
          rw [← Real.exp_neg, mul_assoc, ← Real.exp_add]
          congr 2
          ring
    _ ≤ (d : ℝ) ^ n * ((n : ℝ) * (d : ℝ) ^ 2)⁻¹ :=
          mul_le_mul hnum (inv_anti₀ hden_pos hden) (inv_nonneg.mpr (Real.exp_pos _).le)
            (by positivity)
    _ = (d : ℝ) ^ n / ((n : ℝ) * (d : ℝ) ^ 2) := (div_eq_mul_inv _ _).symm

/-- **Explicit Sphere Realization of the Ruzsa–Behrend Bound**: for every `1 ≤ p`, `1 ≤ q`, and
`1 ≤ N`, there exist `n ≥ 1`, `d ≥ 1`, and `k : ℕ` with
`weightedBehrendSet p q n d k ⊆ Finset.Icc 1 N` and
`(N : ℝ) * Real.exp (-weightedBehrendConst p q * Real.sqrt (Real.log N)) ≤
  (#(weightedBehrendSet p q n d k) : ℝ)`. -/
theorem exists_weightedBehrendSet_lower_bound {p q N : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hN : 1 ≤ N) :
    ∃ n d k : ℕ, 1 ≤ n ∧ 1 ≤ d ∧ weightedBehrendSet p q n d k ⊆ Finset.Icc 1 N ∧
      (N : ℝ) * Real.exp (-weightedBehrendConst p q * Real.sqrt (Real.log N)) ≤
        (#(weightedBehrendSet p q n d k) : ℝ) := by
  set M₀ : ℝ := Real.log (2 * ((p : ℝ) + (q : ℝ) + 1))
  have hC_eq : weightedBehrendConst p q = M₀ + 5 := rfl
  have hM₀_ge_one : 1 ≤ M₀ := one_le_log_two_mul_add hp hq
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set L : ℝ := Real.log (N : ℝ)
  have hL_nonneg : 0 ≤ L := Real.log_nonneg hN_ge_one
  have hexpL : Real.exp L = (N : ℝ) := Real.exp_log hN_pos
  by_cases hsmall : Real.sqrt L < M₀
  · refine ⟨1, 1, 0, le_rfl, le_rfl, ?_, ?_⟩
    · rw [weightedBehrendSet_one_one_zero]
      intro u hu
      rw [mem_singleton.mp hu, Finset.mem_Icc]
      exact ⟨le_rfl, hN⟩
    · rw [card_weightedBehrendSet_one_one_zero, Nat.cast_one]
      have hltC : Real.sqrt L ≤ weightedBehrendConst p q := by
        rw [hC_eq]
        linarith
      have hsq : L ≤ weightedBehrendConst p q * Real.sqrt L := by
        calc L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_nonneg).symm
          _ ≤ weightedBehrendConst p q * Real.sqrt L :=
                mul_le_mul_of_nonneg_right hltC (Real.sqrt_nonneg L)
      calc (N : ℝ) * Real.exp (-weightedBehrendConst p q * Real.sqrt L)
          = Real.exp (L + -weightedBehrendConst p q * Real.sqrt L) := by rw [← hexpL, Real.exp_add]
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
  · push Not at hsmall
    set m : ℕ := p + q
    have hm : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hM₀_log : Real.log (2 * (m : ℝ)) ≤ M₀ := by
      refine Real.log_le_log h2m_pos ?_
      dsimp only [m]
      push_cast
      linarith
    have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt L := le_trans hM₀_ge_one hsmall
    have hlog2m_le : Real.log (2 * (m : ℝ)) ≤ Real.sqrt L := le_trans hM₀_log hsmall
    set n : ℕ := ⌊Real.sqrt L⌋₊
    have hn_ge_one : 1 ≤ n := Nat.le_floor (by exact_mod_cast hsqrt_ge_one)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_le_sqrt : (n : ℝ) ≤ Real.sqrt L := Nat.floor_le (Real.sqrt_nonneg L)
    have hsqrt_le_2n : Real.sqrt L ≤ 2 * (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_one
      linarith [Nat.lt_floor_add_one (Real.sqrt L)]
    set x : ℝ := Real.exp (L / (n : ℝ)) / (m : ℝ)
    have hLn_ge : Real.sqrt L ≤ L / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      calc Real.sqrt L * (n : ℝ) ≤ Real.sqrt L * Real.sqrt L :=
            mul_le_mul_of_nonneg_left hn_le_sqrt (Real.sqrt_nonneg L)
        _ = L := Real.mul_self_sqrt hL_nonneg
    have hx_ge_two : (2 : ℝ) ≤ x := by
      dsimp only [x]
      rw [le_div_iff₀ hm_pos]
      calc 2 * (m : ℝ) = Real.exp (Real.log (2 * (m : ℝ))) := (Real.exp_log h2m_pos).symm
        _ ≤ Real.exp (L / (n : ℝ)) := Real.exp_le_exp.mpr (hlog2m_le.trans hLn_ge)
    set d : ℕ := ⌊x⌋₊
    have hd_ge_two : 2 ≤ d := Nat.le_floor (by exact_mod_cast hx_ge_two)
    have hd_ge_one : 1 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_le_x : (d : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_half_le_d : x / 2 ≤ (d : ℝ) := by
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_two
      linarith [Nat.lt_floor_add_one x]
    have hbase_pow_le_N : weightedBase p q d ^ n ≤ N := by
      have hbase_le_md : weightedBase p q d ≤ m * d :=
        weightedBase_le_add_mul (by omega) hd_ge_one
      have hpowR : (((m * d) ^ n : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        calc ((m : ℝ) * (d : ℝ)) ^ n ≤ ((m : ℝ) * x) ^ n := by gcongr
          _ = (Real.exp (L / (n : ℝ))) ^ n := by
                dsimp only [x]
                rw [mul_div_cancel₀ _ hm_pos.ne']
          _ = (N : ℝ) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne', hexpL]
      have hmd_pow : (m * d) ^ n ≤ N := by exact_mod_cast hpowR
      exact (Nat.pow_le_pow_left hbase_le_md n).trans hmd_pow
    obtain ⟨k, hk_sphere⟩ := Behrend.exists_large_sphere n d
    refine ⟨n, d, k, hn_ge_one, hd_ge_one, ?_, ?_⟩
    · exact (weightedBehrendSet_subset_Icc hp hq).trans (Finset.Icc_subset_Icc_right hbase_pow_le_N)
    · rw [card_weightedBehrendSet hp hq, hC_eq]
      exact (weighted_behrend_analytic_step hm hL_nonneg hexpL hM₀_log hn_pos hn_le_sqrt
        hsqrt_le_2n hd_pos hd_le_x hx_half_le_d).trans hk_sphere

/-- **Quantitative Ruzsa–Behrend Lower Bound**: for every `1 ≤ p`, `1 ≤ q`, and `1 ≤ N`, there
exists `S ⊆ Finset.Icc 1 N` satisfying `WeightedThreeFree p q (S : Set ℕ)` and
`(N : ℝ) * Real.exp (-weightedBehrendConst p q * Real.sqrt (Real.log N)) ≤ (#S : ℝ)`. -/
theorem exists_weightedThreeFree_subset_Icc {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ WeightedThreeFree p q (S : Set ℕ) ∧
      (N : ℝ) * Real.exp (-weightedBehrendConst p q * Real.sqrt (Real.log N)) ≤ (#S : ℝ) := by
  obtain ⟨n, d, k, _, hd, hsub, hcard⟩ := exists_weightedBehrendSet_lower_bound hp hq hN
  exact ⟨weightedBehrendSet p q n d k, hsub, weightedThreeFree_weightedBehrendSet hp hq hd, hcard⟩

/-- Quantitative Ruzsa–Behrend lower bound for `weightedRothNumber p q (Finset.Icc 1 N)`. -/
theorem weightedRothNumber_Icc_lower_bound {p q N : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hN : 1 ≤ N) :
    (N : ℝ) * Real.exp (-weightedBehrendConst p q * Real.sqrt (Real.log N)) ≤
      (weightedRothNumber p q (Finset.Icc 1 N) : ℝ) := by
  obtain ⟨S, hsub, hfree, hcard⟩ := exists_weightedThreeFree_subset_Icc hp hq hN
  exact hcard.trans (Nat.cast_le.mpr (hfree.le_weightedRothNumber hsub))

/-- **Power-Saving Ruzsa–Behrend Corollary**: for every `1 ≤ p`, `1 ≤ q`, and `η > 0`, there exists
`N₀ ≥ 1` such that for all `N ≥ N₀`, `Finset.Icc 1 N` contains a `(p, q)`-weighted three-free
subset `S` of cardinality `#S ≥ N ^ (1 - η)`. -/
theorem exists_rpow_weightedThreeFree_subset_Icc {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ WeightedThreeFree p q (S : Set ℕ) ∧
        (N : ℝ) ^ (1 - η) ≤ (#S : ℝ) := by
  set C : ℝ := weightedBehrendConst p q
  have hC_pos : 0 < C := weightedBehrendConst_pos p q
  set N₀ : ℕ := max 1 ⌈Real.exp ((C / η) ^ 2)⌉₊
  refine ⟨N₀, le_max_left 1 _, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN
  obtain ⟨S, hS_sub, hS_free, hS_card⟩ := exists_weightedThreeFree_subset_Icc hp hq hN1
  refine ⟨S, hS_sub, hS_free, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge_exp : Real.exp ((C / η) ^ 2) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hN))
  have hlog_ge : (C / η) ^ 2 ≤ Real.log (N : ℝ) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hN_ge_exp
    rwa [Real.log_exp] at hlog
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := (sq_nonneg _).trans hlog_ge
  have hsqrt_ge : C / η ≤ Real.sqrt (Real.log (N : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt hlog_ge
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hC_le : C * Real.sqrt (Real.log (N : ℝ)) ≤ η * Real.log (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hη).mp hsqrt_ge) (Real.sqrt_nonneg (Real.log (N : ℝ)))
    calc C * Real.sqrt (Real.log (N : ℝ))
        ≤ (Real.sqrt (Real.log (N : ℝ)) * η) * Real.sqrt (Real.log (N : ℝ)) := hmul
      _ = η * (Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ))) := by ring
      _ = η * Real.log (N : ℝ) := by rw [Real.mul_self_sqrt hlog_nonneg]
  have hrpow_le :
      (N : ℝ) ^ (1 - η) ≤ (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) := by
    rw [Real.rpow_def_of_pos hN_pos]
    have hrhs : (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) =
        Real.exp (Real.log (N : ℝ) + -C * Real.sqrt (Real.log (N : ℝ))) := by
      rw [Real.exp_add, Real.exp_log hN_pos]
    rw [hrhs]
    exact Real.exp_le_exp.mpr (by linarith)
  exact hrpow_le.trans hS_card

end QuantitativeLowerBound

/-! ### 5. Ruzsa's Translation-Invariance Dichotomy, Sharpness, and Concrete Witnesses -/

section DichotomyAndWitnesses

/-- The residue-class progression `{x ∈ Finset.Icc 1 N | x % K = 1}` witnessing positive linear
density `1 / (p + q + r)` for `p * x + q * z = r * y` whenever `p + q ≠ r`. -/
def ruzsaResidueProg (K N : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (fun x ↦ x % K = 1)

/-- Definitional unfolding of `ruzsaResidueProg`. -/
theorem ruzsaResidueProg_def (K N : ℕ) :
    ruzsaResidueProg K N = (Finset.Icc 1 N).filter (fun x ↦ x % K = 1) := rfl

/-- At `N = 0`, `ruzsaResidueProg K 0 = ∅`. -/
@[simp]
theorem ruzsaResidueProg_zero (K : ℕ) : ruzsaResidueProg K 0 = ∅ := by simp [ruzsaResidueProg]

/-- Membership characterization for `ruzsaResidueProg K N`. -/
@[simp]
theorem mem_ruzsaResidueProg {K N x : ℕ} :
    x ∈ ruzsaResidueProg K N ↔ (1 ≤ x ∧ x ≤ N) ∧ x % K = 1 := by
  rw [ruzsaResidueProg_def, mem_filter, Finset.mem_Icc]

/-- `ruzsaResidueProg K N` is contained in `Finset.Icc 1 N`. -/
theorem ruzsaResidueProg_subset_Icc (K N : ℕ) : ruzsaResidueProg K N ⊆ Finset.Icc 1 N :=
  filter_subset _ _

/-- For every modulus `2 ≤ K` and horizon `N : ℕ`, `N ≤ #(ruzsaResidueProg K N) * K`. -/
theorem mul_card_ruzsaResidueProg_ge {K : ℕ} (hK : 2 ≤ K) (N : ℕ) :
    N ≤ #(ruzsaResidueProg K N) * K := by
  obtain rfl | hN := N.eq_zero_or_pos
  · simp
  · set m : ℕ := (N - 1) / K + 1
    let step : ℕ → ℕ := fun j ↦ 1 + j * K
    have hinj : Function.Injective step := fun _ _ heq ↦
      Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel heq)
    have hsub : (Finset.range m).image step ⊆ ruzsaResidueProg K N := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hj_le : j ≤ (N - 1) / K := Nat.le_of_lt_succ (mem_range.mp hj)
      have hjK_le : j * K ≤ N - 1 :=
        (Nat.mul_le_mul_right K hj_le).trans (Nat.div_mul_le_self (N - 1) K)
      rw [mem_ruzsaResidueProg]
      dsimp only [step]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hcard_ge : m ≤ #(ruzsaResidueProg K N) := by
      calc m = #((Finset.range m).image step) := by rw [card_image_of_injective _ hinj, card_range]
        _ ≤ #(ruzsaResidueProg K N) := card_le_card hsub
    have hdiv_mod := Nat.div_add_mod (N - 1) K
    have hmod_lt : (N - 1) % K < K := Nat.mod_lt (N - 1) (by omega)
    have hN_le_mK : N ≤ m * K := by
      dsimp only [m]
      calc N = (N - 1) + 1 := by omega
        _ ≤ K * ((N - 1) / K) + K := by omega
        _ = ((N - 1) / K + 1) * K := by ring
    exact hN_le_mK.trans (Nat.mul_le_mul_right K hcard_ge)

/-- Integer floor lower bound `N / K ≤ #(ruzsaResidueProg K N)` for `2 ≤ K`. -/
theorem card_ruzsaResidueProg_ge_div {K : ℕ} (hK : 2 ≤ K) (N : ℕ) :
    N / K ≤ #(ruzsaResidueProg K N) :=
  (Nat.div_le_div_right (mul_card_ruzsaResidueProg_ge hK N)).trans_eq
    (Nat.mul_div_cancel _ (by omega))

/-- Whenever `1 ≤ p`, `1 ≤ q`, `1 ≤ r`, and `p + q ≠ r`, `ruzsaResidueProg (p + q + r) N` contains
no solution whatsoever to `p * x + q * z = r * y`. -/
theorem ruzsaResidueProg_solution_free_of_add_ne {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hne : p + q ≠ r) (N : ℕ) :
    ∀ x ∈ ruzsaResidueProg (p + q + r) N, ∀ y ∈ ruzsaResidueProg (p + q + r) N,
      ∀ z ∈ ruzsaResidueProg (p + q + r) N, p * x + q * z ≠ r * y := by
  set K : ℕ := p + q + r
  intro x hx y hy z hz heq
  have hx1 : x % K = 1 := (mem_ruzsaResidueProg.mp hx).2
  have hy1 : y % K = 1 := (mem_ruzsaResidueProg.mp hy).2
  have hz1 : z % K = 1 := (mem_ruzsaResidueProg.mp hz).2
  have hlhs : (p * x + q * z) % K = p + q := by
    calc (p * x + q * z) % K
        = (((p % K) * (x % K)) % K + ((q % K) * (z % K)) % K) % K := by
            rw [Nat.add_mod, Nat.mul_mod p x K, Nat.mul_mod q z K]
      _ = (p + q) % K := by
            rw [hx1, hz1, mul_one, mul_one]
            simp [Nat.add_mod]
      _ = p + q := Nat.mod_eq_of_lt (by omega)
  have hrhs : (r * y) % K = r := by
    calc (r * y) % K = ((r % K) * (y % K)) % K := Nat.mul_mod r y K
      _ = r % K := by rw [hy1, mul_one, Nat.mod_mod]
      _ = r := Nat.mod_eq_of_lt (by omega)
  have hmod : (p * x + q * z) % K = (r * y) % K := congr_arg (· % K) heq
  rw [hlhs, hrhs] at hmod
  exact hne hmod

/-- **Ruzsa's Non-Translation-Invariant Linear-Density Theorem**: for `1 ≤ p`, `1 ≤ q`, `1 ≤ r`
with `p + q ≠ r` and every `N : ℕ`, there exists `S ⊆ Finset.Icc 1 N` avoiding all solutions to
`p * x + q * z = r * y` with `#S ≥ N / (p + q + r)` and `(#S : ℝ) ≥ (N : ℝ) / (p + q + r)`. -/
theorem exists_linear_density_solution_free_of_add_ne {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hne : p + q ≠ r) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, p * x + q * z ≠ r * y) ∧
      N / (p + q + r) ≤ #S ∧ (N : ℝ) / ((p + q + r : ℕ) : ℝ) ≤ (#S : ℝ) := by
  set K : ℕ := p + q + r
  have hK : 2 ≤ K := by omega
  refine ⟨ruzsaResidueProg K N, ruzsaResidueProg_subset_Icc K N,
    ruzsaResidueProg_solution_free_of_add_ne hp hq hr hne N,
    card_ruzsaResidueProg_ge_div hK N, ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hK_pos]
  exact_mod_cast mul_card_ruzsaResidueProg_ge hK N

/-- **Translation-Invariant Side of Ruzsa's Dichotomy**: when `p + q = r`, `S` avoids *all*
solutions in `S` to `p • x + q • z = r • y` if and only if `S = ∅`. -/
theorem solution_free_iff_empty_of_add_eq {M : Type*} [AddCommMonoid M] {p q r : ℕ}
    (heq : p + q = r) (S : Set M) :
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, p • x + q • z ≠ r • y) ↔ S = ∅ := by
  refine ⟨fun hfree ↦ Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_, fun hS ↦ ?_⟩
  · refine hfree a ha a ha a ha ?_
    rw [← heq, add_nsmul]
  · subst hS
    exact fun _ hx ↦ hx.elim

private lemma behrend_map_fin_four (B a b c e : ℕ) :
    Behrend.map B (![a, b, c, e] : Fin 4 → ℕ) = a + b * B + c * B ^ 2 + e * B ^ 3 := by
  rw [Behrend.map_apply, Fin.sum_univ_four]
  dsimp
  ring

private lemma mem_sphere_fin_four {d k a b c e : ℕ}
    (ha : a < d) (hb : b < d) (hc : c < d) (he : e < d)
    (hsq : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = k) :
    (![a, b, c, e] : Fin 4 → ℕ) ∈ Behrend.sphere 4 d k := by
  rw [Behrend.sphere, mem_filter, Behrend.mem_box]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
  · rw [Fin.sum_univ_four]
    exact hsq

/-- **Sharpness of `weightedBase` (Sub-Critical Base Failure)**: for every `1 ≤ p` and `2 ≤ d`,
the sub-critical base `weightedBase p 1 d - 1 = (p + 1) * (d - 1)` fails `WeightedThreeFree p 1` on
`Behrend.sphere 4 d ((d - 1) ^ 2 + 1)`. -/
theorem not_weightedThreeFree_subcritical_base {p d : ℕ} (hp : 1 ≤ p) (hd : 2 ≤ d) :
    ¬ WeightedThreeFree p 1
      (((Behrend.sphere 4 d ((d - 1) ^ 2 + 1)).image
        (fun x ↦ 1 + Behrend.map (weightedBase p 1 d - 1) x)) : Set ℕ) := by
  intro hfree
  set m : ℕ := d - 1
  have hm_pos : 1 ≤ m := by omega
  have hm_lt : m < d := by omega
  set B : ℕ := weightedBase p 1 d - 1
  have hB_eq : B = (p + 1) * m := by
    dsimp only [B, m]
    rw [weightedBase_def]
    omega
  set k : ℕ := m ^ 2 + 1
  let x : Fin 4 → ℕ := ![m, 1, 0, 0]
  let y : Fin 4 → ℕ := ![0, 1, m, 0]
  let z : Fin 4 → ℕ := ![m, 0, 0, 1]
  have hx : x ∈ Behrend.sphere 4 d k :=
    mem_sphere_fin_four hm_lt (by omega) (by omega) (by omega) (by ring)
  have hy : y ∈ Behrend.sphere 4 d k :=
    mem_sphere_fin_four (by omega) (by omega) hm_lt (by omega) (by ring)
  have hz : z ∈ Behrend.sphere 4 d k :=
    mem_sphere_fin_four hm_lt (by omega) (by omega) (by omega) (by ring)
  set f : (Fin 4 → ℕ) → ℕ := fun v ↦ 1 + Behrend.map B v
  have hfx_val : f x = 1 + (m + B) := by
    dsimp only [f, x]
    rw [behrend_map_fin_four]
    ring
  have hfy_val : f y = 1 + (B + m * B ^ 2) := by
    dsimp only [f, y]
    rw [behrend_map_fin_four]
    ring
  have hfz_val : f z = 1 + (m + B ^ 3) := by
    dsimp only [f, z]
    rw [behrend_map_fin_four]
    ring
  have hrel : p • f x + (1 : ℕ) • f z = (p + 1) • f y := by
    simp only [smul_eq_mul, one_mul, hfx_val, hfy_val, hfz_val, hB_eq]
    ring
  have hxy_eq : f x = f y :=
    (hfree (mem_coe.mpr (mem_image_of_mem f hx)) (mem_coe.mpr (mem_image_of_mem f hy))
      (mem_coe.mpr (mem_image_of_mem f hz)) hrel).1
  have hfx_lt_fy : f x < f y := by
    rw [hfx_val, hfy_val, hB_eq]
    have hp1 : 2 ≤ p + 1 := by omega
    have hB_ge : 2 ≤ (p + 1) * m := Nat.mul_le_mul hp1 hm_pos
    nlinarith
  exact hfx_lt_fy.ne hxy_eq

/-- **Concrete Sub-Critical Base Counterexample at `(p, q) = (2, 1)`**: for every `2 ≤ d`, base
`weightedBase 2 1 d - 1 = 3 * d - 3` fails `WeightedThreeFree 2 1` on
`Behrend.sphere 4 d ((d - 1) ^ 2 + 1)`. -/
theorem not_weightedThreeFree_subcritical_base_two_one {d : ℕ} (hd : 2 ≤ d) :
    weightedBase 2 1 d - 1 = 3 * d - 3 ∧
    ¬ WeightedThreeFree 2 1
      (((Behrend.sphere 4 d ((d - 1) ^ 2 + 1)).image
        (fun x ↦ 1 + Behrend.map (3 * d - 3) x)) : Set ℕ) := by
  have hbase : weightedBase 2 1 d - 1 = 3 * d - 3 := by
    rw [weightedBase_two_one (by omega)]
    omega
  refine ⟨hbase, ?_⟩
  rw [← hbase]
  exact not_weightedThreeFree_subcritical_base (by decide) hd

/-- Sharpness of positivity `1 ≤ p`: when `p = 0`, `{a, b}` with `a ≠ b` fails
`WeightedThreeFree 0 q`. -/
theorem not_weightedThreeFree_zero_left_of_ne {M : Type*} [AddCommMonoid M] (q : ℕ)
    {a b : M} (hab : a ≠ b) : ¬ WeightedThreeFree 0 q ({a, b} : Set M) := by
  intro hfree
  have heq : (0 : ℕ) • a + q • b = (0 + q) • b := by simp
  exact hab (hfree (Set.mem_insert a {b}) (Set.mem_insert_of_mem a (Set.mem_singleton b))
    (Set.mem_insert_of_mem a (Set.mem_singleton b)) heq).1

/-- Concrete positive witness: `{1, 2, 4} ⊂ ℕ` satisfies `WeightedThreeFree 1 1`. -/
theorem weightedThreeFree_one_one_one_two_four : WeightedThreeFree 1 1 ({1, 2, 4} : Set ℕ) := by
  have hfin : WeightedThreeFree 1 1 (({1, 2, 4} : Finset ℕ) : Set ℕ) := by decide
  simpa using hfin

/-- Concrete negative witness: `{1, 2, 4} ⊂ ℕ` fails `WeightedThreeFree 2 1`. -/
theorem not_weightedThreeFree_two_one_one_two_four :
    ¬ WeightedThreeFree 2 1 ({1, 2, 4} : Set ℕ) := by
  have hfin : ¬ WeightedThreeFree 2 1 (({1, 2, 4} : Finset ℕ) : Set ℕ) := by decide
  simpa using hfin

/-- Concrete positive witness: `{1, 2, 3} ⊂ ℕ` satisfies `WeightedThreeFree 2 1`. -/
theorem weightedThreeFree_two_one_one_two_three : WeightedThreeFree 2 1 ({1, 2, 3} : Set ℕ) := by
  have hfin : WeightedThreeFree 2 1 (({1, 2, 3} : Finset ℕ) : Set ℕ) := by decide
  simpa using hfin

/-- Concrete negative witness: `{1, 2, 3} ⊂ ℕ` fails `WeightedThreeFree 1 1`. -/
theorem not_weightedThreeFree_one_one_one_two_three :
    ¬ WeightedThreeFree 1 1 ({1, 2, 3} : Set ℕ) := by
  have hfin : ¬ WeightedThreeFree 1 1 (({1, 2, 3} : Finset ℕ) : Set ℕ) := by decide
  simpa using hfin

/-- Exact evaluation `weightedRothNumber 2 1 (Finset.Icc 1 3) = 3`. -/
theorem weightedRothNumber_two_one_Icc_three : weightedRothNumber 2 1 (Finset.Icc 1 3) = 3 := by
  decide

/-- Exact evaluation `weightedRothNumber 1 1 (Finset.Icc 1 3) = 2`. -/
theorem weightedRothNumber_one_one_Icc_three : weightedRothNumber 1 1 (Finset.Icc 1 3) = 2 := by
  decide

/-- Exact evaluation `weightedRothNumber 2 1 (Finset.Icc 1 4) = 3`. -/
theorem weightedRothNumber_two_one_Icc_four : weightedRothNumber 2 1 (Finset.Icc 1 4) = 3 := by
  decide

/-- Concrete sphere-encoding producer: `weightedBehrendSet 2 1 4 2 2` has cardinality `6` inside
`Finset.Icc 1 256` and satisfies `WeightedThreeFree 2 1`. -/
theorem card_weightedBehrendSet_four_two_two :
    #(weightedBehrendSet 2 1 4 2 2) = 6 ∧
    weightedBehrendSet 2 1 4 2 2 ⊆ Finset.Icc 1 256 ∧
    WeightedThreeFree 2 1 (weightedBehrendSet 2 1 4 2 2 : Set ℕ) := by
  have hsphere : #(Behrend.sphere 4 2 2) = 6 := by decide
  have hcard : #(weightedBehrendSet 2 1 4 2 2) = 6 := by
    rw [card_weightedBehrendSet (by decide) (by decide)]
    exact hsphere
  have hpow : weightedBase 2 1 2 ^ 4 = 256 := by decide
  have hsub : weightedBehrendSet 2 1 4 2 2 ⊆ Finset.Icc 1 256 := by
    rw [← hpow]
    exact weightedBehrendSet_subset_Icc (by decide) (by decide)
  exact ⟨hcard, hsub, weightedThreeFree_weightedBehrendSet (by decide) (by decide) (by decide)⟩

/-- Concrete evaluation `ruzsaResidueProg 3 4 = {1, 4}`. -/
theorem ruzsaResidueProg_three_four : ruzsaResidueProg 3 4 = {1, 4} := by decide

/-- Concrete evaluation `ruzsaResidueProg 2 5 = {1, 3, 5}`. -/
theorem ruzsaResidueProg_two_five : ruzsaResidueProg 2 5 = {1, 3, 5} := by decide

end DichotomyAndWitnesses

end Additive.WeightedRoth
