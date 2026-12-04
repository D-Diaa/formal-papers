module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Hilbert Cubes and Progression-Free Lower Bounds

This module develops the general theory of affine Hilbert cubes (`Set.hilbertCube` and
`Finset.hilbertCube`), $k$-term arithmetic-progression-free sets (`Set.IsAPFree`), and the
Dietmann–Elsholtz combinatorial lower bounds on the cardinality of Hilbert cubes contained in
$k$-AP-free sets, including exact $2^d$ rigidity in the $3$-AP-free case.

1. **Affine Hilbert cubes (`Set.hilbertCube`, `Finset.hilbertCube`)**: for a base point `a₀ : α`
   and step vector `a : Fin d → α` in a commutative additive monoid `α`, the affine Hilbert cube
   `{a₀ + ∑ i ∈ I, a i | I : Finset (Fin d)}` together with its complete membership, dimension-`0`
   and dimension-`1` reductions, `Fin.succAbove` splitting, reindexing along `Fin d' ≃ Fin d`,
   zero-step deletion, additive-homomorphism pushforward, translation, scaling, and (over an abelian
   group) step sign-flip invariance.
2. **General $k$-term AP-freeness (`Set.IsAPFree`)**: a subset `S : Set α` is $k$-AP-free if any
   `x, d : α` with `x + j • d ∈ S` for all `j < k` satisfies `d = 0`. We establish subset and
   length monotonicity, guarded base cases (`1 ≤ k` for `∅`, `2 ≤ k` with left cancellation for
   singletons, and all `k` on subsingletons), translation and injective-homomorphism permanence,
   and an exact equivalence with Mathlib's `ThreeAPFree` in arbitrary abelian groups.
3. **Dietmann–Elsholtz lower bounds and `k = 3` rigidity**: in any cancellative additive
   commutative monoid, if `2 ≤ k`, `S.IsAPFree k`, `Set.hilbertCube a₀ a ⊆ S`, and `a i ≠ 0`,
   then `k * #(Finset.hilbertCube a₀ (a ∘ i.succAbove)) ≤ (k - 1) * #(Finset.hilbertCube a₀ a)`.
   Iterating across `d₂` coordinates yields `C * k ^ d₂ ≤ (k - 1) ^ d₂ * #H` and its real
   ceiling bound, specializing at `d₁ = 1` to `2 * k ^ d ≤ (k - 1) ^ d * #H`. When `k = 3` and
   all steps are nonzero, subset-sum uniqueness via `I \ J` and `J \ I` forces `#H = 2 ^ d`.
4. **Non-vacuity and sharpness witnesses**: concrete integer certificates for the $3$-AP-free cube
   `{0, 1, 3, 4}`, the $3$-AP counterexample `{0, 1, 2}`, zero-step collapse `#H(1; 0, 0) = 1`,
   and the $4$-AP-free square cube `Finset.hilbertCube (1 : ℤ) ![15, 48] = {1, 16, 49, 64}`.

## Main declarations

* `Set.hilbertCube`, `Set.hilbertCube_def`, `Set.mem_hilbertCube_iff`,
  `Set.hilbertCube_zero`, `Set.hilbertCube_one`, `Set.a₀_mem_hilbertCube`,
  `Set.add_sum_mem_hilbertCube`, `Set.add_mem_hilbertCube`, `Set.hilbertCube_succ`,
  `Set.hilbertCube_comp_equiv`, `Set.hilbertCube_erase_zero`,
  `Set.image_addMonoidHom_hilbertCube`, `Set.vadd_hilbertCube`, `Set.smul_hilbertCube`,
  `Set.hilbertCube_update_neg`: set-level affine Hilbert cubes and structural identities.
* `Finset.hilbertCube`, `Finset.hilbertCube_def`, `Finset.mem_hilbertCube_iff`,
  `Finset.coe_hilbertCube`, `Finset.hilbertCube_zero`, `Finset.hilbertCube_one`,
  `Finset.a₀_mem_hilbertCube`, `Finset.nonempty_hilbertCube`, `Finset.card_hilbertCube_pos`,
  `Finset.card_hilbertCube_le`, `Finset.hilbertCube_succ`, `Finset.hilbertCube_comp_equiv`,
  `Finset.hilbertCube_erase_zero`, `Finset.hilbertCube_update_neg`,
  `Finset.image_add_left_hilbertCube`, `Finset.image_add_hilbertCube`,
  `Finset.image_addMonoidHom_hilbertCube`: finset-level affine Hilbert cubes and cardinality bounds.
* `Set.IsAPFree`, `Set.isAPFree_def`, `Set.isAPFree_iff`, `Set.IsAPFree.mono`,
  `Set.IsAPFree.mono_length`, `Set.isAPFree_empty`, `Set.isAPFree_singleton`,
  `Subsingleton.isAPFree`, `Set.not_isAPFree_zero_empty`, `Set.not_isAPFree_one_singleton`,
  `ThreeAPFree.isAPFree_three`, `Set.IsAPFree.threeAPFree`,
  `Set.isAPFree_three_iff_threeAPFree`, `Set.IsAPFree.image_addMonoidHom`,
  `Set.isAPFree_image_addEquiv`, `Set.isAPFree_vadd_set`: $k$-AP-free sets and bridge to
  Mathlib's `ThreeAPFree`.
* `Finset.card_hilbertCube_succAbove_mul_le`,
  `Finset.mul_pow_le_pred_pow_mul_card_hilbertCube`,
  `Finset.ceil_mul_div_pow_le_card_hilbertCube`,
  `Finset.two_mul_pow_le_pred_pow_mul_card_hilbertCube`,
  `Finset.ceil_two_mul_div_pow_le_card_hilbertCube`,
  `Finset.card_hilbertCube_eq_two_pow_of_isAPFree_three`:
  Dietmann–Elsholtz progression-free Hilbert cube lower bounds and $3$-AP-free exactness.
-/

@[expose] public section

open Finset Function
open scoped BigOperators Pointwise

/-! ### Affine Hilbert Cubes on `Set` -/

namespace Set

section AddCommMonoid

variable {α : Type*} [AddCommMonoid α]

/-- The `d`-dimensional **affine Hilbert cube** with base point `a₀ : α` and step vector
`a : Fin d → α`, consisting of all subset sums `a₀ + ∑ i ∈ I, a i` for `I : Finset (Fin d)`. -/
def hilbertCube {d : ℕ} (a₀ : α) (a : Fin d → α) : Set α :=
  Set.range fun I : Finset (Fin d) ↦ a₀ + ∑ i ∈ I, a i

/-- Definitional equality unfolding `Set.hilbertCube`. -/
theorem hilbertCube_def {d : ℕ} (a₀ : α) (a : Fin d → α) :
    hilbertCube a₀ a = Set.range fun I : Finset (Fin d) ↦ a₀ + ∑ i ∈ I, a i :=
  rfl

/-- Membership characterization for `Set.hilbertCube`. -/
@[simp, grind =]
theorem mem_hilbertCube_iff {d : ℕ} {a₀ : α} {a : Fin d → α} {x : α} :
    x ∈ hilbertCube a₀ a ↔ ∃ I : Finset (Fin d), a₀ + ∑ i ∈ I, a i = x :=
  Iff.rfl

/-- A `0`-dimensional affine Hilbert cube reduces to the singleton `{a₀}`. -/
@[simp, grind =]
theorem hilbertCube_zero (a₀ : α) (a : Fin 0 → α) :
    hilbertCube a₀ a = {a₀} := by
  ext x
  simp only [mem_hilbertCube_iff, mem_singleton_iff]
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, fun hx ↦ ⟨∅, by simp [hx]⟩⟩
  rw [← hI, Finset.eq_empty_of_isEmpty I, Finset.sum_empty, add_zero]

/-- A `1`-dimensional affine Hilbert cube consists of `{a₀, a₀ + a 0}`. -/
@[simp, grind =]
theorem hilbertCube_one (a₀ : α) (a : Fin 1 → α) :
    hilbertCube a₀ a = {a₀, a₀ + a 0} := by
  ext x
  simp only [mem_hilbertCube_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨I, rfl⟩
    by_cases h0 : (0 : Fin 1) ∈ I
    · have hI : I = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦ Fin.eq_zero j ▸ h0
      rw [hI, Fin.sum_univ_one]
      exact Or.inr rfl
    · have hI : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ h0 (Fin.eq_zero j ▸ hj)
      rw [hI, Finset.sum_empty, add_zero]
      exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨∅, by simp⟩
    · exact ⟨{0}, by simp⟩

/-- The base point `a₀` lies in `Set.hilbertCube a₀ a`. -/
theorem a₀_mem_hilbertCube {d : ℕ} (a₀ : α) (a : Fin d → α) :
    a₀ ∈ hilbertCube a₀ a :=
  ⟨∅, by simp⟩

/-- Every partial subset sum `a₀ + ∑ i ∈ I, a i` lies in `Set.hilbertCube a₀ a`. -/
theorem add_sum_mem_hilbertCube {d : ℕ} (a₀ : α) (a : Fin d → α) (I : Finset (Fin d)) :
    a₀ + ∑ i ∈ I, a i ∈ hilbertCube a₀ a :=
  ⟨I, rfl⟩

/-- Every single-step shift `a₀ + a i` lies in `Set.hilbertCube a₀ a`. -/
theorem add_mem_hilbertCube {d : ℕ} (a₀ : α) (a : Fin d → α) (i : Fin d) :
    a₀ + a i ∈ hilbertCube a₀ a :=
  ⟨{i}, by simp⟩

/-- Splitting a `(d + 1)`-dimensional Hilbert cube along coordinate `i : Fin (d + 1)` into two
translates of the `d`-dimensional face `Set.hilbertCube a₀ (a ∘ i.succAbove)`. -/
theorem hilbertCube_succ {d : ℕ} (a₀ : α) (a : Fin (d + 1) → α) (i : Fin (d + 1)) :
    hilbertCube a₀ a =
      hilbertCube a₀ (a ∘ i.succAbove) ∪ (a i +ᵥ hilbertCube a₀ (a ∘ i.succAbove)) := by
  ext x
  simp only [mem_union, mem_hilbertCube_iff, mem_vadd_set, Function.comp_apply]
  constructor
  · rintro ⟨I, rfl⟩
    let J : Finset (Fin d) := (I.erase i).preimage i.succAbove i.succAbove_right_injective.injOn
    have hmap : J.map (Fin.succAboveEmb i) = I.erase i := by
      ext k
      simp only [Finset.mem_map, Fin.coe_succAboveEmb, J, Finset.mem_preimage, Finset.mem_erase]
      refine ⟨?_, fun ⟨hkne, hkmem⟩ ↦ ?_⟩
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkne
        exact ⟨j, ⟨hkne, hkmem⟩, rfl⟩
    have hsum : ∑ k ∈ I.erase i, a k = ∑ j ∈ J, a (i.succAbove j) := by
      rw [← hmap, Finset.sum_map]; simp
    by_cases hi : i ∈ I
    · refine Or.inr ⟨a₀ + ∑ j ∈ J, a (i.succAbove j), ⟨J, rfl⟩, ?_⟩
      rw [vadd_eq_add, ← hsum, ← Finset.add_sum_erase I a hi]; abel
    · refine Or.inl ⟨J, ?_⟩
      rw [← hsum, Finset.erase_eq_of_notMem hi]
  · rintro (⟨J, rfl⟩ | ⟨y, ⟨J, rfl⟩, rfl⟩)
    · exact ⟨J.map (Fin.succAboveEmb i), by simp [Finset.sum_map]⟩
    · refine ⟨insert i (J.map (Fin.succAboveEmb i)), ?_⟩
      have hnot : i ∉ J.map (Fin.succAboveEmb i) := by simp [Fin.succAbove_ne]
      rw [Finset.sum_insert hnot, Finset.sum_map]
      simp only [Fin.coe_succAboveEmb, vadd_eq_add]; abel

/-- Reindexing the step coordinates by an equivalence `e : Fin d' ≃ Fin d` preserves
`Set.hilbertCube`. -/
theorem hilbertCube_comp_equiv {d d' : ℕ} (a₀ : α) (a : Fin d → α) (e : Fin d' ≃ Fin d) :
    hilbertCube a₀ (a ∘ e) = hilbertCube a₀ a := by
  ext x
  simp only [mem_hilbertCube_iff, Function.comp_apply]
  refine ⟨fun ⟨I, hI⟩ ↦ ⟨I.map e.toEmbedding, by simpa [Finset.sum_map] using hI⟩,
    fun ⟨J, hJ⟩ ↦ ⟨J.map e.symm.toEmbedding, ?_⟩⟩
  rw [Finset.sum_map]; simpa using hJ

/-- Translating `Set.hilbertCube a₀ a` by `c` shifts the base point to `c + a₀`. -/
theorem vadd_hilbertCube {d : ℕ} (c a₀ : α) (a : Fin d → α) :
    c +ᵥ hilbertCube a₀ a = hilbertCube (c + a₀) a := by
  ext x
  simp only [mem_vadd_set, mem_hilbertCube_iff, vadd_eq_add]
  constructor
  · rintro ⟨y, ⟨I, rfl⟩, rfl⟩
    exact ⟨I, add_assoc c a₀ _⟩
  · rintro ⟨I, rfl⟩
    exact ⟨a₀ + ∑ i ∈ I, a i, ⟨I, rfl⟩, (add_assoc c a₀ _).symm⟩

/-- Dropping a zero step `a i = 0` leaves `Set.hilbertCube a₀ a` unchanged. -/
theorem hilbertCube_erase_zero {d : ℕ} {a₀ : α} {a : Fin (d + 1) → α} {i : Fin (d + 1)}
    (ha : a i = 0) :
    hilbertCube a₀ a = hilbertCube a₀ (a ∘ i.succAbove) := by
  rw [hilbertCube_succ a₀ a i, ha, vadd_hilbertCube, zero_add, union_self]

/-- Additive monoid homomorphisms push forward affine Hilbert cubes. -/
theorem image_addMonoidHom_hilbertCube {β F : Type*} [AddCommMonoid β]
    [FunLike F α β] [AddMonoidHomClass F α β] (f : F) {d : ℕ} (a₀ : α) (a : Fin d → α) :
    f '' hilbertCube a₀ a = hilbertCube (f a₀) (f ∘ a) := by
  ext y
  simp only [mem_image, mem_hilbertCube_iff, Function.comp_apply]
  constructor
  · rintro ⟨x, ⟨I, rfl⟩, rfl⟩
    exact ⟨I, by rw [map_add, map_sum]⟩
  · rintro ⟨I, rfl⟩
    exact ⟨a₀ + ∑ i ∈ I, a i, ⟨I, rfl⟩, by rw [map_add, map_sum]⟩

/-- Pointwise scalar multiplication scales both the base point and step vector of
`Set.hilbertCube`. -/
theorem smul_hilbertCube {R : Type*} [DistribSMul R α] (r : R)
    {d : ℕ} (a₀ : α) (a : Fin d → α) :
    r • hilbertCube a₀ a = hilbertCube (r • a₀) (fun i ↦ r • a i) := by
  ext x
  simp only [mem_smul_set, mem_hilbertCube_iff]
  constructor
  · rintro ⟨y, ⟨I, rfl⟩, rfl⟩
    exact ⟨I, by rw [smul_add, Finset.smul_sum]⟩
  · rintro ⟨I, rfl⟩
    exact ⟨a₀ + ∑ i ∈ I, a i, ⟨I, rfl⟩, by rw [smul_add, Finset.smul_sum]⟩

end AddCommMonoid

section AddCommGroup

variable {α : Type*} [AddCommGroup α]

/-- Over an abelian group, negating a step `a i` while shifting the base point by `a i` preserves
`Set.hilbertCube`. -/
theorem hilbertCube_update_neg {d : ℕ} (a₀ : α) (a : Fin d → α) (i : Fin d) :
    hilbertCube (a₀ + a i) (Function.update a i (-a i)) = hilbertCube a₀ a := by
  classical
  have hsum : ∀ I : Finset (Fin d),
      (a₀ + a i) + ∑ j ∈ I, Function.update a i (-a i) j = a₀ + ∑ j ∈ symmDiff I {i}, a j := by
    intro I
    by_cases hi : i ∈ I
    · have hs : symmDiff I {i} = I.erase i := by
        ext j
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        aesop
      rw [hs, ← Finset.add_sum_erase I (Function.update a i (-a i)) hi, Function.update_self]
      have hcongr : ∑ j ∈ I.erase i, Function.update a i (-a i) j = ∑ j ∈ I.erase i, a j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) (-a i) a
      rw [hcongr]
      abel
    · have hs : symmDiff I {i} = insert i I := by
        ext j
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        aesop
      rw [hs, Finset.sum_insert hi]
      have hcongr : ∑ j ∈ I, Function.update a i (-a i) j = ∑ j ∈ I, a j :=
        Finset.sum_congr rfl fun j hj ↦
          Function.update_of_ne (fun (hji : j = i) ↦ hi (hji ▸ hj)) (-a i) a
      rw [hcongr]
      abel
  ext x
  simp only [mem_hilbertCube_iff]
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨symmDiff I {i}, (hsum I).symm⟩
  · rintro ⟨I, rfl⟩
    refine ⟨symmDiff I {i}, ?_⟩
    rw [hsum, symmDiff_symmDiff_cancel_right]

end AddCommGroup

end Set

/-! ### Affine Hilbert Cubes on `Finset` -/

namespace Finset

section AddCommMonoid

variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

/-- The `d`-dimensional **affine Hilbert cube** as a `Finset`, consisting of all subset sums
`a₀ + ∑ i ∈ I, a i` for `I : Finset (Fin d)`. -/
def hilbertCube {d : ℕ} (a₀ : α) (a : Fin d → α) : Finset α :=
  Finset.univ.image fun I : Finset (Fin d) ↦ a₀ + ∑ i ∈ I, a i

/-- Definitional equality unfolding `Finset.hilbertCube`. -/
theorem hilbertCube_def {d : ℕ} (a₀ : α) (a : Fin d → α) :
    hilbertCube a₀ a = Finset.univ.image fun I : Finset (Fin d) ↦ a₀ + ∑ i ∈ I, a i :=
  rfl

/-- Membership characterization for `Finset.hilbertCube`. -/
@[simp, grind =]
theorem mem_hilbertCube_iff {d : ℕ} {a₀ : α} {a : Fin d → α} {x : α} :
    x ∈ hilbertCube a₀ a ↔ ∃ I : Finset (Fin d), a₀ + ∑ i ∈ I, a i = x := by
  simp [hilbertCube_def]

/-- Coercing `Finset.hilbertCube a₀ a` to `Set α` gives `Set.hilbertCube a₀ a`. -/
@[simp, norm_cast, grind =]
theorem coe_hilbertCube {d : ℕ} (a₀ : α) (a : Fin d → α) :
    (hilbertCube a₀ a : Set α) = Set.hilbertCube a₀ a := by
  ext x
  simp

/-- A `0`-dimensional finset Hilbert cube reduces to `{a₀}`. -/
@[simp, grind =]
theorem hilbertCube_zero (a₀ : α) (a : Fin 0 → α) :
    hilbertCube a₀ a = {a₀} :=
  Finset.coe_injective (by simp [Set.hilbertCube_zero])

/-- A `1`-dimensional finset Hilbert cube equals `{a₀, a₀ + a 0}`. -/
@[simp, grind =]
theorem hilbertCube_one (a₀ : α) (a : Fin 1 → α) :
    hilbertCube a₀ a = {a₀, a₀ + a 0} :=
  Finset.coe_injective (by simp [Set.hilbertCube_one])

/-- The base point `a₀` belongs to `Finset.hilbertCube a₀ a`. -/
theorem a₀_mem_hilbertCube {d : ℕ} (a₀ : α) (a : Fin d → α) :
    a₀ ∈ hilbertCube a₀ a :=
  mem_hilbertCube_iff.mpr ⟨∅, by simp⟩

/-- Every subset sum `a₀ + ∑ i ∈ I, a i` belongs to `Finset.hilbertCube a₀ a`. -/
theorem add_sum_mem_hilbertCube {d : ℕ} (a₀ : α) (a : Fin d → α) (I : Finset (Fin d)) :
    a₀ + ∑ i ∈ I, a i ∈ hilbertCube a₀ a :=
  mem_hilbertCube_iff.mpr ⟨I, rfl⟩

/-- Every single-step shift `a₀ + a i` belongs to `Finset.hilbertCube a₀ a`. -/
theorem add_mem_hilbertCube {d : ℕ} (a₀ : α) (a : Fin d → α) (i : Fin d) :
    a₀ + a i ∈ hilbertCube a₀ a :=
  mem_hilbertCube_iff.mpr ⟨{i}, by simp⟩

/-- Every affine Hilbert cube is nonempty. -/
theorem nonempty_hilbertCube {d : ℕ} (a₀ : α) (a : Fin d → α) :
    (hilbertCube a₀ a).Nonempty :=
  ⟨a₀, a₀_mem_hilbertCube a₀ a⟩

/-- Every affine Hilbert cube has strictly positive cardinality. -/
theorem card_hilbertCube_pos {d : ℕ} (a₀ : α) (a : Fin d → α) :
    0 < #(hilbertCube a₀ a) :=
  (nonempty_hilbertCube a₀ a).card_pos

/-- A `d`-dimensional affine Hilbert cube has cardinality at most `2 ^ d`. -/
theorem card_hilbertCube_le {d : ℕ} (a₀ : α) (a : Fin d → α) :
    #(hilbertCube a₀ a) ≤ 2 ^ d := by
  rw [hilbertCube_def]
  exact card_image_le.trans_eq (by simp)

/-- Splitting a `(d + 1)`-dimensional finset Hilbert cube along coordinate `i : Fin (d + 1)`. -/
theorem hilbertCube_succ {d : ℕ} (a₀ : α) (a : Fin (d + 1) → α) (i : Fin (d + 1)) :
    hilbertCube a₀ a =
      hilbertCube a₀ (a ∘ i.succAbove) ∪ (hilbertCube a₀ (a ∘ i.succAbove)).image (· + a i) := by
  apply Finset.coe_injective
  push_cast [coe_hilbertCube]
  rw [Set.hilbertCube_succ a₀ a i]
  congr 1
  ext x
  simp [Set.mem_vadd_set, add_comm]

/-- Reindexing the step coordinates by an equivalence `e : Fin d' ≃ Fin d` preserves
`Finset.hilbertCube`. -/
theorem hilbertCube_comp_equiv {d d' : ℕ} (a₀ : α) (a : Fin d → α) (e : Fin d' ≃ Fin d) :
    hilbertCube a₀ (a ∘ e) = hilbertCube a₀ a :=
  Finset.coe_injective (by simpa [coe_hilbertCube] using Set.hilbertCube_comp_equiv a₀ a e)

/-- Dropping a zero step `a i = 0` leaves `Finset.hilbertCube a₀ a` unchanged. -/
theorem hilbertCube_erase_zero {d : ℕ} {a₀ : α} {a : Fin (d + 1) → α} {i : Fin (d + 1)}
    (ha : a i = 0) :
    hilbertCube a₀ a = hilbertCube a₀ (a ∘ i.succAbove) :=
  Finset.coe_injective (by simpa [coe_hilbertCube] using Set.hilbertCube_erase_zero ha)

/-- Translating `Finset.hilbertCube a₀ a` by `c + ·` shifts the base point to `c + a₀`. -/
theorem image_add_left_hilbertCube {d : ℕ} (c a₀ : α) (a : Fin d → α) :
    (hilbertCube a₀ a).image (c + ·) = hilbertCube (c + a₀) a := by
  apply Finset.coe_injective
  push_cast [coe_hilbertCube]
  exact Set.vadd_hilbertCube c a₀ a

/-- Translating `Finset.hilbertCube a₀ a` by `· + c` shifts the base point to `a₀ + c`. -/
theorem image_add_hilbertCube {d : ℕ} (c a₀ : α) (a : Fin d → α) :
    (hilbertCube a₀ a).image (· + c) = hilbertCube (a₀ + c) a := by
  simpa [add_comm] using image_add_left_hilbertCube c a₀ a

/-- Additive monoid homomorphisms push forward finset Hilbert cubes. -/
theorem image_addMonoidHom_hilbertCube {β F : Type*} [AddCommMonoid β] [DecidableEq β]
    [FunLike F α β] [AddMonoidHomClass F α β] (f : F) {d : ℕ} (a₀ : α) (a : Fin d → α) :
    (hilbertCube a₀ a).image f = hilbertCube (f a₀) (f ∘ a) := by
  apply Finset.coe_injective
  push_cast [coe_hilbertCube]
  exact Set.image_addMonoidHom_hilbertCube f a₀ a

end AddCommMonoid

section AddCommGroup

variable {α : Type*} [AddCommGroup α] [DecidableEq α]

/-- Over an abelian group, negating a step `a i` while shifting the base point by `a i` preserves
`Finset.hilbertCube`. -/
theorem hilbertCube_update_neg {d : ℕ} (a₀ : α) (a : Fin d → α) (i : Fin d) :
    hilbertCube (a₀ + a i) (Function.update a i (-a i)) = hilbertCube a₀ a :=
  Finset.coe_injective
    (by simpa [coe_hilbertCube] using Set.hilbertCube_update_neg a₀ a i)

end AddCommGroup

end Finset

/-! ### General $k$-Term AP-Freeness -/

namespace Set

section AddCommMonoid

variable {α : Type*} [AddCommMonoid α]

/-- A subset `S : Set α` of an additive commutative monoid is
**$k$-term arithmetic-progression-free** (`k`-AP-free) if every `k`-term progression
`x, x + d, ..., x + (k - 1) • d` contained in `S` is constant (`d = 0`). -/
def IsAPFree (k : ℕ) (S : Set α) : Prop :=
  ∀ x d : α, (∀ j : ℕ, j < k → x + j • d ∈ S) → d = 0

/-- Definitional equality unfolding `Set.IsAPFree`. -/
theorem isAPFree_def (k : ℕ) (S : Set α) :
    S.IsAPFree k = ∀ x d : α, (∀ j : ℕ, j < k → x + j • d ∈ S) → d = 0 :=
  rfl

/-- Logical characterization of `Set.IsAPFree`. -/
@[grind =]
theorem isAPFree_iff {k : ℕ} {S : Set α} :
    S.IsAPFree k ↔ ∀ x d : α, (∀ j : ℕ, j < k → x + j • d ∈ S) → d = 0 :=
  Iff.rfl

/-- Subsets of $k$-AP-free sets are $k$-AP-free. -/
theorem IsAPFree.mono {k : ℕ} {s t : Set α} (hts : t ⊆ s) (hs : s.IsAPFree k) :
    t.IsAPFree k :=
  fun x d h ↦ hs x d fun j hj ↦ hts (h j hj)

/-- Enlarging the progression length preserves `Set.IsAPFree`. -/
theorem IsAPFree.mono_length {k₁ k₂ : ℕ} {s : Set α} (hk : k₁ ≤ k₂) (hs : s.IsAPFree k₁) :
    s.IsAPFree k₂ :=
  fun x d h ↦ hs x d fun j hj ↦ h j (lt_of_lt_of_le hj hk)

/-- The empty set is $k$-AP-free for every `k ≥ 1`. -/
theorem isAPFree_empty {k : ℕ} (hk : 1 ≤ k) : (∅ : Set α).IsAPFree k :=
  fun _ _ h ↦ (h 0 hk).elim

end AddCommMonoid

end Set

namespace Subsingleton

/-- Every subset of a subsingleton additive commutative monoid is $k$-AP-free for all `k`. -/
theorem isAPFree {α : Type*} [AddCommMonoid α] [Subsingleton α] (k : ℕ) (S : Set α) :
    S.IsAPFree k :=
  fun _ d _ ↦ Subsingleton.elim d 0

end Subsingleton

namespace ThreeAPFree

/-- Mathlib's `ThreeAPFree` implies `Set.IsAPFree 3` in any left-cancellative additive commutative
monoid. -/
theorem isAPFree_three {α : Type*} [AddCommMonoid α] [IsLeftCancelAdd α] {S : Set α}
    (hS : ThreeAPFree S) : S.IsAPFree 3 := by
  intro x d h
  have h0 : x ∈ S := by simpa using h 0 (by omega)
  have h1 : x + d ∈ S := by
    have h' := h 1 (by omega)
    rwa [one_nsmul] at h'
  have h2 : x + 2 • d ∈ S := h 2 (by omega)
  have hap : x + (x + 2 • d) = (x + d) + (x + d) := by
    rw [two_nsmul]
    abel
  have hxeq : x + 0 = x + d := (add_zero x).symm ▸ hS h0 h1 h2 hap
  exact (add_left_cancel hxeq).symm

end ThreeAPFree

namespace Set

section AddCommMonoid

variable {α : Type*} [AddCommMonoid α]

/-- Every subsingleton subset of a left-cancellative additive commutative monoid is $k$-AP-free for
every `k ≥ 2`. -/
theorem Subsingleton.isAPFree_of_two_le {S : Set α} (hS : S.Subsingleton)
    [IsLeftCancelAdd α] {k : ℕ} (hk : 2 ≤ k) : S.IsAPFree k := by
  intro x d h
  have h0 : x ∈ S := by simpa using h 0 (by omega)
  have h1 : x + d ∈ S := by
    have h' := h 1 (by omega)
    rwa [one_nsmul] at h'
  have hxeq : x + d = x + 0 := (hS h1 h0).trans (add_zero x).symm
  exact add_left_cancel hxeq

/-- Every singleton subset of a left-cancellative additive commutative monoid is $k$-AP-free for
every `k ≥ 2`. -/
theorem isAPFree_singleton [IsLeftCancelAdd α] {k : ℕ} (hk : 2 ≤ k) (a : α) :
    ({a} : Set α).IsAPFree k :=
  subsingleton_singleton.isAPFree_of_two_le hk

/-- In any nontrivial additive commutative monoid, `∅` is not `0`-AP-free, showing sharpness of
the `1 ≤ k` guard in `Set.isAPFree_empty`. -/
theorem not_isAPFree_zero_empty [Nontrivial α] : ¬ (∅ : Set α).IsAPFree 0 := by
  intro h
  obtain ⟨d, hd⟩ := exists_ne (0 : α)
  exact hd (h 0 d fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)

/-- In any nontrivial additive commutative monoid, no singleton `{a}` is `1`-AP-free, showing
sharpness of the `2 ≤ k` guard in `Set.isAPFree_singleton`. -/
theorem not_isAPFree_one_singleton [Nontrivial α] (a : α) : ¬ ({a} : Set α).IsAPFree 1 := by
  intro h
  obtain ⟨d, hd⟩ := exists_ne (0 : α)
  exact hd (h a d fun j hj ↦ by
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    simp [hj0])

/-- Injecting into an additive commutative monoid reflects `Set.IsAPFree` for all `k`. -/
theorem IsAPFree.of_image_addMonoidHom {β F : Type*} [AddCommMonoid β]
    [FunLike F α β] [AddMonoidHomClass F α β] (f : F) (hf : Function.Injective f)
    {k : ℕ} {S : Set α} (hS : (f '' S).IsAPFree k) : S.IsAPFree k := by
  intro x d h
  have hd : f d = 0 := hS (f x) (f d) fun j hj ↦
    ⟨x + j • d, h j hj, by rw [map_add, map_nsmul]⟩
  exact hf (hd.trans (map_zero f).symm)

/-- Additive equivalences preserve `Set.IsAPFree` in both directions for all `k`. -/
@[simp]
theorem isAPFree_image_addEquiv {β : Type*} [AddCommMonoid β] (e : α ≃+ β)
    {k : ℕ} (S : Set α) : (e '' S).IsAPFree k ↔ S.IsAPFree k := by
  refine ⟨IsAPFree.of_image_addMonoidHom e e.injective, fun hS ↦ ?_⟩
  refine IsAPFree.of_image_addMonoidHom e.symm e.symm.injective ?_
  simpa [Set.image_image] using hS

end AddCommMonoid

section AddCommGroup

variable {α : Type*} [AddCommGroup α]

/-- In any abelian group, `Set.IsAPFree 3` implies Mathlib's `ThreeAPFree`. -/
theorem IsAPFree.threeAPFree {S : Set α} (hS : S.IsAPFree 3) : ThreeAPFree S := by
  intro a ha b hb c hc habc
  have hmem : ∀ j : ℕ, j < 3 → a + j • (b - a) ∈ S := by
    intro j hj
    interval_cases j
    · simpa using ha
    · simpa only [one_nsmul, add_sub_cancel] using hb
    · have h2 : a + 2 • (b - a) = c := by
        rw [two_nsmul]
        have heq : a + (b - a + (b - a)) + a = b + b := by abel
        have hc' : a + (b - a + (b - a)) + a = a + c := heq.trans habc.symm
        have hadd : a + (a + (b - a + (b - a))) = a + c := by
          rw [← hc']
          abel
        exact add_left_cancel hadd
      rwa [h2]
  have hd : b - a = 0 := hS a (b - a) hmem
  exact (sub_eq_zero.mp hd).symm

/-- In any abelian group (with no torsion-freeness assumption needed), `Set.IsAPFree 3 S` is
equivalent to Mathlib's `ThreeAPFree S`. -/
theorem isAPFree_three_iff_threeAPFree {S : Set α} :
    S.IsAPFree 3 ↔ ThreeAPFree S :=
  ⟨IsAPFree.threeAPFree, ThreeAPFree.isAPFree_three⟩

/-- Injective homomorphisms of abelian groups push forward `Set.IsAPFree k` for every `k ≥ 2`. -/
theorem IsAPFree.image_addMonoidHom {β F : Type*} [AddCommGroup β]
    [FunLike F α β] [AddMonoidHomClass F α β] (f : F) (hf : Function.Injective f)
    {k : ℕ} (hk : 2 ≤ k) {S : Set α} (hS : S.IsAPFree k) :
    (f '' S).IsAPFree k := by
  intro y d' h
  obtain ⟨x, hx, hfx⟩ := h 0 (by omega)
  obtain ⟨x₁, hx₁, hfx₁⟩ := h 1 (by omega)
  simp only [zero_smul, add_zero] at hfx
  rw [one_nsmul] at hfx₁
  have hfd : f (x₁ - x) = d' := by
    rw [map_sub, hfx, hfx₁, add_sub_cancel_left]
  have hd : x₁ - x = 0 := hS x (x₁ - x) fun j hj ↦ by
    obtain ⟨z, hz, hfz⟩ := h j hj
    have hfz' : f z = f (x + j • (x₁ - x)) := by
      rw [hfz, map_add, map_nsmul, hfx, hfd]
    rwa [← hf hfz']
  rw [← hfd, hd, map_zero]

/-- Translation invariance of `Set.IsAPFree` in any abelian group, for all `k`. -/
@[simp]
theorem isAPFree_vadd_set {k : ℕ} (c : α) (S : Set α) :
    (c +ᵥ S).IsAPFree k ↔ S.IsAPFree k := by
  constructor
  · intro hcS x d h
    exact hcS (c + x) d fun j hj ↦ ⟨x + j • d, h j hj, by simp [add_assoc]⟩
  · intro hS y d h
    exact hS (-c + y) d fun j hj ↦ by
      obtain ⟨z, hz, hz_eq⟩ := h j hj
      have hz' : (-c + y) + j • d = z := by
        have hv : c + z = y + j • d := by simpa [vadd_eq_add] using hz_eq
        calc
          (-c + y) + j • d = -c + (y + j • d) := add_assoc _ _ _
          _ = -c + (c + z) := by rw [hv]
          _ = z := by abel
      rwa [hz']

end AddCommGroup

end Set

/-! ### Dietmann–Elsholtz Progression-Free Hilbert Cube Lower Bounds -/

namespace Finset

section CancelAddCommMonoid

variable {α : Type*} [AddCommMonoid α] [IsCancelAdd α] [DecidableEq α]

/-- **Dietmann–Elsholtz single-step lower bound**: if `S` is `k`-AP-free (`k ≥ 2`),
`Set.hilbertCube a₀ a ⊆ S`, and `a i ≠ 0`, then removing step `i` shrinks the finset Hilbert cube
by at least a factor `(k - 1) / k`:
`k * #(Finset.hilbertCube a₀ (a ∘ i.succAbove)) ≤ (k - 1) * #(Finset.hilbertCube a₀ a)`. -/
theorem card_hilbertCube_succAbove_mul_le {k d : ℕ} {S : Set α} {a₀ : α} {a : Fin (d + 1) → α}
    (hk : 2 ≤ k) (hS : S.IsAPFree k) (hsub : Set.hilbertCube a₀ a ⊆ S)
    (i : Fin (d + 1)) (ha : a i ≠ 0) :
    k * #(Finset.hilbertCube a₀ (a ∘ i.succAbove)) ≤ (k - 1) * #(Finset.hilbertCube a₀ a) := by
  classical
  let H₀ : Finset α := Finset.hilbertCube a₀ (a ∘ i.succAbove)
  let H : Finset α := Finset.hilbertCube a₀ a
  have hsucc : H = H₀ ∪ H₀.image (· + a i) := Finset.hilbertCube_succ a₀ a i
  have hH₀_sub_H : H₀ ⊆ H := by
    rw [hsucc]
    exact subset_union_left
  have hH_sub_S : (H : Set α) ⊆ S := by
    simpa [H, Finset.coe_hilbertCube] using hsub
  have hex : ∀ x ∈ H₀, ∃ j ∈ Finset.Ico 1 k, x + j • a i ∈ H \ H₀ := by
    intro x hx
    have hnot_all : ¬ ∀ j < k - 1, x + j • a i ∈ H₀ := by
      intro hall
      have hmem_S : ∀ j < k, x + j • a i ∈ S := by
        intro j hj
        by_cases hj' : j < k - 1
        · exact hH_sub_S (hH₀_sub_H (hall j hj'))
        · have hj_eq : j = k - 1 := by omega
          have hk2 : k - 2 < k - 1 := by omega
          have hprev : x + (k - 2) • a i ∈ H₀ := hall (k - 2) hk2
          have hstep : x + j • a i = (x + (k - 2) • a i) + a i := by
            rw [hj_eq, show k - 1 = (k - 2) + 1 by omega, succ_nsmul, add_assoc]
          have himg : x + j • a i ∈ H₀.image (· + a i) := by
            rw [hstep]
            exact mem_image_of_mem _ hprev
          have hinH : x + j • a i ∈ H := by
            rw [hsucc]
            exact mem_union_right _ himg
          exact hH_sub_S hinH
      exact ha (hS x (a i) hmem_S)
    push Not at hnot_all
    let P : ℕ → Prop := fun j ↦ x + j • a i ∉ H₀
    let j₀ : ℕ := Nat.find hnot_all
    have hj₀_spec : j₀ < k - 1 ∧ P j₀ := Nat.find_spec hnot_all
    have hj₀_pos : 1 ≤ j₀ := by
      by_contra h0
      have hj0 : j₀ = 0 := by omega
      have hx0 : x + 0 • a i ∈ H₀ := by simpa using hx
      exact hj₀_spec.2 (hj0 ▸ hx0)
    have hj₀_prev : x + (j₀ - 1) • a i ∈ H₀ := by
      by_contra hprev
      have hlt : j₀ - 1 < j₀ := by omega
      exact Nat.find_min hnot_all hlt ⟨lt_trans hlt hj₀_spec.1, hprev⟩
    have hj₀_in_H : x + j₀ • a i ∈ H := by
      have hstep : x + j₀ • a i = (x + (j₀ - 1) • a i) + a i := by
        have hj_eq : j₀ = (j₀ - 1) + 1 := by omega
        calc
          x + j₀ • a i = x + ((j₀ - 1) + 1) • a i := by rw [← hj_eq]
          _ = x + ((j₀ - 1) • a i + a i) := by rw [succ_nsmul]
          _ = (x + (j₀ - 1) • a i) + a i := (add_assoc _ _ _).symm
      rw [hsucc, hstep]
      exact mem_union_right _ (mem_image_of_mem _ hj₀_prev)
    exact ⟨j₀, mem_Ico.mpr ⟨hj₀_pos, lt_trans hj₀_spec.1 (by omega)⟩,
      mem_sdiff.mpr ⟨hj₀_in_H, hj₀_spec.2⟩⟩
  let jOf : α → ℕ := fun x ↦ if hx : x ∈ H₀ then (hex x hx).choose else 0
  let φ : α → α × ℕ := fun x ↦ (x + jOf x • a i, jOf x)
  have hmaps : ∀ x ∈ H₀, φ x ∈ (H \ H₀) ×ˢ Finset.Ico 1 k := by
    intro x hx
    have hspec := (hex x hx).choose_spec
    have hjdef : jOf x = (hex x hx).choose := by simp [jOf, hx]
    rw [mem_product]
    exact ⟨by simpa [φ, hjdef] using hspec.2, by simpa [φ, hjdef] using hspec.1⟩
  have hinj : Set.InjOn φ (H₀ : Set α) := by
    intro x₁ hx₁ x₂ hx₂ hφ
    have hj_eq : jOf x₁ = jOf x₂ := congrArg Prod.snd hφ
    have hsum_eq : x₁ + jOf x₁ • a i = x₂ + jOf x₂ • a i := congrArg Prod.fst hφ
    rw [hj_eq] at hsum_eq
    exact add_right_cancel hsum_eq
  have hcard_le : #H₀ ≤ #((H \ H₀) ×ˢ Finset.Ico 1 k) :=
    Finset.card_le_card_of_injOn φ (fun x hx ↦ hmaps x hx) hinj
  have hsdiff_bound : #H₀ ≤ #(H \ H₀) * (k - 1) := by
    simpa [card_product, Nat.card_Ico] using hcard_le
  have hsplit : #(H \ H₀) + #H₀ = #H := Finset.card_sdiff_add_card_eq_card hH₀_sub_H
  have hk_mul : k * #H₀ = #H₀ + (k - 1) * #H₀ := by
    calc
      k * #H₀ = (1 + (k - 1)) * #H₀ := by congr 1; omega
      _ = #H₀ + (k - 1) * #H₀ := by ring
  calc
    k * #H₀ = #H₀ + (k - 1) * #H₀ := hk_mul
    _ ≤ #(H \ H₀) * (k - 1) + (k - 1) * #H₀ := Nat.add_le_add_right hsdiff_bound _
    _ = (k - 1) * (#(H \ H₀) + #H₀) := by ring
    _ = (k - 1) * #H := by rw [hsplit]

/-- **Iterated dimension-splitting lower bound**: if `S` is `k`-AP-free (`k ≥ 2`), every
`d₁`-dimensional nonzero-step Hilbert cube in `S` has cardinality at least `C`, and
`Set.hilbertCube a₀ a ⊆ S` with `a : Fin (d₁ + d₂) → α` having all nonzero steps, then
`C * k ^ d₂ ≤ (k - 1) ^ d₂ * #(Finset.hilbertCube a₀ a)`. -/
theorem mul_pow_le_pred_pow_mul_card_hilbertCube {k C d₁ : ℕ} (d₂ : ℕ)
    {S : Set α} {a₀ : α} {a : Fin (d₁ + d₂) → α}
    (hk : 2 ≤ k) (hS : S.IsAPFree k) (hsub : Set.hilbertCube a₀ a ⊆ S) (ha : ∀ i, a i ≠ 0)
    (hC : ∀ (b₀ : α) (b : Fin d₁ → α),
      (∀ j, b j ≠ 0) → Set.hilbertCube b₀ b ⊆ S → C ≤ #(Finset.hilbertCube b₀ b)) :
    C * k ^ d₂ ≤ (k - 1) ^ d₂ * #(Finset.hilbertCube a₀ a) := by
  induction d₂ with
  | zero =>
    simpa using hC a₀ a ha hsub
  | succ d₂ ih =>
    let i : Fin (d₁ + d₂ + 1) := Fin.last (d₁ + d₂)
    have hstep :
        k * #(Finset.hilbertCube a₀ (a ∘ i.succAbove)) ≤ (k - 1) * #(Finset.hilbertCube a₀ a) :=
      card_hilbertCube_succAbove_mul_le hk hS hsub i (ha i)
    have hsub' : Set.hilbertCube a₀ (a ∘ i.succAbove) ⊆ S := by
      have hinc : Set.hilbertCube a₀ (a ∘ i.succAbove) ⊆ Set.hilbertCube a₀ a := by
        rw [Set.hilbertCube_succ a₀ a i]
        exact Set.subset_union_left
      exact hinc.trans hsub
    have hih := ih hsub' fun j ↦ ha (i.succAbove j)
    calc
      C * k ^ (d₂ + 1) = (C * k ^ d₂) * k := by ring
      _ ≤ ((k - 1) ^ d₂ * #(Finset.hilbertCube a₀ (a ∘ i.succAbove))) * k :=
          Nat.mul_le_mul_right k hih
      _ = (k - 1) ^ d₂ * (k * #(Finset.hilbertCube a₀ (a ∘ i.succAbove))) := by ring
      _ ≤ (k - 1) ^ d₂ * ((k - 1) * #(Finset.hilbertCube a₀ a)) :=
          Nat.mul_le_mul_left _ hstep
      _ = (k - 1) ^ (d₂ + 1) * #(Finset.hilbertCube a₀ a) := by ring

/-- Real-ceiling form of `Finset.mul_pow_le_pred_pow_mul_card_hilbertCube`:
`⌈C * (k / (k - 1)) ^ d₂⌉₊ ≤ #(Finset.hilbertCube a₀ a)`. -/
theorem ceil_mul_div_pow_le_card_hilbertCube {k C d₁ : ℕ} (d₂ : ℕ)
    {S : Set α} {a₀ : α} {a : Fin (d₁ + d₂) → α}
    (hk : 2 ≤ k) (hS : S.IsAPFree k) (hsub : Set.hilbertCube a₀ a ⊆ S) (ha : ∀ i, a i ≠ 0)
    (hC : ∀ (b₀ : α) (b : Fin d₁ → α),
      (∀ j, b j ≠ 0) → Set.hilbertCube b₀ b ⊆ S → C ≤ #(Finset.hilbertCube b₀ b)) :
    Nat.ceil ((C : ℝ) * ((k : ℝ) / ((k : ℝ) - 1)) ^ d₂) ≤ #(Finset.hilbertCube a₀ a) := by
  have hnat := mul_pow_le_pred_pow_mul_card_hilbertCube d₂ hk hS hsub ha hC
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hreal :
      (C : ℝ) * (k : ℝ) ^ d₂ ≤ ((k : ℝ) - 1) ^ d₂ * (#(Finset.hilbertCube a₀ a) : ℝ) := by
    have hcast :
        ((C * k ^ d₂ : ℕ) : ℝ) ≤ (((k - 1) ^ d₂ * #(Finset.hilbertCube a₀ a) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_sub (by omega : 1 ≤ k)] using hcast
  rw [Nat.ceil_le]
  have hden_pos : (0 : ℝ) < ((k : ℝ) - 1) ^ d₂ := pow_pos hk1_pos d₂
  rw [div_pow, mul_div_assoc']
  exact (div_le_iff₀' hden_pos).mpr hreal

private lemma card_hilbertCube_one_ge_two (b₀ : α) (b : Fin 1 → α) (hb : ∀ j, b j ≠ 0) :
    2 ≤ #(Finset.hilbertCube b₀ b) := by
  rw [Finset.hilbertCube_one, Finset.card_pair]
  intro heq
  exact hb 0 (add_left_cancel (heq.symm.trans (add_zero b₀).symm))

/-- Specialization of `Finset.mul_pow_le_pred_pow_mul_card_hilbertCube` at `d₁ = 1`:
for any `(d + 1)`-dimensional nonzero-step Hilbert cube inside a `k`-AP-free set (`k ≥ 2`),
`2 * k ^ d ≤ (k - 1) ^ d * #(Finset.hilbertCube a₀ a)`. -/
theorem two_mul_pow_le_pred_pow_mul_card_hilbertCube {k d : ℕ}
    {S : Set α} {a₀ : α} {a : Fin (d + 1) → α}
    (hk : 2 ≤ k) (hS : S.IsAPFree k) (hsub : Set.hilbertCube a₀ a ⊆ S) (ha : ∀ i, a i ≠ 0) :
    2 * k ^ d ≤ (k - 1) ^ d * #(Finset.hilbertCube a₀ a) := by
  let e : Fin (1 + d) ≃ Fin (d + 1) := finCongr (Nat.add_comm 1 d)
  have hcomp_set : Set.hilbertCube a₀ (a ∘ e) = Set.hilbertCube a₀ a :=
    Set.hilbertCube_comp_equiv a₀ a e
  have hcomp_fin : Finset.hilbertCube a₀ (a ∘ e) = Finset.hilbertCube a₀ a :=
    Finset.hilbertCube_comp_equiv a₀ a e
  rw [← hcomp_fin]
  exact mul_pow_le_pred_pow_mul_card_hilbertCube d hk hS (hcomp_set ▸ hsub)
    (fun i ↦ ha (e i)) (fun b₀ b hb _ ↦ card_hilbertCube_one_ge_two b₀ b hb)

/-- Real-ceiling form of `Finset.two_mul_pow_le_pred_pow_mul_card_hilbertCube`:
`⌈2 * (k / (k - 1)) ^ d⌉₊ ≤ #(Finset.hilbertCube a₀ a)`. -/
theorem ceil_two_mul_div_pow_le_card_hilbertCube {k d : ℕ}
    {S : Set α} {a₀ : α} {a : Fin (d + 1) → α}
    (hk : 2 ≤ k) (hS : S.IsAPFree k) (hsub : Set.hilbertCube a₀ a ⊆ S) (ha : ∀ i, a i ≠ 0) :
    Nat.ceil ((2 : ℝ) * ((k : ℝ) / ((k : ℝ) - 1)) ^ d) ≤ #(Finset.hilbertCube a₀ a) := by
  let e : Fin (1 + d) ≃ Fin (d + 1) := finCongr (Nat.add_comm 1 d)
  have hcomp_set : Set.hilbertCube a₀ (a ∘ e) = Set.hilbertCube a₀ a :=
    Set.hilbertCube_comp_equiv a₀ a e
  have hcomp_fin : Finset.hilbertCube a₀ (a ∘ e) = Finset.hilbertCube a₀ a :=
    Finset.hilbertCube_comp_equiv a₀ a e
  rw [← hcomp_fin]
  exact ceil_mul_div_pow_le_card_hilbertCube d hk hS (hcomp_set ▸ hsub)
    (fun i ↦ ha (e i)) (fun b₀ b hb _ ↦ card_hilbertCube_one_ge_two b₀ b hb)

/-- **Exact cardinality of $3$-AP-free Hilbert cubes**: in any cancellative additive commutative
monoid (in particular, any abelian group), if `S.IsAPFree 3`, `Set.hilbertCube a₀ a ⊆ S`, and all
steps `a i` are nonzero, then all `2 ^ d` subset sums `a₀ + ∑ i ∈ I, a i` are pairwise distinct and
`#(Finset.hilbertCube a₀ a) = 2 ^ d`. -/
theorem card_hilbertCube_eq_two_pow_of_isAPFree_three {d : ℕ}
    {S : Set α} {a₀ : α} {a : Fin d → α}
    (hS : S.IsAPFree 3) (hsub : Set.hilbertCube a₀ a ⊆ S) (ha : ∀ i, a i ≠ 0) :
    #(Finset.hilbertCube a₀ a) = 2 ^ d := by
  have hinj : Function.Injective (fun I : Finset (Fin d) ↦ a₀ + ∑ i ∈ I, a i) := by
    intro I J hIJ
    have hsum : ∑ i ∈ I, a i = ∑ i ∈ J, a i := add_left_cancel hIJ
    have hI : ∑ i ∈ I, a i = ∑ i ∈ I \ J, a i + ∑ i ∈ I ∩ J, a i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I J), Finset.sdiff_union_inter]
    have hJ : ∑ i ∈ J, a i = ∑ i ∈ J \ I, a i + ∑ i ∈ I ∩ J, a i := by
      rw [Finset.inter_comm I J, ← Finset.sum_union (Finset.disjoint_sdiff_inter J I),
        Finset.sdiff_union_inter]
    rw [hI, hJ] at hsum
    have hsdiff : ∑ i ∈ I \ J, a i = ∑ i ∈ J \ I, a i := add_right_cancel hsum
    let u : α := ∑ i ∈ I \ J, a i
    have hu0 : u = 0 := by
      refine hS a₀ u fun j hj ↦ ?_
      interval_cases j
      · simpa using hsub (Set.a₀_mem_hilbertCube a₀ a)
      · rw [one_nsmul]
        exact hsub (Set.add_sum_mem_hilbertCube a₀ a (I \ J))
      · have h2u : a₀ + 2 • u = a₀ + ∑ i ∈ (I \ J) ∪ (J \ I), a i := by
          rw [two_nsmul, Finset.sum_union disjoint_sdiff_sdiff]
          simp [u, hsdiff]
        rw [h2u]
        exact hsub (Set.add_sum_mem_hilbertCube a₀ a ((I \ J) ∪ (J \ I)))
    have hsdiff_zero : ∀ D : Finset (Fin d), ∑ i ∈ D, a i = 0 → D = ∅ := by
      intro D hD
      by_contra hne
      obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hk0 : a k = 0 := by
        refine hS (a₀ + ∑ i ∈ D.erase k, a i) (a k) fun j hj ↦ ?_
        interval_cases j
        · simpa using hsub (Set.add_sum_mem_hilbertCube a₀ a (D.erase k))
        · have h1 : a₀ + ∑ i ∈ D.erase k, a i + 1 • a k = a₀ := by
            rw [one_nsmul, add_assoc, Finset.sum_erase_add D a hk, hD, add_zero]
          rw [h1]
          exact hsub (Set.a₀_mem_hilbertCube a₀ a)
        · have h2 : a₀ + ∑ i ∈ D.erase k, a i + 2 • a k = a₀ + a k := by
            rw [two_nsmul, ← add_assoc, add_assoc a₀, Finset.sum_erase_add D a hk, hD, add_zero]
          rw [h2]
          exact hsub (Set.add_mem_hilbertCube a₀ a k)
      exact ha k hk0
    have hIJ_empty : I \ J = ∅ := hsdiff_zero (I \ J) hu0
    have hJI_empty : J \ I = ∅ := hsdiff_zero (J \ I) (hsdiff.symm.trans hu0)
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hIJ_empty)
      (Finset.sdiff_eq_empty_iff_subset.mp hJI_empty)
  rw [hilbertCube_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

end CancelAddCommMonoid

end Finset

/-! ### Non-Vacuity Witnesses and Sharpness Counterexamples -/

private theorem mem_finset_fin_two_cases (I : Finset (Fin 2)) :
    I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · exact Or.inr (Or.inr (Or.inr (by ext j; fin_cases j <;> simp [h0, h1])))
  · exact Or.inr (Or.inl (by ext j; fin_cases j <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (Or.inl (by ext j; fin_cases j <;> simp [h0, h1])))
  · exact Or.inl (by ext j; fin_cases j <;> simp [h0, h1])

namespace Finset

/-- Positive witness: `Finset.hilbertCube (0 : ℤ) ![1, 3] = {0, 1, 3, 4}`. -/
theorem hilbertCube_zero_one_three_int :
    Finset.hilbertCube (0 : ℤ) ![1, 3] = {0, 1, 3, 4} := by
  ext x
  simp only [mem_hilbertCube_iff, mem_insert, mem_singleton]
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, ?_⟩
  · rw [← hI]
    rcases mem_finset_fin_two_cases I with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨∅, by simp⟩
    · exact ⟨{0}, by simp⟩
    · exact ⟨{1}, by simp⟩
    · exact ⟨{0, 1}, by simp⟩

/-- Cardinality of the positive `3`-AP-free witness `Finset.hilbertCube (0 : ℤ) ![1, 3]` is
`4 = 2^2`. -/
theorem card_hilbertCube_zero_one_three_int :
    #(Finset.hilbertCube (0 : ℤ) ![1, 3]) = 4 := by
  rw [hilbertCube_zero_one_three_int]; norm_num

/-- Sharpness of `a i ≠ 0`: vanishing steps collapse `Finset.hilbertCube (1 : ℤ) ![0, 0]` to
cardinality `1`. -/
theorem card_hilbertCube_one_zero_zero_int :
    #(Finset.hilbertCube (1 : ℤ) ![0, 0]) = 1 := by
  have h : Finset.hilbertCube (1 : ℤ) ![0, 0] = {1} := by
    ext x
    simp only [mem_hilbertCube_iff, mem_singleton]
    refine ⟨fun ⟨I, hI⟩ ↦ ?_, fun hx ↦ ⟨∅, by simp [hx]⟩⟩
    rw [← hI]
    rcases mem_finset_fin_two_cases I with rfl | rfl | rfl | rfl <;> simp
  rw [h, card_singleton]

/-- Concrete `k = 4` square-cube witness:
`Finset.hilbertCube (1 : ℤ) ![15, 48] = {1, 16, 49, 64}`. -/
theorem hilbertCube_one_fifteen_fortyEight_int :
    Finset.hilbertCube (1 : ℤ) ![15, 48] = {1, 16, 49, 64} := by
  ext x
  simp only [mem_hilbertCube_iff, mem_insert, mem_singleton]
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, ?_⟩
  · rw [← hI]
    rcases mem_finset_fin_two_cases I with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨∅, by simp⟩
    · exact ⟨{0}, by simp⟩
    · exact ⟨{1}, by simp⟩
    · exact ⟨{0, 1}, by simp⟩

/-- Cardinality of the `4`-AP-free witness `Finset.hilbertCube (1 : ℤ) ![15, 48]` is `4`. -/
theorem card_hilbertCube_one_fifteen_fortyEight_int :
    #(Finset.hilbertCube (1 : ℤ) ![15, 48]) = 4 := by
  rw [hilbertCube_one_fifteen_fortyEight_int]; norm_num

end Finset

namespace Set

/-- Positive `3`-AP-free witness: `{0, 1, 3, 4} : Set ℤ` is `3`-AP-free. -/
theorem isAPFree_three_zero_one_three_four_int :
    Set.IsAPFree 3 ({0, 1, 3, 4} : Set ℤ) := by
  intro x d h
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  simp only [zero_smul, add_zero, nsmul_eq_mul, Nat.cast_ofNat,
    mem_insert_iff, mem_singleton_iff] at h0 h1 h2
  rcases h0 with rfl | rfl | rfl | rfl <;>
    rcases h1 with h1 | h1 | h1 | h1 <;>
    omega

/-- Negative `3`-AP-free witness: `{0, 1, 2} : Set ℤ` contains the `3`-term AP `0, 1, 2`. -/
theorem not_isAPFree_three_zero_one_two_int :
    ¬ Set.IsAPFree 3 ({0, 1, 2} : Set ℤ) := by
  intro h
  have hd : (1 : ℤ) = 0 := h 0 1 fun j hj ↦ by
    interval_cases j <;> simp
  norm_num at hd

/-- Concrete `4`-AP-free square-cube witness: `{1, 16, 49, 64} : Set ℤ` is `4`-AP-free. -/
theorem isAPFree_four_squares_witness_int :
    Set.IsAPFree 4 ({1, 16, 49, 64} : Set ℤ) := by
  intro x d h
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [zero_smul, add_zero, nsmul_eq_mul, Nat.cast_ofNat,
    mem_insert_iff, mem_singleton_iff] at h0 h1 h2 h3
  rcases h0 with rfl | rfl | rfl | rfl <;>
    rcases h1 with h1 | h1 | h1 | h1 <;>
    omega

end Set

namespace Finset

/-- The `4`-AP-free cube `Finset.hilbertCube (1 : ℤ) ![15, 48]` satisfies the Dietmann–Elsholtz
lower bound `⌈2 * 4 / 3⌉₊ ≤ #H`. -/
theorem ceil_two_mul_four_thirds_le_card_hilbertCube_int :
    Nat.ceil ((2 : ℝ) * ((4 : ℝ) / ((4 : ℝ) - 1)) ^ 1) ≤
      #(Finset.hilbertCube (1 : ℤ) ![15, 48]) := by
  refine ceil_two_mul_div_pow_le_card_hilbertCube (k := 4) (d := 1)
    (S := ({1, 16, 49, 64} : Set ℤ)) (by omega) Set.isAPFree_four_squares_witness_int ?_ ?_
  · rw [← coe_hilbertCube, hilbertCube_one_fifteen_fortyEight_int]
    simp
  · intro i
    fin_cases i <;> norm_num

end Finset
