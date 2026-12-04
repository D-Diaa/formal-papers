/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Kernel Bundles of Parameterized Families of Linear Maps

Given a parameter type `B` and a family of `K`-linear maps `f : B → (V →ₗ[K] W)` between
`K`-modules `V` and `W` over a semiring `K`, the incidence locus
`E(f) = {(b, v) ∈ B × V | f b v = 0}` forms the total space of the kernel bundle over `B`,
equipped with the base projection `p : E(f) → B` sending `(b, v) ↦ b` and the canonical zero
section `s₀ : B → E(f)` sending `b ↦ (b, 0)`.

This module develops the slice, zero-section, base-change, and fiberwise structure of `E(f)`
for arbitrary `K`-modules `V` and `W`, including `p⁻¹({b}) ≃ ker (f b)`,
`E(f) ≃ (b : B) × ker (f b)`, one-dimensional fiber generators, finite-division-ring fiber
cardinality, and the rotating-line family on `ℝ × ℝ`.

## Main definitions

* `PaperLib.LinearMap.kernelBundleTotalSpace`, `PaperLib.LinearMap.kernelBundleProj`,
  `PaperLib.LinearMap.kernelBundleZeroSection`: incidence total space `E(f)`, base projection
  `p : E(f) → B`, and zero section `s₀ : B → E(f)`.
* `PaperLib.LinearMap.kernelBundlePullback`: base-change pullback `E(f ∘ g) → E(f)`.
* `PaperLib.LinearMap.kernelBundleFiberEquivKer`,
  `PaperLib.LinearMap.kernelBundleTotalSpaceEquivSigma`: canonical fiber bijection
  `p⁻¹({b}) ≃ ker (f b)` and global dependent-sum equivalence
  `E(f) ≃ (b : B) × ker (f b)`.
* `PaperLib.LinearMap.rotatingLineFamily`: rotating-line endomorphism family on `ℝ × ℝ`.

## Main results

* `PaperLib.LinearMap.preimage_mk_kernelBundleTotalSpace`,
  `PaperLib.LinearMap.mem_kernelBundleTotalSpace_iff_mem_ker`,
  `PaperLib.LinearMap.add_mem_kernelBundleTotalSpace`,
  `PaperLib.LinearMap.smul_mem_kernelBundleTotalSpace`,
  `PaperLib.LinearMap.neg_mem_kernelBundleTotalSpace`: slice recovery and vertical submodule
  closure.
* `PaperLib.LinearMap.rightInverse_kernelBundleZeroSection`,
  `PaperLib.LinearMap.injective_kernelBundleZeroSection`,
  `PaperLib.LinearMap.surjective_kernelBundleProj`,
  `PaperLib.LinearMap.kernelBundleProj_kernelBundlePullback`,
  `PaperLib.LinearMap.kernelBundlePullback_kernelBundleZeroSection`: zero-section splitting and
  pullback functoriality.
* `PaperLib.LinearMap.natCard_preimage_kernelBundleProj`,
  `PaperLib.LinearMap.exists_ne_zero_fiber_of_finrank_ker_eq_one`,
  `PaperLib.LinearMap.natCard_preimage_kernelBundleProj_eq_pow_finrank`: fiber cardinality,
  one-dimensional fiber generators, and finite-division-ring fiber cardinality.
* `PaperLib.LinearMap.finrank_ker_rotatingLineFamily`,
  `PaperLib.LinearMap.ker_rotatingLineFamily_ne_of_ne`: one-dimensionality and pairwise
  distinctness of the rotating-line kernel fibers on `ℝ × ℝ`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  Ch. II, §§1–2, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, 3rd ed., Ch. III,
  §§1–2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [S. Axler, *Linear Algebra Done Right*][axler2024] (2024), Springer, 4th ed., Ch. 2–3,
  ISBN 978-3-031-41025-3.

## Tags

linear map, kernel bundle, zero section, base change, fiber rank
-/

public section

namespace PaperLib

namespace LinearMap

section Semiring

variable {K B B' V W : Type*} [Semiring K] [AddCommMonoid V] [AddCommMonoid W]
  [Module K V] [Module K W]

/-- Given a semiring `K`, left `K`-modules `V` and `W`, a parameter type `B`, and a family of
`K`-linear maps `HBar : B → (V →ₗ[K] W)`, the kernel bundle total space is the incidence subset
`E(HBar) = {(b, v) ∈ B × V | HBar b v = 0} ⊆ B × V`. -/
@[expose]
def kernelBundleTotalSpace (HBar : B → (V →ₗ[K] W)) : Set (B × V) :=
  {p : B × V | HBar p.1 p.2 = 0}

/-- A pair `p = (b, v) ∈ B × V` belongs to `PaperLib.LinearMap.kernelBundleTotalSpace HBar` if
and only if `HBar p.1 p.2 = 0`. -/
@[simp, grind =]
theorem mem_kernelBundleTotalSpace_iff (HBar : B → (V →ₗ[K] W)) (p : B × V) :
    p ∈ kernelBundleTotalSpace HBar ↔ HBar p.1 p.2 = 0 := Iff.rfl

/-- A pair `(b, v) ∈ B × V` belongs to `PaperLib.LinearMap.kernelBundleTotalSpace HBar` if and
only if `v ∈ LinearMap.ker (HBar b)`. -/
theorem mem_kernelBundleTotalSpace_iff_mem_ker (HBar : B → (V →ₗ[K] W)) (b : B) (v : V) :
    (b, v) ∈ kernelBundleTotalSpace HBar ↔ v ∈ _root_.LinearMap.ker (HBar b) := Iff.rfl

/-- The base projection `p : E(HBar) → B` on `PaperLib.LinearMap.kernelBundleTotalSpace` sends an
element `(b, v) ∈ E(HBar)` to its parameter coordinate `b ∈ B`. -/
@[expose]
def kernelBundleProj (HBar : B → (V →ₗ[K] W)) (p : kernelBundleTotalSpace HBar) : B :=
  p.1.1

/-- Applying `PaperLib.LinearMap.kernelBundleProj` to `p ∈ E(HBar)` returns its base coordinate
`p.1.1`. -/
@[grind =]
theorem kernelBundleProj_apply (HBar : B → (V →ₗ[K] W)) (p : kernelBundleTotalSpace HBar) :
    kernelBundleProj HBar p = p.1.1 := rfl

/-- The canonical zero section `s₀ : B → E(HBar)` embeds each parameter `b ∈ B` as
`(b, 0) ∈ E(HBar)`. -/
@[expose]
def kernelBundleZeroSection (HBar : B → (V →ₗ[K] W)) (b : B) : kernelBundleTotalSpace HBar :=
  ⟨(b, 0), map_zero (HBar b)⟩

/-- Coercing `PaperLib.LinearMap.kernelBundleZeroSection` at `b ∈ B` to `B × V` yields `(b, 0)`. -/
@[simp, grind =]
theorem coe_kernelBundleZeroSection_apply (HBar : B → (V →ₗ[K] W)) (b : B) :
    (kernelBundleZeroSection HBar b : B × V) = (b, 0) := rfl

/-- Slicing `PaperLib.LinearMap.kernelBundleTotalSpace` along `v ↦ (b, v)` recovers the
underlying set of the kernel `LinearMap.ker (HBar b)`. -/
@[simp, grind =]
theorem preimage_mk_kernelBundleTotalSpace (HBar : B → (V →ₗ[K] W)) (b : B) :
    Prod.mk b ⁻¹' kernelBundleTotalSpace HBar = (_root_.LinearMap.ker (HBar b) : Set V) := rfl

/-- Over any semiring `K`, the zero vector over `b ∈ B` belongs to
`PaperLib.LinearMap.kernelBundleTotalSpace`. -/
theorem zero_mem_kernelBundleTotalSpace (HBar : B → (V →ₗ[K] W)) (b : B) :
    (b, (0 : V)) ∈ kernelBundleTotalSpace HBar := map_zero (HBar b)

/-- Over a fixed base parameter `b ∈ B`, `PaperLib.LinearMap.kernelBundleTotalSpace` is closed
under vector addition. -/
theorem add_mem_kernelBundleTotalSpace {HBar : B → (V →ₗ[K] W)} {b : B} {v₁ v₂ : V}
    (hv₁ : (b, v₁) ∈ kernelBundleTotalSpace HBar)
    (hv₂ : (b, v₂) ∈ kernelBundleTotalSpace HBar) :
    (b, v₁ + v₂) ∈ kernelBundleTotalSpace HBar := by
  rw [mem_kernelBundleTotalSpace_iff] at hv₁ hv₂ ⊢
  simp only [map_add, hv₁, hv₂, add_zero]

/-- Over a fixed base parameter `b ∈ B`, `PaperLib.LinearMap.kernelBundleTotalSpace` is closed
under left scalar multiplication by `K`. -/
theorem smul_mem_kernelBundleTotalSpace {HBar : B → (V →ₗ[K] W)} {b : B} {v : V}
    (hv : (b, v) ∈ kernelBundleTotalSpace HBar) (c : K) :
    (b, c • v) ∈ kernelBundleTotalSpace HBar := by
  rw [mem_kernelBundleTotalSpace_iff] at hv ⊢
  simp only [map_smul, hv, smul_zero]

/-- Projecting the zero section at `b ∈ B` via `PaperLib.LinearMap.kernelBundleProj` recovers
`b`. -/
@[simp, grind =]
theorem kernelBundleProj_kernelBundleZeroSection (HBar : B → (V →ₗ[K] W)) (b : B) :
    kernelBundleProj HBar (kernelBundleZeroSection HBar b) = b := rfl

/-- Composing `PaperLib.LinearMap.kernelBundleProj` with
`PaperLib.LinearMap.kernelBundleZeroSection` is the identity map on `B`. -/
@[simp]
theorem kernelBundleProj_comp_kernelBundleZeroSection (HBar : B → (V →ₗ[K] W)) :
    kernelBundleProj HBar ∘ kernelBundleZeroSection HBar = _root_.id := rfl

/-- `PaperLib.LinearMap.kernelBundleZeroSection` is a right inverse to
`PaperLib.LinearMap.kernelBundleProj`. -/
theorem rightInverse_kernelBundleZeroSection (HBar : B → (V →ₗ[K] W)) :
    Function.RightInverse (kernelBundleZeroSection HBar) (kernelBundleProj HBar) :=
  kernelBundleProj_kernelBundleZeroSection HBar

/-- The canonical zero section `PaperLib.LinearMap.kernelBundleZeroSection` is injective. -/
theorem injective_kernelBundleZeroSection (HBar : B → (V →ₗ[K] W)) :
    Function.Injective (kernelBundleZeroSection HBar) :=
  (rightInverse_kernelBundleZeroSection HBar).injective

/-- The base projection `PaperLib.LinearMap.kernelBundleProj` is surjective. -/
theorem surjective_kernelBundleProj (HBar : B → (V →ₗ[K] W)) :
    Function.Surjective (kernelBundleProj HBar) :=
  (rightInverse_kernelBundleZeroSection HBar).surjective

/-- The range of `PaperLib.LinearMap.kernelBundleProj` is the entire parameter type `Set.univ`. -/
@[simp]
theorem range_kernelBundleProj (HBar : B → (V →ₗ[K] W)) :
    Set.range (kernelBundleProj HBar) = Set.univ :=
  (surjective_kernelBundleProj HBar).range_eq

/-- Every fiber of `PaperLib.LinearMap.kernelBundleProj` over `b ∈ B` is nonempty, witnessed by
the zero section at `b`. -/
theorem nonempty_preimage_kernelBundleProj (HBar : B → (V →ₗ[K] W)) (b : B) :
    (kernelBundleProj HBar ⁻¹' {b}).Nonempty :=
  ⟨kernelBundleZeroSection HBar b, rfl⟩

/-- Pulling back `PaperLib.LinearMap.kernelBundleTotalSpace` along `Prod.map g id` for a base map
`g : B' → B` coincides with the kernel bundle total space of `HBar ∘ g`. -/
@[simp, grind =]
theorem preimage_prodMap_id_kernelBundleTotalSpace (HBar : B → (V →ₗ[K] W)) (g : B' → B) :
    Prod.map g _root_.id ⁻¹' kernelBundleTotalSpace HBar = kernelBundleTotalSpace (HBar ∘ g) := rfl

/-- Base-change pullback map `E(HBar ∘ g) → E(HBar)` along `g : B' → B`, sending
`(b', v) ∈ E(HBar ∘ g)` to `(g b', v) ∈ E(HBar)`. -/
@[expose]
def kernelBundlePullback (HBar : B → (V →ₗ[K] W)) (g : B' → B)
    (p : kernelBundleTotalSpace (HBar ∘ g)) : kernelBundleTotalSpace HBar :=
  ⟨(g p.1.1, p.1.2), p.2⟩

/-- Coercing `PaperLib.LinearMap.kernelBundlePullback` at `p ∈ E(HBar ∘ g)` to `B × V` yields
`(g p.1.1, p.1.2)`. -/
@[simp, grind =]
theorem coe_kernelBundlePullback_apply (HBar : B → (V →ₗ[K] W)) (g : B' → B)
    (p : kernelBundleTotalSpace (HBar ∘ g)) :
    (kernelBundlePullback HBar g p : B × V) = (g p.1.1, p.1.2) := rfl

/-- `PaperLib.LinearMap.kernelBundleProj` commutes with `PaperLib.LinearMap.kernelBundlePullback`
over `g : B' → B`. -/
@[simp, grind =]
theorem kernelBundleProj_kernelBundlePullback (HBar : B → (V →ₗ[K] W)) (g : B' → B)
    (p : kernelBundleTotalSpace (HBar ∘ g)) :
    kernelBundleProj HBar (kernelBundlePullback HBar g p) = g (kernelBundleProj (HBar ∘ g) p) := rfl

/-- Pulling back the zero section along `g : B' → B` yields the zero section at `g b'`. -/
@[simp]
theorem kernelBundlePullback_kernelBundleZeroSection (HBar : B → (V →ₗ[K] W)) (g : B' → B)
    (b' : B') :
    kernelBundlePullback HBar g (kernelBundleZeroSection (HBar ∘ g) b') =
      kernelBundleZeroSection HBar (g b') := rfl

/-- Pulling back along `id : B → B` is the identity on `E(HBar)`. -/
@[simp]
theorem kernelBundlePullback_id (HBar : B → (V →ₗ[K] W)) (p : kernelBundleTotalSpace HBar) :
    kernelBundlePullback HBar _root_.id p = p := rfl

/-- Base-change pullbacks compose contravariantly: pulling back along `g₂ : B'' → B'` and then
`g₁ : B' → B` agrees with pulling back along `g₁ ∘ g₂`. -/
@[simp]
theorem kernelBundlePullback_comp {B'' : Type*} (HBar : B → (V →ₗ[K] W))
    (g₁ : B' → B) (g₂ : B'' → B') (p : kernelBundleTotalSpace (HBar ∘ g₁ ∘ g₂)) :
    kernelBundlePullback HBar g₁ (kernelBundlePullback (HBar ∘ g₁) g₂ p) =
      kernelBundlePullback HBar (g₁ ∘ g₂) p := rfl

/-- For any element `q` in the fiber `p⁻¹({b})` of `PaperLib.LinearMap.kernelBundleProj` over
`b ∈ B`, its vector coordinate belongs to `LinearMap.ker (HBar b)`. -/
theorem snd_mem_ker_of_mem_preimage_kernelBundleProj {HBar : B → (V →ₗ[K] W)} {b : B}
    (q : kernelBundleProj HBar ⁻¹' {b}) :
    q.1.1.2 ∈ _root_.LinearMap.ker (HBar b) := by
  have hbase : q.1.1.1 = b := q.2
  have hker : HBar q.1.1.1 q.1.1.2 = 0 := q.1.2
  rwa [hbase] at hker

/-- Canonical bijection between the fiber `p⁻¹({b})` of `PaperLib.LinearMap.kernelBundleProj` over
`b ∈ B` and the kernel submodule `LinearMap.ker (HBar b)`. -/
@[expose]
def kernelBundleFiberEquivKer (HBar : B → (V →ₗ[K] W)) (b : B) :
    (kernelBundleProj HBar ⁻¹' {b}) ≃ _root_.LinearMap.ker (HBar b) where
  toFun q := ⟨q.1.1.2, snd_mem_ker_of_mem_preimage_kernelBundleProj q⟩
  invFun v := ⟨⟨(b, v.1), v.2⟩, rfl⟩
  left_inv q := Subtype.ext (Subtype.ext (Prod.ext q.2.symm rfl))
  right_inv _ := rfl

/-- Coercing the image of `q ∈ p⁻¹({b})` under `PaperLib.LinearMap.kernelBundleFiberEquivKer` to
`V` recovers its vector coordinate `q.1.1.2`. -/
@[simp, grind =]
theorem kernelBundleFiberEquivKer_apply_coe (HBar : B → (V →ₗ[K] W)) (b : B)
    (q : kernelBundleProj HBar ⁻¹' {b}) :
    (kernelBundleFiberEquivKer HBar b q : V) = q.1.1.2 := rfl

/-- Coercing the inverse image of `v ∈ LinearMap.ker (HBar b)` under
`PaperLib.LinearMap.kernelBundleFiberEquivKer` to `B × V` yields `(b, v)`. -/
@[simp, grind =]
theorem kernelBundleFiberEquivKer_symm_apply_coe (HBar : B → (V →ₗ[K] W)) (b : B)
    (v : _root_.LinearMap.ker (HBar b)) :
    ((kernelBundleFiberEquivKer HBar b).symm v : kernelBundleTotalSpace HBar).1 = (b, v.1) := rfl

/-- Applying `PaperLib.LinearMap.kernelBundleFiberEquivKer` to the zero section at `b ∈ B`
returns `0`. -/
@[simp]
theorem kernelBundleFiberEquivKer_zeroSection (HBar : B → (V →ₗ[K] W)) (b : B) :
    kernelBundleFiberEquivKer HBar b ⟨kernelBundleZeroSection HBar b, rfl⟩ = 0 := rfl

/-- Applying the inverse of `PaperLib.LinearMap.kernelBundleFiberEquivKer` to `0` returns the
zero section element in the fiber over `b`. -/
@[simp]
theorem kernelBundleFiberEquivKer_symm_zero (HBar : B → (V →ₗ[K] W)) (b : B) :
    (kernelBundleFiberEquivKer HBar b).symm 0 = ⟨kernelBundleZeroSection HBar b, rfl⟩ := rfl

/-- Canonical equivalence identifying `PaperLib.LinearMap.kernelBundleTotalSpace` with the
dependent sum `(b : B) × LinearMap.ker (HBar b)` of all kernel fibers. -/
@[expose]
def kernelBundleTotalSpaceEquivSigma (HBar : B → (V →ₗ[K] W)) :
    kernelBundleTotalSpace HBar ≃ (b : B) × _root_.LinearMap.ker (HBar b) where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  invFun s := ⟨(s.1, s.2.1), s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The first component of `PaperLib.LinearMap.kernelBundleTotalSpaceEquivSigma` at `p ∈ E(HBar)`
is its base coordinate `p.1.1`. -/
@[simp, grind =]
theorem fst_kernelBundleTotalSpaceEquivSigma_apply (HBar : B → (V →ₗ[K] W))
    (p : kernelBundleTotalSpace HBar) :
    (kernelBundleTotalSpaceEquivSigma HBar p).1 = p.1.1 := rfl

/-- Coercing the fiber component of `PaperLib.LinearMap.kernelBundleTotalSpaceEquivSigma` at
`p ∈ E(HBar)` to `V` recovers its vector coordinate `p.1.2`. -/
@[simp, grind =]
theorem coe_snd_kernelBundleTotalSpaceEquivSigma_apply (HBar : B → (V →ₗ[K] W))
    (p : kernelBundleTotalSpace HBar) :
    ((kernelBundleTotalSpaceEquivSigma HBar p).2 : V) = p.1.2 := rfl

/-- Coercing the inverse of `PaperLib.LinearMap.kernelBundleTotalSpaceEquivSigma` at a dependent
pair `s` to `B × V` yields `(s.1, s.2)`. -/
@[simp, grind =]
theorem coe_kernelBundleTotalSpaceEquivSigma_symm_apply (HBar : B → (V →ₗ[K] W))
    (s : (b : B) × _root_.LinearMap.ker (HBar b)) :
    ((kernelBundleTotalSpaceEquivSigma HBar).symm s : B × V) = (s.1, s.2.1) := rfl

/-- Applying `PaperLib.LinearMap.kernelBundleTotalSpaceEquivSigma` to the zero section at `b`
yields `⟨b, 0⟩`. -/
@[simp]
theorem kernelBundleTotalSpaceEquivSigma_zeroSection (HBar : B → (V →ₗ[K] W)) (b : B) :
    kernelBundleTotalSpaceEquivSigma HBar (kernelBundleZeroSection HBar b) = ⟨b, 0⟩ := rfl

/-- Applying the inverse of `PaperLib.LinearMap.kernelBundleTotalSpaceEquivSigma` to `⟨b, 0⟩`
yields the zero section at `b`. -/
@[simp]
theorem kernelBundleTotalSpaceEquivSigma_symm_zero (HBar : B → (V →ₗ[K] W)) (b : B) :
    (kernelBundleTotalSpaceEquivSigma HBar).symm ⟨b, 0⟩ = kernelBundleZeroSection HBar b := rfl

/-- The `Nat.card` of the fiber of `PaperLib.LinearMap.kernelBundleProj` over `b ∈ B` equals the
`Nat.card` of `LinearMap.ker (HBar b)`. -/
theorem natCard_preimage_kernelBundleProj (HBar : B → (V →ₗ[K] W)) (b : B) :
    Nat.card (kernelBundleProj HBar ⁻¹' {b}) = Nat.card (_root_.LinearMap.ker (HBar b)) :=
  Nat.card_congr (kernelBundleFiberEquivKer HBar b)

end Semiring

section Ring

variable {K B V W : Type*} [Ring K] [AddCommGroup V] [AddCommMonoid W] [Module K V] [Module K W]

/-- Over a ring `K` with an additive commutative group domain `V`,
`PaperLib.LinearMap.kernelBundleTotalSpace` is closed under negation in the vector coordinate. -/
theorem neg_mem_kernelBundleTotalSpace {HBar : B → (V →ₗ[K] W)} {b : B} {v : V}
    (hv : (b, v) ∈ kernelBundleTotalSpace HBar) :
    (b, -v) ∈ kernelBundleTotalSpace HBar := by
  rw [mem_kernelBundleTotalSpace_iff] at hv ⊢
  rw [← neg_one_smul K v, map_smul, hv, smul_zero]

/-- Over a ring `K` with an additive commutative group domain `V`, `(b, -v)` belongs to
`PaperLib.LinearMap.kernelBundleTotalSpace` if and only if `(b, v)` does. -/
theorem neg_mem_kernelBundleTotalSpace_iff (HBar : B → (V →ₗ[K] W)) (b : B) (v : V) :
    (b, -v) ∈ kernelBundleTotalSpace HBar ↔ (b, v) ∈ kernelBundleTotalSpace HBar :=
  ⟨fun hv ↦ neg_neg v ▸ neg_mem_kernelBundleTotalSpace hv, neg_mem_kernelBundleTotalSpace⟩

end Ring

section DivisionRing

variable {K B V W : Type*} [DivisionRing K] [AddCommGroup V] [AddCommMonoid W]
  [Module K V] [Module K W]

/-- Over a division ring `K`, if `Module.finrank K (LinearMap.ker (HBar b)) = 1`, then there
exists a nonzero vector `v ∈ V` such that `(b, v) ∈ E(HBar)` and every element in the fiber over
`b` has underlying pair `(b, c • v)` for some scalar `c ∈ K`. -/
theorem exists_ne_zero_fiber_of_finrank_ker_eq_one {HBar : B → (V →ₗ[K] W)} {b : B}
    (hfin : Module.finrank K (_root_.LinearMap.ker (HBar b)) = 1) :
    ∃ v : V, v ≠ 0 ∧ (b, v) ∈ kernelBundleTotalSpace HBar ∧
      ∀ q : kernelBundleProj HBar ⁻¹' {b},
        ∃ c : K, (q : kernelBundleTotalSpace HBar).1 = (b, c • v) := by
  obtain ⟨u, hu0, huspan⟩ := finrank_eq_one_iff'.mp hfin
  refine ⟨u.1, fun hv0 ↦ hu0 (Subtype.ext hv0), u.2, fun q ↦ ?_⟩
  obtain ⟨c, hc⟩ := huspan (kernelBundleFiberEquivKer HBar b q)
  refine ⟨c, Prod.ext q.2 ?_⟩
  simpa only [Submodule.coe_smul, kernelBundleFiberEquivKer_apply_coe] using
    congrArg (Subtype.val : _root_.LinearMap.ker (HBar b) → V) hc.symm

end DivisionRing

section FiniteDivisionRing

variable {K B V W : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [AddCommMonoid W]
  [Module K V] [Module K W]

/-- Over a finite division ring `K`, whenever `LinearMap.ker (HBar b)` is finitely generated over
`K`, the cardinality of the fiber of `PaperLib.LinearMap.kernelBundleProj` over `b` equals
`Nat.card K ^ Module.finrank K (LinearMap.ker (HBar b))`. -/
theorem natCard_preimage_kernelBundleProj_eq_pow_finrank (HBar : B → (V →ₗ[K] W)) (b : B)
    [Module.Finite K (_root_.LinearMap.ker (HBar b))] :
    Nat.card (kernelBundleProj HBar ⁻¹' {b}) =
      Nat.card K ^ Module.finrank K (_root_.LinearMap.ker (HBar b)) := by
  let _ : Fintype K := Fintype.ofFinite K
  have _ : Finite (_root_.LinearMap.ker (HBar b)) := Module.finite_of_finite K
  let _ : Fintype (_root_.LinearMap.ker (HBar b)) := Fintype.ofFinite _
  rw [natCard_preimage_kernelBundleProj, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := K)]
  exact Module.card_eq_pow_finrank

end FiniteDivisionRing

section RotatingLine

/-- Concrete `ℝ`-indexed family of `ℝ`-linear endomorphisms of `ℝ × ℝ` sending
`(x, y) ↦ (x - t * y, 0)`, whose kernel at parameter `t` is the rotating line `ℝ · (t, 1)`. -/
noncomputable def rotatingLineFamily (t : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (_root_.LinearMap.inl ℝ ℝ ℝ).comp
    (_root_.LinearMap.fst ℝ ℝ ℝ - t • _root_.LinearMap.snd ℝ ℝ ℝ)

/-- Evaluating `PaperLib.LinearMap.rotatingLineFamily` at `t ∈ ℝ` and `(x, y) ∈ ℝ × ℝ` yields
`(x - t * y, 0)`. -/
@[simp, grind =]
theorem rotatingLineFamily_apply (t : ℝ) (p : ℝ × ℝ) :
    rotatingLineFamily t p = (p.1 - t * p.2, 0) := by
  simp [rotatingLineFamily]

/-- Membership characterization for the kernel of `PaperLib.LinearMap.rotatingLineFamily t`. -/
theorem mem_ker_rotatingLineFamily_iff (t : ℝ) (p : ℝ × ℝ) :
    p ∈ _root_.LinearMap.ker (rotatingLineFamily t) ↔ p.1 = t * p.2 := by
  simp [_root_.LinearMap.mem_ker, sub_eq_zero]

/-- For every parameter `t ∈ ℝ`, the nonzero generator `(t, 1)` lies in the fiber over `t` of
`PaperLib.LinearMap.kernelBundleTotalSpace` for `PaperLib.LinearMap.rotatingLineFamily`. -/
theorem mem_kernelBundleTotalSpace_rotatingLineFamily (t : ℝ) :
    (t, (t, (1 : ℝ))) ∈ kernelBundleTotalSpace rotatingLineFamily := by simp

/-- For every parameter `t ∈ ℝ`, the perturbed vector `(t + 1, 1)` does not belong to the fiber
over `t` of `PaperLib.LinearMap.kernelBundleTotalSpace` for
`PaperLib.LinearMap.rotatingLineFamily`. -/
theorem notMem_kernelBundleTotalSpace_rotatingLineFamily_add_one (t : ℝ) :
    (t, (t + 1, (1 : ℝ))) ∉ kernelBundleTotalSpace rotatingLineFamily := by simp

/-- At every parameter `t ∈ ℝ`, the kernel of `PaperLib.LinearMap.rotatingLineFamily` is
one-dimensional over `ℝ`. -/
theorem finrank_ker_rotatingLineFamily (t : ℝ) :
    Module.finrank ℝ (_root_.LinearMap.ker (rotatingLineFamily t)) = 1 := by
  let φ : ℝ →ₗ[ℝ] ℝ × ℝ := (t • _root_.LinearMap.id).prod _root_.LinearMap.id
  let e : ℝ ≃ₗ[ℝ] _root_.LinearMap.ker (rotatingLineFamily t) :=
    LinearEquiv.ofBijective
      (φ.codRestrict (_root_.LinearMap.ker (rotatingLineFamily t)) fun y ↦ by
        rw [mem_ker_rotatingLineFamily_iff]
        simp [φ])
      ⟨fun y₁ y₂ hy ↦ by
        have h := congrArg (fun u : _root_.LinearMap.ker (rotatingLineFamily t) ↦ u.1.2) hy
        simpa [φ] using h,
       fun ⟨⟨x, y⟩, hxy⟩ ↦ ⟨y, Subtype.ext <| Prod.ext
        ((mem_ker_rotatingLineFamily_iff t (x, y)).mp hxy).symm rfl⟩⟩
  rw [← e.finrank_eq, Module.finrank_self]

/-- Distinct parameters `t₁ ≠ t₂` in `ℝ` cut out distinct kernel lines for
`PaperLib.LinearMap.rotatingLineFamily`. -/
theorem ker_rotatingLineFamily_ne_of_ne {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) :
    _root_.LinearMap.ker (rotatingLineFamily t₁) ≠
      _root_.LinearMap.ker (rotatingLineFamily t₂) := by
  intro hker
  have hmem : (t₁, (1 : ℝ)) ∈ _root_.LinearMap.ker (rotatingLineFamily t₁) := by simp
  rw [hker, mem_ker_rotatingLineFamily_iff, mul_one] at hmem
  exact hne hmem

end RotatingLine

end LinearMap

end PaperLib

section Examples

open PaperLib

example (t : ℝ) :
    (t, (t, (1 : ℝ))) ∈ LinearMap.kernelBundleTotalSpace LinearMap.rotatingLineFamily :=
  LinearMap.mem_kernelBundleTotalSpace_rotatingLineFamily t

example (t : ℝ) :
    LinearMap.kernelBundleProj LinearMap.rotatingLineFamily
      (LinearMap.kernelBundleZeroSection LinearMap.rotatingLineFamily t) = t :=
  LinearMap.kernelBundleProj_kernelBundleZeroSection LinearMap.rotatingLineFamily t

end Examples
