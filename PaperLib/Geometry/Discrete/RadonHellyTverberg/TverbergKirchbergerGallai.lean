/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Normed.Module.FiniteDimension
import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import PaperLib.Geometry.Convex.Tverberg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tverberg, Kirchberger, and Sylvester–Gallai Theorems

This module develops three foundational theorems of combinatorial convex and discrete affine
geometry in finite-dimensional real vector spaces and real inner product affine spaces under
standard Lean axioms:

- **Tverberg's partition theorem**
  (`PaperLib.Geometry.AffineHellyTverberg.tverberg_multisplit_convexHull`,
  `PaperLib.Geometry.AffineHellyTverberg.tverberg_multisplit_convexHull_euclidean`,
  `PaperLib.Geometry.AffineHellyTverberg.tverberg_multisplit_finset`), direct recovery of Radon's
  `(d + 2)`-point partition theorem at `r = 2`
  (`PaperLib.Geometry.AffineHellyTverberg.tverberg_two_recovers_radon`), and simplex-multiplicity
  sharpness at `(r - 1) * (d + 1)` points
  (`PaperLib.Geometry.AffineHellyTverberg.tverberg_sharpness_simplex_multiplicity`);
- **Kirchberger's `(d + 2)`-point strict hyperplane separation theorem** for compact sets and
  finite point configurations
  (`PaperLib.Geometry.AffineHellyTverberg.kirchberger_strictHyperplaneSeparation`,
  `PaperLib.Geometry.AffineHellyTverberg.kirchberger_strictHyperplaneSeparation_finset`), together
  with the `PaperLib.Geometry.AffineHellyTverberg.StrictHyperplaneSeparated` API (symmetry,
  monotonicity, convex-hull disjointness, affine-equivalence invariance) and sharpness at `d + 2`
  points (`PaperLib.Geometry.AffineHellyTverberg.kirchberger_sharpness_dim_add_two`);
- **The Sylvester–Gallai ordinary-line theorem** via **Kelly's extremal point-line distance proof**
  in any real inner product affine space without finite-dimensionality
  (`PaperLib.Geometry.AffineHellyTverberg.sylvesterGallai_exists_ordinaryLine`,
  `PaperLib.Geometry.AffineHellyTverberg.sylvesterGallai_exists_ordinaryLine_euclidean`), together
  with the `PaperLib.Geometry.AffineHellyTverberg.IsOrdinaryLine` API and the **non-embeddability
  of the Fano plane** into any real inner product affine space
  (`PaperLib.Geometry.AffineHellyTverberg.not_exists_fano_configuration_euclidean`).

## Main definitions

* `PaperLib.Geometry.AffineHellyTverberg.StrictHyperplaneSeparated`: strict separation of two
  subsets of a real normed space by a continuous linear functional.
* `PaperLib.Geometry.AffineHellyTverberg.IsOrdinaryLine`: predicate asserting that two distinct
  points of a finite subset `S` of a real affine space span an affine line containing no other
  point of `S`.

## Main results

* `PaperLib.Geometry.AffineHellyTverberg.tverberg_multisplit_convexHull`,
  `PaperLib.Geometry.AffineHellyTverberg.tverberg_multisplit_convexHull_euclidean`,
  `PaperLib.Geometry.AffineHellyTverberg.tverberg_multisplit_finset`,
  `PaperLib.Geometry.AffineHellyTverberg.tverberg_two_recovers_radon`,
  `PaperLib.Geometry.AffineHellyTverberg.tverberg_sharpness_simplex_multiplicity`: Tverberg's
  partition theorem, recovery of Radon's theorem, and simplex-multiplicity sharpness.
* `PaperLib.Geometry.AffineHellyTverberg.kirchberger_strictHyperplaneSeparation`,
  `PaperLib.Geometry.AffineHellyTverberg.kirchberger_strictHyperplaneSeparation_finset`,
  `PaperLib.Geometry.AffineHellyTverberg.kirchberger_sharpness_dim_add_two`: Kirchberger's
  `(d + 2)`-point strict hyperplane separation theorem and sharpness.
* `PaperLib.Geometry.AffineHellyTverberg.sylvesterGallai_exists_ordinaryLine`,
  `PaperLib.Geometry.AffineHellyTverberg.sylvesterGallai_exists_ordinaryLine_euclidean`,
  `PaperLib.Geometry.AffineHellyTverberg.not_exists_fano_configuration_euclidean`: the
  Sylvester–Gallai theorem via Kelly's proof and non-embeddability of the Fano plane.

## References

* [J. Matoušek, *Lectures on Discrete Geometry*][matousek2002] (2002), Graduate Texts in Mathematics
  212, Springer, New York, Chapters 1, 3, and 8, doi:10.1007/978-1-4613-0039-7,
  ISBN 978-0-387-95373-1.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, and G. M. Ziegler, *Oriented Matroids*,
  2nd ed., Encyclopedia of Mathematics and its Applications 46, Cambridge University Press (1999),
  doi:10.1017/CBO9780511586507.
* H. Tverberg, *A generalization of Radon's theorem*, J. London Math. Soc. **41** (1966), 123–128,
  doi:10.1112/jlms/s1-41.1.123.
* K. S. Sarkaria, *Tverberg's theorem via number fields*, Israel J. Math. **79** (1992), 317–320,
  doi:10.1007/BF02808223.
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. **40** (1982), 141–152,
  doi:10.1016/0012-365X(82)90115-7.
* P. Kirchberger, *Über Tchebychefsche Annäherungsmethoden*, Math. Ann. **57** (1903), 509–540.
* J. J. Sylvester, *Mathematical question 11851*, Educational Times **59** (1893), 98.
* T. Gallai, *Solution to problem 4065*, Amer. Math. Monthly **51** (1944), 169–171.
* H. S. M. Coxeter, *A problem of collinear points*, Amer. Math. Monthly **55** (1948), 26–28
  (reporting L. M. Kelly's Euclidean proof).

## Tags

discrete geometry, Tverberg theorem, Radon theorem, Kirchberger theorem, hyperplane separation,
Sylvester-Gallai theorem, ordinary line, Fano plane
-/

public section

namespace PaperLib.Geometry.AffineHellyTverberg

open Set Finset Function
open scoped Affine RealInnerProductSpace

/-! ### Section 1: Tverberg's Partition Theorem and Sharpness -/

section Tverberg

/-- **Tverberg's Partition Theorem** (proved via Sarkaria's tensor-trick reduction to Bárány's
colorful Carathéodory theorem): in a `d`-dimensional real vector space `E`, any finite family
`f : I → E` of at least `(r - 1) * (d + 1) + 1` points (`r ≥ 1`) admits a partition into `r`
pairwise disjoint nonempty subsets whose image convex hulls have a common point. -/
theorem tverberg_multisplit_convexHull {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {d r : ℕ} (hd : Module.finrank ℝ E = d)
    (hr : 1 ≤ r) (hcard : (r - 1) * (d + 1) + 1 ≤ Fintype.card I) (f : I → E) :
    ∃ P : Fin r → Set I, Pairwise (Disjoint on P) ∧ (∀ k, (P k).Nonempty) ∧
      (⋃ k, P k) = Set.univ ∧ (⋂ k, convexHull ℝ (f '' P k)).Nonempty :=
  Convex.tverberg_partition hr (hd ▸ hcard) f

/-- **Tverberg's Partition Theorem in `EuclideanSpace ℝ (Fin d)`**. -/
theorem tverberg_multisplit_convexHull_euclidean {I : Type*} [Fintype I] {d r : ℕ}
    (hr : 1 ≤ r) (hcard : (r - 1) * (d + 1) + 1 ≤ Fintype.card I)
    (f : I → EuclideanSpace ℝ (Fin d)) :
    ∃ P : Fin r → Set I, Pairwise (Disjoint on P) ∧ (∀ k, (P k).Nonempty) ∧
      (⋃ k, P k) = Set.univ ∧ (⋂ k, convexHull ℝ (f '' P k)).Nonempty :=
  tverberg_multisplit_convexHull (finrank_euclideanSpace_fin (𝕜 := ℝ)) hr hcard f

/-- **Tverberg's Partition Theorem (`Finset` Partition Form)**: any finite subset `S` of a
`d`-dimensional real vector space with `(r - 1) * (d + 1) + 1 ≤ S.card` can be partitioned into
`r` pairwise disjoint nonempty `Finset`s whose convex hulls share a common point. -/
theorem tverberg_multisplit_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {d r : ℕ} (hd : Module.finrank ℝ E = d) (hr : 1 ≤ r)
    (S : Finset E) (hcard : (r - 1) * (d + 1) + 1 ≤ S.card) :
    ∃ P : Fin r → Finset E, Pairwise (Disjoint on P) ∧ (∀ k, (P k).Nonempty) ∧
      Finset.univ.biUnion P = S ∧ (⋂ k, convexHull ℝ (P k : Set E)).Nonempty := by
  classical
  have hcard' : (r - 1) * (d + 1) + 1 ≤ Fintype.card S := by simpa using hcard
  obtain ⟨Q, hdisj, hne, huniv, p, hp⟩ :=
    tverberg_multisplit_convexHull hd hr hcard' (fun x : S ↦ (x : E))
  let P : Fin r → Finset E := fun k ↦ (Finset.univ.filter (fun x : S ↦ x ∈ Q k)).image Subtype.val
  have hcoeP : ∀ k : Fin r, (P k : Set E) = Subtype.val '' Q k := fun k ↦ by
    ext y
    simp only [P, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨P, ?_, ?_, ?_, p, ?_⟩
  · intro k₁ k₂ hne'
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    have hy₁' : y ∈ Subtype.val '' Q k₁ := hcoeP k₁ ▸ Finset.mem_coe.mpr hy₁
    have hy₂' : y ∈ Subtype.val '' Q k₂ := hcoeP k₂ ▸ Finset.mem_coe.mpr hy₂
    rcases hy₁' with ⟨x₁, hx₁, rfl⟩
    rcases hy₂' with ⟨x₂, hx₂, heq⟩
    have hx : x₁ = x₂ := Subtype.ext heq.symm
    exact Set.disjoint_left.mp (hdisj hne') hx₁ (hx ▸ hx₂)
  · intro k
    obtain ⟨x, hx⟩ := hne k
    exact ⟨x.1, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩⟩
  · ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨_, x, -, rfl⟩; exact x.2
    · intro hyS
      have hmem : (⟨y, hyS⟩ : S) ∈ ⋃ k, Q k := by rw [huniv]; trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
      exact ⟨k, ⟨y, hyS⟩, hk, rfl⟩
  · refine Set.mem_iInter.mpr fun k ↦ ?_
    rw [hcoeP k]
    exact Set.mem_iInter.mp hp k

/-- **Recovery of Radon's Partition Theorem from Tverberg's Theorem at `r = 2`**: any finite family
of at least `d + 2` points in a `d`-dimensional real vector space admits a disjoint nonempty
bipartition whose image convex hulls intersect. -/
theorem tverberg_two_recovers_radon {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hcard : d + 2 ≤ Fintype.card I) (f : I → E) :
    ∃ A B : Set I, Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧
      (convexHull ℝ (f '' A) ∩ convexHull ℝ (f '' B)).Nonempty := by
  have hcard' : (2 - 1) * (d + 1) + 1 ≤ Fintype.card I := by omega
  obtain ⟨P, hdisj, hne, huniv, p, hp⟩ := tverberg_multisplit_convexHull hd (by norm_num) hcard' f
  refine ⟨P 0, P 1, hdisj (by decide), hne 0, hne 1, ?_, p,
    Set.mem_iInter.mp hp 0, Set.mem_iInter.mp hp 1⟩
  ext i
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  have hi : i ∈ ⋃ k, P k := by rw [huniv]; trivial
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hi
  fin_cases k
  · exact Or.inl hk
  · exact Or.inr hk

/-- **Sharpness of Tverberg's Theorem**: for every `d ≥ 0` and `r ≥ 2`, there exists a family of
`(r - 1) * (d + 1)` points in `EuclideanSpace ℝ (Fin d)` admitting no `r` pairwise disjoint subsets
whose image convex hulls have a common point. -/
theorem tverberg_sharpness_simplex_multiplicity (d : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ∃ f : Fin ((r - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d),
      ∀ P : Fin r → Set (Fin ((r - 1) * (d + 1))),
        Pairwise (Disjoint on P) → ⋂ k, convexHull ℝ (f '' P k) = ∅ :=
  Convex.exists_not_tverberg_partition d hr

/-- Concrete positive witness for Tverberg's theorem at `d = 1, r = 3`: the `5` points
`0, 1, 2, 3, 4` in `ℝ` partition into `{0, 4}`, `{1, 3}`, and `{2}`, whose convex hulls all
contain `2`. -/
private theorem exists_tverberg_witness_one_dim :
    ∃ (f : Fin 5 → ℝ) (P : Fin 3 → Set (Fin 5)),
      Pairwise (Disjoint on P) ∧ (∀ k, (P k).Nonempty) ∧ (⋃ k, P k) = Set.univ ∧
        (2 : ℝ) ∈ ⋂ k, convexHull ℝ (f '' P k) := by
  let f : Fin 5 → ℝ := fun i ↦ (i.1 : ℝ)
  let P : Fin 3 → Set (Fin 5) := fun k ↦
    match k with
    | ⟨0, _⟩ => {0, 4}
    | ⟨1, _⟩ => {1, 3}
    | ⟨2, _⟩ => {2}
  refine ⟨f, P, ?_, ?_, ?_, Set.mem_iInter.mpr ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (rw [Function.onFun, Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp [P] at hx hy)
  · intro k
    fin_cases k
    · exact ⟨0, by simp [P]⟩
    · exact ⟨1, by simp [P]⟩
    · exact ⟨2, by simp [P]⟩
  · ext i
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases i
    · exact ⟨0, by simp [P]⟩
    · exact ⟨1, by simp [P]⟩
    · exact ⟨2, by simp [P]⟩
    · exact ⟨1, by simp [P]⟩
    · exact ⟨0, by simp [P]⟩
  · intro k
    fin_cases k
    · have h0 : (0 : ℝ) ∈ f '' P 0 := ⟨0, by simp [P], by simp [f]⟩
      have h4 : (4 : ℝ) ∈ f '' P 0 := ⟨4, by simp [P], by simp [f]⟩
      have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ) = (2 : ℝ) := by norm_num
      rw [← hmid]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ h0) (subset_convexHull ℝ _ h4)
        (by norm_num) (by norm_num) (by norm_num)
    · have h1 : (1 : ℝ) ∈ f '' P 1 := ⟨1, by simp [P], by simp [f]⟩
      have h3 : (3 : ℝ) ∈ f '' P 1 := ⟨3, by simp [P], by simp [f]⟩
      have hmid : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = (2 : ℝ) := by norm_num
      rw [← hmid]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ h3)
        (by norm_num) (by norm_num) (by norm_num)
    · exact subset_convexHull ℝ _ ⟨2, by simp [P], by simp [f]⟩

end Tverberg

/-! ### Section 2: Kirchberger's `(d + 2)`-Point Strict Hyperplane Separation Theorem -/

section Kirchberger

/-- Two subsets `A, B` of a real normed space `E` are strictly hyperplane-separated if there exist
a continuous linear functional `f : E →L[ℝ] ℝ` and a threshold `c : ℝ` such that `f a < c < f b`
for all `a ∈ A` and `b ∈ B`. -/
def StrictHyperplaneSeparated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Set E) : Prop :=
  ∃ (f : E →L[ℝ] ℝ) (c : ℝ), (∀ a ∈ A, f a < c) ∧ (∀ b ∈ B, c < f b)

/-- Definitional equality for `StrictHyperplaneSeparated`. -/
theorem strictHyperplaneSeparated_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Set E) :
    StrictHyperplaneSeparated A B =
      ∃ (f : E →L[ℝ] ℝ) (c : ℝ), (∀ a ∈ A, f a < c) ∧ (∀ b ∈ B, c < f b) := by
  rfl

/-- Equivalence characterization of `StrictHyperplaneSeparated`. -/
@[grind =]
theorem strictHyperplaneSeparated_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} :
    StrictHyperplaneSeparated A B ↔
      ∃ (f : E →L[ℝ] ℝ) (c : ℝ), (∀ a ∈ A, f a < c) ∧ (∀ b ∈ B, c < f b) :=
  Iff.rfl

/-- Strict hyperplane separation is symmetric. -/
theorem StrictHyperplaneSeparated.symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (h : StrictHyperplaneSeparated A B) : StrictHyperplaneSeparated B A := by
  rcases h with ⟨f, c, hA, hB⟩
  exact ⟨-f, -c,
    fun b hb ↦ by simp only [neg_apply, neg_lt_neg_iff]; exact hB b hb,
    fun a ha ↦ by simp only [neg_apply, neg_lt_neg_iff]; exact hA a ha⟩

/-- Strict hyperplane separation is antitone in both set arguments. -/
theorem StrictHyperplaneSeparated.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A A' B B' : Set E} (hA' : A' ⊆ A) (hB' : B' ⊆ B) (h : StrictHyperplaneSeparated A B) :
    StrictHyperplaneSeparated A' B' := by
  rcases h with ⟨f, c, hA, hB⟩
  exact ⟨f, c, fun a ha ↦ hA a (hA' ha), fun b hb ↦ hB b (hB' hb)⟩

/-- Strictly hyperplane-separated sets have disjoint convex hulls. -/
theorem StrictHyperplaneSeparated.disjoint_convexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : Set E} (h : StrictHyperplaneSeparated A B) :
    Disjoint (convexHull ℝ A) (convexHull ℝ B) := by
  rcases h with ⟨f, c, hA, hB⟩
  rw [Set.disjoint_left]
  intro x hxA hxB
  have hlt : f x < c :=
    convexHull_min (fun a ha ↦ hA a ha) ((convex_Iio c).linear_preimage f.toLinearMap) hxA
  have hgt : c < f x :=
    convexHull_min (fun b hb ↦ hB b hb) ((convex_Ioi c).linear_preimage f.toLinearMap) hxB
  linarith

/-- Strictly hyperplane-separated sets are disjoint. -/
theorem StrictHyperplaneSeparated.disjoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (h : StrictHyperplaneSeparated A B) : Disjoint A B :=
  h.disjoint_convexHull.mono (subset_convexHull ℝ A) (subset_convexHull ℝ B)

/-- Pull back strict hyperplane separation along an affine equivalence between finite-dimensional
real normed spaces. -/
private lemma StrictHyperplaneSeparated.of_image_affineEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ᵃ[ℝ] F) {A B : Set E}
    (h : StrictHyperplaneSeparated (e '' A) (e '' B)) : StrictHyperplaneSeparated A B := by
  rcases h with ⟨f, c, hA, hB⟩
  let L : E →L[ℝ] F :=
    ⟨e.linear.toLinearMap, LinearMap.continuous_of_finiteDimensional e.linear.toLinearMap⟩
  have hmap : ∀ x : E, f (e x) = f (L x) + f (e 0) := fun x ↦ by
    have he : e x = e.linear x + e 0 := by
      simpa [vsub_eq_sub, vadd_eq_add] using e.map_vadd (0 : E) x
    rw [he, map_add]
    rfl
  refine ⟨f.comp L, c - f (e 0), fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hfa := hA (e a) (Set.mem_image_of_mem e ha)
    rw [hmap a] at hfa
    change f (L a) < c - f (e 0)
    linarith
  · have hfb := hB (e b) (Set.mem_image_of_mem e hb)
    rw [hmap b] at hfb
    change c - f (e 0) < f (L b)
    linarith

/-- Affine-equivalence invariance of strict hyperplane separation between finite-dimensional real
normed spaces. -/
theorem strictHyperplaneSeparated_image_affineEquiv_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (e : E ≃ᵃ[ℝ] F) (A B : Set E) :
    StrictHyperplaneSeparated (e '' A) (e '' B) ↔ StrictHyperplaneSeparated A B := by
  refine ⟨StrictHyperplaneSeparated.of_image_affineEquiv e, fun h ↦ ?_⟩
  refine StrictHyperplaneSeparated.of_image_affineEquiv e.symm ?_
  simpa only [Set.image_image, AffineEquiv.symm_apply_apply, Set.image_id'] using h

/-- **Kirchberger's `(d + 2)`-Point Strict Hyperplane Separation Theorem**: two compact subsets
`A, B` of a `d`-dimensional real normed space `E` are strictly hyperplane-separated if and only if
for every finite subset `T ⊆ A ∪ B` of cardinality at most `d + 2`, the intersections `T ∩ A` and
`T ∩ B` are strictly hyperplane-separated. -/
theorem kirchberger_strictHyperplaneSeparation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d)
    {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) :
    StrictHyperplaneSeparated A B ↔
      ∀ T : Finset E, (T : Set E) ⊆ A ∪ B → T.card ≤ d + 2 →
        StrictHyperplaneSeparated ((T : Set E) ∩ A) ((T : Set E) ∩ B) := by
  simpa only [StrictHyperplaneSeparated, hd] using Convex.kirchberger_strict_separation hA hB

/-- **Kirchberger's Theorem (`Finset` Form)**: two finite subsets `A, B` of a `d`-dimensional real
normed space `E` are strictly hyperplane-separated if and only if every `T ⊆ A ∪ B` of cardinality
at most `d + 2` has `T ∩ A` and `T ∩ B` strictly hyperplane-separated. -/
theorem kirchberger_strictHyperplaneSeparation_finset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {d : ℕ}
    (hd : Module.finrank ℝ E = d) (A B : Finset E) :
    StrictHyperplaneSeparated (A : Set E) (B : Set E) ↔
      ∀ T : Finset E, T ⊆ A ∪ B → T.card ≤ d + 2 →
        StrictHyperplaneSeparated ((T ∩ A : Finset E) : Set E) ((T ∩ B : Finset E) : Set E) := by
  rw [kirchberger_strictHyperplaneSeparation hd A.finite_toSet.isCompact B.finite_toSet.isCompact]
  simp only [← Finset.coe_union, Finset.coe_subset, Finset.coe_inter]

/-- **Sharpness of Kirchberger's `d + 2` Bound**: for every `d ≥ 1`, there exist disjoint finite
sets `A, B ⊆ ℝ^d` with `A.card + B.card = d + 2` that are not strictly hyperplane-separated, while
every subset `T ⊆ A ∪ B` of size at most `d + 1` has `T ∩ A` and `T ∩ B` strictly
hyperplane-separated. -/
theorem kirchberger_sharpness_dim_add_two {d : ℕ} (hd : 1 ≤ d) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin d)),
      Disjoint A B ∧ A.card + B.card = d + 2 ∧
        ¬ StrictHyperplaneSeparated (A : Set (EuclideanSpace ℝ (Fin d)))
            (B : Set (EuclideanSpace ℝ (Fin d))) ∧
        ∀ T : Finset (EuclideanSpace ℝ (Fin d)), T ⊆ A ∪ B → T.card ≤ d + 1 →
          StrictHyperplaneSeparated ((T : Set (EuclideanSpace ℝ (Fin d))) ∩ (A : Set _))
            ((T : Set (EuclideanSpace ℝ (Fin d))) ∩ (B : Set _)) := by
  classical
  obtain ⟨A, B, hdisj, hcard, hnot_disj, hsep⟩ := Convex.exists_kirchberger_sharpness hd
  refine ⟨A, B, hdisj, hcard, fun h ↦ hnot_disj h.disjoint_convexHull, ?_⟩
  intro T hT hTcard
  let A₀ : Finset (EuclideanSpace ℝ (Fin d)) := T ∩ A
  let B₀ : Finset (EuclideanSpace ℝ (Fin d)) := T ∩ B
  have hdisj₀ : Disjoint A₀ B₀ :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion : A₀ ∪ B₀ = T := by
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr hT
  have hcard₀ : A₀.card + B₀.card ≤ d + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj₀, hunion]
    exact hTcard
  obtain ⟨f, c, hA₀, hB₀⟩ :=
    hsep A₀ Finset.inter_subset_right B₀ Finset.inter_subset_right hcard₀
  refine ⟨f, c, fun a ha ↦ hA₀ a ?_, fun b hb ↦ hB₀ b ?_⟩
  · exact Finset.mem_inter.mpr ⟨Finset.mem_coe.mp ha.1, Finset.mem_coe.mp ha.2⟩
  · exact Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hb.1, Finset.mem_coe.mp hb.2⟩

/-- Non-degenerate positive and negative witnesses for `StrictHyperplaneSeparated` in `ℝ²`:
`{0}` and `{e₀}` are strictly hyperplane-separated, whereas the opposite vertex pairs
`{0, e₀ + e₁}` and `{e₀, e₁}` of the unit square are not. -/
private theorem exists_strictHyperplaneSeparated_and_not_witness :
    (∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
      A.Nonempty ∧ B.Nonempty ∧ StrictHyperplaneSeparated A B) ∧
    (∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ ¬ StrictHyperplaneSeparated A B) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  constructor
  · refine ⟨{0}, {e0}, Set.singleton_nonempty _, Set.singleton_nonempty _, ?_⟩
    refine ⟨EuclideanSpace.proj (0 : Fin 2), 1 / 2, ?_, ?_⟩
    · rintro _ rfl; simp
    · rintro _ rfl; simp [e0]; norm_num
  · refine ⟨{0, e0 + e1}, {e0, e1}, ⟨0, by simp⟩, ⟨e0, by simp⟩, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hx hy
      rcases hx with rfl | rfl <;> rcases hy with hy | hy
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy
        simp [e0] at h0
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hy
        simp [e1] at h1
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hy
        simp [e0, e1] at h1
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy
        simp [e0, e1] at h0
    · intro hsep
      have hdisj := hsep.disjoint_convexHull
      let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1
      have hmA : m ∈ convexHull ℝ ({0, e0 + e1} : Set (EuclideanSpace ℝ (Fin 2))) := by
        have hm : m = (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • (e0 + e1) := by
          simp [m, smul_add]
        rw [hm]
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
      have hmB : m ∈ convexHull ℝ ({e0, e1} : Set (EuclideanSpace ℝ (Fin 2))) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
      exact Set.disjoint_left.mp hdisj hmA hmB

end Kirchberger

/-! ### Section 3: Sylvester–Gallai via Kelly's Proof & Fano Plane Non-Embeddability -/

section SylvesterGallai

/-- A pair `(p, q)` spans an ordinary line of a finite point set `S` in a real affine space if
`p, q ∈ S` are distinct and no other point of `S` lies on `line[ℝ, p, q]`. -/
def IsOrdinaryLine {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (S : Finset P) (p q : P) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ∀ r ∈ S, r ∈ line[ℝ, p, q] → r = p ∨ r = q

/-- Definitional equality for `IsOrdinaryLine`. -/
theorem isOrdinaryLine_def {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (S : Finset P) (p q : P) :
    IsOrdinaryLine S p q =
      (p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ∀ r ∈ S, r ∈ line[ℝ, p, q] → r = p ∨ r = q) := by
  rfl

/-- Equivalence characterization of `IsOrdinaryLine`. -/
@[grind =]
theorem isOrdinaryLine_iff {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {S : Finset P} {p q : P} :
    IsOrdinaryLine S p q ↔
      p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ∀ r ∈ S, r ∈ line[ℝ, p, q] → r = p ∨ r = q :=
  Iff.rfl

/-- `IsOrdinaryLine` is symmetric in the two spanning points. -/
theorem IsOrdinaryLine.symm {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {S : Finset P} {p q : P} (h : IsOrdinaryLine S p q) : IsOrdinaryLine S q p := by
  rcases h with ⟨hp, hq, hne, hall⟩
  refine ⟨hq, hp, hne.symm, fun r hr hmem ↦ ?_⟩
  rw [AffineSubspace.affineSpan_pair_comm] at hmem
  exact (hall r hr hmem).symm

/-- Passing to a subset `S' ⊆ S` containing `p` and `q` preserves `IsOrdinaryLine`. -/
theorem IsOrdinaryLine.mono {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {S S' : Finset P} {p q : P} (hsub : S' ⊆ S) (hp : p ∈ S') (hq : q ∈ S')
    (h : IsOrdinaryLine S p q) : IsOrdinaryLine S' p q := by
  rcases h with ⟨_, _, hne, hall⟩
  exact ⟨hp, hq, hne, fun r hr hmem ↦ hall r (hsub hr) hmem⟩

/-- Affine-equivalence invariance of `IsOrdinaryLine`. -/
theorem isOrdinaryLine_image_affineEquiv_iff {V₁ P₁ V₂ P₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂] [DecidableEq P₂]
    (e : P₁ ≃ᵃ[ℝ] P₂) (S : Finset P₁) (p q : P₁) :
    IsOrdinaryLine (S.image e) (e p) (e q) ↔ IsOrdinaryLine S p q := by
  have hline : ∀ r : P₁, e r ∈ line[ℝ, e p, e q] ↔ r ∈ line[ℝ, p, q] := fun r ↦ by
    have h1 : e r ∈ line[ℝ, e p, e q] ↔ ∃ t : ℝ, t • (e q -ᵥ e p) = e r -ᵥ e p := by
      have := vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := e p) (p₂ := e q) (v := e r -ᵥ e p)
      simpa [vsub_vadd] using this
    have h2 : r ∈ line[ℝ, p, q] ↔ ∃ t : ℝ, t • (q -ᵥ p) = r -ᵥ p := by
      have := vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := p) (p₂ := q) (v := r -ᵥ p)
      simpa [vsub_vadd] using this
    rw [h1, h2]
    refine exists_congr fun t ↦ ?_
    have hv : ∀ a b : P₁, e a -ᵥ e b = e.linear (a -ᵥ b) := fun a b ↦
      (e.toAffineMap.linear_apply_vsub a b).symm
    rw [hv q p, hv r p, ← map_smul]
    exact e.linear.injective.eq_iff
  simp only [isOrdinaryLine_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨p', hp', hp'_eq⟩, ⟨q', hq', hq'_eq⟩, hne, hall⟩
    have hp'' : p' = p := e.injective hp'_eq
    have hq'' : q' = q := e.injective hq'_eq
    subst hp''; subst hq''
    refine ⟨hp', hq', fun heq ↦ hne (congrArg e heq), fun r hr hmem ↦ ?_⟩
    rcases hall (e r) ⟨r, hr, rfl⟩ ((hline r).mpr hmem) with h1 | h2
    · exact Or.inl (e.injective h1)
    · exact Or.inr (e.injective h2)
  · rintro ⟨hp, hq, hne, hall⟩
    refine ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, fun heq ↦ hne (e.injective heq), ?_⟩
    rintro _ ⟨r, hr, rfl⟩ hmem
    rcases hall r hr ((hline r).mp hmem) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The orthogonal foot of `x` on `line[ℝ, a, b]` in a real inner product affine space. -/
private noncomputable def lineFoot {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (x a b : P) : P :=
  AffineMap.lineMap a b (⟪x -ᵥ a, b -ᵥ a⟫ / ‖b -ᵥ a‖ ^ 2)

/-- The foot `lineFoot x a b` always lies on `line[ℝ, a, b]`. -/
private lemma lineFoot_mem_line {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (x a b : P) :
    lineFoot x a b ∈ line[ℝ, a, b] :=
  AffineMap.lineMap_mem_affineSpan_pair _ a b

/-- The residual vector `x -ᵥ lineFoot x a b` is orthogonal to `b -ᵥ a` whenever `a ≠ b`. -/
private lemma inner_vsub_lineFoot_eq_zero {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {x a b : P} (hab : a ≠ b) :
    ⟪x -ᵥ lineFoot x a b, b -ᵥ a⟫ = 0 := by
  have hba_ne : b -ᵥ a ≠ 0 := vsub_ne_zero.mpr hab.symm
  have hnorm_ne : ‖b -ᵥ a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hba_ne)
  have hvsub : x -ᵥ lineFoot x a b =
      (x -ᵥ a) - (⟪x -ᵥ a, b -ᵥ a⟫ / ‖b -ᵥ a‖ ^ 2) • (b -ᵥ a) := by
    dsimp only [lineFoot, AffineMap.lineMap_apply]
    rw [vsub_vadd_eq_vsub_sub]
  rw [hvsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hnorm_ne, sub_self]

/-- Characterization of points on `line[ℝ, a, b]` as scalar displacements from `lineFoot x a b`. -/
private lemma exists_smul_vsub_lineFoot_of_mem_line {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {x a b w : P}
    (hw : w ∈ line[ℝ, a, b]) :
    ∃ s : ℝ, w -ᵥ lineFoot x a b = s • (b -ᵥ a) := by
  have hmem : (w -ᵥ a) +ᵥ a ∈ line[ℝ, a, b] := by simpa [vsub_vadd] using hw
  obtain ⟨r, hr⟩ := vadd_left_mem_affineSpan_pair.mp hmem
  refine ⟨r - ⟪x -ᵥ a, b -ᵥ a⟫ / ‖b -ᵥ a‖ ^ 2, ?_⟩
  dsimp only [lineFoot, AffineMap.lineMap_apply]
  rw [vsub_vadd_eq_vsub_sub, ← hr, sub_smul]

/-- Pythagorean identity for the squared distance from `x` to any point `w ∈ line[ℝ, a, b]`. -/
private lemma norm_sq_vsub_eq_lineFoot_add {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {x a b w : P}
    (hab : a ≠ b) (hw : w ∈ line[ℝ, a, b]) :
    ‖x -ᵥ w‖ ^ 2 = ‖x -ᵥ lineFoot x a b‖ ^ 2 + ‖lineFoot x a b -ᵥ w‖ ^ 2 := by
  obtain ⟨s, hs⟩ := exists_smul_vsub_lineFoot_of_mem_line (x := x) hw
  have hsplit : x -ᵥ w = (x -ᵥ lineFoot x a b) + (lineFoot x a b -ᵥ w) :=
    (vsub_add_vsub_cancel x (lineFoot x a b) w).symm
  have horth : ⟪x -ᵥ lineFoot x a b, lineFoot x a b -ᵥ w⟫ = 0 := by
    have hrev : lineFoot x a b -ᵥ w = -(w -ᵥ lineFoot x a b) :=
      (neg_vsub_eq_vsub_rev w (lineFoot x a b)).symm
    rw [hrev, hs, inner_neg_right, inner_smul_right,
      inner_vsub_lineFoot_eq_zero hab, mul_zero, neg_zero]
  rw [hsplit, norm_add_sq_real, horth]
  ring

/-- The orthogonal foot minimizes squared distance along `line[ℝ, a, b]`. -/
private lemma norm_sq_vsub_lineFoot_le {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {x a b w : P}
    (hab : a ≠ b) (hw : w ∈ line[ℝ, a, b]) :
    ‖x -ᵥ lineFoot x a b‖ ^ 2 ≤ ‖x -ᵥ w‖ ^ 2 := by
  rw [norm_sq_vsub_eq_lineFoot_add hab hw]
  linarith [sq_nonneg ‖lineFoot x a b -ᵥ w‖]

/-- If `x ∉ line[ℝ, a, b]`, then `0 < ‖x -ᵥ lineFoot x a b‖ ^ 2`. -/
private lemma norm_sq_vsub_lineFoot_pos {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {x a b : P}
    (hx : x ∉ line[ℝ, a, b]) : 0 < ‖x -ᵥ lineFoot x a b‖ ^ 2 := by
  have hne : x -ᵥ lineFoot x a b ≠ 0 := by
    intro h0
    exact hx ((vsub_eq_zero_iff_eq.mp h0) ▸ lineFoot_mem_line x a b)
  exact pow_pos (norm_pos_iff.mpr hne) 2

/-- Among any three pairwise distinct real numbers, two lie on the same side of `0` with one
having strictly smaller absolute value than the other. -/
private lemma exists_ordered_same_side {α : Type*} {a b c : α} {t : α → ℝ}
    (hab : t a ≠ t b) (hac : t a ≠ t c) (hbc : t b ≠ t c) :
    ∃ p q : α, (p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) ∧
      t q ≠ 0 ∧ 0 ≤ t p / t q ∧ t p / t q < 1 := by
  have pair_pos : ∀ {u v : α}, (u = a ∨ u = b ∨ u = c) → (v = a ∨ v = b ∨ v = c) →
      t u ≠ t v → 0 ≤ t u → 0 ≤ t v →
      ∃ p q : α, (p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) ∧
        t q ≠ 0 ∧ 0 ≤ t p / t q ∧ t p / t q < 1 := by
    intro u v hu hv hne h0u h0v
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨u, v, hu, hv, by linarith, div_nonneg h0u (by linarith),
        (div_lt_one (by linarith)).mpr hlt⟩
    · exact ⟨v, u, hv, hu, by linarith, div_nonneg h0v (by linarith),
        (div_lt_one (by linarith)).mpr hlt⟩
  have pair_neg : ∀ {u v : α}, (u = a ∨ u = b ∨ u = c) → (v = a ∨ v = b ∨ v = c) →
      t u ≠ t v → t u ≤ 0 → t v ≤ 0 →
      ∃ p q : α, (p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) ∧
        t q ≠ 0 ∧ 0 ≤ t p / t q ∧ t p / t q < 1 := by
    intro u v hu hv hne h0u h0v
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨v, u, hv, hu, by linarith, div_nonneg_of_nonpos h0v (by linarith), ?_⟩
      rw [div_lt_iff_of_neg (by linarith)]; linarith
    · refine ⟨u, v, hu, hv, by linarith, div_nonneg_of_nonpos h0u (by linarith), ?_⟩
      rw [div_lt_iff_of_neg (by linarith)]; linarith
  rcases le_total 0 (t a) with ha | ha <;>
  rcases le_total 0 (t b) with hb | hb <;>
  rcases le_total 0 (t c) with hc | hc
  · exact pair_pos (Or.inl rfl) (Or.inr (Or.inl rfl)) hab ha hb
  · exact pair_pos (Or.inl rfl) (Or.inr (Or.inl rfl)) hab ha hb
  · exact pair_pos (Or.inl rfl) (Or.inr (Or.inr rfl)) hac ha hc
  · exact pair_neg (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbc hb hc
  · exact pair_pos (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbc hb hc
  · exact pair_neg (Or.inl rfl) (Or.inr (Or.inr rfl)) hac ha hc
  · exact pair_neg (Or.inl rfl) (Or.inr (Or.inl rfl)) hab ha hb
  · exact pair_neg (Or.inl rfl) (Or.inr (Or.inl rfl)) hab ha hb

/-- Kelly's strict-descent step: if `p` lies strictly between the orthogonal foot `f` and `q` on a
line avoiding `x`, then `p ∉ line[ℝ, x, q]` and the distance from `p` to `line[ℝ, x, q]` is
strictly smaller than the distance from `x` to `f`. -/
private lemma kelly_strict_descent {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {x foot p q : P} {lam : ℝ}
    (hxq : x ≠ q) (hH_pos : 0 < ‖x -ᵥ foot‖ ^ 2) (hq_ne : q -ᵥ foot ≠ 0)
    (horth : ⟪x -ᵥ foot, q -ᵥ foot⟫ = 0) (hpq : p -ᵥ foot = lam • (q -ᵥ foot))
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    p ∉ line[ℝ, x, q] ∧ ‖p -ᵥ lineFoot p x q‖ ^ 2 < ‖x -ᵥ foot‖ ^ 2 := by
  have hQ_pos : 0 < ‖q -ᵥ foot‖ ^ 2 := pow_pos (norm_pos_iff.mpr hq_ne) 2
  have hp_not_line : p ∉ line[ℝ, x, q] := by
    intro hpl
    rw [AffineSubspace.affineSpan_pair_comm] at hpl
    have hmem : (p -ᵥ q) +ᵥ q ∈ line[ℝ, q, x] := by simpa [vsub_vadd] using hpl
    obtain ⟨μ, hμ⟩ := vadd_left_mem_affineSpan_pair.mp hmem
    have hp_decomp : p -ᵥ foot = μ • (x -ᵥ foot) + (1 - μ) • (q -ᵥ foot) := by
      have h1 : p -ᵥ foot = (p -ᵥ q) + (q -ᵥ foot) := (vsub_add_vsub_cancel p q foot).symm
      have h2 : x -ᵥ q = (x -ᵥ foot) - (q -ᵥ foot) := (vsub_sub_vsub_cancel_right x q foot).symm
      rw [h1, ← hμ, h2, smul_sub, sub_smul, one_smul]
      abel
    have hinner : ⟪p -ᵥ foot, x -ᵥ foot⟫ = μ * ‖x -ᵥ foot‖ ^ 2 := by
      rw [hp_decomp, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm, horth, mul_zero, add_zero]
    have hinner0 : ⟪p -ᵥ foot, x -ᵥ foot⟫ = 0 := by
      rw [hpq, inner_smul_left, RCLike.conj_to_real, real_inner_comm, horth, mul_zero]
    have hμ0 : μ = 0 :=
      (mul_eq_zero.mp (hinner.symm.trans hinner0)).resolve_right hH_pos.ne'
    rw [hμ0, zero_smul, zero_add, sub_zero, one_smul] at hp_decomp
    have hdiff : (1 - lam) • (q -ᵥ foot) = 0 := by
      rw [sub_smul, one_smul, ← hpq, hp_decomp, sub_self]
    exact (smul_eq_zero.mp hdiff).elim (fun h ↦ by linarith) hq_ne
  let H : ℝ := ‖x -ᵥ foot‖ ^ 2
  let Q : ℝ := ‖q -ᵥ foot‖ ^ 2
  let s : ℝ := (1 - lam) * Q / (H + Q)
  let w : P := AffineMap.lineMap q x s
  have hw_line : w ∈ line[ℝ, x, q] := by
    rw [AffineSubspace.affineSpan_pair_comm]
    exact AffineMap.lineMap_mem_affineSpan_pair s q x
  have hpw_vec : p -ᵥ w = (-s) • (x -ᵥ foot) + (lam - (1 - s)) • (q -ᵥ foot) := by
    have h1 : p -ᵥ w = (p -ᵥ foot) - (w -ᵥ foot) := (vsub_sub_vsub_cancel_right p w foot).symm
    have h2 : w -ᵥ foot = s • (x -ᵥ foot) + (1 - s) • (q -ᵥ foot) := by
      dsimp only [w, AffineMap.lineMap_apply]
      rw [vadd_vsub_assoc, show x -ᵥ q = (x -ᵥ foot) - (q -ᵥ foot) from
        (vsub_sub_vsub_cancel_right x q foot).symm, smul_sub, sub_smul, one_smul]
      abel
    rw [h1, hpq, h2, neg_smul, sub_smul lam (1 - s)]
    abel
  have hpw_sq : ‖p -ᵥ w‖ ^ 2 = (1 - lam) ^ 2 * H * Q / (H + Q) := by
    have horth_scaled : ⟪(-s) • (x -ᵥ foot), (lam - (1 - s)) • (q -ᵥ foot)⟫ = 0 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth, mul_zero, mul_zero]
    rw [hpw_vec, norm_add_sq_real, horth_scaled, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    change (-s) ^ 2 * H + 2 * 0 + (lam - (1 - s)) ^ 2 * Q = (1 - lam) ^ 2 * H * Q / (H + Q)
    have hHQ : H + Q ≠ 0 := by linarith
    dsimp only [s]
    field_simp [hHQ]
    ring
  have hpw_lt_H : ‖p -ᵥ w‖ ^ 2 < H := by
    rw [hpw_sq, div_lt_iff₀ (by linarith : 0 < H + Q)]
    have h1lam_sq : (1 - lam) ^ 2 ≤ 1 := by nlinarith
    have hprod : (1 - lam) ^ 2 * (H * Q) ≤ 1 * (H * Q) :=
      mul_le_mul_of_nonneg_right h1lam_sq (mul_nonneg hH_pos.le hQ_pos.le)
    nlinarith [sq_pos_of_pos hH_pos]
  exact ⟨hp_not_line, (norm_sq_vsub_lineFoot_le hxq hw_line).trans_lt hpw_lt_H⟩

/-- **Sylvester–Gallai Ordinary-Line Theorem** (Kelly's extremal distance proof): every finite
non-collinear set `S` in a real inner product affine space spans at least one ordinary line. -/
theorem sylvesterGallai_exists_ordinaryLine {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {S : Finset P} (hnc : ¬ Collinear ℝ (S : Set P)) :
    ∃ p q : P, IsOrdinaryLine S p q := by
  classical
  -- Step 1: Collect all triples `(x, a, b) ∈ S³` with `a ≠ b` and `x ∉ line[ℝ, a, b]`.
  let T : Finset (P × P × P) :=
    (S ×ˢ (S ×ˢ S)).filter fun t ↦ t.2.1 ≠ t.2.2 ∧ t.1 ∉ line[ℝ, t.2.1, t.2.2]
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnc
    by_cases hsub : (S : Set P).Subsingleton
    · rcases hsub.eq_empty_or_singleton with h0 | ⟨p₀, hp₀⟩
      · rw [h0]; exact collinear_empty ℝ P
      · rw [hp₀]; exact collinear_singleton ℝ p₀
    · rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨a, ha, b, hb, hab⟩ := hsub
      have hSsub : (S : Set P) ⊆ (line[ℝ, a, b] : Set P) := fun x hx ↦ by
        by_contra hxline
        have hmem : (x, a, b) ∈ T := by
          simp only [T, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hx, ha, hb⟩, hab, hxline⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      have hline_col : Collinear ℝ (line[ℝ, a, b] : Set P) := by
        rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
          direction_affineSpan]
        exact collinear_pair ℝ a b
      exact hline_col.subset hSsub
  -- Step 2: Choose `(x, a, b) ∈ T` minimizing the squared point-line distance `‖x -ᵥ foot‖ ^ 2`.
  let distSq : P × P × P → ℝ := fun t ↦ ‖t.1 -ᵥ lineFoot t.1 t.2.1 t.2.2‖ ^ 2
  obtain ⟨⟨x, a, b⟩, hmin_mem, hmin_le⟩ := T.exists_min_image distSq hT_ne
  simp only [T, Finset.mem_filter, Finset.mem_product] at hmin_mem
  rcases hmin_mem with ⟨⟨hxS, haS, hbS⟩, hab, hx_not_line⟩
  -- Step 3: Prove `IsOrdinaryLine S a b` by contradiction against minimality.
  refine ⟨a, b, haS, hbS, hab, fun c hcS hc_line ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hca, hcb⟩
  let foot : P := lineFoot x a b
  let u : V := b -ᵥ a
  have hu_ne : u ≠ 0 := vsub_ne_zero.mpr hab.symm
  have hu_sq_pos : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu_ne) 2
  have horth_u : ⟪x -ᵥ foot, u⟫ = 0 := inner_vsub_lineFoot_eq_zero hab
  have hH_pos : 0 < ‖x -ᵥ foot‖ ^ 2 := norm_sq_vsub_lineFoot_pos hx_not_line
  -- Parametrize `a, b, c` along `line[ℝ, a, b]` relative to `foot`.
  let coord : P → ℝ := fun y ↦ ⟪y -ᵥ foot, u⟫ / ‖u‖ ^ 2
  have hcoord_eq : ∀ y : P, y ∈ line[ℝ, a, b] → y -ᵥ foot = coord y • u := fun y hy ↦ by
    obtain ⟨s, hs⟩ := exists_smul_vsub_lineFoot_of_mem_line (x := x) hy
    have hcs : coord y = s := by
      dsimp only [coord]
      rw [hs, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ hu_sq_pos.ne']
    rw [hcs, hs]
  have hcoord_ne : ∀ y₁ y₂ : P, y₁ ∈ line[ℝ, a, b] → y₂ ∈ line[ℝ, a, b] → y₁ ≠ y₂ →
      coord y₁ ≠ coord y₂ := fun y₁ y₂ hy₁ hy₂ hne heq ↦ by
    have h1 := hcoord_eq y₁ hy₁
    have h2 := hcoord_eq y₂ hy₂
    rw [heq] at h1
    exact hne (vsub_left_cancel (h1.trans h2.symm))
  have ha_line : a ∈ line[ℝ, a, b] := left_mem_affineSpan_pair ℝ a b
  have hb_line : b ∈ line[ℝ, a, b] := right_mem_affineSpan_pair ℝ a b
  -- Step 4: Pick `p, q ∈ {a, b, c}` on the same side of `foot` and apply Kelly's strict descent.
  obtain ⟨p, q, hp_mem, hq_mem, hcq_ne, hlam0, hlam1⟩ := exists_ordered_same_side
    (hcoord_ne a b ha_line hb_line hab)
    (hcoord_ne a c ha_line hc_line hca.symm)
    (hcoord_ne b c hb_line hc_line hcb.symm)
  have hpS : p ∈ S := by rcases hp_mem with rfl | rfl | rfl <;> assumption
  have hqS : q ∈ S := by rcases hq_mem with rfl | rfl | rfl <;> assumption
  have hp_line : p ∈ line[ℝ, a, b] := by rcases hp_mem with rfl | rfl | rfl <;> assumption
  have hq_line : q ∈ line[ℝ, a, b] := by rcases hq_mem with rfl | rfl | rfl <;> assumption
  have hpq_vec : p -ᵥ foot = (coord p / coord q) • (q -ᵥ foot) := by
    rw [hcoord_eq p hp_line, hcoord_eq q hq_line, smul_smul, div_mul_cancel₀ _ hcq_ne]
  have hq_ne_foot : q -ᵥ foot ≠ 0 := by
    rw [hcoord_eq q hq_line]
    exact smul_ne_zero hcq_ne hu_ne
  have horth_xq : ⟪x -ᵥ foot, q -ᵥ foot⟫ = 0 := by
    rw [hcoord_eq q hq_line, inner_smul_right, horth_u, mul_zero]
  have hxq_ne : x ≠ q := fun heq ↦ hx_not_line (heq ▸ hq_line)
  obtain ⟨hp_not_line, hlt⟩ :=
    kelly_strict_descent hxq_ne hH_pos hq_ne_foot horth_xq hpq_vec hlam0 hlam1
  have hpxq_mem : (p, x, q) ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hpS, hxS, hqS⟩, hxq_ne, hp_not_line⟩
  have hle_min : ‖x -ᵥ foot‖ ^ 2 ≤ ‖p -ᵥ lineFoot p x q‖ ^ 2 := hmin_le (p, x, q) hpxq_mem
  linarith

/-- **Sylvester–Gallai Ordinary-Line Theorem in `EuclideanSpace ℝ (Fin d)`**. -/
theorem sylvesterGallai_exists_ordinaryLine_euclidean {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ p q : EuclideanSpace ℝ (Fin d), IsOrdinaryLine S p q :=
  sylvesterGallai_exists_ordinaryLine hnc

/-- **Non-Embeddability of the Fano Configuration in Any Real Inner Product Affine Space**: there
is no injective configuration of `7` non-collinear points in a real inner product affine space such
that every pair of distinct points lies on a line containing at least a third point of the
configuration. -/
theorem not_exists_fano_configuration_euclidean {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] :
    ¬ ∃ f : Fin 7 → P, Function.Injective f ∧ ¬ Collinear ℝ (Set.range f) ∧
      ∀ i j : Fin 7, i ≠ j → ∃ k : Fin 7, k ≠ i ∧ k ≠ j ∧ f k ∈ line[ℝ, f i, f j] := by
  classical
  rintro ⟨f, hinj, hnc, hfano⟩
  let S : Finset P := Finset.univ.image f
  have hS_coe : (S : Set P) = Set.range f := by
    ext x
    simp [S]
  have hncS : ¬ Collinear ℝ (S : Set P) := by rwa [hS_coe]
  obtain ⟨p, q, hp, hq, hne, hall⟩ := sylvesterGallai_exists_ordinaryLine hncS
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
  have hij : i ≠ j := fun h ↦ hne (congrArg f h)
  obtain ⟨k, hki, hkj, hk_line⟩ := hfano i j hij
  have hkS : f k ∈ S := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  rcases hall (f k) hkS hk_line with hfi | hfj
  · exact hki (hinj hfi)
  · exact hkj (hinj hfj)

/-- Non-degenerate positive and negative witnesses for `IsOrdinaryLine` and the Sylvester–Gallai
theorem in `ℝ²`: the standard triangle `{0, e₀, e₁}` is non-collinear and has `(0, e₀)` as an
ordinary line, whereas adding `2 • e₀` destroys ordinariness of `(0, e₀)`. -/
private theorem exists_isOrdinaryLine_and_not_witness :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let S : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e0, e1}
    let S' : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e0, (2 : ℝ) • e0, e1}
    ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsOrdinaryLine S 0 e0 ∧ ¬ IsOrdinaryLine S' 0 e0 := by
  classical
  dsimp only
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e0, e1}
  let S' : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e0, (2 : ℝ) • e0, e1}
  have he0_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e0] at h0
  have he1_not_line : e1 ∉ line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), e0] := by
    intro hmem
    have hmem' : (e1 -ᵥ (0 : EuclideanSpace ℝ (Fin 2))) +ᵥ (0 : EuclideanSpace ℝ (Fin 2)) ∈
        line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), e0] := by simpa [vsub_vadd] using hmem
    obtain ⟨t, ht⟩ := vadd_left_mem_affineSpan_pair.mp hmem'
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht
    simp [e0, e1] at h1
  refine ⟨?_, ?_, ?_⟩
  · intro hcol
    have h0S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (S : Set _) := by simp [S]
    have he0S : e0 ∈ (S : Set _) := by simp [S]
    have he1S : e1 ∈ (S : Set _) := by simp [S]
    exact he1_not_line (hcol.mem_affineSpan_of_mem_of_ne h0S he0S he1S he0_ne)
  · refine ⟨by simp, by simp, he0_ne, fun r hr hmem ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hmem he1_not_line
  · rintro ⟨_, _, _, hall⟩
    have h2mem : (2 : ℝ) • e0 ∈ S' := by simp [S']
    have h2line : (2 : ℝ) • e0 ∈ line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), e0] := by
      have h := smul_vsub_vadd_mem_affineSpan_pair (2 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) e0
      rwa [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] at h
    rcases hall ((2 : ℝ) • e0) h2mem h2line with h0 | h1
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [e0] at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
      simp [e0] at hc

end SylvesterGallai

end PaperLib.Geometry.AffineHellyTverberg
