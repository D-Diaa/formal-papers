/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Geometry.Convex.Jung
import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import PaperLib.Geometry.Convex.Tverberg
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Radon

/-!
# Radon, Helly, Vincensini–Klee, Jung, Rado, Carathéodory, Steinitz, and Bárány Theorems

This module develops a unified real-affine and Euclidean API for classical combinatorial convexity
theorems in `d`-dimensional real vector, affine, and Euclidean spaces under standard Lean axioms:

- **Radon's partition theorem**
  (`PaperLib.Geometry.AffineHellyTverberg.radon_convexHull_disjointPartition`,
  `PaperLib.Geometry.AffineHellyTverberg.radon_partition_iff_not_affineIndependent`, and standard
  simplex sharpness `PaperLib.Geometry.AffineHellyTverberg.exists_not_radon_partition_simplex`);
- **Helly's theorem** for finite and compact convex families
  (`PaperLib.Geometry.AffineHellyTverberg.helly_finite_convexIntersection`,
  `PaperLib.Geometry.AffineHellyTverberg.helly_compact_convexIntersection`, and sharpness
  counterexample `PaperLib.Geometry.AffineHellyTverberg.exists_not_helly_of_pairwise_inter`);
- **Vincensini–Klee common parallel-subspace transversal theorems** (`d - k + 1` Helly number via
  quotienting by `W`) and **Klee's relative Helly theorem** inside a convex set `K`;
- **Jung's circumradius theorem** in `EuclideanSpace ℝ (Fin d)` and **Rado's affine centerpoint
  theorem** (`PaperLib.Geometry.AffineHellyTverberg.IsAffineCenterpoint`) with `(d + 1)⁻¹` and
  `(d + 2)⁻¹` half-space depth bounds;
- **Carathéodory's `(d + 1)`-point theorem** and **Steinitz's `(2d)`-point interior theorem**
  with cross-polytope sharpness;
- **Bárány's colorful Carathéodory theorem** in general `d`-dimensional real spaces and
  `EuclideanSpace ℝ (Fin d)`, together with a 2-color planar sharpness counterexample.

## Main definitions

* `PaperLib.Geometry.AffineHellyTverberg.HasParallelSubspaceTransversal`: existence of an affine
  translate `x + W` intersecting every member of a family `F : ι → Set P`.
* `PaperLib.Geometry.AffineHellyTverberg.IsAffineCenterpoint`: cardinal half-space depth predicate
  for affine centerpoints in a real affine space `P`.

## Main results

* `PaperLib.Geometry.AffineHellyTverberg.radon_convexHull_disjointPartition`,
  `PaperLib.Geometry.AffineHellyTverberg.radon_convexHull_disjointPartition_nonempty`,
  `PaperLib.Geometry.AffineHellyTverberg.radon_partition_iff_not_affineIndependent`,
  `PaperLib.Geometry.AffineHellyTverberg.exists_not_radon_partition_simplex`: Radon's partition
  theorem, affine-independence characterization, and simplex sharpness.
* `PaperLib.Geometry.AffineHellyTverberg.helly_finite_convexIntersection'`,
  `PaperLib.Geometry.AffineHellyTverberg.helly_finite_convexIntersection`,
  `PaperLib.Geometry.AffineHellyTverberg.helly_compact_convexIntersection'`,
  `PaperLib.Geometry.AffineHellyTverberg.helly_compact_convexIntersection`,
  `PaperLib.Geometry.AffineHellyTverberg.exists_not_helly_of_pairwise_inter`: finite and compact
  Helly theorems and planar triangle-edge sharpness.
* `PaperLib.Geometry.AffineHellyTverberg.vincensiniKlee_parallelTransversal_finite`,
  `PaperLib.Geometry.AffineHellyTverberg.vincensiniKlee_parallelTransversal_compact`,
  `PaperLib.Geometry.AffineHellyTverberg.klee_relativeHelly_finite`,
  `PaperLib.Geometry.AffineHellyTverberg.klee_relativeHelly_compact`: Vincensini–Klee parallel
  transversal and Klee relative Helly theorems.
* `PaperLib.Geometry.AffineHellyTverberg.jung_circumradius_bound`,
  `PaperLib.Geometry.AffineHellyTverberg.rado_centerpoint_exists`,
  `PaperLib.Geometry.AffineHellyTverberg.rado_centerpoint_exists_torsor`,
  `PaperLib.Geometry.AffineHellyTverberg.centerpoint_depth_inv_dim_add_one`: Jung's circumradius
  bound and Rado's affine centerpoint existence and depth bounds.
* `PaperLib.Geometry.AffineHellyTverberg.caratheodory_convexHull_card_le`,
  `PaperLib.Geometry.AffineHellyTverberg.steinitz_interior_convexHull_card_le`,
  `PaperLib.Geometry.AffineHellyTverberg.exists_steinitz_sharpness_crossPolytope`: Carathéodory's
  and Steinitz's theorems with cross-polytope sharpness.
* `PaperLib.Geometry.AffineHellyTverberg.barany_colorfulCaratheodory_affine`,
  `PaperLib.Geometry.AffineHellyTverberg.barany_colorfulCaratheodory`,
  `PaperLib.Geometry.AffineHellyTverberg.barany_colorfulCaratheodory_fintype`,
  `PaperLib.Geometry.AffineHellyTverberg.exists_not_barany_of_fewer_colors`: Bárány's colorful
  Carathéodory theorem and 2-color sharpness.

## References

* [J. Matoušek, *Lectures on Discrete Geometry*][matousek2002] (2002), Graduate Texts in Mathematics
  212, Springer, New York, Chapters 1 and 8, doi:10.1007/978-1-4613-0039-7, ISBN 978-0-387-95373-1.
* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014] (2014), 2nd expanded
  ed., Encyclopedia of Mathematics and its Applications 151, Cambridge University Press, Cambridge,
  Chapter 1, doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7, Zbl 1287.52001.
* J. Radon, *Mengen konvexer Körper, die einen gemeinsamen Punkt enthalten*, Math. Ann. **83**
  (1921), 113–115.
* E. Helly, *Über Mengen konvexer Körper mit gemeinschaftlichen Punkten*, Jahresber. Dtsch.
  Math.-Ver. **32** (1923), 175–176.
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. **40** (1982),
  141–152.

## Tags

discrete geometry, Radon theorem, Helly theorem, Caratheodory theorem, Steinitz theorem,
Jung theorem, Rado centerpoint, Barany colorful Caratheodory, Vincensini-Klee
-/

public section

namespace PaperLib.Geometry.AffineHellyTverberg

open Set Finset

/-! ### Section 1: Radon's Partition Theorem and Sharpness -/

section Radon

/-- Any finite family of at least `d + 2` points in a `d`-dimensional real vector space is
affinely dependent. -/
private lemma not_affineIndependent_of_finrank_add_two_le {E I : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] [Fintype I] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hcard : d + 2 ≤ Fintype.card I) (f : I → E) : ¬ AffineIndependent ℝ f := by
  intro hind
  have hle : Fintype.card I ≤ Module.finrank ℝ E + 1 :=
    (AffineIndependent.card_le_finrank_succ hind).trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  omega

/-- Fiberwise summation along an injective family `f : I → E` when `p` takes values in the
range of `f` on `t`. -/
private lemma sum_filter_eq_sum_of_injective {E ι I M : Type*} [DecidableEq E] [Fintype I]
    [AddCommMonoid M] {f : I → E} (hf : Function.Injective f) {t : Finset ι} {p : ι → E}
    (hp : ∀ j ∈ t, ∃ i, f i = p j) (g : ι → M) :
    ∑ i : I, ∑ j ∈ t.filter (fun j ↦ p j = f i), g j = ∑ j ∈ t, g j := by
  calc
    ∑ i : I, ∑ j ∈ t.filter (fun j ↦ p j = f i), g j
        = ∑ i : I, ∑ j ∈ t, (if p j = f i then g j else 0) :=
          Finset.sum_congr rfl fun i _ ↦
            Finset.sum_filter (s := t) (p := fun j ↦ p j = f i) g
    _ = ∑ j ∈ t, ∑ i : I, (if p j = f i then g j else 0) := Finset.sum_comm
    _ = ∑ j ∈ t, g j := by
          refine Finset.sum_congr rfl fun j hjt ↦ ?_
          rcases hp j hjt with ⟨i₀, hfi₀⟩
          rw [Finset.sum_eq_single i₀]
          · simp [hfi₀]
          · intro i _ hne
            exact ite_eq_right_iff.mpr fun heq ↦
              False.elim (hne (hf (heq.symm.trans hfi₀.symm)))
          · intro hni
            exact False.elim (hni (Finset.mem_univ i₀))

/-- From a member of `convexHull ℝ (f '' (A : Set I))` for an injective family `f`, extract
nonnegative weights supported in `A` summing to `1` whose weighted combination is `x`. -/
private lemma exists_weights_on_finset_of_mem_convexHull {E I : Type*} [AddCommGroup E]
    [Module ℝ E] [Fintype I] {f : I → E} (hf : Function.Injective f) {A : Finset I} {x : E}
    (hx : x ∈ convexHull ℝ (f '' (A : Set I))) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ A → w i = 0) ∧
      ∑ i : I, w i = 1 ∧ ∑ i : I, w i • f i = x := by
  classical
  rw [_root_.convexHull_eq] at hx
  rcases hx with ⟨ι, t, u, p, hu0, hu1, hp, hcm⟩
  let w : I → ℝ := fun i ↦ ∑ j ∈ t.filter (fun j ↦ p j = f i), u j
  have hp_ex : ∀ j ∈ t, ∃ i, f i = p j := fun j hjt ↦ by
    rcases hp j hjt with ⟨i, _, hfi⟩
    exact ⟨i, hfi⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦
    Finset.sum_nonneg fun j hj ↦ hu0 j (Finset.mem_filter.mp hj).1
  have hw_out : ∀ i, i ∉ A → w i = 0 := by
    intro i hiA
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases Finset.mem_filter.mp hj with ⟨hjt, hpj⟩
    rcases hp j hjt with ⟨i', hi'A, hfi'⟩
    exact False.elim (hiA ((hf (hfi'.trans hpj)) ▸ hi'A))
  have hw1 : ∑ i : I, w i = 1 := by
    rw [← hu1]
    exact sum_filter_eq_sum_of_injective hf hp_ex u
  have hwx : ∑ i : I, w i • f i = x := by
    rw [Finset.centerMass_eq_of_sum_1 t p hu1] at hcm
    rw [← hcm]
    calc
      ∑ i : I, w i • f i
          = ∑ i : I, ∑ j ∈ t.filter (fun j ↦ p j = f i), u j • p j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ j ∈ t, u j • p j := sum_filter_eq_sum_of_injective hf hp_ex fun j ↦ u j • p j
  exact ⟨w, hw0, hw_out, hw1, hwx⟩

/-- **Radon's Partition Theorem** in a `d`-dimensional real vector space: every finite family of
at least `d + 2` points admits a disjoint partition `A ∪ B = Finset.univ` whose convex hulls
have nonempty intersection. -/
theorem radon_convexHull_disjointPartition {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hcard : d + 2 ≤ Fintype.card I) (f : I → E) :
    ∃ A B : Finset I, Disjoint A B ∧ A ∪ B = Finset.univ ∧
      (convexHull ℝ (f '' (A : Set I)) ∩ convexHull ℝ (f '' (B : Set I))).Nonempty := by
  classical
  have hdep : ¬ AffineIndependent ℝ f :=
    not_affineIndependent_of_finrank_add_two_le hd hcard f
  obtain ⟨S, hS⟩ := Convex.radon_partition hdep
  let A : Finset I := Finset.univ.filter (fun i ↦ i ∈ S)
  let B : Finset I := Aᶜ
  have hA : (A : Set I) = S := by
    ext i
    simp [A]
  have hB : (B : Set I) = Sᶜ := by
    ext i
    simp [B, A]
  refine ⟨A, B, disjoint_compl_right, Finset.union_compl A, ?_⟩
  rwa [hA, hB]

/-- Refined **Radon's Partition Theorem** recording that both parts `A` and `B` of the disjoint
partition are nonempty. -/
theorem radon_convexHull_disjointPartition_nonempty {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hcard : d + 2 ≤ Fintype.card I) (f : I → E) :
    ∃ A B : Finset I, Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.Nonempty ∧ B.Nonempty ∧
      (convexHull ℝ (f '' (A : Set I)) ∩ convexHull ℝ (f '' (B : Set I))).Nonempty := by
  obtain ⟨A, B, hdisj, hunion, x, hxA, hxB⟩ :=
    radon_convexHull_disjointPartition hd hcard f
  have hAne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hxA
  have hBne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hxB
  exact ⟨A, B, hdisj, hunion, hAne, hBne, x, hxA, hxB⟩

/-- **Radon's Partition Theorem** in `EuclideanSpace ℝ (Fin d)`. -/
theorem radon_convexHull_disjointPartition_euclidean {d : ℕ} {I : Type*} [Fintype I]
    [DecidableEq I] (hcard : d + 2 ≤ Fintype.card I) (f : I → EuclideanSpace ℝ (Fin d)) :
    ∃ A B : Finset I, Disjoint A B ∧ A ∪ B = Finset.univ ∧
      (convexHull ℝ (f '' (A : Set I)) ∩ convexHull ℝ (f '' (B : Set I))).Nonempty :=
  radon_convexHull_disjointPartition (finrank_euclideanSpace_fin (𝕜 := ℝ)) hcard f

/-- An affinely independent finite family admits no pair of disjoint index subsets whose convex
hulls intersect. -/
theorem not_radon_partition_of_affineIndependent {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [Finite I] {f : I → E} (hf : AffineIndependent ℝ f) (A B : Finset I) (hdisj : Disjoint A B) :
    ¬ (convexHull ℝ (f '' (A : Set I)) ∩ convexHull ℝ (f '' (B : Set I))).Nonempty := by
  let _ : Fintype I := Fintype.ofFinite I
  rintro ⟨x, hxA, hxB⟩
  obtain ⟨wA, _, hwA_out, hwA1, hwAx⟩ :=
    exists_weights_on_finset_of_mem_convexHull hf.injective hxA
  obtain ⟨wB, _, hwB_out, hwB1, hwBx⟩ :=
    exists_weights_on_finset_of_mem_convexHull hf.injective hxB
  have hsum0 : ∑ i ∈ Finset.univ, (wA i - wB i) = 0 := by
    rw [Finset.sum_sub_distrib, hwA1, hwB1, sub_self]
  have hvsub0 : ∑ i ∈ Finset.univ, (wA i - wB i) • f i = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, hwAx, hwBx, sub_self]
  have heq : ∀ i : I, wA i = wB i := fun i ↦ by
    have h0 := (affineIndependent_iff.mp hf) Finset.univ (fun j ↦ wA j - wB j) hsum0 hvsub0 i
      (Finset.mem_univ i)
    linarith
  have hex : ∃ i : I, wA i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : I, wA i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    linarith
  rcases hex with ⟨i, hi⟩
  have hiA : i ∈ A := by
    by_contra hniA
    exact hi (hwA_out i hniA)
  have hiB : i ∈ B := by
    by_contra hniB
    exact hi ((heq i).trans (hwB_out i hniB))
  exact Finset.disjoint_left.mp hdisj hiA hiB

/-- Characterization of Radon partitions: a finite family admits a disjoint partition into two
subfamilies with intersecting convex hulls if and only if it is affinely dependent. -/
theorem radon_partition_iff_not_affineIndependent {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype I] [DecidableEq I] (f : I → E) :
    (∃ A B : Finset I, Disjoint A B ∧ A ∪ B = Finset.univ ∧
      (convexHull ℝ (f '' (A : Set I)) ∩ convexHull ℝ (f '' (B : Set I))).Nonempty) ↔
      ¬ AffineIndependent ℝ f := by
  classical
  constructor
  · rintro ⟨A, B, hdisj, _, hne⟩ hind
    exact not_radon_partition_of_affineIndependent hind A B hdisj hne
  · intro hdep
    obtain ⟨S, hS⟩ := Convex.radon_partition hdep
    let A : Finset I := Finset.univ.filter (fun i ↦ i ∈ S)
    refine ⟨A, Aᶜ, disjoint_compl_right, Finset.union_compl A, ?_⟩
    have hA : (A : Set I) = S := by ext i; simp [A]
    have hB : ((Aᶜ : Finset I) : Set I) = Sᶜ := by ext i; simp [A]
    rwa [hA, hB]

/-- **Sharpness of Radon's Theorem**: in `EuclideanSpace ℝ (Fin d)`, the `d + 1` vertices of the
standard Euclidean simplex are affinely independent and admit no disjoint Radon partition. -/
theorem exists_not_radon_partition_simplex (d : ℕ) :
    ∃ f : Fin (d + 1) → EuclideanSpace ℝ (Fin d), AffineIndependent ℝ f ∧
      ∀ A B : Finset (Fin (d + 1)), Disjoint A B →
        ¬ (convexHull ℝ (f '' (A : Set (Fin (d + 1)))) ∩
            convexHull ℝ (f '' (B : Set (Fin (d + 1))))).Nonempty := by
  refine ⟨Affine.Simplex.stdEuclideanVertices d, ?_, ?_⟩
  · exact (Affine.Simplex.stdEuclideanSimplex d).independent
  · intro A B hdisj
    exact not_radon_partition_of_affineIndependent
      (Affine.Simplex.stdEuclideanSimplex d).independent A B hdisj

end Radon

/-! ### Section 2: Helly's Theorem (Finite and Compact) -/

section Helly

/-- **Helly's Theorem (Finite Families, Bounded Subfamily Size)**: if `F` is a finite family of
convex sets in a `d`-dimensional real vector space such that every subfamily of size at most
`d + 1` has nonempty intersection, then the entire family has nonempty intersection. -/
theorem helly_finite_convexIntersection' {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Finite I] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (F : I → Set E) (hconv : ∀ i, Convex ℝ (F i))
    (hinter : ∀ J : Finset I, J.card ≤ d + 1 → (⋂ i ∈ J, F i).Nonempty) :
    (⋂ i, F i).Nonempty := by
  let _ : Fintype I := Fintype.ofFinite I
  have h := Convex.helly_theorem' (𝕜 := ℝ) (s := Finset.univ) (F := F)
    (fun i _ ↦ hconv i) (fun J _ hJ ↦ hinter J (hd ▸ hJ))
  simpa using h

/-- **Helly's Theorem (Finite Families)**: if `F` is a finite family of at least `d + 1` convex
sets in a `d`-dimensional real vector space such that every `d + 1` sets have nonempty
intersection, then the entire family has nonempty intersection. -/
theorem helly_finite_convexIntersection {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hcard : d + 1 ≤ Fintype.card I) (F : I → Set E) (hconv : ∀ i, Convex ℝ (F i))
    (hinter : ∀ J : Finset I, J.card = d + 1 → (⋂ i ∈ J, F i).Nonempty) :
    (⋂ i, F i).Nonempty := by
  have h := Convex.helly_theorem (𝕜 := ℝ) (s := Finset.univ) (F := F)
    (by simpa [hd] using hcard) (fun i _ ↦ hconv i)
    (fun J _ hJ ↦ hinter J (hd ▸ hJ))
  simpa using h

/-- Equivalence form of finite Helly's theorem in a `d`-dimensional real vector space. -/
theorem helly_finite_convexIntersection_iff {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Finite I] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (F : I → Set E) (hconv : ∀ i, Convex ℝ (F i)) :
    (⋂ i, F i).Nonempty ↔ ∀ J : Finset I, J.card ≤ d + 1 → (⋂ i ∈ J, F i).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩ J _
    exact ⟨x, Set.mem_iInter₂.mpr fun i _ ↦ Set.mem_iInter.mp hx i⟩
  · exact helly_finite_convexIntersection' hd F hconv

/-- **Helly's Theorem (Finite Families in `ℝ^d`)**. -/
theorem helly_finite_convexIntersection_euclidean {d : ℕ} {I : Type*} [Fintype I]
    (hcard : d + 1 ≤ Fintype.card I) (F : I → Set (EuclideanSpace ℝ (Fin d)))
    (hconv : ∀ i, Convex ℝ (F i))
    (hinter : ∀ J : Finset I, J.card = d + 1 → (⋂ i ∈ J, F i).Nonempty) :
    (⋂ i, F i).Nonempty :=
  helly_finite_convexIntersection (finrank_euclideanSpace_fin (𝕜 := ℝ)) hcard F hconv hinter

/-- **Helly's Theorem (Compact Families, Bounded Subfamily Size)**: if `F` is an arbitrary
(possibly infinite) family of compact convex sets in a Hausdorff `d`-dimensional real vector space
such that every subfamily of size at most `d + 1` has nonempty intersection, then `⋂ i, F i` is
nonempty. -/
theorem helly_compact_convexIntersection' {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] [T2Space E] {d : ℕ}
    (hd : Module.finrank ℝ E = d) (F : ι → Set E) (hconv : ∀ i, Convex ℝ (F i))
    (hcomp : ∀ i, IsCompact (F i))
    (hinter : ∀ J : Finset ι, J.card ≤ d + 1 → (⋂ i ∈ J, F i).Nonempty) :
    (⋂ i, F i).Nonempty :=
  Convex.helly_theorem_compact' (𝕜 := ℝ) (F := F) hconv hcomp fun J hJ ↦ hinter J (hd ▸ hJ)

/-- **Helly's Theorem (Compact Families)**: if `F` is an arbitrary family of at least `d + 1`
compact convex sets in a Hausdorff `d`-dimensional real vector space such that every `d + 1` sets
have nonempty intersection, then `⋂ i, F i` is nonempty. -/
theorem helly_compact_convexIntersection {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] [T2Space E] {d : ℕ}
    (hd : Module.finrank ℝ E = d) (hcard : (d + 1 : ℕ) ≤ ENat.card ι) (F : ι → Set E)
    (hconv : ∀ i, Convex ℝ (F i)) (hcomp : ∀ i, IsCompact (F i))
    (hinter : ∀ J : Finset ι, J.card = d + 1 → (⋂ i ∈ J, F i).Nonempty) :
    (⋂ i, F i).Nonempty :=
  Convex.helly_theorem_compact (𝕜 := ℝ) (F := F) (by simpa [hd] using hcard) hconv hcomp
    fun J hJ ↦ hinter J (hd ▸ hJ)

/-- Equivalence form of compact Helly's theorem in a Hausdorff `d`-dimensional real vector space. -/
theorem helly_compact_convexIntersection_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] [T2Space E] {d : ℕ}
    (hd : Module.finrank ℝ E = d) (F : ι → Set E) (hconv : ∀ i, Convex ℝ (F i))
    (hcomp : ∀ i, IsCompact (F i)) :
    (⋂ i, F i).Nonempty ↔ ∀ J : Finset ι, J.card ≤ d + 1 → (⋂ i ∈ J, F i).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩ J _
    exact ⟨x, Set.mem_iInter₂.mpr fun i _ ↦ Set.mem_iInter.mp hx i⟩
  · exact helly_compact_convexIntersection' hd F hconv hcomp

/-- **Helly's Theorem (Compact Families in `ℝ^d`)**. -/
theorem helly_compact_convexIntersection_euclidean {d : ℕ} {ι : Type*}
    (hcard : (d + 1 : ℕ) ≤ ENat.card ι) (F : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hconv : ∀ i, Convex ℝ (F i)) (hcomp : ∀ i, IsCompact (F i))
    (hinter : ∀ J : Finset ι, J.card = d + 1 → (⋂ i ∈ J, F i).Nonempty) :
    (⋂ i, F i).Nonempty :=
  helly_compact_convexIntersection (finrank_euclideanSpace_fin (𝕜 := ℝ)) hcard F hconv hcomp hinter

end Helly

/-! ### Section 3: Vincensini–Klee Parallel-Subspace Transversals & Klee's Relative Helly -/

section VincensiniKlee

/-- A family `F : ι → Set P` of subsets of a real affine space admits a common parallel
`W`-transversal if some affine translate `x + W` meets every member `F i`. -/
def HasParallelSubspaceTransversal {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (W : Submodule ℝ V) {ι : Type*} (F : ι → Set P) : Prop :=
  ∃ x : P, ∀ i : ι, (((AffineSubspace.mk' x W : AffineSubspace ℝ P) : Set P) ∩ F i).Nonempty

/-- Definitional equality for `HasParallelSubspaceTransversal`. -/
theorem hasParallelSubspaceTransversal_def {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] (W : Submodule ℝ V) {ι : Type*} (F : ι → Set P) :
    HasParallelSubspaceTransversal W F =
      ∃ x : P, ∀ i : ι,
        (((AffineSubspace.mk' x W : AffineSubspace ℝ P) : Set P) ∩ F i).Nonempty := by
  rfl

/-- Characterization of `HasParallelSubspaceTransversal`. -/
@[grind =]
theorem hasParallelSubspaceTransversal_iff {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {W : Submodule ℝ V} {ι : Type*} {F : ι → Set P} :
    HasParallelSubspaceTransversal W F ↔
      ∃ x : P, ∀ i : ι,
        (((AffineSubspace.mk' x W : AffineSubspace ℝ P) : Set P) ∩ F i).Nonempty :=
  Iff.rfl

/-- Any family indexed by an empty type trivially admits a parallel `W`-transversal. -/
@[simp]
theorem hasParallelSubspaceTransversal_empty {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] (W : Submodule ℝ V) {ι : Type*} [IsEmpty ι] (F : ι → Set P) :
    HasParallelSubspaceTransversal W F :=
  ⟨Classical.arbitrary P, isEmptyElim⟩

/-- Every member of a family admitting a parallel `W`-transversal is nonempty. -/
theorem HasParallelSubspaceTransversal.nonempty {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {W : Submodule ℝ V} {ι : Type*} {F : ι → Set P}
    (h : HasParallelSubspaceTransversal W F) (i : ι) : (F i).Nonempty := by
  rcases h with ⟨x, hx⟩
  rcases hx i with ⟨y, _, hyF⟩
  exact ⟨y, hyF⟩

/-- Enlarging every set in a family preserves existence of a parallel `W`-transversal. -/
@[gcongr]
theorem HasParallelSubspaceTransversal.mono {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {W : Submodule ℝ V} {ι : Type*} {F G : ι → Set P}
    (hFG : ∀ i, F i ⊆ G i) (h : HasParallelSubspaceTransversal W F) :
    HasParallelSubspaceTransversal W G := by
  rcases h with ⟨x, hx⟩
  exact ⟨x, fun i ↦ (hx i).mono (Set.inter_subset_inter_right _ (hFG i))⟩

/-- A `⊥`-transversal is simply a common point of the family `F`. -/
theorem hasParallelSubspaceTransversal_bot_iff {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {ι : Type*} (F : ι → Set P) :
    HasParallelSubspaceTransversal (⊥ : Submodule ℝ V) F ↔ (⋂ i, F i).Nonempty := by
  simp only [hasParallelSubspaceTransversal_iff, Set.Nonempty, Set.mem_inter_iff,
    Set.mem_iInter, SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun i ↦ ?_⟩
    rcases hx i with ⟨y, rfl, hy⟩
    exact hy
  · rintro ⟨x, hx⟩
    exact ⟨x, fun i ↦ ⟨x, rfl, hx i⟩⟩

/-- A `⊤`-transversal exists if and only if every member of `F` is nonempty. -/
theorem hasParallelSubspaceTransversal_top_iff {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {ι : Type*} (F : ι → Set P) :
    HasParallelSubspaceTransversal (⊤ : Submodule ℝ V) F ↔ ∀ i, (F i).Nonempty := by
  simp only [hasParallelSubspaceTransversal_iff, AffineSubspace.mk'_top, AffineSubspace.top_coe,
    Set.univ_inter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨Classical.arbitrary P, h⟩

/-- Monotonicity of `HasParallelSubspaceTransversal` with respect to subspace inclusion. -/
@[gcongr]
theorem hasParallelSubspaceTransversal_mono_subspace {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {W₁ W₂ : Submodule ℝ V} (hW : W₁ ≤ W₂) {ι : Type*} {F : ι → Set P}
    (h : HasParallelSubspaceTransversal W₁ F) : HasParallelSubspaceTransversal W₂ F := by
  rcases h with ⟨x, hx⟩
  refine ⟨x, fun i ↦ ?_⟩
  rcases hx i with ⟨y, hyW, hyF⟩
  refine ⟨y, ?_, hyF⟩
  have hsub : (AffineSubspace.mk' x W₁ : Set P) ⊆ (AffineSubspace.mk' x W₂ : Set P) :=
    AffineSubspace.mk'_le_mk'_iff x |>.mpr hW
  exact hsub hyW

/-- Affine-equivalence invariance of `HasParallelSubspaceTransversal`. -/
theorem hasParallelSubspaceTransversal_map_affineEquiv_iff {V₁ P₁ V₂ P₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]
    (e : P₁ ≃ᵃ[ℝ] P₂) (W : Submodule ℝ V₁) {ι : Type*} (F : ι → Set P₁) :
    HasParallelSubspaceTransversal (W.map e.linear.toLinearMap) (fun i ↦ e '' F i) ↔
      HasParallelSubspaceTransversal W F := by
  rw [hasParallelSubspaceTransversal_iff, hasParallelSubspaceTransversal_iff]
  constructor
  · rintro ⟨x', hx'⟩
    obtain ⟨x, rfl⟩ := e.surjective x'
    refine ⟨x, fun i ↦ ?_⟩
    rcases hx' i with ⟨y', hy'W, y, hyF, rfl⟩
    refine ⟨y, ?_, hyF⟩
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk'] at hy'W ⊢
    have hvsub : e y -ᵥ e x = e.linear (y -ᵥ x) := (e.toAffineMap.linear_apply_vsub y x).symm
    rw [hvsub] at hy'W
    rcases Submodule.mem_map.mp hy'W with ⟨v, hvW, hv_eq⟩
    exact (e.linear.injective hv_eq) ▸ hvW
  · rintro ⟨x, hx⟩
    refine ⟨e x, fun i ↦ ?_⟩
    rcases hx i with ⟨y, hyW, hyF⟩
    refine ⟨e y, ?_, Set.mem_image_of_mem e hyF⟩
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk'] at hyW ⊢
    have hvsub : e y -ᵥ e x = e.linear (y -ᵥ x) := (e.toAffineMap.linear_apply_vsub y x).symm
    rw [hvsub]
    exact Submodule.mem_map_of_mem hyW

/-- Quotient characterization: a family `F : ι → Set E` admits a common parallel `W`-transversal
if and only if the projected family `i ↦ W.mkQ '' F i` in `E ⧸ W` has nonempty intersection. -/
theorem hasParallelSubspaceTransversal_iff_iInter_mkQ_nonempty {E : Type*} [AddCommGroup E]
    [Module ℝ E] (W : Submodule ℝ E) {ι : Type*} (F : ι → Set E) :
    HasParallelSubspaceTransversal W F ↔ (⋂ i, W.mkQ '' F i).Nonempty := by
  rw [hasParallelSubspaceTransversal_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨W.mkQ x, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rcases hx i with ⟨y, hyW, hyF⟩
    refine ⟨y, hyF, ?_⟩
    have hyx : y - x ∈ W := by
      simpa [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] using hyW
    exact (Submodule.Quotient.eq W).mpr hyx
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W z
    refine ⟨x, fun i ↦ ?_⟩
    rcases Set.mem_iInter.mp hz i with ⟨y, hyF, hyq⟩
    refine ⟨y, ?_, hyF⟩
    have hyx : y - x ∈ W := (Submodule.Quotient.eq W).mp hyq
    simpa [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] using hyx

/-- **Vincensini–Klee Common Parallel-Subspace Transversal Theorem (Finite Families)**:
in a `d`-dimensional real vector space `E`, a finite family of convex sets admits a common
translate of a `k`-dimensional subspace `W` if and only if every subfamily of size at most
`d - k + 1` admits one. -/
theorem vincensiniKlee_parallelTransversal_finite {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Finite I] {d k : ℕ} (hd : Module.finrank ℝ E = d)
    (W : Submodule ℝ E) (hk : Module.finrank ℝ W = k)
    (F : I → Set E) (hconv : ∀ i, Convex ℝ (F i)) :
    HasParallelSubspaceTransversal W F ↔
      ∀ J : Finset I, J.card ≤ d - k + 1 →
        HasParallelSubspaceTransversal W (fun i : J ↦ F i.1) := by
  have hfinq : Module.finrank ℝ (E ⧸ W) = d - k :=
    Nat.eq_sub_of_add_eq (by rw [← hk, Submodule.finrank_quotient_add_finrank W, hd])
  rw [hasParallelSubspaceTransversal_iff_iInter_mkQ_nonempty]
  rw [helly_finite_convexIntersection_iff hfinq (fun i ↦ W.mkQ '' F i)
    (fun i ↦ (hconv i).linear_image W.mkQ)]
  refine forall₂_congr fun J _ ↦ ?_
  rw [hasParallelSubspaceTransversal_iff_iInter_mkQ_nonempty]
  simp only [Set.iInter_subtype]

/-- **Vincensini–Klee Common Parallel-Subspace Transversal Theorem (Compact Families)**:
in a `d`-dimensional real normed space `E`, an arbitrary family of compact convex sets admits a
common translate of a `k`-dimensional subspace `W` if and only if every finite subfamily of size
at most `d - k + 1` admits one. -/
theorem vincensiniKlee_parallelTransversal_compact {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d k : ℕ} (hd : Module.finrank ℝ E = d)
    (W : Submodule ℝ E) (hk : Module.finrank ℝ W = k)
    (F : ι → Set E) (hconv : ∀ i, Convex ℝ (F i)) (hcomp : ∀ i, IsCompact (F i)) :
    HasParallelSubspaceTransversal W F ↔
      ∀ J : Finset ι, J.card ≤ d - k + 1 →
        HasParallelSubspaceTransversal W (fun i : J ↦ F i.1) := by
  have hfinq : Module.finrank ℝ (E ⧸ W) = d - k :=
    Nat.eq_sub_of_add_eq (by rw [← hk, Submodule.finrank_quotient_add_finrank W, hd])
  have hWclosed : IsClosed (W : Set E) := W.isClosed_of_finiteDimensional
  have _ : IsClosed (W.toAddSubgroup : Set E) := hWclosed
  have _ : T2Space (E ⧸ W) := inferInstance
  have hcont : Continuous (W.mkQ : E → E ⧸ W) := continuous_quot_mk
  rw [hasParallelSubspaceTransversal_iff_iInter_mkQ_nonempty]
  rw [helly_compact_convexIntersection_iff hfinq (fun i ↦ W.mkQ '' F i)
    (fun i ↦ (hconv i).linear_image W.mkQ) (fun i ↦ (hcomp i).image hcont)]
  refine forall₂_congr fun J _ ↦ ?_
  rw [hasParallelSubspaceTransversal_iff_iInter_mkQ_nonempty]
  simp only [Set.iInter_subtype]

/-- **Klee's Relative Helly Theorem (Finite Families)**: for any convex set `K` and any finite
family `F` of convex sets in a `d`-dimensional real vector space, `K ∩ ⋂ i, F i` is nonempty if
and only if `K ∩ ⋂ i ∈ J, F i` is nonempty for every subfamily `J` of size at most `d + 1`. -/
theorem klee_relativeHelly_finite {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Finite I] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (K : Set E) (hK : Convex ℝ K) (F : I → Set E) (hconv : ∀ i, Convex ℝ (F i)) :
    (K ∩ ⋂ i, F i).Nonempty ↔
      ∀ J : Finset I, J.card ≤ d + 1 → (K ∩ ⋂ i ∈ J, F i).Nonempty := by
  constructor
  · rintro ⟨x, hxK, hxF⟩ J _
    exact ⟨x, hxK, Set.mem_iInter₂.mpr fun i _ ↦ Set.mem_iInter.mp hxF i⟩
  · intro hinter
    rcases isEmpty_or_nonempty I with _ | ⟨⟨i₀⟩⟩
    · have h0 := hinter ∅ (by simp)
      simpa using h0
    · have hG : (⋂ i, (K ∩ F i)).Nonempty := by
        refine helly_finite_convexIntersection' hd (fun i ↦ K ∩ F i)
          (fun i ↦ hK.inter (hconv i)) fun J hJ ↦ ?_
        obtain ⟨x, hxK, hxJ⟩ := hinter J hJ
        exact ⟨x, Set.mem_iInter₂.mpr fun i hi ↦ ⟨hxK, Set.mem_iInter₂.mp hxJ i hi⟩⟩
      rcases hG with ⟨x, hx⟩
      refine ⟨x, (Set.mem_iInter.mp hx i₀).1, Set.mem_iInter.mpr fun i ↦ (Set.mem_iInter.mp hx i).2⟩

/-- **Klee's Relative Helly Theorem (Compact Families)**: for any closed convex set `K` and any
arbitrary family `F` of compact convex sets in a Hausdorff `d`-dimensional real vector space,
`K ∩ ⋂ i, F i` is nonempty if and only if `K ∩ ⋂ i ∈ J, F i` is nonempty for every finite
subfamily `J` of size at most `d + 1`. -/
theorem klee_relativeHelly_compact {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] [T2Space E] {d : ℕ}
    (hd : Module.finrank ℝ E = d) (K : Set E) (hK : Convex ℝ K) (hKcl : IsClosed K)
    (F : ι → Set E) (hconv : ∀ i, Convex ℝ (F i)) (hcomp : ∀ i, IsCompact (F i)) :
    (K ∩ ⋂ i, F i).Nonempty ↔
      ∀ J : Finset ι, J.card ≤ d + 1 → (K ∩ ⋂ i ∈ J, F i).Nonempty := by
  constructor
  · rintro ⟨x, hxK, hxF⟩ J _
    exact ⟨x, hxK, Set.mem_iInter₂.mpr fun i _ ↦ Set.mem_iInter.mp hxF i⟩
  · intro hinter
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
    · have h0 := hinter ∅ (by simp)
      simpa using h0
    · have hG : (⋂ i, (K ∩ F i)).Nonempty := by
        refine helly_compact_convexIntersection' hd (fun i ↦ K ∩ F i)
          (fun i ↦ hK.inter (hconv i)) (fun i ↦ (hcomp i).inter_left hKcl) fun J hJ ↦ ?_
        obtain ⟨x, hxK, hxJ⟩ := hinter J hJ
        exact ⟨x, Set.mem_iInter₂.mpr fun i hi ↦ ⟨hxK, Set.mem_iInter₂.mp hxJ i hi⟩⟩
      rcases hG with ⟨x, hx⟩
      refine ⟨x, (Set.mem_iInter.mp hx i₀).1, Set.mem_iInter.mpr fun i ↦ (Set.mem_iInter.mp hx i).2⟩

end VincensiniKlee

/-! ### Section 4: Jung's Circumradius Theorem & Rado's Centerpoint Theorem -/

section JungRado

/-- **Jung's Circumradius Theorem** in `EuclideanSpace ℝ (Fin d)`: every nonempty bounded subset
`A` is contained in a closed ball of radius `√(d / (2 (d + 1))) * diam A`. -/
theorem jung_circumradius_bound {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : A.Nonempty) (hbdd : Bornology.IsBounded A) :
    ∃ c : EuclideanSpace ℝ (Fin d),
      A ⊆ Metric.closedBall c (Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1))) * Metric.diam A) := by
  refine ⟨Metric.circumcenter hA hbdd, ?_⟩
  simpa [finrank_euclideanSpace_fin] using Metric.subset_closedBall_circumcenter_jung hA hbdd

/-- Finite-set corollary of Jung's circumradius theorem in `EuclideanSpace ℝ (Fin d)`. -/
theorem jung_circumradius_bound_finite {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : S.Nonempty) :
    ∃ c : EuclideanSpace ℝ (Fin d),
      ∀ x ∈ S, dist x c ≤
        Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
          Metric.diam (S : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨c, hc⟩ :=
    jung_circumradius_bound (Finset.coe_nonempty.mpr hS) (Finset.finite_toSet S).isBounded
  exact ⟨c, fun x hx ↦ by simpa [Metric.mem_closedBall] using hc hx⟩

/-- A point `c` in a real affine space `P` over `V` is an **affine centerpoint** of a finite
family `f : I → P` if every closed affine half-space `{y | φ c ≤ φ y}` contains at least a
`(dim V + 1)⁻¹`-fraction of the indices `I` (formulated cardinal-theoretically so it applies in
arbitrary dimension). -/
def IsAffineCenterpoint {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {I : Type*} [Fintype I] (f : I → P) (c : P) : Prop :=
  ∀ φ : P →ᵃ[ℝ] ℝ,
    (Fintype.card I : Cardinal) ≤
      (Module.rank ℝ V + 1) * (Nat.card {i : I // φ c ≤ φ (f i)} : Cardinal)

/-- Definitional equality for `IsAffineCenterpoint`. -/
theorem isAffineCenterpoint_def {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {I : Type*} [Fintype I] (f : I → P) (c : P) :
    IsAffineCenterpoint f c =
      ∀ φ : P →ᵃ[ℝ] ℝ,
        (Fintype.card I : Cardinal) ≤
          (Module.rank ℝ V + 1) * (Nat.card {i : I // φ c ≤ φ (f i)} : Cardinal) := by
  rfl

/-- Characterization of `IsAffineCenterpoint`. -/
@[grind =]
theorem isAffineCenterpoint_iff {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {I : Type*} [Fintype I] {f : I → P} {c : P} :
    IsAffineCenterpoint f c ↔
      ∀ φ : P →ᵃ[ℝ] ℝ,
        (Fintype.card I : Cardinal) ≤
          (Module.rank ℝ V + 1) * (Nat.card {i : I // φ c ≤ φ (f i)} : Cardinal) :=
  Iff.rfl

/-- Finite-dimensional `Finset.filter` characterization of `IsAffineCenterpoint` in a real affine
space `P` over a `d`-dimensional vector space `V`. -/
theorem isAffineCenterpoint_iff_card_filter {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddTorsor V P] {I : Type*} [Fintype I] {d : ℕ}
    (hd : Module.finrank ℝ V = d) {f : I → P} {c : P} :
    IsAffineCenterpoint f c ↔
      ∀ φ : P →ᵃ[ℝ] ℝ,
        Fintype.card I ≤ (d + 1) * (Finset.univ.filter fun i ↦ φ c ≤ φ (f i)).card := by
  classical
  have hrank : Module.rank ℝ V = (d : Cardinal) := by
    rw [← hd, Module.finrank_eq_rank]
  simp only [isAffineCenterpoint_iff, hrank]
  refine forall_congr' fun φ ↦ ?_
  have hnat : Nat.card {i : I // φ c ≤ φ (f i)} =
      (Finset.univ.filter fun i ↦ φ c ≤ φ (f i)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hnat]
  norm_cast

/-- On a real vector space `E`, `IsAffineCenterpoint` coincides with `Convex.IsCenterpoint`. -/
private lemma isAffineCenterpoint_iff_convexIsCenterpoint {E I : Type*} [AddCommGroup E]
    [Module ℝ E] [Fintype I] {f : I → E} {c : E} :
    IsAffineCenterpoint f c ↔ Convex.IsCenterpoint f c := by
  rw [isAffineCenterpoint_iff, Convex.isCenterpoint_iff]
  constructor
  · intro h φ
    exact h φ.toAffineMap
  · intro h φ
    have heq : {i : I // φ c ≤ φ (f i)} = {i : I // φ.linear c ≤ φ.linear (f i)} := by
      congr 1
      ext i
      have hsub : φ.linear (f i) - φ.linear c = φ (f i) - φ c := by
        simpa [vsub_eq_sub, map_sub] using φ.linear_apply_vsub (f i) c
      constructor <;> intro hle <;> linarith
    simpa only [heq] using h φ.linear

section

universe u₁ u₂ u₃ u₄ u₅

/-- Transport of `IsAffineCenterpoint` along an affine equivalence `e : P₁ ≃ᵃ[ℝ] P₂`. -/
theorem IsAffineCenterpoint.map_affineEquiv {V₁ : Type u₁} {P₁ : Type u₂} {V₂ : Type u₃}
    {P₂ : Type u₄} {I : Type u₅}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂] [Fintype I]
    (e : P₁ ≃ᵃ[ℝ] P₂) {f : I → P₁} {c : P₁} (hc : IsAffineCenterpoint f c) :
    IsAffineCenterpoint (e ∘ f) (e c) := by
  rw [isAffineCenterpoint_iff]
  intro φ
  have h0 := Cardinal.lift_le.{u₃, u₁}.mpr (hc (φ.comp e.toAffineMap))
  refine Cardinal.lift_le.{u₁, u₃}.mp ?_
  simpa only [Cardinal.lift_natCast, Cardinal.lift_mul, Cardinal.lift_add, Cardinal.lift_one,
    e.linear.lift_rank_eq, Function.comp_apply, AffineMap.comp_apply,
    AffineEquiv.coe_toAffineMap] using h0

end

/-- Affine-equivalence invariance of `IsAffineCenterpoint`. -/
theorem isAffineCenterpoint_map_affineEquiv_iff {V₁ P₁ V₂ P₂ I : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂] [Fintype I]
    (e : P₁ ≃ᵃ[ℝ] P₂) (f : I → P₁) (c : P₁) :
    IsAffineCenterpoint (e ∘ f) (e c) ↔ IsAffineCenterpoint f c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_affineEquiv e⟩
  have hcomp : e.symm ∘ (e ∘ f) = f := by
    ext i
    simp
  simpa only [hcomp, e.symm_apply_apply] using h.map_affineEquiv e.symm

/-- **Rado's Centerpoint Theorem**: every nonempty finite family `f : I → E` in a
`d`-dimensional real vector space admits an affine centerpoint lying in
`convexHull ℝ (Set.range f)`. -/
theorem rado_centerpoint_exists {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [Nonempty I] (f : I → E) :
    ∃ c ∈ convexHull ℝ (Set.range f), IsAffineCenterpoint f c := by
  obtain ⟨c, hc_hull, hc_cp⟩ := Convex.exists_mem_convexHull_isCenterpoint f
  exact ⟨c, hc_hull, isAffineCenterpoint_iff_convexIsCenterpoint.mpr hc_cp⟩

/-- **Rado's Centerpoint Theorem in a General Real Affine Space**: every finite family
`f : I → P` in a finite-dimensional real affine space `P` over `V` admits an affine centerpoint. -/
theorem rado_centerpoint_exists_torsor {V P I : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddTorsor V P] [Fintype I] (f : I → P) :
    ∃ c : P, IsAffineCenterpoint f c := by
  let p₀ : P := Classical.arbitrary P
  let e : V ≃ᵃ[ℝ] P := AffineEquiv.vaddConst ℝ p₀
  obtain ⟨v, hv⟩ := Convex.exists_isCenterpoint (e.symm ∘ f)
  have hv' : IsAffineCenterpoint (e.symm ∘ f) v :=
    isAffineCenterpoint_iff_convexIsCenterpoint.mpr hv
  refine ⟨e v, ?_⟩
  have hcomp : e ∘ (e.symm ∘ f) = f := by
    ext i
    simp
  simpa [hcomp] using hv'.map_affineEquiv e

/-- Sharp `(d + 1)⁻¹`-depth inequality for an affine centerpoint in a `d`-dimensional real affine
space `P`. -/
theorem centerpoint_depth_inv_dim_add_one {V P I : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddTorsor V P] [Fintype I] {d : ℕ}
    (hd : Module.finrank ℝ V = d) {f : I → P} {c : P} (hc : IsAffineCenterpoint f c)
    (φ : P →ᵃ[ℝ] ℝ) :
    (Fintype.card I : ℝ) / ((d : ℝ) + 1) ≤
      ((Finset.univ.filter fun i ↦ φ c ≤ φ (f i)).card : ℝ) := by
  classical
  have hnat := (isAffineCenterpoint_iff_card_filter hd).mp hc φ
  have hreal : (Fintype.card I : ℝ) ≤
      ((d : ℝ) + 1) * ((Finset.univ.filter fun i ↦ φ c ≤ φ (f i)).card : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  linarith

/-- The `(d + 2)⁻¹`-depth corollary of Rado's centerpoint theorem in a `d`-dimensional real
affine space `P`. -/
theorem centerpoint_depth_inv_dim_add_two {V P I : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddTorsor V P] [Fintype I] {d : ℕ}
    (hd : Module.finrank ℝ V = d) {f : I → P} {c : P} (hc : IsAffineCenterpoint f c)
    (φ : P →ᵃ[ℝ] ℝ) :
    (Fintype.card I : ℝ) / ((d : ℝ) + 2) ≤
      ((Finset.univ.filter fun i ↦ φ c ≤ φ (f i)).card : ℝ) := by
  have h1 := centerpoint_depth_inv_dim_add_one hd hc φ
  have hle : (Fintype.card I : ℝ) / ((d : ℝ) + 2) ≤ (Fintype.card I : ℝ) / ((d : ℝ) + 1) := by
    gcongr
    linarith
  exact hle.trans h1

end JungRado

/-! ### Section 5: Carathéodory's `(d + 1)`-Point & Steinitz's `(2d)`-Point Theorems -/

section CaratheodorySteinitz

/-- **Carathéodory's Theorem** in a `d`-dimensional real vector space: every point in
`convexHull ℝ S` lies in the convex hull of an affinely independent finite subset `T ⊆ S` of
cardinality at most `d + 1`. -/
theorem caratheodory_convexHull_card_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d)
    {S : Set E} {x : E} (hx : x ∈ convexHull ℝ S) :
    ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ d + 1 ∧
      AffineIndependent ℝ ((↑) : T → E) ∧ x ∈ convexHull ℝ (T : Set E) := by
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion] at hx
  rcases hx with ⟨T, hTsub, hind, hxT⟩
  have hcard : T.card ≤ d + 1 := by
    have hle : Fintype.card T ≤ Module.finrank ℝ E + 1 :=
      (AffineIndependent.card_le_finrank_succ hind).trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [hd] using hle
  exact ⟨T, hTsub, hcard, hind, hxT⟩

/-- **Carathéodory's Theorem** in `EuclideanSpace ℝ (Fin d)`. -/
theorem caratheodory_convexHull_card_le_euclidean {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ S) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧
      T.card ≤ d + 1 ∧ AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) ∧
      x ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))) :=
  caratheodory_convexHull_card_le (finrank_euclideanSpace_fin (𝕜 := ℝ)) hx

/-- **Steinitz's `(2d)`-Point Interior Theorem**: in a nontrivial (`d ≥ 1`) `d`-dimensional real
normed space, every point in `interior (convexHull ℝ S)` already lies in
`interior (convexHull ℝ (T : Set E))` for some finite subset `T ⊆ S` with `T.card ≤ 2 * d`. -/
theorem steinitz_interior_convexHull_card_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d) (hd1 : 1 ≤ d)
    {S : Set E} {x : E} (hx : x ∈ interior (convexHull ℝ S)) :
    ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ 2 * d ∧
      x ∈ interior (convexHull ℝ (T : Set E)) := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  simpa [hd] using Convex.steinitz_interior hx

/-- **Steinitz's `(2d)`-Point Interior Theorem** in `EuclideanSpace ℝ (Fin d)` for `d ≥ 1`. -/
theorem steinitz_interior_convexHull_card_le_euclidean {d : ℕ} (hd1 : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (convexHull ℝ S)) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧
      T.card ≤ 2 * d ∧ x ∈ interior (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) :=
  steinitz_interior_convexHull_card_le (finrank_euclideanSpace_fin (𝕜 := ℝ)) hd1 hx

/-- **Sharpness of Steinitz's Theorem**: in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), the `2 d`
vertices of the cross-polytope contain `0` in the interior of their convex hull, whereas no proper
subset does. -/
theorem exists_steinitz_sharpness_crossPolytope {d : ℕ} (hd1 : 1 ≤ d) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = 2 * d ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈
        interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ T : Finset (EuclideanSpace ℝ (Fin d)), T ⊂ S →
        (0 : EuclideanSpace ℝ (Fin d)) ∉
          interior (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) :=
  ⟨Convex.crossPolytopeVertices d, Convex.card_crossPolytopeVertices d,
    Convex.zero_mem_interior_convexHull_crossPolytopeVertices hd1,
    fun _ hT ↦ Convex.zero_notMem_interior_convexHull_of_ssubset_crossPolytopeVertices hT⟩

end CaratheodorySteinitz

/-! ### Section 6: Bárány's Colorful Carathéodory Theorem -/

section Barany

/-- **Bárány's Colorful Carathéodory Theorem** in a `d`-dimensional real vector space: if `d + 1`
color classes `S 0, ..., S d` each contain `x` in their convex hull, then there exists a rainbow
selection `z i ∈ S i` whose range contains `x` in its convex hull. -/
theorem barany_colorfulCaratheodory_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d)
    {S : Fin (d + 1) → Set E} {x : E} (hx : ∀ i, x ∈ convexHull ℝ (S i)) :
    ∃ z : Fin (d + 1) → E, (∀ i, z i ∈ S i) ∧ x ∈ convexHull ℝ (Set.range z) := by
  let e : Fin (Module.finrank ℝ E + 1) ≃ Fin (d + 1) :=
    finCongr (congrArg (· + 1) hd)
  obtain ⟨z', hz'mem, hz'hull⟩ :=
    Convex.colorful_caratheodory (S := S ∘ e) (x := x) fun i ↦ hx (e i)
  refine ⟨z' ∘ e.symm, fun i ↦ ?_, ?_⟩
  · simpa [Function.comp] using hz'mem (e.symm i)
  · have hrange : Set.range (z' ∘ e.symm) = Set.range z' := by
      rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    rwa [hrange]

/-- **Bárány's Colorful Carathéodory Theorem** at the origin in `EuclideanSpace ℝ (Fin d)`. -/
theorem barany_colorfulCaratheodory {d : ℕ}
    {S : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (h0 : ∀ i, (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (S i)) :
    ∃ z : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, z i ∈ S i) ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range z) :=
  barany_colorfulCaratheodory_affine (finrank_euclideanSpace_fin (𝕜 := ℝ)) h0

/-- Arbitrary finite-index version of **Bárány's Colorful Carathéodory Theorem** for any family of
at least `d + 1` color classes in a `d`-dimensional real vector space. -/
theorem barany_colorfulCaratheodory_fintype {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hcard : d + 1 ≤ Fintype.card I) {S : I → Set E} {x : E}
    (hx : ∀ i, x ∈ convexHull ℝ (S i)) :
    ∃ z : I → E, (∀ i, z i ∈ S i) ∧ x ∈ convexHull ℝ (Set.range z) :=
  Convex.colorful_caratheodory_fintype (hd ▸ hcard) hx

end Barany

/-! ### Section 7: Non-Degenerate Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Helper: midpoint of two points lies in the convex hull of any set containing both points. -/
private lemma midpoint_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {a b : E} (ha : a ∈ S) (hb : b ∈ S) :
    ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) ∈ convexHull ℝ S :=
  (convex_convexHull ℝ S) (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hb)
    (by norm_num) (by norm_num) (by norm_num)

/-- Helper: `0` lies in the convex hull of `{v, -v}`. -/
private lemma zero_mem_convexHull_pair_neg {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    (0 : E) ∈ convexHull ℝ ({v, -v} : Set E) := by
  have h0 : (0 : E) = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) := by simp [smul_neg]
  rw [h0]
  exact midpoint_mem_convexHull (by simp) (by simp)

/-- Helper: any convex hull of points on an affine line `α * y 0 + β * y 1 = γ` in `ℝ²` remains on
that affine line. -/
private lemma convexHull_subset_affineLine {S : Set (EuclideanSpace ℝ (Fin 2))} {α β γ : ℝ}
    (hS : ∀ y ∈ S, α * y 0 + β * y 1 = γ) :
    convexHull ℝ S ⊆ {y : EuclideanSpace ℝ (Fin 2) | α * y 0 + β * y 1 = γ} :=
  convexHull_min hS fun y₁ hy₁ y₂ hy₂ a b _ _ hab ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
    calc
      α * (a * y₁ 0 + b * y₂ 0) + β * (a * y₁ 1 + b * y₂ 1)
          = a * (α * y₁ 0 + β * y₁ 1) + b * (α * y₂ 0 + β * y₂ 1) := by ring
      _ = (a + b) * γ := by rw [hy₁, hy₂]; ring
      _ = γ := by rw [hab, one_mul]

/-- Non-degenerate positive witness for **Radon's Partition Theorem** in `ℝ²`: the 4 vertices of
the unit square partition into opposite diagonal pairs `{0, 2}` and `{1, 3}` whose convex hulls
meet at `(1/2, 1/2)`. -/
private theorem exists_radon_witness :
    ∃ (f : Fin 4 → EuclideanSpace ℝ (Fin 2)) (A B : Finset (Fin 4)),
      Function.Injective f ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.Nonempty ∧ B.Nonempty ∧
      (convexHull ℝ (f '' (A : Set (Fin 4))) ∩ convexHull ℝ (f '' (B : Set (Fin 4)))).Nonempty := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let f : Fin 4 → EuclideanSpace ℝ (Fin 2)
    | 0 => 0
    | 1 => e0
    | 2 => e0 + e1
    | 3 => e1
  have hfinj : Function.Injective f := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp [f, e0, e1] at h0 h1 ⊢
  let A : Finset (Fin 4) := {0, 2}
  let B : Finset (Fin 4) := {1, 3}
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1
  have hmA : m ∈ convexHull ℝ (f '' (A : Set (Fin 4))) := by
    have hm_eq : m = (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • (e0 + e1) := by
      simp [m, smul_add]
    rw [hm_eq]
    exact midpoint_mem_convexHull ⟨0, by simp [A], rfl⟩ ⟨2, by simp [A], rfl⟩
  have hmB : m ∈ convexHull ℝ (f '' (B : Set (Fin 4))) :=
    midpoint_mem_convexHull ⟨1, by simp [B], rfl⟩ ⟨3, by simp [B], rfl⟩
  exact ⟨f, A, B, hfinj, by decide, by decide, by decide, by decide, m, hmA, hmB⟩

/-- Non-degenerate positive witness for **Helly's Theorem** in `ℝ²`: 4 distinct closed balls of
radius `2` centered at the 4 vertices of the unit square have nonempty triple and quadruple
intersections. -/
private theorem exists_helly_witness :
    ∃ F : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, Convex ℝ (F i)) ∧ (∀ i, IsCompact (F i)) ∧
      (∀ J : Finset (Fin 4), J.card = 3 → (⋂ i ∈ J, F i).Nonempty) ∧
      (⋂ i, F i).Nonempty := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let c : Fin 4 → EuclideanSpace ℝ (Fin 2)
    | 0 => 0
    | 1 => e0
    | 2 => e0 + e1
    | 3 => e1
  let F : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ Metric.closedBall (c i) 2
  have h0in : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ⋂ i, F i := by
    rw [Set.mem_iInter]
    intro i
    simp only [F, Metric.mem_closedBall, dist_zero_left]
    fin_cases i
    · simp [c]
    · simp [c, e0]
    · have hle : ‖e0 + e1‖ ≤ ‖e0‖ + ‖e1‖ := norm_add_le e0 e1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have he1 : ‖e1‖ = 1 := by simp [e1]
      linarith
    · simp [c, e1]
  refine ⟨F, fun i ↦ convex_closedBall (c i) 2, fun i ↦ isCompact_closedBall (c i) 2, ?_,
    ⟨0, h0in⟩⟩
  intro J _
  exact ⟨0, Set.mem_iInter₂.mpr fun i _ ↦ Set.mem_iInter.mp h0in i⟩

/-- Sharpness counterexample for **Helly's Theorem** in `ℝ²`: 3 compact convex line segments
forming the sides of a triangle meet pairwise, yet have empty triple intersection, showing the
Helly number `d + 1 = 3` cannot be lowered to `2`. -/
theorem exists_not_helly_of_pairwise_inter :
    ∃ F : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, Convex ℝ (F i)) ∧ (∀ i, IsCompact (F i)) ∧
      (∀ i j : Fin 3, (F i ∩ F j).Nonempty) ∧
      (⋂ i, F i) = ∅ := by
  let v0 : EuclideanSpace ℝ (Fin 2) := 0
  let v1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let v2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let F : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))
    | 0 => convexHull ℝ ({v1, v2} : Set (EuclideanSpace ℝ (Fin 2)))
    | 1 => convexHull ℝ ({v0, v2} : Set (EuclideanSpace ℝ (Fin 2)))
    | 2 => convexHull ℝ ({v0, v1} : Set (EuclideanSpace ℝ (Fin 2)))
  have hconv : ∀ i, Convex ℝ (F i) := fun i ↦ by fin_cases i <;> exact convex_convexHull ℝ _
  have hcomp : ∀ i, IsCompact (F i) := fun i ↦ by
    fin_cases i <;>
      exact ((Set.finite_singleton _).union (Set.finite_singleton _)).isCompact_convexHull ℝ
  have hpair : ∀ i j : Fin 3, (F i ∩ F j).Nonempty := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨v1, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨v2, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨v1, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨v2, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨v0, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨v0, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨v1, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨v0, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨v0, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
  have hempty : (⋂ i, F i) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_contra hx
    push Not at hx
    have hsum1 : (1 : ℝ) * x 0 + 1 * x 1 = 1 :=
      convexHull_subset_affineLine (fun y hy ↦ by rcases hy with rfl | rfl <;> simp [v1, v2]) (hx 0)
    have hx0_zero : (1 : ℝ) * x 0 + 0 * x 1 = 0 :=
      convexHull_subset_affineLine (fun y hy ↦ by rcases hy with rfl | rfl <;> simp [v0, v2]) (hx 1)
    have hx1_zero : (0 : ℝ) * x 0 + 1 * x 1 = 0 :=
      convexHull_subset_affineLine (fun y hy ↦ by rcases hy with rfl | rfl <;> simp [v0, v1]) (hx 2)
    linarith
  exact ⟨F, hconv, hcomp, hpair, hempty⟩

/-- Positive and negative witnesses for `HasParallelSubspaceTransversal` in `ℝ²` along the
vertical direction `W = ℝ · e₁`. -/
private theorem exists_parallelTransversal_and_not_witness :
    ∃ (W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (F₁ F₂ : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      Module.finrank ℝ W = 1 ∧
      HasParallelSubspaceTransversal W F₁ ∧
      ¬ HasParallelSubspaceTransversal W F₂ := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ ({e1} : Set _)
  have he1_ne : e1 ≠ 0 := by
    intro h
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [e1] at hcoord
  have hfinW : Module.finrank ℝ W = 1 := finrank_span_singleton he1_ne
  let F₁ : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))
    | 0 => {0}
    | 1 => {e1}
  let F₂ : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))
    | 0 => {0}
    | 1 => {e0}
  have hpos : HasParallelSubspaceTransversal W F₁ := by
    rw [hasParallelSubspaceTransversal_iff]
    refine ⟨0, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨0, AffineSubspace.self_mem_mk' 0 W, rfl⟩
    · refine ⟨e1, ?_, rfl⟩
      simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
      exact Submodule.subset_span (Set.mem_singleton e1)
  have hneg : ¬ HasParallelSubspaceTransversal W F₂ := by
    rw [hasParallelSubspaceTransversal_iff]
    rintro ⟨x, hx⟩
    rcases hx 0 with ⟨y0, hy0W, hy0F⟩
    rcases hx 1 with ⟨y1, hy1W, hy1F⟩
    have hy0eq : y0 = 0 := by simpa [F₂] using hy0F
    have hy1eq : y1 = e0 := by simpa [F₂] using hy1F
    subst hy0eq; subst hy1eq
    have h0W : (0 : EuclideanSpace ℝ (Fin 2)) - x ∈ W := by
      simpa [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] using hy0W
    have h1W : e0 - x ∈ W := by
      simpa [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] using hy1W
    have he0W : e0 ∈ W := by
      have hsub := W.sub_mem h1W h0W
      simpa using hsub
    rcases Submodule.mem_span_singleton.mp he0W with ⟨_, ha⟩
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ha
    simp [e0, e1] at hcoord
  exact ⟨W, F₁, F₂, hfinW, hpos, hneg⟩

/-- Positive and negative witnesses for `IsAffineCenterpoint` on the standard Euclidean simplex
for `d ≥ 1`. -/
private theorem exists_affineCenterpoint_and_not_witness {d : ℕ} (hd1 : 1 ≤ d) :
    ∃ (f : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (c₁ c₂ : EuclideanSpace ℝ (Fin d)),
      IsAffineCenterpoint f c₁ ∧ ¬ IsAffineCenterpoint f c₂ := by
  refine ⟨Affine.Simplex.stdEuclideanVertices d,
    ((d + 1 : ℝ)⁻¹) • ∑ m : Fin (d + 1), Affine.Simplex.stdEuclideanVertices d m,
    (2 : ℝ) • EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ), ?_, ?_⟩
  · exact isAffineCenterpoint_iff_convexIsCenterpoint.mpr
      (Convex.isCenterpoint_barycenter_stdEuclideanVertices (d := d))
  · exact mt isAffineCenterpoint_iff_convexIsCenterpoint.mp
      (Convex.not_isCenterpoint_two_smul_single_stdEuclideanVertices hd1)

/-- Non-degenerate positive witness for **Bárány's Colorful Carathéodory Theorem** in `ℝ²`: 3
color classes not containing `0`, each with `0` in its convex hull, admit a rainbow triangle
containing `0` in its convex hull. -/
private theorem exists_barany_colorfulCaratheodory_witness :
    ∃ (S : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))) (z : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, (0 : EuclideanSpace ℝ (Fin 2)) ∉ S i) ∧
      (∀ i, (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (S i)) ∧
      (∀ i, z i ∈ S i) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Set.range z) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin 2) := -(e0 + e1)
  let S : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))
    | 0 => {e0, -e0}
    | 1 => {e1, -e1}
    | 2 => {u, -u}
  have hnot0 : ∀ i, (0 : EuclideanSpace ℝ (Fin 2)) ∉ S i := by
    intro i hi
    fin_cases i
    · rcases hi with h | h <;>
        (have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e0] at hc)
    · rcases hi with h | h <;>
        (have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [e1] at hc)
    · rcases hi with h | h <;>
        (have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [u, e0, e1] at hc)
  have h0hull : ∀ i, (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (S i) := fun i ↦ by
    fin_cases i <;> exact zero_mem_convexHull_pair_neg _
  let z : Fin 3 → EuclideanSpace ℝ (Fin 2)
    | 0 => e0
    | 1 => e1
    | 2 => u
  have hzmem : ∀ i, z i ∈ S i := fun i ↦ by fin_cases i <;> simp [S, z]
  have hzhull : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Set.range z) := by
    have hsum : (0 : EuclideanSpace ℝ (Fin 2)) =
        (Finset.univ : Finset (Fin 3)).centerMass (fun _ ↦ (1 / 3 : ℝ)) z := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ (by norm_num [Fin.sum_univ_three])]
      rw [Fin.sum_univ_three]
      simp only [z, u, neg_add, smul_add, smul_neg]
      abel
    rw [hsum]
    exact Finset.centerMass_mem_convexHull _ (fun _ _ ↦ by norm_num)
      (by norm_num [Fin.sum_univ_three]) fun i _ ↦ Set.mem_range_self i
  exact ⟨S, z, hnot0, h0hull, hzmem, hzhull⟩

/-- Negative sharpness counterexample for **Bárány's Colorful Carathéodory Theorem** in `ℝ²`: 2
color classes `{e₀, -e₀}` and `{e₁, -e₁}` each contain `0` in their convex hull, yet no rainbow
selection of size `2` contains `0` in its convex hull, showing `d + 1 = 3` colors cannot be
reduced to `d = 2`. -/
theorem exists_not_barany_of_fewer_colors :
    ∃ S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (S i)) ∧
      ∀ z : Fin 2 → EuclideanSpace ℝ (Fin 2), (∀ i, z i ∈ S i) →
        (0 : EuclideanSpace ℝ (Fin 2)) ∉ convexHull ℝ (Set.range z) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))
    | 0 => {e0, -e0}
    | 1 => {e1, -e1}
  refine ⟨S, fun i ↦ by fin_cases i <;> exact zero_mem_convexHull_pair_neg _, ?_⟩
  intro z hz h0
  have h0sub : z 0 = e0 ∨ z 0 = -e0 := by simpa [S] using hz 0
  have h1sub : z 1 = e1 ∨ z 1 = -e1 := by simpa [S] using hz 1
  have hsub : convexHull ℝ (Set.range z) ⊆
      {y : EuclideanSpace ℝ (Fin 2) | (z 0 0) * y 0 + (z 1 1) * y 1 = 1} :=
    convexHull_subset_affineLine fun _ ⟨i, hi⟩ ↦ by
      subst hi
      fin_cases i
      · rcases h0sub with h | h <;> simp [h, e0]
      · rcases h1sub with h | h <;> simp [h, e1]
  have hcontra := hsub h0
  simp at hcontra

end Witnesses

end PaperLib.Geometry.AffineHellyTverberg
