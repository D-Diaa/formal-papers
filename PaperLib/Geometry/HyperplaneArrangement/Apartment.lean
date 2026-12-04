/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.CovectorComplex.Minors
public import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial
public import PaperLib.Geometry.HyperplaneArrangement.Face

import Mathlib.Tactic.Positivity

/-!
# Apartments and Realizable Covector Complexes of Hyperplane Arrangements

Chambers and apartments of real affine hyperplane arrangements `A : ι → (V →ₗ[ℝ] ℝ) × ℝ` on an
arbitrary real vector space `V`, together with the realizable covector complex
`PaperLib.HyperplaneArrangement.apartmentCovectorComplex` formed by sign vectors of faces
contained in an apartment `K`, its reduced deletion
`PaperLib.HyperplaneArrangement.apartmentReducedComplex` along hyperplanes disjoint from `K`, sign
constancy on disjoint convex regions, and extension of every covector to a full-support tope
under `IsNonzeroAffine A`.

## Main definitions

- `PaperLib.HyperplaneArrangement.IsChamberOf`, `PaperLib.HyperplaneArrangement.IsApartment`:
  chambers of a real affine hyperplane arrangement and apartments (chambers of subarrangements).
- `PaperLib.HyperplaneArrangement.facesInSet`, `PaperLib.HyperplaneArrangement.chambersInSet`:
  subcollections of faces and chambers of `A` contained in a subset `K ⊆ V`.
- `PaperLib.HyperplaneArrangement.apartmentCovectorComplex`,
  `PaperLib.HyperplaneArrangement.apartmentReducedComplex`: the realizable covector complex of
  faces inside an apartment `K` and its deletion along hyperplanes disjoint from `K`.
- `PaperLib.HyperplaneArrangement.coordPlanes`: canonical coordinate-axis arrangement in
  `Fin 2 → ℝ`.

## Main results

- `PaperLib.HyperplaneArrangement.isChamberOf_iff`,
  `PaperLib.HyperplaneArrangement.isApartment_iff`,
  `PaperLib.HyperplaneArrangement.IsApartment.nonempty`,
  `PaperLib.HyperplaneArrangement.IsApartment.convex`,
  `PaperLib.HyperplaneArrangement.IsApartment.isFace_sub`: characterizations and convexity of
  chambers and apartments.
- `PaperLib.HyperplaneArrangement.face_subset_or_disjoint_of_isApartment`,
  `PaperLib.HyperplaneArrangement.signVector_mem_facesInSet_iff`,
  `PaperLib.HyperplaneArrangement.signVector_mem_chambersInSet_iff`: coarsening and sign-vector
  realization in an apartment.
- `PaperLib.HyperplaneArrangement.exists_pos_sub_smul_mem_isApartment`,
  `PaperLib.HyperplaneArrangement.hasFaceSymmetry_signVector_image_of_isApartment`,
  `PaperLib.HyperplaneArrangement.hasStrongElimination_signVector_image_of_convex`: Face Symmetry
  `(FS)` on finite-arrangement apartments and Strong Elimination `(SE)` on arbitrary convex sets.
- `PaperLib.HyperplaneArrangement.covectors_apartmentCovectorComplex_nonempty`,
  `PaperLib.HyperplaneArrangement.covectors_apartmentReducedComplex_nonempty`,
  `PaperLib.HyperplaneArrangement.signVector_const_of_disjoint`,
  `PaperLib.HyperplaneArrangement.exists_sign_const_of_disjoint`,
  `PaperLib.HyperplaneArrangement.isFullSupport_signVector_of_disjoint`,
  `PaperLib.HyperplaneArrangement.exists_isFullSupport_signVector_in_apartment`,
  `PaperLib.HyperplaneArrangement.topes_apartmentCovectorComplex`,
  `PaperLib.HyperplaneArrangement.exists_tope_of_mem_apartmentCovectorComplex`: nonemptiness,
  sign constancy, deletion injectivity, and tope extension under `IsNonzeroAffine A`.
- `PaperLib.HyperplaneArrangement.isApartment_coordPlanes_halfplane`,
  `PaperLib.HyperplaneArrangement.not_isChamberOf_coordPlanes_halfplane`,
  `PaperLib.HyperplaneArrangement.mem_apartmentCovectorComplex_coordPlanes_halfplane_iff`,
  `PaperLib.HyperplaneArrangement.mem_apartmentReducedComplex_coordPlanes_halfplane`,
  `PaperLib.HyperplaneArrangement.not_isApartment_quadrantUnion`,
  `PaperLib.HyperplaneArrangement.topes_apartmentCovectorComplex_zero_empty`: planar examples and
  sharpness of `IsNonzeroAffine`.

## References

* [M. Aguiar and S. Mahajan, *Topics in Hyperplane Arrangements*][aguiar_mahajan_2017],
  American Mathematical Society, 2017, doi:10.1090/surv/226.
* [H.-J. Bandelt, V. Chepoi, and K. Knauer, *COMs: Complexes of Oriented
  Matroids*][bandelt_chepoi_knauer_2018], Journal of Combinatorial Theory, Series A 156 (2018),
  195–237.
* [A. Björner, M. Las Vergnas, B. Sturmfels, N. White, and G. M. Ziegler,
  *Oriented Matroids*][bjorner_om_1993], Cambridge University Press, 1993.
* [J. Tits, *Buildings of Spherical Type and Finite BN-Pairs*][tits_1974],
  Springer, 1974, doi:10.1007/bfb0057391.

## Tags

hyperplane arrangement, apartment, chamber, covector complex, oriented matroid
-/

public section

namespace PaperLib.HyperplaneArrangement

open _root_.HyperplaneArrangement

section ChambersAndApartments

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A subset `K ⊆ V` is a chamber of the real affine hyperplane arrangement `A` if it is a face
of `A` on which every sign vector has full support (no point lies on any hyperplane of `A`). -/
def IsChamberOf (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) : Prop :=
  IsFace A K ∧ ∀ x ∈ K, CovectorComplex.IsFullSupport (signVector A x)

/-- Definitional unfolding of `IsChamberOf A K`. -/
lemma isChamberOf_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) :
    IsChamberOf A K ↔ IsFace A K ∧ ∀ x ∈ K, CovectorComplex.IsFullSupport (signVector A x) :=
  Iff.rfl

/-- A subset `K ⊆ V` is a chamber of `A` if and only if `K = faceOfPoint A x` for some point `x`
whose sign vector has full support. -/
theorem isChamberOf_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) :
    IsChamberOf A K ↔
      ∃ x : V, CovectorComplex.IsFullSupport (signVector A x) ∧ K = faceOfPoint A x := by
  constructor
  · rintro ⟨hF, hfull⟩
    obtain ⟨x, hx⟩ := (isFace_iff_exists_point A K).mp hF
    refine ⟨x, hfull x (hx ▸ self_mem_faceOfPoint A x), hx⟩
  · rintro ⟨x, hfull, rfl⟩
    refine ⟨isFace_faceOfPoint A x, fun y hy i ↦ ?_⟩
    rw [(mem_faceOfPoint_iff A x y).mp hy]
    exact hfull i

/-- Evaluation form of `isChamberOf_iff`: `K` is a chamber of `A` iff `K = faceOfPoint A x` for
some `x` avoiding every affine hyperplane of `A`. -/
theorem isChamberOf_iff_exists_eval (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) :
    IsChamberOf A K ↔ ∃ x : V, (∀ i, eval (A i) x ≠ 0) ∧ K = faceOfPoint A x := by
  rw [isChamberOf_iff]
  refine exists_congr fun x ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  simp [signVector_apply, sign_eq_zero_iff]

/-- Every chamber of `A` is a face of `A`. -/
lemma IsChamberOf.isFace {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V} (hK : IsChamberOf A K) :
    IsFace A K :=
  hK.1

/-- Every chamber of `A` is nonempty. -/
lemma IsChamberOf.nonempty {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V} (hK : IsChamberOf A K) :
    K.Nonempty :=
  hK.1.1

/-- Every chamber of `A` is convex. -/
lemma IsChamberOf.convex {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V} (hK : IsChamberOf A K) :
    Convex ℝ K :=
  hK.1.convex

/-- Every point of a chamber of `A` has a full-support sign vector. -/
lemma IsChamberOf.isFullSupport {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V} (hK : IsChamberOf A K)
    {x : V} (hx : x ∈ K) : CovectorComplex.IsFullSupport (signVector A x) :=
  hK.2 x hx

/-- Every point of a chamber of `A` evaluates nonzero on every hyperplane of `A`. -/
lemma IsChamberOf.eval_ne_zero {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V} (hK : IsChamberOf A K)
    {x : V} (hx : x ∈ K) (i : ι) : eval (A i) x ≠ 0 :=
  fun h0 ↦ hK.2 x hx i (by simp [signVector_apply, h0])

/-- All points of a chamber of `A` share the same sign vector. -/
lemma IsChamberOf.signVector_eq_of_mem {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V}
    (hK : IsChamberOf A K) {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    signVector A x = signVector A y := by
  obtain ⟨x₀, -, rfl⟩ := (isChamberOf_iff A K).mp hK
  exact ((mem_faceOfPoint_iff A x₀ x).mp hx).trans ((mem_faceOfPoint_iff A x₀ y).mp hy).symm

/-- Every hyperplane of `A` is disjoint from every chamber of `A`. -/
lemma IsChamberOf.disjoint_affineHyperplaneSet {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V}
    (hK : IsChamberOf A K) (i : ι) : Disjoint (affineHyperplaneSet (A i)) K :=
  Set.disjoint_left.mpr fun _ hxi hxK ↦
    hK.eval_ne_zero hxK i (sub_eq_zero.mpr (mem_affineHyperplaneSet_iff.mp hxi))

/-- An **apartment** of a real affine hyperplane arrangement `A` is a chamber of some
subarrangement `(A j)_{j ∈ J}` of `A`. -/
def IsApartment (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) : Prop :=
  ∃ J : Set ι, IsChamberOf (fun j : J ↦ A j.1) K

/-- Definitional unfolding of `IsApartment A K`. -/
lemma isApartment_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) :
    IsApartment A K ↔ ∃ J : Set ι, IsChamberOf (fun j : J ↦ A j.1) K :=
  Iff.rfl

/-- Coordinatewise sign characterization of apartments: `K` is an apartment of `A` iff there
exist `J ⊆ ι` and `x ∈ V` avoiding `{H_j | j ∈ J}` such that `K` consists of all points sharing
the signs of `x` on `J`. -/
theorem isApartment_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) :
    IsApartment A K ↔
      ∃ (J : Set ι) (x : V), (∀ j ∈ J, eval (A j) x ≠ 0) ∧
        K = {y : V | ∀ j ∈ J, SignType.sign (eval (A j) y) = SignType.sign (eval (A j) x)} := by
  rw [isApartment_def]
  refine exists_congr fun J ↦ ?_
  rw [isChamberOf_iff_exists_eval]
  refine exists_congr fun x ↦ ?_
  refine and_congr Subtype.forall ?_
  refine Eq.congr_right ?_
  ext y
  simp [mem_faceOfPoint_iff, funext_iff, signVector_apply]

/-- Face-based characterization of `IsApartment`. -/
theorem isApartment_iff_exists_faceOfPoint (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) :
    IsApartment A K ↔
      ∃ (J : Set ι) (x : V), CovectorComplex.IsFullSupport (signVector (fun j : J ↦ A j.1) x) ∧
        K = faceOfPoint (fun j : J ↦ A j.1) x := by
  simp only [isApartment_def, isChamberOf_iff]

/-- Every apartment of `A` is nonempty. -/
lemma IsApartment.nonempty {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V} (hK : IsApartment A K) :
    K.Nonempty :=
  let ⟨_, hJ⟩ := hK
  hJ.nonempty

/-- Every apartment of `A` is convex. -/
lemma IsApartment.convex {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V} (hK : IsApartment A K) :
    Convex ℝ K :=
  let ⟨_, hJ⟩ := hK
  hJ.convex

/-- Every apartment of `A` is a face of some subarrangement `(A j)_{j ∈ J}`. -/
lemma IsApartment.isFace_sub {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V} (hK : IsApartment A K) :
    ∃ J : Set ι, IsFace (fun j : J ↦ A j.1) K :=
  let ⟨J, hJ⟩ := hK
  ⟨J, hJ.isFace⟩

/-- Every chamber of `A` is an apartment of `A` (with `J = Set.univ`). -/
theorem IsChamberOf.isApartment {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V} (hK : IsChamberOf A K) :
    IsApartment A K := by
  rw [isApartment_iff]
  obtain ⟨x, hx, rfl⟩ := (isChamberOf_iff_exists_eval A K).mp hK
  refine ⟨Set.univ, x, fun j _ ↦ hx j, Set.ext fun y ↦ ?_⟩
  simp [mem_faceOfPoint_iff, funext_iff, signVector_apply]

/-- The whole ambient space `Set.univ` is always an apartment of `A` (with `J = ∅`). -/
theorem isApartment_univ (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : IsApartment A Set.univ := by
  rw [isApartment_iff]
  refine ⟨∅, 0, fun _ h ↦ h.elim, ?_⟩
  ext y
  simp

/-- The set of faces of `A` contained in a subset `K ⊆ V`. -/
@[expose] def facesInSet (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) : Set (Face A) :=
  {F : Face A | F.1 ⊆ K}

/-- Definitional unfolding of `facesInSet A K`. -/
lemma facesInSet_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) :
    facesInSet A K = {F : Face A | F.1 ⊆ K} :=
  rfl

/-- Membership characterization for `facesInSet A K`. -/
@[simp, grind =]
lemma mem_facesInSet_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) (F : Face A) :
    F ∈ facesInSet A K ↔ F.1 ⊆ K :=
  Iff.rfl

/-- The set of chambers of `A` (faces whose sign vectors have full support) contained in `K ⊆ V`.
-/
@[expose] def chambersInSet (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) : Set (Face A) :=
  {F : Face A | F.1 ⊆ K ∧ CovectorComplex.IsFullSupport (signOfFace A F)}

/-- Definitional unfolding of `chambersInSet A K`. -/
lemma chambersInSet_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) :
    chambersInSet A K = {F : Face A | F.1 ⊆ K ∧ CovectorComplex.IsFullSupport (signOfFace A F)} :=
  rfl

/-- Membership characterization for `chambersInSet A K`. -/
@[simp, grind =]
lemma mem_chambersInSet_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) (F : Face A) :
    F ∈ chambersInSet A K ↔ F.1 ⊆ K ∧ CovectorComplex.IsFullSupport (signOfFace A F) :=
  Iff.rfl

/-- Every chamber contained in `K` is a face contained in `K`. -/
lemma chambersInSet_subset_facesInSet (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V) :
    chambersInSet A K ⊆ facesInSet A K :=
  fun _ hF ↦ hF.1

/-- A face `F : Face A` is a chamber of `A` iff its sign vector `signOfFace A F` has full
support. -/
theorem isChamberOf_coe_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) :
    IsChamberOf A F.1 ↔ CovectorComplex.IsFullSupport (signOfFace A F) := by
  refine ⟨fun hF ↦ ?_, fun hfull ↦ ⟨F.2, fun x hx ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := F.2.1
    simpa [signOfFace_eq_signVector hx] using hF.isFullSupport hx
  · rwa [← signOfFace_eq_signVector hx]

end ChambersAndApartments

section CoarseningAndAxioms

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every face `F` of `A` is either contained in an apartment `K` or disjoint from `K`. -/
theorem face_subset_or_disjoint_of_isApartment (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) (F : Face A) : F.1 ⊆ K ∨ Disjoint F.1 K := by
  obtain ⟨J, hJ⟩ := hK
  exact subset_or_disjoint_of_comp A (Subtype.val : J → ι) F ⟨K, hJ.isFace⟩

/-- For any point `x` in an apartment `K`, its face `faceAt A x` is contained in `K`. -/
theorem faceAt_subset_of_isApartment (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) {x : V} (hx : x ∈ K) : (faceAt A x).1 ⊆ K := by
  rcases face_subset_or_disjoint_of_isApartment A hK (faceAt A x) with hsub | hdisj
  · exact hsub
  · exact False.elim (Set.disjoint_left.mp hdisj (self_mem_faceOfPoint A x) hx)

/-- Every apartment `K` of `A` is the union of the faces of `A` contained in `K`. -/
theorem isApartment_eq_biUnion_facesInSet (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) : K = ⋃ F ∈ facesInSet A K, F.1 := by
  obtain ⟨J, hJ⟩ := hK
  exact face_eq_biUnion_subfaces A (Subtype.val : J → ι) ⟨K, hJ.isFace⟩

/-- A sign vector lies in `signOfFace A '' facesInSet A K` iff it is realized at some point of
the apartment `K`. -/
theorem signVector_mem_facesInSet_iff {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V}
    (hK : IsApartment A K) (X : ι → SignType) :
    X ∈ signOfFace A '' facesInSet A K ↔ ∃ x ∈ K, signVector A x = X := by
  constructor
  · rintro ⟨F, hFK, rfl⟩
    obtain ⟨x, hx⟩ := F.2.1
    exact ⟨x, hFK hx, (signOfFace_eq_signVector hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨faceAt A x, faceAt_subset_of_isApartment A hK hx, signOfFace_faceAt A x⟩

/-- In an apartment `K`, the sign vectors of faces inside `K` coincide with `{signVector A x |
x ∈ K}`. -/
theorem signOfFace_image_facesInSet_eq {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V}
    (hK : IsApartment A K) : signOfFace A '' facesInSet A K = signVector A '' K := by
  ext X
  exact signVector_mem_facesInSet_iff hK X

/-- A sign vector lies in `signOfFace A '' chambersInSet A K` iff it has full support and is
realized at some point of the apartment `K`. -/
theorem signVector_mem_chambersInSet_iff {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V}
    (hK : IsApartment A K) (X : ι → SignType) :
    X ∈ signOfFace A '' chambersInSet A K ↔
      ∃ x ∈ K, signVector A x = X ∧ CovectorComplex.IsFullSupport X := by
  constructor
  · rintro ⟨F, ⟨hFK, hfull⟩, rfl⟩
    obtain ⟨x, hx⟩ := F.2.1
    exact ⟨x, hFK hx, (signOfFace_eq_signVector hx).symm, hfull⟩
  · rintro ⟨x, hx, rfl, hfull⟩
    refine ⟨faceAt A x, ⟨faceAt_subset_of_isApartment A hK hx, ?_⟩, signOfFace_faceAt A x⟩
    rwa [signOfFace_faceAt]

private lemma sign_neg_real (r : ℝ) : SignType.sign (-r) = -SignType.sign r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [sign_neg h, sign_pos (neg_pos.mpr h)]; rfl
  · simp
  · rw [sign_pos h, sign_neg (neg_lt_zero.mpr h)]

private lemma sign_add_eq_of_abs_lt {a b : ℝ} (ha : a ≠ 0) (hab : |b| < |a|) :
    SignType.sign (a + b) = SignType.sign a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at hab
    rw [sign_neg h, sign_neg (by linarith [(abs_lt.mp hab).2])]
  · rw [abs_of_pos h] at hab
    rw [sign_pos h, sign_pos (by linarith [(abs_lt.mp hab).1])]

/-- Perturbing `x` by a sufficiently small positive multiple `t • v` in a finite arrangement `A`
evaluates to `t * (A i).1 v` where `eval (A i) x = 0`, and preserves `SignType.sign (eval (A i) x)`
where `eval (A i) x ≠ 0`. -/
private lemma exists_pos_forall_eval_sign_eq [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x v : V) :
    ∃ t : ℝ, 0 < t ∧ ∀ i,
      (eval (A i) x = 0 → eval (A i) (x + t • v) = t * (A i).1 v) ∧
      (eval (A i) x ≠ 0 →
        SignType.sign (eval (A i) (x + t • v)) = SignType.sign (eval (A i) x)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let rad : ι → ℝ := fun i ↦
    if eval (A i) x = 0 then 1 else |eval (A i) x| / (|(A i).1 v| + 1)
  let S : Finset ℝ := insert 1 (Finset.univ.image rad)
  let ε : ℝ := S.min' (Finset.insert_nonempty 1 _)
  have hε_pos : 0 < ε := by
    refine (Finset.lt_min'_iff S (Finset.insert_nonempty 1 _)).mpr fun r hr ↦ ?_
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr'
      dsimp only [rad]
      split_ifs with h0
      · exact zero_lt_one
      · exact div_pos (abs_pos.mpr h0) (by positivity)
  refine ⟨ε / 2, half_pos hε_pos, fun i ↦ ⟨fun hxi ↦ ?_, fun hxi ↦ ?_⟩⟩
  · rw [eval_add_smul, hxi, zero_add]
  · have hrad_le : ε ≤ rad i :=
      Finset.min'_le S (rad i)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ i)))
    have ht_lt : ε / 2 < rad i := lt_of_lt_of_le (half_lt_self hε_pos) hrad_le
    have hden : 0 < |(A i).1 v| + 1 := by positivity
    have hrad_eq : rad i = |eval (A i) x| / (|(A i).1 v| + 1) := by simp [rad, hxi]
    have hmul_lt : |(ε / 2) * (A i).1 v| < |eval (A i) x| := by
      have h1 : |(ε / 2) * (A i).1 v| = (ε / 2) * |(A i).1 v| := by
        rw [abs_mul, abs_of_pos (half_pos hε_pos)]
      have h2 : (ε / 2) * |(A i).1 v| ≤ (ε / 2) * (|(A i).1 v| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (half_pos hε_pos).le
      have h3 : (ε / 2) * (|(A i).1 v| + 1) < |eval (A i) x| :=
        (lt_div_iff₀ hden).mp (hrad_eq ▸ ht_lt)
      exact lt_of_le_of_lt (h1 ▸ h2) h3
    rw [eval_add_smul]
    exact sign_add_eq_of_abs_lt hxi hmul_lt

/-- Perturbing `x` slightly away from `y` along `x + t • (x - y)` (`t > 0`) in a finite
arrangement `A` realizes the sign-vector composition `comp (signVector A x) (-signVector A y)`. -/
theorem exists_pos_signVector_add_smul_sub [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x y : V) :
    ∃ t : ℝ, 0 < t ∧
      signVector A (x + t • (x - y)) = CovectorComplex.comp (signVector A x) (-signVector A y) := by
  obtain ⟨t, ht_pos, hstep⟩ := exists_pos_forall_eval_sign_eq A x (x - y)
  refine ⟨t, ht_pos, funext fun i ↦ ?_⟩
  rw [signVector_apply, CovectorComplex.comp_apply, Pi.neg_apply,
    signVector_apply, signVector_apply]
  by_cases hxi : eval (A i) x = 0
  · have hsub : (A i).1 (x - y) = -eval (A i) y := by
      rw [← eval_sub_eq (A i) y x, hxi, zero_sub]
    rw [(hstep i).1 hxi, hsub, mul_neg, sign_neg_real, sign_mul, sign_pos ht_pos, one_mul, hxi]
    simp
  · rw [(hstep i).2 hxi]
    have hsne : SignType.sign (eval (A i) x) ≠ 0 := fun hs ↦ hxi (sign_eq_zero_iff.mp hs)
    simp [hsne]

/-- **Face-symmetry step in an apartment**: for a finite arrangement `A`, an apartment `K`, any
`x ∈ K`, and any `y : V`, there exists `t > 0` such that `x + t • (x - y) ∈ K` and
`signVector A (x + t • (x - y)) = CovectorComplex.comp (signVector A x) (-signVector A y)`. -/
theorem exists_pos_sub_smul_mem_isApartment [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) {x : V} (hx : x ∈ K) (y : V) :
    ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ K ∧
      signVector A (x + t • (x - y)) = CovectorComplex.comp (signVector A x) (-signVector A y) := by
  obtain ⟨t, ht, hsign⟩ := exists_pos_signVector_add_smul_sub A x y
  refine ⟨t, ht, ?_, hsign⟩
  obtain ⟨J, x₀, hfull, rfl⟩ := (isApartment_iff_exists_faceOfPoint A K).mp hK
  rw [mem_faceOfPoint_iff] at hx ⊢
  funext j
  have hj_ne : signVector A x j.1 ≠ 0 := by
    have hxj : signVector (fun j : J ↦ A j.1) x j = signVector (fun j : J ↦ A j.1) x₀ j :=
      congrFun hx j
    change signVector (fun j : J ↦ A j.1) x j ≠ 0
    rw [hxj]
    exact hfull j
  have hcomp := congrFun hsign j.1
  rw [CovectorComplex.comp_apply_of_ne_zero _ hj_ne] at hcomp
  calc signVector (fun j : J ↦ A j.1) (x + t • (x - y)) j
    _ = signVector A (x + t • (x - y)) j.1 := rfl
    _ = signVector A x j.1 := hcomp
    _ = signVector (fun j : J ↦ A j.1) x j := rfl
    _ = signVector (fun j : J ↦ A j.1) x₀ j := congrFun hx j

/-- For any finite arrangement `A` and any apartment `K`, the sign-vector image `signVector A '' K`
satisfies Face Symmetry `(FS)`. -/
theorem hasFaceSymmetry_signVector_image_of_isApartment [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {K : Set V} (hK : IsApartment A K) : CovectorComplex.HasFaceSymmetry (signVector A '' K) := by
  rintro X ⟨x, hx, rfl⟩ Y ⟨y, _, rfl⟩
  obtain ⟨t, -, hmem, hsign⟩ := exists_pos_sub_smul_mem_isApartment A hK hx y
  exact ⟨x + t • (x - y), hmem, hsign⟩

/-- For any (possibly infinite) arrangement `A` and any convex subset `K ⊆ V`, the sign-vector
image `signVector A '' K` satisfies Strong Elimination `(SE)`. -/
theorem hasStrongElimination_signVector_image_of_convex (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : Convex ℝ K) : CovectorComplex.HasStrongElimination (signVector A '' K) := by
  rintro X ⟨x, hx, rfl⟩ Y ⟨y, hy, rfl⟩ e he
  -- Step 1: Construct the convex combination `z ∈ K` canceling `eval (A e)`.
  have hxe_ne : eval (A e) x ≠ 0 := fun h0 ↦ he.2 (by simp [signVector_apply, h0])
  have hye_ne : eval (A e) y ≠ 0 := fun h0 ↦ by
    have he1 := he.1
    rw [signVector_apply, signVector_apply, h0, sign_zero, neg_zero] at he1
    exact he.2 he1
  let a : ℝ := |eval (A e) x|
  let b : ℝ := |eval (A e) y|
  have ha_pos : 0 < a := abs_pos.mpr hxe_ne
  have hb_pos : 0 < b := abs_pos.mpr hye_ne
  let d : ℝ := a + b
  have hd_pos : 0 < d := add_pos ha_pos hb_pos
  have hab_one : b / d + a / d = 1 := by
    dsimp only [d]
    rw [← add_div, add_comm b a, div_self hd_pos.ne']
  let z : V := (b / d) • x + (a / d) • y
  have hzK : z ∈ K := hK hx hy (div_nonneg hb_pos.le hd_pos.le)
    (div_nonneg ha_pos.le hd_pos.le) hab_one
  refine ⟨signVector A z, ⟨z, hzK, rfl⟩, ?_, fun f hf ↦ ?_⟩
  · -- Step 2: Show `signVector A z e = 0`.
    rw [signVector_apply, eval_convex_combo (A e) hab_one]
    have hzero : b * eval (A e) x + a * eval (A e) y = 0 := by
      have hsign_eq := he.1
      rw [signVector_apply, signVector_apply] at hsign_eq
      rcases lt_or_gt_of_ne hxe_ne with hxneg | hxpos
      · have hypos : 0 < eval (A e) y := by
          rw [sign_neg hxneg] at hsign_eq
          exact sign_eq_one_iff.mp (neg_eq_iff_eq_neg.mp hsign_eq.symm)
        dsimp only [a, b]
        rw [abs_of_neg hxneg, abs_of_pos hypos]
        ring
      · have hyneg : eval (A e) y < 0 := by
          rw [sign_pos hxpos] at hsign_eq
          exact sign_eq_neg_one_iff.mp (neg_eq_iff_eq_neg.mp hsign_eq.symm)
        dsimp only [a, b]
        rw [abs_of_pos hxpos, abs_of_neg hyneg]
        ring
    have hev : (b / d) * eval (A e) x + (a / d) * eval (A e) y = 0 := by
      calc (b / d) * eval (A e) x + (a / d) * eval (A e) y
        _ = (b * eval (A e) x + a * eval (A e) y) / d := by ring
        _ = 0 := by rw [hzero, zero_div]
    rw [hev, sign_zero]
  · -- Step 3: Show `signVector A z f = (signVector A x ∘ signVector A y) f` off the separator.
    rw [signVector_apply, eval_convex_combo (A f) hab_one, CovectorComplex.comp_apply,
      signVector_apply, signVector_apply]
    have hbd_pos : 0 < b / d := div_pos hb_pos hd_pos
    have had_pos : 0 < a / d := div_pos ha_pos hd_pos
    rcases lt_trichotomy (eval (A f) x) 0 with hxf_neg | hxf_zero | hxf_pos
    · have hyf_nonpos : eval (A f) y ≤ 0 := by
        by_contra! hyf_pos
        exact hf ⟨by
          rw [signVector_apply, signVector_apply, sign_neg hxf_neg, sign_pos hyf_pos],
          by rw [signVector_apply, sign_neg hxf_neg]; decide⟩
      have hneg : (b / d) * eval (A f) x + (a / d) * eval (A f) y < 0 :=
        add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hbd_pos hxf_neg)
          (mul_nonpos_of_nonneg_of_nonpos had_pos.le hyf_nonpos)
      rw [sign_neg hneg, sign_neg hxf_neg]
      simp
    · rw [hxf_zero, mul_zero, zero_add, sign_mul, sign_pos had_pos, one_mul, sign_zero]
      simp
    · have hyf_nonneg : 0 ≤ eval (A f) y := by
        by_contra! hyf_neg
        exact hf ⟨by
          rw [signVector_apply, signVector_apply, sign_pos hxf_pos, sign_neg hyf_neg]
          decide,
          by rw [signVector_apply, sign_pos hxf_pos]; decide⟩
      have hpos : 0 < (b / d) * eval (A f) x + (a / d) * eval (A f) y :=
        add_pos_of_pos_of_nonneg (mul_pos hbd_pos hxf_pos)
          (mul_nonneg had_pos.le hyf_nonneg)
      rw [sign_pos hpos, sign_pos hxf_pos]
      simp

end CoarseningAndAxioms

section ApartmentComplex

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **apartment covector complex** associated with a finite real affine hyperplane arrangement
`A` and an apartment `K`, whose covectors are the sign vectors of faces of `A` contained in `K`. -/
@[expose] noncomputable def apartmentCovectorComplex [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {K : Set V} (hK : IsApartment A K) : CovectorComplex ι where
  covectors := signOfFace A '' facesInSet A K
  faceSymmetry := by
    rw [signOfFace_image_facesInSet_eq hK]
    exact hasFaceSymmetry_signVector_image_of_isApartment A hK
  strongElimination := by
    rw [signOfFace_image_facesInSet_eq hK]
    exact hasStrongElimination_signVector_image_of_convex A hK.convex

/-- Definitional unfolding of `(apartmentCovectorComplex A hK).covectors`. -/
lemma apartmentCovectorComplex_def [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) :
    (apartmentCovectorComplex A hK).covectors = signOfFace A '' facesInSet A K :=
  rfl

/-- The covector set of `apartmentCovectorComplex A hK` equals `signVector A '' K`. -/
theorem covectors_apartmentCovectorComplex_eq_signVector_image [Finite ι]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V} (hK : IsApartment A K) :
    (apartmentCovectorComplex A hK).covectors = signVector A '' K :=
  signOfFace_image_facesInSet_eq hK

/-- Membership in `apartmentCovectorComplex A hK` characterized via points of `K`. -/
theorem mem_apartmentCovectorComplex_iff [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) (X : ι → SignType) :
    X ∈ apartmentCovectorComplex A hK ↔ ∃ x ∈ K, signVector A x = X :=
  signVector_mem_facesInSet_iff hK X

/-- Every point `x ∈ K` realizes a covector in `apartmentCovectorComplex A hK`. -/
theorem signVector_mem_apartmentCovectorComplex [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) {x : V} (hx : x ∈ K) :
    signVector A x ∈ apartmentCovectorComplex A hK :=
  (mem_apartmentCovectorComplex_iff A hK _).mpr ⟨x, hx, rfl⟩

/-- Every face `F ∈ facesInSet A K` contributes `signOfFace A F` to
`apartmentCovectorComplex A hK`. -/
theorem signOfFace_mem_apartmentCovectorComplex [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) {F : Face A} (hF : F ∈ facesInSet A K) :
    signOfFace A F ∈ apartmentCovectorComplex A hK :=
  ⟨F, hF, rfl⟩

/-- Membership in `apartmentCovectorComplex A hK` characterized via `facesInSet A K`. -/
theorem mem_apartmentCovectorComplex_iff_facesInSet [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {K : Set V} (hK : IsApartment A K) (X : ι → SignType) :
    X ∈ apartmentCovectorComplex A hK ↔ ∃ F ∈ facesInSet A K, signOfFace A F = X :=
  Iff.rfl

/-- The apartment covector complex is always nonempty. -/
theorem covectors_apartmentCovectorComplex_nonempty [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {K : Set V} (hK : IsApartment A K) :
    (apartmentCovectorComplex A hK).covectors.Nonempty :=
  let ⟨x, hx⟩ := hK.nonempty
  ⟨signVector A x, signVector_mem_apartmentCovectorComplex A hK hx⟩

/-- `apartmentCovectorComplex A hK` is an oriented matroid iff some point of `K` lies on every
hyperplane of `A`. -/
theorem isOrientedMatroid_apartmentCovectorComplex_iff [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {K : Set V} (hK : IsApartment A K) :
    (apartmentCovectorComplex A hK).IsOrientedMatroid ↔ ∃ x ∈ K, ∀ i, eval (A i) x = 0 := by
  rw [CovectorComplex.isOrientedMatroid_iff, mem_apartmentCovectorComplex_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  simp [funext_iff, signVector_apply, sign_eq_zero_iff]

/-- `signOfFace A` restricts to a bijection between `facesInSet A K` and the covectors of
`apartmentCovectorComplex A hK`. -/
theorem bijOn_signOfFace_facesInSet [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) :
    Set.BijOn (signOfFace A) (facesInSet A K) (apartmentCovectorComplex A hK).covectors :=
  ⟨fun _ hF ↦ ⟨_, hF, rfl⟩, (signOfFace_injective A).injOn, fun _ hX ↦ hX⟩

/-- The **reduced apartment covector complex**, obtained by deleting from `apartmentCovectorComplex`
every hyperplane of `A` that is disjoint from `K`. -/
@[expose] noncomputable def apartmentReducedComplex [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {K : Set V} (hK : IsApartment A K) :
    CovectorComplex ↥(({i : ι | Disjoint (affineHyperplaneSet (A i)) K})ᶜ) :=
  (apartmentCovectorComplex A hK).delete {i | Disjoint (affineHyperplaneSet (A i)) K}

/-- Definitional unfolding of `apartmentReducedComplex A hK`. -/
lemma apartmentReducedComplex_def [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) :
    apartmentReducedComplex A hK =
      (apartmentCovectorComplex A hK).delete {i | Disjoint (affineHyperplaneSet (A i)) K} :=
  rfl

/-- Membership in `apartmentReducedComplex A hK` characterized via points of `K`. -/
theorem mem_apartmentReducedComplex_iff [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K)
    (Y : ↥(({i : ι | Disjoint (affineHyperplaneSet (A i)) K})ᶜ) → SignType) :
    Y ∈ apartmentReducedComplex A hK ↔
      ∃ x ∈ K,
        signVector (fun i : ↥(({i : ι | Disjoint (affineHyperplaneSet (A i)) K})ᶜ) ↦ A i.1) x =
          Y := by
  rw [apartmentReducedComplex_def, CovectorComplex.mem_delete_iff]
  constructor
  · rintro ⟨X, hX, hYX⟩
    obtain ⟨x, hx, rfl⟩ := (mem_apartmentCovectorComplex_iff A hK X).mp hX
    exact ⟨x, hx, funext fun i ↦ (hYX i).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨signVector A x, signVector_mem_apartmentCovectorComplex A hK hx, fun _ ↦ rfl⟩

/-- Every point `x ∈ K` realizes a covector in `apartmentReducedComplex A hK`. -/
theorem signVector_mem_apartmentReducedComplex [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) {x : V} (hx : x ∈ K) :
    signVector (fun i : ↥(({i : ι | Disjoint (affineHyperplaneSet (A i)) K})ᶜ) ↦ A i.1) x ∈
      apartmentReducedComplex A hK :=
  (mem_apartmentReducedComplex_iff A hK _).mpr ⟨x, hx, rfl⟩

/-- The reduced apartment covector complex is always nonempty. -/
theorem covectors_apartmentReducedComplex_nonempty [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {K : Set V} (hK : IsApartment A K) :
    (apartmentReducedComplex A hK).covectors.Nonempty := by
  rw [apartmentReducedComplex_def, CovectorComplex.delete_eq_restrict,
    CovectorComplex.covectors_restrict_nonempty_iff]
  exact covectors_apartmentCovectorComplex_nonempty A hK

/-- Any hyperplane disjoint from `K` produces a nonzero sign at every point of `K`. -/
theorem signVector_ne_zero_of_disjoint (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V} {i : ι}
    (hdisj : Disjoint (affineHyperplaneSet (A i)) K) {x : V} (hx : x ∈ K) :
    signVector A x i ≠ 0 := by
  intro h0
  rw [signVector_apply, sign_eq_zero_iff, eval_def, sub_eq_zero] at h0
  exact Set.disjoint_left.mp hdisj (mem_affineHyperplaneSet_iff.mpr h0) hx

private lemma false_of_disjoint_of_neg_of_pos {h : (V →ₗ[ℝ] ℝ) × ℝ} {K : Set V}
    (hK : Convex ℝ K) (hdisj : Disjoint (affineHyperplaneSet h) K)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxneg : eval h x < 0) (hypos : 0 < eval h y) :
    False := by
  let d : ℝ := eval h y - eval h x
  have hd : 0 < d := by linarith
  have hab : eval h y / d + (-eval h x) / d = 1 := by
    dsimp only [d]; rw [← add_div, sub_eq_add_neg]; exact div_self hd.ne'
  have hzK := hK hx hy (div_nonneg hypos.le hd.le) (div_nonneg (by linarith) hd.le) hab
  have hz0 : eval h ((eval h y / d) • x + ((-eval h x) / d) • y) = 0 := by
    rw [eval_convex_combo h hab]; ring
  exact Set.disjoint_left.mp hdisj (mem_affineHyperplaneSet_iff.mpr (sub_eq_zero.mp hz0)) hzK

/-- On a convex set `K`, any hyperplane disjoint from `K` takes a single constant nonzero sign
(`1` or `-1`) across all points of `K`. -/
theorem signVector_const_of_disjoint (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V} (hK : Convex ℝ K)
    {i : ι} (hdisj : Disjoint (affineHyperplaneSet (A i)) K) {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    signVector A x i ≠ 0 ∧ signVector A x i = signVector A y i := by
  have hxne : eval (A i) x ≠ 0 :=
    fun h0 ↦ Set.disjoint_left.mp hdisj (mem_affineHyperplaneSet_iff.mpr (sub_eq_zero.mp h0)) hx
  have hyne : eval (A i) y ≠ 0 :=
    fun h0 ↦ Set.disjoint_left.mp hdisj (mem_affineHyperplaneSet_iff.mpr (sub_eq_zero.mp h0)) hy
  refine ⟨signVector_ne_zero_of_disjoint A hdisj hx, ?_⟩
  rcases lt_or_gt_of_ne hxne with hxneg | hxpos <;>
    rcases lt_or_gt_of_ne hyne with hyneg | hypos
  · simp [signVector_apply, hxneg, hyneg]
  · exact False.elim (false_of_disjoint_of_neg_of_pos hK hdisj hx hy hxneg hypos)
  · exact False.elim (false_of_disjoint_of_neg_of_pos hK hdisj hy hx hyneg hxpos)
  · simp [signVector_apply, hxpos, hypos]

/-- On a nonempty convex set `K`, a hyperplane disjoint from `K` takes a single constant value
`s ∈ {1, -1}` at every point of `K`. -/
theorem exists_sign_const_of_disjoint (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V} (hK : Convex ℝ K)
    (hne : K.Nonempty) {i : ι} (hdisj : Disjoint (affineHyperplaneSet (A i)) K) :
    ∃ s : SignType, (s = 1 ∨ s = -1) ∧ ∀ x ∈ K, signVector A x i = s := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨signVector A x₀ i, ?_, fun x hx ↦ (signVector_const_of_disjoint A hK hdisj hx hx₀).2⟩
  rcases SignType.trichotomy (signVector A x₀ i) with h | h | h
  · exact Or.inr h
  · exact False.elim (signVector_ne_zero_of_disjoint A hdisj hx₀ h)
  · exact Or.inl h

/-- If every hyperplane of `A` is disjoint from `K`, then `signVector A x` has full support for
every `x ∈ K`. -/
theorem isFullSupport_signVector_of_disjoint (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hdisj : ∀ i, Disjoint (affineHyperplaneSet (A i)) K) {x : V} (hx : x ∈ K) :
    CovectorComplex.IsFullSupport (signVector A x) :=
  fun i ↦ signVector_ne_zero_of_disjoint A (hdisj i) hx

/-- On the subarrangement of hyperplanes disjoint from `K`, every point of `K` has a full-support
sign vector. -/
theorem isFullSupport_signVector_disjoint_sub (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V)
    {x : V} (hx : x ∈ K) :
    CovectorComplex.IsFullSupport
      (signVector (fun i : {i : ι | Disjoint (affineHyperplaneSet (A i)) K} ↦ A i.1) x) :=
  fun i ↦ signVector_ne_zero_of_disjoint A i.2 hx

/-- Deleting hyperplanes disjoint from `K` acts injectively on the covectors of
`apartmentCovectorComplex A hK` (because every deleted coordinate is constant across `K`). -/
theorem delete_disjoint_injOn_apartmentCovectorComplex [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {K : Set V} (hK : IsApartment A K) :
    Set.InjOn
      (fun (X : ι → SignType) (i : ↥(({i : ι | Disjoint (affineHyperplaneSet (A i)) K})ᶜ)) ↦
        X i.1)
      (apartmentCovectorComplex A hK).covectors := by
  intro X₁ hX₁ X₂ hX₂ hEq
  obtain ⟨x₁, hx₁, rfl⟩ := (mem_apartmentCovectorComplex_iff A hK X₁).mp hX₁
  obtain ⟨x₂, hx₂, rfl⟩ := (mem_apartmentCovectorComplex_iff A hK X₂).mp hX₂
  funext i
  by_cases hi : Disjoint (affineHyperplaneSet (A i)) K
  · exact (signVector_const_of_disjoint A hK.convex hi hx₁ hx₂).2
  · exact congrFun hEq ⟨i, hi⟩

private lemma exists_forall_linearMap_ne_zero [Finite ι] (f : ι → V →ₗ[ℝ] ℝ)
    (hf : ∀ i, f i ≠ 0) : ∃ v : V, ∀ i, f i v ≠ 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have aux : ∀ s : Finset ι, ∃ v : V, ∀ i ∈ s, f i v ≠ 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert a s ha ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w : V, f a w ≠ 0 := by
        by_contra h
        push Not at h
        exact hf a (LinearMap.ext h)
      let bad : Finset ℝ := (insert a s).image (fun b ↦ -(f b v) / (f b w))
      obtain ⟨t, -, ht⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ bad
      refine ⟨v + t • w, fun b hb ↦ ?_⟩
      rw [map_add, map_smul, smul_eq_mul]
      by_cases hbw : f b w = 0
      · rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact (hw hbw).elim
        · rw [hbw, mul_zero, add_zero]; exact hv b hbs
      · intro hzero
        exact ht (Finset.mem_image.mpr ⟨b, hb, ((eq_div_iff hbw).mpr (by linarith)).symm⟩)
  obtain ⟨v, hv⟩ := aux Finset.univ
  exact ⟨v, fun i ↦ hv i (Finset.mem_univ i)⟩

/-- Under `IsNonzeroAffine A` and `[Finite ι]`, every point `x` in an apartment `K` can be
perturbed inside `K` to a point `x' ∈ K` whose sign vector has full support and extends
`signVector A x` on all nonzero coordinates. -/
theorem exists_isFullSupport_signVector_in_apartment [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hA : IsNonzeroAffine A) {K : Set V} (hK : IsApartment A K) {x : V} (hx : x ∈ K) :
    ∃ x' ∈ K, CovectorComplex.IsFullSupport (signVector A x') ∧
      ∀ i, signVector A x i ≠ 0 → signVector A x' i = signVector A x i := by
  -- Step 1: Pick a direction `v` avoiding every hyperplane kernel and a small step `t > 0`.
  obtain ⟨v, hv⟩ :=
    exists_forall_linearMap_ne_zero (fun i ↦ (A i).1) ((isNonzeroAffine_def A).mp hA)
  obtain ⟨t, ht_pos, hstep⟩ := exists_pos_forall_eval_sign_eq A x v
  refine ⟨x + t • v, ?_, fun i ↦ ?_, fun i hxi ↦ ?_⟩
  · -- Step 2: Show `x + t • v` remains in the defining subarrangement chamber `K`.
    obtain ⟨J, x₀, hfull, rfl⟩ := (isApartment_iff_exists_faceOfPoint A K).mp hK
    rw [mem_faceOfPoint_iff] at hx ⊢
    funext j
    have hxj : signVector (fun j : J ↦ A j.1) x j = signVector (fun j : J ↦ A j.1) x₀ j :=
      congrFun hx j
    have hne : eval (A j.1) x ≠ 0 := fun h0 ↦
      hfull j (by rw [← hxj, signVector_apply, h0, sign_zero])
    calc signVector (fun j : J ↦ A j.1) (x + t • v) j
      _ = SignType.sign (eval (A j.1) (x + t • v)) := rfl
      _ = SignType.sign (eval (A j.1) x) := (hstep j.1).2 hne
      _ = signVector (fun j : J ↦ A j.1) x j := rfl
      _ = signVector (fun j : J ↦ A j.1) x₀ j := hxj
  · -- Step 3: Verify full support and preservation of nonzero coordinates.
    rw [signVector_apply]
    by_cases hxi : eval (A i) x = 0
    · rw [(hstep i).1 hxi]
      intro h0
      rw [sign_eq_zero_iff, mul_eq_zero] at h0
      exact h0.elim (fun h ↦ ht_pos.ne' h) (hv i)
    · rw [(hstep i).2 hxi]
      exact fun hs ↦ hxi (sign_eq_zero_iff.mp hs)
  · have hxe : eval (A i) x ≠ 0 := fun h0 ↦ hxi (by simp [signVector_apply, h0])
    rw [signVector_apply, signVector_apply, (hstep i).2 hxe]

/-- The topes of `apartmentCovectorComplex A hK` are precisely the sign vectors of chambers of `A`
contained in `K`. -/
theorem topes_apartmentCovectorComplex [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) :
    (apartmentCovectorComplex A hK).topes = signOfFace A '' chambersInSet A K := by
  ext X
  rw [CovectorComplex.mem_topes_iff, mem_apartmentCovectorComplex_iff,
    signVector_mem_chambersInSet_iff hK]
  exact ⟨fun ⟨⟨x, hx, hX⟩, hfull⟩ ↦ ⟨x, hx, hX, hfull⟩,
    fun ⟨x, hx, hX, hfull⟩ ↦ ⟨⟨x, hx, hX⟩, hfull⟩⟩

/-- `signOfFace A` restricts to a bijection between `chambersInSet A K` and the topes of
`apartmentCovectorComplex A hK`. -/
theorem bijOn_signOfFace_chambersInSet [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {K : Set V}
    (hK : IsApartment A K) :
    Set.BijOn (signOfFace A) (chambersInSet A K) (apartmentCovectorComplex A hK).topes := by
  rw [topes_apartmentCovectorComplex]
  exact ⟨fun _ hF ↦ ⟨_, hF, rfl⟩, (signOfFace_injective A).injOn, fun _ hX ↦ hX⟩

/-- Under `IsNonzeroAffine A`, every covector in `apartmentCovectorComplex A hK` is extended by
a full-support tope in `(apartmentCovectorComplex A hK).topes`. -/
theorem exists_tope_of_mem_apartmentCovectorComplex [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hA : IsNonzeroAffine A) {K : Set V} (hK : IsApartment A K) {X : ι → SignType}
    (hX : X ∈ apartmentCovectorComplex A hK) :
    ∃ T ∈ (apartmentCovectorComplex A hK).topes, ∀ i, X i = 0 ∨ X i = T i := by
  obtain ⟨x, hx, rfl⟩ := (mem_apartmentCovectorComplex_iff A hK X).mp hX
  obtain ⟨x', hx', hfull, hext⟩ := exists_isFullSupport_signVector_in_apartment hA hK hx
  refine ⟨signVector A x',
    ⟨signVector_mem_apartmentCovectorComplex A hK hx', hfull⟩, fun i ↦ ?_⟩
  by_cases hi : signVector A x i = 0
  · exact Or.inl hi
  · exact Or.inr (hext i hi).symm

/-- Under `IsNonzeroAffine A`, the topes of `apartmentCovectorComplex A hK` are precisely its
conformal-maximal covectors. -/
theorem mem_topes_apartmentCovectorComplex_iff_maximal [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hA : IsNonzeroAffine A) {K : Set V} (hK : IsApartment A K) (X : ι → SignType) :
    X ∈ (apartmentCovectorComplex A hK).topes ↔
      X ∈ apartmentCovectorComplex A hK ∧
        ∀ Y ∈ apartmentCovectorComplex A hK, (∀ i, X i = 0 ∨ X i = Y i) → Y = X := by
  constructor
  · rintro ⟨hX, hfull⟩
    refine ⟨hX, fun Y _ hle ↦ funext fun i ↦ ?_⟩
    exact ((hle i).resolve_left (hfull i)).symm
  · rintro ⟨hX, hmax⟩
    obtain ⟨T, hT, hle⟩ := exists_tope_of_mem_apartmentCovectorComplex hA hK hX
    exact hmax T hT.1 hle ▸ hT

/-- Under `IsNonzeroAffine A` and `[Finite ι]`, every apartment contains at least one chamber of
`A` (and the tope set of `apartmentCovectorComplex A hK` is nonempty). -/
theorem topes_apartmentCovectorComplex_nonempty [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hA : IsNonzeroAffine A) {K : Set V} (hK : IsApartment A K) :
    (apartmentCovectorComplex A hK).topes.Nonempty := by
  obtain ⟨X, hX⟩ := covectors_apartmentCovectorComplex_nonempty A hK
  obtain ⟨T, hT, -⟩ := exists_tope_of_mem_apartmentCovectorComplex hA hK hX
  exact ⟨T, hT⟩

/-- Under `IsNonzeroAffine A` and `[Finite ι]`, every apartment `K` contains at least one chamber
of `A`. -/
theorem chambersInSet_nonempty_of_isNonzeroAffine [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hA : IsNonzeroAffine A) {K : Set V} (hK : IsApartment A K) : (chambersInSet A K).Nonempty := by
  obtain ⟨T, hT⟩ := topes_apartmentCovectorComplex_nonempty hA hK
  rw [topes_apartmentCovectorComplex] at hT
  obtain ⟨F, hF, -⟩ := hT
  exact ⟨F, hF⟩

/-- Under `IsNonzeroAffine A`, every covector in `apartmentReducedComplex A hK` is extended by a
full-support tope of `apartmentReducedComplex A hK`. -/
theorem exists_tope_of_mem_apartmentReducedComplex [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hA : IsNonzeroAffine A) {K : Set V} (hK : IsApartment A K)
    {Y : ↥(({i : ι | Disjoint (affineHyperplaneSet (A i)) K})ᶜ) → SignType}
    (hY : Y ∈ apartmentReducedComplex A hK) :
    ∃ T ∈ (apartmentReducedComplex A hK).topes, ∀ i, Y i = 0 ∨ Y i = T i := by
  obtain ⟨x, hx, rfl⟩ := (mem_apartmentReducedComplex_iff A hK Y).mp hY
  obtain ⟨x', hx', hfull, hext⟩ := exists_isFullSupport_signVector_in_apartment hA hK hx
  refine ⟨signVector (fun i : ↥(({i : ι | Disjoint (affineHyperplaneSet (A i)) K})ᶜ) ↦ A i.1)
    x', ⟨signVector_mem_apartmentReducedComplex A hK hx', fun i ↦ hfull i.1⟩,
    fun i ↦ ?_⟩
  by_cases hi : signVector A x i.1 = 0
  · exact Or.inl hi
  · exact Or.inr (hext i.1 hi).symm

/-- Under `IsNonzeroAffine A` and `[Finite ι]`, `apartmentReducedComplex A hK` has nonempty tope
set. -/
theorem topes_apartmentReducedComplex_nonempty [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hA : IsNonzeroAffine A) {K : Set V} (hK : IsApartment A K) :
    (apartmentReducedComplex A hK).topes.Nonempty := by
  obtain ⟨Y, hY⟩ := covectors_apartmentReducedComplex_nonempty A hK
  obtain ⟨T, hT, -⟩ := exists_tope_of_mem_apartmentReducedComplex hA hK hY
  exact ⟨T, hT⟩

end ApartmentComplex

section Examples

/-- The canonical two-coordinate-axis arrangement `x₀ = 0, x₁ = 0` in `Fin 2 → ℝ`. -/
@[expose] def coordPlanes : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i, 0)

/-- Definitional unfolding of `coordPlanes`. -/
lemma coordPlanes_def :
    coordPlanes = fun i ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i, 0) :=
  rfl

/-- Signed evaluation of `coordPlanes i` at `x` is the coordinate `x i`. -/
@[simp, grind =]
lemma eval_coordPlanes (i : Fin 2) (x : Fin 2 → ℝ) : eval (coordPlanes i) x = x i := by
  simp [coordPlanes_def, eval_def]

/-- The coordinate-axis arrangement `coordPlanes` consists of nonzero affine functionals. -/
theorem isNonzeroAffine_coordPlanes : IsNonzeroAffine coordPlanes := by
  rw [isNonzeroAffine_def]
  intro i h
  have hv := LinearMap.congr_fun h (Pi.single i (1 : ℝ))
  simp [coordPlanes_def, Pi.single_eq_same] at hv

/-- The open right half-plane `{x : Fin 2 → ℝ | 0 < x 0}` is an apartment of `coordPlanes`
(for the subarrangement `{0}`). -/
theorem isApartment_coordPlanes_halfplane :
    IsApartment coordPlanes {x : Fin 2 → ℝ | 0 < x 0} := by
  rw [isApartment_iff]
  refine ⟨{0}, fun _ ↦ 1, ?_, ?_⟩
  · intro j hj
    rw [Set.mem_singleton_iff.mp hj, eval_coordPlanes]
    exact one_ne_zero
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, eval_coordPlanes, sign_one,
      sign_eq_one_iff]

/-- The open half-plane `{x : Fin 2 → ℝ | 0 < x 0}` is an apartment of `coordPlanes` without being
a chamber of `coordPlanes`, since `(1, 0)` lies on `x₁ = 0`. -/
theorem not_isChamberOf_coordPlanes_halfplane :
    ¬ IsChamberOf coordPlanes {x : Fin 2 → ℝ | 0 < x 0} := by
  intro hC
  have h10 : ![1, 0] ∈ ({x : Fin 2 → ℝ | 0 < x 0} : Set (Fin 2 → ℝ)) := by norm_num
  have hne := hC.eval_ne_zero h10 1
  simp at hne

/-- The covectors of `apartmentCovectorComplex coordPlanes isApartment_coordPlanes_halfplane` are
precisely the sign vectors `X : Fin 2 → SignType` with `X 0 = 1`. -/
theorem mem_apartmentCovectorComplex_coordPlanes_halfplane_iff (X : Fin 2 → SignType) :
    X ∈ apartmentCovectorComplex coordPlanes isApartment_coordPlanes_halfplane ↔ X 0 = 1 := by
  rw [mem_apartmentCovectorComplex_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [signVector_apply, eval_coordPlanes]
    exact sign_pos hx
  · intro hX0
    let y1 : ℝ := if X 1 = 1 then 1 else if X 1 = -1 then -1 else 0
    refine ⟨![1, y1], by norm_num, funext fun i ↦ ?_⟩
    fin_cases i
    · simp [signVector_apply, hX0]
    · rw [signVector_apply, eval_coordPlanes]
      change SignType.sign y1 = X 1
      dsimp only [y1]
      rcases SignType.trichotomy (X 1) with h | h | h <;> simp [h]

/-- The topes of `apartmentCovectorComplex coordPlanes isApartment_coordPlanes_halfplane` are
precisely `![1, 1]` and `![1, -1]`. -/
theorem mem_topes_apartmentCovectorComplex_coordPlanes_halfplane_iff (X : Fin 2 → SignType) :
    X ∈ (apartmentCovectorComplex coordPlanes isApartment_coordPlanes_halfplane).topes ↔
      X 0 = 1 ∧ X 1 ≠ 0 := by
  rw [CovectorComplex.mem_topes_iff, mem_apartmentCovectorComplex_coordPlanes_halfplane_iff,
    CovectorComplex.isFullSupport_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨h0, -, h1⟩; exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨h0, by simp [h0], h1⟩

/-- The first coordinate hyperplane `{x₀ = 0}` is disjoint from the open right half-plane. -/
theorem disjoint_affineHyperplaneSet_coordPlanes_zero :
    Disjoint (affineHyperplaneSet (coordPlanes 0)) {x : Fin 2 → ℝ | 0 < x 0} :=
  Set.disjoint_left.mpr fun x hx0 hxpos ↦ by
    have hx : x 0 = 0 := by simpa [coordPlanes_def] using hx0
    have hgt : 0 < x 0 := hxpos
    linarith

/-- The second coordinate hyperplane `{x₁ = 0}` intersects the open right half-plane. -/
theorem not_disjoint_affineHyperplaneSet_coordPlanes_one :
    ¬ Disjoint (affineHyperplaneSet (coordPlanes 1)) {x : Fin 2 → ℝ | 0 < x 0} := by
  rw [Set.not_disjoint_iff]
  exact ⟨![1, 0], by simp [coordPlanes_def], by norm_num⟩

/-- Every sign assignment on the reduced ground set (which isolates the second coordinate axis)
belongs to `apartmentReducedComplex coordPlanes isApartment_coordPlanes_halfplane`. -/
theorem mem_apartmentReducedComplex_coordPlanes_halfplane
    (Y : ↥(({i : Fin 2 | Disjoint (affineHyperplaneSet (coordPlanes i))
      {x : Fin 2 → ℝ | 0 < x 0}})ᶜ) → SignType) :
    Y ∈ apartmentReducedComplex coordPlanes isApartment_coordPlanes_halfplane := by
  rw [apartmentReducedComplex_def, CovectorComplex.mem_delete_iff]
  have h1mem : (1 : Fin 2) ∈ ({i : Fin 2 |
      Disjoint (affineHyperplaneSet (coordPlanes i)) {x : Fin 2 → ℝ | 0 < x 0}})ᶜ :=
    not_disjoint_affineHyperplaneSet_coordPlanes_one
  refine ⟨fun i ↦ if i = 0 then 1 else Y ⟨1, h1mem⟩,
    (mem_apartmentCovectorComplex_coordPlanes_halfplane_iff _).mpr rfl, fun i ↦ ?_⟩
  have hi1 : i.1 = 1 := by
    by_cases h0 : i.1 = 0
    · have hi0 := i.2
      rw [h0] at hi0
      exact False.elim (hi0 disjoint_affineHyperplaneSet_coordPlanes_zero)
    · exact Fin.ext (by omega)
  have hieq : i = ⟨1, h1mem⟩ := Subtype.ext hi1
  simp [hieq]

/-- The union of the open first and third quadrants in `Fin 2 → ℝ` is not convex. -/
theorem not_convex_quadrantUnion :
    ¬ Convex ℝ {x : Fin 2 → ℝ | (0 < x 0 ∧ 0 < x 1) ∨ (x 0 < 0 ∧ x 1 < 0)} := by
  intro hconv
  have hpos : ![1, 1] ∈ {x : Fin 2 → ℝ | (0 < x 0 ∧ 0 < x 1) ∨ (x 0 < 0 ∧ x 1 < 0)} := by
    left; norm_num
  have hneg : ![-1, -1] ∈ {x : Fin 2 → ℝ | (0 < x 0 ∧ 0 < x 1) ∨ (x 0 < 0 ∧ x 1 < 0)} := by
    right; norm_num
  have hmid := hconv hpos hneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rcases hmid with ⟨h0, -⟩ | ⟨h0, -⟩ <;> norm_num at h0

/-- The union of the open first and third quadrants in `Fin 2 → ℝ` is not an apartment of
`coordPlanes` (since it fails convexity). -/
theorem not_isApartment_quadrantUnion :
    ¬ IsApartment coordPlanes {x : Fin 2 → ℝ | (0 < x 0 ∧ 0 < x 1) ∨ (x 0 < 0 ∧ x 1 < 0)} :=
  fun hK ↦ not_convex_quadrantUnion hK.convex

/-- Sharpness of `IsNonzeroAffine`: for the degenerate arrangement containing a zero-form
hyperplane `((0, 0) : ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ)`, `Set.univ` is an apartment, yet
`apartmentCovectorComplex` has no topes. -/
theorem topes_apartmentCovectorComplex_zero_empty :
    let A : Fin 1 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ := fun _ ↦ (0, 0)
    (apartmentCovectorComplex A (isApartment_univ A)).topes = ∅ := by
  intro A
  ext X
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hT
  rw [CovectorComplex.mem_topes_iff, mem_apartmentCovectorComplex_iff] at hT
  have h0 : X 0 = 0 := by
    obtain ⟨⟨x, -, rfl⟩, -⟩ := hT
    simp [A]
  exact hT.2 0 h0

end Examples

end PaperLib.HyperplaneArrangement
