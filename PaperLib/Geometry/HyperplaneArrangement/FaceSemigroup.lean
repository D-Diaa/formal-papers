/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import PaperLib.Geometry.HyperplaneArrangement.Face

import Mathlib.Tactic.Positivity

/-!
# The Tits Face Semigroup, Affine Chambers, and Projection

Algebraic and geometric theory of the Tits face semigroup on a finite real affine hyperplane
arrangement `A : ι → (V →ₗ[ℝ] ℝ) × ℝ` over an arbitrary real vector space `V` (without assuming
finite-dimensionality of `V`), together with affine chambers, half-space chamber existence,
Tits projection, geometric gate optimality, iterated list projection and move-to-front identities,
and canonical realizations for the Boolean and real braid arrangements, all proved under standard
Lean axioms.

## Main definitions

- `PaperLib.HyperplaneArrangement.faceMul`: the Tits face product `F ∘ G` on a finite arrangement.
- `PaperLib.HyperplaneArrangement.faceAdj`: face adjacency partial order `F ≤ G`.
- `PaperLib.HyperplaneArrangement.IsAffineChamber`,
  `PaperLib.HyperplaneArrangement.AffineChamber`: affine chambers (top-sign-support faces).
- `PaperLib.HyperplaneArrangement.titsProj`, `PaperLib.HyperplaneArrangement.chamberSepSet`,
  `PaperLib.HyperplaneArrangement.chamberSepDist`,
  `PaperLib.HyperplaneArrangement.faceListProj`: Tits projection onto faces, separating hyperplane
  sets/distances, and iterated right-folded list projection.
- `PaperLib.HyperplaneArrangement.booleanArrangement`,
  `PaperLib.HyperplaneArrangement.booleanFaceEquiv`,
  `PaperLib.HyperplaneArrangement.booleanChamberEquiv`: the `d`-dimensional Boolean arrangement and
  its canonical face and chamber bijections.
- `PaperLib.HyperplaneArrangement.braidChamberEquivPerm`,
  `PaperLib.HyperplaneArrangement.braidTwoBlockFace`: canonical bijection between braid chambers
  and permutations `Equiv.Perm (Fin n)` and two-block faces.

## Main results

- `PaperLib.HyperplaneArrangement.exists_pos_convex_combo_signVector`,
  `PaperLib.HyperplaneArrangement.exists_pos_convex_combo_eq_faceMul`,
  `PaperLib.HyperplaneArrangement.faceMul_assoc`, `PaperLib.HyperplaneArrangement.faceMul_self`,
  `PaperLib.HyperplaneArrangement.faceMul_left_regular`,
  `PaperLib.HyperplaneArrangement.faceAdj_iff_faceMul_eq`: geometric realization and left-regular
  band axioms for the Tits face semigroup.
- `PaperLib.HyperplaneArrangement.exists_affineChamber_with_sign`,
  `PaperLib.HyperplaneArrangement.nonempty_affineChamber`: half-space chamber existence.
- `PaperLib.HyperplaneArrangement.chamberSepSet_titsProj_subset`,
  `PaperLib.HyperplaneArrangement.chamberSepDist_titsProj_le`,
  `PaperLib.HyperplaneArrangement.eq_titsProj_of_faceAdj_of_chamberSepDist_le`: geometric gate
  optimality and uniqueness of Tits projection.
- `PaperLib.HyperplaneArrangement.titsProj_faceListProj_map_erase`,
  `PaperLib.HyperplaneArrangement.titsProj_faceListProj_eq_moveToFront`,
  `PaperLib.HyperplaneArrangement.titsProj_faceListProj_ofFn_moveToFront`: move-to-front
  identities for iterated Tits projection.
- `PaperLib.HyperplaneArrangement.card_face_booleanArrangement`,
  `PaperLib.HyperplaneArrangement.card_affineChamber_booleanArrangement`,
  `PaperLib.HyperplaneArrangement.booleanChamberEquiv_titsProj`: Boolean face/chamber counts and
  coordinatewise Tits projection.
- `PaperLib.HyperplaneArrangement.card_affineChamber_braidArrangement`,
  `PaperLib.HyperplaneArrangement.braidChamberEquivPerm_titsProj_twoBlock`,
  `PaperLib.HyperplaneArrangement.ofFn_braidChamberEquivPerm_titsProj_twoBlock`: braid chamber
  enumeration and stable two-block Tits projection.

## References

* [K. S. Brown and P. Diaconis, *Random walks and hyperplane arrangements*][brown_diaconis_1998],
  Ann. Probab. **26** (1998), no. 4, 1813–1854, doi:10.1214/aop/1022855884.
* [K. S. Brown, *Semigroups, rings, and Markov chains*][brown_2000],
  J. Theoret. Probab. **13** (2000), 871–938, doi:10.1023/A:1007822931408.
* [M. Aguiar and S. Mahajan, *Topics in Hyperplane Arrangements*][aguiar_mahajan_2017],
  American Mathematical Society, 2017, doi:10.1090/surv/226.
* [J. Tits, *Buildings of Spherical Type and Finite BN-Pairs*][tits_1974],
  Springer, 1974, doi:10.1007/bfb0057391.
* [A. Björner, M. Las Vergnas, B. Sturmfels, N. White, and G. M. Ziegler,
  *Oriented Matroids*][bjorner_om_1993], Cambridge University Press, 1993.

## Tags

hyperplane arrangement, Tits semigroup, left-regular band, affine chamber, Tits projection,
braid arrangement, Boolean arrangement
-/

public section

namespace PaperLib.HyperplaneArrangement

open _root_.HyperplaneArrangement
open scoped Finset

/-! ### Tits face product, left-regular band, and face adjacency -/

section FaceProduct

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For a finite real affine hyperplane arrangement `A` and points `x ∈ F.1`, `y ∈ G.1`, every
sufficiently small positive convex combination `(1 - t) • x + t • y` realizes the Tits product
sign vector of `F` and `G`. -/
theorem exists_pos_convex_combo_signVector [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {F G : Face A} {x y : V} (hx : x ∈ F.1) (hy : y ∈ G.1) :
    ∃ ε > 0, ε < 1 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) ε, ∀ i : ι,
      signVector A ((1 - t) • x + t • y) i =
        if signOfFace A F i ≠ 0 then signOfFace A F i else signOfFace A G i := by
  classical
  have := Fintype.ofFinite ι
  have hFx : signVector A x = signOfFace A F := (signOfFace_eq_signVector hx).symm
  have hGy : signVector A y = signOfFace A G := (signOfFace_eq_signVector hy).symm
  -- Step 1: Choose positive per-hyperplane radii preserving nonzero signs of `x`.
  let rad : ι → ℝ := fun i ↦ match signOfFace A F i with
    | 0 => 1
    | 1 => eval (A i) x / (|eval (A i) y - eval (A i) x| + 1)
    | -1 => (-eval (A i) x) / (|eval (A i) y - eval (A i) x| + 1)
  let S : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image rad)
  have hS_pos : 0 < S.min' (Finset.insert_nonempty _ _) := by
    rw [Finset.lt_min'_iff]; rintro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · norm_num
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr'
      have hxi : SignType.sign (eval (A i) x) = signOfFace A F i := congrFun hFx i
      have hden : 0 < |eval (A i) y - eval (A i) x| + 1 := by positivity
      cases hF : signOfFace A F i with
      | zero => simp [rad, hF]
      | pos =>
        rw [hF, SignType.pos_eq_one, sign_eq_one_iff] at hxi
        simpa [rad, hF] using div_pos hxi hden
      | neg =>
        rw [hF, SignType.neg_eq_neg_one, sign_eq_neg_one_iff] at hxi
        simpa [rad, hF] using div_pos (neg_pos.mpr hxi) hden
  have hS_lt_one : S.min' (Finset.insert_nonempty _ _) < 1 :=
    lt_of_le_of_lt (Finset.min'_le S (1 / 2 : ℝ) (Finset.mem_insert_self _ _)) (by norm_num)
  refine ⟨S.min' (Finset.insert_nonempty _ _), hS_pos, hS_lt_one, fun t ht i ↦ ?_⟩
  have hti : t < rad i := lt_of_lt_of_le ht.2 <| Finset.min'_le S (rad i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ i)))
  have hxi : SignType.sign (eval (A i) x) = signOfFace A F i := congrFun hFx i
  have hyi : SignType.sign (eval (A i) y) = signOfFace A G i := congrFun hGy i
  have hden : 0 < |eval (A i) y - eval (A i) x| + 1 := by positivity
  have hcombo : eval (A i) ((1 - t) • x + t • y) =
      eval (A i) x + t * (eval (A i) y - eval (A i) x) := by
    rw [eval_convex_combo (A i) (sub_add_cancel 1 t)]; ring
  have hmul_le : |t * (eval (A i) y - eval (A i) x)| ≤ t * (|eval (A i) y - eval (A i) x| + 1) := by
    rw [abs_mul, abs_of_pos ht.1]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.1.le
  rw [signVector_apply, hcombo]
  cases hF : signOfFace A F i with
  | zero =>
    have hx0 : eval (A i) x = 0 := sign_eq_zero_iff.mp (hxi.trans hF)
    simp only [SignType.zero_eq_zero, ne_eq, not_true_eq_false, ↓reduceIte, hx0, zero_add, sub_zero]
    rw [← hyi]
    rcases lt_trichotomy (eval (A i) y) 0 with hlt | heq | hgt
    · rw [sign_neg (mul_neg_of_pos_of_neg ht.1 hlt), sign_neg hlt]
    · simp [heq]
    · rw [sign_pos (mul_pos ht.1 hgt), sign_pos hgt]
  | pos =>
    have hbd : |t * (eval (A i) y - eval (A i) x)| < eval (A i) x :=
      lt_of_le_of_lt hmul_le ((lt_div_iff₀ hden).mp (by simpa [rad, hF] using hti))
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
    rw [SignType.pos_eq_one, sign_eq_one_iff]; linarith [(abs_lt.mp hbd).1]
  | neg =>
    have hbd : |t * (eval (A i) y - eval (A i) x)| < -eval (A i) x :=
      lt_of_le_of_lt hmul_le ((lt_div_iff₀ hden).mp (by simpa [rad, hF] using hti))
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
    rw [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]; linarith [(abs_lt.mp hbd).2]

/-- The Tits product sign vector of two faces `F` and `G` of a finite arrangement `A` is realized
by a face of `A`. -/
theorem isFace_faceMul_sign [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F G : Face A) :
    IsFace A (faceOfSign A (fun i ↦
      if signOfFace A F i ≠ 0 then signOfFace A F i else signOfFace A G i)) := by
  obtain ⟨x, hx⟩ := F.2.1; obtain ⟨y, hy⟩ := G.2.1
  obtain ⟨ε, hε, -, hsign⟩ := exists_pos_convex_combo_signVector A hx hy
  have hmem : (1 - ε / 2) • x + (ε / 2) • y ∈ faceOfSign A (fun i ↦
      if signOfFace A F i ≠ 0 then signOfFace A F i else signOfFace A G i) := by
    rw [mem_faceOfSign_iff]; exact funext (hsign (ε / 2) ⟨half_pos hε, half_lt_self hε⟩)
  rw [eq_faceOfPoint_of_mem hmem]; exact isFace_faceOfPoint A _

/-- The Tits face product `F ∘ G` of two faces of a finite real affine hyperplane arrangement `A`,
whose sign vector takes `signOfFace A F i` whenever nonzero and `signOfFace A G i` otherwise. -/
noncomputable def faceMul [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F G : Face A) : Face A :=
  ⟨faceOfSign A (fun i ↦ if signOfFace A F i ≠ 0 then signOfFace A F i else signOfFace A G i),
    isFace_faceMul_sign A F G⟩

/-- Definitional unfolding of the Tits face product `faceMul A F G`. -/
lemma faceMul_def [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F G : Face A) :
    faceMul A F G =
      ⟨faceOfSign A (fun i ↦ if signOfFace A F i ≠ 0 then signOfFace A F i else signOfFace A G i),
        isFace_faceMul_sign A F G⟩ := by rfl

/-- Coordinatewise sign-vector formula for the Tits face product `faceMul A F G`. -/
@[simp, grind =]
lemma signOfFace_faceMul [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F G : Face A) (i : ι) :
    signOfFace A (faceMul A F G) i =
      if signOfFace A F i ≠ 0 then signOfFace A F i else signOfFace A G i :=
  congrFun ((mem_faceOfSign_iff A _ _).mp (faceMul A F G).2.1.choose_spec) i

/-- Geometric realization of the Tits face product: for any `x ∈ F.1` and `y ∈ G.1`, every
sufficiently small positive convex combination `(1 - t) • x + t • y` lies in `faceMul A F G`. -/
theorem exists_pos_convex_combo_eq_faceMul [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {F G : Face A} {x y : V} (hx : x ∈ F.1) (hy : y ∈ G.1) :
    ∃ ε > 0, ε < 1 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      faceAt A ((1 - t) • x + t • y) = faceMul A F G := by
  obtain ⟨ε, hε, hε1, hsign⟩ := exists_pos_convex_combo_signVector A hx hy
  refine ⟨ε, hε, hε1, fun t ht ↦ signOfFace_injective A (funext fun i ↦ ?_)⟩
  rw [signOfFace_faceAt, signOfFace_faceMul]; exact hsign t ht i

/-- Associativity of the Tits face product. -/
theorem faceMul_assoc [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F G H : Face A) :
    faceMul A (faceMul A F G) H = faceMul A F (faceMul A G H) := by
  apply signOfFace_injective A; funext i; simp only [signOfFace_faceMul]
  by_cases hF : signOfFace A F i = 0 <;> simp [hF]

/-- Idempotence of the Tits face product. -/
@[simp]
theorem faceMul_self [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) :
    faceMul A F F = F := by
  apply signOfFace_injective A; funext i; simp only [signOfFace_faceMul, ite_self]

/-- Left-regularity of the Tits face product: `(F ∘ G) ∘ F = F ∘ G`. -/
@[simp]
theorem faceMul_left_regular [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F G : Face A) :
    faceMul A (faceMul A F G) F = faceMul A F G := by
  apply signOfFace_injective A; funext i; simp only [signOfFace_faceMul]
  by_cases hF : signOfFace A F i = 0
  · by_cases hG : signOfFace A G i = 0 <;> simp [hF, hG]
  · simp [hF]

/-- Face adjacency (the face poset order `F ≤ G`): `F` is in the closure of `G`, equivalently every
nonzero sign coordinate of `F` agrees with `G`. -/
@[expose] def faceAdj (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F G : Face A) : Prop :=
  ∀ i, signOfFace A F i ≠ 0 → signOfFace A G i = signOfFace A F i

/-- Definitional characterization of face adjacency `faceAdj A F G`. -/
lemma faceAdj_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F G : Face A) :
    faceAdj A F G ↔ ∀ i, signOfFace A F i ≠ 0 → signOfFace A G i = signOfFace A F i := Iff.rfl

/-- Face adjacency is reflexive. -/
theorem faceAdj_refl (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) : faceAdj A F F := fun _ _ ↦ rfl

/-- Face adjacency is transitive. -/
theorem faceAdj_trans {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {F G H : Face A}
    (hFG : faceAdj A F G) (hGH : faceAdj A G H) : faceAdj A F H := fun i hi ↦
  (hGH i (by rw [hFG i hi]; exact hi)).trans (hFG i hi)

/-- Face adjacency is antisymmetric. -/
theorem faceAdj_antisymm {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {F G : Face A}
    (hFG : faceAdj A F G) (hGF : faceAdj A G F) : F = G := by
  apply signOfFace_injective A; funext i
  by_cases hF : signOfFace A F i = 0
  · by_cases hG : signOfFace A G i = 0
    · rw [hF, hG]
    · exact (hG (hF ▸ (hGF i hG).symm)).elim
  · exact (hFG i hF).symm

/-- For a finite arrangement `A`, face adjacency `faceAdj A F G` is equivalent to
`faceMul A F G = G`. -/
theorem faceAdj_iff_faceMul_eq [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F G : Face A) :
    faceAdj A F G ↔ faceMul A F G = G := by
  refine ⟨fun hFG ↦ signOfFace_injective A (funext fun i ↦ ?_), fun hmul i hi ↦ ?_⟩
  · rw [signOfFace_faceMul]; split_ifs with hi
    · exact (hFG i hi).symm
    · rfl
  · have h := congrFun (congrArg (signOfFace A) hmul) i
    rw [signOfFace_faceMul, ite_eq_left hi] at h; exact h.symm

end FaceProduct

/-! ### Affine chambers and half-space chamber existence -/

section AffineChambers

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A face `F : Face A` is an affine chamber if it does not lie on any hyperplane of `A`, i.e.,
every entry of its sign vector is nonzero. -/
@[expose] def IsAffineChamber (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) : Prop :=
  ∀ i, signOfFace A F i ≠ 0

/-- Definitional characterization of `IsAffineChamber A F`. -/
lemma isAffineChamber_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) :
    IsAffineChamber A F ↔ ∀ i, signOfFace A F i ≠ 0 := Iff.rfl

/-- Characterization of when a point-face `faceAt A x` is an affine chamber. -/
@[grind =]
lemma isAffineChamber_faceAt_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) :
    IsAffineChamber A (faceAt A x) ↔ ∀ i, eval (A i) x ≠ 0 := by
  simp only [isAffineChamber_def, signOfFace_faceAt, signVector_apply, ne_eq, sign_eq_zero_iff]

/-- The type of affine chambers (top-sign-support faces) of a real affine hyperplane arrangement
`A`. -/
@[expose] def AffineChamber (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : Type _ :=
  {F : Face A // IsAffineChamber A F}

/-- Two affine chambers are equal if and only if their underlying faces are equal. -/
@[ext]
theorem AffineChamber.ext {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {C₁ C₂ : AffineChamber A}
    (h : C₁.1 = C₂.1) : C₁ = C₂ := Subtype.ext h

/-- The sign vector map `C ↦ signOfFace A C.1` is injective on affine chambers. -/
theorem AffineChamber.signOfFace_injective (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    Function.Injective (fun C : AffineChamber A ↦ signOfFace A C.1) :=
  fun _ _ h ↦ AffineChamber.ext (_root_.HyperplaneArrangement.signOfFace_injective A h)

/-- A finite real affine hyperplane arrangement has finitely many affine chambers. -/
noncomputable instance instFintypeAffineChamber [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    Fintype (AffineChamber A) :=
  @Fintype.ofFinite _ Subtype.finite

private lemma exists_forall_linearMap_ne_zero {α : Type*} (s : Finset α)
    (φ : α → (V →ₗ[ℝ] ℝ)) (hφ : ∀ a ∈ s, φ a ≠ 0) :
    ∃ v : V, ∀ a ∈ s, φ a v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih (fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))
    obtain ⟨w, hw⟩ : ∃ w : V, φ a w ≠ 0 := by
      by_contra h; push Not at h
      exact hφ a (Finset.mem_insert_self a s) (LinearMap.ext h)
    let bad : Finset ℝ := (insert a s).image (fun b ↦ -(φ b v) / (φ b w))
    obtain ⟨t, -, ht⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ bad
    refine ⟨v + t • w, fun b hb ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hbw : φ b w = 0
    · rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact (hw hbw).elim
      · rw [hbw, mul_zero, add_zero]; exact hv b hbs
    · intro hzero
      exact ht (Finset.mem_image.mpr ⟨b, hb, ((eq_div_iff hbw).mpr (by linarith)).symm⟩)

/-- Half-space chamber existence: for a finite real affine hyperplane arrangement `A` with nonzero
linear parts `hA`, every open half-space `{x | sign (eval (A i₀) x) = s}` (`s ≠ 0`) contains an
affine chamber `C : AffineChamber A`. -/
theorem exists_affineChamber_with_sign [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (hA : ∀ i, (A i).1 ≠ 0) (i₀ : ι) (s : SignType) (hs : s ≠ 0) :
    ∃ C : AffineChamber A, signOfFace A C.1 i₀ = s := by
  classical
  have := Fintype.ofFinite ι
  -- Step 1: Pick `x₀` with `eval (A i₀) x₀ = ±1` according to `s`.
  obtain ⟨u, hu⟩ : ∃ u : V, (A i₀).1 u ≠ 0 := by
    by_contra h; push Not at h; exact hA i₀ (LinearMap.ext h)
  let r : ℝ := match s with | SignType.pos => 1 | SignType.neg => -1 | SignType.zero => 0
  let x₀ : V := ((r + (A i₀).2) / (A i₀).1 u) • u
  have hx₀ : eval (A i₀) x₀ = r := by
    rw [eval_def]; simp only [x₀, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu, add_sub_cancel_right]
  -- Step 2: Find a direction `v` outside every linear kernel `ker (A i).1`, and perturb by `t`.
  obtain ⟨v, hv⟩ := exists_forall_linearMap_ne_zero (Finset.univ : Finset ι)
    (fun i ↦ (A i).1) (fun i _ ↦ hA i)
  have hv' : ∀ i : ι, (A i).1 v ≠ 0 := fun i ↦ hv i (Finset.mem_univ i)
  let δ : ℝ := 1 / (|(A i₀).1 v| + 1)
  have hδ : 0 < δ := by positivity
  let roots : Finset ℝ := Finset.univ.image (fun i ↦ -eval (A i) x₀ / (A i).1 v)
  obtain ⟨t, ht_Ioo, ht_roots⟩ := Set.Infinite.exists_notMem_finset (Set.Ioo_infinite hδ) roots
  have hcham : IsAffineChamber A (faceAt A (x₀ + t • v)) := by
    rw [isAffineChamber_faceAt_iff]; intro i hzero; rw [eval_add_smul] at hzero
    exact ht_roots (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, ((eq_div_iff (hv' i)).mpr (by linarith)).symm⟩)
  -- Step 3: Verify that the perturbed point remains in the prescribed `i₀`-half-space.
  refine ⟨⟨faceAt A (x₀ + t • v), hcham⟩, ?_⟩
  rw [signOfFace_faceAt, signVector_apply, eval_add_smul, hx₀]
  have hden : 0 < |(A i₀).1 v| + 1 := by positivity
  have hbd : |t * (A i₀).1 v| < 1 := by
    rw [abs_mul, abs_of_pos ht_Ioo.1]
    have hlt : t * (|(A i₀).1 v| + 1) < 1 := (lt_div_iff₀ hden).mp ht_Ioo.2
    have hle : t * |(A i₀).1 v| ≤ t * (|(A i₀).1 v| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) ht_Ioo.1.le
    linarith
  cases s with
  | zero => exact (hs rfl).elim
  | pos => simp only [r]; rw [SignType.pos_eq_one, sign_eq_one_iff]; linarith [(abs_lt.mp hbd).1]
  | neg =>
    simp only [r]; rw [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]; linarith [(abs_lt.mp hbd).2]

/-- Every finite real affine hyperplane arrangement with nonzero linear parts admits at least one
affine chamber (including when the index set `ι` is empty). -/
theorem nonempty_affineChamber [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (hA : ∀ i, (A i).1 ≠ 0) : Nonempty (AffineChamber A) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨⟨faceAt A 0, fun i ↦ IsEmpty.elim hι i⟩⟩
  · obtain ⟨i₀⟩ := hι
    obtain ⟨C, -⟩ := exists_affineChamber_with_sign A hA i₀ SignType.pos (by decide)
    exact ⟨C⟩

end AffineChambers

/-! ### Tits projection, separating hyperplanes, and iterated list projection -/

section TitsProjection

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The Tits projection `F ∘ C` of an affine chamber `C` onto a face `F` of a finite arrangement
`A`. -/
noncomputable def titsProj [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (F : Face A) (C : AffineChamber A) : AffineChamber A :=
  ⟨faceMul A F C.1, fun i ↦ by rw [signOfFace_faceMul]; split_ifs with h; exacts [h, C.2 i]⟩

/-- Underlying face of the Tits projection `titsProj A F C`. -/
lemma titsProj_def [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) (C : AffineChamber A) :
    (titsProj A F C).1 = faceMul A F C.1 := by rfl

/-- Coordinatewise sign-vector formula for the Tits projection `titsProj A F C`. -/
@[simp, grind =]
lemma signOfFace_titsProj [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (F : Face A) (C : AffineChamber A) (i : ι) :
    signOfFace A (titsProj A F C).1 i =
      if signOfFace A F i ≠ 0 then signOfFace A F i else signOfFace A C.1 i :=
  signOfFace_faceMul A F C.1 i

/-- Action compatibility of Tits projection with the Tits face product. -/
theorem titsProj_faceMul [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (F G : Face A) (C : AffineChamber A) :
    titsProj A (faceMul A F G) C = titsProj A F (titsProj A G C) :=
  AffineChamber.ext (faceMul_assoc A F G C.1)

/-- Projecting any chamber onto a chamber `C₁` returns `C₁`. -/
@[simp]
theorem titsProj_chamber_left [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (C₁ C₂ : AffineChamber A) : titsProj A C₁.1 C₂ = C₁ :=
  AffineChamber.ext (signOfFace_injective A (funext fun i ↦ by simp [C₁.2 i]))

/-- Every Tits projection `titsProj A F C` is adjacent to `F`. -/
theorem faceAdj_titsProj [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (F : Face A) (C : AffineChamber A) : faceAdj A F (titsProj A F C).1 := fun i hi ↦ by
  simp [hi]

/-- A chamber `C` is fixed by Tits projection onto `F` if and only if `faceAdj A F C.1`. -/
theorem titsProj_eq_self_iff_faceAdj [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (F : Face A) (C : AffineChamber A) : titsProj A F C = C ↔ faceAdj A F C.1 := by
  rw [AffineChamber.ext_iff, titsProj_def, faceAdj_iff_faceMul_eq]

/-- The set of hyperplanes separating two affine chambers `C₁` and `C₂`. -/
noncomputable def chamberSepSet [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (C₁ C₂ : AffineChamber A) : Finset ι :=
  Finset.univ.filter (fun i ↦ signOfFace A C₁.1 i ≠ signOfFace A C₂.1 i)

/-- Definitional unfolding of the separating hyperplane set `chamberSepSet A C₁ C₂`. -/
lemma chamberSepSet_def [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (C₁ C₂ : AffineChamber A) :
    chamberSepSet A C₁ C₂ =
      Finset.univ.filter (fun i ↦ signOfFace A C₁.1 i ≠ signOfFace A C₂.1 i) := by rfl

/-- Membership characterization for the separating hyperplane set `chamberSepSet A C₁ C₂`. -/
@[simp, grind =]
lemma mem_chamberSepSet_iff [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (C₁ C₂ : AffineChamber A) (i : ι) :
    i ∈ chamberSepSet A C₁ C₂ ↔ signOfFace A C₁.1 i ≠ signOfFace A C₂.1 i := by
  simp [chamberSepSet_def]

/-- No hyperplane separates an affine chamber from itself. -/
@[simp]
lemma chamberSepSet_self [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (C : AffineChamber A) :
    chamberSepSet A C C = ∅ := by ext i; simp

/-- Symmetry of the separating hyperplane set `chamberSepSet`. -/
lemma chamberSepSet_comm [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (C₁ C₂ : AffineChamber A) :
    chamberSepSet A C₁ C₂ = chamberSepSet A C₂ C₁ := by ext i; simp [ne_comm]

/-- The separating-hyperplane distance between two affine chambers `C₁` and `C₂`. -/
noncomputable def chamberSepDist [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (C₁ C₂ : AffineChamber A) : ℕ := (chamberSepSet A C₁ C₂).card

/-- Definitional unfolding of the separating-hyperplane distance `chamberSepDist A C₁ C₂`. -/
lemma chamberSepDist_def [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (C₁ C₂ : AffineChamber A) :
    chamberSepDist A C₁ C₂ = (chamberSepSet A C₁ C₂).card := by rfl

/-- Every affine chamber has separating distance zero from itself. -/
@[simp]
lemma chamberSepDist_self [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (C : AffineChamber A) :
    chamberSepDist A C C = 0 := by simp [chamberSepDist_def]

/-- Symmetry of the separating-hyperplane distance `chamberSepDist`. -/
lemma chamberSepDist_comm [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (C₁ C₂ : AffineChamber A) :
    chamberSepDist A C₁ C₂ = chamberSepDist A C₂ C₁ := by
  rw [chamberSepDist_def, chamberSepDist_def, chamberSepSet_comm]

/-- Two affine chambers have separating distance zero if and only if they are equal. -/
theorem chamberSepDist_eq_zero_iff [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (C₁ C₂ : AffineChamber A) : chamberSepDist A C₁ C₂ = 0 ↔ C₁ = C₂ := by
  rw [chamberSepDist_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ AffineChamber.ext (signOfFace_injective A (funext fun i ↦ ?_)),
    by rintro rfl; simp⟩
  have hi := h i; rw [mem_chamberSepSet_iff, not_not] at hi; exact hi

/-- Every hyperplane separating `titsProj A F C` from `C` also separates any chamber `C'` adjacent
to `F` from `C`. -/
theorem chamberSepSet_titsProj_subset [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (F : Face A) (C C' : AffineChamber A) (hFC' : faceAdj A F C'.1) :
    chamberSepSet A (titsProj A F C) C ⊆ chamberSepSet A C' C := by
  intro i hi
  rw [mem_chamberSepSet_iff, signOfFace_titsProj] at hi; rw [mem_chamberSepSet_iff]
  by_cases hF : signOfFace A F i = 0
  · simp [hF] at hi
  · simp only [hF, ne_eq, not_false_eq_true, ↓reduceIte] at hi
    rw [hFC' i hF]; exact hi

/-- Geometric optimality of Tits projection: `titsProj A F C` minimizes separating-hyperplane
distance to `C` among all chambers adjacent to `F`. -/
theorem chamberSepDist_titsProj_le [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (F : Face A) (C C' : AffineChamber A) (hFC' : faceAdj A F C'.1) :
    chamberSepDist A (titsProj A F C) C ≤ chamberSepDist A C' C :=
  Finset.card_le_card (chamberSepSet_titsProj_subset A F C C' hFC')

/-- Uniqueness of the Tits gate chamber: any chamber `C'` adjacent to `F` whose separating
distance to `C` is at most that of `titsProj A F C` must equal `titsProj A F C`. -/
theorem eq_titsProj_of_faceAdj_of_chamberSepDist_le [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (F : Face A) (C C' : AffineChamber A) (hFC' : faceAdj A F C'.1)
    (hdist : chamberSepDist A C' C ≤ chamberSepDist A (titsProj A F C) C) :
    C' = titsProj A F C := by
  have heq : chamberSepSet A (titsProj A F C) C = chamberSepSet A C' C :=
    Finset.eq_of_subset_of_card_le (chamberSepSet_titsProj_subset A F C C' hFC') hdist
  apply AffineChamber.ext; apply signOfFace_injective A; funext i; rw [signOfFace_titsProj]
  by_cases hF : signOfFace A F i = 0
  · simp only [hF, ne_eq, not_true_eq_false, ↓reduceIte]
    have hnot : i ∉ chamberSepSet A (titsProj A F C) C := by simp [hF]
    rw [heq, mem_chamberSepSet_iff, not_not] at hnot; exact hnot
  · simp only [hF, ne_eq, not_false_eq_true, ↓reduceIte]; exact hFC' i hF

/-- Iterated right-folded Tits projection along a list of faces `L : List (Face A)`. -/
noncomputable def faceListProj [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (L : List (Face A)) (C : AffineChamber A) : AffineChamber A := L.foldr (titsProj A) C

/-- Definitional unfolding of `faceListProj A L C`. -/
lemma faceListProj_def [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (L : List (Face A)) (C : AffineChamber A) :
    faceListProj A L C = L.foldr (titsProj A) C := by rfl

/-- Iterated list projection along the empty list returns `C`. -/
@[simp, grind =]
lemma faceListProj_nil [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (C : AffineChamber A) :
    faceListProj A [] C = C := by rfl

/-- Iterated list projection along `F :: L` projects onto `F` after `L`. -/
@[simp, grind =]
lemma faceListProj_cons [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (F : Face A) (L : List (Face A)) (C : AffineChamber A) :
    faceListProj A (F :: L) C = titsProj A F (faceListProj A L C) := by rfl

/-- Iterated list projection distributes over list concatenation. -/
@[simp]
lemma faceListProj_append [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (L₁ L₂ : List (Face A)) (C : AffineChamber A) :
    faceListProj A (L₁ ++ L₂) C = faceListProj A L₁ (faceListProj A L₂ C) := by
  induction L₁ with | nil => rfl | cons F L₁ ih => simp [ih]

/-- Coordinatewise sign-vector formula for iterated list projection `faceListProj A L C`. -/
@[simp]
lemma signOfFace_faceListProj [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (L : List (Face A)) (C : AffineChamber A) (i : ι) :
    signOfFace A (faceListProj A L C).1 i =
      (L.find? (fun F ↦ decide (signOfFace A F i ≠ 0))).elim
        (signOfFace A C.1 i) (fun F ↦ signOfFace A F i) := by
  induction L with
  | nil => simp
  | cons F L ih =>
    simp only [faceListProj_cons, signOfFace_titsProj, List.find?_cons]
    by_cases hF : signOfFace A F i = 0 <;> simp [hF, ih]

/-- Left-regular-band move-to-front identity for mapped lists of faces: prepending `f a` onto
`faceListProj A (L.map f) C` erases the first occurrence of `a` from `L`. -/
theorem titsProj_faceListProj_map_erase [Finite ι] {α : Type*} [DecidableEq α]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : α → Face A) (a : α) (L : List α)
    (C : AffineChamber A) :
    titsProj A (f a) (faceListProj A (L.map f) C) =
      faceListProj A ((a :: L.erase a).map f) C := by
  induction L with
  | nil => simp
  | cons b L ih =>
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head, List.map_cons, faceListProj_cons]
      rw [← titsProj_faceMul, faceMul_self]
    · have hne : (b == a) = false := beq_false_of_ne hba
      simp only [List.erase_cons, hne, List.map_cons, faceListProj_cons]
      calc titsProj A (f a) (titsProj A (f b) (faceListProj A (L.map f) C))
          = titsProj A (faceMul A (f a) (f b)) (faceListProj A (L.map f) C) :=
              (titsProj_faceMul A _ _ _).symm
        _ = titsProj A (faceMul A (faceMul A (f a) (f b)) (f a))
              (faceListProj A (L.map f) C) := by rw [faceMul_left_regular]
        _ = titsProj A (f a)
              (titsProj A (f b) (titsProj A (f a) (faceListProj A (L.map f) C))) := by
              rw [titsProj_faceMul, titsProj_faceMul]
        _ = titsProj A (f a)
              (titsProj A (f b) (faceListProj A ((a :: L.erase a).map f) C)) := by rw [ih]
        _ = titsProj A (faceMul A (faceMul A (f a) (f b)) (f a))
              (faceListProj A ((L.erase a).map f) C) := by
              simp only [List.map_cons, faceListProj_cons, ← titsProj_faceMul, ← faceMul_assoc]
        _ = titsProj A (f a) (titsProj A (f b) (faceListProj A ((L.erase a).map f) C)) := by
              rw [faceMul_left_regular, titsProj_faceMul]

/-- Left-regular-band move-to-front identity for `faceListProj`: projecting onto `F` after a list
`L` agrees with moving `F` to the front of `L` via `F :: L.erase F`. -/
theorem titsProj_faceListProj_eq_moveToFront [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    [DecidableEq (Face A)] (F : Face A) (L : List (Face A)) (C : AffineChamber A) :
    titsProj A F (faceListProj A L C) = faceListProj A (F :: L.erase F) C := by
  simpa using titsProj_faceListProj_map_erase A id F L C

private lemma ofFn_mul_cycleRange_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) (a : Fin m) :
    List.ofFn (σ * (Fin.cycleRange (σ.symm a))⁻¹) = a :: (List.ofFn σ).erase a := by
  have hm : NeZero m := ⟨Nat.ne_zero_of_lt a.isLt⟩
  let k : Fin m := σ.symm a
  have hL : List.ofFn σ = (List.ofFn σ).take k ++ a :: (List.ofFn σ).drop (k + 1) := by
    have hlt : (k : ℕ) < (List.ofFn σ).length := by simp
    conv_lhs => rw [← List.take_append_drop (k : ℕ) (List.ofFn σ)]
    rw [List.drop_eq_getElem_cons hlt]; simp [k]
  have hnotmem : a ∉ (List.ofFn σ).take k := by
    rw [List.mem_iff_getElem]; rintro ⟨j, hj, hval⟩
    have hjk : j < (k : ℕ) := by
      simpa [List.length_take, Nat.min_eq_left (le_of_lt k.isLt)] using hj
    have hEq : σ ⟨j, lt_trans hjk k.isLt⟩ = a := by
      simpa [List.getElem_take, List.getElem_ofFn] using hval
    have hjk_eq : (⟨j, lt_trans hjk k.isLt⟩ : Fin m) = k := by
      simpa [k] using congrArg σ.symm hEq
    simp [← congrArg Fin.val hjk_eq] at hjk
  have herase : (List.ofFn σ).erase a = (List.ofFn σ).take k ++ (List.ofFn σ).drop (k + 1) := by
    conv_lhs => rw [hL]
    rw [List.erase_append_right _ hnotmem, List.erase_cons_head]
  rw [herase]
  have hlen : (a :: ((List.ofFn σ).take k ++ (List.ofFn σ).drop (k + 1))).length = m := by
    simp [List.length_take, List.length_drop]; omega
  refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
  have hjm : j < m := by simpa using hj₁
  rw [List.getElem_ofFn]; change σ ((Fin.cycleRange k)⁻¹ ⟨j, hjm⟩) = _
  rcases j with _ | j
  · have hinv0 : (Fin.cycleRange k)⁻¹ ⟨0, hjm⟩ = k := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact (Fin.ext rfl : (⟨0, hjm⟩ : Fin m) = 0).trans (Fin.cycleRange_self k).symm
    rw [hinv0, List.getElem_cons_zero]; exact σ.apply_symm_apply a
  · simp only [List.getElem_cons_succ]
    have htk : ((List.ofFn σ).take k).length = k := by
      rw [List.length_take, List.length_ofFn, Nat.min_eq_left (le_of_lt k.isLt)]
    by_cases hjk : j < (k : ℕ)
    · have hinv : (Fin.cycleRange k)⁻¹ ⟨j + 1, hjm⟩ = ⟨j, lt_trans hjk k.isLt⟩ := by
        rw [Equiv.Perm.inv_eq_iff_eq]; apply Fin.ext; rw [Fin.coe_cycleRange_of_lt hjk]
      rw [hinv, List.getElem_append_left (by omega)]; simp
    · have hgt : k < (⟨j + 1, hjm⟩ : Fin m) := Fin.lt_def.mpr (show (k : ℕ) < j + 1 by omega)
      have hinv : (Fin.cycleRange k)⁻¹ ⟨j + 1, hjm⟩ = ⟨j + 1, hjm⟩ := by
        rw [Equiv.Perm.inv_eq_iff_eq, Fin.cycleRange_of_gt hgt]
      rw [hinv, List.getElem_append_right (by omega)]
      simp only [List.getElem_drop, List.getElem_ofFn, htk]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Permutation move-to-front identity for `faceListProj`: for any indexed family of faces
`f : Fin m → Face A`, permutation `σ : Equiv.Perm (Fin m)`, and index `a : Fin m`, left-projecting
onto `f a` moves `a` to the front of `σ` via `σ * (Fin.cycleRange (σ.symm a))⁻¹`. -/
theorem titsProj_faceListProj_ofFn_moveToFront [Finite ι] {m : ℕ}
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : Fin m → Face A)
    (σ : Equiv.Perm (Fin m)) (a : Fin m) (C : AffineChamber A) :
    titsProj A (f a) (faceListProj A (List.ofFn (f ∘ σ)) C) =
      faceListProj A (List.ofFn (f ∘ (σ * (Fin.cycleRange (σ.symm a))⁻¹))) C := by
  rw [← List.map_ofFn, titsProj_faceListProj_map_erase, ← ofFn_mul_cycleRange_inv, List.map_ofFn]

end TitsProjection

/-! ### The Boolean hyperplane arrangement -/

section BooleanArrangement

/-- The Boolean (coordinate) hyperplane arrangement in `Fin d → ℝ`, consisting of the `d`
coordinate hyperplanes `x_i = 0`. -/
@[expose] def booleanArrangement (d : ℕ) : Fin d → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i, 0)

/-- Definitional unfolding of the Boolean arrangement `booleanArrangement d`. -/
lemma booleanArrangement_def (d : ℕ) :
    booleanArrangement d =
      fun i ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i, 0) := rfl

/-- Evaluation of the `i`-th hyperplane of `booleanArrangement d` at `x` returns `x i`. -/
@[simp, grind =]
lemma eval_booleanArrangement (d : ℕ) (i : Fin d) (x : Fin d → ℝ) :
    eval (booleanArrangement d i) x = x i := by simp [booleanArrangement_def, eval_def]

/-- Every hyperplane of the Boolean arrangement has a nonzero linear functional. -/
theorem booleanArrangement_linear_ne_zero (d : ℕ) (i : Fin d) :
    (booleanArrangement d i).1 ≠ 0 := by
  intro h
  have h1 : (booleanArrangement d i).1 (Pi.single i (1 : ℝ)) = 0 := by rw [h]; rfl
  simp [booleanArrangement_def] at h1

/-- Canonical bijection between faces of the `d`-dimensional Boolean arrangement and sign vectors
`Fin d → SignType`. -/
noncomputable def booleanFaceEquiv (d : ℕ) : Face (booleanArrangement d) ≃ (Fin d → SignType) where
  toFun F := signOfFace (booleanArrangement d) F
  invFun σ := faceAt (booleanArrangement d) (fun i ↦
    match σ i with | SignType.zero => (0 : ℝ) | SignType.pos => 1 | SignType.neg => -1)
  left_inv F := by
    dsimp only; apply signOfFace_injective (booleanArrangement d); funext i
    rw [signOfFace_faceAt, signVector_apply, eval_booleanArrangement]
    cases h : signOfFace (booleanArrangement d) F i <;> simp
  right_inv σ := by
    dsimp only; funext i; rw [signOfFace_faceAt, signVector_apply, eval_booleanArrangement]
    cases σ i <;> simp

/-- `booleanFaceEquiv d` sends a face `F` to its sign vector
`signOfFace (booleanArrangement d) F`. -/
@[simp, grind =]
lemma booleanFaceEquiv_apply (d : ℕ) (F : Face (booleanArrangement d)) :
    booleanFaceEquiv d F = signOfFace (booleanArrangement d) F := by rfl

/-- Sign vector of the Boolean face corresponding to `σ : Fin d → SignType`. -/
@[simp, grind =]
lemma signOfFace_booleanFaceEquiv_symm (d : ℕ) (σ : Fin d → SignType) (i : Fin d) :
    signOfFace (booleanArrangement d) ((booleanFaceEquiv d).symm σ) i = σ i :=
  congrFun ((booleanFaceEquiv d).apply_symm_apply σ) i

/-- The `d`-dimensional Boolean arrangement has `3 ^ d` faces. -/
theorem card_face_booleanArrangement (d : ℕ) :
    Fintype.card (Face (booleanArrangement d)) = 3 ^ d := by
  rw [Fintype.card_congr (booleanFaceEquiv d), Fintype.card_fun, Fintype.card_fin]
  have hcard : Fintype.card SignType = 3 := by decide
  rw [hcard]

/-- Canonical bijection between affine chambers of the `d`-dimensional Boolean arrangement and
Boolean tuples `Fin d → Bool`, sending `SignType.pos` to `true` and `SignType.neg` to `false`. -/
noncomputable def booleanChamberEquiv (d : ℕ) :
    AffineChamber (booleanArrangement d) ≃ (Fin d → Bool) where
  toFun C i := decide (signOfFace (booleanArrangement d) C.1 i = SignType.pos)
  invFun b :=
    ⟨faceAt (booleanArrangement d) (fun i ↦ if b i then (1 : ℝ) else -1), by
      rw [isAffineChamber_faceAt_iff]; intro i; rw [eval_booleanArrangement]
      cases b i <;> norm_num⟩
  left_inv C := by
    dsimp only; apply AffineChamber.ext; apply signOfFace_injective (booleanArrangement d); funext i
    rw [signOfFace_faceAt, signVector_apply, eval_booleanArrangement]
    have hne : signOfFace (booleanArrangement d) C.1 i ≠ 0 := C.2 i
    by_cases hpos : signOfFace (booleanArrangement d) C.1 i = SignType.pos
    · simp [hpos]
    · have hneg : signOfFace (booleanArrangement d) C.1 i = SignType.neg := by
        cases hs : signOfFace (booleanArrangement d) C.1 i with
        | zero => exact (hne hs).elim | pos => exact (hpos hs).elim | neg => rfl
      simp [hneg]
  right_inv b := by
    dsimp only; funext i; rw [signOfFace_faceAt, signVector_apply, eval_booleanArrangement]
    cases b i <;> simp

/-- `booleanChamberEquiv d C i = true` iff the `i`-th sign coordinate of `C` is positive. -/
@[simp, grind =]
lemma booleanChamberEquiv_apply_eq_true_iff (d : ℕ)
    (C : AffineChamber (booleanArrangement d)) (i : Fin d) :
    booleanChamberEquiv d C i = true ↔
      signOfFace (booleanArrangement d) C.1 i = SignType.pos := by
  change decide (signOfFace (booleanArrangement d) C.1 i = SignType.pos) = true ↔ _; simp

/-- `booleanChamberEquiv d C i = false` iff the `i`-th sign coordinate of `C` is negative. -/
@[simp, grind =]
lemma booleanChamberEquiv_apply_eq_false_iff (d : ℕ)
    (C : AffineChamber (booleanArrangement d)) (i : Fin d) :
    booleanChamberEquiv d C i = false ↔
      signOfFace (booleanArrangement d) C.1 i = SignType.neg := by
  change decide (signOfFace (booleanArrangement d) C.1 i = SignType.pos) = false ↔ _
  have hne : signOfFace (booleanArrangement d) C.1 i ≠ 0 := C.2 i
  rw [decide_eq_false_iff_not]
  refine ⟨fun hpos ↦ ?_, fun hneg hpos ↦ SignType.noConfusion (hneg.symm.trans hpos)⟩
  cases hs : signOfFace (booleanArrangement d) C.1 i with
  | zero => exact (hne hs).elim | pos => exact (hpos hs).elim | neg => rfl

/-- Sign vector of the Boolean chamber corresponding to `b : Fin d → Bool`. -/
@[simp, grind =]
lemma signOfFace_booleanChamberEquiv_symm (d : ℕ) (b : Fin d → Bool) (i : Fin d) :
    signOfFace (booleanArrangement d) ((booleanChamberEquiv d).symm b).1 i =
      if b i then SignType.pos else SignType.neg := by
  change signOfFace (booleanArrangement d)
    (faceAt (booleanArrangement d) (fun j ↦ if b j then (1 : ℝ) else -1)) i = _
  rw [signOfFace_faceAt, signVector_apply, eval_booleanArrangement]
  cases b i <;> simp

/-- The `d`-dimensional Boolean arrangement has `2 ^ d` affine chambers. -/
theorem card_affineChamber_booleanArrangement (d : ℕ) :
    Fintype.card (AffineChamber (booleanArrangement d)) = 2 ^ d := by
  rw [Fintype.card_congr (booleanChamberEquiv d), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Exact coordinate update formula for Tits projection in the Boolean arrangement: nonzero face
coordinates overwrite the chamber coordinate to `true` (`+1`) or `false` (`-1`), while zero face
coordinates leave it unchanged. -/
@[simp, grind =]
theorem booleanChamberEquiv_titsProj (d : ℕ) (F : Face (booleanArrangement d))
    (C : AffineChamber (booleanArrangement d)) (i : Fin d) :
    booleanChamberEquiv d (titsProj (booleanArrangement d) F C) i =
      match signOfFace (booleanArrangement d) F i with
      | SignType.pos => true
      | SignType.neg => false
      | SignType.zero => booleanChamberEquiv d C i := by
  by_cases h0 : signOfFace (booleanArrangement d) F i = SignType.zero
  · rw [h0]
    change decide (signOfFace (booleanArrangement d) (titsProj (booleanArrangement d) F C).1 i =
      SignType.pos) = decide (signOfFace (booleanArrangement d) C.1 i = SignType.pos)
    rw [signOfFace_titsProj, h0]; simp
  · by_cases hp : signOfFace (booleanArrangement d) F i = SignType.pos
    · rw [hp, booleanChamberEquiv_apply_eq_true_iff, signOfFace_titsProj, hp]; simp
    · have hn : signOfFace (booleanArrangement d) F i = SignType.neg := by
        cases hs : signOfFace (booleanArrangement d) F i with
        | zero => exact (h0 hs).elim | pos => exact (hp hs).elim | neg => rfl
      rw [hn, booleanChamberEquiv_apply_eq_false_iff, signOfFace_titsProj, hn]; simp

end BooleanArrangement

/-! ### Braid arrangement chambers and two-block projection -/

section BraidBasic

/-- Every hyperplane of the canonical real braid arrangement has a nonzero linear functional. -/
theorem braidArrangement_linear_ne_zero (n : ℕ) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    (braidArrangement n p).1 ≠ 0 := by
  intro h
  have h1 : (braidArrangement n p).1 (Pi.single p.1.1 (1 : ℝ)) = 0 := by rw [h]; rfl
  simp [braidArrangement_def, ne_of_gt p.2] at h1

/-- A point `x : Fin n → ℝ` lies in an affine chamber of `braidArrangement n` if and only if its
coordinates are pairwise distinct. -/
theorem isAffineChamber_braidArrangement_faceAt_iff (n : ℕ) (x : Fin n → ℝ) :
    IsAffineChamber (braidArrangement n) (faceAt (braidArrangement n) x) ↔
      Function.Injective x := by
  rw [isAffineChamber_faceAt_iff]
  refine ⟨fun h i j hij ↦ ?_, fun hinj ⟨⟨i, j⟩, hij⟩ hsub ↦ ?_⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (sub_eq_zero.mpr hij) (by simpa using h ⟨(i, j), hlt⟩)
    · rfl
    · exact absurd (sub_eq_zero.mpr hij.symm) (by simpa using h ⟨(j, i), hgt⟩)
  · rw [eval_braidArrangement, sub_eq_zero] at hsub; exact ne_of_lt hij (hinj hsub)

/-- The two-block face of `braidArrangement n` placing coordinates in `S` at value `0` and
coordinates outside `S` at value `1`. -/
noncomputable def braidTwoBlockFace {n : ℕ} (S : Finset (Fin n)) : Face (braidArrangement n) :=
  faceAt (braidArrangement n) (fun i ↦ if i ∈ S then (0 : ℝ) else 1)

/-- Definitional unfolding of `braidTwoBlockFace S`. -/
lemma braidTwoBlockFace_def {n : ℕ} (S : Finset (Fin n)) :
    braidTwoBlockFace S = faceAt (braidArrangement n) (fun i ↦ if i ∈ S then (0 : ℝ) else 1) := by
  rfl

end BraidBasic

section BraidChambers

private lemma braidChamber_choose_injective {n : ℕ} (C : AffineChamber (braidArrangement n)) :
    Function.Injective C.1.2.1.choose := by
  rw [← isAffineChamber_braidArrangement_faceAt_iff, faceAt_eq_of_mem C.1.2.1.choose_spec]
  exact C.2

private lemma card_lt_lt_n {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    #(Finset.univ.filter fun j : Fin n ↦ x j < x i) < n := by
  have hss : (Finset.univ.filter fun j : Fin n ↦ x j < x i) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun h ↦ ?_⟩
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ x j < x i) := by
      rw [h]; exact Finset.mem_univ i
    exact lt_irrefl (x i) (Finset.mem_filter.mp hmem).2
  simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss

private noncomputable def injRank {n : ℕ} (x : Fin n → ℝ) : Fin n → Fin n :=
  fun i ↦ ⟨#(Finset.univ.filter fun j : Fin n ↦ x j < x i), card_lt_lt_n x i⟩

private lemma injRank_lt_iff {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    injRank x i < injRank x j ↔ x i < x j := by
  have hmono : ∀ a b : Fin n, x a < x b → injRank x a < injRank x b := fun a b hab ↦ by
    change #(Finset.univ.filter fun k : Fin n ↦ x k < x a) <
      #(Finset.univ.filter fun k : Fin n ↦ x k < x b)
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩)
    · rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, lt_trans hk.2 hab⟩
    · have ha : a ∈ Finset.univ.filter (fun k : Fin n ↦ x k < x b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
      rw [← heq, Finset.mem_filter] at ha; exact lt_irrefl (x a) ha.2
  refine ⟨fun h ↦ ?_, hmono i j⟩
  by_contra hnot
  rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
  · exact lt_irrefl (injRank x i) (by simp only [injRank, heq] at h; exact h)
  · exact lt_asymm h (hmono j i hlt)

private lemma injRank_bijective {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    Function.Bijective (injRank x) := by
  refine Finite.injective_iff_bijective.mp fun i j hij ↦ hx (le_antisymm ?_ ?_)
  · exact not_lt.mp fun h ↦ lt_irrefl (injRank x j) (hij ▸ (injRank_lt_iff x j i).mpr h)
  · exact not_lt.mp fun h ↦ lt_irrefl (injRank x i) (hij ▸ (injRank_lt_iff x i j).mpr h)

private lemma injRank_perm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    injRank (fun j ↦ ((σ.symm j : ℕ) : ℝ)) i = σ.symm i := by
  apply Fin.ext
  change #(Finset.univ.filter fun j : Fin n ↦
    ((σ.symm j : ℕ) : ℝ) < ((σ.symm i : ℕ) : ℝ)) = (σ.symm i : ℕ)
  simp only [Nat.cast_lt, Fin.val_fin_lt]; rw [← Finset.card_range (σ.symm i : ℕ)]
  refine Finset.card_bij (fun j _ ↦ (σ.symm j : ℕ))
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ σ.symm.injective (Fin.ext h)) (fun m hm ↦ ?_)
  let k : Fin n := ⟨m, lt_trans (Finset.mem_range.mp hm) (σ.symm i).isLt⟩
  refine ⟨σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [k]⟩
  rw [Equiv.symm_apply_apply]; exact Fin.lt_def.mpr (Finset.mem_range.mp hm)

/-- Canonical bijection between affine chambers of `braidArrangement n` and permutations
`Equiv.Perm (Fin n)`, where `σ` corresponds to the chamber containing
`fun i ↦ ((σ.symm i : ℕ) : ℝ)` (so `x (σ 0) < x (σ 1) < ... < x (σ (n - 1))`). -/
noncomputable def braidChamberEquivPerm (n : ℕ) :
    AffineChamber (braidArrangement n) ≃ Equiv.Perm (Fin n) where
  toFun C := (Equiv.ofBijective (injRank C.1.2.1.choose)
    (injRank_bijective (braidChamber_choose_injective C))).symm
  invFun σ :=
    ⟨faceAt (braidArrangement n) (fun i ↦ ((σ.symm i : ℕ) : ℝ)), by
      rw [isAffineChamber_braidArrangement_faceAt_iff]
      intro i j hij; exact σ.symm.injective (Fin.ext (Nat.cast_injective hij))⟩
  left_inv C := by
    apply AffineChamber.ext
    refine Eq.trans ?_ (faceAt_eq_of_mem C.1.2.1.choose_spec)
    rw [faceAt_eq_iff, signVector_braidArrangement_eq_iff]; intro i j
    simp only [Equiv.symm_symm, Equiv.ofBijective_apply, Nat.cast_lt, Fin.val_fin_lt]
    exact injRank_lt_iff C.1.2.1.choose i j
  right_inv σ := by
    apply Equiv.ext; intro i; dsimp only
    rw [Equiv.symm_apply_eq]; simp only [Equiv.ofBijective_apply]
    let C := faceAt (braidArrangement n) (fun j ↦ ((σ.symm j : ℕ) : ℝ))
    have hsame : signVector (braidArrangement n) C.2.1.choose =
        signVector (braidArrangement n) (fun j ↦ ((σ.symm j : ℕ) : ℝ)) := by
      rw [← signOfFace_eq_signVector C.2.1.choose_spec, signOfFace_faceAt]
    have hord := (signVector_braidArrangement_eq_iff n _ _).mp hsame
    have hrank : injRank C.2.1.choose = injRank (fun j ↦ ((σ.symm j : ℕ) : ℝ)) := by
      funext k; apply Fin.ext
      change #(Finset.univ.filter fun j : Fin n ↦ C.2.1.choose j < C.2.1.choose k) =
        #(Finset.univ.filter fun j : Fin n ↦ ((σ.symm j : ℕ) : ℝ) < ((σ.symm k : ℕ) : ℝ))
      congr 1; ext j; simp [hord j k]
    change i = injRank C.2.1.choose (σ i)
    rw [congrFun hrank (σ i), injRank_perm_symm, Equiv.symm_apply_apply]

/-- Underlying face of the chamber `(braidChamberEquivPerm n).symm σ`. -/
@[simp, grind =]
lemma braidChamberEquivPerm_symm_val (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((braidChamberEquivPerm n).symm σ).1 =
      faceAt (braidArrangement n) (fun i ↦ ((σ.symm i : ℕ) : ℝ)) := by rfl

/-- For any point `x` in a braid chamber `C`, the inverse permutation
`(braidChamberEquivPerm n C).symm` preserves the strict coordinate order of `x`. -/
theorem braidChamberEquivPerm_symm_lt_iff {n : ℕ} (C : AffineChamber (braidArrangement n))
    {x : Fin n → ℝ} (hx : x ∈ C.1.1) (i j : Fin n) :
    (braidChamberEquivPerm n C).symm i < (braidChamberEquivPerm n C).symm j ↔ x i < x j := by
  have hEq : faceAt (braidArrangement n) (fun m ↦ (((braidChamberEquivPerm n C).symm m : ℕ) : ℝ)) =
      faceAt (braidArrangement n) x := by
    have h1 := congrArg Subtype.val ((braidChamberEquivPerm n).symm_apply_apply C)
    rw [braidChamberEquivPerm_symm_val] at h1
    exact h1.trans (faceAt_eq_of_mem hx).symm
  have hord := ((signVector_braidArrangement_eq_iff n _ _).mp ((faceAt_eq_iff _ _ _).mp hEq)) i j
  simpa [Nat.cast_lt, Fin.val_fin_lt] using hord

/-- For any point `x` in a braid chamber `C`, the deck ordering `braidChamberEquivPerm n C`
lists coordinates in strictly increasing order: `x (σ 0) < x (σ 1) < ... < x (σ (n - 1))`. -/
theorem braidChamberEquivPerm_strictMono {n : ℕ} (C : AffineChamber (braidArrangement n))
    {x : Fin n → ℝ} (hx : x ∈ C.1.1) :
    StrictMono (x ∘ braidChamberEquivPerm n C) := fun a b hab ↦ by
  rw [Function.comp_apply, Function.comp_apply, ← braidChamberEquivPerm_symm_lt_iff C hx]
  simpa using hab

/-- Characterization of `braidChamberEquivPerm n C`: `σ` equals `braidChamberEquivPerm n C` if and
only if `x ∘ σ` is strictly monotone for a point `x ∈ C.1.1`. -/
theorem braidChamberEquivPerm_eq_iff {n : ℕ} (C : AffineChamber (braidArrangement n))
    (σ : Equiv.Perm (Fin n)) {x : Fin n → ℝ} (hx : x ∈ C.1.1) :
    braidChamberEquivPerm n C = σ ↔ StrictMono (x ∘ σ) := by
  refine ⟨fun h ↦ h ▸ braidChamberEquivPerm_strictMono C hx, fun hσ ↦ ?_⟩
  rw [← (braidChamberEquivPerm n).eq_symm_apply]
  apply AffineChamber.ext
  rw [braidChamberEquivPerm_symm_val, ← faceAt_eq_of_mem hx, faceAt_eq_iff,
    signVector_braidArrangement_eq_iff]
  intro i j
  have hord : ((σ.symm i : ℕ) : ℝ) < ((σ.symm j : ℕ) : ℝ) ↔ σ.symm i < σ.symm j := by
    simp [Nat.cast_lt, Fin.val_fin_lt]
  rw [hord, ← hσ.lt_iff_lt, Function.comp_apply, Function.comp_apply, σ.apply_symm_apply,
    σ.apply_symm_apply]

/-- Characterization of negative braid sign coordinates in terms of the chamber permutation. -/
theorem signOfFace_braidChamber_eq_neg_iff {n : ℕ} (C : AffineChamber (braidArrangement n))
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    signOfFace (braidArrangement n) C.1 p = SignType.neg ↔
      (braidChamberEquivPerm n C).symm p.1.1 < (braidChamberEquivPerm n C).symm p.1.2 := by
  have hx := C.1.2.1.choose_spec
  rw [signOfFace_def, signVector_apply, eval_braidArrangement, SignType.neg_eq_neg_one,
    sign_eq_neg_one_iff, sub_neg, braidChamberEquivPerm_symm_lt_iff C hx]

/-- Characterization of positive braid sign coordinates in terms of the chamber permutation. -/
theorem signOfFace_braidChamber_eq_pos_iff {n : ℕ} (C : AffineChamber (braidArrangement n))
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    signOfFace (braidArrangement n) C.1 p = SignType.pos ↔
      (braidChamberEquivPerm n C).symm p.1.2 < (braidChamberEquivPerm n C).symm p.1.1 := by
  have hx := C.1.2.1.choose_spec
  rw [signOfFace_def, signVector_apply, eval_braidArrangement, SignType.pos_eq_one,
    sign_eq_one_iff, sub_pos, braidChamberEquivPerm_symm_lt_iff C hx]

/-- The `n`-dimensional real braid arrangement has `n!` affine chambers. -/
theorem card_affineChamber_braidArrangement (n : ℕ) :
    Fintype.card (AffineChamber (braidArrangement n)) = n.factorial := by
  rw [Fintype.card_congr (braidChamberEquivPerm n), Fintype.card_perm, Fintype.card_fin]

/-- Explicit order characterization of two-block Tits projection in the braid arrangement: cards in
`S` appear before cards outside `S`, while relative order within `S` and within `Sᶜ` matches `C`.
-/
theorem braidChamberEquivPerm_titsProj_twoBlock {n : ℕ} (S : Finset (Fin n))
    (C : AffineChamber (braidArrangement n)) (i j : Fin n) :
    (braidChamberEquivPerm n (titsProj (braidArrangement n) (braidTwoBlockFace S) C)).symm i <
        (braidChamberEquivPerm n (titsProj (braidArrangement n) (braidTwoBlockFace S) C)).symm j ↔
      (i ∈ S ∧ j ∉ S) ∨
        ((i ∈ S ↔ j ∈ S) ∧
          (braidChamberEquivPerm n C).symm i < (braidChamberEquivPerm n C).symm j) := by
  let C' := titsProj (braidArrangement n) (braidTwoBlockFace S) C
  rcases lt_trichotomy i j with hij | rfl | hji
  · let p : {p : Fin n × Fin n // p.1 < p.2} := ⟨(i, j), hij⟩
    have hneg := (signOfFace_braidChamber_eq_neg_iff C' p).symm
    have hCneg := signOfFace_braidChamber_eq_neg_iff C p
    have hp : signOfFace (braidArrangement n) (braidTwoBlockFace S) p =
        SignType.sign ((if i ∈ S then (0 : ℝ) else 1) - (if j ∈ S then (0 : ℝ) else 1)) := by
      simp [braidTwoBlockFace_def, p]
    rw [hneg, signOfFace_titsProj, hp]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [hi, hj, ↓reduceIte, sub_self, sign_zero, ne_eq, not_true_eq_false,
        and_false, iff_self, true_and, false_or]; exact hCneg
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, sub_self, sign_zero, ne_eq, not_true_eq_false, false_and,
        iff_self, true_and, false_or]; exact hCneg
  · simp
  · let p : {p : Fin n × Fin n // p.1 < p.2} := ⟨(j, i), hji⟩
    have hpos := (signOfFace_braidChamber_eq_pos_iff C' p).symm
    have hCpos := signOfFace_braidChamber_eq_pos_iff C p
    have hp : signOfFace (braidArrangement n) (braidTwoBlockFace S) p =
        SignType.sign ((if j ∈ S then (0 : ℝ) else 1) - (if i ∈ S then (0 : ℝ) else 1)) := by
      simp [braidTwoBlockFace_def, p]
    rw [hpos, signOfFace_titsProj, hp]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [hi, hj, ↓reduceIte, sub_self, sign_zero, ne_eq, not_true_eq_false,
        and_false, iff_self, true_and, false_or]; exact hCpos
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, sub_self, sign_zero, ne_eq, not_true_eq_false, false_and,
        iff_self, true_and, false_or]; exact hCpos

/-- Explicit position formula for two-block Tits projection in the braid arrangement. -/
theorem braidChamberEquivPerm_titsProj_twoBlock_symm_val {n : ℕ} (S : Finset (Fin n))
    (C : AffineChamber (braidArrangement n)) (i : Fin n) :
    ((braidChamberEquivPerm n
        (titsProj (braidArrangement n) (braidTwoBlockFace S) C)).symm i : ℕ) =
      if i ∈ S then
        #{j ∈ S | (braidChamberEquivPerm n C).symm j < (braidChamberEquivPerm n C).symm i}
      else
        #S +
          #{j ∈ Sᶜ | (braidChamberEquivPerm n C).symm j < (braidChamberEquivPerm n C).symm i} := by
  let τ := braidChamberEquivPerm n (titsProj (braidArrangement n) (braidTwoBlockFace S) C)
  let σ := braidChamberEquivPerm n C
  have hval : (τ.symm i : ℕ) = #(Finset.univ.filter fun j : Fin n ↦ τ.symm j < τ.symm i) := by
    have h := congrArg Fin.val (injRank_perm_symm τ i)
    simpa [injRank, Nat.cast_lt, Fin.val_fin_lt] using h.symm
  rw [hval]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      braidChamberEquivPerm_titsProj_twoBlock S C j i, hi, not_true_eq_false, and_false, false_or,
      iff_true, τ]
  · simp only [hi, ↓reduceIte]
    have hset : (Finset.univ.filter fun j : Fin n ↦ τ.symm j < τ.symm i) =
        S ∪ (Sᶜ.filter fun j ↦ σ.symm j < σ.symm i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl,
        braidChamberEquivPerm_titsProj_twoBlock S C j i, hi, not_false_eq_true, and_true,
        iff_false, τ, σ]
    have hdisj : Disjoint S (Sᶜ.filter fun j ↦ σ.symm j < σ.symm i) :=
      Finset.disjoint_left.mpr fun j hjS hjc ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp hjc).1) hjS
    rw [hset, Finset.card_union_of_disjoint hdisj]

/-- Under two-block Tits projection onto `braidTwoBlockFace S`, the first `#S` deck positions are
precisely the elements of `S`. -/
theorem braidChamberEquivPerm_titsProj_twoBlock_mem_iff {n : ℕ} (S : Finset (Fin n))
    (C : AffineChamber (braidArrangement n)) (k : Fin n) :
    braidChamberEquivPerm n (titsProj (braidArrangement n) (braidTwoBlockFace S) C) k ∈ S ↔
      (k : ℕ) < #S := by
  let τ := braidChamberEquivPerm n (titsProj (braidArrangement n) (braidTwoBlockFace S) C)
  have hk : (k : ℕ) = (τ.symm (τ k) : ℕ) := by simp
  rw [hk, braidChamberEquivPerm_titsProj_twoBlock_symm_val S C (τ k)]
  by_cases hmem : τ k ∈ S
  · simp only [hmem, ↓reduceIte]
    refine iff_of_true hmem (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ S, fun heq ↦ ?_⟩))
    have hself : τ k ∈ S.filter (fun j ↦ (braidChamberEquivPerm n C).symm j <
        (braidChamberEquivPerm n C).symm (τ k)) := by rw [heq]; exact hmem
    exact lt_irrefl _ (Finset.mem_filter.mp hself).2
  · simp only [hmem, ↓reduceIte]; exact iff_of_false hmem (not_lt.mpr (Nat.le_add_right _ _))

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) : f = id := by
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf.injective)
  have hinv : StrictMono e.symm := fun a b hab ↦ by
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
    · exact ne_of_lt hab (by simpa using (congrArg e heq).symm)
    · exact lt_asymm hab (by have hlt' : e (e.symm b) < e (e.symm a) := hf hlt; simpa using hlt')
  exact funext fun k ↦ le_antisymm (by simpa [e] using hinv.id_le (e k)) (hf.id_le k)

/-- Deck-list formula for two-block Tits projection in the braid arrangement: projecting `C` onto
`braidTwoBlockFace S` stably partitions `List.ofFn (braidChamberEquivPerm n C)` into its `S`-part
followed by its `Sᶜ`-part. -/
theorem ofFn_braidChamberEquivPerm_titsProj_twoBlock {n : ℕ} (S : Finset (Fin n))
    (C : AffineChamber (braidArrangement n)) :
    List.ofFn (braidChamberEquivPerm n (titsProj (braidArrangement n) (braidTwoBlockFace S) C)) =
      (List.ofFn (braidChamberEquivPerm n C)).filter (fun i ↦ decide (i ∈ S)) ++
        (List.ofFn (braidChamberEquivPerm n C)).filter (fun i ↦ decide (i ∉ S)) := by
  let σ := braidChamberEquivPerm n C
  let τ := braidChamberEquivPerm n (titsProj (braidArrangement n) (braidTwoBlockFace S) C)
  let L₁ := (List.ofFn σ).filter (fun i ↦ decide (i ∈ S))
  let L₂ := (List.ofFn σ).filter (fun i ↦ decide (i ∉ S))
  -- Step 1: Show that the concatenated filtered list has length `n`.
  have hlen : (L₁ ++ L₂).length = n := by
    have hpart : ∀ l : List (Fin n),
        (l.filter (fun i ↦ decide (i ∈ S))).length +
          (l.filter (fun i ↦ decide (i ∉ S))).length = l.length := fun l ↦ by
      induction l with
      | nil => rfl
      | cons x xs ih =>
        by_cases hx : x ∈ S
        · simp only [List.filter_cons, hx, decide_true, not_true_eq_false, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp only [List.filter_cons, hx, decide_false, not_false_eq_true, decide_true,
            Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    simpa [List.length_append, L₁, L₂, List.length_ofFn] using hpart (List.ofFn σ)
  -- Step 2: Check pairwise `τ.symm`-monotonicity along `L₁ ++ L₂`.
  have hpair_ofFn : (List.ofFn σ).Pairwise (fun a b ↦ σ.symm a < σ.symm b) := by
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab; simp [hab]
  have hpair_L₁ : L₁.Pairwise (fun a b ↦ τ.symm a < τ.symm b) := by
    refine (hpair_ofFn.filter (fun i ↦ decide (i ∈ S))).imp_of_mem fun {a b} ha hb hab ↦ ?_
    have haS : a ∈ S := by simpa [L₁] using (List.mem_filter.mp ha).2
    have hbS : b ∈ S := by simpa [L₁] using (List.mem_filter.mp hb).2
    exact (braidChamberEquivPerm_titsProj_twoBlock S C a b).mpr (Or.inr ⟨by simp [haS, hbS], hab⟩)
  have hpair_L₂ : L₂.Pairwise (fun a b ↦ τ.symm a < τ.symm b) := by
    refine (hpair_ofFn.filter (fun i ↦ decide (i ∉ S))).imp_of_mem fun {a b} ha hb hab ↦ ?_
    have haS : a ∉ S := by simpa [L₂] using (List.mem_filter.mp ha).2
    have hbS : b ∉ S := by simpa [L₂] using (List.mem_filter.mp hb).2
    exact (braidChamberEquivPerm_titsProj_twoBlock S C a b).mpr (Or.inr ⟨by simp [haS, hbS], hab⟩)
  have hpair_app : (L₁ ++ L₂).Pairwise (fun a b ↦ τ.symm a < τ.symm b) := by
    rw [List.pairwise_append]; refine ⟨hpair_L₁, hpair_L₂, fun a ha b hb ↦ ?_⟩
    have haS : a ∈ S := by simpa [L₁] using (List.mem_filter.mp ha).2
    have hbS : b ∉ S := by simpa [L₂] using (List.mem_filter.mp hb).2
    exact (braidChamberEquivPerm_titsProj_twoBlock S C a b).mpr (Or.inl ⟨haS, hbS⟩)
  -- Step 3: Any strictly monotone endomorphism of `Fin n` is the identity.
  let g : Fin n → Fin n := fun k ↦ τ.symm ((L₁ ++ L₂)[(k : ℕ)]'(by rw [hlen]; exact k.isLt))
  have hg_id : g = id := strictMono_fin_eq_id fun a b hab ↦
    (List.pairwise_iff_getElem.mp hpair_app) a b (by rw [hlen]; exact a.isLt)
      (by rw [hlen]; exact b.isLt) hab
  refine List.ext_getElem (by rw [List.length_ofFn]; exact hlen.symm) fun k hk₁ hk₂ ↦ ?_
  rw [List.getElem_ofFn]; have hk' : k < n := by simpa using hk₁
  have heq : τ.symm ((L₁ ++ L₂)[k]'hk₂) = ⟨k, hk'⟩ := congrFun hg_id ⟨k, hk'⟩
  have hres : (L₁ ++ L₂)[k]'hk₂ = τ ⟨k, hk'⟩ := by
    simpa only [Equiv.apply_symm_apply] using congrArg τ heq
  exact hres.symm

end BraidChambers

/-! ### Concrete small-dimension counts and witnesses -/

section Witnesses

/-- The `2`-dimensional Boolean arrangement has `9` faces. -/
theorem card_face_booleanArrangement_two :
    Fintype.card (Face (booleanArrangement 2)) = 9 := by
  rw [card_face_booleanArrangement]; norm_num

/-- The `2`-dimensional Boolean arrangement has `4` affine chambers. -/
theorem card_affineChamber_booleanArrangement_two :
    Fintype.card (AffineChamber (booleanArrangement 2)) = 4 := by
  rw [card_affineChamber_booleanArrangement]; norm_num

private theorem booleanArrangement_two_titsProj_witness :
    let F := (booleanFaceEquiv 2).symm ![SignType.pos, SignType.zero]
    let C := (booleanChamberEquiv 2).symm ![false, false]
    let C' := (booleanChamberEquiv 2).symm ![true, false]
    titsProj (booleanArrangement 2) F C = C' ∧
      chamberSepDist (booleanArrangement 2) C' C = 1 := by
  intro F C C'
  have hproj : titsProj (booleanArrangement 2) F C = C' := by
    apply (booleanChamberEquiv 2).injective; funext i; rw [booleanChamberEquiv_titsProj]
    simp only [F, C, C', signOfFace_booleanFaceEquiv_symm, Equiv.apply_symm_apply]
    fin_cases i <;> rfl
  refine ⟨hproj, ?_⟩
  have hset : chamberSepSet (booleanArrangement 2) C' C = {0} := by
    ext i
    simp only [mem_chamberSepSet_iff, Finset.mem_singleton, C', C,
      signOfFace_booleanChamberEquiv_symm]
    fin_cases i <;> decide
  rw [chamberSepDist_def, hset, Finset.card_singleton]

/-- The `3`-dimensional real braid arrangement has `6` affine chambers. -/
theorem card_affineChamber_braidArrangement_three :
    Fintype.card (AffineChamber (braidArrangement 3)) = 6 := by
  rw [card_affineChamber_braidArrangement]; decide

private theorem braidArrangement_three_titsProj_witness :
    let C := (braidChamberEquivPerm 3).symm 1
    let C' := titsProj (braidArrangement 3) (braidTwoBlockFace ({2} : Finset (Fin 3))) C
    braidChamberEquivPerm 3 C' = (finRotate 3)⁻¹ ∧
      chamberSepDist (braidArrangement 3) C' C = 2 := by
  intro C C'
  have hperm : braidChamberEquivPerm 3 C' = (finRotate 3)⁻¹ := by
    have hfn : (braidChamberEquivPerm 3 C' : Fin 3 → Fin 3) =
        (((finRotate 3)⁻¹ : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) := by
      apply List.ofFn_inj.mp
      have hof := ofFn_braidChamberEquivPerm_titsProj_twoBlock ({2} : Finset (Fin 3)) C
      simp only [C, C', Equiv.apply_symm_apply] at hof ⊢; rw [hof]; decide
    exact Equiv.ext (congrFun hfn)
  refine ⟨hperm, ?_⟩
  have hsep : chamberSepSet (braidArrangement 3) C' C =
      {⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by
    ext ⟨⟨i, j⟩, hij⟩
    simp only [mem_chamberSepSet_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Prod.mk.injEq]
    have hC_neg : signOfFace (braidArrangement 3) C.1 ⟨(i, j), hij⟩ = SignType.neg := by
      rw [signOfFace_braidChamber_eq_neg_iff]; simpa [C, Equiv.Perm.one_def] using hij
    have hC'_pos := signOfFace_braidChamber_eq_pos_iff C' ⟨(i, j), hij⟩
    have hC'_ne : signOfFace (braidArrangement 3) C'.1 ⟨(i, j), hij⟩ ≠ SignType.neg ↔
        signOfFace (braidArrangement 3) C'.1 ⟨(i, j), hij⟩ = SignType.pos := by
      have hne0 := C'.2 ⟨(i, j), hij⟩
      cases h : signOfFace (braidArrangement 3) C'.1 ⟨(i, j), hij⟩ with
      | zero => exact (hne0 h).elim | pos => simp | neg => simp
    have hsymm : ((finRotate 3)⁻¹).symm = finRotate 3 := by rw [← Equiv.Perm.inv_def, inv_inv]
    rw [hC_neg, hC'_ne, hC'_pos, hperm, hsymm]; dsimp only
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  rw [chamberSepDist_def, hsep]; decide

end Witnesses

end PaperLib.HyperplaneArrangement

end
